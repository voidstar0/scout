use super::*;

fn function(signature: &str, body: &str) -> Vec<String> {
    let mut lines =
        vec!["    [VmFunction(0x000000)]".to_owned(), format!("    public static {signature}"), "    {".to_owned()];
    lines.extend(body.lines().map(|line| format!("        {line}")));
    lines.push("    }".to_owned());
    lines.push(String::new());
    lines
}

fn body_of(lines: &[String]) -> String {
    lines[3..lines.len() - 2].iter().map(|line| &line[8..]).collect::<Vec<_>>().join("\n")
}

/// The rewritten body of a value-returning function.
fn run(body: &str) -> String {
    body_of(&recover(function("VmValue F(VmValue a, VmValue b)", body)))
}

fn run_void(body: &str) -> String {
    body_of(&recover(function("void F(VmValue a, VmValue b)", body)))
}

fn unchanged(body: &str) {
    assert_eq!(run(body), body, "{body}");
}

#[test]
fn parses_the_emitted_shapes_and_prints_them_back() {
    let body = "A();\nif (x)\n{\n    B();\n}\nelse if (y)\n{\n    C(); // note\n}\nelse\n{\n    L_2: ;\n}\nwhile (Next(a) /* func_000010 */ != 0)\n{\n    if (z) break;\n    if (w) continue;\n}\nfor (int i = 0; i < 3; i++)\n{\n    D(i);\n}\ndo\n{\n    E();\n}\nwhile (More());\nswitch (as_u32(a))\n{\n    case 1U:\n    case 2U:\n    {\n        break;\n    }\n    default:\n    {\n        return 1;\n    }\n}\n// comment\nL_1:\nif (v) goto L_1;\nif (u) return b;\ngoto L_2;";
    let lines = function("VmValue F(VmValue a, VmValue b)", body);
    let parsed = parse(&lines).expect("parses");
    assert_eq!(rebuild(&lines, &parsed), lines);
}

#[test]
fn functions_outside_the_modelled_shape_are_left_alone() {
    for body in [
        "if (a) goto L_1;\nUnresolved(0x1U, 0x2U, \"\", \"\");\nL_1:\nreturn 0;",
        "int sp = 0;\nif (a) goto L_1;\nB();\nL_1:\nreturn 0;",
        "stack[sp++] = a;\nif (a) goto L_1;\nB();\nL_1:\nreturn 0;",
        "Action f = () => B();\nif (a) goto L_1;\nB();\nL_1:\nreturn 0;",
        "try\n{\n    if (a) goto L_1;\n    B();\n}\nfinally\n{\n}\nL_1:\nreturn 0;",
        "if (a) goto L_1;\n  B();\nL_1:\nreturn 0;",
        "if (a) goto L_1; // why\nB();\nL_1:\nreturn 0;",
        "if (a) goto L_1;\nB(\n);\nL_1:\nreturn 0;",
        "{\n    if (a) goto L_1;\n}\nB();\nL_1:\nreturn 0;",
        "if (a) goto L_1;\nL_1:\nB();\nL_1:\nreturn 0;",
        "if (a) goto L_1;\nB();\nL_1: return 0;",
        "if (a) goto case 1;\nB();\nreturn 0;",
        "if (a) goto L_1;\nB(\"\u{e9}\");\nL_1:\nreturn 0;",
    ] {
        unchanged(body);
    }
}

#[test]
fn a_jump_to_where_control_goes_anyway_is_removed() {
    assert_eq!(run("A();\ngoto L_1;\nL_1:\nreturn B();"), "A();\nreturn B();");
    // The label is reached by falling out of the `if` chain.
    assert_eq!(
        run("if (Test(a) != 0)\n{\n    A();\n    goto L_1;\n}\nelse\n{\n    B();\n}\nL_1:\nL_2:\nif (Other()) goto L_2;\nreturn C();"),
        "if (Test(a) != 0)\n{\n    A();\n}\nelse\n{\n    B();\n}\nL_2:\nif (Other()) goto L_2;\nreturn C();"
    );
    // A condition with a call keeps its evaluation; one over locals and constants goes.
    assert_eq!(run("if (Test(a) != 0) goto L_1;\nL_1:\nreturn 0;"), "_ = Test(a) != 0;\nreturn 0;");
    assert_eq!(run("if (as_u32(a) != Hash32.x) goto L_1;\nL_1:\nreturn 0;"), "return 0;");
    assert_eq!(run("if (a.Member != 0) goto L_1;\nL_1:\nreturn 0;"), "_ = a.Member != 0;\nreturn 0;");
    assert_eq!(run("if ((int)a + 1 != 0) goto L_1;\nL_1:\nreturn 0;"), "_ = (int)a + 1 != 0;\nreturn 0;");
    // A loop body does not fall to the label after the loop.
    unchanged("while (More())\n{\n    A();\n    goto L_1;\n}\nL_1:\nB();\nif (Again()) goto L_1;\nreturn 0;");
}

#[test]
fn conditional_jumps_merge_into_short_circuit_conditions() {
    assert_eq!(
        run("if (A() == 1) goto L_1;\nif (B() == 2) goto L_1;\nif (C()) goto L_1;\nT();\nreturn 1;\nL_1:\nU();\nreturn 2;"),
        "if ((A() != 1) && (B() != 2) && !C())\n{\n    T();\n    return 1;\n}\nU();\nreturn 2;"
    );
    assert_eq!(
        run("if (A() == 1)\n{\n    if (B() == 2) goto L_1;\n}\nT();\nreturn 1;\nL_1:\nU();\nreturn 2;"),
        "if ((A() != 1) || (B() != 2))\n{\n    T();\n    return 1;\n}\nU();\nreturn 2;"
    );
    // Mixed chains keep their grouping.
    assert_eq!(both("a || b", "c && d"), "(a || b) && c && d");
    assert_eq!(either("a && b", "c || d"), "(a && b) || c || d");
    assert_eq!(either("x ? a : b", "f(a, b)"), "(x ? a : b) || f(a, b)");
    assert_eq!(both("(a == b)", "!c"), "(a == b) && !c");
    // Nested plain ifs and single exits.
    assert_eq!(
        run("if (A())\n{\n    if (B())\n    {\n        T();\n    }\n}\nreturn 0;"),
        "if (A() && B())\n{\n    T();\n}\nreturn 0;"
    );
    assert_eq!(run("if (A())\n{\n    return b;\n}\nreturn 0;"), "if (A()) return b;\nreturn 0;");
    // Not a bare return: the block form stays. An `else` blocks both merges.
    unchanged("if (A())\n{\n    return B();\n}\nreturn 0;");
    unchanged("if (A())\n{\n    if (B())\n    {\n        T();\n    }\n}\nelse\n{\n    U();\n}\nreturn 0;");
    // Different actions do not merge.
    unchanged("while (More())\n{\n    if (A()) break;\n    if (B()) continue;\n    T();\n}\nreturn 0;");
}

#[test]
fn a_forward_jump_becomes_the_inverted_guard_of_what_it_skips() {
    assert_eq!(run("if (A() == 1) goto L_1;\nT();\nL_1:\nreturn B();"), "if (A() != 1)\n{\n    T();\n}\nreturn B();");
    // Through the end of nested `if` arms to the label after the chain.
    assert_eq!(
        run("if (P())\n{\n    T();\n}\nelse\n{\n    U();\n    if (A() < B()) goto L_1;\n    V();\n}\nL_1:\nL_9:\nW();\nif (Q()) goto L_9;\nreturn 0;"),
        "if (P())\n{\n    T();\n}\nelse\n{\n    U();\n    if (!(A() < B()))\n    {\n        V();\n    }\n}\nL_9:\nW();\nif (Q()) goto L_9;\nreturn 0;"
    );
    // A label inside the skipped part with a reference from outside is a second entrance.
    unchanged("if (A()) goto L_1;\nT();\nL_2:\nU();\nL_1:\nV();\nif (B()) goto L_2;\nreturn 0;");
    // Loop bodies and switch sections do not fall to the label after them.
    unchanged(
        "while (More())\n{\n    T();\n    if (A()) goto L_1;\n    U();\n}\nL_1:\nV();\nif (B()) goto L_1;\nreturn 0;",
    );
}

#[test]
fn declarations_that_outlive_the_new_block_are_split_or_refuse() {
    assert_eq!(
        run("if (A()) goto L_1;\nVmValue t = B();\nint n = 0;\nT(t);\nL_1:\nt = C();\nn = 2;\nreturn t;"),
        "VmValue t = default;\nint n = default;\nif (!A())\n{\n    t = B();\n    n = 0;\n    T(t);\n}\nt = C();\nn = 2;\nreturn t;"
    );
    // A default initializer only stays as an assignment when a label lets it run again.
    assert_eq!(
        run("if (A()) goto L_1;\nVmValue t = default;\nT();\nL_1:\nt = C();\nreturn t;"),
        "VmValue t = default;\nif (!A())\n{\n    T();\n}\nt = C();\nreturn t;"
    );
    assert_eq!(
        run("if (A()) goto L_1;\nL_2:\nVmValue t = default;\nt = Next(t);\nif (More(t)) goto L_2;\nL_1:\nt = C();\nreturn t;"),
        "VmValue t = default;\nif (!A())\n{\n    L_2:\n    t = default;\n    t = Next(t);\n    if (More(t)) goto L_2;\n}\nt = C();\nreturn t;"
    );
    // `var`, `ref` and array declarations cannot be split.
    unchanged("if (A()) goto L_1;\nvar t = View.Create();\nT(t);\nL_1:\nt = View.Create();\nU(t);\nif (B()) goto L_1;\nreturn 0;");
    unchanged("if (A()) goto L_1;\nref VmValue t = ref cells[0];\nT(t);\nL_1:\nt = 1;\nif (B()) goto L_1;\nreturn 0;");
    // A name used only inside the block needs no change.
    assert_eq!(
        run("if (A()) goto L_1;\nvar t = View.Create();\nT(t);\nL_1:\nreturn B();"),
        "if (!A())\n{\n    var t = View.Create();\n    T(t);\n}\nreturn B();"
    );
}

#[test]
fn an_arm_that_jumps_past_the_following_statements_gains_an_else() {
    assert_eq!(
        run("if (A() == 1) goto L_1;\nT();\ngoto L_2;\nL_1:\nU();\nL_2:\nreturn B();"),
        "if (A() != 1)\n{\n    T();\n}\nelse\n{\n    U();\n}\nreturn B();"
    );
    // `if (c) goto L; REST` with REST leaving is `if (!c) { REST } goto L;`.
    assert_eq!(
        run("if (P())\n{\n    if (A()) goto L_1;\n    return B();\n}\nT();\nU();\nL_1:\nL_9:\nV();\nif (Q()) goto L_9;\nreturn 0;"),
        "if (P())\n{\n    if (!A())\n    {\n        return B();\n    }\n}\nelse\n{\n    T();\n    U();\n}\nL_9:\nV();\nif (Q()) goto L_9;\nreturn 0;"
    );
    // An arm that can complete falls into the statements after the chain: no `else`.
    assert_eq!(
        run("if (P())\n{\n    if (A()) goto L_1;\n    T();\n}\nelse if (R())\n{\n    U();\n}\nV();\nif (S()) goto L_1;\nW();\nL_1:\nX();\nreturn 0;"),
        "if (P())\n{\n    if (A()) goto L_1;\n    T();\n}\nelse if (R())\n{\n    U();\n}\nV();\nif (!S())\n{\n    W();\n}\nL_1:\nX();\nreturn 0;"
    );
}

#[test]
fn a_jump_to_a_bare_return_returns() {
    assert_eq!(
        run("if (A()) goto L_1;\nT();\nT();\nT();\nT();\nT();\nT();\nT();\nT();\nT();\nif (B()) goto L_1;\nU();\nreturn b;\nL_1:\nreturn 0;"),
        "if (A()) return 0;\nT();\nT();\nT();\nT();\nT();\nT();\nT();\nT();\nT();\nif (!B())\n{\n    U();\n    return b;\n}\nreturn 0;"
    );
    assert_eq!(
        run_void("while (More())\n{\n    if (A()) goto L_1;\n    T();\n}\nU();\nL_1:\nreturn;"),
        "while (More())\n{\n    if (A()) return;\n    T();\n}\nU();"
    );
    // A returned expression is not duplicated.
    unchanged(
        "while (More())\n{\n    if (A()) goto L_1;\n    T();\n    if (B()) goto L_1;\n    T();\n}\nU();\nL_1:\nreturn C(a);",
    );
}

#[test]
fn a_tail_entered_by_its_only_jump_moves_to_the_jump() {
    assert_eq!(
        run("while (More())\n{\n    if (A()) goto L_1;\n    T();\n}\nreturn 1;\nL_1:\nVmValue t = U();\nreturn V(t);"),
        "while (More())\n{\n    if (A())\n    {\n        VmValue t = U();\n        return V(t);\n    }\n    T();\n}\nreturn 1;"
    );
    assert_eq!(
        run("while (More())\n{\n    T();\n    goto L_1;\n}\nreturn 1;\nL_1:\nU();\nreturn 2;"),
        "while (More())\n{\n    T();\n    U();\n    return 2;\n}\nreturn 1;"
    );
    for body in [
        // Two jumps: the tail would be duplicated.
        "while (More())\n{\n    if (A()) goto L_1;\n    T();\n    if (B()) goto L_1;\n}\nreturn 1;\nL_1:\nU();\nreturn V();",
        // Entered by falling through as well.
        "while (More())\n{\n    if (A()) goto L_1;\n    T();\n}\nW();\nL_1:\nU();\nreturn V();",
        // The tail falls into another label's statements.
        "while (More())\n{\n    if (A()) goto L_1;\n    if (B()) goto L_2;\n    T();\n    if (C()) goto L_2;\n}\nreturn 1;\nL_1:\nU();\nL_2:\nX();\nreturn V();",
        // Its `break` would bind to the inner loop.
        "while (More())\n{\n    while (Inner())\n    {\n        if (A()) goto L_1;\n        T();\n    }\n    continue;\n    L_1:\n    U();\n    break;\n}\nreturn 1;",
        // A name it declares is used elsewhere in the list.
        "while (More())\n{\n    if (A()) goto L_1;\n    T();\n}\nt = 1;\nreturn t;\nL_1:\nVmValue t = U();\nreturn V(t);",
        // A name it uses is declared after the jump.
        "while (More())\n{\n    if (A()) goto L_1;\n    T();\n}\nVmValue t = default;\nt = W();\nreturn t;\nL_1:\nt = U();\nreturn V(t);",
    ] {
        unchanged(body);
    }
    // The same `break` moves within one loop.
    assert_eq!(
        run("while (More())\n{\n    if (P())\n    {\n        if (A()) goto L_1;\n        T();\n    }\n    V();\n    continue;\n    L_1:\n    U();\n    break;\n}\nreturn 1;"),
        "while (More())\n{\n    if (P())\n    {\n        if (A())\n        {\n            U();\n            break;\n        }\n        T();\n    }\n    V();\n    continue;\n}\nreturn 1;"
    );
}

#[test]
fn loop_tests_move_into_the_loop_header() {
    assert_eq!(
        run("while (true)\n{\n    if (as_u32(Next(a)) == 0) break;\n    T();\n}\nreturn 0;"),
        "while (as_u32(Next(a)) != 0)\n{\n    T();\n}\nreturn 0;"
    );
    assert_eq!(
        run("while (true)\n{\n    T();\n    if (A() < B()) break;\n}\nreturn 0;"),
        "do\n{\n    T();\n}\nwhile (!(A() < B()));\nreturn 0;"
    );
    // `continue` would skip a trailing test; a body-declared name is out of scope in it.
    unchanged("while (true)\n{\n    if (P()) continue;\n    T();\n    if (A()) break;\n}\nreturn 0;");
    unchanged("while (true)\n{\n    VmValue t = T();\n    U();\n    if (as_u32(t) == 0) break;\n}\nreturn 0;");
    unchanged("while (More())\n{\n    T();\n    if (A()) break;\n}\nreturn 0;");
}

#[test]
fn leftovers_are_tidied() {
    assert_eq!(
        run("if (A())\n{\n    T();\n}\nelse\n{\n    if (B())\n    {\n        U();\n    }\n    else\n    {\n        V();\n    }\n}\nreturn 0;"),
        "if (A())\n{\n    T();\n}\nelse if (B())\n{\n    U();\n}\nelse\n{\n    V();\n}\nreturn 0;"
    );
    assert_eq!(run("if (Test(a))\n{\n}\nreturn 0;"), "_ = Test(a);\nreturn 0;");
    assert_eq!(run("if (as_u32(a) == 1)\n{\n}\nreturn 0;"), "return 0;");
    assert_eq!(run("if (Test(a))\n{\n}\nelse\n{\n    T();\n}\nreturn 0;"), "if (!Test(a))\n{\n    T();\n}\nreturn 0;");
    assert_eq!(
        run("switch (as_u32(a))\n{\n    case 1U:\n    {\n        T();\n        break;\n    }\n    default:\n    {\n        break;\n    }\n}\nreturn 0;"),
        "switch (as_u32(a))\n{\n    case 1U:\n    {\n        T();\n        break;\n    }\n}\nreturn 0;"
    );
    // A key that shares the empty default stays visible; a lone default stays a section.
    unchanged("switch (as_u32(a))\n{\n    case 1U:\n    {\n        T();\n        break;\n    }\n    case 2U:\n    default:\n    {\n        break;\n    }\n}\nreturn 0;");
    unchanged("switch (as_u32(a))\n{\n    default:\n    {\n        break;\n    }\n}\nreturn 0;");
    // Unreachable statements go, unless one declares a name.
    assert_eq!(run("T();\nreturn 1;\nU();\nreturn 2;"), "T();\nreturn 1;");
    unchanged("T();\nreturn 1;\nVmValue t = default;\nreturn 2;");
    // The final `return;` of a void function, but not one a label needs.
    assert_eq!(run_void("T();\nreturn;"), "T();");
    assert_eq!(
        run_void("L_1:\nT();\nif (A()) goto L_1;\nif (B())\n{\n    return;\n}\nU();\nreturn;"),
        "L_1:\nT();\nif (A()) goto L_1;\nif (B()) return;\nU();"
    );
    assert_eq!(run("T();\nreturn;"), "T();\nreturn;");
    // A block-final label keeps an empty statement.
    assert_eq!(
        run("if (P())\n{\n    if (A()) goto L_1;\n    T();\n    L_2:\n    U();\n    if (B()) goto L_2;\n    L_3: ;\n}\nL_1:\nreturn 0;"),
        "if (P() && !A())\n{\n    T();\n    L_2:\n    U();\n    if (B()) goto L_2;\n}\nreturn 0;"
    );
}

#[test]
fn negation_keeps_operands_order_and_nan_behavior() {
    for (condition, expected) in [
        ("a == b", "a != b"),
        ("f(a == b, c) != g(d)", "f(a == b, c) == g(d)"),
        ("as_u32(a) < as_u32(b)", "as_u32(a) >= as_u32(b)"),
        ("as_i32(a) <= 5", "as_i32(a) > 5"),
        ("as_i64(a) > 0x10UL", "as_i64(a) <= 0x10UL"),
        ("as_f32(a) < as_f32(b)", "!(as_f32(a) < as_f32(b))"),
        ("as_u32(a) < as_f32(b)", "!(as_u32(a) < as_f32(b))"),
        ("a < b", "!(a < b)"),
        ("x < as_u32(b)", "!(x < as_u32(b))"),
        ("!(a < b)", "a < b"),
        ("!flag", "flag"),
        ("flag", "!flag"),
        ("Test(a)", "!Test(a)"),
        ("!Test(a)", "Test(a)"),
        ("(a == b)", "a != b"),
        ("true", "false"),
        ("(a == 1) && (b == 2)", "(a != 1) || (b != 2)"),
        ("a == 1 || Test(b)", "(a != 1) && !Test(b)"),
        ("(a == 1) && ((b == 2) || (c == 3))", "(a != 1) || ((b != 2) && (c != 3))"),
        ("a == 1 && b == 2 || c", "((a != 1) || (b != 2)) && !c"),
        ("Next(a) /* func_000010 */ == 0", "Next(a) /* func_000010 */ != 0"),
        ("p & a == b", "!(p & a == b)"),
        ("a != b | p", "!(a != b | p)"),
        ("x ? a == b : c", "!(x ? a == b : c)"),
        ("a == b == c", "!(a == b == c)"),
        ("s == \"a || b\"", "s != \"a || b\""),
        ("a is Foo", "!(a is Foo)"),
        ("(a) == (b)", "(a) != (b)"),
        ("(a) && (b)", "!a || !b"),
        ("!(a) && b", "a || !b"),
        ("a = b", "!(a = b)"),
    ] {
        assert_eq!(negate(condition), expected, "{condition}");
    }
}

#[test]
fn inert_conditions_read_only_locals_and_constants() {
    for text in [
        "a == 1",
        "as_u32(a) != Hash32.x",
        "!(as_i32(a) < as_i32(b)) && flag",
        "unchecked(as_u32(a) & 4U) == 4U",
        "(a == b) || c",
    ] {
        assert!(inert(text), "{text}");
    }
    for text in [
        "Test(a)",
        "a.Member == 0",
        "cells[0] == 1",
        "(int)a == 1",
        "a + 1 == 2",
        "a / b == 0",
        "Hashes.x.y == 1",
        "s == \"x\"",
        "a == b // c",
        "@a == 1",
        "x ? a : b",
        "as_u32 == 1",
        "new Foo() == null",
        "a++ == 1",
        "-a == 1",
    ] {
        assert!(!inert(text), "{text}");
    }
}

/// Optional export for compiled, trace-based differential validation with a .NET 8 runtime:
/// `SC_LATE_CONTROL_TEST_DIR=<dir> cargo test --lib late_control`, then `dotnet run` there with
/// `-p:CheckForOverflowUnderflow=false` and `=true`. Every run is bounded by an event limit.
#[test]
fn export_compiled_control_cases() {
    let Ok(directory) = std::env::var("SC_LATE_CONTROL_TEST_DIR") else { return };
    let directory = std::path::PathBuf::from(directory);
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(directory.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><NoWarn>0162;0164;0219;0168</NoWarn></PropertyGroup></Project>").unwrap();
    std::fs::write(
        directory.join("NuGet.Config"),
        "<configuration><packageSources><clear /></packageSources></configuration>",
    )
    .unwrap();
    // (body, every jump must be gone)
    let bodies: [(&str, bool); 24] = [
        ("if (A(a) == 1) goto L_1;\nT(1);\ngoto L_2;\nL_1:\nT(2);\nL_2:\nreturn R(a);", true),
        ("if (A(a) == 1) goto L_1;\nif (B(b) == 2) goto L_1;\nT(1);\nL_1:\nreturn R(b);", true),
        ("if (A(a) != 0)\n{\n    if (B(b) == 1) goto L_1;\n}\nT(1);\nreturn R(a);\nL_1:\nT(2);\nreturn R(b);", true),
        ("if (F(b) < F(c)) goto L_1;\nT(1);\nL_1:\nreturn R(a);", true),
        ("if (F(b) != F(c)) goto L_1;\nif (F(a) >= F(c)) goto L_1;\nT(1);\nL_1:\nreturn R(a);", true),
        ("if (A(a) == 0)\n{\n    T(1);\n    if (B(b) == 1) goto L_1;\n    T(2);\n}\nelse\n{\n    T(3);\n}\nL_1:\nreturn R(c);", true),
        ("if (A(a) == 1) goto L_9;\nT(1);\nif (B(b) == 1) goto L_9;\nT(2);\nreturn R(a);\nL_9:\nreturn 7;", true),
        ("if (A(a) == 1) goto L_1;\nT(1);\nreturn R(a);\nL_1:\nT(2);\nT(3);\nreturn R(b);", true),
        ("if (A(a) != 0)\n{\n    if (A(a) == 1) goto L_1;\n    goto L_2;\n}\nT(0);\nreturn R(a);\nL_1:\nT(1);\nreturn R(b);\nL_2:\nT(2);\nreturn R(c);", true),
        ("long i = 0;\nwhile (true)\n{\n    if (A(i) >= b + 2) break;\n    T(1);\n    i++;\n}\nreturn R(i);", true),
        ("long i = 0;\nwhile (true)\n{\n    T(1);\n    i++;\n    if (B(i) > c) break;\n}\nreturn R(i);", true),
        ("if (A(a) <= 1)\n{\n    if (B(b) == 1) goto L_1;\n    return R(a);\n}\nT(1);\nL_1:\nT(2);\nreturn R(c);", true),
        ("if (A(a) == 1) goto L_1;\nlong t = B(b);\nT(1);\nL_1:\nt = C(c);\nreturn R(t);", true),
        ("if (A(a) == 1 && B(b) == 2 || P(c)) goto L_1;\nT(1);\nL_1:\nreturn R(a);", true),
        ("T(1);\nif (B(b) == 1) goto L_1;\nL_1:\nif (A(a) == 1) goto L_2;\nT(2);\nL_2:\nreturn R(a);", true),
        ("switch (A(a))\n{\n    case 0:\n    {\n        if (B(b) == 1) goto L_1;\n        T(1);\n        break;\n        L_1:\n        T(2);\n        break;\n    }\n    default:\n    {\n        break;\n    }\n}\nreturn R(c);", true),
        ("long i = 0;\nwhile (i < 3)\n{\n    i++;\n    if (A(i) == b) goto L_1;\n    T(1);\n    L_1:\n    T(2);\n}\nreturn R(i);", true),
        ("if (A(a) == 1) goto L_1;\nT(1);\nif (B(b) == 1) goto L_1;\nT(2);\nreturn R(a);\nL_1:\nT(3);\nreturn R(b);", true),
        ("long i = 0;\nwhile (i < 3)\n{\n    i++;\n    long j = 0;\n    while (j < 2)\n    {\n        j++;\n        if (A(j) == b) goto L_1;\n        T(1);\n    }\n    continue;\n    L_1:\n    T(2);\n    break;\n}\nreturn R(i);", false),
        ("if (A(a) == 1)\n{\n    if (B(b) == 1)\n    {\n        T(1);\n    }\n}\nif (P(c))\n{\n}\nelse\n{\n    T(2);\n}\nif (A(b) == 2)\n{\n}\nreturn R(a);", true),
        ("long i = 0;\nwhile (i < 4)\n{\n    i++;\n    if (A(i) == b) goto L_1;\n    if (B(i) == c) goto L_2;\n    T(1);\n    continue;\n    L_1:\n    T(2);\n    break;\n    L_2:\n    T(3);\n}\nreturn R(i);", true),
        ("if (P(a))\n{\n    T(1);\n    if (A(b) == 1) goto L_1;\n    T(2);\n    goto L_2;\n}\nT(3);\nif (B(c) == 1) goto L_2;\nL_1:\nT(4);\nL_2:\nreturn R(a);", false),
        ("if (A(a) == 1) goto L_1;\nT(1);\nL_3:\nT(2);\nif (B(b) == C(c)) goto L_4;\nb++;\nif (b < 9) goto L_3;\nL_4:\nT(3);\nL_1:\nreturn R(b);", false),
        ("if (A(a) != 1)\n{\n    if (B(b) != 1) goto L_1;\n}\nreturn R(a);\nL_1:\nT(1);\nreturn R(b);", true),
    ];
    let mut code = r#"using System;
using System.Collections.Generic;
class Check {
static List<string> trace = new();
static int fail, events;
static void Event(string text) { if (events >= 400) throw new InvalidOperationException("limit"); trace.Add(text); if (++events == fail) throw new InvalidOperationException(text); }
static long A(long v) { Event("A:"+v); return v; }
static long B(long v) { Event("B:"+v); return v; }
static long C(long v) { Event("C:"+v); return v; }
static double F(long v) { Event("F:"+v); return v == 2 ? double.NaN : v; }
static void T(int v) { Event("T:"+v); }
static bool P(long v) { Event("P:"+v); return v != 1; }
static long R(long v) { Event("R:"+v); return v * 7 + 1; }
static string Run(Func<long,long,long,long> body, long a, long b, long c, int failAt) {
 trace.Clear(); events = 0; fail = failAt; string result;
 try { result = "return:" + body(a, b, c); } catch (Exception e) { result = "throw:" + e.Message; }
 return result + "|" + string.Join(",", trace);
}
"#
    .to_owned();
    let mut rewritten = 0;
    for (index, (body, jump_free)) in bodies.iter().enumerate() {
        let indented: Vec<String> = body.lines().map(|line| format!("        {line}")).collect();
        let raw = format!(
            "    public static long Raw{index}(long a, long b, long c)\n    {{\n{}\n    }}",
            indented.join("\n")
        );
        let late = recover(raw.lines().map(str::to_owned).collect()).join("\n");
        assert_eq!(!late.contains("goto"), *jump_free, "case {index}\n{late}");
        rewritten += usize::from(late != raw);
        code.push_str(&raw);
        code.push('\n');
        code.push_str(&late.replace(&format!("Raw{index}("), &format!("Late{index}(")));
        code.push('\n');
    }
    code.push_str("static void Main() { int count = 0;\nfor (long a = 0; a < 3; a++) for (long b = 0; b < 3; b++) for (long c = 0; c < 3; c++) for (int failAt = 0; failAt < 16; failAt++) {\n");
    for index in 0..bodies.len() {
        code.push_str(&format!("{{ string x = Run(Raw{index}, a, b, c, failAt), y = Run(Late{index}, a, b, c, failAt); if (x != y) throw new Exception(\"case {index} \" + a + b + c + \" fail \" + failAt + \"\\n\" + x + \"\\n\" + y); count++; }}\n"));
    }
    code.push_str("}\nConsole.WriteLine(count + \" raw/late-control executions matched (results, event order, injected faults, NaN comparisons).\"); } }\n");
    std::fs::write(directory.join("Check.cs"), code).unwrap();
    eprintln!("{rewritten} of {} exported cases were rewritten", bodies.len());
}

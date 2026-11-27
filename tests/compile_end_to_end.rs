//! End-to-end integration tests for the C# -> Roslyn IL -> v0x6F SC compiler.
//!
//! Each test compiles real C# source through Roslyn (`csc.dll`) into a v0x6F `.t59` payload,
//! verifies the payload through `Program::parse`, `Metadata::parse`, `sc-decompiler`
//! (raw, readable, and `--source` views with 0 unresolved sites), and `stack_depth`
//! (0 stack-balance violations), and then executes the compiled bytecode in `Vm` to assert
//! exact runtime semantics.

use std::path::PathBuf;
use std::process::Command;
use std::sync::Arc;

use scout::compile::vm::{verify_program, Vm};
use scout::compile::{compile_cs_source, CompileOptions, CompileOutput};
use scout::names::joaat;
use scout::program::Program;

fn compile_and_verify(source: &str, opts: &CompileOptions) -> CompileOutput {
    let out = compile_cs_source(source, opts).expect("compile_cs_source failed");
    let report = verify_program(&out.bytes, &opts.dependencies).expect("verify_program failed");
    assert_eq!(report.raw_unresolved, 0, "raw listing had {} unresolved sites", report.raw_unresolved);
    assert_eq!(
        report.readable_unresolved, 0,
        "readable listing had {} unresolved sites",
        report.readable_unresolved
    );
    out
}

fn find_pc(out: &CompileOutput, suffix: &str) -> u32 {
    let matches: Vec<(&String, &u32)> =
        out.func_pcs.iter().filter(|(k, _)| k.ends_with(suffix)).collect();
    assert_eq!(
        matches.len(),
        1,
        "expected exactly one function ending in `{suffix}`, found {:?} among {:?}",
        matches,
        out.func_pcs.keys().collect::<Vec<_>>()
    );
    *matches[0].1
}

fn make_vm(out: &CompileOutput, deps: Vec<Program>) -> Vm {
    let prog = Program::parse(out.bytes.clone()).expect("Program::parse");
    let mut vm = Vm::new(prog, deps).expect("Vm::new");
    vm.run_startup().expect("run_startup");
    vm
}

#[test]
fn arithmetic_and_conversions_release_and_debug() {
    let src = r#"
using System;
using RageScript;

[ProgramId("ArithTest")]
public static class Arith
{
    public static int IntOps(int a, int b)
    {
        int sum = a + b;
        int diff = a - b;
        int prod = a * b;
        int quot = a / b;
        int rem = a % b;
        int bits = ((a & b) | (a ^ 0x55)) ^ (~b);
        int shifts = (a << 2) + (a >> 1);
        return sum + diff + prod + quot + rem + bits + shifts + (-a);
    }

    public static uint UintOps(uint a, uint b)
    {
        return (a / b) + (a % b) + (a >> 3) + (b << 1);
    }

    public static long LongOps(long a, long b)
    {
        long r = (a + b) * (a - b);
        r ^= (a << 4) - (b >> 2);
        return r + (a / b) + (a % b);
    }

    public static ulong UlongOps(ulong a, ulong b)
    {
        return (a / b) + (a % b) + (a >> 5);
    }

    public static float FloatOps(float a, float b)
    {
        return ((a + b) * (a - b)) / (b + 1.0f) + (-a);
    }

    public static int DoubleCompare(double a, double b)
    {
        int mask = 0;
        if (a == b) mask |= 1;
        if (a != b) mask |= 2;
        if (a < b) mask |= 4;
        if (a <= b) mask |= 8;
        if (a > b) mask |= 16;
        if (a >= b) mask |= 32;
        return mask;
    }

    public static int Conversions(int x)
    {
        sbyte sb = (sbyte)x;
        byte ub = (byte)x;
        short sh = (short)x;
        ushort ush = (ushort)x;
        long lg = (long)x * 100000L;
        float f = (float)x + 0.75f;
        double d = (double)f * 2.0;
        int back = (int)d + sb + ub + sh + ush + (int)(lg / 100000L);
        return back;
    }

    public static int SubWordWrap(int v)
    {
        byte b = (byte)(v + 300);
        sbyte s = (sbyte)(v - 200);
        char c = (char)(65 + (v & 7));
        bool flag = (v > 0);
        return b + s + (int)c + (flag ? 10 : 0);
    }
}
"#;

    for optimize in [true, false] {
        let opts = CompileOptions { optimize, ..CompileOptions::standard() };
        let out = compile_and_verify(src, &opts);
        assert_eq!(out.identifier, joaat(b"ArithTest"));
        let mut vm = make_vm(&out, vec![]);

        let a: i32 = 17;
        let b: i32 = 5;
        let expected_int = (a + b)
            + (a - b)
            + (a * b)
            + (a / b)
            + (a % b)
            + (((a & b) | (a ^ 0x55)) ^ (!b))
            + ((a << 2) + (a >> 1))
            + (-a);
        let res = vm.call_pc(0, find_pc(&out, ".IntOps"), &[a as u32 as u64, b as u32 as u64]).unwrap();
        assert_eq!(res[0] as u32 as i32, expected_int, "IntOps (optimize={optimize})");

        let ua: u32 = 0xFFFF_FF00;
        let ub: u32 = 7;
        let expected_uint = (ua / ub).wrapping_add(ua % ub).wrapping_add(ua >> 3).wrapping_add(ub << 1);
        let res = vm.call_pc(0, find_pc(&out, ".UintOps"), &[ua as u64, ub as u64]).unwrap();
        assert_eq!(res[0] as u32, expected_uint, "UintOps (optimize={optimize})");

        let la: i64 = 123_456_789_012;
        let lb: i64 = -9_876_543;
        let expected_long = ((la.wrapping_add(lb)).wrapping_mul(la.wrapping_sub(lb))
            ^ ((la << 4).wrapping_sub(lb >> 2)))
            .wrapping_add(la / lb)
            .wrapping_add(la % lb);
        let res = vm.call_pc(0, find_pc(&out, ".LongOps"), &[la as u64, lb as u64]).unwrap();
        assert_eq!(res[0] as i64, expected_long, "LongOps (optimize={optimize})");

        let ula: u64 = 0xF000_0000_0000_1234;
        let ulb: u64 = 13;
        let expected_ulong = (ula / ulb).wrapping_add(ula % ulb).wrapping_add(ula >> 5);
        let res = vm.call_pc(0, find_pc(&out, ".UlongOps"), &[ula, ulb]).unwrap();
        assert_eq!(res[0], expected_ulong, "UlongOps (optimize={optimize})");

        let fa: f32 = 3.5;
        let fb: f32 = 1.5;
        let expected_f = ((fa + fb) * (fa - fb)) / (fb + 1.0) + (-fa);
        let res =
            vm.call_pc(0, find_pc(&out, ".FloatOps"), &[fa.to_bits() as u64, fb.to_bits() as u64]).unwrap();
        let got_f = f32::from_bits(res[0] as u32);
        assert!((got_f - expected_f).abs() < 1e-5, "FloatOps: got {got_f}, expected {expected_f}");

        // DoubleCompare tests the f64 == / != quirk (0xA8 is !=, so beq uses 0xCC + 0xA2).
        let d_eq = vm
            .call_pc(0, find_pc(&out, ".DoubleCompare"), &[2.5f64.to_bits(), 2.5f64.to_bits()])
            .unwrap()[0] as i32;
        assert_eq!(d_eq, 1 | 8 | 32, "DoubleCompare equal (optimize={optimize})");

        let d_lt = vm
            .call_pc(0, find_pc(&out, ".DoubleCompare"), &[1.25f64.to_bits(), 2.5f64.to_bits()])
            .unwrap()[0] as i32;
        assert_eq!(d_lt, 2 | 4 | 8, "DoubleCompare less (optimize={optimize})");

        let d_gt = vm
            .call_pc(0, find_pc(&out, ".DoubleCompare"), &[5.0f64.to_bits(), 2.5f64.to_bits()])
            .unwrap()[0] as i32;
        assert_eq!(d_gt, 2 | 16 | 32, "DoubleCompare greater (optimize={optimize})");

        let x: i32 = -42;
        let expected_conv = (((x as f32 + 0.75f32) as f64 * 2.0) as i32)
            + (x as i8 as i32)
            + (x as u8 as i32)
            + (x as i16 as i32)
            + (x as u16 as i32)
            + ((x as i64 * 100000) / 100000) as i32;
        let res = vm.call_pc(0, find_pc(&out, ".Conversions"), &[x as u32 as u64]).unwrap();
        assert_eq!(res[0] as u32 as i32, expected_conv, "Conversions (optimize={optimize})");

        let res = vm.call_pc(0, find_pc(&out, ".SubWordWrap"), &[3]).unwrap();
        let expected_wrap = ((3 + 300) as u8 as i32) + ((3 - 200) as i8 as i32) + (65 + 3) + 10;
        assert_eq!(res[0] as u32 as i32, expected_wrap, "SubWordWrap (optimize={optimize})");
    }
}

#[test]
fn control_flow_loops_switch_and_recursion() {
    let src = r#"
using RageScript;

public static class ControlFlow
{
    public static int DenseSwitch(int x)
    {
        switch (x)
        {
            case 0: return 100;
            case 1: return 200;
            case 2: return 300;
            case 3: return 400;
            case 4: return 500;
            case 5: return 600;
            default: return -1;
        }
    }

    public static int ShiftedSwitch(int x)
    {
        switch (x)
        {
            case 10: return 1;
            case 11: return 2;
            case 12: return 4;
            case 13: return 8;
            case 14: return 16;
            default: return 99;
        }
    }

    public static int Loops(int n)
    {
        int total = 0;
        for (int i = 1; i <= n; i++)
        {
            if ((i & 1) == 0) continue;
            total += i;
        }
        int k = n;
        while (k > 0)
        {
            total += k;
            k -= 2;
            if (total > 1000) break;
        }
        int d = 0;
        do {
            d++;
        } while (d < 3);
        return total + d;
    }

    public static int Fib(int n)
    {
        if (n <= 1) return n;
        return Fib(n - 1) + Fib(n - 2);
    }

    public static int ShortCircuit(int a, int b)
    {
        int side = 0;
        if (a > 0 && (++side > 0) && b > 0)
        {
            return side * 10 + (a > b ? a : b);
        }
        if (a < 0 || (++side > 10))
        {
            return -side;
        }
        return side;
    }
}
"#;

    for optimize in [true, false] {
        let out = compile_and_verify(src, &CompileOptions { optimize, ..CompileOptions::standard() });
        // Verify DenseSwitch actually emitted opcode 0x09E (SWITCH)!
        let prog = Program::parse(out.bytes.clone()).unwrap();
        let has_switch = prog.instructions().unwrap().iter().any(|i| i.opcode == 0x09e);
        assert!(has_switch, "expected SWITCH opcode 0x09E in DenseSwitch (optimize={optimize})");

        let mut vm = make_vm(&out, vec![]);
        for (k, exp) in [(0, 100), (3, 400), (5, 600), (6, -1), (-1, -1)] {
            let r = vm.call_pc(0, find_pc(&out, ".DenseSwitch"), &[k as u32 as u64]).unwrap()[0] as i32;
            assert_eq!(r, exp, "DenseSwitch({k})");
        }
        for (k, exp) in [(9, 99), (10, 1), (12, 4), (14, 16), (15, 99)] {
            let r = vm.call_pc(0, find_pc(&out, ".ShiftedSwitch"), &[k as u32 as u64]).unwrap()[0] as i32;
            assert_eq!(r, exp, "ShiftedSwitch({k})");
        }
        // Loops(6): odds 1+3+5=9, while k=6,4,2 => +12 = 21, do-while => +3 = 24
        assert_eq!(vm.call_pc(0, find_pc(&out, ".Loops"), &[6]).unwrap()[0] as i32, 24);
        assert_eq!(vm.call_pc(0, find_pc(&out, ".Fib"), &[10]).unwrap()[0] as i32, 55);
        assert_eq!(vm.call_pc(0, find_pc(&out, ".ShortCircuit"), &[5, 9]).unwrap()[0] as i32, 19);
        assert_eq!(vm.call_pc(0, find_pc(&out, ".ShortCircuit"), &[0, 9]).unwrap()[0] as i32, 1);
        assert_eq!(vm.call_pc(0, find_pc(&out, ".ShortCircuit"), &[(-1i32) as u32 as u64, 9]).unwrap()[0] as i32, 0);
    }
}

#[test]
fn classes_inheritance_virtuals_interfaces_and_casts() {
    let src = r#"
using RageScript;

public interface IScoreable
{
    int Score(int mult);
}

public interface IBonus
{
    int Bonus();
}

public abstract class Entity : IScoreable
{
    public int BaseValue;
    public byte Tag;

    protected Entity(int v, byte tag)
    {
        BaseValue = v;
        Tag = tag;
    }

    public abstract int Compute();

    public virtual int Score(int mult)
    {
        return Compute() * mult + Tag;
    }
}

public class Player : Entity, IBonus
{
    public int Extra;

    public Player(int v, int extra) : base(v, 3)
    {
        Extra = extra;
    }

    public override int Compute() => BaseValue + Extra;

    public int Bonus() => Extra * 2;
}

public class Boss : Player
{
    public int Phase;

    public Boss(int v, int extra, int phase) : base(v, extra)
    {
        Phase = phase;
    }

    public override int Compute() => base.Compute() * Phase;

    public override int Score(int mult) => base.Score(mult) + 100;
}

public static class OopTests
{
    private static int EvalInterface(IScoreable s, int m) => s.Score(m);
    private static int EvalBonus(IBonus b) => b.Bonus();

    public static int RunAll()
    {
        Entity p = new Player(10, 5);      // Compute=15, Score(2)=15*2+3=33
        Entity b = new Boss(10, 5, 3);     // Compute=45, Score(2)=45*2+3+100=193
        int s1 = p.Score(2);
        int s2 = b.Score(2);
        int s3 = EvalInterface(p, 2);
        int s4 = EvalInterface(b, 2);

        int bonus = 0;
        if (b is IBonus ib)
            bonus += EvalBonus(ib);        // 10

        Boss asBossFail = p as Boss;
        Boss asBossOk = b as Boss;
        int casts = (asBossFail == null ? 1 : 0) + (asBossOk != null ? asBossOk.Phase : 0); // 1 + 3 = 4
        int isChecks = (b is Entity ? 10 : 0) + (b is Player ? 20 : 0) + (p is Boss ? 40 : 0); // 30

        return s1 + s2 + s3 + s4 + bonus + casts + isChecks;
        // 33 + 193 + 33 + 193 + 10 + 4 + 30 = 496
    }
}
"#;

    let out = compile_and_verify(src, &CompileOptions::standard());
    let mut vm = make_vm(&out, vec![]);
    let res = vm.call_pc(0, find_pc(&out, ".RunAll"), &[]).unwrap()[0] as i32;
    assert_eq!(res, 496);
}

#[test]
fn structs_byref_boxing_and_constrained_interfaces() {
    // Part 1: structs by value, multi-slot structs, Vector3, ref/out, boxing/unboxing —
    // must verify with 0 unresolved sites in both raw & readable decompiler listings.
    let plain_src = r#"
using RageScript;

public struct Triple
{
    public int A;
    public int B;
    public long C;

    public Triple(int a, int b, long c)
    {
        A = a;
        B = b;
        C = c;
    }

    public int Sum() => A + B + (int)C;

    public void Bump(int d)
    {
        A += d;
        C += d;
    }
}

public static class StructTests
{
    private static Triple Make(int x) => new Triple(x, x + 1, x + 2);

    private static int ReadByValue(Triple t) => t.A + t.B + (int)t.C;

    private static void SwapAndOut(ref int x, ref int y, out int sum)
    {
        int tmp = x;
        x = y;
        y = tmp;
        sum = x + y;
    }

    private static void MutateStruct(ref Triple t, int delta)
    {
        t.Bump(delta);
    }

    public static int RunStructs()
    {
        Triple t = Make(3);                    // (3, 4, 5)
        int v1 = ReadByValue(t);               // 12
        int v2 = t.Sum();                      // 12
        MutateStruct(ref t, 2);                // (5, 4, 7)
        int v3 = t.Sum();                      // 16

        // Vector3 (16-byte struct)
        Vector3 v = new Vector3(1.0f, 2.0f, 3.0f);
        int vecSum = (int)(v.X + v.Y + v.Z);   // 6

        // ref / out parameters
        int a = 10, b = 25;
        SwapAndOut(ref a, ref b, out int abSum);
        // a=25, b=10, abSum=35

        // Boxing & unboxing primitive + struct
        object boxedInt = 77;
        int unboxedInt = (int)boxedInt;        // 77

        object boxedTriple = t;
        Triple unboxedTriple = (Triple)boxedTriple;
        int unboxedSum = unboxedTriple.Sum();  // 16

        return v1 + v2 + v3 + vecSum + a + b + abSum + unboxedInt + unboxedSum;
        // 12 + 12 + 16 + 6 + 25 + 10 + 35 + 77 + 16 = 209
    }
}
"#;

    let out = compile_and_verify(plain_src, &CompileOptions::standard());
    let mut vm = make_vm(&out, vec![]);
    let res = vm.call_pc(0, find_pc(&out, ".RunStructs"), &[]).unwrap()[0] as i32;
    assert_eq!(res, 209);

    // Part 2: struct implementing an interface — exercises bit-40 (`0x100_0000_0000`) value-type
    // unboxing thunk in vtable (`game.exe` 03DE5D4A). `RoleIndex::virtual_signature`
    // intentionally leaves flagged bit-40 virtual targets unresolved without a `virtual-signatures.tsv`
    // entry, while `stack_depth` still reports 0 violations and `Vm` executes bit-40 unboxing.
    let iface_src = r#"
using RageScript;

public interface IMeasurable
{
    int Measure();
}

public struct BoxedTriple : IMeasurable
{
    public int A;
    public int B;
    public long C;

    public BoxedTriple(int a, int b, long c) { A = a; B = b; C = c; }
    public int Measure() => A * 100 + B * 10 + (int)C;
}

public static class StructInterfaceTests
{
    private static int CallInterface(IMeasurable m) => m.Measure();

    public static int RunStructInterface()
    {
        BoxedTriple t = new BoxedTriple(5, 4, 7);
        IMeasurable im = t;
        return CallInterface(im);              // 5*100 + 4*10 + 7 = 547
    }
}
"#;

    let out2 = compile_cs_source(iface_src, &CompileOptions::standard()).expect("compile struct interface");
    let rep2 = verify_program(&out2.bytes, &[]).expect("verify_program (0 balance violations)");
    assert_eq!(rep2.raw_unresolved, 1, "expected only the flagged bit-40 interface site to remain unresolved");

    // Verify bit 40 (`flags == 1`) is set on BoxedTriple's interface method handle.
    let prog2 = Program::parse(out2.bytes.clone()).unwrap();
    let meta2 = scout::roles::Metadata::parse(&prog2).unwrap();
    let triple_ty = meta2
        .types
        .iter()
        .find(|t| t.name_hash32 == joaat(b"BoxedTriple"))
        .expect("BoxedTriple metadata");
    let measure_pc = find_pc(&out2, "BoxedTriple.Measure");
    let flagged_handle = triple_ty
        .methods
        .iter()
        .find(|mh| mh.target.is_some_and(|t| t.pc == measure_pc))
        .expect("BoxedTriple.Measure in vtable");
    assert_eq!(flagged_handle.flags & 1, 1, "expected bit-40 unboxing thunk flag on struct interface vtable entry");

    let mut vm2 = make_vm(&out2, vec![]);
    let res2 = vm2.call_pc(0, find_pc(&out2, ".RunStructInterface"), &[]).unwrap()[0] as i32;
    assert_eq!(res2, 547);
}

#[test]
fn enums_arrays_and_static_initializers() {
    let src = r#"
using System;
using RageScript;

public enum Mode : byte
{
    Idle = 0,
    Walk = 1,
    Run = 2,
    Sprint = 3,
}

[Flags]
public enum Perms : ushort
{
    None = 0,
    Read = 1,
    Write = 2,
    Exec = 4,
}

public class Item
{
    public int Value;
    public Item(int v) { Value = v; }
}

public static class ArrayEnumTests
{
    private static int ModeWeight(Mode m)
    {
        switch (m)
        {
            case Mode.Idle: return 1;
            case Mode.Walk: return 2;
            case Mode.Run: return 4;
            case Mode.Sprint: return 8;
            default: return 0;
        }
    }

    public static int RunArraysAndEnums()
    {
        // Static array initializer -> Roslyn emits FieldRVA + RuntimeHelpers.InitializeArray -> 0x17C!
        int[] primes = new int[] { 2, 3, 5, 7, 11, 13, 17, 19 };
        int psum = 0;
        for (int i = 0; i < primes.Length; i++)
            psum += primes[i]; // 77

        // Reference array
        Item[] items = new Item[3];
        items[0] = new Item(10);
        items[1] = new Item(20);
        items[2] = new Item(30);
        int isum = 0;
        foreach (Item it in items)
            isum += it.Value; // 60

        // Multi-slot value-type array (Vector3 = 16 bytes)
        Vector3[] pts = new Vector3[3];
        pts[0] = new Vector3(1.0f, 2.0f, 3.0f);
        pts[1] = new Vector3(4.0f, 5.0f, 6.0f);
        pts[2] = new Vector3(7.0f, 8.0f, 9.0f);
        float vsum = 0.0f;
        for (int i = 0; i < pts.Length; i++)
            vsum += pts[i].X + pts[i].Y + pts[i].Z; // 45

        // Enums
        Perms p = Perms.Read | Perms.Exec;
        int e = ModeWeight(Mode.Sprint) + ((p & Perms.Exec) != 0 ? 100 : 0) + (int)p; // 8 + 100 + 5 = 113

        return psum + isum + (int)vsum + e; // 77 + 60 + 45 + 113 = 295
    }
}
"#;

    let out = compile_and_verify(src, &CompileOptions::standard());
    // Verify 0x17C (ARRAY_INIT) was emitted for `primes`!
    let prog = Program::parse(out.bytes.clone()).unwrap();
    let has_init_array = prog.instructions().unwrap().iter().any(|i| i.opcode == 0x17c);
    assert!(has_init_array, "expected ARRAY_INIT opcode 0x17C for static int[] initializer");

    let mut vm = make_vm(&out, vec![]);
    let res = vm.call_pc(0, find_pc(&out, ".RunArraysAndEnums"), &[]).unwrap()[0] as i32;
    assert_eq!(res, 295);
}

#[test]
fn strings_hashstring_globals_statics_and_multiple_cctors() {
    let src = r#"
using RageScript;

public static class ConfigA
{
    public static int Seed = 40;
    [ProgramStatic]
    public static int LocalCounter = 7;
}

public static class ConfigB
{
    public static int Offset = 2;
    public static string Greeting = "hello";
}

public static class GlobalStringTests
{
    public static uint FoldedHash() => HashString.Joaat("combat");

    public static string BuildMessage()
    {
        string a = ConfigB.Greeting;
        string b = " world";
        return a + b;
    }

    public static int RunGlobalsAndStrings()
    {
        ConfigA.LocalCounter += 3; // 10
        ConfigA.Seed += ConfigB.Offset; // 42
        string s = BuildMessage();
        int eq = (s == "hello world" ? 100 : 0) + (s != "other" ? 10 : 0);
        return ConfigA.Seed + ConfigA.LocalCounter + s.Length + eq;
        // 42 + 10 + 11 + 110 = 173
    }
}
"#;

    let out = compile_and_verify(src, &CompileOptions::standard());
    assert!(out.main_pc.is_some(), "expected synthetic __Startup main_pc for multiple .cctors");

    let mut vm = make_vm(&out, vec![]);
    let hash = vm.call_pc(0, find_pc(&out, ".FoldedHash"), &[]).unwrap()[0] as u32;
    assert_eq!(hash, joaat(b"combat"));
    assert_eq!(hash, 0x5777_9727);

    let msg_handle = vm.call_pc(0, find_pc(&out, ".BuildMessage"), &[]).unwrap()[0];
    assert_eq!(vm.read_string(msg_handle), "hello world");

    let res = vm.call_pc(0, find_pc(&out, ".RunGlobalsAndStrings"), &[]).unwrap()[0] as i32;
    assert_eq!(res, 173);
}

#[test]
fn delegates_lambdas_and_capturing_closures() {
    let src = r#"
using System;
using RageScript;

public class Adder
{
    private int _bias;
    public Adder(int bias) { _bias = bias; }
    public int Add(int x) => x + _bias;
}

public static class DelegateTests
{
    private static int DoubleIt(int x) => x * 2;

    private static int Apply(Func<int, int> fn, int value) => fn(value);

    private static int ApplyTwice(Func<int, int> fn, int value) => fn(fn(value));

    public static int RunDelegates()
    {
        // Static method delegate
        Func<int, int> dStatic = DoubleIt;
        int r1 = Apply(dStatic, 7);                     // 14

        // Instance method delegate
        Adder adder = new Adder(5);
        Func<int, int> dInst = adder.Add;
        int r2 = ApplyTwice(dInst, 10);                 // 20

        // Non-capturing lambda (Roslyn generates <>c singleton + .cctor)
        int r3 = Apply(x => x * 3 + 1, 6);              // 19

        // Capturing closure with mutable local (Roslyn generates <>c__DisplayClass)
        int acc = 100;
        Func<int, int> bump = delta => {
            acc += delta;
            return acc;
        };
        int r4 = bump(5);                               // 105
        int r5 = Apply(bump, 15);                       // 120

        return r1 + r2 + r3 + r4 + r5 + acc;
        // 14 + 20 + 19 + 105 + 120 + 120 = 398
    }
}
"#;

    let out = compile_and_verify(src, &CompileOptions::standard());
    let mut vm = make_vm(&out, vec![]);
    let res = vm.call_pc(0, find_pc(&out, ".RunDelegates"), &[]).unwrap()[0] as i32;
    assert_eq!(res, 398);
}

#[test]
fn natives_and_vm_intrinsics() {
    let src = r#"
using System;
using RageScript;

public static class NativeBindings
{
    [Native(0x01234560)]
    public static extern int AddViaNative(int a, int b);

    // Known wrapper from Symbols::default() seed: 0x49FBF18A3B499F38 -> RVA 0x044CB870
    [NativeHash(0x49FBF18A3B499F38UL)]
    public static extern int SeededNative(int x);
}

public static class IntrinsicTests
{
    public static int RunNativesAndMath()
    {
        int n1 = NativeBindings.AddViaNative(19, 23);     // 42
        int n2 = NativeBindings.SeededNative(5);          // 50

        float s = VmMath.Sqrt(81.0f);                     // 9
        float m = MathF.Sqrt(16.0f);                      // 4
        float c = VmMath.Clamp(15.0f, 0.0f, 10.0f);       // 10
        float l = VmMath.Lerp(10.0f, 20.0f, 0.5f);        // 15
        int ia = VmMath.Abs(-7) + Math.Abs(-3);           // 10

        Vector4 a = VmMath.Splat(2.0f);                   // (2,2,2,2)
        Vector4 b = new Vector4(1.0f, 2.0f, 3.0f, 4.0f);
        Vector4 sum = VmMath.Add(a, b);                   // (3,4,5,6)
        float dot4 = VmMath.Dot(a, sum);                  // 6+8+10+12 = 36

        Vector3 u = VmMath.Vec3(1.0f, 2.0f, 3.0f);
        Vector3 v = VmMath.Vec3(4.0f, 5.0f, 6.0f);
        float dot3 = VmMath.Dot3(u, v);                   // 4+10+18 = 32

        return n1 + n2 + (int)(s + m + c + l + dot4 + dot3) + ia;
        // 42 + 50 + (9 + 4 + 10 + 15 + 36 + 32) + 10 = 92 + 106 + 10 = 208
    }
}
"#;

    let out = compile_and_verify(src, &CompileOptions::standard());
    let mut vm = make_vm(&out, vec![]);
    vm.register_native(
        0x0123_4560,
        Box::new(|_vm, args| Ok(vec![(args[0] as u32).wrapping_add(args[1] as u32) as u64])),
    );
    vm.register_native(0x044C_B870, Box::new(|_vm, args| Ok(vec![(args[0] as u32 * 10) as u64])));

    let res = vm.call_pc(0, find_pc(&out, ".RunNativesAndMath"), &[]).unwrap()[0] as i32;
    assert_eq!(res, 208);
}

#[test]
fn cross_script_imports_and_subclassing() {
    // 1. Compile Script A (library with a base class and an exported helper).
    let lib_src = r#"
using RageScript;

[ProgramId("SharedLib")]
public class BaseWidget
{
    public int BaseId;

    public BaseWidget(int id)
    {
        BaseId = id;
    }

    public virtual int Compute(int x)
    {
        return BaseId + x;
    }

    public int EvaluateViaBase(int x)
    {
        return Compute(x) * 2;
    }
}

public static class LibHelper
{
    [ScriptExport("Triple")]
    public static int Triple(int x) => x * 3;
}
"#;

    let lib_out = compile_and_verify(lib_src, &CompileOptions::standard());
    let lib_id = lib_out.identifier;
    assert_eq!(lib_id, joaat(b"SharedLib"));
    let lib_prog = Arc::new(Program::parse(lib_out.bytes.clone()).unwrap());
    let lib_meta = scout::roles::Metadata::parse(&lib_prog).unwrap();

    // Find BaseWidget's local type index and method PCs in the compiled library.
    let base_type_idx = lib_meta
        .types
        .iter()
        .position(|t| t.name_hash32 == joaat(b"BaseWidget"))
        .expect("BaseWidget type in lib") as u32;
    let base_ctor_pc = find_pc(&lib_out, "BaseWidget..ctor");
    let eval_via_base_pc = find_pc(&lib_out, "BaseWidget.EvaluateViaBase");
    let triple_pc = find_pc(&lib_out, "LibHelper.Triple");
    let compute_pc = find_pc(&lib_out, "BaseWidget.Compute");
    let compute_slot = lib_meta.types[base_type_idx as usize]
        .methods
        .iter()
        .position(|mh| mh.target.is_some_and(|t| t.pc == compute_pc))
        .expect("Compute slot in BaseWidget vtable") as u32;

    // 2. Compile Script B importing SharedLib, calling Triple, and subclassing BaseWidget!
    let consumer_src = format!(
        r#"
using RageScript;

[ProgramId("ConsumerScript")]
[ImportedType({lib_id}u, {base_type_idx}u)]
public class ImportedBaseWidget
{{
    public int BaseId;

    [ScriptImport({lib_id}u, {base_ctor_pc}u)]
    public extern void InitBase(int id);

    [ScriptImport({lib_id}u, {eval_via_base_pc}u)]
    public extern int EvaluateViaBase(int x);

    [VirtualSlot({compute_slot}u)]
    public virtual int Compute(int x) => 0;
}}

public class FancyWidget : ImportedBaseWidget
{{
    public int Scale;

    public FancyWidget(int id, int scale)
    {{
        InitBase(id);
        Scale = scale;
    }}

    public override int Compute(int x)
    {{
        return (BaseId + x) * Scale;
    }}
}}

public static class Consumer
{{
    [ScriptImport({lib_id}u, {triple_pc}u)]
    public static extern int CallTriple(int x);

    public static int RunCrossScript()
    {{
        int t = CallTriple(7);                   // 21
        FancyWidget w = new FancyWidget(10, 4);
        // Calls BaseWidget::EvaluateViaBase in SharedLib, which virtually dispatches
        // back into ConsumerScript's FancyWidget::Compute!
        int poly = w.EvaluateViaBase(5);         // ((10 + 5) * 4) * 2 = 120
        return t + poly;                         // 141
    }}
}}
"#
    );

    let consumer_opts = CompileOptions {
        dependencies: vec![Arc::clone(&lib_prog)],
        ..CompileOptions::standard()
    };
    let consumer_out = compile_and_verify(&consumer_src, &consumer_opts);

    let mut vm = make_vm(&consumer_out, vec![Program::parse(lib_out.bytes.clone()).unwrap()]);
    let res = vm.call_pc(0, find_pc(&consumer_out, ".RunCrossScript"), &[]).unwrap()[0] as i32;
    assert_eq!(res, 141);
}

#[test]
fn cli_sc_compile_smoke_test() {
    let bin = PathBuf::from(env!("CARGO_BIN_EXE_sc-compile"));
    let scratch = std::env::temp_dir().join(format!("sc-cli-test-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).unwrap();
    let cs_path = scratch.join("Hello.cs");
    let out_path = scratch.join("Hello.t59");

    std::fs::write(
        &cs_path,
        r#"
using RageScript;

[ProgramId("CliSmoke")]
public static class CliSmoke
{
    [ScriptExport("Add")]
    public static int Add(int a, int b) => a + b;
}
"#,
    )
    .unwrap();

    let status = Command::new(&bin)
        .arg(&cs_path)
        .arg("-o")
        .arg(&out_path)
        .arg("--verify")
        .arg("--disassemble")
        .arg("--decompile")
        .arg("--source-view")
        .output()
        .expect("run sc-compile");

    let stderr = String::from_utf8_lossy(&status.stderr);
    let stdout = String::from_utf8_lossy(&status.stdout);
    assert!(status.status.success(), "sc-compile failed:\nstderr: {stderr}\nstdout: {stdout}");
    assert!(out_path.exists(), "expected output .t59 file");
    assert!(stdout.contains("namespace Script_"), "expected source view output");

    // Verify the written .t59 file executes cleanly in Vm.
    let bytes = std::fs::read(&out_path).unwrap();
    let prog = Program::parse(bytes).unwrap();
    let export_pc = prog.exports[0].pc;
    let mut vm = Vm::new(prog, vec![]).unwrap();
    let sum = vm.call_pc(0, export_pc, &[17, 25]).unwrap()[0] as i32;
    assert_eq!(sum, 42);

    // Also test compiling a precompiled `.dll` directly via `sc-compile`.
    let toolchain = scout::compile::sdk::RoslynToolchain::discover(None).unwrap();
    let dll_bytes = toolchain.compile_cs_to_dll(&[cs_path.clone()], true, true).unwrap();
    let dll_path = scratch.join("Hello.dll");
    let dll_out_path = scratch.join("HelloFromDll.t59");
    std::fs::write(&dll_path, &dll_bytes).unwrap();

    let dll_status = Command::new(&bin)
        .arg(&dll_path)
        .arg("-o")
        .arg(&dll_out_path)
        .arg("--verify")
        .output()
        .expect("run sc-compile on .dll");
    assert!(
        dll_status.status.success(),
        "sc-compile on .dll failed:\nstderr: {}",
        String::from_utf8_lossy(&dll_status.stderr)
    );
    let dll_t59 = std::fs::read(&dll_out_path).unwrap();
    assert_eq!(dll_t59, std::fs::read(&out_path).unwrap(), "compiling .cs vs .dll must produce identical bytes");

    let _ = std::fs::remove_dir_all(&scratch);
}

#[test]
fn explicit_interfaces_nested_ref_structs_and_gc_bitmap() {
    let src = r#"
using RageScript;

public interface ILeft
{
    int Pick();
}

public interface IRight
{
    int Pick();
}

public struct RefHolder
{
    public int Tag;
    public string Label;
}

public class DualImpl : ILeft, IRight
{
    public RefHolder Holder;
    public object Extra;

    public DualImpl(int tag, string label, object extra)
    {
        Holder = new RefHolder { Tag = tag, Label = label };
        Extra = extra;
    }

    int ILeft.Pick() => Holder.Tag + 10;
    int IRight.Pick() => Holder.Tag + 200;
}

public static class EdgeCases
{
    private static int GetLeft(ILeft x) => x.Pick();
    private static int GetRight(IRight x) => x.Pick();

    public static int RunEdgeCases()
    {
        DualImpl d = new DualImpl(5, "ok", null);
        int l = GetLeft(d);                      // 15
        int r = GetRight(d);                     // 205
        string label = d.Holder.Label ?? "fallback";
        int[] arr = new int[] { 1, 2, 3, 4 };
        arr[2] += 10;                            // 13
        return l + r + label.Length + arr[2];    // 15 + 205 + 2 + 13 = 235
    }
}
"#;

    let out = compile_and_verify(src, &CompileOptions::standard());
    // Verify GC bitmap on DualImpl marks both Holder.Label (slot 1) and Extra (slot 2)!
    let prog = Program::parse(out.bytes.clone()).unwrap();
    let meta = scout::roles::Metadata::parse(&prog).unwrap();
    let dual_idx = meta
        .types
        .iter()
        .position(|t| t.name_hash32 == joaat(b"DualImpl"))
        .expect("DualImpl type");
    let type_table_off =
        (u64::from_le_bytes(prog.data()[0x30..0x38].try_into().unwrap()) & 0x0fff_ffff) as usize;
    let gc_word = u64::from_le_bytes(
        prog.data()[type_table_off + dual_idx * 0x88 + 8..type_table_off + dual_idx * 0x88 + 16]
            .try_into()
            .unwrap(),
    );
    // Mixed bitmap tag (low 3 bits == 3), ref bits in bits 12..63:
    // Holder.Tag at +0 (4B), Holder.Label at +8 (slot 1), Extra at +16 (slot 2) => slots 1 and 2 set!
    assert_eq!(gc_word & 7, 3, "expected mixed GC bitmap tag 3, got {gc_word:#x}");
    let mask = gc_word >> 12;
    assert_eq!(mask, (1 << 1) | (1 << 2), "expected GC ref mask for slots 1 & 2, got {mask:#x}");

    let mut vm = make_vm(&out, vec![]);
    let res = vm.call_pc(0, find_pc(&out, ".RunEdgeCases"), &[]).unwrap()[0] as i32;
    assert_eq!(res, 235);
}

#[test]
fn real_game_dependency_and_exe_native_resolution_if_present() {
    let Some(exe_path) = std::env::var_os("SC_TEST_EXE").map(PathBuf::from) else {
        return; // Skip gracefully when SC_TEST_EXE is not set.
    };
    let Some(scripts_dir) = std::env::var_os("SC_TEST_SCRIPTS").map(PathBuf::from) else {
        return; // Skip gracefully when SC_TEST_SCRIPTS is not set.
    };
    let carwash_path =
        scripts_dir.join("pack_story000_story000_script.rpf/6f50e302767e8a04/3b13b8d46be6d6d0.t59");
    if !exe_path.exists() || !carwash_path.exists() {
        return; // Skip gracefully in environments without local game binaries.
    }

    let carwash_prog = Arc::new(scout::driver::load_program(&carwash_path).unwrap());
    // Pick the first real CALL_NATIVE wrapper RVA from CarWash and resolve its 64-bit hash via PeImage.
    let pe = scout::rpf::pe::PeImage::parse(std::fs::read(&exe_path).unwrap()).unwrap();
    let (sample_rva, sample_hash) = carwash_prog
        .instructions()
        .unwrap()
        .iter()
        .filter(|i| i.opcode == scout::op::CALL_NATIVE)
        .find_map(|i| {
            let rva = i.u(0, 4) as u32;
            scout::natives::wrapper_hash(&pe, rva).map(|h| (rva, h))
        })
        .expect("at least one resolvable native in CarWash");

    let carwash_id = carwash_prog.identifier;
    let src = format!(
        r#"
using RageScript;

[ProgramId("RealGameLinkTest")]
[ImportedType({carwash_id}u, 0u)]
public class CarWashStub {{ }}

public static class RealGameTests
{{
    [NativeHash({sample_hash}UL)]
    public static extern void ResolvedNative();

    public static void CallIt(CarWashStub obj)
    {{
        if (obj != null)
            ResolvedNative();
    }}
}}
"#
    );

    let opts = CompileOptions {
        dependencies: vec![Arc::clone(&carwash_prog)],
        exe: Some(exe_path),
        ..CompileOptions::standard()
    };
    let out = compile_and_verify(&src, &opts);
    let prog = Program::parse(out.bytes.clone()).unwrap();
    let emitted_rva = prog
        .instructions()
        .unwrap()
        .iter()
        .find(|i| i.opcode == scout::op::CALL_NATIVE)
        .map(|i| i.u(0, 4) as u32)
        .expect("expected CALL_NATIVE instruction");
    assert_eq!(emitted_rva, sample_rva, "NativeHash should resolve to exact executable wrapper RVA");
    assert!(
        prog.imports.iter().any(|imp| imp.program_id == carwash_id),
        "expected CarWash program_id 0x{carwash_id:08X} in imports table"
    );
}

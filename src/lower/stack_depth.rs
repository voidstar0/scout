//! Return counts of virtual calls proven by operand-stack balance.
//!
//! A virtual call whose return count is unknown is the only instruction of its function with an
//! unknown stack effect: it pops its encoded argument count and pushes `r` slots. Compiled
//! bytecode keeps one static stack height per instruction, so every control-flow join and every
//! function exit gives a linear equation over the unknown `r` values. This module derives those
//! equations from the raw listing, using exactly the height model `stack_lift` applies to the
//! emitted text, and solves them over a whole corpus.
//!
//! A return count is accepted only if an equation with that call identity as its single unknown
//! fixes it, every other equation of the corpus agrees, and all heights stay in range. The
//! generator (`sc-arity`) writes accepted rows to `assets/virtual-signatures.tsv`; translation
//! only ever reads that reviewed table.
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use super::stack_lift::{delta, local_token, tokens};
use crate::virtual_signatures::Key;

const STACK_LIMIT: i64 = crate::op::VM_STACK_SLOTS as i64;
/// Largest return count the instruction encodings of this VM can express for one call.
const MAX_RETURNS: i64 = 255;

/// `constant + Σ coefficient · r(key)`.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Linear {
    pub constant: i64,
    pub terms: BTreeMap<Key, i64>,
}

impl Linear {
    fn constant(value: i64) -> Self {
        Linear { constant: value, terms: BTreeMap::new() }
    }

    fn add(&self, other: &Linear, sign: i64) -> Option<Linear> {
        let mut result = self.clone();
        result.constant = result.constant.checked_add(other.constant.checked_mul(sign)?)?;
        for (key, coefficient) in &other.terms {
            let entry = result.terms.entry(*key).or_default();
            *entry = entry.checked_add(coefficient.checked_mul(sign)?)?;
            if *entry == 0 {
                result.terms.remove(key);
            }
        }
        Some(result)
    }

    /// Value under an assignment, if every unknown of the form is assigned.
    pub fn evaluate(&self, values: &BTreeMap<Key, i64>) -> Option<i64> {
        self.terms.iter().try_fold(self.constant, |sum, (key, coefficient)| {
            sum.checked_add(coefficient.checked_mul(*values.get(key)?)?)
        })
    }
}

/// Why an equation holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Source {
    /// Two control-flow paths reach one instruction.
    Join,
    /// A function exit leaves exactly its returned slots.
    Exit,
    /// A count established outside the balance model (see `Evidence::external`).
    External,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    /// Every reachable line was analyzed.
    Complete,
    /// Some path reaches an instruction with unknown semantics; equations come from the other paths.
    Partial,
    /// The text does not fit the height model (a constant contradiction, an unparsed stack
    /// update, a height out of range). Nothing from this function is used.
    Violation,
}

/// Balance equations of one function. Every `equations` entry must equal zero and every
/// `heights` entry must lie in `0..=16384`.
#[derive(Clone, Debug)]
pub struct Evidence {
    pub status: Status,
    pub equations: Vec<(Linear, Source)>,
    pub heights: BTreeSet<Linear>,
    /// Call identities reached on analyzed paths.
    pub keys: BTreeSet<Key>,
    /// Exit lines checked on analyzed paths (for validating the exit rule on known functions).
    pub exits: usize,
    /// Control-flow joins whose two heights were compared.
    pub joins: usize,
}

impl Evidence {
    /// A count fixed by independent evidence, as the one-unknown equation `r(key) - value = 0`.
    /// The solver treats it like any other equation: a balance equation that contradicts it
    /// rejects the identity instead of being overruled.
    pub fn external(key: Key, value: u64) -> Self {
        Evidence {
            status: Status::Complete,
            equations: vec![(
                Linear { constant: -(value as i64), terms: BTreeMap::from([(key, 1)]) },
                Source::External,
            )],
            heights: BTreeSet::new(),
            keys: BTreeSet::from([key]),
            exits: 0,
            joins: 0,
        }
    }
}

/// Analyze one raw-mode function: the lines from its signature through its closing brace.
/// `unknown` maps the PC of each unresolved virtual-call marker to its identity; any other
/// unresolved marker ends the path that reaches it.
pub fn analyze(lines: &[String], unknown: &HashMap<u32, Key>) -> Evidence {
    let mut evidence = Evidence {
        status: Status::Complete,
        equations: Vec::new(),
        heights: BTreeSet::new(),
        keys: BTreeSet::new(),
        exits: 0,
        joins: 0,
    };
    let violation = |mut evidence: Evidence| {
        evidence.status = Status::Violation;
        evidence.equations.clear();
        evidence.heights.clear();
        evidence
    };
    let labels: HashMap<&str, usize> = lines
        .iter()
        .enumerate()
        .filter_map(|(i, s)| s.trim().strip_suffix(':').filter(|s| s.starts_with("L_")).map(|s| (s, i)))
        .collect();
    let mut heights: Vec<Option<Linear>> = vec![None; lines.len()];
    if lines.is_empty() {
        return evidence;
    }
    heights[0] = Some(Linear::constant(0));
    let mut queue = VecDeque::from([0]);
    while let Some(index) = queue.pop_front() {
        let line = lines[index].trim();
        let before = heights[index].clone().expect("queued lines have a height");
        let effect = if line.starts_with("Unresolved(") {
            match marker_pc(line).and_then(|pc| unknown.get(&pc)) {
                Some(key) => {
                    evidence.keys.insert(*key);
                    Linear { constant: -i64::from(key.arguments), terms: BTreeMap::from([(*key, 1)]) }
                }
                None => {
                    evidence.status = Status::Partial;
                    continue;
                }
            }
        } else {
            match delta(line) {
                Some(value) => Linear::constant(value),
                None => return violation(evidence),
            }
        };
        let Some(after) = before.add(&effect, 1) else { return violation(evidence) };
        if after.terms.is_empty() {
            if !(0..=STACK_LIMIT).contains(&after.constant) {
                return violation(evidence);
            }
        } else {
            evidence.heights.insert(after.clone());
        }
        // Raw exits do not pop a single returned value; multi-slot exits pop before the line.
        let expected = if line == "return;" || line.starts_with("return new VmValues(") {
            Some(0)
        } else if line == "return stack[sp - 1];" {
            Some(1)
        } else {
            None
        };
        if let Some(expected) = expected {
            evidence.exits += 1;
            let Some(equation) = before.add(&Linear::constant(expected), -1) else { return violation(evidence) };
            if equation.terms.is_empty() {
                if equation.constant != 0 {
                    return violation(evidence);
                }
            } else {
                evidence.equations.push((equation, Source::Exit));
            }
        }
        let mut successors = Vec::with_capacity(2);
        let branch = tokens(line).into_iter().find(|r| &line[r.clone()] == "goto" && local_token(line, r));
        if let Some(range) = branch {
            let target = line[range.end..].trim().strip_suffix(';').and_then(|target| labels.get(target));
            match target {
                Some(&target) => successors.push(target),
                None => return violation(evidence),
            }
        }
        if index + 1 < lines.len()
            && !line.starts_with("goto ")
            && !super::stack_lift::begins_with_keyword(line, "return")
            && !line.starts_with("throw ")
        {
            successors.push(index + 1);
        }
        for next in successors {
            match &heights[next] {
                Some(known) if *known == after => evidence.joins += 1,
                Some(known) => {
                    evidence.joins += 1;
                    let Some(equation) = known.add(&after, -1) else { return violation(evidence) };
                    if equation.terms.is_empty() {
                        return violation(evidence);
                    }
                    evidence.equations.push((equation, Source::Join));
                }
                None => {
                    heights[next] = Some(after.clone());
                    queue.push_back(next);
                }
            }
        }
    }
    evidence
}

fn marker_pc(line: &str) -> Option<u32> {
    let digits = line.strip_prefix("Unresolved(0x")?.split_once('U')?.0;
    u32::from_str_radix(digits, 16).ok()
}

/// Split a raw listing into `(entry PC, lines from the signature through the closing brace)`.
pub fn functions(listing: &str) -> Vec<(u32, Vec<String>)> {
    let mut result = Vec::new();
    let mut lines = listing.lines();
    while let Some(line) = lines.next() {
        let Some(pc) = line
            .strip_prefix("    [VmFunction(0x")
            .and_then(|rest| rest.strip_suffix(")]"))
            .and_then(|digits| u32::from_str_radix(digits, 16).ok())
        else {
            continue;
        };
        let mut body = Vec::new();
        for line in lines.by_ref() {
            body.push(line.to_owned());
            if line == "    }" {
                break;
            }
        }
        result.push((pc, body));
    }
    result
}

/// Evidence for one accepted return count.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Proof {
    pub returns: u64,
    /// Equations that fix this count by themselves: the identity is the only unknown, or every
    /// unknown has the same sign and the equation is homogeneous (counts cannot be negative).
    pub direct_equations: usize,
    /// Distinct functions contributing such an equation.
    pub direct_functions: usize,
    /// Of those equations, how many are function exits.
    pub direct_exits: usize,
    /// Every equation containing this identity (all of them hold); each would fail for any
    /// other count of this identity, given the other accepted counts.
    pub supporting_equations: usize,
    /// Distinct functions contributing a supporting equation.
    pub supporting_functions: usize,
    /// Functions containing the call in which every unknown is accepted and every equation and
    /// height bound holds.
    pub verified_functions: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rejection {
    /// Two equations demand different counts, or an equation is unsatisfiable.
    Conflict,
    /// No equation has this identity as its only unknown, even after substitution.
    Undetermined,
}

#[derive(Clone, Debug, Default)]
pub struct Solution {
    pub proven: BTreeMap<Key, Proof>,
    pub rejected: BTreeMap<Key, Rejection>,
}

/// Solve the equations of a corpus. Each element is one function's evidence.
///
/// Any contradiction rejects every identity of the equation it appears in together with every
/// identity those values were derived through, and the solve restarts without them, so an
/// accepted count never rests on a rejected one.
pub fn solve<'a>(corpus: impl IntoIterator<Item = &'a Evidence> + Clone) -> Solution {
    let usable = || corpus.clone().into_iter().filter(|evidence| evidence.status != Status::Violation);
    let mut all_keys = BTreeSet::new();
    for evidence in corpus.clone() {
        all_keys.extend(evidence.keys.iter().copied());
    }
    let mut conflicted: BTreeSet<Key> = BTreeSet::new();
    'restart: loop {
        let mut values: BTreeMap<Key, i64> = BTreeMap::new();
        // Identities whose equations an accepted value was derived through. A contradiction
        // rejects all of them: any one of the premises may be the faulty one.
        let mut premises: BTreeMap<Key, BTreeSet<Key>> = BTreeMap::new();
        let reject = |conflicted: &mut BTreeSet<Key>, premises: &BTreeMap<Key, BTreeSet<Key>>, equation: &Linear| {
            for key in equation.terms.keys() {
                conflicted.insert(*key);
                conflicted.extend(premises.get(key).into_iter().flatten().copied());
            }
        };
        // Propagate to a fixed point: an equation with one open unknown fixes it; a homogeneous
        // equation whose open unknowns share a sign forces them all to zero.
        loop {
            let mut changed = false;
            for evidence in usable() {
                for (equation, _) in &evidence.equations {
                    if equation.terms.keys().any(|key| conflicted.contains(key)) {
                        continue;
                    }
                    let open: Vec<Key> =
                        equation.terms.keys().filter(|key| !values.contains_key(key)).copied().collect();
                    let known = equation
                        .terms
                        .iter()
                        .filter_map(|(key, coefficient)| Some((coefficient, values.get(key)?)))
                        .try_fold(equation.constant, |sum, (coefficient, value)| {
                            sum.checked_add(coefficient.checked_mul(*value)?)
                        });
                    let Some(known) = known else {
                        reject(&mut conflicted, &premises, equation);
                        continue 'restart;
                    };
                    let forced = match open.as_slice() {
                        [] => {
                            if known != 0 {
                                reject(&mut conflicted, &premises, equation);
                                continue 'restart;
                            }
                            None
                        }
                        [key] => {
                            let coefficient = equation.terms[key];
                            let value = -known / coefficient;
                            if -known % coefficient != 0 || !(0..=MAX_RETURNS).contains(&value) {
                                reject(&mut conflicted, &premises, equation);
                                continue 'restart;
                            }
                            Some(value)
                        }
                        open if known == 0 && same_sign(open.iter().map(|key| equation.terms[key])) => Some(0),
                        _ => None,
                    };
                    if let Some(value) = forced {
                        let mut through: BTreeSet<Key> = equation.terms.keys().copied().collect();
                        for key in equation.terms.keys() {
                            through.extend(premises.get(key).into_iter().flatten().copied());
                        }
                        for key in open {
                            values.insert(key, value);
                            premises.insert(key, through.clone());
                        }
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        // Verification pass over the complete assignment: every closed equation holds (checked
        // above on the final iteration), so count what supports each accepted count.
        let mut proofs: BTreeMap<Key, Proof> =
            values.iter().map(|(key, value)| (*key, Proof { returns: *value as u64, ..Proof::default() })).collect();
        for evidence in usable() {
            if evidence.keys.iter().any(|key| conflicted.contains(key)) {
                continue;
            }
            let mut direct_in_function = BTreeSet::new();
            let mut supported_in_function = BTreeSet::new();
            for (equation, source) in &evidence.equations {
                if !equation.terms.keys().all(|key| values.contains_key(key)) {
                    continue;
                }
                let direct =
                    equation.terms.len() == 1 || equation.constant == 0 && same_sign(equation.terms.values().copied());
                for key in equation.terms.keys() {
                    let proof = proofs.get_mut(key).expect("closed equations have proofs");
                    proof.supporting_equations += 1;
                    supported_in_function.insert(*key);
                    if direct {
                        proof.direct_equations += 1;
                        proof.direct_exits += usize::from(*source == Source::Exit);
                        direct_in_function.insert(*key);
                    }
                }
            }
            for key in direct_in_function {
                proofs.get_mut(&key).unwrap().direct_functions += 1;
            }
            for key in supported_in_function {
                proofs.get_mut(&key).unwrap().supporting_functions += 1;
            }
            let mut complete = evidence.keys.iter().all(|key| values.contains_key(key));
            for height in &evidence.heights {
                match height.evaluate(&values) {
                    Some(value) if !(0..=STACK_LIMIT).contains(&value) => {
                        reject(&mut conflicted, &premises, height);
                        continue 'restart;
                    }
                    Some(_) => {}
                    None => complete = false,
                }
            }
            if complete && evidence.status == Status::Complete {
                for key in &evidence.keys {
                    proofs.get_mut(key).expect("complete functions have proofs").verified_functions += 1;
                }
            }
        }
        let mut rejected: BTreeMap<Key, Rejection> = conflicted.iter().map(|key| (*key, Rejection::Conflict)).collect();
        for key in &all_keys {
            if !proofs.contains_key(key) && !conflicted.contains(key) {
                rejected.insert(*key, Rejection::Undetermined);
            }
        }
        return Solution { proven: proofs, rejected };
    }
}

fn same_sign(mut coefficients: impl Iterator<Item = i64>) -> bool {
    let Some(first) = coefficients.next() else { return false };
    first != 0 && coefficients.all(|coefficient| coefficient != 0 && (coefficient > 0) == (first > 0))
}

#[cfg(test)]
mod tests {
    use super::*;

    const A: Key = Key { type_hash: 0xA, slot: 1, arguments: 2 };
    const B: Key = Key { type_hash: 0xB, slot: 7, arguments: 1 };
    const C: Key = Key { type_hash: 0xC, slot: 0, arguments: 3 };

    fn lines(text: &str) -> Vec<String> {
        text.lines().map(str::to_owned).collect()
    }

    fn marker(pc: u32) -> String {
        format!("Unresolved(0x{pc:06X}U, 0x088U, \"\", \"sub_3DE5C04 virtual\");")
    }

    /// `push × pushes; call; <tail>` with the call at PC 0x10.
    fn function(pushes: usize, tail: &str) -> Vec<String> {
        let mut text =
            String::from("public static VmValue f()\n{\nVmValue[] stack = new VmValue[16384];\nint sp = 0;\n");
        for _ in 0..pushes {
            text.push_str("stack[sp++] = 1;\n");
        }
        text.push_str(&marker(0x10));
        text.push('\n');
        text.push_str(tail);
        lines(&text)
    }

    fn unknown(entries: &[(u32, Key)]) -> HashMap<u32, Key> {
        entries.iter().copied().collect()
    }

    #[test]
    fn exit_of_a_value_function_fixes_the_return_count() {
        let evidence = analyze(&function(2, "return stack[sp - 1];\n}"), &unknown(&[(0x10, A)]));
        assert_eq!(evidence.status, Status::Complete);
        assert_eq!(evidence.equations.len(), 1);
        let solution = solve([&evidence]);
        assert_eq!(solution.proven[&A].returns, 1);
        assert_eq!(solution.proven[&A].direct_exits, 1);
        assert_eq!(solution.proven[&A].verified_functions, 1);
        // A void exit after a pop of the result gives the same count through `sp -= 1`.
        let evidence = analyze(&function(2, "sp -= 1;\nreturn;\n}"), &unknown(&[(0x10, A)]));
        assert_eq!(solve([&evidence]).proven[&A].returns, 1);
        // A void call leaves nothing.
        let evidence = analyze(&function(2, "return;\n}"), &unknown(&[(0x10, A)]));
        assert_eq!(solve([&evidence]).proven[&A].returns, 0);
        // Multi-slot exits pop their values before the return line.
        let evidence = analyze(
            &function(2, "sp -= 2;\nreturn new VmValues(stack[sp], stack[sp + 1]);\n}"),
            &unknown(&[(0x10, A)]),
        );
        assert_eq!(solve([&evidence]).proven[&A].returns, 2);
    }

    #[test]
    fn join_heights_fix_the_count_without_an_exit() {
        // One path calls (2 args) and jumps; the other pushes one value. Both reach L_1.
        let text = format!(
            "{{\nif (flag) goto L_0;\nstack[sp++] = 1;\nstack[sp++] = 2;\n{}\ngoto L_1;\n    L_0:\nstack[sp++] = 0;\n    L_1:\nUnresolved(0x000099U, 0x1DAU, \"\", \"sub_3DE2B85\");\n}}",
            marker(0x10)
        );
        let evidence = analyze(&lines(&text), &unknown(&[(0x10, A)]));
        assert_eq!(evidence.status, Status::Partial, "the unknown opcode ends its path");
        assert_eq!(evidence.equations, vec![(Linear { constant: 1, terms: BTreeMap::from([(A, -1)]) }, Source::Join)]);
        let solution = solve([&evidence]);
        assert_eq!(solution.proven[&A].returns, 1);
        assert_eq!(solution.proven[&A].verified_functions, 0, "partial functions are not counted as verified");
    }

    #[test]
    fn disagreeing_sites_reject_the_identity_everywhere() {
        let one = analyze(&function(2, "return stack[sp - 1];\n}"), &unknown(&[(0x10, A)]));
        let zero = analyze(&function(2, "return;\n}"), &unknown(&[(0x10, A)]));
        let solution = solve([&one, &zero, &one]);
        assert!(solution.proven.is_empty());
        assert_eq!(solution.rejected[&A], Rejection::Conflict);
    }

    #[test]
    fn two_unknowns_in_one_equation_need_an_independent_proof() {
        // call A (2 args), call B (1 arg) on the result plus nothing else: r(A) - 1 + r(B) = 1.
        let text = format!(
            "{{\nstack[sp++] = 1;\nstack[sp++] = 2;\n{}\n{}\nreturn stack[sp - 1];\n}}",
            marker(0x10),
            marker(0x20)
        );
        let both = analyze(&lines(&text), &unknown(&[(0x10, A), (0x20, B)]));
        let solution = solve([&both]);
        assert!(solution.proven.is_empty());
        assert_eq!(solution.rejected[&A], Rejection::Undetermined);
        assert_eq!(solution.rejected[&B], Rejection::Undetermined);
        // Once A is proven alone, substitution proves B and the mixed function verifies.
        let alone = analyze(&function(2, "return stack[sp - 1];\n}"), &unknown(&[(0x10, A)]));
        let solution = solve([&both, &alone]);
        assert_eq!(solution.proven[&A].returns, 1);
        assert_eq!(solution.proven[&B].returns, 1);
        assert_eq!(solution.proven[&B].direct_equations, 0);
        assert_eq!((solution.proven[&B].supporting_equations, solution.proven[&B].supporting_functions), (1, 1));
        assert_eq!((solution.proven[&A].direct_functions, solution.proven[&A].supporting_functions), (1, 2));
        assert_eq!(solution.proven[&A].verified_functions, 2);
    }

    #[test]
    fn homogeneous_same_sign_equations_force_zero_but_mixed_signs_do_not() {
        // Two void calls in a void function: r(A) + r(B) = 0 has one nonnegative solution.
        let text = format!(
            "{{\nstack[sp++] = 1;\nstack[sp++] = 2;\n{}\nstack[sp++] = 3;\n{}\nreturn;\n}}",
            marker(0x10),
            marker(0x20)
        );
        let both = analyze(&lines(&text), &unknown(&[(0x10, A), (0x20, B)]));
        assert_eq!(both.equations[0].0, Linear { constant: 0, terms: BTreeMap::from([(A, 1), (B, 1)]) });
        let solution = solve([&both]);
        assert_eq!((solution.proven[&A].returns, solution.proven[&B].returns), (0, 0));
        assert_eq!((solution.proven[&A].direct_equations, solution.proven[&A].direct_exits), (1, 1));
        // A join that only says r(A) = r(C) determines neither.
        let text = format!(
            "{{\nif (flag) goto L_0;\nstack[sp++] = 1;\nstack[sp++] = 2;\n{}\ngoto L_1;\n    L_0:\nstack[sp++] = 1;\nstack[sp++] = 2;\nstack[sp++] = 3;\n{}\n    L_1:\nUnresolved(0x000099U, 0x1DAU, \"\", \"x\");\n}}",
            marker(0x10),
            marker(0x20)
        );
        let equal = analyze(&lines(&text), &unknown(&[(0x10, A), (0x20, C)]));
        assert_eq!(equal.equations.len(), 1);
        let solution = solve([&equal]);
        assert!(solution.proven.is_empty());
        assert_eq!(solution.rejected[&A], Rejection::Undetermined);
        // A nonzero right-hand side with two unknowns stays open as well.
        let text = format!(
            "{{\nstack[sp++] = 1;\nstack[sp++] = 2;\n{}\nstack[sp++] = 3;\n{}\nsp -= 1;\nreturn;\n}}",
            marker(0x10),
            marker(0x20)
        );
        let one = analyze(&lines(&text), &unknown(&[(0x10, A), (0x20, B)]));
        assert!(solve([&one]).proven.is_empty());
    }

    #[test]
    fn contradiction_after_substitution_rejects_every_identity_involved() {
        let alone = analyze(&function(2, "return stack[sp - 1];\n}"), &unknown(&[(0x10, A)]));
        let text = format!(
            "{{\nstack[sp++] = 1;\nstack[sp++] = 2;\n{}\n{}\nreturn stack[sp - 1];\n}}",
            marker(0x10),
            marker(0x20)
        );
        let mixed = analyze(&lines(&text), &unknown(&[(0x10, A), (0x20, B)]));
        let b_two = analyze(&function(1, "sp -= 2;\nreturn;\n}"), &unknown(&[(0x10, B)]));
        // A = 1 and B = 2 would make the mixed function return two slots.
        let solution = solve([&alone, &mixed, &b_two]);
        assert!(solution.proven.is_empty(), "{solution:?}");
        assert_eq!(solution.rejected[&A], Rejection::Conflict);
        assert_eq!(solution.rejected[&B], Rejection::Conflict);
    }

    #[test]
    fn impossible_counts_and_negative_heights_are_conflicts() {
        // The exit would need a negative return count.
        let evidence = analyze(&function(3, "return;\n}"), &unknown(&[(0x10, A)]));
        assert_eq!(evidence.equations[0].0, Linear { constant: 1, terms: BTreeMap::from([(A, 1)]) });
        assert_eq!(solve([&evidence]).rejected[&A], Rejection::Conflict);
        // A proven zero-return call followed by a pop underflows another function.
        let zero = analyze(&function(3, "return;\n}"), &unknown(&[(0x10, C)]));
        let underflow =
            analyze(&function(3, "sp -= 1;\nUnresolved(0x000099U, 0x1DAU, \"\", \"x\");\n}"), &unknown(&[(0x10, C)]));
        assert_eq!(underflow.heights.len(), 2);
        assert_eq!(solve([&zero]).proven[&C].returns, 0);
        assert_eq!(solve([&zero, &underflow]).rejected[&C], Rejection::Conflict);
    }

    #[test]
    fn functions_that_do_not_fit_the_model_contribute_nothing() {
        // Constant join mismatch on a path without unknowns.
        let text = format!(
            "{{\nif (flag) goto L_1;\nstack[sp++] = 7;\n    L_1:\nstack[sp++] = 1;\nstack[sp++] = 1;\n{}\nreturn;\n}}",
            marker(0x10)
        );
        let evidence = analyze(&lines(&text), &unknown(&[(0x10, A)]));
        assert_eq!(evidence.status, Status::Violation);
        assert!(evidence.equations.is_empty());
        assert!(solve([&evidence]).proven.is_empty());
        // An unparsed stack update.
        let evidence = analyze(&function(2, "sp -= count;\nreturn;\n}"), &unknown(&[(0x10, A)]));
        assert_eq!(evidence.status, Status::Violation);
        // A marker without a recorded identity is an ordinary unknown instruction.
        let evidence = analyze(&function(2, "return;\n}"), &unknown(&[]));
        assert_eq!(evidence.status, Status::Partial);
        assert!(evidence.equations.is_empty() && evidence.keys.is_empty());
    }

    #[test]
    fn listing_is_split_at_function_attributes() {
        let listing = "class P\n{\n    [VmFunction(0x000010)]\n    static void a()\n    {\n        return;\n    }\n\n    [VmFunction(0x0000A0)]\n    static void b()\n    {\n        {\n        }\n    }\n    static void Helper() {}\n}\n";
        let parts = functions(listing);
        assert_eq!(parts.iter().map(|(pc, lines)| (*pc, lines.len())).collect::<Vec<_>>(), vec![(0x10, 4), (0xA0, 5)]);
    }
}

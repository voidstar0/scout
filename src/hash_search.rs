//! Namespace-guided dictionary guessing of hash names.
//!
//! Hashes consumed at the same kind of site (a namespace) usually share a naming pattern. From the
//! named members of a namespace we derive templates by replacing one `_`-separated token, or a
//! trailing number, with a slot (`event_ped_entered_transport` → `event_{}_entered_transport`),
//! fill the slot from a vocabulary, and test the results against the namespace's unnamed members
//! only.
//!
//! joaat behaves like a uniform hash, so a search that tries `n` names against `t` targets
//! expects `n * t / 2^32` chance matches. A template's real matches are credited with that
//! expectation divided among them: the estimated probability that a given match is a coincidence.

use std::collections::{BTreeMap, HashMap, HashSet};

/// Incremental joaat (lowercasing ASCII, `\` → `/`): mix `bytes` into `state`.
fn mix(mut state: u32, bytes: &[u8]) -> u32 {
    for &byte in bytes {
        let byte = match byte {
            b'A'..=b'Z' => byte + 32,
            b'\\' => b'/',
            _ => byte,
        };
        state = state.wrapping_add(u32::from(byte));
        state = state.wrapping_add(state << 10);
        state ^= state >> 6;
    }
    state
}

fn finish(mut state: u32) -> u32 {
    state = state.wrapping_add(state << 3);
    state ^= state >> 11;
    state.wrapping_add(state << 15)
}

/// A name pattern with one slot: `prefix{slot}suffix`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Template {
    pub prefix: String,
    pub suffix: String,
    /// The slot was a trailing number, so it is filled with numbers only.
    pub numeric: bool,
}

impl std::fmt::Display for Template {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let slot = if self.numeric { "{n}" } else { "{}" };
        write!(f, "{}{slot}{}", self.prefix, self.suffix)
    }
}

/// Templates derived from one name: each token replaced by a word slot, each token's trailing
/// digits replaced by a number slot, and a word slot appended or prepended.
pub fn templates_of(name: &str) -> Vec<Template> {
    let tokens: Vec<&str> = name.split('_').collect();
    let mut templates = vec![
        Template { prefix: format!("{name}_"), suffix: String::new(), numeric: false },
        Template { prefix: String::new(), suffix: format!("_{name}"), numeric: false },
    ];
    for i in 0..tokens.len() {
        let prefix = if i == 0 { String::new() } else { format!("{}_", tokens[..i].join("_")) };
        let suffix = if i + 1 == tokens.len() { String::new() } else { format!("_{}", tokens[i + 1..].join("_")) };
        if tokens.len() >= 2 {
            templates.push(Template { prefix: prefix.clone(), suffix: suffix.clone(), numeric: false });
        }
        let letters = tokens[i].trim_end_matches(|c: char| c.is_ascii_digit());
        if letters.len() < tokens[i].len() {
            templates.push(Template { prefix: format!("{prefix}{letters}"), suffix, numeric: true });
        }
    }
    templates
}

/// Fill words for number slots: 0–99 plain, 00–09 and 000–019 zero-padded.
pub fn numbers() -> Vec<String> {
    let mut out: Vec<String> = (0..100).map(|n| n.to_string()).collect();
    out.extend((0..10).map(|n| format!("{n:02}")));
    out.extend((0..20).map(|n| format!("{n:03}")));
    out
}

/// A guessed name with its evidence.
#[derive(Clone, Debug)]
pub struct Guess {
    pub hash: u32,
    pub name: String,
    pub namespace: String,
    pub template: String,
    /// Estimated probability that this match is a coincidence.
    pub error: f64,
}

/// Vocabularies used to fill slots.
pub struct Vocabulary<'a> {
    /// Tokens of known names: tried in every template.
    pub small: &'a [String],
    /// Everything (wordlists too): tried in templates supported by several known names.
    pub large: &'a [String],
    pub numbers: &'a [String],
}

/// Templates supported by at least this many known names get the large vocabulary.
const LARGE_VOCABULARY_SUPPORT: usize = 2;

/// Guess names for the `unnamed` members of one namespace from its `known` member names.
pub fn guess_namespace(namespace: &str, known: &[&str], unnamed: &HashSet<u32>, vocabulary: &Vocabulary) -> Vec<Guess> {
    let mut support: BTreeMap<Template, usize> = BTreeMap::new();
    for name in known {
        for template in templates_of(name).into_iter().collect::<HashSet<_>>() {
            *support.entry(template).or_default() += 1;
        }
    }
    // Two-word fills from the namespace's own tokens, for templates with several supporters.
    let own_tokens: Vec<&str> = known
        .iter()
        .flat_map(|n| n.split('_'))
        .filter(|t| t.len() >= 2)
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .take(MAX_PAIR_TOKENS)
        .collect();
    let pairs: Vec<String> =
        own_tokens.iter().flat_map(|a| own_tokens.iter().map(move |b| format!("{a}_{b}"))).collect();
    let mut guesses = Vec::new();
    for (template, supporters) in support {
        let mut searches: Vec<&[String]> = Vec::new();
        if template.numeric {
            searches.push(vocabulary.numbers);
        } else if supporters >= LARGE_VOCABULARY_SUPPORT {
            searches.push(vocabulary.large);
            searches.push(&pairs);
        } else {
            searches.push(vocabulary.small);
        }
        for words in searches {
            guesses.extend(search(namespace, &template, words, unnamed));
        }
    }
    guesses
}

/// Tokens of a namespace's names combined pairwise for two-word fills (bounded: pairs grow
/// quadratically).
const MAX_PAIR_TOKENS: usize = 400;

/// Fill `template` with every word and keep hashes in `unnamed`, crediting each match with the
/// search's expected chance matches divided among its hits.
fn search(namespace: &str, template: &Template, words: &[String], unnamed: &HashSet<u32>) -> Vec<Guess> {
    let prefix_state = mix(0, template.prefix.as_bytes());
    let hits: Vec<(u32, &str)> = words
        .iter()
        .map(|word| (finish(mix(mix(prefix_state, word.as_bytes()), template.suffix.as_bytes())), word.as_str()))
        .filter(|(hash, _)| unnamed.contains(hash))
        .collect();
    let expected = words.len() as f64 * unnamed.len() as f64 / 2f64.powi(32);
    let error = if hits.is_empty() { 1.0 } else { (expected / hits.len() as f64).min(1.0) };
    hits.into_iter()
        .map(|(hash, word)| Guess {
            hash,
            name: format!("{}{word}{}", template.prefix, template.suffix),
            namespace: namespace.to_string(),
            template: template.to_string(),
            error,
        })
        .collect()
}

/// Try every vocabulary entry as a whole name against `targets` (one search per wordlist).
pub fn guess_direct(source: &str, words: &[String], targets: &HashSet<u32>) -> Vec<Guess> {
    let hits: Vec<(u32, &String)> =
        words.iter().map(|w| (finish(mix(0, w.as_bytes())), w)).filter(|(h, _)| targets.contains(h)).collect();
    let expected = words.len() as f64 * targets.len() as f64 / 2f64.powi(32);
    let error = if hits.is_empty() { 1.0 } else { (expected / hits.len() as f64).min(1.0) };
    hits.into_iter()
        .map(|(hash, word)| Guess {
            hash,
            name: word.clone(),
            namespace: "(any)".to_string(),
            template: format!("whole entry of {source}"),
            error,
        })
        .collect()
}

/// Keep the lowest-error guess per hash.
pub fn best_per_hash(guesses: impl IntoIterator<Item = Guess>) -> HashMap<u32, Guess> {
    let mut best: HashMap<u32, Guess> = HashMap::new();
    for guess in guesses {
        match best.get(&guess.hash) {
            Some(current) if current.error <= guess.error => {}
            _ => {
                best.insert(guess.hash, guess);
            }
        }
    }
    best
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn incremental_hash_matches_joaat() {
        let name = b"unlock_flow_story000_story_complete";
        assert_eq!(finish(mix(mix(0, &name[..7]), &name[7..])), crate::names::joaat(name));
    }

    #[test]
    fn derives_word_and_number_templates() {
        let templates: Vec<String> =
            templates_of("vehiclepreset_elegy_pv_preset1").iter().map(|t| t.to_string()).collect();
        assert!(templates.contains(&"vehiclepreset_{}_pv_preset1".to_string()));
        assert!(templates.contains(&"vehiclepreset_elegy_pv_preset{n}".to_string()));
        let single: Vec<String> = templates_of("default").iter().map(|t| t.to_string()).collect();
        assert_eq!(single, ["default_{}", "{}_default"]);
        assert!(templates_of("flowchapter1").iter().any(|t| t.to_string() == "flowchapter{n}"));
    }

    #[test]
    fn guesses_sibling_names() {
        let known = ["event_ped_entered_transport", "event_ped_exited_transport"];
        let target = crate::names::joaat(b"event_car_entered_transport");
        let unnamed = HashSet::from([target]);
        let small = vec!["car".to_string()];
        let vocabulary = Vocabulary { small: &small, large: &small, numbers: &[] };
        let guesses = guess_namespace("test", &known, &unnamed, &vocabulary);
        assert_eq!(guesses[0].name, "event_car_entered_transport");
        assert!(guesses[0].error < 1e-6);
    }
}

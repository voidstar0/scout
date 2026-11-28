//! Lightweight opt-in pass profiler activated by `SC_PROFILE=1`.
//!
//! When `SC_PROFILE` is unset, every span compiles down to a single cached boolean check with no
//! clock reads, allocations, or synchronization.

use std::collections::HashMap;
use std::sync::{LazyLock, Mutex};
use std::time::Instant;

static ENABLED: LazyLock<bool> = LazyLock::new(|| std::env::var_os("SC_PROFILE").is_some());
static STATS: LazyLock<Mutex<HashMap<&'static str, (u64, u64)>>> = LazyLock::new(|| Mutex::new(HashMap::new()));

#[inline]
pub(crate) fn enabled() -> bool {
    *ENABLED
}

pub(crate) struct Scope {
    name: &'static str,
    start: Option<Instant>,
}

#[inline]
pub(crate) fn span(name: &'static str) -> Scope {
    Scope { name, start: enabled().then(Instant::now) }
}

impl Drop for Scope {
    #[inline]
    fn drop(&mut self) {
        if let Some(start) = self.start {
            let ns = start.elapsed().as_nanos() as u64;
            let mut stats = STATS.lock().unwrap();
            let entry = stats.entry(self.name).or_insert((0, 0));
            entry.0 += ns;
            entry.1 += 1;
        }
    }
}

pub fn report() {
    if !enabled() {
        return;
    }
    let stats = STATS.lock().unwrap();
    let mut rows: Vec<(&'static str, u64, u64)> = stats.iter().map(|(&k, &(ns, n))| (k, ns, n)).collect();
    rows.sort_by(|a, b| b.1.cmp(&a.1));
    eprintln!("\n=== SC_PROFILE ({} spans) ===", rows.len());
    eprintln!("{:<42} {:>10} {:>10} {:>10}", "stage", "total_ms", "calls", "avg_us");
    for (name, ns, calls) in rows {
        let ms = ns as f64 / 1e6;
        let avg_us = if calls > 0 { (ns as f64 / calls as f64) / 1e3 } else { 0.0 };
        eprintln!("{name:<42} {ms:>10.2} {calls:>10} {avg_us:>10.1}");
    }
}

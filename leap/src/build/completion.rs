//! Command completions are published in source order. The kernel checks their
//! declarations in that order while the next commands elaborate.
#![forbid(unsafe_code)]

use crate::kernel::worker::{BuildKernel, CHECK_WINDOW, CheckId};
use std::collections::VecDeque;

struct Pending<T> {
    through: CheckId,
    heap_start: usize,
    command: T,
}

pub(super) struct CommandQueue<T> {
    pending: VecDeque<Pending<T>>,
}

impl<T> Default for CommandQueue<T> {
    fn default() -> Self { Self { pending: VecDeque::new() } }
}

impl<T> CommandQueue<T> {
    pub(super) fn is_empty(&self) -> bool { self.pending.is_empty() }

    pub(super) fn front(&self) -> Option<&T> { self.pending.front().map(|p| &p.command) }

    /// The new command has been parsed, so its overlap requirements are
    /// known while its predecessor is still the live command version.
    pub(super) fn last_mut(&mut self) -> Option<&mut T> { self.pending.back_mut().map(|p| &mut p.command) }

    pub(super) fn clear(&mut self) { self.pending.clear(); }

    pub(super) fn push(&mut self, kernel: Option<&BuildKernel>, heap_start: usize, command: T) {
        let through = kernel.map_or_else(CheckId::default, BuildKernel::submitted);
        self.pending.push_back(Pending { through, heap_start, command });
    }

    /// Release completed prefixes promptly and bound how far elaboration can run ahead.
    /// A large command can dominate several small ones. Use the allocator's constant-time
    /// reserved-byte counter to bound growth without walking the retained Lean trees.
    pub(super) fn pop_due(&mut self, kernel: Option<&BuildKernel>, barrier: bool) -> Option<(CheckId, T)> {
        const WINDOW_GROWTH: usize = 4 << 20;
        let head = self.pending.front()?;
        if !barrier && self.pending.len() < CHECK_WINDOW
            && kernel.is_some_and(|k| !k.completed(head.through))
            && lean_rt::obj::small_object_reserved().saturating_sub(head.heap_start) < WINDOW_GROWTH
        {
            return None;
        }
        self.pending.pop_front().map(|p| (p.through, p.command))
    }
}

/// Opening a reader links the module's imports and publishes their first
/// extension versions. A small or mostly serial file rarely recovers that
/// cost. Estimate work from the source span of commands with independent
/// tasks. A kernel reply arriving during info conversion must not affect
/// the decision.
#[derive(Default)]
pub(super) struct ReaderAdmission {
    local: usize,
    admitted: bool,
    pub(super) attempts: Attempts,
}

impl ReaderAdmission {
    pub(super) fn observe(&mut self, work: usize) {
        self.local += work;
    }

    /// Require a substantial eligible prefix and at least as much
    /// projected work in the rest of the module.
    fn worth_starting(&self, consumed: usize, total: usize) -> bool {
        const WORK: usize = 32 << 10;
        self.local >= WORK && consumed != 0
            && self.local as u128 * total.saturating_sub(consumed) as u128 >= WORK as u128 * consumed as u128
    }

    pub(super) fn admit(&mut self, consumed: usize, total: usize) -> bool {
        self.admitted = self.admitted || self.worth_starting(consumed, total);
        self.admitted
    }

}

/// The number of expression nodes produced between the theorem's
/// signature and its proof result measures work independently of CPU
/// contention. A long statement can still have a one-token proof.
#[derive(Default)]
pub(super) struct ProofAdmission {
    bodies: usize,
    nodes: usize,
    pub(super) attempts: Attempts,
}

impl ProofAdmission {
    pub(super) fn observe(&mut self, nodes: usize) {
        // A single large tactic invocation need not predict another.
        self.nodes += nodes.min(16 << 10);
        self.bodies += 1;
    }

    /// The mean body must cover projection and collection per job.
    /// The estimated remaining work must also cover opening the readers.
    pub(super) fn ready(&mut self, consumed: usize, total: usize) -> bool {
        const SAMPLE: usize = 64;
        const BODY: usize = 2 << 10;
        // The readers retain one view of the imported module each.
        // Leave enough work after the sample to amortize linking and
        // releasing all of those views, even in a late run of proofs.
        const BATCH: u128 = 2 << 20;
        self.bodies >= SAMPLE && self.nodes >= BODY * self.bodies && consumed != 0
            && self.nodes as u128 * total.saturating_sub(consumed) as u128 >= BATCH * consumed as u128
            && self.attempts.probe()
    }
}

#[derive(Default)]
pub(super) struct Attempts {
    retry: usize,
    skipped: usize,
}

impl Attempts {
    /// An owner-only resource can persist across many commands. Grow the
    /// interval between probes until a version can be read independently.
    pub(super) fn probe(&mut self) -> bool {
        if self.skipped == self.retry { return true; }
        self.skipped += 1;
        false
    }

    pub(super) fn published(&mut self, accepted: bool) {
        self.skipped = 0;
        self.retry = if accepted { 0 } else { self.retry.saturating_mul(2).max(1) };
    }
}

/// Keep the frontend on one CPU and leave room for the module's own
/// working set. Limit how many private Lean heaps a module can retain.
pub(super) fn proof_readers(width: usize, available: u64) -> usize {
    const READER_RESERVE: u64 = 256 << 20;
    let memory = available.saturating_sub(super::checkpoint::LANE_MEMORY) / READER_RESERVE;
    width.saturating_sub(1).min(3).min(memory as usize)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_source_lane_and_its_readers_share_one_budget() {
        let lane = super::super::checkpoint::LANE_MEMORY;
        assert_eq!(proof_readers(1, u64::MAX), 0);
        assert_eq!(proof_readers(8, lane), 0);
        assert_eq!(proof_readers(8, lane + (256 << 20)), 1);
        assert_eq!(proof_readers(2, u64::MAX), 1);
        assert_eq!(proof_readers(16, u64::MAX), 3);
    }

    #[test]
    fn opening_a_reader_needs_work_on_both_sides_of_the_boundary() {
        let mut admission = ReaderAdmission::default();
        admission.observe(1024);
        assert!(!admission.admit(1024, 1 << 20));
        admission.observe(32 << 10);
        assert!(!admission.admit(100_000, 101_000));
        let mut long = ReaderAdmission::default();
        long.observe(64 << 10);
        assert!(long.admit(80_000, 200_000));
        assert!(long.admit(199_999, 200_000));
    }

    #[test]
    fn proof_admission_retries_while_enough_work_remains() {
        let mut a = ProofAdmission::default();
        for _ in 0..63 { a.observe(4096); }
        assert!(!a.ready(1000, 16000));
        a.observe(4096);
        assert!(a.ready(1000, 16000));
        a.attempts.published(false);
        assert!(!a.ready(1100, 16000));
        assert!(a.ready(1200, 16000));
        a.attempts.published(false);
        assert!(!a.ready(1300, 16000));
        assert!(!a.ready(1400, 16000));
        // A probe is due, but the remaining work cannot pay for the pool.
        assert!(!a.ready(2400, 16000));
    }

    #[test]
    fn one_heavy_proof_does_not_open_a_pool_for_short_proofs() {
        let mut a = ProofAdmission::default();
        a.observe(1 << 22);
        for _ in 0..256 { a.observe(256); }
        assert!(!a.ready(1000, 1 << 20));
    }

    #[test]
    fn repeated_unpublishable_versions_back_off_until_the_next_success() {
        let mut admission = Attempts::default();
        for delay in [1, 2, 4, 8] {
            assert!(admission.probe());
            admission.published(false);
            for _ in 0..delay { assert!(!admission.probe()); }
        }
        assert!(admission.probe());
        admission.published(true);
        assert!(admission.probe());
    }
}

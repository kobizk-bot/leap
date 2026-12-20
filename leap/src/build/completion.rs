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
/// cost. Count only lints with a successor they could have overlapped.
/// Once admitted, the same reader serves the rest of the module.
#[derive(Default)]
pub(super) struct LintAdmission {
    local: std::time::Duration,
    admitted: bool,
    retry: usize,
    skipped: usize,
}

impl LintAdmission {
    pub(super) fn observe(&mut self, work: std::time::Duration) {
        self.local += work;
    }

    pub(super) fn admit(&mut self, consumed: usize, total: usize) -> bool {
        // Allow a tenth of the eligible work for startup (about 100 ms
        // over a large import set). Require both an observed sample and
        // that much work left, extrapolating by source bytes.
        const WORK: std::time::Duration = std::time::Duration::from_secs(1);
        if !self.admitted && self.local >= WORK && consumed != 0
            && self.local.as_micros() * total.saturating_sub(consumed) as u128
                >= WORK.as_micros() * consumed as u128
        {
            self.admitted = true;
        }
        self.admitted
    }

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

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn opening_a_reader_needs_work_on_both_sides_of_the_boundary() {
        let mut admission = LintAdmission::default();
        admission.observe(Duration::from_millis(10));
        assert!(!admission.admit(1, 1000));
        admission.observe(Duration::from_secs(1));
        assert!(!admission.admit(990, 1000));
        let mut long = LintAdmission::default();
        long.observe(Duration::from_secs(2));
        assert!(long.admit(300, 1000));
        assert!(long.admit(999, 1000));
    }

    #[test]
    fn repeated_unpublishable_versions_back_off_until_the_next_success() {
        let mut admission = LintAdmission::default();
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

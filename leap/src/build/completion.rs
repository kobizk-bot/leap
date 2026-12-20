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

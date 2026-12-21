//! The ancestry of constants epochs.
//!
//! Every constants epoch but 0 has a parent, the epoch of the environment Lean code added its constants to. Epoch
//! `e`'s parent is `e - 1` unless the caller had restored an earlier environment first: then `e` starts a new
//! segment, a maximal run of consecutive epochs each the parent of the next. Segments form a tree whose root starts
//! at epoch 0. A segment's parent link names the segment and the epoch it was entered from, and the segment's jump
//! link one of its ancestors in the skew-binary scheme of Myers' applicative random-access stacks, with the epoch the
//! path from the segment enters that ancestor at: walking up to any depth takes O(log n) links, and each segment
//! holds a constant number of them. Each epoch maps to its segment.
//!
//! Invariant: the tree numbers epochs itself, each after every existing one, and a parent epoch is older than its
//! child (`parent < epoch`), so the tree is acyclic and its existing segments never change. The engine has one tree,
//! which no extension view holds: restoring a view selects an earlier epoch and leaves the tree as it is, so every
//! epoch an environment carries, a dropped branch's included, stays an epoch of the tree.
//!
//! A process builds modules one after another in the one tree. The epochs up to the one the current module began at
//! (`begin_module`) are earlier modules', their branches' included: what those added is the current module's imports,
//! which every environment of the current module sees.
#![forbid(unsafe_code)]

use std::sync::Arc;

struct Segment {
    depth: usize,
    /// The parent segment and the epoch in it that is this segment's first epoch's parent; none for the root.
    parent: Option<Link>,
    /// An ancestor segment and the epoch the path up from this segment enters it at; none for the root.
    jump: Option<Link>,
}

#[derive(Clone)]
struct Link {
    segment: Arc<Segment>,
    entry: usize,
}

#[derive(Clone)]
pub(super) struct EpochTree {
    /// The segment of each epoch, by epoch.
    by_epoch: im::Vector<Arc<Segment>>,
    /// The newest epoch when the current module began: it and every older epoch are earlier modules'.
    module_start: usize,
}

impl Default for EpochTree {
    fn default() -> Self {
        Self { by_epoch: im::vector![Arc::new(Segment { depth: 0, parent: None, jump: None })], module_start: 0 }
    }
}

impl EpochTree {
    fn segment(&self, epoch: usize) -> &Arc<Segment> {
        &self.by_epoch[epoch]
    }

    /// The newest epoch.
    pub(super) fn last(&self) -> usize {
        self.by_epoch.len() - 1
    }

    /// A new epoch, after every existing one, whose parent is `parent`.
    pub(super) fn enter(&mut self, parent: usize) -> usize {
        let last = self.last();
        assert!(parent <= last, "constants epoch {parent} is the parent of epoch {}, which is not newer", last + 1);
        let segment = if parent == last { self.segment(last).clone() } else {
            let up = Link { segment: self.segment(parent).clone(), entry: parent };
            let p = &up.segment;
            let jump = match (&p.jump, p.jump.as_ref().and_then(|j| j.segment.jump.as_ref())) {
                (Some(j), Some(jj)) if p.depth - j.segment.depth == j.segment.depth - jj.segment.depth => jj.clone(),
                _ => up.clone(),
            };
            Arc::new(Segment { depth: p.depth + 1, parent: Some(up), jump: Some(jump) })
        };
        self.by_epoch.push_back(segment);
        last + 1
    }

    /// A new module begins: every existing epoch is an earlier module's from now on.
    pub(super) fn begin_module(&mut self) {
        self.module_start = self.last();
    }

    /// Whether an environment at `seen` sees what was added at `added`: `added` is `seen` or one of its ancestors, or
    /// an earlier module's epoch and `seen` the current module's.
    pub(super) fn sees(&self, seen: usize, added: usize) -> bool {
        if added <= self.module_start && seen >= self.module_start {
            return true;
        }
        if added >= seen {
            return added == seen;
        }
        let target = self.segment(added);
        let mut at = self.segment(seen);
        if Arc::ptr_eq(at, target) {
            return true;
        }
        if at.depth <= target.depth {
            return false;
        }
        let mut entry = seen;
        while at.depth > target.depth {
            let jump = at.jump.as_ref().expect("a segment below the root");
            let link = if jump.segment.depth >= target.depth { jump } else { at.parent.as_ref().expect("a segment below the root") };
            at = &link.segment;
            entry = link.entry;
        }
        Arc::ptr_eq(at, target) && added <= entry
    }

    /// How many segments the tree holds besides the root.
    #[cfg(test)]
    pub(super) fn forks(&self) -> usize {
        (1..self.by_epoch.len()).filter(|&e| !Arc::ptr_eq(&self.by_epoch[e], &self.by_epoch[e - 1])).count()
    }
}

#[cfg(test)]
mod tests {
    use super::EpochTree;

    /// The ancestry as a map from each fork's first epoch to its parent, walked one segment at a time.
    #[derive(Default)]
    struct Walk {
        forks: std::collections::BTreeMap<usize, usize>,
        last: usize,
    }

    impl Walk {
        fn enter(&mut self, parent: usize) -> usize {
            self.last += 1;
            if parent != self.last - 1 { self.forks.insert(self.last, parent); }
            self.last
        }

        fn sees(&self, mut seen: usize, added: usize) -> bool {
            while added < seen {
                let Some((&fork, &parent)) = self.forks.range(..=seen).next_back() else { return true };
                if added >= fork { return true; }
                seen = parent;
            }
            added == seen
        }
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, n: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 % n as u64) as usize
        }
    }

    /// A parent for the next epoch after `last`: mostly the newest epoch or one shortly before it, as backtracking
    /// restores recent environments, and sometimes any older one.
    fn parent(rng: &mut Rng, last: usize) -> usize {
        match rng.below(4) {
            0 => last,
            1 | 2 => last - rng.below(last.min(3) + 1),
            _ => rng.below(last + 1),
        }
    }

    fn agree(tree: &EpochTree, walk: &Walk, rng: &mut Rng, queries: usize) {
        let last = walk.last;
        if last < 64 {
            for seen in 0..=last {
                for added in 0..=last {
                    assert_eq!(tree.sees(seen, added), walk.sees(seen, added), "seen {seen}, added {added}");
                }
            }
            return;
        }
        for _ in 0..queries {
            let seen = rng.below(last + 1);
            // Half the queries ask about an ancestor, which the walk finds only far up the tree.
            let added = if rng.below(2) == 0 { rng.below(last + 1) } else {
                let mut a = seen;
                for _ in 0..rng.below(64) {
                    a = walk.forks.range(..=a).next_back().map_or(0, |(&f, &p)| if a > f { a - 1 } else { p });
                }
                a
            };
            assert_eq!(tree.sees(seen, added), walk.sees(seen, added), "seen {seen}, added {added}");
        }
    }

    #[test]
    fn sees_matches_the_segment_walk_on_random_trees() {
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        for size in [1, 2, 5, 20, 63, 500, 5000] {
            for _ in 0..20 {
                let (mut tree, mut walk) = (EpochTree::default(), Walk::default());
                for _ in 0..size {
                    let p = parent(&mut rng, walk.last);
                    assert_eq!(tree.enter(p), walk.enter(p));
                }
                agree(&tree, &walk, &mut rng, 2000);
            }
        }
    }

    #[test]
    fn every_epoch_can_start_a_segment() {
        // Each epoch's parent is the one before its predecessor: every epoch starts a segment, one level deeper.
        let mut tree = EpochTree::default();
        let n = 1 << 16;
        tree.enter(0);
        for epoch in 2..=n {
            tree.enter(epoch - 2);
        }
        assert_eq!(tree.forks(), n - 1);
        assert!(tree.sees(n, 2));
        assert!(!tree.sees(n, 1));
        assert!(tree.sees(n - 1, 1));
    }

    #[test]
    fn a_later_module_sees_every_epoch_of_earlier_ones() {
        // The earlier module: a main line 1, 2 and an asynchronous branch 3 off 1, which the main line never sees.
        let mut tree = EpochTree::default();
        let main = tree.enter(0);
        let end = tree.enter(main);
        let branch = tree.enter(main);
        assert!(!tree.sees(end, branch));
        tree.begin_module();
        // The next module's environments, a main line and a branch of their own, see all of it; not each other.
        let next = tree.enter(end);
        let fork = tree.enter(end);
        let later = tree.enter(next);
        for e in [next, fork, later] {
            assert!(tree.sees(e, branch) && tree.sees(e, end) && tree.sees(e, main));
        }
        assert!(!tree.sees(later, fork) && !tree.sees(fork, next));
        assert!(tree.sees(later, next));
    }

    #[test]
    #[should_panic(expected = "not newer")]
    fn a_parent_must_be_older() {
        let mut tree = EpochTree::default();
        tree.enter(0);
        tree.enter(2);
    }
}

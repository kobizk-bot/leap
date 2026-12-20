use super::*;

/// An accepted input prefix. Checkpoints belong to one input and close in
/// innermost-first order. Commit retains changes in the enclosing transaction;
/// rollback restores this prefix and leaves the enclosing transaction active.
/// Do not retain storage forks or environment snapshots across these operations.
/// The last checkpoint identity given in this process.
static CHECKPOINTS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// A checkpoint identity from `counter` that it never gave before, or none once it is exhausted.
fn next_checkpoint(counter: &std::sync::atomic::AtomicU64) -> Option<u64> {
    use std::sync::atomic::Ordering;
    counter.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1)).ok().map(|n| n + 1)
}

pub struct Checkpoint {
    /// Its identity, which no other checkpoint of the process has (`fresh_checkpoint`).
    owner: u64,
    parent: Option<u64>,
    terms: crate::term::TermsCheckpoint,
    names: usize,
    dependencies: usize,
    dependency_undo: usize,
    count: usize,
    string_package: bool,
    views: super::views::ViewsMark,
}

impl Input {
    pub(crate) fn transaction_ready(&self) -> Result<()> {
        if self.transaction_failed {
            Err("input transaction has failed; rollback required".into())
        } else {
            Ok(())
        }
    }
    pub(crate) fn transaction_result<T>(&mut self, result: Result<T>) -> Result<T> {
        if result.is_err() {
            self.transaction_failed = true;
        }
        result
    }
    /// Finish earlier checks and begin a transaction over declarations, names,
    /// terms, universes and NDJSON index maps. Existing handles stay valid.
    /// Journals record changes; the environment and term base are not copied.
    pub fn checkpoint(&mut self) -> Result<Checkpoint> {
        self.flush()?;
        self.checkpoint_after_flush(next_checkpoint(&CHECKPOINTS))
    }

    fn checkpoint_after_flush(&mut self, owner: Option<u64>) -> Result<Checkpoint> {
        let owner = owner.ok_or("checkpoint identities exhausted")?;
        self.t.freeze();
        let names = self.env.begin_transaction()?;
        self.names.begin();
        self.levels.begin();
        self.exprs.begin();
        let views = self.views.begin();
        let parent = self.transaction.replace(owner);
        Ok(Checkpoint {
            owner,
            parent,
            terms: self.t.checkpoint(),
            names,
            dependencies: self.dependencies.len(),
            dependency_undo: self.dependency_undo.len(),
            count: self.count,
            string_package: self.string_package,
            views,
        })
    }

    pub(super) fn owns_checkpoint(&self, checkpoint: &Checkpoint) -> Result<()> {
        if self.transaction == Some(checkpoint.owner) {
            Ok(())
        } else {
            Err("checkpoint does not belong to this active input transaction".into())
        }
    }

    /// Check and retain changes in the enclosing transaction. On error the checkpoint remains
    /// active: call `rollback(checkpoint)`. On success it is closed and the
    /// token must be dropped. No public handle is invalidated by committing.
    pub fn commit_checkpoint(&mut self, checkpoint: &Checkpoint) -> Result<()> {
        self.owns_checkpoint(checkpoint)?;
        let closes_module = checkpoint.views.current.is_none() && self.in_module();
        let had_opaque = closes_module && self.views.current_opaque.is_some();
        if closes_module && self.in_root_view() {
            return Err("an import root's view lasts as long as its input: its checkpoint is never committed".into());
        }
        self.flush()?;
        if closes_module {
            self.restore_partial_definitions();
        }
        self.env.commit_transaction();
        self.names.commit();
        self.levels.commit();
        self.exprs.commit();
        self.views.commit(&checkpoint.views);
        if closes_module {
            self.clear_dependencies();
            self.refresh_context(had_opaque);
        }
        self.transaction = checkpoint.parent;
        if self.transaction.is_none() {
            self.dependency_undo.clear();
            self.views.clear_unexposed_undo();
        }
        self.transaction_failed = false;
        Ok(())
    }

    /// Discard queued checks and restore this checkpoint's
    /// accepted prefix, leaving its parent transaction active. All
    /// post-checkpoint declarations and handles are discarded.
    /// Earlier handles keep their exact meaning, including handles created
    /// immediately before the checkpoint. Removed numeric IDs may be reused;
    /// callers must discard memo entries created inside the transaction.
    pub fn rollback(&mut self, checkpoint: Checkpoint) -> Result<()> {
        self.owns_checkpoint(&checkpoint)?;
        self.jobs.clear();
        self.clear_checking_stores();
        // Batch submission can freeze terms beyond the checkpoint. Consolidate
        // the remaining suffix before rewinding the exclusive owner.
        self.t.freeze();
        self.t.rewind(checkpoint.terms);
        self.forget_fingerprints();
        self.env.rollback_transaction(checkpoint.names);
        self.names.rollback();
        self.levels.rollback();
        self.exprs.rollback();
        for i in self.dependency_undo.drain(checkpoint.dependency_undo..) {
            // A mark a view change already cleared needs no undo, nor a page to write `false` into.
            if i < checkpoint.dependencies && i < self.dependencies.len() && self.dependencies.get(i) {
                self.dependencies.replace(i, false);
            }
        }
        self.dependencies.truncate(checkpoint.dependencies);
        self.expr_param_ok.clear();
        self.stream_memo.param_ok.clear();
        self.stream_memo.deps_ok.clear();
        self.recording_deps = false;
        self.level_masks.clear();
        self.count = checkpoint.count;
        self.string_package = checkpoint.string_package;
        self.views.rollback(&self.t, &self.env, checkpoint.views);
        self.refresh_context(true);
        // A checkpoint is only taken outside a mutual definition block.
        self.clique = None;
        self.transaction = checkpoint.parent;
        self.transaction_failed = false;
        Ok(())
    }

    /// Drop values and declaration caches tied to the current checking environment.
    /// Sole caller `rollback` calls `refresh_context(true)` after restoring `self.views`.
    pub(super) fn clear_checking_stores(&mut self) {
        self.stores.clear();
        self.package_verdicts = (crate::nbe::Known::NONE, rustc_hash::FxHashMap::default());
    }

    /// `clear_checking_stores` for a change of partial-axiom mask, which keeps the native verdicts: a mask swaps
    /// partial definitions, which no check unfolds, for axioms of their types. A job's store of an earlier generation
    /// gives the job a fresh store with its verdicts (`Store::for_context`).
    pub(super) fn clear_checking_stores_for_mask(&mut self) {
        self.refresh_context(true);
    }
}

#[cfg(test)]
include!("../../tests/unit/parse/transaction.rs");

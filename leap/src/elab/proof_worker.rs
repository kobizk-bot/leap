//! One thread-owned elaborator for declaration bodies in a module.
use super::Elab;
use super::lean_meta::ProofRuntime;
use crate::meta::Meta;
use std::sync::mpsc::{Receiver, Sender, channel};
use std::thread::{Builder, JoinHandle};

type Job = Box<dyn FnOnce(&mut Elab<Meta>) + Send>;

pub(super) struct ProofWorker {
    jobs: Option<Sender<Job>>,
    thread: Option<JoinHandle<()>>,
}

impl ProofWorker {
    pub(super) fn start<D: 'static>(
        bootstrap: impl FnOnce() -> Result<(Elab<Meta>, D), String> + Send + 'static,
    ) -> Result<Self, String> {
        let (jobs, requests) = channel::<Job>();
        let (ready, started) = channel();
        let thread = Builder::new()
            .name("Lean proof".into())
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(move || {
                let (elab, lifetime) = match bootstrap() {
                    Ok(started) => {
                        let _ = ready.send(Ok(()));
                        started
                    }
                    Err(error) => {
                        let _ = ready.send(Err(error));
                        return;
                    }
                };
                let _lifetime = lifetime;
                let mut elab = elab;
                for job in requests {
                    job(&mut elab);
                }
            })
            .map_err(|error| format!("starting a proof worker: {error}"))?;
        started
            .recv()
            .map_err(|_| "the proof worker stopped during startup".to_string())??;
        Ok(Self {
            jobs: Some(jobs),
            thread: Some(thread),
        })
    }

    pub(super) fn start_native(
        runtime: ProofRuntime,
        bootstrap: impl FnOnce() -> Elab<Meta> + Send + 'static,
    ) -> Result<Self, String> {
        Self::start(move || {
            let lifetime = runtime.install()?;
            Ok((bootstrap(), lifetime))
        })
    }

    pub(super) fn submit<T: Send + 'static>(
        &self,
        work: impl FnOnce(&mut Elab<Meta>) -> T + Send + 'static,
    ) -> Result<Receiver<T>, String> {
        let (result, reply) = channel();
        self.jobs
            .as_ref()
            .expect("a live proof worker")
            .send(Box::new(move |elab| {
                let _ = result.send(work(elab));
            }))
            .map_err(|_| "the proof worker stopped".to_string())?;
        Ok(reply)
    }
}

impl Drop for ProofWorker {
    fn drop(&mut self) {
        drop(self.jobs.take());
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::branch_terms::{BranchTerms, TermRoots};
    use crate::env::{Const, Env, Kind, Store};
    use crate::expr::E;
    use crate::info::Info;
    use crate::modules::Exported;

    #[test]
    fn worker_owns_its_store_and_returns_terms() {
        let worker = ProofWorker::start(|| {
            Ok((
                Elab::new(Meta::new(
                    Store::empty(),
                    Env::new(Vec::new()),
                    Info::default(),
                )),
                (),
            ))
        })
        .unwrap();
        let result = worker
            .submit(|elab| {
                let name = elab.m.st.names.of("worker.term");
                let expr = elab.m.st.mk(E::Nat(39));
                BranchTerms::capture(
                    &elab.m.st,
                    &TermRoots {
                        names: vec![name],
                        levels: Vec::new(),
                        exprs: vec![expr],
                    },
                )
            })
            .unwrap();
        let mut main = Store::empty();
        main.names.of("main.term");
        let roots = result.recv().unwrap().replay(&mut main);
        assert_eq!(main.names.display(roots.names[0]), "worker.term");
        assert_eq!(main.get(roots.exprs[0]), E::Nat(39));
    }

    #[test]
    fn discarded_job_leaves_the_next_job_at_its_module_baseline() {
        let worker = ProofWorker::start(|| {
            Ok((Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Info::default())), ()))
        }).unwrap();
        worker.submit(|e| {
            e.with_discarded_environment(|e| {
                let name = e.m.st.names.of("Proof.worker.temporary");
                let ty = e.m.st.prop();
                let constant = Const { name, lparams: Vec::new(), ty, kind: Kind::Axiom, unsafe_: false };
                e.m.add_const(constant.clone(), Exported::AsIs);
                e.effects.consts.push(constant);
                assert!(e.m.find(name).is_some());
                Ok(())
            }).unwrap();
        }).unwrap().recv().unwrap();
        worker.submit(|e| {
            let name = e.m.st.names.of("Proof.worker.temporary");
            assert!(e.m.find(name).is_none());
            assert!(e.effects.consts.is_empty());
        }).unwrap().recv().unwrap();
    }
}

//! Ordered work on a reader of the module's command versions.
//! The runtime and its mutable caches live and die on the reader's thread.
#![forbid(unsafe_code)]
#[cfg(test)]
use super::Elab;
use super::lean_meta::CommandRuntime;
#[cfg(test)]
use crate::meta::Meta;
use std::sync::mpsc::{Receiver, Sender, TryRecvError, channel};
use std::thread::{Builder, JoinHandle};

type Job<S> = Box<dyn FnOnce(Result<&mut S, &str>) + Send>;

/// The owner can release a finished result at a command boundary without
/// blocking. Bootstrap errors belong to the jobs that require the runtime.
pub(super) struct Ticket<T> {
    rx: Receiver<Result<T, String>>,
    received: Option<Result<T, String>>,
}

impl<T> Ticket<T> {
    pub(super) fn ready(&mut self) -> bool {
        if self.received.is_none() {
            self.received = Some(match self.rx.try_recv() {
                Ok(value) => value,
                Err(TryRecvError::Disconnected) => Err("the command worker stopped".into()),
                Err(TryRecvError::Empty) => return false,
            });
        }
        true
    }

    pub(super) fn wait(self) -> Result<T, String> {
        self.received.unwrap_or_else(|| self.rx.recv().unwrap_or_else(|_| Err("the command worker stopped".into())))
    }
}

pub(super) struct CommandWorker<S> {
    jobs: Option<Sender<Job<S>>>,
    thread: Option<JoinHandle<()>>,
}

impl<S: 'static> CommandWorker<S> {
    pub(super) fn start<D: 'static>(
        bootstrap: impl FnOnce() -> Result<(S, D), String> + Send + 'static,
    ) -> Result<Self, String> {
        let (jobs, requests) = channel::<Job<S>>();
        let thread = Builder::new()
            .name("Lean command".into())
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(move || {
                // Keep the installed runtime alive through the state's drop.
                // The next command can advance while initialization runs.
                let mut worker = bootstrap();
                for job in requests {
                    job(worker.as_mut().map(|(state, _)| state).map_err(|why| why.as_str()));
                }
            })
            .map_err(|error| format!("starting a command worker: {error}"))?;
        Ok(Self {
            jobs: Some(jobs),
            thread: Some(thread),
        })
    }

    pub(super) fn start_native(
        runtime: CommandRuntime,
        bootstrap: impl FnOnce() -> S + Send + 'static,
    ) -> Result<Self, String> {
        Self::start(move || {
            let lifetime = runtime.install()?;
            Ok((bootstrap(), lifetime))
        })
    }

    pub(super) fn submit<T: Send + 'static>(
        &self,
        work: impl FnOnce(&mut S) -> T + Send + 'static,
    ) -> Result<Ticket<T>, String> {
        let (result, reply) = channel();
        self.jobs
            .as_ref()
            .expect("a live command worker")
            .send(Box::new(move |state| {
                let _ = result.send(state.map(work).map_err(str::to_owned));
            }))
            .map_err(|_| "the command worker stopped".to_string())?;
        Ok(Ticket { rx: reply, received: None })
    }
}

impl<S> Drop for CommandWorker<S> {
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
    fn startup_errors_reach_every_waiter() {
        let (release, wait) = channel();
        let worker = CommandWorker::<()>::start::<()>(move || {
            wait.recv().unwrap();
            Err("invalid import".into())
        }).unwrap();
        let mut first = worker.submit(|_| ()).unwrap();
        let second = worker.submit(|_| ()).unwrap();
        assert!(!first.ready());
        release.send(()).unwrap();
        assert_eq!(second.wait(), Err("invalid import".into()));
        assert!(first.ready());
        assert_eq!(first.wait(), Err("invalid import".into()));
    }

    #[test]
    fn worker_owns_its_store_and_returns_terms() {
        let worker = CommandWorker::start(|| {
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
        let roots = result.wait().unwrap().replay(&mut main);
        assert_eq!(main.names.display(roots.names[0]), "worker.term");
        assert_eq!(main.get(roots.exprs[0]), E::Nat(39));
    }

    #[test]
    fn discarded_job_leaves_the_next_job_at_its_module_baseline() {
        let worker = CommandWorker::start(|| {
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
        }).unwrap().wait().unwrap();
        worker.submit(|e| {
            let name = e.m.st.names.of("Proof.worker.temporary");
            assert!(e.m.find(name).is_none());
            assert!(e.effects.consts.is_empty());
        }).unwrap().wait().unwrap();
    }
}

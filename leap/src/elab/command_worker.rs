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

type Job<S> = Box<dyn FnOnce(&mut S) + Send>;

/// The owner can release a finished result at a command boundary without
/// blocking. A dropped worker fails its outstanding tickets.
pub(super) struct Ticket<T> {
    rx: Receiver<Result<T, String>>,
    received: Option<Result<T, String>>,
}

impl<T> Ticket<T> {
    pub(super) fn ready(&mut self) -> bool {
        if self.received.is_none() {
            self.received = Some(match self.rx.try_recv() {
                Ok(value) => value,
                Err(TryRecvError::Disconnected) => Err("the command reader stopped".into()),
                Err(TryRecvError::Empty) => return false,
            });
        }
        true
    }

    pub(super) fn peek(&mut self) -> Result<&T, &String> {
        self.received.get_or_insert_with(|| receive(&self.rx)).as_ref()
    }

    pub(super) fn wait(self) -> Result<T, String> {
        self.received.unwrap_or_else(|| receive(&self.rx))
    }
}

fn receive<T>(rx: &Receiver<Result<T, String>>) -> Result<T, String> {
    rx.recv().unwrap_or_else(|_| Err("the command reader stopped".into()))
}

pub(super) struct CommandWorker<S> {
    jobs: Option<Sender<Job<S>>>,
    thread: Option<JoinHandle<()>>,
}

/// Starting readers can initialize in parallel. A job can only be
/// submitted after the bootstrap has installed its runtime successfully.
pub(super) struct Starting<S> {
    worker: CommandWorker<S>,
    started: Receiver<Result<(), String>>,
}

impl<S> Starting<S> {
    pub(super) fn wait(self) -> Result<CommandWorker<S>, String> {
        self.started.recv().map_err(|_| "reader stopped during setup")??;
        Ok(self.worker)
    }
}

impl<S: 'static> CommandWorker<S> {
    pub(super) fn launch<D: 'static>(
        bootstrap: impl FnOnce() -> Result<(S, D), String> + Send + 'static,
    ) -> Result<Starting<S>, String> {
        let (jobs, requests) = channel::<Job<S>>();
        let (ready, started) = channel();
        let thread = Builder::new()
            .name("Lean command".into())
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(move || {
                // No work can have run on a failed bootstrap. Keep the
                // installed runtime alive through the state's drop.
                let mut worker = match bootstrap() {
                    Ok(worker) => worker,
                    Err(reason) => { let _ = ready.send(Err(reason)); return; }
                };
                if ready.send(Ok(())).is_err() { return; }
                for job in requests { job(&mut worker.0); }
            })
            .map_err(|error| format!("starting a command reader: {error}"))?;
        Ok(Starting {
            worker: Self { jobs: Some(jobs), thread: Some(thread) },
            started,
        })
    }

    #[cfg(test)]
    pub(super) fn start<D: 'static>(
        bootstrap: impl FnOnce() -> Result<(S, D), String> + Send + 'static,
    ) -> Result<Self, String> {
        Self::launch(bootstrap)?.wait()
    }

    pub(super) fn launch_native(
        runtime: CommandRuntime,
        bootstrap: impl FnOnce() -> S + Send + 'static,
    ) -> Result<Starting<S>, String> {
        Self::launch(move || {
            let lifetime = runtime.install()?;
            Ok((bootstrap(), lifetime))
        })
    }

    #[cfg(test)]
    pub(super) fn start_native(
        runtime: CommandRuntime,
        bootstrap: impl FnOnce() -> S + Send + 'static,
    ) -> Result<Self, String> {
        Self::launch_native(runtime, bootstrap)?.wait()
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
                let _ = result.send(Ok(work(state)));
            }))
            .map_err(|_| "the command reader stopped".to_string())?;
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
    fn startup_errors_refuse_the_reader_before_submission() {
        let start = CommandWorker::<()>::start::<()>(|| Err("invalid import".into()));
        assert_eq!(start.err().as_deref(), Some("invalid import"));
    }

    #[test]
    fn two_readers_start_before_either_accepts_work() {
        let (ready, wait) = channel();
        let launch = || {
            let tx = ready.clone();
            let (release, rx) = channel();
            let startup = CommandWorker::<u32>::launch(move || {
                tx.send(()).unwrap();
                Ok((rx.recv().map_err(|_| "cancelled")?, ()))
            }).unwrap();
            (release, startup)
        };
        let (first, a) = launch();
        let (second, b) = launch();
        wait.recv().unwrap();
        wait.recv().unwrap();
        first.send(1).unwrap();
        second.send(2).unwrap();
        let a = a.wait().unwrap();
        let b = b.wait().unwrap();
        assert_eq!(a.submit(|i| *i).unwrap().wait().unwrap(), 1);
        assert_eq!(b.submit(|i| *i).unwrap().wait().unwrap(), 2);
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

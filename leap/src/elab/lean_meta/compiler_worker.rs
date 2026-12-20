//! Compiler work runs on a runtime with the same imports and its own stacks and extension tables.
#![forbid(unsafe_code)]
use super::{Meta, MetaHost, env};
use crate::core::Core;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::obj::Obj;
use lean_rt::tasks::background_task;
use std::sync::mpsc::{Sender, channel};
use std::thread::{Builder, JoinHandle};

type Job<C> = Box<dyn FnOnce(&mut Rt<MetaHost<C>>, Option<&Trap>) + Send>;

pub(super) struct CompilerWorker<C: Core> {
    jobs: Option<Sender<Job<C>>>,
    thread: Option<JoinHandle<()>>,
}

impl<C: Core> CompilerWorker<C> {
    pub(super) fn start(rt: &mut Rt<MetaHost<C>>) -> R<Self> {
        let path = super::runtime_search_path().ok_or_else(|| Trap("no Lean runtime search path".into()))?;
        let images = rt.host.im.clone();
        let expected = env::extension_names(rt)?;
        let initialized = super::reader_constants(rt);
        let imports_directory = rt.shared_imports();
        let active_image_scope = rt.host.active_image_scope.clone();
        let imports = super::IMPORTS.with(|imports| imports.borrow().clone());
        let (jobs, requests) = channel::<Job<C>>();
        let thread = Builder::new().name("Lean compiler".into()).stack_size(crate::stack::STACK_BYTES).spawn(move || {
            super::IMPORTS.with(|value| value.replace(imports));
            let mut meta = Meta::<C>::from_initialized_images(&path, images, initialized, imports_directory, active_image_scope);
            let initialization = env::extension_names(&mut meta.rt).and_then(|actual| {
                if actual == expected { Ok(()) } else { Err(Trap("compiler runtime's extension indices differ".into())) }
            });
            for job in requests {
                job(&mut meta.rt, initialization.as_ref().err());
            }
        }).map_err(|error| Trap(format!("starting the compiler runtime: {error}")))?;
        Ok(Self { jobs: Some(jobs), thread: Some(thread) })
    }

    pub(super) fn submit<T: Send + 'static>(
        &self, rt: &mut Rt<MetaHost<C>>,
        work: impl FnOnce(&mut Rt<MetaHost<C>>) -> R<T> + Send + 'static,
        publish: impl FnOnce(&mut Rt<MetaHost<C>>, T) -> R<Obj> + 'static,
    ) -> R<Obj> {
        let (sender, task) = background_task(rt, |rt, result: R<T>| publish(rt, result?))?;
        let job: Job<C> = Box::new(move |rt, startup| {
            let output = match startup {
                Some(Trap(error)) => Err(Trap(error.clone())),
                None => work(rt),
            };
            sender.finish(output);
        });
        self.jobs.as_ref().expect("a live compiler runtime").send(job)
            .map_err(|_| Trap("the compiler runtime stopped".into()))?;
        Ok(task)
    }
}

impl<C: Core> Drop for CompilerWorker<C> {
    fn drop(&mut self) {
        drop(self.jobs.take());
        if let Some(thread) = self.thread.take() { let _ = thread.join(); }
    }
}

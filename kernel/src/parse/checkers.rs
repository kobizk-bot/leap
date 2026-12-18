//! The checking threads. Each is a long-lived thread with a stack of
//! [`super::STACK_BYTES`] that runs one batch worker at a time and then waits
//! for the next, so a thread and its allocator heap serve batch after batch.

use std::sync::mpsc::{channel, Receiver, RecvError, Sender};
use std::sync::{Arc, Mutex, PoisonError};

use crate::storage::page_cache::unlock;

/// The value of work handed to a checking thread, received once the work is
/// done.
pub(crate) struct Handle<T>(Mutex<Receiver<T>>);

impl<T> Handle<T> {
    /// Wait for the value; an error when the work panicked.
    pub(super) fn wait(self) -> Result<T, RecvError> {
        self.0.into_inner().unwrap_or_else(PoisonError::into_inner).recv()
    }
}

/// Work for a checking thread, run on the thread it was sent to (`deliver`).
enum Task {
    /// A checking worker's run, whose outcome goes to `sender`. The work is declared first, so a task dropped without
    /// being run drops the work's captures before its sender, and so before the receiver can see a disconnect.
    Check { work: super::Work, sender: Sender<super::Outcome> },
    /// A test's work and the channel its value goes to (`Checkers::run_test`).
    #[cfg(test)]
    Test(Box<dyn FnOnce(&Pool, &Thread) -> bool + Send>),
}

/// Run `task` on `thread` of `checkers`, then send its value: whether the thread may run later work.
fn deliver(task: Task, checkers: &Checkers, thread: &Thread) -> bool {
    match task {
        Task::Check { work, sender } => send(work.run(), sender, checkers.pool(), thread),
        #[cfg(test)]
        Task::Test(task) => task(checkers.pool(), thread),
    }
}

/// Send a work's value from `thread` of `pool`, the work having returned it and whether the thread may run later work.
/// The work's captures are gone when it returns, or when its unwind has left it, while `sender` still holds the channel
/// open: whoever receives the value or the disconnect finds them disposed of.
fn send<T>((value, reusable): (T, bool), sender: Sender<T>, pool: &Pool, thread: &Thread) -> bool {
    // Idle before the value is sent, so that whoever receives it finds
    // this thread available for its next batch.
    if reusable {
        pool.idle(thread);
    }
    let _ = sender.send(value);
    reusable
}

/// A checking thread, addressed by the channel of its tasks.
#[derive(Clone)]
struct Thread(Sender<Task>);

/// Checking threads that serve one work after another.
pub struct Pool {
    /// The idle threads, the most recently idle last.
    idle: Mutex<Vec<Thread>>,
    /// The name of the pool's threads; the process's pool has none, and its threads are named `check`.
    name: Option<String>,
}

/// The checking threads of the process ([`Checkers::Process`]).
static CHECKERS: Pool = Pool::new();

/// The checking threads an input's batches run on (`Input::bind_checkers`), held by the input and by each of the
/// threads.
#[derive(Clone)]
pub enum Checkers {
    /// The process's.
    Process,
    /// A pool of their own ([`pool`]): the checks of the inputs bound to it run on it, and no others do.
    Own(Arc<Pool>),
}

/// A pool of checking threads of its own, named `name`.
pub fn pool(name: String) -> Checkers {
    Checkers::Own(Arc::new(Pool { idle: Mutex::new(Vec::new()), name: Some(name) }))
}

impl Pool {
    const fn new() -> Self {
        Self { idle: Mutex::new(Vec::new()), name: None }
    }

    fn idle(&self, thread: &Thread) {
        let mut idle = self.idle.lock().unwrap_or_else(PoisonError::into_inner);
        idle.push(thread.clone());
        unlock(idle);
    }
}

impl Checkers {
    fn pool(&self) -> &Pool {
        match self {
            Checkers::Process => &CHECKERS,
            Checkers::Own(pool) => pool,
        }
    }

    /// Run `work` on the most recently idle thread of the pool, or on a new one
    /// when none is idle. `work` yields its value and whether its thread may run
    /// later work; a thread that may not ends after it. The handle yields the
    /// value, or an error when `work` panicked, which also ends the thread.
    ///
    /// `work`'s captures are disposed of before its handle can observe anything: on return and on unwind before the
    /// value is sent or the sender drops, and when the work is never run, before the sender drops. An error to
    /// start a thread is returned only after the work, never run, has been dropped. A capture `work` returns in its
    /// value lives on in it: the kernel's workers return none of their forks (`worker_run`, `recheck_run`).
    pub(super) fn run(&self, work: super::Work) -> std::io::Result<Handle<super::Outcome>> {
        let (sender, receiver) = channel();
        self.start(Task::Check { work, sender })?;
        Ok(Handle(Mutex::new(receiver)))
    }

    /// Send `task` to the most recently idle thread of the pool, or to a new one when none is idle; an error to start
    /// a thread is returned only after the task, never run, has been dropped.
    fn start(&self, mut task: Task) -> std::io::Result<()> {
        // Under a test's spawn plan the pool is empty: every work starts a thread.
        #[cfg(test)]
        let idle = !tests::planned();
        #[cfg(not(test))]
        let idle = true;
        while idle {
            let mut threads = self.pool().idle.lock().unwrap_or_else(PoisonError::into_inner);
            let idle = threads.pop();
            unlock(threads);
            let Some(thread) = idle else { break };
            // An idle thread waits for tasks until the process ends. A send fails
            // only to a thread that has ended, and hands the task back, to be tried on the next.
            match thread.0.send(task) {
                Ok(()) => return Ok(()),
                Err(returned) => task = returned.0,
            }
        }
        let (tasks, queue) = channel::<Task>();
        let thread = Thread(tasks);
        // The queue is alive, so the send succeeds.
        let _ = thread.0.send(task);
        // A thread that does not start drops its closure, with the queue and the task in it, before the error returns.
        spawn(self.clone(), move |checkers| serve(queue, checkers, thread))
    }
}

/// Deliver the tasks `queue` receives on `thread` of `checkers`, one after another, until one may not be followed or
/// the queue's senders are gone.
fn serve(queue: Receiver<Task>, checkers: Checkers, thread: Thread) {
    loop {
        match queue.recv() {
            Ok(task) => {
                if !deliver(task, &checkers, &thread) {
                    return;
                }
            }
            Err(_) => return,
        }
    }
}

/// Start a checking thread of `checkers`, named as their pool's threads are, running `body`.
fn spawn(checkers: Checkers, body: impl FnOnce(Checkers) + Send + 'static) -> std::io::Result<()> {
    #[cfg(test)]
    tests::check_spawn()?;
    let name = checkers.pool().name.clone().unwrap_or_else(|| "check".into());
    std::thread::Builder::new().name(name).stack_size(super::STACK_BYTES).spawn(move || body(checkers)).map(drop)
}

#[cfg(test)]
include!("../../tests/unit/parse/checkers.rs");

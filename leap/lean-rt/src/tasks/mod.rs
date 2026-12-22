//! Lean's task manager (`runtime/object.cpp`'s `task_manager`): tasks, promises, their dependents, waits,
//! cancellation, and the blocking primitives (sleep, mutexes, condition variables, blocking system calls).
//!
//! Every task runs on one OS thread. Shared tasks can be awaited and resolved by another runtime. An asynchronous task runs on a fiber of its own, a stack and a saved context, so that it can block
//! without stalling the others: a wait on a task without its value, a contended mutex, a condition variable, a sleep
//! or a blocking system call suspends the running fiber and runs another that can run, and when none can, runs the
//! event loop ([`crate::prims::uv`]), whose callbacks (timers, sockets, finished system calls) make fibers runnable
//! again. Dedicated tasks start immediately. Regular tasks start at the next scheduling point, highest priority
//! first and in arrival order within each priority.
//!
//! A `TASK` cell holds a value (null until resolved) and an action (its source, function and priority). A failed task
//! publishes its error string as the value with a scalar failure marker in the action field.
//! An unobserved result stays local to its scheduler. Before a completed task crosses runtimes, its host value is
//! converted to a lasting one; a task already observed by another runtime converts its result before completion.
//! While its action runs, or while its promise is unresolved, the action field holds `Unit`. A pending task waiting on another is one of its dependents ([`Tasks::dependents`]); resolving a task
//! runs its `sync` dependents at once and queues the others, as stock's `resolve` does.
pub(crate) mod fiber;
mod sync;
mod blocking;

pub use blocking::{WorkReceiver, WorkSender, background_task, background_work, blocking};
pub(crate) use blocking::Completion;

use crate::interp::{Host, R, Rt, Trap, trap};
use crate::obj::*;
use crate::prims::sys::stored;
use crate::typed::Erased;
use std::collections::VecDeque;
use std::ffi::c_void;
use std::sync::{Condvar, LazyLock, Mutex};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

static COMPLETION_GENERATION: AtomicU64 = AtomicU64::new(0);
static COMPLETION_WAIT: LazyLock<(Mutex<()>, Condvar)> = LazyLock::new(|| (Mutex::new(()), Condvar::new()));
static NEXT_RUNTIME_ID: AtomicUsize = AtomicUsize::new(1);
/// Cross-runtime state tracked per process: live runtimes by identity, and active [`PublishedObj::new`] handoffs per
/// process ID (which may carry a pending promise to a thread whose runtime has not been created yet). A task or
/// handoff of another process (one a lane was forked from, whose threads the fork did not copy) completes in no thread
/// of this process.
#[derive(Default)]
struct SharedState {
    runtimes: rustc_hash::FxHashMap<usize, (u32, bool)>,
    in_transit: rustc_hash::FxHashMap<u32, usize>,
}

static SHARED_STATE: LazyLock<Mutex<SharedState>> = LazyLock::new(Default::default);
const FAILED_ACTION: usize = 1;

pub(crate) fn transit_enter(pid: u32) {
    *SHARED_STATE.lock().unwrap().in_transit.entry(pid).or_insert(0) += 1;
}

pub(crate) fn transit_leave(pid: u32) {
    {
        let mut state = SHARED_STATE.lock().unwrap();
        if let Some(count) = state.in_transit.get_mut(&pid) {
            *count -= 1;
            if *count == 0 {
                state.in_transit.remove(&pid);
            }
        }
    }
    notify_shared_completion();
}

/// Wake schedulers that have a waiter or dependent of a task completed on another runtime.
pub(crate) fn notify_shared_completion() {
    let (waiting, changed) = &*COMPLETION_WAIT;
    let _guard = waiting.lock().unwrap();
    COMPLETION_GENERATION.fetch_add(1, Ordering::Release);
    changed.notify_all();
}

/// The host's own state of a task (see [`Host::switch_task`]).
#[derive(Default)]
pub struct HostState(pub Option<Box<dyn std::any::Any>>);

/// The runtime state a fiber runs with, kept here while it is suspended: the interpreter's frames and stack, the
/// heartbeat count, the standard streams (thread-local in stock) and the host's state.
struct Context {
    stack: crate::interp::Stack,
    frames: Vec<u32>,
    beats: u64,
    import_thunks: bool,
    streams: [Option<Obj>; 3],
    host: HostState,
}

impl Context {
    fn new(stack: crate::interp::Stack) -> Context {
        Context { stack, frames: Vec::new(), beats: 0, import_thunks: false, streams: [None, None, None], host: HostState::default() }
    }
}

struct Fiber {
    /// Its machine stack; the first fiber is the thread itself.
    stack: Option<fiber::Stack>,
    sp: fiber::Sp,
    ctx: Context,
    /// Whether it waits to be woken.
    blocked: bool,
    /// Whether it is in [`Scheduler::runnable`].
    queued: bool,
    /// The event-loop notice of this fiber's background work, if it waits for one.
    io_request: Option<std::rc::Rc<std::cell::Cell<bool>>>,
    /// What it runs first, taking the runtime.
    start: Option<Box<dyn FnOnce(*mut c_void)>>,
    /// The task whose value this fiber computes, if it is not the original thread.
    task: Option<Obj>,
}

/// The fibers: the thread's own, then one per dedicated task that has not finished.
#[derive(Default)]
struct Scheduler {
    fibers: Vec<Option<Fiber>>,
    current: usize,
    /// The fibers that can run, in the order they became runnable, each once.
    runnable: VecDeque<usize>,
    /// Stacks of finished fibers, for new ones.
    pool: Vec<(fiber::Stack, crate::interp::Stack)>,
    /// A finished fiber, whose stacks go to the pool once another runs.
    finished: Option<usize>,
    /// A panic of a fiber, raised again in the fiber that runs next.
    panic: Option<Box<dyn std::any::Any + Send>>,
}

/// The task manager's state.
#[derive(Default)]
pub struct Tasks {
    pub(crate) id: usize,
    /// The tasks (owned) waiting on each pending task, by its address (with the source task kept alive).
    dependents: rustc_hash::FxHashMap<usize, (Obj, Vec<Obj>)>,
    /// Tasks that can start, owned by the scheduler.
    ready: [VecDeque<Obj>; DEDICATED],
    /// Promise results published by the event loop. Their dependents can run once the callbacks return.
    event_completions: VecDeque<Obj>,
    /// The fibers waiting on each pending task, by its address (with the waited-on task kept alive).
    waiters: rustc_hash::FxHashMap<usize, (Obj, Vec<usize>)>,
    seen_completion: u64,
    /// The tasks `IO.cancel` cancelled (owned), by address.
    canceled: rustc_hash::FxHashMap<usize, Obj>,
    /// The host's state of each scheduled task that has not started ([`Host::task_context`]), by address: the task
    /// is owned by a queue, a source's dependents or a fiber while its entry lasts.
    contexts: rustc_hash::FxHashMap<usize, HostState>,
    sched: Scheduler,
    pub(crate) sync: sync::Waits,
}

/// Only the thread running a command can park its runtime. Nested
/// waits and a command entered without a runtime have nothing to undo.
pub(crate) fn while_parked<T>(id: usize, wait: impl FnOnce() -> T) -> T {
    struct Resume(usize);
    impl Drop for Resume {
        fn drop(&mut self) {
            if let Some((_, active)) = SHARED_STATE.lock().unwrap().runtimes.get_mut(&self.0) {
                *active = true;
            }
        }
    }

    let parked = id != 0 && SHARED_STATE.lock().unwrap().runtimes.get_mut(&id)
        .is_some_and(|(_, active)| std::mem::take(active));
    let _resume = parked.then(|| {
        notify_shared_completion();
        Resume(id)
    });
    wait()
}

impl Tasks {
    pub(crate) fn new() -> Self {
        let mut tasks = Self::default();
        tasks.id = NEXT_RUNTIME_ID.fetch_add(1, Ordering::Relaxed);
        assert!(tasks.id <= MAX_RUNTIME_ID, "runtime identity exhausted");
        SHARED_STATE.lock().unwrap().runtimes.insert(tasks.id, (std::process::id(), true));
        tasks
    }
    pub fn owner_id(&self) -> usize { self.id }
    pub fn is_active(&self) -> bool {
        SHARED_STATE.lock().unwrap().runtimes.get(&self.id).is_some_and(|(_, running)| *running)
    }
    /// A runtime parked outside its command jobs cannot resolve a promise.
    /// Keep its identity registered so shared tasks still name their owner.
    pub fn set_active(&mut self, active: bool) {
        if let Some((_, running)) = SHARED_STATE.lock().unwrap().runtimes.get_mut(&self.id) {
            *running = active;
        }
        if !active { notify_shared_completion(); }
    }
    /// Whether the scheduler still has queued, dependent, waiting, or suspended cooperative tasks.
    pub fn has_pending(&self) -> bool {
        self.ready.iter().any(|q| !q.is_empty())
            || !self.dependents.is_empty()
            || !self.event_completions.is_empty()
            || !self.waiters.is_empty()
            || !self.sched.runnable.is_empty()
            || self.sched.fibers.iter().enumerate().any(|(i, f)| i != self.sched.current && i != 0 && f.is_some())
    }
    /// Discard queued tasks and suspended fibers whose elaboration context is ending.
    pub fn end_declaration(&mut self) {
        for queue in &mut self.ready {
            for task in queue.drain(..) {
                self.contexts.remove(&(task.borrow().addr()));
            }
        }
        self.event_completions.clear();
        let s = &mut self.sched;
        for i in 1..s.fibers.len() {
            // Its frames hold references that are never released: the fiber never runs again.
            if i != s.current && let Some(f) = s.fibers[i].take() && let Some(stack) = f.stack {
                s.recycle(stack, f.ctx.stack);
            }
        }
        s.runnable.clear();
        self.waiters.clear();
        self.sync.clear();
        self.canceled.clear();
    }
}

// Fibers.

impl Scheduler {
    /// Only the stack the next spawn will pop keeps any pages, even after a burst of tasks.
    fn recycle(&mut self, stack: fiber::Stack, mut interp: crate::interp::Stack) {
        if let Some((idle, _)) = self.pool.last() {
            idle.release(false);
        }
        stack.release(true);
        interp.release();
        self.pool.push((stack, interp));
    }

    /// Queue fiber `f` to run, at the back or (`front`) the front, unless it is queued already.
    fn queue(&mut self, f: usize, front: bool) {
        let fb = self.fibers[f].as_mut().unwrap();
        if fb.queued {
            return;
        }
        fb.queued = true;
        if front { self.runnable.push_front(f) } else { self.runnable.push_back(f) }
    }
    /// The next fiber to run other than the running one.
    fn next(&mut self) -> Option<usize> {
        while let Some(f) = self.runnable.pop_front() {
            if let Some(fb) = self.fibers[f].as_mut() {
                fb.queued = false;
                if f != self.current {
                    return Some(f);
                }
            }
        }
        None
    }
}

/// The running fiber's index, making the thread's own fiber the first when none has run yet.
fn current<H: Host>(rt: &mut Rt<H>) -> usize {
    let s = &mut rt.tasks.sched;
    if s.fibers.is_empty() {
        s.fibers.push(Some(Fiber { stack: None, sp: std::ptr::null_mut(), ctx: Context::new(crate::interp::Stack::none()), blocked: false, queued: false, io_request: None, start: None, task: None }));
    }
    s.current
}

/// Exchange the runtime's state with context `ctx`.
fn swap_context<H: Host>(rt: &mut Rt<H>, ctx: &mut Context, saving: bool) {
    std::mem::swap(&mut rt.stack, &mut ctx.stack);
    std::mem::swap(&mut rt.frames, &mut ctx.frames);
    std::mem::swap(&mut rt.import_thunks, &mut ctx.import_thunks);
    let beats = if saving { H::heartbeats(rt) } else { 0 };
    // The host swaps each fiber's fractional work with its registers.
    // Only the whole counter is thread-local. IO.setNumHeartbeats would
    // also discard the fraction of the task that is about to resume.
    crate::obj::set_heartbeats(ctx.beats);
    ctx.beats = beats;
    let streams = rt.io.take_streams();
    rt.io.set_streams(std::mem::replace(&mut ctx.streams, streams));
}

/// Suspend the running fiber and run fiber `next`; return when the running fiber runs again.
fn switch_to<H: Host>(rt: &mut Rt<H>, next: usize) {
    let cur = rt.tasks.sched.current;
    debug_assert_ne!(cur, next);
    // The running fiber's state goes to its context, then the next one's comes out of its own.
    let mut ctx = std::mem::replace(&mut rt.tasks.sched.fibers[cur].as_mut().unwrap().ctx, Context::new(crate::interp::Stack::none()));
    let next_top = rt.tasks.sched.fibers[next].as_ref().unwrap().stack.as_ref().map(|s| s.top());
    let mut next_ctx = std::mem::replace(&mut rt.tasks.sched.fibers[next].as_mut().unwrap().ctx, Context::new(crate::interp::Stack::none()));
    // `ctx` holds an empty state; exchanging it takes the running fiber's out of the runtime, and exchanging the next
    // fiber's puts it in.
    swap_context(rt, &mut ctx, true);
    let finished = rt.tasks.sched.finished == Some(cur);
    H::switch_task(rt, &mut ctx.host, &mut next_ctx.host, finished, next_top);
    std::mem::swap(&mut ctx, &mut next_ctx);
    swap_context(rt, &mut ctx, false);
    // `next_ctx` is the running fiber's state now; `ctx` is the empty one the next fiber's took the place of.
    rt.tasks.sched.fibers[cur].as_mut().unwrap().ctx = next_ctx;
    drop(ctx);
    rt.tasks.sched.current = next;
    let save: *mut fiber::Sp = &mut rt.tasks.sched.fibers[cur].as_mut().unwrap().sp;
    let to = rt.tasks.sched.fibers[next].as_ref().unwrap().sp;
    crate::segv::run_on(rt.tasks.sched.fibers[next].as_ref().unwrap().stack.as_ref().map(|s| s.guard()));
    unsafe { fiber::switch(save, to) };
    resumed(rt);
}

/// After a fiber resumes: the stacks of a finished one go to the pool, and a panic of another is raised here.
fn resumed<H: Host>(rt: &mut Rt<H>) {
    let s = &mut rt.tasks.sched;
    if let Some(i) = s.finished.take() {
        s.runnable.retain(|&x| x != i);
        if let Some(f) = s.fibers[i].take() {
            let stack = f.stack.expect("a finished fiber's own stack");
            s.recycle(stack, f.ctx.stack);
        }
    }
    if let Some(p) = s.panic.take() {
        std::panic::resume_unwind(p);
    }
}

extern "C" fn fiber_entry<H: Host>(arg: usize) -> ! {
    let rt = unsafe { &mut *(arg as *mut Rt<H>) };
    resumed(rt);
    let cur = rt.tasks.sched.current;
    let start = rt.tasks.sched.fibers[cur].as_mut().unwrap().start.take().expect("a fiber's start");
    if let Err(p) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| start(arg as *mut c_void))) {
        rt.tasks.sched.panic = Some(p);
    }
    // Finished: the fiber that runs next frees this one's stacks.
    let s = &mut rt.tasks.sched;
    s.finished = Some(cur);
    let next = s.next().unwrap_or_else(|| {
        // None can run: a blocked fiber runs, to find that out itself (the thread's own, which a wait always reaches).
        (0..s.fibers.len()).find(|&i| i != cur && s.fibers[i].is_some()).expect("a fiber besides a finished one")
    });
    switch_to(rt, next);
    unreachable!("a finished fiber resumed")
}

/// Start a fiber running `run` for task `t` (owned by the fiber) from the host's state `host`, before the running
/// fiber continues. A failure of `run` is the task's: the waits on it fail with it.
fn spawn<H: Host>(rt: &mut Rt<H>, task: Obj, host: HostState, run: impl FnOnce(&mut Rt<H>) -> R<()> + 'static) {
    let failed_task = task.clone();
    let cur = current(rt);
    let (stack, interp) = rt.tasks.sched.pool.pop().unwrap_or_else(|| (fiber::Stack::new(), crate::interp::Stack::new()));
    let sp = fiber::prepare(&stack, fiber_entry::<H>, rt as *mut Rt<H> as usize);
    let start: Box<dyn FnOnce(*mut c_void)> = Box::new(move |rt: *mut c_void| {
        let rt = unsafe { &mut *(rt as *mut Rt<H>) };
        if let Err(e) = run(rt) {
            fail_task(rt, failed_task.borrow(), e);
        }
    });
    let s = &mut rt.tasks.sched;
    let mut ctx = Context::new(interp);
    ctx.host = host;
    let fiber = Fiber { stack: Some(stack), sp, ctx, blocked: false, queued: false, io_request: None, start: Some(start), task: Some(task) };
    let id = match s.fibers.iter().position(|f| f.is_none()) {
        Some(i) => {
            s.fibers[i] = Some(fiber);
            i
        }
        None => {
            s.fibers.push(Some(fiber));
            s.fibers.len() - 1
        }
    };
    s.queue(cur, true);
    switch_to(rt, id);
}

/// Give task `t` (borrowed) value `v` (consumed) and run what waits on it.
fn complete<H: Host>(rt: &mut Rt<H>, t: Ref<'_>, v: Obj) -> R<()> {
    let lasting = lasting_without_conversion(rt, v.borrow());
    match t.task_try_publish_local(v) {
        TaskLocalPublish::Published => {
            if lasting { t.task_mark_result_converted(); }
        }
        TaskLocalPublish::Observed(v) => {
            let v = stored(rt, t, v)?;
            v.mark_mt();
            t.task_mark_result_converted();
            if t.task_publish(v) { notify_shared_completion(); }
        }
        TaskLocalPublish::AlreadyResolved => panic!("a task resolves once"),
    }
    run_dependents(rt, t)
}

fn lasting_without_conversion<H: Host>(rt: &Rt<H>, value: Ref<'_>) -> bool {
    !rt.host.can_hold_local_handles() || value.is_scalar() || value.is_persistent()
}

/// Suspend the running fiber until something wakes it, running the others meanwhile and the event loop when none can
/// run. Fails when nothing can wake it: no fiber can run and the loop has nothing to wait for.
pub(crate) fn block<H: Host>(rt: &mut Rt<H>) -> R<()> {
    let cur = current(rt);
    rt.tasks.sched.fibers[cur].as_mut().unwrap().blocked = true;
    let result = (|| {
        while rt.tasks.sched.fibers[cur].as_ref().unwrap().blocked {
            if let Some(next) = rt.tasks.sched.next() {
                switch_to(rt, next);
            } else if !run_ready(rt)? {
                if !rt.tasks.sched.fibers[cur].as_ref().unwrap().blocked { continue; }
                if process_shared_completions(rt, true)? { continue; }
                if shared_pending(rt) {
                    let before = COMPLETION_GENERATION.load(Ordering::Acquire);
                    crate::prims::uv::poll_nowait(rt)?;
                    if !rt.tasks.sched.fibers[cur].as_ref().unwrap().blocked { continue; }
                    if process_shared_completions(rt, true)? { continue; }
                    let (waiting, changed) = &*COMPLETION_WAIT;
                    let guard = waiting.lock().unwrap();
                    if COMPLETION_GENERATION.load(Ordering::Acquire) == before {
                        drop(changed.wait_timeout(guard, std::time::Duration::from_millis(10)).unwrap());
                    }
                } else if !crate::prims::uv::run_once(rt)? {
                    return trap("waiting on something no running task or event can bring about");
                }
            }
        }
        Ok(())
    })();
    rt.tasks.sched.fibers[cur].as_mut().unwrap().blocked = false;
    result
}

/// The tasks still running or queued when a program's `main` returns, run to their end, as stock's task manager
/// finalization (`lean_finalize_task_manager`, after `main`) waits for them: the other fibers, the queued tasks and the
/// event loop, until none is left or nothing can make progress.
pub fn finish<H: Host>(rt: &mut Rt<H>) -> R<()> {
    let cur = current(rt);
    loop {
        let s = &mut rt.tasks.sched;
        let others = s.fibers.iter().enumerate().any(|(i, f)| i != cur && f.is_some());
        if !others && rt.tasks.ready.iter().all(VecDeque::is_empty) {
            return Ok(());
        }
        // The running fiber runs again once the others wait or finish.
        s.queue(cur, false);
        if let Some(next) = s.next() {
            switch_to(rt, next);
        } else if !run_ready(rt)? && !crate::prims::uv::run_once(rt)? {
            return Ok(());
        }
    }
}

/// Make fiber `f` runnable if it waits.
pub(crate) fn wake<H: Host>(rt: &mut Rt<H>, f: usize) {
    let s = &mut rt.tasks.sched;
    if let Some(Some(fb)) = s.fibers.get_mut(f) {
        if fb.blocked {
            fb.blocked = false;
            if f != s.current {
                s.queue(f, false);
            }
        }
    }
}

/// The running fiber, for waits to register.
pub(crate) fn running<H: Host>(rt: &mut Rt<H>) -> usize {
    current(rt)
}

fn wake_waiters<H: Host>(rt: &mut Rt<H>, t: Ref<'_>) {
    if let Some((_, ws)) = rt.tasks.waiters.remove(&t.addr()) {
        for w in ws {
            wake(rt, w);
        }
    }
}

/// Deliver a shared task's completion to the dependents and fibers owned by this scheduler.
fn process_shared_completions<H: Host>(rt: &mut Rt<H>, force: bool) -> R<bool> {
    let generation = COMPLETION_GENERATION.load(Ordering::Acquire);
    if !force && rt.tasks.seen_completion == generation { return Ok(false); }
    rt.tasks.seen_completion = generation;
    let mut changed = false;
    let sources: Vec<Obj> = rt.tasks.dependents.values().map(|(t, _)| t.clone()).collect();
    for task in sources {
        match value(rt, task.borrow()) {
            Ok(Some(_)) => {
                run_dependents(rt, task.borrow())?;
                changed = true;
            }
            Err(error) => {
                wake_waiters(rt, task.borrow());
                for dependent in rt.tasks.dependents.remove(&task.borrow().addr()).map_or_else(Vec::new, |(_, deps)| deps) {
                    fail_task(rt, dependent.borrow(), Trap(error.0.clone()));
                }
                changed = true;
            }
            Ok(None) => {}
        }
    }
    let waiters: Vec<Obj> = rt.tasks.waiters.values().map(|(t, _)| t.clone()).collect();
    for task in waiters {
        if !matches!(value(rt, task.borrow()), Ok(None)) {
            wake_waiters(rt, task.borrow());
            changed = true;
        }
    }
    Ok(changed)
}

impl Drop for Tasks {
    fn drop(&mut self) {
        SHARED_STATE.lock().unwrap().runtimes.remove(&self.id);
        notify_shared_completion();
    }
}

fn task_may_complete_remotely(task: Ref<'_>, my_id: usize, here: u32, state: &SharedState) -> bool {
    if !task.task_has_foreign_observer() {
        return false;
    }
    let owner = task.task_owner();
    let has_other_thread = || {
        state.runtimes.iter().any(|(&id, &(pid, active))| id != my_id && pid == here && active)
            || state.in_transit.get(&here).copied().unwrap_or(0) > 0
    };
    if owner == my_id {
        task.task_action_scalar().is_some() && task.task_has_shared_resolver() && has_other_thread()
    } else if owner == ESCAPED_CONTEXT {
        has_other_thread()
    } else {
        state.runtimes.get(&owner) == Some(&(here, true))
    }
}

/// Whether a task this runtime waits on is pending on another thread of this process, which may complete it: one of
/// another runtime made in this process, or a promise of this runtime whose resolver (`PROMISE`) was shared across
/// threads while another runtime or handoff lives in this process. Storing only a promise's read-only `Task` handle in
/// a shared cell sets foreign observation without sharing its resolver, so a leaked local promise fails instead of
/// waiting forever.
fn shared_pending<H: Host>(rt: &Rt<H>) -> bool {
    let state = SHARED_STATE.lock().unwrap();
    let here = std::process::id();
    rt.tasks.waiters.values().map(|(t, _)| t.borrow())
        .chain(rt.tasks.dependents.values().map(|(t, _)| t.borrow()))
        .any(|task| task_may_complete_remotely(task, rt.tasks.id, here, &state))
}

// Tasks.

/// A scheduled task has its own heartbeat count and, as a thread of its own in stock would, the process's standard
/// streams. Synchronous continuations keep the caller's.
pub(crate) fn with_task<H: Host, T>(rt: &mut Rt<H>, isolated: bool, action: impl FnOnce(&mut Rt<H>) -> R<T>) -> R<T> {
    H::task_begin(rt, isolated);
    let saved = isolated.then(|| {
        let saved = crate::obj::heartbeats();
        crate::obj::set_heartbeats(0);
        (saved, rt.io.take_streams())
    });
    let result = action(rt);
    H::task_end(rt);
    if let Some((heartbeats, streams)) = saved {
        crate::obj::set_heartbeats(heartbeats);
        rt.io.set_streams(streams);
    }
    result
}

// Task action tags. An action carries its source (Unit for START), its function and its scheduling priority.
const BIND: u8 = 1;
const IO: u8 = 2;
const FORWARD: u8 = 4;
const SYNC: u8 = 8;
const START: u8 = 16;

/// Lean's priorities 0–8 use the worker pool. Larger priorities request a dedicated worker.
const DEDICATED: usize = 9;

fn priority(value: Obj) -> usize {
    // Lean passes the unboxed priority to an unsigned C argument.
    (value.borrow().unbox() as u32).min(DEDICATED as u32) as usize
}

fn action(kind: u8, source: Obj, function: Obj, priority: usize) -> Obj {
    Obj::ctor(kind, [source, function, Obj::scalar(priority)], 0)
}

/// A pending task stays single-threaded until published across runtimes by `mark_mt` or `mark_persistent`.
pub(super) fn pending_task<H: Host>(rt: &mut Rt<H>, action: Obj) -> Obj {
    Obj::pending_task(action, rt.tasks.id)
}

fn pure_task<H: Host>(rt: &mut Rt<H>, result: Obj) -> Obj {
    let lasting = lasting_without_conversion(rt, result.borrow());
    let task = Obj::completed_task(result, rt.tasks.id);
    if lasting { task.borrow().task_mark_result_converted(); }
    task
}

/// A completed task's value, without running any work. The payload
/// of a failed task is its trap text, never a value of the result type.
pub fn try_result(task: Ref<'_>) -> R<Option<Ref<'_>>> {
    let Some(value) = task.task_result() else { return Ok(None) };
    if task.task_action_scalar() == Some(FAILED_ACTION) {
        return Err(Trap(value.str().to_owned()));
    }
    Ok(Some(value))
}

fn value<H: Host>(_rt: &Rt<H>, task: Ref<'_>) -> R<Option<Obj>> {
    Ok(try_result(task)?.map(Ref::to_owned))
}

/// Execute a ready action. For a bind whose resulting task is pending, the next action forwards its value.
fn advance<H: Host>(rt: &mut Rt<H>, task: Ref<'_>) -> R<()> {
    let state = task.task_replace_action(Obj::scalar(0));
    let a = state.borrow();
    let kind = a.tag();
    let argument = if kind & START != 0 {
        Obj::scalar(0)
    } else {
        a.field(0).task_result_owned().expect("completed source task")
    };
    let result = if kind & FORWARD != 0 {
        argument
    } else {
        let f = a.field(1).to_owned();
        with_task(rt, kind & SYNC == 0, |rt| {
            if kind & (START | IO) == IO { rt.apply_obj(f, [argument, Obj::scalar(0)]) } else { rt.apply_obj(f, [argument]) }
        })?
    };
    flush_dropped_promises(rt)?;
    if kind & BIND == 0 {
        return complete(rt, task, result);
    }
    let inner = result;
    if let Some(res) = value(rt, inner.borrow())? {
        return complete(rt, task, res);
    }
    let forward = action(FORWARD | (kind & (SYNC | IO)), inner.clone(), Obj::scalar(0), a.field(2).unbox());
    let rc = task.ref_count();
    if rc < 0 {
        forward.mark_mt();
    } else if rc == 0 {
        forward.borrow().lasting();
    }
    drop(task.task_replace_action(forward));
    wait_on(rt, inner.borrow(), task);
    process_shared_completions(rt, false)?;
    Ok(())
}

/// Keep the pending task until its source completes. The action holds the source alive.
fn wait_on<H: Host>(rt: &mut Rt<H>, source: Ref<'_>, task: Ref<'_>) {
    if source.task_result().is_none() && source.task_owner() != rt.tasks.id {
        source.task_observe();
    }
    rt.tasks.dependents.entry(source.addr()).or_insert_with(|| (source.to_owned(), Vec::new())).1.push(task.to_owned());
    rt.tasks.seen_completion = u64::MAX;
}

fn fail_task<H: Host>(rt: &mut Rt<H>, task: Ref<'_>, error: Trap) {
    let mut failed = vec![task.to_owned()];
    while let Some(task) = failed.pop() {
        let t = task.borrow();
        rt.tasks.contexts.remove(&t.addr());
        let message = Obj::string(&error.0);
        message.mark_mt();
        drop(t.task_replace_action(Obj::scalar(FAILED_ACTION)));
        t.task_mark_result_converted();
        t.task_mark_result_stable();
        let observed = t.task_publish(message);
        wake_waiters(rt, t);
        if let Some((_, deps)) = rt.tasks.dependents.remove(&t.addr()) {
            failed.extend(deps);
        }
        if observed { notify_shared_completion(); }
    }
}

/// Schedule a dependent after its source gets its value. Synchronous continuations, and a bind's step forwarding
/// the value of the task its function returned (which runs no Lean code), run in the resolver.
fn schedule<H: Host>(rt: &mut Rt<H>, task: Obj) -> R<()> {
    let action = task.borrow().task_action_owned();
    let kind = action.borrow().tag();
    if kind & IO == 0 && task.borrow().is_sole_reference() {
        rt.tasks.contexts.remove(&task.borrow().addr());
        return Ok(());
    }
    if kind & (SYNC | FORWARD) == 0 {
        let priority = action.borrow().field(2).unbox();
        if priority == DEDICATED {
            start_task(rt, task);
        } else {
            rt.tasks.ready[priority].push_back(task);
        }
        return Ok(());
    }
    if let Err(error) = advance(rt, task.borrow()) {
        fail_task(rt, task.borrow(), Trap(error.0.clone()));
        return Err(error);
    }
    Ok(())
}

fn run_dependents<H: Host>(rt: &mut Rt<H>, task: Ref<'_>) -> R<()> {
    wake_waiters(rt, task);
    let ready = rt.tasks.dependents.remove(&task.addr()).map_or_else(Vec::new, |(_, deps)| deps);
    let cancelled = rt.tasks.canceled.remove(&task.addr()).is_some();
    let mut error = None;
    // Stock links dependents at the head of each task's list.
    for t in ready.into_iter().rev() {
        if cancelled {
            cancel(rt, t.borrow());
        }
        if let Err(e) = schedule(rt, t) {
            error.get_or_insert(e);
        }
    }
    error.map_or(Ok(()), Err)
}

/// Dispatch dependents of promises dropped on this fiber, when not inside a libuv callback.
pub(crate) fn flush_dropped_promises<H: Host>(rt: &mut Rt<H>) -> R<()> {
    if crate::prims::uv::inside_run() {
        return Ok(());
    }
    run_dropped_promises(rt)
}

fn run_dropped_promises<H: Host>(rt: &mut Rt<H>) -> R<()> {
    for address in take_dropped_promises() {
        // A waiter or dependent owns the task. The address alone may refer to a freed cell.
        let task = rt.tasks.dependents.get(&address).map(|(t, _)| t.clone())
            .or_else(|| rt.tasks.waiters.get(&address).map(|(t, _)| t.clone()));
        if let Some(task) = task && task.borrow().task_result().is_some() {
            run_dependents(rt, task.borrow())?;
        }
    }
    Ok(())
}

/// A pure task whose only reference is the queue entry can be dropped.
fn start_task<H: Host>(rt: &mut Rt<H>, task: Obj) -> bool {
    let host = rt.tasks.contexts.remove(&task.borrow().addr()).expect("a scheduled task's host state");
    if task.borrow().is_sole_reference() && task.borrow().task_action_owned().borrow().tag() & IO == 0 {
        return false;
    }
    let running = task.clone();
    spawn(rt, task, host, move |rt| advance(rt, running.borrow()));
    true
}

/// Dispatch dependents of promises published by libuv. A continuation can suspend and dispatch further completions.
pub(crate) fn run_event_completions<H: Host>(rt: &mut Rt<H>) -> R<bool> {
    let mut dispatched = blocking::run_completed(rt) | process_shared_completions(rt, false)?;
    for i in 0..rt.tasks.sched.fibers.len() {
        if let Some(fiber) = &mut rt.tasks.sched.fibers[i]
            && fiber.io_request.as_ref().is_some_and(|notice| notice.get())
        {
            fiber.io_request = None;
            wake(rt, i);
            dispatched = true;
        }
    }
    while let Some(task) = rt.tasks.event_completions.pop_front() {
        dispatched = true;
        run_dependents(rt, task.borrow())?;
    }
    Ok(dispatched)
}

fn run_ready<H: Host>(rt: &mut Rt<H>) -> R<bool> {
    loop {
        run_dropped_promises(rt)?;
        process_shared_completions(rt, false)?;
        let Some(task) = rt.tasks.ready.iter_mut().rev().find_map(VecDeque::pop_front) else {
            return Ok(false);
        };
        if start_task(rt, task) {
            return Ok(true);
        }
    }
}

fn task_value<H: Host>(rt: &mut Rt<H>, task: Obj) -> R<Obj> {
    loop {
        if let Some(result) = value(rt, task.borrow())? {
            return Ok(result);
        }
        if run_ready(rt)? {
            continue;
        }
        let me = running(rt);
        let t = task.borrow();
        rt.tasks.waiters.entry(t.addr()).or_insert_with(|| (task.clone(), Vec::new())).1.push(me);
        if t.task_owner() != rt.tasks.id { t.task_observe(); }
        if !matches!(value(rt, t), Ok(None)) {
            unwatch(rt, t, me);
            continue;
        }
        let result = block(rt);
        unwatch(rt, t, me);
        result?;
    }
}

fn unwatch<H: Host>(rt: &mut Rt<H>, task: Ref<'_>, fiber: usize) {
    let key = task.addr();
    if let Some((_, waiters)) = rt.tasks.waiters.get_mut(&key) {
        waiters.retain(|&w| w != fiber);
        if waiters.is_empty() {
            rt.tasks.waiters.remove(&key);
        }
    }
}

/// Queue an action, or attach it to its source until that task completes.
fn submit<H: Host>(rt: &mut Rt<H>, kind: u8, source: Obj, f: Obj, priority: usize) -> R<Obj> {
    let ready = kind & START != 0 || value(rt, source.borrow())?.is_some();
    let wait_source = (!ready).then(|| source.clone());
    // Lean's alloc_task shares the whole action, including a pure source task and a
    // synchronous continuation that had to wait for its source.
    let action = action(kind, source, f, priority);
    action.borrow().mark_task_shared();
    let task = pending_task(rt, action);
    // A scheduled task starts from what its creator has now, whenever it runs; a synchronous continuation runs in
    // the task that resolves its source.
    if kind & SYNC == 0 {
        let host = H::task_context(rt);
        rt.tasks.contexts.insert(task.borrow().addr(), host);
    }
    if let Some(src) = wait_source {
        wait_on(rt, src.borrow(), task.borrow());
        process_shared_completions(rt, false)?;
    } else {
        schedule(rt, task.clone())?;
    }
    Ok(task)
}

fn map_or_bind<H: Host>(rt: &mut Rt<H>, kind: u8, source: Obj, f: Obj, prio: Obj, sync: u8) -> R<Obj> {
    if sync != 0 && let Some(val) = value(rt, source.borrow())? {
        let result = if kind & IO == 0 {
            rt.apply_obj(f, [val])?
        } else {
            with_task(rt, false, |rt| rt.apply_obj(f, [val, Obj::scalar(0)]))?
        };
        return Ok(if kind & BIND == 0 { pure_task(rt, result) } else { result });
    }
    submit(rt, kind | if sync == 0 { 0 } else { SYNC }, source, f, priority(prio))
}

crate::prim! {
    pub(crate) fn task_pure(rt, _t: Erased, v: Obj) -> Obj {
        Ok(pure_task(rt, v))
    }
}
crate::prim! {
    /// `Task.get (t)`, consuming `t`.
    pub(crate) fn task_get_own(rt, _t: Erased, t: Obj) -> Obj {
        crate::obj::mark_impure();
        task_value(rt, t)
    }
}
crate::prim! {
    /// `Task.map (f) (t) (prio) (sync)`.
    pub(crate) fn task_map(rt, _a: Erased, _b: Erased, f: Obj, t: Obj, prio: Obj, sync: u8) -> Obj {
        map_or_bind(rt, 0, t, f, prio, sync)
    }
}
crate::prim! {
    /// `Task.bind (t) (f) (prio) (sync)`.
    pub(crate) fn task_bind(rt, _a: Erased, _b: Erased, t: Obj, f: Obj, prio: Obj, sync: u8) -> Obj {
        map_or_bind(rt, BIND, t, f, prio, sync)
    }
}
crate::prim! {
    /// `Task.spawn (fn) (prio)`: the task of `fn ()`.
    pub(crate) fn task_spawn(rt, _t: Erased, f: Obj, prio: Obj) -> Obj {
        submit(rt, START, Obj::scalar(0), f, priority(prio))
    }
}
crate::prim! {
    /// `BaseIO.asTask (act) (prio) (world)`: the task of `act`'s result (a `BaseIO` action returns its value).
    pub(crate) fn io_as_task(rt, _t: Erased, act: Obj, prio: Obj, _w: Erased) -> Obj {
        submit(rt, START | IO, Obj::scalar(0), act, priority(prio))
    }
}
crate::prim! {
    /// `BaseIO.mapTask (f) (t) (prio) (sync) (world)`.
    pub(crate) fn io_map_task(rt, _a: Erased, _b: Erased, f: Obj, t: Obj, prio: Obj, sync: u8, _w: Erased) -> Obj {
        map_or_bind(rt, IO, t, f, prio, sync)
    }
}
crate::prim! {
    /// `BaseIO.bindTask (t) (f) (prio) (sync) (world)`.
    pub(crate) fn io_bind_task(rt, _a: Erased, _b: Erased, t: Obj, f: Obj, prio: Obj, sync: u8, _w: Erased) -> Obj {
        map_or_bind(rt, BIND | IO, t, f, prio, sync)
    }
}
crate::prim! {
    pub(crate) fn io_wait(rt, _t: Erased, t: Obj, _w: Erased) -> Obj {
        task_value(rt, t)
    }
}
crate::prim! {
    /// `IO.waitAny (tasks : @& List (Task α)) (h)`: the value of the first task of `tasks` to finish.
    pub(crate) fn io_wait_any(rt, _t: Erased, tasks: Ref, _h: Erased, _w: Erased) -> Obj {
        loop {
            let mut l = tasks;
            while !l.is_scalar() {
                if let Some(v) = value(rt, l.field(0))? {
                    return Ok(v);
                }
                l = l.field(1);
            }
            if run_ready(rt)? {
                continue;
            }
            let me = running(rt);
            let mut l = tasks;
            while !l.is_scalar() {
                let t = l.field(0);
                rt.tasks.waiters.entry(t.addr()).or_insert_with(|| (t.to_owned(), Vec::new())).1.push(me);
                if t.task_owner() != rt.tasks.id { t.task_observe(); }
                l = l.field(1);
            }
            let mut complete = false;
            l = tasks;
            while !l.is_scalar() {
                complete |= !matches!(value(rt, l.field(0)), Ok(None));
                l = l.field(1);
            }
            if complete {
                l = tasks;
                while !l.is_scalar() {
                    unwatch(rt, l.field(0), me);
                    l = l.field(1);
                }
                continue;
            }
            let result = block(rt);
            l = tasks;
            while !l.is_scalar() {
                unwatch(rt, l.field(0), me);
                l = l.field(1);
            }
            result?;
        }
    }
}
crate::prim! {
    /// `IO.getTaskState (t : @&)`: waiting (0), running (1) or finished (2).
    pub(crate) fn io_task_state(rt, _t: Erased, t: Ref, _w: Erased) -> u8 {
        if value(rt, t)?.is_some() {
            return Ok(2);
        }
        Ok(if t.task_action_scalar().is_none() { 0 } else { 1 })
    }
}
/// Mark task `t` cancelled.
fn cancel<H: Host>(rt: &mut Rt<H>, t: Ref<'_>) {
    rt.tasks.canceled.entry(t.addr()).or_insert_with(|| t.to_owned());
}
crate::prim! {
    /// `IO.cancel (t : @&)`: the task, and the tasks that come to depend on it, see `IO.checkCanceled` true.
    pub(crate) fn io_cancel(rt, _t: Erased, t: Ref, _w: Erased) -> Obj {
        if value(rt, t)?.is_none() {
            cancel(rt, t);
        }
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `IO.checkCanceled`: whether the running task was cancelled.
    pub(crate) fn io_check_canceled(rt, _w: Erased) -> bool {
        let cur = current(rt);
        let t = rt.tasks.sched.fibers[cur].as_ref().unwrap().task.as_ref();
        Ok(t.is_some_and(|task| rt.tasks.canceled.contains_key(&(task.borrow().addr()))))
    }
}

// Promises.

/// `IO.Promise α`: a cell holding its pending result task.
pub enum Promise {}

impl crate::obj::Erasable for Promise {}

/// A new promise. A promise owns its pending result task. Dropping the promise resolves an unfulfilled result to
/// `none`.
pub fn new_promise<H: Host>(rt: &mut Rt<H>) -> Obj<Promise> {
    let task = pending_task(rt, Obj::scalar(0));
    Obj::promise_in(task, *H::cell_context(rt))
}

/// A promise argument of a plain primitive: a promise cell, which holds its result task.
impl<'a> crate::typed::Plain for Ref<'a, Promise> {
    #[inline(always)]
    fn decode(w: u64) -> R<Self> { crate::typed::lent_as(w, |o| !o.is_scalar() && o.tag() == PROMISE, "a promise") }
}

impl<'a> Ref<'a, Promise> {
    /// The promise's result task.
    pub fn task(self) -> Ref<'a> {
        self.erase().promise_task_ref()
    }
    /// Whether the promise is resolved.
    pub fn is_resolved(self) -> bool {
        self.task().task_result().is_some()
    }
}

/// Resolve promise `p` with `v`, unless it is resolved already, and run the tasks waiting on it.
pub fn resolve<H: Host>(rt: &mut Rt<H>, p: Ref<'_, Promise>, v: Obj) -> R<()> {
    let task = p.task();
    if task.task_owner() != rt.tasks.id { task.task_observe(); }
    if task.task_result().is_some() {
        return Ok(());
    }
    let lasting = lasting_without_conversion(rt, v.borrow());
    let r = Obj::ctor(1, [v], 0);
    match task.task_try_publish_local(r) {
        TaskLocalPublish::Published => {
            if lasting { task.task_mark_result_converted(); }
        }
        TaskLocalPublish::Observed(r) => {
            let result = stored(rt, task, r)?;
            result.mark_mt();
            task.task_mark_result_converted();
            let Some(observed) = task.task_try_publish(result) else {
                return Ok(());
            };
            if observed { notify_shared_completion(); }
        }
        TaskLocalPublish::AlreadyResolved => return Ok(()),
    }
    if crate::prims::uv::inside_run() {
        // Keep Lean code outside the callback's foreign stack and its borrows of libuv objects.
        rt.tasks.event_completions.push_back(task.to_owned());
        Ok(())
    } else {
        run_dependents(rt, task)
    }
}
crate::prim! {
    pub(crate) fn promise_new(rt, _t: Erased, _h: Erased, _w: Erased) -> Obj<Promise> {
        let p = new_promise(rt);
        rt.note_ref_created(p.borrow().addr());
        Ok(p)
    }
}
crate::prim! {
    /// `IO.Promise.resolve (v) (p : @&) (world)`: the first resolution wins.
    pub(crate) fn promise_resolve(rt, _t: Erased, v: Obj, p: Ref<Promise>, _w: Erased) -> Obj {
        rt.note_promise_resolve(p.erase());
        resolve(rt, p, v)?;
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `IO.Promise.result? (p : @&)`.
    pub(crate) fn promise_result_opt(rt, _t: Erased, p: Ref<Promise>) -> Obj {
        Ok(p.task().to_owned())
    }
}
crate::prim! {
    /// `IO.Option.getOrBlock! [Nonempty α] (promise? : Option α)`.
    pub(crate) fn option_get_or_block(rt, _t: Erased, _h: Erased, option: Obj) -> Obj {
        let option = option.borrow();
        if option.is_scalar() { return trap("waiting on a dropped promise"); }
        Ok(option.field(0).to_owned())
    }
}

// Sleeping.

thread_local! {
    /// Active sleep timers on this thread: `(fiber, fired)` keyed by libuv timer handle address.
    static ALARMS: std::cell::RefCell<rustc_hash::FxHashMap<usize, (usize, std::rc::Rc<std::cell::Cell<bool>>)>> = std::cell::RefCell::new(Default::default());
}

extern "C" fn on_alarm<H: Host>(h: *mut c_void) {
    let addr = crate::prims::uv::UvHandle::of_callback(h).addr();
    let Some((f, fired)) = ALARMS.with(|a| a.borrow_mut().remove(&addr)) else { return };
    fired.set(true);
    crate::prims::uv::in_callback::<H>(|rt| {
        wake(rt, f);
        Ok(())
    });
}
/// Suspend the running task for `ms` milliseconds, the others running meanwhile.
pub fn sleep<H: Host>(rt: &mut Rt<H>, ms: u64) -> R<()> {
    let h = match crate::prims::uv::UvHandle::timer() {
        Ok(h) => h,
        Err(initialized) => return trap(format!("initializing sleep timer: {initialized}")),
    };
    let fired = std::rc::Rc::new(std::cell::Cell::new(false));
    ALARMS.with(|a| a.borrow_mut().insert(h.addr(), (running(rt), std::rc::Rc::clone(&fired))));
    let started = h.timer_start(on_alarm::<H>, ms, 0);
    if started != 0 {
        ALARMS.with(|a| a.borrow_mut().remove(&h.addr()));
        h.close();
        return trap(format!("starting sleep timer: {started}"));
    }
    let mut r = Ok(());
    while !fired.get() && r.is_ok() {
        r = block(rt);
    }
    ALARMS.with(|a| a.borrow_mut().remove(&h.addr()));
    h.timer_stop();
    h.close();
    r
}
crate::prim! {
    /// `dbgSleep (ms) (f)`: `IO.sleep`'s implementation; the task sleeps, the others run.
    pub(crate) fn dbg_sleep(rt, _t: Erased, ms: u32, f: Obj) -> Obj {
        sleep(rt, ms as u64)?;
        rt.apply_obj(f, [Obj::scalar(0)])
    }
}

pub(crate) use sync::{condvar_new, condvar_notify_all, condvar_notify_one, condvar_wait, mutex_lock, mutex_new, mutex_try_lock, mutex_unlock, recmutex_lock, recmutex_try_lock, recmutex_unlock, shared_read, shared_try_read, shared_try_write, shared_unlock_read, shared_unlock_write, shared_write};

#[cfg(test)]
mod tests {
    use super::*;

    struct NoHost;
    impl Host for NoHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
        fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
        fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
    }

    #[test]
    fn import_thunk_ownership_is_local_to_the_constructing_fiber() {
        let mut rt = Rt::new(NoHost);
        rt.with_imported_thunks(|rt| {
            let task = pending_task(rt, Obj::scalar(0));
            let handle = task.clone();
            spawn(rt, task.clone(), HostState::default(), move |rt| {
                let inherited = rt.import_thunks;
                complete(rt, handle.borrow(), Obj::scalar(inherited as usize))
            });
            assert_eq!(task_value(rt, task).unwrap().borrow().unbox(), 0);
            assert!(rt.import_thunks);
        });
        assert!(!rt.import_thunks);
    }

    #[test]
    fn only_the_outer_command_wait_reactivates_the_runtime() {
        let mut tasks = Tasks::new();
        let id = tasks.owner_id();
        while_parked(id, || {
            assert!(!tasks.is_active());
            while_parked(id, || assert!(!tasks.is_active()));
            assert!(!tasks.is_active());
        });
        assert!(tasks.is_active());
        tasks.set_active(false);
        while_parked(id, || assert!(!tasks.is_active()));
        assert!(!tasks.is_active());
    }

    #[test]
    fn an_interpreter_failure_is_never_published_as_a_successful_task() {
        use crate::containers::transfer::{Access, Heap};
        let mut rt = Rt::new(NoHost);
        let task = pending_task(&mut rt, Obj::scalar(0));
        assert!(try_result(task.borrow()).unwrap().is_none());
        fail_task(&mut rt, task.borrow(), Trap("failed to evaluate".into()));
        let publish = Heap::<()>::publish(&[task.borrow()], |_| Ok(Access::Inspect));
        assert_eq!(publish.err().as_deref(), Some("failed to evaluate"));
        assert_eq!(task_value(&mut rt, task).err().unwrap().0, "failed to evaluate");
    }

    /// A lane forked from the zygote waits on a task of a runtime whose thread the fork did not copy; a runtime that
    /// ended stands in for it.
    #[test]
    fn waiting_on_a_task_no_thread_can_complete_fails() {
        let task = {
            let mut ended = Rt::new(NoHost);
            // The promise stays unresolved: it is never released.
            let promise = new_promise(&mut ended);
            let task = promise.borrow().task().to_owned();
            std::mem::forget(promise);
            task
        };
        let mut rt = Rt::new(NoHost);
        assert!(task_value(&mut rt, task).is_err());
    }

    /// A pending task of the waiting runtime that has an action and that another runtime observes completes only
    /// when its source does: with nothing else waited on, nothing completes it.
    #[test]
    fn waiting_on_an_observed_task_of_this_runtime_with_an_action_fails() {
        let mut rt = Rt::new(NoHost);
        let task = pending_task(&mut rt, Obj::string("action"));
        task.borrow().task_observe();
        assert!(task_value(&mut rt, task).is_err());
    }

    /// Storing only a promise's read-only `Task` handle in a persistent `IO.Ref` marks the task shared and observed
    /// without sharing the `Promise` resolver itself. If the promise is never resolved (e.g. a trapped async fiber
    /// leaks it), awaiting the task must fail immediately even when other runtimes live in the same process.
    #[test]
    fn waiting_on_observed_promise_task_with_unshared_promise_fails() {
        let _other_rt = Rt::new(NoHost);
        let mut rt = Rt::new(NoHost);
        let promise = new_promise(&mut rt);
        let task = promise.borrow().task().to_owned();
        let shared_ref = Obj::new_cell(Obj::scalar(0));
        shared_ref.mark_persistent();
        shared_ref.borrow().swap_shared_ref(task.clone());
        assert!(task.borrow().task_has_foreign_observer());
        assert!(!task.borrow().task_has_shared_resolver());
        std::mem::forget(promise);
        let err = match task_value(&mut rt, task) {
            Err(err) => err,
            Ok(_) => panic!("expected deadlock on unshared leaked promise"),
        };
        assert!(err.0.contains("waiting on something no running task"), "{}", err.0);
    }

    /// A shared promise owned by this runtime may complete remotely only while another runtime or a `PublishedObj`
    /// handoff lives in this same process (never in a single-runtime process or a forked child of another pid).
    #[test]
    fn shared_promise_waits_only_while_another_thread_or_handoff_lives() {
        let mut rt = Rt::new(NoHost);
        let my_id = rt.tasks.id;
        let here = std::process::id();
        let promise = new_promise(&mut rt);
        let task = promise.borrow().task().to_owned();
        promise.mark_mt();
        assert!(task.borrow().task_has_foreign_observer());
        assert!(task.borrow().task_has_shared_resolver());

        let mut state = SharedState::default();
        state.runtimes.insert(my_id, (here, true));
        assert!(!task_may_complete_remotely(task.borrow(), my_id, here, &state));

        // Another runtime or handoff from a parent process before fork() cannot complete in this child.
        state.runtimes.insert(my_id + 1, (here.wrapping_add(1), true));
        state.in_transit.insert(here.wrapping_add(1), 1);
        assert!(!task_may_complete_remotely(task.borrow(), my_id, here, &state));

        // An in-transit handoff in this process keeps waiting until the receiver starts its runtime.
        state.in_transit.insert(here, 1);
        assert!(task_may_complete_remotely(task.borrow(), my_id, here, &state));

        // Once the handoff is consumed, another live runtime in this process still keeps waiting.
        state.in_transit.remove(&here);
        state.runtimes.insert(my_id + 2, (here, true));
        assert!(task_may_complete_remotely(task.borrow(), my_id, here, &state));
        state.runtimes.insert(my_id + 2, (here, false));
        assert!(!task_may_complete_remotely(task.borrow(), my_id, here, &state));
        drop(promise);
    }
}

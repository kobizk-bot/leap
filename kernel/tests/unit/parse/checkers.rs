impl<T> Handle<T> {
    /// The value if it was sent, without waiting.
    fn try_value(&self) -> Result<T, std::sync::mpsc::TryRecvError> {
        self.0.lock().unwrap().try_recv()
    }
}

impl Checkers {
    /// Run a test's `work` as `run` runs a checking worker's.
    pub(super) fn run_test<T: Send + 'static>(
        &self,
        work: impl FnOnce() -> (T, bool) + Send + 'static,
    ) -> std::io::Result<Handle<T>> {
        let (sender, receiver) = channel();
        self.start(tests::task(work, sender))?;
        Ok(Handle(Mutex::new(receiver)))
    }
}

pub(super) mod tests {
    pub(super) fn check_spawn() -> std::io::Result<()> {
        if spawn_allowed() {
            Ok(())
        } else {
            Err(std::io::Error::other("checking thread start refused by the test"))
        }
    }

    use std::cell::Cell;
    use std::sync::mpsc::{channel, Receiver, Sender, TryRecvError};

    thread_local! {
        /// The thread starts this thread's runs may still make, under a test's plan.
        static PLAN: Cell<Option<usize>> = const { Cell::new(None) };
    }

    /// Under a plan, this thread's runs start a thread each, `starts` of them, then fail to start one.
    pub(in crate::parse) fn plan_starts(starts: usize) {
        PLAN.set(Some(starts));
    }

    /// End this thread's plan.
    pub(in crate::parse) fn end_plan() {
        PLAN.set(None);
    }

    pub(super) fn planned() -> bool {
        PLAN.get().is_some()
    }

    /// Whether a thread may start now; under a plan, one start of it.
    pub(super) fn spawn_allowed() -> bool {
        match PLAN.get() {
            None => true,
            Some(0) => false,
            Some(n) => {
                PLAN.set(Some(n - 1));
                true
            }
        }
    }

    /// Work and the channel its value goes to. The work is declared first, so a delivery dropped without being run drops
    /// the work's captures before its sender, as `Task::Check` does.
    struct Delivery<W, T> {
        work: W,
        sender: Sender<T>,
    }

    /// A test's `work`, whose value goes to `sender`, as a task.
    pub(super) fn task<T: Send + 'static>(work: impl FnOnce() -> (T, bool) + Send + 'static, sender: Sender<T>) -> super::Task {
        let delivery = Delivery { work, sender };
        super::Task::Test(Box::new(move |pool, thread| {
            let Delivery { work, sender } = delivery;
            super::send(work(), sender, pool, thread)
        }))
    }

    /// A capture whose drop signals that it began, then waits until the test lets it finish.
    struct Sentinel {
        entered: Sender<()>,
        gate: Receiver<()>,
    }
    impl Drop for Sentinel {
        fn drop(&mut self) {
            let _ = self.entered.send(());
            let _ = self.gate.recv();
        }
    }
    /// A sentinel, the receiver of its signal and the sender of its gate.
    fn sentinel() -> (Sentinel, Receiver<()>, Sender<()>) {
        let (entered, signal) = channel();
        let (open, gate) = channel();
        (Sentinel { entered, gate }, signal, open)
    }

    #[test]
    fn work_runs_on_a_checking_thread_and_panics_disconnect() {
        let name = super::Checkers::Process.run_test(|| (std::thread::current().name().map(str::to_owned), true)).unwrap();
        assert_eq!(name.wait().unwrap().as_deref(), Some("check"));
        let panicked = super::Checkers::Process.run_test(|| -> (u32, bool) { panic!("checking thread test") }).unwrap();
        assert!(panicked.wait().is_err());
        let value = super::Checkers::Process.run_test(|| (7, true)).unwrap();
        assert_eq!(value.wait().unwrap(), 7);
    }

    /// A thread is idle once its work's value is received, so the next work of
    /// its pool runs on it; a thread whose work may not be followed ends.
    #[test]
    fn an_idle_thread_runs_the_next_work() {
        let pool = super::pool("check".into());
        let id = || std::thread::current().id();
        let first = pool.run_test(move || (id(), true)).unwrap().wait().unwrap();
        assert_eq!(pool.run_test(move || (id(), false)).unwrap().wait().unwrap(), first);
        assert_ne!(pool.run_test(move || (id(), true)).unwrap().wait().unwrap(), first);
    }

    /// A work's captures are disposed of before its handle sees its value: while their drop is held, nothing has
    /// arrived.
    #[test]
    fn a_works_captures_are_gone_before_its_value_is_sent() {
        let pool = super::pool("check".into());
        let (capture, entered, open) = sentinel();
        let handle = pool.run_test(move || {
            drop(capture);
            (5, true)
        }).unwrap();
        entered.recv().unwrap();
        assert!(matches!(handle.try_value(), Err(TryRecvError::Empty)));
        open.send(()).unwrap();
        assert_eq!(handle.wait().unwrap(), 5);
    }

    /// A work that catches a panic of its own returns normally, its captures gone before its value.
    #[test]
    fn a_caught_panic_disposes_of_the_captures_before_the_value() {
        let pool = super::pool("check".into());
        let (capture, entered, open) = sentinel();
        let handle = pool.run_test(move || {
            let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
                let _held = capture;
                panic!("caught in the work");
            }));
            (caught.is_err(), true)
        }).unwrap();
        entered.recv().unwrap();
        assert!(matches!(handle.try_value(), Err(TryRecvError::Empty)));
        open.send(()).unwrap();
        assert!(handle.wait().unwrap());
    }

    /// A work whose panic escapes disposes of its captures during the unwind, before its sender disconnects.
    #[test]
    fn an_escaping_panic_disposes_of_the_captures_before_the_disconnect() {
        let pool = super::pool("check".into());
        let (capture, entered, open) = sentinel();
        let handle = pool.run_test(move || -> (u32, bool) {
            let _held = capture;
            panic!("escaping the work");
        }).unwrap();
        entered.recv().unwrap();
        assert!(matches!(handle.try_value(), Err(TryRecvError::Empty)));
        open.send(()).unwrap();
        assert!(handle.wait().is_err());
    }

    /// A delivery dropped without being run drops its work before its sender.
    #[test]
    fn an_unrun_delivery_drops_its_work_before_its_sender() {
        let (capture, entered, open) = sentinel();
        let (sender, receiver) = channel::<u32>();
        let task = task(move || { drop(capture); (1u32, true) }, sender);
        let dropping = std::thread::spawn(move || drop(task));
        entered.recv().unwrap();
        assert!(matches!(receiver.try_recv(), Err(TryRecvError::Empty)));
        open.send(()).unwrap();
        dropping.join().unwrap();
        assert!(matches!(receiver.try_recv(), Err(TryRecvError::Disconnected)));
    }

    /// A thread that cannot start returns its error only once the work, never run, is dropped.
    #[test]
    fn a_failed_start_returns_after_the_work_is_dropped() {
        let pool = super::pool("check".into());
        let (capture, entered, open) = sentinel();
        let (returned, outcome) = channel();
        let running = std::thread::spawn(move || {
            plan_starts(0);
            let r = pool.run_test(move || {
                drop(capture);
                (1u32, true)
            });
            end_plan();
            returned.send(r.is_err()).unwrap();
        });
        entered.recv().unwrap();
        assert!(matches!(outcome.try_recv(), Err(TryRecvError::Empty)));
        open.send(()).unwrap();
        assert!(outcome.recv().unwrap());
        running.join().unwrap();
    }

    #[test]
    fn a_pool_s_work_runs_on_its_own_named_threads() {
        let pool = super::pool("own-checker".into());
        let here = || (std::thread::current().name().map(str::to_owned), std::thread::current().id());
        let served: Vec<_> = (0..3).map(|_| pool.run_test(move || (here(), true)).unwrap().wait().unwrap()).collect();
        assert!(served.iter().all(|(name, _)| name.as_deref() == Some("own-checker")));
        // The pool's thread served all three, one after another.
        assert!(served.iter().all(|&(_, id)| id == served[0].1));
        let process = super::Checkers::Process.run_test(move || (here(), true)).unwrap().wait().unwrap();
        assert_eq!(process.0.as_deref(), Some("check"));
        assert_ne!(process.1, served[0].1);
    }
}

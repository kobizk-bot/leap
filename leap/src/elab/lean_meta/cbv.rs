//! `cbv`'s simprocs of Lean code, which the native cbv calls as Lean's `cbvSimprocDispatch` does.
#![forbid(unsafe_code)]
use super::{Elab, handles, syntax};
use crate::core::Core;
use crate::expr::Expr;
use crate::meta::R;
use crate::name::Name;
use lean_rt::obj::Obj;
use lean_rt::typed::Erased;
use lean_rt::view::Nat;

impl<C: Core> Elab<C> {
    /// The cbv simproc `name` (Lean code) on `e`, in a `SimpM` of `cbvCore` with `max_steps`
    /// (`Leap.runCbvSimproc`): the new term and its proof (`None` for `.rfl`), whether the result is done and whether
    /// it is context dependent.
    pub(in crate::elab) fn lean_cbv_simproc(&mut self, name: Name, e: Expr, max_steps: u64) -> R<(Option<(Expr, Expr)>, bool, bool)> {
        let reference = self.get_ref().clone();
        self.run_lean_frame(&reference, &[e], |rt, spec| {
            let n = syntax::lean_name_owned(&mut rt.host, name);
            let e = handles::term(&mut rt.host, e);
            let steps = Obj::<Nat>::of_u64(max_steps);
            lean_rt::calls::run_cbv_simproc(rt, spec, n, e, steps, Erased)
        }, |rt, value| {
            let (step, rest) = (value.fst(), value.snd());
            let (done, cd) = (rest.fst().obj_tag() != 0, rest.snd().obj_tag() != 0);
            let step = match step.get() {
                None => None,
                Some(p) => Some((handles::to_expr(&mut rt.host, p.fst().erase())?, handles::to_expr(&mut rt.host, p.snd().erase())?)),
            };
            Ok((step, done, cd))
        })
    }
}

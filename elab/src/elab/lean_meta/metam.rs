//! The arguments of Lean's `MetaM` and `CoreM` functions: after a function's own, the Meta and Core contexts and the
//! references to their states, then the world token of the `EST` action the compiled code runs.
#![forbid(unsafe_code)]
use lean_rt::obj::{Obj, Ref};
use lean_rt::typed::{Erased, Fun};
use lean_rt::view::{IoResult, StRef};
use lean_rt::views as lean;

/// A `MetaM` function's contexts and states, borrowed from its caller.
#[derive(Clone, Copy)]
pub(super) struct MetaArgs<'a> {
    pub ctx: Ref<'a, lean::MetaContext>,
    pub state: Ref<'a, StRef<lean::MetaState>>,
    pub core_ctx: Ref<'a, lean::CoreContext>,
    pub core_state: Ref<'a, StRef<lean::CoreState>>,
}

/// A `CoreM` function's context and state, borrowed from its caller.
#[derive(Clone, Copy)]
pub(super) struct CoreArgs<'a> {
    pub ctx: Ref<'a, lean::CoreContext>,
    pub state: Ref<'a, StRef<lean::CoreState>>,
}

impl<'a> MetaArgs<'a> {
    pub(super) fn core(self) -> CoreArgs<'a> {
        CoreArgs { ctx: self.core_ctx, state: self.core_state }
    }
}

/// A function's own arguments, completed with a `MetaM` or `CoreM` function's.
pub(super) trait With<'a>: Sized {
    /// With the contexts and states lent (`@&` parameters).
    type Meta;
    /// With the contexts and states given (owned parameters, as `whnf` and `inferType` take them).
    type MetaOwned;
    type Core;
    fn meta(self, m: MetaArgs<'a>) -> Self::Meta;
    fn meta_owned(self, m: MetaArgs<'a>) -> Self::MetaOwned;
    fn core(self, c: CoreArgs<'a>) -> Self::Core;
}

macro_rules! with {
    ($($a:ident),*) => {
        impl<'a, $($a),*> With<'a> for ($($a,)*) {
            type Meta = ($($a,)* Ref<'a, lean::MetaContext>, Ref<'a, StRef<lean::MetaState>>, Ref<'a, lean::CoreContext>, Ref<'a, StRef<lean::CoreState>>, Erased);
            type MetaOwned = ($($a,)* Obj<lean::MetaContext>, Obj<StRef<lean::MetaState>>, Obj<lean::CoreContext>, Obj<StRef<lean::CoreState>>, Erased);
            type Core = ($($a,)* Ref<'a, lean::CoreContext>, Ref<'a, StRef<lean::CoreState>>, Erased);
            #[allow(non_snake_case)]
            fn meta(self, m: MetaArgs<'a>) -> Self::Meta {
                let ($($a,)*) = self;
                ($($a,)* m.ctx, m.state, m.core_ctx, m.core_state, Erased)
            }
            #[allow(non_snake_case)]
            fn meta_owned(self, m: MetaArgs<'a>) -> Self::MetaOwned {
                let ($($a,)*) = self;
                ($($a,)* m.ctx.to_owned(), m.state.to_owned(), m.core_ctx.to_owned(), m.core_state.to_owned(), Erased)
            }
            #[allow(non_snake_case)]
            fn core(self, c: CoreArgs<'a>) -> Self::Core {
                let ($($a,)*) = self;
                ($($a,)* c.ctx, c.state, Erased)
            }
        }
    };
}
with!();
with!(A0);
with!(A0, A1);
with!(A0, A1, A2);
with!(A0, A1, A2, A3);

/// The call stub `f` (`lean_rt::calls`) of a `MetaM` function on its own arguments, then the Meta and Core contexts and
/// states of `m` and the world token: lent, or with `owned`, given (as `whnf` and `inferType` take them).
macro_rules! meta_call {
    ($rt:expr, $f:path, $m:expr $(, $a:expr)*) => {{
        let m: $crate::elab::lean_meta::metam::MetaArgs<'_> = $m;
        $f($rt, $($a,)* m.ctx, m.state, m.core_ctx, m.core_state, lean_rt::typed::Erased)
    }};
    (owned $rt:expr, $f:path, $m:expr $(, $a:expr)*) => {{
        let m: $crate::elab::lean_meta::metam::MetaArgs<'_> = $m;
        $f($rt, $($a,)* m.ctx.to_owned(), m.state.to_owned(), m.core_ctx.to_owned(), m.core_state.to_owned(), lean_rt::typed::Erased)
    }};
}
pub(super) use meta_call;

/// A `MetaM` function of arguments `A`, lending its contexts, of value `T`.
pub(super) type MetaFn<A, T> = Fun<<A as With<'static>>::Meta, Obj<IoResult<T>>>;
/// A `MetaM` function of arguments `A`, taking its contexts owned, of value `T`.
pub(super) type MetaOwnedFn<A, T> = Fun<<A as With<'static>>::MetaOwned, Obj<IoResult<T>>>;
/// A `CoreM` function of arguments `A` of value `T`.
pub(super) type CoreFn<A, T> = Fun<<A as With<'static>>::Core, Obj<IoResult<T>>>;

/// Contexts and states of the shapes Lean's code reads, for running `MetaM` and `CoreM` functions in tests.
#[cfg(test)]
pub(super) mod testing {
    use super::*;
    use lean_rt::interp::{Host, Rt};
    use lean_rt::obj::Any;
    use lean_rt::view::{Array, Str};

    /// A Core context whose recursion limit is `limit`, with Lean's empty options, its other fields empty.
    pub(in crate::elab::lean_meta) fn core_context<C: crate::core::Core>(rt: &mut Rt<super::super::MetaHost<C>>, limit: usize) -> Obj<lean::CoreContext> {
        let options = lean_rt::calls::options_empty(rt).expect("Lean's empty options");
        let anonymous = Obj::<lean::Name>::anonymous_impl;
        let traces = Obj::<lean::HashMapRaw<lean::Name, Any>>::new(Obj::small(0), Obj::array_of(std::iter::once(Obj::<lean::AssocList<lean::Name, Any>>::nil())));
        let cold = Obj::<lean::CoreColdContext>::new(Obj::<Str>::string_of(""), Obj::<lean::FileMap>::new(Obj::<Str>::string_of(""), Obj::array_of(std::iter::once(Obj::small(0)))), options, Obj::small(limit), anonymous(), Obj::list_of(std::iter::empty()),
            Obj::small(0), Obj::small(0), anonymous(), Obj::small(0), Obj::none(), traces);
        Obj::<lean::CoreContext>::new(cold, Obj::small(0), Obj::<lean::Syntax>::missing(), super::super::options::OPT_FLAGS_DEFAULT, false, 0, false)
    }

    /// A state cell with Lean's default fields and the engine's initial metavariable context.
    pub(in crate::elab::lean_meta) fn meta_state<C: crate::core::Core>(rt: &mut Rt<super::super::MetaHost<C>>, roots: &[crate::expr::Expr]) -> Obj<StRef<lean::MetaState>> {
        let context = super::super::state::initial(rt, roots).expect("the initial metavariable context");
        let mut state = lean_rt::calls::meta_state_default(rt).expect("Lean's default Meta state").into_mut();
        state.set_mctx(context);
        rt.new_ref(state.into_obj())
    }

    /// An empty persistent hash map.
    pub(in crate::elab::lean_meta) fn empty_map<K, V>() -> Obj<lean::PhmNode<K, V>> {
        Obj::<lean::PhmNode<K, V>>::entries(Obj::array_of((0..32).map(|_| Obj::<lean::PhmEntry<K, V, lean::PhmNode<K, V>>>::null())))
    }

    /// A cell holding a Core state of environment `env`, its other fields empty.
    pub(in crate::elab::lean_meta) fn core_state<H: Host>(rt: &mut Rt<H>, env: Obj) -> Obj<StRef<lean::CoreState>> {
        let z = || Obj::scalar(0);
        let caches = Obj::<lean::CoreCache>::new(empty_map(), empty_map());
        let messages = lean_rt::calls::message_log_empty(rt).expect("Lean's empty message log");
        let empty_opts = Obj::<lean::Options>::new(Obj::<lean::TreeImpl<lean::Name, lean::DataValue>>::leaf(), false).erase();
        let recorded_deps = Obj::ctor(0, [Obj::<Array<Any>>::array_of(std::iter::empty()).erase(), empty_opts, Obj::<Array<Any>>::array_of(std::iter::empty()).erase(), Obj::small(0).erase(), Obj::small(0).erase(), Obj::small(0).erase()], 0);
        let state = Obj::<lean::CoreState>::new(env, Obj::small(0), Obj::<lean::NameGenerator>::new(Obj::<lean::Name>::of_str("_uniq"), Obj::small(1)), Obj::<lean::DeclNameGenerator>::new(Obj::<lean::Name>::anonymous_impl(), Obj::small(1), Obj::list_of(std::iter::empty())), z(), caches, recorded_deps, messages, lean_rt::calls::info_state_default(rt).expect("Lean's default info state"), Obj::<Array<Any>>::array_of(std::iter::empty()));
        rt.new_ref(state)
    }
}

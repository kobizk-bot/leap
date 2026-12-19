-- Reviewed external function interface for `Kernel.Funs`.
-- Pure foreign library operations are linked from `KernelModel.*` before `Kernel.Funs` elaborates.
-- Raw Aeneas template is preserved separately in `FunsExternal_Template.lean`.
module
public import Aeneas
public import Kernel.Types
public import KernelModel.BigUint
public import KernelModel.Std
public import KernelModel.Collections
public import KernelModel.HashExternal
public import KernelModel.FlatCast
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

open Kernel

/-! ### Remaining external declarations -/

/-- [core::alloc::layout::{core::alloc::layout::Layout}::from_size_alignment_unchecked]:
    Source: '/rustc/library/core/src/alloc/layout.rs', lines 156:4-156:96
    Name pattern: [core::alloc::layout::{core::alloc::layout::Layout}::from_size_alignment_unchecked]
    Visibility: public -/
@[rust_fun
  "core::alloc::layout::{core::alloc::layout::Layout}::from_size_alignment_unchecked"]
axiom core.alloc.layout.Layout.from_size_alignment_unchecked
  : Std.Usize → core.mem.alignment.Alignment → Result core.alloc.layout.Layout

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::min]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::min] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::min"]
axiom core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.min
  {T : Type _} {N : Std.Usize} (cmpOrdInst : core.cmp.Ord T) :
  core.array.iter.IntoIter T N → Result (Option T)

/-- [core::clone::{impl core::clone::CloneToUninit for T}::clone_to_uninit]:
    Source: '/rustc/library/core/src/clone.rs', lines 650:4-650:51
    Name pattern: [core::clone::{core::clone::CloneToUninit<@T>}::clone_to_uninit]
    Visibility: public -/
@[rust_fun "core::clone::{core::clone::CloneToUninit<@T>}::clone_to_uninit"]
axiom core.clone.CloneToUninit.Blanket.clone_to_uninit
  {T : Type _} (CloneInst : core.clone.Clone T) :
  T → MutRawPtr Std.U8 → Result Unit

/-- [core::cmp::{impl core::cmp::PartialEq<core::cmp::Reverse<T>> for core::cmp::Reverse<T>}::eq]:
    Source: '/rustc/library/core/src/cmp.rs', lines 696:15-696:24
    Name pattern: [core::cmp::{core::cmp::PartialEq<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::eq]
    Visibility: public -/
@[rust_fun
  "core::cmp::{core::cmp::PartialEq<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::eq"]
axiom core.cmp.Reverse.Insts.CoreCmpPartialEqReverse.eq
  {T : Type _} (PartialEqInst : core.cmp.PartialEq T T) :
  core.cmp.Reverse T → core.cmp.Reverse T → Result Bool

/-- [core::cmp::{impl core::cmp::PartialOrd<core::cmp::Reverse<T>> for core::cmp::Reverse<T>}::ge]:
    Source: '/rustc/library/core/src/cmp.rs', lines 722:4-722:38
    Name pattern: [core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::ge]
    Visibility: public -/
@[rust_fun
  "core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::ge"]
def core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.ge
  {T : Type _} (PartialOrdInst : core.cmp.PartialOrd T T)
  (x y : core.cmp.Reverse T) : Result Bool := PartialOrdInst.ge y x

/-- [core::cmp::{impl core::cmp::PartialOrd<core::cmp::Reverse<T>> for core::cmp::Reverse<T>}::gt]:
    Source: '/rustc/library/core/src/cmp.rs', lines 718:4-718:38
    Name pattern: [core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::gt]
    Visibility: public -/
@[rust_fun
  "core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::gt"]
def core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.gt
  {T : Type _} (PartialOrdInst : core.cmp.PartialOrd T T)
  (x y : core.cmp.Reverse T) : Result Bool := PartialOrdInst.gt y x

/-- [core::cmp::{impl core::cmp::PartialOrd<core::cmp::Reverse<T>> for core::cmp::Reverse<T>}::le]:
    Source: '/rustc/library/core/src/cmp.rs', lines 714:4-714:38
    Name pattern: [core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::le]
    Visibility: public -/
@[rust_fun
  "core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::le"]
def core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.le
  {T : Type _} (PartialOrdInst : core.cmp.PartialOrd T T)
  (x y : core.cmp.Reverse T) : Result Bool := PartialOrdInst.le y x

/-- [core::cmp::{impl core::cmp::PartialOrd<core::cmp::Reverse<T>> for core::cmp::Reverse<T>}::lt]:
    Source: '/rustc/library/core/src/cmp.rs', lines 710:4-710:38
    Name pattern: [core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::lt]
    Visibility: public -/
@[rust_fun
  "core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::lt"]
def core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.lt
  {T : Type _} (PartialOrdInst : core.cmp.PartialOrd T T)
  (x y : core.cmp.Reverse T) : Result Bool := PartialOrdInst.lt y x

/-- [core::cmp::{impl core::cmp::PartialOrd<core::cmp::Reverse<T>> for core::cmp::Reverse<T>}::partial_cmp]:
    Source: '/rustc/library/core/src/cmp.rs', lines 705:4-705:65
    Name pattern: [core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::partial_cmp]
    Visibility: public -/
@[rust_fun
  "core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::partial_cmp"]
def core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.partial_cmp
  {T : Type _} (PartialOrdInst : core.cmp.PartialOrd T T)
  (x y : core.cmp.Reverse T) : Result (Option Ordering) := PartialOrdInst.partial_cmp y x

/-- [core::cmp::{impl core::cmp::Ord for core::cmp::Reverse<T>}::cmp]:
    Source: '/rustc/library/core/src/cmp.rs', lines 731:4-731:49
    Name pattern: [core::cmp::{core::cmp::Ord<core::cmp::Reverse<@T>>}::cmp]
    Visibility: public -/
@[rust_fun "core::cmp::{core::cmp::Ord<core::cmp::Reverse<@T>>}::cmp"]
def core.cmp.Reverse.Insts.CoreCmpOrd.cmp'
  {T : Type _} (OrdInst : core.cmp.Ord T)
  (x y : core.cmp.Reverse T) : Result Ordering := OrdInst.cmp y x

/-- [core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field2_finish]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2627:4-2632:15
    Name pattern: [core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field2_finish]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field2_finish"]
axiom core.fmt.Formatter.debug_tuple_field2_finish
  :
  core.fmt.Formatter → Str → Dyn (fun _dyn => core.fmt.Debug _dyn) → Dyn (fun
    _dyn => core.fmt.Debug _dyn) → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field3_finish]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2644:4-2650:15
    Name pattern: [core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field3_finish]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field3_finish"]
axiom core.fmt.Formatter.debug_tuple_field3_finish
  :
  core.fmt.Formatter → Str → Dyn (fun _dyn => core.fmt.Debug _dyn) → Dyn (fun
    _dyn => core.fmt.Debug _dyn) → Dyn (fun _dyn => core.fmt.Debug _dyn) →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- [core::fmt::{impl core::fmt::Debug for str}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2917:4-2917:50
    Name pattern: [core::fmt::{core::fmt::Debug<str>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Debug<str>}::fmt"]
axiom Str.Insts.CoreFmtDebug.fmt
  :
  Str → core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error) ×
    core.fmt.Formatter)

/-- [core::fmt::{impl core::fmt::Display for str}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2965:4-2965:50
    Name pattern: [core::fmt::{core::fmt::Display<str>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Display<str>}::fmt"]
axiom Str.Insts.CoreFmtDisplay.fmt
  :
  Str → core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error) ×
    core.fmt.Formatter)

/-- [core::fmt::{impl core::fmt::Debug for (U, T)}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 3094:16-3094:62; this code is generated from a macro invocation at: '/rustc/library/core/src/fmt/mod.rs', lines 3123:0-3123:46
    Name pattern: [core::fmt::{core::fmt::Debug<(@U, @T)>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Debug<(@U, @T)>}::fmt"]
axiom Pair.Insts.CoreFmtDebug.fmt
  {U : Type _} {T : Type _} (DebugInst : core.fmt.Debug U) (DebugInst1 :
  core.fmt.Debug T) :
  (U × T) → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::fmt::{impl core::fmt::Debug for (W, V, U, T)}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 3094:16-3094:62; this code is generated from a macro invocation at: '/rustc/library/core/src/fmt/mod.rs', lines 3123:0-3123:46
    Name pattern: [core::fmt::{core::fmt::Debug<(@W, @V, @U, @T)>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Debug<(@W, @V, @U, @T)>}::fmt"]
axiom TupleWVUT.Insts.CoreFmtDebug.fmt
  {W : Type _} {V : Type _} {U : Type _} {T : Type _} (DebugInst :
  core.fmt.Debug W) (DebugInst1 : core.fmt.Debug V) (DebugInst2 :
  core.fmt.Debug U) (DebugInst3 : core.fmt.Debug T) :
  (W × V × U × T) → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::fmt::{impl core::fmt::Debug for [T]}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 3127:4-3127:50
    Name pattern: [core::fmt::{core::fmt::Debug<[@T]>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Debug<[@T]>}::fmt"]
axiom Slice.Insts.CoreFmtDebug.fmt
  {T : Type _} (DebugInst : core.fmt.Debug T) :
  Slice T → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::io::error::{impl core::fmt::Display for core::io::error::Error}::fmt]:
    Source: '/rustc/library/core/src/io/error.rs', lines 521:4-521:62
    Name pattern: [core::io::error::{core::fmt::Display<core::io::error::Error>}::fmt]
    Visibility: public -/
@[rust_fun
  "core::io::error::{core::fmt::Display<core::io::error::Error>}::fmt"]
axiom core.io.error.Error.Insts.CoreFmtDisplay.fmt
  :
  core.io.error.Error → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::min]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 73:0-76:32
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::min] -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::min"]
axiom core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.min
  {A : Type _} {B : Type _} {Clause0_Item : Type _} (traitsiteratorIteratorInst
  : core.iter.traits.iterator.Iterator A Clause0_Item)
  (traitsiteratorIteratorInst1 : core.iter.traits.iterator.Iterator B
  Clause0_Item) (cmpOrdInst : core.cmp.Ord Clause0_Item) :
  core.iter.adapters.chain.Chain A B → Result (Option Clause0_Item)

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::take_while]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::take_while] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::take_while"]
axiom
  core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.take_while
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {P1 : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst1 : core.ops.function.FnMut
  P1 Clause0_Item Bool) :
  core.iter.adapters.filter.Filter I P → P1 → Result
    (core.iter.adapters.take_while.TakeWhile (core.iter.adapters.filter.Filter
    I P) P1)

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::min]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::min] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::min"]
axiom core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.min
  {I : Type _} {P : Type _} {Clause0_Item : Type _} (traitsiteratorIteratorInst
  : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : core.ops.function.FnMut P
  Clause0_Item Bool) (cmpOrdInst : core.cmp.Ord Clause0_Item) :
  core.iter.adapters.filter.Filter I P → Result (Option Clause0_Item)

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::min]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::min] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::min"]
axiom core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.min
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst :
  core.ops.function.FnMut F Clause0_Item B) (cmpOrdInst : core.cmp.Ord B) :
  core.iter.adapters.map.Map I F → Result (Option B)

/-- [core::iter::adapters::take_while::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::take_while::TakeWhile<I, P>}::min]:
    Source: '/rustc/library/core/src/iter/adapters/take_while.rs', lines 37:0-39:31
    Name pattern: [core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::min] -/
@[rust_fun
  "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::min"]
axiom
  core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.min
  {I : Type _} {P : Type _} {Clause0_Item : Type _} (traitsiteratorIteratorInst
  : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : core.ops.function.FnMut P
  Clause0_Item Bool) (cmpOrdInst : core.cmp.Ord Clause0_Item) :
  core.iter.adapters.take_while.TakeWhile I P → Result (Option Clause0_Item)

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::min]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::min] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::min"]
axiom core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.min
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause1_Item) (cmpOrdPairInst :
  core.cmp.Ord (Clause0_Item × Clause1_Item)) :
  core.iter.adapters.zip.Zip A B → Result (Option (Clause0_Item ×
    Clause1_Item))

/-- [core::iter::range::{impl core::iter::traits::iterator::Iterator<A> for core::ops::range::Range<A>}::min]:
    Source: '/rustc/library/core/src/iter/range.rs', lines 1221:4-1223:15
    Name pattern: [core::iter::range::{core::iter::traits::iterator::Iterator<core::ops::range::Range<@A>, @A>}::min]
    Visibility: public -/
@[rust_fun
  "core::iter::range::{core::iter::traits::iterator::Iterator<core::ops::range::Range<@A>, @A>}::min"]
axiom core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.min
  {A : Type _} (StepInst : core.iter.range.Step A) (cmpOrdInst : core.cmp.Ord
  A) :
  core.ops.range.Range A → Result (Option A)

/-- [core::num::error::{impl core::fmt::Debug for core::num::error::TryFromIntError}::fmt]:
    Source: '/rustc/library/core/src/num/error.rs', lines 8:9-8:14
    Name pattern: [core::num::error::{core::fmt::Debug<core::num::error::TryFromIntError>}::fmt]
    Visibility: public -/
@[rust_fun
  "core::num::error::{core::fmt::Debug<core::num::error::TryFromIntError>}::fmt"]
axiom core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
  :
  core.num.error.TryFromIntError → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- [core::option::{impl core::fmt::Debug for core::option::Option<T>}::fmt]:
    Source: '/rustc/library/core/src/option.rs', lines 592:15-592:20
    Name pattern: [core::option::{core::fmt::Debug<core::option::Option<@T>>}::fmt]
    Visibility: public -/
@[rust_fun "core::option::{core::fmt::Debug<core::option::Option<@T>>}::fmt"]
axiom core.option.Option.Insts.CoreFmtDebug.fmt
  {T : Type _} (fmtDebugInst : core.fmt.Debug T) :
  Option T → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::result::{impl core::fmt::Debug for core::result::Result<T, E>}::fmt]:
    Source: '/rustc/library/core/src/result.rs', lines 553:15-553:20
    Name pattern: [core::result::{core::fmt::Debug<core::result::Result<@T, @E>>}::fmt]
    Visibility: public -/
@[rust_fun
  "core::result::{core::fmt::Debug<core::result::Result<@T, @E>>}::fmt"]
axiom core.result.Result.Insts.CoreFmtDebug.fmt
  {T : Type _} {E : Type _} (fmtDebugInst : core.fmt.Debug T) (fmtDebugInst1 :
  core.fmt.Debug E) :
  core.result.Result T E → core.fmt.Formatter → Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter)

/-- The value of the sealed stand-in `alloc.sync.Arc.get_mut`. -/
def alloc.sync.Arc.get_mut.source {T : Type _} (_ : Type _) (a : alloc.sync.Arc T) : Result ((Option T) × (Option T → alloc.sync.Arc T)) :=
  ok (some a, fun o => o.getD a)

/-- The opaque carrier of `alloc.sync.Arc.get_mut`'s value: the kernel cannot unfold `alloc.sync.Arc.get_mut` past it. -/
opaque alloc.sync.Arc.get_mut.sealed {T : Type _} (A : Type _) (a : alloc.sync.Arc T) : {r : Result ((Option T) × (Option T → alloc.sync.Arc T)) // r = @alloc.sync.Arc.get_mut.source T A a} := ⟨_, rfl⟩

/-- [alloc::sync::{alloc::sync::Arc<T>}::get_mut]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 2791:4-2791:53
    Name pattern: [alloc::sync::{alloc::sync::Arc<@T>}::get_mut]
    Visibility: public
    Proof device: always `some a` with the `Option.getD` identity write-back. No trusted object
    depends on it: `gen-host-graph.py` refuses every generated body core and arm equation that
    still references it, so every runtime reach of `Arc::get_mut` goes through a wired
    `.exclusive` host site. -/
@[rust_fun "alloc::sync::{alloc::sync::Arc<@T>}::get_mut"]
def alloc.sync.Arc.get_mut {T : Type _} (A : Type _) (a : alloc.sync.Arc T) : Result ((Option T) × (Option T → alloc.sync.Arc T)) :=
  (@alloc.sync.Arc.get_mut.sealed T A a).1

/-- `alloc.sync.Arc.get_mut` is its value, as functions. -/
theorem alloc.sync.Arc.get_mut.eq_source : @alloc.sync.Arc.get_mut = @alloc.sync.Arc.get_mut.source := by
  funext T A a
  exact (@alloc.sync.Arc.get_mut.sealed T A a).2

/-- `Arc::get_mut` as modeled: the holder gets the contents, and writing back a value makes it the `Arc`; a `none`
reply would write back the `Arc` itself. -/
theorem alloc.sync.Arc.get_mut.law {T : Type _} (A : Type _) (a : alloc.sync.Arc T) (o : Option T)
    (back : Option T → alloc.sync.Arc T) (h : alloc.sync.Arc.get_mut A a = ok (o, back)) :
    (o = none ∧ back none = a) ∨ (o = some a ∧ ∀ y, back (some y) = y) := by
  rw [alloc.sync.Arc.get_mut.eq_source] at h
  cases Result.ok_injective h
  exact .inr ⟨rfl, fun _ => rfl⟩

/-- The value of the sealed stand-in `alloc.vec.Vec.capacity`. -/
def alloc.vec.Vec.capacity.source {T : Type _} (_ : Type _) (v : alloc.vec.Vec T) : Result Std.Usize :=
  ok (alloc.vec.Vec.len v)

/-- The opaque carrier of `alloc.vec.Vec.capacity`'s value: the kernel cannot unfold `alloc.vec.Vec.capacity` past it. -/
opaque alloc.vec.Vec.capacity.sealed {T : Type _} (A : Type _) (v : alloc.vec.Vec T) : {r : Result Std.Usize // r = @alloc.vec.Vec.capacity.source T A v} := ⟨_, rfl⟩

/-- [alloc::vec::{alloc::vec::Vec<T>}::capacity]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1444:4-1444:41
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::capacity]
    Visibility: public
    Proof device: the length. No trusted object depends on it: `gen-host-graph.py` refuses every
    generated body core and arm equation that still references it, so every runtime read goes
    through a wired capacity host site. -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::capacity"]
def alloc.vec.Vec.capacity {T : Type _} (A : Type _) (v : alloc.vec.Vec T) : Result Std.Usize :=
  (@alloc.vec.Vec.capacity.sealed T A v).1

/-- `alloc.vec.Vec.capacity` is its value, as functions. -/
theorem alloc.vec.Vec.capacity.eq_source : @alloc.vec.Vec.capacity = @alloc.vec.Vec.capacity.source := by
  funext T A v
  exact (@alloc.vec.Vec.capacity.sealed T A v).2

/-- `std::panic::catch_unwind` on a closure given one mutably borrowed value: the closure's return, or a caught panic
(`Err`, its payload, which no caller reads, as `()`). After a normal return the value is as the closure left it. After
a caught panic Rust keeps the mutations the closure made before it panicked; the model leaves that value free, which
admits every such state and more. -/
axiom std.panic.catch_unwind {F : Type _} {A : Type _} {R : Type _}
  (inst : core.ops.function.FnOnce F A (R × A)) :
  F → A → Result ((core.result.Result R Unit) × A)
axiom_closure_mono std.panic.catch_unwind

/-- [leap_kernel::parse::catch_worker]:
    Source: 'src/parse.rs', lines 3502:0-3504:1
    Its source, pinned by check-opaque-sources, is
    `std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || f(state, out))).map_err(|_| ())`: the closure
    owns `f` and `state` and borrows `out`, and a caught panic's payload is discarded. -/
noncomputable def parse.catch_worker
  {S : Type _} {O : Type _} {R : Type _} {F : Type _}
  (coreopsfunctionFnOnceFPairSMut0ORInst : core.ops.function.FnOnce F (S × O)
  (R × O)) (state : S) (out : O) (f : F) :
  Result ((core.result.Result R Unit) × O) :=
  std.panic.catch_unwind
    ⟨fun (c : F × S) o => coreopsfunctionFnOnceFPairSMut0ORInst.call_once c.1 (c.2, o)⟩ (f, state) out

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get_unchecked_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 227:4-227:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked_mut]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked_mut"]
axiom
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
  : core.ops.range.Range Std.Usize → MutRawPtr Str → Result (MutRawPtr Str)

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get_unchecked]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 199:4-199:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked"]
axiom
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
  : core.ops.range.Range Std.Usize → ConstRawPtr Str → Result (ConstRawPtr Str)

@[trait_default, rust_fun "num_traits::cast::ToPrimitive::to_u32"]
def num_traits.cast.ToPrimitive.to_u32.default
  {Self : Type _} (ToPrimitiveInst : num_traits.cast.ToPrimitive Self) :
  Self → Result (Option Std.U32) :=
  fun x => do
    let o ← ToPrimitiveInst.to_u64 x
    match o with
    | none => ok none
    | some v =>
      if h : v.val ≤ U32.max then
        ok (some (U32.ofNatCore v.val (by simp [U32.max, U32.numBits, UScalarTy.numBits] at h ⊢; omega)))
      else
        ok none

/-- [alloc::fmt::format]:
    Source: '/rustc/library/alloc/src/fmt.rs', lines 651:0-651:52
    Name pattern: [alloc::fmt::format]
    Visibility: public -/
@[rust_fun "alloc::fmt::format"]
axiom alloc.fmt.format : core.fmt.Arguments → Result String

/-- The value of the sealed stand-in `core.sync.atomic.AtomicBoolAlign1U8.load`. -/
def core.sync.atomic.AtomicBoolAlign1U8.load.source (_ : core.sync.atomic.Atomic Bool (core.sync.atomic.private.Align1 Std.U8)) (_ : core.sync.atomic.Ordering) : Result Bool :=
  ok false

/-- The opaque carrier of `core.sync.atomic.AtomicBoolAlign1U8.load`'s value: the kernel cannot unfold `core.sync.atomic.AtomicBoolAlign1U8.load` past it. -/
opaque core.sync.atomic.AtomicBoolAlign1U8.load.sealed (a : core.sync.atomic.Atomic Bool (core.sync.atomic.private.Align1 Std.U8)) (o : core.sync.atomic.Ordering) : {r : Result Bool // r = @core.sync.atomic.AtomicBoolAlign1U8.load.source a o} := ⟨_, rfl⟩

/-- `AtomicBool::load`: sealed proof device returning `ok false` for source-level proofs of uncancelled runs.
`refuse_in_cores` (`gen-host-graph.py`) rejects `load`, `load.sealed`, and `load.source` in every generated
body core (`Generated` and `Twin`), and `refuse_in_arms` (`Host/Boundary.lean`) checks every arm
implementation (whole lifts must be device-free; gated cores have checked arguments and their matching
recovery). Source indices and recovery statements may still reach `load`; every runtime poll goes through
`.atomicBoolLoad` (governed by the live flag) on the fine host and `PureSite.cancelPoll` (arbitrary Boolean
reply) on the simple host. -/
def core.sync.atomic.AtomicBoolAlign1U8.load (a : core.sync.atomic.Atomic Bool (core.sync.atomic.private.Align1 Std.U8)) (o : core.sync.atomic.Ordering) : Result Bool :=
  (@core.sync.atomic.AtomicBoolAlign1U8.load.sealed a o).1

/-- `core.sync.atomic.AtomicBoolAlign1U8.load` is its value, as functions. -/
theorem core.sync.atomic.AtomicBoolAlign1U8.load.eq_source : @core.sync.atomic.AtomicBoolAlign1U8.load = @core.sync.atomic.AtomicBoolAlign1U8.load.source := by
  funext a o
  exact (@core.sync.atomic.AtomicBoolAlign1U8.load.sealed a o).2

/-- [leap_kernel::limits::{leap_kernel::limits::CancelToken}::poll]:
    Source: 'src/limits.rs', lines 129:4-131:5
    `self.0.load(Ordering::Relaxed)`, the token unchanged. -/
noncomputable def limits.CancelToken.poll (t : limits.CancelToken) : Result (Bool × limits.CancelToken) := do
  let b ← core.sync.atomic.AtomicBoolAlign1U8.load t.flag core.sync.atomic.Ordering.Relaxed
  ok (b, t)

/-- [leap_kernel::limits::NEVER]
    Source: 'src/limits.rs', lines 85:0-85:50
    `static NEVER: AtomicBool = AtomicBool::new(false)`: the one static flag, which no one sets. Its host cell is 1;
    cell 0 is the checkpoint counter's (`AtomicU64::new`). -/
def limits.NEVER : Result (core.sync.atomic.Atomic Bool (core.sync.atomic.private.Align1 Std.U8)) :=
  ok ⟨1, false⟩

/-- [leap_kernel::limits::{leap_kernel::limits::CancelToken}::never]:
    Source: 'src/limits.rs', lines 124:4-126:5
    `CancelToken(&NEVER)`. -/
def limits.CancelToken.never : Result limits.CancelToken := do
  let f ← limits.NEVER
  ok ⟨f⟩

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get_unchecked_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 518:4-518:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked_mut]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked_mut"]
axiom
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
  : core.ops.range.RangeFrom Std.Usize → MutRawPtr Str → Result (MutRawPtr Str)

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get_unchecked]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 512:4-512:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked"]
axiom
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
  :
  core.ops.range.RangeFrom Std.Usize → ConstRawPtr Str → Result (ConstRawPtr
    Str)

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::min]:
    Source: 'src/json.rs', lines 367:0-380:1 -/
axiom json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.min
  (corecmpOrdValueInst : core.cmp.Ord json.Value) :
  json.Elements → Result (Option json.Value)

/-- [alloc::string::{impl core::fmt::Debug for alloc::string::String}::fmt]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2793:4-2793:60
    Name pattern: [alloc::string::{core::fmt::Debug<alloc::string::String>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::string::{core::fmt::Debug<alloc::string::String>}::fmt"]
axiom alloc.string.String.Insts.CoreFmtDebug.fmt
  :
  String → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [alloc::string::{impl core::fmt::Display for alloc::string::String}::fmt]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2785:4-2785:60
    Name pattern: [alloc::string::{core::fmt::Display<alloc::string::String>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::string::{core::fmt::Display<alloc::string::String>}::fmt"]
axiom alloc.string.String.Insts.CoreFmtDisplay.fmt
  :
  String → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [alloc::borrow::{impl core::fmt::Display for alloc::borrow::Cow<'_0, B, Clause1_Owned>}::fmt]:
    Source: '/rustc/library/alloc/src/borrow.rs', lines 425:4-425:60
    Name pattern: [alloc::borrow::{core::fmt::Display<alloc::borrow::Cow<'0, @B, @Clause1_Owned>>}::fmt]
    Visibility: public -/
@[rust_fun
  "alloc::borrow::{core::fmt::Display<alloc::borrow::Cow<'0, @B, @Clause1_Owned>>}::fmt"]
axiom alloc.borrow.Cow.Insts.CoreFmtDisplay.fmt
  {B : Type _} {Clause1_Owned : Type _} (corefmtDisplayInst : core.fmt.Display
  B) (ToOwnedInst : alloc.borrow.ToOwned B Clause1_Owned) (corefmtDisplayInst1
  : core.fmt.Display Clause1_Owned) :
  alloc.borrow.Cow B Clause1_Owned → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- [core::str::error::{impl core::fmt::Debug for core::str::error::Utf8Error}::fmt]:
    Source: '/rustc/library/core/src/str/error.rs', lines 45:37-45:42
    Name pattern: [core::str::error::{core::fmt::Debug<core::str::error::Utf8Error>}::fmt]
    Visibility: public -/
@[rust_fun
  "core::str::error::{core::fmt::Debug<core::str::error::Utf8Error>}::fmt"]
axiom core.str.error.Utf8Error.Insts.CoreFmtDebug.fmt
  :
  core.str.error.Utf8Error → core.fmt.Formatter → Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter)

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::min]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::min] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::min"]
axiom alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.min
  {T : Type _} {A : Type _} (corecmpOrdInst : core.cmp.Ord T) :
  alloc.vec.drain.Drain T A → Result (Option T)

/-- [alloc::string::{impl alloc::string::ToString for T}::to_string]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2965:4-2965:33
    Name pattern: [alloc::string::{alloc::string::ToString<@T>}::to_string]
    Visibility: public -/
@[rust_fun "alloc::string::{alloc::string::ToString<@T>}::to_string"]
axiom alloc.string.ToString.Blanket.to_string
  {T : Type _} (corefmtDisplayInst : core.fmt.Display T) : T → Result String

/-- [std::sync::mpsc::{impl core::clone::Clone for std::sync::mpsc::Sender<T>}::clone]:
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 652:4-652:32
    Name pattern: [std::sync::mpsc::{core::clone::Clone<std::sync::mpsc::Sender<@T>>}::clone]
    Visibility: public -/
@[rust_fun
  "std::sync::mpsc::{core::clone::Clone<std::sync::mpsc::Sender<@T>>}::clone"]
axiom std.sync.mpsc.Sender.Insts.CoreCloneClone.clone
  {T : Type _} : std.sync.mpsc.Sender T → Result (std.sync.mpsc.Sender T)

/-- `LocalKey<Cell<T>>::get` (`T: Copy`): the calling thread's cell of the key. -/
axiom std.thread.local.LocalKeyCell.get {T : Type} (CopyInst : core.marker.Copy T) :
  std.thread.local.LocalKey (core.cell.Cell T) → Result T

/-- [leap_kernel::limits::DECLARING]
    Source: '/rustc/library/std/src/thread/local.rs', lines 284:25-285:100; this code is generated from a macro invocation at: 'src/limits.rs', lines 87:0-95:1
    `thread_local! { static DECLARING: Cell<Limits> = { ...; Cell::new(Limits { config, ..Limits::none() }) } }`: the
    host's key 0, the same on every thread, each thread's cell starting at `Limits::none()` with the process `Config`
    (from `CONFIG`) in place of the default. -/
def limits.DECLARING : Result (std.thread.local.LocalKey (core.cell.Cell limits.Limits)) :=
  ok ⟨0⟩

/-- The `Limits: Copy` dictionary `DECLARING.get()` takes (`#[derive(Clone, Copy)]`, a copy is the value); the image
declares the derived one, `limits.Limits.Insts.CoreMarkerCopy`, after the external functions. -/
def limits.DECLARING.limitsCopy : core.marker.Copy limits.Limits := {
  cloneInst := { clone := fun l => ok l }
}

/-- [leap_kernel::limits::{leap_kernel::limits::Limits}::declaring]:
    Source: 'src/limits.rs', lines 150:4-152:5
    `DECLARING.get()`. -/
noncomputable def limits.Limits.declaring : Result limits.Limits := do
  let k ← limits.DECLARING
  std.thread.local.LocalKeyCell.get limits.DECLARING.limitsCopy k

/-- [core::slice::{[T]}::sort_unstable_by_key]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 3257:4-3260:15
    Name pattern: [core::slice::{[@T]}::sort_unstable_by_key]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::sort_unstable_by_key"]
axiom core.slice.Slice.sort_unstable_by_key
  {T : Type _} {K : Type _} {F : Type _} (opsfunctionFnMutFTupleShared0TKInst :
  core.ops.function.FnMut F T K) (cmpOrdInst : core.cmp.Ord K) :
  Slice T → F → Result (Slice T)

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::count]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2113:4-2113:27
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::count]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::count"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.count
  {K : Type _} {V : Type _} :
  std.collections.hash.map.Iter K V → Result Std.Usize

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::chain]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::chain] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::chain"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.chain
  {K : Type _} {V : Type _} {U : Type _} {Clause0_IntoIter : Type _}
  (coreitertraitscollectIntoIteratorUPairSharedAKSharedAVClause0_IntoIterInst :
  core.iter.traits.collect.IntoIterator U (K × V) Clause0_IntoIter) :
  std.collections.hash.map.Iter K V → U → Result
    (core.iter.adapters.chain.Chain (std.collections.hash.map.Iter K V)
    Clause0_IntoIter)

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::map]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::map] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::map"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.map'
  {K : Type _} {V : Type _} {B : Type _} {F : Type _}
  (coreopsfunctionFnMutFTuplePairSharedAKSharedAVBInst :
  core.ops.function.FnMut F (K × V) B) :
  std.collections.hash.map.Iter K V → F → Result (core.iter.adapters.map.Map
    (std.collections.hash.map.Iter K V) F)

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::filter]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::filter] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::filter"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.filter
  {K : Type _} {V : Type _} {P : Type _}
  (coreopsfunctionFnMutPTupleSharedAPairSharedAKSharedAVBoolInst :
  core.ops.function.FnMut P (K × V) Bool) :
  std.collections.hash.map.Iter K V → P → Result
    (core.iter.adapters.filter.Filter (std.collections.hash.map.Iter K V) P)

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::take_while]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::take_while] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::take_while"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.take_while
  {K : Type _} {V : Type _} {P : Type _}
  (coreopsfunctionFnMutPTupleSharedAPairSharedAKSharedAVBoolInst :
  core.ops.function.FnMut P (K × V) Bool) :
  std.collections.hash.map.Iter K V → P → Result
    (core.iter.adapters.take_while.TakeWhile (std.collections.hash.map.Iter K
    V) P)

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::all]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::all] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::all"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.all
  {K : Type _} {V : Type _} {F : Type _}
  (coreopsfunctionFnMutFTuplePairSharedAKSharedAVBoolInst :
  core.ops.function.FnMut F (K × V) Bool) :
  std.collections.hash.map.Iter K V → F → Result (Bool ×
    (std.collections.hash.map.Iter K V))

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::any]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::any] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::any"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.any
  {K : Type _} {V : Type _} {F : Type _}
  (coreopsfunctionFnMutFTuplePairSharedAKSharedAVBoolInst :
  core.ops.function.FnMut F (K × V) Bool) :
  std.collections.hash.map.Iter K V → F → Result (Bool ×
    (std.collections.hash.map.Iter K V))

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::find]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::find] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::find"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.find
  {K : Type _} {V : Type _} {P : Type _}
  (coreopsfunctionFnMutPTupleSharedAPairSharedAKSharedAVBoolInst :
  core.ops.function.FnMut P (K × V) Bool) :
  std.collections.hash.map.Iter K V → P → Result ((Option (K × V)) ×
    (std.collections.hash.map.Iter K V))

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::position]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::position] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::position"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.position
  {K : Type _} {V : Type _} {P : Type _}
  (coreopsfunctionFnMutPTuplePairSharedAKSharedAVBoolInst :
  core.ops.function.FnMut P (K × V) Bool) :
  std.collections.hash.map.Iter K V → P → Result ((Option Std.Usize) ×
    (std.collections.hash.map.Iter K V))

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::min]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::min] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::min"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.min
  {K : Type _} {V : Type _} (corecmpOrdPairSharedAKSharedAVInst : core.cmp.Ord
  (K × V)) :
  std.collections.hash.map.Iter K V → Result (Option (K × V))

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::sum]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2101:0-2101:42
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::sum] -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::sum"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.sum
  {K : Type _} {V : Type _} {S : Type _}
  (coreitertraitsaccumSumSPairSharedAKSharedAVInst : core.iter.traits.accum.Sum
  S (K × V)) :
  std.collections.hash.map.Iter K V → Result S

/-- [std::env::var_os]:
    Source: '/rustc/library/std/src/env.rs', lines 264:0-264:58
    Name pattern: [std::env::var_os]
    Visibility: public -/
@[rust_fun "std::env::var_os"]
axiom std.env.var_os
  {K : Type _} (coreconvertAsRefKOsStrInst : core.convert.AsRef K
  std.ffi.os_str.OsStr) :
  K → Result (Option std.ffi.os_str.OsString)

/-- [std::io::stdio::_eprint]:
    Source: '/rustc/library/std/src/io/stdio.rs', lines 1326:0-1326:40
    Name pattern: [std::io::stdio::_eprint]
    Visibility: public -/
@[rust_fun "std::io::stdio::_eprint"]
axiom std.io.stdio._eprint : core.fmt.Arguments → Result Unit

/-- [std::sync::mpsc::{std::sync::mpsc::SyncSender<T>}::send]:
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 709:4-709:56
    Name pattern: [std::sync::mpsc::{std::sync::mpsc::SyncSender<@T>}::send]
    Visibility: public -/
@[rust_fun "std::sync::mpsc::{std::sync::mpsc::SyncSender<@T>}::send"]
axiom std.sync.mpsc.SyncSender.send
  {T : Type _} :
  std.sync.mpsc.SyncSender T → T → Result (core.result.Result Unit
    (std.sync.mpsc.SendError T))

/-- [std::sync::mpsc::{std::sync::mpsc::Receiver<T>}::try_recv]:
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 830:4-830:53
    Name pattern: [std::sync::mpsc::{std::sync::mpsc::Receiver<@T>}::try_recv]
    Visibility: public -/
@[rust_fun "std::sync::mpsc::{std::sync::mpsc::Receiver<@T>}::try_recv"]
axiom std.sync.mpsc.Receiver.try_recv
  {T : Type _} :
  std.sync.mpsc.Receiver T → Result (core.result.Result T
    std.sync.mpsc.TryRecvError)

/-- [alloc::boxed::{impl core::fmt::Debug for alloc::boxed::Box<T>}::fmt]:
    Source: '/rustc/library/alloc/src/boxed.rs', lines 2293:4-2293:60
    Name pattern: [alloc::boxed::{core::fmt::Debug<Box<@T>>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::boxed::{core::fmt::Debug<Box<@T>>}::fmt"]
axiom Box.Insts.CoreFmtDebug.fmt
  {T : Type _} (A : Type _) (corefmtDebugInst : core.fmt.Debug T) :
  T → core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error) ×
    core.fmt.Formatter)

/-- [alloc::io::read::Read::read]:
    Source: '/rustc/library/alloc/src/io/read.rs', lines 167:4-167:55
    Name pattern: [alloc::io::read::Read::read]
    Visibility: public -/
@[trait_default, rust_fun "alloc::io::read::Read::read"]
axiom alloc.io.read.Read.read'.default
  {Self : Type _} (ReadInst : alloc.io.read.Read Self) :
  Self → Slice Std.U8 → Result ((core.result.Result Std.Usize
    core.io.error.Error) × Self × (Slice Std.U8))

/-- [memchr::memchr::memchr]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/memchr-2.8.3/src/memchr.rs', lines 27:0-27:59
    Name pattern: [memchr::memchr::memchr]
    Visibility: public -/
@[rust_fun "memchr::memchr::memchr"]
axiom memchr.memchr'.memchr'' : Std.U8 → Slice Std.U8 → Result (Option Std.Usize)

/-- [memchr::memchr::memrchr]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/memchr-2.8.3/src/memchr.rs', lines 59:0-59:60
    Name pattern: [memchr::memchr::memrchr]
    Visibility: public -/
@[rust_fun "memchr::memchr::memrchr"]
axiom memchr.memchr'.memrchr : Std.U8 → Slice Std.U8 → Result (Option Std.Usize)

/-- [mimalloc::{impl core::alloc::global::GlobalAlloc for mimalloc::MiMalloc}::alloc]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/mimalloc-0.1.52/src/lib.rs', lines 50:4-50:53
    Name pattern: [mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::alloc]
    Visibility: public -/
@[rust_fun
  "mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::alloc"]
axiom mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.alloc
  : mimalloc.MiMalloc → core.alloc.layout.Layout → Result (MutRawPtr Std.U8)

/-- [mimalloc::{impl core::alloc::global::GlobalAlloc for mimalloc::MiMalloc}::alloc_zeroed]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/mimalloc-0.1.52/src/lib.rs', lines 55:4-55:60
    Name pattern: [mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::alloc_zeroed]
    Visibility: public -/
@[rust_fun
  "mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::alloc_zeroed"]
axiom mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.alloc_zeroed
  : mimalloc.MiMalloc → core.alloc.layout.Layout → Result (MutRawPtr Std.U8)

/-- [mimalloc::{impl core::alloc::global::GlobalAlloc for mimalloc::MiMalloc}::dealloc]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/mimalloc-0.1.52/src/lib.rs', lines 60:4-60:59
    Name pattern: [mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::dealloc]
    Visibility: public -/
@[rust_fun
  "mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::dealloc"]
axiom mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.dealloc
  :
  mimalloc.MiMalloc → MutRawPtr Std.U8 → core.alloc.layout.Layout → Result Unit

/-- [mimalloc::{impl core::alloc::global::GlobalAlloc for mimalloc::MiMalloc}::realloc]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/mimalloc-0.1.52/src/lib.rs', lines 65:4-65:86
    Name pattern: [mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::realloc]
    Visibility: public -/
@[rust_fun
  "mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::realloc"]
axiom mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.realloc
  :
  mimalloc.MiMalloc → MutRawPtr Std.U8 → core.alloc.layout.Layout → Std.Usize →
    Result (MutRawPtr Std.U8)

/-- [leap_kernel::limits::CONFIG]
    Source: 'src/limits.rs', lines 65:0-65:72 -/
axiom limits.CONFIG : Result (std.sync.once_lock.OnceLock limits.Config)

/-- [leap_kernel::limits::configure]:
    Source: 'src/limits.rs', lines 70:0-83:1
    Visibility: public -/
axiom limits.configure : limits.Rules → Result (core.result.Result Unit Str)

/-- [leap_kernel::limits::with_limits]:
    Source: 'src/limits.rs', lines 103:0-116:1
    Visibility: public -/
axiom limits.with_limits
  {T : Type _} {T1 : Type _} (coreopsfunctionFnOnceT1TupleTInst :
  core.ops.function.FnOnce T1 Unit T) :
  Std.U64 → Std.U32 → core.sync.atomic.Atomic Bool
    (core.sync.atomic.private.Align1 Std.U8) → T1 → Result T

/-- [leap_kernel::limits::{impl core::clone::Clone for leap_kernel::limits::CancelToken}::clone]:
    Source: 'src/limits.rs', lines 119:9-119:14
    Visibility: public -/
def limits.CancelToken.Insts.CoreCloneClone.clone (t : limits.CancelToken) : Result limits.CancelToken := ok t

/-- [leap_kernel::main]:
    Source: 'src/main.rs', lines 5:0-77:1 -/
axiom main : Result Unit

axiom alloc.sync.Arc.strong_count
  {T : Type _} (A : Type _) : alloc.sync.Arc T → Result Std.Usize

/-- The ABI emitted by the stamped kernel's build script. -/
def flat.fingerprint : Result Std.U64 := ok 0xf96e7f782433c872#u64

axiom flat.invalidDataError : Str → core.io.error.Error

noncomputable def flat.bad (message : Str) : Result core.io.error.Error :=
  ok (flat.invalidDataError message)

noncomputable def bytemuck.cast_slice {A B : Type _} (_ : bytemuck.no_uninit.NoUninit A)
    (_ : bytemuck.anybitpattern.AnyBitPattern B) (s : Slice A) : Result (Slice B) :=
  KernelModel.FlatCast.castSection s

axiom core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.fold
  {T : Type _} {Acc : Type _} {Fold : Type _} {N : Std.Usize}
  (opsfunctionFnMutFoldPairAccInst : core.ops.function.FnMut Fold (Acc × T)
  Acc) :
  core.array.iter.IntoIter T N → Acc → Fold → Result Acc

axiom core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.fold
  {A : Type _} {B : Type _} {Acc : Type _} {F : Type _} {Clause0_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause0_Item)
  (opsfunctionFnMutFPairAccInst : core.ops.function.FnMut F (Acc ×
  Clause0_Item) Acc) :
  core.iter.adapters.chain.Chain A B → Acc → F → Result Acc

axiom
  core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.fold
  {I : Type _} {Acc : Type _} {Fold : Type _} {Clause0_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFoldPairAccPairUsizeClause0_ItemAccInst :
  core.ops.function.FnMut Fold (Acc × (Std.Usize × Clause0_Item)) Acc) :
  core.iter.adapters.enumerate.Enumerate I → Acc → Fold → Result Acc

axiom
  core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.fold
  {I : Type _} {P : Type _} {Acc : Type _} {Fold : Type _} {Clause0_Item :
  Type _} (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool) (opsfunctionFnMutFoldPairAccInst
  : core.ops.function.FnMut Fold (Acc × Clause0_Item) Acc) :
  core.iter.adapters.filter.Filter I P → Acc → Fold → Result Acc

axiom core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.fold
  {B : Type _} {I : Type _} {F : Type _} {Acc : Type _} {G : Type _}
  {Clause0_Item : Type _} (traitsiteratorIteratorInst :
  core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBInst : core.ops.function.FnMut F
  Clause0_Item B) (opsfunctionFnMutGPairAccInst : core.ops.function.FnMut G
  (Acc × B) Acc) :
  core.iter.adapters.map.Map I F → Acc → G → Result Acc

axiom
  core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.fold
  {I : Type _} {P : Type _} {AAA : Type _} {FFF : Type _} {Clause0_Item :
  Type _} (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool) (opsfunctionFnMutFFFPairAAAInst
  : core.ops.function.FnMut FFF (AAA × Clause0_Item) AAA) :
  core.iter.adapters.take_while.TakeWhile I P → AAA → FFF → Result AAA

axiom core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.fold
  {A : Type _} {B : Type _} {Acc : Type _} {F : Type _} {Clause0_Item : Type _}
  {Clause1_Item : Type _} (traitsiteratorIteratorInst :
  core.iter.traits.iterator.Iterator A Clause0_Item)
  (traitsiteratorIteratorInst1 : core.iter.traits.iterator.Iterator B
  Clause1_Item) (opsfunctionFnMutFPairAccPairAccInst : core.ops.function.FnMut
  F (Acc × (Clause0_Item × Clause1_Item)) Acc) :
  core.iter.adapters.zip.Zip A B → Acc → F → Result Acc

axiom core.iter.traits.iterator.Iterator.fold.default
  {Self : Type _} {B : Type _} {F : Type _} {Clause0_Item : Type _}
  (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutFPairBInst : core.ops.function.FnMut F (B × Clause0_Item) B)
  :
  Self → B → F → Result B

axiom alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.fold
  {T : Type _} {A : Type _} {B : Type _} {F : Type _}
  (coreopsfunctionFnMutFPairBInst : core.ops.function.FnMut F (B × T) B) :
  alloc.vec.drain.Drain T A → B → F → Result B

axiom alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.fold
  {T : Type _} {A : Type _} {B : Type _} {F : Type _}
  (coreopsfunctionFnMutFPairBInst : core.ops.function.FnMut F (B × T) B) :
  alloc.vec.into_iter.IntoIter T → B → F → Result B

axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.fold
  {K : Type _} {V : Type _} {B : Type _} {F : Type _}
  (coreopsfunctionFnMutFPairBPairSharedAKSharedAVBInst :
  core.ops.function.FnMut F (B × (K × V)) B) :
  std.collections.hash.map.Iter K V → B → F → Result B

axiom alloc.string.FromUtf8Error.Insts.CoreFmtDebug.fmt
  :
  alloc.string.FromUtf8Error → core.fmt.Formatter → Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter)

/-- The BLAKE3 digest of these bytes at the artifact format boundary. -/
axiom parse.artifact.io.blake3Digest : Slice Std.U8 → Array Std.U8 32#usize

noncomputable def parse.artifact.io.section_hash (bytes : Slice Std.U8) : Result (Array Std.U8 32#usize) :=
  ok (parse.artifact.io.blake3Digest bytes)

axiom json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.fold
  {B : Type _} {F : Type _} (coreopsfunctionFnMutFPairBValueBInst :
  core.ops.function.FnMut F (B × json.Value) B) :
  json.Elements → B → F → Result B

axiom snapshot.path : std.path.Path → Result std.path.PathBuf

/-- The host constructs an io::Error of kind Other with the supplied message. -/
axiom snapshot.thaw.otherError : Str → core.io.error.Error

noncomputable def snapshot.thaw.refused (message : Str) : Result core.io.error.Error :=
  ok (snapshot.thaw.otherError message)

axiom alloc.sync.Arc.ptr_eq
  {T : Type _} (A : Type _) : alloc.sync.Arc T → alloc.sync.Arc T → Result Bool

axiom core.io.write.Write.write_all.default
  {Self : Type _} (WriteInst : core.io.write.Write Self) :
  Self → Slice Std.U8 → Result ((core.result.Result Unit core.io.error.Error) ×
    Self)

/-- [core::slice::{[T]}::sort_unstable]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 3150:4-3152:15
    Name pattern: [core::slice::{[@T]}::sort_unstable]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::sort_unstable"]
axiom core.slice.Slice.sort_unstable
  {T : Type _} (cmpOrdInst : core.cmp.Ord T) : Slice T → Result (Slice T)

/-- [core::slice::{[T]}::sort_unstable_by]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 3205:4-3207:37
    Name pattern: [core::slice::{[@T]}::sort_unstable_by]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::sort_unstable_by"]
axiom core.slice.Slice.sort_unstable_by
  {T : Type _} {F : Type _} (opsfunctionFnMutFPairShared0TSharedTOrderingInst :
  core.ops.function.FnMut F (T × T) Ordering) :
  Slice T → F → Result (Slice T)

/-- [leap_kernel::ingest::blocks]:
    Source: 'src/ingest.rs', lines 393:0-418:1 -/
axiom ingest.blocks
  {T0 : Type _} {T1 : Type _} (allocioreadReadInst : alloc.io.read.Read T0)
  (coreopsfunctionFnMutT1TupleSharedSliceU8ResultTupleErrorDiagnosticInst :
  core.ops.function.FnMut T1 (Slice Std.U8) (core.result.Result Unit
  (error_ast.Error error.Diagnostic))) :
  T0 → T1 → Result (core.result.Result Unit (error_ast.Error error.Diagnostic))

/-- [leap_kernel::ingest::blocks::<_, leap_kernel::parse::{leap_kernel::parse::Input}::read_inner::{closure}<_, _, _, _, _, _, _>>]:
    Source: 'src/ingest.rs', lines 393:0-418:1 -/
axiom ingest.blocksT0read_innerclosure
  {T0 : Type _} (allocioreadReadInst : alloc.io.read.Read T0)
  (allocioreadReadInst1 : alloc.io.read.Read T0) :
  T0 → parse.Input.read_inner.closure T0 → Result ((core.result.Result Unit
    (error_ast.Error error.Diagnostic)) × (parse.Input.read_inner.closure T0) ×
    (parse.Input.read_inner.closure T0) × (parse.Input.read_inner.closure T0) ×
    (parse.Input.read_inner.closure T0))

/-- [leap_kernel::parse::{leap_kernel::parse::Input}::fast_lines_block]:
    Source: 'src/parse.rs', lines 1068:4-1131:5 -/
axiom parse.Input.fast_lines_block
  :
  parse.Input → Slice Std.U8 → Std.U64 → Bool → Bool → String → Result (Bool ×
    parse.Input × (Slice Std.U8) × Std.U64 × String)

/-- [leap_kernel::parse::{leap_kernel::parse::Input}::fast_line_other]:
    Source: 'src/parse.rs', lines 1235:4-1441:5 -/
axiom parse.Input.fast_line_other
  :
  parse.Input → Slice Std.U8 → Bool → Bool → String → Result ((Option ((Slice
    Std.U8) × Bool)) × parse.Input × String)

/-- [std::fs::{std::fs::File}::sync_all]:
    Source: '/rustc/library/std/src/fs.rs', lines 783:4-783:44
    Name pattern: [std::fs::{std::fs::File}::sync_all]
    Visibility: public -/
@[rust_fun "std::fs::{std::fs::File}::sync_all"]
axiom std.fs.File.sync_all
  : std.fs.File → Result (core.result.Result Unit core.io.error.Error)

/-- [std::fs::{impl core::io::write::Write for std::fs::File}::flush]:
    Source: '/rustc/library/std/src/fs.rs', lines 1531:4-1531:41
    Name pattern: [std::fs::{core::io::write::Write<std::fs::File>}::flush]
    Visibility: public -/
@[rust_fun "std::fs::{core::io::write::Write<std::fs::File>}::flush"]
axiom std.fs.File.Insts.CoreIoWriteWrite.flush
  :
  std.fs.File → Result ((core.result.Result Unit core.io.error.Error) ×
    std.fs.File)

/-- [std::fs::{impl core::io::write::Write for std::fs::File}::write]:
    Source: '/rustc/library/std/src/fs.rs', lines 1520:4-1520:56
    Name pattern: [std::fs::{core::io::write::Write<std::fs::File>}::write]
    Visibility: public -/
@[rust_fun "std::fs::{core::io::write::Write<std::fs::File>}::write"]
axiom std.fs.File.Insts.CoreIoWriteWrite.write
  :
  std.fs.File → Slice Std.U8 → Result ((core.result.Result Std.Usize
    core.io.error.Error) × std.fs.File)

/-- [std::fs::{impl core::io::write::Write for std::fs::File}::write_all]:
    Source: '/rustc/library/std/src/fs.rs', lines 1519:0-1519:19
    Name pattern: [std::fs::{core::io::write::Write<std::fs::File>}::write_all] -/
@[rust_fun "std::fs::{core::io::write::Write<std::fs::File>}::write_all"]
axiom std.fs.File.Insts.CoreIoWriteWrite.write_all
  :
  std.fs.File → Slice Std.U8 → Result ((core.result.Result Unit
    core.io.error.Error) × std.fs.File)

/-- [std::fs::{impl core::io::seek::Seek for std::fs::File}::stream_position]:
    Source: '/rustc/library/std/src/fs.rs', lines 1543:4-1543:52
    Name pattern: [std::fs::{core::io::seek::Seek<std::fs::File>}::stream_position]
    Visibility: public -/
@[rust_fun "std::fs::{core::io::seek::Seek<std::fs::File>}::stream_position"]
axiom std.fs.File.Insts.CoreIoSeekSeek.stream_position
  :
  std.fs.File → Result ((core.result.Result Std.U64 core.io.error.Error) ×
    std.fs.File)

/-- [std::fs::{impl core::io::seek::Seek for std::fs::File}::seek]:
    Source: '/rustc/library/std/src/fs.rs', lines 1537:4-1537:56
    Name pattern: [std::fs::{core::io::seek::Seek<std::fs::File>}::seek]
    Visibility: public -/
@[rust_fun "std::fs::{core::io::seek::Seek<std::fs::File>}::seek"]
axiom std.fs.File.Insts.CoreIoSeekSeek.seek
  :
  std.fs.File → core.io.seek.SeekFrom → Result ((core.result.Result Std.U64
    core.io.error.Error) × std.fs.File)

/-- [std::fs::{std::fs::OpenOptions}::new]:
    Source: '/rustc/library/std/src/fs.rs', lines 1914:4-1914:24
    Name pattern: [std::fs::{std::fs::OpenOptions}::new]
    Visibility: public -/
@[rust_fun "std::fs::{std::fs::OpenOptions}::new"]
def std.fs.OpenOptions.new : Result std.fs.OpenOptions :=
  ok ⟨false, false, false, false, false, false⟩

/-- [std::fs::{std::fs::OpenOptions}::write]:
    Source: '/rustc/library/std/src/fs.rs', lines 1952:4-1952:53
    Name pattern: [std::fs::{std::fs::OpenOptions}::write]
    Visibility: public -/
@[rust_fun "std::fs::{std::fs::OpenOptions}::write"]
def std.fs.OpenOptions.write (o : std.fs.OpenOptions) (b : Bool) :
    Result (std.fs.OpenOptions × (std.fs.OpenOptions → std.fs.OpenOptions)) :=
  ok ({ o with writeFlag := b }, fun o' => o')

/-- [std::fs::{std::fs::OpenOptions}::create_new]:
    Source: '/rustc/library/std/src/fs.rs', lines 2088:4-2088:63
    Name pattern: [std::fs::{std::fs::OpenOptions}::create_new]
    Visibility: public -/
@[rust_fun "std::fs::{std::fs::OpenOptions}::create_new"]
def std.fs.OpenOptions.create_new (o : std.fs.OpenOptions) (b : Bool) :
    Result (std.fs.OpenOptions × (std.fs.OpenOptions → std.fs.OpenOptions)) :=
  ok ({ o with createNewFlag := b }, fun o' => o')

/-- [std::fs::{std::fs::OpenOptions}::open]:
    Source: '/rustc/library/std/src/fs.rs', lines 2137:4-2137:67
    Name pattern: [std::fs::{std::fs::OpenOptions}::open]
    Visibility: public -/
@[rust_fun "std::fs::{std::fs::OpenOptions}::open"]
axiom std.fs.OpenOptions.open
  {P : Type _} (coreconvertAsRefPPathInst : core.convert.AsRef P std.path.Path)
  :
  std.fs.OpenOptions → P → Result (core.result.Result std.fs.File
    core.io.error.Error)

/-- [std::fs::remove_file]:
    Source: '/rustc/library/std/src/fs.rs', lines 2923:0-2923:61
    Name pattern: [std::fs::remove_file]
    Visibility: public -/
@[rust_fun "std::fs::remove_file"]
axiom std.fs.remove_file
  {P : Type _} (coreconvertAsRefPPathInst : core.convert.AsRef P std.path.Path)
  :
  P → Result (core.result.Result Unit core.io.error.Error)

/-- [std::fs::rename]:
    Source: '/rustc/library/std/src/fs.rs', lines 3055:0-3055:79
    Name pattern: [std::fs::rename]
    Visibility: public -/
@[rust_fun "std::fs::rename"]
axiom std.fs.rename
  {P : Type _} {Q : Type _} (coreconvertAsRefPPathInst : core.convert.AsRef P
  std.path.Path) (coreconvertAsRefQPathInst : core.convert.AsRef Q
  std.path.Path) :
  P → Q → Result (core.result.Result Unit core.io.error.Error)

/-- [std::path::{impl core::convert::From<std::ffi::os_str::OsString> for std::path::PathBuf}::from]:
    Source: '/rustc/library/std/src/path.rs', lines 1999:4-1999:35
    Name pattern: [std::path::{core::convert::From<std::path::PathBuf, std::ffi::os_str::OsString>}::from]
    Visibility: public -/
@[rust_fun
  "std::path::{core::convert::From<std::path::PathBuf, std::ffi::os_str::OsString>}::from"]
def std.path.PathBuf.Insts.CoreConvertFromOsString.from (s : std.ffi.os_str.OsString) : Result std.path.PathBuf :=
  ok ⟨s.bytes⟩

/-- [std::path::{std::path::Path}::as_os_str]:
    Source: '/rustc/library/std/src/path.rs', lines 2436:4-2436:37
    Name pattern: [std::path::{std::path::Path}::as_os_str]
    Visibility: public -/
@[rust_fun "std::path::{std::path::Path}::as_os_str"]
def std.path.Path.as_os_str (p : std.path.Path) : Result std.ffi.os_str.OsStr :=
  ok ⟨p.bytes⟩

/-- [std::path::{impl core::convert::AsRef<std::path::Path> for std::path::Path}::as_ref]:
    Source: '/rustc/library/std/src/path.rs', lines 3877:4-3877:29
    Name pattern: [std::path::{core::convert::AsRef<std::path::Path, std::path::Path>}::as_ref]
    Visibility: public -/
@[rust_fun
  "std::path::{core::convert::AsRef<std::path::Path, std::path::Path>}::as_ref"]
def std.path.Path.Insts.CoreConvertAsRefPath.as_ref (p : std.path.Path) : Result std.path.Path :=
  ok p

/-- [std::path::{impl core::convert::AsRef<std::path::Path> for std::path::PathBuf}::as_ref]:
    Source: '/rustc/library/std/src/path.rs', lines 3926:4-3926:29
    Name pattern: [std::path::{core::convert::AsRef<std::path::PathBuf, std::path::Path>}::as_ref]
    Visibility: public -/
@[rust_fun
  "std::path::{core::convert::AsRef<std::path::PathBuf, std::path::Path>}::as_ref"]
def std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref (p : std.path.PathBuf) : Result std.path.Path :=
  ok ⟨p.bytes⟩

/-- [alloc::io::buffered::bufwriter::{alloc::io::buffered::bufwriter::BufWriter<W>}::with_capacity]:
    Source: '/rustc/library/alloc/src/io/buffered/bufwriter.rs', lines 131:4-131:67
    Name pattern: [alloc::io::buffered::bufwriter::{alloc::io::buffered::bufwriter::BufWriter<@W>}::with_capacity]
    Visibility: public -/
@[rust_fun
  "alloc::io::buffered::bufwriter::{alloc::io::buffered::bufwriter::BufWriter<@W>}::with_capacity"]
axiom alloc.io.buffered.bufwriter.BufWriter.with_capacity
  {W : Type _} (coreiowriteWriteInst : core.io.write.Write W) :
  Std.Usize → W → Result (alloc.io.buffered.bufwriter.BufWriter W)

/-- [alloc::io::buffered::bufwriter::{alloc::io::buffered::bufwriter::BufWriter<W>}::into_inner]:
    Source: '/rustc/library/alloc/src/io/buffered/bufwriter.rs', lines 156:4-156:74
    Name pattern: [alloc::io::buffered::bufwriter::{alloc::io::buffered::bufwriter::BufWriter<@W>}::into_inner]
    Visibility: public -/
@[rust_fun
  "alloc::io::buffered::bufwriter::{alloc::io::buffered::bufwriter::BufWriter<@W>}::into_inner"]
axiom alloc.io.buffered.bufwriter.BufWriter.into_inner
  {W : Type _} (coreiowriteWriteInst : core.io.write.Write W) :
  alloc.io.buffered.bufwriter.BufWriter W → Result (core.result.Result W
    (alloc.io.buffered.IntoInnerError (alloc.io.buffered.bufwriter.BufWriter
    W)))

/-- [alloc::io::buffered::bufwriter::{impl core::io::write::Write for alloc::io::buffered::bufwriter::BufWriter<W>}::flush]:
    Source: '/rustc/library/alloc/src/io/buffered/bufwriter.rs', lines 680:4-680:41
    Name pattern: [alloc::io::buffered::bufwriter::{core::io::write::Write<alloc::io::buffered::bufwriter::BufWriter<@W>>}::flush]
    Visibility: public -/
@[rust_fun
  "alloc::io::buffered::bufwriter::{core::io::write::Write<alloc::io::buffered::bufwriter::BufWriter<@W>>}::flush"]
axiom alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoWriteWrite.flush
  {W : Type _} (coreiowriteWriteInst : core.io.write.Write W) :
  alloc.io.buffered.bufwriter.BufWriter W → Result ((core.result.Result Unit
    core.io.error.Error) × (alloc.io.buffered.bufwriter.BufWriter W))

/-- [alloc::io::buffered::bufwriter::{impl core::io::write::Write for alloc::io::buffered::bufwriter::BufWriter<W>}::write_all]:
    Source: '/rustc/library/alloc/src/io/buffered/bufwriter.rs', lines 572:4-572:57
    Name pattern: [alloc::io::buffered::bufwriter::{core::io::write::Write<alloc::io::buffered::bufwriter::BufWriter<@W>>}::write_all]
    Visibility: public -/
@[rust_fun
  "alloc::io::buffered::bufwriter::{core::io::write::Write<alloc::io::buffered::bufwriter::BufWriter<@W>>}::write_all"]
axiom alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoWriteWrite.write_all
  {W : Type _} (coreiowriteWriteInst : core.io.write.Write W) :
  alloc.io.buffered.bufwriter.BufWriter W → Slice Std.U8 → Result
    ((core.result.Result Unit core.io.error.Error) ×
    (alloc.io.buffered.bufwriter.BufWriter W))

/-- [alloc::io::buffered::bufwriter::{impl core::io::write::Write for alloc::io::buffered::bufwriter::BufWriter<W>}::write]:
    Source: '/rustc/library/alloc/src/io/buffered/bufwriter.rs', lines 556:4-556:56
    Name pattern: [alloc::io::buffered::bufwriter::{core::io::write::Write<alloc::io::buffered::bufwriter::BufWriter<@W>>}::write]
    Visibility: public -/
@[rust_fun
  "alloc::io::buffered::bufwriter::{core::io::write::Write<alloc::io::buffered::bufwriter::BufWriter<@W>>}::write"]
axiom alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoWriteWrite.write
  {W : Type _} (coreiowriteWriteInst : core.io.write.Write W) :
  alloc.io.buffered.bufwriter.BufWriter W → Slice Std.U8 → Result
    ((core.result.Result Std.Usize core.io.error.Error) ×
    (alloc.io.buffered.bufwriter.BufWriter W))

/-- [alloc::io::buffered::bufwriter::{impl core::io::seek::Seek for alloc::io::buffered::bufwriter::BufWriter<W>}::seek]:
    Source: '/rustc/library/alloc/src/io/buffered/bufwriter.rs', lines 704:4-704:56
    Name pattern: [alloc::io::buffered::bufwriter::{core::io::seek::Seek<alloc::io::buffered::bufwriter::BufWriter<@W>>}::seek]
    Visibility: public -/
@[rust_fun
  "alloc::io::buffered::bufwriter::{core::io::seek::Seek<alloc::io::buffered::bufwriter::BufWriter<@W>>}::seek"]
axiom alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoSeekSeek.seek
  {W : Type _} (coreiowriteWriteInst : core.io.write.Write W)
  (coreioseekSeekInst : core.io.seek.Seek W) :
  alloc.io.buffered.bufwriter.BufWriter W → core.io.seek.SeekFrom → Result
    ((core.result.Result Std.U64 core.io.error.Error) ×
    (alloc.io.buffered.bufwriter.BufWriter W))

/-- [alloc::io::buffered::bufwriter::{impl core::io::seek::Seek for alloc::io::buffered::bufwriter::BufWriter<W>}::stream_position]:
    Source: '/rustc/library/alloc/src/io/buffered/bufwriter.rs', lines 700:0-700:52
    Name pattern: [alloc::io::buffered::bufwriter::{core::io::seek::Seek<alloc::io::buffered::bufwriter::BufWriter<@W>>}::stream_position] -/
@[rust_fun
  "alloc::io::buffered::bufwriter::{core::io::seek::Seek<alloc::io::buffered::bufwriter::BufWriter<@W>>}::stream_position"]
axiom
  alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoSeekSeek.stream_position
  {W : Type _} (coreiowriteWriteInst : core.io.write.Write W)
  (coreioseekSeekInst : core.io.seek.Seek W) :
  alloc.io.buffered.bufwriter.BufWriter W → Result ((core.result.Result Std.U64
    core.io.error.Error) × (alloc.io.buffered.bufwriter.BufWriter W))

/-- [alloc::io::buffered::{alloc::io::buffered::IntoInnerError<W>}::into_error]:
    Source: '/rustc/library/alloc/src/io/buffered/mod.rs', lines 147:4-147:36
    Name pattern: [alloc::io::buffered::{alloc::io::buffered::IntoInnerError<@W>}::into_error]
    Visibility: public -/
@[rust_fun
  "alloc::io::buffered::{alloc::io::buffered::IntoInnerError<@W>}::into_error"]
def alloc.io.buffered.IntoInnerError.into_error {W : Type _} (e : alloc.io.buffered.IntoInnerError W) :
    Result core.io.error.Error :=
  ok e.error

/-- [core::iter::traits::exact_size::ExactSizeIterator::len]:
    Source: '/rustc/library/core/src/iter/traits/exact_size.rs', lines 116:4-116:26
    Name pattern: [core::iter::traits::exact_size::ExactSizeIterator::len]
    Visibility: public -/
@[trait_default, rust_fun
  "core::iter::traits::exact_size::ExactSizeIterator::len"]
axiom core.iter.traits.exact_size.ExactSizeIterator.len.default
  {Self : Type _} {Clause0_Clause0_Item : Type _} (ExactSizeIteratorInst :
  core.iter.traits.exact_size.ExactSizeIterator Self Clause0_Clause0_Item) :
  Self → Result Std.Usize

/-! ### `OnceLock` and `Mutex` proof devices

No body core or arm equation calls these symbols: every reach is a host site. A cell's identity is
the `cell` field of its value; its content lives in the host cell, not in the value. -/

/-- The value of the sealed stand-in `std.sync.once_lock.OnceLock.new`. -/
def std.sync.once_lock.OnceLock.new.source (T : Type) : Result (std.sync.once_lock.OnceLock T) :=
  ok ⟨0⟩

/-- The opaque carrier of `std.sync.once_lock.OnceLock.new`'s value: the kernel cannot unfold `std.sync.once_lock.OnceLock.new` past it. -/
opaque std.sync.once_lock.OnceLock.new.sealed (T : Type) : {r : Result (std.sync.once_lock.OnceLock T) // r = @std.sync.once_lock.OnceLock.new.source T} := ⟨_, rfl⟩

@[rust_fun "std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::new"]
def std.sync.once_lock.OnceLock.new (T : Type) : Result (std.sync.once_lock.OnceLock T) :=
  (@std.sync.once_lock.OnceLock.new.sealed T).1

/-- `std.sync.once_lock.OnceLock.new` is its value, as functions. -/
theorem std.sync.once_lock.OnceLock.new.eq_source : @std.sync.once_lock.OnceLock.new = @std.sync.once_lock.OnceLock.new.source := by
  funext T
  exact (@std.sync.once_lock.OnceLock.new.sealed T).2

/-- The value of the sealed stand-in `std.sync.once_lock.OnceLock.get_or_init`. -/
def std.sync.once_lock.OnceLock.get_or_init.source {T F : Type} (coreopsfunctionFnOnceFTupleTInst : core.ops.function.FnOnce F Unit T) (_ : std.sync.once_lock.OnceLock T) (f : F) : Result T :=
  coreopsfunctionFnOnceFTupleTInst.call_once f ()

/-- The opaque carrier of `std.sync.once_lock.OnceLock.get_or_init`'s value: the kernel cannot unfold `std.sync.once_lock.OnceLock.get_or_init` past it. -/
opaque std.sync.once_lock.OnceLock.get_or_init.sealed {T F : Type} (coreopsfunctionFnOnceFTupleTInst : core.ops.function.FnOnce F Unit T) (c : std.sync.once_lock.OnceLock T) (f : F) : {r : Result T // r = @std.sync.once_lock.OnceLock.get_or_init.source T F coreopsfunctionFnOnceFTupleTInst c f} := ⟨_, rfl⟩

@[rust_fun "std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::get_or_init"]
def std.sync.once_lock.OnceLock.get_or_init {T F : Type} (coreopsfunctionFnOnceFTupleTInst : core.ops.function.FnOnce F Unit T) (c : std.sync.once_lock.OnceLock T) (f : F) : Result T :=
  (@std.sync.once_lock.OnceLock.get_or_init.sealed T F coreopsfunctionFnOnceFTupleTInst c f).1

/-- `std.sync.once_lock.OnceLock.get_or_init` is its value, as functions. -/
theorem std.sync.once_lock.OnceLock.get_or_init.eq_source : @std.sync.once_lock.OnceLock.get_or_init = @std.sync.once_lock.OnceLock.get_or_init.source := by
  funext T F coreopsfunctionFnOnceFTupleTInst c f
  exact (@std.sync.once_lock.OnceLock.get_or_init.sealed T F coreopsfunctionFnOnceFTupleTInst c f).2

/-- The value of the sealed stand-in `std.sync.once_lock.OnceLock.get_mut`. -/
def std.sync.once_lock.OnceLock.get_mut.source {T : Type} (c : std.sync.once_lock.OnceLock T) : Result ((Option T) × (Option T → std.sync.once_lock.OnceLock T)) :=
  ok (none, fun _ => c)

/-- The opaque carrier of `std.sync.once_lock.OnceLock.get_mut`'s value: the kernel cannot unfold `std.sync.once_lock.OnceLock.get_mut` past it. -/
opaque std.sync.once_lock.OnceLock.get_mut.sealed {T : Type} (c : std.sync.once_lock.OnceLock T) : {r : Result ((Option T) × (Option T → std.sync.once_lock.OnceLock T)) // r = @std.sync.once_lock.OnceLock.get_mut.source T c} := ⟨_, rfl⟩

@[rust_fun "std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::get_mut"]
def std.sync.once_lock.OnceLock.get_mut {T : Type} (c : std.sync.once_lock.OnceLock T) : Result ((Option T) × (Option T → std.sync.once_lock.OnceLock T)) :=
  (@std.sync.once_lock.OnceLock.get_mut.sealed T c).1

/-- `std.sync.once_lock.OnceLock.get_mut` is its value, as functions. -/
theorem std.sync.once_lock.OnceLock.get_mut.eq_source : @std.sync.once_lock.OnceLock.get_mut = @std.sync.once_lock.OnceLock.get_mut.source := by
  funext T c
  exact (@std.sync.once_lock.OnceLock.get_mut.sealed T c).2

/-- The value of the sealed stand-in `std.sync.once_lock.OnceLock.take`. -/
def std.sync.once_lock.OnceLock.take.source {T : Type} (c : std.sync.once_lock.OnceLock T) : Result ((Option T) × (std.sync.once_lock.OnceLock T)) :=
  ok (none, c)

/-- The opaque carrier of `std.sync.once_lock.OnceLock.take`'s value: the kernel cannot unfold `std.sync.once_lock.OnceLock.take` past it. -/
opaque std.sync.once_lock.OnceLock.take.sealed {T : Type} (c : std.sync.once_lock.OnceLock T) : {r : Result ((Option T) × (std.sync.once_lock.OnceLock T)) // r = @std.sync.once_lock.OnceLock.take.source T c} := ⟨_, rfl⟩

@[rust_fun "std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::take"]
def std.sync.once_lock.OnceLock.take {T : Type} (c : std.sync.once_lock.OnceLock T) : Result ((Option T) × (std.sync.once_lock.OnceLock T)) :=
  (@std.sync.once_lock.OnceLock.take.sealed T c).1

/-- `std.sync.once_lock.OnceLock.take` is its value, as functions. -/
theorem std.sync.once_lock.OnceLock.take.eq_source : @std.sync.once_lock.OnceLock.take = @std.sync.once_lock.OnceLock.take.source := by
  funext T c
  exact (@std.sync.once_lock.OnceLock.take.sealed T c).2

/-- The value of the sealed stand-in `std.sync.poison.mutex.Mutex.new`. -/
def std.sync.poison.mutex.Mutex.new.source {T : Type} (v : T) : Result (std.sync.poison.mutex.Mutex T) :=
  ok ⟨0, v⟩

/-- The opaque carrier of `std.sync.poison.mutex.Mutex.new`'s value: the kernel cannot unfold `std.sync.poison.mutex.Mutex.new` past it. -/
opaque std.sync.poison.mutex.Mutex.new.sealed {T : Type} (v : T) : {r : Result (std.sync.poison.mutex.Mutex T) // r = @std.sync.poison.mutex.Mutex.new.source T v} := ⟨_, rfl⟩

@[rust_fun "std::sync::poison::mutex::{std::sync::poison::mutex::Mutex<@T>}::new"]
def std.sync.poison.mutex.Mutex.new {T : Type} (v : T) : Result (std.sync.poison.mutex.Mutex T) :=
  (@std.sync.poison.mutex.Mutex.new.sealed T v).1

/-- `std.sync.poison.mutex.Mutex.new` is its value, as functions. -/
theorem std.sync.poison.mutex.Mutex.new.eq_source : @std.sync.poison.mutex.Mutex.new = @std.sync.poison.mutex.Mutex.new.source := by
  funext T v
  exact (@std.sync.poison.mutex.Mutex.new.sealed T v).2

/-- The value of the sealed stand-in `std.sync.poison.mutex.Mutex.lock`. -/
def std.sync.poison.mutex.Mutex.lock.source {T : Type} (m : std.sync.poison.mutex.Mutex T) : Result (core.result.Result (std.sync.poison.mutex.MutexGuard T)
      (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard T))) :=
  ok (.Ok ⟨m.cell, m.init⟩)

/-- The opaque carrier of `std.sync.poison.mutex.Mutex.lock`'s value: the kernel cannot unfold `std.sync.poison.mutex.Mutex.lock` past it. -/
opaque std.sync.poison.mutex.Mutex.lock.sealed {T : Type} (m : std.sync.poison.mutex.Mutex T) : {r : Result (core.result.Result (std.sync.poison.mutex.MutexGuard T)
      (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard T))) // r = @std.sync.poison.mutex.Mutex.lock.source T m} := ⟨_, rfl⟩

@[rust_fun "std::sync::poison::mutex::{std::sync::poison::mutex::Mutex<@T>}::lock"]
def std.sync.poison.mutex.Mutex.lock {T : Type} (m : std.sync.poison.mutex.Mutex T) : Result (core.result.Result (std.sync.poison.mutex.MutexGuard T)
      (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard T))) :=
  (@std.sync.poison.mutex.Mutex.lock.sealed T m).1

/-- `std.sync.poison.mutex.Mutex.lock` is its value, as functions. -/
theorem std.sync.poison.mutex.Mutex.lock.eq_source : @std.sync.poison.mutex.Mutex.lock = @std.sync.poison.mutex.Mutex.lock.source := by
  funext T m
  exact (@std.sync.poison.mutex.Mutex.lock.sealed T m).2

/-- The guard's value as its holder has it. -/
@[rust_fun
  "std::sync::poison::mutex::{core::ops::deref::Deref<std::sync::poison::mutex::MutexGuard<'0, @T>, @T>}::deref"]
def std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDeref.deref {T : Type}
    (g : std.sync.poison.mutex.MutexGuard T) : Result T :=
  ok g.val

/-- Writing through the guard replaces the holder's value. -/
@[rust_fun
  "std::sync::poison::mutex::{core::ops::deref::DerefMut<std::sync::poison::mutex::MutexGuard<'0, @T>, @T>}::deref_mut"]
def std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut {T : Type}
    (g : std.sync.poison.mutex.MutexGuard T) :
    Result (T × (T → std.sync.poison.mutex.MutexGuard T)) :=
  ok (g.val, fun v => { g with val := v })

/-- [std::sync::poison::{impl core::fmt::Debug for std::sync::poison::PoisonError<T>}::fmt]:
    Source: '/rustc/library/std/src/sync/poison.rs', lines 244:4-244:60
    Name pattern: [std::sync::poison::{core::fmt::Debug<std::sync::poison::PoisonError<@T>>}::fmt]
    Visibility: public -/
@[rust_fun
  "std::sync::poison::{core::fmt::Debug<std::sync::poison::PoisonError<@T>>}::fmt"]
axiom std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt
  {T : Type _} :
  std.sync.poison.PoisonError T → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

@[rust_fun "std::process::id"]
axiom std.process.id : Result Std.U32

/-- The value of the sealed stand-in `core.mem.size_of_val`. -/
def core.mem.size_of_val.source {T : Type _} (_ : T) : Result Std.Usize :=
  ok 0#usize

/-- The opaque carrier of `core.mem.size_of_val`'s value: the kernel cannot unfold `core.mem.size_of_val` past it. -/
opaque core.mem.size_of_val.sealed {T : Type _} (x : T) : {r : Result Std.Usize // r = @core.mem.size_of_val.source T x} := ⟨_, rfl⟩

/-- [core::mem::size_of_val]:
    Source: '/rustc/library/core/src/mem/mod.rs', lines 410:0-410:53
    Name pattern: [core::mem::size_of_val]
    Visibility: public
    Proof device: zero. No trusted object depends on it: `gen-host-graph.py` refuses every generated body core and
    arm equation that reaches it; `decoded_bytes`, its one reader, is the `decodedBytes` site. -/
@[rust_fun "core::mem::size_of_val"]
def core.mem.size_of_val {T : Type _} (x : T) : Result Std.Usize :=
  (@core.mem.size_of_val.sealed T x).1

/-- `core.mem.size_of_val` is its value, as functions. -/
theorem core.mem.size_of_val.eq_source : @core.mem.size_of_val = @core.mem.size_of_val.source := by
  funext T x
  exact (@core.mem.size_of_val.sealed T x).2

/-- The value of the sealed stand-in `alloc.string.String.capacity`. -/
def alloc.string.String.capacity.source (_ : String) : Result Std.Usize :=
  ok 0#usize

/-- The opaque carrier of `alloc.string.String.capacity`'s value: the kernel cannot unfold `alloc.string.String.capacity` past it. -/
opaque alloc.string.String.capacity.sealed (s : String) : {r : Result Std.Usize // r = @alloc.string.String.capacity.source s} := ⟨_, rfl⟩

/-- [alloc::string::{alloc::string::String}::capacity]:
    Source: '/rustc/library/alloc/src/string.rs', lines 1207:4-1207:41
    Name pattern: [alloc::string::{alloc::string::String}::capacity]
    Visibility: public
    Proof device: zero. No trusted object depends on it: `gen-host-graph.py` refuses every generated body core and
    arm equation that reaches it; `decoded_bytes`, its one reader, is the `decodedBytes` site. -/
@[rust_fun "alloc::string::{alloc::string::String}::capacity"]
def alloc.string.String.capacity (s : String) : Result Std.Usize :=
  (@alloc.string.String.capacity.sealed s).1

/-- `alloc.string.String.capacity` is its value, as functions. -/
theorem alloc.string.String.capacity.eq_source : @alloc.string.String.capacity = @alloc.string.String.capacity.source := by
  funext s
  exact (@alloc.string.String.capacity.sealed s).2

/-- `mem::drop` as a `FnOnce`: the value goes and nothing is returned. -/
def core.mem.drop.Insts.CoreOpsFunctionFnOnceTupleTTuple.call_once {T : Type _} (_ : Unit) (_ : T) : Result Unit :=
  ok ()

/-- `Result::unwrap_err`: an `Err`'s error; an `Ok` panics. -/
def core.result.Result.unwrap_err {T : Type _} {E : Type _} (_ : core.fmt.Debug T) :
    core.result.Result T E → Result E
  | .Ok _ => Aeneas.Std.Result.fail .panic
  | .Err e => Aeneas.Std.Result.ok e

/-- `PoisonError::into_inner`: the value the error carries. -/
def std.sync.poison.PoisonError.into_inner {T : Type} (e : std.sync.poison.PoisonError T) : Result T :=
  ok e.inner

/-- `PoisonError::into_inner` as a `FnOnce`. -/
def std.sync.poison.PoisonError.into_inner.Insts.CoreOpsFunctionFnOnceTuplePoisonErrorT.call_once {T : Type}
    (_ : Unit) (e : std.sync.poison.PoisonError T) : Result T :=
  ok e.inner

/-- `Mutex::into_inner`: the host's site that consumes a mutex for its value. -/
axiom std.sync.poison.mutex.Mutex.into_inner {T : Type} :
  std.sync.poison.mutex.Mutex T → Result (core.result.Result T (std.sync.poison.PoisonError T))

/-- `mpsc::channel`: the host's site that creates a channel and its two ends. -/
axiom std.sync.mpsc.channel (T : Type _) : Result ((std.sync.mpsc.Sender T) × (std.sync.mpsc.Receiver T))

/-- `Sender::send`: the host's site that queues a value on a channel. -/
axiom std.sync.mpsc.Sender.send {T : Type _} :
  std.sync.mpsc.Sender T → T → Result (core.result.Result Unit (std.sync.mpsc.SendError T))

/-- `Receiver::recv`: the host's site that takes a channel's oldest value. -/
axiom std.sync.mpsc.Receiver.recv {T : Type _} :
  std.sync.mpsc.Receiver T → Result (core.result.Result T std.sync.mpsc.RecvError)

/-- `thread::Builder::new`: no name and the default stack size. -/
def std.thread.builder.Builder.new : Result std.thread.builder.Builder := ok ⟨none, none⟩

/-- `Builder::name`. -/
def std.thread.builder.Builder.name (b : std.thread.builder.Builder) (n : String) :
    Result std.thread.builder.Builder :=
  ok { b with threadName := some n }

/-- `Builder::stack_size`. -/
def std.thread.builder.Builder.stack_size (b : std.thread.builder.Builder) (n : Std.Usize) :
    Result std.thread.builder.Builder :=
  ok { b with stackSize := some n }

/-- `Builder::spawn`: the host's site that starts a thread running the closure. -/
axiom std.thread.builder.Builder.spawn {F : Type _} {T : Type _}
  (coreopsfunctionFnOnceFTupleTInst : core.ops.function.FnOnce F Unit T) :
  std.thread.builder.Builder → F →
    Result (core.result.Result (std.thread.join_handle.JoinHandle T) core.io.error.Error)

/-- `AtomicU64::new`, which only the checkpoint counter's static (`CHECKPOINTS`) calls: that static's host cell, which
starts at the value. -/
def core.sync.atomic.AtomicU64Align8U64.new (v : Std.U64) :
    Result (core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64)) :=
  ok ⟨0, v⟩

/-- `AtomicU64::fetch_update`: the host's atomic read-modify-write site. -/
axiom core.sync.atomic.AtomicU64Align8U64.fetch_update {F : Type _}
  (opsfunctionFnMutFTupleU64OptionU64Inst : core.ops.function.FnMut F Std.U64 (Option Std.U64)) :
  core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64) →
    core.sync.atomic.Ordering → core.sync.atomic.Ordering → F → Result (core.result.Result Std.U64 Std.U64)

/-- The error `read_exact` returns when its input ends first. -/
axiom alloc.io.read.readExactEof : core.io.error.Error

/-- `Read::read_exact` on a byte slice (`impl Read for &[u8]`): the slice's first `buf.len()` bytes are copied into
`buf` and the slice moves past them; a slice shorter than `buf` is consumed whole, `buf` is left, and the call fails. -/
noncomputable def Shared0SliceU8.Insts.AllocIoReadRead.read_exact (s buf : Slice Std.U8) :
    Result ((core.result.Result Unit core.io.error.Error) × (Slice Std.U8) × (Slice Std.U8)) :=
  if buf.val.length ≤ s.val.length then
    ok (.Ok (), .from (s.val.drop buf.val.length) (Nat.le_trans (by simp) s.property),
      .from (s.val.take buf.val.length) (Nat.le_trans (by simp) s.property))
  else ok (.Err alloc.io.read.readExactEof, .from [] (by simp), buf)

/-- The generic `Read::read_exact`, which no reader the kernel uses takes: the byte slice's own `read_exact` overrides
it. -/
axiom alloc.io.read.Read.read_exact.default {Self : Type _} (ReadInst : alloc.io.read.Read Self) :
  Self → Slice Std.U8 → Result ((core.result.Result Unit core.io.error.Error) × Self × (Slice Std.U8))

/-- `Mapped::new`: the handle holds what the caller's backing gives through its `AsRef`. -/
def flat.mapped.Mapped.new
    (backing : alloc.sync.Arc (Dyn (fun _dyn => core.convert.AsRef _dyn (Slice Std.U8)))) :
    Result flat.mapped.Mapped :=
  ok ⟨(alloc.sync.Arc.deref backing).inst.as_ref (alloc.sync.Arc.deref backing).value⟩

/-- `Mapped`'s `Clone`: the same handle (the std `Arc` clone). -/
def flat.mapped.Mapped.Insts.CoreCloneClone.clone (m : flat.mapped.Mapped) : Result flat.mapped.Mapped := ok m

/-- `Mapped::read`: the bytes of the handle's backing. -/
def flat.mapped.Mapped.read (m : flat.mapped.Mapped) : Result (Slice Std.U8) := m.bytes

/-- `mapped::aligned`: the host's answer (the `mappedAligned` site); equal bytes at two addresses can differ in
alignment, and an unaligned image is only refused. -/
axiom flat.mapped.aligned : Slice Std.U8 → Result Bool

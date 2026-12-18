# lean-rt's interface

lean-rt runs Lean's IR on Lean's runtime object model. The object model and calling conventions below are shared by everything that produces or consumes these objects (the interpreter, the meta layer in `leap/src/elab/lean_meta`, and code compiled from the IR); a change to them is agreed by all of them.

## Values and objects

A value is a pointer-sized word: an object pointer, or a scalar `n` boxed as `2n + 1` (`bx`, `unbx`). Objects follow `lean.h`, so the objects of compacted `.olean` and `.ir` images are used in place:

- Header (8 bytes): `rc: i32`, `cs_sz: u16`, `other: u8`, `tag: u8`. A reference count of 0 marks a persistent object (from an image, or a cached constant), which reference counting never touches.
- Constructors (tag ≤ 243): the header, the object fields, then the scalar fields (`usize` ones, then the others by decreasing size, as the IR's `sproj`/`sset` offsets say). The scalar area of a fresh object is zeroed. The size field stores the aligned byte size subject to the cooperative task mark below.
- Arrays (246): size and capacity words, then the elements from byte 24. Scalar arrays (248, `ByteArray`, `FloatArray`): the same, with the element size in `other`.
- Strings (249): byte size including the terminator, capacity, length in characters, then the UTF-8 bytes from byte 32.
- Big numbers (250): those of an image have GMP's layout; those lean-rt allocates are marked by `other = 0xab` and hold a `num_bigint::BigInt`.
- Closures (245): a function, the arity (`u16` at byte 16) and the number of fixed arguments (`u16` at byte 18), then the fixed arguments from byte 24. The function word is an index into the interpreter's function table (`Rt::fns`), not a code pointer.
- Thunks (251), tasks (252), references (253) and promises (244): a value word at byte 8 and a second word at byte 16 (a thunk's closure), except for 16-byte C references with only the value word. A task's value is null until it is resolved; the task manager (`src/tasks`) runs a scheduled task on a fiber of its own, starting from the host's state its creator had when it created it (`Host::task_context`). A promise is the task of its `Option` result, `none` until resolved, and the first resolution wins.
- External objects (254): a kind word at byte 8 and a data word at byte 16, instead of `lean.h`'s class pointer. The host gives each kind its meaning (`Host::ext_tag`, `ext_proj`, `ext_sproj` answer `case`, `proj` and `sproj` on them). The meta layer's kinds: 1 and 2 are the engine's terms and levels (`Expr`, `Level`), whose data indexes the meta layer's cache of the term (store id, constructor, `data`, fields), 10–12 are environment parts only its overrides read, 13 is a parser context's token table, 99 is a handle of a finished declaration; lean-rt's own: 200 is a file handle or child process.

Cells with `other = 0xc7` have a context word at byte 24. For thunks and references its low 63 bits identify the native invocation, with 2⁶³−1 for an escaped cell. For these two kinds the top bit marks sharing by cooperative tasks. A task instead stores its owner shifted left four bits and four flag bits. A promise stores the native context without a sharing mark. Native reference writes compare the full word with the invocation so a marked cell takes the runtime path.

For local constructors, arrays and closures, an odd `cs_sz` marks the children as visited by a cooperative task. Keep every child shared while marked. An in-place edit clears the mark before changing children or shares each new child. On local thunks and references without a context word this bit marks the cell itself as task-shared. Keep it across writes and share the new contents. In both cases the marked size is the aligned byte size minus one modulo 2¹⁶. Read the size by rounding up to even modulo 2¹⁶ and clear the mark before publication to another OS thread. Persistent objects keep their original size encoding.

Reference counting is Lean's: `inc`, `dec` (freeing at 0 and releasing the fields), `is_exclusive` (count 1) for the IR's in-place updates (`reset`/`reuse`), `is_shared` true for persistent objects, `mark_persistent` for values kept for the run.

## Calling conventions

- A function takes its arguments as its IR declaration says: an `@&` (borrowed) object argument is not consumed, the others are. Erased arguments (`◾`) are passed as `box(0)`, and so is the `void` world token.
- Results: an `IO` or `EIO` function (so `MetaM`, `CoreM`, …) returns `EST.Out`: `ok a` (tag 0) or `error e` (tag 1), each with one field. A `BaseIO` function returns its value itself. A pure function returns its value.
- `f._boxed` takes and returns boxed scalars; `f._redArg` is `f` without its erased (and some instance) arguments. A replaced function's `_redArg` variant calls the replacement with the erased arguments put back.
- Single-field structures are their field (`MVarId` is a `Name`, `Tactic.State` is its goal list, `DiscrTree` and `PersistentHashMap` are their roots).
- A primitive or replacement (`Rt::prim`, `Rt::over`) receives the arguments as words and either consumes them as the declaration says (`Own::Decl`) or borrows them all, the interpreter releasing the owned ones after the call (`Own::Borrow`).
- `[init]` and `[builtin_init]` declarations get their values from their initializers, all run at load in stock Lean's order with `IO.initializing` true.
- The host's typed boundary is generated from the declarations (`leap/lean-meta/Views.lean`): views of the Lean types it reads and builds (`views.rs`, from `views.list`), a stub for each Lean function it calls (`calls.rs`, from `calls.list`; `Rt::resolve_calls` checks each stub's signature against the loaded declaration at start), and a signature for each Lean function it replaces (`overrides.rs`, from `overrides.list`; a `prim!` written against one is registered by `Rt::over_sig`, which checks it against the declaration). Signatures pass a borrowed parameter as `Ref` and an owned one as `Obj`, and type an `ST.Ref` parameter by its Lean type.

## Native code

`lean-native` compiles a module's IR to native code ahead of time through LLVM (`leap/lean-native`), and `Rt::load_native` loads a library of it (the meta layer builds and caches the environment's library, `leap/lean-native`). Native code keeps everything above: the object layout, reference counting, the IR's ownership and results, and external objects through the host's `ext_tag`/`ext_proj`/`ext_sproj`. A native function takes a `NativeCtx` and its arguments as words, in LLVM's `tailcc` convention, so that calls in tail position run in constant stack as the interpreter runs them; the interpreter calls it through an adapter taking the arguments as an array (`Entry::Native`). Native code calls other functions through its module's table, which the loader points at the callee's native code or at a stub that calls `Rt::call`, so replacements, primitives, functions without native code and the host's resolution of missing IR behave as from the interpreter. A function gets native code only when it runs from its IR, is not replaced by the host, and has the signature compiled, from a module whose image hash is the one compiled. A trap in native code sets the context's flag, native code returns at once, and the interpreter's entry raises it. Native code runs the common case of `Nat`, fixed-width and `Array` read primitives inline, with the primitive's call as the fallback, and the loader checks that those primitives are the runtime's and borrow their object arguments. Native functions push no interpreter frames: a trap's frames and the sampling profile see their callers.

## Prepared code

`Rt::open_prepared` keeps the interpreter's prepared code (`Prog`: decoded, inlined, flattened) across runs in a directory (the meta layer's cache), one file per module named by the hash of lean-rt's preparation sources and the runtime's registrations, the module and its image. An entry replaces what is particular to the process (function ids by callee names, case tables by operation indices, literal objects by image offsets) and lists the images its code depends on with their hashes; it is used only when they are all loaded with those hashes, and never under `trace`, `rc-check` or the profile. `Rt::save_prepared` writes the entries prepared in the run.

## Checking

Built with the `rc-check` feature, freed objects keep their memory with a poisoned header, and reference counting, field reads, `case` and borrowed arguments check that what they touch is live (a violation raises SIGSEGV, whose handler prints the IR functions running); `LEAN_RT_WATCH=address` prints the history of one object.

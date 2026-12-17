# Info's imported view and the module's overlay

`Info` holds the elaboration data of the environment a declaration sees: instances, reducibility, default instances, coercions, extensionality, congruence, refl and monotone lemmas, unification hints, match patterns, aliases, namespaces, equations and scoped instances. Each is a persistent map, vector or trie that holds two things at once:

- the imported view: the entries of every module the declaration sees, which `Info::module_view` materializes from cached layers (`info::Views`) when a module starts;
- the module's own changes: the instances, attributes and coercions its commands register, and their erasures.

A saved `Info` (an entries journal's base, an environment checkpoint) carries both, so a restore brings back the view it was saved under along with the module's changes. `Info` records which view it materializes (its visible modules' identity), and a restore of a state saved under another view is refused: a restore across modules otherwise puts the earlier module's instances into the later one's view.

## The split

Each field becomes a frozen imported base and a module-local overlay:

- `module_view` sets the base and empties the overlay. A restore never touches the base; it takes back only the overlay, so no restore can bring another view back.
- Registrations and erasures go to the overlay. An erasure of an imported entry is a tombstone in the overlay.
- A read consults both: maps take the overlay's entry or tombstone first; vectors are the base's then the overlay's; the instance trie's candidates are the base's then the overlay's, merged in the priority and insertion order the single trie gives now (Lean's order of instance choices, which the build must match).

## Memory

The same split is the memory architecture's frozen imported base with a per-lane overlay. The zygote materializes the bases; a lane's process today writes into the inherited persistent maps in place (reference counts and copied nodes), and each write copies a page of the zygote's heap. With frozen bases, a lane writes only its overlay. To measure before and after: the lanes' copied zygote pages (`bench/memory-census/cow.py`) and the peak against stock's.

## Work

1. Base and overlay types for the fifteen fields, with their merged reads; `capture_view`/`restore_view` move bases only.
2. Every reader goes through the merged read: synthesis (`meta/synth.rs`), reducibility lookups, coercion and default-instance resolution, and the meta layer's readers of these tables.
3. `Info::restore` takes back the overlay only, and its view check becomes a property of the type.

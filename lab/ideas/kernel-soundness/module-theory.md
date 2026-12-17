# Head renaming in the footprint proof

**Signed by the Astra reviewer and the Fable reviewer.**

The footprint of a trace selects the declaration occurrences to keep. A kept declaration can have a different position in the restricted environment because earlier declarations have been omitted. The proof must show how the same syntax reads in the two environments.

The construction `footprint_structural_restriction` in `layered/Layered/Check/FootprintRestrict.lean` builds the two environments together. It takes a raw trace, a selection `Keep`, a restricted seed and a proof of `PreErasureClosed`. The restricted seed supplies the initial environment and binding table for the selected occurrences, together with the embedding into the full initial environment. For a kept entry it reads the entry in the restricted environment first. It then maps the heads in that reading along the embedding into the full environment. This gives the full entry and preserves the embedding as both environments grow.

## Transporting a reading

Write `r` for a renaming of heads from `E₁` to `E₂`. The lemma `exprDenotes_mapHead` in `layered/Layered/Check/SigsEmbSyntax.lean` uses three hypotheses.

- `EnvMap E₁ E₂ r` says that looking up a renamed head gives the entry obtained by renaming the original entry.
- `MapsToHeadRen K₁ r K₂` says that every rule allowed at a head in the source is allowed at its image.
- `BindingTableMap B₁ B₂ r` preserves the private unit head, successful name and literal-support lookups with their role coordinates, and the decorations of inductive blocks.

Suppose a node denotes a term `t` in the local telescope `Ξ`. In the target the same node denotes `t.mapHead r` in `localTeleMapHead r Ξ`. The node and level arenas, universe parameters and assignment of free variables stay fixed. This is the identity placement case of `exprDenotes_mapHead_placed`, proved by induction on the reading.

The lemmas in `theory/ModuleTheory/HeadTransport.lean` handle the parts of this induction where a reading builds syntax from the environment.

**Constants and recursors.** A name can resolve to a different occurrence in the target. Its coordinate must be the one given by `roleCoordMapHead`, which changes the head and keeps the role. For constructors and recursors, `indBlockDecorMapHead` preserves the constructor permutation and the `onlyProp` flag and renames the source field types. The motive and case binders for primary and auxiliary sorts therefore give the renamed public recursor telescope by `publicRecrTele_mapHead`. Together with `headSpec_term_mapHead` this gives the recursor case of `denoteCoord_mapHead`.

**Projections.** A field type can mention earlier fields. Renaming preserves which variables an expression mentions, so the construction of the ordinary projection motive recurses on the same earlier fields in both environments. The recursive field case uses the renamed base type and the ordinary field result. For the other sorts and cases, renaming takes the private unit type and value to their counterparts in the target. Combining the equations for motives and minor premises gives `canonicalProjTerm_mapHead`.

The projection also needs a typing certificate. Induction on `GenericProjOK` transports the motive typing and the case equation, including the certificates for earlier fields. Since renaming preserves which source fields are mentioned, `telescopeProjOK_mapHead` transports the certificates required by the source telescope. Finally, `localTeleMapHead_toCtx` and `localTeleMapHead_letSubst` let us transport the typing of the projected expression through local let bindings.

## The footprint claim

In the footprint proof, `r` comes from the embedding of the restricted environment into the full one. The two tables satisfy `BindingTableMap` and the target allows every rule. The proof can therefore use the reading of a kept type or body in the restricted environment to obtain its full reading. For a theorem, the trace retains the submitted proof term even when the kernel erases it from `DeclInfo`. This lets the argument cover the proof term itself.

The registered claim `footprint_relative_soundness_and_consistency` in `layered/Layered/Check/FootprintConsistent.lean` takes a model of the restricted seed and `PreModeledOn` for the resulting extension. It builds a model of the restricted environment and derives consistency, exclusion of inhabitants of `False`, semantic validity of closed typings and arithmetic transfer there.

For example, consider a trace containing `good : False → False` proved by the identity function and `bad : False` proved using an axiom that supplies an inhabitant of every type. Keep `False` and `good` and omit `bad` and the axiom. The proof of `good` still maps to its full reading even though the full environment admits a proof of `False`.

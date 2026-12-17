import JS.Types.Safety.Grow

/-!
# The library across steps

The library contracts hold in later worlds, and the library objects are unchanged by typed
steps, so `LibraryOK` survives them.
-/

namespace JS.Types

theorem CallOK.mono {W W' : StoreTy} {f : Value} {F : Ty} (h : CallOK W f F) (hw : W ≼ W') :
    CallOK W' f F := by
  intro tps recv ps rest res σ hF hσ hcl W'' s k thisV args hw' hs hl ht htv ha hav
  exact h tps recv ps rest res σ hF hσ hcl W'' s k thisV args (hw.trans hw') hs hl ht htv ha hav

section keep

variable {W W' : StoreTy} {s s' : State}

/-- An object the store typing does not make storage is unchanged by a step. -/
theorem keep_obj (hp : Preserves W s s') {l : Loc} {o : Obj} (hl : s.obj? l = some o)
    (hs : ∀ d, W.objs l = some d → d.storage = false) : s'.obj? l = some o := by
  rcases hp.objs l o hl with ⟨d, hd, hst⟩ | hl'
  · rw [hs d hd] at hst; cases hst
  · exact hl'

/-- An existing object the store typing does not make storage stays so in a later typing that
types only newer objects anew. -/
theorem keep_storage (hw : W ≼ W') (hnew : ∀ l d, W'.objs l = some d → W.objs l = none → s.objs.size ≤ l)
    {l : Loc} {o : Obj} (hl : s.obj? l = some o) (hs : ∀ d, W.objs l = some d → d.storage = false) :
    ∀ d, W'.objs l = some d → d.storage = false := by
  intro d hd
  cases hw0 : W.objs l with
  | none => exact absurd (obj?_lt hl) (Nat.not_lt.mpr (hnew l d hd hw0))
  | some d₀ =>
    have := hw.1 l d₀ hw0
    rw [hd] at this
    exact Option.some.inj this ▸ hs d₀ hw0

end keep

theorem MethodAtKey.step {W W' : StoreTy} {s s' : State} {proto : Loc} {key : PropertyKey} {b : String}
    (h : MethodAtKey W s proto key b) (hp : Preserves W s s') (hw : W ≼ W')
    (hnew : ∀ l d, W'.objs l = some d → W.objs l = none → s.objs.size ≤ l)
    (hns : ∀ d, W.objs proto = some d → d.storage = false) : MethodAtKey W' s' proto key b := by
  obtain ⟨o, w, e, c, f, fo, ho, hown, hu, hf, hk, hfs⟩ := h
  exact ⟨o, w, e, c, f, fo, keep_obj hp ho hns, hown, hu, keep_obj hp hf hfs, hk, keep_storage hw hnew hf hfs⟩

theorem RealmOK.step {W W' : StoreTy} {s s' : State} {env : EnvLoc} {sm : Summary}
    {inits : List String} (h : RealmOK W s) (hst : Step W s W' s' env sm inits) :
    RealmOK W' s' := by
  obtain ⟨hgt, hgs, hgb, hobj, harrp, hstrp, hstorage, hprotos, hres,
    hvalues, hnext, haip, hip, hsvalues, hsnext, hsip, hctor, hnat, hsym, herr⟩ := h
  have hp := hst.preserves
  have hi := hp.intrinsics
  have hg := hp.globalEnv
  have unchanged : ∀ l ∈ libraryObjects s, ∀ o, s.obj? l = some o → s'.obj? l = some o :=
    fun l hl o ho => keep_obj hp ho (hstorage l hl)
  have hlib : libraryObjects s' = libraryObjects s := by simp [libraryObjects, hi]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun n hn => ?_⟩
  · rw [hg]; exact (hst.ext.2 _ _ hgt).1
  · rw [hg, (hst.ext.2 _ _ hgt).2]; exact hgs
  · intro x vt hx
    obtain ⟨b, hb, hv⟩ := hgb x vt hx
    obtain ⟨b', hb', _, hv'⟩ := hp.binding hb
    rw [hg]
    exact ⟨b', hb', hv' hv⟩
  · obtain ⟨o, ho, hp', hn⟩ := hobj
    exact ⟨o, by rw [hi]; exact unchanged _ (by simp [libraryObjects]) o ho, hp', hn⟩
  · obtain ⟨o, ho, hp', hn⟩ := harrp
    exact ⟨o, by rw [hi]; exact unchanged _ (by simp [libraryObjects]) o ho, by rw [hi]; exact hp', hn⟩
  · obtain ⟨o, ho, hp', hn⟩ := hstrp
    exact ⟨o, by rw [hi]; exact unchanged _ (by simp [libraryObjects]) o ho, by rw [hi]; exact hp', hn⟩
  · intro l hl d hd
    rw [hlib] at hl
    cases hw : W.objs l with
    | none =>
      obtain ⟨hge, _⟩ := hst.newObjs l d hd hw
      exfalso
      simp only [libraryObjects, List.mem_cons, List.not_mem_nil, or_false] at hl
      obtain ⟨o, ho, _⟩ := hobj
      obtain ⟨oa, hoa, _⟩ := harrp
      obtain ⟨os, hos, _⟩ := hstrp
      obtain ⟨oi, hoi, _⟩ := haip
      obtain ⟨oj, hoj, _⟩ := hip
      obtain ⟨osi, hosi, _⟩ := hsip
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (obj?_lt ho) (Nat.not_lt.mpr hge)
      · exact absurd (obj?_lt hoa) (Nat.not_lt.mpr hge)
      · exact absurd (obj?_lt hos) (Nat.not_lt.mpr hge)
      · exact absurd (obj?_lt hoi) (Nat.not_lt.mpr hge)
      · exact absurd (obj?_lt hoj) (Nat.not_lt.mpr hge)
      · exact absurd (obj?_lt hosi) (Nat.not_lt.mpr hge)
    | some d₀ =>
      have hd' := hst.ext.1 l d₀ hw
      rw [hd] at hd'
      exact Option.some.inj hd' ▸ hstorage l hl d₀ hw
  · intro l hl
    rw [hi] at hl
    exact Nat.lt_of_lt_of_le (hprotos l hl) hp.objs_size
  · obtain ⟨o, ho, hn⟩ := hres
    exact ⟨o, by rw [hi]; exact unchanged _ (by simp [libraryObjects]) o ho, hn⟩
  · rw [hi]
    exact MethodAtKey.step hvalues hp hst.ext (fun l d h h' => (hst.newObjs l d h h').1)
      (hstorage _ (by simp [libraryObjects]))
  · rw [hi]
    exact MethodAtKey.step hnext hp hst.ext (fun l d h h' => (hst.newObjs l d h h').1)
      (hstorage _ (by simp [libraryObjects]))
  · obtain ⟨o, ho, hp', hn⟩ := haip
    exact ⟨o, by rw [hi]; exact unchanged _ (by simp [libraryObjects]) o ho, by rw [hi]; exact hp', hn⟩
  · obtain ⟨o, ho, hp', hn⟩ := hip
    exact ⟨o, by rw [hi]; exact unchanged _ (by simp [libraryObjects]) o ho, by rw [hi]; exact hp', hn⟩
  · rw [hi]
    exact MethodAtKey.step hsvalues hp hst.ext (fun l d h h' => (hst.newObjs l d h h').1)
      (hstorage _ (by simp [libraryObjects]))
  · rw [hi]
    exact MethodAtKey.step hsnext hp hst.ext (fun l d h h' => (hst.newObjs l d h h').1)
      (hstorage _ (by simp [libraryObjects]))
  · obtain ⟨o, ho, hp', hn⟩ := hsip
    exact ⟨o, by rw [hi]; exact unchanged _ (by simp [libraryObjects]) o ho, by rw [hi]; exact hp', hn⟩
  · obtain ⟨ao, f, w, e, c, fo, g, ge, gc, go, hao, hc, hf, hfk, hfs, hsp, hg', hgk, hgs⟩ := hctor
    exact ⟨ao, f, w, e, c, fo, g, ge, gc, go, by rw [hi]; exact unchanged _ (by simp [libraryObjects]) ao hao, hc,
      keep_obj hp hf hfs, hfk, keep_storage hst.ext (fun l d h h' => (hst.newObjs l d h h').1) hf hfs, hsp,
      keep_obj hp hg' hgs, hgk, keep_storage hst.ext (fun l d h h' => (hst.newObjs l d h h').1) hg' hgs⟩
  · intro l hl o' ho'
    rw [hi] at hl
    obtain ⟨o, ho, _⟩ : ∃ o, s.obj? l = some o ∧ True := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · obtain ⟨o, ho, _⟩ := hobj; exact ⟨o, ho, trivial⟩
      · obtain ⟨o, ho, _⟩ := harrp; exact ⟨o, ho, trivial⟩
    have hlib : l ∈ libraryObjects s := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [libraryObjects]
    rw [unchanged l hlib o ho] at ho'
    exact Option.some.inj ho' ▸ hnat l hl o ho
  · intro l hl o' ho'
    rw [hi] at hl
    obtain ⟨o, ho, _⟩ : ∃ o, s.obj? l = some o ∧ True := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · obtain ⟨o, ho, _⟩ := hobj; exact ⟨o, ho, trivial⟩
      · obtain ⟨o, ho, _⟩ := hstrp; exact ⟨o, ho, trivial⟩
    have hlib : l ∈ libraryObjects s := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [libraryObjects]
    rw [unchanged l hlib o ho] at ho'
    exact Option.some.inj ho' ▸ hsym l hl o ho
  · obtain ⟨o, ho, hk, hns⟩ := herr n hn
    rw [hi]
    exact ⟨o, keep_obj hp ho hns, hk, keep_storage hst.ext (fun l d h h' => (hst.newObjs l d h h').1) ho hns⟩

theorem LibraryOK.step {W W' : StoreTy} {s s' : State} {env : EnvLoc} {sm : Summary}
    {inits : List String} (h : LibraryOK W s) (hst : Step W s W' s' env sm inits) :
    LibraryOK W' s' := by
  have hp := hst.preserves
  have hi := hp.intrinsics
  have hstorage := h.storage
  refine ⟨h.toRealmOK.step hst, ?_, ?_, ?_, h.intrinsicCalls, fun m hm => ?_⟩
  · intro l name F hl
    cases hw : W.objs l with
    | none => exact absurd rfl ((hst.newObjs l _ hl hw).2 name F)
    | some d =>
      have hd := hst.ext.1 l d hw
      rw [hl] at hd
      cases hd
      exact h.builtins l name F hw
  · intro t ro m F hm
    obtain ⟨b, hf, hc⟩ := h.arrayMethods t ro m F hm
    refine ⟨b, ?_, hc⟩
    rw [hi]
    exact MethodAtKey.step hf hp hst.ext (fun l d h h' => (hst.newObjs l d h h').1)
      (hstorage _ (by simp [libraryObjects]))
  · intro m F hm
    obtain ⟨b, hf, hc⟩ := h.stringMethods m F hm
    refine ⟨b, ?_, hc⟩
    rw [hi]
    exact MethodAtKey.step hf hp hst.ext (fun l d h h' => (hst.newObjs l d h h').1)
      (hstorage _ (by simp [libraryObjects]))
  · rw [hi]
    exact MethodAtKey.step (h.callbackMethods m hm) hp hst.ext (fun l d h h' => (hst.newObjs l d h h').1)
      (hstorage _ (by simp [libraryObjects]))

/-! ## New objects -/

theorem MethodAtKey.grows {W : StoreTy} {s s' : State} {proto : Loc} {key : PropertyKey} {b : String}
    (h : MethodAtKey W s proto key b) (hg : Grows s s') : MethodAtKey W s' proto key b := by
  obtain ⟨o, w, e, c, f, fo, ho, hown, hu, hf, hk, hfs⟩ := h
  exact ⟨o, w, e, c, f, fo, hg.objs _ _ ho, hown, hu, hg.objs _ _ hf, hk, hfs⟩

/-- New objects keep the realm typed. -/
theorem RealmOK.grows {W : StoreTy} {s s' : State} (h : RealmOK W s) (hg : Grows s s') : RealmOK W s' := by
  obtain ⟨hgt, hgs, hgb, hobj, harrp, hstrp, hstorage, hprotos, hres,
    hvalues, hnext, haip, hip, hsvalues, hsnext, hsip, hctor, hnat, hsym, herr⟩ := h
  have hi := hg.intrinsics
  have hge := hg.globalEnv
  have hlib : libraryObjects s' = libraryObjects s := by simp [libraryObjects, hi]
  refine ⟨by rw [hge]; exact hgt, by rw [hge]; exact hgs, fun x vt hx => ?_, ?_, ?_, ?_,
    by rw [hlib]; exact hstorage, fun l hl => ?_, ?_, by rw [hi]; exact hvalues.grows hg,
    by rw [hi]; exact hnext.grows hg, ?_, ?_, by rw [hi]; exact hsvalues.grows hg,
    by rw [hi]; exact hsnext.grows hg, ?_, ?_, fun l hl o ho => ?_, fun l hl o ho => ?_, fun n hn => ?_⟩
  · obtain ⟨b, hb, hv⟩ := hgb x vt hx
    rw [hge]
    exact ⟨b, hg.binding hb, hv⟩
  · obtain ⟨o, ho, hp, hn⟩ := hobj
    exact ⟨o, by rw [hi]; exact hg.objs _ _ ho, hp, hn⟩
  · obtain ⟨o, ho, hp, hn⟩ := harrp
    exact ⟨o, by rw [hi]; exact hg.objs _ _ ho, by rw [hi]; exact hp, hn⟩
  · obtain ⟨o, ho, hp, hn⟩ := hstrp
    exact ⟨o, by rw [hi]; exact hg.objs _ _ ho, by rw [hi]; exact hp, hn⟩
  · rw [hi] at hl
    exact Nat.lt_of_lt_of_le (hprotos l hl) hg.objs_size
  · obtain ⟨o, ho, hn⟩ := hres
    exact ⟨o, by rw [hi]; exact hg.objs _ _ ho, hn⟩
  · obtain ⟨o, ho, hp, hl⟩ := haip
    exact ⟨o, by rw [hi]; exact hg.objs _ _ ho, by rw [hi]; exact hp, hl⟩
  · obtain ⟨o, ho, hp, hl⟩ := hip
    exact ⟨o, by rw [hi]; exact hg.objs _ _ ho, by rw [hi]; exact hp, hl⟩
  · obtain ⟨o, ho, hp, hl⟩ := hsip
    exact ⟨o, by rw [hi]; exact hg.objs _ _ ho, by rw [hi]; exact hp, hl⟩
  · obtain ⟨ao, f, w, e, c, fo, g, ge, gc, go, hao, hf, hfo, hfk, hfs, hsp, hgo, hgk, hgs'⟩ := hctor
    exact ⟨ao, f, w, e, c, fo, g, ge, gc, go, by rw [hi]; exact hg.objs _ _ hao, hf, hg.objs _ _ hfo, hfk, hfs,
      hsp, hg.objs _ _ hgo, hgk, hgs'⟩
  · rw [hi] at hl
    cases hs : s.obj? l with
    | none =>
      exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · obtain ⟨o', ho', _⟩ := hobj; rw [hs] at ho'; cases ho'
      · obtain ⟨o', ho', _⟩ := harrp; rw [hs] at ho'; cases ho'
    | some o' =>
      rw [hg.objs _ _ hs] at ho
      obtain rfl := Option.some.inj ho
      exact hnat l hl o' hs
  · rw [hi] at hl
    cases hs : s.obj? l with
    | none =>
      exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · obtain ⟨o', ho', _⟩ := hobj; rw [hs] at ho'; cases ho'
      · obtain ⟨o', ho', _⟩ := hstrp; rw [hs] at ho'; cases ho'
    | some o' =>
      rw [hg.objs _ _ hs] at ho
      obtain rfl := Option.some.inj ho
      exact hsym l hl o' hs
  · obtain ⟨o, ho, hk, hns⟩ := herr n hn
    exact ⟨o, by rw [hi]; exact hg.objs _ _ ho, hk, by rw [hi]; exact hns⟩

/-- New objects keep the library typed. -/
theorem LibraryOK.grows {W : StoreTy} {s s' : State} (h : LibraryOK W s) (hg : Grows s s') : LibraryOK W s' :=
  ⟨h.toRealmOK.grows hg, h.builtins,
    fun t ro m F hm => (h.arrayMethods t ro m F hm).imp fun _ ⟨hf, hc⟩ => ⟨by rw [hg.intrinsics]; exact hf.grows hg, hc⟩,
    fun m F hm => (h.stringMethods m F hm).imp fun _ ⟨hf, hc⟩ => ⟨by rw [hg.intrinsics]; exact hf.grows hg, hc⟩,
    h.intrinsicCalls,
    fun m hm => by rw [hg.intrinsics]; exact (h.callbackMethods m hm).grows hg⟩


end JS.Types

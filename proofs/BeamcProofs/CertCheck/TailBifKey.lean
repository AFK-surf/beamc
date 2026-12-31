import BeamcProofs.SsaSym.SrcWalk

/-!
# No tail `erlang:apply` is accepted (TAIL-BIF-RAISE)

The source unwraps `erlang:apply/2,3` (`invokeExport`), so `tail_bif_exec` asks that the called name is
not one (`notApply`). The checker gives it: `src_term` accepts a `TailCallBif` only when its name is a
key of `P.bifs` (`src_term_bif`), the keys are `bif_keys`' (`check_mach_listed`), and `bif_keys` lists
only names `bif_first` accepts, which refuses `erlang:apply/2,3`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.TailBifKey

open BeamcCore.CertCheck
open BeamcProofs.Spec

abbrev Key := Std.U32 × Std.U32 × Std.Usize

/-- `erlang:apply/2,3` by the atom table `names`. -/
def IsApplyKey (names : List String) (k : Key) : Prop :=
  names[k.1.val]? = some "erlang" ∧ names[k.2.1.val]? = some "apply" ∧ (k.2.2.val = 2 ∨ k.2.2.val = 3)

private theorem str_eq_lit {s : String} {t : Str} {b : Bool} (e : beamc_core.utf8Bytes s = t.val)
    (h : alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq s t = ok b) : b = true := by
  have h' : _root_.alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq s t = ok b := h
  unfold _root_.alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq at h'
  rw [← Result.ok_injective h', e]
  simp

private theorem cast_u32 {u : Std.U32} {i : Std.Usize} (h : lift (UScalar.cast .Usize u) = ok i) :
    i.val = u.val := BeamcProofs.SsaSym.Ext.cast_usize_val h

/-- **`bif_first` refuses `erlang:apply/2,3`.** -/
theorem bif_first_not_apply {names : Slice String} {k : Key}
    (h : certcheck_mach.path_check.bif_first names k.1 k.2.1 k.2.2 = ok true) :
    ¬ IsApplyKey names.val k := by
  rintro ⟨hm, hf, ha⟩
  obtain ⟨m, f, a⟩ := k
  dsimp only at h hm hf ha
  unfold certcheck_mach.path_check.bif_first at h
  obtain ⟨mi, hmi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨fi, hfi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have emi := cast_u32 hmi
  have efi := cast_u32 hfi
  dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · simp at h
  obtain ⟨s, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hs
  have es : names.val[mi.val] = "erlang" := by
    have e : names.val[mi.val]? = some "erlang" := by rw [emi]; exact hm
    obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp e
    exact e
  obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have b1 := str_eq_lit (by rw [es]; first | rfl | decide +kernel) hb
  subst b1
  simp only [↓reduceIte] at h
  obtain ⟨s1, hs1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨lt1, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hs1
  have es1 : names.val[fi.val] = "apply" := by
    have e : names.val[fi.val]? = some "apply" := by rw [efi]; exact hf
    obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp e
    exact e
  obtain ⟨b', hb', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have b2 := str_eq_lit (by rw [es1]; first | rfl | decide +kernel) hb'
  subst b2
  simp only [↓reduceIte] at h
  rcases ha with ha | ha
  · rw [if_pos (by scalar_tac)] at h
    simp at h
  · rw [if_neg (by scalar_tac), if_pos (by scalar_tac)] at h
    simp at h

private theorem key_eq_true {x y : Key}
    (h : TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq core.cmp.PartialEqU32 core.cmp.PartialEqU32
      core.cmp.PartialEqUsize x y = ok true) : x = y := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := y
  simp only [TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq, liftFun2, core.cmp.impls.PartialEqU32.eq,
    core.cmp.impls.PartialEqUsize.eq, bind_ok] at h
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : c = c' <;> simp_all

/-- A key `has_key` finds is one of the keys. -/
theorem has_key_mem {keys : Slice Key} {x : Key}
    (h : certcheck_mach.path_check.has_key keys x = ok true) : x ∈ keys.val := by
  unfold certcheck_mach.path_check.has_key certcheck_mach.path_check.has_key_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun st : Std.Usize × Bool => st.2 = true → x ∈ keys.val) (fun r => r = true → x ∈ keys.val)
    ?_ ?_ (0#usize, false) true (by simp) h rfl
  · rintro ⟨i, found⟩ st' hI hs
    dsimp only at hs hI
    unfold certcheck_mach.path_check.has_key_loop.body at hs
    dsimp only at hs
    split at hs
    · split at hs
      · simp at hs
      · obtain ⟨t, ht, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨f1, hf1, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨i2, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hs
        subst hs
        intro e
        dsimp only at e
        subst e
        obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ ht
        rw [← key_eq_true hf1]
        exact List.getElem_mem lt
    · simp at hs
  · rintro ⟨i, found⟩ r hI hs
    dsimp only at hs hI
    unfold certcheck_mach.path_check.has_key_loop.body at hs
    dsimp only at hs
    split at hs
    · split at hs
      · simp only [Result.ok.injEq, ControlFlow.done.injEq] at hs
        subst hs
        exact hI
      · obtain ⟨t, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨f1, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨i2, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        simp at hs
    · simp only [Result.ok.injEq, ControlFlow.done.injEq] at hs
      subst hs
      exact hI

/-- No key of `ks` is `erlang:apply/2,3`. -/
def NoApply (abi : certcheck_mach.path_check.Abi) (ks : List Key) : Prop :=
  ∀ k ∈ ks, ¬ IsApplyKey abi.names.val k

theorem new_bif_key_true {abi : certcheck_mach.path_check.Abi} {out : Slice Key} {key : Option Key}
    (h : certcheck_mach.path_check.new_bif_key abi out key = ok true) :
    ∃ k, key = some k ∧ ¬ IsApplyKey abi.names.val k := by
  unfold certcheck_mach.path_check.new_bif_key at h
  cases key with
  | none => simp at h
  | some k =>
    obtain ⟨m, n, a⟩ := k
    dsimp only at h
    obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases b with
    | false => simp at h
    | true =>
      have na := bif_first_not_apply (k := (m, n, a)) hb
      rw [BeamcProofs.Ssa.deref_val] at na
      exact ⟨_, rfl, na⟩

theorem block_bif_keys_noApply {blk : BeamcCore.Opt.ssa.SsaBlock} {abi : certcheck_mach.path_check.Abi}
    {out r : alloc.vec.Vec Key} (hI0 : NoApply abi out.val)
    (h : certcheck_mach.path_check.block_bif_keys blk abi out = ok r) : NoApply abi r.val := by
  unfold certcheck_mach.path_check.block_bif_keys certcheck_mach.path_check.block_bif_keys_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun st : alloc.vec.Vec Key × Std.Usize => NoApply abi st.1.val) (fun r => NoApply abi r.val)
    ?_ ?_ (out, 0#usize) r hI0 h
  · rintro ⟨o, k⟩ st' hI hs
    dsimp only at hs hI
    unfold certcheck_mach.path_check.block_bif_keys_loop.body at hs
    dsimp only at hs
    split at hs
    · obtain ⟨key, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨b, hb, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨o1, ho1, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨k1, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hs
      subst hs
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at ho1
        subst ho1
        exact hI
      | true =>
        obtain ⟨x, rfl, hx⟩ := new_bif_key_true hb
        simp only [↓reduceIte] at ho1
        obtain ⟨t, ht, ho2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ho1
        have et : t = x := (Result.ok_injective ht).symm
        subst et
        have ev := BeamcProofs.Ssa.push_ok _ _ _ ho2
        intro y hy
        dsimp only at hy
        rw [ev, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hI y hy
        · exact hx
    · simp at hs
  · rintro ⟨o, k⟩ y hI hs
    dsimp only at hs hI
    unfold certcheck_mach.path_check.block_bif_keys_loop.body at hs
    dsimp only at hs
    split at hs
    · obtain ⟨key, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨b, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨o1, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨k1, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      simp at hs
    · simp only [Result.ok.injEq, ControlFlow.done.injEq] at hs
      subst hs
      exact hI

/-- **`bif_keys` lists no `erlang:apply/2,3`.** -/
theorem bif_keys_noApply {f : BeamcCore.Opt.ssa.SsaFunction} {abi : certcheck_mach.path_check.Abi}
    {r : alloc.vec.Vec Key} (h : certcheck_mach.path_check.bif_keys f abi = ok r) :
    NoApply abi r.val := by
  unfold certcheck_mach.path_check.bif_keys certcheck_mach.path_check.bif_keys_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun st : alloc.vec.Vec Key × Std.Usize => NoApply abi st.1.val) (fun r => NoApply abi r.val)
    ?_ ?_ (alloc.vec.Vec.new _, 0#usize) r (by intro k hk; simp [alloc.vec.Vec.new] at hk) h
  · rintro ⟨o, k⟩ st' hI hs
    dsimp only at hs hI
    unfold certcheck_mach.path_check.bif_keys_loop.body at hs
    dsimp only at hs
    split at hs
    · obtain ⟨sb, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨o1, ho1, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨k1, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hs
      subst hs
      exact block_bif_keys_noApply hI ho1
    · simp at hs
  · rintro ⟨o, k⟩ y hI hs
    dsimp only at hs hI
    unfold certcheck_mach.path_check.bif_keys_loop.body at hs
    dsimp only at hs
    split at hs
    · obtain ⟨sb, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨o1, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨k1, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      simp at hs
    · simp only [Result.ok.injEq, ControlFlow.done.injEq] at hs
      subst hs
      exact hI

/-- **`tail_bif_exec`'s `notApply`, from the checker**: a `TailCallBif` whose exit `src_term` accepts is
not `erlang:apply/2,3`. `keys`: the walk's BIF keys are `bif_keys`' (`check_mach_listed` computes
them); `agree`: the runtime's atom names are the checker's table. -/
theorem tail_bif_notApply {World : Type} {runtime : Runtime World} {abi : certcheck_mach.path_check.Abi}
    (agree : runtime.atomNames = abi.names.val)
    {f : BeamcCore.Opt.ssa.SsaFunction} {bv : alloc.vec.Vec Key}
    (hbk : certcheck_mach.path_check.bif_keys f abi = ok bv)
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : certcheck_mach.path_check.P} (keys : ps.bifs.val = bv.val)
    {b : Std.Usize} {arm : Std.U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {w w' : Std.U64}
    {ts : ssa_sym.ssa.TermSym} {blk : BeamcCore.Opt.ssa.SsaBlock} {ma fa : Std.U32}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (term : certcheck_mach.path_check.src_term ar f px ps b arm w = ok (.Exit ts, ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk) (hbif : blk.term = .TailCallBif ma fa args)
    (hkey : certcheck_mach.path_check.has_key (alloc.vec.Vec.deref ps.bifs)
      (ma, fa, alloc.vec.Vec.len args) = ok true) :
    runtime.isApply ma.val fa.val (alloc.vec.Vec.len args).val = false := by
  have mem := has_key_mem hkey
  rw [BeamcProofs.Ssa.deref_val, keys] at mem
  exact BeamcProofs.Spec.Runtime.isApply_false_of_names agree (bif_keys_noApply hbk _ mem)

end BeamcProofs.CertCheck.TailBifKey

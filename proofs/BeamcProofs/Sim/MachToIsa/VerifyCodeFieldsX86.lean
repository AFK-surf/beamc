/-
Workflow E, clause 5 for the resolved fields (x86-64): `field_sym` (a resolved `rip`
displacement) and `field_prim` (a primitive ID) mark their four bytes code once they accept them,
since no relocation patches either. `check_bytes` therefore leaves code every byte of such a field,
like the bytes outside the field windows (`check_bytes_marks`).
-/
import BeamcProofs.Sim.MachToIsa.VerifyCodeKeep
import BeamcProofs.Sim.MachToIsa.VerifyBranchLayoutX86
import BeamcProofs.Sim.MachToIsa.VerifySiteFuncX86

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyCodeKeep

open beamc_core BeamcProofs
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyBranchKeep

open Classical in
/-- The fields whose four bytes the validator resolves itself and marks code: a `rip`
displacement (`Sym`), a primitive ID (`Prim`) and a direct call's `rel32` to a function, not to a
native thunk (`Func`). -/
noncomputable def codeFieldPos : encode.verify.Field → Option Std.U32
  | .Sym p _ => some p
  | .Prim p _ => some p
  | .Func p g => if abi_names.native_thunk.thunk_symbol g = ok none then some p else none
  | _ => none

theorem codeFieldPos_pos {f : encode.verify.Field} {p : Std.U32} (h : codeFieldPos f = some p) :
    VerifyEnvField.fieldPos f = p := by
  cases f with
  | Sym p0 s => simp [codeFieldPos] at h; simp [VerifyEnvField.fieldPos, h]
  | Prim p0 l => simp [codeFieldPos] at h; simp [VerifyEnvField.fieldPos, h]
  | Func p0 g =>
    by_cases hth : abi_names.native_thunk.thunk_symbol g = ok none
    · simp [codeFieldPos, hth] at h
      subst h; rfl
    · simp [codeFieldPos, hth] at h
  | _ => simp [codeFieldPos] at h

/-- An accepted `x86_target` read four bytes at `pos`. -/
theorem x86_target_bound {text : Slice Std.U8} {pos t : Std.U32}
    (h : encode.verify.x86_target text pos = ok (some t)) : pos.val + 4 ≤ text.val.length := by
  unfold encode.verify.x86_target at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv := VerifyBranchX86.lift_u32_usize hi
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => simp at h
  | some d =>
    obtain ⟨hle, -⟩ := BeamcProofs.Sim.VerifyEnvPrim.rd32_spec ho
    omega

set_option maxHeartbeats 800000 in
/-- **An accepted `Prim` field** marks its four bytes code. -/
theorem check_field_prim_marks {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc p l : Std.U32} (hl : w.cov.val.length = out.text.val.length)
    (h : encode.verify.check_field prog out prims w fi pc (.Prim p l) = ok (.Ok (), w')) :
    ∀ k < 4, Code w'.cov (pc.val + p.val + k) := by
  unfold encode.verify.check_field encode.verify.field_prim at h
  simp only [bind_ok, lift] at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi := BeamcProofs.Sim.VerifyX86.uadd_val hi
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  | some v =>
    have hci : (UScalar.cast .Usize i).val = pc.val + p.val := by
      have := usize_max_ge; rw [← vi]; simp <;> scalar_tac
    obtain ⟨hle, -⟩ := BeamcProofs.Sim.VerifyEnvPrim.rd32_spec ho
    rw [hci] at hle
    obtain ⟨⟨r, w1⟩, hcp, h⟩ := (bind_eq_ok _ _ _).mp h
    have hk1 := kc_check_prim hcp
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
      obtain ⟨⟨u2, w2⟩, hcv, h⟩ := (bind_eq_ok _ _ _).mp h
      all_goals try (simp at hcv; done)
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      try (obtain ⟨⟨u3, w3⟩, hcv, h⟩ := (bind_eq_ok _ _ _).mp h)
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hfin := Result.ok_injective h
      simp only [Prod.mk.injEq] at hfin
      obtain ⟨-, rfl⟩ := hfin
      intro k hk
      have hm := cover_marks (by rw [cov_two]) (by
          rw [hk1.1, hl, vi]; first | omega | (simp [alloc.vec.Vec.deref] at hle ⊢ <;> omega)) hcv
          (pc.val + p.val + k) (by rw [vi]; omega) (by rw [vi]; first | omega | (simp <;> omega))
      exact hm

set_option maxHeartbeats 800000 in
/-- **An accepted `Sym` field** marks its four bytes code. -/
theorem check_field_sym_marks {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc p : Std.U32} {sym : mach.SymRef} (hl : w.cov.val.length = out.text.val.length)
    (h : encode.verify.check_field prog out prims w fi pc (.Sym p sym) = ok (.Ok (), w')) :
    ∀ k < 4, Code w'.cov (pc.val + p.val + k) := by
  unfold encode.verify.check_field encode.verify.field_sym at h
  simp only [bind_ok] at h
  obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
  have vq := BeamcProofs.Sim.VerifyX86.uadd_val hq
  cases sym with
  | Literal n =>
    simp only [bind_ok] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  | XRet =>
    simp only [bind_ok] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  | XEntry g =>
    simp only [bind_ok, lift] at h
    obtain ⟨⟨out1, t⟩, ht, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i1, hi1, ht⟩ := (bind_eq_ok _ _ _).mp ht
    cases Result.ok_injective ht
    try dsimp only at h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
    obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b
    · have ho' := VerifyLocalX86.opt_u32_ne_false hb
      subst ho'
      have hle := x86_target_bound ho
      first
        | rw [if_neg (by simp)] at h
        | (rw [hb, bind_ok, if_neg (by simp)] at h)
        | (obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
           cases b2
           · rw [if_neg (by simp)] at h
           · rw [if_pos rfl] at h; obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h)
      obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
      by_cases hs : core.option.Option.is_some o1 = true
      · rw [if_pos hs] at h; obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
      rw [if_neg hs] at h
      obtain ⟨⟨u2, w2⟩, hcv, h⟩ := (bind_eq_ok _ _ _).mp h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hfin := Result.ok_injective h
      simp only [Prod.mk.injEq] at hfin
      obtain ⟨-, rfl⟩ := hfin
      intro k hk
      exact cover_marks (by rw [cov_two]) (by
          rw [hl]; first | omega | (simp [alloc.vec.Vec.deref] at hle ⊢ <;> omega)) hcv
          (pc.val + p.val + k) (by rw [vq]; omega) (by rw [vq]; first | omega | (simp <;> omega))
    · simp only [↓reduceIte] at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h

set_option maxHeartbeats 800000 in
/-- **An accepted `Func` field to a function** (not a native thunk) marks its `rel32` code. -/
theorem check_field_func_marks {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc p g : Std.U32} (hl : w.cov.val.length = out.text.val.length)
    (hN : abi_names.native_thunk.thunk_symbol g = ok none)
    (h : encode.verify.check_field prog out prims w fi pc (.Func p g) = ok (.Ok (), w')) :
    ∀ k < 4, Code w'.cov (pc.val + p.val + k) := by
  unfold encode.verify.check_field encode.verify.field_func at h
  simp only [bind_ok] at h
  obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
  have vq := BeamcProofs.Sim.VerifyX86.uadd_val hq
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hN] at ho
  cases Result.ok_injective ho
  obtain ⟨⟨th, nm⟩, hth, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨s0, -, hth⟩ := (bind_eq_ok _ _ _).mp hth
  have e := Result.ok_injective hth
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | true => simp only [ite_true] at h; obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  | false =>
    have ho1' := VerifyLocalX86.opt_u32_ne_false hb
    subst ho1'
    have hle := x86_target_bound ho1
    first
      | rw [if_neg (by simp)] at h
      | (rw [hb, bind_ok, if_neg (by simp)] at h)
      | (obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
         cases b2
         · rw [if_neg (by simp)] at h
         · rw [if_pos rfl] at h; obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h)
    obtain ⟨o2, ho2, h⟩ := (bind_eq_ok _ _ _).mp h
    by_cases hs : core.option.Option.is_some o2 = true
    · rw [if_pos hs] at h; obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
    rw [if_neg hs] at h
    obtain ⟨⟨u2, w2⟩, hcv, h⟩ := (bind_eq_ok _ _ _).mp h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hfin := Result.ok_injective h
    simp only [Prod.mk.injEq] at hfin
    obtain ⟨-, rfl⟩ := hfin
    intro k hk
    exact cover_marks (by rw [cov_two]) (by
        rw [hl]; first | omega | (simp [alloc.vec.Vec.deref] at hle ⊢ <;> omega)) hcv
        (pc.val + p.val + k) (by rw [vq]; omega) (by rw [vq]; first | omega | (simp <;> omega))

/-- **An accepted field the validator resolves** (`Sym`, `Prim`, `Func` to a function) marks its
four bytes code. -/
theorem check_field_code_marks {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc p : Std.U32} {f : encode.verify.Field} (hl : w.cov.val.length = out.text.val.length)
    (hp : codeFieldPos f = some p)
    (h : encode.verify.check_field prog out prims w fi pc f = ok (.Ok (), w')) :
    ∀ k < 4, Code w'.cov (pc.val + p.val + k) := by
  cases f with
  | Sym p0 s => cases hp; exact check_field_sym_marks hl h
  | Prim p0 l => cases hp; exact check_field_prim_marks hl h
  | Func p0 g =>
    by_cases hth : abi_names.native_thunk.thunk_symbol g = ok none
    · simp [codeFieldPos, hth] at hp
      subst hp; exact check_field_func_marks hl hth h
    · simp [codeFieldPos, hth] at hp
  | _ => simp [codeFieldPos] at hp

set_option maxHeartbeats 800000 in
/-- `check_bytes`' field loop: accepting, it leaves code the bytes of every resolved field from
`k` on. -/
theorem cb_fields_loop3 {prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 prims w fi pc
    v14 run_ok s s1 k res}
    (hl : w.cov.val.length = v1.val.length)
    (h : encode.verify.check_bytes_loop3 prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 prims
      w fi pc v14 run_ok s s1 k = ok res) :
    res.2.1 = true → ∀ j (hj : j < v14.val.length), k.val ≤ j → ∀ p,
      codeFieldPos v14.val[j] = some p → ∀ m < 4, Code res.1.cov (pc.val + p.val + m) := by
  unfold encode.verify.check_bytes_loop3 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x => x.1.cov.val.length = v1.val.length ∧ k.val ≤ x.2.2.2.2.val ∧
      (x.2.1 = true → ∀ j (hj : j < v14.val.length), k.val ≤ j → j < x.2.2.2.2.val → ∀ p,
        codeFieldPos v14.val[j] = some p → ∀ m < 4, Code x.1.cov (pc.val + p.val + m)))
    (fun r => r.2.1 = true → ∀ j (hj : j < v14.val.length), k.val ≤ j → ∀ p,
      codeFieldPos v14.val[j] = some p → ∀ m < 4, Code r.1.cov (pc.val + p.val + m))
    ?_ ?_ _ _ ⟨hl, le_rfl, fun _ j _ h1 h2 => absurd h2 (by dsimp only; omega)⟩ h
  · rintro ⟨x, a, s0, s0', kk⟩ ⟨x', a', s2, s2', kk'⟩ ⟨hlx, hkk, hI⟩ hb
    try dsimp only at *
    change encode.verify.check_bytes_loop3.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at hb
    unfold encode.verify.check_bytes_loop3.body at hb
    dsimp (config := { zeta := true }) only at hb
    by_cases hk : kk < alloc.vec.Vec.len v14
    swap
    · simp only [hk, ↓reduceIte] at hb; simp at hb
    simp only [hk, ↓reduceIte] at hb
    by_cases ha : a = true
    · subst ha
      try simp only [↓reduceIte] at hb
      obtain ⟨f, hf, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨hkl, rfl⟩ := vidx_ok _ _ _ hf
      obtain ⟨⟨r, w1⟩, hc, hb⟩ := (bind_eq_ok _ _ _).mp hb
      try simp only [Aeneas.Std.uncurry_apply_pair] at hb
      obtain ⟨⟨tr, ts2, ts3⟩, htr, hb⟩ := (bind_eq_ok _ _ _).mp hb
      try simp only [Aeneas.Std.uncurry_apply_pair] at hb
      obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have hck := kc_check_field hc
      have vk1 := BeamcProofs.Sim.VerifyX86.uadd_val hk1
      simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl, -, -, rfl⟩ := hb
      refine ⟨by rw [hck.1, hlx], by simp at vk1; omega, fun ho j hj h1 h2 p hp m hm => ?_⟩
      cases r with
      | Err ce =>
        simp only [ok.injEq, Prod.mk.injEq] at htr
        obtain ⟨rfl, -, -⟩ := htr
        simp at ho
      | Ok u =>
        cases u
        rcases Nat.lt_or_ge j kk.val with hjk | hjk
        · exact hck.2 _ (hI rfl j hj h1 hjk p hp m hm)
        · have e : j = kk.val := by simp at vk1; omega
          subst e
          exact check_field_code_marks (by rw [hlx]) hp hc m hm
    · have ha' : a = false := by simpa using ha
      subst ha'
      try simp only [Bool.false_eq_true, ↓reduceIte] at hb
      first
        | (simp at hb; done)
        | (obtain ⟨f, hf, hb⟩ := (bind_eq_ok _ _ _).mp hb
           obtain ⟨hkl, rfl⟩ := vidx_ok _ _ _ hf
           obtain ⟨⟨r, w1⟩, hc, hb⟩ := (bind_eq_ok _ _ _).mp hb
           try simp only [Aeneas.Std.uncurry_apply_pair] at hb
           obtain ⟨⟨tr, ts2, ts3⟩, htr, hb⟩ := (bind_eq_ok _ _ _).mp hb
           try simp only [Aeneas.Std.uncurry_apply_pair] at hb
           obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
           have hck := kc_check_field hc
           have vk1 := BeamcProofs.Sim.VerifyX86.uadd_val hk1
           simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at hb
           obtain ⟨rfl, rfl, -, -, rfl⟩ := hb
           refine ⟨by rw [hck.1, hlx], by simp at vk1; omega, fun ho => ?_⟩
           exfalso
           cases r with
           | Err ce =>
             simp only [ok.injEq, Prod.mk.injEq] at htr
             obtain ⟨rfl, -, -⟩ := htr
             simp at ho
           | Ok u =>
             simp only [ok.injEq, Prod.mk.injEq] at htr
             obtain ⟨rfl, -, -⟩ := htr
             simp at ho)
  · rintro ⟨x, a, s0, s0', kk⟩ y ⟨hlx, hkk, hI⟩ hb
    try dsimp only at *
    change encode.verify.check_bytes_loop3.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at hb
    unfold encode.verify.check_bytes_loop3.body at hb
    dsimp (config := { zeta := true }) only at hb
    intro ho j hj h1 p hp m hm
    by_cases hk : kk < alloc.vec.Vec.len v14
    · simp only [hk, ↓reduceIte] at hb
      exfalso
      by_cases ha : a = true
      · subst ha
        try simp only [↓reduceIte] at hb
        obtain ⟨f, hf, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨hkl, rfl⟩ := vidx_ok _ _ _ hf
        obtain ⟨⟨r, w1⟩, hc, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only [Aeneas.Std.uncurry_apply_pair] at hb
        obtain ⟨⟨tr, ts2, ts3⟩, htr, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only [Aeneas.Std.uncurry_apply_pair] at hb
        obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
        simp at hb
      · have ha' : a = false := by simpa using ha
        subst ha'
        try simp only [Bool.false_eq_true, ↓reduceIte] at hb
        first
          | (have e := Result.ok_injective hb
             simp only [done.injEq] at e
             subst e
             simp at ho)
          | (obtain ⟨f, hf, hb⟩ := (bind_eq_ok _ _ _).mp hb
             obtain ⟨hkl, rfl⟩ := vidx_ok _ _ _ hf
             obtain ⟨⟨r, w1⟩, hc, hb⟩ := (bind_eq_ok _ _ _).mp hb
             try simp only [Aeneas.Std.uncurry_apply_pair] at hb
             obtain ⟨⟨tr, ts2, ts3⟩, htr, hb⟩ := (bind_eq_ok _ _ _).mp hb
             try simp only [Aeneas.Std.uncurry_apply_pair] at hb
             obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
             simp at hb)
    · simp only [hk, ↓reduceIte] at hb
      have e := Result.ok_injective hb
      simp only [done.injEq] at e
      subst e
      have hge : ¬ kk.val < v14.val.length := by simpa [alloc.vec.Vec.len] using hk
      exact hI (by simpa using ho) j hj h1 (by omega) p hp m hm

set_option maxHeartbeats 800000 in
/-- **An accepted `check_bytes`** marks code the four bytes of every field it resolves itself
(`Sym`, `Prim`), on a walk whose `cov` is `.text`-long. -/
theorem check_bytes_field_marks {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {ex : encode.verify.Expect} {n : Std.U32}
    (hl : w.cov.val.length = out.text.val.length)
    (h : encode.verify.check_bytes prog out prims w fi pc ex = ok (.Ok n, w')) :
    ∀ fl ∈ ex.fields.val, ∀ p, codeFieldPos fl = some p →
      ∀ m < 4, Code w'.cov (pc.val + p.val + m) := by
  intro fl hfl p hp m hm
  have hfe : ex.fields.val ≠ [] := List.ne_nil_of_mem hfl
  unfold encode.verify.check_bytes at h
  simp only [lift, bind_ok] at h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  have hfe' : alloc.vec.Vec.is_empty ex.fields = ok false := by
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hfe]
  simp only [hfe', bind_ok, Bool.false_eq_true, ite_false] at h
  obtain ⟨⟨w1, ok1⟩, hl0, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if ok1 = true then _ else _) = _ at h
  split at h
  swap
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w2, run, s, s1⟩, hl1, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if run = true then _ else _) = _ at h
  split at h
  swap
  · simp at h
  rename_i hrun
  have hfin := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hfin
  obtain ⟨-, rfl⟩ := hfin
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfl
  exact cb_fields_loop3 (by rw [(cb_cov_loop2 hl0).1.1, hl]) hl1 hrun j
    (by simpa [alloc.vec.Vec.deref] using hj) (Nat.zero_le _) p (by simpa [alloc.vec.Vec.deref] using hp) m hm

/-- **An accepted `check_bytes`** marks code every byte of the expectation outside the windows of
the fields it does not resolve itself (a relocated field, a call, a stub, a table). -/
theorem check_bytes_marks_code {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {ex : encode.verify.Expect} {n : Std.U32}
    (hl : w.cov.val.length = out.text.val.length) (hbl : ex.bytes.val.length ≤ U32.max)
    (h : encode.verify.check_bytes prog out prims w fi pc ex = ok (.Ok n, w')) :
    ∀ q, q < ex.bytes.val.length →
      (∀ f ∈ ex.fields.val, (VerifyEnvField.fieldPos f).val ≤ q →
        q < (VerifyEnvField.fieldPos f).val + 4 → (codeFieldPos f).isSome) →
      Code w'.cov (pc.val + q) := by
  intro q hq hqf
  by_cases hin : ∃ f ∈ ex.fields.val, (VerifyEnvField.fieldPos f).val ≤ q ∧
      q < (VerifyEnvField.fieldPos f).val + 4
  · obtain ⟨f, hf, h1, h2⟩ := hin
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hqf f hf h1 h2)
    have hpos := codeFieldPos_pos hp
    rw [hpos] at h1 h2
    have := check_bytes_field_marks hl h f hf p hp (q - p.val) (by omega)
    rwa [show pc.val + p.val + (q - p.val) = pc.val + q by omega] at this
  · exact check_bytes_marks hl hbl h q hq fun f hf hw => hin ⟨f, hf, hw⟩

end BeamcProofs.Sim.VerifyCodeKeep

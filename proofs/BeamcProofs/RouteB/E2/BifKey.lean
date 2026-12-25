import BeamcProofs.RouteB.E2.Barrier
import BeamcProofs.RouteB.E2.T14MakeFunCall
import BeamcProofs.RouteB.E2.Apply
import BeamcProofs.CertCheck.XregWrites
import BeamcProofs.Sim.F0.CertCheck
import BeamcProofs.Lift.AtomTable
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Top.DirectBifKey

/-!
# BIF-KEY: the key of a direct builtin call names the barrier's builtin (V5)

`call_bif_direct` (T8) reads the key off the `MovRI` before the call, and its barrier `B_CALL_BIF [m, f]` names the
builtin `direct_bif_fun` finds for it. The machine's row (`RowSem.bifDirect`) reads the key in C argument 1 back
through `Prog.bifOfKey`, `directBifKeyOf` of the atom table (`ProgFits.bifOfKey`). Both give the same `(m, f, n)`:

* `lookup_ok`: what the extracted `direct_bif::lookup` finds is a row of `directBifMfas`;
* `direct_bif_fun_ok`: an accepted `direct_bif_fun` is `directBifKeyOf`: it takes the first atom that has a row
  with the key's id, which is the first atom of that row's function name (`lookup` reads the names only);
* `bifDirect_key`: at the call, after a straight-line run from the `MovRI`, the machine's row reads the
  barrier's `(m, f)` with as many arguments as the barrier has;
* `applyMfa_key`: the same at the packed resolver (`ApplyMfaPacked`), whose constant both sides unpack alike.

Premises: `ri` / `args` / `keys`, the producer's registers, the model's argument registers and key table are
the target's. The producer looks the key up as a `u32`, as beamrt's `call_direct` does, and the row reads the
whole register: they agree because the producer refuses a larger constant (`call_bif_direct_key`). It also
refuses an atom table a `u32` does not count (`direct_bif_fun_atoms`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.E2

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top (directBifMfas directBifModuleBits directBifKeyOf)

/-! ## `direct_bif::lookup` -/

/-- Id `x` is the registry's row for the names `s1`, `s3` at arity `a`. -/
def MfaAt (s1 s3 : Str) (a : Nat) (x : Std.U16) : Prop :=
  ∃ sm sf, directBifMfas[x.val]? = some (sm, sf, a) ∧ s1.val = beamc_core.utf8Bytes sm ∧
    s3.val = beamc_core.utf8Bytes sf

private theorem str_eq_val {x y : Str} (h : _root_.Str.Insts.CoreCmpPartialEqStr.eq x y = ok true) :
    x.val = y.val := by
  simp only [_root_.Str.Insts.CoreCmpPartialEqStr.eq, ok.injEq, beq_iff_eq] at h
  exact h

private theorem names_match_ok {s1 s3 em en : Str}
    (h : BeamcCore.Mach.abi_names.direct_bif.mfa_names_match s1 s3 em en = ok true) :
    s1.val = em.val ∧ s3.val = en.val := by
  unfold BeamcCore.Mach.abi_names.direct_bif.mfa_names_match at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    exact ⟨str_eq_val hb, str_eq_val h⟩

/-- Row `y` of the registry is `em:en/a`, as bytes. -/
def RowIs (em en : Str) (a : Nat) (y : Std.U16) : Prop :=
  (directBifMfas[y.val]?.map fun t => (beamc_core.utf8Bytes t.1, beamc_core.utf8Bytes t.2.1, t.2.2)) =
    some (em.val, en.val, a)

/-- One row of a `find` helper: its names match, or the rest of the helper finds the id. -/
private theorem row_step {s1 s3 em en : Str} {a : Nat} {x y : Std.U16} {r : Result (Option Std.U16)}
    (h : (do
      let b ← BeamcCore.Mach.abi_names.direct_bif.mfa_names_match s1 s3 em en
      if b then ok (some y) else r) = ok (some x))
    (row : RowIs em en a y) (rest : r = ok (some x) → MfaAt s1 s3 a x) : MfaAt s1 s3 a x := by
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact rest h
  | true =>
    simp only [↓reduceIte] at h
    have exy : y = x := Option.some.inj (Result.ok_injective h)
    subst exy
    obtain ⟨⟨sm, sf, q⟩, ht, e⟩ := Option.map_eq_some_iff.mp row
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    subst e3
    exact ⟨sm, sf, ht, (names_match_ok hb).1.trans e1.symm, (names_match_ok hb).2.trans e2.symm⟩

/-- One `find` helper of an arity: it finds the id, or the helpers after it do. -/
private theorem group_step {c : Result (Option Std.U16)} {F : Option Std.U16 → Result (Option Std.U16)}
    {x : Std.U16} {P : Prop} (h : (c >>= F) = ok (some x)) (found : c = ok (some x) → P)
    (keep : ∀ y, F (some y) = ok (some y)) (rest : F none = ok (some x) → P) : P := by
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => exact rest h
  | some y => exact found (ho.trans ((keep y).symm.trans h))

/-- Reads the rows of one `find` helper, `h : <its body> = ok (some x)`; the kernel checks each row. -/
local macro "find_rows" h:ident : tactic => `(tactic| (
  repeat (refine row_step $h ?_ fun $h:ident => ?_; swap)
  cases Result.ok_injective $h
  all_goals (unfold RowIs; decide +kernel)))

/-- Reads the next `find` helper `f` of an arity. -/
local macro "find_group" h:ident f:ident : tactic => `(tactic| (
  refine group_step $h (fun $h:ident => ?_) (fun _ => rfl) fun $h:ident => ?_
  · unfold $f:ident at $h:ident
    find_rows $h
  try dsimp only at $h:ident))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem lookup_0_ok {s1 s3 : Str} {x : Std.U16}
    (h : BeamcCore.Mach.abi_names.direct_bif.lookup_0 s1 s3 = ok (some x)) : MfaAt s1 s3 0 x := by
  unfold BeamcCore.Mach.abi_names.direct_bif.lookup_0 at h
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_1
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_2
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_3
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_4
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_5
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_6
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_7
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_8
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_9
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_10
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_11
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_12
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_13
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_14
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_15
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_16
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_17
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_18
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_19
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_20
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_21
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_22
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_23
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_24
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_0.find_25
  cases Result.ok_injective h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem lookup_1_ok {s1 s3 : Str} {x : Std.U16}
    (h : BeamcCore.Mach.abi_names.direct_bif.lookup_1 s1 s3 = ok (some x)) : MfaAt s1 s3 1 x := by
  unfold BeamcCore.Mach.abi_names.direct_bif.lookup_1 at h
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_1
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_2
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_3
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_4
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_5
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_6
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_7
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_8
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_9
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_10
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_11
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_12
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_13
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_14
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_15
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_16
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_17
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_18
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_19
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_20
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_21
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_22
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_23
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_24
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_1.find_25
  cases Result.ok_injective h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem lookup_2_ok {s1 s3 : Str} {x : Std.U16}
    (h : BeamcCore.Mach.abi_names.direct_bif.lookup_2 s1 s3 = ok (some x)) : MfaAt s1 s3 2 x := by
  unfold BeamcCore.Mach.abi_names.direct_bif.lookup_2 at h
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_1
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_2
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_3
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_4
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_5
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_6
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_7
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_8
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_9
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_10
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_11
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_12
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_13
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_14
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_15
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_16
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_17
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_18
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_19
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_20
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_21
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_22
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_23
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_24
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_2.find_25
  cases Result.ok_injective h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem lookup_3_ok {s1 s3 : Str} {x : Std.U16}
    (h : BeamcCore.Mach.abi_names.direct_bif.lookup_3 s1 s3 = ok (some x)) : MfaAt s1 s3 3 x := by
  unfold BeamcCore.Mach.abi_names.direct_bif.lookup_3 at h
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_1
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_2
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_3
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_4
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_5
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_6
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_7
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_8
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_9
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_10
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_11
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_12
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_13
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_14
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_15
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_16
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_17
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_18
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_19
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_20
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_21
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_22
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_23
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_24
  find_group h BeamcCore.Mach.abi_names.direct_bif.lookup_3.find_25
  cases Result.ok_injective h

/-- **What `direct_bif::lookup` finds is a row of the registry.** -/
theorem lookup_ok {s1 s3 : Str} {a : Std.Usize} {x : Std.U16}
    (h : abi_names.direct_bif.lookup s1 s3 a = ok (some x)) : MfaAt s1 s3 a.val x := by
  change BeamcCore.Mach.abi_names.direct_bif.lookup s1 s3 a = _ at h
  unfold BeamcCore.Mach.abi_names.direct_bif.lookup at h
  split at h
  · rename_i e; rw [e]; exact lookup_0_ok h
  · rename_i e; rw [e]; exact lookup_1_ok h
  · rename_i e; rw [e]; exact lookup_2_ok h
  · rename_i e; rw [e]; exact lookup_3_ok h
  · cases Result.ok_injective h

/-! ## `direct_bif_fun` -/

/-- `lookup` finds id `id` for module `sm`, atom `j` and arity `q`. -/
def KeyHit (atoms : List String) (sm : String) (id j q : Nat) : Prop :=
  ∃ (sf : String) (s1 s3 : Str) (a : Std.Usize) (x : Std.U16), atoms[j]? = some sf ∧
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok s1 ∧
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok s3 ∧ a.val = q ∧
    abi_names.direct_bif.lookup s1 s3 a = ok (some x) ∧ x.val = id

private theorem deref_bytes {s : String} {t : Str}
    (h : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok t) : t.val = beamc_core.utf8Bytes s := by
  change _root_.alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = _ at h
  unfold _root_.alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at h
  split at h
  · have e := Result.ok_injective h
    subst e
    simp [Slice.from_val]
  · simp at h

/-- A hit is a row of the registry. -/
theorem KeyHit.row {atoms : List String} {sm : String} {id j q : Nat} (h : KeyHit atoms sm id j q) :
    ∃ sf, atoms[j]? = some sf ∧ directBifMfas[id]? = some (sm, sf, q) := by
  obtain ⟨sf, s1, s3, a, x, hj, h1, h3, rfl, hl, rfl⟩ := h
  obtain ⟨sm', sf', hr, e1, e3⟩ := lookup_ok hl
  obtain rfl := BeamcProofs.Lift.AtomTable.utf8Bytes_inj ((deref_bytes h1).symm.trans e1)
  obtain rfl := BeamcProofs.Lift.AtomTable.utf8Bytes_inj ((deref_bytes h3).symm.trans e3)
  exact ⟨sf, hj, hr⟩

/-- A hit depends on the atom's name only. -/
theorem KeyHit.same_name {atoms : List String} {sm : String} {id j j' q : Nat} (h : KeyHit atoms sm id j q)
    (e : atoms[j']? = atoms[j]?) : KeyHit atoms sm id j' q := by
  obtain ⟨sf, s1, s3, a, x, hj, r⟩ := h
  exact ⟨sf, s1, s3, a, x, e.trans hj, r⟩

private theorem cast_usize_val' {u : Std.U32} {i : Std.Usize} (h : lift (UScalar.cast .Usize u) = ok i) :
    i.val = u.val := by
  have e : UScalar.cast .Usize u = i := by
    exact Result.ok_injective h
  rw [← e]
  simp

private theorem none_val : opt_verify.seg.NONE.val = 4294967295 := by
  unfold opt_verify.seg.NONE
  rfl

private theorem max_arity_val : abi_names.direct_bif.MAX_ARITY.val = 3 := by
  unfold abi_names.direct_bif.MAX_ARITY; rfl

section
variable {atoms : Slice String} {m id : Std.U32} {sm : String}

/-- The inner loop at atom `i`: it finds nothing for any arity, or the atom and an arity that hits. -/
private theorem arity_loop_ok (small : atoms.val.length ≤ 4294967295) (hsm : atoms.val[m.val]? = some sm)
    {i : Std.Usize} (hi : i.val < atoms.val.length) {n f' : Std.U32} {n0 n' : Std.U8}
    (hn : n = opt_verify.seg.NONE)
    (h : mach_verify.segprod.direct_bif_fun_loop0_loop0 atoms m id n n0 i 0#usize = ok (f', n')) :
    (f' = opt_verify.seg.NONE ∧ ∀ q ≤ 3, ¬ KeyHit atoms.val sm id.val i.val q) ∨
      (f' ≠ opt_verify.seg.NONE ∧ f'.val = i.val ∧ KeyHit atoms.val sm id.val i.val n'.val) := by
  unfold mach_verify.segprod.direct_bif_fun_loop0_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun st : Std.U32 × Std.U8 × Std.Usize =>
      (st.1 = opt_verify.seg.NONE ∧ ∀ q < st.2.2.val, ¬ KeyHit atoms.val sm id.val i.val q) ∨
        (st.1 ≠ opt_verify.seg.NONE ∧ st.1.val = i.val ∧ KeyHit atoms.val sm id.val i.val st.2.1.val))
    (fun r : Std.U32 × Std.U8 =>
      (r.1 = opt_verify.seg.NONE ∧ ∀ q ≤ 3, ¬ KeyHit atoms.val sm id.val i.val q) ∨
        (r.1 ≠ opt_verify.seg.NONE ∧ r.1.val = i.val ∧ KeyHit atoms.val sm id.val i.val r.2.val))
    ?_ ?_ (n, n0, 0#usize) (f', n') (.inl ⟨hn, fun q hq => absurd hq (by simp)⟩) h
  · rintro ⟨f, k, a⟩ st' hI hs
    try dsimp only at hI hs
    unfold mach_verify.segprod.direct_bif_fun_loop0_loop0.body at hs
    split at hs
    swap
    · simp at hs
    rename_i ha
    have ha3 : a.val ≤ 3 := by rw [← max_arity_val]; scalar_tac
    split at hs
    swap
    · simp at hs
    rename_i hf
    rcases hI with ⟨-, hno⟩ | ⟨ne, -⟩
    swap
    · exact absurd hf ne
    try dsimp only at hno
    obtain ⟨i1, hi1, hs⟩ := (bind_eq_ok _ _ _).mp hs
    obtain ⟨s, h1, hs⟩ := (bind_eq_ok _ _ _).mp hs
    obtain ⟨s1, h2, hs⟩ := (bind_eq_ok _ _ _).mp hs
    obtain ⟨s2, h3, hs⟩ := (bind_eq_ok _ _ _).mp hs
    obtain ⟨s3, h4, hs⟩ := (bind_eq_ok _ _ _).mp hs
    obtain ⟨o, ho, hs⟩ := (bind_eq_ok _ _ _).mp hs
    obtain ⟨⟨f1, n1⟩, hr, hs⟩ := (bind_eq_ok _ _ _).mp hs
    try dsimp only at hs
    obtain ⟨a1, ha1, hs⟩ := (bind_eq_ok _ _ _).mp hs
    have ea := uadd_val' ha1
    have ea' : a1.val = a.val + 1 := by simpa using ea
    simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hs
    subst hs
    try dsimp only
    have ei1 : i1.val = m.val := cast_usize_val' hi1
    obtain ⟨l1, e1⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ h1
    obtain ⟨l2, e2⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ h3
    have es : s = sm := by
      have e : atoms.val[i1.val]? = some s := by rw [e1]; exact List.getElem?_eq_getElem l1
      rw [ei1, hsm] at e
      exact (Option.some.inj e).symm
    subst es
    have e2' : atoms.val[i.val]? = some s2 := by rw [e2]; exact List.getElem?_eq_getElem l2
    -- the lookup at this arity decides the hit
    have hit : ∀ x, KeyHit atoms.val s x i.val a.val → ∃ y, o = some y ∧ y.val = x := by
      rintro x ⟨sf, t1, t3, a', y, hj, d1, d3, hq, hl, hx⟩
      obtain rfl := Option.some.inj (e2'.symm.trans hj)
      obtain rfl := Result.ok_injective (h2.symm.trans d1)
      obtain rfl := Result.ok_injective (h4.symm.trans d3)
      obtain rfl : a' = a := UScalar.eq_of_val_eq hq
      exact ⟨y, Result.ok_injective (ho.symm.trans hl), hx⟩
    have miss : (∀ y, o = some y → y.val ≠ id.val) → ∀ q < a1.val, ¬ KeyHit atoms.val s id.val i.val q := by
      intro hm q hq hk
      rcases Nat.lt_or_ge q a.val with lt | ge
      · exact hno q lt hk
      · obtain rfl : q = a.val := by omega
        obtain ⟨y, hy, ey⟩ := hit _ hk
        exact hm y hy ey
    cases o with
    | none =>
      try dsimp only at hr
      cases Result.ok_injective hr
      exact .inl ⟨hf, miss (fun y hy => by cases hy)⟩
    | some x =>
      try dsimp only at hr
      obtain ⟨i2, hi2, hr⟩ := (bind_eq_ok _ _ _).mp hr
      have ei2 : i2.val = x.val := by
        have e : UScalar.cast .U32 x = i2 := by
          first | exact Result.ok_injective hi2 | (simp only [lift] at hi2; exact Result.ok_injective hi2)
        rw [← e]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      split at hr
      · rename_i hid
        obtain ⟨f2, hf2, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨n2, hn2, hr⟩ := (bind_eq_ok _ _ _).mp hr
        have ef2 : f2.val = i.val := by
          have e : UScalar.cast .U32 i = f2 := by
            first | exact Result.ok_injective hf2 | (simp only [lift] at hf2; exact Result.ok_injective hf2)
          rw [← e]
          exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
        have en2 : n2.val = a.val := by
          have e : UScalar.cast .U8 a = n2 := by
            first | exact Result.ok_injective hn2 | (simp only [lift] at hn2; exact Result.ok_injective hn2)
          rw [← e]
          exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
        cases Result.ok_injective hr
        refine .inr ⟨fun e => ?_, ef2, ?_⟩
        · have := congrArg UScalar.val e
          rw [none_val, ef2] at this
          omega
        · rw [en2]
          exact ⟨s2, s1, s3, a, x, e2', h2, h4, rfl, ho, by rw [← ei2, hid]⟩
      · rename_i hid
        cases Result.ok_injective hr
        refine .inl ⟨hf, miss fun y hy ey => hid (UScalar.eq_of_val_eq ?_)⟩
        obtain rfl := Option.some.inj hy
        rw [ei2, ey]
  · rintro ⟨f, k, a⟩ r hI hs
    try dsimp only at hI hs
    unfold mach_verify.segprod.direct_bif_fun_loop0_loop0.body at hs
    split at hs
    · split at hs
      · exfalso
        obtain ⟨_, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
        obtain ⟨_, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
        obtain ⟨_, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
        obtain ⟨_, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
        obtain ⟨_, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
        obtain ⟨_, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
        obtain ⟨⟨_, _⟩, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
        try dsimp only at hs
        obtain ⟨_, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
        simp at hs
      · rename_i hf
        simp only [Result.ok.injEq, ControlFlow.done.injEq] at hs
        subst hs
        rcases hI with ⟨e, -⟩ | hI
        · exact absurd e hf
        · exact .inr hI
    · rename_i ha
      have ha3 : 3 < a.val := by rw [← max_arity_val]; scalar_tac
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at hs
      subst hs
      rcases hI with ⟨e, hno⟩ | hI
      · exact .inl ⟨e, fun q hq => hno q (Nat.lt_of_le_of_lt hq ha3)⟩
      · exact .inr hI

/-- The outer loop: the atom it finds hits, and no earlier atom does. -/
private theorem atom_loop_ok (small : atoms.val.length ≤ 4294967295) (hsm : atoms.val[m.val]? = some sm)
    {f' : Std.U32} {n' : Std.U8}
    (h : mach_verify.segprod.direct_bif_fun_loop0 atoms m id opt_verify.seg.NONE 0#u8 0#usize = ok (f', n'))
    (hf : f' ≠ opt_verify.seg.NONE) :
    KeyHit atoms.val sm id.val f'.val n'.val ∧ ∀ j < f'.val, ∀ q ≤ 3, ¬ KeyHit atoms.val sm id.val j q := by
  unfold mach_verify.segprod.direct_bif_fun_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun st : Std.U32 × Std.U8 × Std.Usize =>
      (st.1 = opt_verify.seg.NONE ∧ ∀ j < st.2.2.val, ∀ q ≤ 3, ¬ KeyHit atoms.val sm id.val j q) ∨
        (st.1 ≠ opt_verify.seg.NONE ∧ KeyHit atoms.val sm id.val st.1.val st.2.1.val ∧
          ∀ j < st.1.val, ∀ q ≤ 3, ¬ KeyHit atoms.val sm id.val j q))
    (fun r : Std.U32 × Std.U8 => r.1 ≠ opt_verify.seg.NONE →
      KeyHit atoms.val sm id.val r.1.val r.2.val ∧ ∀ j < r.1.val, ∀ q ≤ 3, ¬ KeyHit atoms.val sm id.val j q)
    ?_ ?_ (opt_verify.seg.NONE, 0#u8, 0#usize) (f', n')
    (.inl ⟨rfl, fun j hj => absurd hj (by simp)⟩) h hf
  · rintro ⟨f, k, i⟩ st' hI hs
    try dsimp only at hI hs
    unfold mach_verify.segprod.direct_bif_fun_loop0.body at hs
    try dsimp only at hs
    split at hs
    swap
    · simp at hs
    rename_i hi
    have hi' : i.val < atoms.val.length := by simpa [Slice.len] using hi
    split at hs
    swap
    · simp at hs
    rename_i hfn
    rcases hI with ⟨-, hno⟩ | ⟨ne, -⟩
    swap
    · exact absurd hfn ne
    try dsimp only at hno
    obtain ⟨⟨f1, n1⟩, hl, hs⟩ := (bind_eq_ok _ _ _).mp hs
    try dsimp only at hs
    obtain ⟨i2, hi2, hs⟩ := (bind_eq_ok _ _ _).mp hs
    have ei := uadd_val' hi2
    have ei' : i2.val = i.val + 1 := by simpa using ei
    simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hs
    subst hs
    try dsimp only
    rcases arity_loop_ok small hsm hi' hfn hl with ⟨e, no⟩ | ⟨ne, ev, hk⟩
    · refine .inl ⟨e, fun j hj q hq => ?_⟩
      rcases Nat.lt_or_ge j i.val with lt | ge
      · exact hno j lt q hq
      · obtain rfl : j = i.val := by omega
        exact no q hq
    · refine .inr ⟨ne, by rw [ev]; exact hk, fun j hj => hno j (by omega)⟩
  · rintro ⟨f, k, i⟩ r hI hs hr
    try dsimp only at hI hs
    unfold mach_verify.segprod.direct_bif_fun_loop0.body at hs
    try dsimp only at hs
    have fin : r = (f, k) := by
      split at hs
      · split at hs
        · exfalso
          obtain ⟨⟨_, _⟩, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
          try dsimp only at hs
          obtain ⟨_, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
          simp at hs
        · simp only [Result.ok.injEq, ControlFlow.done.injEq] at hs
          exact hs.symm
      · simp only [Result.ok.injEq, ControlFlow.done.injEq] at hs
        exact hs.symm
    subst fin
    rcases hI with ⟨e, -⟩ | ⟨-, hI⟩
    · exact absurd e hr
    · exact hI

end

private theorem mfas_arity : ∀ t ∈ directBifMfas, t.2.2 ≤ 3 := by decide +kernel

/-- **An accepted `direct_bif_fun` reads the key as beamrt does.** -/
theorem direct_bif_fun_ok {atoms : Slice String} {key m f : Std.U32} {n : Std.U8}
    (h : mach_verify.segprod.direct_bif_fun atoms key = ok (.Ok (m, f, n))) :
    directBifKeyOf atoms.val key.val = some (m.val, f.val, n.val) := by
  have small : atoms.val.length ≤ 4294967295 := by
    have := direct_bif_fun_atoms h
    rwa [none_val] at this
  unfold mach_verify.segprod.direct_bif_fun at h
  try dsimp only at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  have hlim : abi_names.direct_bif.MODULE_LIMIT = ok 1048576#u32 := by
    unfold abi_names.direct_bif.MODULE_LIMIT abi_names.direct_bif.MODULE_BITS
    first | rfl | decide | simp
  rw [hlim] at h
  simp only [bind_ok] at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have ei : i = 1048575#u32 := by
    have e := UScalar.sub_equiv (1048576#u32 : Std.U32) 1#u32
    rw [hi] at e
    simp at e
    apply UScalar.eq_of_val_eq
    have : i.val = 1048575 := by omega
    rw [this]; rfl
  subst ei
  obtain ⟨m', hm', h⟩ := (bind_eq_ok _ _ _).mp h
  have em : m'.val = key.val % 1048576 := by
    have e : key &&& 1048575#u32 = m' := by
      first | exact Result.ok_injective hm' | (simp only [lift] at hm'; exact Result.ok_injective hm')
    rw [← e, UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod key.val 20
  obtain ⟨id, hid, h⟩ := (bind_eq_ok _ _ _).mp h
  have eid : id.val = key.val / 1048576 := by
    obtain ⟨z, hz, ez⟩ := UScalar.div_spec key (y := 1048576#u32) (by decide)
    rw [hid] at hz
    cases Result.ok_injective hz
    rw [ez]; rfl
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  have ei1 : i1.val = m'.val := cast_usize_val' hi1
  try dsimp only at h
  split at h
  · cases Result.ok_injective h
  rename_i hlt
  have hlt' : m'.val < atoms.val.length := by
    have : ¬ atoms.val.length ≤ i1.val := by
      first | simpa [Slice.len] using hlt | scalar_tac
    omega
  obtain ⟨⟨f', n'⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  change ite (f' = opt_verify.seg.NONE) _ _ = _ at h
  split at h
  · cases Result.ok_injective h
  rename_i hf
  cases Result.ok_injective h
  obtain ⟨hk, first⟩ := atom_loop_ok small (List.getElem?_eq_getElem hlt') hl hf
  obtain ⟨sf, hsf, hrow⟩ := hk.row
  have hn : n.val ≤ 3 := mfas_arity _ (List.mem_of_getElem? hrow)
  have hidx : atoms.val.idxOf? sf = some f.val := by
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp hsf
    rw [List.idxOf?_eq_some_iff]
    refine ⟨lt, e, fun j hj he => first j hj n.val hn (hk.same_name ?_)⟩
    rw [hsf, List.getElem?_eq_getElem (show j < atoms.val.length by omega), he]
  unfold directBifKeyOf
  rw [show key.val / 2 ^ directBifModuleBits = id.val by rw [eid]; try rfl, hrow,
    show key.val % 2 ^ directBifModuleBits = m.val by rw [em]; try rfl]
  simp [hidx]

/-! ## At the call -/

/-- **BIF-KEY**: `call_bif_direct` accepted the call at `pos` with the barrier `B_CALL_BIF imm args`, `imm` the atoms
`m`, `f` and U1's exception mark (`bif_imm_val`). After a
straight-line run into the call from the op that loads the key, the machine's row reads `(m, f, |args|)` for the
key in argument 1 (`RowSem.bifDirect`). -/
theorem bifDirect_key {t : BeamcCore.Opt.Target} {arch : Arch} {prog : Prog} {p : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pos : Std.Usize} {s : Std.I64} {o : mach_verify.segprod.Op}
    (h : mach_verify.segprod.call_bif_direct p mf atoms ar pos s = ok (.Ok o, ar'))
    (ri : ∃ ri, BeamcCore.CertCheck.mach.reg_info t = ok ri ∧ mach_verify.segprod.regs_of ri = ok p.ri)
    (args : arch.cArgs = BeamcProofs.CertCheck.CutArgLoc.regArgs t)
    (keys : ∀ key, prog.bifOfKey key = directBifKeyOf atoms.val key) :
    ∃ (m f : Std.U32) (j : Nat) (imm : alloc.vec.Vec Std.U64) (xs : alloc.vec.Vec Std.U32)
      (roots : alloc.vec.Vec opt_verify.seg.Loc) (ws : alloc.vec.Vec opt_verify.seg.Write),
      o = .Step (.Barrier mach_verify.segprod.B_CALL_BIF imm xs roots) ws ∧
      (∃ own : Bool, imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 f] ++ (if own then [1#u64] else [])) ∧
      j < pos.val ∧ Straight mf.ops.val j pos.val ∧
      ∀ st, LineRun mf.ops.val st j pos.val →
        prog.bifOfKey (arch.arg (st pos.val) 1).toNat = some (m.val, f.val, xs.val.length) := by
  obtain ⟨a1, k, ha1, hk, m, f, n, hfun, -, xs, ar1, hlen, -, ws, ar2, roots, imm, -, -, ⟨own, -, himm⟩, ho⟩ :=
    call_bif_direct_ok h
  obtain ⟨a2, k2, ha2, hk2, lt⟩ := call_bif_direct_key h
  rw [Option.some.inj (ha2.symm.trans ha1)] at hk2
  rw [Option.some.inj (Result.ok_injective (hk2.symm.trans hk))] at lt
  obtain ⟨j, hj, hs, v⟩ := const_before_value_straight hk
  refine ⟨m, f, j, imm, xs, roots, ws, ho, ⟨own, bif_imm_val himm⟩, hj, hs, fun st run => ?_⟩
  have harg : (arch.arg (st pos.val) 1).toNat = k.val := by
    rw [(arg_of_ri (st pos.val) ri args ha1).trans (v st run)]; rfl
  have e : (UScalar.cast .U32 k : Std.U32).val = k.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have key := direct_bif_fun_ok hfun
  rw [e] at key
  rw [harg, keys, key, hlen]

/-! ## The packed resolver (`ApplyMfaPacked`) -/

private theorem low16 (y : Std.U64) :
    (UScalar.cast .U32 (y &&& 65535#u64) : Std.U32).val = y.val % 65536 := by
  have e : (y &&& 65535#u64).val = y.val % 65536 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod y.val 16
  have lt : (y &&& 65535#u64).val < 65536 := by rw [e]; exact Nat.mod_lt _ (by decide)
  exact (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).trans e

/-- The producer's decoding is the machine's (`unpackLinear`, which `Top.unpackMfa` is by `rfl`). -/
theorem MfaDecode.unpack {k : Std.U64} {m f n : Std.U32} (h : MfaDecode k m f n) :
    BeamcProofs.Sim.F0.CertCheck.unpackLinear k.bv = some (m.val, f.val, n.val) := by
  obtain ⟨i4, i6, h4, h6, rfl, rfl, rfl⟩ := h
  have v4 : i4.val = k.val / 65536 := by
    obtain ⟨z, hz, ez, -⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
      (UScalar.ShiftRight_IScalar_spec k (16#i32) (by decide) (by decide))
    obtain rfl := Result.ok_injective (hz.symm.trans h4)
    rw [ez, show (16#i32 : Std.I32).toNat = 16 from rfl, Nat.shiftRight_eq_div_pow]
  have v6 : i6.val = k.val / 4294967296 := by
    obtain ⟨z, hz, ez, -⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
      (UScalar.ShiftRight_IScalar_spec k (32#i32) (by decide) (by decide))
    obtain rfl := Result.ok_injective (hz.symm.trans h6)
    rw [ez, show (32#i32 : Std.I32).toNat = 32 from rfl, Nat.shiftRight_eq_div_pow]
  rw [low16, low16, low16, v4, v6]
  rfl

/-- **The packed half of BIF-KEY**, for the resolver's non-tail barrier and its `TailMfa` one alike: the
premises are what `one_op_applyMfaPacked_barrier` / `one_op_applyMfaPacked_tail` give. After a straight-line run
into the resolver from the op that loads the constant, argument 1 unpacks to the barrier's `(m, f)` and its
number of arguments. No bound on the constant: both sides read its three 16-bit fields. -/
theorem applyMfa_key {t : BeamcCore.Opt.Target} {arch : Arch} {p : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize}
    {a1 : Std.U8} {k : Std.U64} {m f n : Std.U32} {xs : alloc.vec.Vec Std.U32}
    (ha1 : p.ri.args.val[1]? = some a1) (hk : mach_verify.segprod.const_before mf pos a1 = ok (some k))
    (dec : MfaDecode k m f n) (hx : mach_verify.segprod.xreg_words ar n = ok (.Ok xs, ar1))
    (ri : ∃ ri, BeamcCore.CertCheck.mach.reg_info t = ok ri ∧ mach_verify.segprod.regs_of ri = ok p.ri)
    (args : arch.cArgs = BeamcProofs.CertCheck.CutArgLoc.regArgs t) :
    ∃ j, j < pos.val ∧ Straight mf.ops.val j pos.val ∧ ∀ st, LineRun mf.ops.val st j pos.val →
      BeamcProofs.Sim.F0.CertCheck.unpackLinear (arch.arg (st pos.val) 1) = some (m.val, f.val, xs.val.length) := by
  obtain ⟨j, hj, hs, v⟩ := const_before_value_straight hk
  refine ⟨j, hj, hs, fun st run => ?_⟩
  rw [(arg_of_ri (st pos.val) ri args ha1).trans (v st run), dec.unpack, (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hx).1]

end BeamcProofs.RouteB.E2

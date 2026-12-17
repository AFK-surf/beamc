import BeamcProofs.Sim.MachToIsa.VerifyStepAddr
import BeamcProofs.EncodeVerify

/-!
# The certified validator checks the witness it is given (owner K2)

`certified_layout_same`: `verify_encoded_layout_certified prog out w` accepting means
`verify_encoded_layout prog out w` accepted with the same witness `w`. In Rust it passes `w`
through (`encode/verify.rs`, `verify_encoded_layout_certified`); in the extraction its pre-check
loop carries `w.steps` / `w.prims` as loop state and rebuilds `{ steps, prims }`, which is `w`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top

open beamc_core BeamcCore.Mach BeamcCore.Verify
open BeamcProofs BeamcProofs.EncodeVerify
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.VerifyX86 (uadd_val)

theorem certified_loop0_same (prog : mach.PhysMachProgram) (w : encode.EncodeWitness) :
    ∀ m (ok1 : Bool) (fi : Std.Usize) v pt b,
      (alloc.vec.Vec.len w.steps).val - fi.val = m →
      encode.verify.verify_encoded_layout_certified_loop0 prog w ok1 fi = ok (v, pt, b) →
      v = w.steps ∧ pt = w.prims := by
  intro m
  induction m with
  | zero =>
    intro ok1 fi v pt b hm h
    have hge : ¬ (fi < alloc.vec.Vec.len w.steps) := by
      intro hc; have : fi.val < (alloc.vec.Vec.len w.steps).val := hc; omega
    unfold encode.verify.verify_encoded_layout_certified_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.verify_encoded_layout_certified_loop0.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro ok1 fi v pt b hm h
    have hlt : fi < alloc.vec.Vec.len w.steps := by
      show fi.val < (alloc.vec.Vec.len w.steps).val; omega
    unfold encode.verify.verify_encoded_layout_certified_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hstp, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.verify_encoded_layout_certified_loop0.body, hlt, ite_true] at hstp
    obtain ⟨ok2, _, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨fi1, hfi1, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    cases Result.ok_injective hstp
    dsimp only at h
    have vfi1 := uadd_val hfi1
    exact ih ok2 fi1 v pt b (by simp at vfi1; omega)
      (by unfold encode.verify.verify_encoded_layout_certified_loop0; exact h)

/-- **The certified validator accepting is `verify_encoded_layout` accepting the same witness.** -/
theorem certified_layout_same (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (w : encode.EncodeWitness) (x)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok x)) :
    encode.verify.verify_encoded_layout prog out w = ok (.Ok x) := by
  unfold encode.verify.verify_encoded_layout_certified at h
  obtain ⟨⟨v, pt, ok1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := certified_loop0_same prog w _ true 0#usize v pt ok1 rfl hl
  cases ok1
  · exfalso
    try simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  · simp only [ite_true] at h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b
    · exfalso
      try simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    · simp only [ite_true] at h
      obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b1
      · exfalso
        try simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases Result.ok_injective h
      · simp only [ite_true] at h
        obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b2
        · exfalso
          try simp only [Bool.false_eq_true, ite_false] at h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          cases Result.ok_injective h
        · simp only [ite_true] at h
          -- the runtime relocations are the machine model's rows (`CERT-RT-RELOCS`, main a9f64262)
          obtain ⟨b3, -, h⟩ := (bind_eq_ok _ _ _).mp h
          cases b3
          · exfalso
            try simp only [Bool.false_eq_true, ite_false] at h
            obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            cases Result.ok_injective h
          · simp only [ite_true] at h
            -- every primitive descriptor is of a certified kind (`prims_certified`)
            obtain ⟨b4, -, h⟩ := (bind_eq_ok _ _ _).mp h
            cases b4
            · exfalso
              try simp only [Bool.false_eq_true, ite_false] at h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              cases Result.ok_injective h
            · simpa using h

end BeamcProofs.Top

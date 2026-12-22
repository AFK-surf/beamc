import BeamcProofs.RouteB.Checker.CalleeFrame
import BeamcProofs.RouteB.E2.Framed
import BeamcProofs.CertCheck.SegprodGcInline
import BeamcProofs.Sim.MachToIsa.X86FrameMachEv

/-!
# `FrameCert` on the cut route (`CUT-P-CALLEE`; P1)

A CUT build does not run the strict checker (`check_program_strict`), so `FrameCert` cannot be read off
`check_func_cert`. The producer refuses (`ERR_FRAME`, `segprod::produce`) a function that saves CSRs
without a frame, and a nonzero frame that does not hold its save area, is not below `2 ^ 31`, or is not a
whole number of words. So acceptance by `check_function_cut` (`CutFnData.Accepts.segs`) gives three
of `FrameCert`'s fields: `fits`, `frame8`, `noSave0` (x86-64, the only target `produce` accepts).

Left as premises:
* `slots`, the StackMap slots below the save area: the producer does not bound a root slot
  (`gc_roots`), and the checker reads an unknown word as a `Load`, so nothing on the cut route
  refuses a slot past the frame until `cert::check_func_struct` runs there (CUT-STRUCT-UNCHECKED, #1933,
  reason 70);
* `regs`, a register root is a CSR its function saves: the selection's mask covers every location it uses,
  but no check on main compares a `PhysReg` root with the mask; reason 115 does (`cert::reg_roots_saved`, V1b,
  with #1933).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.Callee

open BeamcCore.CertCheck
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0 (RootsInFrame)
open BeamcProofs.Ssa (bind_eq_ok add1_ok)

/-- **`segprod::saved_csrs` lists one register per saved CSR** of the mask (x86-64). -/
theorem saved_csrs_length {mf : BeamcCore.Mach.mach.PhysMachFunction} {v : alloc.vec.Vec Std.U32}
    (h : mach_verify.segprod.saved_csrs mf = ok v) :
    v.val.length = (savedCsrs MachEv.Arch.x86.csrs mf.saved_csr_mask.val).length := by
  have post : v.val.length =
      ((List.range 3).filter (fun i => mf.saved_csr_mask.val.testBit i)).length := by
    unfold mach_verify.segprod.saved_csrs mach_verify.segprod.saved_csrs_loop at h
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun (st : alloc.vec.Vec Std.U32 × Std.Usize) => st.2.val ≤ 3 ∧
        st.1.val.length = ((List.range st.2.val).filter (fun i => mf.saved_csr_mask.val.testBit i)).length)
      (fun (r : alloc.vec.Vec Std.U32) => r.val.length =
        ((List.range 3).filter (fun i => mf.saved_csr_mask.val.testBit i)).length)
      ?_ ?_ _ _ ⟨by simp, by simp⟩ h
    · rintro ⟨o, k⟩ ⟨o', k'⟩ ⟨hk, inv⟩ hb
      unfold mach_verify.segprod.saved_csrs_loop.body at hb
      simp only [lift, bind_ok] at hb
      dsimp only at inv hk ⊢
      split at hb
      · rename_i hlt
        have hk3 : k.val < 3 := by
          have : k.val < (Slice.len (Array.to_slice mach.X86_CSR)).val := hlt
          simpa [Slice.len, Array.to_slice, BeamcProofs.CertCheck.SegprodGcInline.x86_csr_val] using this
        rw [BeamcProofs.X86.shl_one k (by omega)] at hb
        simp only [bind_ok] at hb
        obtain ⟨o1, ho, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
        obtain ⟨rfl, rfl⟩ := hb
        have ek := add1_ok _ _ hk1
        rw [BeamcProofs.X86.bit_test mf.saved_csr_mask k.val (by omega)] at ho
        refine ⟨by omega, ?_⟩
        rw [ek, List.range_succ, List.filter_append, List.length_append, ← inv]
        by_cases hbit : mf.saved_csr_mask.val.testBit k.val = true
        · rw [if_pos hbit] at ho
          obtain ⟨x, -, ho⟩ := (bind_eq_ok _ _ _).mp ho
          rw [BeamcProofs.Ssa.push_ok _ _ _ ho]
          simp [hbit]
        · rw [if_neg hbit] at ho
          ok_inj ho; subst ho
          simp [hbit]
      · ok_inj hb
    · rintro ⟨o, k⟩ r ⟨hk, inv⟩ hb
      unfold mach_verify.segprod.saved_csrs_loop.body at hb
      simp only [lift, bind_ok] at hb
      dsimp only at inv hk
      split at hb
      · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
      · rename_i hge
        ok_inj hb; subst hb
        have : ¬ k.val < (Slice.len (Array.to_slice mach.X86_CSR)).val := hge
        have hk3 : k.val = 3 := by
          simp [Slice.len, Array.to_slice, BeamcProofs.CertCheck.SegprodGcInline.x86_csr_val] at this
          omega
        rw [inv, hk3]
  rw [post, BeamcProofs.Sim.savedCsrs_x86, BeamcProofs.Sim.x86CsrSaved]
  simp only [show List.range 3 = [0, 1, 2] from rfl, List.filter_cons, List.filter_nil]
  split_ifs <;> rfl

/-- The producer accepted `mf` (`CutFnData.Accepts.segs`). -/
def Produced (mf : BeamcCore.Mach.mach.PhysMachFunction) : Prop :=
  ∃ ar ar1 target nblocks sigs atoms out,
    mach_verify.segprod.produce ar mf target nblocks sigs atoms = ok (.Ok out, ar1)

/-- **The frame facts of a function the producer accepted.** -/
theorem frame_of_produced {mf : BeamcCore.Mach.mach.PhysMachFunction} (h : Produced mf) :
    (mf.frame_size.val = 0 → mf.saved_csr_mask.val = 0) ∧
    (mf.frame_size.val ≠ 0 →
      8 * (savedCsrs MachEv.Arch.x86.csrs mf.saved_csr_mask.val).length ≤ mf.frame_size.val ∧
      mf.frame_size.val < 2 ^ 31) ∧
    mf.frame_size.val % 8 = 0 := by
  obtain ⟨ar, ar1, target, nblocks, sigs, atoms, out, hp⟩ := h
  obtain ⟨h1, h2⟩ := BeamcProofs.RouteB.E2.produce_frame_ok hp
  have ne : mf.frame_size.val ≠ 0 → mf.frame_size ≠ 0#u32 := fun h e => h (by rw [e]; rfl)
  refine ⟨fun h0 => ?_, fun h0 => ?_, ?_⟩
  · by_contra hm
    exact h1 (fun e => hm (by rw [e]; rfl)) (UScalar.eq_of_val_eq (by rw [h0]; rfl))
  · obtain ⟨v, hv, a, b, -⟩ := BeamcProofs.RouteB.E2.frame_fits_true (h2 (ne h0))
    rw [saved_csrs_length hv] at a
    exact ⟨a, b⟩
  · by_cases h0 : mf.frame_size.val = 0
    · rw [h0]
    · obtain ⟨-, -, -, -, hm⟩ := BeamcProofs.RouteB.E2.frame_fits_true (h2 (ne h0))
      have e := BeamcProofs.CertCheck.SegprodSound.urem_val hm
      have hc : (UScalar.cast .U64 mf.frame_size).val = mf.frame_size.val := by
        have : mf.frame_size.val < 2 ^ 32 := by scalar_tac
        rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
      rw [hc] at e
      simpa using e.symm

/-- **`FrameCert` of a CUT build's program** (x86-64): every selected function went through the
producer; the linked program's frame sizes and CSR masks are the selected functions'
(`InstanceOf.frameSize` / `savedCsrMask`). `slots` and `regs` are the premises left (see above). -/
theorem frameCert_of_cut {prog : MachEv.Prog} {fns : List BeamcCore.Mach.mach.PhysMachFunction}
    (acc : ∀ (g : Nat) mf, fns[g]? = some mf → Produced mf)
    (hframe : ∀ g, prog.frameSize g = ((fns[g]?).map (·.frame_size.val)).getD 0)
    (hmask : ∀ g, prog.savedCsrMask g = ((fns[g]?).map (·.saved_csr_mask.val)).getD 0)
    (slots : ∀ g, RootsInFrame MachEv.Arch.x86 prog g)
    (regs : ∀ g p rs, prog.stackRoots g p = some rs → ∀ r, FLoc.reg r ∈ rs →
      r ∈ prog.saved MachEv.Arch.x86 g) :
    FrameCert MachEv.Arch.x86 prog := by
  have one : ∀ g, (prog.frameSize g = 0 ∧ prog.savedCsrMask g = 0) ∨ ∃ mf, Produced mf ∧
      prog.frameSize g = mf.frame_size.val ∧ prog.savedCsrMask g = mf.saved_csr_mask.val := by
    intro g
    rw [hframe g, hmask g]
    cases hg : fns[g]? with
    | none => exact .inl ⟨rfl, rfl⟩
    | some mf => exact .inr ⟨mf, acc g mf hg, rfl, rfl⟩
  have zero : savedCsrs MachEv.Arch.x86.csrs 0 = [] := by
    simp [MachEv.Arch.x86, savedCsrs]
  refine ⟨fun g => ?_, fun g => ?_, fun g h0 => ?_, slots, regs⟩
  · rcases one g with ⟨h, -⟩ | ⟨mf, hp, hf, hm⟩
    · exact .inl h
    · by_cases h0 : mf.frame_size.val = 0
      · exact .inl (hf.trans h0)
      · obtain ⟨a, b⟩ := (frame_of_produced hp).2.1 h0
        refine .inr ⟨?_, by rw [hf]; exact b⟩
        unfold Prog.saved
        rw [hf, hm]
        simpa [MachEv.Arch.x86] using a
  · rcases one g with ⟨h, -⟩ | ⟨mf, hp, hf, -⟩
    · rw [h]
    · rw [hf]; exact (frame_of_produced hp).2.2
  · unfold Prog.saved
    rcases one g with ⟨-, h⟩ | ⟨mf, hp, hf, hm⟩
    · rw [h, zero]
    · rw [hm, (frame_of_produced hp).1 (hf.symm.trans h0), zero]

end BeamcProofs.RouteB.Checker.Callee

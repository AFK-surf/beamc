import BeamcProofs.CertCheck.TailCoh
import BeamcProofs.RouteB.Checker.CalleeFrameCut

/-!
# The saved-CSR premises of `TailCoh.tail_eff` (TAIL-COH; P4)

`tail_eff` asks four facts about the function's saved CSRs: the producer computes a list (`hsv`), the
program's list is that one (`saved`), its save area is in the frame (`room`), and the return register is
not in it (`hret`). All four follow, on x86-64, from the producer's acceptance (`Produced`) and the
program's CSR mask being the selected function's (`ProgIn.mfIn`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.TailSaved

open BeamcCore.CertCheck
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Ssa (bind_eq_ok add1_ok)
open BeamcProofs.CertCheck.SegprodGcInline (x86_csr_val csr_idx aidx_ok)
open BeamcProofs.RouteB.Checker.Callee (Produced frame_of_produced saved_csrs_length)

/-- **`segprod::saved_csrs` lists the registers the mask saves**, in the model's order (x86-64). -/
theorem saved_csrs_val {mf : BeamcCore.Mach.mach.PhysMachFunction} {v : alloc.vec.Vec Std.U32}
    (h : mach_verify.segprod.saved_csrs mf = ok v) :
    v.val.map (·.val) = savedCsrs Arch.x86.csrs mf.saved_csr_mask.val := by
  have post : v.val.map (·.val) =
      ((List.range 3).filter (fun i => mf.saved_csr_mask.val.testBit i)).map
        (fun i => ([3, 5, 12] : List Nat).getD i 0) := by
    unfold mach_verify.segprod.saved_csrs mach_verify.segprod.saved_csrs_loop at h
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun (st : alloc.vec.Vec Std.U32 × Std.Usize) => st.2.val ≤ 3 ∧
        st.1.val.map (·.val) =
          ((List.range st.2.val).filter (fun i => mf.saved_csr_mask.val.testBit i)).map
            (fun i => ([3, 5, 12] : List Nat).getD i 0))
      (fun (r : alloc.vec.Vec Std.U32) => r.val.map (·.val) =
        ((List.range 3).filter (fun i => mf.saved_csr_mask.val.testBit i)).map
          (fun i => ([3, 5, 12] : List Nat).getD i 0))
      ?_ ?_ _ _ ⟨by simp, by simp⟩ h
    · rintro ⟨o, k⟩ ⟨o', k'⟩ ⟨hk, inv⟩ hb
      unfold mach_verify.segprod.saved_csrs_loop.body at hb
      simp only [lift, bind_ok] at hb
      dsimp only at inv hk ⊢
      split at hb
      · rename_i hlt
        have hk3 : k.val < 3 := by
          have : k.val < (Slice.len (Array.to_slice mach.X86_CSR)).val := hlt
          simpa [Slice.len, Array.to_slice, x86_csr_val] using this
        rw [BeamcProofs.X86.shl_one k (by omega)] at hb
        simp only [bind_ok] at hb
        obtain ⟨o1, ho, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
        obtain ⟨rfl, rfl⟩ := hb
        have ek := add1_ok _ _ hk1
        rw [BeamcProofs.X86.bit_test mf.saved_csr_mask k.val (by omega)] at ho
        refine ⟨by omega, ?_⟩
        rw [ek, List.range_succ, List.filter_append, List.map_append, ← inv]
        by_cases hbit : mf.saved_csr_mask.val.testBit k.val = true
        · rw [ite_eq_left hbit] at ho
          obtain ⟨x, hx, ho⟩ := (bind_eq_ok _ _ _).mp ho
          obtain ⟨hi, rfl⟩ := aidx_ok _ _ _ hx
          rw [BeamcProofs.Ssa.push_ok _ _ _ ho]
          have e := csr_idx k.val hi
          simp only [List.map_append, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
            hbit, ite_true, List.getD_eq_getElem?_getD, e, Option.getD_some]
        · rw [ite_eq_right hbit] at ho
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
          simp [Slice.len, Array.to_slice, x86_csr_val] at this
          omega
        rw [inv, hk3]
  rw [post, savedCsrs_x86, x86CsrSaved]
  simp only [show List.range 3 = [0, 1, 2] from rfl, List.filter_cons, List.filter_nil]
  split_ifs <;> rfl

/-- The return register is not a CSR the producer lists (`tail_eff`'s `hret`). -/
theorem ret_not_saved {mf : BeamcCore.Mach.mach.PhysMachFunction} {v : alloc.vec.Vec Std.U32}
    (h : mach_verify.segprod.saved_csrs mf = ok v) : Arch.x86.retReg ∉ v.val.map (·.val) := by
  rw [saved_csrs_val h, savedCsrs_x86, x86CsrSaved]
  split_ifs <;> decide

/-- The save area is in the frame (`tail_eff`'s `room`): a function that saves nothing has no area. -/
theorem room_of_produced {mf : BeamcCore.Mach.mach.PhysMachFunction} (hp : Produced mf)
    {v : alloc.vec.Vec Std.U32} (h : mach_verify.segprod.saved_csrs mf = ok v) :
    8 * v.val.length ≤ mf.frame_size.val := by
  obtain ⟨h0, h1, -⟩ := frame_of_produced hp
  by_cases hf : mf.frame_size.val = 0
  · rw [saved_csrs_length h, h0 hf, savedCsrs_x86]
    simp [x86CsrSaved]
  · rw [saved_csrs_length h]
    exact (h1 hf).1

/-- **The four saved-CSR premises of `tail_eff`** at one list, for a function the producer accepted
in a program with its mask. `hsv` is the producer's own call, which its `frame_exit_writes` made. -/
theorem saved_prems {P : Prog} {g : Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hp : Produced mf) (hmask : P.savedCsrMask g = mf.saved_csr_mask.val)
    {v : alloc.vec.Vec Std.U32} (h : mach_verify.segprod.saved_csrs mf = ok v) :
    P.saved Arch.x86 g = v.val.map (·.val) ∧ 8 * v.val.length ≤ mf.frame_size.val ∧
      Arch.x86.retReg ∉ v.val.map (·.val) := by
  refine ⟨?_, room_of_produced hp h, ret_not_saved h⟩
  rw [saved_csrs_val h]
  unfold Prog.saved
  rw [hmask]

end BeamcProofs.CertCheck.TailSaved

import BeamcCore.Mach.Funs
import BeamcProofs.Opt.EscapeLoop

namespace BeamcProofs.Sim.SsaToMach.MachLowerWitness

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Ssa (bind_eq_ok sidx_ok add1_ok cast_usize)
open BeamcProofs.Opt.Escape (loop_success)

def witnessAt (ws : Slice witness.FuncRegAllocWitness) (id : ssa.FuncId) (pos : Nat) : Prop :=
  ∃ w, ws.val[pos]? = some w ∧ w.func = id

private theorem eq_funcId (a b : ssa.FuncId) :
    ssa.FuncId.Insts.CoreCmpPartialEqFuncId.eq a b = ok (decide (a = b)) := by
  rfl

private theorem first_witness {ws : Slice witness.FuncRegAllocWitness} {id : ssa.FuncId}
    {position : Usize} (run : mach.find_witness_loop0 ws id 0#usize = ok position) :
    position.val ≤ ws.val.length ∧
      (∀ j < position.val, ¬ witnessAt ws id j) ∧
      (position.val < ws.val.length → witnessAt ws id position.val) := by
  unfold mach.find_witness_loop0 at run
  apply loop_success _
    (fun pos : Usize => pos.val ≤ ws.val.length ∧ ∀ j < pos.val, ¬ witnessAt ws id j)
    (fun pos => pos.val ≤ ws.val.length ∧
      (∀ j < pos.val, ¬ witnessAt ws id j) ∧
      (pos.val < ws.val.length → witnessAt ws id pos.val)) _ _ _ _ _ run
  · intro pos next ⟨bounded, earlier⟩ step
    simp only [mach.find_witness_loop0.body] at step
    split at step
    · obtain ⟨w, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, selected⟩ := sidx_ok _ _ _ read
      have found : ws.val[pos.val]? = some w := by
        rw [List.getElem?_eq_getElem inside, ← selected]
      rw [eq_funcId, bind_ok] at step
      by_cases equal : w.func = id
      · simp only [equal, decide_true, ite_true] at step
        cases Result.ok_injective step
      · simp only [equal, decide_false, Bool.false_eq_true, ite_false] at step
        obtain ⟨succ, advance, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        have advanced := add1_ok _ _ advance
        refine ⟨by omega, fun j lt ⟨other, readOther, sameId⟩ => ?_⟩
        by_cases old : j < pos.val
        · exact earlier j old ⟨other, readOther, sameId⟩
        · have same : j = pos.val := by omega
          subst j
          have otherEq := Option.some.inj (found.symm.trans readOther)
          exact equal ((congrArg witness.FuncRegAllocWitness.func otherEq).trans sameId)
    · cases Result.ok_injective step
  · intro pos final ⟨bounded, earlier⟩ step
    simp only [mach.find_witness_loop0.body] at step
    split at step
    · obtain ⟨w, read, step⟩ := (bind_eq_ok _ _ _).mp step
      rw [eq_funcId, bind_ok] at step
      split at step
      · rename_i equal
        cases Result.ok_injective step
        have idEq : w.func = id := of_decide_eq_true equal
        obtain ⟨inside, selected⟩ := sidx_ok _ _ _ read
        refine ⟨bounded, earlier, fun _ => ⟨w, ?_, idEq⟩⟩
        rw [List.getElem?_eq_getElem inside, ← selected]
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      exact ⟨bounded, earlier, fun within => False.elim (outside within)⟩
  · simp

private def scannedWitness (ws : Slice witness.FuncRegAllocWitness) (id : ssa.FuncId) :
    Option Usize → Prop
  | some pos => witnessAt ws id pos.val ∧ ∀ j < pos.val, ¬ witnessAt ws id j
  | none => ∀ j, ¬ witnessAt ws id j

private theorem scanned_result {ws : Slice witness.FuncRegAllocWitness} {id : ssa.FuncId}
    {position : Usize} {out : Option Usize}
    (scan : mach.find_witness_loop0 ws id 0#usize = ok position)
    (returned : (if position < ws.len then ok (some position) else ok none) = ok out) :
    scannedWitness ws id out := by
  obtain ⟨bounded, earlier, found⟩ := first_witness scan
  split at returned
  · rename_i inside
    cases Result.ok_injective returned
    exact ⟨found inside, earlier⟩
  · rename_i outside
    cases Result.ok_injective returned
    intro j matchAt
    obtain ⟨w, hit, equal⟩ := matchAt
    have present := (List.getElem?_eq_some_iff.mp hit).1
    change ¬ position.val < ws.val.length at outside
    exact earlier j (by omega) ⟨w, hit, equal⟩

open Classical in
/-- A successful lookup prefers the witness in the slot equal to the function
ID. If that slot does not match, it returns the first matching slot or none. -/
theorem find_witness_spec {ws : Slice witness.FuncRegAllocWitness} {id : ssa.FuncId}
    {out : Option Usize} (run : mach.find_witness ws id = ok out) :
    if witnessAt ws id id.val then out = some (UScalar.cast .Usize id) else
      scannedWitness ws id out := by
  classical
  simp only [mach.find_witness, lift, bind_ok] at run
  split at run
  · obtain ⟨w, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, selected⟩ := sidx_ok _ _ _ read
    have found : ws.val[id.val]? = some w := by
      rw [← cast_usize id, List.getElem?_eq_getElem inside, ← selected]
    rw [eq_funcId, bind_ok] at run
    by_cases equal : w.func = id
    · simp only [equal, decide_true, ite_true, ite_eq_left (show witnessAt ws id id.val from
        ⟨w, found, equal⟩)] at run ⊢
      exact (Result.ok_injective run).symm
    · have absent : ¬ witnessAt ws id id.val := by
        rintro ⟨other, readOther, matched⟩
        have otherEq := Option.some.inj (found.symm.trans readOther)
        exact equal ((congrArg witness.FuncRegAllocWitness.func otherEq).trans matched)
      simp only [equal, decide_false, Bool.false_eq_true, ite_false] at run
      rw [ite_eq_right absent]
      obtain ⟨pos, scan, returned⟩ := (bind_eq_ok _ _ _).mp run
      exact scanned_result scan returned
  · rename_i outside
    have absent : ¬ witnessAt ws id id.val := by
      rintro ⟨w, found, _⟩
      apply outside
      change (UScalar.cast .Usize id).val < ws.val.length
      simpa only [cast_usize] using (List.getElem?_eq_some_iff.mp found).1
    rw [ite_eq_right absent]
    obtain ⟨pos, scan, returned⟩ := (bind_eq_ok _ _ _).mp run
    exact scanned_result (by
      simpa only [mach.find_witness_loop0, mach.find_witness_loop1,
        mach.find_witness_loop0.body, mach.find_witness_loop1.body] using scan) returned

end BeamcProofs.Sim.SsaToMach.MachLowerWitness

/-
Exact specification of the NIF loader scan in opt::inline::loads_nif.
Dynamic MFA and fun calls can reach the loader, including through erlang:apply/2,3.
-/
import BeamcCore.Opt.Funs

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Inline
open BeamcCore.Opt

/-- Match a static BIF by UTF-8 atom names in the current atom table. -/
def isErlangBif (atoms : Slice String) (modAtom funAtom : Nat) (bifName : Str) : Bool :=
  match atoms.val[modAtom]?, atoms.val[funAtom]? with
  | some m, some f =>
    (beamc_core.utf8Bytes m == (toStr "erlang").val) &&
    (beamc_core.utf8Bytes f == bifName.val)
  | _, _ => false

structure BifTarget where
  modAtom : Nat
  funAtom : Nat
  arity : Nat

def BifTarget.isCallerModSensitive (target : BifTarget) (atoms : Slice String) : Bool :=
  isErlangBif atoms target.modAtom target.funAtom (toStr "load_nif") && decide (target.arity = 2)

def BifTarget.isApply (target : BifTarget) (atoms : Slice String) : Bool :=
  isErlangBif atoms target.modAtom target.funAtom (toStr "apply") &&
    (decide (target.arity = 2) || decide (target.arity = 3))

/-- Value IDs can change during inlining. The resolver kind and static target are stable. -/
inductive CallSite where
  | bif (target : BifTarget)
  | apply
  | closure

def CallSite.mayLoadNif (atoms : Slice String) : CallSite → Bool
  | .bif target => target.isCallerModSensitive atoms || target.isApply atoms
  | .apply | .closure => true

def instrCallSite : ssa.SsaInstr → Option CallSite
  | .CallBif _ m f args _ => some (.bif ⟨m.val, f.val, args.val.length⟩)
  | .CallApply .. => some .apply
  | .CallFun .. => some .closure
  | _ => none

def termCallSite : ssa.SsaTerm → Option CallSite
  | .TailCallBif m f args => some (.bif ⟨m.val, f.val, args.val.length⟩)
  | .TailCallApply .. => some .apply
  | .TailCallFun .. => some .closure
  | _ => none

def instrLoadsNif (atoms : Slice String) (i : ssa.SsaInstr) : Bool :=
  ((instrCallSite i).map (CallSite.mayLoadNif atoms)).getD false

def termLoadsNif (atoms : Slice String) (t : ssa.SsaTerm) : Bool :=
  ((termCallSite t).map (CallSite.mayLoadNif atoms)).getD false

def blockLoadsNif (atoms : Slice String) (b : ssa.SsaBlock) : Bool :=
  termLoadsNif atoms b.term || b.instrs.val.any (instrLoadsNif atoms)

/-- Existence of an ordinary or tail call that may execute the loader in this module. -/
def HasLoadNif (atoms : Slice String) (fn : ssa.SsaFunction) : Prop :=
  ∃ b ∈ fn.blocks.val, termLoadsNif atoms b.term = true ∨
    ∃ i ∈ b.instrs.val, instrLoadsNif atoms i = true

theorem blocks_any_iff (atoms : Slice String) (fn : ssa.SsaFunction) :
    fn.blocks.val.any (blockLoadsNif atoms) = true ↔ HasLoadNif atoms fn := by
  simp only [List.any_eq_true, blockLoadsNif, Bool.or_eq_true, HasLoadNif]

/-- A terminating simulation of an executable loop against its logical answer.
On a continuation, the answer is unchanged and the remaining entry count decreases. -/
private theorem scan_loop {α : Type} (body : α → Result (ControlFlow α Bool))
    (remaining : α → Nat) (answer : α → Bool)
    (advance : ∀ x, body x = ok (done (answer x)) ∨
      ∃ y, body x = ok (cont y) ∧ remaining y < remaining x ∧ answer y = answer x)
    (x : α) : loop body x = ok (answer x) := by
  induction h : remaining x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [loop.eq_1]
    rcases advance x with hd | ⟨y, hc, hy, ha⟩
    · rw [hd]
      simp only [bind_ok]
    · rw [hc]
      simp only [bind_ok]
      exact (ih (remaining y) (h ▸ hy) y rfl).trans (congrArg ok ha)

private theorem vector_index {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  simp [alloc.vec.Vec.index_usize, List.getElem?_eq_getElem hi]

private theorem vec_succ {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have hone : (1#usize).val = 1 := by scalar_tac
  have hp := UScalar.add_spec (x := i) (y := 1#usize) (by
    have hb := v.property
    rw [hone, UScalar.max_USize_eq]
    exact Nat.le_trans (Nat.succ_le_of_lt hi) hb)
  generalize i + 1#usize = out at hp ⊢
  cases out with
  | ret j => exact ⟨j, rfl, hone ▸ (WP.spec_ok j).mp hp⟩
  | vis e k => simp at hp
  | div => simp at hp

private theorem remaining_any_step {α : Type} (xs : List α) (p : α → Bool) (i : Nat)
    (hi : i < xs.length) :
    (xs.drop i).any p = (p xs[i] || (xs.drop (i + 1)).any p) := by
  rw [List.drop_eq_getElem_cons hi]
  rfl

private theorem bif_may_load_nif_eq (atoms : Slice String) (m f : Std.U32) (arity : Std.Usize) :
    opt.inline.bif_may_load_nif atoms m f arity =
      ok (CallSite.mayLoadNif atoms (.bif ⟨m.val, f.val, arity.val⟩)) := by
  have ha2 : (arity = 2#usize) ↔ arity.val = 2 := by
    constructor
    · rintro rfl
      rfl
    · intro h
      exact UScalar.eq_of_val_eq h
  have ha3 : (arity = 3#usize) ↔ arity.val = 3 := by
    constructor
    · rintro rfl
      rfl
    · intro h
      exact UScalar.eq_of_val_eq h
  have hcast (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by simp
  simp only [opt.inline.bif_may_load_nif, lift, bind_ok, core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, hcast, CallSite.mayLoadNif,
    BifTarget.isCallerModSensitive, BifTarget.isApply, isErlangBif]
  cases hm : atoms.val[m.val]? with
  | none => rfl
  | some modName =>
    cases hf : atoms.val[f.val]? with
    | none => rfl
    | some funName =>
      simp only [BeamcCore.Opt.alloc.string.String.Insts.CoreCmpPartialEqStr.eq,
        _root_.alloc.string.String.Insts.CoreCmpPartialEqStr.eq, bind_ok, ha2, ha3]
      cases hmName : (beamc_core.utf8Bytes modName == (toStr "erlang").val) <;>
        cases hfNif : (beamc_core.utf8Bytes funName == (toStr "load_nif").val) <;>
        cases hfApply : (beamc_core.utf8Bytes funName == (toStr "apply").val) <;>
        by_cases hTwo : arity.val = 2 <;> by_cases hThree : arity.val = 3 <;> simp_all

private theorem instr_loads_nif_eq (i : ssa.SsaInstr) (atoms : Slice String) :
    opt.inline.instr_loads_nif i atoms = ok (instrLoadsNif atoms i) := by
  cases i <;> try rfl
  case CallBif dst m f args exc =>
    simpa only [opt.inline.instr_loads_nif, instrLoadsNif, instrCallSite, Option.map_some,
      Option.getD_some, alloc.vec.Vec.len_val] using
      bif_may_load_nif_eq atoms m f (alloc.vec.Vec.len args)

private theorem term_loads_nif_eq (t : ssa.SsaTerm) (atoms : Slice String) :
    opt.inline.term_loads_nif t atoms = ok (termLoadsNif atoms t) := by
  cases t <;> try rfl
  case TailCallBif m f args =>
    simpa only [opt.inline.term_loads_nif, termLoadsNif, termCallSite, Option.map_some,
      Option.getD_some, alloc.vec.Vec.len_val] using
      bif_may_load_nif_eq atoms m f (alloc.vec.Vec.len args)

private def scanBody {α : Type} (v : alloc.vec.Vec α) (test : α → Result Bool)
    (state : Bool × Std.Usize) : Result (ControlFlow (Bool × Std.Usize) Bool) := do
  if state.2 < alloc.vec.Vec.len v then
    if state.1 then ok (done state.1)
    else
      let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v state.2
      let found ← test x
      let i ← state.2 + 1#usize
      ok (cont (found, i))
  else ok (done state.1)

private theorem scan_vec {α : Type} (v : alloc.vec.Vec α) (test : α → Result Bool)
    (p : α → Bool) (htest : ∀ a, test a = ok (p a)) (found : Bool) (i : Std.Usize) :
    loop (scanBody v test) (found, i) =
      ok (found || (v.val.drop i.val).any p) := by
  apply scan_loop (scanBody v test) (fun s => v.val.length - s.2.val)
    (fun s => s.1 || (v.val.drop s.2.val).any p) _
  rintro ⟨seen, index⟩
  cases seen with
  | true =>
    left
    simp [scanBody]
  | false =>
    by_cases hlt : index < alloc.vec.Vec.len v
    · have hi : index.val < v.val.length := by simpa using hlt
      obtain ⟨next, hadd, hnext⟩ := vec_succ v index hi
      right
      refine ⟨(p v.val[index.val], next), ?_, ?_, ?_⟩
      · simp only [scanBody, hlt, ↓reduceIte, Bool.false_eq_true, vector_index v index hi,
          bind_ok, htest, hadd]
      · change v.val.length - next.val < v.val.length - index.val
        omega
      · simp only [hnext, Bool.false_or]
        exact (remaining_any_step v.val p index.val hi).symm
    · have hdone : v.val.length ≤ index.val := by simpa using hlt
      left
      simp [scanBody, Nat.not_lt.mpr hdone, List.drop_eq_nil_of_le hdone]

private theorem block_loads_nif_eq (b : ssa.SsaBlock) (atoms : Slice String) :
    opt.inline.block_loads_nif b atoms = ok (blockLoadsNif atoms b) := by
  simp only [opt.inline.block_loads_nif, term_loads_nif_eq, bind_ok]
  change loop (scanBody b.instrs (fun i => opt.inline.instr_loads_nif i atoms))
    (termLoadsNif atoms b.term, 0#usize) = _
  simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, blockLoadsNif] using
    scan_vec b.instrs (fun i => opt.inline.instr_loads_nif i atoms) (instrLoadsNif atoms)
      (fun i => instr_loads_nif_eq i atoms) (termLoadsNif atoms b.term) 0#usize

/-- The extraction terminates and agrees with a structural scan of all blocks. -/
theorem loads_nif_eq (atoms : Slice String) (f : ssa.SsaFunction) :
    opt.inline.loads_nif f atoms = ok (f.blocks.val.any (blockLoadsNif atoms)) := by
  change loop (scanBody f.blocks (fun b => opt.inline.block_loads_nif b atoms)) (false, 0#usize) = _
  simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, Bool.false_or] using
    scan_vec f.blocks (fun b => opt.inline.block_loads_nif b atoms) (blockLoadsNif atoms)
      (fun b => block_loads_nif_eq b atoms) false 0#usize

theorem loads_nif_true_iff (atoms : Slice String) (f : ssa.SsaFunction) :
    opt.inline.loads_nif f atoms = ok true ↔ HasLoadNif atoms f := by
  rw [loads_nif_eq, ← blocks_any_iff]
  simp

theorem loads_nif_false_iff (atoms : Slice String) (f : ssa.SsaFunction) :
    opt.inline.loads_nif f atoms = ok false ↔ ¬ HasLoadNif atoms f := by
  rw [loads_nif_eq, ← blocks_any_iff]
  cases f.blocks.val.any (blockLoadsNif atoms) <;> simp

end BeamcProofs.Opt.Inline

/-
L1 (stage 101, Route B): the reference translation reads its link only through the literal,
closure and export tables and the headers of resolved callees.

Two links that agree on those tables and resolve every callee to the same PC with a function of the
same header translate every function alike.
-/
import Batteries.Tactic.OpenPrivate
import BeamcProofs.Opt.Extracted.CoreToFullSsa

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.LinkCongr

open Aeneas Aeneas.Std BeamcCore.Opt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal

open private directCall operation from BeamcProofs.Opt.Extracted.CoreToFullSsa

/-- The parts of a function a call to it reads. -/
def SameHeader (g g' : ssa.SsaFunction) : Prop :=
  g'.param_types = g.param_types ∧ g'.ret_types = g.ret_types ∧ g'.conv = g.conv ∧
    g'.mod_atom = g.mod_atom ∧ g'.fun_atom = g.fun_atom

structure LinkAgree (l1 l2 : Link) : Prop where
  exportId : l2.exportId = l1.exportId
  funs : l2.funs = l1.funs
  literal : l2.literal = l1.literal
  none_iff : ∀ id, l2.callee id = none ↔ l1.callee id = none
  some : ∀ id g pc, l1.callee id = some (g, pc) → ∃ g', l2.callee id = some (g', pc) ∧ SameHeader g g'
  /-- Both links key closures alike (`Link.funIndex`, read by `MakeFun`'s `closureKey`). -/
  funIndex : l2.funIndex = l1.funIndex := by rfl

theorem directCall_congr {l1 l2 : Link} (a : LinkAgree l1 l2) (caller : Nat) (entry : List ssa.ValId)
    (id : ssa.FuncId) (args : List ssa.ValId) (mode : FullMachine.CallMode) :
    directCall caller entry l2 id args mode = directCall caller entry l1 id args mode := by
  cases h1 : l1.callee id with
  | none =>
    have h2 := (a.none_iff id).mpr h1
    simp [directCall, h1, h2]
  | some p =>
    obtain ⟨g, pc⟩ := p
    obtain ⟨g', h2, ph, rt, cv, md, fa⟩ := a.some id g pc h1
    simp [directCall, h1, h2, ph, rt, cv, md, fa, a.exportId]

theorem instr_link_congr {l1 l2 : Link} (a : LinkAgree l1 l2) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (i : ssa.SsaInstr) :
    instr f base entry i l2 = instr f base entry i l1 := by
  cases i
  case ConstLiteral dst v => simp only [instr, a.literal]
  case CallDirect dsts id args fl =>
    cases fl
    · simp only [instr]; rw [directCall_congr a]
    · rfl
  case MakeFun dst id free =>
    cases h1 : l1.callee id with
    | none =>
      have h2 := (a.none_iff id).mpr h1
      simp [instr, h1, h2]
    | some p =>
      obtain ⟨g, pc⟩ := p
      obtain ⟨g', h2, ph, rt, cv, md, fa⟩ := a.some id g pc h1
      simp [instr, h1, h2, md, a.funs, Link.closureKey, a.funIndex]
  all_goals first | rfl | (simp only [instr]; done) | (rename_i fl; cases fl <;> rfl)

theorem term_link_congr {l1 l2 : Link} (a : LinkAgree l1 l2) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (localEntry : ssa.FuncId → Option Nat) (t : ssa.SsaTerm) :
    term f base entry localEntry t l2 = term f base entry localEntry t l1 := by
  cases t
  case TailCallDirect callee args =>
    cases h1 : l1.callee callee with
    | none =>
      have h2 := (a.none_iff callee).mpr h1
      simp [term, h1, h2]
    | some p =>
      obtain ⟨g, pc⟩ := p
      obtain ⟨g', h2, -⟩ := a.some callee g pc h1
      simp only [term, h1, h2]
      exact directCall_congr a _ _ _ _ _
  all_goals rfl

theorem block_link_congr {l1 l2 : Link} (a : LinkAgree l1 l2) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (localEntry : ssa.FuncId → Option Nat) (b : ssa.SsaBlock) :
    block f base entry localEntry b l2 = block f base entry localEntry b l1 := by
  simp only [block, instr_link_congr a, term_link_congr a]

theorem function_link_congr {l1 l2 : Link} (a : LinkAgree l1 l2) (f : ssa.SsaFunction) (base : Nat)
    (localEntry : ssa.FuncId → Option Nat) :
    function f base localEntry l2 = function f base localEntry l1 := by
  simp only [function, block_link_congr a]

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.LinkCongr

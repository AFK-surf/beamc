import BeamcProofs.Opt.FullPassSound.Licm.ReferenceEdges
import BeamcProofs.Opt.FullPassSound.Licm.Retarget

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Gvn (ReferenceLinkRelocation referenceContinuation mapInstructionExits referenceTypeReads
  rewriteInstructionExits)
open Extracted.CoreToFullSsa (Link instr term blockPc edge operand)
open BeamcProofs.Ssa (edgeOf termTargets)

/-- Normal and failure edges both consult the target block's actual arity.
A redirected block can use different binders of exactly the same length. -/
def KeepsEdgeArity (f g : ssa.SsaFunction) (move : ssa.BlockId → ssa.BlockId) : Prop :=
  ∀ dest row, f.blocks.val[dest.val]? = some row →
    ∃ next, g.blocks.val[(move dest).val]? = some next ∧
      next.params.val.length = row.params.val.length

theorem KeepsEdgeArity.normal {f g : ssa.SsaFunction} {move : ssa.BlockId → ssa.BlockId}
    (arity : KeepsEdgeArity f g move) {base newBase : Nat}
    {entry : List ssa.ValId} {dest : ssa.BlockId} {args : List ssa.ValId} {old : Edge}
    (ran : edge f base entry dest args = some old) :
    ∃ target, edge g newBase entry (move dest) args = some target := by
  obtain ⟨row, found, width, _⟩ := reference_edge_exists ran
  obtain ⟨next, after, same⟩ := arity dest row found
  exact ⟨_, reference_edge_at after (same.trans width)⟩

def continuationPc (f : ssa.SsaFunction) (base : Nat) (move : ssa.BlockId → ssa.BlockId)
    (instruction : ssa.SsaInstr) (oldPc : Nat) : Nat :=
  match edgeOf instruction with
  | none => oldPc
  | some dest => blockPc f base (move dest).val

private theorem KeepsEdgeArity.continuation {f g : ssa.SsaFunction} {move : ssa.BlockId → ssa.BlockId}
    (arity : KeepsEdgeArity f g move) {base newBase : Nat}
    {instruction : ssa.SsaInstr} {before : Option Nat}
    (successful : referenceContinuation f base (edgeOf instruction) = some before) :
    referenceContinuation g newBase ((edgeOf instruction).map move) =
      some (before.map (continuationPc g newBase move instruction)) := by
  cases dest : edgeOf instruction with
  | none =>
    rw [dest] at successful
    cases Option.some.inj successful
    rfl
  | some target =>
    rw [dest] at successful
    obtain ⟨old, found, empty, pc⟩ := reference_continuation_exists successful
    obtain ⟨new, atNew, width⟩ := arity target old found
    have noParams : new.params.val = [] :=
      List.length_eq_zero_iff.mp (by rw [width, empty, List.length_nil])
    cases pc
    rw [Option.map_some, reference_continuation_at atNew noParams]
    simp only [Option.map_some, continuationPc, dest]

/-- Retargeting a reference instruction preserves its operation and replaces
only the actual failure continuation, if present. -/
theorem lower_motion_instruction {f g : ssa.SsaFunction} {base newBase : Nat}
    {layout : PcLayout} {link newLink : Link} (placement : ReferenceLinkRelocation layout f g link newLink)
    {entry : List ssa.ValId} {instruction : ssa.SsaInstr} {move : ssa.BlockId → ssa.BlockId}
    (arity : KeepsEdgeArity f g move)
    (types : ∀ id ∈ referenceTypeReads instruction, g.val_types.val[id.val]? = f.val_types.val[id.val]?)
    {before : Block} (source : instr f base entry instruction link = some before) :
    instr g newBase entry (mapInstructionExits move instruction) newLink =
      some (rewriteInstructionExits (layout f.mod_atom.val) (continuationPc g newBase move instruction) before) := by
  obtain ⟨exit, known⟩ := Gvn.successful_instruction_continuation source
  have relocated := placement.instructionWithExits entry instruction move
    (continuationPc g newBase move instruction) types (by
      rw [known, Option.map_some]
      exact arity.continuation known)
  rw [source, Option.map_some] at relocated
  exact relocated

def mapNormalExits (move : ssa.BlockId → ssa.BlockId) : ssa.SsaTerm → ssa.SsaTerm
  | .Jump dest args => .Jump (move dest) args
  | .Branch cond yes ys no ns => .Branch cond (move yes) ys (move no) ns
  | term => term

theorem normal_exits_id (t : ssa.SsaTerm) : mapNormalExits id t = t := by cases t <;> rfl

theorem normal_exits_redirect (h ph : ssa.BlockId) (t : ssa.SsaTerm) :
    mapNormalExits (replaceDestination h ph) t = retargetTerm h ph t := by cases t <;> rfl

theorem instructions_redirect (h ph : ssa.BlockId) (i : ssa.SsaInstr) :
    mapInstructionExits (replaceDestination h ph) i = retargetInstruction h ph i := by cases i <;> rfl

theorem instructions_id (i : ssa.SsaInstr) : mapInstructionExits id i = i := by
  cases i <;> simp [mapInstructionExits]

private theorem option_bind_result {α β : Type} {lookup : Option α} {cont : α → Option β} {result : β}
    (ready : (do let x ← lookup; cont x : Option β) = some result) :
    ∃ x, lookup = some x ∧ cont x = some result := by
  cases lookup with
  | none => cases ready
  | some x => exact ⟨x, rfl, ready⟩

theorem lower_motion_terminator {f g : ssa.SsaFunction} {base newBase : Nat}
    {layout : PcLayout} {link newLink : Link} (placement : ReferenceLinkRelocation layout f g link newLink)
    {entry : List ssa.ValId} {before : ssa.SsaTerm} {move : ssa.BlockId → ssa.BlockId}
    (arity : KeepsEdgeArity f g move)
    {old : Term} (source : term f base entry (fun _ => none) before link = some old) :
    ∃ t, term g newBase entry (fun _ => none) (mapNormalExits move before) newLink = some t := by
  have other {t : ssa.SsaTerm} {compiled : Term} (leaves : termTargets t = [])
      (known : term f base entry (fun _ => none) t link = some compiled) :
      ∃ result, term g newBase entry (fun _ => none) t newLink = some result := by
    have translated := placement.exit (base := base) (relocated := newBase) entry t leaves
    rw [known, Option.map_some, Option.map_some] at translated
    cases found : term g newBase entry (fun _ => none) t newLink with
    | none => rw [found] at translated; cases translated
    | some next => exact ⟨next, rfl⟩
  cases before
  case Jump dest args =>
    obtain ⟨original, found, _⟩ := option_bind_result source
    obtain ⟨new, relocated⟩ := arity.normal (newBase := newBase) found
    exact ⟨.condBr (.constant (.bool true)) new new, by
      simp only [mapNormalExits, term, relocated]; rfl⟩
  case Branch cond y ys n ns =>
    obtain ⟨yes, foundYes, rest⟩ := option_bind_result source
    obtain ⟨no, foundNo, _⟩ := option_bind_result rest
    obtain ⟨y', movedYes⟩ := arity.normal (newBase := newBase) foundYes
    obtain ⟨n', movedNo⟩ := arity.normal (newBase := newBase) foundNo
    exact ⟨.condBr (operand entry cond) y' n', by
      simp only [mapNormalExits, term, movedYes]
      change (do let no ← edge g newBase entry (move n) ns.val
                 some (Term.condBr (operand entry cond) y' no)) = _
      rw [movedNo]
      rfl⟩
  case Switch => cases source
  all_goals exact other rfl source

end BeamcProofs.Opt.FullPassSound.Licm

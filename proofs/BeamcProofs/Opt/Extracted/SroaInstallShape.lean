import BeamcProofs.Opt.Extracted.SroaInstallBody
import BeamcProofs.Opt.Extracted.CoreToFullSsaInstructionRelocation
/-
  Shapes of lowered blocks that the install lockstep relies on.

  An instruction lowers to a primitive, a reduction check or a non-tail
  call, never to a conditional, a return or a tail call
  (`instruction_control`). A terminator of the original other than a
  return lowers to a conditional or, for `Unreachable`, to a return of the
  missing register 0 (`retained_terminator`). Successors of a block stay in
  its function's code (`successor_inside`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.SroaLock (callMode callTarget edges)

/-- **An instruction lowers to a primitive, a reduction check or a non-tail
call.** -/
theorem instruction_control {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {ins : ssa.SsaInstr} {link : CoreToFullSsa.Link} {term : Term}
    (lowered : CoreToFullSsa.instr f base entry ins link = some (.control term)) :
    edges term = [] ∧ (∀ operand, term ≠ .ret operand) ∧ (∀ operands, term ≠ .retMany operands) ∧
      callMode term ≠ some .tail := by
  rcases CoreToFullSsa.instr_relocate_info (Rel := fun _ _ _ _ => True) lowered lowered (fun _ => rfl)
      (fun id fS pcS found => ⟨fS, pcS, found, rfl, rfl, rfl, rfl, rfl, fun _ => trivial⟩) (fun _ _ _ => rfl)
      (fun m idx feS found => ⟨feS, found, rfl⟩) with
    ⟨_, _, same, _⟩ | ⟨cost, same, _⟩ | ⟨sp, _, reps, args, mode, same, _, notTail, _⟩ |
      ⟨m, n, args, mode, same, _, notTail, _⟩ | ⟨fv, args, mode, same, _, notTail, _⟩ |
      ⟨mv, fv, args, mode, same, _, notTail, _⟩
  · cases same
  · cases same
    exact ⟨rfl, by simp, by simp, by simp [callMode]⟩
  · cases reps <;> cases same <;> exact ⟨rfl, by simp, by simp, by simpa [callMode] using notTail⟩
  · cases same
    exact ⟨rfl, by simp, by simp, by simpa [callMode] using notTail⟩
  · cases same
    exact ⟨rfl, by simp, by simp, by simpa [callMode] using notTail⟩
  · cases same
    exact ⟨rfl, by simp, by simp, by simpa [callMode] using notTail⟩

/-- **A terminator other than a return lowers to a conditional, or to a
return of the missing register 0.** -/
theorem retained_terminator {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {resolve : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link} {source : ssa.SsaTerm} {term : Term}
    (retained : opt.sroa.return_value source = ok (true, none))
    (lowered : CoreToFullSsa.term f base entry resolve source link = some term) :
    term = .ret (.param 0) ∨ ∃ c yes no, term = .condBr c yes no := by
  cases source
  all_goals simp only [opt.sroa.return_value] at retained
  all_goals simp only [CoreToFullSsa.term] at lowered
  all_goals try cases lowered
  case Return values =>
    split at retained
    · obtain ⟨_, _, same⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp retained
      simp at same
    · simp at retained
  case Jump dst args =>
    right
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at lowered
    obtain ⟨e, _, rfl⟩ := lowered
    exact ⟨_, _, _, rfl⟩
  case Branch c yes ys no ns =>
    right
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at lowered
    obtain ⟨y, _, n, _, rfl⟩ := lowered
    exact ⟨_, _, _, rfl⟩
  all_goals simp_all

/-- **Successors of a block stay in its function's code.** -/
theorem successor_inside {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {pc : Nat}
    (inside : base ≤ pc ∧ pc < base + code.compiled.size) {block : Block}
    (read : (program.blocks f.mod_atom.val)[pc]? = some block) {next : Nat} {writes : List Nat}
    (member : (next, writes) ∈ referenceSuccessors pc block) :
    base ≤ next ∧ next < base + code.compiled.size := by
  apply code.closed.successor inside
  change (next, writes) ∈ (match (program.blocks f.mod_atom.val)[pc]? with
    | none => []
    | some (.prim body) => primitiveSuccessors pc [] body
    | some (.control term) => controlSuccessors pc [] term
    | some (.ext body) => extSuccessors pc [] body)
  rw [read]
  cases block <;> exact member

/-- A primitive, a resuming call or a reduction check continues at the next PC. -/
theorem next_successor {pc : Nat} {block : Block}
    (resuming : (∃ body, block = .prim body) ∨
      (∃ term, block = .control term ∧
        ((∃ mode, callMode term = some mode ∧ mode ≠ .tail) ∨ (∃ cost, term = .checkReductions cost)))) :
    ∃ writes, (pc + 1, writes) ∈ referenceSuccessors pc block := by
  rcases resuming with ⟨body, rfl⟩ | ⟨term, rfl, ⟨mode, called, notTail⟩ | ⟨cost, rfl⟩⟩
  · exact ⟨body.replacements, List.mem_cons_self⟩
  · cases term <;> simp only [callMode, Option.some.injEq, reduceCtorEq] at called
    all_goals subst called
    all_goals rename_i mode'
    all_goals cases mode' with
      | tail => exact absurd rfl notTail
      | keep dst => exact ⟨[dst], List.mem_cons_self⟩
      | keepMany dsts => exact ⟨dsts, List.mem_cons_self⟩
  · exact ⟨[], List.mem_cons_self⟩

theorem exit_successor {pc fb : Nat} {body : PrimBlock} (failure : body.failBlock = some fb) :
    (fb, []) ∈ referenceSuccessors pc (.prim body) := by
  show (fb, []) ∈ primitiveSuccessors pc [] body
  simp [primitiveSuccessors, failure]

theorem edge_successor {pc : Nat} {term : Term} {e : Edge} (member : e ∈ edges term) :
    ∃ writes, (e.target, writes) ∈ referenceSuccessors pc (.control term) := by
  cases term <;> simp only [edges, List.not_mem_nil] at member
  rename_i c yes no
  rcases List.mem_pair.mp member with rfl | rfl
  · exact ⟨e.arguments.map Prod.fst, by simp [referenceSuccessors, controlSuccessors]⟩
  · exact ⟨e.arguments.map Prod.fst, by simp [referenceSuccessors, controlSuccessors]⟩

end BeamcProofs.Opt.Extracted.Sroa

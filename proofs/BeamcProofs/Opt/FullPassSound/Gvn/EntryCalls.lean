import BeamcProofs.Opt.FullPassSound.Gvn.EntryMachine
import BeamcProofs.Opt.FullPassSound.Gvn.DefinedReads
import BeamcProofs.Opt.Extracted.CoreToFullSsaModuleLayout
/-
  Static facts of the reference lowering about function entries.

  Functions occupy disjoint PC intervals of their module, each starting at
  its base, so a base inside a placed function is that function's own. A
  lowered direct or worker call names a callee whose parameter count is the
  number of arguments, and a verified function has as many entry parameters
  as parameter types, all distinct.
-/

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (blockPc slot)
open Extracted.CoreToFullSsa.Internal (placeFunctions moduleLayout findEntry)

local elab "bridgeHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

open Lean Elab Tactic in
local elab "unfoldBridge" helper:ident h:ident : tactic => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let decl := mkIdent (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))
  evalTactic (← `(tactic| simp only [$decl:ident] at $h:ident))

/-- The number of entry parameters of a function. -/
def entryArity (f : ssa.SsaFunction) : Nat :=
  (f.blocks.val.head?.map (·.params.val.length)).getD 0

section Layout

theorem placeFunctions_owner {fs : List ssa.SsaFunction} {start : Nat} {g f : ssa.SsaFunction}
    {bg b : Nat} (atG : (g, bg) ∈ placeFunctions fs start) (atF : (f, b) ∈ placeFunctions fs start)
    (nonempty : f.blocks.val ≠ []) (low : bg ≤ b) (high : b < blockPc g bg g.blocks.val.length) :
    g = f ∧ bg = b := by
  induction fs generalizing start with
  | nil => cases atG
  | cons x rest ih =>
    change (g, bg) ∈ (x, start) :: placeFunctions rest (blockPc x start x.blocks.val.length) at atG
    change (f, b) ∈ (x, start) :: placeFunctions rest (blockPc x start x.blocks.val.length) at atF
    rcases List.mem_cons.mp atG with sameG | laterG <;> rcases List.mem_cons.mp atF with sameF | laterF
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj sameG
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj sameF
      exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj sameG
      have := (Extracted.CoreToFullSsa.placeFunctions_mem_bounds laterF).1
      omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj sameF
      have later := (Extracted.CoreToFullSsa.placeFunctions_mem_bounds laterG).1
      have wide := blockPc_gap' f b (row := 0) (row' := f.blocks.val.length)
        (List.length_pos_iff.mpr nonempty) (Nat.le_refl _)
      have start : blockPc f b 0 = b := by simp [blockPc]
      omega
    · exact ih laterG laterF

theorem layout_member {core : ssa.SsaProgram} {m : Nat} {g : ssa.SsaFunction} {b : Nat}
    (located : (g, b) ∈ moduleLayout core m) : g ∈ core.functions.val ∧ g.mod_atom.val = m := by
  change (g, b) ∈ placeFunctions (core.functions.val.filter (fun f => f.mod_atom.val == m)) 0 at located
  have member := List.mem_filter.mp (Extracted.CoreToFullSsa.placeFunctions_fst_mem located)
  exact ⟨member.1, beq_iff_eq.mp member.2⟩

theorem layout_nonempty {core : ssa.SsaProgram} {external : Exports} {program : Program}
    (lowered : Extracted.CoreToFullSsa.program core external = some program) {m : Nat}
    {g : ssa.SsaFunction} {b : Nat} (located : (g, b) ∈ moduleLayout core m) : g.blocks.val ≠ [] := by
  obtain ⟨member, moduleG⟩ := layout_member located
  subst moduleG
  obtain ⟨code, _⟩ := linked_reference_function_at lowered member located
  intro empty
  have entry := code.entryRead
  rw [empty] at entry
  cases entry

/-- Two functions placed at the same base of a module are the same. -/
theorem layout_same_base {core : ssa.SsaProgram} {external : Exports} {program : Program}
    (lowered : Extracted.CoreToFullSsa.program core external = some program) {m : Nat}
    {g f : ssa.SsaFunction} {b : Nat} (atG : (g, b) ∈ moduleLayout core m) (atF : (f, b) ∈ moduleLayout core m) :
    g = f := by
  have wide := blockPc_gap' g b (row := 0) (row' := g.blocks.val.length)
    (List.length_pos_iff.mpr (layout_nonempty lowered atG)) (Nat.le_refl _)
  have start : blockPc g b 0 = b := by simp [blockPc]
  exact (placeFunctions_owner atG atF (layout_nonempty lowered atF) (Nat.le_refl _) (by omega)).1

end Layout

section Header

private theorem checked_header {f : ssa.SsaFunction} (header : ssa.verify.check_header f = ok 0#u8) :
    ∃ entry, f.blocks.val.head? = some entry ∧ entry.params.val.length = f.param_types.val.length := by
  unfold ssa.verify.check_header at header
  rw [BeamcProofs.Ssa.bind_eq_ok] at header
  obtain ⟨empty, isEmpty, header⟩ := header
  split at header
  · simp [ssa.verify.VERIFY_NO_BLOCKS] at header
  · rw [BeamcProofs.Ssa.bind_eq_ok] at header
    obtain ⟨e, loop, header⟩ := header
    split at header
    · rename_i failed
      exact (BeamcProofs.Ssa.ne_ok_false failed (by simpa using header)).elim
    · rw [BeamcProofs.Ssa.bind_eq_ok] at header
      obtain ⟨sb, indexed, header⟩ := header
      simp only [lift, bind_ok] at header
      split at header
      · simp [ssa.verify.VERIFY_ENTRY_ARITY] at header
      · rename_i first
        split at header
        · simp [ssa.verify.VERIFY_ENTRY_ARITY] at header
        · rename_i second
          simp at first second indexed
          refine ⟨sb, ?_, by omega⟩
          unfold alloc.vec.Vec.index_usize at indexed
          split at indexed
          · simp at indexed
          · rename_i found
            simp only [ok.injEq] at indexed
            subst indexed
            rw [List.head?_eq_getElem?]
            simpa using found

/-- A verified function has as many entry parameters as parameter types. -/
theorem verified_entry {f : ssa.SsaFunction} (accepted : ssa.verify.verify_code f = ok 0#u8) :
    ∃ entry, f.blocks.val.head? = some entry ∧ entry.params.val.length = f.param_types.val.length := by
  unfold ssa.verify.verify_code at accepted
  rw [BeamcProofs.Ssa.bind_eq_ok] at accepted
  obtain ⟨e, header, accepted⟩ := accepted
  split at accepted
  · rename_i failed
    exact (BeamcProofs.Ssa.ne_ok_false failed (by simpa using accepted)).elim
  · rename_i passed
    rw [BeamcProofs.Ssa.c_ok] at passed
    have zero : e = 0#u8 := UScalar.eq_of_val_eq (by simpa using passed)
    subst zero
    exact checked_header header

theorem verified_entry_arity {f : ssa.SsaFunction} (accepted : ssa.verify.verify_code f = ok 0#u8) :
    entryArity f = f.param_types.val.length := by
  obtain ⟨entry, head, count⟩ := verified_entry accepted
  simp [entryArity, head, count]

/-- The entry parameters of a verified function are distinct, so each has
its own index as its register. -/
theorem verified_entry_nodup {f : ssa.SsaFunction} (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32) {entry : ssa.SsaBlock}
    (head : f.blocks.val.head? = some entry) : entry.params.val.Nodup := by
  have unique := verified_unique_destinations accepted fits
  cases blocks : f.blocks.val with
  | nil => rw [blocks] at head; cases head
  | cons first rest =>
    rw [blocks] at head unique
    cases Option.some.inj head
    simp only [List.flatMap_cons, verifierBlockDefinitions] at unique
    exact (List.nodup_append.mp (List.nodup_append.mp unique).1).1

theorem verified_entry_slot {f : ssa.SsaFunction} (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32) {entry : ssa.SsaBlock}
    (head : f.blocks.val.head? = some entry) {k : Nat} (below : k < entry.params.val.length) :
    slot entry.params.val (entry.params.val[k]'below) = k := by
  have distinct := verified_entry_nodup accepted fits head
  have found : entry.params.val.idxOf? (entry.params.val[k]'below) = some k := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨below, rfl, fun j earlier same => ?_⟩
    have := (List.Nodup.getElem_inj_iff distinct).mp same
    omega
  simp [slot, found]

end Header

section Calls

/-- A direct or worker call names, through the linker, a callee in the
current module whose parameter count is the number of arguments. -/
def DirectArity (core : ssa.SsaProgram) (m : Nat) : Block → Prop
  | .control (.callDirect target args _) | .control (.callWorker target _ args _) =>
    ∃ id callee, (Extracted.CoreToFullSsa.programLink core).callee id = some (callee, target) ∧
      callee.mod_atom.val = m ∧ callee.param_types.val.length = args.length
  | _ => True

private theorem option_bound {α β : Type} {p : Option α} {next : α → Option β} {result : β} :
    (do let value ← p; next value : Option β) = some result ↔
      ∃ value, p = some value ∧ next value = some result := by
  cases p <;> simp

private theorem direct_call_arity {core : ssa.SsaProgram} {modAtom : Nat}
    {entry : List ssa.ValId} {id : ssa.FuncId} {args : List ssa.ValId}
    {mode : CallMode} {term : Term}
    (lowered : (bridgeHelper% directCall) modAtom entry (Extracted.CoreToFullSsa.programLink core)
      id args mode = some term) :
    DirectArity core modAtom (.control term) := by
  unfoldBridge directCall lowered
  rw [option_bound] at lowered
  obtain ⟨⟨callee, pc⟩, found, lowered⟩ := lowered
  simp only at lowered
  split at lowered
  · cases lowered
  · rename_i count
    have counted : args.length = callee.param_types.val.length := (not_not.mp count).symm
    repeat' first
      | contradiction
      | rw [option_bound] at lowered
        obtain ⟨_, _, lowered⟩ := lowered
      | split at lowered
      | have same := Option.some.inj lowered
        clear lowered
        cases same
        first
        | exact True.intro
        | exact ⟨id, callee, found, by assumption, by simp [counted]⟩
        | exact ⟨id, callee, found, not_not.mp (by assumption), by simp [counted]⟩

private theorem instruction_direct_arity {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {instruction : ssa.SsaInstr} {block : Block}
    (decoded : Extracted.CoreToFullSsa.instr f base entry instruction
      (Extracted.CoreToFullSsa.programLink core) = some block) :
    DirectArity core f.mod_atom.val block := by
  cases instruction
  case' CallDirect _ _ _ exit => cases exit
  case' CallBif _ _ _ _ exit => cases exit
  case' CallFun _ _ _ exit => cases exit
  case' CallApply _ _ _ _ exit => cases exit
  all_goals simp only [Extracted.CoreToFullSsa.instr] at decoded
  all_goals
    repeat' first
      | contradiction
      | rw [option_bound] at decoded
        obtain ⟨_, _, decoded⟩ := decoded
      | rw [Option.map_eq_some_iff] at decoded
        obtain ⟨_, decoded, rfl⟩ := decoded
        first | exact direct_call_arity decoded | exact True.intro
      | unfoldBridge arith decoded
      | unfoldBridge divide decoded
      | split at decoded
      | have equal := Option.some.inj decoded
        cases equal
        exact True.intro

private theorem terminator_direct_arity {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {source : ssa.SsaTerm} {term : Term}
    (decoded : Extracted.CoreToFullSsa.term f base entry (fun _ => none) source
      (Extracted.CoreToFullSsa.programLink core) = some term) :
    DirectArity core f.mod_atom.val (.control term) := by
  cases source
  all_goals simp only [Extracted.CoreToFullSsa.term, Option.map_none] at decoded
  all_goals
    repeat' first
      | contradiction
      | exact direct_call_arity decoded
      | rw [option_bound] at decoded
        obtain ⟨_, _, decoded⟩ := decoded
      | split at decoded
      | have equal := Option.some.inj decoded
        cases equal
        exact True.intro

theorem ReferenceInstructionAt.direct_arity {core : ssa.SsaProgram} {program : Program}
    {f : ssa.SsaFunction} {base pc : Nat} {code : ReferenceFunctionCode program f base}
    {block : Block} (lookup : ReferenceInstructionAt code pc block)
    (linked : code.link = Extracted.CoreToFullSsa.programLink core)
    (resolver : code.resolve = (fun _ => none)) :
    DirectArity core f.mod_atom.val block := by
  cases lookup with
  | instruction row column b instruction block rowAt instrAt position lowered =>
    rw [linked] at lowered
    exact instruction_direct_arity lowered
  | terminator row b term rowAt position lowered =>
    rw [linked, resolver] at lowered
    exact terminator_direct_arity lowered

end Calls

end BeamcProofs.Opt.FullPassSound.Gvn

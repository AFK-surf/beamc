/-
**Program-level decode (Front C).** Every instruction the projected source fetches, anywhere, is
(the record-resolved form of) a piece of the lowering of an instruction of one of the plan's
modules (`projected_fetch_piece`). It needs no placement, so it holds independently of
`LIFT-PLACEMENT-ORIGIN`. On F0 programs every fetched instruction is one of the five F0 shapes
(`f0_fetch`), so an F0 source never suspends (`neverBlocksF0`).
-/
import BeamcProofs.Top.LiftHopF0Assembly
import BeamcProofs.Sim.BeamToSsa.LiftProgram
import BeamcProofs.Top.LiftAdmitSource

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)
open private combine lookup_member from BeamcProofs.Sim.BeamToSsa.LiftSourceNames
open private extendedModule decodeTypeGuardKind from BeamcProofs.Sim.BeamToSsa.LiftGuard
open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions

/-- An element of a flattened `mapM` image comes from one input element. -/
theorem mem_flatten_of_mapM {α β : Type} {f : α → Option (List β)} {xs : List α} {rows : List (List β)}
    {y : β} (run : xs.mapM f = some rows) (member : y ∈ rows.flatten) :
    ∃ x ∈ xs, ∃ row, f x = some row ∧ y ∈ row := by
  have rel := List.mapM_eq_some_iff_forall₂.mp run
  obtain ⟨row, inRows, inRow⟩ := List.mem_flatten.mp member
  clear run member
  induction rel with
  | nil => simp at inRows
  | cons head _ ih =>
    rcases List.mem_cons.mp inRows with rfl | later
    · exact ⟨_, List.mem_cons_self, _, head, inRow⟩
    · obtain ⟨x, inXs, row', run', inRow'⟩ := ih later
      exact ⟨x, List.mem_cons_of_mem _ inXs, row', run', inRow'⟩

theorem exists_of_forall₂_mem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (rel : List.Forall₂ R xs ys) {y : β} (member : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction rel with
  | nil => simp at member
  | cons head _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, List.mem_cons_self, head⟩
    · obtain ⟨x, inside, related⟩ := ih later
      exact ⟨x, List.mem_cons_of_mem _ inside, related⟩

/-- **A projected fetch is the record-resolved fetch of one prepared module.** -/
theorem projected_fetch_module {link : Frontend.Linkage} {plan : LiftSourceNames.Plan}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames}
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    {point : Point} {instruction : LiftGuard.SourceInstruction} (fetched : raw.fetch point = some instruction) :
    ∃ index source entries original,
      LiftSourceNames.preparedModule link plan literals index = some (point.modAtom, source, entries) ∧
      source.fetch point = some original ∧
      instruction = LiftSourceNames.resolveRecords (LiftSourceNames.programRecords link plan literals) original := by
  unfold LiftSourceNames.projectModules at projected
  obtain ⟨rows, assembled, projected⟩ := Option.bind_eq_some_iff.mp projected
  split at projected
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj projected)
    simp only [combine, LiftGuard.SourceProgram.fetch, Array.getElem?_map, Option.map_eq_some_iff] at fetched
    obtain ⟨original, atCode, rfl⟩ := fetched
    cases found : rows.lookup point.modAtom with
    | none => simp [found] at atCode
    | some row =>
      obtain ⟨source, entries⟩ := row
      have member := lookup_member found
      have rel := List.mapM_eq_some_iff_forall₂.mp assembled
      obtain ⟨index, -, prepared⟩ := exists_of_forall₂_mem rel member
      refine ⟨index, source, entries, original, prepared, ?_, rfl⟩
      simp only [found, Option.map_some, Option.getD_some] at atCode
      cases source with
      | reference old =>
        change ((old.code point.modAtom).map LiftGuard.SourceInstruction.reference)[point.pc]? = some original
          at atCode
        simpa [LiftGuard.SourceProgram.fetch, Array.getElem?_map] using atCode
      | extended tables rows => exact atCode
  · cases projected

/-- The prepared module at an index is the projection of the plan's module there. -/
theorem prepared_source {link : Frontend.Linkage} {plan : LiftSourceNames.Plan}
    {literals : Nat → List (Option FullVal)} {index atom : Nat} {source : LiftGuard.SourceProgram}
    {entries : LiftSourceNames.Names}
    (run : LiftSourceNames.preparedModule link plan literals index = some (atom, source, entries)) :
    ∃ m, plan.prog.modules.val[index]? = some m ∧ LiftGuard.projectSource link m (literals index) = some source := by
  unfold LiftSourceNames.preparedModule at run
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨m, hm, mc, -, a, -, run⟩ := run
  refine ⟨m, hm, ?_⟩
  split at run
  · cases run
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨src, hs, run⟩ := run
  split at run
  · simp only [Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨-, rfl, -⟩ := run
    exact hs
  · cases run

theorem moduleContext_module {link : Frontend.Linkage} {m : beamc_core.beam.BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context}
    (h : Frontend.moduleContext link m literals = some ctx) : ctx.module = m := by
  unfold Frontend.moduleContext at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, rfl⟩ := h
  rfl

/-- A fetch of the reference projection of a module is a lowered piece of one of its
instructions. -/
theorem projectModule_piece {link : Frontend.Linkage} {m : beamc_core.beam.BeamModule}
    {literals : List (Option FullVal)} {p : FullBeam.Program} {point : Point} {j : FullBeam.Instr}
    (projected : Frontend.projectModule link m literals = some p)
    (fetched : (p.code point.modAtom)[point.pc]? = some j) :
    ∃ ctx ins pc instructions, Frontend.moduleContext link m literals = some ctx ∧ ins ∈ m.code.val ∧
      Frontend.lowerInstruction ctx pc ins = some instructions ∧ j ∈ instructions := by
  unfold Frontend.projectModule at projected
  split at projected
  · cases projected
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
  obtain ⟨ctx, hctx, pieces, hpieces, entries, _, funs, _, projected⟩ := projected
  split at projected
  · cases projected
  simp only [Option.pure_def, Option.some.injEq] at projected
  subst projected
  simp only at fetched
  split at fetched
  · have member : j ∈ pieces.flatten := by
      rw [List.getElem?_toArray] at fetched
      exact List.mem_of_getElem? fetched
    obtain ⟨⟨ins, idx⟩, inZip, instructions, run, inside⟩ := mem_flatten_of_mapM hpieces member
    obtain ⟨pc, -, run⟩ := Option.bind_eq_some_iff.mp run
    have ctxModule : ctx.module = m := moduleContext_module hctx
    refine ⟨ctx, ins, pc, instructions, hctx, ?_, run, inside⟩
    rw [← ctxModule]
    exact List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp inZip)
  · simp at fetched

/-- A fetch of the projected source of a module is a lowered piece of one of its instructions. -/
theorem projectSource_piece {link : Frontend.Linkage} {m : beamc_core.beam.BeamModule}
    {literals : List (Option FullVal)} {source : LiftGuard.SourceProgram} {point : Point}
    {instruction : LiftGuard.SourceInstruction}
    (projected : LiftGuard.projectSource link m literals = some source)
    (fetched : source.fetch point = some instruction) :
    ∃ ctx ins pc pieces, Frontend.moduleContext link m literals = some ctx ∧ ins ∈ m.code.val ∧
      LiftGuard.lowerSource ctx pc ins = some pieces ∧ instruction ∈ pieces := by
  unfold LiftGuard.projectSource at projected
  split at projected
  · rename_i original reference
    obtain rfl := (Option.some.inj projected).symm
    simp only [LiftGuard.SourceProgram.fetch, Option.map_eq_some_iff] at fetched
    obtain ⟨j, atCode, rfl⟩ := fetched
    obtain ⟨ctx, ins, pc, instructions, hctx, member, run, inside⟩ := projectModule_piece reference atCode
    exact ⟨ctx, ins, pc, _, hctx, member, lowerSource_of_reference run, List.mem_map_of_mem inside⟩
  · unfold extendedModule at projected
    split at projected
    · cases projected
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
    obtain ⟨ctx, hctx, rows, hrows, exports, _, funs, _, projected⟩ := projected
    split at projected
    · cases projected
    simp only [Option.pure_def, Option.some.injEq] at projected
    subst projected
    simp only [LiftGuard.SourceProgram.fetch] at fetched
    split at fetched
    · have member : instruction ∈ rows.flatten := by
        rw [List.getElem?_toArray] at fetched
        exact List.mem_of_getElem? fetched
      obtain ⟨⟨ins, idx⟩, inZip, pieces, run, inside⟩ := mem_flatten_of_mapM hrows member
      obtain ⟨pc, -, run⟩ := Option.bind_eq_some_iff.mp run
      have ctxModule : ctx.module = m := moduleContext_module hctx
      refine ⟨ctx, ins, pc, pieces, hctx, ?_, run, inside⟩
      rw [← ctxModule]
      exact List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp inZip)
    · simp at fetched


/-- The fold of closure tails fetches the fold of what its source fetches. -/
theorem fetch_of_folded {source : LiftGuard.SourceProgram} {selected : Point → Bool} {point : Point}
    {instruction : LiftGuard.SourceInstruction}
    (fetched : (LiftIndirect.foldClosureTails selected source).fetch point = some instruction) :
    ∃ original, source.fetch point = some original ∧
      instruction = LiftIndirect.foldInstruction source selected point original := by
  cases point with
  | mk m pc =>
    cases source with
    | reference p =>
      change ((p.code m).mapIdx fun pc ins =>
        LiftIndirect.foldInstruction (.reference p) selected ⟨m, pc⟩ (.reference ins))[pc]? = some instruction
        at fetched
      rw [Array.getElem?_mapIdx, Option.map_eq_some_iff] at fetched
      obtain ⟨ins, atCode, rfl⟩ := fetched
      exact ⟨.reference ins, by simp [LiftGuard.SourceProgram.fetch, atCode], rfl⟩
    | extended tables code =>
      change ((code m).mapIdx fun pc ins =>
        LiftIndirect.foldInstruction (.extended tables code) selected ⟨m, pc⟩ ins)[pc]? = some instruction
        at fetched
      rw [Array.getElem?_mapIdx, Option.map_eq_some_iff] at fetched
      obtain ⟨ins, atCode, rfl⟩ := fetched
      exact ⟨ins, atCode, rfl⟩

/-- **Program-level decode.** Every instruction the folded source of a real lifter output fetches
is the image (`resolveRecords`, `canonicalInstruction`, `foldInstruction`) of a piece of the
lowering of an instruction of one of the program's modules. -/
theorem folded_fetch_piece {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {point : Point}
    {instruction : LiftGuard.SourceInstruction} (fetched : folded.fetch point = some instruction) :
    ∃ m ∈ real.beam.modules.val, ∃ ins ∈ m.code.val, ∃ ctx pc pieces piece,
      LiftGuard.lowerSource ctx pc ins = some pieces ∧ piece ∈ pieces ∧
      SourceImage real point piece instruction := by
  rw [setting.fold] at fetched
  obtain ⟨canonical, atCanonical, rfl⟩ := fetch_of_folded fetched
  rw [RealLift.canonical, LiftSourceNames.canonical_fetch, Option.map_eq_some_iff] at atCanonical
  obtain ⟨raw, atRaw, rfl⟩ := atCanonical
  obtain ⟨index, source, entries, piece, prepared, atSource, rfl⟩ :=
    projected_fetch_module real.projects atRaw
  obtain ⟨m, atIndex, projected⟩ := prepared_source prepared
  obtain ⟨ctx, ins, pc, pieces, -, member, lowered, inside⟩ := projectSource_piece projected atSource
  have planProg : real.plan.prog = real.beam :=
    LiftProgram.prepared_program (deferOnLoad := false) real.prepares
  rw [planProg] at atIndex
  exact ⟨m, List.mem_of_getElem? atIndex, ins, member, ctx, pc, pieces, piece, lowered, inside, rfl⟩

/-- **On F0 programs every fetched instruction is an admitted source kind.** -/
theorem f0_fetch_admitted {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real) {point : Point}
    {instruction : LiftGuard.SourceInstruction} (fetched : folded.fetch point = some instruction) :
    LiftAdmitKinds.AdmittedFetched instruction := by
  obtain ⟨m, inModules, ins, member, ctx, pc, pieces, piece, lowered, inside, image⟩ :=
    folded_fetch_piece setting fetched
  obtain ⟨si, rfl, adm⟩ := (allowed m inModules ins member).lowers lowered
  rw [List.mem_singleton] at inside
  subst inside
  exact adm.sourceImage image

/-- **On F0 programs every fetched instruction is one of the ten F0 shapes.** -/
theorem f0_fetch {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real) {point : Point}
    {instruction : LiftGuard.SourceInstruction} (fetched : folded.fetch point = some instruction) :
    (∃ pc, instruction = .reference (.jump pc)) ∨
    (∃ cls reason trace, instruction = .reference (.raise cls reason trace)) ∨
    (∃ arg, instruction = .reference (.ret arg)) ∨
    (∃ op args dsts fail, instruction = .reference (.exec op args dsts fail)) ∨
    (∃ m f args, instruction = .reference (.callExt m f args .tail)) ∨
    (∃ target args mode, instruction = .reference (.callLocal target args mode)) ∨
    (∃ fn args, instruction = .reference (.callFun fn args (.keep 0))) ∨
    (∃ m f args, instruction = .reference (.nifStart m f args)) ∨
    (∃ d, instruction = .data d ∧ LiftAdmitKinds.AdmittedDataOp d.op) ∨
    (∃ sel, instruction = .select sel) ∨
    (∃ fn args, instruction = .tailClosure fn args) ∨
    instruction = .missingClosure := by
  cases f0_fetch_admitted setting allowed fetched with
  | source h =>
    rcases h.fetchShape with h | h | h | h | h | h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  | tailClosure fn args =>
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))))))))
  | missingClosure => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))

/-! ### No F0 shape suspends -/

/-- A step that suspends. -/
def Suspends {α : Type} : TracedStep α → Bool
  | .blocked _ _ => true
  | _ => false

theorem suspends_prepend {α : Type} (tr : Trace) (x : TracedStep α) :
    Suspends (x.prepend tr) = Suspends x := by
  cases x <;> rfl

theorem jump_suspends {World : Type} (runtime : Runtime World) (s : State World) (target : Nat) :
    Suspends (FullMachine.jump runtime s target) = false := by
  unfold FullMachine.jump
  split <;> rfl

theorem unwind_suspends {World : Type} (process : Process World) (exc : Exception) :
    ∀ (stack : List Continuation) (frame : Frame), Suspends (FullMachine.unwind process exc frame stack) = false := by
  intro stack
  induction stack with
  | nil =>
    intro frame
    rw [FullMachine.unwind]
    split <;> rfl
  | cons caller rest ih =>
    intro frame
    rw [FullMachine.unwind]
    split
    · rfl
    · split
      · rfl
      · exact ih _

theorem raise_suspends {World : Type} (s : State World) (exc : Exception) :
    Suspends (s.raise exc) = false :=
  unwind_suspends _ _ _ _

theorem returnValues_suspends {World : Type} (s : State World) (values : List FullVal) :
    Suspends (FullMachine.returnValues s values) = false := by
  unfold FullMachine.returnValues
  split
  · split <;> rfl
  · split <;> rfl

theorem returnCall_suspends {World : Type} (s : State World) (mode : FullMachine.CallMode) (val : FullVal) :
    Suspends (FullMachine.returnCall s mode val) = false := by
  unfold FullMachine.returnCall
  split
  · exact returnValues_suspends _ _
  all_goals rfl

theorem invokeResolved_suspends {World : Type} (runtime : Runtime World) (exports : FullMachine.Exports)
    (s : State World) (modAtom funAtom : Nat) (args : List FullVal) (mode : FullMachine.CallMode) :
    Suspends (FullMachine.invokeResolved runtime exports s modAtom funAtom args mode) = false := by
  unfold FullMachine.invokeResolved
  split
  · unfold FullMachine.enterCall
    rfl
  · rw [suspends_prepend]
    split
    · exact returnCall_suspends _ _ _
    · exact raise_suspends _ _
  · exact raise_suspends _ _

theorem enterLocalFun_suspends {World : Type} (runtime : Runtime World) (funs : FullMachine.FunEntries) (s : State World)
    (funVal : FullVal) (m index arity : Nat) (captures args : List FullVal) (mode : FullMachine.CallMode) :
    Suspends (FullMachine.enterLocalFun runtime funs s funVal m index arity captures args mode) = false := by
  unfold FullMachine.enterLocalFun
  split
  · exact raise_suspends _ _
  · split
    · split
      · unfold FullMachine.enterCall
        rfl
      · exact raise_suspends _ _
    · exact raise_suspends _ _

theorem invokeExport_suspends {World : Type} (runtime : Runtime World) (exports : FullMachine.Exports)
    (funs : FullMachine.FunEntries) (s : State World) (modAtom funAtom : Nat) (args : List FullVal)
    (mode : FullMachine.CallMode) :
    Suspends (FullMachine.invokeExport runtime exports funs s modAtom funAtom args mode) = false := by
  unfold FullMachine.invokeExport
  split
  · cases FullMachine.unwrapApply runtime modAtom funAtom args with
    | call m f xs evs cost =>
      generalize s.charge runtime cost = c
      obtain ⟨tr, next⟩ := c
      simp only [suspends_prepend]
      exact invokeResolved_suspends _ _ _ _ _ _ _
    | localFun funVal m index arity captures xs evs cost =>
      generalize s.charge runtime cost = c
      obtain ⟨tr, next⟩ := c
      simp only [suspends_prepend]
      exact enterLocalFun_suspends _ _ _ _ _ _ _ _ _ _
    | raise exc evs cost =>
      generalize s.charge runtime cost = c
      obtain ⟨tr, next⟩ := c
      simp only [suspends_prepend]
      exact raise_suspends _ _
  · exact invokeResolved_suspends _ _ _ _ _ _ _

theorem callExt_suspends {World : Type} (runtime : Runtime World) (exports : FullMachine.Exports)
    (funs : FullMachine.FunEntries) (s : State World) (modAtom funAtom : Nat) (args : List FullVal)
    (mode : FullMachine.CallMode) :
    Suspends (FullMachine.callExt runtime exports funs s modAtom funAtom args mode) = false := by
  unfold FullMachine.callExt
  rw [suspends_prepend]
  exact invokeExport_suspends _ _ _ _ _ _ _ _

theorem callFun_suspends {World : Type} (runtime : Runtime World) (exports : FullMachine.Exports)
    (funs : FullMachine.FunEntries) (s : State World) (fv : FullVal) (args : List FullVal)
    (mode : FullMachine.CallMode) :
    Suspends (FullMachine.callFun runtime exports funs s fv args mode) = false := by
  unfold FullMachine.callFun
  rw [suspends_prepend]
  split
  · rw [suspends_prepend]
    split
    · split
      · exact raise_suspends _ _
      · split
        · split
          · unfold FullMachine.enterCall; rfl
          · exact raise_suspends _ _
        · exact raise_suspends _ _
    · split
      · exact invokeExport_suspends _ _ _ _ _ _ _ _
      · exact raise_suspends _ _
    · exact raise_suspends _ _
  · exact raise_suspends _ _

theorem exec_callFun_suspends {World : Type} (runtime : Runtime World) (p : FullBeam.Program)
    (s : State World) (fn : FullBeam.Src) (args : List FullBeam.Src) (mode : FullMachine.CallMode) :
    Suspends (FullBeam.exec runtime p s (.callFun fn args mode)) = false := by
  simp only [FullBeam.exec]
  split
  · exact callFun_suspends _ _ _ _ _ _ _
  · rfl

/-- **`neverSuspends`**: no admitted source kind suspends. -/
theorem _root_.BeamcProofs.Sim.BeamToSsa.LiftAdmitKinds.AdmittedSource.neverSuspends {World : Type}
    (runtime : Runtime World) (p : FullBeam.Program) (s : State World) {ins : FullBeam.Instr}
    (h : LiftAdmitKinds.AdmittedSource (.reference ins)) :
    Suspends (FullBeam.exec runtime p s ins) = false := by
  rcases h.fetchShape with ⟨pc, hi⟩ | ⟨cls, reason, trace, hi⟩ | ⟨arg, hi⟩ |
      ⟨op, args, dsts, fail, hi⟩ | ⟨m, f, args, hi⟩ | ⟨target, args, mode, hi⟩ | ⟨fn, args, hi⟩ |
      ⟨m, f, args, hi⟩ | ⟨d, hi, -⟩ | ⟨sel, hi⟩ <;>
    cases hi
  rotate_left 7
  · -- `nif_start`: the stub's tail call of the loaded NIF, a stuck state, or the next row
    simp only [FullBeam.exec]
    split
    · split
      · split
        · unfold FullMachine.nifCall FullMachine.apply
          generalize s.charge runtime 1 = c
          obtain ⟨tr, next⟩ := c
          simp only [suspends_prepend]
          exact invokeExport_suspends _ _ _ _ _ _ _ _
        · rfl
      · rfl
    · rfl
  · exact jump_suspends _ _ _
  · simp only [FullBeam.exec]
    split
    · exact raise_suspends _ _
    · rfl
  · simp only [FullBeam.exec]
    split
    · exact returnValues_suspends _ _
    · rfl
  · simp only [FullBeam.exec]
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
      · rw [suspends_prepend]
        split
        · exact jump_suspends _ _ _
        · exact raise_suspends _ _
  · simp only [FullBeam.exec]
    split
    · exact callExt_suspends _ _ _ _ _ _ _ _
    · rfl
  · simp only [FullBeam.exec]
    split
    · unfold FullMachine.callLocal
      rw [suspends_prepend]
      rfl
    · rfl
  · exact exec_callFun_suspends _ _ _ _ _ _

/-- G6 (Front C): an F0 source never suspends. -/
theorem neverBlocksF0 : NeverBlocksF0 := by
  intro World runtime core _ real lifted folded _ setting allowed s _ events s' blocked
  cases fetched : folded.fetch s.frame.point with
  | none =>
    have stuck : LiftGuard.sourceStep runtime folded s = .stuck := by
      cases folded with
      | reference old =>
        simp only [LiftGuard.SourceProgram.fetch, Option.map_eq_none_iff] at fetched
        simp [LiftGuard.sourceStep, FullBeam.step, State.currentModule, fetched]
      | extended tables code =>
        change (code s.frame.point.modAtom)[s.frame.point.pc]? = none at fetched
        simp [LiftGuard.sourceStep, State.currentModule, fetched]
    rw [stuck] at blocked
    cases blocked
  | some instruction =>
    cases f0_fetch_admitted setting allowed fetched with
    | source adm =>
      rcases adm.reference_or_data with ⟨ins, rfl⟩ | ⟨d, rfl, -⟩ | ⟨sel, rfl⟩
      · have quiet := adm.neverSuspends runtime folded.tables s
        rw [LiftGuard.source_fetch_reference runtime folded s fetched] at blocked
        rw [blocked] at quiet
        cases quiet
      · rw [LiftGuard.source_fetch_data runtime folded s fetched] at blocked
        simp only [LiftGuard.SourceData.step] at blocked
        split at blocked <;> cases blocked
      · rw [LiftGuard.source_fetch_select runtime folded s fetched] at blocked
        simp only [LiftGuard.SourceSelect.step] at blocked
        split at blocked
        · have quiet := congrArg Suspends blocked
          rw [jump_suspends] at quiet
          simp [Suspends] at quiet
        · cases blocked
    | tailClosure fn args =>
      rw [LiftGuard.source_fetch_tailClosure runtime folded s fetched] at blocked
      have quiet := exec_callFun_suspends runtime folded.tables s fn args
        (if s.frame.handlers.isEmpty then .tail else .keep 0)
      rw [blocked] at quiet
      cases quiet
    | missingClosure =>
      rw [LiftGuard.source_fetch_missingClosure runtime folded s fetched] at blocked
      cases blocked


/-- A frame placement keeps both sides in the same module. -/
theorem _root_.BeamcProofs.Sim.BeamToSsa.LiftMixed.FramePlacement.sameModule' {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {source target : Frame} (site : LiftMixed.FramePlacement core source target) :
    source.point.modAtom = target.point.modAtom :=
  site.sourceMod.trans (site.functionMod.trans (congrArg Point.modAtom site.targetPc).symm)

/-! ### Module-level forward decode -/

theorem moduleContext_offsets {link : Frontend.Linkage} {m : beamc_core.beam.BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context}
    (h : Frontend.moduleContext link m literals = some ctx) : ctx.offsets = Frontend.instructionOffsets m := by
  unfold Frontend.moduleContext at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, rfl⟩ := h
  rfl

/-- An F0 lowering is one piece wide, as `instructionWidth` reserves. -/
theorem lowerSource_width_f0 {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {l : List LiftGuard.SourceInstruction} (f0 : LiftAdmit.Admitted ins)
    (lowered : LiftGuard.lowerSource ctx pc ins = some l) :
    l.length = Frontend.instructionWidth ctx.module ins := by
  obtain ⟨_, rfl, _⟩ := f0.lowers lowered
  rw [f0.width]
  rfl

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (rel : List.Forall₂ R xs ys) (h : ∀ x ∈ xs, ∀ y, R x y → S x y) : List.Forall₂ S xs ys := by
  induction rel with
  | nil => exact .nil
  | cons head _ ih =>
    exact .cons (h _ List.mem_cons_self _ head) (ih fun x hx y r => h x (List.mem_cons_of_mem _ hx) y r)

/-- Rows of widths `w` laid end to end: row `j` starts at the `j`-th running sum. -/
theorem flatten_scanl {α β : Type} (w : α → Nat) {xs : List α} {rows : List (List β)}
    (rel : List.Forall₂ (fun x r => r.length = w x) xs rows) :
    ∀ {start j : Nat} {r : List β}, rows[j]? = some r →
      ∃ off, (xs.scanl (fun pc x => pc + w x) start)[j]? = some (start + off) ∧
        ∀ k < r.length, rows.flatten[off + k]? = r[k]? := by
  induction rel with
  | nil => intro start j r h; simp at h
  | @cons x r0 xs rows hx _ ih =>
    intro start j r h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨0, by simp [List.scanl_cons], fun k hk => ?_⟩
      rw [List.flatten_cons, Nat.zero_add, List.getElem?_append_left hk]
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨off, at', inside⟩ := ih (start := start + w x) h
      refine ⟨w x + off, ?_, fun k hk => ?_⟩
      · simp [List.scanl_cons, at', Nat.add_assoc]
      · rw [List.flatten_cons, List.getElem?_append_right (by omega),
          show w x + off + k - r0.length = off + k by omega]
        exact inside k hk

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (rel : List.Forall₂ R xs ys) : ∀ {j : Nat} {x : α}, xs[j]? = some x → ∃ y, ys[j]? = some y ∧ R x y := by
  induction rel with
  | nil => intro j x h; simp at h
  | cons head _ ih =>
    intro j x h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, head⟩
    | succ j => exact ih h

/-- The source pieces of a projected module, and the projection fetches them flattened. -/
theorem projectSource_pieces {link : Frontend.Linkage} {m : beamc_core.beam.BeamModule}
    {literals : List (Option FullVal)} {source : LiftGuard.SourceProgram} {ctx : Frontend.Context}
    (projected : LiftGuard.projectSource link m literals = some source)
    (context : Frontend.moduleContext link m literals = some ctx) :
    ∃ pieces, LiftGuard.sourcePieces ctx = some pieces ∧
      ∀ pc op, pieces.flatten[pc]? = some op → source.fetch ⟨ctx.modAtom, pc⟩ = some op := by
  cases source with
  | extended tables code =>
    have original := projected
    unfold LiftGuard.projectSource at projected
    split at projected
    · cases projected
    unfold extendedModule at projected
    split at projected
    · cases projected
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
    obtain ⟨ctx', hctx, rows, hrows, -⟩ := projected
    rw [context] at hctx
    obtain rfl := Option.some.inj hctx
    exact ⟨rows, hrows, fun pc op h => LiftGuard.project_source_fetch original context hrows h⟩
  | reference p =>
    unfold LiftGuard.projectSource at projected
    split at projected
    · rename_i original reference
      cases projected
      unfold Frontend.projectModule at reference
      split at reference
      · cases reference
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at reference
      obtain ⟨ctx', hctx, ps, hps, entries, _, funs, _, reference⟩ := reference
      rw [context] at hctx
      obtain rfl := Option.some.inj hctx
      split at reference
      · cases reference
      simp only [Option.pure_def, Option.some.injEq] at reference
      subst reference
      refine ⟨ps.map (List.map .reference), ?_, fun pc op h => ?_⟩
      · unfold Frontend.instructionPieces at hps
        unfold LiftGuard.sourcePieces
        apply List.mapM_eq_some_iff_forall₂.mpr
        rw [List.forall₂_map_right_iff]
        refine (List.mapM_eq_some_iff_forall₂.mp hps).imp fun ⟨ins, i⟩ is h => ?_
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨pc, hpc, low⟩ := h
        exact ⟨pc, hpc, lowerSource_of_reference low⟩
      · rw [← List.map_flatten, List.getElem?_map] at h
        simpa [LiftGuard.SourceProgram.fetch] using h
    · unfold extendedModule at projected
      split at projected
      · cases projected
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
      obtain ⟨_, _, _, _, _, _, _, _, projected⟩ := projected
      split at projected <;> simp at projected

/-- **Module-level forward decode (F0 modules).** The projection of a module fetches, at the source PC of its
`j`-th instruction, the first piece of that instruction's lowering. -/
theorem projectSource_fetch_at {link : Frontend.Linkage} {m : beamc_core.beam.BeamModule}
    {literals : List (Option FullVal)} {source : LiftGuard.SourceProgram} {ctx : Frontend.Context}
    {j pc : Nat} {ins : beamc_core.beam.BeamInstr} {first : LiftGuard.SourceInstruction}
    {rest : List LiftGuard.SourceInstruction}
    (projected : LiftGuard.projectSource link m literals = some source)
    (context : Frontend.moduleContext link m literals = some ctx)
    (allF0 : ∀ ins ∈ m.code.val, LiftAdmit.Admitted ins)
    (atCode : m.code.val[j]? = some ins) (offset : ctx.offsets[j]? = some pc)
    (lowered : LiftGuard.lowerSource ctx pc ins = some (first :: rest)) :
    source.fetch ⟨ctx.modAtom, pc⟩ = some first := by
  obtain ⟨pieces, run, fetchOf⟩ := projectSource_pieces projected context
  have ctxModule : ctx.module = m := moduleContext_module context
  have rel := List.mapM_eq_some_iff_forall₂.mp run
  have atZip : ctx.module.code.val.zipIdx[j]? = some (ins, j) := by
    rw [List.getElem?_zipIdx, ctxModule, atCode]
    simp
  obtain ⟨row, atRow, produced⟩ := forall₂_getElem? rel atZip
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at produced
  obtain ⟨pc', offset', low⟩ := produced
  rw [offset] at offset'
  obtain rfl := Option.some.inj offset'
  rw [lowered] at low
  obtain rfl := Option.some.inj low
  have widths : List.Forall₂ (fun ins r => r.length = Frontend.instructionWidth ctx.module ins)
      ctx.module.code.val pieces := by
    rw [← List.zipIdx_map_fst 0 ctx.module.code.val, List.forall₂_map_left_iff]
    refine forall₂_imp_mem rel fun ⟨ins, i⟩ inZip r h => ?_
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, low⟩ := h
    have member : ins ∈ m.code.val := by
      rw [← ctxModule]
      exact List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp inZip)
    exact lowerSource_width_f0 (allF0 ins member) low
  obtain ⟨off, start, inside⟩ := flatten_scanl _ widths (start := 0) atRow
  have offsets := moduleContext_offsets context
  rw [offsets, ← ctxModule] at offset
  simp only [Frontend.instructionOffsets, List.getElem?_toArray] at offset
  rw [start, Nat.zero_add] at offset
  obtain rfl := Option.some.inj offset
  apply fetchOf
  have := inside 0 (by simp)
  simpa using this


/-! ### F0 never installs a handler -/

/-- No handler in the frame and no protected or handler-carrying saved caller. -/
structure Unhandled {World : Type} (s : State World) : Prop where
  handlers : s.frame.handlers = []
  stack : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = []

theorem Unhandled.of_same {World : Type} {s t : State World} (clear : Unhandled s)
    (handlers : t.frame.handlers = s.frame.handlers) (stack : t.stack = s.stack) : Unhandled t :=
  ⟨handlers.trans clear.handlers, stack ▸ clear.stack⟩

theorem prepend_next {α : Type} {tr tr' : Trace} {x : TracedStep α} {t : α}
    (h : x.prepend tr = .next tr' t) : ∃ tr'', x = .next tr'' t := by
  cases x <;> simp [TracedStep.prepend] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨_, rfl⟩

theorem unwind_unhandled {World : Type} (process : Process World) (exc : Exception) :
    ∀ (stack : List Continuation) (frame : Frame), frame.handlers = [] →
      (∀ c ∈ stack, c.callHandler = none ∧ c.frame.handlers = []) →
      ∀ tr t, FullMachine.unwind process exc frame stack ≠ .next tr t := by
  intro stack
  induction stack with
  | nil =>
    intro frame hf _ tr t h
    rw [FullMachine.unwind] at h
    simp [hf] at h
  | cons caller rest ih =>
    intro frame hf hs tr t h
    rw [FullMachine.unwind] at h
    obtain ⟨hc, hh⟩ := hs caller List.mem_cons_self
    simp only [hf, hc] at h
    exact ih caller.frame hh (fun c m => hs c (List.mem_cons_of_mem _ m)) tr t h

theorem raise_unhandled {World : Type} {s : State World} (clear : Unhandled s) (exc : Exception)
    {tr : Trace} {t : State World} : s.raise exc ≠ .next tr t :=
  unwind_unhandled _ _ _ _ clear.handlers clear.stack tr t

theorem jump_unhandled {World : Type} {runtime : Runtime World} {s t : State World} {target : Nat}
    {tr : Trace} (clear : Unhandled s) (h : FullMachine.jump runtime s target = .next tr t) : Unhandled t := by
  unfold FullMachine.jump at h
  split at h
  · cases h
    exact clear.of_same (by simp [State.charge, State.atPc]) (by simp [State.charge, State.atPc])
  · cases h
    exact clear.of_same (by simp [State.atPc]) (by simp [State.atPc])

theorem returnValues_unhandled {World : Type} {s t : State World} {values : List FullVal} {tr : Trace}
    (clear : Unhandled s) (h : FullMachine.returnValues s values = .next tr t) : Unhandled t := by
  unfold FullMachine.returnValues at h
  cases hs : s.stack with
  | nil =>
    rw [hs] at h
    simp only at h
    split at h <;> cases h
  | cons caller rest =>
    rw [hs] at h
    simp only at h
    split at h
    · cases h
      have member : caller ∈ s.stack := by rw [hs]; exact List.mem_cons_self
      exact ⟨(clear.stack caller member).2,
        fun c m => clear.stack c (by rw [hs]; exact List.mem_cons_of_mem _ m)⟩
    · cases h

theorem enterCall_unhandled {World : Type} {s t : State World} {point : Point} {values : List FullVal}
    {mode : FullMachine.CallMode} {tr : Trace} (clear : Unhandled s)
    (h : FullMachine.enterCall s point values mode = .next tr t) : Unhandled t := by
  simp only [FullMachine.enterCall, TracedStep.next.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  cases mode with
  | tail => exact clear.stack
  | keep dst =>
    intro c member
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨rfl, clear.handlers⟩
    · exact clear.stack c rest
  | keepMany dsts =>
    intro c member
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨rfl, clear.handlers⟩
    · exact clear.stack c rest

theorem invokeResolved_unhandled {World : Type} {runtime : Runtime World} {exports : FullMachine.Exports}
    {s t : State World} {m f : Nat} {values : List FullVal} {mode : FullMachine.CallMode} {tr : Trace}
    (clear : Unhandled s) (h : FullMachine.invokeResolved runtime exports s m f values mode = .next tr t) :
    Unhandled t := by
  unfold FullMachine.invokeResolved at h
  split at h
  · exact enterCall_unhandled clear h
  · generalize hb : runtime.callBif s.process s.currentModule m f values = called at h
    obtain ⟨outcome, process, ev⟩ := called
    simp only at h
    obtain ⟨tr2, h⟩ := prepend_next h
    have after : Unhandled ({ s with process } : State World) := clear.of_same rfl rfl
    split at h
    · unfold FullMachine.returnCall at h
      split at h
      · exact returnValues_unhandled after (by simpa [FullMachine.returnValue] using h)
      · simp only [TracedStep.next.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact after.of_same (by simp [State.advance, State.atPc, State.withRegs])
          (by simp [State.advance, State.atPc, State.withRegs])
      · simp only [TracedStep.next.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact after.of_same (by simp [State.advance, State.atPc, State.withRegs])
          (by simp [State.advance, State.atPc, State.withRegs])
      · cases h
    · exact (raise_unhandled after _ h).elim
  · exact (raise_unhandled clear _ h).elim

theorem enterLocalFun_unhandled {World : Type} {runtime : Runtime World} {funs : FullMachine.FunEntries} {next t : State World}
    {funVal : FullVal} {m index arity : Nat} {captures values : List FullVal} {mode : FullMachine.CallMode}
    {tr : Trace} (nextClear : Unhandled next)
    (h : FullMachine.enterLocalFun runtime funs next funVal m index arity captures values mode = .next tr t) :
    Unhandled t := by
  unfold FullMachine.enterLocalFun at h
  split at h
  · exact (raise_unhandled nextClear _ h).elim
  · split at h
    · split at h
      · exact enterCall_unhandled nextClear h
      · exact (raise_unhandled nextClear _ h).elim
    · exact (raise_unhandled nextClear _ h).elim

theorem invokeExport_unhandled {World : Type} {runtime : Runtime World} {exports : FullMachine.Exports}
    {funs : FullMachine.FunEntries} {next t : State World} {m f : Nat} {values : List FullVal}
    {mode : FullMachine.CallMode} {tr : Trace} (nextClear : Unhandled next)
    (h : FullMachine.invokeExport runtime exports funs next m f values mode = .next tr t) : Unhandled t := by
  unfold FullMachine.invokeExport at h
  split at h
  · revert h
    cases FullMachine.unwrapApply runtime m f values with
    | call m' f' xs evs cost =>
      intro h
      have clear' : Unhandled (next.charge runtime cost).2 := nextClear.of_same rfl rfl
      obtain ⟨_, h⟩ := prepend_next h
      obtain ⟨_, h⟩ := prepend_next h
      exact invokeResolved_unhandled clear' h
    | localFun funVal m' index arity captures xs evs cost =>
      intro h
      have clear' : Unhandled (next.charge runtime cost).2 := nextClear.of_same rfl rfl
      obtain ⟨_, h⟩ := prepend_next h
      obtain ⟨_, h⟩ := prepend_next h
      exact enterLocalFun_unhandled clear' h
    | raise exc evs cost =>
      intro h
      have clear' : Unhandled (next.charge runtime cost).2 := nextClear.of_same rfl rfl
      obtain ⟨_, h⟩ := prepend_next h
      obtain ⟨_, h⟩ := prepend_next h
      exact (raise_unhandled clear' _ h).elim
  · exact invokeResolved_unhandled nextClear h

theorem callExt_unhandled {World : Type} {runtime : Runtime World} {exports : FullMachine.Exports}
    {funs : FullMachine.FunEntries}
    {s t : State World} {m f : Nat} {values : List FullVal} {tr : Trace} (clear : Unhandled s)
    (h : FullMachine.callExt runtime exports funs s m f values .tail = .next tr t) : Unhandled t := by
  unfold FullMachine.callExt at h
  generalize hc : s.charge runtime 1 = charged at h
  obtain ⟨tr0, next⟩ := charged
  simp only at h
  have nextClear : Unhandled next := by
    simp only [State.charge, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact clear.of_same rfl rfl
  obtain ⟨tr1, h⟩ := prepend_next h
  exact invokeExport_unhandled nextClear h

/-- A `-nifs` stub's call of its loaded NIF (`apply` of `M:F` in tail position) keeps the state
unhandled. -/
theorem nifCall_unhandled {World : Type} {runtime : Runtime World}
    {s t : State World} {m f : Nat} {values : List FullVal} {tr : Trace} (clear : Unhandled s)
    (h : FullMachine.nifCall runtime s m f values = .next tr t) : Unhandled t := by
  unfold FullMachine.nifCall FullMachine.apply at h
  generalize hc : s.charge runtime 1 = charged at h
  obtain ⟨tr0, next⟩ := charged
  dsimp only at h
  have nextClear : Unhandled next := by
    simp only [State.charge, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact clear.of_same rfl rfl
  obtain ⟨_, h⟩ := prepend_next h
  obtain ⟨_, h⟩ := prepend_next h
  exact invokeExport_unhandled nextClear h

/-- A closure call keeps the state unhandled (a local closure enters like a local call, an exported
one like `invokeExport`). -/
theorem callFun_unhandled {World : Type} {runtime : Runtime World} {exports : FullMachine.Exports}
    {funs : FullMachine.FunEntries} {s t : State World} {fv : FullVal} {values : List FullVal}
    {mode : FullMachine.CallMode} {tr : Trace} (clear : Unhandled s)
    (h : FullMachine.callFun runtime exports funs s fv values mode = .next tr t) : Unhandled t := by
  unfold FullMachine.callFun at h
  generalize hc : s.charge runtime 1 = charged at h
  obtain ⟨tr0, next⟩ := charged
  simp only at h
  have nextClear : Unhandled next := by
    simp only [State.charge, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact clear.of_same rfl rfl
  obtain ⟨tr1, h⟩ := prepend_next h
  split at h
  · obtain ⟨tr2, h⟩ := prepend_next h
    split at h
    · split at h
      · exact (raise_unhandled nextClear _ h).elim
      · split at h
        · split at h
          · exact enterCall_unhandled nextClear h
          · exact (raise_unhandled nextClear _ h).elim
        · exact (raise_unhandled nextClear _ h).elim
    · split at h
      · exact invokeExport_unhandled nextClear h
      · exact (raise_unhandled nextClear _ h).elim
    · exact (raise_unhandled nextClear _ h).elim
  · exact (raise_unhandled nextClear _ h).elim

/-- A local call keeps the state unhandled: the callee frame has no handler, and a kept caller is
saved with its handler-free frame and no exception edge. -/
theorem callLocal_unhandled {World : Type} {runtime : Runtime World}
    {s t : State World} {pc : Nat} {values : List FullVal} {mode : FullMachine.CallMode} {tr : Trace}
    (clear : Unhandled s) (h : FullMachine.callLocal runtime s pc values mode = .next tr t) : Unhandled t := by
  unfold FullMachine.callLocal at h
  generalize hc : s.charge runtime 1 = charged at h
  obtain ⟨tr0, next⟩ := charged
  simp only at h
  have nextClear : Unhandled next := by
    simp only [State.charge, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact clear.of_same rfl rfl
  obtain ⟨tr1, h⟩ := prepend_next h
  simp only [FullMachine.enterCall, TracedStep.next.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  cases mode with
  | tail => exact nextClear.stack
  | keep dst =>
    intro c member
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨rfl, nextClear.handlers⟩
    · exact nextClear.stack c rest
  | keepMany dsts =>
    intro c member
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨rfl, nextClear.handlers⟩
    · exact nextClear.stack c rest

theorem sourceStep_of_none {World : Type} {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {s : State World} (fetched : folded.fetch s.frame.point = none) :
    LiftGuard.sourceStep runtime folded s = .stuck := by
  cases folded with
  | reference old =>
    simp only [LiftGuard.SourceProgram.fetch, Option.map_eq_none_iff] at fetched
    simp [LiftGuard.sourceStep, FullBeam.step, State.currentModule, fetched]
  | extended tables code =>
    change (code s.frame.point.modAtom)[s.frame.point.pc]? = none at fetched
    simp [LiftGuard.sourceStep, State.currentModule, fetched]

/-- One F0 source step keeps the state unhandled. -/
theorem step_unhandled {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real) {s t : State World}
    {tr : Trace} (clear : Unhandled s) (stepped : LiftGuard.sourceStep runtime folded s = .next tr t) :
    Unhandled t := by
  cases fetched : folded.fetch s.frame.point with
  | none =>
    rw [sourceStep_of_none fetched] at stepped
    cases stepped
  | some instruction =>
    rcases f0_fetch setting allowed fetched with ⟨pc, rfl⟩ | ⟨cls, reason, trace, rfl⟩ | ⟨arg, rfl⟩ |
        ⟨op, args, dsts, fail, rfl⟩ | ⟨m, f, args, rfl⟩ | ⟨target, args, mode, rfl⟩ |
        ⟨fn, args, rfl⟩ | ⟨m, f, args, rfl⟩ | ⟨d, rfl, -⟩ | ⟨sel, rfl⟩ | ⟨fn, args, rfl⟩ | rfl
    rotate_left 8
    · rw [LiftGuard.source_fetch_data runtime folded s fetched] at stepped
      simp only [LiftGuard.SourceData.step] at stepped
      split at stepped
      · cases stepped
        exact clear.of_same (by simp [State.advance, State.atPc, State.withRegs])
          (by simp [State.advance, State.atPc, State.withRegs])
      · cases stepped
    · rw [LiftGuard.source_fetch_select runtime folded s fetched] at stepped
      simp only [LiftGuard.SourceSelect.step] at stepped
      split at stepped
      · exact jump_unhandled clear stepped
      · cases stepped
    · rw [LiftGuard.source_fetch_tailClosure runtime folded s fetched] at stepped
      simp only [FullBeam.exec] at stepped
      split at stepped
      · exact callFun_unhandled clear stepped
      · cases stepped
    · rw [LiftGuard.source_fetch_missingClosure runtime folded s fetched] at stepped
      cases stepped
    all_goals rw [LiftGuard.source_fetch_reference runtime folded s fetched] at stepped
    · exact jump_unhandled clear stepped
    · simp only [FullBeam.exec] at stepped
      split at stepped
      · exact (raise_unhandled clear _ stepped).elim
      · cases stepped
    · simp only [FullBeam.exec] at stepped
      split at stepped
      · exact returnValues_unhandled clear stepped
      · cases stepped
    · simp only [FullBeam.exec] at stepped
      split at stepped
      · cases stepped
      · split at stepped
        · cases stepped
        · split at stepped
          · cases stepped
          · cases stepped
            exact clear.of_same (by simp [State.advance, State.atPc, State.withRegs])
              (by simp [State.advance, State.atPc, State.withRegs])
        · obtain ⟨_, stepped⟩ := prepend_next stepped
          split at stepped
          · refine jump_unhandled ?_ stepped
            exact clear.of_same rfl rfl
          · refine (raise_unhandled ?_ _ stepped).elim
            exact clear.of_same rfl rfl
    · simp only [FullBeam.exec] at stepped
      split at stepped
      · exact callExt_unhandled clear stepped
      · cases stepped
    · simp only [FullBeam.exec] at stepped
      split at stepped
      · exact callLocal_unhandled clear stepped
      · cases stepped
    · simp only [FullBeam.exec] at stepped
      split at stepped
      · exact callFun_unhandled clear stepped
      · cases stepped
    · simp only [FullBeam.exec] at stepped
      split at stepped
      · split at stepped
        · split at stepped
          · exact nifCall_unhandled clear stepped
          · cases stepped
        · cases stepped
      · cases stepped
        exact clear.of_same (by simp [State.advance, State.atPc]) (by simp [State.advance, State.atPc])

/-- **F0-UNHANDLED (Front C).** From an entry with no handler and an empty stack, every state an F0
source reaches has no handler, and no saved caller is protected or carries a handler. -/
def F0Unhandled : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry : State World),
    Setting runtime core real lifted folded → F0Only real →
    entry.frame.handlers = [] → entry.stack = [] →
    ∀ s, Reachable (LiftGuard.sourceStep runtime folded) entry s →
      s.frame.handlers = [] ∧ ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = []

theorem f0Unhandled : F0Unhandled := by
  intro World runtime core _ real lifted folded entry setting allowed noHandlers empty s reached
  obtain ⟨trace, steps⟩ := reached
  have start : Unhandled entry := ⟨noHandlers, by simp [empty]⟩
  suffices ∀ {a b : State World} {tr : Trace},
      Opt.Extracted.ProgramSimulation.Steps (LiftGuard.sourceStep runtime folded) a tr b →
      Unhandled a → Unhandled b by
    have done := this steps start
    exact ⟨done.handlers, done.stack⟩
  intro a b tr run
  induction run with
  | refl => exact id
  | next stepped _ ih => exact fun clear => ih (step_unhandled setting allowed clear stepped)

end BeamcProofs.Top.LiftHopGeneric

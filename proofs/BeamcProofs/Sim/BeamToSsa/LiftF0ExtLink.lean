import BeamcProofs.Sim.BeamToSsa.LiftVertical
import BeamcProofs.Opt.Extracted.CoreToFullSsaF0Ext
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtLift
import BeamcProofs.Opt.Extracted.CoreToFullSsaTable

/-!
**The lift link of F0 rows with the `func_info` raise** (`REFERENCE-F0-RAISE`, E1). For a program
whose functions are F0 rows `programExt` accepts (`RefFunctionExt`), the lifter's linked program
exists, every row it fetches is representable, and its projection is `programExt`'s program:
`LIFT-LINK`, G1 and `LIFT-PROJECT` at once (`f0_ext_link`). Inside `CoreToFullSsa.program`'s domain
the linked program is `.reference std` (`LiftVertical.linked_reference_project`). Outside it (a
`func_info` raise survives compaction) the extended linker installs, row for row, `.reference` of
`programExt`'s rows: the lift-side raise row is `throwException error reason []`, as `termExt`'s
(`CoreToFullSsa.liftTerm_eq`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0ExtLink

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.CoreToFullSsa (RefInstr RefTerm RefTermExt RefFunctionExt RefInstrNif
  RefFunctionNif NifStartQuery)
open private block moduleCode extendedProgram from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open CoreToFullSsa.Internal (placeFunctions moduleLayout)

variable {funIndex : Option CoreToFullSsa.FunIndexTable}

abbrev R : FullSsa.Block → LiftSsaExt.Block := LiftSsaExt.Block.reference

/-- A row `RefInstr` accepts has no exception edge. -/
theorem instr_edge_of_ref {link : CoreToFullSsa.Link} {f : ssa.SsaFunction} {i : ssa.SsaInstr}
    (ok : RefInstr link f i) : ssa.verify.instr_edge i = Result.ok none := by
  cases i <;> try simp_all [RefInstr, ssa.verify.instr_edge]
  all_goals (rename_i e; cases e <;> simp_all [RefInstr, ssa.verify.instr_edge])

/-- Two `mapM`s whose results agree pointwise up to `.reference`. -/
theorem mapM_reference {γ : Type} {ys : List γ} {g : γ → Option LiftSsaExt.Block}
    {h : γ → Option FullSsa.Block}
    (each : ∀ y ∈ ys, ∃ r, h y = some r ∧ g y = some (R r)) :
    ∃ rs, ys.mapM h = some rs ∧ ys.mapM g = some (rs.map R) := by
  induction ys with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons y ys ih =>
    obtain ⟨r, hr, gr⟩ := each y List.mem_cons_self
    obtain ⟨rs, hrs, grs⟩ := ih (fun z hz => each z (List.mem_cons_of_mem _ hz))
    exact ⟨r :: rs, by simp [List.mapM_cons, hr, hrs], by simp [List.mapM_cons, gr, grs]⟩

/-- **The NifStart link** (`OPT_IN_LINK_OPEN` NifStart): a stub's query row is `instrExt`'s
`nifStart` row, and the lifter's linker installs its `.reference`. -/
theorem query_pair {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {resume : Option FullSsa.Edge}
    {i : ssa.SsaInstr} (query : NifStartQuery f i) :
    ∃ r, CoreToFullSsa.instrExt names f base entry i link resume = some r ∧
      LiftSsaExt.instr names f base entry i link = some (R r) := by
  cases i with
  | Prim dsts op args fail =>
    cases op <;> cases fail <;> simp only [NifStartQuery] at query
    obtain ⟨⟨m, fn, a, isArgs⟩, rep⟩ := query
    obtain ⟨boxed, rep⟩ := Option.isSome_iff_exists.mp rep
    exact ⟨_, CoreToFullSsa.instrExt_nifStart_query isArgs rep, LiftSsaExt.instr_nifStart_query isArgs rep⟩
  | _ => simp only [NifStartQuery] at query

/-- A block body of rows `RefInstrNif` accepts: `bodyExt`'s rows, and the lift's `.reference` of them. -/
theorem body_pair {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    (noHandler : ∀ e, CoreToFullSsa.handlerAt f e = none) (resume : Option FullSsa.Edge) :
    ∀ (is : List ssa.SsaInstr), (∀ i ∈ is, RefInstrNif link f i) →
      ∃ rows, CoreToFullSsa.bodyExt names f base entry link resume is = some rows ∧
        is.mapM (fun i => LiftSsaExt.instr names f base entry i link) = some (rows.map R)
  | [], _ => ⟨[], by simp [CoreToFullSsa.bodyExt], rfl⟩
  | i :: rest, ok => by
    obtain ⟨rows, hrows, grows⟩ := body_pair (names := names) (base := base) (entry := entry) noHandler
      resume rest (fun j hj => ok j (List.mem_cons_of_mem _ hj))
    have each : ∃ r, CoreToFullSsa.instrExt names f base entry i link
        (if rest.isEmpty then resume else none) = some r ∧
        LiftSsaExt.instr names f base entry i link = some (R r) := by
      rcases ok i List.mem_cons_self with ref | query
      · obtain ⟨r, run⟩ := Option.isSome_iff_exists.mp
          (CoreToFullSsa.instr_isSome (base := base) (entry := entry) ref)
        exact ⟨r, CoreToFullSsa.instrExt_of_instr noHandler run,
          LiftSsaExt.instr_reference run (instr_edge_of_ref ref)⟩
      · exact query_pair query
    obtain ⟨r, hr, gr⟩ := each
    refine ⟨r :: rows, ?_, by simp [List.mapM_cons, gr, grows]⟩
    unfold CoreToFullSsa.bodyExt
    rw [hr, hrows]
    rfl

/-- The terminator row: the same `FullSsa` row on both sides, `.reference` on the lift side. -/
theorem termBlock_pair {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {t : ssa.SsaTerm} (pc : Nat) (ok : RefTermExt link f t) :
    ∃ tail, CoreToFullSsa.termBlockExt f base entry t link pc = some tail ∧
      LiftSsaExt.termBlock f base entry t link = some (R tail) := by
  rcases ok with ref | ⟨reason, rfl⟩
  · obtain ⟨t', run⟩ := Option.isSome_iff_exists.mp
      (CoreToFullSsa.term_isSome (base := base) (entry := entry) (localEntry := fun _ => none)
        (link := link) ref)
    exact ⟨_, CoreToFullSsa.termBlockExt_of_term run,
      LiftSsaExt.termBlock_reference (LiftSsaExt.term_reference run)⟩
  · refine ⟨_, CoreToFullSsa.termBlockExt_raise CoreToFullSsa.exceptionClass_error, ?_⟩
    simp [LiftSsaExt.termBlock, CoreToFullSsa.liftTerm_eq, CoreToFullSsa.termExt,
      CoreToFullSsa.exceptionClass_error]

/-- A block: `blockExt`'s rows, and the lift's `.reference` of them. -/
theorem block_pair {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {b : ssa.SsaBlock} (index : Nat)
    (noHandler : ∀ e, CoreToFullSsa.handlerAt f e = none)
    (instrs : ∀ ins ∈ b.instrs.val, RefInstrNif link f ins) (last : RefTermExt link f b.term) :
    ∃ rows, CoreToFullSsa.blockExt names f base entry link b index = some rows ∧
      block names f base entry link b = some (rows.map R) := by
  obtain ⟨body, bodyExtRun, liftRun⟩ := body_pair (names := names) (base := base) (entry := entry)
    (link := link) noHandler (CoreToFullSsa.resumeEdge f base entry b.term) b.instrs.val instrs
  obtain ⟨tail, tailExt, tailLift⟩ := termBlock_pair (base := base) (entry := entry)
    (CoreToFullSsa.blockPc f base index + b.instrs.val.length) last
  refine ⟨body ++ [tail], ?_, ?_⟩
  · simp [CoreToFullSsa.blockExt, bodyExtRun, tailExt]
  · simp [block, liftRun, tailLift]

theorem zipIdx_pair {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    (noHandler : ∀ e, CoreToFullSsa.handlerAt f e = none) :
    ∀ (xs : List ssa.SsaBlock) (n : Nat),
      (∀ b ∈ xs, (∀ ins ∈ b.instrs.val, RefInstrNif link f ins) ∧ RefTermExt link f b.term) →
      ∃ rs, (xs.zipIdx n).mapM (fun bi => CoreToFullSsa.blockExt names f base entry link bi.1 bi.2) = some rs ∧
        xs.mapM (block names f base entry link) = some (rs.map (List.map R))
  | [], _, _ => ⟨[], rfl, rfl⟩
  | x :: xs, n, rows => by
    obtain ⟨r, hr, gr⟩ := block_pair (names := names) (base := base) (entry := entry) n noHandler
      (rows x List.mem_cons_self).1 (rows x List.mem_cons_self).2
    obtain ⟨rs, hrs, grs⟩ := zipIdx_pair (names := names) (base := base) (entry := entry) noHandler xs (n + 1)
      (fun b hb => rows b (List.mem_cons_of_mem _ hb))
    exact ⟨r :: rs, by simp [List.zipIdx_cons, List.mapM_cons, hr, hrs],
      by simp [List.mapM_cons, gr, grs]⟩

/-- A function: `functionExt`'s code, and the lift's `.reference` of it. -/
theorem function_pair {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {link : CoreToFullSsa.Link} (ok : RefFunctionNif link f) :
    ∃ code, CoreToFullSsa.functionExt names f base link = some code ∧
      LiftSsaExt.function names f base link = some (code.map R) := by
  obtain ⟨nonempty, rows⟩ := ok
  have noHandler := CoreToFullSsa.noHandler_of_nif_rows (fun b member => (rows b member).1)
  cases hentry : f.blocks.val with
  | nil => exact absurd hentry nonempty
  | cons entry rest =>
    obtain ⟨rs, hrs, grs⟩ := zipIdx_pair (names := names) (base := base) (entry := entry.params.val)
      (link := link) noHandler f.blocks.val 0 rows
    rw [hentry] at hrs grs
    refine ⟨rs.flatten.toArray, ?_, ?_⟩
    · unfold CoreToFullSsa.functionExt
      rw [hentry]
      simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some]
      rw [hrs]
      rfl
    · unfold LiftSsaExt.function
      rw [hentry]
      simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some]
      rw [grs]
      simp [List.map_flatten]

theorem foldl_append_map {α β : Type} (F : α → β) :
    ∀ (ms : List (Array α)) (acc : Array α),
      (ms.map (·.map F)).foldl (· ++ ·) (acc.map F) = (ms.foldl (· ++ ·) acc).map F
  | [], _ => rfl
  | m :: ms, acc => by
    simp only [List.map_cons, List.foldl_cons]
    rw [← Array.map_append]
    exact foldl_append_map F ms (acc ++ m)

/-- A module: `moduleCodeExt`'s rows, and the lift's `.reference` of them. -/
theorem module_pair {core : ssa.SsaProgram} {m : Nat}
    (ok : ∀ f ∈ core.functions.val, RefFunctionNif (CoreToFullSsa.programLink core funIndex) f) :
    ∃ code, CoreToFullSsa.moduleCodeExt core (CoreToFullSsa.programLink core funIndex) m = some (m, code) ∧
      moduleCode core m funIndex = some (m, code.map R) := by
  have each : ∀ fb ∈ moduleLayout core m, ∃ c,
      CoreToFullSsa.functionExt (.ofProgram core) fb.1 fb.2 (CoreToFullSsa.programLink core funIndex) = some c ∧
      LiftSsaExt.function (.ofProgram core) fb.1 fb.2 (CoreToFullSsa.programLink core funIndex) = some (c.map R) := by
    intro fb member
    obtain ⟨g, b⟩ := fb
    have inFiltered := CoreToFullSsa.placeFunctions_mem (fs := core.functions.val.filter
      (fun f => f.mod_atom.val == m)) (pc := 0) member
    exact function_pair (ok g (List.mem_filter.mp inFiltered).1)
  have pairs : ∀ (fbs : List (ssa.SsaFunction × Nat)), (∀ fb ∈ fbs, ∃ c,
      CoreToFullSsa.functionExt (.ofProgram core) fb.1 fb.2 (CoreToFullSsa.programLink core funIndex) = some c ∧
      LiftSsaExt.function (.ofProgram core) fb.1 fb.2 (CoreToFullSsa.programLink core funIndex) = some (c.map R)) →
      ∃ cs, fbs.mapM (fun fb => CoreToFullSsa.functionExt (.ofProgram core) fb.1 fb.2
          (CoreToFullSsa.programLink core funIndex)) = some cs ∧
        fbs.mapM (fun fb => LiftSsaExt.function (.ofProgram core) fb.1 fb.2
          (CoreToFullSsa.programLink core funIndex)) = some (cs.map (·.map R)) := by
    intro fbs
    induction fbs with
    | nil => intro _; exact ⟨[], rfl, rfl⟩
    | cons fb fbs ih =>
      intro all
      obtain ⟨c, hc, gc⟩ := all fb List.mem_cons_self
      obtain ⟨cs, hcs, gcs⟩ := ih (fun z hz => all z (List.mem_cons_of_mem _ hz))
      exact ⟨c :: cs, by simp [List.mapM_cons, hc, hcs], by simp [List.mapM_cons, gc, gcs]⟩
  obtain ⟨cs, hcs, gcs⟩ := pairs _ each
  refine ⟨cs.foldl (· ++ ·) #[], ?_, ?_⟩
  · simp [CoreToFullSsa.moduleCodeExt, hcs]
  · unfold moduleCode
    simp only [Option.bind_eq_bind]
    rw [show (fun (x : ssa.SsaFunction × Nat) => LiftSsaExt.function (.ofProgram core) x.1 x.2
        (CoreToFullSsa.programLink core funIndex)) = (fun fb => LiftSsaExt.function (.ofProgram core) fb.1 fb.2
        (CoreToFullSsa.programLink core funIndex)) from rfl]
    simp [gcs, ← foldl_append_map R cs #[]]

theorem lookup_map {α : Type} (F : α → LiftSsaExt.Block) :
    ∀ (rows : List (Nat × Array α)) (m : Nat),
      ((rows.map fun r => (r.1, r.2.map F)).lookup m).getD #[] = ((rows.lookup m).getD #[]).map F
  | [], _ => by simp [List.lookup]
  | r :: rows, m => by
    by_cases same : m = r.1
    · simp [List.lookup, same]
    · simp [List.lookup, beq_eq_false_iff_ne.mpr same, lookup_map F rows m]

/-- **`REFERENCE-F0-RAISE`, the link.** For F0 rows `programExt` accepts: the lifter's linked
program exists, is representable, and projects to `programExt`'s program (`LIFT-LINK`, G1,
`LIFT-PROJECT`). -/
theorem f0_ext_link_nif {core : ssa.SsaProgram} {external : Exports}
    (ok : ∀ f ∈ core.functions.val, RefFunctionNif (CoreToFullSsa.programLink core funIndex) f) :
    ∃ input lifted, CoreToFullSsa.programExt core external funIndex = some input ∧
      LiftSsaExt.program core external funIndex = some lifted ∧ LiftVertical.Representable lifted ∧
      LiftVertical.project lifted = input := by
  cases accepted : CoreToFullSsa.program core external funIndex with
  | some std =>
    obtain ⟨lifted, linked, covered, projected⟩ := LiftVertical.linked_reference_project accepted
    exact ⟨std, lifted, CoreToFullSsa.programExt_of_program_with accepted, linked, covered, projected⟩
  | none =>
    let modules := (core.functions.val.map (·.mod_atom.val)).eraseDups
    have pairs : ∀ (ms : List Nat), ∃ rows,
        ms.mapM (CoreToFullSsa.moduleCodeExt core (CoreToFullSsa.programLink core funIndex)) = some rows ∧
        ms.mapM (fun m => moduleCode core m funIndex) = some (rows.map fun r => (r.1, r.2.map R)) := by
      intro ms
      induction ms with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons m ms ih =>
        obtain ⟨code, hc, gc⟩ := module_pair (m := m) ok
        obtain ⟨rows, hrows, grows⟩ := ih
        exact ⟨(m, code) :: rows, by simp [List.mapM_cons, hc, hrows],
          by simp [List.mapM_cons, gc, grows]⟩
    obtain ⟨rows, hrows, grows⟩ := pairs modules
    let link := CoreToFullSsa.programLink core funIndex
    let input : FullSsa.Program := {
      blocks := fun m => (rows.lookup m).getD #[]
      atomTable := core.atom_table.val
      funs := link.funs
      exports := fun m n a =>
        match link.exportId m n a with
        | some id => ((CoreToFullSsa.Internal.findEntry (moduleLayout core m) id).map
            Export.function).getD .undefined
        | none => external m n a }
    let tables : FullSsa.Program := { input with blocks := fun _ => #[] }
    let liftRows : Nat → Array LiftSsaExt.Block :=
      fun m => ((rows.map fun r => (r.1, r.2.map R)).lookup m).getD #[]
    have hb : (fun m => (liftRows m).mapIdx fun pc b =>
        (LiftVertical.lowerBlock b pc).getD (.control (.ret (.param 0)))) = input.blocks := by
      funext m
      change (((rows.map fun r => (r.1, r.2.map R)).lookup m).getD #[]).mapIdx _ = (rows.lookup m).getD #[]
      rw [lookup_map R rows m]
      apply Array.ext
      · simp
      · intro i h1 h2
        simp [LiftVertical.lowerBlock]
    refine ⟨input, .extended tables liftRows, ?_, ?_, ?_, ?_⟩
    · simp only [CoreToFullSsa.programExt, Option.bind_eq_bind]
      rw [hrows]
      rfl
    · unfold LiftSsaExt.program
      rw [accepted]
      unfold extendedProgram
      simp only [Option.bind_eq_bind]
      rw [grows]
      rfl
    · intro point row fetched
      change (liftRows point.modAtom)[point.pc]? = some row at fetched
      change (((rows.map fun r => (r.1, r.2.map R)).lookup point.modAtom).getD #[])[point.pc]? = some row
        at fetched
      rw [lookup_map R rows point.modAtom, Array.getElem?_map] at fetched
      obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp fetched
      rfl
    · show ({ tables with blocks := fun m => (liftRows m).mapIdx fun pc b =>
          (LiftVertical.lowerBlock b pc).getD (.control (.ret (.param 0))) } : FullSsa.Program) = input
      rw [hb]

/-- `f0_ext_link_nif` for functions without NifStart queries. -/
theorem f0_ext_link {core : ssa.SsaProgram} {external : Exports}
    (ok : ∀ f ∈ core.functions.val, RefFunctionExt (CoreToFullSsa.programLink core funIndex) f) :
    ∃ input lifted, CoreToFullSsa.programExt core external funIndex = some input ∧
      LiftSsaExt.program core external funIndex = some lifted ∧ LiftVertical.Representable lifted ∧
      LiftVertical.project lifted = input :=
  f0_ext_link_nif (fun f member => (ok f member).nif)

end BeamcProofs.Sim.BeamToSsa.LiftF0ExtLink

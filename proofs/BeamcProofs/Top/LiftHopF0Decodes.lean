/-
**`PLACEMENT-DECODES` on F0 programs (Front C, G3b).** At a frame placement of a real lifter output
whose modules are all F0, the folded source instruction at the placement's source point is the
image of the (single) piece the reference front end lowers from the placement's bytecode
instruction. The placement fixes the module and its context (`LinkedLift.origin`,
`FramePlacement.contextOrigin`, `Setting.prog`); the projection fetches each module's lowered
pieces at its own atom (`projectModules` rejects a repeated module atom); an F0 instruction is one
piece wide, so the source PC of bytecode index `j` is `j`.
-/
import BeamcProofs.Top.LiftHopF0Layout

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open private extendedModule from BeamcProofs.Sim.BeamToSsa.LiftGuard

/-- The projection of a module fetches, at the module's atom, exactly its flattened source pieces. -/
theorem projectSource_fetch_eq {link : Frontend.Linkage} {m : beamc_core.beam.BeamModule}
    {literals : List (Option FullVal)} {source : LiftGuard.SourceProgram} {ctx : Frontend.Context}
    (projected : LiftGuard.projectSource link m literals = some source)
    (context : Frontend.moduleContext link m literals = some ctx) :
    ∃ pieces, LiftGuard.sourcePieces ctx = some pieces ∧
      ∀ pc, source.fetch ⟨ctx.modAtom, pc⟩ = pieces.flatten[pc]? := by
  cases source with
  | extended tables code =>
    unfold LiftGuard.projectSource at projected
    split at projected
    · cases projected
    unfold extendedModule at projected
    split at projected
    · cases projected
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
    obtain ⟨ctx', hctx, rows, hrows, _, _, _, _, projected⟩ := projected
    rw [context] at hctx
    obtain rfl := Option.some.inj hctx
    split at projected
    · cases projected
    simp only [Option.pure_def, Option.some.injEq] at projected
    have codeEq := (LiftGuard.SourceProgram.extended.inj projected).2
    refine ⟨rows, hrows, fun pc => ?_⟩
    rw [← codeEq]
    simp [LiftGuard.SourceProgram.fetch]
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
      refine ⟨ps.map (List.map .reference), ?_, fun pc => ?_⟩
      · unfold Frontend.instructionPieces at hps
        unfold LiftGuard.sourcePieces
        apply List.mapM_eq_some_iff_forall₂.mpr
        rw [List.forall₂_map_right_iff]
        refine (List.mapM_eq_some_iff_forall₂.mp hps).imp fun ⟨ins, i⟩ is h => ?_
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨pc, hpc, low⟩ := h
        exact ⟨pc, hpc, lowerSource_of_reference low⟩
      · rw [← List.map_flatten, List.getElem?_map]
        simp [LiftGuard.SourceProgram.fetch]
    · unfold extendedModule at projected
      split at projected
      · cases projected
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
      obtain ⟨_, _, _, _, _, _, _, _, projected⟩ := projected
      split at projected <;> simp at projected

/-- An F0 instruction lowers to one piece. -/
theorem lower_single_f0 {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {l : List LiftGuard.SourceInstruction} (f0 : LiftAdmit.Admitted ins)
    (lowered : LiftGuard.lowerSource ctx pc ins = some l) : ∃ x, l = [x] := by
  obtain ⟨x, hl, _⟩ := f0.lowers lowered
  exact ⟨x, hl⟩

/-- An F0 instruction is one PC wide. -/
theorem width_f0 {m : beamc_core.beam.BeamModule} {ins : beamc_core.beam.BeamInstr}
    (f0 : LiftAdmit.Admitted ins) : Frontend.instructionWidth m ins = 1 :=
  f0.width m

/-- Running sums of unit widths: the `j`-th is `start + j`. -/
theorem scanl_unit {α : Type} (w : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, w x = 1) → ∀ (start j : Nat), j ≤ xs.length →
      (xs.scanl (fun pc x => pc + w x) start)[j]? = some (start + j)
  | [], _, start, j, hj => by
    have : j = 0 := by simp at hj; omega
    subst this; simp
  | x :: xs, unit, start, j, hj => by
    cases j with
    | zero => simp
    | succ j =>
      rw [List.scanl_cons, List.getElem?_cons_succ, unit x List.mem_cons_self]
      rw [scanl_unit w xs (fun y hy => unit y (List.mem_cons_of_mem _ hy)) (start + 1) j
        (by simp at hj; omega)]
      congr 1
      omega

/-- Flattening one-element rows: position `j` is row `j`'s element. -/
theorem flatten_single {β : Type} :
    ∀ (rows : List (List β)), (∀ r ∈ rows, r.length = 1) → ∀ j : Nat,
      rows.flatten[j]? = (rows[j]?).bind List.head?
  | [], _, j => by simp
  | r :: rows, single, j => by
    have one := single r List.mem_cons_self
    obtain ⟨x, rfl⟩ : ∃ x, r = [x] := by
      match r, one with
      | [x], _ => exact ⟨x, rfl⟩
    cases j with
    | zero => simp
    | succ j =>
      rw [List.flatten_cons, List.singleton_append, List.getElem?_cons_succ, List.getElem?_cons_succ]
      exact flatten_single rows (fun r hr => single r (List.mem_cons_of_mem _ hr)) j

/-- Every index of the range is a prepared module of a successful projection. -/
theorem prepared_of_projects {link : Frontend.Linkage} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames}
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    {i : Nat} (inside : i < plan.prog.modules.val.length) :
    ∃ entry, LiftSourceNames.preparedModule link plan literals i = some entry := by
  unfold LiftSourceNames.projectModules at projected
  obtain ⟨rows, assembled, -⟩ := Option.bind_eq_some_iff.mp projected
  have rel := List.mapM_eq_some_iff_forall₂.mp assembled
  obtain ⟨entry, -, run⟩ := forall₂_getElem? rel (List.getElem?_range inside)
  exact ⟨entry, run⟩

/-- `moduleLiterals` depends only on the module at the index. -/
theorem moduleLiterals_congr {link : Frontend.Linkage} {modules : List beamc_core.beam.BeamModule}
    {i j : Nat} {m : beamc_core.beam.BeamModule} (atI : modules[i]? = some m) (atJ : modules[j]? = some m) :
    moduleLiterals link modules i = moduleLiterals link modules j := by
  unfold moduleLiterals
  rw [atI, atJ]

/-- The fold of closure tails fetches the fold of what its source fetches. -/
theorem folded_fetch_eq (selected : Point → Bool) (source : LiftGuard.SourceProgram) (point : Point) :
    (LiftIndirect.foldClosureTails selected source).fetch point =
      (source.fetch point).map (LiftIndirect.foldInstruction source selected point) := by
  cases point with
  | mk m pc =>
    cases source with
    | reference p =>
      change ((p.code m).mapIdx fun pc ins =>
        LiftIndirect.foldInstruction (.reference p) selected ⟨m, pc⟩ (.reference ins))[pc]? = _
      rw [Array.getElem?_mapIdx]
      simp [LiftGuard.SourceProgram.fetch, Option.map_map, Function.comp_def]
    | extended tables code =>
      change ((code m).mapIdx fun pc ins =>
        LiftIndirect.foldInstruction (.extended tables code) selected ⟨m, pc⟩ ins)[pc]? = _
      rw [Array.getElem?_mapIdx]
      simp [LiftGuard.SourceProgram.fetch]

/-- **The placed module's source.** Under `Setting`, the folded source fetches, at the
placement's module atom and any PC, the image of the placed module's flattened source pieces. -/
theorem placement_module_pieces {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : Frame}
    (setting : Setting runtime core real lifted folded)
    (site : LiftMixed.FramePlacement core s t) :
    site.context.module = site.lifted.input.m ∧
    site.context.offsets = Frontend.instructionOffsets site.lifted.input.m ∧
    site.context.modAtom = site.lifted.input.mc.mod_atom.val ∧
    ∃ pieces, LiftGuard.sourcePieces site.context = some pieces ∧
      ∀ pc, folded.fetch ⟨site.context.modAtom, pc⟩ = (pieces.flatten[pc]?).map (fun p =>
        LiftIndirect.foldInstruction real.canonical real.tailSites ⟨site.context.modAtom, pc⟩
          (LiftSourceNames.canonicalInstruction real.names (LiftSourceNames.resolveRecords real.records p))) := by
  -- the placed module, its index in the real plan and its literal table
  obtain ⟨plan', info, prep', _, atM, atMc, -⟩ := site.lifted.origin _ setting.prog
  have planEq : plan' = real.plan := by
    have h : BeamcCore.Lift.ssa.program.lift_prepare real.beam = ok (.Ok plan') := prep'
    rw [real.prepares] at h
    have e := Result.ok_injective h
    injection e with e
    exact e.symm
  subst planEq
  obtain ⟨i', atM', ctxRun⟩ := site.contextOrigin _ setting.prog
  change real.beam.modules.val[i']? = some site.lifted.input.m at atM'
  change Frontend.moduleContext real.link site.lifted.input.m
    (moduleLiterals real.link real.beam.modules.val i') = some site.context at ctxRun
  change real.beam.modules.val[info.module.val]? = some site.lifted.input.m at atM
  have planProg : real.plan.prog = real.beam :=
    LiftProgram.prepared_program (deferOnLoad := false) real.prepares
  have literalsEq := moduleLiterals_congr (link := real.link) atM' atM
  rw [literalsEq] at ctxRun
  have inside : info.module.val < real.plan.prog.modules.val.length := by
    rw [planProg]; exact (List.getElem?_eq_some_iff.mp atM).1
  obtain ⟨⟨atom, src, entries⟩, prepared⟩ := prepared_of_projects real.projects inside
  have preparedCopy := prepared
  unfold LiftSourceNames.preparedModule at prepared
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at prepared
  obtain ⟨m, hm, mc, hmc, a, ha, prepared⟩ := prepared
  rw [planProg, atM] at hm
  obtain rfl := Option.some.inj hm
  rw [atMc] at hmc
  obtain rfl := Option.some.inj hmc
  split at prepared
  · cases prepared
  rename_i named
  simp only [ne_eq, Decidable.not_not] at named
  subst named
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at prepared
  obtain ⟨src', srcProjected, prepared⟩ := prepared
  split at prepared
  · rename_i nodup
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Option.some.inj prepared)
    obtain ⟨-, -, -, rawFetch⟩ := LiftSourceNames.project_module_at real.projects
      (by rw [planProg]; exact atM) atMc ha srcProjected nodup.1 nodup.2
    -- the context's module atom is the plan's
    have ctxAtom : site.context.modAtom = site.lifted.input.mc.mod_atom.val := by
      unfold Frontend.moduleContext at ctxRun
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ctxRun
      obtain ⟨a', ha', hctx⟩ := ctxRun
      rw [← hctx]
      rw [ha] at ha'
      exact (Option.some.inj ha').symm
    obtain ⟨pieces, piecesRun, fetchEq⟩ := projectSource_fetch_eq srcProjected ctxRun
    refine ⟨moduleContext_module ctxRun, moduleContext_offsets ctxRun,
      ctxAtom, pieces, piecesRun, fun pc => ?_⟩
    rw [setting.fold, RealLift.folded, folded_fetch_eq, RealLift.canonical, LiftSourceNames.canonical_fetch,
      ctxAtom, rawFetch, ← ctxAtom, fetchEq]
    cases pieces.flatten[pc]? <;> rfl
  · cases prepared

/-- `placement_module_pieces` on an F0 program, whose placed instructions are all admitted. -/
theorem placement_module_source {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : Frame}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real)
    (site : LiftMixed.FramePlacement core s t) :
    (∀ ins ∈ site.lifted.input.m.code.val, LiftAdmit.Admitted ins) ∧
    site.context.module = site.lifted.input.m ∧
    site.context.offsets = Frontend.instructionOffsets site.lifted.input.m ∧
    site.context.modAtom = site.lifted.input.mc.mod_atom.val ∧
    ∃ pieces, LiftGuard.sourcePieces site.context = some pieces ∧
      ∀ pc, folded.fetch ⟨site.context.modAtom, pc⟩ = (pieces.flatten[pc]?).map (fun p =>
        LiftIndirect.foldInstruction real.canonical real.tailSites ⟨site.context.modAtom, pc⟩
          (LiftSourceNames.canonicalInstruction real.names (LiftSourceNames.resolveRecords real.records p))) :=
  ⟨allowed _ (placement_module_mem setting site), placement_module_pieces setting site⟩

/-- **The placed module's closure names**: the real lift's name table at the placement's module atom
is the placed module's `closureNames`. -/
theorem placement_module_names {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : Frame}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real)
    (site : LiftMixed.FramePlacement core s t) :
    real.names site.context.modAtom = LiftIndirect.closureNames site.lifted.input.m site.lifted.input.mc := by
  -- the placed module, its index in the real plan and its literal table
  obtain ⟨plan', info, prep', _, atM, atMc, -⟩ := site.lifted.origin _ setting.prog
  have planEq : plan' = real.plan := by
    have h : BeamcCore.Lift.ssa.program.lift_prepare real.beam = ok (.Ok plan') := prep'
    rw [real.prepares] at h
    have e := Result.ok_injective h
    injection e with e
    exact e.symm
  subst planEq
  obtain ⟨i', atM', ctxRun⟩ := site.contextOrigin _ setting.prog
  change real.beam.modules.val[i']? = some site.lifted.input.m at atM'
  change Frontend.moduleContext real.link site.lifted.input.m
    (moduleLiterals real.link real.beam.modules.val i') = some site.context at ctxRun
  change real.beam.modules.val[info.module.val]? = some site.lifted.input.m at atM
  have planProg : real.plan.prog = real.beam :=
    LiftProgram.prepared_program (deferOnLoad := false) real.prepares
  have literalsEq := moduleLiterals_congr (link := real.link) atM' atM
  rw [literalsEq] at ctxRun
  have inside : info.module.val < real.plan.prog.modules.val.length := by
    rw [planProg]; exact (List.getElem?_eq_some_iff.mp atM).1
  obtain ⟨⟨atom, src, entries⟩, prepared⟩ := prepared_of_projects real.projects inside
  have preparedCopy := prepared
  unfold LiftSourceNames.preparedModule at prepared
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at prepared
  obtain ⟨m, hm, mc, hmc, a, ha, prepared⟩ := prepared
  rw [planProg, atM] at hm
  obtain rfl := Option.some.inj hm
  rw [atMc] at hmc
  obtain rfl := Option.some.inj hmc
  split at prepared
  · cases prepared
  rename_i named
  simp only [ne_eq, Decidable.not_not] at named
  subst named
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at prepared
  obtain ⟨src', srcProjected, prepared⟩ := prepared
  split at prepared
  · rename_i nodup
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Option.some.inj prepared)
    obtain ⟨-, -, namesAt, -⟩ := LiftSourceNames.project_module_at real.projects
      (by rw [planProg]; exact atM) atMc ha srcProjected nodup.1 nodup.2
    -- the context's module atom is the plan's
    have ctxAtom : site.context.modAtom = site.lifted.input.mc.mod_atom.val := by
      unfold Frontend.moduleContext at ctxRun
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ctxRun
      obtain ⟨a', ha', hctx⟩ := ctxRun
      rw [← hctx]
      rw [ha] at ha'
      exact (Option.some.inj ha').symm
    rw [ctxAtom]
    exact namesAt
  · cases prepared

/-- **`PLACEMENT-DECODES` on F0 programs.** -/
theorem placementDecodesF0 : PlacementDecodesF0 := by
  intro World runtime core _ real lifted folded s t instruction setting allowed site fetched
  obtain ⟨allF0, ctxModule, offsetsEq, -, pieces, piecesRun, fetchEq⟩ := placement_module_source setting allowed site
  have point : s.frame.point = ⟨site.context.modAtom, s.frame.point.pc⟩ := by
    cases hp : s.frame.point with
    | mk ma pc =>
      have := site.sourceMod
      rw [hp] at this
      simp only at this
      rw [this]
  rw [point, fetchEq, Option.map_eq_some_iff] at fetched
  obtain ⟨piece, atSource, rfl⟩ := fetched
  rw [← point]
  have rel := List.mapM_eq_some_iff_forall₂.mp piecesRun
  have single : ∀ r ∈ pieces, r.length = 1 := by
    intro r member
    obtain ⟨⟨ins, idx⟩, inZip, run⟩ := exists_of_forall₂_mem rel member
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, low⟩ := run
    have insMember : ins ∈ site.lifted.input.m.code.val := by
      rw [← ctxModule]
      exact List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp inZip)
    obtain ⟨x, rfl⟩ := lower_single_f0 (allF0 ins insMember) low
    rfl
  rw [flatten_single pieces single, Option.bind_eq_some_iff] at atSource
  obtain ⟨row, rowAt, head⟩ := atSource
  have lengths := List.Forall₂.length_eq rel
  have rowInside : s.frame.point.pc < pieces.length := (List.getElem?_eq_some_iff.mp rowAt).1
  rw [← lengths, List.length_zipIdx, ctxModule] at rowInside
  obtain ⟨ins, atIns⟩ : ∃ ins, site.lifted.input.m.code.val[s.frame.point.pc]? = some ins :=
    ⟨_, List.getElem?_eq_getElem rowInside⟩
  -- unit widths: the source PC of index `j` is `j`
  have offsetsAt : ∀ j, j ≤ site.lifted.input.m.code.val.length → site.context.offsets[j]? = some j := by
    intro j hj
    rw [offsetsEq]
    simp only [Frontend.instructionOffsets, List.getElem?_toArray]
    rw [scanl_unit _ _ (fun ins member => width_f0 (allF0 ins member)) 0 j hj, Nat.zero_add]
  have bytecodeEq : site.bytecode.val = s.frame.point.pc := by
    have sourcePc := site.sourcePc
    by_cases small : site.bytecode.val ≤ site.lifted.input.m.code.val.length
    · rw [offsetsAt _ small] at sourcePc
      exact Option.some.inj sourcePc
    · rw [offsetsEq] at sourcePc
      simp only [Frontend.instructionOffsets, List.getElem?_toArray] at sourcePc
      have := (List.getElem?_eq_some_iff.mp sourcePc).1
      rw [List.length_scanl] at this
      omega
  have atZip : (site.context.module.code.val.zipIdx)[s.frame.point.pc]? = some (ins, s.frame.point.pc) := by
    rw [List.getElem?_zipIdx, ctxModule, atIns]
    simp
  obtain ⟨row', rowAt', run⟩ := forall₂_getElem? rel atZip
  rw [rowAt] at rowAt'
  obtain rfl := Option.some.inj rowAt'
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨pc', pcAt, low⟩ := run
  rw [offsetsAt _ (by omega)] at pcAt
  obtain rfl := Option.some.inj pcAt
  obtain ⟨x, rfl⟩ := lower_single_f0 (allF0 ins (List.mem_of_getElem? atIns)) low
  simp only [List.head?_cons, Option.some.injEq] at head
  subst head
  refine ⟨ins, x, [], by rw [bytecodeEq]; exact atIns, low, rfl⟩

/-- **`PENDING-DECODES` on F0 programs.** One row before a placed block label the source fetches
the label's lowering, the jump to the next row. -/
theorem pendingDecodesF0 : PendingDecodesF0 := by
  intro World runtime core _ real lifted folded s t setting allowed label
  obtain ⟨site, index, instr, _, _, offAt, atIns, opcode⟩ := label
  obtain ⟨allF0, ctxModule, offsetsEq, -, pieces, piecesRun, fetchEq⟩ := placement_module_source setting allowed site
  have modAtom : s.frame.point.modAtom = site.context.modAtom := site.sourceMod
  have offsetsAt : ∀ j, j ≤ site.lifted.input.m.code.val.length → site.context.offsets[j]? = some j := by
    intro j hj
    rw [offsetsEq]
    simp only [Frontend.instructionOffsets, List.getElem?_toArray]
    rw [scanl_unit _ _ (fun ins member => width_f0 (allF0 ins member)) 0 j hj, Nat.zero_add]
  have indexInside := (List.getElem?_eq_some_iff.mp atIns).1
  rw [offsetsAt _ (by omega)] at offAt
  have pcEq : s.frame.point.pc = index.val := (Option.some.inj offAt).symm
  have rel := List.mapM_eq_some_iff_forall₂.mp piecesRun
  have single : ∀ r ∈ pieces, r.length = 1 := by
    intro r member
    obtain ⟨⟨ins, idx⟩, inZip, run⟩ := exists_of_forall₂_mem rel member
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, low⟩ := run
    have insMember : ins ∈ site.lifted.input.m.code.val := by
      rw [← ctxModule]
      exact List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp inZip)
    obtain ⟨x, rfl⟩ := lower_single_f0 (allF0 ins insMember) low
    rfl
  have atZip : (site.context.module.code.val.zipIdx)[index.val]? = some (instr, index.val) := by
    rw [List.getElem?_zipIdx, ctxModule, atIns]
    simp
  obtain ⟨row, rowAt, run⟩ := forall₂_getElem? rel atZip
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨pc', pcAt, low⟩ := run
  rw [offsetsAt _ (by omega)] at pcAt
  obtain rfl := Option.some.inj pcAt
  have opcodeVal : instr.opcode.val = 1 := by rw [opcode]; rfl
  have rowEq : row = [.reference (.jump (index.val + 1))] := by
    obtain ⟨is, ref, rfl⟩ := f0_lowered_reference
      (List.mem_map.mpr ⟨_, LiftAdmit.mem_label, opcodeVal.symm⟩) (by simp [LiftAdmit.dataOpcodes, opcodeVal]) low
    rw [lowered_label (.inl opcodeVal) ref]
    rfl
  have point : s.frame.point = ⟨site.context.modAtom, index.val⟩ := by
    rw [← modAtom, ← pcEq]
  rw [point, fetchEq, flatten_single pieces single, rowAt, rowEq]
  simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction, LiftSourceNames.resolveRecords]

/-- `coverageF0_of` with the two decode bridges proved on F0 programs. -/
theorem coverageF0_of_decoded (families : ∀ fam, FamilySitesF0 fam) (entries : EntryAgreeF0)
    (stopsF0 : StopsF0) (neverBlocks : NeverBlocksF0) : CoverageF0 :=
  coverageF0_of placementDecodesF0 pendingDecodesF0 families entries stopsF0 neverBlocks

end BeamcProofs.Top.LiftHopGeneric

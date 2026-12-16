import BeamcProofs.Top.LiftHopF0AtStop
import BeamcProofs.Top.ExcEdgeLanding
import BeamcProofs.Top.LiftHopF0Fetch
import BeamcProofs.Top.LiftHopF0Decodes

/-!
# The lifter's closure tail-call decision on admitted programs (`TailSitesExact`)

`FnLift.tail_after` (`ssa/lift.rs`) makes a `call_fun` / `call_fun2` a closure tail call when the
next instructions of its block are `[deallocate N] return` and the handler stack is empty. On an
admitted program (`LiftAdmit.Admitted`: no `deallocate`) at a placement whose source frame has no
handler, that is exactly "the next instruction is `return`": the placement stands strictly inside
its block (`FramePlacement.before_stop_of_not_label`), and a block ends at a label or at the
function end, where the code has a label or `int_code_end` (`LinkedLift.fi_end`), never a `return`.

`tailSitesOf beam link` reads that off the source: a point whose module and PC name a
`call_fun` / `call_fun2` followed by `return` (`TailSiteAt`). Every instruction of an admitted
module is one PC wide, so a module's PC is its bytecode index (`offsets_admitted`).
-/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok)

/-- A source point at a `call_fun` / `call_fun2` that the next instruction, a `return`, follows. -/
def TailSiteAt (beam : BeamcCore.Lift.beam.BeamProgram) (link : Frontend.Linkage) (pt : Point) : Prop :=
  ∃ (i idx : Nat) (m : beamc_core.beam.BeamModule) (ctx : Frontend.Context) (ins next : beamc_core.beam.BeamInstr),
    beam.modules.val[i]? = some m ∧
    Frontend.moduleContext link m (moduleLiterals link beam.modules.val i) = some ctx ∧
    ctx.modAtom = pt.modAtom ∧ ctx.offsets[idx]? = some pt.pc ∧
    m.code.val[idx]? = some ins ∧ (ins.opcode = 75#u16 ∨ ins.opcode = 178#u16) ∧
    m.code.val[idx + 1]? = some next ∧ next.opcode = BeamcCore.Lift.beam.opcodes.OP_RETURN

/-- **The tail sites of a source program** (`TailSiteAt`, decided classically). -/
noncomputable def tailSitesOf (beam : BeamcCore.Lift.beam.BeamProgram) (link : Frontend.Linkage) :
    Point → Bool :=
  fun pt => by classical exact decide (TailSiteAt beam link pt)

/-- In a module of one-PC instructions the PC of bytecode index `i` is `i`. -/
theorem scanl_widths_one {m : beamc_core.beam.BeamModule} :
    ∀ (l : List beamc_core.beam.BeamInstr) (a : Nat), (∀ ins ∈ l, Frontend.instructionWidth m ins = 1) →
      ∀ i ≤ l.length, (l.scanl (fun pc ins => pc + Frontend.instructionWidth m ins) a)[i]? = some (a + i)
  | [], a, _, i, hi => by
    have : i = 0 := by simpa using hi
    subst this; simp
  | x :: xs, a, w, i, hi => by
    cases i with
    | zero => simp
    | succ k =>
      rw [List.scanl_cons, List.getElem?_cons_succ, w x (List.mem_cons_self ..)]
      rw [scanl_widths_one xs (a + 1) (fun ins mem => w ins (List.mem_cons_of_mem _ mem)) k
        (by simp at hi; omega)]
      congr 1; omega

theorem offsets_admitted {m : beamc_core.beam.BeamModule}
    (f0 : ∀ ins ∈ m.code.val, LiftAdmit.Admitted ins) :
    ∀ i ≤ m.code.val.length, (Frontend.instructionOffsets m)[i]? = some i := by
  intro i hi
  unfold Frontend.instructionOffsets
  rw [List.getElem?_toArray]
  simpa using scanl_widths_one m.code.val 0 (fun ins mem => (f0 ins mem).width m) i hi

/-- A PC of an admitted module names one bytecode index. -/
theorem offsets_admitted_inj {m : beamc_core.beam.BeamModule}
    (f0 : ∀ ins ∈ m.code.val, LiftAdmit.Admitted ins) {i j pc : Nat}
    (hi : (Frontend.instructionOffsets m)[i]? = some pc) (hj : (Frontend.instructionOffsets m)[j]? = some pc) :
    i = j := by
  have len : (Frontend.instructionOffsets m).size = m.code.val.length + 1 := by
    simp [Frontend.instructionOffsets]
  have iIn : i ≤ m.code.val.length := by
    have := (Array.getElem?_eq_some_iff.mp hi).1; omega
  have jIn : j ≤ m.code.val.length := by
    have := (Array.getElem?_eq_some_iff.mp hj).1; omega
  rw [offsets_admitted f0 i iIn] at hi
  rw [offsets_admitted f0 j jIn] at hj
  exact (Option.some.inj hi).trans (Option.some.inj hj).symm

/-- The split tables of a placement, read against `ready.fi`. -/
theorem _root_.BeamcProofs.Sim.BeamToSsa.LiftMixed.FramePlacement.ends_fi {core : BeamcCore.Opt.ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) :
    LiftF0Split.EndsAtLabels site.lifted.input.m.code site.lifted.ready.fi site.state.bend := by
  obtain ⟨info, prepared⟩ := site.lifted.prepared
  obtain ⟨labels, split, _, splitRun, _, _, _, sameEnds, _, readyFi, _⟩ := LiftF0Split.prepared_frame prepared
  have tables := (LiftEdgeProduction.site_tables site.lifted site.emission).trans site.lifted.startTables
  have ends : site.state.bend = site.lifted.ready.bend := congrArg (fun x => x.2.2.2.1) tables
  obtain ⟨endsAt, -⟩ := LiftF0Split.split_ends_labels
    (self := LiftFunction.initialState site.lifted.input info labels) rfl rfl splitRun
  rw [ends, sameEnds, readyFi]
  exact endsAt

/-- **The tail decision at an admitted placement**: positive iff the next instruction is `return`. -/
theorem tail_after_admitted {core : BeamcCore.Opt.ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) (empty : site.state.hstack.val = [])
    (f0 : ∀ ins ∈ site.lifted.input.m.code.val, LiftAdmit.Admitted ins)
    (fiEx : ∃ ins, site.lifted.input.m.code.val[site.lifted.ready.fi.end.val]? = some ins ∧
      (ins.opcode = beamc_core.beam.opcodes.OP_LABEL ∨ ins.opcode = beamc_core.beam.opcodes.OP_INT_CODE_END))
    {ins : beamc_core.beam.BeamInstr} (insAt : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode = 75#u16 ∨ ins.opcode = 178#u16) {n : Usize}
    (run : FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok n) :
    0 < n.val ↔ ∃ next, site.lifted.input.m.code.val[site.bytecode.val + 1]? = some next ∧
      next.opcode = BeamcCore.Lift.beam.opcodes.OP_RETURN := by
  obtain ⟨endIns, endAt, endOp⟩ := fiEx
  have fiEnd : ∀ ins, site.lifted.input.m.code.val[site.lifted.ready.fi.end.val]? = some ins →
      ins.opcode = beamc_core.beam.opcodes.OP_LABEL ∨ ins.opcode = beamc_core.beam.opcodes.OP_INT_CODE_END := by
    intro ins insAt'
    rw [endAt] at insAt'
    obtain rfl := Option.some.inj insAt'
    exact endOp
  unfold FnLift.tail_after at run
  obtain ⟨j, hj, run⟩ := (bind_eq_ok _ _ _).mp run
  have jv : j.val = site.bytecode.val + 1 := add1_ok _ _ hj
  obtain ⟨stop, hstop, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨stopIn, stopEq⟩ := vidx_ok _ _ _ hstop
  have stopAt : site.state.bend.val[site.block.val]? = some stop := by
    rw [stopEq]; exact List.getElem?_eq_getElem stopIn
  have notLabel : ins.opcode ≠ beamc_core.beam.opcodes.OP_LABEL := by
    rcases op with e | e <;> rw [e] <;> (unfold beamc_core.beam.opcodes.OP_LABEL; decide)
  have below : site.bytecode.val < stop.val := site.before_stop_of_not_label stopAt insAt notLabel
  -- a `return` at the block end is impossible
  have notAtEnd : ∀ next, site.lifted.input.m.code.val[stop.val]? = some next →
      next.opcode ≠ BeamcCore.Lift.beam.opcodes.OP_RETURN := by
    intro next nextAt isRet
    rcases site.ends_fi site.block.val stop stopAt with ⟨_, atEnd⟩ | ⟨isLabel, _⟩
    · rw [atEnd] at nextAt
      rcases fiEnd next nextAt with e | e <;> rw [e] at isRet <;> revert isRet <;>
        simp [beamc_core.beam.opcodes.OP_LABEL, beamc_core.beam.opcodes.OP_INT_CODE_END,
          BeamcCore.Lift.beam.opcodes.OP_RETURN]
    · simp only [LiftF0Split.opAt, nextAt, Option.map_some, Option.some.injEq] at isLabel
      rw [isLabel] at isRet; revert isRet
      simp [beamc_core.beam.opcodes.OP_LABEL, BeamcCore.Lift.beam.opcodes.OP_RETURN]
  by_cases lt : j < stop
  · have ltv : j.val < stop.val := lt
    have stopLen : stop.val < site.lifted.input.m.code.val.length := by
      rcases site.ends_fi site.block.val stop stopAt with ⟨_, atEnd⟩ | ⟨isLabel, _⟩
      · rw [atEnd]; exact (List.getElem?_eq_some_iff.mp endAt).1
      · simp only [LiftF0Split.opAt, Option.map_eq_some_iff] at isLabel
        obtain ⟨x, xAt, _⟩ := isLabel
        exact (List.getElem?_eq_some_iff.mp xAt).1
    have biIn : j.val < site.lifted.input.m.code.val.length := by omega
    set bi := site.lifted.input.m.code.val[j.val] with biDef
    have biRun : alloc.vec.Vec.index (Std.core.slice.index.SliceIndexUsizeSlice beamc_core.beam.BeamInstr)
        site.lifted.input.m.code j = ok bi := by
      rw [alloc.vec.Vec.index_slice_index]
      unfold alloc.vec.Vec.index_usize
      have e : site.lifted.input.m.code[j.val]? = site.lifted.input.m.code.val[j.val]? := rfl
      rw [e, List.getElem?_eq_getElem biIn]
      try rfl
    have biAt : site.lifted.input.m.code.val[site.bytecode.val + 1]? = some bi := by
      rw [← jv]; exact List.getElem?_eq_getElem biIn
    have notDealloc : bi.opcode ≠ beamc_core.beam.opcodes.OP_DEALLOCATE := by
      intro e
      have member := (f0 bi (List.mem_of_getElem? biAt)).opcode_mem
      rw [e, LiftAdmit.opcodes_eq] at member
      revert member; simp [beamc_core.beam.opcodes.OP_DEALLOCATE]
    have hempty : alloc.vec.Vec.is_empty site.state.hstack = ok true := by
      simp [alloc.vec.Vec.is_empty, empty]
    by_cases ret : bi.opcode = BeamcCore.Lift.beam.opcodes.OP_RETURN
    · simp only [biRun, bind_ok, notDealloc, ↓reduceIte, lt, ret, hempty] at run
      change (if j < stop then (do
          let bi ← alloc.vec.Vec.index (Std.core.slice.index.SliceIndexUsizeSlice beamc_core.beam.BeamInstr)
            site.lifted.input.m.code j
          if bi.opcode = BeamcCore.Lift.beam.opcodes.OP_RETURN then (do
              let b1 ← alloc.vec.Vec.is_empty site.state.hstack
              if b1 = true then 0#usize + 1#usize else ok 0#usize)
            else ok 0#usize)
        else ok 0#usize) = ok n at run
      simp only [biRun, bind_ok, ↓reduceIte, lt, ret, hempty] at run
      have nv := add1_ok _ _ run
      exact ⟨fun _ => ⟨bi, biAt, ret⟩, fun _ => by rw [nv]; simp⟩
    · simp only [biRun, bind_ok, notDealloc, ↓reduceIte, lt, ret] at run
      change (if j < stop then (do
          let bi ← alloc.vec.Vec.index (Std.core.slice.index.SliceIndexUsizeSlice beamc_core.beam.BeamInstr)
            site.lifted.input.m.code j
          if bi.opcode = BeamcCore.Lift.beam.opcodes.OP_RETURN then (do
              let b1 ← alloc.vec.Vec.is_empty site.state.hstack
              if b1 = true then 0#usize + 1#usize else ok 0#usize)
            else ok 0#usize)
        else ok 0#usize) = ok n at run
      simp only [biRun, bind_ok, ↓reduceIte, lt, ret] at run
      obtain rfl := (Result.ok_injective run).symm
      refine ⟨fun h => by simp at h, fun ⟨next, nextAt, isRet⟩ => ?_⟩
      rw [biAt] at nextAt
      obtain rfl := Option.some.inj nextAt
      exact absurd isRet ret
  · have stopEqJ : stop.val = site.bytecode.val + 1 := by
      have : ¬ j.val < stop.val := lt
      omega
    simp only [lt, ↓reduceIte, bind_ok] at run
    have zero : n = 0#usize := by
      change (if j < stop then _ else ok 0#usize) = ok n at run
      simp only [lt, ↓reduceIte] at run
      exact (Result.ok_injective run).symm
    subst zero
    refine ⟨fun h => by simp at h, fun ⟨next, nextAt, isRet⟩ => ?_⟩
    rw [← stopEqJ] at nextAt
    exact absurd isRet (notAtEnd next nextAt)

/-- The atom a projected module row records is its name's (`preparedModule`). -/
private theorem prepared_atom {link : Frontend.Linkage} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {literals : Nat → List (Option FullVal)} {i : Nat} {m : beamc_core.beam.BeamModule}
    {entry : Nat × (LiftGuard.SourceProgram × LiftSourceNames.Names)}
    (atI : plan.prog.modules.val[i]? = some m)
    (row : LiftSourceNames.preparedModule link plan literals i = some entry) :
    Frontend.atomId link m 0 = some entry.1 := by
  unfold LiftSourceNames.preparedModule at row
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, atI, Option.some.injEq] at row
  obtain ⟨_, rfl, mc, _, atom, hatom, row⟩ := row
  split at row
  · cases row
  · obtain ⟨_, _, row⟩ := Option.bind_eq_some_iff.mp row
    split at row
    · obtain rfl := (Option.some.inj row)
      exact hatom
    · cases row

/-- **Distinct modules of a projected program have distinct name atoms** (`projectModules` keeps
its rows only when their atoms are distinct). -/
theorem projected_atoms_distinct {link : Frontend.Linkage} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames}
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    {i j a : Nat} {m m' : beamc_core.beam.BeamModule}
    (atI : plan.prog.modules.val[i]? = some m) (atJ : plan.prog.modules.val[j]? = some m')
    (namedI : Frontend.atomId link m 0 = some a) (namedJ : Frontend.atomId link m' 0 = some a) : i = j := by
  unfold LiftSourceNames.projectModules at projected
  obtain ⟨rows, assembled, rest⟩ := Option.bind_eq_some_iff.mp projected
  split at rest
  · rename_i nodup
    have rel := List.mapM_eq_some_iff_forall₂.mp assembled
    obtain ⟨ei, eiAt, eiRun⟩ := forall₂_getElem? rel (List.getElem?_range (List.getElem?_eq_some_iff.mp atI).1)
    obtain ⟨ej, ejAt, ejRun⟩ := forall₂_getElem? rel (List.getElem?_range (List.getElem?_eq_some_iff.mp atJ).1)
    have ai := (prepared_atom atI eiRun).symm.trans namedI
    have aj := (prepared_atom atJ ejRun).symm.trans namedJ
    have fi : (rows.map Prod.fst)[i]? = some a := by
      rw [List.getElem?_map, eiAt]; simp [Option.some.inj ai]
    have fj : (rows.map Prod.fst)[j]? = some a := by
      rw [List.getElem?_map, ejAt]; simp [Option.some.inj aj]
    obtain ⟨hi, ei'⟩ := List.getElem?_eq_some_iff.mp fi
    obtain ⟨hj, ej'⟩ := List.getElem?_eq_some_iff.mp fj
    exact (List.Nodup.getElem_inj_iff nodup).mp (ei'.trans ej'.symm)
  · cases rest

/-- **`TailSitesExact` for `tailSitesOf`** on a program of admitted modules whose module atoms are
distinct, at the source `ProgOf.prog core` names. -/
theorem tailSites_exact {core : BeamcCore.Opt.ssa.SsaProgram} [inst : ProgOf core]
    {beam : BeamcCore.Lift.beam.BeamProgram} {link : Frontend.Linkage}
    (named : inst.prog = some ⟨beam, link, moduleLiterals link beam.modules.val⟩)
    (f0 : ∀ m ∈ beam.modules.val, ∀ ins ∈ m.code.val, LiftAdmit.Admitted ins)
    (few : beam.modules.val.length ≤ 2 ^ 32)
    (atomsDistinct : ∀ (i j : Nat) (m m' : beamc_core.beam.BeamModule) (ctx ctx' : Frontend.Context),
      beam.modules.val[i]? = some m → beam.modules.val[j]? = some m' →
      Frontend.moduleContext link m (moduleLiterals link beam.modules.val i) = some ctx →
      Frontend.moduleContext link m' (moduleLiterals link beam.modules.val j) = some ctx' →
      ctx.modAtom = ctx'.modAtom → i = j) :
    TailSitesExact core (tailSitesOf beam link) := by
  intro s t site n plain uncaught ⟨ins, insAt, op⟩ run
  obtain ⟨i, atI, ctxRun⟩ := site.contextOrigin _ named
  change Frontend.moduleContext link site.lifted.input.m (moduleLiterals link beam.modules.val i) =
    some site.context at ctxRun
  have codeF0 := f0 _ (List.mem_of_getElem? atI)
  have offs : site.context.offsets = Frontend.instructionOffsets site.lifted.input.m :=
    moduleContext_offsets ctxRun
  -- no handler at the placement
  have empty : site.state.hstack.val = [] := by
    have act := site.handlers.1
    rw [uncaught, plain] at act
    simpa using (List.forall₂_nil_left_iff.mp act)
  have fiEx : ∃ ins, site.lifted.input.m.code.val[site.lifted.ready.fi.end.val]? = some ins ∧
      (ins.opcode = beamc_core.beam.opcodes.OP_LABEL ∨ ins.opcode = beamc_core.beam.opcodes.OP_INT_CODE_END) := by
    obtain ⟨info, prepared, origin⟩ := site.lifted.preparedRow
    obtain ⟨plan, prepareRun, mem, moduleAt, _⟩ := origin _ named
    obtain ⟨_, _, _, _, _, _, _, _, _, readyFi, _⟩ := LiftF0Split.prepared_frame prepared
    obtain ⟨found, foundAt, ending⟩ := LiftFuncRows.prepared_function_end prepareRun few mem moduleAt
    rw [readyFi]
    exact ⟨found, foundAt, ending⟩
  have key := tail_after_admitted site empty codeF0 fiEx insAt op run
  refine Iff.trans ?_ key.symm
  constructor
  · intro sel
    have sel' : TailSiteAt beam link s.point := by
      simpa [tailSitesOf] using sel
    obtain ⟨i2, idx2, m2, ctx2, ins2, next, atI2, ctx2Run, modEq, pcAt, ins2At, _, nextAt, isRet⟩ := sel'
    have sameI : i2 = i := atomsDistinct i2 i m2 _ ctx2 site.context atI2 atI ctx2Run ctxRun
      (modEq.trans (site.sourceMod))
    subst sameI
    rw [atI] at atI2
    obtain rfl := Option.some.inj atI2
    rw [ctxRun] at ctx2Run
    obtain rfl := Option.some.inj ctx2Run
    have sameIdx : idx2 = site.bytecode.val := by
      rw [offs] at pcAt
      have here := site.sourcePc
      rw [offs] at here
      exact offsets_admitted_inj codeF0 pcAt here
    subst sameIdx
    exact ⟨next, nextAt, isRet⟩
  · rintro ⟨next, nextAt, isRet⟩
    have sel : TailSiteAt beam link s.point :=
      ⟨i, site.bytecode.val, site.lifted.input.m, site.context, ins, next, atI, ctxRun,
        site.sourceMod.symm, site.sourcePc, insAt, op, nextAt, isRet⟩
    simpa [tailSitesOf] using sel

end BeamcProofs.Top.LiftHopGeneric

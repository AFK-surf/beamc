import BeamcProofs.Top.LiftHopF0AtStop
import BeamcProofs.Top.ExcEdgeLanding
import BeamcProofs.Top.LiftHopF0Fetch
import BeamcProofs.Top.LiftHopF0Decodes

/-!
# The lifter's closure tail-call decision on admitted programs (`TailSitesExact`)

`FnLift.tail_after` (`ssa/lift.rs`) makes a `call_fun` / `call_fun2` a closure tail call when the
next instructions of its block are `[deallocate N] return` and the handler stack is empty. At a
placement whose source frame has no handler, that is exactly "the next instructions are `return` or
`deallocate N` `return`" (`ReturnsNext`): the placement stands strictly inside its block
(`FramePlacement.before_stop_of_not_label`), and a block ends at a label or at the function end,
where the code has a label or `int_code_end` (`LinkedLift.fi_end`), never a `return` or a
`deallocate`.

`tailSitesOf beam link` reads that off the source: a point whose module and PC name a
`call_fun` / `call_fun2` followed by `return` or `deallocate N` `return` (`TailSiteAt`). Every instruction of an admitted
module is one PC wide, so a module's PC is its bytecode index (`offsets_admitted`).
-/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok)

/-- The next instructions after a closure call the lifter tail-calls through: `return`, or
`deallocate N` then `return` (`FnLift.tail_after`). -/
def ReturnsNext (code : List beamc_core.beam.BeamInstr) (k : Nat) : Prop :=
  ∃ next, code[k + 1]? = some next ∧
    (next.opcode = BeamcCore.Lift.beam.opcodes.OP_RETURN ∨
      (next.opcode = beamc_core.beam.opcodes.OP_DEALLOCATE ∧
        ∃ after, code[k + 2]? = some after ∧ after.opcode = BeamcCore.Lift.beam.opcodes.OP_RETURN))

/-- A source point at a `call_fun` / `call_fun2` followed by `return` or `deallocate N` `return`.
A purely syntactic test with no handler condition: its consumers read it only at uncaught
placements (`TailSitesExact` asserts it equals the lifter's `tail_after` only where the handler
stack is empty). That such a site never lies in a caught frame (erlc closes a `catch` / `try`
range with `catch_end` / `try_end` before any `return`) is a fact about the input, not proved. -/
def TailSiteAt (beam : BeamcCore.Lift.beam.BeamProgram) (link : Frontend.Linkage) (pt : Point) : Prop :=
  ∃ (i idx : Nat) (m : beamc_core.beam.BeamModule) (ctx : Frontend.Context) (ins : beamc_core.beam.BeamInstr),
    beam.modules.val[i]? = some m ∧
    Frontend.moduleContext link m (moduleLiterals link beam.modules.val i) = some ctx ∧
    ctx.modAtom = pt.modAtom ∧ ctx.offsets[idx]? = some pt.pc ∧
    m.code.val[idx]? = some ins ∧ (ins.opcode = 75#u16 ∨ ins.opcode = 178#u16) ∧
    ReturnsNext m.code.val idx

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

private theorem width_pos (m : beamc_core.beam.BeamModule) (ins : beamc_core.beam.BeamInstr) :
    1 ≤ Frontend.instructionWidth m ins := by
  unfold Frontend.instructionWidth
  split <;> omega

private theorem scanl_pos_le {m : beamc_core.beam.BeamModule} :
    ∀ (l : List beamc_core.beam.BeamInstr) (a i x : Nat),
      (l.scanl (fun pc ins => pc + Frontend.instructionWidth m ins) a)[i]? = some x → a + i ≤ x
  | [], a, i, x, h => by
    cases i with
    | zero => simp at h; omega
    | succ k => simp at h
  | hd :: tl, a, i, x, h => by
    cases i with
    | zero => simp at h; omega
    | succ k =>
      rw [List.scanl_cons, List.getElem?_cons_succ] at h
      have := scanl_pos_le tl (a + Frontend.instructionWidth m hd) k x h
      have := width_pos m hd
      omega

private theorem scanl_pos_strict {m : beamc_core.beam.BeamModule} :
    ∀ (l : List beamc_core.beam.BeamInstr) (a i j x y : Nat),
      i < j →
      (l.scanl (fun pc ins => pc + Frontend.instructionWidth m ins) a)[i]? = some x →
      (l.scanl (fun pc ins => pc + Frontend.instructionWidth m ins) a)[j]? = some y →
      x < y
  | [], _, i, j, _, _, lt, hi, hj => by
    cases i <;> simp at hi
    all_goals cases j <;> simp at lt hj
  | hd :: tl, a, i, j, x, y, lt, hi, hj => by
    cases i with
    | zero =>
      simp at hi; subst hi
      cases j with
      | zero => omega
      | succ k =>
        rw [List.scanl_cons, List.getElem?_cons_succ] at hj
        have := scanl_pos_le tl (a + Frontend.instructionWidth m hd) k y hj
        have := width_pos m hd
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        rw [List.scanl_cons, List.getElem?_cons_succ] at hi hj
        exact scanl_pos_strict tl (a + Frontend.instructionWidth m hd) i' j' x y (by omega) hi hj

/-- A PC of any decoded module names one bytecode index (`instructionWidth ≥ 1` everywhere). -/
theorem offsets_inj {m : beamc_core.beam.BeamModule} {i j pc : Nat}
    (hi : (Frontend.instructionOffsets m)[i]? = some pc)
    (hj : (Frontend.instructionOffsets m)[j]? = some pc) :
    i = j := by
  unfold Frontend.instructionOffsets at hi hj
  rw [List.getElem?_toArray] at hi hj
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact absurd (scanl_pos_strict m.code.val 0 i j pc pc lt hi hj) (Nat.lt_irrefl _)
  · exact eq
  · exact absurd (scanl_pos_strict m.code.val 0 j i pc pc gt hj hi) (Nat.lt_irrefl _)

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

/-- **The tail decision at an admitted placement**: positive iff the next instructions are
`return` or `deallocate N` `return` (`ReturnsNext`). -/
theorem tail_after_admitted {core : BeamcCore.Opt.ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) (empty : site.state.hstack.val = [])
    (fiEx : ∃ ins, site.lifted.input.m.code.val[site.lifted.ready.fi.end.val]? = some ins ∧
      (ins.opcode = beamc_core.beam.opcodes.OP_LABEL ∨ ins.opcode = beamc_core.beam.opcodes.OP_INT_CODE_END))
    {ins : beamc_core.beam.BeamInstr} (insAt : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode = 75#u16 ∨ ins.opcode = 178#u16) {n : Usize}
    (run : FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok n) :
    0 < n.val ↔ ReturnsNext site.lifted.input.m.code.val site.bytecode.val := by
  obtain ⟨endIns, endAt, endOp⟩ := fiEx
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
  -- the instruction at the block end is a label or `int_code_end`
  have atStop : ∀ x, site.lifted.input.m.code.val[stop.val]? = some x →
      x.opcode = beamc_core.beam.opcodes.OP_LABEL ∨ x.opcode = beamc_core.beam.opcodes.OP_INT_CODE_END := by
    intro x xAt
    rcases site.ends_fi site.block.val stop stopAt with ⟨_, atEnd⟩ | ⟨isLabel, _⟩
    · rw [atEnd, endAt] at xAt
      obtain rfl := Option.some.inj xAt
      exact endOp
    · simp only [LiftF0Split.opAt, xAt, Option.map_some, Option.some.injEq] at isLabel
      exact .inl isLabel
  have stopLen : stop.val < site.lifted.input.m.code.val.length := by
    rcases site.ends_fi site.block.val stop stopAt with ⟨_, atEnd⟩ | ⟨isLabel, _⟩
    · rw [atEnd]; exact (List.getElem?_eq_some_iff.mp endAt).1
    · simp only [LiftF0Split.opAt, Option.map_eq_some_iff] at isLabel
      obtain ⟨x, xAt, _⟩ := isLabel
      exact (List.getElem?_eq_some_iff.mp xAt).1
  have notRet : ∀ x, site.lifted.input.m.code.val[stop.val]? = some x →
      x.opcode ≠ BeamcCore.Lift.beam.opcodes.OP_RETURN := by
    intro x xAt isRet
    rcases atStop x xAt with e | e <;> rw [e] at isRet <;> revert isRet <;>
      simp [beamc_core.beam.opcodes.OP_LABEL, beamc_core.beam.opcodes.OP_INT_CODE_END,
        BeamcCore.Lift.beam.opcodes.OP_RETURN]
  have notDealloc : ∀ x, site.lifted.input.m.code.val[stop.val]? = some x →
      x.opcode ≠ beamc_core.beam.opcodes.OP_DEALLOCATE := by
    intro x xAt isDe
    rcases atStop x xAt with e | e <;> rw [e] at isDe <;> revert isDe <;>
      simp [beamc_core.beam.opcodes.OP_LABEL, beamc_core.beam.opcodes.OP_INT_CODE_END,
        beamc_core.beam.opcodes.OP_DEALLOCATE]
  have readAt : ∀ k : Usize, (h : k.val < site.lifted.input.m.code.val.length) →
      alloc.vec.Vec.index (Std.core.slice.index.SliceIndexUsizeSlice beamc_core.beam.BeamInstr)
        site.lifted.input.m.code k = ok site.lifted.input.m.code.val[k.val] := by
    intro k h
    rw [alloc.vec.Vec.index_slice_index]
    unfold alloc.vec.Vec.index_usize
    have e : site.lifted.input.m.code[k.val]? = site.lifted.input.m.code.val[k.val]? := rfl
    rw [e, List.getElem?_eq_getElem h]
    try rfl
  have hempty : alloc.vec.Vec.is_empty site.state.hstack = ok true := by
    simp [alloc.vec.Vec.is_empty, empty]
  -- the second read: positive iff it is a `return` inside the block
  have second : ∀ (j1 n0 : Usize), j1.val ≤ stop.val →
      (if j1 < stop then do
          let bi ← alloc.vec.Vec.index (Std.core.slice.index.SliceIndexUsizeSlice beamc_core.beam.BeamInstr)
            site.lifted.input.m.code j1
          if bi.opcode = BeamcCore.Lift.beam.opcodes.OP_RETURN then do
            let b1 ← alloc.vec.Vec.is_empty site.state.hstack
            if b1 then n0 + 1#usize else ok 0#usize
          else ok 0#usize
        else ok 0#usize) = ok n →
      (0 < n.val ↔ ∃ x, site.lifted.input.m.code.val[j1.val]? = some x ∧
        x.opcode = BeamcCore.Lift.beam.opcodes.OP_RETURN) := by
    intro j1 n0 le step
    by_cases lt1 : j1 < stop
    · have ltv : j1.val < stop.val := lt1
      have inside : j1.val < site.lifted.input.m.code.val.length := by omega
      rw [if_pos lt1, readAt j1 inside, bind_ok] at step
      by_cases ret : site.lifted.input.m.code.val[j1.val].opcode = BeamcCore.Lift.beam.opcodes.OP_RETURN
      · rw [if_pos ret, hempty, bind_ok, if_pos rfl] at step
        have v := UScalar.add_equiv n0 1#usize
        rw [step] at v
        simp at v
        refine ⟨fun _ => ⟨_, List.getElem?_eq_getElem inside, ret⟩, fun _ => ?_⟩
        have := v.2.1
        omega
      · rw [if_neg ret] at step
        obtain rfl := (Result.ok_injective step).symm
        refine ⟨fun h => by simp at h, fun ⟨x, xAt, isRet⟩ => ?_⟩
        rw [List.getElem?_eq_getElem inside] at xAt
        obtain rfl := Option.some.inj xAt
        exact absurd isRet ret
    · rw [if_neg lt1] at step
      obtain rfl := (Result.ok_injective step).symm
      have eq : j1.val = stop.val := by have : ¬ j1.val < stop.val := lt1; omega
      refine ⟨fun h => by simp at h, fun ⟨x, xAt, isRet⟩ => ?_⟩
      rw [eq] at xAt
      exact (notRet x xAt isRet).elim
  by_cases lt : j < stop
  · have ltv : j.val < stop.val := lt
    have biIn : j.val < site.lifted.input.m.code.val.length := by omega
    set bi := site.lifted.input.m.code.val[j.val] with biDef
    have biAt : site.lifted.input.m.code.val[site.bytecode.val + 1]? = some bi := by
      rw [← jv]; exact List.getElem?_eq_getElem biIn
    rw [if_pos lt, readAt j biIn, bind_ok] at run
    by_cases de : bi.opcode = beamc_core.beam.opcodes.OP_DEALLOCATE
    · rw [if_pos de] at run
      obtain ⟨⟨bm, j1, n1⟩, first, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨i1, i2⟩, inner, first⟩ := (bind_eq_ok _ _ _).mp first
      obtain ⟨j2, hj2, inner⟩ := (bind_eq_ok _ _ _).mp inner
      obtain ⟨n2, hn2, inner⟩ := (bind_eq_ok _ _ _).mp inner
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective inner)
      subst i1 i2
      try dsimp only at first
      obtain ⟨eb, ej, en⟩ : bm = _ ∧ j1 = j2 ∧ n1 = n2 := by
        have := Result.ok_injective first
        simp only [Prod.mk.injEq] at this
        exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
      subst bm j1 n1
      try dsimp only at run
      have j2v : j2.val = site.bytecode.val + 2 := by rw [add1_ok _ _ hj2, jv]
      have le : j2.val ≤ stop.val := by
        by_contra over
        have : j.val = stop.val := by omega
        exact notDealloc bi (by rw [← this]; exact List.getElem?_eq_getElem biIn) de
      rw [second j2 n2 le run]
      constructor
      · rintro ⟨x, xAt, isRet⟩
        exact ⟨bi, biAt, .inr ⟨de, x, by rw [← j2v]; exact xAt, isRet⟩⟩
      · rintro ⟨next, nextAt, ret | ⟨_, x, xAt, isRet⟩⟩
        · rw [biAt] at nextAt
          obtain rfl := Option.some.inj nextAt
          rw [de] at ret; revert ret
          simp [beamc_core.beam.opcodes.OP_DEALLOCATE, BeamcCore.Lift.beam.opcodes.OP_RETURN]
        · exact ⟨x, by rw [j2v]; exact xAt, isRet⟩
    · rw [if_neg de] at run
      obtain ⟨⟨bm, j1, n1⟩, first, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [bind_ok] at first
      try dsimp only at first
      obtain ⟨eb, ej, en⟩ : bm = _ ∧ j1 = j ∧ n1 = 0#usize := by
        have := Result.ok_injective first
        simp only [Prod.mk.injEq] at this
        exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
      subst bm j1 n1
      try dsimp only at run
      rw [second j 0#usize (by omega) run]
      constructor
      · rintro ⟨x, xAt, isRet⟩
        exact ⟨x, by rw [← jv]; exact xAt, .inl isRet⟩
      · rintro ⟨next, nextAt, ret | ⟨isDe, _⟩⟩
        · exact ⟨next, by rw [jv]; exact nextAt, ret⟩
        · rw [biAt] at nextAt
          obtain rfl := Option.some.inj nextAt
          exact absurd isDe de
  · have stopEqJ : stop.val = site.bytecode.val + 1 := by
      have : ¬ j.val < stop.val := lt
      omega
    rw [if_neg lt, bind_ok] at run
    try dsimp only at run
    have := second j 0#usize (by omega) run
    rw [this]
    constructor
    · rintro ⟨x, xAt, isRet⟩
      exact absurd isRet (notRet x (by rw [stopEqJ, ← jv]; exact xAt))
    · rintro ⟨next, nextAt, ret | ⟨isDe, _⟩⟩
      · exact absurd ret (notRet next (by rw [stopEqJ]; exact nextAt))
      · exact absurd isDe (notDealloc next (by rw [stopEqJ]; exact nextAt))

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

/-- **`TailSitesExact` for `tailSitesOf`** on a program of accepted modules whose module atoms are
distinct, at the source `ProgOf.prog core` names. -/
theorem tailSites_exact {core : BeamcCore.Opt.ssa.SsaProgram} [inst : ProgOf core]
    {beam : BeamcCore.Lift.beam.BeamProgram} {link : Frontend.Linkage}
    (named : inst.prog = some ⟨beam, link, moduleLiterals link beam.modules.val⟩)
    (f0 : ∀ m ∈ beam.modules.val, ∀ ins ∈ m.code.val, LiftAdmit.Certified ins)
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
  have key := tail_after_admitted site empty fiEx insAt op run
  refine Iff.trans ?_ key.symm
  constructor
  · intro sel
    have sel' : TailSiteAt beam link s.point := by
      simpa [tailSitesOf] using sel
    obtain ⟨i2, idx2, m2, ctx2, ins2, atI2, ctx2Run, modEq, pcAt, ins2At, _, returns⟩ := sel'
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
      exact offsets_inj pcAt here
    subst sameIdx
    exact returns
  · intro returns
    have sel : TailSiteAt beam link s.point :=
      ⟨i, site.bytecode.val, site.lifted.input.m, site.context, ins, atI, ctxRun,
        site.sourceMod.symm, site.sourcePc, insAt, op, returns⟩
    simpa [tailSitesOf] using sel

end BeamcProofs.Top.LiftHopGeneric

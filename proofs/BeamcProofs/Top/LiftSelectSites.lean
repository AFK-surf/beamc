import BeamcProofs.Sim.BeamToSsa.LiftBranchSites
import BeamcProofs.Sim.BeamToSsa.LiftClosedRows
import BeamcProofs.Sim.BeamToSsa.LiftLinkedSites
import BeamcProofs.Top.LiftReadPrefix

/-!
**G4 `select` family (workstream D), the table path (WIP).**

`select_val` / `select_tuple_arity` lower either to a `Switch` terminator (every key a switch key,
`SelectFinish.table`) or to a comparison chain plus a default jump (`SelectFinish.fallback`).
This file proves the table path at a live placement:

* `FramePlacement.closing_row`: a dispatch that closes the active row with a terminator leaves
  that row, with its prefix as the instructions, as the emitted row (`closed_row_final`);
* `FramePlacement.switch_fetch`: the linked program fetches the switch at the live target point,
  with the compacted, linked case edges.
-/

namespace BeamcProofs.Top.LiftSelectSites

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftBranchSites (LinkedCase)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok push_ok spec_iff_ok)

variable {World : Type}

set_option maxHeartbeats 400000

/-- `terminate` closes the active row with `term` and keeps everything else. -/
theorem terminate_fields {state after : FnLift} {term : ssa.SsaTerm}
    {current : U32} (active : state.cur = some current)
    (inside : current.val < state.blocks.val.length)
    (run : FnLift.terminate state term = ok after) :
    after = { state with blocks := after.blocks, cur := none } ∧
      after.blocks.val = state.blocks.val.set current.val { state.blocks.val[current.val] with term } := by
  have dereferenced : alloc.vec.Vec.deref state.blocks = state.blocks.slice := by
    apply Slice.ext
    exact BeamcProofs.Ssa.deref_val state.blocks
  obtain ⟨replacement, emitted, shape⟩ := LiftEmission.terminate_block_spec
    (alloc.vec.Vec.deref state.blocks) current term (by simpa only [BeamcProofs.Ssa.deref_val] using inside)
  rw [dereferenced] at emitted
  simp only [FnLift.terminate, alloc.vec.Vec.deref_mut, lift, bind_ok, active] at run
  change Std.bind (ssa.lift.terminate_block state.blocks.slice (some current) term) _ = _ at run
  rw [emitted, bind_ok] at run
  obtain rfl := (Result.ok_injective run).symm
  exact ⟨rfl, by simpa only [alloc.vec.Vec.val, BeamcProofs.Ssa.deref_val] using shape⟩

/-- A dispatch that only closes the active row (no instruction appended) with `term` leaves the
placement's prefix, terminated by `term`, as the emitted row. -/
theorem FramePlacement.closing_row {core : ssa.SsaProgram} {s t : Frame} (site : FramePlacement core s t)
    (fits32 : site.lifted.emitted.blocks.val.length < 2 ^ 32)
    {skip stop : Usize} {after : FnLift} {term : ssa.SsaTerm}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (closing : FnLift.terminate site.state term = ok after) :
    site.original = { site.prefixRow with term } := by
  have inside := (List.getElem?_eq_some_iff.mp site.prefixAt).1
  obtain ⟨fields, rows⟩ := terminate_fields site.active inside closing
  have closed : after.cur = none := by rw [fields]
  obtain ⟨next, width, suffix⟩ :=
    site.lifted.emitsIn_terminator site.emission site.active stopAt within dispatch closed
  have afterInside : site.current.val < after.blocks.val.length := by
    rw [rows, List.length_set]; exact inside
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active dispatch closed
    afterInside width suffix fits32
  have atAfter : after.blocks.val[site.current.val]? = some { site.prefixRow with term } := by
    have pre := site.prefixAt
    rw [List.getElem?_eq_getElem inside] at pre
    have here : site.state.blocks.val[site.current.val] = site.prefixRow := Option.some.inj pre
    rw [rows, List.getElem?_set_self inside, here]
  rw [atAfter, site.originalAt] at final
  exact Option.some.inj final

/-- **The linked switch at the live point.** When the dispatch at a placement closes the active
row with `Switch id kind cases …` and nothing else, the linked program fetches, at the live target
point, the select on `id`'s slot over the compacted and linked case edges. -/
theorem FramePlacement.switch_fetch {core : ssa.SsaProgram} {s t : Frame} (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (fits32 : site.lifted.emitted.blocks.val.length < 2 ^ 32)
    {skip stop : Usize} {after : FnLift}
    {id : ssa.ValId} {kind : ssa.SwitchKind} {cases : alloc.vec.Vec ssa.SwitchCase}
    {defaultTarget : U32} {defaultArgs : alloc.vec.Vec ssa.ValId}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (closing : FnLift.terminate site.state (.Switch id kind cases defaultTarget defaultArgs) = ok after) :
    ∃ (ids : alloc.vec.Vec U32) (defaultDense : U32) (updated : alloc.vec.Vec ssa.SwitchCase)
        (edges : List (FullVal × FullSsa.Edge)) (fallback : FullSsa.Edge),
      ids.val[defaultTarget.val]? = some defaultDense ∧
      CoreToFullSsa.edge site.fn site.base site.entry.params.val defaultDense defaultArgs.val = some fallback ∧
      updated.val.length = cases.val.length ∧
      (∀ (i : Nat) (c : ssa.SwitchCase), cases.val[i]? = some c → ∃ moved, updated.val[i]? = some moved ∧
        LiftEdges.RemappedCase (alloc.vec.Vec.deref ids) c moved) ∧
      List.Forall₂ (LinkedCase site.fn site.base site.entry.params.val) updated.val edges ∧
      program.fetch t.point = some (.select kind (CoreToFullSsa.operand site.entry.params.val id) edges fallback) := by
  have originalEq := FramePlacement.closing_row site fits32 stopAt within dispatch closing
  have term : site.original.term = .Switch id kind cases defaultTarget defaultArgs := by rw [originalEq]
  have sameInstrs : site.original.instrs = site.prefixRow.instrs := by rw [originalEq]
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, _, _, rank, remapped, finalAt, _, _, finalTerm, _⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  have finalEq : final = site.row := by
    rw [denseEq, site.rowAt] at finalAt
    exact (Option.some.inj finalAt).symm
  have rewriteTerm := remapped.2.2.2
  rw [term] at rewriteTerm
  obtain ⟨updated, defaultDense, shape, defaultAt, size, casesAt⟩ := LiftEdges.remap_switch rewriteTerm
  rw [denseEq] at finalAt
  obtain ⟨entry, edges, fallback, head, linked, linkedDefault, fetched⟩ :=
    LiftBranchSites.linked_switch site.lifted.installed (LiftSsaExt.module_function_at_of_callee unique site.linked)
      projected finalAt (finalTerm.trans shape)
  rw [site.entryAt] at head
  obtain rfl := Option.some.inj head
  refine ⟨ids, defaultDense, updated, edges, fallback,
    by simpa only [BeamcProofs.Ssa.deref_val] using defaultAt, linkedDefault, size, casesAt, linked, ?_⟩
  have offset : site.offset = site.row.instrs.val.length := by
    have lower := site.widthLower
    rw [site.offsetEq, ← sameInstrs]
    omega
  rw [site.targetPc, offset, ← finalEq]
  rw [finalEq] at fetched ⊢
  exact fetched

/-- **Select, table path, at a live placement.** The dispatch closes the row with the `Switch` on
the selector `id` (a register operand reads nothing), the selector's slot holds the source's
subject, and the source cases carry the switch keys. Then the step is a covered
`selectToLabel` site, given the landing of the chosen edge at its block label (`edge_placement`,
Front C G3b, Draft 12-12 04:00 UTC: an explicit premise until then). -/
theorem select_table_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (fits32 : site.lifted.emitted.blocks.val.length < 2 ^ 32)
    {skip stop : Usize} {after : FnLift}
    {id : ssa.ValId} {cases : alloc.vec.Vec ssa.SwitchCase}
    {defaultTarget : U32} {defaultArgs : alloc.vec.Vec ssa.ValId}
    {instruction : LiftGuard.SourceSelect} {value : FullVal} {sourceCases : List (FullVal × Nat)}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (closing : FnLift.terminate site.state (.Switch id instruction.kind cases defaultTarget defaultArgs) = ok after)
    (sourceAt : source.fetch s.frame.point = some (.select instruction))
    (subject : instruction.operand.read s.frame.regs = some value)
    (keys : instruction.readCases s.frame.regs = some sourceCases)
    (selector : (CoreToFullSsa.operand site.entry.params.val id).read t.frame.regs = some value)
    (paired : List.Forall₂ (fun (b : FullVal × Nat) (c : ssa.SwitchCase) => b.1 = LiftSsaExt.switchKey c.key)
      sourceCases cases.val)
    (landing : ∀ (edges : List (FullVal × FullSsa.Edge)) (fallback : FullSsa.Edge),
      program.fetch t.frame.point = some (.select instruction.kind
        (CoreToFullSsa.operand site.entry.params.val id) edges fallback) →
      List.Forall₂ (fun (b : FullVal × Nat) (e : FullVal × FullSsa.Edge) => b.1 = e.1) sourceCases edges →
      ∃ (writes : List (Nat × FullVal)) (finish : Frame) (count : Nat),
        LiftBranchTrace.EdgeWrites t (LiftSsaExt.selectDestination instruction.kind value edges fallback) writes ∧
        LandingPrefixAt program ((LiftBranchTrace.writeEdge t writes).atPc
          (LiftSsaExt.selectDestination instruction.kind value edges fallback).target).frame finish count ∧
        PendingBlockLabel core
          (s.atPc (LiftSsaExt.selectDestination instruction.kind value sourceCases instruction.fallback)).frame
          finish) :
    ∃ width, LocalStepSite runtime source program s t site width := by
  obtain ⟨ids, defaultDense, updated, edges, fallback, _, _, size, casesAt, linked, fetched⟩ :=
    FramePlacement.switch_fetch site projected unique fits fits32 stopAt within dispatch closing
  have keysEq : List.Forall₂ (fun (b : FullVal × Nat) (e : FullVal × FullSsa.Edge) => b.1 = e.1)
      sourceCases edges := by
    have l1 := paired.length_eq
    have l3 := linked.length_eq
    refine List.forall₂_iff_get.mpr ⟨by omega, fun i h₁ h₂ => ?_⟩
    have hc : i < cases.val.length := by omega
    have hu : i < updated.val.length := by omega
    have p := (List.forall₂_iff_get.mp paired).2 i h₁ hc
    have q := (List.forall₂_iff_get.mp linked).2 i hu h₂
    obtain ⟨d, at_, remapped⟩ := casesAt i _ (List.getElem?_eq_getElem hc)
    rw [List.getElem?_eq_getElem hu] at at_
    obtain rfl := Option.some.inj at_
    have sameKey : (updated.val.get ⟨i, hu⟩).key = (cases.val.get ⟨i, hc⟩).key := by
      have shape := remapped.1
      simp only [List.get_eq_getElem] at shape ⊢
      rw [shape]
    rw [p, q.1, sameKey]
  obtain ⟨writes, finish, count, written, path, label⟩ := landing edges fallback fetched keysEq
  exact ⟨_, .selectToLabel sourceAt subject keys fetched selector keysEq written path label⟩

/-- **The select dispatch with a register selector.** A successful dispatch of `select_val` /
`select_tuple_arity` whose selector operand is a register reads nothing: the selector's SSA value
holds the source subject at the live target point, and the dispatch ends either in the `Switch`
table or in the comparison chain plus a default jump, from the placement's own state. -/
theorem select_register_dispatch {core : ssa.SsaProgram} {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {skip : Usize} {after : FnLift} {ins : beam.BeamInstr} {operand : beam.BeamArg} {r : U32}
    {src : FullBeam.Src} {value : FullVal}
    (below : LiftReadPrefix.RegistersBelow site.state)
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 59#u16 ∨ ins.opcode = 60#u16)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (operandAt : ins.args.val[0]? = some operand)
    (register : FnLift.rid site.state operand = ok (some r))
    (decoded : site.context.src operand = some src) (subject : src.read s.frame.regs = some value)
    (inRange : LiftReadPrefix.ArgInRange site.state operand) :
    ∃ (id : ssa.ValId) (entries : Slice beam.BeamArg) (defaultTarget : ssa.BlockId)
        (defaultArgs : alloc.vec.Vec ssa.ValId) (cases : alloc.vec.Vec ssa.SwitchCase) (allKeys : Bool),
      (CoreToFullSsa.operand site.entry.params.val id).read t.frame.regs = some value ∧
      FnLift.switch_cases site.state site.lifted.input entries site.bytecode = ok (.Ok (cases, allKeys)) ∧
      LiftLiteral.SelectFinish site.state site.lifted.input ins id entries defaultTarget defaultArgs cases
        site.bytecode allKeys after := by
  obtain ⟨selected, _⟩ := LiftLiteral.select_dispatch_parts bytecode opcode dispatch
  obtain ⟨ins', operand', id, readState, _, entries, _, _, defaultTarget, defaultArgs, cases, allKeys,
    indexed, argAt, read, _, _, _, _, _, switched, finish⟩ := LiftLiteral.lift_select_parts selected
  obtain rfl := Result.ok_injective
    (indexed.symm.trans (LiftRegisters.indexed_of_getElem? _ _ _ bytecode))
  have argAt' := LiftRegisters.indexed_of_getElem? ins'.args 0#usize operand (by simpa using operandAt)
  obtain rfl := Result.ok_injective (argAt.symm.trans argAt')
  obtain ⟨rfl, _, selector⟩ := LiftReadPrefix.register_read site (LiftReadPrefix.ReadDone.start site below)
    register read decoded subject inRange
  exact ⟨id, entries, defaultTarget, defaultArgs, cases, allKeys, selector, switched, finish⟩

/-! ### The case keys (`SELECT-KEYS`) -/

/-- `LiftGuard.selectCases` (private), restated: the production scanner consumes pairs and ignores
a trailing unpaired entry. **Open (`SELECT-KEYS`):** `LiftGuard.decodeSelect` builds its cases with
the private copy, so a family proof cannot yet name them; making `LiftGuard.selectCases` public (or
adding this equation there) closes it. -/
def selectCases (ctx : Frontend.Context) : List beam.BeamArg → Option (List (FullBeam.Src × Nat))
  | key :: label :: tail => do
    return ((← ctx.src key), (← ctx.jumpTarget label)) :: (← selectCases ctx tail)
  | _ => some []

/-- The keys `switch_cases` collects when every key is a switch key, pair by pair. -/
inductive KeysSpec (atoms : Slice U32) : List beam.BeamArg → List ssa.SwitchCase → Prop
  | nil : KeysSpec atoms [] []
  | single (a : beam.BeamArg) : KeysSpec atoms [a] []
  | cons {key label : beam.BeamArg} {tail : List beam.BeamArg} {c : ssa.SwitchCase} {cs : List ssa.SwitchCase} :
      FnLift.switch_key atoms key = ok (some c.key) → KeysSpec atoms tail cs →
      KeysSpec atoms (key :: label :: tail) (c :: cs)

private theorem drop_pair {α : Type} {l : List α} {k : Nat} (inside : k + 1 < l.length) :
    l.drop k = l[k] :: l[k + 1] :: l.drop (k + 2) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]

theorem switch_cases_loop_keys (st : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize)
    {cases : alloc.vec.Vec ssa.SwitchCase} :
    ∀ (m : Nat) (acc : alloc.vec.Vec ssa.SwitchCase) (allKeys : Bool) (k : Usize),
      entries.val.length - k.val = m →
      FnLift.switch_cases_loop st s a bm mc s1 entries idx acc allKeys k = ok (.Ok (cases, true)) →
      allKeys = true ∧ ∃ rest, cases.val = acc.val ++ rest ∧
        KeysSpec (alloc.vec.Vec.deref mc.atom_map) (entries.val.drop k.val) rest := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro acc allKeys k remaining run
  unfold FnLift.switch_cases_loop at run
  rw [loop] at run
  obtain ⟨step, bodyRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [FnLift.switch_cases_loop.body] at bodyRun
  obtain ⟨k1, bumped, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
  have k1Val : k1.val = k.val + 1 := by
    have := UScalar.add_equiv k 1#usize
    rw [bumped] at this
    simpa using this.2.1
  split at bodyRun
  · rename_i inside
    have inside' : k.val + 1 < entries.val.length := by
      have : k1.val < (Slice.len entries).val := inside
      simpa [k1Val] using this
    obtain ⟨keyArg, keyAt, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    obtain ⟨key, keyRun, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    obtain ⟨labelArg, labelAt, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    obtain ⟨_, _, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    obtain ⟨r, _, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    obtain ⟨cf, branched, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    cases cf with
    | Break residual =>
      obtain ⟨r1, r1Run, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
      rw [← Result.ok_injective bodyRun] at run
      simp only at run
      obtain rfl := Result.ok_injective run
      cases residual with
      | Ok never => cases never
      | Err e =>
        simp only [Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at r1Run
        obtain ⟨_, _, r1Run⟩ := (bind_eq_ok _ _ _).mp r1Run
        cases Result.ok_injective r1Run
    | Continue val =>
      obtain ⟨target, args⟩ := val
      obtain ⟨⟨acc1, allKeys1⟩, collected, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
      obtain ⟨k2, bumped2, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
      rw [← Result.ok_injective bodyRun] at run
      have k2Val : k2.val = k.val + 2 := by
        have := UScalar.add_equiv k 2#usize
        rw [bumped2] at this
        simpa using this.2.1
      have rest : FnLift.switch_cases_loop st s a bm mc s1 entries idx acc1 allKeys1 k2 = ok (.Ok (cases, true)) := by
        unfold FnLift.switch_cases_loop
        exact run
      obtain ⟨keysOk, more, shape, spec⟩ := ih (entries.val.length - k2.val) (by omega) acc1 allKeys1 k2 rfl rest
      have keyIs : entries.val[k.val] = keyArg := by
        obtain ⟨_, equal⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ keyAt
        exact equal.symm
      have labelIs : entries.val[k.val + 1] = labelArg := by
        obtain ⟨_, equal⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ labelAt
        simpa [k1Val] using equal.symm
      rw [drop_pair inside', keyIs, labelIs]
      cases key with
      | none =>
        simp only at collected
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective collected)
        cases keysOk
      | some sk =>
        simp only at collected
        obtain ⟨pushed, pushRun, collected⟩ := (bind_eq_ok _ _ _).mp collected
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective collected)
        refine ⟨keysOk, { key := sk, target, args } :: more, ?_, ?_⟩
        · rw [shape, push_ok _ _ _ pushRun]
          simp
        · rw [k2Val] at spec
          exact .cons keyRun spec
  · rename_i over
    have over' : entries.val.length ≤ k.val + 1 := by
      have : ¬ k1.val < (Slice.len entries).val := over
      simp [k1Val] at this
      omega
    rw [← Result.ok_injective bodyRun] at run
    simp only at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aeneas.Std.core.result.Result.Ok.inj (Result.ok_injective run))
    refine ⟨rfl, [], by simp, ?_⟩
    rcases Nat.lt_or_ge k.val entries.val.length with lt | ge
    · have one : entries.val.drop k.val = [entries.val[k.val]] := by
        rw [List.drop_eq_getElem_cons lt, List.drop_of_length_le (by omega)]
      rw [one]
      exact .single _
    · rw [List.drop_of_length_le ge]
      exact .nil

/-- A switch key denotes the value of its decoded source operand. -/
theorem switch_key_value {atoms : alloc.vec.Vec U32} {ctx : Frontend.Context}
    (linked : ∀ (i : Nat) (g : U32), atoms.val[i]? = some g → Frontend.atomId ctx.link ctx.module i = some g.val)
    {key : beam.BeamArg} {sk : ssa.SwitchKey} {src : FullBeam.Src} {regs : RegFile} {v : FullVal}
    (run : FnLift.switch_key (alloc.vec.Vec.deref atoms) key = ok (some sk))
    (decoded : ctx.src key = some src) (read : src.read regs = some v) :
    v = LiftSsaExt.switchKey sk := by
  cases key with
  | LiteralInt x =>
    simp only [FnLift.switch_key] at run
    obtain ⟨b, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain rfl := Option.some.inj (Result.ok_injective run).symm
      simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate] at decoded
      subst decoded
      simp [FullBeam.Src.read] at read
      subst read
      rfl
    · cases Result.ok_injective run
  | Atom i =>
    simp only [FnLift.switch_key, lift, bind_ok] at run
    obtain ⟨g, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Option.some.inj (Result.ok_injective run).symm
    obtain ⟨bound, gAt⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ indexed
    have mapped : atoms.val[i.val]? = some g := by
      simp only [BeamcProofs.Ssa.deref_val, BeamcProofs.Ssa.cast_usize] at bound gAt
      rw [List.getElem?_eq_getElem bound, gAt]
    simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate,
      linked _ _ mapped] at decoded
    subst decoded
    simp [FullBeam.Src.read] at read
    subst read
    rfl
  | Unsigned x =>
    simp only [FnLift.switch_key] at run
    obtain ⟨bound, shifted, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨z, zRun, zVal, _⟩ := (spec_iff_ok _ _).1
      (U64.ShiftLeft_IScalar_spec 1#u64 59#i32 (by simp) (by simp))
    rw [zRun] at shifted
    obtain rfl := Result.ok_injective shifted
    have zSmall : z.val < 2 ^ 63 := by
      rw [zVal]
      simp [U64.size, Nat.shiftLeft_eq]
    split at run
    · rename_i small
      simp only [lift, bind_ok] at run
      obtain rfl := Option.some.inj (Result.ok_injective run).symm
      have xSmall : x.val < z.val := small
      have imm : Frontend.immediate ctx.link ctx.module ctx.literals (.Unsigned x) = some (.int x.val) := by
        simp only [Frontend.immediate]
        rw [if_pos (by omega)]
      simp [Frontend.Context.src, Frontend.source, Frontend.register, imm] at decoded
      subst decoded
      simp [FullBeam.Src.read] at read
      subst read
      simp only [LiftSsaExt.switchKey]
      rw [UScalar.hcast_val_eq]
      congr 1
      apply (Int.bmod_eq_of_le _ _).symm <;> simp <;> omega
    · cases Result.ok_injective run
  | _ => cases Result.ok_injective run

/-- The source cases read the switch keys, pair by pair. -/
theorem keys_paired {atoms : alloc.vec.Vec U32} {ctx : Frontend.Context}
    (linked : ∀ (i : Nat) (g : U32), atoms.val[i]? = some g → Frontend.atomId ctx.link ctx.module i = some g.val)
    {regs : RegFile} :
    ∀ {entries : List beam.BeamArg} {cs : List ssa.SwitchCase} {srcCases : List (FullBeam.Src × Nat)}
      {sourceCases : List (FullVal × Nat)},
      KeysSpec (alloc.vec.Vec.deref atoms) entries cs →
      selectCases ctx entries = some srcCases →
      srcCases.mapM (fun (key, pc) => (key.read regs).map (·, pc)) = some sourceCases →
      List.Forall₂ (fun (b : FullVal × Nat) (c : ssa.SwitchCase) => b.1 = LiftSsaExt.switchKey c.key)
        sourceCases cs := by
  intro entries cs srcCases sourceCases spec
  induction spec generalizing srcCases sourceCases with
  | nil =>
    intro decoded read
    simp [selectCases] at decoded
    subst decoded
    simp at read
    subst read
    exact .nil
  | single a =>
    intro decoded read
    simp [selectCases] at decoded
    subst decoded
    simp at read
    subst read
    exact .nil
  | @cons key label tail c cs keyRun _ ih =>
    intro decoded read
    simp only [selectCases, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at decoded
    obtain ⟨src, srcAt, pc, pcAt, rest, restAt, rfl⟩ := decoded
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Option.map_eq_some_iff] at read
    obtain ⟨⟨v, pc'⟩, ⟨v', vRead, same⟩, more, moreRead, rfl⟩ := read
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact .cons (switch_key_value linked keyRun srcAt vRead) (ih restAt moreRead)

end BeamcProofs.Top.LiftSelectSites

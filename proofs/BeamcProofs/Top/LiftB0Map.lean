import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftHopF0AtStop
import BeamcProofs.Top.LiftReadPrefix
import BeamcProofs.Top.LiftPrimDispatchSites
import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Top.LiftDstNames
import BeamcProofs.Sim.BeamToSsa.LiftClosedRows

/-! Batch-0 lift row L8 `get_map_elements/3` (158) at a frame placement.

The source lowers it to one fallible primitive (`Frontend.lowerStructured` 158:
`.exec .getMapElements (map :: keys) dsts (some fail)`): all keys found, it writes every
destination and advances; otherwise it jumps to the fail label. The lifter
(`lift.rs` `lift_get_map_elements`) reads the map and the keys (a silent operand prefix),
allocates one fresh id per destination, resolves the fail label through a trampoline block, emits
one `Prim { dsts, MapGetElements, map :: keys, fail }` into the active row and only then binds the
destination registers to the fresh ids (`write_element_dsts`, no row). So the target
writes nothing on the fail path, and on the success path the same results in the same order.
The site is `LocalStepSite.fallibleValues` when the lookup succeeds and
`LocalStepSite.fallibleJump` when it fails (one constructor per state, chosen by the actual
outcome). No `F0Only`, no opcode allowlist; the type annotation of a `TypedReg` source is read as
the register and trusted nowhere. -/

set_option maxHeartbeats 800000

namespace BeamcProofs.Top.LiftB0Map

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa.LiftBranchTrace (Prefix)

variable {World : Type}

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-! ### The dispatch -/

/-- **`get_map_elements` (158), the dispatch.** `lift_instr` hands the operands to
`lift_map_or_record`, which runs `lift_get_map_elements`; nothing is skipped. -/
theorem get_map_dispatch {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 158#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧
      FnLift.lift_get_map_elements state input (alloc.vec.Vec.deref ins.args) index = ok (.Ok (), after) := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  have dispatched : FnLift.lift_instr state input index block = (do
      let (r, next) ← FnLift.lift_map_or_record state input (alloc.vec.Vec.deref ins.args) 158#u16 index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch r
      match flow with
      | .Continue _ => ok (.Ok 0#usize, next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame beamc_core.CompileError) residual
        ok (err, next)) := by
    rw [FnLift.lift_instr, indexed, bind_ok, opcode]
    rfl
  rw [dispatched] at run
  obtain ⟨⟨status, next⟩, mor, run⟩ := (bind_eq_ok _ _ _).mp run
  cases status with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  | Ok value =>
    cases value
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨skipEq, rfl⟩ := run
    refine ⟨skipEq.symm, ?_⟩
    have chosen : FnLift.lift_map_or_record state input (alloc.vec.Vec.deref ins.args) 158#u16 index = (do
        let (r, self1) ← FnLift.lift_get_map_elements state input (alloc.vec.Vec.deref ins.args) index
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue _ => ok (core.result.Result.Ok (), self1)
        | .Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame beamc_core.CompileError) residual
          ok (r1, self1)) := by
      unfold FnLift.lift_map_or_record
      rfl
    rw [chosen] at mor
    obtain ⟨⟨status', next'⟩, got, mor⟩ := (bind_eq_ok _ _ _).mp mor
    cases status' with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at mor
    | Ok u =>
      cases u
      simp [core.result.Result.Insts.CoreOpsTry.branch] at mor
      subst mor
      exact got

/-! ### The emission of `lift_get_map_elements` -/

/-- **The stages of `lift_get_map_elements`.** It reads the map (operand 1), reads the keys and
allocates the destinations (`read_map_keys`, starting from `[map]` and no destinations),
resolves the fail label (operand 0) through a trampoline, appends one `Prim` with the cloned
destination list and the fail block, and binds the destinations (`write_element_dsts`). -/
theorem get_map_stages {state after : FnLift} {input : LiftInput} {args : Slice beam.BeamArg}
    {index : Usize}
    (run : FnLift.lift_get_map_elements state input args index = ok (.Ok (), after)) :
    ∃ (fieldsArg mapArg failArg : beam.BeamArg) (fields : Slice beam.BeamArg) (mapId : ssa.ValId)
      (mapState keysState trampState emitted : FnLift) (operands dsts : alloc.vec.Vec ssa.ValId)
      (label : U32) (failBlock : ssa.BlockId),
      Slice.index_usize args 2#usize = ok fieldsArg ∧
      BeamcCore.Lift.ssa.lift.list_of fieldsArg = ok fields ∧
      Slice.index_usize args 1#usize = ok mapArg ∧
      FnLift.read state input mapArg index = ok (.Ok mapId, mapState) ∧
      FnLift.read_map_keys mapState input fields
        (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [mapId])))
        (alloc.vec.Vec.new ssa.ValId) index = ok (.Ok (), keysState, operands, dsts) ∧
      Slice.index_usize args 0#usize = ok failArg ∧
      BeamcCore.Lift.ssa.lift.label_of failArg = ok label ∧
      FnLift.trampoline keysState input label index = ok (.Ok failBlock, trampState) ∧
      FnLift.emit trampState (.Prim dsts .MapGetElements operands (some failBlock)) = ok emitted ∧
      FnLift.write_element_dsts emitted input fields (alloc.vec.Vec.deref dsts) index = ok (.Ok (), after) := by
  unfold FnLift.lift_get_map_elements at run
  obtain ⟨fieldsArg, fieldsAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨fields, listed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨mu, muRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨mapArg, mapAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, mapState⟩, mapRead, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  | Ok mapId =>
    obtain ⟨cf, branched, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at branched
    obtain rfl := Result.ok_injective branched.symm
    simp only [alloc.boxed.BoxMaybeUninit.write, lift, bind_ok] at run
    obtain ⟨⟨r1, keysState, operands, dsts⟩, keysRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r1 with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    | Ok u =>
      cases u
      obtain ⟨cf1, branched1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective branched1.symm
      simp only at run
      obtain ⟨failArg, failAt, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨label, labelled, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨r2, trampState⟩, tramp, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r2 with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
      | Ok failBlock =>
        obtain ⟨cf2, branched2, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain rfl := Result.ok_injective branched2.symm
        simp only at run
        obtain ⟨cloned, cloneRun, run⟩ := (bind_eq_ok _ _ _).mp run
        have clonedEq : cloned = dsts := by
          obtain ⟨slice, copied, same⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
            (Slice.clone_spec (s := dsts.slice) (clone := ssa.ValId.Insts.CoreCloneClone.clone)
              (fun _ _ => rfl))
          unfold alloc.vec.CloneVec.clone at cloneRun
          change Std.bind (Slice.clone ssa.ValId.Insts.CoreCloneClone.clone dsts.slice) _ = _ at cloneRun
          rw [copied, bind_ok] at cloneRun
          rw [← Result.ok_injective cloneRun, ← same]
        subst clonedEq
        obtain ⟨emitted, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
        exact ⟨fieldsArg, mapArg, failArg, fields, mapId, mapState, keysState, trampState, emitted,
          operands, cloned, label, failBlock, fieldsAt, listed, mapAt, mapRead, keysRun, failAt,
          labelled, tramp, emitRun, run⟩

/-! ### The key reads (`read_map_keys`) -/

open BeamcProofs.Top.LiftReadPrefix in
/-- `new_val` only appends a type. -/
theorem new_val_mono {state after : FnLift} {ty : ssa.ValType} {id : ssa.ValId} {current : U32}
    (run : FnLift.new_val state ty = ok (id, after)) :
    Mono current state after ∧ after.val_types.val = state.val_types.val ++ [ty] := by
  have allocatedEq := LiftRegisters.value_allocation_shape run
  have types : after.val_types.val = state.val_types.val ++ [ty] := by
    unfold FnLift.new_val at run
    obtain ⟨types, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [lift, bind_ok] at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact BeamcProofs.Ssa.push_ok _ _ _ pushed
  refine ⟨⟨⟨[ty], types.symm⟩, by rw [allocatedEq], by rw [allocatedEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun r found => ⟨r, by rw [allocatedEq]; exact found, List.prefix_refl _⟩⟩, types⟩

open BeamcProofs.Top.LiftReadPrefix in
/-- The key loop is monotone in every outcome. -/
theorem read_map_keys_loop_mono {current : U32} (st : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (l : Slice beam.BeamArg)
    (keys dsts : alloc.vec.Vec ssa.ValId) (index k : Usize)
    {result : core.result.Result Unit beamc_core.CompileError} {final : FnLift}
    {keysF dstsF : alloc.vec.Vec ssa.ValId}
    (active : st.cur = some current)
    (run : FnLift.read_map_keys_loop st s a bm mc s1 l keys dsts index k = ok (result, final, keysF, dstsF)) :
    Mono current st final := by
  unfold FnLift.read_map_keys_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => Mono current st x.1) (fun y => Mono current st y.2.1)
    ?_ ?_ _ _ (Mono.refl _ _) run
  · rintro ⟨self, ks, ds, i⟩ ⟨self', ks', ds', i'⟩ held step
    simp only [FnLift.read_map_keys_loop.body] at step
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨arg, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, after⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cf, _, step⟩ := (bind_eq_ok _ _ _).mp step
      have readMono := read_mono read (held.fields.2.2.1.trans active)
      cases cf with
      | Continue val =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨vi, after2⟩, fresh, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        have same := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at same
        obtain ⟨rfl, _, _, _⟩ := same
        exact (held.trans readMono).trans (new_val_mono (current := current) fresh).1
      | Break residual =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨self, ks, ds, i⟩ ⟨r, final', ks', ds'⟩ held step
    simp only [FnLift.read_map_keys_loop.body] at step
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨arg, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r', after⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cf, _, step⟩ := (bind_eq_ok _ _ _).mp step
      have readMono := read_mono read (held.fields.2.2.1.trans active)
      cases cf with
      | Continue val =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      | Break residual =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        have same := Result.ok_injective step
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at same
        obtain ⟨_, rfl, _, _⟩ := same
        exact held.trans readMono
    · have same := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at same
      obtain ⟨_, rfl, _, _⟩ := same
      exact held

/-- Fresh destination ids: increasing, each at least `bound`. -/
def FreshIds (bound : Nat) (ids : List ssa.ValId) : Prop :=
  (ids.map (·.val)).Pairwise (· < ·) ∧ ∀ id ∈ ids, bound ≤ id.val

open BeamcProofs.Top.LiftReadPrefix in
/-- `new_val` keeps a read point: it only appends a type. -/
theorem ReadDone.new_val {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {site : FramePlacement core s.frame t.frame} {st after : FnLift} {row : ssa.SsaBlock}
    {u : State World} {ty : ssa.ValType} {id : ssa.ValId}
    (done : ReadDone site st row u) (run : FnLift.new_val st ty = ok (id, after)) :
    ReadDone site after row u := by
  have allocatedEq := LiftRegisters.value_allocation_shape run
  have types := (new_val_mono (current := site.current) run).2
  refine ⟨by rw [allocatedEq]; exact done.rowAt, done.grows, done.point, ?_, ?_, ?_, done.handlersTarget⟩
  · exact done.registers.transport (by rw [allocatedEq]) (by rw [allocatedEq])
  · intro i v found
    rw [allocatedEq] at found
    have := done.below i v found
    rw [types, List.length_append]
    omega
  · rw [allocatedEq]; exact done.frame

private theorem operands_kept' {entry : List ssa.ValId} {ids : List ssa.ValId} {bound : Nat}
    {before after : RegFile}
    (small : ∀ id ∈ ids, id.val < bound)
    (kept : ∀ id : ssa.ValId, id.val < bound →
      after (CoreToFullSsa.slot entry id) = before (CoreToFullSsa.slot entry id)) :
    (ids.map (CoreToFullSsa.operand entry)).mapM (FullSsa.Operand.read after) =
      (ids.map (CoreToFullSsa.operand entry)).mapM (FullSsa.Operand.read before) := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    have here : (CoreToFullSsa.operand entry id).read after = (CoreToFullSsa.operand entry id).read before := by
      simp only [CoreToFullSsa.operand, FullSsa.Operand.read]
      exact kept id (small id (List.mem_cons_self ..))
    simp only [List.map_cons, List.mapM_cons, here,
      ih (fun id member => small id (List.mem_cons_of_mem _ member))]

open BeamcProofs.Top.LiftReadPrefix in
/-- **The key reads.** From position `k = 2 j`, the loop reads the remaining keys (a silent prefix
that ends in a read point) and allocates one fresh, increasing destination id per key. -/
theorem read_map_keys_prefix {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (entries : Slice beam.BeamArg) {keyXs : List FullVal}
    (sources : ∀ (j : Nat) (arg : beam.BeamArg), entries.val[2 * j]? = some arg → 2 * j + 1 < entries.val.length →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ keyXs[j]? = some x)
    (width : keyXs.length = entries.val.length / 2)
    (inRange : ∀ a ∈ entries.val, ArgInRange site.state a)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {final : FnLift} {keysF dstsF : alloc.vec.Vec ssa.ValId} {rowF : ssa.SsaBlock}
    (rowAtF : final.blocks.val[site.current.val]? = some rowF)
    (laterF : rowF.instrs.val <+: site.original.instrs.val)
    (typesPrefixF : final.val_types.val <+: site.fn.val_types.val)
    (litsKeptF : final.new_lits.val <+: site.lifted.emitted.new_lits.val) :
    ∀ (m : Nat) (st : FnLift) (row : ssa.SsaBlock) (u : State World) (pre : List FullVal)
      (keys dsts : alloc.vec.Vec ssa.ValId) (k : Usize) (j : Nat),
      entries.val.length - k.val = m → k.val = 2 * j → k.val ≤ entries.val.length →
      ReadDone site st row u →
      (keys.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM (FullSsa.Operand.read u.frame.regs) =
        some (pre ++ keyXs.take j) →
      (∀ id ∈ keys.val, id.val < st.val_types.val.length) →
      FnLift.read_map_keys_loop st site.lifted.input.atoms site.lifted.input.extra site.lifted.input.m
        site.lifted.input.mc site.lifted.input.lits entries keys dsts site.bytecode k =
          ok (.Ok (), final, keysF, dstsF) →
      ∃ ready events, Prefix runtime program u ready events ∧ ReadDone site final rowF ready ∧
        (keysF.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
          (FullSsa.Operand.read ready.frame.regs) = some (pre ++ keyXs) ∧
        (∀ id : ssa.ValId, id.val < st.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val id) =
            u.frame.regs (CoreToFullSsa.slot site.entry.params.val id)) ∧
        ∃ fresh, dstsF.val = dsts.val ++ fresh ∧ FreshIds st.val_types.val.length fresh ∧
          fresh.length = keyXs.length - j := by
  have litsFit := site.lifted.fits.2
  have typesKeptF := types_kept_of_prefix typesPrefixF
  have valuesFitF := site.lifted.values_fit typesPrefixF
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro st row u pre keys dsts k j remaining kj within done keysRead keysNamed run
  have active : st.cur = some site.current := done.frame.1.trans site.active
  have toFinal := read_map_keys_loop_mono st _ _ _ _ _ entries keys dsts site.bytecode k active run
  unfold FnLift.read_map_keys_loop at run
  rw [loop] at run
  obtain ⟨step, bodyRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [FnLift.read_map_keys_loop.body] at bodyRun
  obtain ⟨i, iRun, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
  have iVal : i.val = k.val + 1 := by
    have := UScalar.add_equiv k 1#usize
    rw [iRun] at this
    simpa using this.2.1
  split at bodyRun
  · rename_i inside
    have inside' : k.val + 1 < entries.val.length := by
      have : i.val < (Slice.len entries).val := inside
      simpa [iVal] using this
    obtain ⟨arg, argAt, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    obtain ⟨⟨r, st1⟩, read, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    obtain ⟨cf, branched, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    have argAt' : entries.val[k.val]? = some arg := by
      obtain ⟨bound, equal⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ argAt
      rw [List.getElem?_eq_getElem bound, ← equal]
    cases cf with
    | Break residual =>
      obtain ⟨r1, r1Run, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
      rw [← Result.ok_injective bodyRun] at run
      simp only at run
      obtain ⟨failed, _⟩ := Prod.mk.inj (Result.ok_injective run)
      subst failed
      cases residual with
      | Ok never => cases never
      | Err e =>
        simp only [Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at r1Run
        obtain ⟨_, _, r1Run⟩ := (bind_eq_ok _ _ _).mp r1Run
        cases Result.ok_injective r1Run
    | Continue val =>
      obtain ⟨keys1, pushedKeys, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
      obtain ⟨⟨vi, st2⟩, fresh, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
      obtain ⟨dsts1, pushedDsts, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
      obtain ⟨k1, bumped, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
      rw [← Result.ok_injective bodyRun] at run
      have rest : FnLift.read_map_keys_loop st2 site.lifted.input.atoms site.lifted.input.extra site.lifted.input.m
          site.lifted.input.mc site.lifted.input.lits entries keys1 dsts1 site.bytecode k1 =
            ok (.Ok (), final, keysF, dstsF) := by
        unfold FnLift.read_map_keys_loop
        exact run
      have readOk : r = .Ok val := by
        cases r with
        | Ok w =>
          simp [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch] at branched
          rw [branched]
        | Err e =>
          simp [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch] at branched
      subst readOk
      have readFull : FnLift.read st site.lifted.input arg site.bytecode = ok (.Ok val, st1) := read
      have first := read_mono readFull active
      have allocated := new_val_mono (current := site.current) fresh
      have second := first.trans allocated.1
      have rest' := read_map_keys_loop_mono st2 _ _ _ _ _ entries keys1 dsts1 site.bytecode k1
        (second.fields.2.2.1.trans active) rest
      obtain ⟨row1, row1At, _⟩ := first.row row done.rowAt
      have row1At2 : st2.blocks.val[site.current.val]? = some row1 := by
        rw [LiftRegisters.value_allocation_shape fresh]; exact row1At
      obtain ⟨rowF', rowFAt, row1Grows⟩ := rest'.row row1 row1At2
      obtain rfl := Option.some.inj (rowFAt.symm.trans rowAtF)
      obtain ⟨src, x, decoded, value, xAt⟩ := sources j arg (by rw [← kj]; exact argAt') (by omega)
      have argRange : ArgInRange st arg := by
        have base := inRange arg (List.mem_of_getElem? argAt')
        have lay : st.lay = site.state.lay := done.frame.2.2.1
        cases arg <;> simp only [ArgInRange, lay] at base ⊢ <;> exact base
      have typesKept1 : ∀ (id : ssa.ValId) (ty : ssa.ValType), st1.val_types.val[id.val]? = some ty →
          site.fn.val_types.val[id.val]? = some ty := by
        intro id ty found
        obtain ⟨more, whole⟩ := allocated.1.types.trans rest'.types
        exact typesKeptF id ty (by rw [← whole, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]; exact found)
      obtain ⟨u1, run1, done1, read1, grows1⟩ := read_step site projected unique fits done readFull
        decoded value argRange linked ((allocated.1.lits.trans rest'.lits).trans litsKeptF) row1At
        (row1Grows.trans laterF) typesKept1 litsFit
        (by have := (second.types.trans rest'.types).length_le; omega)
      have done2 : ReadDone site st2 row1 u1 := ReadDone.new_val done1 fresh
      have k1Val : k1.val = k.val + 2 := by
        have := UScalar.add_equiv k 2#usize
        rw [bumped] at this
        simpa using this.2.1
      have keys1Val : keys1.val = keys.val ++ [val] := BeamcProofs.Ssa.push_ok _ _ _ pushedKeys
      have dsts1Val : dsts1.val = dsts.val ++ [vi] := BeamcProofs.Ssa.push_ok _ _ _ pushedDsts
      have viVal : vi.val = st1.val_types.val.length := by
        have := (LiftReadPrefix.new_val_shape fresh (by
          have := (allocated.1.types.trans rest'.types).length_le; omega)).2.2
        exact this
      have st2Len : st2.val_types.val.length = st1.val_types.val.length + 1 := by
        rw [allocated.2, List.length_append, List.length_singleton]
      obtain ⟨ready, events, runRest, doneF, readF, keptRest, freshRest, dstsF', freshIds, freshLen⟩ :=
        ih (m - 2) (by omega) st2 row1 u1 pre keys1 dsts1 k1 (j + 1)
          (by omega) (by omega) (by omega) done2
          (by
            rw [keys1Val, List.map_append, List.mapM_append,
              operands_kept' keysNamed grows1.kept, keysRead]
            simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, read1]
            rw [List.take_add_one, xAt]
            simp)
          (by
            intro id member
            rw [keys1Val] at member
            rcases List.mem_append.mp member with old | new
            · have := grows1.types.length_le; have := keysNamed id old; omega
            · simp only [List.mem_singleton] at new
              subst new
              have := grows1.named; omega)
          rest
      refine ⟨ready, [] ++ events, run1.append runRest, doneF, readF, fun id small => ?_,
        vi :: freshRest, ?_, ?_, ?_⟩
      · have := (second.types.length_le)
        rw [keptRest id (by omega), grows1.kept id small]
      · rw [dstsF', dsts1Val]; simp
      · refine ⟨?_, ?_⟩
        · simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun b member => ?_, freshIds.1⟩
          obtain ⟨id, idIn, rfl⟩ := List.mem_map.mp member
          have := freshIds.2 id idIn
          omega
        · intro id member
          rcases List.mem_cons.mp member with rfl | later
          · have := first.types.length_le; omega
          · have := freshIds.2 id later; have := first.types.length_le; omega
      · simp only [List.length_cons, freshLen]
        have : j < keyXs.length := by
          rw [width]; omega
        omega
  · rename_i over
    have over' : entries.val.length ≤ k.val + 1 := by
      have : ¬ i.val < (Slice.len entries).val := over
      simp [iVal] at this
      omega
    have same := Result.ok_injective bodyRun
    rw [← same] at run
    simp only at run
    have done' := Result.ok_injective run
    simp only [Prod.mk.injEq] at done'
    obtain ⟨_, rfl, rfl, rfl⟩ := done'
    obtain rfl := Option.some.inj (done.rowAt.symm.trans rowAtF)
    have takeAll : keyXs.take j = keyXs := List.take_of_length_le (by rw [width]; omega)
    refine ⟨u, [], Prefix.refl runtime program u, done, by rw [keysRead, takeAll], fun _ _ => rfl, [], by simp,
      ⟨List.Pairwise.nil, fun _ h => by simp at h⟩, ?_⟩
    simp only [List.length_nil]
    rw [width]; omega

/-! ### The destination writes -/

open BeamcProofs.Sim.BeamToSsa.LiftFrame (RegistersAgree RegistersSized Register)

private theorem slots_distinct' {state : FnLift} {a b : Register}
    (aRange : a.inRange state) (bRange : b.inRange state) (safe : b.unaliased state) (different : a ≠ b) :
    a.liftSlot state ≠ b.liftSlot state ∧ a.beamSlot ≠ b.beamSlot := by
  constructor <;> intro equal <;> apply different <;>
    cases a <;> cases b <;> simp only [Register.liftSlot, Register.beamSlot, Register.inRange, Register.unaliased] at * <;>
    first
      | (congr; exact UScalar.eq_of_val_eq (by omega))
      | omega

/-- **One destination write against an id newer than every live binding** (`registers_write_fresh`
with the freshness bound stated on the bindings): the source writes `dst`'s slot, the target the
id's slot, with the same value. -/
theorem registers_write_older {state after : FnLift} {entry : List ssa.ValId}
    {source target : RegFile} {dst : Register} {id : ssa.ValId} {value : FullVal}
    (dstRange : dst.inRange state) (aliasFree : dst.unaliased state)
    (layout : after.lay = state.lay)
    (written : after.regs.val = state.regs.val.set (dst.liftSlot state) (some id))
    (sized : RegistersSized state)
    (older : ∀ (i : Nat) (b : ssa.ValId), state.regs.val[i]? = some (some b) → b.val < id.val)
    (agree : RegistersAgree state entry source target) :
    RegistersAgree after entry (source.write dst.beamSlot value)
      (target.write (CoreToFullSsa.slot entry id) value) := by
  have inside : dst.liftSlot state < state.regs.val.length := sized.slot_inside dstRange
  obtain ⟨xs, ys, dxs, dys, fs, dfs⟩ := agree
  have related : ∀ r : Register, r.inRange state → ∀ bound,
      state.regs.val[r.liftSlot state]? = some (some bound) →
      source r.beamSlot = target (CoreToFullSsa.slot entry bound) := by
    intro r range bound binding
    cases r with
    | x index => exact xs index.val range bound binding
    | y index => exact ys index.val range bound binding
  have goal : ∀ r : Register, r.inRange state → ∀ bound,
      after.regs.val[r.liftSlot state]? = some (some bound) →
      source.write dst.beamSlot value r.beamSlot =
        target.write (CoreToFullSsa.slot entry id) value (CoreToFullSsa.slot entry bound) := by
    intro r range bound binding
    rw [written] at binding
    by_cases same : r = dst
    · subst r
      rw [List.getElem?_set_self inside] at binding
      obtain rfl := Option.some.inj (Option.some.inj binding)
      simp [RegFile.write]
    · obtain ⟨liftNe, beamNe⟩ := slots_distinct' range dstRange aliasFree same
      rw [List.getElem?_set_ne (Ne.symm liftNe)] at binding
      have lt : bound.val < id.val := older _ bound binding
      have slotNe : CoreToFullSsa.slot entry id ≠ CoreToFullSsa.slot entry bound := fun equal =>
        Nat.ne_of_gt lt (congrArg (·.val) (CoreToFullSsa.slot_injective entry equal))
      simp only [RegFile.write, if_neg (Ne.symm beamNe), if_neg slotNe]
      exact related r range bound binding
  have definedBefore : ∀ r : Register, r.inRange state → ∀ bound,
      state.regs.val[r.liftSlot state]? = some (some bound) → (source r.beamSlot).isSome := by
    intro r range bound binding
    cases r with
    | x index => exact dxs index.val range bound binding
    | y index => exact dys index.val range bound binding
  have defined : ∀ r : Register, r.inRange state → ∀ bound,
      after.regs.val[r.liftSlot state]? = some (some bound) →
      (source.write dst.beamSlot value r.beamSlot).isSome := by
    intro r range bound binding
    rw [written] at binding
    by_cases same : r = dst
    · subst r
      simp [RegFile.write]
    · obtain ⟨liftNe, beamNe⟩ := slots_distinct' range dstRange aliasFree same
      rw [List.getElem?_set_ne (Ne.symm liftNe)] at binding
      simp only [RegFile.write, if_neg (Ne.symm beamNe)]
      exact definedBefore r range bound binding
  have liftBelow : dst.liftSlot state < state.lay.nx.val + state.lay.ny.val := by
    cases dst <;> simp only [Register.liftSlot, Register.inRange] at dstRange ⊢ <;> omega
  have beamBelow := Register.unaliased_below_float aliasFree
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i range bound binding
    let index := UScalar.ofNatCore (ty := .U32) i (by
      have bound := state.lay.nx.bv.isLt
      rw [layout] at range
      exact Nat.lt_trans range bound)
    rw [layout] at range
    exact goal (.x index) range bound binding
  · intro i range bound binding
    let index := UScalar.ofNatCore (ty := .U32) i (by
      have bound := state.lay.ny.bv.isLt
      rw [layout] at range
      exact Nat.lt_trans range bound)
    rw [layout] at range binding
    exact goal (.y index) range bound binding
  · intro i range bound binding
    let index := UScalar.ofNatCore (ty := .U32) i (by
      have bound := state.lay.nx.bv.isLt
      rw [layout] at range
      exact Nat.lt_trans range bound)
    rw [layout] at range
    exact defined (.x index) range bound binding
  · intro i range bound binding
    let index := UScalar.ofNatCore (ty := .U32) i (by
      have bound := state.lay.ny.bv.isLt
      rw [layout] at range
      exact Nat.lt_trans range bound)
    rw [layout] at range binding
    exact defined (.y index) range bound binding
  · intro i range bound binding
    rw [layout] at range binding
    rw [written, List.getElem?_set_ne (by omega)] at binding
    have lt : bound.val < id.val := older _ bound binding
    have slotNe : CoreToFullSsa.slot entry id ≠ CoreToFullSsa.slot entry bound := fun equal =>
      Nat.ne_of_gt lt (congrArg (·.val) (CoreToFullSsa.slot_injective entry equal))
    simp only [RegFile.write, ite_eq_right (show dst.beamSlot ≠ 2049 + i by omega), ite_eq_right slotNe]
    exact fs i range bound binding
  · intro i range bound binding
    rw [layout] at range binding
    rw [written, List.getElem?_set_ne (by omega)] at binding
    simp only [RegFile.write, ite_eq_right (show dst.beamSlot ≠ 2049 + i by omega)]
    exact dfs i range bound binding

/-- The register slots after binding each `(register, id)` pair in order (later pairs overwrite
earlier ones: the last write wins). -/
def bindSlots (state : FnLift) (regs : List (Option ssa.ValId)) (pairs : List (Register × ssa.ValId)) :
    List (Option ssa.ValId) :=
  pairs.foldl (fun acc p => acc.set (p.1.liftSlot state) (some p.2)) regs

theorem bindSlots_length (state : FnLift) (regs : List (Option ssa.ValId))
    (pairs : List (Register × ssa.ValId)) : (bindSlots state regs pairs).length = regs.length := by
  induction pairs generalizing regs with
  | nil => rfl
  | cons p rest ih => simp only [bindSlots, List.foldl_cons] at ih ⊢; rw [ih]; simp

/-- **`write_element_dsts`.** Each destination `entries[2k+1]` names the register of the `k`-th pair,
bound in order to the `k`-th id; nothing but the register map changes. -/
theorem write_dsts {emitted after : FnLift} {input : LiftInput} {entries : Slice beam.BeamArg}
    {dsts : Slice ssa.ValId} {index : Usize} (pairs : List (Register × ssa.ValId))
    (ids : pairs.map Prod.snd = dsts.val)
    (regsAt : ∀ k (r : Register) (v : ssa.ValId), pairs[k]? = some (r, v) →
      ∃ b, entries.val[2 * k + 1]? = some b ∧ LiftDstNames.Names b r)
    (ranges : ∀ p ∈ pairs, p.1.inRange emitted) (sized : RegistersSized emitted)
    (run : FnLift.write_element_dsts emitted input entries dsts index = ok (.Ok (), after)) :
    after = { emitted with regs := after.regs } ∧ after.regs.val = bindSlots emitted emitted.regs.val pairs := by
  have width : pairs.length = dsts.val.length := by rw [← ids, List.length_map]
  simp only [FnLift.write_element_dsts, FnLift.write_element_dsts_loop] at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x => x.1 = { emitted with regs := x.1.regs } ∧
      x.1.regs.val = bindSlots emitted emitted.regs.val (pairs.take x.2.val) ∧ x.2.val ≤ pairs.length)
    (fun y => y.1 = .Ok () → y.2 = { emitted with regs := y.2.regs } ∧
      y.2.regs.val = bindSlots emitted emitted.regs.val pairs)
    ?_ ?_ _ _ ⟨rfl, by simp [bindSlots], by simp⟩ run rfl
  · rintro ⟨self, k⟩ ⟨self', k'⟩ ⟨selfEq, selfRegs, kLe⟩ step
    dsimp only at selfEq selfRegs kLe ⊢
    simp only [FnLift.write_element_dsts_loop.body] at step
    split at step
    · rename_i lt
      have lt' : k.val < pairs.length := by rw [width]; simpa using lt
      obtain ⟨i1, i1Run, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, i2Run, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨dest, destAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨value, valueAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, self1⟩, written, step⟩ := (bind_eq_ok _ _ _).mp step
      have i2Val : i2.val = 2 * k.val + 1 := by
        have m := UScalar.mul_equiv (2#usize : Usize) k
        have hm : UScalar.mul (2#usize : Usize) k = ok i1 := i1Run
        rw [hm] at m; simp at m
        have a := UScalar.add_equiv i1 1#usize
        rw [i2Run] at a; simp at a
        omega
      obtain ⟨⟨pr, pv⟩, pairAt⟩ : ∃ q, pairs[k.val]? = some q := ⟨_, List.getElem?_eq_getElem lt'⟩
      have destNames : LiftDstNames.Names dest pr := by
        obtain ⟨bound, equal⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ destAt
        obtain ⟨b, entryAt, names⟩ := regsAt k.val pr pv pairAt
        rw [← i2Val, List.getElem?_eq_getElem bound] at entryAt
        rw [equal, Option.some.inj entryAt]; exact names
      have valueEq : value = pv := by
        obtain ⟨bound, equal⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ valueAt
        have h : dsts.val[k.val]? = some pv := by
          rw [← ids, List.getElem?_map, pairAt]; rfl
        rw [List.getElem?_eq_getElem bound] at h
        rw [equal]; exact Option.some.inj h
      subst valueEq
      rw [destNames.write] at written
      have layEq : self.lay = emitted.lay := by rw [selfEq]
      have selfSized : RegistersSized self := by
        refine ⟨?_, ?_⟩ <;> rw [selfRegs, bindSlots_length]
        · rw [layEq]; exact sized.1
        · exact sized.2
      have range : pr.inRange self := by
        have := ranges (pr, value) (List.mem_of_getElem? pairAt)
        cases pr <;> simpa only [Register.inRange, layEq] using this
      have slotEq : pr.liftSlot self = pr.liftSlot emitted := by
        cases pr <;> simp only [Register.liftSlot, layEq]
      cases r with
      | Err e =>
        simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        change Std.bind (Std.bind (ok (core.convert.FromSame.from e))
          (fun e => ok (core.result.Result.Err e))) (fun e => ok (.done (e, self1))) = ok (ControlFlow.cont (self', k')) at step
        rw [bind_ok, bind_ok] at step
        cases Result.ok_injective step
      | Ok u =>
        cases u
        obtain ⟨shape, regsShape⟩ := LiftF0Sites.write_register range selfSized written
        simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨k1, bumped, step⟩ := (bind_eq_ok _ _ _).mp step
        have same := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        have k1Val : k1.val = k.val + 1 := by
          have a := UScalar.add_equiv k 1#usize
          rw [bumped] at a
          simp at a
          omega
        refine ⟨?_, ?_, by omega⟩
        · rw [shape, selfEq]
        · show self1.regs.val = _
          rw [regsShape, selfRegs, k1Val, List.take_add_one, List.getElem?_eq_getElem lt', slotEq]
          simp only [bindSlots, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [List.getElem?_eq_getElem lt', Option.some.injEq] at pairAt
          rw [pairAt]
    · cases Result.ok_injective step
  · rintro ⟨self, k⟩ ⟨r, final⟩ ⟨selfEq, selfRegs, kLe⟩ step okay
    dsimp only at selfEq selfRegs kLe okay ⊢
    simp only [FnLift.write_element_dsts_loop.body] at step
    split at step
    · obtain ⟨i1, i1Run, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, i2Run, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨dest, destAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨value, valueAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r', self1⟩, written, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r' with
      | Ok u =>
        simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      | Err e =>
        simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        change Std.bind (Std.bind (ok (core.convert.FromSame.from e))
          (fun e => ok (core.result.Result.Err e))) (fun e => ok (.done (e, self1))) = ok (ControlFlow.done (r, final)) at step
        rw [bind_ok, bind_ok] at step
        have same := Result.ok_injective step
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        cases okay
    · rename_i outside
      have outside' : ¬ k.val < dsts.val.length := by simpa using outside
      have over : pairs.length ≤ k.val := by rw [width]; omega
      have same := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      refine ⟨selfEq, ?_⟩
      rw [selfRegs, List.take_of_length_le over]

/-! ### Binding all destinations -/

theorem Register.liftSlot_of_lay {a b : FnLift} (same : a.lay = b.lay) (r : Register) :
    r.liftSlot a = r.liftSlot b := by
  cases r <;> simp only [Register.liftSlot, same]

theorem Register.inRange_of_lay {a b : FnLift} (same : a.lay = b.lay) {r : Register}
    (range : r.inRange b) : r.inRange a := by
  cases r <;> simpa only [Register.inRange, same] using range

theorem Register.unaliased_of_lay {a b : FnLift} (same : a.lay = b.lay) {r : Register}
    (safe : r.unaliased b) : r.unaliased a := by
  cases r <;> simpa only [Register.unaliased, same] using safe

theorem bindSlots_of_lay {a b : FnLift} (same : a.lay = b.lay) (regs : List (Option ssa.ValId))
    (pairs : List (Register × ssa.ValId)) : bindSlots a regs pairs = bindSlots b regs pairs := by
  unfold bindSlots
  congr 1
  funext acc q
  rw [Register.liftSlot_of_lay same]

/-- **All destination writes.** Binding the destinations in order to increasing ids newer than
every live binding keeps `RegistersAgree`: the source writes the destination registers in order
(`writeMany`, so a repeated register keeps its last value), the target the ids' slots. -/
theorem registers_bind_many {entry : List ssa.ValId} :
    ∀ (pairs : List (Register × ssa.ValId)) (values : List FullVal) (st after : FnLift)
      (source target : RegFile) (bound : Nat),
      pairs.length = values.length →
      (∀ p ∈ pairs, p.1.inRange st ∧ p.1.unaliased st) →
      RegistersSized st →
      (∀ (i : Nat) (b : ssa.ValId), st.regs.val[i]? = some (some b) → b.val < bound) →
      FreshIds bound (pairs.map Prod.snd) →
      RegistersAgree st entry source target →
      after.lay = st.lay → after.regs.val = bindSlots st st.regs.val pairs →
      ∃ sourceRegs, source.writeMany (pairs.map (·.1.beamSlot)) values = some sourceRegs ∧
        RegistersAgree after entry sourceRegs
          (((pairs.map (CoreToFullSsa.slot entry ·.2)).zip values).foldl
            (fun rs (slot, value) => rs.write slot value) target) := by
  intro pairs
  induction pairs with
  | nil =>
    intro values st after source target bound len _ _ _ _ agree lay regs
    cases values with
    | cons _ _ => simp at len
    | nil =>
      refine ⟨source, rfl, ?_⟩
      simp only [bindSlots, List.foldl_nil] at regs
      exact agree.transport regs lay
  | cons p rest ih =>
    intro values st after source target bound len ranges sized older fresh agree lay regs
    obtain ⟨r, id⟩ := p
    cases values with
    | nil => simp at len
    | cons v vs =>
      obtain ⟨rRange, rAlias⟩ := ranges (r, id) (List.mem_cons_self ..)
      obtain ⟨mid, midLay, midRegs⟩ : ∃ mid : FnLift, mid.lay = st.lay ∧
          mid.regs.val = st.regs.val.set (r.liftSlot st) (some id) :=
        ⟨{ st with regs := ⟨Slice.setAtNat st.regs.slice (r.liftSlot st) (some id)⟩ }, rfl,
          by simp [alloc.vec.Vec.val, Slice.setAtNat]⟩
      obtain ⟨pairwise, atLeast⟩ := fresh
      simp only [List.map_cons, List.pairwise_cons] at pairwise
      have idAtLeast : bound ≤ id.val := atLeast id (by simp)
      have older1 : ∀ (i : Nat) (b : ssa.ValId), st.regs.val[i]? = some (some b) → b.val < id.val :=
        fun i b h => Nat.lt_of_lt_of_le (older i b h) idAtLeast
      have agreeMid := registers_write_older (value := v) rRange rAlias midLay midRegs sized older1 agree
      have midSized : RegistersSized mid :=
        ⟨by rw [midRegs, List.length_set, midLay]; exact sized.1,
         by rw [midRegs, List.length_set]; exact sized.2⟩
      have midOlder : ∀ (i : Nat) (b : ssa.ValId), mid.regs.val[i]? = some (some b) → b.val < id.val + 1 := by
        intro i b h
        rw [midRegs] at h
        by_cases same : r.liftSlot st = i
        · subst same
          rw [List.getElem?_set_self (sized.slot_inside rRange)] at h
          cases Option.some.inj (Option.some.inj h)
          omega
        · rw [List.getElem?_set_ne same] at h
          exact Nat.lt_succ_of_lt (older1 i b h)
      have restFresh : FreshIds (id.val + 1) (rest.map Prod.snd) :=
        ⟨pairwise.2, fun x hx => Nat.succ_le_of_lt (pairwise.1 x.val (List.mem_map_of_mem hx))⟩
      have restRanges : ∀ p ∈ rest, p.1.inRange mid ∧ p.1.unaliased mid := fun p member =>
        have h := ranges p (List.mem_cons_of_mem _ member)
        ⟨Register.inRange_of_lay midLay h.1, Register.unaliased_of_lay midLay h.2⟩
      have restRegs : after.regs.val = bindSlots mid mid.regs.val rest := by
        rw [regs, bindSlots_of_lay midLay, midRegs]
        rfl
      obtain ⟨sourceRegs, written, agreeAfter⟩ := ih vs mid after (source.write r.beamSlot v)
        (target.write (CoreToFullSsa.slot entry id) v) (id.val + 1) (by simpa using len) restRanges midSized
        midOlder restFresh agreeMid (lay.trans midLay.symm) restRegs
      exact ⟨sourceRegs, written, agreeAfter⟩

open BeamcProofs.Top.LiftReadPrefix in
open BeamcProofs.Top.LiftPrimDispatchSites in
/-- **The successor after a multi-result primitive** (`prim_write_successor` for any number of
destinations): after the operand prefix `ready` and one primitive whose results bind the
destination registers in order to increasing ids newer than every live binding (`older`, `fresh`),
the next bytecode sits on the next row position, the source registers written in order
(`writeMany`) and the target's id slots bound. -/
theorem FramePlacement.prim_writes_successor {core : ssa.SsaProgram} [ProgOf core] {s t ready : State World}
    (site : FramePlacement core s.frame t.frame)
    {readState : FnLift} {readRow : ssa.SsaBlock} (done : ReadDone site readState readRow ready)
    {skip stop next : Usize} {after : FnLift} {nextRow : ssa.SsaBlock}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (step : next.val = site.bytecode.val + 1 + skip.val)
    (active : after.cur = some site.current)
    (nextAt : after.blocks.val[site.current.val]? = some nextRow)
    (sourcePc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1))
    (targetPc : ready.advance.frame.point =
      { t.frame.point with pc := t.frame.point.pc + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length) })
    (pairs : List (Register × ssa.ValId)) (values : List FullVal) (len : pairs.length = values.length)
    (ranges : ∀ p ∈ pairs, p.1.inRange site.state ∧ p.1.unaliased site.state)
    (layout : after.lay = site.state.lay)
    (written : after.regs.val = bindSlots site.state readState.regs.val pairs)
    (stack : after.hstack = site.state.hstack)
    {bound : Nat} (older : ∀ (i : Nat) (b : ssa.ValId), readState.regs.val[i]? = some (some b) → b.val < bound)
    (fresh : FreshIds bound (pairs.map Prod.snd))
    (handlersReady : FrameHandlersAgree site.context site.state s.frame ready.frame) :
    ∃ sourceRegs, s.frame.regs.writeMany (pairs.map (·.1.beamSlot)) values = some sourceRegs ∧
      FrameSite core (s.advance.withRegs sourceRegs).frame
        (ready.advance.withRegs
          (((pairs.map (CoreToFullSsa.slot site.entry.params.val ·.2)).zip values).foldl
            (fun rs (slot, value) => rs.write slot value) ready.frame.regs)).frame := by
  obtain ⟨_, sameRegs, sameLay, _, _, _⟩ := done.frame
  have sizedRead : RegistersSized readState := by
    obtain ⟨exact, small⟩ := site.registerWidth
    exact ⟨by rw [sameRegs, sameLay]; exact exact, by rw [sameRegs]; exact small⟩
  have rangesRead : ∀ p ∈ pairs, p.1.inRange readState ∧ p.1.unaliased readState := fun p member =>
    ⟨Register.inRange_of_lay sameLay (ranges p member).1, Register.unaliased_of_lay sameLay (ranges p member).2⟩
  obtain ⟨sourceRegs, sourceWritten, agree⟩ := registers_bind_many pairs values readState after
    s.frame.regs ready.frame.regs bound len rangesRead sizedRead older fresh
    done.registers (layout.trans sameLay.symm) (by rw [written, bindSlots_of_lay sameLay.symm])
  refine ⟨sourceRegs, sourceWritten, ⟨site.advance stopAt within dispatch step active nextAt sourcePc rfl
    targetPc agree (registers_sized_write site.registerWidth layout ?_) (handlers_advance handlersReady stack)⟩⟩
  rw [written, bindSlots_length, sameRegs]

end BeamcProofs.Top.LiftB0Map

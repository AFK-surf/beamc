import BeamcProofs.Top.LiftFloatDecode
import BeamcProofs.Top.LiftRecordFamilySites
import BeamcProofs.Top.LiftCleanEntry
import BeamcProofs.Top.PlacementFacts
import BeamcProofs.Sim.BeamToSsa.LiftBinaryFlags
import BeamcProofs.Top.LiftHopF0Stops

/-! # The F3 float instructions are continuing sites (F3)

`float_family_sites`: `LiftFamilySites.FamilySites`'s conclusion, from a clean entry, for every state
whose fetched source instruction runs a float primitive (`FloatSource`: opcodes 96–102,
`LiftFloatDecode.float_opcode`). It takes, of the program,
only `PlainBytecode`; the shared placement facts are theorems (`PlacementFacts`), and that the state is placed and catches nothing is proved (`LiftCleanEntry.placed_at_exec`). The float
instructions are part of the family `arith`, so this is not `FamilySites .arith`. A continuing site is simulated step by step by
`LiftMixed.ContinuingSite.simulate`: that is the step simulation of F3's continuing steps. A float instruction
that ends the run (a raise nothing catches) is a stop site (`float_family_stops`).

The site of each operand form is in `LiftFloatSites`, except a float literal loaded into a float
register: the lifter reads its bits from its pool and emits one `ConstFloatBits` of type `F64`
(`lift.rs` `read_f`), with no term read and no `FloatUnbox` (`float_literal_site`, here).
-/

namespace BeamcProofs.Top.LiftFloatFamilySites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftCleanEntry
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftFloatRegs
open BeamcProofs.Top.LiftFloatSites
open BeamcProofs.Top.LiftFloatDecode
open BeamcProofs.Top.LiftRecordFamilySites (dst_of_register arg_at read_one image_fixed)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)
open private evalIndependent from BeamcProofs.Spec.FullPrim
open private lit_at from BeamcProofs.Sim.BeamToSsa.LiftBinaryFlags

set_option maxHeartbeats 2000000

variable {World : Type}

/-! ## A float literal into a float register -/

/-- `read_f` of a module literal whose pool node is a float: its bits, one `ConstFloatBits`. -/
theorem read_f_literal_float {st after : FnLift} {input : LiftInput} {index : Usize} {i root : U32} {b : U64}
    {val : ssa.ValId} (rootRun : FnLift.lit_root st input i = ok root)
    (nodeRun : FnLift.lit st input root = ok (.FloatBits b))
    (run : FnLift.read_f st input (.LiteralRef i) index = ok (.Ok val, after)) :
    ∃ allocated, FnLift.new_val st .F64 = ok (val, allocated) ∧
      FnLift.emit allocated (.ConstFloatBits val b) = ok after := by
  simp only [FnLift.read_f, rootRun, nodeRun, bind_ok] at run
  obtain ⟨⟨d, allocated⟩, allocate, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨emitted, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain rfl := core.result.Result.Ok.inj same
  exact ⟨allocated, allocate, emitRun⟩

/-- `read_f` of a module literal whose pool node is no float: the term read, then `FloatUnbox`. -/
theorem read_f_literal_term {st : FnLift} {input : LiftInput} {index : Usize} {i : U32}
    (noFloat : ∀ root b, FnLift.lit_root st input i = ok root → FnLift.lit st input root ≠ ok (.FloatBits b)) :
    ∀ val after, FnLift.read_f st input (.LiteralRef i) index = ok (.Ok val, after) →
      ∃ v mid, FnLift.read st input (.LiteralRef i) index = ok (.Ok v, mid) ∧
        FnLift.prim1 mid .FloatUnbox (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [v])))
          .F64 none = ok (val, after) := by
  intro val after run
  simp only [FnLift.read_f] at run
  obtain ⟨root, rootRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨node, nodeRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases node
  case FloatBits b => exact absurd nodeRun (noFloat root b rootRun)
  all_goals
    simp only [bind_ok] at run
    obtain ⟨⟨res, mid⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases res with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok v =>
      obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := (Result.ok_injective cfRun).symm
      simp only [lift, bind_ok] at run
      obtain ⟨⟨vi, st2⟩, primRun, fin⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      obtain rfl := core.result.Result.Ok.inj h1
      exact ⟨v, mid, readRun, primRun⟩

/-- **The lifter's literal pool at a placement**: a module literal's root is inside the pool, and the pool
is a prefix of the program's. -/
theorem placed_pool
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {s t : Frame} (site : FramePlacement core s t) :
    (∀ {st : FnLift} {i root : U32}, FnLift.lit_root st site.lifted.input i = ok root →
      root.val < site.lifted.input.lits.val.length) ∧
    ∀ {k : Nat} {node : ssa.LitNode}, site.lifted.input.lits.val[k]? = some node →
      core.literals.val[k]? = some node := by
  obtain ⟨plan, prepared, -, -, begun, inCore⟩ := site.lifted.pool _ setting.prog
  have samePlan : plan = real.plan := by
    have h := prepared.symm.trans real.prepares
    have e := Result.ok_injective h
    injection e
  subst samePlan
  obtain ⟨plan', info, prepared', -, -, atCtx, -⟩ := site.lifted.origin _ setting.prog
  have samePlan' : plan' = real.plan := by
    have h := prepared'.symm.trans real.prepares
    have e := Result.ok_injective h
    injection e
  subst samePlan'
  have preparedWith : BeamcCore.Lift.ssa.program.lift_prepare_with_on_load real.beam false =
      ok (.Ok real.plan) := by
    have h := real.prepares
    unfold BeamcCore.Lift.ssa.program.lift_prepare at h
    exact h
  exact ⟨fun rootRun => Nat.lt_of_lt_of_le
      (LiftProgram.prepared_lit_root preparedWith (List.mem_of_getElem? atCtx) rootRun) begun.length_le,
    fun found => LiftLiteralArena.prefix_getElem? inCore found⟩

/-- A pool node read inside the pool is the program's node. -/
theorem placed_node
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {s t : Frame} (site : FramePlacement core s t)
    {st : FnLift} {k : U32} {node : ssa.LitNode} (inside : k.val < site.lifted.input.lits.val.length)
    (nodeRun : FnLift.lit st site.lifted.input k = ok node) : core.literals.val[k.val]? = some node := by
  have found : site.lifted.input.lits.val[k.val]? = some site.lifted.input.lits.val[k.val] :=
    List.getElem?_eq_getElem inside
  have same : site.lifted.input.lits.val[k.val] = node := Result.ok_injective ((lit_at found).symm.trans nodeRun)
  rw [same] at found
  exact (placed_pool setting site).2 found

/-- The node the lifter reads for a module literal, at any of its states, is the program's node at the
literal's root. -/
theorem placed_literal_node
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {s t : Frame} (site : FramePlacement core s t)
    {st : FnLift} {i root : U32} {node : ssa.LitNode}
    (rootRun : FnLift.lit_root st site.lifted.input i = ok root)
    (nodeRun : FnLift.lit st site.lifted.input root = ok node) :
    site.lifted.input.mc.lit_map.val[i.val]? = some root ∧ core.literals.val[root.val]? = some node := by
  refine ⟨?_, placed_node setting site ((placed_pool setting site).1 rootRun) nodeRun⟩
  simp only [FnLift.lit_root, lift, bind_ok] at rootRun
  obtain ⟨inside, rootAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ rootRun
  rw [← BeamcProofs.Ssa.cast_usize i, List.getElem?_eq_getElem inside, rootAt]

/-- Compaction leaves a constant row unchanged. -/
theorem set_instr_edge_float_bits {d : ssa.ValId} {b : U64} {ids : Slice U32} {updated : ssa.SsaInstr}
    (step : ssa.verify.set_instr_edge (.ConstFloatBits d b) ids = ok updated) : updated = .ConstFloatBits d b := by
  simp only [ssa.verify.set_instr_edge] at step
  exact (Result.ok_injective step).symm

/-- **`fmove` of a float literal into a float register, at a frame placement.** The lifter emits one
`ConstFloatBits` row (`read_f`); the source unboxes the literal's float. -/
theorem float_literal_site
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source)
    (site : FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.floatOpcode .move)
    {i root r : U32} {b : U64}
    (argS : Slice.index_usize ins.args.deref 0#usize = ok (.LiteralRef i))
    (argD : Slice.index_usize ins.args.deref 1#usize = ok (.FReg r))
    (rootRun : FnLift.lit_root site.state site.lifted.input i = ok root)
    (nodeRun : FnLift.lit site.state site.lifted.input root = ok (.FloatBits b))
    (rRange : FloatReg site.state r)
    (xNarrow : site.state.lay.nx.val ≤ 1024) (yNarrow : site.state.lay.ny.val ≤ 1025)
    {src : FullBeam.Src} (value : src.read s.frame.regs = some (.floatBits (UInt64.ofNat b.val)))
    (fetched : source.fetch s.frame.point = some (.reference (.exec .floatLoad [src] [2049 + r.val] none)))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    ExecOutcome runtime source program core s t := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨lowered, skipZero⟩ := LiftLiteral.float_dispatch_parts found opcode dispatch
  simp only [LiftLiteral.floatBody, LiftLiteral.lowerFMove, argS, argD, bind_ok,
    show LiftLiteral.floatRegister (.LiteralRef i) = false from rfl] at lowered
  simp only [LiftLiteral.floatRegister, LiftLiteral.moveFloatValue] at lowered
  obtain ⟨d, emitted, readFRun, rest⟩ := LiftLiteral.lift_continue_success lowered
  unfold LiftLiteral.writeOperand at rest
  obtain ⟨⟨⟩, final, writeRun, done0⟩ := LiftLiteral.lift_continue_success rest
  obtain ⟨_, hfa⟩ := Prod.mk.inj (Result.ok_injective done0)
  subst final
  obtain ⟨allocated, allocate, emitRun⟩ := read_f_literal_float rootRun nodeRun readFRun
  -- growth through the dispatch
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  have wideOf : ∀ st : FnLift, LiftEmissionGrowth.Names (2 ^ 32) (LiftEmissionGrowth.count st) st.regs.val := by
    intro st _ v _
    have : v.val < 2 ^ 32 := by scalar_tac
    omega
  have heldOf : ∀ st : FnLift, LiftEmissionGrowth.Keeps (2 ^ 32) st st := fun st =>
    ⟨rfl, le_refl _, .refl _, ⟨wideOf st, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl _, List.prefix_rfl,
      List.prefix_rfl⟩
  have allocPost := LiftEmissionGrowth.Worker.new_val _ _ (heldOf site.state) _ allocate
  have emitPost := LiftEmissionGrowth.Worker.emit _ _ allocPost.2.1 _ emitRun
  have writePost := LiftEmissionGrowth.Worker.write _ _ _ _ _ emitPost.1
    (show d.val < max (2 ^ 32) _ by have : d.val < 2 ^ 32 := by scalar_tac
                                    omega) _ writeRun
  have allocFields : allocated = { site.state with val_types := allocated.val_types } :=
    LiftRegisters.value_allocation_shape allocate
  obtain ⟨emitShape, emitRow⟩ := LiftLiteral.emit_fields emitRun
  have allocCur : allocated.cur = some site.current := by
    rw [allocFields]; exact site.active
  rw [allocCur] at emitRow
  obtain ⟨rowA, instrsN, rowAAt, emittedBlocks, instrsEq⟩ := emitRow
  have rowAEq : rowA = site.prefixRow := by
    have blocksEq : allocated.blocks = site.state.blocks := by rw [allocFields]
    rw [blocksEq, site.prefixAt] at rowAAt
    exact (Option.some.inj rowAAt).symm
  subst rowA
  have emittedLay : emitted.lay = site.state.lay := by
    rw [emitShape, allocFields]
  have emittedRegs : emitted.regs = site.state.regs := by
    rw [emitShape, allocFields]
  have sizedE : LiftFrame.RegistersSized emitted := by
    have w := site.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    rw [emittedRegs, emittedLay]; exact w
  have rRangeE : FloatReg emitted r := ⟨by rw [emittedLay]; exact rRange.inside⟩
  obtain ⟨writeShape, writeRegs⟩ := write_f_register sizedE rRangeE writeRun
  have readBelow : site.state.val_types.val.length < 2 ^ 32 := by
    have c2 := emitPost.2.1
    have c3 := writePost.2.1
    have c1 := allocPost.2.2.1
    simp only [LiftEmissionGrowth.count] at c1 c2 c3
    omega
  obtain ⟨_, allocTypes, dVal⟩ := LiftReadPrefix.new_val_shape allocate readBelow
  let nextRow : ssa.SsaBlock := { site.prefixRow with instrs := instrsN }
  have nextAt : after.blocks.val[site.current.val]? = some nextRow := by
    have inside : site.current.val < allocated.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAAt).1
    rw [writeShape]
    change emitted.blocks.val[site.current.val]? = _
    rw [emittedBlocks, List.getElem?_set_self inside]
  have afterActive : after.cur = some site.current := by
    rw [writeShape]; change emitted.cur = _; rw [emitShape]; exact allocCur
  have instrsVal : instrsN.val = site.prefixRow.instrs.val ++ [.ConstFloatBits d b] := instrsEq
  obtain ⟨next, nextIdx, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final', atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? = some (.ConstFloatBits d b) := by
    obtain ⟨suffix, complete⟩ := finalBody
    rw [Nat.add_zero, ← complete]
    change (instrsN.val ++ suffix)[site.prefixRow.instrs.val.length]? = _
    rw [instrsVal]
    simp
  -- the constant is `F64` in the installed function
  have dType : site.fn.val_types.val[d.val]? = some .F64 := by
    have kept : after.val_types = allocated.val_types := by
      rw [writeShape]; change emitted.val_types = _; rw [emitShape]
    refine LiftMixed.types_kept_of_prefix typesKept d .F64 ?_
    rw [kept, allocTypes, dVal]
    simp
  have done : LiftReadPrefix.ReadDone site site.state site.prefixRow t := LiftReadPrefix.ReadDone.start site
  obtain ⟨ids, updated, rowBody, step, _, lowered, atCode⟩ :=
    LiftB0BifCaught.FramePlacement.installed_at site projected located fits primAt
  obtain rfl := set_instr_edge_float_bits step
  rw [LiftSsaExt.Program.lower_reference (body := .prim ⟨.move, [.constant (.f64 (UInt64.ofNat b.val))],
      [CoreToFullSsa.slot site.entry.params.val d], none⟩)
    (by simp only [CoreToFullSsa.instr]
        rw [show CoreToFullSsa.Internal.valueType site.fn d = some .F64 from dType]
        rfl)
    rfl] at lowered
  obtain rfl := (Option.some.inj lowered).symm
  have targetAtPc : program.fetch t.frame.point = some (.reference (.prim ⟨.move,
      [.constant (.f64 (UInt64.ofNat b.val))], [CoreToFullSsa.slot site.entry.params.val d], none⟩)) := by
    simpa using atCode
  have layoutA : after.lay = site.state.lay := by rw [writeShape]; exact emittedLay
  have writtenRegs : after.regs.val = site.state.regs.val.set (fslot site.state r) (some d) := by
    rw [writeRegs, emittedRegs]; simp only [fslot, emittedLay]
  have stackA : after.hstack = site.state.hstack := by
    rw [writeShape]; change emitted.hstack = _
    rw [emitShape, allocFields]
  have targetPcA : t.advance.frame.point =
      { t.frame.point with pc := t.frame.point.pc + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length) } := by
    have lenN : nextRow.instrs.val.length = site.prefixRow.instrs.val.length + 1 := by
      change instrsN.val.length = _; rw [instrsVal]; simp
    show { t.frame.point with pc := t.frame.point.pc + 1 } = _
    rw [lenN]
    simp only
    congr 1
    omega
  have freshD : site.state.val_types.val.length ≤ d.val := by rw [dVal]
  have resume := FramePlacement.prim_write_successor_f (value := .f64 (UInt64.ofNat b.val)) site done
    stopAt within dispatch nextIdx afterActive nextAt (by rw [nextIdx, skipZero]; exact nextPc) targetPcA
    rRange xNarrow yNarrow layoutA writtenRegs stackA freshD site.handlers
  have srcsRead : [src].mapM (FullBeam.Src.read s.frame.regs) = some [FullVal.floatBits (UInt64.ofNat b.val)] := by
    rw [List.mapM_cons, value]; rfl
  have evalS : Prim.floatLoad.eval runtime s.currentModule s.process [.floatBits (UInt64.ofNat b.val)] =
      .values [.f64 (UInt64.ofNat b.val)] s.process [] := by simp [Prim.eval, evalIndependent]
  exact .ofValues fetched srcsRead evalS rfl ⟨_, .placed site (.fallibleValues (operands := [.constant (.f64 (UInt64.ofNat b.val))])
    (top := .reference .move) (args := [.floatBits (UInt64.ofNat b.val)])
    (inputs := [.f64 (UInt64.ofNat b.val)]) fetched
    (by rw [List.mapM_cons, value]; rfl)
    (show Prim.floatLoad.eval runtime s.currentModule s.process [.floatBits (UInt64.ofNat b.val)] =
        .values [.f64 (UInt64.ofNat b.val)] s.process [] by simp [Prim.eval, evalIndependent])
    rfl (LiftBranchTrace.Prefix.refl runtime program t) targetAtPc (.inl ⟨none, .reference _ _ _ _⟩)
    (by simp [FullSsa.Operand.read])
    (by simp [LiftSsaExt.Primitive.eval, Prim.eval, evalIndependent])
    rfl process (by simp [FullSsa.bindResults]) resume)⟩

/-! ## From the decoded instruction -/

/-- A source instruction that runs a float primitive. -/
def FloatSource : LiftGuard.SourceInstruction → Prop
  | .reference i => FloatInstr i
  | _ => False

theorem floatSource_family {instruction : LiftGuard.SourceInstruction} (float : FloatSource instruction) :
    instrFamily instruction = .arith := by
  cases instruction with
  | reference i =>
    cases i with
    | exec op _ _ _ => cases op <;> first | rfl | exact False.elim float
    | _ => exact False.elim float
  | _ => exact False.elim float

/-- A float source instruction is the image of the same lowered instruction: record resolution,
closure names and the closure-tail fold leave it unchanged. -/
theorem image_float {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {point : Point}
    {first instruction : LiftGuard.SourceInstruction} (image : SourceImage real point first instruction)
    (float : FloatSource instruction) : ∃ f, first = .reference f ∧ FloatInstr f ∧ instruction = .reference f := by
  unfold SourceImage at image
  cases first with
  | reference i =>
    cases i with
    | exec op a w fl =>
      cases op
      case makeFun f =>
        exfalso
        simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
        cases h : LiftSourceNames.canonicalPrimitive real.names (.makeFun f) with
        | none =>
          rw [h] at image
          subst image
          exact float
        | some mapped =>
          rw [h] at image
          subst image
          cases f <;> simp only [LiftSourceNames.canonicalPrimitive, Option.map_eq_some_iff,
            Option.some.injEq] at h
          all_goals first
            | (subst h; exact float)
            | (obtain ⟨_, _, rfl⟩ := h; exact float)
      all_goals
        subst image
        first
          | exact ⟨_, rfl, float, rfl⟩
          | exact False.elim float
    | callFun fn args mode =>
      exfalso
      simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
      subst image
      unfold LiftIndirect.foldInstruction at float
      split at float
      · split at float <;> exact float
      · exact float
    | _ => subst image; exact False.elim float
  | _ => subst image; exact False.elim float

/-- A float source instruction is lowered by `lowerInstruction`: `lowerSource`'s other pieces are
guards, data, selects, raises and trims. -/
theorem float_lowered {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {f : FullBeam.Instr}
    {rest : List LiftGuard.SourceInstruction}
    (lowered : LiftGuard.lowerSource ctx pc ins = some (.reference f :: rest)) :
    ∃ l, Frontend.lowerInstruction ctx pc ins = some (f :: l) ∧ rest = l.map .reference := by
  unfold LiftGuard.lowerSource at lowered
  split at lowered
  · rename_i l hl
    cases l with
    | nil => cases Option.some.inj lowered
    | cons g l' =>
      have e := Option.some.inj lowered
      simp only [List.map_cons, List.cons.injEq, LiftGuard.SourceInstruction.reference.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨l', hl, rfl⟩
  · exfalso
    repeat' split at lowered
    all_goals first
      | cases Option.some.inj lowered
      | (simp at lowered)

/-- The value of a module literal operand. -/
theorem src_literal {ctx : Frontend.Context} {i : U32} {sv : FullBeam.Src}
    (h : ctx.src (.LiteralRef i) = some sv) :
    ∃ v, sv = .lit v ∧ ctx.literals[i.val]? = some (some v) := by
  have mapped : (Frontend.immediate ctx.link ctx.module ctx.literals (.LiteralRef i)).map FullBeam.Src.lit =
      some sv := h
  obtain ⟨v, at_, rfl⟩ := Option.map_eq_some_iff.mp mapped
  exact ⟨v, rfl, Frontend.literalValue_resolves at_⟩

/-- What a placed float instruction needs beyond the shared placement facts. -/
structure FloatFacts {core : ssa.SsaProgram} [ProgOf core] {s t : Frame} (site : FramePlacement core s t) :
    Prop where
  /-- No caught exception is pending. -/
  uncaught : s.caught = none
  /-- The X area is at most `MAX_REG` wide (`M1-X-NARROW`). -/
  xNarrow : site.state.lay.nx.val ≤ 1024
  /-- The Y area is at most `MAX_REG + 1` wide. -/
  yNarrow : site.state.lay.ny.val ≤ 1025

/-- **A placed float instruction is a continuing site**, from its decoding. -/
theorem float_decoded
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (facts : FloatFacts site)
    (below : ∀ arg ∈ ins.args.val, RegisterBelow site.state.lay arg)
    {f : FullBeam.Instr} {l : List FullBeam.Instr}
    (low : Frontend.lowerInstruction site.context s.frame.point.pc ins = some (f :: l)) (float : FloatInstr f)
    (fetched : source.fetch s.frame.point = some (.reference f))
    (nextOf : l = [] → site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (moves : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    ExecOutcome runtime source program core s t := by
  have range := float_opcode low rfl float
  have cases4 : ins.opcode.val = 96 ∨ ins.opcode.val = 97 ∨ (98 ≤ ins.opcode.val ∧ ins.opcode.val ≤ 101) ∨
      ins.opcode.val = 102 := by omega
  rcases cases4 with op | op | ⟨lo, hi⟩ | op
  · have opcode : ins.opcode = LiftLiteral.floatOpcode .move := UScalar.eq_of_val_eq (by rw [op]; rfl)
    rcases lower_fmove op low with ⟨a, dstArg, d, args, dDec, e⟩ | ⟨srcArg, r, sv, args, kind, srcDec, e⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj e
      obtain ⟨dst, names, rfl, dstRange, aliasFree⟩ :=
        dst_of_register dDec facts.xNarrow (below dstArg (by rw [args]; simp))
      exact float_box_site setting site stopAt within found opcode (arg_at (by simp [args]))
        (arg_at (by simp [args])) names ⟨below (.FReg a) (by rw [args]; simp)⟩ dstRange aliasFree fetched
        (nextOf rfl) process moves
    · obtain ⟨rfl, rfl⟩ := List.cons.inj e
      have argS : Slice.index_usize ins.args.deref 0#usize = ok srcArg := arg_at (by simp [args])
      have argD : Slice.index_usize ins.args.deref 1#usize = ok (.FReg r) := arg_at (by simp [args])
      have rRange : FloatReg site.state r := ⟨below (.FReg r) (by rw [args]; simp)⟩
      have inRange := argInRange_of_registerBelow (below srcArg (by rw [args]; simp))
      obtain ⟨x, value⟩ := read_one fetched moves
      rcases kind with reg | ⟨i, rfl⟩
      · refine float_load_site setting site stopAt within found opcode argS argD ?_
          (read_f_register_source reg) linked inRange rRange facts.xNarrow facts.yNarrow srcDec value fetched
          (nextOf rfl) process moves
        rcases reg with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
      · by_cases literal : ∃ root b, FnLift.lit_root site.state site.lifted.input i = ok root ∧
            FnLift.lit site.state site.lifted.input root = ok (.FloatBits b)
        · obtain ⟨root, b, rootRun, nodeRun⟩ := literal
          obtain ⟨mapped, inPool⟩ := placed_literal_node setting site rootRun nodeRun
          obtain ⟨v, rfl, resolved⟩ := src_literal srcDec
          have bits := linked.literals i.val root v mapped resolved
          rw [CoreToFullSsa.programLink_literal_floatBits inPool] at bits
          obtain rfl := Option.some.inj bits
          exact float_literal_site setting site stopAt within found opcode argS argD rootRun nodeRun rRange
            facts.xNarrow facts.yNarrow rfl fetched (nextOf rfl) process
        · exact float_load_site setting site stopAt within found opcode argS argD rfl
            (read_f_literal_term fun root b rootRun nodeRun => literal ⟨root, b, rootRun, nodeRun⟩)
            linked inRange rRange facts.xNarrow facts.yNarrow srcDec value fetched (nextOf rfl) process moves
  · have opcode : ins.opcode = LiftLiteral.floatOpcode .convert := UScalar.eq_of_val_eq (by rw [op]; rfl)
    obtain ⟨srcArg, r, sv, args, srcDec, e⟩ := lower_fconv op low
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    obtain ⟨x, value⟩ := read_one fetched moves
    exact float_convert_site setting codeFits site facts.uncaught stopAt within found opcode
      (arg_at (by simp [args])) (arg_at (by simp [args])) linked
      (argInRange_of_registerBelow (below srcArg (by rw [args]; simp))) ⟨below (.FReg r) (by rw [args]; simp)⟩
      facts.xNarrow facts.yNarrow srcDec value fetched (nextOf rfl) process moves
  · obtain ⟨kind, fail, a, b, r, opEq, args, e⟩ := lower_float_binary lo hi low
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact float_binary_site setting codeFits site facts.uncaught stopAt within found
      (UScalar.eq_of_val_eq opEq) (arg_at (by simp [args])) (arg_at (by simp [args])) (arg_at (by simp [args]))
      ⟨below (.FReg a) (by rw [args]; simp)⟩ ⟨below (.FReg b) (by rw [args]; simp)⟩
      ⟨below (.FReg r) (by rw [args]; simp)⟩ facts.xNarrow facts.yNarrow (by cases kind <;> rfl) fetched
      (nextOf rfl) process moves
  · have opcode : ins.opcode = LiftLiteral.floatOpcode .negate := UScalar.eq_of_val_eq (by rw [op]; rfl)
    obtain ⟨fail, a, r, args, e⟩ := lower_fnegate op low
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact float_negate_site setting codeFits site facts.uncaught stopAt within found opcode
      (arg_at (by simp [args])) (arg_at (by simp [args])) ⟨below (.FReg a) (by rw [args]; simp)⟩
      ⟨below (.FReg r) (by rw [args]; simp)⟩ facts.xNarrow facts.yNarrow fetched (nextOf rfl) process moves

/-! ## The family theorem -/

/-- **The outcome of the F3 float instructions**: on a `PlainBytecode` program, from a clean entry, at every reachable agreeing pair
whose source instruction is one of them and is not stuck, it continues or raises (`ExecOutcome`). -/
def FloatOutcomes : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry : State World),
    Setting runtime core real lifted folded → PlainBytecode real.beam → CleanEntry entry →
    ∀ (s t : State World) (instruction : LiftGuard.SourceInstruction),
      Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s →
      folded.fetch s.frame.point = some instruction →
      FloatSource instruction →
      StatesAgree core lifted s t →
      LiftGuard.sourceStep runtime folded s ≠ .stuck →
      ExecOutcome runtime folded lifted core s t

/-- The F3 float instructions continue or raise, given only `CaughtInv` (works under both
deterministic `Reachable` and `Sync`-closed `ReachableSync`). -/
theorem float_family_outcomes_inv {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (setting : Setting runtime core real lifted folded) (fits : PlainBytecode real.beam)
    (s t : State World) (instruction : LiftGuard.SourceInstruction)
    (inv : LiftCaughtAtHead.CaughtInv folded s)
    (fetched : folded.fetch s.frame.point = some instruction)
    (float : FloatSource instruction)
    (agree : StatesAgree core lifted s t)
    (moves : LiftGuard.sourceStep runtime folded s ≠ .stuck) :
    ExecOutcome runtime folded lifted core s t := by
  have family := floatSource_family float
  obtain ⟨op, a, w, fl, rfl, notBinary⟩ : ∃ op a w fl, instruction = .reference (.exec op a w fl) ∧
      primFamily op ≠ .binary := by
    cases instruction with
    | reference i =>
      cases i with
      | exec op a w fl =>
        refine ⟨op, a, w, fl, rfl, ?_⟩
        rw [show primFamily op = .arith from family]
        decide
      | _ => exact False.elim float
    | _ => exact False.elim float
  obtain ⟨uncaught, active⟩ :=
    placed_at_exec placementPieces setting inv agree fetched notBinary
  rcases active with placed | label
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      placementDecodes_of_pieces placementPieces runtime core real lifted folded s t _ setting site fetched
    obtain ⟨stop, stopAt, within⟩ :=
      placementInsideAll runtime core real lifted folded s t _ setting site fetched (by rw [family]; decide)
    have below := registersBelow runtime core real lifted folded s t ins setting site stop stopAt within found
    obtain ⟨-, xNarrow, yNarrow⟩ := placed_layout setting fits site
    have facts : FloatFacts site :=
      { uncaught, xNarrow, yNarrow }
    obtain ⟨f, rfl, floatF, same⟩ := image_float image float
    obtain rfl := LiftGuard.SourceInstruction.reference.inj same
    obtain ⟨l, low, rfl⟩ := float_lowered lowered
    exact float_decoded setting fits.codeFits site (placed_immediates setting site) stopAt
      within found facts below low floatF fetched
      (fun single => inBlock runtime core real lifted folded s t ins (.reference (.exec op a w fl)) setting site
        found (by subst single; simpa using lowered)) agree.process moves
  · have jumpFamily := pendingBlockLabel_family pendingDecodes setting label fetched
    rw [family] at jumpFamily
    cases jumpFamily

/-- The F3 float instructions continue or raise, on both sides alike. -/
theorem float_family_outcomes : FloatOutcomes :=
  fun runtime core _ real lifted folded entry setting fits clean s t instruction reached fetched float agree moves =>
    float_family_outcomes_inv runtime core real lifted folded setting fits s t instruction
      (caughtInv_reachable setting clean reached) fetched float agree moves

/-- **G4 restricted to the F3 float instructions**: on a program whose bytecode is
`PlainBytecode`, from a clean entry, every
reachable agreeing pair whose source instruction runs a float primitive and takes a continuing step
is a continuing site. `FamilySites` allows any agreeing entry pair, also one that already carries an
unrelated caught exception; the coverage of a booted call starts at `State.initial`
(`cleanEntry_initial`). -/
def FloatSites : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry : State World),
    Setting runtime core real lifted folded → PlainBytecode real.beam → CleanEntry entry →
    ∀ (s t s' : State World) (events : Trace) (instruction : LiftGuard.SourceInstruction),
      Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s →
      folded.fetch s.frame.point = some instruction →
      FloatSource instruction →
      StatesAgree core lifted s t →
      LiftGuard.sourceStep runtime folded s = .next events s' →
      ∃ width, ContinuingSite runtime folded lifted core s t width

/-- **The F3 float instructions are continuing sites**, given only `CaughtInv`. -/
theorem float_family_sites_inv {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (setting : Setting runtime core real lifted folded) (fits : PlainBytecode real.beam)
    (s t s' : State World) (events : Trace) (instruction : LiftGuard.SourceInstruction)
    (inv : LiftCaughtAtHead.CaughtInv folded s)
    (fetched : folded.fetch s.frame.point = some instruction) (source : FloatSource instruction)
    (agree : StatesAgree core lifted s t)
    (moves : LiftGuard.sourceStep runtime folded s = .next events s') :
    ∃ width, ContinuingSite runtime folded lifted core s t width :=
  (float_family_outcomes_inv runtime core real lifted folded setting fits s t instruction inv fetched source agree
    (ne_stuck_of_next moves)).continuing

/-- **The F3 float instructions that end the run are stop sites**, given only `CaughtInv` and
`sourceStep s ≠ .stuck`. -/
theorem float_family_stops_inv {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (setting : Setting runtime core real lifted folded) (fits : PlainBytecode real.beam)
    (s t : State World) (instruction : LiftGuard.SourceInstruction)
    (inv : LiftCaughtAtHead.CaughtInv folded s)
    (fetched : folded.fetch s.frame.point = some instruction) (source : FloatSource instruction)
    (agree : StatesAgree core lifted s t)
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') :
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s) :=
  (float_family_outcomes_inv runtime core real lifted folded setting fits s t instruction inv fetched source agree
    notStuck).stop agree noNext

/-- **The F3 float instructions are continuing sites** (C3). -/
theorem float_family_sites : FloatSites := by
  intro World runtime core _ real lifted folded entry setting fits clean s t s' events instruction reached
    fetched source agree moves
  exact (float_family_outcomes runtime core real lifted folded entry setting fits clean s t instruction reached fetched source agree
    (ne_stuck_of_next moves)).continuing

/-- **The F3 float instructions that end the run are stop sites** (G5): from a safe clean entry, the
`stops` clause of `LiftReverse.Coverage` at these instructions. -/
theorem float_family_stops {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry : State World)
    (setting : Setting runtime core real lifted folded) (fits : PlainBytecode real.beam)
    (clean : CleanEntry entry) (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (s t : State World) (instruction : LiftGuard.SourceInstruction)
    (reached : Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (fetched : folded.fetch s.frame.point = some instruction) (source : FloatSource instruction)
    (agree : StatesAgree core lifted s t)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') :
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s) :=
  (float_family_outcomes runtime core real lifted folded entry setting fits clean s t instruction reached fetched source agree
    (LiftCleanEntry.resumed_not_stuck safe reached)).stop agree noNext

end BeamcProofs.Top.LiftFloatFamilySites

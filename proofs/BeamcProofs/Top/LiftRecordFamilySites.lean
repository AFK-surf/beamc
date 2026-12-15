import BeamcProofs.Top.LiftRecordDecode
import BeamcProofs.Top.LiftHopReads
import BeamcProofs.Top.LiftB0Tuple
import BeamcProofs.Top.LiftAtomMap

/-! # Native record sites from the decoded instruction (G4 `record` family)

The record sites of `LiftRecordSites` / `LiftRecordFamily` take the decoded operands, the lifter's
names (`named`, `keyOf`) and the destination register as premises. Here each is given from the
reference front end's lowering of the placed bytecode instruction (`LiftRecordDecode`) and from the
placement's program facts, so a record-family source instruction at a placement is a continuing
site from:

* `linked` (`READ-IMM-LINK`, `PlacementImmediates`), `below` (`READ-REG-RANGE`, `RegistersBelow`),
  the cursor inside its block (`PlacementInsideAll`) and `nextPc` (`InBlock`): shared G4 rows;
* `notTry` (`LABEL-NOT-TRY`): the LIFTHOP_OPEN row the sites already name (`FI-END-LABEL` is
  `FramePlacement.fi_end`, #1590);
* `uncaught`, `xNarrow`, `plain`: per-placement facts listed with each wrapper (`RecordFacts`);
  `covered` (the atom map covers the atom table) is `placement_atoms_covered`.
-/

namespace BeamcProofs.Top.LiftRecordFamilySites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftReadPrefix
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

variable {World : Type}

/-- A decoded failure operand: label `0` (the handler edge) or a label of the module. -/
theorem failTarget_cases {ctx : Frontend.Context} {fail : beam.BeamArg} {fl : Option Nat}
    (decoded : ctx.failTarget fail = some fl) :
    ∃ label : U32, fail = .Label label ∧ ((label = 0#u32 ∧ fl = none) ∨
      (label ≠ 0#u32 ∧ ∃ pc, fl = some pc ∧ ctx.pc label.val = some pc)) := by
  cases fail with
  | Label v =>
    refine ⟨v, rfl, ?_⟩
    simp only [Frontend.Context.failTarget] at decoded
    by_cases zero : v.val = 0
    · simp only [zero, ↓reduceIte, Option.some.injEq] at decoded
      exact .inl ⟨UScalar.eq_of_val_eq (by simpa using zero), decoded.symm⟩
    · simp only [zero, ↓reduceIte, Option.map_eq_some_iff] at decoded
      obtain ⟨pc, at_, rfl⟩ := decoded
      exact .inr ⟨fun e => zero (by simp [e]), pc, rfl, at_⟩
  | _ => simp [Frontend.Context.failTarget] at decoded

/-- A decoded plain destination register, inside the layout and unaliased when the X area is at
most `MAX_REG` wide. -/
theorem dst_of_register {state : FnLift} {b : beam.BeamArg} {d : Nat}
    (decoded : Frontend.register b = some d) (plain : ∀ r isY ty, b ≠ .TypedReg r isY ty)
    (xNarrow : state.lay.nx.val ≤ 1024) (below : RegisterBelow state.lay b) :
    ∃ r : LiftFrame.Register, b = r.operand ∧ r.beamSlot = d ∧ r.inRange state ∧ r.unaliased state := by
  cases b with
  | XReg r =>
    simp only [Frontend.register] at decoded
    split at decoded
    · obtain rfl := Option.some.inj decoded
      refine ⟨.x r, rfl, rfl, below, ?_⟩
      simp only [LiftFrame.Register.unaliased]; omega
    · cases decoded
  | YReg r =>
    simp only [Frontend.register] at decoded
    split at decoded
    · obtain rfl := Option.some.inj decoded
      refine ⟨.y r, rfl, rfl, below, ?_⟩
      simp only [LiftFrame.Register.unaliased]; omega
    · cases decoded
  | TypedReg r isY ty => exact absurd rfl (plain r isY ty)
  | _ => simp [Frontend.register] at decoded

/-- The operand at a known position of the instruction's operand list. -/
theorem arg_at {ins : beam.BeamInstr} {k : Usize} {x : beam.BeamArg} (h : ins.args.val[k.val]? = some x) :
    Slice.index_usize ins.args.deref k = ok x :=
  LiftB0Tuple.index_usize_of_getElem _ k x (by rw [LiftB0Tuple.deref_val]; exact h)

/-- A source operand a continuing primitive step reads. -/
theorem read_one {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s s' : State World}
    {events : Trace} {op : Prim} {src : FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
    (fetched : source.fetch s.frame.point = some (.reference (.exec op [src] dsts fail)))
    (moves : LiftGuard.sourceStep runtime source s = .next events s') :
    ∃ x, src.read s.frame.regs = some x := by
  obtain ⟨xs, reads⟩ := LiftB0Tuple.exec_reads fetched moves
  cases h : src.read s.frame.regs with
  | none => simp [h] at reads
  | some x => exact ⟨x, rfl⟩

/-! ## Lists of decoded operands -/

/-- A mapped list by position. -/
theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
    ys.length = xs.length ∧ ∀ (j : Nat) (y : β), ys[j]? = some y → ∃ x, xs[j]? = some x ∧ f x = some y
  | [], ys, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, by simp⟩
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys, rfl⟩ := h
    obtain ⟨len, ih⟩ := mapM_get hys
    refine ⟨by simp [len], ?_⟩
    intro j z at_
    cases j with
    | zero => simp at at_; subst at_; exact ⟨x, rfl, hy⟩
    | succ j =>
      obtain ⟨w, wAt, hw⟩ := ih j z (by simpa using at_)
      exact ⟨w, by simpa using wAt, hw⟩

open private pairs from BeamcProofs.Frontend.DecodeInstructions in
/-- The pair `j` of a decoded pair list is the entries `2 * j` and `2 * j + 1`. -/
theorem pairs_index {α : Type} : ∀ {xs : List α} {ps : List (α × α)}, pairs xs = some ps →
    ∀ (j : Nat) (p : α × α), ps[j]? = some p → xs[2 * j]? = some p.1 ∧ xs[2 * j + 1]? = some p.2
  | [], ps, h => by
    simp only [pairs, Option.some.injEq] at h
    subst h
    simp
  | [_], _, h => by simp [pairs] at h
  | k :: v :: rest, ps, h => by
    simp only [pairs, Option.map_eq_some_iff] at h
    obtain ⟨rest', hr, rfl⟩ := h
    intro j p at_
    cases j with
    | zero => simp at at_; subst at_; simp
    | succ j =>
      obtain ⟨a, b⟩ := pairs_index hr j p (by simpa using at_)
      have e1 : 2 * (j + 1) = 2 * j + 2 := by omega
      have e2 : 2 * (j + 1) + 1 = 2 * j + 1 + 2 := by omega
      exact ⟨by simpa [e1] using a, by simpa [e2] using b⟩

/-- A plain X or Y destination register below `MAX_REG`. -/
def plainReg : beam.BeamArg → Option LiftFrame.Register
  | .XReg r => if r.val < 1024 then some (.x r) else none
  | .YReg r => if r.val < 1024 then some (.y r) else none
  | _ => none

theorem plainReg_spec {b : beam.BeamArg} {r : LiftFrame.Register} (h : plainReg b = some r) :
    b = r.operand ∧ LiftB0Frame.Small r := by
  cases b <;> simp only [plainReg, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at h
  all_goals first
    | (obtain ⟨small, rfl⟩ := h; exact ⟨rfl, small⟩)

/-- A decoded destination list of plain registers. -/
theorem plainRegs {α : Type} : ∀ {ps : List (α × beam.BeamArg)} {ds : List Nat},
    ps.mapM (Frontend.register ∘ Prod.snd) = some ds →
    (∀ p ∈ ps, ∀ r isY ty, p.2 ≠ .TypedReg r isY ty) →
    ∃ regs, ps.mapM (plainReg ∘ Prod.snd) = some regs ∧ regs.map (·.beamSlot) = ds
  | [], ds, h, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | p :: ps, ds, h, plain => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨d, hd, ds', hds, rfl⟩ := h
    obtain ⟨regs, hregs, slots⟩ := plainRegs hds (fun q mem => plain q (List.mem_cons_of_mem _ mem))
    have one : ∃ r, plainReg p.2 = some r ∧ r.beamSlot = d := by
      have notTyped := plain p List.mem_cons_self
      cases e : p.2 with
      | XReg r =>
        simp only [Function.comp, e, Frontend.register] at hd
        split at hd
        · exact ⟨.x r, by simp [plainReg, *], Option.some.inj hd⟩
        · cases hd
      | YReg r =>
        simp only [Function.comp, e, Frontend.register] at hd
        split at hd
        · exact ⟨.y r, by simp [plainReg, *], Option.some.inj hd⟩
        · cases hd
      | TypedReg r isY ty => exact absurd e (notTyped r isY ty)
      | _ => simp [Function.comp, e, Frontend.register] at hd
    obtain ⟨r, hr, slot⟩ := one
    refine ⟨r :: regs, ?_, by simp [slot, slots]⟩
    simp [List.mapM_cons, Function.comp, hr, hregs]

/-- A mapped list, forward: the `j`-th input maps to the `j`-th output. -/
theorem mapM_fwd {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} (h : xs.mapM f = some ys)
    {j : Nat} {x : α} (at_ : xs[j]? = some x) : ∃ y, ys[j]? = some y ∧ f x = some y := by
  obtain ⟨len, back⟩ := mapM_get h
  have inside : j < ys.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨x', x'At, fx⟩ := back j ys[j] (List.getElem?_eq_getElem inside)
  obtain rfl := Option.some.inj (x'At.symm.trans at_)
  exact ⟨ys[j], List.getElem?_eq_getElem inside, fx⟩

/-- A register operand is read as that register. -/
theorem src_of_register {ctx : Frontend.Context} {b : beam.BeamArg} {r : Nat}
    (decoded : Frontend.register b = some r) : ctx.src b = some (.reg r) := by
  simp [Frontend.Context.src, Frontend.source, decoded, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- An operand-list item inside the layout is in `read`'s range. -/
theorem argInRange_of_item {state : FnLift} {arg : beam.BeamArg}
    (below : RegisterItemBelow state.lay arg) : ArgInRange state arg := by
  cases arg <;> first | exact below | trivial

/-- **`RECORD-LAYOUT` (F-B, the record-table link).** A local record creation's layout, as the
reference front end reads it from the module's `Recs` chunk (`Context.recordLayout`), is the one
the linked row resolves from the program's record table (`putRecordExt`). -/
def RecordLayoutLinked {core : ssa.SsaProgram} [ProgOf core] {s t : Frame} (site : FramePlacement core s t) :
    Prop :=
  ∀ (arg : beam.BeamArg) (layout : RecordLayout) (st : FnLift) (r : ssa.RecordRef) (keys : List Nat),
    site.context.recordLayout arg = some layout →
    FnLift.record_ref st site.lifted.input arg site.bytecode = ok (.Ok r) →
    CoreToFullSsa.putRecordExt (.ofProgram core) r true keys = some (.putRecord layout true keys)

/-- The source image of a primitive no resolution, renaming or folding touches is itself. -/
theorem image_fixed {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {point : Point}
    {op : Prim} {a : List FullBeam.Src} {w : List Nat} {fl : Option Nat} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference (.exec op a w fl)) instruction)
    (resolved : LiftSourceNames.resolveRecords real.records (.reference (.exec op a w fl)) =
      .reference (.exec op a w fl))
    (canon : LiftSourceNames.canonicalPrimitive real.names op = some op) :
    instruction = .reference (.exec op a w fl) := by
  unfold SourceImage at image
  rw [resolved] at image
  simp only [LiftSourceNames.canonicalInstruction, canon, Option.map_some, Option.getD_some] at image
  rw [image]
  rfl

/-- **`get_record_field` (191) with an atom id, from its decoding.** The lowered row is the
source instruction at the placement; the failure label selects `record_field_raise_site` (`0`) or
`record_field_jump_site`. -/
theorem get_record_field_decoded
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 191)
    {failArg srcArg fieldArg dstArg : beam.BeamArg} {i : U32}
    (args : ins.args.val = [failArg, srcArg, .Atom i, fieldArg, dstArg])
    (below : ∀ arg ∈ ins.args.val, RegisterBelow site.state.lay arg)
    (xNarrow : site.state.lay.nx.val ≤ 1024)
    (plain : ∀ r isY ty, dstArg ≠ .TypedReg r isY ty)
    (notTry : ∀ label : U32, failArg = .Label label → label ≠ 0#u32 → LabelNotTry site label)
    {l : List FullBeam.Instr} (low : Frontend.lowerInstruction site.context s.frame.point.pc ins = some l)
    {first : FullBeam.Instr} (head : l.head? = some first)
    {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real s.frame.point (.reference first) instruction)
    (fetched : source.fetch s.frame.point = some instruction)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {s' : State World} {events : Trace} (moves : LiftGuard.sourceStep runtime source s = .next events s')
    -- `RAISE-LANDS` (LIFTHOP_OPEN): a raise under an active source handler lands
    (lands : ∀ exc, LiftGuard.sourceStep runtime source s = s.raise exc →
      RaiseLands runtime core program s t exc) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨ref, f, sv, d, fl, rfl, refDec, fieldDec, srcDec, dDec, flDec⟩ :=
    LiftRecordDecode.lower_get_record_field op args low
  simp only [List.head?_cons, Option.some.injEq] at head
  subst head
  obtain rfl := image_fixed image rfl rfl
  have opcode : ins.opcode = 191#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨dst, rfl, rfl, dstRange, aliasFree⟩ :=
    dst_of_register dDec plain xNarrow (below dstArg (by simp [args]))
  obtain ⟨x, value⟩ := read_one fetched moves
  have inRange := argInRange_of_registerBelow (below srcArg (by simp [args]))
  have named := LiftRecordDecode.record_field_named (index := site.bytecode) linked site.sameModule
    (arg_at (ins := ins) (k := 2#usize) (by simp [args])) (arg_at (ins := ins) (k := 3#usize) (by simp [args])) refDec fieldDec
  obtain ⟨label, rfl, failCase⟩ := failTarget_cases flDec
  have argF : Slice.index_usize ins.args.deref 0#usize = ok (.Label label) := arg_at (by simp [args])
  have argS : Slice.index_usize ins.args.deref 1#usize = ok srcArg := arg_at (by simp [args])
  have argD : Slice.index_usize ins.args.deref 4#usize = ok dst.operand := arg_at (by simp [args])
  rcases failCase with ⟨rfl, rfl⟩ | ⟨nonzero, pc, rfl, failPc⟩
  · exact LiftRecordFamily.record_field_raise_site (lands := lands) setting codeFits site uncaught stopAt within found
      opcode argF argS argD linked inRange srcDec value dstRange aliasFree named fetched nextPc process moves
  · exact LiftRecordFamily.record_field_jump_site edgeArgsRead setting codeFits site stopAt within found
      opcode nonzero (notTry label rfl nonzero) argF argS argD linked inRange srcDec value dstRange aliasFree
      named failPc fetched nextPc process moves

/-- A trampoline the lifter built targets a real label: `block_of_label` refuses label `0`. -/
theorem trampoline_nonzero {pre post : FnLift} {input : LiftInput} {lab : U32} {at' : Usize} {b : ssa.BlockId}
    (run : FnLift.trampoline pre input lab at' = ok (.Ok b, post)) : lab ≠ 0#u32 := by
  unfold FnLift.trampoline at run
  obtain ⟨resolution, resolved, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases resolution with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
    unfold FnLift.target at resolved
    obtain ⟨r, blockRun, resolved⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp resolved
    cases r with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at resolved
    | Ok _ => exact block_of_label_nonzero blockRun

open private pairs from BeamcProofs.Frontend.DecodeInstructions in
/-- **`get_record_elements` (188), from its decoding.** The keys are the decoded atoms
(`keys_global_atom`, given the module's atom map covers its atom table), the destinations the
decoded plain registers. The failure label is a real label: the lifter's trampoline refuses `0`. -/
theorem get_record_elements_decoded
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : State World} (site : FramePlacement core s.frame t.frame)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (covered : site.lifted.input.m.atoms.val.length ≤ site.lifted.input.mc.atom_map.val.length)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 188)
    {failArg recArg : beam.BeamArg} {fields : alloc.vec.Vec beam.BeamArg}
    (args : ins.args.val = [failArg, recArg, .List fields])
    (below : ∀ arg ∈ ins.args.val, RegisterBelow site.state.lay arg)
    (xNarrow : site.state.lay.nx.val ≤ 1024)
    (plain : ∀ r isY ty, .TypedReg r isY ty ∉ fields.val)
    (notTry : ∀ label : U32, failArg = .Label label → label ≠ 0#u32 → LabelNotTry site label)
    {l : List FullBeam.Instr} (low : Frontend.lowerInstruction site.context s.frame.point.pc ins = some l)
    {first : FullBeam.Instr} (head : l.head? = some first)
    {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real s.frame.point (.reference first) instruction)
    (fetched : folded.fetch s.frame.point = some instruction)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {s' : State World} {events : Trace} (moves : LiftGuard.sourceStep runtime folded s = .next events s') :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  obtain ⟨ps, keys, sv, ds, fl, hp, hk, srcDec, hd, flDec, rfl⟩ :=
    LiftRecordDecode.lower_get_record_elements op args low
  simp only [List.head?_cons, Option.some.injEq] at head
  subst head
  obtain rfl := image_fixed image rfl rfl
  have opcode : ins.opcode = 188#u16 := UScalar.eq_of_val_eq (by simpa using op)
  -- the lifter's trampoline names a real label (`block_of_label` refuses `0`)
  have nonzero : ∀ label : U32, failArg = .Label label → label ≠ 0#u32 := by
    intro label e
    obtain ⟨_, _, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
    obtain ⟨_, run⟩ := LiftRecordFamily.get_record_dispatch found opcode dispatch
    obtain ⟨_, _, failArg', _, _, _, _, _, _, _, _, label', _, _, _, _, _, _, failAt, labelOf, tramp, _, _⟩ :=
      LiftRecordFamily.get_record_stages run
    have same : failArg' = .Label label :=
      Result.ok_injective (failAt.symm.trans (arg_at (by simp [args, e])))
    subst same
    simp only [BeamcCore.Lift.ssa.lift.label_of] at labelOf
    obtain rfl := (Result.ok_injective labelOf).symm
    exact trampoline_nonzero tramp
  obtain ⟨label, rfl, failCase⟩ := failTarget_cases flDec
  obtain ⟨pc, rfl, failPc⟩ : ∃ pc, fl = some pc ∧ site.context.pc label.val = some pc := by
    rcases failCase with ⟨zero, _⟩ | ⟨_, pc, e, at_⟩
    · exact absurd zero (nonzero label rfl)
    · exact ⟨pc, e, at_⟩
  -- the destinations
  have itemsBelow : ∀ b ∈ fields.val, RegisterItemBelow site.state.lay b := below (.List fields) (by simp [args])
  obtain ⟨regs, hregs, slots⟩ := plainRegs hd (fun p mem r isY ty e => by
    obtain ⟨j, pAt⟩ := List.mem_iff_getElem?.mp mem
    have vAt := (pairs_index hp j p pAt).2
    exact plain r isY ty (e ▸ List.mem_of_getElem? vAt))
  subst slots
  obtain ⟨regsLen, regsAt⟩ := mapM_get hregs
  obtain ⟨keysLen, _⟩ := mapM_get hk
  have destsAt : ∀ (j : Nat) (r : LiftFrame.Register), regs[j]? = some r → fields.val[2 * j + 1]? = some r.operand := by
    intro j r rAt
    obtain ⟨p, pAt, pr⟩ := regsAt j r rAt
    obtain ⟨e, _⟩ := plainReg_spec pr
    rw [← e]
    exact (pairs_index hp j p pAt).2
  have destRanges : ∀ r ∈ regs, r.inRange site.state ∧ r.unaliased site.state := by
    intro r mem
    obtain ⟨j, rAt⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨p, pAt, pr⟩ := regsAt j r rAt
    obtain ⟨e, small⟩ := plainReg_spec pr
    have item := itemsBelow p.2 (List.mem_of_getElem? (pairs_index hp j p pAt).2)
    rw [e] at item
    cases r with
    | x i =>
      simp only [LiftFrame.Register.operand, RegisterItemBelow] at item
      simp only [LiftB0Frame.Small] at small
      exact ⟨item, by simp only [LiftFrame.Register.unaliased]; omega⟩
    | y i =>
      simp only [LiftFrame.Register.operand, RegisterItemBelow] at item
      simp only [LiftB0Frame.Small] at small
      exact ⟨item, by simp only [LiftFrame.Register.unaliased]; omega⟩
  obtain ⟨evenLen, keysDecoded⟩ :=
    LiftRecordDecode.pairs_fst_get site.context.atom (site.context.atom ∘ Prod.fst) (fun _ _ => rfl) fields.val hp hk
  have keyOf := LiftRecordDecode.keys_global_atom (index := site.bytecode) linked site.sameModule covered keysDecoded
  obtain ⟨x, value⟩ := read_one fetched moves
  have recRange := argInRange_of_registerBelow (below recArg (by simp [args]))
  exact ⟨_, .placed site (LiftRecordFamily.get_record_elements_site edgeArgsRead setting codeFits site found opcode
    stopAt within nextPc args (LiftB0Tuple.list_of_list fields) rfl regs fetched failPc srcDec value
    (by simpa only [LiftB0Tuple.deref_val] using keyOf) (by simpa only [LiftB0Tuple.deref_val] using evenLen)
    (by simpa only [LiftB0Tuple.deref_val] using destsAt) (by omega) destRanges recRange linked
    (notTry label rfl (nonzero label rfl)) process)⟩

open private pairs from BeamcProofs.Frontend.DecodeInstructions in
/-- The decoded field updates of a `put_record` (189): sources, keys and widths in the shape of
`put_record_update_site` / `put_record_create_site`. -/
theorem put_record_fields
    {core : ssa.SsaProgram} [ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (covered : site.lifted.input.m.atoms.val.length ≤ site.lifted.input.mc.atom_map.val.length)
    {fields : alloc.vec.Vec beam.BeamArg} {ps : List (beam.BeamArg × beam.BeamArg)} {keys : List Nat}
    {values : List FullBeam.Src} (hp : pairs fields.val = some ps)
    (hk : ps.mapM (site.context.atom ∘ Prod.fst) = some keys)
    (hv : ps.mapM (site.context.src ∘ Prod.snd) = some values)
    {xs : List FullVal} (srcsRead : values.mapM (FullBeam.Src.read s.frame.regs) = some xs) :
    (∀ (j : Nat) (arg : beam.BeamArg), fields.val[2 * j + 1]? = some arg →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ xs[j]? = some x) ∧
    (∀ (j : Nat) (key : beam.BeamArg), fields.val[2 * j]? = some key → ∀ st : FnLift,
      ∃ kv : U32, FnLift.record_field_key st site.lifted.input key none site.bytecode = ok (.Ok kv) ∧
        keys[j]? = some kv.val) ∧
    fields.val.length = 2 * xs.length ∧ keys.length = xs.length := by
  obtain ⟨evenLen, keysDecoded⟩ :=
    LiftRecordDecode.pairs_fst_get site.context.atom (site.context.atom ∘ Prod.fst) (fun _ _ => rfl) fields.val hp hk
  have valuesAt :=
    LiftRecordDecode.pairs_snd_get site.context.src (site.context.src ∘ Prod.snd) (fun _ _ => rfl) fields.val hp hv
  have keyOf := LiftRecordDecode.keys_global_atom (index := site.bytecode) linked site.sameModule covered keysDecoded
  obtain ⟨keysLen, _⟩ := mapM_get hk
  obtain ⟨valuesLen, _⟩ := mapM_get hv
  obtain ⟨xsLen, _⟩ := mapM_get srcsRead
  refine ⟨?_, ?_, by omega, by omega⟩
  · intro j arg at_
    obtain ⟨src, hsrc, srcAt⟩ := valuesAt j arg at_
    obtain ⟨x, xAt, read⟩ := mapM_fwd srcsRead srcAt
    exact ⟨src, x, hsrc, read, xAt⟩
  · intro j key at_ st
    obtain ⟨kv, run, kvAt⟩ := keyOf j key at_ st
    exact ⟨kv, by simpa only [FnLift.record_field_key] using run, kvAt⟩

/-- **`put_record` (189) updating a register record, from its decoding.** -/
theorem put_record_update_decoded
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (covered : site.lifted.input.m.atoms.val.length ≤ site.lifted.input.mc.atom_map.val.length)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 189)
    {failArg idArg recordArg dstArg : beam.BeamArg} {hint : U64} {fields : alloc.vec.Vec beam.BeamArg}
    (args : ins.args.val = [failArg, idArg, recordArg, dstArg, .Unsigned hint, .List fields])
    (notNil : recordArg ≠ .Nil)
    (below : ∀ arg ∈ ins.args.val, RegisterBelow site.state.lay arg)
    (xNarrow : site.state.lay.nx.val ≤ 1024)
    (plain : ∀ r isY ty, dstArg ≠ .TypedReg r isY ty)
    (notTry : ∀ label : U32, failArg = .Label label → label ≠ 0#u32 → LabelNotTry site label)
    {l : List FullBeam.Instr} (low : Frontend.lowerInstruction site.context s.frame.point.pc ins = some l)
    {first : FullBeam.Instr} (head : l.head? = some first)
    {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real s.frame.point (.reference first) instruction)
    (fetched : source.fetch s.frame.point = some instruction)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {s' : State World} {events : Trace} (moves : LiftGuard.sourceStep runtime source s = .next events s')
    -- `RAISE-LANDS` (LIFTHOP_OPEN): a raise under an active source handler lands
    (lands : ∀ exc, LiftGuard.sourceStep runtime source s = s.raise exc →
      RaiseLands runtime core program s t exc) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨ps, keys, values, r, d, fl, hp, hk, hv, hr, dDec, flDec, rfl⟩ :=
    LiftRecordDecode.lower_put_record_update op args notNil low
  simp only [List.head?_cons, Option.some.injEq] at head
  subst head
  obtain rfl := image_fixed image rfl rfl
  have opcode : ins.opcode = 189#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨dst, rfl, rfl, dstRange, aliasFree⟩ :=
    dst_of_register dDec plain xNarrow (below dstArg (by simp [args]))
  obtain ⟨all, reads⟩ := LiftB0Tuple.exec_reads fetched moves
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at reads
  obtain ⟨x0, recordValue, xs, srcsRead, rfl⟩ := reads
  obtain ⟨sources, keyOf, evenLen, idxsLen⟩ :=
    put_record_fields site linked covered hp hk hv srcsRead
  have itemsBelow : ∀ b ∈ fields.val, RegisterItemBelow site.state.lay b := below (.List fields) (by simp [args])
  obtain ⟨label, rfl, failOf⟩ := failTarget_cases flDec
  exact LiftRecordFamily.put_record_update_site (lands := lands) edgeArgsRead setting codeFits site uncaught stopAt within
    found opcode (notTry label rfl) (arg_at (by simp [args])) (arg_at (by simp [args])) notNil
    (arg_at (by simp [args])) (arg_at (by simp [args])) sources keyOf evenLen idxsLen
    (fun a mem => argInRange_of_item (itemsBelow a mem))
    (argInRange_of_registerBelow (below recordArg (by simp [args]))) linked (src_of_register hr)
    recordValue srcsRead dstRange aliasFree failOf fetched nextPc process moves

/-- **A local `put_record` (189) creation with an atom id, from its decoding.** The layout link is
`RECORD-LAYOUT` (`RecordLayoutLinked`). -/
theorem put_record_create_decoded
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (covered : site.lifted.input.m.atoms.val.length ≤ site.lifted.input.mc.atom_map.val.length)
    (layouts : RecordLayoutLinked site)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 189)
    {failArg dstArg : beam.BeamArg} {i : U32} {hint : U64} {fields : alloc.vec.Vec beam.BeamArg}
    (args : ins.args.val = [failArg, .Atom i, .Nil, dstArg, .Unsigned hint, .List fields])
    (below : ∀ arg ∈ ins.args.val, RegisterBelow site.state.lay arg)
    (xNarrow : site.state.lay.nx.val ≤ 1024)
    (plain : ∀ r isY ty, dstArg ≠ .TypedReg r isY ty)
    (notTry : ∀ label : U32, failArg = .Label label → label ≠ 0#u32 → LabelNotTry site label)
    {l : List FullBeam.Instr} (low : Frontend.lowerInstruction site.context s.frame.point.pc ins = some l)
    {first : FullBeam.Instr} (head : l.head? = some first)
    {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real s.frame.point (.reference first) instruction)
    (fetched : source.fetch s.frame.point = some instruction)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {s' : State World} {events : Trace} (moves : LiftGuard.sourceStep runtime source s = .next events s')
    -- `RAISE-LANDS` (LIFTHOP_OPEN): a raise under an active source handler lands
    (lands : ∀ exc, LiftGuard.sourceStep runtime source s = s.raise exc →
      RaiseLands runtime core program s t exc) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨ps, keys, values, d, fl, layout, hp, hk, hv, dDec, flDec, hl, rfl⟩ :=
    LiftRecordDecode.lower_put_record_create op args low
  simp only [List.head?_cons, Option.some.injEq] at head
  subst head
  obtain rfl := image_fixed image rfl rfl
  have opcode : ins.opcode = 189#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨dst, rfl, rfl, dstRange, aliasFree⟩ :=
    dst_of_register dDec plain xNarrow (below dstArg (by simp [args]))
  obtain ⟨xs, srcsRead⟩ := LiftB0Tuple.exec_reads fetched moves
  obtain ⟨sources, keyOf, evenLen, idxsLen⟩ :=
    put_record_fields site linked covered hp hk hv srcsRead
  have itemsBelow : ∀ b ∈ fields.val, RegisterItemBelow site.state.lay b := below (.List fields) (by simp [args])
  obtain ⟨label, rfl, failOf⟩ := failTarget_cases flDec
  exact LiftRecordFamily.put_record_create_site (lands := lands) edgeArgsRead setting codeFits site uncaught stopAt within
    found opcode (notTry label rfl) (arg_at (by simp [args])) (arg_at (by simp [args]))
    (arg_at (by simp [args])) (arg_at (by simp [args])) (arg_at (by simp [args])) sources keyOf evenLen
    idxsLen (fun a mem => argInRange_of_item (itemsBelow a mem)) linked srcsRead dstRange aliasFree
    (fun r run => layouts _ layout _ r keys hl run) failOf fetched nextPc process moves

/-- **`update_record` (181), from its decoding.** -/
theorem update_record_decoded
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 181)
    {i : U32} {size : U64} {recordArg dstArg : beam.BeamArg} {updates : alloc.vec.Vec beam.BeamArg}
    (args : ins.args.val = [.Atom i, .Unsigned size, recordArg, dstArg, .List updates])
    (below : ∀ arg ∈ ins.args.val, RegisterBelow site.state.lay arg)
    (xNarrow : site.state.lay.nx.val ≤ 1024)
    (plain : ∀ r isY ty, dstArg ≠ .TypedReg r isY ty)
    {l : List FullBeam.Instr} (low : Frontend.lowerInstruction site.context s.frame.point.pc ins = some l)
    {first : FullBeam.Instr} (head : l.head? = some first)
    {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real s.frame.point (.reference first) instruction)
    (fetched : source.fetch s.frame.point = some instruction)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {s' : State World} {events : Trace} (moves : LiftGuard.sourceStep runtime source s = .next events s')
    -- `RAISE-LANDS` (LIFTHOP_OPEN): a raise under an active source handler lands
    (lands : ∀ exc, LiftGuard.sourceStep runtime source s = s.raise exc →
      RaiseLands runtime core program s t exc) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨ps, indices, rsrc, values, d, hp, len, keysAt, recordSrc, hv, dDec, rfl⟩ :=
    LiftRecordDecode.lower_update_record op args low
  simp only [List.head?_cons, Option.some.injEq] at head
  subst head
  obtain rfl := image_fixed image rfl rfl
  have opcode : ins.opcode = 181#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨dst, rfl, rfl, dstRange, aliasFree⟩ :=
    dst_of_register dDec plain xNarrow (below dstArg (by simp [args]))
  obtain ⟨all, reads⟩ := LiftB0Tuple.exec_reads fetched moves
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at reads
  obtain ⟨x0, recordValue, xs, srcsRead, rfl⟩ := reads
  have valuesAt :=
    LiftRecordDecode.pairs_snd_get site.context.src (site.context.src ∘ Prod.snd) (fun _ _ => rfl) updates.val hp hv
  have valuesLen := (LiftRecordDecode.pairs_get (site.context.src ∘ Prod.snd) updates.val hp hv).1
  obtain ⟨xsLen, _⟩ := mapM_get srcsRead
  have sources : ∀ (j : Nat) (arg : beam.BeamArg), updates.val[2 * j + 1]? = some arg →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ xs[j]? = some x := by
    intro j arg at_
    obtain ⟨src, hsrc, srcAt⟩ := valuesAt j arg at_
    obtain ⟨x, xAt, read⟩ := mapM_fwd srcsRead srcAt
    exact ⟨src, x, hsrc, read, xAt⟩
  have itemsBelow : ∀ b ∈ updates.val, RegisterItemBelow site.state.lay b := below (.List updates) (by simp [args])
  exact LiftRecordSites.update_record_site (lands := lands) (hint := .Atom i) setting codeFits site uncaught stopAt within found opcode
    (arg_at (by simp [args])) (arg_at (by simp [args])) (arg_at (by simp [args])) (arg_at (by simp [args]))
    (arg_at (by simp [args])) sources keysAt (by omega) (by omega)
    (fun a mem => argInRange_of_item (itemsBelow a mem))
    (argInRange_of_registerBelow (below recordArg (by simp [args]))) linked recordSrc recordValue srcsRead
    dstRange aliasFree fetched nextPc process moves

/-- At every placement of a real lifter output, the module's atom map covers its atom table
(`lift_prepare` builds one id per module atom: `LiftAtomMap.prepared_atom_maps`). -/
theorem placement_atoms_covered {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {s t : Frame} (site : FramePlacement core s t) :
    site.lifted.input.m.atoms.val.length ≤ site.lifted.input.mc.atom_map.val.length := by
  obtain ⟨plan, info, prepares, _, atModule, atCtx, _⟩ := site.lifted.origin _ setting.prog
  obtain ⟨_, _, _, _, _, maps⟩ := LiftAtomMap.prepared_atom_maps prepares
  obtain ⟨m', b, hm', _, len, _⟩ := maps _ _ atCtx
  rw [atModule] at hm'
  obtain rfl := Option.some.inj hm'
  omega

/-! ## `FamilySites .record` -/

/-- The bytecode shapes of the record family this file covers: `get_record_field` with a local
atom id (191), `get_record_elements` (188), a local `put_record` creation and a `put_record`
update (189), `update_record` (181). -/
inductive RecordShape (ins : beam.BeamInstr) : Prop
  | field {fail src field dst : beam.BeamArg} {i : U32} :
      ins.opcode.val = 191 → ins.args.val = [fail, src, .Atom i, field, dst] → RecordShape ins
  | elements {fail record : beam.BeamArg} {fields : alloc.vec.Vec beam.BeamArg} :
      ins.opcode.val = 188 → ins.args.val = [fail, record, .List fields] → RecordShape ins
  | create {fail dst : beam.BeamArg} {i : U32} {hint : U64} {fields : alloc.vec.Vec beam.BeamArg} :
      ins.opcode.val = 189 → ins.args.val = [fail, .Atom i, .Nil, dst, .Unsigned hint, .List fields] →
      RecordShape ins
  | update {fail id record dst : beam.BeamArg} {hint : U64} {fields : alloc.vec.Vec beam.BeamArg} :
      ins.opcode.val = 189 → ins.args.val = [fail, id, record, dst, .Unsigned hint, .List fields] →
      record ≠ .Nil → RecordShape ins
  | updateRecord {i : U32} {size : U64} {record dst : beam.BeamArg} {updates : alloc.vec.Vec beam.BeamArg} :
      ins.opcode.val = 181 → ins.args.val = [.Atom i, .Unsigned size, record, dst, .List updates] →
      RecordShape ins

/-- The destination operands of a record instruction (for 188, its whole field list). -/
def recordDsts (ins : beam.BeamInstr) : List beam.BeamArg :=
  match ins.opcode.val, ins.args.val with
  | 191, [_, _, _, _, dst] => [dst]
  | 189, [_, _, _, dst, _, _] => [dst]
  | 181, [_, _, _, dst, _] => [dst]
  | 188, [_, _, .List fields] => fields.val
  | _, _ => []

/-- What a placed record instruction needs beyond the shared G4 rows. -/
structure RecordFacts {core : ssa.SsaProgram} [ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    (ins : beam.BeamInstr) : Prop where
  /-- `RECORD-SHAPES`: the instruction is one of the covered forms (no `{M, N}` literal id). -/
  shape : RecordShape ins
  /-- No caught exception is pending at a record instruction. -/
  uncaught : s.caught = none
  /-- The X area is at most `MAX_REG` wide, so a decoded Y destination is unaliased. -/
  xNarrow : site.state.lay.nx.val ≤ 1024
  /-- `RECORD-LAYOUT`. -/
  layouts : RecordLayoutLinked site
  /-- The destinations are plain X / Y registers. -/
  plain : ∀ r isY ty, .TypedReg r isY ty ∉ recordDsts ins
  /-- `LABEL-NOT-TRY` (LIFTHOP_OPEN, switch-gate) for the instruction's failure label. -/
  notTry : ∀ label : U32, ins.args.val.head? = some (.Label label) → label ≠ 0#u32 → LabelNotTry site label

/-- **`RECORD-FACTS` (F-B).** `RecordFacts` at every placement whose source instruction is in the
`record` family. -/
def RecordPlacedFacts : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World)
    (ins : beam.BeamInstr) (first : LiftGuard.SourceInstruction) (rest : List LiftGuard.SourceInstruction)
    (instruction : LiftGuard.SourceInstruction),
    Setting runtime core real lifted folded →
    (site : FramePlacement core s.frame t.frame) →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
    LiftGuard.lowerSource site.context s.frame.point.pc ins = some (first :: rest) →
    SourceImage real s.frame.point first instruction → instrFamily instruction = .record →
    RecordFacts site ins

/-- **`RECORD-PLACED` (F-B).** A reachable agreeing pair at a `record` instruction is a frame
placement or a pending block label: no handler landing or later lowering piece fetches one. -/
def RecordPlaced : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry linkedEntry s t : State World)
    (instruction : LiftGuard.SourceInstruction),
    Setting runtime core real lifted folded → StatesAgree core lifted entry linkedEntry →
    Reachable (LiftGuard.sourceStep runtime folded) entry s → StatesAgree core lifted s t →
    folded.fetch s.frame.point = some instruction → instrFamily instruction = .record →
    FrameSite core s.frame t.frame ∨ PendingBlockLabel core s.frame t.frame

/-- **`RAISE-LANDS` for the record family (LIFTHOP_OPEN; owner Front C, closes by 12-18 18:00 UTC
via `CaughtRaise.lands_any`).** At a placement whose source instruction is in the `record` family, a
source raise under an active handler lands (`RaiseLands`). -/
def RecordRaiseLands : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World)
    (ins : beam.BeamInstr) (first : LiftGuard.SourceInstruction) (rest : List LiftGuard.SourceInstruction)
    (instruction : LiftGuard.SourceInstruction) (exc : Exception),
    Setting runtime core real lifted folded →
    (site : FramePlacement core s.frame t.frame) →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
    LiftGuard.lowerSource site.context s.frame.point.pc ins = some (first :: rest) →
    SourceImage real s.frame.point first instruction → instrFamily instruction = .record →
    LiftGuard.sourceStep runtime folded s = s.raise exc →
    RaiseLands runtime core lifted s t exc

/-- The named inputs of `record_family_sites`: the shared G4 rows and the record rows. -/
structure RecordInputs : Prop where
  inside : PlacementInsideAll
  inBlock : InBlock
  below : RegistersBelow
  immediates : PlacementImmediates
  /-- E1 #1368 (fail-closed), as for F0. -/
  codeFits : ∀ (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core), F0CodeFits real
  placed : RecordPlaced
  facts : RecordPlacedFacts
  /-- `RAISE-LANDS` (LIFTHOP_OPEN), for the record raise sites. -/
  raiseLands : RecordRaiseLands

/-- A `record` instruction is lowered by `lowerInstruction`: the other pieces of `lowerSource`
(guards, data, selects, raises, trims) are in other families. -/
theorem record_lowered {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {point : Point}
    {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {first : LiftGuard.SourceInstruction}
    {rest : List LiftGuard.SourceInstruction} {instruction : LiftGuard.SourceInstruction}
    (lowered : LiftGuard.lowerSource ctx pc ins = some (first :: rest))
    (image : SourceImage real point first instruction) (family : instrFamily instruction = .record) :
    ∃ l, Frontend.lowerInstruction ctx pc ins = some l ∧ first :: rest = l.map .reference := by
  unfold LiftGuard.lowerSource at lowered
  split at lowered
  · rename_i l hl
    exact ⟨l, hl, (Option.some.inj lowered).symm⟩
  · exfalso
    repeat' split at lowered
    all_goals
      first
      | (obtain ⟨rfl, -⟩ := List.cons.inj (Option.some.inj lowered))
      | (simp only [Option.map_eq_some_iff] at lowered
         obtain ⟨_, -, e⟩ := lowered
         obtain ⟨rfl, -⟩ := List.cons.inj e)
    all_goals
      simp only [SourceImage, LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
      subst image
      simp [LiftIndirect.foldInstruction, instrFamily] at family

/-- **G4 `record` family (F-B): `FamilySites .record` from its named inputs.** A placed record
instruction is decoded (`LiftRecordDecode`) and its site closed by the per-operation wrappers above;
a pending block label fetches a `jump`. -/
theorem record_family_sites (inputs : RecordInputs) : FamilySites .record := by
  intro bridge pending World runtime core _ real lifted folded entry linkedEntry setting _safe entryAgree
    s t s' events instruction reached _targetReached fetched family agree moves
  rcases inputs.placed runtime core real lifted folded entry linkedEntry s t instruction setting entryAgree
    reached agree fetched family with placed | label
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      bridge runtime core real lifted folded s t instruction setting site fetched
    have facts := inputs.facts runtime core real lifted folded s t ins first rest instruction setting site found
      lowered image family
    have lands : ∀ exc, LiftGuard.sourceStep runtime folded s = s.raise exc →
        RaiseLands runtime core lifted s t exc := fun exc raised =>
      inputs.raiseLands runtime core real lifted folded s t ins first rest instruction exc setting site found
        lowered image family raised
    obtain ⟨stop, stopAt, within⟩ :=
      inputs.inside runtime core real lifted folded s t instruction setting site fetched (by rw [family]; decide)
    have below := inputs.below runtime core real lifted folded s t ins setting site stop stopAt within found
    have imm := inputs.immediates runtime core real lifted folded s t setting site
    have linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted :=
      ⟨imm.1, imm.2, site.lifted.pushed⟩
    have codeFits := inputs.codeFits core real
    have covered := placement_atoms_covered setting site
    have process := agree.process
    obtain ⟨l, low, pieces⟩ := record_lowered lowered image family
    cases l with
    | nil => simp at pieces
    | cons f l' =>
      simp only [List.map_cons, List.cons.injEq] at pieces
      obtain ⟨rfl, rfl⟩ := pieces
      have head : (f :: l').head? = some f := rfl
      have nextOf : l' = [] → site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1) :=
        fun single => inputs.inBlock runtime core real lifted folded s t ins (.reference f) setting site found
          (by subst single; simpa using lowered)
      rcases facts.shape with ⟨op, args⟩ | ⟨op, args⟩ | ⟨op, args⟩ | ⟨op, args, notNil⟩ | ⟨op, args⟩
      · obtain ⟨_, _, _, _, _, e, -⟩ := LiftRecordDecode.lower_get_record_field op args low
        exact get_record_field_decoded (lands := lands) setting codeFits site facts.uncaught linked stopAt within
          found op args below facts.xNarrow
          (fun r isY ty e' => facts.plain r isY ty (by simp [recordDsts, op, args, e']))
          (fun label e' nz => facts.notTry label (by simp [args, e']) nz) low head image fetched
          (nextOf (List.cons.inj e).2) process moves
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, e⟩ := LiftRecordDecode.lower_get_record_elements op args low
        exact get_record_elements_decoded setting codeFits site linked covered stopAt within found op args
          below facts.xNarrow
          (fun r isY ty mem => facts.plain r isY ty (by simp only [recordDsts, op, args]; exact mem))
          (fun label e' nz => facts.notTry label (by simp [args, e']) nz)
          low head image fetched (nextOf (List.cons.inj e).2) process moves
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, e⟩ := LiftRecordDecode.lower_put_record_create op args low
        exact put_record_create_decoded (lands := lands) setting codeFits site facts.uncaught linked covered
          facts.layouts stopAt within found op args below facts.xNarrow
          (fun r isY ty e' => facts.plain r isY ty (by simp [recordDsts, op, args, e']))
          (fun label e' nz => facts.notTry label (by simp [args, e']) nz) low head image fetched
          (nextOf (List.cons.inj e).2) process moves
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, e⟩ := LiftRecordDecode.lower_put_record_update op args notNil low
        exact put_record_update_decoded (lands := lands) setting codeFits site facts.uncaught linked covered
          stopAt within found op args notNil below facts.xNarrow
          (fun r isY ty e' => facts.plain r isY ty (by simp [recordDsts, op, args, e']))
          (fun label e' nz => facts.notTry label (by simp [args, e']) nz) low head image fetched
          (nextOf (List.cons.inj e).2) process moves
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, e⟩ := LiftRecordDecode.lower_update_record op args low
        exact update_record_decoded (lands := lands) setting codeFits site facts.uncaught linked stopAt within found
          op args below facts.xNarrow
          (fun r isY ty e' => facts.plain r isY ty (by simp [recordDsts, op, args, e'])) low head image fetched
          (nextOf (List.cons.inj e).2) process moves
  · have jumpFamily := pendingBlockLabel_family pending setting label fetched
    rw [family] at jumpFamily
    cases jumpFamily

end BeamcProofs.Top.LiftRecordFamilySites

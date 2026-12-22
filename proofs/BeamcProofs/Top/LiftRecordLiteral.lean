import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftFloatFamilySites

/-! # `{Module, Name}` record ids (F4: 189 and 191 with a literal id)

`record_ref_literal`: when the source reads a literal record id as the pair `{M, N}` of atoms, the lifter's
`record_ref` gives the external reference to the same two atoms. The lifter walks its literal pool (the
root, then the two children); the program's literal table gives each node its value
(`programLink_literal_slot`).
-/

namespace BeamcProofs.Top.LiftRecordLiteral

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftReadPrefix
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

set_option maxHeartbeats 2000000

variable {World : Type}

/-- A pool node whose value is an atom is that atom's node. -/
theorem atom_node {core : ssa.SsaProgram} {k : Nat} {node : ssa.LitNode} {a : Nat}
    (found : core.literals.val[k]? = some node)
    (value : (CoreToFullSsa.programLink (funIndex := none) core).literal k = some (.atom a)) :
    ∃ g : U32, node = .Atom g ∧ g.val = a := by
  obtain ⟨pre, -, -, slot⟩ := CoreToFullSsa.programLink_literal_slot found
  rw [value] at slot
  cases node with
  | Atom g =>
    simp only [CoreToFullSsa.literalNodeSpec, Option.pure_def, Option.some.injEq, FullVal.atom.injEq] at slot
    exact ⟨g, rfl, slot.symm⟩
  | _ =>
    exfalso
    have h := slot.symm
    simp only [CoreToFullSsa.literalNodeSpec] at h
    try split at h
    all_goals simp [Option.bind_eq_some_iff] at h

/-- A pool node whose value is a pair is a two-element tuple node, and the children carry the values. -/
theorem pair_node {core : ssa.SsaProgram} {k : Nat} {node : ssa.LitNode} {x y : FullVal}
    (found : core.literals.val[k]? = some node)
    (value : (CoreToFullSsa.programLink (funIndex := none) core).literal k = some (.tuple [x, y])) :
    ∃ (ids : alloc.vec.Vec U32) (a b : U32), node = .Tuple ids ∧ ids.val = [a, b] ∧ a.val < k ∧ b.val < k ∧
      (CoreToFullSsa.programLink (funIndex := none) core).literal a.val = some x ∧
      (CoreToFullSsa.programLink (funIndex := none) core).literal b.val = some y := by
  obtain ⟨pre, size, agree, slot⟩ := CoreToFullSsa.programLink_literal_slot found
  rw [value] at slot
  cases node with
  | Tuple ids =>
    have h := slot.symm
    simp only [CoreToFullSsa.literalNodeSpec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, FullVal.tuple.injEq] at h
    obtain ⟨values, run, rfl⟩ := h
    obtain ⟨len, each⟩ := LiftRecordFamilySites.mapM_get run
    obtain ⟨a, b, two⟩ : ∃ a b, ids.val = [a, b] := List.length_eq_two.mp (by simpa using len.symm)
    obtain ⟨a', atA, valueA⟩ := each 0 x rfl
    obtain ⟨b', atB, valueB⟩ := each 1 y rfl
    rw [two] at atA atB
    obtain rfl : a = a' := by simpa using atA
    obtain rfl : b = b' := by simpa using atB
    have below : ∀ {c : U32} {v : FullVal}, pre[c.val]?.join = some v → c.val < k := by
      intro c v at_
      rw [← size]
      by_contra out
      simp [Array.getElem?_eq_none (by omega : pre.size ≤ c.val)] at at_
    exact ⟨ids, a, b, rfl, two, below valueA, below valueB, (agree _ (below valueA)).symm.trans valueA,
      (agree _ (below valueB)).symm.trans valueB⟩
  | _ =>
    exfalso
    have h := slot.symm
    simp only [CoreToFullSsa.literalNodeSpec] at h
    try split at h
    all_goals simp [Option.bind_eq_some_iff] at h

/-- **A `{M, N}` literal id names the same record on both sides.** -/
theorem record_ref_literal
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {s t : Frame} (site : FramePlacement core s t)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {st : FnLift} {i : U32} {index : Usize} {r : ssa.RecordRef} {m n : Nat}
    (value : site.context.literals[i.val]?.join = some (.tuple [.atom m, .atom n]))
    (run : FnLift.record_ref st site.lifted.input (.LiteralRef i) index = ok (.Ok r)) :
    ∃ target, r = .External target ∧ target.mod_atom.val = m ∧ target.name_atom.val = n := by
  have resolved : site.context.literals[i.val]? = some (some (.tuple [.atom m, .atom n])) := by
    cases h : site.context.literals[i.val]? with
    | none => simp [h] at value
    | some o => rw [h] at value; simpa using value
  unfold FnLift.record_ref at run
  dsimp only at run
  obtain ⟨root, rootRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨node, nodeRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨mapped, found⟩ :=
    LiftFloatFamilySites.placed_literal_node setting site rootRun nodeRun
  have rootInside := (LiftFloatFamilySites.placed_pool setting site).1 rootRun
  obtain ⟨ids, a, b, rfl, two, belowA, belowB, valueA, valueB⟩ := pair_node found (linked.literals _ _ _ mapped resolved)
  dsimp only at run
  split at run
  · obtain ⟨c0, at0, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨node0, run0, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨c1, at1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨node1, run1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨in0, val0⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ at0
    obtain ⟨in1, val1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ at1
    obtain rfl : c0 = a := by rw [val0]; simp [two]
    obtain rfl : c1 = b := by rw [val1]; simp [two]
    obtain ⟨g, rfl, rfl⟩ := atom_node
      (LiftFloatFamilySites.placed_node setting site (by omega) run0) valueA
    obtain ⟨h, rfl, rfl⟩ := atom_node
      (LiftFloatFamilySites.placed_node setting site (by omega) run1) valueB
    dsimp only at run
    cases Result.ok_injective run
    exact ⟨_, rfl, rfl, rfl⟩
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run

/-! ## How the two instructions decode with a literal id -/

open private pairs lowerComparison lowerBits lowerStructured lowerFrameAndTypes lowerFloat lowerBitsExtra
  lowerRecords lowerSingle from BeamcProofs.Frontend.DecodeInstructions

private theorem none_right (x : Option FullBeam.Instr) : (x <|> none) = x := by cases x <;> rfl

private theorem none_left (x : Option FullBeam.Instr) : (none <|> x) = x := rfl

/-- 181, 188 and 189 reach only the structured group. -/
theorem lower_structured {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (range : ins.opcode.val = 181 ∨ ins.opcode.val = 188 ∨ ins.opcode.val = 189)
    (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ i, lowerStructured ctx ins.opcode.val ins.args.val = some i ∧ l = [i] := by
  generalize hop : ins.opcode.val = op at range low ⊢
  generalize hargs : ins.args.val = args at low ⊢
  have single : Frontend.lowerInstruction ctx pc ins = (lowerStructured ctx op args).map fun i => [i] := by
    have cmp : lowerComparison ctx op args = none := by
      unfold lowerComparison
      rcases range with rfl | rfl | rfl <;> split <;> first | rfl | simp_all
    have bits : lowerBits ctx op args = none := by
      unfold lowerBits
      rcases range with rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have float : lowerFloat ctx op args = none := by
      unfold lowerFloat
      rcases range with rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have extra : lowerBitsExtra ctx op args = none := by
      unfold lowerBitsExtra
      dsimp only
      rcases range with rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have records : lowerRecords ctx op args = none := by
      unfold lowerRecords
      rcases range with rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have frame : lowerFrameAndTypes ctx op args = none := by
      unfold lowerFrameAndTypes
      rcases range with rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have chain : lowerSingle ctx pc op args = lowerStructured ctx op args := by
      have groups : lowerSingle ctx pc op args = (lowerComparison ctx op args <|> lowerBits ctx op args <|>
          lowerStructured ctx op args <|> lowerFloat ctx op args <|> lowerBitsExtra ctx op args <|>
          lowerRecords ctx op args <|> lowerFrameAndTypes ctx op args) := by
        rcases range with rfl | rfl | rfl <;> rfl
      rw [groups, cmp, bits, float, extra, records, frame, none_left, none_left, none_right, none_right, none_right,
        none_right]
    unfold Frontend.lowerInstruction
    rw [hop, hargs]
    rcases range with rfl | rfl | rfl <;> split <;> first | omega | (rw [← chain])
  rw [single] at low
  obtain ⟨i, at_, rfl⟩ := Option.map_eq_some_iff.mp low
  exact ⟨i, at_, rfl⟩

/-- 191 reaches only the record group. -/
theorem lower_191 {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (op : ins.opcode.val = 191) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ i, lowerRecords ctx 191 ins.args.val = some i ∧ l = [i] := by
  generalize hargs : ins.args.val = args at low ⊢
  have single : Frontend.lowerInstruction ctx pc ins = (lowerRecords ctx 191 args).map fun i => [i] := by
    have cmp : lowerComparison ctx 191 args = none := by unfold lowerComparison; split <;> first | rfl | simp_all
    have bits : lowerBits ctx 191 args = none := by unfold lowerBits; split <;> first | rfl | omega | simp_all
    have structured : lowerStructured ctx 191 args = none := by
      unfold lowerStructured; split <;> first | rfl | omega | simp_all
    have float : lowerFloat ctx 191 args = none := by unfold lowerFloat; split <;> first | rfl | omega | simp_all
    have extra : lowerBitsExtra ctx 191 args = none := by
      unfold lowerBitsExtra; dsimp only; split <;> first | rfl | omega | simp_all
    have frame : lowerFrameAndTypes ctx 191 args = none := by
      unfold lowerFrameAndTypes; split <;> first | rfl | omega | simp_all
    have chain : lowerSingle ctx pc 191 args = lowerRecords ctx 191 args := by
      have groups : lowerSingle ctx pc 191 args = (lowerComparison ctx 191 args <|> lowerBits ctx 191 args <|>
          lowerStructured ctx 191 args <|> lowerFloat ctx 191 args <|> lowerBitsExtra ctx 191 args <|>
          lowerRecords ctx 191 args <|> lowerFrameAndTypes ctx 191 args) := rfl
      rw [groups, cmp, bits, structured, float, extra, frame, none_left, none_left, none_left, none_left,
        none_left, none_right]
    unfold Frontend.lowerInstruction
    rw [op, hargs]
    split <;> first | omega | (rw [← chain])
  rw [single] at low
  obtain ⟨i, at_, rfl⟩ := Option.map_eq_some_iff.mp low
  exact ⟨i, at_, rfl⟩

/-- **How a `{M, N}` `put_record` (189) creation decodes.** -/
theorem lower_put_record_external {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {fail dst : beam.BeamArg} {i : U32} {hint : U64} {fields : alloc.vec.Vec beam.BeamArg}
    (op : ins.opcode.val = 189)
    (args : ins.args.val = [fail, .LiteralRef i, .Nil, dst, .Unsigned hint, .List fields])
    {l : List FullBeam.Instr} (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ ps keys values d fl m n, pairs fields.val = some ps ∧ ps.mapM (ctx.atom ∘ Prod.fst) = some keys ∧
      ps.mapM (ctx.src ∘ Prod.snd) = some values ∧ Frontend.register dst = some d ∧
      ctx.failTarget fail = some fl ∧ ctx.literals[i.val]?.join = some (.tuple [.atom m, .atom n]) ∧
      l = [.exec (ctx.createExternal m n keys) values [d] fl] := by
  obtain ⟨instr, group, rfl⟩ := lower_structured (.inr (.inr op)) low
  rw [op, args] at group
  have run : (do
      let ps ← pairs fields.val
      let keys ← ps.mapM (ctx.atom ∘ Prod.fst)
      let values ← ps.mapM (ctx.src ∘ Prod.snd)
      let d ← Frontend.register dst
      let fl ← ctx.failTarget fail
      let .tuple [.atom m, .atom n] ← ctx.literals[i.val]?.join | none
      pure (.exec (ctx.createExternal m n keys) values [d] fl) : Option FullBeam.Instr) = some instr := group
  obtain ⟨ps, hp, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨keys, hk, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨values, hv, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨d, hd, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨fl, hf, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨id, hid, run⟩ := Option.bind_eq_some_iff.mp run
  split at run
  · rename_i m n
    obtain rfl := Option.some.inj run
    exact ⟨ps, keys, values, d, fl, m, n, hp, hk, hv, hd, hf, hid, rfl⟩
  · cases run

/-- **How a `{M, N}` `get_record_field` (191) decodes.** -/
theorem lower_get_record_field_external {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {fail src : beam.BeamArg} {i : U32} {field dst : beam.BeamArg}
    (op : ins.opcode.val = 191) (args : ins.args.val = [fail, src, .LiteralRef i, field, dst])
    {l : List FullBeam.Instr} (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ m n f s d fl, ctx.literals[i.val]?.join = some (.tuple [.atom m, .atom n]) ∧ ctx.atom field = some f ∧
      ctx.src src = some s ∧ Frontend.register dst = some d ∧ ctx.failTarget fail = some fl ∧
      l = [.exec (.getRecordField (.external m n) f) [s] [d] fl] := by
  obtain ⟨instr, group, rfl⟩ := lower_191 op low
  rw [args] at group
  have run : (do
      let .tuple [.atom m, .atom n] ← ctx.literals[i.val]?.join | none
      let f ← ctx.atom field
      let s ← ctx.src src
      let d ← Frontend.register dst
      let fl ← ctx.failTarget fail
      pure (.exec (.getRecordField (.external m n) f) [s] [d] fl) : Option FullBeam.Instr) = some instr := group
  obtain ⟨id, hid, run⟩ := Option.bind_eq_some_iff.mp run
  split at run
  · rename_i m n
    obtain ⟨f, hf, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨s, hs, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨d, hd, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨fl, hfl, run⟩ := Option.bind_eq_some_iff.mp run
    obtain rfl := Option.some.inj run
    exact ⟨m, n, f, s, d, fl, hid, hf, hs, hd, hfl, rfl⟩
  · cases run

/-! ## The sites -/

open BeamcProofs.Top.LiftRecordFamilySites
open BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

/-- **`RECORD-LAYOUT` for `{M, N}` ids.** The program's record table, as the linked row reads it
(`ExtCtx.layout`), is the one the source projection resolves `{M, N}` creations with (`RealLift.records`),
and a module's own declaration is its entry there. -/
def ExternalLayoutLinked {core : ssa.SsaProgram} [ProgOf core] (real : RealLift core) {s t : Frame}
    (site : FramePlacement core s t) : Prop :=
  ∀ m n : Nat, (CoreToFullSsa.ExtCtx.ofProgram core).layout m n = some (real.records m n) ∧
    (m = site.context.modAtom → site.context.layoutNamed n = real.records m n)

/-- **`get_record_field` (191) with a `{M, N}` id, from its decoding.** -/
theorem get_record_field_external_decoded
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
    (args : ins.args.val = [failArg, srcArg, .LiteralRef i, fieldArg, dstArg])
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
    {s' : State World} {events : Trace} (moves : LiftGuard.sourceStep runtime source s = .next events s') :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨m, n, f, sv, d, fl, idDec, fieldDec, srcDec, dDec, flDec, rfl⟩ :=
    lower_get_record_field_external op args low
  simp only [List.head?_cons, Option.some.injEq] at head
  subst head
  obtain rfl := image_fixed image rfl rfl
  have opcode : ins.opcode = 191#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨dst, rfl, rfl, dstRange, aliasFree⟩ :=
    dst_of_register dDec plain xNarrow (below dstArg (by simp [args]))
  obtain ⟨x, value⟩ := read_one fetched moves
  have inRange := argInRange_of_registerBelow (below srcArg (by simp [args]))
  have argR : Slice.index_usize ins.args.deref 2#usize = ok (.LiteralRef i) := arg_at (by simp [args])
  have argK : Slice.index_usize ins.args.deref 3#usize = ok fieldArg := arg_at (by simp [args])
  have named : ∀ (st : FnLift) (recordArg fieldArg' : beam.BeamArg) (r : ssa.RecordRef) (g : U32),
      Slice.index_usize ins.args.deref 2#usize = ok recordArg →
      Slice.index_usize ins.args.deref 3#usize = ok fieldArg' →
      FnLift.record_ref st site.lifted.input recordArg site.bytecode = ok (.Ok r) →
      FnLift.global_atom st site.lifted.input fieldArg' site.bytecode = ok (.Ok g) →
      CoreToFullSsa.recordRef r = .external m n ∧ g.val = f := by
    intro st recordArg fieldArg' r g hR hK run frun
    obtain rfl := Result.ok_injective (argR.symm.trans hR)
    obtain rfl := Result.ok_injective (argK.symm.trans hK)
    obtain ⟨target, rfl, rfl, rfl⟩ := record_ref_literal setting site linked idDec run
    exact ⟨rfl, Option.some.inj ((LiftRecordDecode.global_atom_decoded linked frun).symm.trans fieldDec)⟩
  obtain ⟨label, rfl, failCase⟩ := failTarget_cases flDec
  have argF : Slice.index_usize ins.args.deref 0#usize = ok (.Label label) := arg_at (by simp [args])
  have argS : Slice.index_usize ins.args.deref 1#usize = ok srcArg := arg_at (by simp [args])
  have argD : Slice.index_usize ins.args.deref 4#usize = ok dst.operand := arg_at (by simp [args])
  rcases failCase with ⟨rfl, rfl⟩ | ⟨nonzero, pc, rfl, failPc⟩
  · exact LiftRecordFamily.record_field_raise_site setting codeFits site uncaught stopAt within found
      opcode argF argS argD linked inRange srcDec value dstRange aliasFree named fetched nextPc process moves
  · exact LiftRecordFamily.record_field_jump_site edgeArgsRead setting codeFits site stopAt within found
      opcode nonzero (notTry label rfl nonzero) argF argS argD linked inRange srcDec value dstRange aliasFree
      named failPc fetched nextPc process moves

/-- **A `{M, N}` `put_record` (189) creation, from its decoding.** The source resolves another module's
record against the whole program (`resolveRecords`), its own at once; the linked row reads the program's
record table (`layouts`). -/
theorem put_record_external_decoded
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (covered : site.lifted.input.m.atoms.val.length ≤ site.lifted.input.mc.atom_map.val.length)
    (layouts : ExternalLayoutLinked real site)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 189)
    {failArg dstArg : beam.BeamArg} {i : U32} {hint : U64} {fields : alloc.vec.Vec beam.BeamArg}
    (args : ins.args.val = [failArg, .LiteralRef i, .Nil, dstArg, .Unsigned hint, .List fields])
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
    {s' : State World} {events : Trace} (moves : LiftGuard.sourceStep runtime source s = .next events s') :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨ps, keys, values, d, fl, m, n, hp, hk, hv, dDec, flDec, idDec, rfl⟩ :=
    lower_put_record_external op args low
  simp only [List.head?_cons, Option.some.injEq] at head
  subst head
  obtain rfl : instruction = .reference (.exec
      (.createRecord (Frontend.exportedLayout (real.records m n)) m n keys) values [d] fl) := by
    by_cases own : m = site.context.modAtom
    · rw [show site.context.createExternal m n keys =
        .createRecord (Frontend.exportedLayout (site.context.layoutNamed n)) m n keys from by
          rw [Frontend.Context.createExternal, if_pos own], (layouts m n).2 own] at image
      exact image_fixed image rfl rfl
    · rw [show site.context.createExternal m n keys = .createRecordPending m n keys from by
        rw [Frontend.Context.createExternal, if_neg own]] at image
      exact image
  have opcode : ins.opcode = 189#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨dst, rfl, rfl, dstRange, aliasFree⟩ :=
    dst_of_register dDec plain xNarrow (below dstArg (by simp [args]))
  obtain ⟨xs, srcsRead⟩ := LiftB0Tuple.exec_reads fetched moves
  obtain ⟨sources, keyOf, evenLen, idxsLen⟩ :=
    put_record_fields site linked covered hp hk hv srcsRead
  have itemsBelow : ∀ b ∈ fields.val, RegisterItemBelow site.state.lay b := below (.List fields) (by simp [args])
  obtain ⟨label, rfl, failOf⟩ := failTarget_cases flDec
  have primOf : ∀ r : ssa.RecordRef,
      FnLift.record_ref site.state site.lifted.input (.LiteralRef i) site.bytecode = ok (.Ok r) →
      CoreToFullSsa.putRecordExt (.ofProgram core) r true keys =
        some (.createRecord (Frontend.exportedLayout (real.records m n)) m n keys) := by
    intro r run
    obtain ⟨target, rfl, rfl, rfl⟩ := record_ref_literal setting site linked idDec run
    simp only [CoreToFullSsa.putRecordExt, (layouts _ _).1]
    rfl
  exact LiftRecordFamily.put_record_create_prim_site edgeArgsRead setting codeFits site uncaught stopAt within
    found opcode (notTry label rfl) (arg_at (by simp [args])) (arg_at (x := .LiteralRef i) (by simp [args]))
    (arg_at (by simp [args])) (arg_at (x := dst.operand) (by simp [args])) (arg_at (x := .List fields) (by simp [args]))
    sources keyOf evenLen idxsLen (fun a mem => argInRange_of_item (itemsBelow a mem)) linked srcsRead dstRange
    aliasFree primOf failOf fetched
    (fun p q => LiftRecordFamily.create_record_reprocess runtime _ _ _ _ _ _ p q)
    (LiftRecordFamily.create_record_shape runtime _ _ _ _ _ _ _) nextPc process moves

end BeamcProofs.Top.LiftRecordLiteral

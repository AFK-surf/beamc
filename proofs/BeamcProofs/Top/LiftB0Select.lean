import BeamcProofs.Top.LiftB0Arms
import BeamcProofs.Top.LiftB0Test
import BeamcProofs.Top.LiftAtomSite
import BeamcProofs.Sim.BeamToSsa.LiftBranchSites
import BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
import BeamcProofs.Top.LiftEdgeLabelLanding
import BeamcProofs.Sim.BeamToSsa.LiftSwitchKeys

/-! Batch-0 lift row L9, `select_val` (59) and `select_tuple_arity` (60) with table keys: a placed
select is a `LocalStepSite.selectAfterRead`, for any subject the lifter reads silently (`select_read_site`).

The source decodes it to one `.select` (`LiftGuard.decodeSelect`): read the subject, read the
keys, jump to the first case whose key is exactly equal, else to the fail label. When every key
has a table shape (`SwitchKeys`: atom, small integer) the lifter (`lift_select`, `switch_cases`) closes the current row with one
`Switch Exact` terminator on the subject's id, one case per key in order (`SwitchKey.Atom
(atom_map i)`), and the fail label's edge as default; the compaction keeps the keys and remaps the
targets; the projection (`LiftSsaExt.termBlock`) fetches it as `.select .Exact`. The compare-chain
path (a key that is neither an atom nor small) is not covered. -/

namespace BeamcProofs.Top.LiftB0Select

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Top.LiftB0Test (dispatch_bounds read_x)

variable {World : Type}

open private terminate_fields from BeamcProofs.Sim.BeamToSsa.LiftLiteral


/-! ### The lifter side: the dispatch closes the row with one `Switch` -/

/-- **`select_val` (59) / `select_tuple_arity` (60), the dispatch on the table path.** The lifter reads the subject, resolves
the default edge, builds the case table and closes the current row with
`Switch value Exact cases default args`; nothing is skipped. -/
theorem select_dispatch {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (found : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 59#u16 ∨ ins.opcode = 60#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ operand value readState entriesArg entries failArg label defaultTarget defaultArgs
        cases allKeys,
      ins.args.val[0]? = some operand ∧
      FnLift.read state input operand index = ok (.Ok value, readState) ∧
      ins.args.val[2]? = some entriesArg ∧
      BeamcCore.Lift.ssa.lift.list_of entriesArg = ok entries ∧
      ins.args.val[1]? = some failArg ∧
      BeamcCore.Lift.ssa.lift.label_of failArg = ok label ∧
      FnLift.target readState input label index = ok (.Ok (defaultTarget, defaultArgs)) ∧
      FnLift.switch_cases readState input entries index = ok (.Ok (cases, allKeys)) ∧
      LiftLiteral.SelectFinish readState input ins value entries defaultTarget defaultArgs cases index
        allKeys after := by
  obtain ⟨selected, skipped⟩ := LiftLiteral.select_dispatch_parts found opcode run
  obtain ⟨ins', operand, value, readState, entriesArg, entries, failArg, label, defaultTarget,
    defaultArgs, cases, allKeys, atIndex, argAt0, read, argAt2, listed, argAt1, labelled, resolved,
    switched, finished⟩ := LiftLiteral.lift_select_parts selected
  have same := Result.ok_injective (atIndex.symm.trans (LiftRegisters.indexed_of_getElem? _ _ _ found))
  subst same
  have arg : ∀ (k : Usize) (a : beam.BeamArg),
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins'.args k = ok a →
      ins'.args.val[k.val]? = some a := fun k a indexed => by
    obtain ⟨inside, value⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
    rw [List.getElem?_eq_getElem inside, value]
  exact ⟨skipped, operand, value, readState, entriesArg, entries, failArg, label, defaultTarget,
    defaultArgs, cases, allKeys, arg _ _ argAt0, read, arg _ _ argAt2, listed, arg _ _ argAt1, labelled,
    resolved, switched, finished⟩

/-! ### The target side: the placed row's terminator is fetched as `.select` -/

set_option maxHeartbeats 800000 in
/-- **The closed switch row at the placement.** When the dispatch at a placement reads the subject up to
`readState` (current row `readRow`) and closes the row with `Switch value kind cases default args`, the target
point after the read's rows fetches the linked `.select` of that switch: the compaction keeps the keys and
remaps each case target and the default through the compaction's ids, and the linker turns each
remapped case into an edge to its dense row. -/
theorem switch_target {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip stop : Usize} {after : FnLift}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {value : ssa.ValId} {kind : ssa.SwitchKind} {cases : alloc.vec.Vec ssa.SwitchCase}
    {defaultTarget : ssa.BlockId} {defaultArgs : alloc.vec.Vec ssa.ValId}
    {readState : FnLift} {readRow : ssa.SsaBlock} (readActive : readState.cur = some site.current)
    (readAt : readState.blocks.val[site.current.val]? = some readRow)
    (grows : site.prefixRow.instrs.val <+: readRow.instrs.val)
    (closed : FnLift.terminate readState (.Switch value kind cases defaultTarget defaultArgs) = ok after) :
    ∃ (visited ids : alloc.vec.Vec U32) (count : U32) (updated : alloc.vec.Vec ssa.SwitchCase)
        (newDefault : U32) (edges : List (FullVal × FullSsa.Edge)) (fallback : FullSsa.Edge),
      site.original.term = .Switch value kind cases defaultTarget defaultArgs ∧
      site.original.instrs = readRow.instrs ∧
      visited.val.length = site.lifted.emitted.blocks.val.length ∧
      (∀ i, BeamcProofs.Ssa.marked visited.val i ↔ LiftReachability.Reachable site.lifted.emitted.blocks i) ∧
      ssa.verify.compact_ids (alloc.vec.Vec.deref visited) = ok (ids, count) ∧
      ids.val[defaultTarget.val]? = some newDefault ∧
      updated.val.length = cases.val.length ∧
      (∀ (i : Nat) (c : ssa.SwitchCase), cases.val[i]? = some c → ∃ moved, updated.val[i]? = some moved ∧
        LiftEdges.RemappedCase (alloc.vec.Vec.deref ids) c moved) ∧
      List.Forall₂ (LiftBranchSites.LinkedCase site.fn site.base site.entry.params.val) updated.val edges ∧
      CoreToFullSsa.edge site.fn site.base site.entry.params.val newDefault defaultArgs.val = some fallback ∧
      (∀ j, LiftReachability.Reachable site.lifted.emitted.blocks j →
        ∃ id : U32, ids.val[j]? = some id ∧ id.val = LiftNumbering.reachableRank site.visited.val j) ∧
      program.fetch { t.point with
          pc := t.point.pc + (readRow.instrs.val.length - site.prefixRow.instrs.val.length) } =
        some (.select kind (CoreToFullSsa.operand site.entry.params.val value) edges fallback) := by
  have le := grows.length_le
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  have inside : site.current.val < readState.blocks.val.length :=
    (List.getElem?_eq_some_iff.mp readAt).1
  obtain ⟨afterEq, rows⟩ := terminate_fields readActive inside closed
  have cleared : after.cur = none := by rw [afterEq]
  have insideAfter : site.current.val < after.blocks.val.length := by
    rw [rows, List.length_set]; exact inside
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch
    (by rw [cleared]; intro h; cases h) insideAfter bounded
  have closedAt : after.blocks.val[site.current.val]? =
      some { readRow with term := .Switch value kind cases defaultTarget defaultArgs } := by
    have pre : readState.blocks.val[site.current.val] = readRow :=
      Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans readAt)
    rw [rows, List.getElem?_set_self inside, pre]
  rw [← final, site.originalAt] at closedAt
  have rawEq := Option.some.inj closedAt
  have rawTerm : site.original.term = .Switch value kind cases defaultTarget defaultArgs := by
    rw [rawEq]
  have rawBody : site.original.instrs = readRow.instrs := by rw [rawEq]
  -- the compacted row
  obtain ⟨visited, ids, count, width, _, _, reachable, compacted, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, mapped, final, header, _, rank, remap, finalAt, _, _, termAt, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have insideEmitted := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  rw [denseEq, site.rowAt] at finalAt
  obtain rfl := Option.some.inj finalAt
  have keepTerm := remap.2.2.2
  rw [rawTerm] at keepTerm
  obtain ⟨updated, newDefault, shape, defaultAt, size, casesAt⟩ := LiftEdges.remap_switch keepTerm
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  obtain ⟨entry, edges, fallback, head, linked, linkedDefault, fetched⟩ :=
    LiftBranchSites.linked_switch site.lifted.installed located projected site.rowAt (termAt.trans shape)
  rw [site.entryAt] at head
  obtain rfl := Option.some.inj head
  have offsetEq : site.offset + (readRow.instrs.val.length - site.prefixRow.instrs.val.length) =
      site.row.instrs.val.length := by
    have := site.offsetEq
    have lower := site.widthLower
    have upper := site.widthUpper
    rw [rawBody] at lower upper this
    omega
  have ranks : ∀ j, LiftReachability.Reachable site.lifted.emitted.blocks j →
      ∃ id : U32, ids.val[j]? = some id ∧ id.val = LiftNumbering.reachableRank site.visited.val j := by
    intro j hj
    have inRange : j < site.lifted.emitted.blocks.val.length := by
      rw [← width]; exact BeamcProofs.Ssa.marked_in_range ((reachable j).mpr hj)
    obtain ⟨id, _, _, _, idAt, idRank, _⟩ :=
      retained j _ (List.getElem?_eq_getElem inRange) hj
    refine ⟨id, idAt, ?_⟩
    rw [idRank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  refine ⟨visited, ids, count, updated, newDefault, edges, fallback, rawTerm, rawBody, width, reachable,
    compacted, by simpa only [BeamcProofs.Ssa.deref_val] using defaultAt, size, casesAt, linked,
    linkedDefault, ranks, ?_⟩
  rw [site.targetPc]
  simp only
  rw [Nat.add_assoc, offsetEq]
  exact fetched

/-! ### The case table: one case per key/label pair -/

/-! ### `FnLift.target`: the label's block, its number and its edge arguments -/

/-- A resolved label: its lifter block, that block's SSA number (not `NONE`), and the edge
arguments into it. -/
theorem target_parts {state : FnLift} {input : LiftInput} {label : U32} {index : Usize}
    {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (run : FnLift.target state input label index = ok (.Ok (target, args))) :
    ∃ dest : Usize, LiftHandlerAnalysis.LabelBlock state label dest ∧
      state.ssa_of.val[dest.val]? = some target ∧ target ≠ BeamcCore.Lift.ssa.program.NONE ∧
      FnLift.edge_args state input dest none index = ok (.Ok args) := by
  unfold FnLift.target at run
  obtain ⟨r, blockRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases r with dest | err
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    obtain ⟨number, numberRun, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    · rename_i present
      obtain ⟨r1, edgeRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
      rcases r1 with values | err
      · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
        obtain rfl := Result.ok_injective cf1Run
        have same := Result.ok_injective run
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        obtain ⟨numberLt, numberVal⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ numberRun
        refine ⟨dest, (LiftHandlerAnalysis.block_of_label_ok blockRun).1, ?_, present, edgeRun⟩
        rw [List.getElem?_eq_getElem numberLt, numberVal]
      · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
        obtain rfl := Result.ok_injective cf1Run
        obtain ⟨e, h⟩ := LiftCloseFields.residual_err run
        cases h
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    obtain ⟨e, h⟩ := LiftCloseFields.residual_err run
    cases h

/-! ### The source side: the decoded select reads the atom keys in order -/

open private selectCases from BeamcProofs.Sim.BeamToSsa.LiftGuard

/-- `selectCases` decodes the key/label pairs in order (a trailing unpaired entry is dropped). -/
theorem selectCases_spec {ctx : Frontend.Context} :
    ∀ {entries : List beam.BeamArg} {decoded : List (FullBeam.Src × Nat)},
      selectCases ctx entries = some decoded →
      decoded.length = entries.length / 2 ∧
        ∀ j p, decoded[j]? = some p → ∃ key label, entries[2 * j]? = some key ∧
          entries[2 * j + 1]? = some label ∧ ctx.src key = some p.1 ∧ ctx.jumpTarget label = some p.2
  | [], decoded, h => by
    simp [selectCases] at h; subst h; simp
  | [_], decoded, h => by
    simp [selectCases] at h; subst h; simp
  | key :: label :: tail, decoded, h => by
    simp only [selectCases] at h
    obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hrest, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := (Option.some.inj h).symm
    obtain ⟨len, rows⟩ := selectCases_spec hrest
    refine ⟨by simp [len]; omega, ?_⟩
    intro j p found
    cases j with
    | zero =>
      obtain rfl := (Option.some.inj found).symm
      exact ⟨key, label, rfl, rfl, hk, hl⟩
    | succ j =>
      obtain ⟨key', label', a, b, c, d⟩ := rows j p (by simpa using found)
      refine ⟨key', label', ?_, ?_, c, d⟩
      · rw [show 2 * (j + 1) = 2 * j + 2 by omega]; simpa using a
      · rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega]; simpa using b

/-- The reference front end decodes a hinted x register as the register. -/
theorem subject_src {a : beam.BeamArg} {r : U32} (subj : LiftAdmit.XSubject a r) (ctx : Frontend.Context) :
    ctx.src a = ctx.src (.XReg r) := by
  rcases subj with rfl | ⟨hint, rfl⟩
  · rfl
  · simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate]

/-- The production kind of a select opcode: `Exact` for 59, `TupleArity` for 60. -/
theorem selectKind_of (ins : beam.BeamInstr) :
    LiftLiteral.selectKind ins = (if ins.opcode = 60#u16 then .TupleArity else .Exact) := by
  unfold LiftLiteral.selectKind
  have same : beam.opcodes.OP_SELECT_TUPLE_ARITY = 60#u16 := by
    unfold beam.opcodes.OP_SELECT_TUPLE_ARITY; rfl
  rw [same]

/-- **The decoded select, either opcode, any subject.** -/
theorem decode_select {ctx : Frontend.Context} {ins : beam.BeamInstr} {instruction : LiftGuard.SourceSelect}
    {subject failArg : beam.BeamArg} {list : alloc.vec.Vec beam.BeamArg} {more : List beam.BeamArg}
    (opcode : ins.opcode = 59#u16 ∨ ins.opcode = 60#u16)
    (args : ins.args.val = subject :: failArg :: .List list :: more)
    (decoded : LiftGuard.decodeSelect ctx ins = some instruction) :
    instruction.kind = LiftLiteral.selectKind ins ∧ ctx.src subject = some instruction.operand ∧
      selectCases ctx list.val = some instruction.cases ∧
      ctx.jumpTarget failArg = some instruction.fallback := by
  rw [selectKind_of ins]
  unfold LiftGuard.decodeSelect at decoded
  rcases opcode with op | op
  · have number : ins.opcode.val = 59 := by rw [op]; rfl
    have other : ¬ ins.opcode = 60#u16 := by rw [op]; decide
    rw [if_neg other]
    simp only [number, args] at decoded
    cases subjectIs : ctx.src subject with
    | none => simp [subjectIs] at decoded
    | some src =>
      cases casesIs : selectCases ctx list.val with
      | none => simp [subjectIs, casesIs] at decoded
      | some cs =>
        cases failIs : ctx.jumpTarget failArg with
        | none => simp [subjectIs, casesIs, failIs] at decoded
        | some pc =>
          simp [subjectIs, casesIs, failIs] at decoded
          subst decoded
          exact ⟨rfl, rfl, rfl, rfl⟩
  · have number : ins.opcode.val = 60 := by rw [op]; rfl
    rw [if_pos op]
    simp only [number, args] at decoded
    cases subjectIs : ctx.src subject with
    | none => simp [subjectIs] at decoded
    | some src =>
      cases casesIs : selectCases ctx list.val with
      | none => simp [subjectIs, casesIs] at decoded
      | some cs =>
        cases failIs : ctx.jumpTarget failArg with
        | none => simp [subjectIs, casesIs, failIs] at decoded
        | some pc =>
          simp [subjectIs, casesIs, failIs] at decoded
          subst decoded
          exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The decoded select on an x register**, plain or with a type hint. -/
theorem decode_select_x {ctx : Frontend.Context} {ins : beam.BeamInstr} {instruction : LiftGuard.SourceSelect}
    {a : beam.BeamArg} {r : U32} {failArg : beam.BeamArg} {list : alloc.vec.Vec beam.BeamArg}
    (opcode : ins.opcode = 59#u16 ∨ ins.opcode = 60#u16) (args : ins.args.val = [a, failArg, .List list])
    (subj : LiftAdmit.XSubject a r) (decoded : LiftGuard.decodeSelect ctx ins = some instruction) :
    r.val < 1024 ∧ instruction.operand = .reg r.val := by
  obtain ⟨-, operand, -, -⟩ := decode_select opcode args decoded
  rw [subject_src subj ctx] at operand
  simp only [Frontend.Context.src, Frontend.source, Frontend.register] at operand
  by_cases small : r.val < 1024
  · simp [small, Frontend.immediate] at operand
    exact ⟨small, operand.symm⟩
  · simp [small, Frontend.immediate] at operand

/-- An atom key decodes to its literal atom, read as the decoder's atom id. -/
theorem atom_key_read {ctx : Frontend.Context} {i g : U32} {key : FullBeam.Src} {regs : RegFile}
    (linked : Frontend.atomId ctx.link ctx.module i.val = some g.val)
    (decoded : ctx.src (.Atom i) = some key) : key.read regs = some (.atom g.val) := by
  simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate, linked] at decoded
  subst decoded
  rfl

/-- A table key decodes to the value of its lifter key: an atom through the linkage, a small
unsigned integer as itself. -/
theorem table_key_read {ctx : Frontend.Context} {input : LiftInput}
    (atoms : ∀ (i : Nat) (g : U32), input.mc.atom_map.val[i]? = some g →
      Frontend.atomId ctx.link ctx.module i = some g.val)
    {keyArg : beam.BeamArg} {key : ssa.SwitchKey} {src : FullBeam.Src} {regs : RegFile}
    (row : KeyRow input keyArg key) (decoded : ctx.src keyArg = some src) :
    src.read regs = some (CoreToFullSsa.switchKey key) := by
  rcases row with ⟨i, g, rfl, mapped, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨n, rfl, small, rfl⟩
  · exact atom_key_read (atoms i.val g mapped) decoded
  · simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate] at decoded
    subst decoded
    simp [FullBeam.Src.read, CoreToFullSsa.switchKey]
  · have lt : n.val < 2 ^ 63 := by omega
    simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate] at decoded
    obtain ⟨-, rfl⟩ := decoded
    have cast : (UScalar.hcast .I64 n).val = (n.val : Int) := by
      have toInt : (UScalar.hcast .I64 n).val = n.bv.toInt := by
        rw [UScalar.hcast_val_eq, BitVec.toInt_eq_toNat_bmod]; rfl
      rw [toInt, BitVec.toInt_eq_toNat_bmod]
      have : n.bv.toNat = n.val := rfl
      rw [this]
      simp only [Int.bmod]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      split <;> omega
    simp [FullBeam.Src.read, CoreToFullSsa.switchKey, cast]

/-! ### Helpers -/

/-- `Forall₂` from equal lengths and an index-wise relation. -/
theorem forall₂_of_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length →
      (∀ (i : Nat) (a : α) (b : β), l₁[i]? = some a → l₂[i]? = some b → R a b) → List.Forall₂ R l₁ l₂
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: xs, b :: bs, h, rel =>
    .cons (rel 0 a b rfl rfl) (forall₂_of_getElem? (by simpa using h)
      fun i a' b' ha hb => rel (i + 1) a' b' (by simpa using ha) (by simpa using hb))

/-- `mapM` succeeds when every element maps. -/
theorem mapM_exists {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, (f x).isSome) → ∃ r, l.mapM f = some r
  | [], _ => ⟨[], rfl⟩
  | x :: rest, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (by simp))
    obtain ⟨ys, hys⟩ := mapM_exists f rest fun z zm => h z (by simp [zm])
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

/-- A `Forall₂` relates the elements at equal indices. -/
theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      ∀ (i : Nat) (a : α) (b : β), l₁[i]? = some a → l₂[i]? = some b → R a b
  | _, _, .nil, _, _, _, h, _ => by simp at h
  | _, _, .cons head _, 0, _, _, ha, hb => by
    simp at ha hb; subst ha; subst hb; exact head
  | _, _, .cons _ tail, i + 1, a, b, ha, hb =>
    forall₂_getElem? tail i a b (by simpa using ha) (by simpa using hb)

/-! ### L9 -/

set_option maxHeartbeats 800000 in
/-- **A table select (`select_val` 59 / `select_tuple_arity` 60) with table keys, at a frame placement.**
`reads` runs the rows that read the subject. The source reads the subject and the keys and jumps to the selected
case's label or the fail label; the target runs the read, then fetches the linked `.select kind` on the
subject's slot with the same keys in the same order; the chosen arm (case or default) lands through
`EDGE-LABEL-LANDING`. -/
theorem select_read_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {real : LiftHopGeneric.RealLift core}
    {s t : State World}
    (setting : LiftHopGeneric.Setting runtime core real program source)
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {subject failArg : beam.BeamArg} {list : alloc.vec.Vec beam.BeamArg}
    {more : List beam.BeamArg}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 59#u16 ∨ ins.opcode = 60#u16)
    (args : ins.args.val = subject :: failArg :: .List list :: more) (keys : SwitchKeys list.val)
    {instruction : LiftGuard.SourceSelect}
    (decoded : LiftGuard.decodeSelect site.context ins = some instruction)
    (fetched : source.fetch s.frame.point = some (.select instruction))
    {value : FullVal} (subjectRead : instruction.operand.read s.frame.regs = some value)
    (reads : ∀ (id : ssa.ValId) (readState : FnLift),
      FnLift.read site.state site.lifted.input subject site.bytecode = ok (.Ok id, readState) →
      ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
        readRow.instrs.val <+: site.original.instrs.val →
        readState.val_types.val <+: site.fn.val_types.val →
        readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
        ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
          LiftReadPrefix.ReadDone site readState readRow ready ∧
          (CoreToFullSsa.operand site.entry.params.val id).read ready.frame.regs = some value ∧
          ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
            ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
              t.frame.regs (CoreToFullSsa.slot site.entry.params.val a))
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    (codeFits : LiftHopGeneric.F0CodeFits real) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  -- the lifter: the table path
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨_, operand, id, readState, entriesArg, entries, failArg', label, defaultTarget, defaultArgs,
    table, allKeys, operandAt, readRun, entriesAt, listed, failAt, labelled, resolvedDefault, switched,
    finished⟩ := select_dispatch found opcode dispatch
  rw [args] at operandAt entriesAt failAt
  obtain rfl := (Option.some.inj operandAt).symm
  obtain rfl := (Option.some.inj entriesAt).symm
  obtain rfl := (Option.some.inj failAt).symm
  simp only [BeamcCore.Lift.ssa.lift.list_of] at listed
  obtain rfl := (Result.ok_injective listed).symm
  have entriesVal : (alloc.vec.Vec.deref list).val = list.val := BeamcProofs.Ssa.deref_val list
  obtain ⟨rfl, tableSize, rows⟩ := switch_cases_keys (by rw [entriesVal]; exact keys) switched
  rw [entriesVal] at tableSize rows
  have closed : FnLift.terminate readState
      (.Switch id (LiftLiteral.selectKind ins) table defaultTarget defaultArgs) = ok after := by
    cases finished with
    | table closed => exact closed
  -- the target: the subject's rows, then the linked select
  have mono := LiftReadPrefix.read_mono readRun site.active
  have readActive : readState.cur = some site.current := mono.fields.2.2.1.trans site.active
  obtain ⟨readRow, readAt, grows⟩ := mono.row _ site.prefixAt
  obtain ⟨visited, ids, count, updated, newDefault, edges, fallback, rawTerm, rawBody, _, _, _, defaultAt,
    updatedSize, remapped, linkedCases, linkedDefault, ranks, targetAt⟩ :=
    switch_target site projected unique fits stopAt within dispatch readActive readAt grows closed
  obtain ⟨_, typesKept, litsKept, _⟩ := dispatch_bounds site fits stopAt within dispatch
  obtain ⟨afterEq, _⟩ := terminate_fields readActive (List.getElem?_eq_some_iff.mp readAt).1 closed
  have sameTypes : after.val_types = readState.val_types := by rw [afterEq]
  have sameLits : after.new_lits = readState.new_lits := by rw [afterEq]
  have sameLabels : after.label_block = readState.label_block := by rw [afterEq]
  have sameParams : after.param_regs = readState.param_regs := by rw [afterEq]
  have sameNumbers : after.ssa_of = readState.ssa_of := by rw [afterEq]
  obtain ⟨ready, events, setup, done, selectorRead, kept⟩ := reads _ _ readRun readRow readAt
    ⟨[], by rw [rawBody, List.append_nil]⟩ (sameTypes ▸ typesKept) (sameLits ▸ litsKept)
  have grown := LiftEmissionGrowth.lift_instr_grows dispatch
  have bounds := congrArg (fun table : LiftBoundsFields.EffectTable => table.2.2.1)
    (LiftBoundsFields.lift_instr_bounds dispatch)
  simp only [LiftBoundsFields.effectTable] at bounds
  have labels : readState.label_block = site.state.label_block := sameLabels.symm.trans bounds
  have params : readState.param_regs = site.state.param_regs := sameParams.symm.trans grown.params
  have numbers : readState.ssa_of = site.state.ssa_of := sameNumbers.symm.trans grown.numbers
  -- the source: the decoded select
  obtain ⟨kindIs, -, casesDecoded, fallbackIs⟩ := decode_select opcode args decoded
  obtain ⟨decodedSize, decodedRows⟩ := selectCases_spec casesDecoded
  -- every decoded key is the table's atom
  have atoms := fun (i : Nat) (g : U32) (mapped : site.lifted.input.mc.atom_map.val[i]? = some g) =>
    LiftAtomSite.constAtoms runtime core real program source s.frame t.frame setting site i g mapped
  have keyOf : ∀ (j : Nat) (p : FullBeam.Src × Nat), instruction.cases[j]? = some p →
      ∃ c : ssa.SwitchCase, table.val[j]? = some c ∧
        p.1.read s.frame.regs = some (CoreToFullSsa.switchKey c.key) := by
    intro j p pAt
    have inTable : j < table.val.length := by
      rw [tableSize, ← decodedSize]; exact (List.getElem?_eq_some_iff.mp pAt).1
    obtain ⟨c, cAt⟩ : ∃ c, table.val[j]? = some c := ⟨_, List.getElem?_eq_getElem inTable⟩
    obtain ⟨keyArg, _, _, keyAt, keyRow, _, _, _⟩ := rows j c cAt
    obtain ⟨key, _, keyAt', _, keySrc, _⟩ := decodedRows j p pAt
    rw [keyAt] at keyAt'
    obtain rfl := Option.some.inj keyAt'
    exact ⟨c, cAt, table_key_read atoms keyRow keySrc⟩
  -- the source reads the keys
  obtain ⟨cases, readKeys⟩ : ∃ cases, instruction.readCases s.frame.regs = some cases := by
    unfold LiftGuard.SourceSelect.readCases
    exact mapM_exists _ _ fun p mem => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨_, _, readKey⟩ := keyOf j _ (List.getElem?_eq_getElem hj)
      simp [readKey]
  have readRows := List.mapM_eq_some_iff_forall₂.mp readKeys
  -- a label of the select: resolved, listed, at its source pc, linked through the compaction
  let aligned : Nat → FullSsa.Edge → Prop := fun pc edge =>
    ∃ (label : U32) (target : ssa.BlockId) (eargs : alloc.vec.Vec ssa.ValId) (dense : U32),
      FnLift.target readState site.lifted.input label site.bytecode = ok (.Ok (target, eargs)) ∧
      (∀ st e0, FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) → label ∈ e0.edges.val) ∧
      site.context.pc label.val = some pc ∧ ids.val[target.val]? = some dense ∧
      CoreToFullSsa.edge site.fn site.base site.entry.params.val dense eargs.val = some edge ∧
      ∃ k : Nat, (LiftMixed.termEdges site.original.term)[k]? = some (target, eargs)
  have labelPc : ∀ (labelArg : beam.BeamArg) (label : U32) (pc : Nat),
      BeamcCore.Lift.ssa.lift.label_of labelArg = ok label → site.context.jumpTarget labelArg = some pc →
      site.context.pc label.val = some pc := by
    intro labelArg label pc named jumped
    cases labelArg with
    | Label v =>
      simp only [BeamcCore.Lift.ssa.lift.label_of] at named
      obtain rfl := (Result.ok_injective named).symm
      simp only [Frontend.Context.jumpTarget] at jumped
      split at jumped
      · cases jumped
      · exact jumped
    | _ => simp [Frontend.Context.jumpTarget] at jumped
  have edgesOf := fun st e0 (run : FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0)) =>
    LiftSelectEdges.select_edges found opcode run
  have paired : List.Forall₂ (fun a b => a.1 = b.1 ∧ aligned a.2 b.2) cases edges := by
    have casesLen : cases.length = instruction.cases.length := readRows.length_eq.symm
    have edgesLen : updated.val.length = edges.length := linkedCases.length_eq
    refine forall₂_of_getElem? (by omega) fun j a b aAt bAt => ?_
    obtain ⟨p, pAt, pRead⟩ : ∃ p, instruction.cases[j]? = some p ∧
        (p.1.read s.frame.regs).map (·, p.2) = some a := by
      have hj : j < instruction.cases.length := by
        rw [← casesLen]; exact (List.getElem?_eq_some_iff.mp aAt).1
      exact ⟨_, List.getElem?_eq_getElem hj,
        forall₂_getElem? readRows j _ a (List.getElem?_eq_getElem hj) aAt⟩
    obtain ⟨c, cAt, readKey⟩ := keyOf j p pAt
    rw [readKey] at pRead
    obtain rfl := (Option.some.inj pRead).symm
    obtain ⟨moved, movedAt, sameCase, movedTarget⟩ := remapped j c cAt
    obtain ⟨linkedKey, linkedEdge⟩ : LiftBranchSites.LinkedCase site.fn site.base site.entry.params.val moved b :=
      forall₂_getElem? linkedCases j moved b movedAt bAt
    obtain ⟨_, label, labelArg, _, _, labelAt, named, resolved⟩ := rows j c cAt
    obtain ⟨_, labelArg', _, labelAt', _, jumped⟩ := decodedRows j p pAt
    rw [labelAt] at labelAt'
    obtain rfl := Option.some.inj labelAt'
    refine ⟨?_, label, c.target, c.args, moved.target, resolved, fun st e0 run => ?_,
      labelPc labelArg label p.2 named jumped, by simpa only [BeamcProofs.Ssa.deref_val] using movedTarget, ?_⟩
    · rw [linkedKey, sameCase]
      try rfl
    · exact (edgesOf st e0 run).2 _ _ (2 * j + 1) labelArg label (by rw [args]; rfl) rfl (by omega)
        (by rw [entriesVal]; exact labelAt) named
    · rw [sameCase] at linkedEdge
      refine ⟨linkedEdge, j, ?_⟩
      rw [rawTerm]
      simp only [LiftMixed.termEdges]
      rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp cAt).1),
        List.getElem?_map, cAt]
      rfl
  have defaultAligned : aligned instruction.fallback fallback :=
    ⟨label, defaultTarget, defaultArgs, newDefault, resolvedDefault,
      fun st e0 run => (edgesOf st e0 run).1 failArg' label (by rw [args]; rfl) labelled,
      labelPc failArg' label _ labelled fallbackIs, defaultAt, linkedDefault, table.val.length,
      by rw [rawTerm]; simp [LiftMixed.termEdges]⟩
  obtain ⟨destLabel, target, eargs, dense, resolved, isListed, atPc, denseAt, edgeIs, k, edgeAt⟩ :=
    LiftBranchTrace.select_paired (kind := instruction.kind) (value := value) paired defaultAligned
  -- the chosen arm lands through `EDGE-LABEL-LANDING`
  obtain ⟨dest, ⟨number, numberAt, notNone, destEq⟩, numbered, present, edgeArgs⟩ := target_parts resolved
  have named : LiftHandlerAnalysis.LabelBlock site.state destLabel dest :=
    ⟨number, by rw [← labels]; exact numberAt, notNone, destEq⟩
  rw [numbers] at numbered
  have siteOther : LiftEffectFields.handlerOpcode ins.opcode = false := by
    rcases opcode with h | h <;> rw [h] <;> decide
  have siteBif : LiftBifFields.bifOpcode ins.opcode = false := by
    rcases opcode with h | h <;> rw [h] <;> decide
  obtain ⟨pc, destination, final, dense', writes, pcAt, destRow, reached, denseRank, finalAt, finalParams, _,
    writesRead, landingAll, pending⟩ :=
    LiftHopGeneric.edge_label_landing argsRead LiftHopGeneric.placementEntered setting codeFits site stopAt within found siteOther
      siteBif named numbered present (LiftB0Arms.edge_args_congr mono.fields.1 params edgeArgs) isListed edgeAt
      ready.frame.regs kept
  obtain ⟨id', idAt, idRank⟩ := ranks _ reached
  rw [denseAt] at idAt
  obtain rfl := Option.some.inj idAt
  obtain rfl : dense = dense' := UScalar.eq_of_val_eq (idRank.trans denseRank.symm)
  have pcEq := Option.some.inj (pcAt.symm.trans atPc)
  subst pcEq
  set e := LiftSsaExt.selectDestination instruction.kind value edges fallback with eDef
  have shape : e = ⟨CoreToFullSsa.blockPc site.fn site.base dense.val,
      (final.params.val.zip eargs.val).map (fun (d, a) =>
        (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a))⟩ := by
    unfold CoreToFullSsa.edge at edgeIs
    obtain ⟨b, bAt, h⟩ := Option.bind_eq_some_iff.mp edgeIs
    rw [finalAt] at bAt
    obtain rfl := Option.some.inj bAt
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  have readEdge : LiftBranchTrace.EdgeWrites ready e writes := by
    unfold LiftBranchTrace.EdgeWrites
    rw [shape]
    rw [finalParams]
    exact writesRead
  have start : ((LiftBranchTrace.writeEdge ready writes).atPc e.target).frame.point =
      ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val⟩ := by
    simp only [LiftBranchTrace.writeEdge, State.atPc, State.withRegs]
    rw [shape, done.point, site.targetPc]
  have path := landingAll _ start
  have targetReady : program.fetch ready.frame.point = some (.select (LiftLiteral.selectKind ins)
      (CoreToFullSsa.operand site.entry.params.val id) edges fallback) := by
    rw [done.point]; exact targetAt
  rw [← kindIs] at targetReady
  obtain ⟨readHandlers, readCaught⟩ := done.handlersTarget
  have destination' : PendingBlockLabel core
      (s.atPc (LiftSsaExt.selectDestination instruction.kind value cases instruction.fallback)).frame
      { ((LiftBranchTrace.writeEdge ready writes).atPc e.target).frame with
        point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
          (final.instrs.val.length - destination.instrs.val.length)⟩ } := by
    have sourceEq : ∀ pc : Nat, (s.atPc pc).frame = { s.frame with point := ⟨s.frame.point.modAtom, pc⟩ } :=
      fun _ => rfl
    rw [sourceEq]
    convert pending using 2
    all_goals first | exact readHandlers | exact readCaught | rfl
  exact ⟨none, .placed site (.selectAfterRead fetched subjectRead readKeys setup targetReady selectorRead
    (paired.imp fun _ _ pair => pair.1) readEdge path destination')⟩

/-- **L9: `select_val` (59) or `select_tuple_arity` (60) on an x register with table keys, at a frame placement**
(`select_read_site`): the read of the subject emits nothing. -/
theorem select_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {real : LiftHopGeneric.RealLift core}
    {s t : State World}
    (setting : LiftHopGeneric.Setting runtime core real program source)
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {a : beam.BeamArg} {r : U32} {failArg : beam.BeamArg} {list : alloc.vec.Vec beam.BeamArg}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 59#u16 ∨ ins.opcode = 60#u16)
    (args : ins.args.val = [a, failArg, .List list]) (subj : LiftAdmit.XSubject a r)
    (keys : SwitchKeys list.val)
    (srcRange : r.val < site.state.lay.nx.val)
    {instruction : LiftGuard.SourceSelect}
    (decoded : LiftGuard.decodeSelect site.context ins = some instruction)
    (fetched : source.fetch s.frame.point = some (.select instruction))
    {value : FullVal} (read : s.frame.regs r.val = some value)
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    (codeFits : LiftHopGeneric.F0CodeFits real) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨-, operandIs⟩ := decode_select_x opcode args subj decoded
  refine select_read_site setting site projected unique fits stopAt within found opcode args keys decoded
    fetched (by rw [operandIs]; exact read) (fun id readState readRun readRow readAt _ _ _ => ?_) argsRead codeFits
  rw [subj.read_eq] at readRun
  obtain ⟨rfl, binding⟩ := read_x readRun
  obtain rfl := Option.some.inj (site.prefixAt.symm.trans readAt)
  refine ⟨t, [], LiftBranchTrace.Prefix.refl runtime program t, LiftReadPrefix.ReadDone.start site, ?_,
    fun _ _ => rfl⟩
  show t.frame.regs (CoreToFullSsa.slot site.entry.params.val id) = some value
  rw [← site.registers.1 r.val srcRange id binding]
  exact read

end BeamcProofs.Top.LiftB0Select

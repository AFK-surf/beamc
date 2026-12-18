import BeamcProofs.Sim.BeamToSsa.LiftFrameAdvance
import BeamcProofs.Top.LiftRowSite
import BeamcProofs.Sim.BeamToSsa.LiftBranchTrace
import BeamcProofs.Opt.Extracted.CoreToFullSsaLiterals
import BeamcProofs.Sim.BeamToSsa.LiftLeafEncodings
import BeamcProofs.Sim.BeamToSsa.LiftEmissionKept

/-!
**Operand reads at a live placement (workstream D, G4, shared by the families).**

`FnLift.read` turns one BEAM operand into an SSA value. A register operand emits nothing; an
immediate emits one constant row (`emit_constant`), after pushing a literal leaf for big integers,
float bits and integers that do not fit a small. `read_prefix_row` runs those rows on the linked
target: at most one silent `move`, after which the returned SSA value holds the operand's source
value and the register relation still holds. `read_prefix_list_row` folds it along `FnLift.read_list`.

Signature reviewed by Front C (12-11 17:05 UTC; extra premises accepted 18:16 UTC).

Open premises (named gaps, owner and date):
* `inRange` (`READ-REG-RANGE`): from G3b (`FramePlacement.validated`, Front C).
* `ImmediatesLinked` (`READ-IMM-LINK`, owner C3, Ready 12-13 06:00 UTC): the lifter's `mc.atom_map` /
  `mc.lit_map` agree with `Frontend.atomId` / `programLink.literal`, and the function's pushed nodes
  sit at `lit_base + k` in the program arena. Once per program.

Discharged here: the pushed leaves' linked values (`PushedLeavesLinked`, formerly gap
`READ-LEAF-LINK`) follow from `ImmediatesLinked.pushed` and the leaf lemmas of
`Opt/Extracted/CoreToFullSsaLiterals.lean` (`ImmediatesLinked.pushedLeaves`), at the placement's
literal base, which the emission schedule never changes (`LinkedLift.emitsIn_lit_base`). The integer leaf
encoders denote the reference integers (`leafEncodings`, formerly gap `READ-LEAF-ENC`, from
`Sim/BeamToSsa/LiftLeafEncodings.lean`).
The placement's register bindings are allocated (`RegistersBelow`, formerly gap `READ-BIND-ALLOC`)
at its live cursor (`LinkedLift.emitsIn_bindings`). The read state's types and literals stay
prefixes of the final function's (formerly gap `READ-KEPT`): the emitter only appends them
(`LiftEmissionGrowth.Keeps.types` / `.lits`) and the installed function's types are the final
state's (`LinkedLift.types`), so a family gets `typesPrefix` / `litsKept` from
`LinkedLift.kept_of_grows`. The literal and value counts fit `u32` (formerly gap `READ-WIDTH`):
the lift checks the emitted counts fail-closed (`ids_fit_u32`), recorded as `LinkedLift.fits`, and
a read state's value types are a prefix of the function's (`LinkedLift.values_fit`).

Per-site premises, supplied by the calling family from the dispatch it simulates (not open):
`rowAt` / `later` (the read's row is a prefix of the placement's original row: the dispatch only
appends, `FramePlacement.row_grows` / `LinkedLift.emitsIn_retained`), `typesPrefix` / `litsKept` (the
read state's types and literals are prefixes of the final function's: `LinkedLift.kept_of_grows`
with the dispatch's `Grows` from the read state to its next live cursor).
-/

namespace BeamcProofs.Top.LiftReadPrefix

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftBranchTrace (Prefix)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok cast_usize push_ok)

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

variable {World : Type}

set_option maxHeartbeats 400000

/-- Every SSA id bound to a BEAM register is already allocated. A literal read
allocates `val_types.length`, so its slot never aliases a live register. -/
def RegistersBelow (state : FnLift) : Prop :=
  ∀ (i : Nat) (id : ssa.ValId), state.regs.val[i]? = some (some id) → id.val < state.val_types.val.length

/-- A register operand names a slot `RegistersAgree` covers (X below `nx`, Y below `ny`). -/
def ArgInRange (state : FnLift) : beam.BeamArg → Prop
  | .XReg r => r.val < state.lay.nx.val
  | .YReg r => r.val < state.lay.ny.val
  | .TypedReg r isY _ => if isY then r.val < state.lay.ny.val else r.val < state.lay.nx.val
  | _ => True

/-- How the program links the immediates this function's reads can emit:
atoms through `mc.atom_map`, literal references through `mc.lit_map`, and literals the
function pushed itself (big integers, float bits) at `lit_base + k`.
Discharged once per program from `Setting` (RealOutput); not per instruction. -/
structure ImmediatesLinked (core : ssa.SsaProgram) (ctx : Frontend.Context) (input : LiftInput)
    (final : FnLift) : Prop where
  atoms : ∀ (i : Nat) (g : U32), input.mc.atom_map.val[i]? = some g →
    Frontend.atomId ctx.link ctx.module i = some g.val
  literals : ∀ (i : Nat) (id : U32) (v : FullVal), input.mc.lit_map.val[i]? = some id →
    ctx.literals[i]? = some (some v) → (CoreToFullSsa.programLink (funIndex := none) core).literal id.val = some v
  /-- The program's literal arena holds the function's pushed nodes at `lit_base + k`.
  Only leaves are pushed by `read` (big integers, float bits); their linked value is
  `PushedLeavesLinked` below. -/
  pushed : ∀ (k : Nat) (node : ssa.LitNode), final.new_lits.val[k]? = some node →
    core.literals.val[final.lit_base.val + k]? = some node

/-- The value `CoreToFullSsa.literalTable` gives a leaf node (it reads no earlier slot).
Mirrors the leaf arms of the private `CoreToFullSsa.literalNode`. -/
inductive LeafValue : ssa.LitNode → FullVal → Prop
  | small (n : I64) : LeafValue (.Small n) (.int n.val)
  | big (negative : Bool) (bytes : alloc.vec.Vec U8) :
      LeafValue (.BigInt negative bytes)
        (.int (let magnitude : Int := (bytes.val.foldr (fun byte total => total * 256 + byte.val) 0 : Nat)
          if negative then -magnitude else magnitude))
  | float (bits : U64) : LeafValue (.FloatBits bits) (.floatBits (UInt64.ofNat bits.val))

/-- A pushed leaf is linked at its program slot with its leaf value
(`ImmediatesLinked.pushedLeaves`, `site_pushed_leaves`). -/
def PushedLeavesLinked (core : ssa.SsaProgram) (base : U32) (final : FnLift) : Prop :=
  ∀ (k : Nat) (node : ssa.LitNode) (x : FullVal), final.new_lits.val[k]? = some node →
    LeafValue node x → (CoreToFullSsa.programLink (funIndex := none) core).literal (base.val + k) = some x

/-- The pushed leaves are linked at `final.lit_base + k`: `ImmediatesLinked.pushed` places each
node in the program arena and `CoreToFullSsa.literalTable` gives a leaf its value wherever it sits. -/
theorem ImmediatesLinked.pushedLeaves {core : ssa.SsaProgram} {ctx : Frontend.Context}
    {input : LiftInput} {final : FnLift} (linked : ImmediatesLinked core ctx input final) :
    PushedLeavesLinked core final.lit_base final := by
  intro k node x pushed leaf
  have slot := linked.pushed k node pushed
  cases leaf with
  | small n => exact CoreToFullSsa.programLink_literal_small slot
  | big negative bytes => exact CoreToFullSsa.programLink_literal_bigInt slot
  | float bits => exact CoreToFullSsa.programLink_literal_floatBits slot

/-- `PushedLeavesLinked` at a row view, from the program's `ImmediatesLinked`. -/
theorem row_pushed_leaves {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : RowSite core s.frame t.frame)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted) :
    PushedLeavesLinked core site.state.lit_base site.lifted.emitted := by
  rw [site.litBase]
  exact linked.pushedLeaves

/-- `PushedLeavesLinked` at a placement, from the program's `ImmediatesLinked`. -/
theorem site_pushed_leaves {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted) :
    PushedLeavesLinked core site.state.lit_base site.lifted.emitted := by
  rw [site.lifted.emitsIn_lit_base site.emission]
  exact linked.pushedLeaves

/-- The production encoders of integer leaves denote the
reference immediates: `int_node v` the integer `v`, and `bigint_node` of the module's
big-endian two's-complement bytes the integer `Frontend.immediate` decodes. A closed statement
about two extracted functions, no program in it. -/
def LeafEncodings : Prop :=
  (∀ (v : I64) (node : ssa.LitNode), BeamcCore.Lift.ssa.program.int_node v = ok node →
    LeafValue node (.int v.val)) ∧
  (∀ (bytes : alloc.vec.Vec U8) (node : ssa.LitNode) (link : Frontend.Linkage) (m : beam.BeamModule)
      (literals : List (Option FullVal)) (x : FullVal),
    BeamcCore.Lift.ssa.program.bigint_node (alloc.vec.Vec.deref bytes) = ok node →
    Frontend.immediate link m literals (.BigInt bytes) = some x → LeafValue node x)

/-- `int_node` and `bigint_node` denote the reference integers (`LiftLeafEncodings`). -/
theorem leafEncodings : LeafEncodings := by
  have ofInt : ∀ {node : ssa.LitNode} {i : Int}, LiftLeafEncodings.LeafInt node i → LeafValue node (.int i) := by
    intro node i h
    cases h with
    | small n => exact .small n
    | big negative bytes => exact .big negative bytes
  refine ⟨fun v node run => ofInt (LiftLeafEncodings.int_node_value run), ?_⟩
  intro bytes node link m literals x run decoded
  obtain ⟨i, rfl, leaf⟩ := LiftLeafEncodings.bigint_node_value run decoded
  exact ofInt leaf

/-- What a successful operand read leaves behind on the target side, in terms of the row a read
starts from (the active block `current`, its emitted prefix `prefixRow`, the entry block `entry`
and the compiler state `state` at the read point). -/
structure ReadDoneAt {s t : State World} (current : U32) (prefixRow entry : ssa.SsaBlock)
    (state readState : FnLift) (readRow : ssa.SsaBlock) (ready : State World) : Prop where
  rowAt : readState.blocks.val[current.val]? = some readRow
  grows : prefixRow.instrs.val <+: readRow.instrs.val
  point : ready.frame.point =
    { t.frame.point with pc := t.frame.point.pc + (readRow.instrs.val.length - prefixRow.instrs.val.length) }
  registers : LiftFrame.RegistersAgree readState entry.params.val s.frame.regs ready.frame.regs
  below : RegistersBelow readState
  frame : readState.cur = state.cur ∧ readState.regs = state.regs ∧ readState.lay = state.lay ∧
    readState.bend = state.bend ∧ readState.hstack = state.hstack ∧
    readState.lit_base = state.lit_base
  handlersTarget : ready.frame.handlers = t.frame.handlers ∧ ready.frame.caught = t.frame.caught

/-- What a successful operand read leaves behind, at a bytecode start. -/
abbrev ReadDone {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) (readState : FnLift)
    (readRow : ssa.SsaBlock) (ready : State World) : Prop :=
  ReadDoneAt (s := s) (t := t) site.current site.prefixRow site.entry site.state readState readRow ready

/-- What a successful operand read leaves behind, at any row view (`RowSite`). -/
abbrev RowReadDone {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : RowSite core s.frame t.frame) (readState : FnLift)
    (readRow : ssa.SsaBlock) (ready : State World) : Prop :=
  ReadDoneAt (s := s) (t := t) site.current site.prefixRow site.entry site.state readState readRow ready

/-! ### Lifter side -/

/-- A register read that succeeds returns the register's binding. -/
theorem reg_val_binding {state : FnLift} {input : LiftInput} {index : Usize} {reg : U32}
    {value : ssa.ValId} (run : FnLift.reg_val state input reg index = ok (.Ok value)) :
    state.regs.val[reg.val]? = some (some value) := by
  cases bound : state.regs.val[reg.val]? with
  | some binding =>
    cases binding with
    | some id =>
      rw [LiftRegisters.read_register state input index bound] at run
      rw [Aeneas.Std.core.result.Result.Ok.inj (Result.ok_injective run)]
    | none =>
      exfalso
      have inside := (List.getElem?_eq_some_iff.mp bound).1
      have notOut : ¬ (UScalar.cast .Usize reg) ≥ Slice.len (alloc.vec.Vec.deref state.regs) := by
        simp only [ge_iff_le, not_le]
        change (UScalar.cast .Usize reg).val < (Slice.len (alloc.vec.Vec.deref state.regs)).val
        simpa [cast_usize] using inside
      have indexed : Slice.index_usize (alloc.vec.Vec.deref state.regs) (UScalar.cast .Usize reg) = ok none := by
        unfold Slice.index_usize
        simp [cast_usize, bound]
      have failed : ssa.lift.read_register (alloc.vec.Vec.deref state.regs) reg =
          ok (.Err .Undefined) := by
        unfold ssa.lift.read_register
        simp only [lift, bind_ok]
        rw [if_neg notOut]
        simp only [lift, bind_ok, indexed]
      simp only [FnLift.reg_val] at run
      rw [failed, bind_ok] at run
      simp only [Aeneas.Std.core.result.Result.map_err] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
  | none =>
    exfalso
    have outside := List.getElem?_eq_none_iff.mp bound
    have out : (UScalar.cast .Usize reg) ≥ Slice.len (alloc.vec.Vec.deref state.regs) := by
      change (Slice.len (alloc.vec.Vec.deref state.regs)).val ≤ (UScalar.cast .Usize reg).val
      simpa [cast_usize] using outside
    have failed : ssa.lift.read_register (alloc.vec.Vec.deref state.regs) reg =
        ok (.Err .OutOfRange) := by
      unfold ssa.lift.read_register
      simp only [lift, bind_ok]
      rw [if_pos out]
    simp only [FnLift.reg_val] at run
    rw [failed, bind_ok] at run
    simp only [Aeneas.Std.core.result.Result.map_err] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run

/-- `new_val` appends one type and returns its index (when the count fits a `u32`). -/
theorem new_val_shape {state after : FnLift} {ty : ssa.ValType} {id : ssa.ValId}
    (run : FnLift.new_val state ty = ok (id, after)) (fits : state.val_types.val.length < 2 ^ 32) :
    after = { state with val_types := after.val_types } ∧
    after.val_types.val = state.val_types.val ++ [ty] ∧ id.val = state.val_types.val.length := by
  have fields := LiftRegisters.value_allocation_shape run
  unfold FnLift.new_val at run
  obtain ⟨types, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨last, minusOne, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have shape := push_ok _ _ _ pushed
  have size := congrArg List.length shape
  rw [List.length_append, List.length_singleton] at size
  have offset := UScalar.sub_equiv (alloc.vec.Vec.len types) 1#usize
  rw [minusOne] at offset
  have total := offset.2.1
  change types.val.length = last.val + 1 at total
  refine ⟨fields, shape, ?_⟩
  have value : last.val = state.val_types.val.length := by omega
  rw [UScalar.cast_val_eq, value]
  exact Nat.mod_eq_of_lt fits

/-- `emit_constant` allocates one `Term` value and appends its constant row to the active row. -/
theorem emit_constant_shape {state after : FnLift} {constant : ssa.lift.TermConstant} {id : ssa.ValId}
    {current : U32} {row : ssa.SsaBlock}
    (run : FnLift.emit_constant state constant = ok (id, after))
    (fits : state.val_types.val.length < 2 ^ 32)
    (active : state.cur = some current) (rowAt : state.blocks.val[current.val]? = some row) :
    ∃ instruction readRow, ssa.lift.constant_instr id constant = ok instruction ∧
      after = { state with val_types := after.val_types, blocks := after.blocks } ∧
      after.val_types.val = state.val_types.val ++ [.Term] ∧ id.val = state.val_types.val.length ∧
      after.blocks.val[current.val]? = some readRow ∧
      readRow.instrs.val = row.instrs.val ++ [instruction] := by
  unfold FnLift.emit_constant at run
  obtain ⟨⟨dst, allocated⟩, fresh, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨instruction, made, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨emitted, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨allocatedEq, types, number⟩ := new_val_shape fresh fits
  obtain ⟨emittedEq, blocks⟩ := LiftLiteral.emit_fields emitRun
  have activeAllocated : allocated.cur = some current := by rw [allocatedEq]; exact active
  rw [activeAllocated] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  have sameBlocks : allocated.blocks = state.blocks := by rw [allocatedEq]
  rw [sameBlocks, rowAt] at found
  obtain rfl := Option.some.inj found
  have inside := (List.getElem?_eq_some_iff.mp rowAt).1
  refine ⟨instruction, { row with instrs }, made, ?_, ?_, number, ?_, appended⟩
  · rw [emittedEq, allocatedEq]
  · rw [emittedEq]; exact types
  · rw [updated, sameBlocks]
    simp [inside]

/-- The constant row of each `TermConstant` has no exception edge. -/
theorem constant_no_edge {id : ssa.ValId} {constant : ssa.lift.TermConstant} {instruction : ssa.SsaInstr}
    (made : ssa.lift.constant_instr id constant = ok instruction) :
    ssa.verify.instr_edge instruction = ok none := by
  cases constant <;> simp only [ssa.lift.constant_instr] at made <;>
    obtain rfl := (Result.ok_injective made).symm <;> rfl


/-! ### Lifter monotonicity along a row's reads -/

/-- Between two compiler states of one row's reads: types and literals only grow, the frame
fields stay, and the active row only gains instructions. -/
structure Mono (current : U32) (st st' : FnLift) : Prop where
  types : st.val_types.val <+: st'.val_types.val
  lits : st.new_lits.val <+: st'.new_lits.val
  fields : st'.regs = st.regs ∧ st'.lay = st.lay ∧ st'.cur = st.cur ∧ st'.bend = st.bend ∧
    st'.hstack = st.hstack ∧ st'.lit_base = st.lit_base
  row : ∀ r, st.blocks.val[current.val]? = some r →
    ∃ r', st'.blocks.val[current.val]? = some r' ∧ r.instrs.val <+: r'.instrs.val
  width : st'.blocks.val.length = st.blocks.val.length
  /-- The parameter registers, block numbers and label table are fixed. -/
  tables : st'.param_regs = st.param_regs ∧ st'.ssa_of = st.ssa_of ∧ st'.label_block = st.label_block

theorem Mono.refl (current : U32) (st : FnLift) : Mono current st st :=
  ⟨List.prefix_refl _, List.prefix_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun r found => ⟨r, found, List.prefix_refl _⟩, rfl, rfl, rfl, rfl⟩

theorem Mono.trans {current : U32} {a b c : FnLift} (first : Mono current a b) (second : Mono current b c) :
    Mono current a c := by
  refine ⟨first.types.trans second.types, first.lits.trans second.lits,
    ⟨second.fields.1.trans first.fields.1, second.fields.2.1.trans first.fields.2.1,
      second.fields.2.2.1.trans first.fields.2.2.1, second.fields.2.2.2.1.trans first.fields.2.2.2.1,
      second.fields.2.2.2.2.1.trans first.fields.2.2.2.2.1,
      second.fields.2.2.2.2.2.trans first.fields.2.2.2.2.2⟩, fun r found => ?_, second.width.trans first.width,
    second.tables.1.trans first.tables.1, second.tables.2.1.trans first.tables.2.1,
    second.tables.2.2.trans first.tables.2.2⟩
  obtain ⟨middle, atMiddle, grown⟩ := first.row r found
  obtain ⟨last, atLast, grownMore⟩ := second.row middle atMiddle
  exact ⟨last, atLast, grown.trans grownMore⟩

theorem emit_constant_mono {pre after : FnLift} {constant : ssa.lift.TermConstant} {id : ssa.ValId}
    {current : U32} (run : FnLift.emit_constant pre constant = ok (id, after)) (active : pre.cur = some current) :
    Mono current pre after := by
  unfold FnLift.emit_constant at run
  obtain ⟨⟨dst, allocated⟩, fresh, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨instruction, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨emitted, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have allocatedEq := LiftRegisters.value_allocation_shape fresh
  have types : allocated.val_types.val = pre.val_types.val ++ [.Term] := by
    unfold FnLift.new_val at fresh
    obtain ⟨types, pushed, fresh⟩ := (bind_eq_ok _ _ _).mp fresh
    obtain ⟨_, _, fresh⟩ := (bind_eq_ok _ _ _).mp fresh
    simp only [lift, bind_ok] at fresh
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fresh)
    exact push_ok _ _ _ pushed
  obtain ⟨emittedEq, blocks⟩ := LiftLiteral.emit_fields emitRun
  have activeAllocated : allocated.cur = some current := by rw [allocatedEq]; exact active
  rw [activeAllocated] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  have sameBlocks : allocated.blocks = pre.blocks := by rw [allocatedEq]
  rw [sameBlocks] at found updated
  have inside := (List.getElem?_eq_some_iff.mp found).1
  refine ⟨?_, ?_, ?_, fun r atRow => ?_, by rw [updated, List.length_set],
    by rw [emittedEq, allocatedEq]; exact ⟨rfl, rfl, rfl⟩⟩
  · rw [emittedEq]; exact ⟨[.Term], types.symm⟩
  · rw [emittedEq, allocatedEq]
  · rw [emittedEq, allocatedEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain rfl := Option.some.inj (found.symm.trans atRow)
    refine ⟨{ original with instrs }, ?_, ⟨[instruction], appended.symm⟩⟩
    rw [updated]
    simp [inside]

theorem push_lit_mono {state after : FnLift} {node : ssa.LitNode} {id : U32} {current : U32}
    (run : FnLift.push_lit state node = ok (id, after)) : Mono current state after := by
  obtain ⟨fields, lits, _⟩ := LiftLiteral.push_literal_shape run
  refine ⟨by rw [fields], ⟨[node], lits.symm⟩, by rw [fields]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun r found => ⟨r, by rw [fields]; exact found, List.prefix_refl _⟩, by rw [fields],
    by rw [fields]; exact ⟨rfl, rfl, rfl⟩⟩

theorem const_small_mono {state after : FnLift} {n : I64} {id : ssa.ValId} {current : U32}
    (run : FnLift.const_small state n = ok (id, after)) (active : state.cur = some current) :
    Mono current state after := by
  unfold FnLift.const_small at run
  obtain ⟨small, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · exact emit_constant_mono run active
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨lit, pre⟩, pushRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have pushed := push_lit_mono (current := current) pushRun
    exact pushed.trans (emit_constant_mono run (pushed.fields.2.2.1.trans active))

/-- Every outcome of one `read` (an error included) is monotone. -/
theorem read_mono {st st' : FnLift} {input : LiftInput} {arg : beam.BeamArg} {index : Usize}
    {result : Aeneas.Std.core.result.Result ssa.ValId CompileError} {current : U32}
    (run : FnLift.read st input arg index = ok (result, st')) (active : st.cur = some current) :
    Mono current st st' := by
  simp only [FnLift.read] at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | some r =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact .refl _ _
  | none =>
    have unchanged : ∀ {ce : Result CompileError} {k : CompileError → Result (Aeneas.Std.core.result.Result ssa.ValId CompileError × FnLift)},
        (∀ c, k c = ok (.Err c, st)) → Std.bind ce k = ok (result, st') → Mono current st st' := by
      intro ce k shape run
      obtain ⟨c, _, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [shape] at run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact .refl _ _
    cases arg with
    | LiteralInt n =>
      obtain ⟨⟨_, after⟩, small, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_small_mono small active
    | Char c =>
      simp only [lift, bind_ok] at run
      obtain ⟨⟨_, after⟩, small, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_small_mono small active
    | Unsigned u =>
      simp only [lift, bind_ok] at run
      split at run
      · exact unchanged (fun _ => rfl) run
      · try simp only [lift, bind_ok] at run
        obtain ⟨⟨_, after⟩, small, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact const_small_mono small active
    | BigInt bytes =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨lit, pre⟩, pushRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, after⟩, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have pushed := push_lit_mono (current := current) pushRun
      exact pushed.trans (emit_constant_mono emitted (pushed.fields.2.2.1.trans active))
    | FloatBits bits =>
      obtain ⟨⟨lit, pre⟩, pushRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, after⟩, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have pushed := push_lit_mono (current := current) pushRun
      exact pushed.trans (emit_constant_mono emitted (pushed.fields.2.2.1.trans active))
    | Atom i =>
      simp only [lift, bind_ok] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, after⟩, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant_mono emitted active
    | LiteralRef i =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, after⟩, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant_mono emitted active
    | Nil =>
      obtain ⟨⟨_, after⟩, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant_mono emitted active
    | _ => exact unchanged (fun _ => rfl) run

/-! ### Target side -/

/-- Where a read sits: the compiler state `st` with active row `row` (which extends the
placement's prefix) and the target state `u`, `row.length - prefix.length` instructions past `t`.
The placement's bindings are allocated at its live cursor (`LinkedLift.emitsIn_bindings`). -/
theorem RowReadDone.start {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : RowSite core s.frame t.frame) :
    RowReadDone site site.state site.prefixRow t :=
  ⟨site.prefixAt, List.prefix_refl _, by simp, site.registers, site.bindingsBelow,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- How one read moves the read point: types and literals only grow, the returned value is
named, and every earlier value keeps its slot. -/
structure ReadGrows (entry : List ssa.ValId) (st st' : FnLift) (v : ssa.ValId) (u u' : State World) : Prop where
  types : st.val_types.val <+: st'.val_types.val
  lits : st.new_lits.val <+: st'.new_lits.val
  named : v.val < st'.val_types.val.length
  kept : ∀ id : ssa.ValId, id.val < st.val_types.val.length →
    u'.frame.regs (CoreToFullSsa.slot entry id) = u.frame.regs (CoreToFullSsa.slot entry id)

/-- The row a read appended at the read point is a `move` of a constant on the target, which
runs silently into the fresh slot. -/
theorem constant_move_row {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : RowSite core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {st : FnLift} {row : ssa.SsaBlock} {u : State World} (done : RowReadDone site st row u)
    {instruction : ssa.SsaInstr} {dst : ssa.ValId} {x : FullVal}
    (inOriginal : site.original.instrs.val[row.instrs.val.length]? = some instruction)
    (noEdge : ssa.verify.instr_edge instruction = ok none)
    (lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val instruction
      (CoreToFullSsa.programLink core funIndex) =
        some (.prim ⟨.move, [.constant x], [CoreToFullSsa.slot site.entry.params.val dst], none⟩)) :
    Prefix runtime program u
      (u.advance.withRegs (u.frame.regs.write (CoreToFullSsa.slot site.entry.params.val dst) x)) [] := by
  have longer := done.grows.length_le
  have emitted : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (row.instrs.val.length - site.prefixRow.instrs.val.length)]? = some instruction := by
    rw [Nat.add_sub_cancel' longer]
    exact inOriginal
  obtain ⟨body, translated, fetched⟩ := site.fetchData projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits emitted noEdge
  rw [LiftSsaExt.Program.lower_reference lowered noEdge] at translated
  obtain rfl := Option.some.inj translated
  have atCode : program.fetch u.frame.point = some (.reference
      (.prim ⟨.move, [.constant x], [CoreToFullSsa.slot site.entry.params.val dst], none⟩)) := by
    rw [done.point]
    exact fetched
  exact Prefix.primitive (values := [x]) (results := [x]) atCode (.reference _ _ _ _)
    (by simp [FullSsa.Operand.read]) rfl (by simp [FullSsa.bindResults])

/-! ### The two shapes of a read -/

private theorem add_value {left right sum : U32} (run : left + right = ok sum) :
    sum.val = left.val + right.val := by
  have shape := UScalar.add_equiv left right
  rw [run] at shape
  exact shape.2.1

/-- A register operand: the read emits nothing and returns the register's binding, which the
register relation maps to the operand's source value. -/
theorem register_read_row {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : RowSite core s.frame t.frame)
    {st : FnLift} {row : ssa.SsaBlock} {u : State World} (done : RowReadDone site st row u)
    {arg : beam.BeamArg} {r : U32} {v : ssa.ValId} {st' : FnLift} {src : FullBeam.Src} {x : FullVal}
    (ridRun : FnLift.rid st arg = ok (some r))
    (read : FnLift.read st site.lifted.input arg site.bytecode = ok (.Ok v, st'))
    (decoded : site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (inRange : ArgInRange st arg) :
    st' = st ∧ v.val < st.val_types.val.length ∧
      (CoreToFullSsa.operand site.entry.params.val v).read u.frame.regs = some x := by
  simp only [FnLift.read, ridRun, bind_ok] at read
  obtain ⟨result, regRun, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
  have binding := reg_val_binding regRun
  refine ⟨rfl, done.below _ _ binding, ?_⟩
  have target : ∀ (slot : Nat), s.frame.regs slot = u.frame.regs (CoreToFullSsa.slot site.entry.params.val v) →
      s.frame.regs slot = some x →
      (CoreToFullSsa.operand site.entry.params.val v).read u.frame.regs = some x := by
    intro slot agree read
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read]
    rw [← agree, read]
  have readSrc : ∀ slot, src = .reg slot → s.frame.regs slot = some x := by
    intro slot equal
    subst equal
    exact value
  cases arg with
  | XReg reg =>
    simp only [FnLift.rid] at ridRun
    obtain rfl := Option.some.inj (Result.ok_injective ridRun)
    simp only [Frontend.Context.src, Frontend.source, Frontend.register] at decoded
    split at decoded
    · simp at decoded
      subst decoded
      exact target _ (done.registers.1 _ inRange _ binding) (readSrc _ rfl)
    · simp [Frontend.immediate] at decoded
  | YReg reg =>
    simp only [FnLift.rid] at ridRun
    obtain ⟨slot, added, ridRun⟩ := (bind_eq_ok _ _ _).mp ridRun
    obtain rfl := Option.some.inj (Result.ok_injective ridRun)
    rw [show slot.val = st.lay.nx.val + reg.val from add_value added] at binding
    simp only [Frontend.Context.src, Frontend.source, Frontend.register] at decoded
    split at decoded
    · simp at decoded
      subst decoded
      exact target _ (done.registers.2 _ inRange _ binding) (readSrc _ rfl)
    · simp [Frontend.immediate] at decoded
  | TypedReg reg isY kind =>
    cases isY with
    | true =>
      simp only [FnLift.rid, ite_true] at ridRun
      obtain ⟨slot, added, ridRun⟩ := (bind_eq_ok _ _ _).mp ridRun
      obtain rfl := Option.some.inj (Result.ok_injective ridRun)
      rw [show slot.val = st.lay.nx.val + reg.val from add_value added] at binding
      simp only [ArgInRange, ite_true] at inRange
      simp only [Frontend.Context.src, Frontend.source, Frontend.register] at decoded
      split at decoded
      · simp at decoded
        subst decoded
        exact target _ (done.registers.2 _ inRange _ binding) (readSrc _ rfl)
      · simp [Frontend.immediate] at decoded
    | false =>
      simp only [FnLift.rid] at ridRun
      obtain rfl := Option.some.inj (Result.ok_injective ridRun)
      simp only [ArgInRange] at inRange
      simp only [Frontend.Context.src, Frontend.source, Frontend.register] at decoded
      split at decoded
      · simp at decoded
        subst decoded
        exact target _ (done.registers.1 _ inRange _ binding) (readSrc _ rfl)
      · simp [Frontend.immediate] at decoded
  | FReg reg =>
    simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate] at decoded
  | _ => simp [FnLift.rid] at ridRun

/-- An immediate: `pre` is the compiler state before `emit_constant` (the read point's state, or
it after one `push_lit`). One constant row runs as a silent `move` into the fresh slot. -/
theorem constant_read_row {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : RowSite core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {st : FnLift} {row : ssa.SsaBlock} {u : State World} (done : RowReadDone site st row u)
    {pre st' : FnLift} {constant : ssa.lift.TermConstant} {v : ssa.ValId} {x : FullVal}
    (preFields : pre = { st with new_lits := pre.new_lits })
    (preLits : st.new_lits.val <+: pre.new_lits.val)
    (emitted : FnLift.emit_constant pre constant = ok (v, st'))
    (valuesFit : st.val_types.val.length < 2 ^ 32)
    (lowered : ∀ instruction, ssa.lift.constant_instr v constant = ok instruction →
      site.fn.val_types.val[v.val]? = some .Term →
      CoreToFullSsa.instr site.fn site.base site.entry.params.val instruction (CoreToFullSsa.programLink core funIndex) =
        some (.prim ⟨.move, [.constant x], [CoreToFullSsa.slot site.entry.params.val v], none⟩))
    {row' : ssa.SsaBlock} (rowAt : st'.blocks.val[site.current.val]? = some row')
    (later : row'.instrs.val <+: site.original.instrs.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), st'.val_types.val[id.val]? = some ty → site.fn.val_types.val[id.val]? = some ty) :
    ∃ u', Prefix runtime program u u' [] ∧ RowReadDone site st' row' u' ∧
      (CoreToFullSsa.operand site.entry.params.val v).read u'.frame.regs = some x ∧
      ReadGrows site.entry.params.val st st' v u u' := by
  have preActive : pre.cur = some site.current := by rw [preFields, done.frame.1]; exact site.active
  have preRow : pre.blocks.val[site.current.val]? = some row := by
    rw [preFields]; exact done.rowAt
  have preTypes : pre.val_types = st.val_types := by rw [preFields]
  obtain ⟨instruction, appendedRow, made, after, types, number, atRow, appended⟩ :=
    emit_constant_shape emitted (by rw [preTypes]; exact valuesFit) preActive preRow
  obtain rfl := Option.some.inj (atRow.symm.trans rowAt)
  have typed : site.fn.val_types.val[v.val]? = some .Term := by
    apply typesKept
    rw [types, number]
    simp
  have inOriginal : site.original.instrs.val[row.instrs.val.length]? = some instruction := by
    obtain ⟨rest, whole⟩ := later
    rw [← whole, appended]
    simp
  have run := constant_move_row (runtime := runtime) site projected unique fits done inOriginal
    (constant_no_edge made) (lowered instruction made typed)
  have kept : st'.regs = st.regs ∧ st'.lay = st.lay ∧ st'.cur = st.cur ∧ st'.bend = st.bend ∧
      st'.hstack = st.hstack ∧ st'.lit_base = st.lit_base ∧ st'.new_lits = pre.new_lits := by
    rw [after, preFields]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have fresh : ∀ id : ssa.ValId, id.val < st.val_types.val.length →
      ¬ CoreToFullSsa.slot site.entry.params.val v = CoreToFullSsa.slot site.entry.params.val id := by
    intro id small same
    have equal := CoreToFullSsa.slot_injective _ same
    subst equal
    rw [number, preTypes] at small
    exact Nat.lt_irrefl _ small
  have bound : ∀ (i : Nat) (id : ssa.ValId), st'.regs.val[i]? = some (some id) → id.val < st.val_types.val.length :=
    fun i id found => done.below i id (kept.1 ▸ found)
  have growsLen := done.grows.length_le
  refine ⟨_, run, ⟨atRow, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, run.handlers.trans done.handlersTarget.1,
    run.caught.trans done.handlersTarget.2⟩, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨rest, whole⟩ := done.grows
    exact ⟨rest ++ [instruction], by rw [appended, ← whole, List.append_assoc]⟩
  · simp only [State.advance, State.atPc, State.withRegs]
    rw [done.point, appended, List.length_append, List.length_singleton]
    simp only
    congr 1
    omega
  · intro i inside id found
    have agree := done.registers.1 i (kept.2.1 ▸ inside) id (kept.1 ▸ found)
    simp only [State.advance, State.atPc, State.withRegs, RegFile.write]
    rw [if_neg (fresh _ (bound _ _ found))]
    exact agree
  · intro i inside id found
    have agree := done.registers.2 i (kept.2.1 ▸ inside) id (by rw [← kept.2.1, ← kept.1]; exact found)
    simp only [State.advance, State.atPc, State.withRegs, RegFile.write]
    rw [if_neg (fresh _ (bound _ _ found))]
    exact agree
  · intro i inside id found
    have defined := done.registers.3 i (kept.2.1 ▸ inside) id (kept.1 ▸ found)
    simpa only [State.advance, State.atPc, State.withRegs] using defined
  · intro i inside id found
    have defined := done.registers.4 i (kept.2.1 ▸ inside) id (by rw [← kept.2.1, ← kept.1]; exact found)
    simpa only [State.advance, State.atPc, State.withRegs] using defined
  · intro i inside id found
    have agree := done.registers.5 i (kept.2.1 ▸ inside) id (by rw [← kept.2.1, ← kept.1]; exact found)
    simp only [State.advance, State.atPc, State.withRegs, RegFile.write]
    rw [if_neg (fresh _ (bound _ _ found))]
    exact agree
  · intro i inside id found
    have defined := done.registers.6 i (kept.2.1 ▸ inside) id (by rw [← kept.2.1, ← kept.1]; exact found)
    simpa only [State.advance, State.atPc, State.withRegs] using defined
  · intro i id found
    have small := bound i id found
    rw [types, preTypes, List.length_append]
    omega
  · exact ⟨kept.2.2.1.trans done.frame.1, kept.1.trans done.frame.2.1, kept.2.1.trans done.frame.2.2.1,
      kept.2.2.2.1.trans done.frame.2.2.2.1, kept.2.2.2.2.1.trans done.frame.2.2.2.2.1,
      kept.2.2.2.2.2.1.trans done.frame.2.2.2.2.2⟩
  · simp [CoreToFullSsa.operand, FullSsa.Operand.read, State.advance, State.atPc, State.withRegs, RegFile.write]
  · rw [types, preTypes]; exact ⟨[.Term], rfl⟩
  · rw [kept.2.2.2.2.2.2]; exact preLits
  · rw [types, number, preTypes]; simp
  · intro id small
    simp only [State.advance, State.atPc, State.withRegs, RegFile.write]
    rw [if_neg (fresh _ small)]

/-- `ConstLiteral` into a `Term` value lowers to a `move` of the linked literal. -/
theorem literal_lowered {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {dst : ssa.ValId}
    {id : U32} {link : CoreToFullSsa.Link} {x : FullVal}
    (typed : f.val_types.val[dst.val]? = some .Term) (found : link.literal id.val = some x) :
    CoreToFullSsa.instr f base entry (.ConstLiteral dst id) link =
      some (.prim ⟨.move, [.constant x], [CoreToFullSsa.slot entry dst], none⟩) := by
  show (f.val_types.val[dst.val]? >>= _) = _
  rw [typed]
  simp [found]
  rfl

/-- A pushed leaf followed by its `ConstLiteral` row. -/
theorem pushed_read_row {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : RowSite core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {st : FnLift} {row : ssa.SsaBlock} {u : State World} (done : RowReadDone site st row u)
    {node : ssa.LitNode} {lit : U32} {pre st' : FnLift} {v : ssa.ValId} {x : FullVal}
    (pushRun : FnLift.push_lit st node = ok (lit, pre))
    (emitted : FnLift.emit_constant pre (.Literal lit) = ok (v, st'))
    (leaf : LeafValue node x)
    (leaves : PushedLeavesLinked core site.state.lit_base site.lifted.emitted)
    (litsKept : st'.new_lits.val <+: site.lifted.emitted.new_lits.val)
    (litsFit : site.lifted.emitted.new_lits.val.length < 2 ^ 32)
    (valuesFit : st.val_types.val.length < 2 ^ 32)
    {row' : ssa.SsaBlock} (rowAt : st'.blocks.val[site.current.val]? = some row')
    (later : row'.instrs.val <+: site.original.instrs.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), st'.val_types.val[id.val]? = some ty → site.fn.val_types.val[id.val]? = some ty) :
    ∃ u', Prefix runtime program u u' [] ∧ RowReadDone site st' row' u' ∧
      (CoreToFullSsa.operand site.entry.params.val v).read u'.frame.regs = some x ∧
      ReadGrows site.entry.params.val st st' v u u' := by
  obtain ⟨preFields, lits, litId⟩ := LiftLiteral.push_literal_shape pushRun
  have preActive : pre.cur = some site.current := by rw [preFields, done.frame.1]; exact site.active
  have preRow : pre.blocks.val[site.current.val]? = some row := by
    rw [preFields]; exact done.rowAt
  have preTypes : pre.val_types = st.val_types := by rw [preFields]
  obtain ⟨_, _, _, after, _, _, _, _⟩ :=
    emit_constant_shape emitted (by rw [preTypes]; exact valuesFit) preActive preRow
  have sameLits : st'.new_lits = pre.new_lits := by rw [after]
  have atK : site.lifted.emitted.new_lits.val[st.new_lits.val.length]? = some node := by
    obtain ⟨rest, whole⟩ := litsKept
    rw [← whole, sameLits, lits]
    simp
  have kFits : st.new_lits.val.length < 2 ^ 32 := by
    have := (List.getElem?_eq_some_iff.mp atK).1
    omega
  have litVal : lit.val = site.state.lit_base.val + st.new_lits.val.length := by
    rw [litId, UScalar.cast_val_eq, ← done.frame.2.2.2.2.2]
    congr 1
    simpa using Nat.mod_eq_of_lt kFits
  have found : (CoreToFullSsa.programLink (funIndex := none) core).literal lit.val = some x := by
    rw [litVal]
    exact leaves _ _ _ atK leaf
  exact constant_read_row site projected unique fits done preFields ⟨[node], lits.symm⟩ emitted valuesFit
    (fun instruction made typed => by
      simp only [ssa.lift.constant_instr] at made
      obtain rfl := (Result.ok_injective made).symm
      exact literal_lowered typed found)
    rowAt later typesKept

/-- A small integer: `const_small` emits `ConstSmall` when it fits, else pushes `int_node`. -/
theorem small_read_row {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : RowSite core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {st : FnLift} {row : ssa.SsaBlock} {u : State World} (done : RowReadDone site st row u)
    {n : I64} {st' : FnLift} {v : ssa.ValId}
    (run : FnLift.const_small st n = ok (v, st'))
    (leaves : PushedLeavesLinked core site.state.lit_base site.lifted.emitted) (encodings : LeafEncodings)
    (litsKept : st'.new_lits.val <+: site.lifted.emitted.new_lits.val)
    (litsFit : site.lifted.emitted.new_lits.val.length < 2 ^ 32)
    (valuesFit : st.val_types.val.length < 2 ^ 32)
    {row' : ssa.SsaBlock} (rowAt : st'.blocks.val[site.current.val]? = some row')
    (later : row'.instrs.val <+: site.original.instrs.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), st'.val_types.val[id.val]? = some ty → site.fn.val_types.val[id.val]? = some ty) :
    ∃ u', Prefix runtime program u u' [] ∧ RowReadDone site st' row' u' ∧
      (CoreToFullSsa.operand site.entry.params.val v).read u'.frame.regs = some (.int n.val) ∧
      ReadGrows site.entry.params.val st st' v u u' := by
  unfold FnLift.const_small at run
  obtain ⟨small, smallRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases small with
  | true =>
    simp only [ite_true] at run
    exact constant_read_row site projected unique fits done rfl (List.prefix_refl _) run valuesFit
      (fun instruction made typed => by
        simp only [ssa.lift.constant_instr] at made
        obtain rfl := (Result.ok_injective made).symm
        exact CoreToFullSsa.instr_term_small typed)
      rowAt later typesKept
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨node, nodeRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨lit, pre⟩, pushRun, run⟩ := (bind_eq_ok _ _ _).mp run
    exact pushed_read_row site projected unique fits done pushRun run (encodings.1 n node nodeRun) leaves litsKept
      litsFit valuesFit rowAt later typesKept

private theorem char_value (c : U32) : (UScalar.hcast .I64 c).val = (c.val : Int) := by
  rw [UScalar.hcast_val_eq]
  have bound := c.hBounds
  apply Int.bmod_eq_of_le <;> simp at * <;> omega

private theorem unsigned_value {u : U64} (small : u.val ≤ 2 ^ 63 - 1) :
    (UScalar.hcast .I64 u).val = (u.val : Int) := by
  rw [UScalar.hcast_val_eq]
  apply Int.bmod_eq_of_le <;> simp at * <;> omega

private theorem i64_max_u64 : (IScalar.hcast .U64 Aeneas.Std.core.num.I64.MAX).val = 2 ^ 63 - 1 := by
  rw [IScalar.hcast_val_eq]
  rfl

/-- A `LiteralRef` read emits the constant row of the module literal `lit_map[i]`. -/
theorem literal_ref_parts {st readState : FnLift} {input : LiftInput} {i : U32} {index : Usize}
    {v : ssa.ValId} (read : FnLift.read st input (.LiteralRef i) index = ok (.Ok v, readState)) :
    ∃ root : U32, input.mc.lit_map.val[i.val]? = some root ∧
      FnLift.emit_constant st (.Literal root) = ok (v, readState) := by
  have whole := read
  simp only [FnLift.read] at whole
  obtain ⟨o, ridRun, whole⟩ := (bind_eq_ok _ _ _).mp whole
  cases o with
  | some r => simp [FnLift.rid] at ridRun
  | none =>
    simp only at whole
    obtain ⟨lit, root, whole⟩ := (bind_eq_ok _ _ _).mp whole
    obtain ⟨⟨vi, after⟩, run, finish⟩ := (bind_eq_ok _ _ _).mp whole
    obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    obtain rfl := Aeneas.Std.core.result.Result.Ok.inj same
    simp only [FnLift.lit_root, lift, bind_ok] at root
    obtain ⟨inside, litAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ root
    refine ⟨lit, ?_, run⟩
    rw [List.getElem?_eq_getElem (by simpa [cast_usize] using inside)]
    simp [litAt, cast_usize]

/-- **A `LiteralRef` operand**, from the program's literal link alone (no pushed leaves): one
silent `move` of `programLink.literal (lit_map[i])`. `read_step_row` and the literal-move sites
(`Top/LiftLiteralSite.lean`) both use it. -/
theorem literal_ref_read_row {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : RowSite core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {st : FnLift} {row : ssa.SsaBlock} {u : State World} (done : RowReadDone site st row u)
    {i : U32} {v : ssa.ValId} {readState : FnLift} {src : FullBeam.Src} {x : FullVal}
    (read : FnLift.read st site.lifted.input (.LiteralRef i) site.bytecode = ok (.Ok v, readState))
    (decoded : site.context.src (.LiteralRef i) = some src) (value : src.read s.frame.regs = some x)
    (literals : ∀ (i : Nat) (id : U32) (v : FullVal), site.lifted.input.mc.lit_map.val[i]? = some id →
      site.context.literals[i]? = some (some v) → (CoreToFullSsa.programLink (funIndex := none) core).literal id.val = some v)
    {readRow : ssa.SsaBlock} (rowAt : readState.blocks.val[site.current.val]? = some readRow)
    (later : readRow.instrs.val <+: site.original.instrs.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty → site.fn.val_types.val[id.val]? = some ty)
    (valuesFit : st.val_types.val.length < 2 ^ 32) :
    ∃ ready, Prefix runtime program u ready [] ∧ RowReadDone site readState readRow ready ∧
      (CoreToFullSsa.operand site.entry.params.val v).read ready.frame.regs = some x ∧
      ReadGrows site.entry.params.val st readState v u ready := by
  obtain ⟨lit, mapped, run⟩ := literal_ref_parts read
  cases resolved : site.context.literals[i.val]? with
  | none =>
    simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate, resolved] at decoded
  | some entry =>
    cases entry with
    | none =>
      simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate, resolved] at decoded
    | some y =>
      have yx : y = x := by
        simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate, resolved] at decoded
        subst decoded
        simpa [FullBeam.Src.read] using value
      subst yx
      have found := literals _ _ _ mapped resolved
      exact constant_read_row site projected unique fits done rfl (List.prefix_refl _) run valuesFit
        (fun instruction made typed => by
          simp only [ssa.lift.constant_instr] at made
          obtain rfl := (Result.ok_injective made).symm
          exact literal_lowered typed found)
        rowAt later typesKept

/-- One operand from any read point. -/
theorem read_step_row {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : RowSite core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {st : FnLift} {row : ssa.SsaBlock} {u : State World} (done : RowReadDone site st row u)
    {arg : beam.BeamArg} {v : ssa.ValId} {readState : FnLift} {src : FullBeam.Src} {x : FullVal}
    (read : FnLift.read st site.lifted.input arg site.bytecode = ok (.Ok v, readState))
    (decoded : site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (inRange : ArgInRange st arg)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: site.lifted.emitted.new_lits.val)
    {readRow : ssa.SsaBlock} (rowAt : readState.blocks.val[site.current.val]? = some readRow)
    (later : readRow.instrs.val <+: site.original.instrs.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty → site.fn.val_types.val[id.val]? = some ty)
    (litsFit : site.lifted.emitted.new_lits.val.length < 2 ^ 32)
    (valuesFit : st.val_types.val.length < 2 ^ 32) :
    ∃ ready, Prefix runtime program u ready [] ∧ RowReadDone site readState readRow ready ∧
      (CoreToFullSsa.operand site.entry.params.val v).read ready.frame.regs = some x ∧
      ReadGrows site.entry.params.val st readState v u ready := by
  have leaves := row_pushed_leaves site linked
  have encodings := leafEncodings
  have whole := read
  simp only [FnLift.read] at whole
  obtain ⟨o, ridRun, whole⟩ := (bind_eq_ok _ _ _).mp whole
  cases o with
  | some r =>
    obtain ⟨rfl, named, operandRead⟩ := register_read_row site done ridRun read decoded value inRange
    obtain rfl := Option.some.inj (done.rowAt.symm.trans rowAt)
    exact ⟨u, Prefix.refl runtime program u, done, operandRead,
      ⟨List.prefix_refl _, List.prefix_refl _, named, fun _ _ => rfl⟩⟩
  | none =>
    -- the source value of an immediate operand
    have literal : ∀ y, Frontend.immediate site.context.link site.context.module site.context.literals arg = some y →
        Frontend.register arg = none → y = x := by
      intro y imm reg
      simp [Frontend.Context.src, Frontend.source, reg, imm] at decoded
      subst decoded
      simpa [FullBeam.Src.read] using value
    cases arg with
    | XReg r => simp [FnLift.rid] at ridRun
    | YReg r =>
      simp only [FnLift.rid] at ridRun
      obtain ⟨_, _, ridRun⟩ := (bind_eq_ok _ _ _).mp ridRun
      cases Result.ok_injective ridRun
    | FReg r =>
      simp only [FnLift.rid] at ridRun
      obtain ⟨_, _, ridRun⟩ := (bind_eq_ok _ _ _).mp ridRun
      obtain ⟨_, _, ridRun⟩ := (bind_eq_ok _ _ _).mp ridRun
      cases Result.ok_injective ridRun
    | TypedReg r isY kind =>
      cases isY with
      | true =>
        simp only [FnLift.rid, ite_true] at ridRun
        obtain ⟨_, _, ridRun⟩ := (bind_eq_ok _ _ _).mp ridRun
        cases Result.ok_injective ridRun
      | false => simp [FnLift.rid] at ridRun
    | LiteralInt n =>
      simp only at whole
      obtain ⟨⟨vi, after⟩, run, finish⟩ := (bind_eq_ok _ _ _).mp whole
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      obtain rfl := Aeneas.Std.core.result.Result.Ok.inj same
      obtain rfl := literal _ rfl rfl
      exact small_read_row site projected unique fits done run leaves encodings litsKept litsFit valuesFit
        rowAt later typesKept
    | Char c =>
      simp only [lift, bind_ok] at whole
      obtain ⟨⟨vi, after⟩, run, finish⟩ := (bind_eq_ok _ _ _).mp whole
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      obtain rfl := Aeneas.Std.core.result.Result.Ok.inj same
      obtain rfl := literal _ rfl rfl
      have result := small_read_row (runtime := runtime) site projected unique fits done run leaves encodings litsKept litsFit valuesFit
        rowAt later typesKept
      rwa [char_value] at result
    | Unsigned u =>
      simp only [lift, bind_ok] at whole
      split at whole
      · obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp whole
        cases (Prod.mk.inj (Result.ok_injective finish)).1
      · rename_i small
        have bound : u.val ≤ 2 ^ 63 - 1 := by
          have := i64_max_u64
          simp only [gt_iff_lt, not_lt] at small
          change u.val ≤ (IScalar.hcast .U64 Aeneas.Std.core.num.I64.MAX).val at small
          omega
        try simp only [lift, bind_ok] at whole
        obtain ⟨⟨vi, after⟩, run, finish⟩ := (bind_eq_ok _ _ _).mp whole
        obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
        obtain rfl := Aeneas.Std.core.result.Result.Ok.inj same
        have imm : Frontend.immediate site.context.link site.context.module site.context.literals (.Unsigned u) =
            some (.int u.val) := by
          simp only [Frontend.immediate]
          rw [if_pos (by omega)]
        obtain rfl := literal _ imm rfl
        have result := small_read_row (runtime := runtime) site projected unique fits done run leaves encodings litsKept litsFit valuesFit
          rowAt later typesKept
        rwa [unsigned_value bound] at result
    | Nil =>
      simp only at whole
      obtain ⟨⟨vi, after⟩, run, finish⟩ := (bind_eq_ok _ _ _).mp whole
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      obtain rfl := Aeneas.Std.core.result.Result.Ok.inj same
      obtain rfl := literal _ rfl rfl
      exact constant_read_row site projected unique fits done rfl (List.prefix_refl _) run valuesFit
        (fun instruction made typed => by
          simp only [ssa.lift.constant_instr] at made
          obtain rfl := (Result.ok_injective made).symm
          rfl)
        rowAt later typesKept
    | Atom i =>
      simp only [lift, bind_ok] at whole
      obtain ⟨g, indexed, whole⟩ := (bind_eq_ok _ _ _).mp whole
      obtain ⟨⟨vi, after⟩, run, finish⟩ := (bind_eq_ok _ _ _).mp whole
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      obtain ⟨inside, gAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
      have mapped : site.lifted.input.mc.atom_map.val[i.val]? = some g := by
        rw [List.getElem?_eq_getElem (by simpa [cast_usize] using inside)]
        simp [gAt, cast_usize]
      have imm : Frontend.immediate site.context.link site.context.module site.context.literals (.Atom i) =
          some (.atom g.val) := by
        simp [Frontend.immediate, linked.atoms _ _ mapped]
      obtain rfl := Aeneas.Std.core.result.Result.Ok.inj same
      obtain rfl := literal _ imm rfl
      exact constant_read_row site projected unique fits done rfl (List.prefix_refl _) run valuesFit
        (fun instruction made typed => by
          simp only [ssa.lift.constant_instr] at made
          obtain rfl := (Result.ok_injective made).symm
          rfl)
        rowAt later typesKept
    | LiteralRef i =>
      exact literal_ref_read_row site projected unique fits done read decoded value linked.literals
        rowAt later typesKept valuesFit
    | BigInt bytes =>
      simp only at whole
      obtain ⟨node, nodeRun, whole⟩ := (bind_eq_ok _ _ _).mp whole
      obtain ⟨⟨lit, pre⟩, pushRun, whole⟩ := (bind_eq_ok _ _ _).mp whole
      obtain ⟨⟨vi, after⟩, run, finish⟩ := (bind_eq_ok _ _ _).mp whole
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      obtain rfl := Aeneas.Std.core.result.Result.Ok.inj same
      cases imm : Frontend.immediate site.context.link site.context.module site.context.literals (.BigInt bytes) with
      | none =>
        simp [Frontend.Context.src, Frontend.source, Frontend.register, imm] at decoded
      | some y =>
        obtain rfl := literal y imm rfl
        exact pushed_read_row site projected unique fits done pushRun run
          (encodings.2 bytes node _ _ _ y nodeRun imm) leaves litsKept litsFit valuesFit rowAt later typesKept
    | FloatBits bits =>
      simp only at whole
      obtain ⟨⟨lit, pre⟩, pushRun, whole⟩ := (bind_eq_ok _ _ _).mp whole
      obtain ⟨⟨vi, after⟩, run, finish⟩ := (bind_eq_ok _ _ _).mp whole
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      obtain rfl := Aeneas.Std.core.result.Result.Ok.inj same
      obtain rfl := literal _ rfl rfl
      exact pushed_read_row site projected unique fits done pushRun run (.float bits) leaves litsKept litsFit valuesFit
        rowAt later typesKept
    | _ =>
      simp only at whole
      obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp whole
      cases (Prod.mk.inj (Result.ok_injective finish)).1


/-- **One operand.** X/Y: `ready = t`, `readState = site.state`.
Literal: one silent `move` of the linked constant into `slot entry v`. -/
theorem read_prefix_row {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : RowSite core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {arg : beam.BeamArg} {v : ssa.ValId} {readState : FnLift} {src : FullBeam.Src} {x : FullVal}
    (read : FnLift.read site.state site.lifted.input arg site.bytecode = ok (.Ok v, readState))
    (decoded : site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (inRange : ArgInRange site.state arg)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: site.lifted.emitted.new_lits.val)
    {readRow : ssa.SsaBlock} (rowAt : readState.blocks.val[site.current.val]? = some readRow)
    (later : readRow.instrs.val <+: site.original.instrs.val)
    (typesPrefix : readState.val_types.val <+: site.fn.val_types.val) :
    ∃ ready, Prefix runtime program t ready [] ∧ RowReadDone site readState readRow ready ∧
      (CoreToFullSsa.operand site.entry.params.val v).read ready.frame.regs = some x := by
  have grown := (read_mono read site.active).types.length_le
  have valuesFit := site.lifted.values_fit typesPrefix
  obtain ⟨ready, run, done, operandRead, _⟩ := read_step_row site projected unique fits
    (RowReadDone.start site) read decoded value inRange linked litsKept rowAt later
    (types_kept_of_prefix typesPrefix) site.lifted.fits.2 (by omega)
  exact ⟨ready, run, done, operandRead⟩


private theorem operands_kept {entry : List ssa.ValId} {ids : List ssa.ValId} {bound : Nat}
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

/-- The read loop of a row's operands is monotone in every outcome. -/
theorem read_list_loop_mono {current : U32} (st : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (l : Slice beam.BeamArg)
    (index : Usize) (acc : alloc.vec.Vec ssa.ValId) (k : Usize)
    {result : Aeneas.Std.core.result.Result (alloc.vec.Vec ssa.ValId) CompileError} {final : FnLift}
    (active : st.cur = some current)
    (run : FnLift.read_list_loop st s a bm mc s1 l index acc k = ok (result, final)) :
    Mono current st final := by
  unfold FnLift.read_list_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => Mono current st x.1) (fun y => Mono current st y.2)
    ?_ ?_ _ _ (Mono.refl _ _) run
  · rintro ⟨self, v, i⟩ ⟨self', v', i'⟩ held step
    simp only [FnLift.read_list_loop.body] at step
    split at step
    · obtain ⟨arg, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, after⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cf, _, step⟩ := (bind_eq_ok _ _ _).mp step
      have readMono := read_mono read (held.fields.2.2.1.trans active)
      cases cf with
      | Continue val =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        have same := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at same
        obtain ⟨rfl, _, _⟩ := same
        exact held.trans readMono
      | Break residual =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨self, v, i⟩ ⟨r, final'⟩ held step
    simp only [FnLift.read_list_loop.body] at step
    split at step
    · obtain ⟨arg, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r', after⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cf, _, step⟩ := (bind_eq_ok _ _ _).mp step
      have readMono := read_mono read (held.fields.2.2.1.trans active)
      cases cf with
      | Continue val =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      | Break residual =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        have same := Result.ok_injective step
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at same
        obtain ⟨_, rfl⟩ := same
        exact held.trans readMono
    · have same := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at same
      obtain ⟨_, rfl⟩ := same
      exact held

/-- The read loop from position `k`, at any read point, runs the remaining operands. -/
theorem read_list_loop_prefix_row {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : RowSite core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (args : Slice beam.BeamArg) {xs : List FullVal}
    (sources : ∀ (i : Nat) (arg : beam.BeamArg), args.val[i]? = some arg →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ xs[i]? = some x)
    (width : xs.length = args.val.length)
    (inRange : ∀ a ∈ args.val, ArgInRange site.state a)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {vs : alloc.vec.Vec ssa.ValId} {final : FnLift} {rowF : ssa.SsaBlock}
    (rowAtF : final.blocks.val[site.current.val]? = some rowF)
    (laterF : rowF.instrs.val <+: site.original.instrs.val)
    (typesPrefixF : final.val_types.val <+: site.fn.val_types.val)
    (litsKeptF : final.new_lits.val <+: site.lifted.emitted.new_lits.val) :
    ∀ (m : Nat) (st : FnLift) (row : ssa.SsaBlock) (u : State World) (acc : alloc.vec.Vec ssa.ValId) (k : Usize),
      args.val.length - k.val = m → k.val ≤ args.val.length →
      RowReadDone site st row u →
      (acc.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM (FullSsa.Operand.read u.frame.regs) =
        some (xs.take k.val) →
      (∀ id ∈ acc.val, id.val < st.val_types.val.length) →
      FnLift.read_list_loop st site.lifted.input.atoms site.lifted.input.extra site.lifted.input.m
        site.lifted.input.mc site.lifted.input.lits args site.bytecode acc k = ok (.Ok vs, final) →
      ∃ ready, Prefix runtime program u ready [] ∧ RowReadDone site final rowF ready ∧
        (vs.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM (FullSsa.Operand.read ready.frame.regs) =
          some xs ∧
        ∀ id : ssa.ValId, id.val < st.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val id) =
            u.frame.regs (CoreToFullSsa.slot site.entry.params.val id) := by
  have litsFit := site.lifted.fits.2
  have typesKeptF := types_kept_of_prefix typesPrefixF
  have valuesFitF := site.lifted.values_fit typesPrefixF
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro st row u acc k remaining within done accRead accNamed run
  have active : st.cur = some site.current := done.frame.1.trans site.active
  have toFinal := read_list_loop_mono st _ _ _ _ _ args site.bytecode acc k active run
  unfold FnLift.read_list_loop at run
  rw [loop] at run
  obtain ⟨step, bodyRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [FnLift.read_list_loop.body] at bodyRun
  split at bodyRun
  · rename_i inside
    have inside' : k.val < args.val.length := by simpa using inside
    obtain ⟨arg, argAt, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    obtain ⟨⟨r, st1⟩, read, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    obtain ⟨cf, branched, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    have argAt' : args.val[k.val]? = some arg := by
      have := BeamcProofs.Ssa.sidx_ok _ _ _ argAt
      obtain ⟨bound, equal⟩ := this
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
      obtain ⟨acc1, pushed, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
      obtain ⟨k1, bumped, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
      rw [← Result.ok_injective bodyRun] at run
      have rest : FnLift.read_list_loop st1 site.lifted.input.atoms site.lifted.input.extra site.lifted.input.m
          site.lifted.input.mc site.lifted.input.lits args site.bytecode acc1 k1 = ok (.Ok vs, final) := by
        unfold FnLift.read_list_loop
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
      have rest' := read_list_loop_mono st1 _ _ _ _ _ args site.bytecode acc1 k1
        (first.fields.2.2.1.trans active) rest
      obtain ⟨row1, row1At, _⟩ := first.row row done.rowAt
      obtain ⟨rowF', rowFAt, row1Grows⟩ := rest'.row row1 row1At
      obtain rfl := Option.some.inj (rowFAt.symm.trans rowAtF)
      obtain ⟨src, x, decoded, value, xAt⟩ := sources _ _ argAt'
      have argRange : ArgInRange st arg := by
        have base := inRange arg (List.mem_of_getElem? argAt')
        have lay : st.lay = site.state.lay := done.frame.2.2.1
        cases arg <;> simp only [ArgInRange, lay] at base ⊢ <;> exact base
      have typesKept1 : ∀ (id : ssa.ValId) (ty : ssa.ValType), st1.val_types.val[id.val]? = some ty → site.fn.val_types.val[id.val]? = some ty := by
        intro id ty found
        obtain ⟨more, whole⟩ := rest'.types
        exact typesKeptF id ty (by rw [← whole, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]; exact found)
      obtain ⟨u1, run1, done1, read1, grows1⟩ := read_step_row site projected unique fits done readFull
        decoded value argRange linked (rest'.lits.trans litsKeptF) row1At (row1Grows.trans laterF) typesKept1
        litsFit (by have := (first.types.trans rest'.types).length_le; omega)
      have k1Val : k1.val = k.val + 1 := by
        have := UScalar.add_equiv k 1#usize
        rw [bumped] at this
        simpa using this.2.1
      have acc1Val : acc1.val = acc.val ++ [val] := push_ok _ _ _ pushed
      obtain ⟨ready, runRest, doneF, readF, keptF⟩ := ih (m - 1) (by omega) st1 row1 u1 acc1 k1
        (by omega) (by omega) done1
        (by
          rw [acc1Val, List.map_append, List.mapM_append,
            operands_kept accNamed grows1.kept, accRead]
          simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, read1]
          rw [k1Val, List.take_add_one, xAt]
          rfl)
        (by
          intro id member
          rw [acc1Val] at member
          rcases List.mem_append.mp member with old | new
          · exact Nat.lt_of_lt_of_le (accNamed id old) grows1.types.length_le
          · simp only [List.mem_singleton] at new
            subst new
            exact grows1.named)
        rest
      exact ⟨ready, run1.append runRest, doneF, readF, fun id small =>
        (keptF id (Nat.lt_of_lt_of_le small grows1.types.length_le)).trans (grows1.kept id small)⟩
  · rename_i over
    have over' : args.val.length ≤ k.val := by simpa using over
    have same := Result.ok_injective bodyRun
    rw [← same] at run
    simp only at run
    obtain ⟨vsEq, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain rfl := Aeneas.Std.core.result.Result.Ok.inj vsEq
    obtain rfl := Option.some.inj (done.rowAt.symm.trans rowAtF)
    refine ⟨u, Prefix.refl runtime program u, done, ?_, fun _ _ => rfl⟩
    rw [accRead, List.take_of_length_le (by omega)]


private theorem mapM_some_length {α β : Type} {f : α → Option β} {l : List α} {l' : List β}
    (run : l.mapM f = some l') : l'.length = l.length := by
  induction l generalizing l' with
  | nil => simp at run; subst run; rfl
  | cons a rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at run
    obtain ⟨b, _, bs, restRun, rfl⟩ := run
    simp [ih restRun]

private theorem mapM_some_getElem {α β : Type} {f : α → Option β} {l : List α} {l' : List β}
    (run : l.mapM f = some l') {i : Nat} {a : α} (at_ : l[i]? = some a) :
    ∃ b, l'[i]? = some b ∧ f a = some b := by
  induction l generalizing l' i with
  | nil => simp at at_
  | cons x rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at run
    obtain ⟨b, here, bs, restRun, rfl⟩ := run
    cases i with
    | zero =>
      simp at at_
      subst at_
      exact ⟨b, rfl, here⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at at_ ⊢
      exact ih restRun at_

/-- **A row's operands** (`FnLift.read_list`), `Prefix.append` folded along the list. -/
theorem read_prefix_list_row {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : RowSite core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {args : Slice beam.BeamArg} {vs : alloc.vec.Vec ssa.ValId} {readState : FnLift}
    {srcs : List FullBeam.Src} {xs : List FullVal}
    (read : FnLift.read_list site.state site.lifted.input args site.bytecode = ok (.Ok vs, readState))
    (decoded : args.val.mapM site.context.src = some srcs) (values : srcs.mapM (FullBeam.Src.read s.frame.regs) = some xs)
    (inRange : ∀ a ∈ args.val, ArgInRange site.state a)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: site.lifted.emitted.new_lits.val)
    {readRow : ssa.SsaBlock} (rowAt : readState.blocks.val[site.current.val]? = some readRow)
    (later : readRow.instrs.val <+: site.original.instrs.val)
    (typesPrefix : readState.val_types.val <+: site.fn.val_types.val) :
    ∃ ready, Prefix runtime program t ready [] ∧ RowReadDone site readState readRow ready ∧
      (vs.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM (FullSsa.Operand.read ready.frame.regs) = some xs ∧
      ∀ id : ssa.ValId, id.val < site.state.val_types.val.length →
        ready.frame.regs (CoreToFullSsa.slot site.entry.params.val id) =
          t.frame.regs (CoreToFullSsa.slot site.entry.params.val id) := by
  have srcWidth := mapM_some_length decoded
  have xsWidth := mapM_some_length values
  have sources : ∀ (i : Nat) (arg : beam.BeamArg), args.val[i]? = some arg →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ xs[i]? = some x := by
    intro i arg argAt
    obtain ⟨src, srcAt, decodedAt⟩ := mapM_some_getElem decoded argAt
    obtain ⟨x, xAt, readAt⟩ := mapM_some_getElem values srcAt
    exact ⟨src, x, decodedAt, readAt, xAt⟩
  simp only [FnLift.read_list] at read
  exact read_list_loop_prefix_row site projected unique fits args sources (by omega) inRange linked
    rowAt later typesPrefix litsKept _ site.state site.prefixRow t
    (alloc.vec.Vec.with_capacity ssa.ValId (Slice.len args)) 0#usize rfl (by simp)
    (RowReadDone.start site) (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity]) read

/-! ### At a bytecode start (`FramePlacement.toRowSite`) -/

/-- `RowReadDone.start` at a bytecode start. -/
theorem ReadDone.start {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) :
    ReadDone site site.state site.prefixRow t :=
  RowReadDone.start site.toRowSite 

/-- `constant_move_row` at a bytecode start. -/
theorem constant_move {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {st : FnLift} {row : ssa.SsaBlock} {u : State World} (done : ReadDone site st row u)
    {instruction : ssa.SsaInstr} {dst : ssa.ValId} {x : FullVal}
    (inOriginal : site.original.instrs.val[row.instrs.val.length]? = some instruction)
    (noEdge : ssa.verify.instr_edge instruction = ok none)
    (lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val instruction
      (CoreToFullSsa.programLink core funIndex) =
        some (.prim ⟨.move, [.constant x], [CoreToFullSsa.slot site.entry.params.val dst], none⟩)) :
    Prefix runtime program u
      (u.advance.withRegs (u.frame.regs.write (CoreToFullSsa.slot site.entry.params.val dst) x)) [] :=
  constant_move_row site.toRowSite (projected := projected) (unique := unique) (fits := fits) (done := done) (inOriginal := inOriginal) (noEdge := noEdge) (lowered := lowered)

/-- `register_read_row` at a bytecode start. -/
theorem register_read {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {st : FnLift} {row : ssa.SsaBlock} {u : State World} (done : ReadDone site st row u)
    {arg : beam.BeamArg} {r : U32} {v : ssa.ValId} {st' : FnLift} {src : FullBeam.Src} {x : FullVal}
    (ridRun : FnLift.rid st arg = ok (some r))
    (read : FnLift.read st site.lifted.input arg site.bytecode = ok (.Ok v, st'))
    (decoded : site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (inRange : ArgInRange st arg) :
    st' = st ∧ v.val < st.val_types.val.length ∧
      (CoreToFullSsa.operand site.entry.params.val v).read u.frame.regs = some x :=
  register_read_row site.toRowSite (done := done) (ridRun := ridRun) (read := read) (decoded := decoded) (value := value) (inRange := inRange)

/-- `constant_read_row` at a bytecode start. -/
theorem constant_read {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {st : FnLift} {row : ssa.SsaBlock} {u : State World} (done : ReadDone site st row u)
    {pre st' : FnLift} {constant : ssa.lift.TermConstant} {v : ssa.ValId} {x : FullVal}
    (preFields : pre = { st with new_lits := pre.new_lits })
    (preLits : st.new_lits.val <+: pre.new_lits.val)
    (emitted : FnLift.emit_constant pre constant = ok (v, st'))
    (valuesFit : st.val_types.val.length < 2 ^ 32)
    (lowered : ∀ instruction, ssa.lift.constant_instr v constant = ok instruction →
      site.fn.val_types.val[v.val]? = some .Term →
      CoreToFullSsa.instr site.fn site.base site.entry.params.val instruction (CoreToFullSsa.programLink core funIndex) =
        some (.prim ⟨.move, [.constant x], [CoreToFullSsa.slot site.entry.params.val v], none⟩))
    {row' : ssa.SsaBlock} (rowAt : st'.blocks.val[site.current.val]? = some row')
    (later : row'.instrs.val <+: site.original.instrs.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), st'.val_types.val[id.val]? = some ty → site.fn.val_types.val[id.val]? = some ty) :
    ∃ u', Prefix runtime program u u' [] ∧ ReadDone site st' row' u' ∧
      (CoreToFullSsa.operand site.entry.params.val v).read u'.frame.regs = some x ∧
      ReadGrows site.entry.params.val st st' v u u' :=
  constant_read_row site.toRowSite (projected := projected) (unique := unique) (fits := fits) (done := done) (preFields := preFields) (preLits := preLits) (emitted := emitted) (valuesFit := valuesFit) (lowered := lowered) (rowAt := rowAt) (later := later) (typesKept := typesKept)

/-- `pushed_read_row` at a bytecode start. -/
theorem pushed_read {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {st : FnLift} {row : ssa.SsaBlock} {u : State World} (done : ReadDone site st row u)
    {node : ssa.LitNode} {lit : U32} {pre st' : FnLift} {v : ssa.ValId} {x : FullVal}
    (pushRun : FnLift.push_lit st node = ok (lit, pre))
    (emitted : FnLift.emit_constant pre (.Literal lit) = ok (v, st'))
    (leaf : LeafValue node x)
    (leaves : PushedLeavesLinked core site.state.lit_base site.lifted.emitted)
    (litsKept : st'.new_lits.val <+: site.lifted.emitted.new_lits.val)
    (litsFit : site.lifted.emitted.new_lits.val.length < 2 ^ 32)
    (valuesFit : st.val_types.val.length < 2 ^ 32)
    {row' : ssa.SsaBlock} (rowAt : st'.blocks.val[site.current.val]? = some row')
    (later : row'.instrs.val <+: site.original.instrs.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), st'.val_types.val[id.val]? = some ty → site.fn.val_types.val[id.val]? = some ty) :
    ∃ u', Prefix runtime program u u' [] ∧ ReadDone site st' row' u' ∧
      (CoreToFullSsa.operand site.entry.params.val v).read u'.frame.regs = some x ∧
      ReadGrows site.entry.params.val st st' v u u' :=
  pushed_read_row site.toRowSite (projected := projected) (unique := unique) (fits := fits) (done := done) (pushRun := pushRun) (emitted := emitted) (leaf := leaf) (leaves := leaves) (litsKept := litsKept) (litsFit := litsFit) (valuesFit := valuesFit) (rowAt := rowAt) (later := later) (typesKept := typesKept)

/-- `small_read_row` at a bytecode start. -/
theorem small_read {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {st : FnLift} {row : ssa.SsaBlock} {u : State World} (done : ReadDone site st row u)
    {n : I64} {st' : FnLift} {v : ssa.ValId}
    (run : FnLift.const_small st n = ok (v, st'))
    (leaves : PushedLeavesLinked core site.state.lit_base site.lifted.emitted) (encodings : LeafEncodings)
    (litsKept : st'.new_lits.val <+: site.lifted.emitted.new_lits.val)
    (litsFit : site.lifted.emitted.new_lits.val.length < 2 ^ 32)
    (valuesFit : st.val_types.val.length < 2 ^ 32)
    {row' : ssa.SsaBlock} (rowAt : st'.blocks.val[site.current.val]? = some row')
    (later : row'.instrs.val <+: site.original.instrs.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), st'.val_types.val[id.val]? = some ty → site.fn.val_types.val[id.val]? = some ty) :
    ∃ u', Prefix runtime program u u' [] ∧ ReadDone site st' row' u' ∧
      (CoreToFullSsa.operand site.entry.params.val v).read u'.frame.regs = some (.int n.val) ∧
      ReadGrows site.entry.params.val st st' v u u' :=
  small_read_row site.toRowSite (projected := projected) (unique := unique) (fits := fits) (done := done) (run := run) (leaves := leaves) (encodings := encodings) (litsKept := litsKept) (litsFit := litsFit) (valuesFit := valuesFit) (rowAt := rowAt) (later := later) (typesKept := typesKept)

/-- `literal_ref_read_row` at a bytecode start. -/
theorem literal_ref_read {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {st : FnLift} {row : ssa.SsaBlock} {u : State World} (done : ReadDone site st row u)
    {i : U32} {v : ssa.ValId} {readState : FnLift} {src : FullBeam.Src} {x : FullVal}
    (read : FnLift.read st site.lifted.input (.LiteralRef i) site.bytecode = ok (.Ok v, readState))
    (decoded : site.context.src (.LiteralRef i) = some src) (value : src.read s.frame.regs = some x)
    (literals : ∀ (i : Nat) (id : U32) (v : FullVal), site.lifted.input.mc.lit_map.val[i]? = some id →
      site.context.literals[i]? = some (some v) → (CoreToFullSsa.programLink (funIndex := none) core).literal id.val = some v)
    {readRow : ssa.SsaBlock} (rowAt : readState.blocks.val[site.current.val]? = some readRow)
    (later : readRow.instrs.val <+: site.original.instrs.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty → site.fn.val_types.val[id.val]? = some ty)
    (valuesFit : st.val_types.val.length < 2 ^ 32) :
    ∃ ready, Prefix runtime program u ready [] ∧ ReadDone site readState readRow ready ∧
      (CoreToFullSsa.operand site.entry.params.val v).read ready.frame.regs = some x ∧
      ReadGrows site.entry.params.val st readState v u ready :=
  literal_ref_read_row site.toRowSite (projected := projected) (unique := unique) (fits := fits) (done := done) (read := read) (decoded := decoded) (value := value) (literals := literals) (rowAt := rowAt) (later := later) (typesKept := typesKept) (valuesFit := valuesFit)

/-- `read_step_row` at a bytecode start. -/
theorem read_step {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {st : FnLift} {row : ssa.SsaBlock} {u : State World} (done : ReadDone site st row u)
    {arg : beam.BeamArg} {v : ssa.ValId} {readState : FnLift} {src : FullBeam.Src} {x : FullVal}
    (read : FnLift.read st site.lifted.input arg site.bytecode = ok (.Ok v, readState))
    (decoded : site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (inRange : ArgInRange st arg)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: site.lifted.emitted.new_lits.val)
    {readRow : ssa.SsaBlock} (rowAt : readState.blocks.val[site.current.val]? = some readRow)
    (later : readRow.instrs.val <+: site.original.instrs.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty → site.fn.val_types.val[id.val]? = some ty)
    (litsFit : site.lifted.emitted.new_lits.val.length < 2 ^ 32)
    (valuesFit : st.val_types.val.length < 2 ^ 32) :
    ∃ ready, Prefix runtime program u ready [] ∧ ReadDone site readState readRow ready ∧
      (CoreToFullSsa.operand site.entry.params.val v).read ready.frame.regs = some x ∧
      ReadGrows site.entry.params.val st readState v u ready :=
  read_step_row site.toRowSite (projected := projected) (unique := unique) (fits := fits) (done := done) (read := read) (decoded := decoded) (value := value) (inRange := inRange) (linked := linked) (litsKept := litsKept) (rowAt := rowAt) (later := later) (typesKept := typesKept) (litsFit := litsFit) (valuesFit := valuesFit)

/-- `read_prefix_row` at a bytecode start. -/
theorem read_prefix {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {arg : beam.BeamArg} {v : ssa.ValId} {readState : FnLift} {src : FullBeam.Src} {x : FullVal}
    (read : FnLift.read site.state site.lifted.input arg site.bytecode = ok (.Ok v, readState))
    (decoded : site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (inRange : ArgInRange site.state arg)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: site.lifted.emitted.new_lits.val)
    {readRow : ssa.SsaBlock} (rowAt : readState.blocks.val[site.current.val]? = some readRow)
    (later : readRow.instrs.val <+: site.original.instrs.val)
    (typesPrefix : readState.val_types.val <+: site.fn.val_types.val) :
    ∃ ready, Prefix runtime program t ready [] ∧ ReadDone site readState readRow ready ∧
      (CoreToFullSsa.operand site.entry.params.val v).read ready.frame.regs = some x :=
  read_prefix_row site.toRowSite (projected := projected) (unique := unique) (fits := fits) (read := read) (decoded := decoded) (value := value) (inRange := inRange) (linked := linked) (litsKept := litsKept) (rowAt := rowAt) (later := later) (typesPrefix := typesPrefix)

/-- `read_list_loop_prefix_row` at a bytecode start. -/
theorem read_list_loop_prefix {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (args : Slice beam.BeamArg) {xs : List FullVal}
    (sources : ∀ (i : Nat) (arg : beam.BeamArg), args.val[i]? = some arg →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ xs[i]? = some x)
    (width : xs.length = args.val.length)
    (inRange : ∀ a ∈ args.val, ArgInRange site.state a)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {vs : alloc.vec.Vec ssa.ValId} {final : FnLift} {rowF : ssa.SsaBlock}
    (rowAtF : final.blocks.val[site.current.val]? = some rowF)
    (laterF : rowF.instrs.val <+: site.original.instrs.val)
    (typesPrefixF : final.val_types.val <+: site.fn.val_types.val)
    (litsKeptF : final.new_lits.val <+: site.lifted.emitted.new_lits.val) :
    ∀ (m : Nat) (st : FnLift) (row : ssa.SsaBlock) (u : State World) (acc : alloc.vec.Vec ssa.ValId) (k : Usize),
      args.val.length - k.val = m → k.val ≤ args.val.length →
      ReadDone site st row u →
      (acc.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM (FullSsa.Operand.read u.frame.regs) =
        some (xs.take k.val) →
      (∀ id ∈ acc.val, id.val < st.val_types.val.length) →
      FnLift.read_list_loop st site.lifted.input.atoms site.lifted.input.extra site.lifted.input.m
        site.lifted.input.mc site.lifted.input.lits args site.bytecode acc k = ok (.Ok vs, final) →
      ∃ ready, Prefix runtime program u ready [] ∧ ReadDone site final rowF ready ∧
        (vs.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM (FullSsa.Operand.read ready.frame.regs) =
          some xs ∧
        ∀ id : ssa.ValId, id.val < st.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val id) =
            u.frame.regs (CoreToFullSsa.slot site.entry.params.val id) :=
  read_list_loop_prefix_row site.toRowSite (projected := projected) (unique := unique) (fits := fits) (args := args) (sources := sources) (width := width) (inRange := inRange) (linked := linked) (rowAtF := rowAtF) (laterF := laterF) (typesPrefixF := typesPrefixF) (litsKeptF := litsKeptF)

/-- `read_prefix_list_row` at a bytecode start. -/
theorem read_prefix_list {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {args : Slice beam.BeamArg} {vs : alloc.vec.Vec ssa.ValId} {readState : FnLift}
    {srcs : List FullBeam.Src} {xs : List FullVal}
    (read : FnLift.read_list site.state site.lifted.input args site.bytecode = ok (.Ok vs, readState))
    (decoded : args.val.mapM site.context.src = some srcs) (values : srcs.mapM (FullBeam.Src.read s.frame.regs) = some xs)
    (inRange : ∀ a ∈ args.val, ArgInRange site.state a)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: site.lifted.emitted.new_lits.val)
    {readRow : ssa.SsaBlock} (rowAt : readState.blocks.val[site.current.val]? = some readRow)
    (later : readRow.instrs.val <+: site.original.instrs.val)
    (typesPrefix : readState.val_types.val <+: site.fn.val_types.val) :
    ∃ ready, Prefix runtime program t ready [] ∧ ReadDone site readState readRow ready ∧
      (vs.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM (FullSsa.Operand.read ready.frame.regs) = some xs ∧
      ∀ id : ssa.ValId, id.val < site.state.val_types.val.length →
        ready.frame.regs (CoreToFullSsa.slot site.entry.params.val id) =
          t.frame.regs (CoreToFullSsa.slot site.entry.params.val id) :=
  read_prefix_list_row site.toRowSite (projected := projected) (unique := unique) (fits := fits) (read := read) (decoded := decoded) (values := values) (inRange := inRange) (linked := linked) (litsKept := litsKept) (rowAt := rowAt) (later := later) (typesPrefix := typesPrefix)

end BeamcProofs.Top.LiftReadPrefix

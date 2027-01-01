import BeamcProofs.Sim.BeamToSsa.LiftF0EmitFlow
import BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin

/-! One block of an F0 function: its instructions keep F0 rows, its fall-through
jump never enters block 0's row, and only block 0 raises. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Rows

set_option maxHeartbeats 3000000
set_option maxRecDepth 2048

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post)
open BeamcProofs.Sim.BeamToSsa.LiftF0Compact (F0Emit F0TermOk RowsOk)

variable {direct made : ssa.FuncId → Nat → Prop}

theorem usize_add_val {x y z : Usize} (run : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [run] at this
  simp at this
  exact this.2.1

/-- Clearing the registers leaves every other field. -/
theorem clear_regs (self : FnLift) :
    Post (FnLift.lift_block_loop0 self 0#usize) (fun out => ∃ regs : alloc.vec.Vec (Option ssa.ValId),
      out = (self.new_lits, self.lit_base, self.fi, self.lay, self.bstart, self.bend, self.label_block, self.effs,
        self.entry_state, self.live, self.blocks, self.val_types, self.ssa_of, self.param_regs, regs)) := by
  unfold FnLift.lift_block_loop0
  refine LiftEmissionGrowth.post_loop
    (body := fun cursor => FnLift.lift_block_loop0.body cursor.1 cursor.2)
    (invariant := fun (cursor : FnLift × Usize) => cursor.1 = { self with regs := cursor.1.regs }) rfl ?_
  rintro ⟨current, r⟩ same step stepped
  change current = { self with regs := current.regs } at same
  unfold FnLift.lift_block_loop0.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain rfl := Result.ok_injective stepped
    change { current with regs := _ } = _
    rw [same]
  · obtain rfl := Result.ok_injective stepped
    refine ⟨current.regs, ?_⟩
    rw [same]

/-- Closing the open row with an allowed terminator through `FnLift.terminate`. -/
theorem terminate_good {avoid rows : Nat} (t : FnLift) (term : ssa.SsaTerm) (good : Good direct made avoid rows t)
    (allowed : ∀ c, t.cur = some c → F0TermOk direct avoid c.val term) :
    Post (FnLift.terminate t term) (fun out => Good direct made avoid rows out ∧ Frame t out) := by
  intro out run
  unfold FnLift.terminate at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨s1, o⟩, finRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  exact ⟨(close_steps good term allowed finRun).1, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- A line annotation (`ssa.program.line_op`): `line`, `executable_line` or `debug_line`. -/
def LineOp (op : U16) : Prop :=
  op = beam.opcodes.OP_LINE ∨ op = beam.opcodes.OP_EXECUTABLE_LINE ∨ op = beam.opcodes.OP_DEBUG_LINE

theorem line_op_true {op : U16} (h : ssa.program.line_op op = ok true) : LineOp op := by
  unfold ssa.program.line_op at h
  split at h
  · rename_i e; exact .inl e
  · split at h
    · rename_i e; exact .inr (.inl e)
    · exact .inr (.inr (by simpa using Result.ok_injective h))

/-- An instruction outside the `try` family (`104..108`) admitted in `#2503`. Handler-free F0
proofs (`LiftF0Block`, `LiftF0Rows`) hold only for `NoTry` code. -/
def NoTry (ins : beam.BeamInstr) : Prop :=
  ins.opcode ≠ 104#u16 ∧ ins.opcode ≠ 105#u16 ∧ ins.opcode ≠ 106#u16 ∧
    ins.opcode ≠ 107#u16 ∧ ins.opcode ≠ 108#u16

/-- Every `Admitted` (F0) instruction is outside the `try` family (`104..108`). -/
theorem noTry_of_admitted {ins : beam.BeamInstr} (h : LiftAdmit.Admitted ins) : NoTry ins := by
  have member := h.opcode_mem
  rw [LiftAdmit.opcodes_eq] at member
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> rw [e] at member <;> exact absurd member (by decide)

/-- The block-0 facts the lifter's block loop needs. -/
structure BlockFacts (direct made : ssa.FuncId → Nat → Prop) (avoid : Nat) (input : LiftInput) (state : FnLift) (b : Usize) : Prop where
  code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins
  noTry : ∀ ins ∈ input.m.code.val, NoTry ins
  calls : CallsDirect direct made input
  zero : ∀ x, state.ssa_of.val[0]? = some x → x.val = avoid
  others : ∀ (k : Nat) x, 1 ≤ k → state.ssa_of.val[k]? = some x → x ≠ ssa.program.NONE → x.val ≠ avoid
  noInfo : 1 ≤ b.val → ∀ (i : Nat) (p q : Usize) ins, state.bstart.val[b.val]? = some p →
    state.bend.val[b.val]? = some q → p.val < i → i < q.val → input.m.code.val[i]? = some ins →
    ins.opcode ≠ 2#u16
  /-- The handler analysis recorded no handler at any block entry (F0 code has no `try`/`catch`). -/
  noHandlers : ∀ (k : Nat) st, state.entry_state.val[k]? = some (some st) → st.val = []
  /-- The analysed effects push no handler. -/
  noPush : LiftHandlerOrigin.PushOk (fun _ => False) state
  /-- Block 0 holds only line annotations before `func_info` (at `n`), and `func_info` only at `n`
  (`F0Function.headLines` / `infoOnly`): the open row stays at the block start until it raises. -/
  head : ∃ n : Nat, b.val = 0 → ∀ (i : Nat) (p q : Usize) ins, state.bstart.val[0]? = some p →
    state.bend.val[0]? = some q → p.val < i → i < q.val → input.m.code.val[i]? = some ins →
    (i < n → LineOp ins.opcode) ∧ (ins.opcode = 2#u16 → i ≤ n)

/-- No accepted non-`try` opcode opens a handler (`catch` 62, `try` 104). -/
theorem admitted_not_push {ins : beam.BeamInstr} (h : LiftAdmit.Certified ins) (nt : NoTry ins) :
    ins.opcode ≠ 62#u16 ∧ ins.opcode ≠ 104#u16 := by
  refine ⟨?_, nt.1⟩
  intro e
  have h0 : LiftAdmit.Admitted ins := h.admitted (by rw [e]; decide)
  have member := h0.opcode_mem
  rw [LiftAdmit.opcodes_eq, e] at member
  exact absurd member (by decide)

/-- An accepted non-`try` opcode touches no handler, or is `trim` (136), which renumbers the open ones. -/
theorem admitted_not_handler {ins : beam.BeamInstr} (h : LiftAdmit.Certified ins) (nt : NoTry ins) :
    LiftEffectFields.handlerOpcode ins.opcode = false ∨ ins.opcode = 136#u16 := by
  rcases h with h | ⟨mem, _⟩
  swap
  · simp only [LiftAdmit.wideOps, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e |
      e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e |
      e | e | e | e | e | e | e | e | e | e | e | e |
      e | e | e | e | e | e | e | e | e | e |
      e | e | e | e | e | e | e |
      e | e | e | e | e | e | e | e
    all_goals
      try (rw [e]; decide)
      try exact absurd e nt.1
      try exact absurd e nt.2.1
      try exact absurd e nt.2.2.1
      try exact absurd e nt.2.2.2.1
      try exact absurd e nt.2.2.2.2
  rcases h.opcode_cases with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> decide

/-- The only accepted line annotation is `line` (153). -/
theorem admitted_line {ins : beam.BeamInstr} (h : LiftAdmit.Certified ins) (line : LineOp ins.opcode) :
    ins.opcode = 153#u16 := by
  simp only [LineOp, beam.opcodes.OP_LINE, beam.opcodes.OP_EXECUTABLE_LINE, beam.opcodes.OP_DEBUG_LINE] at line
  replace h : LiftAdmit.Admitted ins := h.admitted (by rcases line with l | l | l <;> rw [l] <;> decide)
  rcases line with l | l | l
  · exact l
  all_goals
    have member := h.opcode_mem
    rw [LiftAdmit.opcodes_eq, l] at member
    exact absurd member (by decide)

/-- With no handler open and no analysed effect that pushes one, `trim` leaves no handler open. -/
theorem trim_keeps_empty {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 136#u16)
    (noPush : LiftHandlerOrigin.PushOk (fun _ => False) state) (empty : state.hstack.val = [])
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) : after.hstack.val = [] := by
  rw [LiftHandlerStack.dispatch_trim_stack atIndex opcode run]
  have held : LiftHandlerOrigin.RowsOk (fun _ => False) (LiftHandlerStack.stepStack state state.hstack index) :=
    LiftHandlerOrigin.stepStack_ok noPush (fun r member => by rw [empty] at member; cases member)
  exact List.eq_nil_iff_forall_not_mem.mpr fun r member => held r member

/-- `PushOk` reads only the effect table and its base index. -/
theorem pushOk_congr {Q : U32 × Bool → Prop} {s t : FnLift} (held : LiftHandlerOrigin.PushOk Q s)
    (base : t.fi.start = s.fi.start) (effs : t.effs = s.effs) : LiftHandlerOrigin.PushOk Q t := by
  intro i e read
  refine held i e ?_
  unfold FnLift.eff at read ⊢
  rw [← base, ← effs]
  exact read

/-- An F0 instruction that succeeds with no handler open leaves none open. -/
theorem f0_keeps_empty {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (noTry : ∀ ins ∈ input.m.code.val, NoTry ins)
    (noPush : LiftHandlerOrigin.PushOk (fun _ => False) state) (empty : state.hstack.val = [])
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) : after.hstack.val = [] := by
  have run' := run
  unfold FnLift.lift_instr at run'
  obtain ⟨ins, indexed, _⟩ := (bind_eq_ok _ _ _).mp run'
  obtain ⟨inside, insEq⟩ := vidx_ok _ _ _ indexed
  have atIndex : input.m.code.val[index.val]? = some ins := by
    rw [insEq]; exact List.getElem?_eq_getElem inside
  rcases admitted_not_handler (code ins (insEq ▸ List.getElem_mem inside))
      (noTry ins (insEq ▸ List.getElem_mem inside)) with other | trim
  · rw [LiftHandlerStack.dispatch_keeps_stack atIndex other run]; exact empty
  · exact trim_keeps_empty atIndex trim noPush empty run

/-- **The analysed effects of an F0 function push no handler**: a push comes from a `try` or a
`catch` of the module (`LiftHandlerOrigin.pushOk_of_computed`), and F0 code has neither. -/
theorem prepared_no_push {input : LiftInput} {info : ssa.program.FuncInfo} {ready : FnLift}
    (prepared : LiftFunction.Prepared input info ready) (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (noTry : ∀ ins ∈ input.m.code.val, NoTry ins) :
    LiftHandlerOrigin.PushOk (fun _ => False) ready := by
  obtain ⟨labels, split, layout, effects, pruned, handlers, _, splitRun, layoutRun, computed, prune,
    handlerRun, liveness⟩ := prepared
  have splitEmpty : split.effs.val = [] := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp splitRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have layoutEmpty : layout.effs.val = [] := by
    rw [LiftEmissionGrowth.Worker.compute_layout_shape split input _ layoutRun]; exact splitEmpty
  have rows := LiftHandlerOrigin.pushOk_of_computed layoutEmpty computed
    ((LiftLiteral.liveness_handler_effects liveness).trans
      ((LiftLiteral.handler_analysis_effects handlerRun).trans (LiftLiteral.guard_pruning_handler_effects prune)))
  intro i e read p pushed
  obtain ⟨j, ins, _, atJ, op, _⟩ := rows i e read p pushed
  have other := admitted_not_push (code ins (List.mem_of_getElem? atJ)) (noTry ins (List.mem_of_getElem? atJ))
  exact op.elim other.2 other.1

set_option hygiene false in
/-- The fall-through jump to the next block, in either position of the loop body. -/
scoped macro "fall_through" : tactic => `(tactic| (
  obtain ⟨i2, i2Run, step⟩ := (bind_eq_ok _ _ _).mp step
  have nextVal := add1_ok _ _ i2Run
  split at step
  · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
    exact ⟨kept, frame⟩
  · obtain ⟨nextId, nextRun, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨kept, frame⟩
    · rename_i present
      obtain ⟨r, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      rcases r with args | _
      · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨jumpId, jumpRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨t1, termRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        have same : nextId = jumpId := Result.ok_injective (nextRun.symm.trans jumpRun)
        subst same
        obtain ⟨goodOut, frameOut⟩ := terminate_good current _ kept (fun _ _ => by trivial) t1 termRun
        exact ⟨goodOut, frame.trans frameOut⟩
      · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact ⟨kept, frame⟩))

/-- Lifting one block keeps the rows good and the frame. -/
theorem lift_block_f0 {avoid rows : Nat} (self : FnLift) (input : LiftInput) (b : Usize)
    (good : Good direct made avoid rows self) (facts : BlockFacts direct made avoid input self b) :
    Post (FnLift.lift_block self input b) (fun out => Good direct made avoid rows out.2 ∧ Frame self out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_block at run
  obtain ⟨fields, clearRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨regs, rfl⟩ := clear_regs self _ clearRun
  obtain ⟨i1, i1Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨o, oRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨st, stRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have stEmpty : st.val = [] := by
    obtain ⟨oInside, oEq⟩ := vidx_ok _ _ _ oRun
    cases o with
    | none =>
      obtain rfl := Result.ok_injective stRun
      rfl
    | some recorded =>
      simp only [LiftHandlerOrigin.clone_rows] at stRun
      obtain rfl := Result.ok_injective stRun
      exact facts.noHandlers b.val _ (by rw [oEq]; exact List.getElem?_eq_getElem oInside)
  obtain ⟨i3, i3Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i4, i4Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i5, i5Run, run⟩ := (bind_eq_ok _ _ _).mp run
  have startVal := add1_ok _ _ i5Run
  obtain ⟨i3Inside, i3Eq⟩ := vidx_ok _ _ _ i3Run
  obtain ⟨i4Inside, i4Eq⟩ := vidx_ok _ _ _ i4Run
  -- the open row may raise only in block 0
  have raiseOk : ∀ (i : Nat) (q : Usize) ins, self.bend.val[b.val]? = some q → i4.val < i → i < q.val →
      input.m.code.val[i]? = some ins → ins.opcode = 2#u16 → i3.val = avoid := by
    intro i q ins atQ low high atIns isInfo
    by_cases first : b.val = 0
    · refine facts.zero i3 ?_
      rw [← first, i3Eq]; exact List.getElem?_eq_getElem i3Inside
    · exact absurd isInfo (facts.noInfo (by omega) i i4 q ins
        (by rw [i4Eq]; exact List.getElem?_eq_getElem i4Inside) atQ low high atIns)
  have others := facts.others
  obtain ⟨n, headFacts⟩ := facts.head
  have atStart : b.val = 0 → self.bstart.val[0]? = some i4 := fun first => by
    rw [← first, i4Eq]; exact List.getElem?_eq_getElem i4Inside
  unfold FnLift.lift_block_loop2 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (cursor : FnLift × Usize) => Good direct made avoid rows cursor.1 ∧ Frame self cursor.1 ∧
      (b.val = 0 → cursor.2.val ≤ n → cursor.1.cur = none ∨ cursor.1.cur = some i3) ∧ i4.val < cursor.2.val ∧
      cursor.1.hstack.val = [] ∧ LiftHandlerOrigin.PushOk (fun _ => False) cursor.1)
    (fun (out : core.result.Result Unit CompileError × FnLift) => Good direct made avoid rows out.2 ∧ Frame self out.2)
    ?_ ?_ _ _ ⟨good, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => .inr rfl, by show i4.val < i5.val; omega, stEmpty,
      pushOk_congr facts.noPush rfl rfl⟩ run
  · rintro ⟨current, i⟩ next ⟨kept, frame, opened, low, noHandler, noPush⟩ step
    change i4.val < i.val at low
    simp only [FnLift.lift_block_loop2.body] at step
    obtain ⟨q, qRun, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨qInside, qEq⟩ := vidx_ok _ _ _ qRun
    split at step
    · rename_i high
      split at step
      · obtain ⟨⟨r, t1⟩, instrRun, step⟩ := (bind_eq_ok _ _ _).mp step
        have atQ : self.bend.val[b.val]? = some q := by
          rw [← frame.2.2.1, qEq]; exact List.getElem?_eq_getElem qInside
        have inBlock : i.val < q.val := by scalar_tac
        have lifted := lift_instr_f0 current _ i b facts.code facts.calls kept noHandler (fun ins atIns isInfo c isOpen => by
          by_cases first : b.val = 0
          · have le := (headFacts first i.val i4 q ins (atStart first) (by rw [← first]; exact atQ) low inBlock atIns).2 isInfo
            rcases opened first le with closed | atI3
            · rw [closed] at isOpen; cases isOpen
            · rw [atI3] at isOpen
              obtain rfl := Option.some.inj isOpen
              exact raiseOk i.val q ins atQ low inBlock atIns isInfo
          · exact absurd isInfo (facts.noInfo (by omega) i.val i4 q ins
              (by rw [i4Eq]; exact List.getElem?_eq_getElem i4Inside) atQ low inBlock atIns)) _ instrRun
        obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
        rcases r with consumed | _
        · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          reduce_at step
          obtain ⟨i2, i2Run, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨i3', i3Run', step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          have grow := usize_add_val i3Run'
          have consumedVal := usize_add_val i2Run
          refine ⟨lifted.1, frame.trans lifted.2.1, fun first before => ?_, by show i4.val < i3'.val; omega, ?_,
            pushOk_congr noPush (LiftEmissionEffects.lift_instr_effect_table instrRun).1
              (LiftEmissionEffects.lift_instr_effect_table instrRun).2⟩
          · -- before `func_info` block 0 holds only `line`, which keeps the cursor
            have one : (1#usize).val = 1 := by simp
            have iLt : i.val < n := by
              change i3'.val ≤ n at before
              omega
            have still := lift_instr_line_steps current input i b (fun ins atIns =>
              admitted_line (facts.code ins (List.mem_of_getElem? atIns))
                ((headFacts first i.val i4 q ins (atStart first) (by rw [← first]; exact atQ) low inBlock atIns).1
                  iLt)) kept _ instrRun
            rw [still.2.2]
            exact opened first (by show i.val ≤ n; omega)
          · exact f0_keeps_empty facts.code facts.noTry noPush noHandler instrRun
        · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          reduce_at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
      · cases Result.ok_injective step
    · split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          split at step
          · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
          · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨cf, _, step⟩ := (bind_eq_ok _ _ _).mp step
            split at step
            · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              cases Result.ok_injective step
            · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              cases Result.ok_injective step
      · cases Result.ok_injective step
  · rintro ⟨current, i⟩ out ⟨kept, frame, opened, low, noHandler, noPush⟩ step
    change i4.val < i.val at low
    simp only [FnLift.lift_block_loop2.body] at step
    obtain ⟨q, qRun, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · split at step
      · obtain ⟨⟨r, t1⟩, instrRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨qInside, qEq⟩ := vidx_ok _ _ _ qRun
        rename_i high _
        have atQ : self.bend.val[b.val]? = some q := by
          rw [← frame.2.2.1, qEq]; exact List.getElem?_eq_getElem qInside
        have inBlock : i.val < q.val := by scalar_tac
        have lifted := lift_instr_f0 current _ i b facts.code facts.calls kept noHandler (fun ins atIns isInfo c isOpen => by
          by_cases first : b.val = 0
          · have le := (headFacts first i.val i4 q ins (atStart first) (by rw [← first]; exact atQ) low inBlock atIns).2 isInfo
            rcases opened first le with closed | atI3
            · rw [closed] at isOpen; cases isOpen
            · rw [atI3] at isOpen
              obtain rfl := Option.some.inj isOpen
              exact raiseOk i.val q ins atQ low inBlock atIns isInfo
          · exact absurd isInfo (facts.noInfo (by omega) i.val i4 q ins
              (by rw [i4Eq]; exact List.getElem?_eq_getElem i4Inside) atQ low inBlock atIns)) _ instrRun
        obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
        rcases r with consumed | _
        · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          reduce_at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          reduce_at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          exact ⟨lifted.1, frame.trans lifted.2.1⟩
      · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact ⟨kept, frame⟩
    · split at step
      · fall_through
      · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact ⟨kept, frame⟩

end BeamcProofs.Sim.BeamToSsa.LiftF0Rows

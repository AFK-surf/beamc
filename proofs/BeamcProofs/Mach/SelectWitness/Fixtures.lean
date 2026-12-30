import BeamcProofs.Mach.SelectFixtureEval
import BeamcProofs.Sim.MachToIsa.Effects
import BeamcProofs.Ssa.VerifyCommon

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2000000

open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

namespace WitnessFixture

def block : ssa.SsaBlock :=
  ⟨0#u32, alloc.vec.Vec.new _,
    alloc.vec.Vec.from [.ConstSmall 0#u32 42#i64] (by scalar_tac),
    .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac))⟩

def func : ssa.SsaFunction :=
  ⟨0#u32, 0#u32, 1#u32, 0#u16, .Boxed, alloc.vec.Vec.new _,
    alloc.vec.Vec.from [.Term] (by scalar_tac),
    alloc.vec.Vec.from [block] (by scalar_tac),
    alloc.vec.Vec.from [.Term] (by scalar_tac)⟩

def locations : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from [some (.Reg 0#u8)] (by scalar_tac)

def live : lower_rt.Liveness :=
  ⟨alloc.vec.Vec.from [0#u32, 0#u32] (by scalar_tac), alloc.vec.Vec.new _⟩

def webs : lower_rt.BsWebs :=
  ⟨alloc.vec.Vec.new _, 0#u32⟩

def zeroMarks : alloc.vec.Vec U32 :=
  alloc.vec.Vec.from (List.replicate 2113 0#u32) (by simp; scalar_tac)

theorem resizeMarks :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) 2113#usize 0#u32 =
      ok zeroMarks := by
  obtain ⟨out, h, eq⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32) 2113#usize 0#u32 rfl)
  have same : out = zeroMarks := by
    apply alloc.vec.Vec.ext
    have n : (2113#usize : Usize).val = 2113 := by scalar_tac
    simpa only [zeroMarks, alloc.vec.Vec.from_val, List.resize, alloc.vec.Vec.new,
      List.length_nil, Nat.sub_zero, List.take_nil, List.nil_append, Nat.zero_le, ite_true, n] using eq
  exact same ▸ h

attribute [scoped cbv_opaque] zeroMarks

-- This fixture uses three physical registers. Keep the unused stamp cells opaque
-- so the validator reduces only the cells that it accesses.
private def padding : List U32 := List.replicate 2110 0#u32

def regMarks (a b c : U32) : alloc.vec.Vec U32 :=
  alloc.vec.Vec.from (a :: b :: c :: padding) (by simp [padding]; scalar_tac)

theorem clearRegMarks : zeroMarks = regMarks 0#u32 0#u32 0#u32 := by
  apply alloc.vec.Vec.ext
  simp only [zeroMarks, regMarks, alloc.vec.Vec.from_val, padding]
  rw [show 2113 = 2110 + 1 + 1 + 1 from rfl, List.replicate_succ,
    List.replicate_succ, List.replicate_succ]

private theorem readRegMark {a b c : U32} {i : Usize} {x : U32}
    (atReg : ([a, b, c] : List U32)[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) i = ok x := by
  apply BeamcProofs.Sim.vec_index_at
  calc
    (regMarks a b c).val[i.val]? = ([a, b, c] ++ padding)[i.val]? :=
      congrArg (fun xs : List U32 => xs[i.val]?) (alloc.vec.Vec.from_val _ _)
    _ = some x := by rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp atReg).choose), atReg]

@[scoped cbv_eval] private theorem readRegMark0 (a b c : U32) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 0#usize = ok a :=
  readRegMark (i := 0#usize) rfl
@[scoped cbv_eval] private theorem readRegMark1 (a b c : U32) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 1#usize = ok b :=
  readRegMark (i := 1#usize) rfl
@[scoped cbv_eval] private theorem readRegMark2 (a b c : U32) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 2#usize = ok c :=
  readRegMark (i := 2#usize) rfl

private theorem updateRegMark {v : alloc.vec.Vec U32} {i : Usize} {x : U32}
    (atReg : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = ok x) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) v i =
      ok (x, fun y => v.set i y) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  unfold alloc.vec.Vec.index_mut_usize
  rw [alloc.vec.Vec.index_slice_index] at atReg
  rw [atReg]
  change Std.bind (ok x) _ = _
  rw [bind_ok]

@[scoped cbv_eval] private theorem writeRegMark0 (a b c : U32) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 0#usize =
      ok (a, fun v => regMarks v b c) := by
  rw [updateRegMark (readRegMark0 a b c)]
  apply congrArg (fun set : U32 → alloc.vec.Vec U32 => ok (a, set))
  funext v
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.set, regMarks, alloc.vec.Vec.from_val]
  change (a :: b :: c :: padding).set 0 v = v :: b :: c :: padding
  rw [List.set_cons_zero]

@[scoped cbv_eval] private theorem writeRegMark1 (a b c : U32) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 1#usize =
      ok (b, fun v => regMarks a v c) := by
  rw [updateRegMark (readRegMark1 a b c)]
  apply congrArg (fun set : U32 → alloc.vec.Vec U32 => ok (b, set))
  funext v
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.set, regMarks, alloc.vec.Vec.from_val]
  change (a :: b :: c :: padding).set (0 + 1) v = a :: v :: c :: padding
  rw [List.set_cons_succ, List.set_cons_zero]

@[scoped cbv_eval] private theorem writeRegMark2 (a b c : U32) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 2#usize =
      ok (c, fun v => regMarks a b v) := by
  rw [updateRegMark (readRegMark2 a b c)]
  apply congrArg (fun set : U32 → alloc.vec.Vec U32 => ok (c, set))
  funext v
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.set, regMarks, alloc.vec.Vec.from_val]
  change (a :: b :: c :: padding).set ((0 + 1) + 1) v = a :: b :: v :: padding
  rw [List.set_cons_succ, List.set_cons_succ, List.set_cons_zero]

attribute [scoped cbv_opaque] regMarks
private def markLocation (s : mach.Stamp) (valid : Bool) (l : witness.PhysLoc) :
    Result (mach.Stamp × Bool) := do
  let id ← mach.loc_id l
  let old ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) s.marks id
  let good ← if old = s.cur then ok false else ok valid
  let (_, set) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) s.marks id
  ok ({ s with marks := set s.cur }, good)

attribute [scoped cbv_opaque] markLocation

@[scoped cbv_eval] private theorem markRegister (a b c tick : U32) (valid : Bool)
    (l : witness.PhysLoc) :
    markLocation ⟨regMarks a b c, tick⟩ valid l = (do
      let id ← mach.loc_id l
      if id = 0#usize then ok (⟨regMarks tick b c, tick⟩, if a = tick then false else valid)
      else if id = 1#usize then ok (⟨regMarks a tick c, tick⟩, if b = tick then false else valid)
      else if id = 2#usize then ok (⟨regMarks a b tick, tick⟩, if c = tick then false else valid)
      else do
        let old ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) id
        let good ← if old = tick then ok false else ok valid
        let (_, set) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) id
        ok (⟨set tick, tick⟩, good)) := by
  unfold markLocation
  apply congrArg (Std.bind (mach.loc_id l))
  funext id
  dsimp only
  split
  · rename_i index
    subst id
    simp only [readRegMark0, writeRegMark0, bind_ok]
    split <;> simp only [bind_ok] <;> rfl
  · split
    · rename_i index
      subst id
      simp only [readRegMark1, writeRegMark1, bind_ok]
      split <;> simp only [bind_ok] <;> rfl
    · split
      · rename_i index
        subst id
        simp only [readRegMark2, writeRegMark2, bind_ok]
        split <;> simp only [bind_ok] <;> rfl
      · rfl

attribute [scoped cbv_opaque] mach.stamp_vals_loop.body mach.stamp_set_loop0.body

@[scoped cbv_eval] private theorem evalStampValsBody (locs : alloc.vec.Vec (Option witness.PhysLoc))
    (vals : Slice ssa.ValId) (s : mach.Stamp) (valid : Bool) (i : Usize) :
    mach.stamp_vals_loop.body locs vals s valid i = (do
      if i < vals.len then
        let v ← vals.index_usize i
        let loc ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option witness.PhysLoc))
          locs (UScalar.cast .Usize v)
        let (next, good) ← match loc with
          | none => ok (s, false)
          | some l => markLocation s valid l
        let j ← i + 1#usize
        ok (cont (next, good, j))
      else ok (done (valid, s))) := by
  unfold mach.stamp_vals_loop.body markLocation
  simp only [lift, bind_ok]
  rfl

@[scoped cbv_eval] private theorem evalStampSetBody (locs : alloc.vec.Vec (Option witness.PhysLoc))
    (vals skip : Slice ssa.ValId) (s : mach.Stamp) (valid : Bool) (i : Usize) :
    mach.stamp_set_loop0.body locs vals skip s valid i = (do
      if i < vals.len then
        let v ← vals.index_usize i
        let skipped ← mach.stamp_set_loop0_loop0 skip v false 0#usize
        let (next, good) ← if skipped then ok (s, valid) else do
          let loc ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option witness.PhysLoc))
            locs (UScalar.cast .Usize v)
          match loc with
          | none => ok (s, false)
          | some l => markLocation s valid l
        let j ← i + 1#usize
        ok (cont (next, good, j))
      else ok (done (valid, s))) := by
  unfold mach.stamp_set_loop0.body markLocation
  simp only [lift, bind_ok]
  rfl

theorem resultOfSome {α : Type} {result : Result α} {value : α}
    (success : Aeneas.Std.Option.ofResult result = some value) : result = ok value := by
  cases result with
  | ret actual =>
    change some actual = some value at success
    cases Option.some.inj success
    rfl
  | vis error continuation => change none = some value at success; contradiction
  | div => change none = some value at success; contradiction

end WitnessFixture

open WitnessFixture

/-- A boxed function whose only instruction computes the small integer 42. -/
def answerProgram : lower_rt.LowProgram :=
  ⟨alloc.vec.Vec.from ["m", "answer"] (by scalar_tac),
    alloc.vec.Vec.from [⟨func, alloc.vec.Vec.new _⟩] (by scalar_tac),
    alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

/-- The fixture places the live result in the x86-64 return register. -/
def answerAssignment : witness.FuncRegAllocWitness :=
  ⟨0#u32, 0#u32, alloc.vec.Vec.from [(0#u32, .Reg 0#u8)] (by scalar_tac)⟩

/-- The selected function after spill forwarding, peephole cleanup, and x86 barriers. -/
def answerMach : mach.PhysMachFunction :=
  { id := 0#u32, mod_atom := 0#u32, fun_atom := 1#u32, arity := 0#u16
    nparams := 0#u32, nrets := 1#u32, frame_size := 0#u32, saved_csr_mask := 0#u8, num_labels := 4#u32
    ops := alloc.vec.Vec.from
      [.MovRI 0#u8 687#u64, .Ret, .Trap] (by scalar_tac)
    jump_tables := alloc.vec.Vec.new _, safepoints := alloc.vec.Vec.new _
    regalloc := answerAssignment, regalloc_source := .Witness, prims := alloc.vec.Vec.new _ }

namespace WitnessFixture

-- State at the start of the answer block, after the frame entry and block label.
def answerBlockSel : mach.Sel :=
  { prog := answerProgram, f := func, ri := mach.X86_REGS
    nothrow := Slice.from [true] (by scalar_tac)
    target := .LinuxX86_64, locs := locations
    plan := {
      consts := alloc.vec.Vec.from [some 687#u64] (by scalar_tac)
      lit_idx := alloc.vec.Vec.from [none] (by scalar_tac)
      skip_def := alloc.vec.Vec.from [false] (by scalar_tac)
      small := alloc.vec.Vec.from [true] (by scalar_tac)
      bs_raw_into := alloc.vec.Vec.from [core.num.U32.MAX] (by scalar_tac)
      unbox_noop := alloc.vec.Vec.from [false] (by scalar_tac)
      raw_pos := alloc.vec.Vec.from [false] (by scalar_tac)
      fused := alloc.vec.Vec.from [core.num.Usize.MAX] (by scalar_tac)
      npred := alloc.vec.Vec.from [0#u32] (by scalar_tac)
      last_pred := alloc.vec.Vec.from [core.num.Usize.MAX] (by scalar_tac)
      box_skip := alloc.vec.Vec.from [false] (by scalar_tac)
      box_zero_alloc := alloc.vec.Vec.from [false] (by scalar_tac)
      box_src := alloc.vec.Vec.from [core.num.U32.MAX] (by scalar_tac) }
    use_counts := alloc.vec.Vec.new _
    ops := alloc.vec.Vec.from [.FrameEnter 8#u32, .Label 0#u32] (by scalar_tac)
    cold := alloc.vec.Vec.new _, in_cold := false, next_label := 1#u32
    frame := 8#u32, stack_base := 0#u32, stack_cursor := 0#u32
    propagate := 0#u32, propagate_used := false, sp_next := 0#u32
    skipped_safepoints := alloc.vec.Vec.new _, sp_owner := alloc.vec.Vec.new _
    save_off := alloc.vec.Vec.new _
    det := ⟨0#usize, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
      alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩
    cur_b := 0#usize, cur_k := 0#usize, next_block := core.num.U32.MAX
    prims := alloc.vec.Vec.new _, jump_tables := alloc.vec.Vec.new _, webs
    web_base := 0#u32, web_loc := alloc.vec.Vec.new _, bs_bound := none, heap_context := none
    leaf_skip := core.num.U32.MAX, elide_leaf := false, rejoin := alloc.vec.Vec.new _
    compact_cold := true, entry_match_ctx := 0#u64, elide_entry_reds := false, no_tables := false }

def fixtureVec (xs : List α) (bound : xs.length ≤ Usize.max := by scalar_tac) :
    alloc.vec.Vec α := alloc.vec.Vec.from xs bound

def fixtureState (types resultTypes : List ssa.ValType) (ins : ssa.SsaInstr)
    (typesBound : types.length ≤ Usize.max) (resultsBound : resultTypes.length ≤ Usize.max) :
    mach.Sel :=
  let body := { block with
    params := fixtureVec [0#u32, 1#u32]
    instrs := fixtureVec [ins]
    term := .Return (fixtureVec [2#u32]) }
  { answerBlockSel with
    f := { func with
      arity := 2#u16
      param_types := fixtureVec (types.take 2) (by
        rw [List.length_take]
        exact (Nat.min_le_right _ _).trans typesBound)
      blocks := fixtureVec [body]
      val_types := fixtureVec types typesBound
      ret_types := fixtureVec resultTypes resultsBound }
    ops := fixtureVec []
    locs := fixtureVec [some (.Reg 6#u8), some (.Reg 2#u8), some (.Reg 0#u8)]
    plan := { answerBlockSel.plan with
      consts := fixtureVec [none, none, none]
      lit_idx := fixtureVec [none, none, none]
      skip_def := fixtureVec [false, false, false]
      raw_pos := fixtureVec [false, false, false]
      box_skip := fixtureVec [false, false, false]
      box_zero_alloc := fixtureVec [false, false, false]
      box_src := fixtureVec [core.num.U32.MAX, core.num.U32.MAX, core.num.U32.MAX] } }

def fixtureRows (s : mach.Sel) (rows : List mach.MachOp)
    (bound : rows.length ≤ Usize.max := by scalar_tac) : mach.Sel :=
  { s with ops := fixtureVec rows bound }

theorem peepholeStable (raw clean : alloc.vec.Vec mach.MachOp)
    (tables : Slice mach.JumpTable) (labels : U32)
    (copy : alloc.slice.Slice.to_vec mach.MachOp.Insts.CoreCloneClone raw.deref = ok raw)
    (cfg : mach.peephole.simplify_cfg_fixpoint raw tables labels = ok (clean, tables))
    (localRun : mach.peephole.peephole_local clean.deref tables labels mach.X86_REGS .LinuxX86_64 =
      ok clean)
    (cleanCfg : mach.peephole.simplify_cfg_fixpoint clean tables labels = ok (clean, tables))
    (tailRun : mach.peephole.merge_tail_fixpoint clean tables labels .LinuxX86_64 =
      ok ((clean, labels), tables)) :
    mach.peephole.run raw.deref tables labels mach.X86_REGS .LinuxX86_64 =
      ok (clean, tables, labels) := by
  have twice : mach.peephole.peephole_local_twice clean.deref tables labels mach.X86_REGS .LinuxX86_64 =
      ok clean := by
    unfold mach.peephole.peephole_local_twice
    rw [localRun, bind_ok]
    have same : clean.deref.len = clean.len := by
      apply UScalar.eq_of_val_eq
      simp [alloc.vec.Vec.deref]
    change (if clean.len < clean.deref.len then _ else _) = _
    rw [same, ite_eq_right (lt_irrefl _)]
  unfold mach.peephole.run
  rw [copy, bind_ok, cfg, bind_ok]
  change (do
    let cur ← mach.peephole.peephole_local_twice clean.deref tables labels mach.X86_REGS .LinuxX86_64
    let (cfgRows, cfgTables) ← mach.peephole.simplify_cfg_fixpoint cur tables labels
    let ((ops, next), newTables) ← mach.peephole.merge_tail_fixpoint cfgRows cfgTables labels .LinuxX86_64
    ok (ops, newTables, next)) = _
  simp only [bind_tc_eq, twice, bind_ok, cleanCfg]
  change (do
    let ((ops, next), newTables) ← mach.peephole.merge_tail_fixpoint clean tables labels .LinuxX86_64
    ok (ops, newTables, next)) = _
  simp only [bind_tc_eq, tailRun, bind_ok]

theorem guarded_x86_registers :
    Sim.IsGpr mach.X86_REGS.heap ∧ Sim.IsGpr mach.X86_REGS.ctx ∧
      Sim.IsGpr mach.X86_REGS.s0 ∧ Sim.IsGpr mach.X86_REGS.s1 ∧
      mach.X86_REGS.s0.val ≠ mach.X86_REGS.s1.val ∧
      mach.X86_REGS.ctx.val ≠ mach.X86_REGS.s0.val := by
  unfold Sim.IsGpr mach.X86_REGS
  decide

scoped macro "fixture_run" : tactic =>
  `(tactic| (rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;>
    first | rfl | ((conv_rhs => cbv) <;> rfl)))

end WitnessFixture

end BeamcProofs.Mach.SelectRefinement

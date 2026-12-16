/-
**The register layout on F0 functions (Front C, `CALL-ARITY-BELOW` / `F0-NO-Y`).** `compute_layout`
raises the X area to every implicit X count (`implicit_x`) and every X operand of the function's
instructions; on instructions whose operands are all plain (`SimpleArg`: an X register or an
immediate) it never touches the Y and F areas.
-/
import BeamcProofs.Top.LiftHopF0Fetch
import BeamcProofs.Top.LiftHopF0
import BeamcProofs.Sim.BeamToSsa.LiftEdgeProduction
import BeamcProofs.Sim.BeamToSsa.LiftF0Split
import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open scoped BeamcProofs.Sim.BeamToSsa.LiftF0Rows

/-- A scalar operand `compute_layout` reads only into the X area, if at all. -/
def SimpleLeaf : beamc_core.beam.BeamArg → Prop
  | .Unsigned _ | .Atom _ | .Nil | .LiteralInt _ | .XReg _ | .Label _ | .LiteralRef _ => True
  | _ => False

/-- An operand `compute_layout` reads only into the X area, if at all: a scalar one, or a list of
them (`make_fun3`'s free variables). -/
def SimpleArg : beamc_core.beam.BeamArg → Prop
  | .List l => ∀ a ∈ l.val, SimpleLeaf a
  | a => SimpleLeaf a

private theorem index_some {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ run
  exact List.getElem?_eq_getElem inside

theorem max_reg_in_leaf {a : beamc_core.beam.BeamArg} {mx my mf : U32} {r : U32 × U32 × U32}
    (simple : SimpleLeaf a) (run : BeamcCore.Lift.ssa.lift.max_reg_in a mx my mf = ok r) :
    mx.val ≤ r.1.val ∧ r.2.1 = my ∧ r.2.2 = mf := by
  cases a <;> simp only [SimpleLeaf] at simple <;> rw [BeamcCore.Lift.ssa.lift.max_reg_in] at run
  all_goals first
    | (obtain rfl := (Result.ok_injective run).symm; exact ⟨le_refl _, rfl, rfl⟩)
    | (obtain ⟨i, -, run⟩ := (bind_eq_ok _ _ _).mp run
       split at run
       · obtain rfl := (Result.ok_injective run).symm
         exact ⟨by scalar_tac, rfl, rfl⟩
       · obtain rfl := (Result.ok_injective run).symm
         exact ⟨le_refl _, rfl, rfl⟩)

/-- The list loop of `max_reg_in` over scalar operands raises only `mx`. -/
theorem max_reg_in_loop_leaf {items : alloc.vec.Vec beamc_core.beam.BeamArg}
    (simple : ∀ a ∈ items.val, SimpleLeaf a) :
    ∀ (n : Nat) {mx my mf : U32} {i : Usize} {r : U32 × U32 × U32}, items.val.length - i.val = n →
      BeamcCore.Lift.ssa.lift.max_reg_in_loop items mx my mf i = ok r →
      mx.val ≤ r.1.val ∧ r.2.1 = my ∧ r.2.2 = mf := by
  intro n
  induction n with
  | zero =>
    intro mx my mf i r hn run
    rw [BeamcCore.Lift.ssa.lift.max_reg_in_loop] at run
    split at run
    · rename_i h
      exfalso
      have : i.val < items.val.length := by simpa using h
      omega
    · obtain rfl := (Result.ok_injective run).symm
      exact ⟨le_refl _, rfl, rfl⟩
  | succ n ih =>
    intro mx my mf i r hn run
    rw [BeamcCore.Lift.ssa.lift.max_reg_in_loop] at run
    split at run
    · obtain ⟨ba, hba, run1⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨mx1, my1, mf1⟩, hm, run2⟩ := (bind_eq_ok _ _ _).mp run1
      try dsimp only at run2
      obtain ⟨i2, hi2, run3⟩ := (bind_eq_ok _ _ _).mp run2
      have i2v := BeamcProofs.Ssa.add1_ok _ _ hi2
      have mem : ba ∈ items.val := List.mem_of_getElem? (index_some hba)
      obtain ⟨h1, e1, e2⟩ := max_reg_in_leaf (simple ba mem) hm
      simp only at e1 e2
      subst e1 e2
      obtain ⟨h2, e3, e4⟩ := ih (by rw [i2v]; omega) run3
      exact ⟨le_trans h1 h2, e3, e4⟩
    · obtain rfl := (Result.ok_injective run).symm
      exact ⟨le_refl _, rfl, rfl⟩

theorem max_reg_in_simple {a : beamc_core.beam.BeamArg} {mx my mf : U32} {r : U32 × U32 × U32}
    (simple : SimpleArg a) (run : BeamcCore.Lift.ssa.lift.max_reg_in a mx my mf = ok r) :
    mx.val ≤ r.1.val ∧ r.2.1 = my ∧ r.2.2 = mf := by
  cases a with
  | List l =>
    rw [BeamcCore.Lift.ssa.lift.max_reg_in] at run
    exact max_reg_in_loop_leaf simple _ rfl run
  | _ => exact max_reg_in_leaf (by revert simple; simp [SimpleArg, SimpleLeaf]) run

theorem instruction_layout_loop_simple {ins : beamc_core.beam.BeamInstr} {mx my mf : U32} {k : Usize}
    {out : U16 × alloc.vec.Vec beamc_core.beam.BeamArg × U32 × U32 × U32}
    (simple : ∀ a ∈ ins.args.val, SimpleArg a)
    (run : FnLift.instruction_layout_loop ins mx my mf k = ok out) :
    out.1 = ins.opcode ∧ out.2.1 = ins.args ∧ mx.val ≤ out.2.2.1.val ∧ out.2.2.2.1 = my ∧
      out.2.2.2.2 = mf := by
  unfold FnLift.instruction_layout_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (s : U32 × U32 × U32 × Usize) => mx.val ≤ s.1.val ∧ s.2.1 = my ∧ s.2.2.1 = mf)
    (fun o => o.1 = ins.opcode ∧ o.2.1 = ins.args ∧ mx.val ≤ o.2.2.1.val ∧ o.2.2.2.1 = my ∧
      o.2.2.2.2 = mf)
    ?_ ?_ (mx, my, mf, k) out ⟨le_refl _, rfl, rfl⟩ run
  · rintro ⟨mx1, my1, mf1, k1⟩ next ⟨hmx, rfl, rfl⟩ step
    simp only [FnLift.instruction_layout_loop.body] at step
    split at step
    · obtain ⟨a, ha, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r1, r2, r3⟩, hr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      obtain ⟨m1, rfl, rfl⟩ := max_reg_in_simple (simple a (List.mem_of_getElem? (index_some ha))) hr
      exact ⟨le_trans hmx m1, rfl, rfl⟩
    · cases Result.ok_injective step
  · rintro ⟨mx1, my1, mf1, k1⟩ result ⟨hmx, rfl, rfl⟩ step
    simp only [FnLift.instruction_layout_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨rfl, rfl, hmx, rfl, rfl⟩

/-- The allocate opcodes, the only ones that raise the Y area directly. -/
def AllocOpcode (op : U16) : Prop :=
  op = beamc_core.beam.opcodes.OP_ALLOCATE ∨ op = beamc_core.beam.opcodes.OP_ALLOCATE_ZERO ∨
    op = beamc_core.beam.opcodes.OP_ALLOCATE_HEAP ∨ op = beamc_core.beam.opcodes.OP_ALLOCATE_HEAP_ZERO

theorem instruction_layout_simple {ins : beamc_core.beam.BeamInstr} {mx my mf : U32}
    {out : U32 × U32 × U32}
    (simple : ∀ a ∈ ins.args.val, SimpleArg a) (noAlloc : ¬ AllocOpcode ins.opcode)
    (run : FnLift.instruction_layout ins mx my mf = ok out) :
    mx.val ≤ out.1.val ∧ out.2.1 = my ∧ out.2.2 = mf ∧
      ∀ ix, BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ out.1.val := by
  unfold FnLift.instruction_layout at run
  obtain ⟨loopOut, hloop, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i, v, mx1, my1, mf1⟩ := loopOut
  obtain ⟨hi, hv, hmx, rfl, rfl⟩ := instruction_layout_loop_simple simple hloop
  simp only at hi hv run
  subst hi hv
  have eta : ({ opcode := ins.opcode, args := ins.args } : beamc_core.beam.BeamInstr) = ins := rfl
  rw [eta] at run
  obtain ⟨ix, hix, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨mx2, hmx2, run⟩ := (bind_eq_ok _ _ _).mp run
  have bounds : mx1.val ≤ mx2.val ∧ ix.val ≤ mx2.val := by
    split at hmx2
    · obtain rfl := (Result.ok_injective hmx2).symm
      exact ⟨by scalar_tac, le_refl _⟩
    · obtain rfl := (Result.ok_injective hmx2).symm
      exact ⟨le_refl _, by scalar_tac⟩
  simp only [AllocOpcode, not_or] at noAlloc
  obtain ⟨n1, n2, n3, n4⟩ := noAlloc
  simp only [n1, n2, n3, n4, ↓reduceIte] at run
  obtain rfl := (Result.ok_injective run).symm
  refine ⟨le_trans hmx bounds.1, rfl, rfl, fun ix' run' => ?_⟩
  obtain rfl := Result.ok_injective (hix.symm.trans run')
  exact bounds.2

/-- `compute_layout`'s loop over a function's code range of simple, non-allocating instructions:
it keeps the Y and F counts and raises the X count to every implicit X count in the range. -/
theorem compute_layout_loop_simple {stop start : Usize} {bm : beamc_core.beam.BeamModule}
    {mx my mf : U32} {out : U32 × U32 × U32}
    (simple : ∀ (j : Nat) ins, start.val ≤ j → j < stop.val → bm.code.val[j]? = some ins →
      (∀ a ∈ ins.args.val, SimpleArg a) ∧ ¬ AllocOpcode ins.opcode)
    (run : FnLift.compute_layout_loop stop bm mx my mf start = ok out) :
    mx.val ≤ out.1.val ∧ out.2.1 = my ∧ out.2.2 = mf ∧
      ∀ (j : Nat) ins ix, start.val ≤ j → j < stop.val → bm.code.val[j]? = some ins →
        BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ out.1.val := by
  unfold FnLift.compute_layout_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (c : U32 × U32 × U32 × Usize) => mx.val ≤ c.1.val ∧ c.2.1 = my ∧ c.2.2.1 = mf ∧
      start.val ≤ c.2.2.2.val ∧
      ∀ (j : Nat) ins ix, start.val ≤ j → j < c.2.2.2.val → bm.code.val[j]? = some ins →
        BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ c.1.val)
    (fun o => mx.val ≤ o.1.val ∧ o.2.1 = my ∧ o.2.2 = mf ∧
      ∀ (j : Nat) ins ix, start.val ≤ j → j < stop.val → bm.code.val[j]? = some ins →
        BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ o.1.val)
    ?_ ?_ (mx, my, mf, start) out ⟨le_refl _, rfl, rfl, le_refl _, by intro j _ _ lo hi; simp only at hi; omega⟩ run
  · rintro ⟨mx1, my1, mf1, k⟩ next ⟨hmx, rfl, rfl, lo, seen⟩ step
    simp only [FnLift.compute_layout_loop.body] at step
    by_cases inside : k < stop
    · simp only [inside, ↓reduceIte] at step
      have klt : k.val < stop.val := inside
      obtain ⟨bi, hbi, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨a, b, c⟩, hlay, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k2, hk2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      have atK := index_some hbi
      obtain ⟨args, noAlloc⟩ := simple k.val bi lo klt atK
      obtain ⟨m1, rfl, rfl, implicit⟩ := instruction_layout_simple args noAlloc hlay
      have k2e := UScalar.add_equiv k 1#usize
      rw [hk2] at k2e
      have k2v : k2.val = k.val + 1 := by simp at k2e; omega
      refine ⟨le_trans hmx m1, rfl, rfl, by have lo' : start.val ≤ k.val := lo; show start.val ≤ k2.val; omega, fun j ins ix lj hj atJ ixRun => ?_⟩
      have hj' : j < k2.val := hj
      by_cases here : j = k.val
      · subst here
        rw [atK] at atJ
        obtain rfl := Option.some.inj atJ
        exact implicit ix ixRun
      · exact le_trans (seen j ins ix lj (by show j < k.val; omega) atJ ixRun) m1
    · simp only [inside, ↓reduceIte] at step
      cases Result.ok_injective step
  · rintro ⟨mx1, my1, mf1, k⟩ result ⟨hmx, rfl, rfl, lo, seen⟩ step
    simp only [FnLift.compute_layout_loop.body] at step
    by_cases inside : k < stop
    · simp only [inside, ↓reduceIte] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · simp only [inside, ↓reduceIte] at step
      have kge : stop.val ≤ k.val := by
        have : ¬ k.val < stop.val := inside
        omega
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨hmx, rfl, rfl, fun j ins ix lj hj atJ ixRun =>
        seen j ins ix lj (by show j < k.val; omega) atJ ixRun⟩

/-- `compute_layout` on a function whose code range is simple and non-allocating: no Y and no F
area, and an X area at least every implicit X count in the range (up to the cap `MAX_REG + 2`). -/
theorem compute_layout_simple {self : FnLift} {input : LiftInput} {out : FnLift}
    (simple : ∀ (j : Nat) ins, self.fi.start.val ≤ j → j < self.fi.end.val → input.m.code.val[j]? = some ins →
      (∀ a ∈ ins.args.val, SimpleArg a) ∧ ¬ AllocOpcode ins.opcode)
    (run : FnLift.compute_layout self input = ok out) :
    out.lay.ny.val = 0 ∧ out.lay.nf.val = 0 ∧
      ∀ (j : Nat) ins ix, self.fi.start.val ≤ j → j < self.fi.end.val → input.m.code.val[j]? = some ins →
        BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ 1026 → ix.val ≤ out.lay.nx.val := by
  unfold FnLift.compute_layout at run
  obtain ⟨mx, -, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨mx1, my, mf⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨-, rfl, rfl, implicit⟩ := compute_layout_loop_simple simple loopRun
  try simp only at run
  obtain ⟨cap, capRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have capV : cap.val = 1026 := by
    have e := UScalar.add_equiv beamc_core.beam.MAX_REG 2#u32
    rw [capRun] at e
    simp [beamc_core.beam.MAX_REG] at e
    omega
  obtain ⟨nx, nxRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ny, nyRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have nxBound : ∀ v : Nat, v ≤ mx1.val → v ≤ 1026 → v ≤ nx.val := by
    intro v h1 h2
    split at nxRun <;> obtain rfl := (Result.ok_injective nxRun).symm <;> scalar_tac
  have nyZero : ny.val = 0 := by
    split at nyRun <;> obtain rfl := (Result.ok_injective nyRun).symm <;> scalar_tac
  split at run <;> obtain rfl := (Result.ok_injective run).symm
  · exact absurd (show (0#u32 : U32) > cap from by assumption) (by scalar_tac)
  · exact ⟨nyZero, rfl, fun j ins ix lj hj atJ ixRun small => nxBound _ (implicit j ins ix lj hj atJ ixRun) small⟩

private theorem keeps_self (state : FnLift) : LiftEmissionGrowth.Keeps (2 ^ 32) state state := by
  refine ⟨rfl, le_refl _, .refl _, ⟨fun _ id _ => ?_, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl state, List.prefix_refl _, List.prefix_refl _⟩
  have : id.val < 2 ^ 32 := by scalar_tac
  exact lt_max_of_lt_left this

/-- The register layout at a frame placement is the one `compute_layout` produced for the placed
function: the passes after it (effects, pruning, handler analysis, liveness), the `lift_all` prefix
up to the schedule start and emission up to the site all keep `lay`. -/
theorem placement_lay {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : BeamcProofs.Spec.FullMachine.Frame}
    (site : LiftMixed.FramePlacement core s t) :
    ∃ (info : BeamcCore.Opt.ssa.program.FuncInfo) (split layout : FnLift),
      split.fi = info ∧ site.lifted.ready.fi = info ∧
      FnLift.compute_layout split site.lifted.input = ok layout ∧ site.state.lay = layout.lay := by
  have siteLay : site.state.lay = site.lifted.start.lay :=
    congrArg (fun x => x.2.2.2.2.2.2) (LiftEdgeProduction.site_tables site.lifted site.emission)
  have startLay : site.lifted.start.lay = site.lifted.ready.lay :=
    congrArg (fun x => x.2.2.2.2.2.2) site.lifted.startTables
  have readyInfo := site.lifted.prepared
  obtain ⟨info, labels, split, layout, effects, pruned, handlers, _, splitRun, layoutRun, effectsRun,
    pruneRun, handlerRun, liveRun⟩ := readyInfo
  have layoutShape := LiftEmissionGrowth.Worker.compute_layout_shape split site.lifted.input _ layoutRun
  have effectsShape : effects = { layout with effs := effects.effs } := by
    unfold FnLift.compute_effects at effectsRun
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp effectsRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have pruneShape := LiftPreparedFrames.guard_pruning_frame pruneRun
  have liveShape : site.lifted.ready = { handlers with live := site.lifted.ready.live } := by
    unfold FnLift.liveness at liveRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp liveRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [← Result.ok_injective run]
  have handlersLay : handlers.lay = pruned.lay :=
    (LiftEmissionGrowth.Worker.handler_analysis pruned site.lifted.input (keeps_self pruned) _ handlerRun).1.1
  have handlersFi : handlers.fi = pruned.fi := by
    have := LiftRowsFixed.Worker.handler_analysis pruned site.lifted.input (LiftRowsFixed.Same.refl pruned) _ handlerRun
    exact this.2.2.2.2.2.1
  have splitInfo : split.fi = info := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp splitRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have readyLay : site.lifted.ready.lay = layout.lay := by
    rw [liveShape]
    change handlers.lay = layout.lay
    rw [handlersLay, pruneShape, effectsShape]
  have readyFi : site.lifted.ready.fi = info := by
    rw [liveShape]
    change handlers.fi = info
    rw [handlersFi, pruneShape, effectsShape, layoutShape]
    exact splitInfo
  exact ⟨info, split, layout, splitInfo, readyFi, layoutRun, siteLay.trans (startLay.trans readyLay)⟩

/-- A `call_ext_only` the lifter accepts reads its arity's X registers from the register file: the
(u32-truncated) arity is at most the register file width. -/
theorem call_ext_only_regs {s after : FnLift} {input : LiftInput} {idx b skip : Usize}
    {ins : beamc_core.beam.BeamInstr} {n : U64}
    (atIdx : input.m.code.val[idx.val]? = some ins) (op : ins.opcode = 78#u16)
    (first : ins.args.val[0]? = some (.Unsigned n))
    (run : FnLift.lift_instr s input idx b = ok (.Ok skip, after)) :
    (UScalar.cast .U32 n).val ≤ s.regs.val.length := by
  unfold FnLift.lift_instr at run
  obtain ⟨ins', indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, insEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
  have at' : input.m.code.val[idx.val]? = some ins' := by
    rw [insEq]; exact List.getElem?_eq_getElem inside
  obtain rfl := Option.some.inj (atIdx.symm.trans at')
  rw [op] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, callRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch,
      Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
    unfold FnLift.lift_named_call at callRun
    reduce_at callRun
    obtain ⟨ba, baRun, callRun⟩ := (bind_eq_ok _ _ _).mp callRun
    obtain ⟨_, baAt⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ baRun
    have baEq : ba = .Unsigned n := by
      have h0 : ins.args.val[0]? = some ba := by
        rw [baAt]
        simp only [BeamcProofs.Ssa.deref_val]
        exact List.getElem?_eq_getElem _
      exact Option.some.inj (h0.symm.trans first)
    subst baEq
    obtain ⟨u, uRun, callRun⟩ := (bind_eq_ok _ _ _).mp callRun
    simp only [BeamcCore.Lift.ssa.lift.uval] at uRun
    obtain rfl := Result.ok_injective uRun
    simp only [lift, bind_ok] at callRun
    obtain ⟨r2, xRun, callRun⟩ := (bind_eq_ok _ _ _).mp callRun
    cases r2 with
    | Err _ =>
      simp [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch,
        Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at callRun
    | Ok args =>
      obtain ⟨len, bound⟩ := LiftReachableFrames.collected_bindings (LiftReachableFrames.collected_args xRun)
      by_cases zero : (UScalar.cast .U32 n).val = 0
      · omega
      · obtain ⟨id, hid⟩ : ∃ id, args.val[(UScalar.cast .U32 n).val - 1]? = some id :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have hreg := bound _ id hid
        simp only [BeamcProofs.Ssa.deref_val] at hreg
        have := (List.getElem?_eq_some_iff.mp hreg).1
        omega

/-- **`CALL-ARITY-BELOW` at a placement.** A `call_ext_only` strictly inside its block, in a function
whose operands are all plain and that never allocates (`F0Only` after E1's operand narrowing), has
its arity inside the X bank: the lifter accepted it, so the arity fits the register file, and the
register file is the X bank alone (`compute_layout` leaves no Y and no F area). -/
theorem placement_call_arity {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {s t : BeamcProofs.Spec.FullMachine.Frame} (site : LiftMixed.FramePlacement core s t)
    (simple : ∀ ins ∈ site.lifted.input.m.code.val,
      (∀ a ∈ ins.args.val, SimpleArg a) ∧ ¬ AllocOpcode ins.opcode)
    {ins : beamc_core.beam.BeamInstr} {n i : U64} {stop : Usize}
    (atIns : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (op : ins.opcode.val = 78)
    (operands : ins.args.val = [.Unsigned n, .Unsigned i]) (small : n.val < 2 ^ 32)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop) :
    n.val ≤ site.state.lay.nx.val := by
  obtain ⟨skip, after, run⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have bound := call_ext_only_regs atIns (UScalar.eq_of_val_eq (by simp [op]))
    (by rw [operands]; rfl) run
  have castV : (UScalar.cast .U32 n).val = n.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt small
  obtain ⟨info, split, layout, splitFi, -, layoutRun, siteLay⟩ := placement_lay site
  obtain ⟨ny0, nf0, -⟩ := compute_layout_simple (self := split)
    (fun j ins' _ _ at' => simple ins' (List.mem_of_getElem? at')) layoutRun
  have sized := site.registerWidth.1
  rw [siteLay] at sized ⊢
  omega

/-- **`F0-NO-Y` at a placement.** In a function whose operands are all plain and that never
allocates, the placement's layout has no Y and no F area. -/
theorem placement_no_y {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {s t : BeamcProofs.Spec.FullMachine.Frame} (site : LiftMixed.FramePlacement core s t)
    (simple : ∀ ins ∈ site.lifted.input.m.code.val,
      (∀ a ∈ ins.args.val, SimpleArg a) ∧ ¬ AllocOpcode ins.opcode) :
    site.state.lay.ny.val = 0 ∧ site.state.lay.nf.val = 0 := by
  obtain ⟨info, split, layout, splitFi, -, layoutRun, siteLay⟩ := placement_lay site
  obtain ⟨ny0, nf0, -⟩ := compute_layout_simple (self := split)
    (fun j ins' _ _ at' => simple ins' (List.mem_of_getElem? at')) layoutRun
  rw [siteLay]
  exact ⟨ny0, nf0⟩

/-- F0 opcodes never allocate. -/
theorem f0_no_alloc {ins : beamc_core.beam.BeamInstr} (f0 : LiftAdmit.Admitted ins) :
    ¬ AllocOpcode ins.opcode := by
  intro alloc
  have member := f0.opcode_mem
  rcases alloc with e | e | e | e <;> rw [e] at member <;>
    simp [LiftAdmit.opcodes_eq, beamc_core.beam.opcodes.OP_ALLOCATE, beamc_core.beam.opcodes.OP_ALLOCATE_ZERO,
      beamc_core.beam.opcodes.OP_ALLOCATE_HEAP, beamc_core.beam.opcodes.OP_ALLOCATE_HEAP_ZERO] at member

/-- Under `Setting`, a placement lifts a module of the real program (`LinkedLift.origin`). -/
theorem placement_module_mem {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : BeamcProofs.Spec.FullMachine.Frame}
    (setting : Setting runtime core real lifted folded) (site : LiftMixed.FramePlacement core s t) :
    site.lifted.input.m ∈ real.beam.modules.val := by
  obtain ⟨_, _, _, _, atM, _⟩ := site.lifted.origin _ setting.prog
  exact List.mem_of_getElem? atM

/-- E1's operand conjunct: an F0 operand is a `SimpleArg`. -/
theorem f0_plain : ∀ ins, LiftAdmit.Admitted ins → ∀ a ∈ ins.args.val, SimpleArg a := by
  intro ins h a mem
  have arg := LiftAdmit.Admitted.args h a mem
  have leaf : ∀ x, LiftF0Rows.F0Leaf x → SimpleLeaf x := by
    intro x hx; cases x <;> simp_all [LiftF0Rows.F0Leaf, SimpleLeaf]
  cases a with
  | List l =>
    simp only [LiftF0Rows.F0Arg] at arg
    simp only [SimpleArg]
    exact fun x hx => leaf x (arg x hx)
  | _ => revert arg; simp [LiftF0Rows.F0Arg, LiftF0Rows.F0Leaf, SimpleArg, SimpleLeaf]

/-- The function-wide `simple` premise from `F0Only`, given that F0 operands are plain (E1's
operand conjunct of `LiftAdmit.Admitted`). -/
theorem placement_simple {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : BeamcProofs.Spec.FullMachine.Frame}
    (plain : ∀ ins, LiftAdmit.Admitted ins → ∀ a ∈ ins.args.val, SimpleArg a)
    (setting : Setting runtime core real lifted folded) (f0 : F0Only real)
    (site : LiftMixed.FramePlacement core s t) :
    ∀ ins ∈ site.lifted.input.m.code.val, (∀ a ∈ ins.args.val, SimpleArg a) ∧ ¬ AllocOpcode ins.opcode :=
  fun ins member =>
    have f0ins := f0 _ (placement_module_mem setting site) ins member
    ⟨plain ins f0ins, f0_no_alloc f0ins⟩

/-- `F0NoY`'s statement, given E1's operand conjunct. -/
theorem f0NoY_of (plain : ∀ ins, LiftAdmit.Admitted ins → ∀ a ∈ ins.args.val, SimpleArg a)
    {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (s t : BeamcProofs.Spec.FullMachine.Frame)
    (setting : Setting runtime core real lifted folded) (f0 : F0Only real)
    (site : LiftMixed.FramePlacement core s t) : site.state.lay.ny.val = 0 :=
  (placement_no_y site (placement_simple plain setting f0 site)).1

/-- `CallArityBelow`'s statement (C3 ruling 12-12 11:36), given E1's operand conjunct. -/
theorem callArityBelow_of (plain : ∀ ins, LiftAdmit.Admitted ins → ∀ a ∈ ins.args.val, SimpleArg a)
    {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (s t : BeamcProofs.Spec.FullMachine.Frame) (ins : beamc_core.beam.BeamInstr) (n i : U64) (stop : Usize)
    (setting : Setting runtime core real lifted folded) (f0 : F0Only real)
    (site : LiftMixed.FramePlacement core s t)
    (atIns : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (op : ins.opcode.val = 78)
    (operands : ins.args.val = [.Unsigned n, .Unsigned i]) (small : n.val ≤ 255)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop) :
    n.val ≤ site.state.lay.nx.val :=
  placement_call_arity site (placement_simple plain setting f0 site) atIns op operands (by omega) stopAt within

/-- `X-ARGS-BELOW` (`LiftF0Sites.XArgsBelow`), given E1's operand conjunct: the X registers a
placement's dispatch collects lie in the register file (`x_args` reads each), which is the X bank
alone (`compute_layout` leaves no Y and no F area). -/
theorem xArgsBelow_of (plain : ∀ ins, LiftAdmit.Admitted ins → ∀ a ∈ ins.args.val, SimpleArg a)
    {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (s t : BeamcProofs.Spec.FullMachine.Frame) (site : LiftMixed.FramePlacement core s t) (n : U64)
    (ids : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
    (setting : Setting runtime core real lifted folded) (f0 : F0Only real)
    (collected : BeamcCore.Lift.ssa.lift.FnLift.x_args site.state site.lifted.input (UScalar.cast .U32 n)
      site.bytecode = ok (.Ok ids))
    (small : n.val ≤ 255) : n.val ≤ site.state.lay.nx.val := by
  have castV : (UScalar.cast .U32 n).val = n.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
  have bound : (UScalar.cast .U32 n).val ≤ site.state.regs.val.length := by
    obtain ⟨len, bound⟩ := LiftReachableFrames.collected_bindings (LiftReachableFrames.collected_args collected)
    by_cases zero : (UScalar.cast .U32 n).val = 0
    · omega
    · obtain ⟨id, hid⟩ : ∃ id, ids.val[(UScalar.cast .U32 n).val - 1]? = some id :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hreg := bound _ id hid
      simp only [BeamcProofs.Ssa.deref_val] at hreg
      have := (List.getElem?_eq_some_iff.mp hreg).1
      omega
  have simple := placement_simple plain setting f0 site
  obtain ⟨info, split, layout, splitFi, -, layoutRun, siteLay⟩ := placement_lay site
  obtain ⟨ny0, nf0, -⟩ := compute_layout_simple (self := split)
    (fun j ins' _ _ at' => simple ins' (List.mem_of_getElem? at')) layoutRun
  have sized := site.registerWidth.1
  rw [siteLay] at sized ⊢
  omega

/-- **`F0-PLACED`.** Under `Setting` and `F0Only`, the bytecode instruction at any placement is
in the F0 fragment: the placement lifts a module of `real.beam` (`placement_module_mem`). -/
theorem f0Placed : F0Placed := by
  intro World runtime core _ real lifted folded s t ins setting f0 site atIns
  exact f0 _ (placement_module_mem setting site) ins (List.mem_of_getElem? atIns)

end BeamcProofs.Top.LiftHopGeneric

import BeamcProofs.Sim.BeamToSsa.LiftNarrowRowsBase

/-!
# Handler-tolerant `DirectRow` / `DirectTerm` preservation for `FnLift` helpers

With `direct_effects` (`LiftNarrowRowsBase`) and `fits`-free `Worker.exc_edge` /
`Worker.fail_edge`, every instruction helper called by `FnLift.lift_instr` (excluding
`lift_named_call` opcodes `{4,5,6,7,8,78}` and `lift_apply_or_make_fun` opcode `171`, proved in
`LiftNarrowEmit` and `LiftNarrowMakeFun`) preserves `DGood direct made` with zero `hstack = []`
and zero `admitted_not_push` / `admitted_not_handler` premise.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftNarrowRows

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa.LiftNarrowCall (DirectRow DirectTerm DirectRowsOk DGood)

namespace Worker

variable {direct made : ssa.FuncId → Nat → Prop}

private theorem map_put_instr_nd {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {fail1 : Option ssa.BlockId} {exact : Bool} {ins : ssa.SsaInstr}
    (h : ssa.lift.map_put_instr dst args fail1 exact = ok ins) : isDirectInstr ins = false := by
  unfold ssa.lift.map_put_instr ssa.lift.result_primitive at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h; rfl

private theorem bitstring_create_instr_nd {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {unit : U32} {fail1 : Option ssa.BlockId} {segs : alloc.vec.Vec ssa.BsSegment} {ins : ssa.SsaInstr}
    (h : ssa.lift.bitstring_create_instr dst args fail1 unit segs = ok ins) : isDirectInstr ins = false := by
  unfold ssa.lift.bitstring_create_instr ssa.lift.result_primitive at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h; rfl

private theorem send_instr_nd {dst to_ msg : ssa.ValId} {ins : ssa.SsaInstr}
    (h : ssa.lift.send_instr dst to_ msg = ok ins) : isDirectInstr ins = false := by
  unfold ssa.lift.send_instr at h; obtain rfl := Result.ok_injective h; rfl

private theorem bif_instr_nd {dst m f : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {fail1 : Option ssa.BlockId} {arith : Option ssa.lift.ArithmeticOp} {ins : ssa.SsaInstr}
    (h : ssa.lift.bif_instr dst m f args fail1 arith = ok ins) : isDirectInstr ins = false := by
  unfold ssa.lift.bif_instr at h
  cases arith with
  | none =>
    dsimp only at h
    obtain rfl := Result.ok_injective h; rfl
  | some op =>
    cases op <;> (
      dsimp only at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain rfl := Result.ok_injective h; rfl)

private theorem receive_peek_instr_nd {dst has_msg : ssa.ValId} {ins : ssa.SsaInstr}
    (h : ssa.lift.receive_peek_instr dst has_msg = ok ins) : isDirectInstr ins = false := by
  unfold ssa.lift.receive_peek_instr at h; obtain rfl := Result.ok_injective h; rfl

private theorem receive_wait_instr_nd {timeout : Option ssa.ValId} {timeout_bb : Option ssa.BlockId}
    {ins : ssa.SsaInstr}
    (h : ssa.lift.receive_wait_instr timeout timeout_bb = ok ins) : isDirectInstr ins = false := by
  unfold ssa.lift.receive_wait_instr at h; obtain rfl := Result.ok_injective h; rfl

private theorem get_exception_instr_nd {«class» reason stack : ssa.ValId} {ins : ssa.SsaInstr}
    (h : ssa.lift.get_exception_instr «class» reason stack = ok ins) : isDirectInstr ins = false := by
  unfold ssa.lift.get_exception_instr at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h; rfl

macro_rules
  | `(tactic| direct_side) => `(tactic| first
    | (exact directRow_of_false (map_put_instr_nd (by assumption)))
    | (exact directRow_of_false (bitstring_create_instr_nd (by assumption)))
    | (exact directRow_of_false (send_instr_nd (by assumption)))
    | (exact directRow_of_false (bif_instr_nd (by assumption)))
    | (exact directRow_of_false (receive_peek_instr_nd (by assumption)))
    | (exact directRow_of_false (receive_wait_instr_nd (by assumption)))
    | (exact directRow_of_false (get_exception_instr_nd (by assumption))))

theorem apply_hstack (self : FnLift) (input : LiftInput) (idx : Usize) :
    Holds direct made (FnLift.apply_hstack self input idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  intro okS out run
  unfold FnLift.apply_hstack at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨fits, st1⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases fits
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, eq⟩ := Prod.mk.inj (Result.ok_injective run)
    rw [← eq]
    exact okS
  · obtain ⟨_, eq⟩ := Prod.mk.inj (Result.ok_injective run)
    rw [← eq]
    exact okS

theorem raise_error (self : FnLift) (input : LiftInput) (reason : ssa.ValId) («at» : Usize) :
    Holds direct made (FnLift.raise_error self input reason «at») (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.raise_error
  direct_effects

theorem raise_tagged (self : FnLift) (input : LiftInput) (tag_atom : U32) (a : beam.BeamArg) («at» : Usize) :
    Holds direct made (FnLift.raise_tagged self input tag_atom a «at») (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.raise_tagged
  direct_effects

theorem lift_exception (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Holds direct made (FnLift.lift_exception self input a op idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  intro okS out run
  have hclear : ∀ {o : Option U32} {s1 : FnLift},
      (match o with
      | none => ok self
      | some r => do
        let i ← lift (UScalar.cast .Usize r)
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option ssa.ValId)) self.regs i
        let v := index_mut_back none
        ok { self with regs := v }) = ok s1 →
      DGood direct made s1 := by
    intro o s1 h
    cases o with
    | none => obtain rfl := Result.ok_injective h; exact okS
    | some _ =>
      simp only [lift, bind_ok] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain rfl := Result.ok_injective h
      exact okS
  have happly : ∀ {o : Option U32},
      Holds direct made (do
        let s1 ← match o with
          | none => ok self
          | some r => do
            let i ← lift (UScalar.cast .Usize r)
            let (_, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (Option ssa.ValId)) self.regs i
            let v := index_mut_back none
            ok { self with regs := v }
        let (r, s2) ← FnLift.apply_hstack s1 input idx
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok (), s2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame CompileError) residual
          ok (r1, s2)) (fun out => DGood direct made out.2) (DGood direct made self) := by
    intro o okS' out' h
    obtain ⟨s1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
    have ok1 := hclear hs1
    obtain ⟨⟨r, s2⟩, hap, h⟩ := (bind_eq_ok _ _ _).mp h
    have ok2 := apply_hstack s1 input idx ok1 _ hap
    obtain ⟨cf, cfRun, h⟩ := (bind_eq_ok _ _ _).mp h
    cases r with
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      obtain ⟨_, eq⟩ := Prod.mk.inj (Result.ok_injective h)
      rw [← eq]; exact ok2
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, eq⟩ := Prod.mk.inj (Result.ok_injective h)
      rw [← eq]; exact ok2
  have hwrap : Holds direct made (FnLift.lift_exception self input a op idx)
      (fun out => DGood direct made out.2) (DGood direct made self) := by
    intro okS' out' h
    unfold FnLift.lift_exception at h
    have hclear_blocks : ∀ {o : Option U32} {s1 : FnLift},
        (match o with
         | none => ok self
         | some r => do
           let i ← lift (UScalar.cast UScalarTy.Usize r)
           let (_, index_mut_back) ← alloc.vec.Vec.index_mut
             (core.slice.index.SliceIndexUsizeSlice (Option ssa.ValId)) self.regs i
           ok { self with regs := index_mut_back none }) = ok s1 →
        s1.blocks = self.blocks := by
      intro o s1 hc
      cases o with
      | none => exact congrArg FnLift.blocks (Result.ok_injective hc).symm
      | some r =>
        obtain ⟨_, _, hc⟩ := (bind_eq_ok _ _ _).mp hc
        obtain ⟨⟨_, _⟩, _, hc⟩ := (bind_eq_ok _ _ _).mp hc
        exact (congrArg FnLift.blocks (Result.ok_injective hc)).symm
    have hrec : Holds direct made (FnLift.lift_exception self input a op idx)
        (fun out => DGood direct made out.2) (DGood direct made self) := by
      unfold FnLift.lift_exception
      direct_effects
      all_goals (
        apply holds_ok; intro _
        have hblk := hclear_blocks (by assumption)
        have hres : ∃ (r : core.result.Result Unit CompileError) (s2 : FnLift), _ = ok (r, s2) :=
          ⟨_, _, by assumption⟩
        rcases hres with ⟨r, s2, hr⟩
        have ok2 : DGood direct made s2 := apply_hstack _ input idx
          (show DirectRowsOk direct made _ by rw [hblk]; exact okS') (r, s2) hr
        first
        | exact ok2
        | (have heq : (r, s2) = (_, _) := Result.ok_injective (by
             simp only [hr] at *
             assumption)
           exact (congrArg Prod.snd heq) ▸ ok2)
        | (have heq : (r, s2) = (_, _) := Result.ok_injective (by
             simp only [hr] at *
             assumption)
           obtain ⟨_, h2⟩ := Prod.mk.inj heq
           rw [h2] at ok2
           have ok3 := Worker.new_val _ _ ok2 _ (by assumption)
           have ok4 := Worker.new_val _ _ ok3 _ (by assumption)
           have ok5 := Worker.new_val _ _ ok4 _ (by assumption)
           have ok6 := Worker.emit _ _ (directRow_of_false (get_exception_instr_nd (by assumption))) ok5 _ (by assumption)
           have h7 : ∃ s7 : FnLift, FnLift.clobber_x _ = ok s7 := ⟨_, by assumption⟩
           rcases h7 with ⟨s7, h7⟩
           have hcl := Worker.clobber_x _ ok6 s7 h7
           have hEq : s7 = _ := Result.ok_injective (by simp only [h7] at *; assumption)
           rw [hEq] at hcl; exact hcl))
    exact hrec okS' out' h
  exact hwrap okS out run

theorem lift_stack (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Holds direct made (FnLift.lift_stack self input a op idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_stack
  direct_effects

theorem lift_nif_start (self : FnLift) (input : LiftInput) (idx : Usize) :
    Holds direct made (FnLift.lift_nif_start self input idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_nif_start
  direct_effects

theorem lift_metadata (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Holds direct made (FnLift.lift_metadata self input a op idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_metadata
  direct_effects

theorem read_f (self : FnLift) (input : LiftInput) (a : beam.BeamArg) («at» : Usize) :
    Holds direct made (FnLift.read_f self input a «at») (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.read_f
  direct_effects

theorem lift_float (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Holds direct made (FnLift.lift_float self input a op idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_float
  direct_effects

theorem lift_data (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Holds direct made (FnLift.lift_data self input a op idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_data
  direct_effects

theorem lift_bs_segment (self : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) (k : Usize)
    (args : alloc.vec.Vec ssa.ValId) (idx : Usize) :
    Holds direct made (FnLift.lift_bs_segment self input l k args idx) (fun out => DGood direct made out.2.1)
      (DGood direct made self) := by
  unfold FnLift.lift_bs_segment
  direct_effects

theorem lift_bs_segments_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize)
    (self : FnLift) (segments : alloc.vec.Vec ssa.BsSegment) (args : alloc.vec.Vec ssa.ValId) (k : Usize) :
    Holds direct made (FnLift.lift_bs_segments_loop.body s a bm mc s1 entries idx self segments args k)
      (flowGood (fun cursor => DGood direct made cursor.1) (fun out => DGood direct made out.2))
      (DGood direct made self) := by
  unfold FnLift.lift_bs_segments_loop.body
  direct_effects

theorem lift_bs_segments_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (idx : Usize) (segments : alloc.vec.Vec ssa.BsSegment) (args : alloc.vec.Vec ssa.ValId) (k : Usize) :
    Holds direct made (FnLift.lift_bs_segments_loop self s a bm mc s1 entries idx segments args k)
      (fun out => DGood direct made out.2) (DGood direct made self) := by
  unfold FnLift.lift_bs_segments_loop
  refine holds_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec ssa.BsSegment) × (alloc.vec.Vec
    ssa.ValId) × Usize) => DGood direct made cursor.1) ?_
  rintro ⟨x0, x1, x2, x3⟩
  exact lift_bs_segments_loop.body s a bm mc s1 entries idx x0 x1 x2 x3

theorem lift_bs_segments (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg) (idx : Usize) :
    Holds direct made (FnLift.lift_bs_segments self input entries idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_bs_segments
  direct_effects

theorem lift_bs_create (self : FnLift) (input : LiftInput) (idx : Usize) :
    Holds direct made (FnLift.lift_bs_create self input idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_bs_create
  direct_effects

theorem lift_bs_match_command (self : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) (k : Usize)
    (ctx_v : ssa.ValId) (fail_lab : U32) (idx : Usize) :
    Holds direct made (FnLift.lift_bs_match_command self input l k ctx_v fail_lab idx)
      (fun out => DGood direct made out.2) (DGood direct made self) := by
  unfold FnLift.lift_bs_match_command
  direct_effects

theorem lift_bs_match_loop.body (s : Slice String) (a : Array U32 7#usize) (s1 : String)
    (v : alloc.vec.Vec String) (v1 : alloc.vec.Vec beam.ExportEntry) (v2 : alloc.vec.Vec beam.ImportEntry)
    (v3 : alloc.vec.Vec beam.FunEntry) (v4 : alloc.vec.Vec (alloc.vec.Vec U8))
    (v5 : alloc.vec.Vec beam.NativeRecordDef) (v6 : alloc.vec.Vec beam.LineEntry)
    (v7 : alloc.vec.Vec U8) (v8 : alloc.vec.Vec beam.BeamInstr) (i : U32) (i1 : U32) (i2 : U32)
    (v9 : alloc.vec.Vec beam.ExportEntry) (v10 : alloc.vec.Vec U8) (v11 : alloc.vec.Vec String)
    (v12 : alloc.vec.Vec U8) (v13 : alloc.vec.Vec U8) (v14 : alloc.vec.Vec U8)
    (o : Option (U32 × U32)) (v15 : alloc.vec.Vec (U32 × U32)) (i3 : U32) (mc : ssa.program.ModCtx)
    (s2 : Slice ssa.LitNode) (idx : Usize) (fail_lab : U32) (ctx_v : ssa.ValId) (l : Slice beam.BeamArg)
    (self : FnLift) (k : Usize) :
    Holds direct made (FnLift.lift_bs_match_loop.body s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13
      v14 o v15 i3 mc s2 idx fail_lab ctx_v l self k)
      (flowGood (fun cursor => DGood direct made cursor.1) (fun out => DGood direct made out.2))
      (DGood direct made self) := by
  unfold FnLift.lift_bs_match_loop.body
  direct_effects

theorem lift_bs_match_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (s1 : String)
    (v : alloc.vec.Vec String) (v1 : alloc.vec.Vec beam.ExportEntry) (v2 : alloc.vec.Vec beam.ImportEntry)
    (v3 : alloc.vec.Vec beam.FunEntry) (v4 : alloc.vec.Vec (alloc.vec.Vec U8))
    (v5 : alloc.vec.Vec beam.NativeRecordDef) (v6 : alloc.vec.Vec beam.LineEntry)
    (v7 : alloc.vec.Vec U8) (v8 : alloc.vec.Vec beam.BeamInstr) (i : U32) (i1 : U32) (i2 : U32)
    (v9 : alloc.vec.Vec beam.ExportEntry) (v10 : alloc.vec.Vec U8) (v11 : alloc.vec.Vec String)
    (v12 : alloc.vec.Vec U8) (v13 : alloc.vec.Vec U8) (v14 : alloc.vec.Vec U8)
    (o : Option (U32 × U32)) (v15 : alloc.vec.Vec (U32 × U32)) (i3 : U32) (mc : ssa.program.ModCtx)
    (s2 : Slice ssa.LitNode) (idx : Usize) (fail_lab : U32) (ctx_v : ssa.ValId) (l : Slice beam.BeamArg)
    (k : Usize) :
    Holds direct made (FnLift.lift_bs_match_loop self s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13
      v14 o v15 i3 mc s2 idx fail_lab ctx_v l k)
      (fun out => DGood direct made out.2) (DGood direct made self) := by
  unfold FnLift.lift_bs_match_loop
  refine holds_loop (cursor := fun (cursor : FnLift × Usize) => DGood direct made cursor.1) ?_
  rintro ⟨x0, x1⟩
  exact lift_bs_match_loop.body s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13 v14 o v15 i3 mc s2
    idx fail_lab ctx_v l x0 x1

theorem lift_bs_match (self : FnLift) (input : LiftInput) (idx : Usize) :
    Holds direct made (FnLift.lift_bs_match self input idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_bs_match
  direct_effects

theorem lift_bs_get_binary_all (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    Holds direct made (FnLift.lift_bs_get_binary_all self input a idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_bs_get_binary_all
  direct_effects

theorem lift_bitstring (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Holds direct made (FnLift.lift_bitstring self input a op idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_bitstring
  direct_effects

theorem lift_fun_call (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize)
    (b : Usize) :
    Holds direct made (FnLift.lift_fun_call self input a op idx b) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_fun_call
  direct_effects
  all_goals first
    | (apply holds_ok; intro _; assumption)
    | (apply holds_ok; intro _;
       exact Finish.finish_tail_call_nondirect _ _ (.Closure _) _ (by intro _ h; cases h) (by dsimp only [DGood] at *; assumption) _ (by assumption))

theorem lift_select_comparison (self : FnLift) (input : LiftInput) (value : ssa.ValId) (key : beam.BeamArg)
    (target : beam.BeamArg) (idx : Usize) :
    Holds direct made (FnLift.lift_select_comparison self input value key target idx)
      (fun out => DGood direct made out.2) (DGood direct made self) := by
  unfold FnLift.lift_select_comparison
  direct_effects

theorem lift_select_fallback_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (value : ssa.ValId) (entries : Slice beam.BeamArg)
    (idx : Usize) (self : FnLift) (k : Usize) :
    Holds direct made (FnLift.lift_select_fallback_loop.body s a bm mc s1 value entries idx self k)
      (flowGood (fun cursor => DGood direct made cursor.1) (fun out => DGood direct made out.2))
      (DGood direct made self) := by
  unfold FnLift.lift_select_fallback_loop.body
  direct_effects

theorem lift_select_fallback_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (value : ssa.ValId)
    (entries : Slice beam.BeamArg) (idx : Usize) (k : Usize) :
    Holds direct made (FnLift.lift_select_fallback_loop self s a bm mc s1 value entries idx k)
      (fun out => DGood direct made out.2) (DGood direct made self) := by
  unfold FnLift.lift_select_fallback_loop
  refine holds_loop (cursor := fun (cursor : FnLift × Usize) => DGood direct made cursor.1) ?_
  rintro ⟨x0, x1⟩
  exact lift_select_fallback_loop.body s a bm mc s1 value entries idx x0 x1

theorem lift_select_fallback (self : FnLift) (input : LiftInput) (value : ssa.ValId)
    (entries : Slice beam.BeamArg) (idx : Usize) :
    Holds direct made (FnLift.lift_select_fallback self input value entries idx)
      (fun out => DGood direct made out.2) (DGood direct made self) := by
  unfold FnLift.lift_select_fallback
  direct_effects

theorem lift_select (self : FnLift) (input : LiftInput) (idx : Usize) :
    Holds direct made (FnLift.lift_select self input idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_select
  direct_effects

theorem lift_guard (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Holds direct made (FnLift.lift_guard self input a op idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_guard
  direct_effects

theorem read_map_keys_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize)
    (self : FnLift) (keys : alloc.vec.Vec ssa.ValId) (dsts : alloc.vec.Vec ssa.ValId) (k : Usize) :
    Holds direct made (FnLift.read_map_keys_loop.body s a bm mc s1 entries idx self keys dsts k)
      (flowGood (fun cursor => DGood direct made cursor.1) (fun out => DGood direct made out.2.1))
      (DGood direct made self) := by
  unfold FnLift.read_map_keys_loop.body
  direct_effects

theorem read_map_keys_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (keys : alloc.vec.Vec ssa.ValId) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) (k : Usize) :
    Holds direct made (FnLift.read_map_keys_loop self s a bm mc s1 entries keys dsts idx k)
      (fun out => DGood direct made out.2.1) (DGood direct made self) := by
  unfold FnLift.read_map_keys_loop
  refine holds_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec ssa.ValId) × (alloc.vec.Vec
    ssa.ValId) × Usize) => DGood direct made cursor.1) ?_
  rintro ⟨x0, x1, x2, x3⟩
  exact read_map_keys_loop.body s a bm mc s1 entries idx x0 x1 x2 x3

theorem read_map_keys (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (keys : alloc.vec.Vec ssa.ValId) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) :
    Holds direct made (FnLift.read_map_keys self input entries keys dsts idx)
      (fun out => DGood direct made out.2.1) (DGood direct made self) := by
  unfold FnLift.read_map_keys
  direct_effects

theorem write_element_dsts_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (dsts : Slice ssa.ValId) (idx : Usize) (self : FnLift) (k : Usize) :
    Holds direct made (FnLift.write_element_dsts_loop.body s a bm mc s1 entries dsts idx self k)
      (flowGood (fun cursor => DGood direct made cursor.1) (fun out => DGood direct made out.2))
      (DGood direct made self) := by
  unfold FnLift.write_element_dsts_loop.body
  direct_effects

theorem write_element_dsts_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (dsts : Slice ssa.ValId) (idx : Usize) (k : Usize) :
    Holds direct made (FnLift.write_element_dsts_loop self s a bm mc s1 entries dsts idx k)
      (fun out => DGood direct made out.2) (DGood direct made self) := by
  unfold FnLift.write_element_dsts_loop
  refine holds_loop (cursor := fun (cursor : FnLift × Usize) => DGood direct made cursor.1) ?_
  rintro ⟨x0, x1⟩
  exact write_element_dsts_loop.body s a bm mc s1 entries dsts idx x0 x1

theorem write_element_dsts (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (dsts : Slice ssa.ValId) (idx : Usize) :
    Holds direct made (FnLift.write_element_dsts self input entries dsts idx)
      (fun out => DGood direct made out.2) (DGood direct made self) := by
  unfold FnLift.write_element_dsts
  direct_effects

theorem lift_get_map_elements (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    Holds direct made (FnLift.lift_get_map_elements self input a idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_get_map_elements
  direct_effects

theorem read_record_keys_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize)
    (self : FnLift) (keys : alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (k : Usize) :
    Holds direct made (FnLift.read_record_keys_loop.body s a bm mc s1 entries idx self keys dsts k)
      (flowGood (fun cursor => DGood direct made cursor.1) (fun out => DGood direct made out.2.1))
      (DGood direct made self) := by
  unfold FnLift.read_record_keys_loop.body
  direct_effects

theorem read_record_keys_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (keys : alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) (k : Usize) :
    Holds direct made (FnLift.read_record_keys_loop self s a bm mc s1 entries keys dsts idx k)
      (fun out => DGood direct made out.2.1) (DGood direct made self) := by
  unfold FnLift.read_record_keys_loop
  refine holds_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec U32) × (alloc.vec.Vec ssa.ValId)
    × Usize) => DGood direct made cursor.1) ?_
  rintro ⟨x0, x1, x2, x3⟩
  exact read_record_keys_loop.body s a bm mc s1 entries idx x0 x1 x2 x3

theorem read_record_keys (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (keys : alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) :
    Holds direct made (FnLift.read_record_keys self input entries keys dsts idx)
      (fun out => DGood direct made out.2.1) (DGood direct made self) := by
  unfold FnLift.read_record_keys
  direct_effects

theorem lift_get_record_elements (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    Holds direct made (FnLift.lift_get_record_elements self input a idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_get_record_elements
  direct_effects

theorem read_record_fields_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (size : Option U32)
    (idx : Usize) (self : FnLift) (args : alloc.vec.Vec ssa.ValId) (keys : alloc.vec.Vec U32) (k : Usize) :
    Holds direct made (FnLift.read_record_fields_loop.body s a bm mc s1 entries size idx self args keys k)
      (flowGood (fun cursor => DGood direct made cursor.1) (fun out => DGood direct made out.2.1))
      (DGood direct made self) := by
  unfold FnLift.read_record_fields_loop.body
  direct_effects

theorem read_record_fields_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (size : Option U32) (args : alloc.vec.Vec ssa.ValId) (idx : Usize) (keys : alloc.vec.Vec U32) (k : Usize) :
    Holds direct made (FnLift.read_record_fields_loop self s a bm mc s1 entries size args idx keys k)
      (fun out => DGood direct made out.2.1) (DGood direct made self) := by
  unfold FnLift.read_record_fields_loop
  refine holds_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec ssa.ValId) × (alloc.vec.Vec U32)
    × Usize) => DGood direct made cursor.1) ?_
  rintro ⟨x0, x1, x2, x3⟩
  exact read_record_fields_loop.body s a bm mc s1 entries size idx x0 x1 x2 x3

theorem read_record_fields (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (size : Option U32) (args : alloc.vec.Vec ssa.ValId) (idx : Usize) :
    Holds direct made (FnLift.read_record_fields self input entries size args idx)
      (fun out => DGood direct made out.2.1) (DGood direct made self) := by
  unfold FnLift.read_record_fields
  direct_effects

theorem lift_put_record (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    Holds direct made (FnLift.lift_put_record self input a idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_put_record
  direct_effects

theorem lift_update_record (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    Holds direct made (FnLift.lift_update_record self input a idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_update_record
  direct_effects

theorem lift_map_or_record (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Holds direct made (FnLift.lift_map_or_record self input a op idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_map_or_record
  direct_effects

theorem call_target (self : FnLift) (callee : ssa.program.Callee) :
    Holds direct made (FnLift.call_target self callee) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.call_target
  direct_effects

private theorem bif_arith_fst {s : FnLift} {input : LiftInput} {m f : U32}
    {res : FnLift × Option ssa.lift.ArithmeticOp}
    (h : (do
      let i1 ← input.extra.index_usize ssa.program.XA_ERLANG
      if m = i1 then do
        let s1 ← input.atoms.index_usize (UScalar.cast UScalarTy.Usize f)
        let «name» ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s1
        let b1 ← Str.Insts.CoreCmpPartialEqStr.eq «name» (toStr "+")
        if b1 = true then ok (s, some ssa.lift.ArithmeticOp.Add)
        else do
          let b2 ← Str.Insts.CoreCmpPartialEqStr.eq «name» (toStr "-")
          if b2 = true then ok (s, some ssa.lift.ArithmeticOp.Sub)
          else do
            let b3 ← Str.Insts.CoreCmpPartialEqStr.eq «name» (toStr "*")
            let o ← if b3 = true then ok (some ssa.lift.ArithmeticOp.Mul) else ok none
            ok (s, o)
      else ok (s, none)) = ok res) : res.1 = s := by
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · exact congrArg Prod.fst (Result.ok_injective h).symm
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · exact congrArg Prod.fst (Result.ok_injective h).symm
      · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        exact congrArg Prod.fst (Result.ok_injective h).symm
  · exact congrArg Prod.fst (Result.ok_injective h).symm

theorem lift_bif (self : FnLift) (input : LiftInput) (fail1 : beam.BeamArg) («bif» : beam.BeamArg)
    (args_a : Slice beam.BeamArg) (dst : beam.BeamArg) («at» : Usize) :
    Holds direct made (FnLift.lift_bif self input fail1 «bif» args_a dst «at»)
      (fun out => DGood direct made out.2) (DGood direct made self) := by
  unfold FnLift.lift_bif
  direct_effects
  all_goals (
    have hfst : _ = _ := bif_arith_fst (by assumption)
    dsimp only at hfst
    subst hfst
    refine holds_mono (Worker.write _ _ _ _ _) (fun h => ?_)
    exact Worker.emit _ _ (directRow_of_false (bif_instr_nd (by assumption))) h _ (by assumption))

private theorem emit_send_none {s s' : FnLift} {d to_ msg : ssa.ValId}
    (h : (do let si ← ssa.lift.send_instr d to_ msg; s.emit si) = ok s')
    (okS : DGood direct made s) : DGood direct made s' := by
  obtain ⟨si, hsi, he⟩ := (bind_eq_ok _ _ _).mp h
  exact Worker.emit s si (directRow_of_false (send_instr_nd hsi)) okS s' he

private theorem emit_send_some {s s' : FnLift} {input : LiftInput} {d to_ msg : ssa.ValId}
    {exc : Option ssa.BlockId}
    (h : (do
      let mod_atom ← Array.index_usize input.extra ssa.program.XA_ERLANG
      let fun_atom ← Array.index_usize input.extra ssa.program.XA_SEND
      s.emit (ssa.SsaInstr.CallBif d mod_atom fun_atom
        (alloc.slice.Slice.into_vec (Array.make 2#usize [to_, msg]).to_slice) exc)) = ok s')
    (okS : DGood direct made s) : DGood direct made s' := by
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  exact Worker.emit s _ (directRow_of_false (by rfl)) okS s' h

theorem lift_receive (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Holds direct made (FnLift.lift_receive self input a op idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_receive
  direct_effects
  · apply holds_ok; intro h
    have h3 := emit_send_none (by assumption) h
    have h4 : ∃ s : FnLift, FnLift.clobber_x _ = ok s := ⟨_, by assumption⟩
    rcases h4 with ⟨s, hs⟩
    have hcl := Worker.clobber_x _ h3 s hs
    have hEq : s = _ := Result.ok_injective (by simp only [hs] at *; assumption)
    rw [hEq] at hcl; exact hcl
  · apply holds_ok; intro h
    have h3 := emit_send_some (by assumption) h
    have h4 : ∃ s : FnLift, FnLift.clobber_x _ = ok s := ⟨_, by assumption⟩
    rcases h4 with ⟨s, hs⟩
    have hcl := Worker.clobber_x _ h3 s hs
    have hEq : s = _ := Result.ok_injective (by simp only [hs] at *; assumption)
    rw [hEq] at hcl; exact hcl

theorem lift_runtime (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Holds direct made (FnLift.lift_runtime self input a op idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_runtime
  direct_effects

end Worker

end BeamcProofs.Sim.BeamToSsa.LiftNarrowRows

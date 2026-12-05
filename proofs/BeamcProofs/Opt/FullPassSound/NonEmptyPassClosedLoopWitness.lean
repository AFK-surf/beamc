import BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTraceWitness
import BeamcProofs.Opt.FullPassSound.ExtractedCorePassesFullTrace
import BeamcProofs.Opt.FullPassSound.ExtractedEscapeSroaBsmFullTrace

/-! # Real Extracted Pass Evaluation × Non-Empty 1-Function Exported Program Closed-Loop Witnesses

Purely symbolic (**zero-`cbv`**, **zero-`*Cbv`-dependency**) end-to-end
closed-loop witnesses running real Aeneas-extracted production passes directly
on the concrete non-empty 1-function, 1-export program `witnessConst42Prog`
(`m:f/0` returning `42`), lowering through the real `CoreToFullSsa.program`
bridge (not a constant map), applying the extracted `FullTraceRefines` theorems
(with zero `.missing` halting base cases), and transferring the real target
exported-call observable trace `[Event.evReturn (.int 42)]` back to the source
program:

1. **`opt.tco.tco`** (`witnessConst42_tco_run`,
   `witnessConst42_tco_fullTrace_closed_loop`):
   - evaluates `BeamcCore.Opt.opt.tco.tco witnessConst42Prog 0#usize fx =
     ok (0#u32, witnessConst42Prog, fx)` for any `fx : opt.facts.Facts`;
   - applies `extracted_tco_fullTraceRefines` (discharging the unreachable
     `TcoOutput` branch via `prepend_entry_layout` block-count contradiction)
     on the real `CoreToFullSsa.program` image and transfers the observable
     trace `[Event.evReturn (.int 42)]` back to the source program.
2. **`opt.escape.apply_with_live`** (`witnessConst42_escape_apply_with_live_run`,
   `witnessConst42_escape_fullTrace_closed_loop`):
   - evaluates `BeamcCore.Opt.opt.escape.apply_with_live witnessConst42Prog fx
     emptyHints emptyClaims emptyLive = ok (st, witnessConst42Prog)` for any
     `fx : opt.facts.Facts`;
   - applies `extracted_escape_apply_with_live_fullTraceRefines` on the real
     `CoreToFullSsa.program` image and transfers the observable trace
     `[Event.evReturn (.int 42)]` back to the source program.
-/

namespace BeamcProofs.Opt.FullPassSound.NonEmptyPassClosedLoopWitness

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open Spec FullMachine FullSsa Opt.Extracted Opt.Extracted.ProgramSimulation
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTraceWitness
open BeamcProofs.Opt.FullPassSound.ExtractedCorePassesFullTrace
open BeamcProofs.Opt.FullPassSound.ExtractedEscapeSroaBsmFullTrace

/-! ## Section 1: Pure-Symbolic Real `opt.tco.tco` Evaluation & Closed Loop on `witnessConst42Prog` -/

private theorem usize_zero_add_one : (0#usize + 1#usize : Aeneas.Std.Result Usize) = ok 1#usize := by
  have h := UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac)
  cases hadd : (0#usize + 1#usize : Aeneas.Std.Result Usize) with
  | ret r =>
    rw [hadd] at h
    have hv : r.val = (0#usize).val + (1#usize).val := (Aeneas.Std.WP.spec_ok r).mp h
    exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))
  | vis e f =>
    rw [hadd] at h
    exact ((Aeneas.Std.WP.spec_vis e f).mp h).elim
  | div =>
    rw [hadd] at h
    exact (Aeneas.Std.WP.spec_div.mp h).elim

private theorem w42_fns_len : alloc.vec.Vec.len witnessConst42Prog.functions = 1#usize := rfl

private theorem w42_fn0 :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
      witnessConst42Prog.functions 0#usize = ok witnessConst42Fn := rfl

private theorem w42_blocks_len : alloc.vec.Vec.len witnessConst42Fn.blocks = 1#usize := rfl

private theorem w42_blk0 :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      witnessConst42Fn.blocks 0#usize = ok witnessConst42Block := rfl

private theorem w42_instrs_len : alloc.vec.Vec.len witnessConst42Block.instrs = 1#usize := rfl

private theorem w42_instr0 :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
      witnessConst42Block.instrs 0#usize = ok (.ConstSmall 0#u32 42#i64) := rfl

private theorem witnessConst42_is_nif_stub :
    opt.callgraph.is_nif_stub witnessConst42Fn = ok false := by
  have hinner : opt.callgraph.is_nif_stub_loop0_loop0 witnessConst42Fn.blocks false 0#usize 0#usize =
      ok false := by
    unfold opt.callgraph.is_nif_stub_loop0_loop0
    rw [loop.eq_1]
    simp only [opt.callgraph.is_nif_stub_loop0_loop0.body, w42_blk0, w42_instrs_len,
      w42_instr0, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
      usize_zero_add_one, bind_ok]
    rw [loop.eq_1]
    simp only [UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  unfold opt.callgraph.is_nif_stub opt.callgraph.is_nif_stub_loop0
  rw [loop.eq_1]
  simp only [opt.callgraph.is_nif_stub_loop0.body, w42_blocks_len,
    UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
    hinner, usize_zero_add_one, bind_ok]
  rw [loop.eq_1]
  simp only [UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]

/-- Purely symbolic (0 `cbv`) evaluation of the real Aeneas-extracted
`BeamcCore.Opt.opt.tco.tco` on the non-empty 1-function, 1-export program
`witnessConst42Prog` for any `fx : opt.facts.Facts`. -/
theorem witnessConst42_tco_run (fx : opt.facts.Facts) :
    opt.tco.tco witnessConst42Prog 0#usize fx = ok (0#u32, witnessConst42Prog, fx) := by
  have hloop0 : opt.tco.tco_loop0 witnessConst42Prog.functions 0#usize witnessConst42Fn.id false 0#usize =
      ok false := by
    unfold opt.tco.tco_loop0
    rw [loop.eq_1]
    simp only [opt.tco.tco_loop0.body, w42_fn0, w42_blocks_len, w42_blk0,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
      witnessConst42Block, opt.tco.is_self_tail, Bool.false_or, usize_zero_add_one, bind_ok]
    rw [loop.eq_1]
    simp only [UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  unfold opt.tco.tco
  rw [w42_fn0, bind_ok, witnessConst42_is_nif_stub, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, hloop0, bind_ok]

private theorem witnessConst42_tcoOutput_impossible :
    IsEmpty (Opt.Extracted.TcoOutput witnessConst42Prog witnessConst42Prog 0#usize) := by
  refine ⟨fun output => ?_⟩
  have hOrig : output.original = witnessConst42Fn := by
    have h := output.sourceFn
    change some witnessConst42Fn = some output.original at h
    exact (Option.some.inj h).symm
  have hRew : output.rewritten = witnessConst42Fn := by
    have h := output.targetFn
    change some witnessConst42Fn = some output.rewritten at h
    exact (Option.some.inj h).symm
  have hAllocLen : output.allocated.blocks.val.length = 1 := by
    rw [output.allocatedBlocks, hOrig]; rfl
  have hLay := Opt.Extracted.prepend_entry_layout
    (hf := by rw [hAllocLen]; scalar_tac) output.relocation
  have hSome1 : (output.relocated.blocks.val[1]?).map (·.params) =
      some witnessConst42Block.params := by
    have h := hLay.2.2
    rw [hLay.1, hAllocLen] at h
    rw [h, output.allocatedBlocks, hOrig]
    rfl
  have hLt : 1 < output.relocated.blocks.val.length := by
    cases hget : output.relocated.blocks.val[1]? with
    | none => simp [hget] at hSome1
    | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
  have hRewLen : output.rewritten.blocks.val.length = 1 := by rw [hRew]; rfl
  have hCount := output.blockCount
  omega

/-- **End-to-end non-empty 1-function, 1-export closed-loop witness for real `opt.tco.tco`**:
1. Runs real `opt.tco.tco witnessConst42Prog 0#usize fx = ok (0#u32, witnessConst42Prog, fx)`
   purely symbolically (0 `cbv`);
2. Lowers through real `CoreToFullSsa.program` (not a constant map) to `full`;
3. Resolves real exported call `witnessConst42Call` (`m:f/0` → `some ⟨0, 0⟩`);
4. Applies `extracted_tco_fullTraceRefines` (zero `.missing` halting base cases) to
   obtain `FullTraceRefines runtime full full s0 s0`;
5. Executes the target at `s0` to `[Event.evReturn (.int 42)]` and transfers that
   observable trace back to the source via `hft.finite`. -/
theorem witnessConst42_tco_fullTrace_closed_loop
    {World : Type} (runtime : Runtime World) (process : Process World) (fx : opt.facts.Facts) :
    ∃ (q : ssa.SsaProgram) (source target : Program),
      opt.tco.tco witnessConst42Prog 0#usize fx = ok (0#u32, q, fx) ∧
      CoreToFullSsa.program witnessConst42Prog witnessEmptyExports = some source ∧
      CoreToFullSsa.program q witnessEmptyExports = some target ∧
      witnessConst42Call.ValidFor target ∧
      witnessConst42Call.entry target = some ⟨0, 0⟩ ∧
      FullTraceRefines runtime source target
        (State.initial ⟨0, 0⟩ process witnessConst42Call.args)
        (State.initial ⟨0, 0⟩ process witnessConst42Call.args) ∧
      executionTraces runtime target
        (State.initial ⟨0, 0⟩ process witnessConst42Call.args)
        [Event.evReturn (.int 42)] ∧
      observableTraces
        (executionTraces runtime source (State.initial ⟨0, 0⟩ process witnessConst42Call.args))
        [Event.evReturn (.int 42)] := by
  have hrun := witnessConst42_tco_run fx
  obtain ⟨full, hlow, hvalid, hentry, _, hexec⟩ :=
    witnessConst42_exportedCall_executes runtime process
  let s0 : State World := State.initial ⟨0, 0⟩ process witnessConst42Call.args
  let idLayout : Relocation :=
    { points := Eq
      slots := fun _ _ r => some r
      injective := fun _ _ _ _ _ h1 h2 => by cases h1; cases h2; rfl }
  have hStart : StateAgreement idLayout s0 s0 :=
    ⟨⟨rfl, fun _ _ h => by cases h; rfl, rfl, rfl, rfl, rfl⟩, List.Forall₂.nil, rfl⟩
  have hft : FullTraceRefines runtime full full s0 s0 :=
    extracted_tco_fullTraceRefines runtime hrun hlow hlow idLayout (fun _ _ => 0) s0 s0
      hStart (fun _ => rfl) (fun output _ _ _ _ =>
        False.elim (witnessConst42_tcoOutput_impossible.false output))
  exact ⟨witnessConst42Prog, full, full, hrun, hlow, hlow, hvalid, hentry, hft,
    hexec, hft.finite [Event.evReturn (.int 42)] ⟨[Event.evReturn (.int 42)], hexec, rfl⟩⟩

/-! ## Section 2: Pure-Symbolic Real `opt.escape.apply_with_live` Evaluation & Closed Loop on `witnessConst42Prog` -/

private def emptyHints : Slice witness.EscapeWitness := Slice.from [] (by scalar_tac)
private def emptyClaims : Slice witness.NoEscapeParam := Slice.from [] (by scalar_tac)
private def emptyLive : Slice Bool := Slice.from [] (by scalar_tac)

private theorem emptyHints_len : Slice.len emptyHints = 0#usize := rfl
private theorem emptyClaims_len : Slice.len emptyClaims = 0#usize := rfl
private theorem emptyCidx_len :
    alloc.vec.Vec.len (alloc.vec.Vec.new (alloc.vec.Vec (U32 × U32))) = 0#usize := rfl

/-- Purely symbolic (0 `cbv`) evaluation of the real Aeneas-extracted
`BeamcCore.Opt.opt.escape.apply_with_live` on the non-empty 1-function, 1-export
program `witnessConst42Prog` for any `fx : opt.facts.Facts`. -/
theorem witnessConst42_escape_apply_with_live_run (fx : opt.facts.Facts) :
    ∃ st : opt.escape.EscapeStats,
      opt.escape.apply_with_live witnessConst42Prog fx emptyHints emptyClaims emptyLive =
        ok (st, witnessConst42Prog) := by
  have hfcLoop : opt.escape.full_claim_index_loop emptyClaims 1#usize 0#usize = ok 1#usize := by
    unfold opt.escape.full_claim_index_loop
    rw [loop.eq_1]
    simp only [opt.escape.full_claim_index_loop.body, emptyClaims_len,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  have hpush : ∃ v1 : alloc.vec.Vec (alloc.vec.Vec (U32 × U32)),
      alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec (U32 × U32)))
        (alloc.vec.Vec.new (U32 × U32)) = ok v1 ∧ alloc.vec.Vec.len v1 = 1#usize := by
    have hlt : (alloc.vec.Vec.new (alloc.vec.Vec (U32 × U32))).length < Usize.max := by
      change 0 < Usize.max; scalar_tac
    have h := alloc.vec.Vec.push_spec (alloc.vec.Vec.new (alloc.vec.Vec (U32 × U32)))
      (alloc.vec.Vec.new (U32 × U32)) hlt
    cases hp : alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec (U32 × U32)))
        (alloc.vec.Vec.new (U32 × U32)) with
    | ret v1 =>
      rw [hp] at h
      have hv := (Aeneas.Std.WP.spec_ok v1).mp h
      refine ⟨v1, rfl, UScalar.eq_of_val_eq ?_⟩
      change v1.val.length = 1
      rw [hv]; rfl
    | vis e f => rw [hp] at h; exact ((Aeneas.Std.WP.spec_vis e f).mp h).elim
    | div => rw [hp] at h; exact (Aeneas.Std.WP.spec_div.mp h).elim
  obtain ⟨cidx1, hcidxPush, hcidxLen⟩ := hpush
  have hbc0 : opt.escape.build_claim_index_loop0 1#usize
      (alloc.vec.Vec.new (alloc.vec.Vec (U32 × U32))) = ok cidx1 := by
    unfold opt.escape.build_claim_index_loop0
    rw [loop.eq_1]
    simp only [opt.escape.build_claim_index_loop0.body, emptyCidx_len,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
      hcidxPush, bind_ok]
    rw [loop.eq_1]
    simp only [hcidxLen, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  have hbc1 : opt.escape.build_claim_index_loop1 emptyClaims 1#usize cidx1 0#usize = ok cidx1 := by
    unfold opt.escape.build_claim_index_loop1
    rw [loop.eq_1]
    simp only [opt.escape.build_claim_index_loop1.body, emptyClaims_len,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  have hci : opt.escape.full_claim_index emptyClaims 1#usize = ok cidx1 := by
    unfold opt.escape.full_claim_index opt.escape.build_claim_index
    rw [hfcLoop, bind_ok, hbc0, bind_ok, hbc1]
  obtain ⟨st, hstEq⟩ : ∃ st, opt.escape.EscapeStats.Insts.CoreDefaultDefault.default = ok st :=
    ⟨_, rfl⟩
  have hmain : opt.escape.apply_with_live_loop witnessConst42Prog.functions fx
      emptyHints emptyLive cidx1 st 0#usize = ok (witnessConst42Prog.functions, st) := by
    unfold opt.escape.apply_with_live_loop
    rw [loop.eq_1]
    simp only [opt.escape.apply_with_live_loop.body, emptyHints_len,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  refine ⟨st, ?_⟩
  unfold opt.escape.apply_with_live
  rw [w42_fns_len]
  dsimp only
  rw [hci, bind_ok, hstEq, bind_ok, hmain, bind_ok]
  rfl

/-- **End-to-end non-empty 1-function, 1-export closed-loop witness for real
`opt.escape.apply_with_live`**:
1. Runs real `opt.escape.apply_with_live witnessConst42Prog fx ... = ok (st, q)`
   purely symbolically (0 `cbv`);
2. Lowers both source and target through real `CoreToFullSsa.program`;
3. Applies `extracted_escape_apply_with_live_fullTraceRefines` (zero rank, zero
   site hypotheses) to obtain `FullTraceRefines runtime source target s0 s0`;
4. Executes the target at real exported call `witnessConst42Call` (`m:f/0` → `⟨0, 0⟩`)
   to `[Event.evReturn (.int 42)]` and transfers that observable trace back to
   the source via `hft.finite`. -/
theorem witnessConst42_escape_fullTrace_closed_loop
    {World : Type} (runtime : Runtime World) (process : Process World) (fx : opt.facts.Facts) :
    ∃ (st : opt.escape.EscapeStats) (q : ssa.SsaProgram) (source target : Program),
      opt.escape.apply_with_live witnessConst42Prog fx emptyHints emptyClaims emptyLive =
        ok (st, q) ∧
      CoreToFullSsa.program witnessConst42Prog witnessEmptyExports = some source ∧
      CoreToFullSsa.program q witnessEmptyExports = some target ∧
      witnessConst42Call.ValidFor target ∧
      witnessConst42Call.entry target = some ⟨0, 0⟩ ∧
      FullTraceRefines runtime source target
        (State.initial ⟨0, 0⟩ process witnessConst42Call.args)
        (State.initial ⟨0, 0⟩ process witnessConst42Call.args) ∧
      executionTraces runtime target
        (State.initial ⟨0, 0⟩ process witnessConst42Call.args)
        [Event.evReturn (.int 42)] ∧
      observableTraces
        (executionTraces runtime source (State.initial ⟨0, 0⟩ process witnessConst42Call.args))
        [Event.evReturn (.int 42)] := by
  obtain ⟨st, hrun⟩ := witnessConst42_escape_apply_with_live_run fx
  obtain ⟨full, hlow, hvalid, hentry, _, hexec⟩ :=
    witnessConst42_exportedCall_executes runtime process
  have hft := extracted_escape_apply_with_live_fullTraceRefines hrun hlow hlow runtime
    (State.initial ⟨0, 0⟩ process witnessConst42Call.args)
  exact ⟨st, witnessConst42Prog, full, full, hrun, hlow, hlow, hvalid, hentry, hft,
    hexec, hft.finite [Event.evReturn (.int 42)] ⟨[Event.evReturn (.int 42)], hexec, rfl⟩⟩

end BeamcProofs.Opt.FullPassSound.NonEmptyPassClosedLoopWitness

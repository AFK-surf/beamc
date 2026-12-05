import BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTraceWitness
import BeamcProofs.Opt.FullPassSound.ExtractedCorePassesFullTrace
import BeamcProofs.Opt.FullPassSound.ExtractedEscapeFullTrace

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
3. **First real `q ≠ p` non-identity rewrite closed-loop witness — `opt.escape.sanitize_flags`**
   (`witnessStackTuple_sanitize_flags_run`,
   `witnessStackTuple_sanitize_flags_nonidentity_closed_loop`):
   - constructs the non-empty 1-function, 1-export program `witnessStackTupleProg`
     (`m:f/0`) containing an illegal `MakeTuple 0#u32 [] true` (`stack_alloc := true`)
     escaping to `Return [0#u32]`;
   - purely symbolically (0 `cbv`) evaluates real `opt.escape.sanitize_flags`
     through `verify_noescape` → `call_targets` → `sanitize_function_flags` →
     `read_only_uses_idx`, proving **`cleared = 1#u32`** and
     **`q = witnessHeapTupleProg ≠ witnessStackTupleProg`**;
   - lowers both `witnessStackTupleProg` and `q` through real
     `CoreToFullSsa.program`, applies
     `extracted_escape_sanitize_flags_fullTraceRefines`, executes the real
     exported call `m:f/0` to `[Event.evReturn (.tuple [])]`, and transfers that
     observable trace back to the source program.
-/

namespace BeamcProofs.Opt.FullPassSound.NonEmptyPassClosedLoopWitness

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open Spec FullMachine FullSsa Opt.Extracted Opt.Extracted.ProgramSimulation
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTraceWitness
open BeamcProofs.Opt.FullPassSound.ExtractedCorePassesFullTrace
open BeamcProofs.Opt.FullPassSound.ExtractedEscapeFullTrace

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

/-! ## Section 3: First Real `q ≠ p` Non-Identity Closed-Loop Witness (`opt.escape.sanitize_flags`) -/

/-- Single basic block `b0`: `v0 := MakeTuple [] (stack_alloc := true); return v0`.
The `stack_alloc := true` flag is invalid because `v0` escapes via `Return`. -/
def witnessStackTupleBlock : ssa.SsaBlock where
  id := 0#u32
  params := alloc.vec.Vec.new _
  instrs := alloc.vec.Vec.from [.MakeTuple 0#u32 (alloc.vec.Vec.new _) true] (by scalar_tac)
  term := .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac))

/-- Sanitized basic block `b0`: `v0 := MakeTuple [] (stack_alloc := false); return v0`. -/
def witnessHeapTupleBlock : ssa.SsaBlock where
  id := 0#u32
  params := alloc.vec.Vec.new _
  instrs := alloc.vec.Vec.from [.MakeTuple 0#u32 (alloc.vec.Vec.new _) false] (by scalar_tac)
  term := .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac))

/-- Boxed 0-arity exported function `m:f/0` with an escaping `stack_alloc := true` tuple. -/
def witnessStackTupleFn : ssa.SsaFunction where
  id := 0#u32
  mod_atom := 0#u32
  fun_atom := 1#u32
  arity := 0#u16
  conv := .Boxed
  param_types := alloc.vec.Vec.new _
  ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  blocks := alloc.vec.Vec.from [witnessStackTupleBlock] (by scalar_tac)
  val_types := alloc.vec.Vec.from [.Term] (by scalar_tac)

/-- Sanitized `m:f/0` after `opt.escape.sanitize_flags` clears `stack_alloc` to `false`. -/
def witnessHeapTupleFn : ssa.SsaFunction where
  id := 0#u32
  mod_atom := 0#u32
  fun_atom := 1#u32
  arity := 0#u16
  conv := .Boxed
  param_types := alloc.vec.Vec.new _
  ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  blocks := alloc.vec.Vec.from [witnessHeapTupleBlock] (by scalar_tac)
  val_types := alloc.vec.Vec.from [.Term] (by scalar_tac)

/-- Non-empty 1-function, 1-export `SsaProgram` with an invalid `stack_alloc := true` flag. -/
def witnessStackTupleProg : ssa.SsaProgram where
  atom_table := alloc.vec.Vec.from ["m", "f"] (by scalar_tac)
  functions := alloc.vec.Vec.from [witnessStackTupleFn] (by scalar_tac)
  exports := alloc.vec.Vec.from [(0#u32, 1#u32, 0#u32, 0#u32)] (by scalar_tac)
  literals := alloc.vec.Vec.new _
  on_load := alloc.vec.Vec.new _
  records := alloc.vec.Vec.new _

/-- Sanitized non-empty 1-function, 1-export `SsaProgram` (`stack_alloc := false`). -/
def witnessHeapTupleProg : ssa.SsaProgram where
  atom_table := alloc.vec.Vec.from ["m", "f"] (by scalar_tac)
  functions := alloc.vec.Vec.from [witnessHeapTupleFn] (by scalar_tac)
  exports := alloc.vec.Vec.from [(0#u32, 1#u32, 0#u32, 0#u32)] (by scalar_tac)
  literals := alloc.vec.Vec.new _
  on_load := alloc.vec.Vec.new _
  records := alloc.vec.Vec.new _

/-- The sanitized program is genuinely distinct from the source program (`q ≠ p`). -/
theorem witnessHeapTupleProg_ne_witnessStackTupleProg :
    witnessHeapTupleProg ≠ witnessStackTupleProg := by
  intro h
  have hfn := congrArg
    (fun p => p.functions.val[0]?.bind (fun f => f.blocks.val[0]?.bind (fun b => b.instrs.val[0]?))) h
  simp [witnessHeapTupleProg, witnessStackTupleProg, witnessHeapTupleFn, witnessStackTupleFn,
    witnessHeapTupleBlock, witnessStackTupleBlock] at hfn

private theorem u32_zero_add_one : (0#u32 + 1#u32 : Aeneas.Std.Result U32) = ok 1#u32 := by
  have h := UScalar.add_spec (x := 0#u32) (y := 1#u32) (by scalar_tac)
  cases hadd : (0#u32 + 1#u32 : Aeneas.Std.Result U32) with
  | ret r =>
    rw [hadd] at h
    have hv : r.val = (0#u32).val + (1#u32).val := (Aeneas.Std.WP.spec_ok r).mp h
    exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))
  | vis e f =>
    rw [hadd] at h
    exact ((Aeneas.Std.WP.spec_vis e f).mp h).elim
  | div =>
    rw [hadd] at h
    exact (Aeneas.Std.WP.spec_div.mp h).elim

private theorem u32_cast_usize_zero : (UScalar.cast .Usize 0#u32 : Usize) = 0#usize :=
  UScalar.eq_of_val_eq (by scalar_tac)

private theorem usize_cast_u32_zero : (UScalar.cast .U32 0#usize : U32) = 0#u32 :=
  UScalar.eq_of_val_eq (by scalar_tac)

private theorem vec_index_mut_zero {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val = [x]) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v 0#usize =
      ok (x, fun y => v.set 0#usize y) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  have hlt : (0#usize).val < v.length := by
    simp only [alloc.vec.Vec.length, h, List.length_singleton, UScalar.ofNatCore_val_eq]
    omega
  have hspec := alloc.vec.Vec.index_mut_usize_spec v 0#usize hlt
  cases hm : alloc.vec.Vec.index_mut_usize v 0#usize with
  | ret p =>
    rw [hm] at hspec
    obtain ⟨h1, h2⟩ := (Aeneas.Std.WP.spec_ok p).mp hspec
    have hx : p.1 = x := by
      rw [h1]
      simp only [UScalar.ofNatCore_val_eq, h, List.getElem_cons_zero]
    exact congrArg ok (Prod.ext hx h2)
  | vis e f => rw [hm] at hspec; exact ((Aeneas.Std.WP.spec_vis e f).mp hspec).elim
  | div => rw [hm] at hspec; exact (Aeneas.Std.WP.spec_div.mp hspec).elim

private theorem vec_push_singleton {T : Type} (x : T) :
    alloc.vec.Vec.push (alloc.vec.Vec.new T) x =
      ok (alloc.vec.Vec.from [x] (by scalar_tac)) := by
  have hlt : (alloc.vec.Vec.new T).length < Usize.max := by
    change 0 < Usize.max; scalar_tac
  have h := alloc.vec.Vec.push_spec (alloc.vec.Vec.new T) x hlt
  cases hp : alloc.vec.Vec.push (alloc.vec.Vec.new T) x with
  | ret v =>
    rw [hp] at h
    have hv := (Aeneas.Std.WP.spec_ok v).mp h
    apply congrArg ok
    apply alloc.vec.Vec.ext
    rw [hv]; rfl
  | vis e f => rw [hp] at h; exact ((Aeneas.Std.WP.spec_vis e f).mp h).elim
  | div => rw [hp] at h; exact (Aeneas.Std.WP.spec_div.mp h).elim

private theorem loop_cont {α β : Type} (body : α → Result (ControlFlow α β)) (x y : α)
    (h : body x = ok (cont y)) : loop body x = loop body y := by
  rw [loop.eq_1, h, bind_ok]

private theorem loop_done {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (r : β)
    (h : body x = ok (done r)) : loop body x = ok r := by
  rw [loop.eq_1, h, bind_ok]

private theorem bind_ok_pair {α β γ : Type} (a : α) (b : β) (g : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); g x y) = g a b := by
  rw [bind_ok]; rfl

private theorem vec_resize_to_zero {T : Type} (cl : core.clone.Clone T)
    (v : alloc.vec.Vec T) (x : T) (hcl : cl.clone x = ok x) :
    alloc.vec.Vec.resize cl v 0#usize x = ok (alloc.vec.Vec.new T) := by
  have h := alloc.vec.Vec.resize_spec cl v 0#usize x hcl
  cases hr : alloc.vec.Vec.resize cl v 0#usize x with
  | ret nv =>
    rw [hr] at h
    have hv := (Aeneas.Std.WP.spec_ok nv).mp h
    apply congrArg ok
    apply alloc.vec.Vec.ext
    rw [hv]; simp [alloc.vec.Vec.new, List.resize]
  | vis e f => rw [hr] at h; exact ((Aeneas.Std.WP.spec_vis e f).mp h).elim
  | div => rw [hr] at h; exact (Aeneas.Std.WP.spec_div.mp h).elim

private theorem vec_resize_from_empty_one {T : Type} (cl : core.clone.Clone T)
    (x : T) (hcl : cl.clone x = ok x) :
    alloc.vec.Vec.resize cl (alloc.vec.Vec.new T) 1#usize x =
      ok (alloc.vec.Vec.from [x] (by scalar_tac)) := by
  have h := alloc.vec.Vec.resize_spec cl (alloc.vec.Vec.new T) 1#usize x hcl
  cases hr : alloc.vec.Vec.resize cl (alloc.vec.Vec.new T) 1#usize x with
  | ret nv =>
    rw [hr] at h
    have hv := (Aeneas.Std.WP.spec_ok nv).mp h
    apply congrArg ok
    apply alloc.vec.Vec.ext
    rw [hv]; rfl
  | vis e f => rw [hr] at h; exact ((Aeneas.Std.WP.spec_vis e f).mp h).elim
  | div => rw [hr] at h; exact (Aeneas.Std.WP.spec_div.mp h).elim

private theorem vec_with_capacity_eq_new {T : Type} (n : Usize) :
    alloc.vec.Vec.with_capacity T n = alloc.vec.Vec.new T := rfl

private theorem wst_fns_len : alloc.vec.Vec.len witnessStackTupleProg.functions = 1#usize := rfl
private theorem wst_fn0 :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
      witnessStackTupleProg.functions 0#usize = ok witnessStackTupleFn := rfl
private theorem wst_blocks_len : alloc.vec.Vec.len witnessStackTupleFn.blocks = 1#usize := rfl
private theorem wst_blk0 :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      witnessStackTupleFn.blocks 0#usize = ok witnessStackTupleBlock := rfl
private theorem wst_instrs_len : alloc.vec.Vec.len witnessStackTupleBlock.instrs = 1#usize := rfl
private theorem wst_instr0 :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
      witnessStackTupleBlock.instrs 0#usize =
      ok (.MakeTuple 0#u32 (alloc.vec.Vec.new _) true) := rfl

private theorem witnessStackTuple_call_targets :
    opt.escape.call_targets witnessStackTupleProg 0#usize =
      ok { fi := 0#u32, list := alloc.vec.Vec.new U32 } := by
  have hblk : opt.escape.block_call_targets witnessStackTupleBlock (alloc.vec.Vec.new U32) =
      ok (alloc.vec.Vec.new U32) := by
    unfold opt.escape.block_call_targets opt.escape.block_call_targets_loop
    rw [loop.eq_1]
    simp only [opt.escape.block_call_targets_loop.body, wst_instrs_len, wst_instr0,
      opt.escape.add_call_target, UScalar.lt_equiv, UScalar.ofNatCore_val_eq,
      Nat.zero_lt_one, ↓reduceIte, usize_zero_add_one, bind_ok]
    rw [loop.eq_1]
    simp only [UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  have hloop : opt.escape.call_targets_loop witnessStackTupleFn (alloc.vec.Vec.new U32) 0#usize =
      ok (alloc.vec.Vec.new U32) := by
    unfold opt.escape.call_targets_loop
    rw [loop.eq_1]
    simp only [opt.escape.call_targets_loop.body, wst_blocks_len, wst_blk0, hblk,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
      usize_zero_add_one, bind_ok]
    rw [loop.eq_1]
    simp only [UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  unfold opt.escape.call_targets
  rw [wst_fn0, bind_ok, hloop, bind_ok]
  simp only [lift, usize_cast_u32_zero, bind_ok]

private theorem witnessStackTuple_verify_noescape :
    opt.escape.verify_noescape witnessStackTupleProg emptyClaims =
      ok (alloc.vec.Vec.new Bool) := by
  let ct0 : opt.escape.CallTargets := { fi := 0#u32, list := alloc.vec.Vec.new U32 }
  let calls1 : alloc.vec.Vec opt.escape.CallTargets := alloc.vec.Vec.from [ct0] (by scalar_tac)
  have hnewLoop : opt.escape.NoescapeRun.new_loop
      witnessStackTupleProg.atom_table witnessStackTupleProg.functions
      witnessStackTupleProg.exports witnessStackTupleProg.literals
      witnessStackTupleProg.on_load witnessStackTupleProg.records
      1#usize (alloc.vec.Vec.with_capacity opt.escape.CallTargets 1#usize) 0#usize =
      ok calls1 := by
    rw [vec_with_capacity_eq_new]
    unfold opt.escape.NoescapeRun.new_loop
    rw [loop.eq_1]
    have hct : opt.escape.call_targets
        { atom_table := witnessStackTupleProg.atom_table,
          functions := witnessStackTupleProg.functions,
          exports := witnessStackTupleProg.exports,
          literals := witnessStackTupleProg.literals,
          on_load := witnessStackTupleProg.on_load,
          records := witnessStackTupleProg.records } 0#usize = ok ct0 :=
      witnessStackTuple_call_targets
    simp only [opt.escape.NoescapeRun.new_loop.body,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
      hct, vec_push_singleton, usize_zero_add_one, bind_ok]
    rw [loop.eq_1]
    simp only [UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
    rfl
  have hwc0 : opt.escape.NoescapeRun.with_calls_loop0 witnessStackTupleProg emptyClaims
      (alloc.vec.Vec.new Bool) 0#usize = ok (witnessStackTupleProg, alloc.vec.Vec.new Bool) := by
    unfold opt.escape.NoescapeRun.with_calls_loop0
    rw [loop.eq_1]
    simp only [opt.escape.NoescapeRun.with_calls_loop0.body, emptyClaims_len,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  let cidx1 : alloc.vec.Vec (alloc.vec.Vec (U32 × U32)) :=
    alloc.vec.Vec.from [alloc.vec.Vec.new (U32 × U32)] (by scalar_tac)
  have hbc : opt.escape.build_claim_index emptyClaims 1#usize = ok cidx1 := by
    have hbc0 : opt.escape.build_claim_index_loop0 1#usize
        (alloc.vec.Vec.new (alloc.vec.Vec (U32 × U32))) = ok cidx1 := by
      unfold opt.escape.build_claim_index_loop0
      rw [loop.eq_1]
      simp only [opt.escape.build_claim_index_loop0.body, emptyCidx_len,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
        vec_push_singleton, bind_ok]
      rw [loop.eq_1]
      have hlen1 : alloc.vec.Vec.len (alloc.vec.Vec.from [alloc.vec.Vec.new (U32 × U32)] (by scalar_tac)) = 1#usize := rfl
      simp only [hlen1, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
      rfl
    have hbc1 : opt.escape.build_claim_index_loop1 emptyClaims 1#usize cidx1 0#usize = ok cidx1 := by
      unfold opt.escape.build_claim_index_loop1
      rw [loop.eq_1]
      simp only [opt.escape.build_claim_index_loop1.body, emptyClaims_len,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
    unfold opt.escape.build_claim_index
    rw [hbc0, bind_ok, hbc1]
  let out1 : alloc.vec.Vec (alloc.vec.Vec U32) :=
    alloc.vec.Vec.from [alloc.vec.Vec.new U32] (by scalar_tac)
  have hcallers : opt.escape.callers_from_targets witnessStackTupleProg calls1 = ok out1 := by
    have hl0 : opt.escape.callers_from_targets_loop0 1#usize
        (alloc.vec.Vec.new (alloc.vec.Vec U32)) = ok out1 := by
      unfold opt.escape.callers_from_targets_loop0
      rw [loop.eq_1]
      have h0len : alloc.vec.Vec.len (alloc.vec.Vec.new (alloc.vec.Vec U32)) = 0#usize := rfl
      simp only [opt.escape.callers_from_targets_loop0.body, h0len,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
        vec_push_singleton, bind_ok]
      rw [loop.eq_1]
      have h1len : alloc.vec.Vec.len (alloc.vec.Vec.from [alloc.vec.Vec.new U32] (by scalar_tac)) = 1#usize := rfl
      simp only [h1len, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
      rfl
    have hadd : opt.escape.add_callers (alloc.vec.Vec.deref out1)
        (alloc.vec.Vec.deref ct0.list) 0#usize = ok (alloc.vec.Vec.deref out1) := by
      unfold opt.escape.add_callers opt.escape.add_callers_loop
      rw [loop.eq_1]
      have hempty : Slice.len (alloc.vec.Vec.deref ct0.list) = 0#usize := rfl
      simp only [opt.escape.add_callers_loop.body, hempty,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
    have hl1 : opt.escape.callers_from_targets_loop1
        witnessStackTupleProg.atom_table witnessStackTupleProg.functions
        witnessStackTupleProg.exports witnessStackTupleProg.literals
        witnessStackTupleProg.on_load witnessStackTupleProg.records
        calls1 1#usize out1 0#usize = ok out1 := by
      unfold opt.escape.callers_from_targets_loop1
      have hclen : alloc.vec.Vec.len calls1 = 1#usize := rfl
      have hc0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice opt.escape.CallTargets)
          calls1 0#usize = ok ct0 := rfl
      have hctfi : (UScalar.cast .Usize ct0.fi : Usize) = 0#usize := u32_cast_usize_zero
      rw [loop_cont _ _ (out1, 1#usize) (by
        unfold opt.escape.callers_from_targets_loop1.body
        simp only [hclen, hc0, UScalar.lt_equiv, UScalar.ofNatCore_val_eq,
          Nat.zero_lt_one, ↓reduceIte, lift, alloc.vec.Vec.deref_mut]
        rw [bind_ok, bind_ok, hctfi]
        simp only [↓reduceIte]
        rw [bind_ok_pair]
        have hadd' : opt.escape.add_callers out1.slice ct0.list.deref 0#usize = ok out1.slice := hadd
        rw [hadd', bind_ok, bind_ok, usize_zero_add_one, bind_ok])]
      rw [loop_done _ _ out1 (by
        simp only [opt.escape.callers_from_targets_loop1.body,
          UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
    unfold opt.escape.callers_from_targets
    rw [wst_fns_len]
    dsimp only
    rw [hl0, bind_ok, hl1]
  have hwc1 : opt.escape.NoescapeRun.with_calls_loop1 emptyClaims 0#usize
      (alloc.vec.Vec.new U32) 0#usize = ok (alloc.vec.Vec.new U32, 0#usize) := by
    unfold opt.escape.NoescapeRun.with_calls_loop1
    rw [loop.eq_1]
    simp only [opt.escape.NoescapeRun.with_calls_loop1.body, emptyClaims_len,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  let dirty1 : alloc.vec.Vec Bool := alloc.vec.Vec.from [false] (by scalar_tac)
  let nr : opt.escape.NoescapeRun :=
    { live := alloc.vec.Vec.new Bool
      idx := cidx1
      callers_of_fn := out1
      queued := alloc.vec.Vec.new Bool
      work := alloc.vec.Vec.new U32
      head := 0#usize
      tail := 0#usize
      dirty := dirty1 }
  have hnew : opt.escape.NoescapeRun.new witnessStackTupleProg emptyClaims = ok nr := by
    unfold opt.escape.NoescapeRun.new opt.escape.NoescapeRun.with_calls
    rw [wst_fns_len]
    dsimp only
    rw [hnewLoop, bind_ok, hwc0, bind_ok_pair]
    rw [wst_fns_len, hbc, bind_ok, hcallers, bind_ok, emptyClaims_len]
    rw [vec_resize_to_zero core.clone.CloneBool _ true rfl, bind_ok,
      vec_resize_to_zero core.clone.CloneU32 _ 0#u32 rfl, bind_ok,
      hwc1, bind_ok_pair]
    rw [vec_resize_from_empty_one core.clone.CloneBool false rfl, bind_ok]
  have hstep : opt.escape.NoescapeRun.step nr witnessStackTupleProg emptyClaims none =
      ok (false, nr) := by
    unfold opt.escape.NoescapeRun.step
    simp only [nr, ge_iff_le, UScalar.le_equiv, UScalar.ofNatCore_val_eq, Nat.le_refl, ↓reduceIte]
  have hfinLoop : opt.escape.NoescapeRun.finish_loop nr witnessStackTupleProg emptyClaims true =
      ok nr := by
    unfold opt.escape.NoescapeRun.finish_loop
    rw [loop_cont _ _ (nr, false) (by
      simp only [opt.escape.NoescapeRun.finish_loop.body, ↓reduceIte, hstep, bind_ok]; rfl)]
    rw [loop_done _ _ nr (by
      simp only [opt.escape.NoescapeRun.finish_loop.body, Bool.false_eq_true, ↓reduceIte])]
  have hprune : opt.escape.prune_live_round witnessStackTupleProg emptyClaims cidx1
      (alloc.vec.Vec.new Bool) = ok (false, alloc.vec.Vec.new Bool) := by
    unfold opt.escape.prune_live_round opt.escape.prune_live_round_loop
    have hliveLen : alloc.vec.Vec.len (alloc.vec.Vec.new Bool) = 0#usize := rfl
    rw [loop_done _ _ (false, alloc.vec.Vec.new Bool) (by
      simp only [opt.escape.prune_live_round_loop.body, hliveLen,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  have hclose : opt.escape.close_live_claims witnessStackTupleProg emptyClaims cidx1
      (alloc.vec.Vec.new Bool) = ok (alloc.vec.Vec.new Bool) := by
    unfold opt.escape.close_live_claims opt.escape.close_live_claims_loop
    rw [loop_cont _ _ (alloc.vec.Vec.new Bool, false) (by
      simp only [opt.escape.close_live_claims_loop.body, ↓reduceIte, hprune, bind_ok]; rfl)]
    rw [loop_done _ _ (alloc.vec.Vec.new Bool) (by
      simp only [opt.escape.close_live_claims_loop.body, Bool.false_eq_true, ↓reduceIte])]
  unfold opt.escape.verify_noescape opt.escape.NoescapeRun.finish
  rw [hnew, bind_ok, hfinLoop, bind_ok, hclose]

private theorem witnessStackTuple_def_sites :
    ∃ defs : alloc.vec.Vec opt.cfg.DefSite,
      opt.cfg.def_sites witnessStackTupleFn = ok defs := by
  let d0 : alloc.vec.Vec opt.cfg.DefSite :=
    alloc.vec.Vec.from [opt.cfg.DefSite.Undef] (by scalar_tac)
  let defsV : alloc.vec.Vec ssa.ValId := alloc.vec.Vec.from [0#u32] (by scalar_tac)
  have hset : ∃ d1, opt.cfg.set_def d0 0#u32 (opt.cfg.DefSite.Instr 0#u32 0#u32) = ok d1 := by
    unfold opt.cfg.set_def
    have hlen : alloc.vec.Vec.len d0 = 1#usize := rfl
    have hidx0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice opt.cfg.DefSite)
        d0 0#usize = ok opt.cfg.DefSite.Undef := rfl
    have heqU : opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq
        opt.cfg.DefSite.Undef opt.cfg.DefSite.Undef = ok true := by
      unfold opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq; simp
    have hmutD := vec_index_mut_zero d0 opt.cfg.DefSite.Undef rfl
    simp only [lift, u32_cast_usize_zero, hlen, ge_iff_le, UScalar.le_equiv,
      UScalar.ofNatCore_val_eq, ↓reduceIte, bind_ok,
      hidx0, heqU, hmutD]
    exact ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ := hset
  have hloop00 : opt.cfg.def_sites_loop0_loop0 d0 0#usize witnessStackTupleBlock 0#usize =
      ok (d0, witnessStackTupleBlock.instrs) := by
    unfold opt.cfg.def_sites_loop0_loop0
    have hplen : alloc.vec.Vec.len witnessStackTupleBlock.params = 0#usize := rfl
    rw [loop_done _ _ (d0, witnessStackTupleBlock.instrs) (by
      simp only [opt.cfg.def_sites_loop0_loop0.body, hplen,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  have hloop010 : opt.cfg.def_sites_loop0_loop1_loop0 d0 0#usize defsV 0#usize 0#usize =
      ok d1 := by
    unfold opt.cfg.def_sites_loop0_loop1_loop0
    have hdlen : alloc.vec.Vec.len defsV = 1#usize := rfl
    have hd0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId)
        defsV 0#usize = ok 0#u32 := rfl
    rw [loop_cont _ _ (d1, 1#usize) (by
      simp only [opt.cfg.def_sites_loop0_loop1_loop0.body, hdlen, hd0, usize_cast_u32_zero,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
        lift, bind_ok, hd1, usize_zero_add_one])]
    rw [loop_done _ _ d1 (by
      simp only [opt.cfg.def_sites_loop0_loop1_loop0.body, hdlen,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  have hloop01 : opt.cfg.def_sites_loop0_loop1 d0 0#usize (alloc.vec.Vec.new ssa.ValId)
      witnessStackTupleBlock.instrs 0#usize = ok (d1, defsV) := by
    unfold opt.cfg.def_sites_loop0_loop1
    rw [loop_cont _ _ (d1, defsV, 1#usize) (by
      simp only [opt.cfg.def_sites_loop0_loop1.body, wst_instrs_len, wst_instr0,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
        vec_resize_to_zero ssa.ValId.Insts.CoreCloneClone _ 0#u32 rfl, bind_ok,
        opt.ir.instr_defs, vec_push_singleton, usize_zero_add_one]
      have h010' : opt.cfg.def_sites_loop0_loop1_loop0 d0 0#usize
          (alloc.vec.Vec.from [0#u32] (by scalar_tac)) 0#usize 0#usize = ok d1 := hloop010
      rw [h010', bind_ok])]
    rw [loop_done _ _ (d1, defsV) (by
      simp only [opt.cfg.def_sites_loop0_loop1.body, wst_instrs_len,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  have hloop0 : opt.cfg.def_sites_loop0 witnessStackTupleFn.blocks d0 0#usize
      (alloc.vec.Vec.new ssa.ValId) = ok d1 := by
    unfold opt.cfg.def_sites_loop0
    rw [loop_cont _ _ (d1, 1#usize, defsV) (by
      simp only [opt.cfg.def_sites_loop0.body, wst_blocks_len, wst_blk0,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
        bind_ok]
      rw [hloop00, bind_ok_pair, hloop01, bind_ok_pair, usize_zero_add_one, bind_ok])]
    rw [loop_done _ _ d1 (by
      simp only [opt.cfg.def_sites_loop0.body, wst_blocks_len,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  refine ⟨d1, ?_⟩
  unfold opt.cfg.def_sites
  have hvlen : alloc.vec.Vec.len witnessStackTupleFn.val_types = 1#usize := rfl
  rw [hvlen]
  dsimp only
  simp only [vec_resize_from_empty_one opt.cfg.DefSite.Insts.CoreCloneClone opt.cfg.DefSite.Undef rfl,
    bind_ok]
  exact hloop0

private theorem witnessStackTuple_read_only_uses_idx
    (cidx : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))) :
    opt.escape.read_only_uses_idx witnessStackTupleFn 0#u32 cidx
      (alloc.vec.Vec.deref (alloc.vec.Vec.new Bool)) = ok false := by
  have hpushEmpty : opt.ir.push_all (alloc.vec.Vec.deref (alloc.vec.Vec.new ssa.ValId))
      (alloc.vec.Vec.new ssa.ValId) = ok (alloc.vec.Vec.new ssa.ValId) := by
    unfold opt.ir.push_all opt.ir.push_all_loop
    rw [loop.eq_1]
    have hlen : Slice.len (alloc.vec.Vec.deref (alloc.vec.Vec.new ssa.ValId)) = 0#usize := rfl
    simp only [opt.ir.push_all_loop.body, hlen,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  have hhasEmpty : opt.escape.has (alloc.vec.Vec.deref (alloc.vec.Vec.new ssa.ValId)) 0#u32 =
      ok false := by
    unfold opt.escape.has opt.escape.has_loop
    rw [loop.eq_1]
    have hlen : Slice.len (alloc.vec.Vec.deref (alloc.vec.Vec.new ssa.ValId)) = 0#usize := rfl
    simp only [opt.escape.has_loop.body, hlen,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  have hroInstr : ∀ (claims : Slice witness.NoEscapeParam),
      opt.escape.read_only_instr (.MakeTuple 0#u32 (alloc.vec.Vec.new _) true)
        0#u32 claims cidx true (alloc.vec.Vec.deref (alloc.vec.Vec.new Bool))
        (alloc.vec.Vec.new ssa.ValId) = ok (true, alloc.vec.Vec.new ssa.ValId) := by
    intro claims
    unfold opt.escape.read_only_instr
    rw [vec_resize_to_zero ssa.ValId.Insts.CoreCloneClone _ 0#u32 rfl, bind_ok]
    unfold opt.ir.instr_uses
    dsimp only
    rw [hpushEmpty, bind_ok, hhasEmpty, bind_ok]
    rfl
  let retVec : alloc.vec.Vec ssa.ValId := alloc.vec.Vec.from [0#u32] (by scalar_tac)
  have hpushRet : opt.ir.push_all (alloc.vec.Vec.deref retVec) (alloc.vec.Vec.new ssa.ValId) =
      ok retVec := by
    unfold opt.ir.push_all opt.ir.push_all_loop
    rw [loop.eq_1]
    have hlen : Slice.len (alloc.vec.Vec.deref retVec) = 1#usize := rfl
    have hidx : Slice.index_usize (alloc.vec.Vec.deref retVec) 0#usize = ok 0#u32 := rfl
    simp only [opt.ir.push_all_loop.body, hlen, hidx,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
      vec_push_singleton, usize_zero_add_one, bind_ok]
    rw [loop.eq_1]
    simp only [UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
    rfl
  have hhasRet : opt.escape.has (alloc.vec.Vec.deref retVec) 0#u32 = ok true := by
    unfold opt.escape.has opt.escape.has_loop
    rw [loop.eq_1]
    have hlen : Slice.len (alloc.vec.Vec.deref retVec) = 1#usize := rfl
    have hidx : Slice.index_usize (alloc.vec.Vec.deref retVec) 0#usize = ok 0#u32 := rfl
    have heq : ssa.ValId.Insts.CoreCmpPartialEqValId.eq 0#u32 0#u32 = ok true := rfl
    simp only [opt.escape.has_loop.body, hlen, hidx, heq,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
      usize_zero_add_one, bind_ok]
    rw [loop.eq_1]
    simp only [UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  have hroBlk : ∀ (claims : Slice witness.NoEscapeParam),
      opt.escape.read_only_block witnessStackTupleBlock 0#u32 claims cidx true
        (alloc.vec.Vec.deref (alloc.vec.Vec.new Bool)) (alloc.vec.Vec.new ssa.ValId) =
        ok (false, retVec) := by
    intro claims
    have hbl : opt.escape.read_only_block_loop witnessStackTupleBlock 0#u32 claims cidx true
        (alloc.vec.Vec.deref (alloc.vec.Vec.new Bool)) (alloc.vec.Vec.new ssa.ValId) true 0#usize =
        ok (witnessStackTupleBlock.term, alloc.vec.Vec.new ssa.ValId, true) := by
      unfold opt.escape.read_only_block_loop
      rw [loop_cont _ _ (alloc.vec.Vec.new ssa.ValId, true, 1#usize) (by
        simp only [opt.escape.read_only_block_loop.body, wst_instrs_len, wst_instr0,
          UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
          hroInstr claims, usize_zero_add_one, bind_ok]; rfl)]
      rw [loop_done _ _ (witnessStackTupleBlock.term, alloc.vec.Vec.new ssa.ValId, true) (by
        simp only [opt.escape.read_only_block_loop.body, wst_instrs_len,
          UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
    unfold opt.escape.read_only_block
    rw [hbl, bind_ok]
    change (do
      let uses2 ← alloc.vec.Vec.resize ssa.ValId.Insts.CoreCloneClone
        (alloc.vec.Vec.new ssa.ValId) 0#usize 0#u32
      let uses3 ← opt.ir.term_uses (.Return retVec) uses2
      let s := alloc.vec.Vec.deref uses3
      let b ← opt.escape.has s 0#u32
      ok (true && !b, uses3)) = ok (false, retVec)
    rw [vec_resize_to_zero ssa.ValId.Insts.CoreCloneClone _ 0#u32 rfl, bind_ok]
    unfold opt.ir.term_uses
    dsimp only
    rw [hpushRet, bind_ok, hhasRet, bind_ok]
    rfl
  unfold opt.escape.read_only_uses_idx opt.escape.read_only_uses_with opt.escape.read_only_uses_with_loop
  simp only [lift, bind_ok]
  rw [loop_cont _ _ (false, retVec, 1#usize) (by
    simp only [opt.escape.read_only_uses_with_loop.body, wst_blocks_len, wst_blk0,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
      hroBlk, usize_zero_add_one, bind_ok]; rfl)]
  rw [loop_done _ _ false (by
    simp only [opt.escape.read_only_uses_with_loop.body, wst_blocks_len,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]

/-- Purely symbolic (0 `cbv`) evaluation of the real Aeneas-extracted
`BeamcCore.Opt.opt.escape.sanitize_flags` on `witnessStackTupleProg`, proving
that it traverses `verify_noescape` → `call_targets` → `sanitize_function_flags`
→ `read_only_uses_idx`, clears the illegal `stack_alloc := true` flag
(`cleared = 1#u32`), and produces **`witnessHeapTupleProg ≠ witnessStackTupleProg`**. -/
theorem witnessStackTuple_sanitize_flags_run (fx : opt.facts.Facts) :
    opt.escape.sanitize_flags witnessStackTupleProg fx emptyClaims =
      ok (1#u32, witnessHeapTupleProg) := by
  let cidx1 : alloc.vec.Vec (alloc.vec.Vec (U32 × U32)) :=
    alloc.vec.Vec.from [alloc.vec.Vec.new (U32 × U32)] (by scalar_tac)
  have hci : opt.escape.full_claim_index emptyClaims 1#usize = ok cidx1 := by
    have hfcLoop : opt.escape.full_claim_index_loop emptyClaims 1#usize 0#usize = ok 1#usize := by
      unfold opt.escape.full_claim_index_loop
      rw [loop.eq_1]
      simp only [opt.escape.full_claim_index_loop.body, emptyClaims_len,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
    have hbc0 : opt.escape.build_claim_index_loop0 1#usize
        (alloc.vec.Vec.new (alloc.vec.Vec (U32 × U32))) = ok cidx1 := by
      unfold opt.escape.build_claim_index_loop0
      rw [loop.eq_1]
      simp only [opt.escape.build_claim_index_loop0.body, emptyCidx_len,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
        vec_push_singleton, bind_ok]
      rw [loop.eq_1]
      have hlen1 : alloc.vec.Vec.len (alloc.vec.Vec.from [alloc.vec.Vec.new (U32 × U32)] (by scalar_tac)) = 1#usize := rfl
      simp only [hlen1, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
      rfl
    have hbc1 : opt.escape.build_claim_index_loop1 emptyClaims 1#usize cidx1 0#usize = ok cidx1 := by
      unfold opt.escape.build_claim_index_loop1
      rw [loop.eq_1]
      simp only [opt.escape.build_claim_index_loop1.body, emptyClaims_len,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
    unfold opt.escape.full_claim_index opt.escape.build_claim_index
    rw [hfcLoop, bind_ok, hbc0, bind_ok, hbc1]
  have hsanFn : opt.escape.sanitize_function_flags witnessStackTupleFn 0#usize fx cidx1
      (alloc.vec.Vec.deref (alloc.vec.Vec.new Bool)) = ok (1#u32, witnessHeapTupleFn) := by
    obtain ⟨defs, hdefs⟩ := witnessStackTuple_def_sites
    have hinner : opt.escape.sanitize_function_flags_loop0_loop0
        witnessStackTupleFn.id witnessStackTupleFn.mod_atom witnessStackTupleFn.fun_atom
        witnessStackTupleFn.arity witnessStackTupleFn.conv witnessStackTupleFn.param_types
        witnessStackTupleFn.ret_types witnessStackTupleFn.blocks witnessStackTupleFn.val_types
        0#usize fx cidx1 (alloc.vec.Vec.deref (alloc.vec.Vec.new Bool)) 0#u32 defs 0#usize 0#usize =
        ok (witnessHeapTupleFn.blocks, 1#u32) := by
      unfold opt.escape.sanitize_function_flags_loop0_loop0
      have hinv : opt.escape.invalid_escape_flag witnessStackTupleFn
          (.MakeTuple 0#u32 (alloc.vec.Vec.new _) true)
          (alloc.vec.Vec.deref defs) 0#usize fx cidx1
          (alloc.vec.Vec.deref (alloc.vec.Vec.new Bool)) = ok true := by
        unfold opt.escape.invalid_escape_flag
        simp only [↓reduceIte, witnessStackTuple_read_only_uses_idx, bind_ok]
        rfl
      have hmutBlk := vec_index_mut_zero witnessStackTupleFn.blocks witnessStackTupleBlock rfl
      have hmutIns := vec_index_mut_zero witnessStackTupleBlock.instrs
        (.MakeTuple 0#u32 (alloc.vec.Vec.new _) true) rfl
      have hsetEq : witnessStackTupleFn.blocks.set 0#usize
          { witnessStackTupleBlock with
            instrs := witnessStackTupleBlock.instrs.set 0#usize
              (.MakeTuple 0#u32 (alloc.vec.Vec.new _) false) } =
          witnessHeapTupleFn.blocks := by
        apply alloc.vec.Vec.ext
        simp only [alloc.vec.Vec.set_val_eq, witnessStackTupleFn, witnessHeapTupleFn,
          witnessStackTupleBlock, witnessHeapTupleBlock]
        rfl
      rw [loop_cont _ _ (witnessHeapTupleFn.blocks, 1#u32, 1#usize) (by
        simp only [opt.escape.sanitize_function_flags_loop0_loop0.body, wst_blk0, wst_instrs_len,
          wst_instr0, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
          bind_ok]
        rw [hinv, bind_ok]
        simp only [↓reduceIte]
        rw [hmutBlk, bind_ok_pair, hmutIns, bind_ok_pair, bind_ok, u32_zero_add_one, bind_ok,
          bind_ok_pair, usize_zero_add_one, bind_ok]
        exact congrArg (fun b => ok (cont (b, 1#u32, 1#usize))) hsetEq)]
      have hhtBlk0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
          witnessHeapTupleFn.blocks 0#usize = ok witnessHeapTupleBlock := rfl
      have hhtInsLen : alloc.vec.Vec.len witnessHeapTupleBlock.instrs = 1#usize := rfl
      rw [loop_done _ _ (witnessHeapTupleFn.blocks, 1#u32) (by
        simp only [opt.escape.sanitize_function_flags_loop0_loop0.body, hhtBlk0, hhtInsLen,
          UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok])]
    have houter : opt.escape.sanitize_function_flags_loop0 witnessStackTupleFn 0#usize fx cidx1
        (alloc.vec.Vec.deref (alloc.vec.Vec.new Bool)) 0#u32 defs 0#usize =
        ok (witnessHeapTupleFn.id, witnessHeapTupleFn.mod_atom, witnessHeapTupleFn.fun_atom,
          witnessHeapTupleFn.arity, witnessHeapTupleFn.conv, witnessHeapTupleFn.param_types,
          witnessHeapTupleFn.ret_types, witnessHeapTupleFn.blocks, witnessHeapTupleFn.val_types,
          1#u32) := by
      unfold opt.escape.sanitize_function_flags_loop0
      rw [loop_cont _ _ (witnessHeapTupleFn, 1#u32, 1#usize) (by
        simp only [opt.escape.sanitize_function_flags_loop0.body, wst_blocks_len,
          UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
          hinner, usize_zero_add_one, bind_ok]
        rfl)]
      have hlen1 : alloc.vec.Vec.len witnessHeapTupleFn.blocks = 1#usize := rfl
      rw [loop_done _ _ _ (by
        simp only [opt.escape.sanitize_function_flags_loop0.body, hlen1,
          UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte]; rfl)]
    unfold opt.escape.sanitize_function_flags
    rw [hdefs, bind_ok, houter, bind_ok]
    rfl
  have hsanLoop : opt.escape.sanitize_flags_loop witnessStackTupleProg.functions fx
      (alloc.vec.Vec.new Bool) cidx1 0#u32 0#usize =
      ok (witnessHeapTupleProg.functions, 1#u32) := by
    unfold opt.escape.sanitize_flags_loop
    have hmutFn := vec_index_mut_zero witnessStackTupleProg.functions witnessStackTupleFn rfl
    have hsetFns : witnessStackTupleProg.functions.set 0#usize witnessHeapTupleFn =
        witnessHeapTupleProg.functions := by
      apply alloc.vec.Vec.ext
      simp only [alloc.vec.Vec.set_val_eq, witnessStackTupleProg, witnessHeapTupleProg]
      rfl
    rw [loop_cont _ _ (witnessHeapTupleProg.functions, 1#u32, 1#usize) (by
      simp only [opt.escape.sanitize_flags_loop.body, wst_fns_len,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte]
      rw [hmutFn, bind_ok_pair, hsanFn, bind_ok_pair, u32_zero_add_one, bind_ok,
        usize_zero_add_one, bind_ok]
      exact congrArg (fun f => ok (cont (f, 1#u32, 1#usize))) hsetFns)]
    have hhtFnsLen : alloc.vec.Vec.len witnessHeapTupleProg.functions = 1#usize := rfl
    rw [loop_done _ _ (witnessHeapTupleProg.functions, 1#u32) (by
      simp only [opt.escape.sanitize_flags_loop.body, hhtFnsLen,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  unfold opt.escape.sanitize_flags
  rw [witnessStackTuple_verify_noescape, bind_ok, wst_fns_len]
  dsimp only
  rw [hci, bind_ok, hsanLoop, bind_ok]
  rfl

private theorem witnessStackTuple_lowered :
    ∃ full : Program,
      CoreToFullSsa.program witnessStackTupleProg witnessEmptyExports = some full ∧
      full.blocks 0 =
        #[.prim ⟨.makeTuple, [], [CoreToFullSsa.slot [] 0#u32], none⟩,
          .control (.retMany [CoreToFullSsa.operand [] 0#u32])] ∧
      witnessConst42Call.ValidFor full ∧
      witnessConst42Call.entry full = some ⟨0, 0⟩ := by
  have hSome : (CoreToFullSsa.program witnessStackTupleProg witnessEmptyExports).isSome = true := rfl
  let full := (CoreToFullSsa.program witnessStackTupleProg witnessEmptyExports).get hSome
  refine ⟨full, (Option.some_get hSome).symm, rfl, (fun _ h => by cases h), rfl⟩

private theorem witnessStackTuple_exportedCall_executes
    {World : Type} (runtime : Runtime World) (process : Process World) :
    ∃ full : Program,
      CoreToFullSsa.program witnessStackTupleProg witnessEmptyExports = some full ∧
      witnessConst42Call.ValidFor full ∧
      witnessConst42Call.entry full = some ⟨0, 0⟩ ∧
      executionTraces runtime full (State.initial ⟨0, 0⟩ process witnessConst42Call.args)
        [Event.evReturn (.tuple [])] := by
  obtain ⟨full, hlow, hblocks, hvalid, hentry⟩ := witnessStackTuple_lowered
  refine ⟨full, hlow, hvalid, hentry, ?_⟩
  let s0 : State World := State.initial ⟨0, 0⟩ process []
  let r0 : Nat := CoreToFullSsa.slot [] 0#u32
  let s1 : State World := s0.advance.withRegs (s0.frame.regs.write r0 (.tuple []))
  have hstep0 : FullSsa.step runtime full s0 = .next [] s1 := by
    unfold FullSsa.step
    change (match (full.blocks 0)[0]? with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime full s0 block) = _
    rw [hblocks]
    simp [FullSsa.exec, FullSsa.execPrim, Prim.eval, bindResults, s0, s1, r0]
  have hstep1 : FullSsa.step runtime full s1 =
      .done [Event.evReturn (.tuple [])] (.returned (.tuple [])) := by
    unfold FullSsa.step
    change (match (full.blocks 0)[1]? with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime full s1 block) = _
    rw [hblocks]
    simp [FullSsa.exec, FullSsa.execTerm, CoreToFullSsa.operand, Operand.read,
      RegFile.write, returnValues, s1, s0, r0, State.advance, State.atPc,
      State.withRegs, State.initial]
  change executionTraces runtime full s0 [Event.evReturn (.tuple [])]
  exact ⟨2, by simp [TracedStep.run, hstep0, hstep1]⟩

/-- **First real `q ≠ p` non-identity closed-loop `FullTraceRefines` witness**:
1. Runs real `opt.escape.sanitize_flags witnessStackTupleProg fx emptyClaims = ok (1#u32, q)`
   purely symbolically (0 `cbv`), traversing `verify_noescape` → `call_targets` →
   `sanitize_function_flags` → `read_only_uses_idx`;
2. Proves **`cleared = 1#u32`** and **`q ≠ witnessStackTupleProg`** (actual IR rewrite);
3. Lowers both `witnessStackTupleProg` and `q` through real `CoreToFullSsa.program`;
4. Applies `extracted_escape_sanitize_flags_fullTraceRefines` to obtain
   `FullTraceRefines runtime source target s0 s0`;
5. Executes the real exported call `m:f/0` on `target` to `[Event.evReturn (.tuple [])]`
   and transfers that observable trace back to `source` via `hft.finite`. -/
theorem witnessStackTuple_sanitize_flags_nonidentity_closed_loop
    {World : Type} (runtime : Runtime World) (process : Process World) (fx : opt.facts.Facts) :
    ∃ (q : ssa.SsaProgram) (source target : Program),
      opt.escape.sanitize_flags witnessStackTupleProg fx emptyClaims = ok (1#u32, q) ∧
      q ≠ witnessStackTupleProg ∧
      CoreToFullSsa.program witnessStackTupleProg witnessEmptyExports = some source ∧
      CoreToFullSsa.program q witnessEmptyExports = some target ∧
      witnessConst42Call.ValidFor target ∧
      witnessConst42Call.entry target = some ⟨0, 0⟩ ∧
      FullTraceRefines runtime source target
        (State.initial ⟨0, 0⟩ process witnessConst42Call.args)
        (State.initial ⟨0, 0⟩ process witnessConst42Call.args) ∧
      executionTraces runtime target
        (State.initial ⟨0, 0⟩ process witnessConst42Call.args)
        [Event.evReturn (.tuple [])] ∧
      observableTraces
        (executionTraces runtime source (State.initial ⟨0, 0⟩ process witnessConst42Call.args))
        [Event.evReturn (.tuple [])] := by
  have hrun := witnessStackTuple_sanitize_flags_run fx
  obtain ⟨full, hlow, hvalid, hentry, hexec⟩ :=
    witnessStackTuple_exportedCall_executes runtime process
  have hlowQ : CoreToFullSsa.program witnessHeapTupleProg witnessEmptyExports = some full := by
    rw [← EscapeFlags.program_projection
      ((EscapeFlags.sanitize_flags_rows hrun).1.weaken (fun _ _ h => h.1)) witnessEmptyExports]
    exact hlow
  have hft := extracted_escape_sanitize_flags_fullTraceRefines hrun hlow hlowQ runtime
    (State.initial ⟨0, 0⟩ process witnessConst42Call.args)
  exact ⟨witnessHeapTupleProg, full, full, hrun, witnessHeapTupleProg_ne_witnessStackTupleProg,
    hlow, hlowQ, hvalid, hentry, hft, hexec,
    hft.finite [Event.evReturn (.tuple [])] ⟨[Event.evReturn (.tuple [])], hexec, rfl⟩⟩

end BeamcProofs.Opt.FullPassSound.NonEmptyPassClosedLoopWitness

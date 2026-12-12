import BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTrace

/-! # Concrete Non-Vacuous Inhabitance Witnesses for Real `opt.optimize_program_with_stats` → `FullTraceRefines`

Provides **zero-`cbv`**, **zero-`*Cbv`-dependency**, purely symbolic concrete
witnesses establishing non-vacuity and inhabitance of the driver refinement
theorems, explicitly separating three distinct facts:

1. **Real driver control-flow execution on 0-function `witnessEmptyCoreProg`**
   (`witnessEmpty_optimize_program_with_stats`, `witnessEmpty_optimize_program`):
   purely symbolically proves that `BeamcCore.Opt.opt.optimize_program_with_stats`
   executes through `wf.check_program`, `facts.check`, `opt_begin`, and the
   empty-program fast path (`run.empty = true`) to `ok (.Ok (witnessEmptyCoreProg, stats))`
   with `stats.fell_back = false`.
2. **`PassFullTraceRefinements` inhabitance and dual-behavior finite + infinite
   trace witness under constant interpretation**
   (`identity_passFullTraceRefinements`, `witness_real_optimize_program_with_stats_dual_behavior`):
   - proves `PassFullTraceRefinements` (including all constructor-dispatched
     `*Ranked*` links: `InlineRankedSite`/`InlineRankedLinked`, `SroaRankedLink`,
     `DualAbiRankedLinked`, `SpecretRankedSite`/`SpecretRankedLinked`) is
     non-vacuously inhabited;
   - under the constant interpretation `prog := fun _ => witnessDualBehaviorProg`,
     instantiates `extracted_optimize_program_with_stats_fullTraceRefines` together
     with **both** a non-empty finite observable trace (`[Event.evReturn (.int 42)]`)
     and a non-empty `InfiniteRun`.
3. **`ProductionOptStage` constructor inhabitance on empty exports**
   (`witness_productionOptStage_ofRealOptimizeProgramWithStatsFullTrace`):
   instantiates `ProductionOptStage.ofRealOptimizeProgramWithStatsFullTrace` on
   `CoreToFullSsa.program witnessEmptyCoreProg witnessEmptyExports`.
4. **Non-empty 1-function, 1-export `SsaProgram` concrete `CoreToFullSsa.program`
   lowering + real `ExportedCall` execution witness**
   (`witnessConst42Prog`, `witnessConst42_lowered`, `witnessConst42_exportedCall_executes`):
   breaks through the 0-function / empty-export / constant-map boundary by
   constructing a real 1-function, 1-export `ssa.SsaProgram` (`functions.val.length = 1`,
   `exports.val.length = 1`), lowering it purely symbolically (0 `cbv`) through
   `CoreToFullSsa.program`, resolving a real `ExportedCall` (`m:f/0`) to `some ⟨0, 0⟩`,
   and executing the lowered `FullSsa.Program` to `[Event.evReturn (.int 42)]`.
-/

namespace BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTraceWitness

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open Spec FullMachine FullSsa Opt.Extracted Opt.Extracted.Pipeline
open Opt.Extracted.ProgramSimulation
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge
open BeamcProofs.Opt.FullPassSound.ExtractedPassFullTrace
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTrace

/-! ## Section 1: Concrete `SsaProgram`, `ProgramWitness`, and Pure-Symbolic Driver Execution -/

def witnessEmptyCoreProg : ssa.SsaProgram where
  atom_table := alloc.vec.Vec.new _
  functions := alloc.vec.Vec.new _
  exports := alloc.vec.Vec.new _
  literals := alloc.vec.Vec.new _
  on_load := alloc.vec.Vec.new _
  records := alloc.vec.Vec.new _

def witnessEmptyPlan : witness.ProgramWitness where
  type_hints := alloc.vec.Vec.new _
  inline_sites := alloc.vec.Vec.new _
  escape_hints := alloc.vec.Vec.new _
  regalloc := alloc.vec.Vec.new _
  value_facts := alloc.vec.Vec.new _
  sroa_returns := alloc.vec.Vec.new _
  noescape_params := alloc.vec.Vec.new _

private theorem usize_add_zero (k : Usize) : (0#usize + k : Aeneas.Std.Result Usize) = ok k := by
  have h := UScalar.add_spec (x := 0#usize) (y := k) (by scalar_tac)
  cases hadd : (0#usize + k : Aeneas.Std.Result Usize) with
  | ret r =>
    rw [hadd] at h
    have hv : r.val = (0#usize).val + k.val := (Aeneas.Std.WP.spec_ok r).mp h
    exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))
  | vis e f =>
    rw [hadd] at h
    exact ((Aeneas.Std.WP.spec_vis e f).mp h).elim
  | div =>
    rw [hadd] at h
    exact (Aeneas.Std.WP.spec_div.mp h).elim

private theorem vec_new_len {T : Type} :
    alloc.vec.Vec.len (alloc.vec.Vec.new T) = 0#usize := rfl

private theorem vec_new_deref_len {T : Type} :
    Slice.len (alloc.vec.Vec.deref (alloc.vec.Vec.new T)) = 0#usize := rfl

private theorem vec_resize_zero {T : Type} (cl : core.clone.Clone T) (v : alloc.vec.Vec T) (x : T)
    (h : v.val = []) (hcl : cl.clone x = ok x) :
    alloc.vec.Vec.resize cl v 0#usize x = ok v := by
  unfold alloc.vec.Vec.resize
  simp only [alloc.vec.Vec.length, h, List.length_nil, Nat.not_lt_zero, ↓reduceIte, hcl,
    Bind.bind, bind_ok]
  apply congrArg ok
  apply alloc.vec.Vec.ext
  change [].resize (0#usize).val x = v.val
  rw [h]
  rfl

private theorem vec_resize_one {T : Type} (cl : core.clone.Clone T) (x : T)
    (hcl : cl.clone x = ok x) :
    ∃ v, alloc.vec.Vec.resize cl (alloc.vec.Vec.new T) 1#usize x = ok v ∧ v.val = [x] := by
  have hlen : (alloc.vec.Vec.new T).length = 0 := rfl
  have hval : (alloc.vec.Vec.new T).val = [] := rfl
  unfold alloc.vec.Vec.resize
  simp only [hlen, Nat.not_lt_zero, ↓reduceIte, hcl, Bind.bind, bind_ok]
  refine ⟨_, rfl, ?_⟩
  change (alloc.vec.Vec.new T).val.resize (1#usize).val x = [x]
  rw [hval]
  rfl

private theorem opt_bitset_new_zero :
    ∃ bs, opt.util.BitSet.new 0#usize = ok bs := by
  unfold opt.util.BitSet.new
  have hdiv : core.num.Usize.div_ceil 0#usize 64#usize = ok 0#usize := by
    unfold core.num.Usize.div_ceil UScalar.div_ceil
    simp only [UScalar.ofNatCore_val_eq, OfNat.ofNat_ne_zero, ↓reduceDIte]
    exact congrArg ok (UScalar.eq_of_val_eq (by decide))
  rw [hdiv, bind_ok, vec_resize_zero core.clone.CloneU64 _ _ rfl rfl, bind_ok]
  exact ⟨_, rfl⟩

private theorem opt_bitset_new_64 :
    ∃ bs, opt.util.BitSet.new 64#usize = ok bs := by
  unfold opt.util.BitSet.new
  have hdiv : core.num.Usize.div_ceil 64#usize 64#usize = ok 1#usize := by
    unfold core.num.Usize.div_ceil UScalar.div_ceil
    simp only [UScalar.ofNatCore_val_eq, OfNat.ofNat_ne_zero, ↓reduceDIte]
    exact congrArg ok (UScalar.eq_of_val_eq (by decide))
  obtain ⟨v, hv, _⟩ := vec_resize_one core.clone.CloneU64 0#u64 rfl
  rw [hdiv, bind_ok, hv, bind_ok]
  exact ⟨_, rfl⟩

private theorem prod_cases {α β γ : Type} (a : α) (b : β) (f : α → β → γ) :
    uncurry f (a, b) = f a b := rfl

private theorem empty_functions_len : alloc.vec.Vec.len witnessEmptyCoreProg.functions = 0#usize := rfl

private theorem opt_address_taken_empty :
    ∃ bs, opt.callgraph.address_taken witnessEmptyCoreProg = ok bs := by
  obtain ⟨bs, hbs⟩ := opt_bitset_new_zero
  unfold opt.callgraph.address_taken
  rw [empty_functions_len]
  dsimp only
  rw [hbs, bind_ok]
  unfold opt.callgraph.address_taken_loop0 opt.callgraph.address_taken_loop1
    opt.callgraph.address_taken_loop2
  rw [loop.eq_1]
  simp only [opt.callgraph.address_taken_loop0.body, witnessEmptyCoreProg, vec_new_len,
    UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  rw [loop.eq_1]
  simp only [opt.callgraph.address_taken_loop1.body, vec_new_len, UScalar.lt_equiv,
    UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  rw [loop.eq_1]
  simp only [opt.callgraph.address_taken_loop2.body, UScalar.lt_equiv, UScalar.ofNatCore_val_eq,
    Nat.lt_irrefl, ↓reduceIte, bind_ok]
  exact ⟨bs, rfl⟩

/-- The cross-procedural match-context sweep of `check_program_globals`
(`ctx_params::first_bad_ctx_call`) on the empty program: no slots, no call sites. -/
private theorem opt_ctx_params_empty :
    opt.ctx_params.first_bad_ctx_call witnessEmptyCoreProg = ok none := by
  obtain ⟨bs, hbs⟩ := opt_bitset_new_zero
  have hslots : opt.ctx_params.param_slots witnessEmptyCoreProg =
      ok (alloc.vec.Vec.with_capacity Usize 0#usize, 0#usize) := by
    unfold opt.ctx_params.param_slots opt.ctx_params.param_slots_loop
    rw [empty_functions_len, loop.eq_1]
    simp only [opt.ctx_params.param_slots_loop.body, empty_functions_len, UScalar.lt_equiv,
      UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  have hl0 : opt.ctx_params.first_bad_ctx_call_loop0 0#usize bs 0#usize = ok bs := by
    unfold opt.ctx_params.first_bad_ctx_call_loop0
    rw [loop.eq_1]
    simp only [opt.ctx_params.first_bad_ctx_call_loop0.body, UScalar.lt_equiv,
      UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  have hl1 : ∀ acc : opt.ctx_params.Acceptance,
      opt.ctx_params.first_bad_ctx_call_loop1 witnessEmptyCoreProg acc 0#usize =
        ok (witnessEmptyCoreProg.atom_table, witnessEmptyCoreProg.functions,
          witnessEmptyCoreProg.exports, witnessEmptyCoreProg.literals,
          witnessEmptyCoreProg.on_load, witnessEmptyCoreProg.records, acc) := by
    intro acc
    unfold opt.ctx_params.first_bad_ctx_call_loop1
    rw [loop.eq_1]
    simp only [opt.ctx_params.first_bad_ctx_call_loop1.body, empty_functions_len,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  -- One round over the empty queue changes nothing; the second round stops.
  have hl2 : ∀ b a q : opt.util.BitSet,
      opt.ctx_params.first_bad_ctx_call_loop2 witnessEmptyCoreProg.atom_table
        witnessEmptyCoreProg.functions witnessEmptyCoreProg.exports witnessEmptyCoreProg.literals
        witnessEmptyCoreProg.on_load witnessEmptyCoreProg.records 0#usize
        ⟨alloc.vec.Vec.with_capacity Usize 0#usize, a, q, alloc.vec.Vec.new (U32 × U32)⟩
        true 0#usize =
      ok ⟨alloc.vec.Vec.with_capacity Usize 0#usize, a, q, alloc.vec.Vec.new (U32 × U32)⟩ := by
    intro _ a q
    unfold opt.ctx_params.first_bad_ctx_call_loop2
    rw [loop.eq_1]
    simp only [opt.ctx_params.first_bad_ctx_call_loop2.body, ↓reduceIte, bind_ok,
      show (0#usize ≤ 0#usize) by decide, usize_add_zero]
    unfold opt.ctx_params.first_bad_ctx_call_loop2_loop0
    rw [loop.eq_1]
    simp only [opt.ctx_params.first_bad_ctx_call_loop2_loop0.body, vec_new_len,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok, prod_cases]
    rw [loop.eq_1]
    simp only [opt.ctx_params.first_bad_ctx_call_loop2.body, ↓reduceIte, bind_ok,
      Bool.false_eq_true]
  have hl3 : ∀ acc : opt.ctx_params.Acceptance,
      opt.ctx_params.first_bad_ctx_call_loop3 witnessEmptyCoreProg.atom_table
        witnessEmptyCoreProg.functions witnessEmptyCoreProg.exports witnessEmptyCoreProg.literals
        witnessEmptyCoreProg.on_load witnessEmptyCoreProg.records acc 0#usize
        core.num.Usize.MAX = ok core.num.Usize.MAX := by
    intro acc
    unfold opt.ctx_params.first_bad_ctx_call_loop3
    rw [loop.eq_1]
    simp only [opt.ctx_params.first_bad_ctx_call_loop3.body, empty_functions_len,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  unfold opt.ctx_params.first_bad_ctx_call
  simp only [hslots, bind_ok, prod_cases]
  simp only [hbs, hl0, hl1, bind_ok, prod_cases]
  simp only [hl2 bs bs bs, hl3, bind_ok, eq_self_iff_true, ↓reduceIte]

private theorem opt_wf_check_empty :
    opt.wf.check_program witnessEmptyCoreProg = ok (.Ok ()) := by
  obtain ⟨bs, hbs⟩ := opt_address_taken_empty
  have hgl0 : opt.wf.check_program_globals_loop0 witnessEmptyCoreProg bs 0#usize =
      ok (witnessEmptyCoreProg.atom_table, witnessEmptyCoreProg.functions,
        witnessEmptyCoreProg.exports, witnessEmptyCoreProg.literals,
        witnessEmptyCoreProg.on_load, witnessEmptyCoreProg.records, 0#usize) := by
    unfold opt.wf.check_program_globals_loop0
    rw [loop.eq_1]
    simp only [opt.wf.check_program_globals_loop0.body, witnessEmptyCoreProg, vec_new_len,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  have hgl1 : opt.wf.check_program_globals_loop1 witnessEmptyCoreProg.atom_table
      witnessEmptyCoreProg.functions witnessEmptyCoreProg.exports witnessEmptyCoreProg.literals
      witnessEmptyCoreProg.on_load witnessEmptyCoreProg.records 0#usize = ok 0#usize := by
    unfold opt.wf.check_program_globals_loop1
    rw [loop.eq_1]
    simp only [opt.wf.check_program_globals_loop1.body, witnessEmptyCoreProg, vec_new_len,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  have hgl2 : opt.wf.check_program_globals_loop2 witnessEmptyCoreProg.functions
      witnessEmptyCoreProg.exports 0#usize = ok 0#usize := by
    unfold opt.wf.check_program_globals_loop2
    rw [loop.eq_1]
    simp only [opt.wf.check_program_globals_loop2.body, witnessEmptyCoreProg, vec_new_len,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  have hgl3 : opt.wf.check_program_globals_loop3 witnessEmptyCoreProg.atom_table
      witnessEmptyCoreProg.functions witnessEmptyCoreProg.exports witnessEmptyCoreProg.literals
      witnessEmptyCoreProg.on_load witnessEmptyCoreProg.records
      witnessEmptyCoreProg.atom_table.len 0#usize = ok (.Ok ()) := by
    have hrec : (⟨witnessEmptyCoreProg.atom_table, witnessEmptyCoreProg.functions, witnessEmptyCoreProg.exports, witnessEmptyCoreProg.literals, witnessEmptyCoreProg.on_load,
        witnessEmptyCoreProg.records⟩ : ssa.SsaProgram) = witnessEmptyCoreProg := rfl
    unfold opt.wf.check_program_globals_loop3
    rw [loop.eq_1]
    simp only [opt.wf.check_program_globals_loop3.body, empty_functions_len,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
    rw [hrec, opt_ctx_params_empty]
    simp only [bind_ok]
  have hglob : opt.wf.check_program_globals witnessEmptyCoreProg = ok (.Ok ()) := by
    have hglob_aux : ∀ (t1 : Aeneas.Std.Result (core.result.Result Unit BeamcCore.Opt.CompileError))
        (t2 t3 : Usize → Aeneas.Std.Result (core.result.Result Unit BeamcCore.Opt.CompileError)),
        (if 0#usize < witnessEmptyCoreProg.functions.len then t1
         else do
           let e ← opt.wf.check_program_globals_loop1 witnessEmptyCoreProg.atom_table
             witnessEmptyCoreProg.functions witnessEmptyCoreProg.exports witnessEmptyCoreProg.literals
             witnessEmptyCoreProg.on_load witnessEmptyCoreProg.records 0#usize
           if e < witnessEmptyCoreProg.exports.len then t2 e
           else do
             let x ← opt.wf.check_program_globals_loop2 witnessEmptyCoreProg.functions
               witnessEmptyCoreProg.exports 0#usize
             if x < witnessEmptyCoreProg.exports.len then t3 x
             else (opt.wf.check_program_globals_loop3 witnessEmptyCoreProg.atom_table
               witnessEmptyCoreProg.functions witnessEmptyCoreProg.exports
               witnessEmptyCoreProg.literals witnessEmptyCoreProg.on_load
               witnessEmptyCoreProg.records witnessEmptyCoreProg.atom_table.len 0#usize)) =
             ok (.Ok ()) := by
      intro t1 t2 t3
      rw [hgl1, hgl2, hgl3]
      simp only [witnessEmptyCoreProg, vec_new_len, UScalar.lt_equiv,
        UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
    unfold opt.wf.check_program_globals
    rw [hbs, bind_ok, hgl0, bind_ok]
    apply hglob_aux
    exact ok (.Ok ())
  unfold opt.wf.check_program opt.wf.check_program_loop
  rw [loop.eq_1]
  simp only [opt.wf.check_program_loop.body, empty_functions_len, UScalar.lt_equiv,
    UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, hglob, bind_ok]

private theorem opt_facts_all_any_empty :
    ∃ fx, opt.facts.Facts.all_any witnessEmptyCoreProg = ok fx := by
  obtain ⟨bs, hbs⟩ := opt_bitset_new_zero
  unfold opt.facts.Facts.all_any opt.facts.Facts.all_any_loop0
  rw [empty_functions_len]
  dsimp only
  rw [loop.eq_1]
  simp only [opt.facts.Facts.all_any_loop0.body, empty_functions_len, UScalar.lt_equiv,
    UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  simp only [hbs, bind_ok]
  exact ⟨_, rfl⟩

private theorem opt_callers_from_calls_empty (cs : Slice opt.facts.FunctionCalls) :
    ∃ callers, opt.facts.Callers.from_calls 0#usize cs = ok callers := by
  have h1 := usize_add_zero 1#usize
  obtain ⟨cnt, hcnt, hcntVal⟩ := vec_resize_one core.clone.CloneU32 0#u32 rfl
  have hlast := vec_resize_zero core.clone.CloneU32 (alloc.vec.Vec.new U32) 0#u32 rfl rfl
  have hl0 : opt.facts.Callers.from_calls_loop0 0#usize cs cnt (alloc.vec.Vec.new U32) 0#usize =
      ok (cnt, alloc.vec.Vec.new U32) := by
    unfold opt.facts.Callers.from_calls_loop0
    rw [loop.eq_1]
    simp only [opt.facts.Callers.from_calls_loop0.body, UScalar.lt_equiv, UScalar.ofNatCore_val_eq,
      Nat.lt_irrefl, ↓reduceIte, bind_ok]
  have hl1 : opt.facts.Callers.from_calls_loop1 0#usize cnt 0#usize = ok cnt := by
    unfold opt.facts.Callers.from_calls_loop1
    rw [loop.eq_1]
    simp only [opt.facts.Callers.from_calls_loop1.body, UScalar.lt_equiv, UScalar.ofNatCore_val_eq,
      Nat.lt_irrefl, ↓reduceIte, bind_ok]
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) cnt 0#usize = ok 0#u32 := by
    have hcntEq : cnt = alloc.vec.Vec.from [0#u32] (by scalar_tac) := alloc.vec.Vec.ext _ _ hcntVal
    rw [hcntEq]
    rfl
  have hcast : lift (UScalar.cast .Usize 0#u32) = (ok 0#usize : Aeneas.Std.Result Usize) := by
    exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))
  have hlist := vec_resize_zero core.clone.CloneU32 (alloc.vec.Vec.new U32) 0#u32 rfl rfl
  have hl2 : opt.facts.Callers.from_calls_loop2 0#usize cnt (alloc.vec.Vec.new U32) 0#usize
      (alloc.vec.Vec.new U32) = ok (alloc.vec.Vec.new U32, alloc.vec.Vec.new U32) := by
    unfold opt.facts.Callers.from_calls_loop2
    rw [loop.eq_1]
    simp only [opt.facts.Callers.from_calls_loop2.body, UScalar.lt_equiv, UScalar.ofNatCore_val_eq,
      Nat.lt_irrefl, ↓reduceIte, bind_ok]
  have hl3 : opt.facts.Callers.from_calls_loop3 0#usize cs (alloc.vec.Vec.new U32) 0#usize
      (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) = ok (alloc.vec.Vec.new U32) := by
    unfold opt.facts.Callers.from_calls_loop3
    rw [loop.eq_1]
    simp only [opt.facts.Callers.from_calls_loop3.body, UScalar.lt_equiv, UScalar.ofNatCore_val_eq,
      Nat.lt_irrefl, ↓reduceIte, bind_ok]
  unfold opt.facts.Callers.from_calls
  rw [h1, bind_ok, hcnt, bind_ok, hlast, bind_ok, hl0, bind_ok]
  change ∃ callers, (do
    let count2 ← opt.facts.Callers.from_calls_loop1 0#usize cnt 0#usize
    let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) count2 0#usize
    let i2 ← lift (UScalar.cast .Usize i1)
    let list ← alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) i2 0#u32
    let fill ← ok (alloc.vec.Vec.new U32)
    let (last2, fill1) ← opt.facts.Callers.from_calls_loop2 0#usize count2 (alloc.vec.Vec.new U32) 0#usize fill
    let list1 ← opt.facts.Callers.from_calls_loop3 0#usize cs last2 0#usize list fill1
    ok ({ start := count2, list := list1 } : opt.facts.Callers)) = ok callers
  rw [hl1, bind_ok, hidx, bind_ok, hcast, bind_ok, hlist, bind_ok, bind_ok, hl2, bind_ok]
  change ∃ callers, (do
    let list1 ← opt.facts.Callers.from_calls_loop3 0#usize cs (alloc.vec.Vec.new U32) 0#usize
      (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32)
    ok ({ start := cnt, list := list1 } : opt.facts.Callers)) = ok callers
  rw [hl3, bind_ok]
  exact ⟨_, rfl⟩

private theorem opt_facts_check_empty :
    ∃ fx, opt.facts.check witnessEmptyCoreProg (alloc.vec.Vec.deref witnessEmptyPlan.value_facts) = ok fx := by
  obtain ⟨bs0, hbs0⟩ := opt_bitset_new_zero
  obtain ⟨fx0, hfx0⟩ := opt_facts_all_any_empty
  have hinfo : ∃ info, opt.facts.CallInfo.new witnessEmptyCoreProg
      (alloc.vec.Vec.with_capacity opt.facts.FunctionCalls 0#usize) = ok info := by
    unfold opt.facts.CallInfo.new opt.facts.CallInfo.new_loop0 opt.facts.CallInfo.new_loop1
      opt.facts.CallInfo.new_loop2 opt.facts.CallInfo.new_loop3
    rw [empty_functions_len]
    dsimp only
    rw [loop.eq_1]
    simp only [opt.facts.CallInfo.new_loop0.body, UScalar.lt_equiv, UScalar.ofNatCore_val_eq,
      Nat.lt_irrefl, ↓reduceIte, bind_ok]
    rw [hbs0, bind_ok]
    rw [loop.eq_1]
    simp only [opt.facts.CallInfo.new_loop1.body, witnessEmptyCoreProg, vec_new_len,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
    rw [loop.eq_1]
    simp only [opt.facts.CallInfo.new_loop2.body, vec_new_len, UScalar.lt_equiv,
      UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
    rw [loop.eq_1]
    simp only [opt.facts.CallInfo.new_loop3.body, UScalar.lt_equiv, UScalar.ofNatCore_val_eq,
      Nat.lt_irrefl, ↓reduceIte, bind_ok]
    obtain ⟨callers, hcallers⟩ := opt_callers_from_calls_empty _
    rw [hcallers, bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨info, hinfo⟩ := hinfo
  have hinst : ∃ fx, opt.facts.check_install_with witnessEmptyCoreProg
      (alloc.vec.Vec.deref witnessEmptyPlan.value_facts) info = ok fx := by
    have hil0 : ∀ exp, opt.facts.install_loop0 witnessEmptyCoreProg.functions
        (alloc.vec.Vec.deref witnessEmptyPlan.value_facts) exp 0#usize
        fx0 bs0 bs0 0#usize = ok (fx0, bs0) := by
      intro exp
      unfold opt.facts.install_loop0
      rw [loop.eq_1]
      simp only [opt.facts.install_loop0.body, witnessEmptyPlan, vec_new_deref_len,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
    have hil1 : opt.facts.install_loop1 witnessEmptyCoreProg.atom_table witnessEmptyCoreProg.functions
        witnessEmptyCoreProg.exports witnessEmptyCoreProg.literals witnessEmptyCoreProg.on_load
        witnessEmptyCoreProg.records 0#usize fx0 bs0 0#usize = ok fx0 := by
      unfold opt.facts.install_loop1
      rw [loop.eq_1]
      simp only [opt.facts.install_loop1.body, UScalar.lt_equiv, UScalar.ofNatCore_val_eq,
        Nat.lt_irrefl, ↓reduceIte, bind_ok]
    unfold opt.facts.check_install_with opt.facts.install
    rw [empty_functions_len]
    dsimp only
    rw [hfx0, bind_ok, hbs0, bind_ok, hil0, bind_ok]
    change ∃ fx, opt.facts.install_loop1 witnessEmptyCoreProg.atom_table witnessEmptyCoreProg.functions
        witnessEmptyCoreProg.exports witnessEmptyCoreProg.literals witnessEmptyCoreProg.on_load
        witnessEmptyCoreProg.records 0#usize fx0 bs0 0#usize = ok fx
    rw [hil1]
    exact ⟨_, rfl⟩
  obtain ⟨fx1, hfx1⟩ := hinst
  have hrunNew : ∃ run : opt.facts.CheckRun,
      opt.facts.CheckRun.new witnessEmptyCoreProg fx1
        (alloc.vec.Vec.with_capacity (alloc.vec.Vec opt.cfg.DefSite) 0#usize) info = ok run ∧
      run.wl.queue = alloc.vec.Vec.new U32 ∧ run.wl.head = 0#usize := by
    unfold opt.facts.CheckRun.new opt.facts.CheckRun.new_loop opt.facts.Worklist.new opt.facts.Marks.new
    rw [empty_functions_len]
    dsimp only
    simp only [hbs0, bind_ok]
    rw [loop.eq_1]
    simp only [opt.facts.CheckRun.new_loop.body, UScalar.lt_equiv, UScalar.ofNatCore_val_eq,
      Nat.lt_irrefl, ↓reduceIte, bind_ok]
    exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨run, hrun, hq, hh⟩ := hrunNew
  unfold opt.facts.check opt.facts.check_loop0 opt.facts.check_loop1 opt.facts.check_loop2
  rw [empty_functions_len]
  dsimp only
  rw [loop.eq_1]
  simp only [opt.facts.check_loop0.body, UScalar.lt_equiv, UScalar.ofNatCore_val_eq,
    Nat.lt_irrefl, ↓reduceIte, bind_ok]
  rw [hinfo, bind_ok, hfx1, bind_ok]
  rw [loop.eq_1]
  simp only [opt.facts.check_loop1.body, UScalar.lt_equiv, UScalar.ofNatCore_val_eq,
    Nat.lt_irrefl, ↓reduceIte, bind_ok]
  rw [loop.eq_1]
  simp only [opt.facts.check_loop2.body, UScalar.lt_equiv, UScalar.ofNatCore_val_eq,
    Nat.lt_irrefl, ↓reduceIte, bind_ok]
  rw [hrun, bind_ok]
  have hstep : opt.facts.CheckRun.step run witnessEmptyCoreProg none = ok (false, run) := by
    unfold opt.facts.CheckRun.step
    simp only [hq, hh, vec_new_len, ge_iff_le, UScalar.le_equiv, UScalar.ofNatCore_val_eq,
      Nat.le_refl, ↓reduceIte]
  have hbodyT : opt.facts.CheckRun.finish_loop0.body witnessEmptyCoreProg run true =
      ok (cont (run, false)) := by
    unfold opt.facts.CheckRun.finish_loop0.body
    simp only [↓reduceIte, hstep, bind_ok]
    rfl
  have hbodyF : opt.facts.CheckRun.finish_loop0.body witnessEmptyCoreProg run false =
      ok (done run) := by
    unfold opt.facts.CheckRun.finish_loop0.body
    simp only [Bool.false_eq_true, ↓reduceIte]
  have hfl0 : opt.facts.CheckRun.finish_loop0 run witnessEmptyCoreProg true = ok run := by
    unfold opt.facts.CheckRun.finish_loop0
    rw [loop.eq_1]
    dsimp only
    rw [hbodyT, bind_ok]
    dsimp only
    rw [loop.eq_1]
    dsimp only
    rw [hbodyF, bind_ok]
  have hfl1 : opt.facts.CheckRun.finish_loop1 run witnessEmptyCoreProg 0#usize = ok run := by
    unfold opt.facts.CheckRun.finish_loop1
    rw [loop.eq_1]
    simp only [opt.facts.CheckRun.finish_loop1.body, empty_functions_len, UScalar.lt_equiv,
      UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte, bind_ok]
  unfold opt.facts.CheckRun.finish
  simp only [hfl0, hfl1, bind_ok]
  exact ⟨_, rfl⟩

private theorem opt_stats_default_ok :
    ∃ st : opt.OptStats, opt.OptStats.Insts.CoreDefaultDefault.default = ok st ∧ st.fell_back = false := by
  unfold opt.OptStats.Insts.CoreDefaultDefault.default
    opt.escape.EscapeStats.Insts.CoreDefaultDefault.default
    core.default.DefaultBool.default
  simp only [bind_ok]
  exact ⟨_, rfl, rfl⟩

private theorem opt_begin_empty :
    ∃ run : opt.OptRun,
      opt.opt_begin witnessEmptyCoreProg witnessEmptyPlan = ok (.Ok run) ∧
      run.p = witnessEmptyCoreProg ∧
      run.st.fell_back = false ∧
      run.empty = true ∧
      run.fell_back = false := by
  obtain ⟨fx0, hfx0⟩ := opt_facts_check_empty
  obtain ⟨fx1, hfx1⟩ := opt_facts_all_any_empty
  obtain ⟨st, hst, hstFb⟩ := opt_stats_default_ok
  obtain ⟨bs, hbs⟩ := opt_bitset_new_zero
  unfold opt.opt_begin opt.opt_begin_checked opt.opt_begin_with_facts
  rw [opt_wf_check_empty, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hfx0, hst]
  have hempty : alloc.vec.Vec.is_empty witnessEmptyCoreProg.functions = ok true := rfl
  rw [hempty, bind_ok]
  simp only [↓reduceIte, Pipeline.clone_program, hfx1, hbs, bind_ok]
  exact ⟨_, rfl, rfl, hstFb, rfl, rfl⟩

/-- Pure-symbolic (zero-`cbv`) execution proof of the real Aeneas-extracted
`BeamcCore.Opt.opt.optimize_program_with_stats` on `witnessEmptyCoreProg`. -/
theorem witnessEmpty_optimize_program_with_stats :
    ∃ stats : opt.OptStats,
      opt.optimize_program_with_stats witnessEmptyCoreProg witnessEmptyPlan =
        ok (.Ok (witnessEmptyCoreProg, stats)) ∧
      stats.fell_back = false := by
  obtain ⟨run0, hbegin, hp0, hstFb0, hempty0, hfb0⟩ := opt_begin_empty
  unfold opt.optimize_program_with_stats opt.optimize_program_with_verify
  rw [hbegin, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  generalize hrun : ({ run0 with st := { run0.st with opt_verify_on := false } } : opt.OptRun) = run
  have hp : run.p = witnessEmptyCoreProg := by rw [← hrun]; exact hp0
  have hstFb : run.st.fell_back = false := by rw [← hrun]; exact hstFb0
  have hempty : run.empty = true := by rw [← hrun]; exact hempty0
  have hfb : run.fell_back = false := by rw [← hrun]; exact hfb0
  have hskip : opt.skip run = ok true := by
    unfold opt.skip
    simp [hempty, hfb]
  have hfold : opt.opt_fold run = ok run := by
    unfold opt.opt_fold
    simp [hskip, bind_ok]
  have hchk : opt.opt_checkpoint run = ok run := by
    unfold opt.opt_checkpoint
    simp [hskip, bind_ok]
  have hinline : opt.opt_inline_tco run = ok run := by
    unfold opt.opt_inline_tco
    simp [hskip, bind_ok]
  have hsroa : opt.opt_sroa_dualabi run witnessEmptyPlan = ok run := by
    unfold opt.opt_sroa_dualabi
    simp [hskip, bind_ok]
  obtain ⟨bs64, hbs64⟩ := opt_bitset_new_64
  have hadd64 : alloc.vec.Vec.len run.p.functions + 64#usize = ok 64#usize := by
    rw [hp, empty_functions_len]
    exact usize_add_zero 64#usize
  have hskip64 : opt.skip { run with no_spec := bs64 } = ok true := by
    unfold opt.skip
    simp [hempty, hfb]
  have hprep : opt.opt_prepare_rounds run = ok { run with no_spec := bs64 } := by
    unfold opt.opt_prepare_rounds
    dsimp only
    rw [hadd64, bind_ok, hbs64, bind_ok, hskip64, bind_ok]
    rfl
  have hrounds : opt.rounds_enabled { run with no_spec := bs64 } = ok false := by
    unfold opt.rounds_enabled
    simp [hskip64, bind_ok]
  have hfin : opt.opt_finish { run with no_spec := bs64 } witnessEmptyCoreProg witnessEmptyPlan =
      ok (witnessEmptyCoreProg, run.st) := by
    unfold opt.opt_finish
    simp only [hskip64, bind_ok, ↓reduceIte]
    rw [result_empty { run with no_spec := bs64 } witnessEmptyCoreProg true hempty, hp]
  simp only [hfold, hchk, hinline, hsroa, hprep, hrounds, Bool.false_eq_true, ↓reduceIte, hfin,
    bind_ok]
  exact ⟨run.st, rfl, hstFb⟩

/-- Pure-symbolic (zero-`cbv`) execution proof of the real Aeneas-extracted
`BeamcCore.Opt.opt.optimize_program` on `witnessEmptyCoreProg`. -/
theorem witnessEmpty_optimize_program :
    opt.optimize_program witnessEmptyCoreProg witnessEmptyPlan =
      ok (.Ok witnessEmptyCoreProg) := by
  obtain ⟨stats, hrun, _⟩ := witnessEmpty_optimize_program_with_stats
  unfold opt.optimize_program
  rw [hrun, bind_ok]
  rfl

/-! ## Section 2: Concrete Dual-Behavior `FullSsa.Program` (Non-Empty Finite Trace + Non-Empty `InfiniteRun`) -/

/-- A concrete 2-module `FullSsa.Program` exhibiting both:
- Module 0, PC 0: returns `.int 42` in 1 step (non-empty finite observable trace `[.evReturn (.int 42)]`);
- Module 1, PC 0: unconditional self-loop back-edge `branch 0` (non-empty `InfiniteRun`). -/
def witnessDualBehaviorProg : FullSsa.Program where
  blocks := fun
    | 0 => #[.control (.ret (.constant (.int 42)))]
    | 1 => #[.control (.branch 0)]
    | _ => #[]
  atomTable := []
  funs := fun _ _ => none
  exports := fun _ _ _ => .undefined

/-- Non-empty finite observable trace witness: starting at `⟨0, 0⟩`,
`witnessDualBehaviorProg` produces `[Event.evReturn (.int 42)]`. -/
theorem witnessDualBehavior_finite_trace {World : Type} (runtime : Runtime World)
    (process : Process World) :
    executionTraces runtime witnessDualBehaviorProg (State.initial ⟨0, 0⟩ process [])
      [Event.evReturn (.int 42)] := by
  have hstep : FullSsa.step runtime witnessDualBehaviorProg (State.initial ⟨0, 0⟩ process []) =
      .done [Event.evReturn (.int 42)] (.returned (.int 42)) := by
    simp [FullSsa.step, witnessDualBehaviorProg, State.initial, State.currentModule,
      exec, execTerm, Operand.read, returnValue, returnValues]
  exact ⟨1, by simp [TracedStep.run, hstep]⟩

private def witnessSpinReds (slice init : Nat) : Nat → Nat
  | 0 => init
  | k + 1 => (Spec.charge slice (witnessSpinReds slice init k) 1).2

/-- Non-empty `InfiniteRun` witness: starting at `⟨1, 0⟩`,
`witnessDualBehaviorProg` executes infinitely with genuine reduction charging. -/
theorem witnessDualBehavior_infiniteRun {World : Type} (runtime : Runtime World)
    (process : Process World) :
    ∃ states events,
      InfiniteRun (FullSsa.step runtime witnessDualBehaviorProg)
        (State.initial ⟨1, 0⟩ process []) states events := by
  let stateAt (k : Nat) : State World :=
    State.initial ⟨1, 0⟩ { process with reds := witnessSpinReds runtime.sliceReds process.reds k } []
  let eventAt (k : Nat) : Trace :=
    (Spec.charge runtime.sliceReds (witnessSpinReds runtime.sliceReds process.reds k) 1).1
  refine ⟨stateAt, eventAt, rfl, fun k => ?_⟩
  simp [stateAt, eventAt, witnessSpinReds, FullSsa.step, witnessDualBehaviorProg,
    State.initial, State.currentModule, exec, execTerm, jump, State.charge, State.atPc]

/-! ## Section 3: Non-Vacuous `PassFullTraceRefinements` & End-to-End Driver Witnesses -/

private theorem eq_matchStep {World : Type} (runtime : Runtime World) (prog : Program)
    (s : State World) :
    MatchStep (FullSsa.step runtime prog) Eq s (FullSsa.step runtime prog s) := by
  cases h : FullSsa.step runtime prog s with
  | next output t' =>
    exact ⟨output, t', by simpa only [List.append_nil] using Steps.next h (.refl t'), rfl, rfl⟩
  | done output final =>
    exact ⟨[], output, s, .refl s, h, rfl⟩
  | blocked output target =>
    exact ⟨[], output, s, target, .refl s, h, rfl, rfl⟩
  | stuck =>
    trivial

private theorem eq_step_progress {World : Type} (runtime : Runtime World) (prog : Program)
    (s : State World) {output : Trace} {t' : State World}
    (hstep : FullSsa.step runtime prog s = .next output t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime prog) s n trace s' ∧
      s' = t' ∧
      eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
      (n = 0 → (0 : Nat) < 0) :=
  ⟨1, output ++ [], t', Segment.cons hstep (.nil t'), rfl, by rw [List.append_nil],
    fun h => by omega⟩

/-- Concrete non-vacuous `PassFullTraceRefinements` inhabitant for any fixed
`(prog, init)` interpretation, demonstrating that every pass field (including
all constructor-dispatched `*Ranked*` links) is satisfiable without `sorry`. -/
theorem identity_passFullTraceRefinements {World : Type} (runtime : Runtime World)
    (prog : Program) (init : State World) :
    PassFullTraceRefinements runtime (fun _ => prog) (fun _ => init) where
  projection _ := FullTraceRefines.refl runtime prog init
  cleanup _ _ := FullTraceRefines.refl runtime prog init
  fold _ := FullTraceRefines.refl runtime prog init
  inlineSite _ := ⟨{
    related := Eq
    rank := fun _ _ => 0
    entry := rfl
    sites := fun _ s t _ h => by
      subst h
      exact .retained (eq_matchStep runtime prog s) (fun hstep => eq_step_progress runtime prog s hstep)
  }⟩
  resume _ _ := FullTraceRefines.refl runtime prog init
  tco _ := FullTraceRefines.refl runtime prog init
  hoist _ _ := FullTraceRefines.refl runtime prog init
  sroa _ := ⟨{
    related := Eq
    rank := fun _ _ => 0
    entry := rfl
    cover := fun s t _ h => by
      subst h
      exact .retained (eq_matchStep runtime prog s) (fun hstep => eq_step_progress runtime prog s hstep)
  }⟩
  dualAbi _ _ := ⟨{
    related := Eq
    rank := fun _ _ => 0
    entry := rfl
    cover := fun s t _ h => by
      subst h
      exact .retained (eq_matchStep runtime prog s) (fun hstep => eq_step_progress runtime prog s hstep)
  }⟩
  compare _ := FullTraceRefines.refl runtime prog init
  phis _ := FullTraceRefines.refl runtime prog init
  unbox _ := FullTraceRefines.refl runtime prog init
  specLoops _ := FullTraceRefines.refl runtime prog init
  peephole _ := FullTraceRefines.refl runtime prog init
  gvn _ := FullTraceRefines.refl runtime prog init
  licm _ := FullTraceRefines.refl runtime prog init
  sink _ _ := FullTraceRefines.refl runtime prog init
  redirect _ := ⟨{
    related := Eq
    rank := fun _ _ => 0
    entry := rfl
    cover := fun s t _ h => by
      subst h
      exact .retained (eq_matchStep runtime prog s) (fun hstep => eq_step_progress runtime prog s hstep)
  }⟩
  specReturn _ := ⟨{
    related := Eq
    rank := fun _ _ => 0
    entry := rfl
    sites := fun _ s t _ h => by
      subst h
      exact .retained (eq_matchStep runtime prog s) (fun hstep => eq_step_progress runtime prog s hstep)
  }⟩
  forward _ _ := FullTraceRefines.refl runtime prog init

/-- Dual-behavior refinement witness combining:
1. real driver control-flow execution on 0-function `witnessEmptyCoreProg`
   (`opt.optimize_program_with_stats witnessEmptyCoreProg witnessEmptyPlan = ok (.Ok (witnessEmptyCoreProg, stats))`,
   `run.empty = true`, `stats.fell_back = false`, pure symbolic, zero `cbv`);
2. under the constant interpretation `prog := fun _ => witnessDualBehaviorProg`,
   `FullTraceRefines` at both entrypoints via `extracted_optimize_program_with_stats_fullTraceRefines`;
3. a **non-empty finite observable trace** `executionTraces runtime prog init0 [Event.evReturn (.int 42)]`;
4. a **non-empty `InfiniteRun`** (matching target & source infinite runs with identical `VisiblePrefix`es). -/
theorem witness_real_optimize_program_with_stats_dual_behavior
    {World : Type} (runtime : Runtime World) (process : Process World) :
    let prog : ssa.SsaProgram → Program := fun _ => witnessDualBehaviorProg
    let init0 : ssa.SsaProgram → State World := fun _ => State.initial ⟨0, 0⟩ process []
    let init1 : ssa.SsaProgram → State World := fun _ => State.initial ⟨1, 0⟩ process []
    ∃ stats : opt.OptStats,
      opt.optimize_program_with_stats witnessEmptyCoreProg witnessEmptyPlan =
        ok (.Ok (witnessEmptyCoreProg, stats)) ∧
      stats.fell_back = false ∧
      FullTraceRefines runtime (prog witnessEmptyCoreProg) (prog witnessEmptyCoreProg)
        (init0 witnessEmptyCoreProg) (init0 witnessEmptyCoreProg) ∧
      executionTraces runtime (prog witnessEmptyCoreProg) (init0 witnessEmptyCoreProg)
        [Event.evReturn (.int 42)] ∧
      FullTraceRefines runtime (prog witnessEmptyCoreProg) (prog witnessEmptyCoreProg)
        (init1 witnessEmptyCoreProg) (init1 witnessEmptyCoreProg) ∧
      (∃ targetStates targetEvents sourceStates sourceEvents,
        InfiniteRun (FullSsa.step runtime (prog witnessEmptyCoreProg))
          (init1 witnessEmptyCoreProg) targetStates targetEvents ∧
        InfiniteRun (FullSsa.step runtime (prog witnessEmptyCoreProg))
          (init1 witnessEmptyCoreProg) sourceStates sourceEvents ∧
        ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix targetEvents visible) := by
  dsimp only
  obtain ⟨stats, hrun, hfb⟩ := witnessEmpty_optimize_program_with_stats
  have hft0 := extracted_optimize_program_with_stats_fullTraceRefines runtime
    (identity_passFullTraceRefinements runtime witnessDualBehaviorProg (State.initial ⟨0, 0⟩ process []))
    hrun
  have hft1 := extracted_optimize_program_with_stats_fullTraceRefines runtime
    (identity_passFullTraceRefinements runtime witnessDualBehaviorProg (State.initial ⟨1, 0⟩ process []))
    hrun
  have hfin := witnessDualBehavior_finite_trace runtime process
  obtain ⟨ts, te, hinfT⟩ := witnessDualBehavior_infiniteRun runtime process
  obtain ⟨ss, se, hinfS, hvis⟩ := hft1.infinite ts te hinfT
  exact ⟨stats, hrun, hfb, hft0, hfin, hft1, ⟨ts, te, ss, se, hinfT, hinfS, hvis⟩⟩

/-- Concrete empty export table for `CoreToFullSsa.program` lowering of `witnessEmptyCoreProg`. -/
def witnessEmptyExports : Exports := fun _ _ _ => .undefined

theorem witnessEmptyCoreProg_lowered :
    ∃ full : Program, CoreToFullSsa.program witnessEmptyCoreProg witnessEmptyExports = some full :=
  ⟨_, by simp only [CoreToFullSsa.program, witnessEmptyCoreProg, alloc.vec.Vec.new]; rfl⟩

/-- Concrete `ProductionOptStage.ofRealOptimizeProgramWithStatsFullTrace`
constructor inhabitance witness on 0-function `witnessEmptyCoreProg` lowered
through `CoreToFullSsa.program` with empty export table `witnessEmptyExports`. -/
theorem witness_productionOptStage_ofRealOptimizeProgramWithStatsFullTrace
    (contract : ProgramPassContract) :
    ∃ full : Program,
      CoreToFullSsa.program witnessEmptyCoreProg witnessEmptyExports = some full ∧
      ProductionOptStage contract full full := by
  obtain ⟨full, hlow⟩ := witnessEmptyCoreProg_lowered
  obtain ⟨stats, hrun, _⟩ := witnessEmpty_optimize_program_with_stats
  refine ⟨full, hlow, ProductionOptStage.ofRealOptimizeProgramWithStatsFullTrace
    hrun (fun _ => full) hlow hlow rfl rfl (fun _ => rfl)
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      rw [ht] at hs
      cases hs
      exact ⟨fun _ => State.initial _ process call.args, rfl, rfl,
        identity_passFullTraceRefinements runtime full
          (State.initial _ process call.args)⟩)⟩

/-! ## Section 4: Non-Empty 1-Function, 1-Export `SsaProgram` Real `CoreToFullSsa` + `ExportedCall` Witness -/

/-- Single basic block `b0`: `v0 := ConstSmall 42; return v0`. -/
def witnessConst42Block : ssa.SsaBlock where
  id := 0#u32
  params := alloc.vec.Vec.new _
  instrs := alloc.vec.Vec.from [.ConstSmall 0#u32 42#i64] (by scalar_tac)
  term := .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac))

/-- Concrete boxed 0-arity exported function `m:f/0` returning integer `42`. -/
def witnessConst42Fn : ssa.SsaFunction where
  id := 0#u32
  mod_atom := 0#u32
  fun_atom := 1#u32
  arity := 0#u16
  conv := .Boxed
  param_types := alloc.vec.Vec.new _
  ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  blocks := alloc.vec.Vec.from [witnessConst42Block] (by scalar_tac)
  val_types := alloc.vec.Vec.from [.Term] (by scalar_tac)

/-- Concrete non-empty `ssa.SsaProgram` with 1 function (`m:f/0`) and 1 export. -/
def witnessConst42Prog : ssa.SsaProgram where
  atom_table := alloc.vec.Vec.from ["m", "f"] (by scalar_tac)
  functions := alloc.vec.Vec.from [witnessConst42Fn] (by scalar_tac)
  exports := alloc.vec.Vec.from [(0#u32, 1#u32, 0#u32, 0#u32)] (by scalar_tac)
  literals := alloc.vec.Vec.new _
  on_load := alloc.vec.Vec.new _
  records := alloc.vec.Vec.new _

/-- Real exported call `m:f/0` targeting `witnessConst42Prog`. -/
def witnessConst42Call : ExportedCall where
  modAtom := 0
  funAtom := 1
  args := []

theorem witnessConst42Prog_nonempty :
    witnessConst42Prog.functions.val.length = 1 ∧
    witnessConst42Prog.exports.val.length = 1 := ⟨rfl, rfl⟩

/-- Purely symbolic (0 `cbv`) `CoreToFullSsa.program` lowering of the non-empty
1-function, 1-export `witnessConst42Prog`, exposing the actual lowered `FullSsa`
blocks and real `ExportedCall` entry resolution (`some ⟨0, 0⟩`). -/
theorem witnessConst42_lowered :
    ∃ full : Program,
      CoreToFullSsa.program witnessConst42Prog witnessEmptyExports = some full ∧
      full.blocks 0 =
        #[.prim ⟨.move, [.constant (.int 42)], [CoreToFullSsa.slot [] 0#u32], none⟩,
          .control (.retMany [CoreToFullSsa.operand [] 0#u32])] ∧
      witnessConst42Call.ValidFor full ∧
      witnessConst42Call.entry full = some ⟨0, 0⟩ := by
  have hSome : (CoreToFullSsa.program witnessConst42Prog witnessEmptyExports).isSome = true := rfl
  let full := (CoreToFullSsa.program witnessConst42Prog witnessEmptyExports).get hSome
  refine ⟨full, (Option.some_get hSome).symm, rfl, (fun _ h => by cases h), rfl⟩

/-- End-to-end pure-symbolic (0 `cbv`) non-empty execution witness:
`witnessConst42Prog` lowers via `CoreToFullSsa.program` (not a constant map) to
a real `FullSsa.Program` whose exported call `m:f/0` resolves to `⟨0, 0⟩`, is
`ProgramReachable`, and executes in 2 machine steps to `[Event.evReturn (.int 42)]`. -/
theorem witnessConst42_exportedCall_executes
    {World : Type} (runtime : Runtime World) (process : Process World) :
    ∃ full : Program,
      CoreToFullSsa.program witnessConst42Prog witnessEmptyExports = some full ∧
      witnessConst42Call.ValidFor full ∧
      witnessConst42Call.entry full = some ⟨0, 0⟩ ∧
      ProgramReachable runtime full (State.initial ⟨0, 0⟩ process witnessConst42Call.args) ∧
      executionTraces runtime full (State.initial ⟨0, 0⟩ process witnessConst42Call.args)
        [Event.evReturn (.int 42)] := by
  obtain ⟨full, hlow, hblocks, hvalid, hentry⟩ := witnessConst42_lowered
  refine ⟨full, hlow, hvalid, hentry, .entry witnessConst42Call process ⟨0, 0⟩ hvalid hentry, ?_⟩
  let s0 : State World := State.initial ⟨0, 0⟩ process []
  let r0 : Nat := CoreToFullSsa.slot [] 0#u32
  let s1 : State World := s0.advance.withRegs (s0.frame.regs.write r0 (.int 42))
  have hstep0 : FullSsa.step runtime full s0 = .next [] s1 := by
    unfold FullSsa.step
    change (match (full.blocks 0)[0]? with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime full s0 block) = _
    rw [hblocks]
    simp [FullSsa.exec, FullSsa.execPrim, Operand.read, Prim.eval, bindResults, s0, s1, r0]
  have hstep1 : FullSsa.step runtime full s1 =
      .done [Event.evReturn (.int 42)] (.returned (.int 42)) := by
    unfold FullSsa.step
    change (match (full.blocks 0)[1]? with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime full s1 block) = _
    rw [hblocks]
    simp [FullSsa.exec, FullSsa.execTerm, CoreToFullSsa.operand, Operand.read,
      RegFile.write, returnValues, s1, s0, r0, State.advance, State.atPc,
      State.withRegs, State.initial]
  change executionTraces runtime full s0 [Event.evReturn (.int 42)]
  exact ⟨2, by simp [TracedStep.run, hstep0, hstep1]⟩

end BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTraceWitness

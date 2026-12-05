import BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTrace

/-! # Concrete Non-Vacuous Inhabitance Witnesses for Real `opt.optimize_program_with_stats` → `FullTraceRefines`

Provides **zero-`cbv`**, **zero-`*Cbv`-dependency**, purely symbolic concrete
witnesses establishing non-vacuity and inhabitance of the driver refinement
theorems, explicitly separating four distinct facts:

1. **Real driver control-flow execution on 0-function `witnessEmptyCoreProg`**
   (`witnessEmpty_optimize_program_with_stats`, `witnessEmpty_optimize_program`):
   purely symbolically proves that `BeamcCore.Opt.opt.optimize_program_with_stats`
   executes through `wf.check_program`, `facts.check`, `opt_begin`, and the
   empty-program fast path (`run.empty = true`) to `ok (.Ok (witnessEmptyCoreProg, stats))`
   with `stats.fell_back = false`.
2. **Pass-level & `CoreProjectionDriverInputs` inhabitance**
   (`identity_passFullTraceRefinements`, `witnessEmpty_coreProjectionDriverInputs`,
   `witness_real_optimize_program_with_stats_coreProjection`):
   - proves `PassFullTraceRefinements` (including all constructor-dispatched
     `*Ranked*` links: `InlineRankedSite`/`InlineRankedLinked`, `SroaRankedLink`,
     `DualAbiRankedLinked`, `SpecretRankedSite`/`SpecretRankedLinked`) is
     non-vacuously inhabited;
   - proves the invariant-guarded `CoreProjectionDriverInputs` (with
     `Inv := fun p => p = witnessEmptyCoreProg`) is non-vacuously inhabited and
     instantiates `extracted_optimize_program_with_stats_coreProjection_fullTraceRefines`
     on `witnessEmptyCoreProg` (ruling out vacuous/unsatisfiable premises).
3. **Dual-behavior finite + infinite trace witness under constant interpretation**
   (`witness_real_optimize_program_with_stats_dual_behavior`):
   under the constant interpretation `prog := fun _ => witnessDualBehaviorProg`,
   instantiates `extracted_optimize_program_with_stats_fullTraceRefines` together
   with **both** a non-empty finite observable trace (`[Event.evReturn (.int 42)]`)
   and a non-empty `InfiniteRun`.
4. **`ProductionOptStage` constructor inhabitance on empty exports**
   (`witness_productionOptStage_ofRealOptimizeProgramWithStatsFullTrace`):
   instantiates `ProductionOptStage.ofRealOptimizeProgramWithStatsFullTrace` on
   `CoreToFullSsa.program witnessEmptyCoreProg witnessEmptyExports`.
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
  have hglob : opt.wf.check_program_globals witnessEmptyCoreProg = ok (.Ok ()) := by
    have hglob_aux : ∀ (t1 : Aeneas.Std.Result (core.result.Result Unit BeamcCore.Opt.CompileError))
        (t2 : Usize → Aeneas.Std.Result (core.result.Result Unit BeamcCore.Opt.CompileError)),
        (if 0#usize < witnessEmptyCoreProg.functions.len then t1
         else do
           let e ← opt.wf.check_program_globals_loop1 witnessEmptyCoreProg.atom_table
             witnessEmptyCoreProg.functions witnessEmptyCoreProg.exports witnessEmptyCoreProg.literals
             witnessEmptyCoreProg.on_load witnessEmptyCoreProg.records 0#usize
           if e < witnessEmptyCoreProg.exports.len then t2 e
           else ok (core.result.Result.Ok ())) = ok (.Ok ()) := by
      intro t1 t2
      rw [hgl1]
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
  obtain ⟨run, hbegin, hp, hstFb, hempty, hfb⟩ := opt_begin_empty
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
  unfold opt.optimize_program_with_stats
  rw [hbegin, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    hfold, hchk, hinline, hsroa, hprep, hrounds, Bool.false_eq_true, ↓reduceIte, hfin]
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

/-! ## Section 4: Concrete Non-Vacuous `CoreProjectionDriverInputs` Inhabitance Witness -/

private theorem fail_ne_ok {α : Type} {e : Error} {x : α} (h : fail e = ok x) : False := by
  have h1 : Aeneas.Std.WP.spec (ok x) (fun _ => True) := (Aeneas.Std.WP.spec_ok x).mpr trivial
  rw [← h] at h1
  exact (Aeneas.Std.WP.spec_fail e).mp h1

private theorem vec_index_empty_false {T : Type} {v : alloc.vec.Vec T} {i : Usize} {x : T}
    (hv : v.val = [])
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x) : False := by
  have hlt : ¬ (i.val < v.val.length) := by simp [hv]
  have hnone : v.val[i.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
  have hfail : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i =
      fail Error.arrayOutOfBounds := by
    change (match v.val[i.val]? with | none => fail Error.arrayOutOfBounds | some y => ok y) = _
    rw [hnone]
  exact fail_ne_ok (hfail.symm.trans h)

private theorem vec_index_mut_empty_false {T : Type} {v : alloc.vec.Vec T} {i : Usize}
    {x : T} {back : T → alloc.vec.Vec T}
    (hv : v.val = [])
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (x, back)) :
    False := by
  unfold alloc.vec.Vec.index_mut at h
  obtain ⟨⟨y, _⟩, h1, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (do let z ← Slice.index_usize v.slice i; ok (z, Slice.set v.slice i)) = _ at h1
  obtain ⟨z, hz, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  exact vec_index_empty_false hv hz

private theorem unbox_ints_empty_false {p q : ssa.SsaProgram} {fi : Usize}
    {facts next : opt.facts.Facts} {n : U32}
    (hp : p.functions.val = [])
    (h : opt.unbox.unbox_ints p fi facts = ok (n, q, next)) : False := by
  unfold opt.unbox.unbox_ints at h
  obtain ⟨_, hidx, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  exact vec_index_empty_false hp hidx

private theorem sroa_empty_eq {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {done1 done2 : opt.util.BitSet}
    {wrappers wrappers2 : alloc.vec.Vec U32} {n : U32}
    (hp : p.functions.val = [])
    (h : opt.sroa.sroa p facts plans done1 wrappers = ok (n, q, next, done2, wrappers2)) :
    q = p := by
  unfold opt.sroa.sroa at h
  obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  unfold opt.sroa.sroa_loop1 at h
  refine loop_partial _ (fun (cur, _, _, _, _, _) => cur = p)
    (fun (_, out, _, _, _) => out = p) ?_ _ rfl _ h
  rintro ⟨cur, _, _, _, _, _⟩ hcur
  subst hcur
  constructor
  · intro out stop
    simp only [opt.sroa.sroa_loop1.body] at stop
    split at stop
    · simp [BeamcProofs.Ssa.bind_eq_ok] at stop
    · cases ok_injective stop; rfl
  · rintro ⟨nextP, _, _, _, _, _⟩ adv
    simp only [opt.sroa.sroa_loop1.body] at adv
    split at adv
    · obtain ⟨_, _, adv⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp adv
      obtain ⟨fi, _, adv⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp adv
      have hnot : ¬ (fi < alloc.vec.Vec.len cur.functions) := by
        simp [UScalar.lt_equiv, alloc.vec.Vec.len, hp]
      simp only [hnot, ↓reduceIte, bind_ok] at adv
      obtain ⟨_, _, sv⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp adv
      cases ok_injective sv
      rfl
    · cases ok_injective adv

private theorem dual_abi_empty_eq {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    {ws : Slice witness.FuncTypeWitness} {done1 done2 : opt.util.BitSet}
    {specs : alloc.vec.Vec opt.dualabi.Spec}
    (hp : p.functions.val = [])
    (h : opt.dualabi.dual_abi p facts ws done1 = ok (specs, q, next, done2)) :
    q = p := by
  unfold opt.dualabi.dual_abi opt.dualabi.dual_abi_loop at h
  refine loop_partial _ (fun (cur, _, _, _, _) => cur = p)
    (fun (_, out, _, _) => out = p) ?_ _ rfl _ h
  rintro ⟨cur, _, _, _, _⟩ hcur
  subst hcur
  constructor
  · intro out stop
    simp only [opt.dualabi.dual_abi_loop.body] at stop
    split at stop
    · simp [BeamcProofs.Ssa.bind_eq_ok] at stop
    · cases ok_injective stop; rfl
  · rintro ⟨nextP, _, _, _, _⟩ adv
    simp only [opt.dualabi.dual_abi_loop.body] at adv
    split at adv
    · obtain ⟨_, _, adv⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp adv
      obtain ⟨fi, _, adv⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp adv
      have hnot : ¬ (fi < alloc.vec.Vec.len cur.functions) := by
        simp [UScalar.lt_equiv, alloc.vec.Vec.len, hp]
      simp only [hnot, ↓reduceIte, bind_ok] at adv
      obtain ⟨_, _, sv⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp adv
      cases ok_injective sv
      rfl
    · cases ok_injective adv

private theorem redirect_all_empty_eq {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    {specs : Slice opt.dualabi.Spec}
    (hp : p.functions.val = [])
    (h : opt.dualabi.redirect_all p facts specs = ok (q, next)) :
    q = p := by
  unfold opt.dualabi.redirect_all at h
  obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  unfold opt.dualabi.redirect_all_loop0 at h
  rw [loop.eq_1] at h
  have hnot : ¬ (0#usize < alloc.vec.Vec.len p.functions) := by
    simp [UScalar.lt_equiv, alloc.vec.Vec.len, hp]
  simp only [opt.dualabi.redirect_all_loop0.body, hnot, ↓reduceIte, bind_ok] at h
  cases ok_injective h
  rfl

/-- Concrete non-vacuous inhabitant of the invariant-guarded
`CoreProjectionDriverInputs` with `Inv := fun p => p = witnessEmptyCoreProg`,
proving that `CoreProjectionDriverInputs` is genuinely satisfiable (not `False`)
under `coreProgram` + `coreInitial`. -/
theorem witnessEmpty_coreProjectionDriverInputs {World : Type} (runtime : Runtime World)
    (external : Exports) (fallback : Program) (entry : Program → State World) :
    CoreProjectionDriverInputs runtime external fallback entry (fun p => p = witnessEmptyCoreProg) where
  projected {p} hp := by
    subst hp
    exact ⟨_, by simp only [CoreToFullSsa.program, witnessEmptyCoreProg, alloc.vec.Vec.new]; rfl⟩
  escapeInv {p q _ _ _ _} hp ran := by
    subst hp
    have ⟨hqEq, hrows⟩ := (EscapeFlags.apply_rows ran).1
    have hlen := hrows.length_eq
    have hnil : q.functions.val = [] := List.eq_nil_of_length_eq_zero (by simpa [witnessEmptyCoreProg, alloc.vec.Vec.new] using hlen.symm)
    have hfn : q.functions = witnessEmptyCoreProg.functions := alloc.vec.Vec.ext _ _ hnil
    rw [hqEq, hfn]
  finishFlagsInv {before after plan} hp ran := by
    unfold opt.opt_finish_flags at ran
    obtain ⟨_, _, next⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ran
    split at next
    · cases ok_injective next; exact hp
    · obtain ⟨⟨_, outProg⟩, sanitized, saved⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp next
      cases ok_injective saved
      have ⟨hqEq, hrows⟩ := (EscapeFlags.sanitize_flags_rows sanitized).1
      have hlen := hrows.length_eq
      have hnil : outProg.functions.val = [] := List.eq_nil_of_length_eq_zero
        (by simpa [hp, witnessEmptyCoreProg, alloc.vec.Vec.new] using hlen.symm)
      have hfn : outProg.functions = witnessEmptyCoreProg.functions := alloc.vec.Vec.ext _ _ hnil
      dsimp only
      rw [hqEq, hp, hfn]
  cleanup {p _ _ _} hp selected _ := by
    subst hp; simp [witnessEmptyCoreProg, alloc.vec.Vec.new] at selected
  fold {p _ _ _ _ _} hp ran := by
    subst hp
    unfold opt.fold.fold_function at ran
    obtain ⟨_, _, ran⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ran
    obtain ⟨_, hidx, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ran
    exact (vec_index_empty_false rfl hidx).elim
  inlineSite {p _ _ _ _} edit hp := by
    subst hp
    have hlt := (List.getElem?_eq_some_iff.mp edit.callerRow).1
    simp [witnessEmptyCoreProg, alloc.vec.Vec.new] at hlt
  tco {p _ _ _ _ _} hp ran := by
    subst hp
    unfold opt.tco.tco at ran
    obtain ⟨_, hidx, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ran
    exact (vec_index_empty_false rfl hidx).elim
  hoistInv {p _ _ _ _ _ _} hp selected _ := by
    subst hp; simp [witnessEmptyCoreProg, alloc.vec.Vec.new] at selected
  hoist {p _ _ _ _ _ _} _ hp hlt := by
    subst hp; simp [witnessEmptyCoreProg, alloc.vec.Vec.new] at hlt
  sroa {p _ _ _ _ _ _ _ _ _} hp ran := by
    subst hp
    have hq := sroa_empty_eq rfl ran
    subst hq
    exact ⟨rfl, FullTraceRefines.refl runtime _ _⟩
  dualAbi {p _ _ _ _ _ _ _} hp ran := by
    subst hp
    have hq := dual_abi_empty_eq rfl ran
    subst hq
    exact ⟨rfl, FullTraceRefines.refl runtime _ _⟩
  phis {p _ _ _ _ _} hp ran := by
    subst hp
    unfold opt.sroa.sroa_phis opt.sroa.sroa_phis_loop0 at ran
    rw [loop.eq_1] at ran
    obtain ⟨_, hstep, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ran
    simp only [opt.sroa.sroa_phis_loop0.body, ↓reduceIte] at hstep
    have hlt : (0#i32 < 64#i32) := by decide
    simp only [hlt, ↓reduceIte] at hstep
    obtain ⟨_, _, hstep⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstep
    obtain ⟨_, hidx, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstep
    exact (vec_index_empty_false rfl hidx).elim
  unboxIntsInv stages hp := by
    subst hp; exact (unbox_ints_empty_false rfl stages.intRun).elim
  unboxComparedInv stages hp := by
    subst hp; exact (unbox_ints_empty_false rfl stages.intRun).elim
  unboxInv hp ran := by
    subst hp
    unfold opt.unbox.unbox at ran
    obtain ⟨⟨_, _, _⟩, h1, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ran
    exact (unbox_ints_empty_false rfl h1).elim
  unboxConversion stages hp := by
    subst hp; exact (unbox_ints_empty_false rfl stages.intRun).elim
  unboxSqrt stages hp := by
    subst hp; exact (unbox_ints_empty_false rfl stages.intRun).elim
  unboxTrunc stages hp := by
    subst hp; exact (unbox_ints_empty_false rfl stages.intRun).elim
  unboxInt edit hp := by
    subst hp
    have hlt := (List.getElem?_eq_some_iff.mp edit.analysis.originalAt).1
    simp [witnessEmptyCoreProg, alloc.vec.Vec.new] at hlt
  unboxFloat edit hp := by
    subst hp
    have hlt := (List.getElem?_eq_some_iff.mp edit.originalAt).1
    simp [witnessEmptyCoreProg, alloc.vec.Vec.new] at hlt
  specLoops {p _ _ _ _ _ _} hp ran := by
    subst hp
    unfold opt.spec.spec_loops at ran
    obtain ⟨b, _, ran⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ran
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at ran
      obtain ⟨_, hidx, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ran
      exact (vec_index_empty_false rfl hidx).elim
    · simp only [↓reduceIte] at ran
      cases ok_injective ran
      exact ⟨rfl, FullTraceRefines.refl runtime _ _⟩
  peephole {p _ _ _ _} hp ran := by
    subst hp
    unfold opt.fold.peephole at ran
    obtain ⟨_, hidx, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ran
    exact (vec_index_empty_false rfl hidx).elim
  gvn {p _ _ _} hp ran := by
    subst hp
    unfold opt.gvn.gvn at ran
    obtain ⟨⟨_, _⟩, hidx, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ran
    exact (vec_index_mut_empty_false rfl hidx).elim
  licm {p _ _ _ _ _} hp ran := by
    subst hp
    unfold opt.licm.licm at ran
    obtain ⟨_, hidx, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ran
    exact (vec_index_empty_false rfl hidx).elim
  sinkInv {p _ _ _ _} hp selected _ := by
    subst hp; simp [witnessEmptyCoreProg, alloc.vec.Vec.new] at selected
  sink {p _ _ _ _} _ hp hlt := by
    subst hp; simp [witnessEmptyCoreProg, alloc.vec.Vec.new] at hlt
  redirect {p _ _ _ _} hp ran := by
    subst hp
    have hq := redirect_all_empty_eq rfl ran
    subst hq
    exact ⟨rfl, FullTraceRefines.refl runtime _ _⟩
  specReturn {p _ _ _} edit hp := by
    subst hp
    have hlt := (List.getElem?_eq_some_iff.mp edit.originalAt).1
    simp [witnessEmptyCoreProg, alloc.vec.Vec.new] at hlt
  finishOneInv {p _ _ _ _} hp selected _ := by
    subst hp; simp [witnessEmptyCoreProg, alloc.vec.Vec.new] at selected
  forwardPhase {p _ _ _ _} hp hlt _ := by
    subst hp; simp [witnessEmptyCoreProg, alloc.vec.Vec.new] at hlt
  rematPhase {p _ _ _ _} hp hlt _ := by
    subst hp; simp [witnessEmptyCoreProg, alloc.vec.Vec.new] at hlt
  unrollInteger {p _ _ _ _} _ hp hlt := by
    subst hp; simp [witnessEmptyCoreProg, alloc.vec.Vec.new] at hlt
  unrollGroup {p _ _ _ _} _ hp hlt := by
    subst hp; simp [witnessEmptyCoreProg, alloc.vec.Vec.new] at hlt

/-- Concrete non-vacuous end-to-end instantiation of
`extracted_optimize_program_with_stats_coreProjection_fullTraceRefines` on
`witnessEmptyCoreProg` under `coreProgram witnessEmptyExports fallback` and
`Inv := fun p => p = witnessEmptyCoreProg`. -/
theorem witness_real_optimize_program_with_stats_coreProjection
    {World : Type} (runtime : Runtime World) (fallback : Program) (entry : Program → State World) :
    ∃ stats : opt.OptStats,
      opt.optimize_program_with_stats witnessEmptyCoreProg witnessEmptyPlan =
        ok (.Ok (witnessEmptyCoreProg, stats)) ∧
      stats.fell_back = false ∧
      FullTraceRefines runtime
        (coreProgram witnessEmptyExports fallback witnessEmptyCoreProg)
        (coreProgram witnessEmptyExports fallback witnessEmptyCoreProg)
        (coreInitial witnessEmptyExports fallback entry witnessEmptyCoreProg)
        (coreInitial witnessEmptyExports fallback entry witnessEmptyCoreProg) := by
  obtain ⟨stats, hrun, hfb⟩ := witnessEmpty_optimize_program_with_stats
  exact ⟨stats, hrun, hfb,
    extracted_optimize_program_with_stats_coreProjection_fullTraceRefines runtime
      (witnessEmpty_coreProjectionDriverInputs runtime witnessEmptyExports fallback entry)
      rfl hrun⟩

end BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTraceWitness

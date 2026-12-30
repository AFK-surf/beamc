import BeamcProofs.Opt.Extracted.UnboxIntsVerifyBridge
/-
  Verified-entry production stages for `opt.unbox.unbox_ints` and the composed
  `opt.unbox.unbox`, split from `UnboxIntsVerifyBridge` to keep each module
  within the per-module resource limit.
-/

/-! ### 3. `ProductionOptStage.ofUnboxIntsVerified` & `ProductionOptStage.ofUnboxVerified` -/

namespace BeamcProofs.Opt.FullPassSound

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.Unbox (allInstrOperands allTermOperands BoxReuseDom)
open BeamcProofs.Opt.Extracted.UnboxScalar
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Opt.FullPassSound.Fold (ExecutableEdge ExecutableRun FactLive)

/-- **Verified-Entry `opt.unbox.unbox_ints` Production Stage (from `verify_code` + `opt.facts.check`
via `FactStackRuntime.runtime_stack_sound` / `FactRuntime.checked_runtime_history`):**
Directly covers nontrivial `.Branch` interval narrowing (`opt.facts.refine_edge`), dead-edge pruning,
narrow `.UnboxI64` forwarding, and all `.Term`/call/literal facts — with ZERO `hbranchUnref`,
ZERO `hi64Entry`, ZERO `hi64Unbox`, and ZERO `hi64Other` residual premises. -/
theorem ProductionOptStage.ofUnboxIntsVerified {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {w : Slice witness.FuncFactsWitness}
    {facts updated : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : FullSsa.Program}
    (run : opt.unbox.unbox_ints p fi facts = ok (count, q, updated))
    (hsrc : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) q external = some target)
    (entryParamLenEq : ∀ f eb, p.functions.val[fi.val]? = some f →
      f.blocks.val[0]? = some eb → f.param_types.val.length = eb.params.val.length)
    (exportArityFi : ∀ m n a id, (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = some id →
      id.val = fi.val → ∀ f, p.functions.val[fi.val]? = some f → a = f.param_types.val.length)
    (externalNoMod : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ n a pc, external f.mod_atom.val n a = .function pc → False)
    (valTypesBound : ∀ f, p.functions.val[fi.val]? = some f →
      f.val_types.val.length < 2 ^ 31)
    (defsUnique : ∀ f, p.functions.val[fi.val]? = some f →
      (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (hverify : ∀ f, p.functions.val[fi.val]? = some f → ssa.verify.verify_code f = ok 0#u8)
    (hinstrSumBound : ∀ f, p.functions.val[fi.val]? = some f →
      (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (bounds : BeamcProofs.Opt.Extracted.FactReadScope.IndexBounds p)
    (hwf : opt.wf.check_program p = ok (.Ok ()))
    (hcheck : opt.facts.check p w = ok facts)
    (hclosed : Fold.FoldExternalEntries p external)
    (hchecks : ∀ {World : Type} (runtime : Runtime World), contract runtime →
      FactSoundness.RuntimeReplayInputs p w facts runtime source)
    (noBitOrFix : ∀ f, p.functions.val[fi.val]? = some f → NoBitOrFix f facts fi) :
    ProductionOptStage contract source target :=
  ProductionOptStage.ofUnboxIntsRuntime run hsrc htgt {
    idMatchesIndex := fun _ _ hf => FactSoundness.program_function_indices bounds hwf hf,
    entryParamLenEq, exportArityFi, externalNoMod,
    blocksBound := fun f hf => BeamcProofs.Ssa.verify_code_blocks_bound (hverify f hf),
    instrsBound := fun f hf _b hb =>
      Nat.lt_of_le_of_lt
        (List.le_sum_of_mem (List.mem_map_of_mem (f := fun blk : ssa.SsaBlock => blk.instrs.val.length) hb))
        (hinstrSumBound f hf),
    valTypesBound, defsUnique,
    defsInBounds := fun f hf => Unbox.verified_definitions_in_bounds (hverify f hf)
    usesInBounds := fun f hf => Unbox.verified_operands_in_bounds (hverify f hf)
    boxReuseDom := fun f hf =>
      ⟨IntBoxReuseDom.ofVerifyCode (hverify f hf) (hinstrSumBound f hf) (defsUnique f hf)⟩
    noBitOrFix
  } (fun runtime hc edit env => by
    have hfid : edit.analysis.original.id.val = fi.val :=
      FactSoundness.program_function_indices bounds hwf edit.analysis.originalAt
    obtain ⟨pc, hcal⟩ := CoreToFullSsa.programLink_callee_of_function
      (id := edit.analysis.original.id) (by rw [hfid]; exact edit.analysis.originalAt) rfl
    have hpcEq : pc = env.base := by
      rcases env.info.calleeRel edit.analysis.original.id edit.analysis.original pc hcal with
        ⟨_, _, hpc, _⟩ | ⟨hne, _, _⟩
      · exact hpc
      · exact absurd hfid hne
    subst hpcEq
    exact intArithOperandRangeSound_of_runtime_stack bounds hwf hcheck hsrc hclosed
      (hchecks runtime hc) edit.analysis.originalAt env.entryS hcal)

/-- **Verified-Entry `opt.unbox.unbox_ints` Production Stage (from `verify_code` + `opt.facts.check_function`):**
Single-function verified-entry lift from `ssa.verify.verify_code` and `opt.facts.check_function`
(no whole-program worklist required for single-function witnesses). -/
theorem ProductionOptStage.ofUnboxIntsCheckFn {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize}
    {facts updated : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : FullSsa.Program}
    (run : opt.unbox.unbox_ints p fi facts = ok (count, q, updated))
    (hsrc : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) q external = some target)
    (idMatchesIndex : ∀ (i : Nat) (f : ssa.SsaFunction), p.functions.val[i]? = some f → f.id.val = i)
    (entryParamLenEq : ∀ f eb, p.functions.val[fi.val]? = some f →
      f.blocks.val[0]? = some eb → f.param_types.val.length = eb.params.val.length)
    (exportArityFi : ∀ m n a id, (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = some id →
      id.val = fi.val → ∀ f, p.functions.val[fi.val]? = some f → a = f.param_types.val.length)
    (externalNoMod : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ n a pc, external f.mod_atom.val n a = .function pc → False)
    (valTypesBound : ∀ f, p.functions.val[fi.val]? = some f →
      f.val_types.val.length < 2 ^ 31)
    (defsUnique : ∀ f, p.functions.val[fi.val]? = some f →
      (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (hverify : ∀ f, p.functions.val[fi.val]? = some f → ssa.verify.verify_code f = ok 0#u8)
    (hinstrSumBound : ∀ f, p.functions.val[fi.val]? = some f →
      (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (hcheckFn : ∀ f, p.functions.val[fi.val]? = some f →
      ∃ (defs : alloc.vec.Vec opt.cfg.DefSite) (vals : alloc.vec.Vec witness.ValFact)
        (bits : opt.util.BitSet) (bad bad' : opt.facts.Marks),
        opt.cfg.def_sites f = ok defs ∧
        facts.vals.val[fi.val]? = some vals ∧
        facts.exec.val[fi.val]? = some bits ∧
        bmem facts.accepted fi.val = true ∧
        ExecutableRun f defs.deref vals.deref (fun b => bmem bits b = true) [] ∧
        opt.facts.check_function p fi defs.deref facts bad = ok (false, bad'))
    (hfailInBounds : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ (b : Nat) (blk : ssa.SsaBlock) (pos : Nat) ins fb, f.blocks.val[b]? = some blk →
        blk.instrs.val[pos]? = some ins → BeamcProofs.Opt.Extracted.Bsm.InstrFailBlock ins fb →
        fb.val < f.blocks.val.length)
    (hi64Entry : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ eb pV, f.blocks.val[0]? = some eb → pV ∈ eb.params.val →
        ∀ vf lo hi, opt.facts.Facts.val facts fi pV = ok vf →
          opt.facts.int_range vf = ok (some (lo, hi)) → False)
    (hi64Unbox : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
        ∀ dst src fail, .UnboxI64 dst src fail ∈ blk.instrs.val →
        ∀ vf lo hi, opt.facts.Facts.val facts fi dst = ok vf →
          opt.facts.int_range vf = ok (some (lo, hi)) →
          lo.val ≤ -(2 ^ 59 : Int) ∧ (2 ^ 59 - 1 : Int) ≤ hi.val)
    (hi64Other : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ (b : Nat) (blk : ssa.SsaBlock) (ins : ssa.SsaInstr),
        f.blocks.val[b]? = some blk → ins ∈ blk.instrs.val →
        (∀ d n, ins ≠ .ConstSmall d n) →
        (∀ d s fl, ins ≠ .UnboxI64 d s fl) →
        (∀ d s, ins ≠ .BoxI64 d s) →
        (∀ op d l r, ins = arithmeticRow op d l r → f.val_types.val[d.val]? ≠ some .Term) →
        ∀ d ∈ verifierDestinations ins,
          ∀ vf lo hi, opt.facts.Facts.val facts fi d = ok vf →
            opt.facts.int_range vf = ok (some (lo, hi)) → False)
    (hbranchUnref : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ (b : Nat) (blk : ssa.SsaBlock) (c : ssa.ValId)
        (t1 : ssa.BlockId) (a1 : Specret.Values) (t2 : ssa.BlockId) (a2 : Specret.Values)
        (arm : U32) (target : ssa.BlockId) (args : Specret.Values)
        (defs : alloc.vec.Vec opt.cfg.DefSite) (vals : alloc.vec.Vec witness.ValFact)
        (rf : opt.facts.EdgeRefine),
        opt.cfg.def_sites f = ok defs →
        facts.vals.val[fi.val]? = some vals →
        f.blocks.val[b]? = some blk →
        blk.term = .Branch c t1 a1 t2 a2 →
        ((target = t1 ∧ args = a1 ∧ arm = opt.ir.ARM_THEN) ∨
         (target = t2 ∧ args = a2 ∧ arm = opt.ir.ARM_ELSE)) →
        opt.facts.refine_arm f defs.deref vals.deref blk.term arm = ok rf →
        rf.feasible = true ∧
        ∀ arg ∈ args.val, ∀ af loR hiR,
          opt.facts.edge_arg_fact rf vals.deref arg = ok af →
          opt.facts.int_range af = ok (some (loR, hiR)) →
          ∃ vfA loA hiA,
            opt.facts.Facts.val facts fi arg = ok vfA ∧
            opt.facts.int_range vfA = ok (some (loA, hiA)) ∧
            loR.val ≤ loA.val ∧ hiA.val ≤ hiR.val)
    (noBitOrFix : ∀ f, p.functions.val[fi.val]? = some f → NoBitOrFix f facts fi) :
    ProductionOptStage contract source target :=
  ProductionOptStage.ofUnboxIntsConcrete run hsrc htgt {
    idMatchesIndex, entryParamLenEq, exportArityFi, externalNoMod,
    blocksBound := fun f hf => BeamcProofs.Ssa.verify_code_blocks_bound (hverify f hf),
    instrsBound := fun f hf _b hb =>
      Nat.lt_of_le_of_lt
        (List.le_sum_of_mem (List.mem_map_of_mem (f := fun blk : ssa.SsaBlock => blk.instrs.val.length) hb))
        (hinstrSumBound f hf),
    valTypesBound, defsUnique,
    defsInBounds := fun f hf => Unbox.verified_definitions_in_bounds (hverify f hf)
    usesInBounds := fun f hf => Unbox.verified_operands_in_bounds (hverify f hf)
    boxReuseDom := fun f hf =>
      ⟨IntBoxReuseDom.ofVerifyCode (hverify f hf) (hinstrSumBound f hf) (defsUnique f hf)⟩,
    noBitOrFix,
    factsInductive := fun f hf => by
      obtain ⟨defs, vals, bits, bad, bad', hdefs, hvals, hbits, hacc, hrun, hcf⟩ := hcheckFn f hf
      exact ⟨IntFactsInductive.ofCheckFunction hf hdefs hvals hbits hacc hrun hcf
        (hfailInBounds f hf) (hi64Entry f hf)
        (fun b blk hblk _ => hi64Unbox f hf b blk hblk)
        (fun b blk ins hblk _ => hi64Other f hf b blk ins hblk)
        (fun b blk c t1 a1 t2 a2 arm target args rf hblk _ =>
          hbranchUnref f hf b blk c t1 a1 t2 a2 arm target args defs vals rf hdefs hvals hblk)⟩
  }

/-- **Verified-Entry Full `opt.unbox.unbox` Production Stage (`ProductionOptStage.ofUnboxVerified`):**
Composes `ProductionOptStage.ofUnboxIntsVerified` (`verify_code` + `opt.facts.check` via
`FactStackRuntime.runtime_stack_sound` — zero `hbranchUnref` / `hi64*` premises) with
`ProductionOptStage.ofUnboxFloatsVerified` (`verify_code` on the post-`unbox_ints` program). -/
theorem ProductionOptStage.ofUnboxVerified {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {w : Slice witness.FuncFactsWitness}
    {facts next : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : FullSsa.Program}
    (run : opt.unbox.unbox p fi facts = ok (count, q, next))
    (sourceLink : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) q external = some target)
    (entryParamLenEq : ∀ f eb, p.functions.val[fi.val]? = some f →
      f.blocks.val[0]? = some eb → f.param_types.val.length = eb.params.val.length)
    (exportArityFi : ∀ m n a id, (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = some id →
      id.val = fi.val → ∀ f, p.functions.val[fi.val]? = some f → a = f.param_types.val.length)
    (externalNoMod : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ n a pc, external f.mod_atom.val n a = .function pc → False)
    (valTypesBound : ∀ f, p.functions.val[fi.val]? = some f → f.val_types.val.length < 2 ^ 31)
    (defsUnique : ∀ f, p.functions.val[fi.val]? = some f →
      (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (hverify : ∀ f, p.functions.val[fi.val]? = some f → ssa.verify.verify_code f = ok 0#u8)
    (hinstrSumBound : ∀ f, p.functions.val[fi.val]? = some f →
      (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (bounds : BeamcProofs.Opt.Extracted.FactReadScope.IndexBounds p)
    (hwf : opt.wf.check_program p = ok (.Ok ()))
    (hcheck : opt.facts.check p w = ok facts)
    (hclosed : Fold.FoldExternalEntries p external)
    (hchecks : ∀ {World : Type} (runtime : Runtime World), contract runtime →
      FactSoundness.RuntimeReplayInputs p w facts runtime source)
    (noBitOrFix : ∀ f, p.functions.val[fi.val]? = some f → NoBitOrFix f facts fi)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (hmid : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      ∃ mid floatedCode : FullSsa.Program,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) stages.ints external = some mid ∧
        BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) stages.floated external = some floatedCode ∧
        UnboxScalar.NoConversion stages.ints fi stages.intFacts ∧
        UnboxScalar.NoSqrt stages.ints fi stages.intFacts ∧
        UnboxScalar.NoTrunc stages.ints fi stages.intFacts ∧
        (∀ (i : Nat) (f : ssa.SsaFunction), stages.ints.functions.val[i]? = some f → f.id.val = i) ∧
        (∀ f eb, stages.ints.functions.val[fi.val]? = some f →
          f.blocks.val[0]? = some eb → f.param_types.val.length = eb.params.val.length) ∧
        (∀ m n a id, (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) stages.ints).exportId m n a = some id →
          id.val = fi.val → ∀ f, stages.ints.functions.val[fi.val]? = some f → a = f.param_types.val.length) ∧
        (∀ f, stages.ints.functions.val[fi.val]? = some f →
          ∀ n a pc, external f.mod_atom.val n a = .function pc → False) ∧
        (∀ f, stages.ints.functions.val[fi.val]? = some f → f.val_types.val.length < 2 ^ 31) ∧
        (∀ f, stages.ints.functions.val[fi.val]? = some f →
          (f.blocks.val.flatMap verifierBlockDefinitions).Nodup) ∧
        (∀ f, stages.ints.functions.val[fi.val]? = some f → ssa.verify.verify_code f = ok 0#u8) ∧
        (∀ f, stages.ints.functions.val[fi.val]? = some f →
          (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32) ∧
        TrivialPhis.StaticSteps fi next stages.floated stages.floatedFn stages.finalFn) :
    ProductionOptStage contract source target := by
  obtain ⟨stages⟩ := UnboxScalar.production run
  obtain ⟨mid, floatedCode, hmidLink, hfloatedLink, hconv, hsqrt, htrunc,
    midId, midEntry, midExport, midExt, midVt, midUniq, midVer, midSum, htriv⟩ := hmid stages
  obtain ⟨_, h1, hf1⟩ := UnboxScalar.float_conv_unchanged hconv stages.conversionRun
  obtain ⟨_, h2, hf2⟩ := UnboxScalar.sqrt_unchanged (by rw [h1, hf1]; exact hsqrt) stages.squareRootRun
  obtain ⟨_, h3, hf3⟩ := UnboxScalar.trunc_unchanged (by rw [h2, hf2, h1, hf1]; exact htrunc) stages.truncRun
  have htrLink : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) stages.truncated external = some mid := by
    rw [h3, h2, h1]; exact hmidLink
  have hcmp := UnboxScalar.no_comparison_of_projection (fi := fi) (facts := stages.truncFacts) htrLink
  have h4 := (UnboxScalar.float_cmp_unchanged hcmp stages.comparisonRun).2.1
  have heq : stages.compared = stages.ints := h4.trans (h3.trans (h2.trans h1))
  have s1 : ProductionOptStage contract source mid :=
    .ofUnboxIntsVerified stages.intRun sourceLink hmidLink
      entryParamLenEq exportArityFi externalNoMod
      valTypesBound defsUnique hverify hinstrSumBound
      bounds hwf hcheck hclosed hchecks noBitOrFix
  have s2 : ProductionOptStage contract mid floatedCode :=
    .ofUnboxFloatsVerified stages.floatRun (by rw [heq]; exact hmidLink) hfloatedLink
      (by rw [heq]; exact midId) (by rw [heq]; exact midEntry)
      (by rw [heq]; exact midExport) (by rw [heq]; exact midExt)
      (by rw [heq]; exact midVt) (by rw [heq]; exact midUniq)
      (by rw [heq]; exact midVer) (by rw [heq]; exact midSum)
  have s3 : ProductionOptStage contract floatedCode target :=
    htriv.stage stages.floatedAt hfloatedLink (stages.outEq ▸ targetLink) outside
  exact ⟨fun runtime hc =>
    ((ProductionPipeline.single s1 |>.append (ProductionPipeline.single s2)).sound runtime hc).trans
      (s3.sound runtime hc)⟩

end BeamcProofs.Opt.FullPassSound

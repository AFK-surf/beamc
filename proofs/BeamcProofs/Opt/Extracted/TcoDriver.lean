/-
  Front A-26: Zero-Callback Concrete Driver for `opt.tco.tco` on `CoreToFullSsa.program`

  Closes the 4th production optimization pass (`opt.tco.tco`) to a zero-callback
  `ProductionOptStage` with two entry points:
  - `ProductionOptStage.ofNativeTcoConcrete`: builds a full `ProductionOptStage`
    (finite `ObservableTraceRefines` + `InfiniteTraceRefinesAt` + `PreemptionCertificate`
    + `StageBoundary`) directly from `opt.tco.tco p fi before = ok (count, q, after)`,
    `CoreToFullSsa.program` lowerings of `p` and `q`, `TcoProgramWf`, and `TcoDefBeforeUse`
    — ZERO manual `boundary`, `links`, `layout`, `rank`, `StateAgreement`, or `NativeSite`
    callbacks.
  - `ProductionOptStage.ofNativeTcoVerified`: builds a full `ProductionOptStage` directly
    from `ssa.verify.verify_code f = ok 0#u8` + the `U32` total-instruction bound,
    automatically discharging `blocksBound` (`verify_code_blocks_bound`), `entryParamLenEq`
    (`verify_struct`), `defsInBounds` / `usesInBounds` (`verify_code_value_bounds`), and
    `TcoDefBeforeUse` (`TcoDefBeforeUse.ofVerifyCode`).
-/
import BeamcProofs.Opt.Extracted.TcoBodyTerm
import BeamcProofs.Opt.Extracted.TcoVerifyBridge
import BeamcProofs.Opt.Extracted.VerifyValueBounds
import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary

namespace BeamcProofs.Opt.Extracted.TcoConcrete

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound

/-- Finite trace + final-outcome refinement (`ForwardRewrite.Refines`) for `opt.tco.tco`
from static `TcoProgramWf` + `TcoDefBeforeUse` (zero caller callbacks). -/
theorem tco_core_refines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize} {before after : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : Program}
    (run : opt.tco.tco p fi before = ok (count, q, after))
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (hpwf : TcoProgramWf p fi external)
    (hdef : ∀ f, p.functions.val[fi.val]? = some f → TcoDefBeforeUse f)
    (call : ExportedCall) (process : Process World) {s t : Point}
    (hs : call.entry source = some s) (ht : call.entry target = some t) :
    ForwardRewrite.Refines runtime source target
      (State.initial s process call.args) (State.initial t process call.args) := by
  rcases tco_concrete_output hpwf.blocksBound hpwf.valTypesBound run with ⟨_, rfl, _⟩ | ⟨edit⟩
  · cases Option.some.inj (sourceLink.symm.trans targetLink)
    cases Option.some.inj (hs.symm.trans ht)
    exact ⟨fun _ hv => hv, fun fuel events _ done => ⟨fuel, events, done, rfl⟩⟩
  · obtain ⟨edit⟩ := edit
    obtain ⟨info⟩ := edit.replaceInfo hpwf sourceLink targetLink
    let env : TcoEnv edit hpwf sourceLink targetLink := ⟨info, hdef edit.original edit.sourceFn⟩
    have hmatch : ∀ u v, ProgramSimulation.PairedReachable (FullSsa.step runtime source)
        (FullSsa.step runtime target) (State.initial s process call.args)
        (State.initial t process call.args) u v → env.TcoRel u v →
        ProgramSimulation.MatchStep (FullSsa.step runtime source) env.TcoRel u
          (FullSsa.step runtime target v) :=
      fun _ _ _ hrel => (env.tco_step_site runtime hrel).matched
    exact ⟨ProgramSimulation.observable_trace_refines_paired runtime source target env.TcoRel
        (State.initial s process call.args) (State.initial t process call.args)
        (env.tco_initial_rel call process hs ht) hmatch,
      fun _ _ _ done => NativeTco.matched_final_run hmatch ⟨[], [], .refl _, .refl _, rfl⟩
        (env.tco_initial_rel call process hs ht) done⟩

/-- Infinite-trace refinement for `opt.tco.tco` from static `TcoProgramWf` +
`TcoDefBeforeUse` (zero caller callbacks). -/
theorem tco_core_infinite {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize} {before after : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : Program}
    (run : opt.tco.tco p fi before = ok (count, q, after))
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (hpwf : TcoProgramWf p fi external)
    (hdef : ∀ f, p.functions.val[fi.val]? = some f → TcoDefBeforeUse f)
    (call : ExportedCall) (process : Process World) {s t : Point}
    (hs : call.entry source = some s) (ht : call.entry target = some t) :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source)
      (State.initial t process call.args) (State.initial s process call.args) := by
  rcases tco_concrete_output hpwf.blocksBound hpwf.valTypesBound run with ⟨_, rfl, _⟩ | ⟨edit⟩
  · cases Option.some.inj (sourceLink.symm.trans targetLink)
    cases Option.some.inj (hs.symm.trans ht)
    exact InfiniteTraceRefines.refl _ _
  · obtain ⟨edit⟩ := edit
    obtain ⟨info⟩ := edit.replaceInfo hpwf sourceLink targetLink
    let env : TcoEnv edit hpwf sourceLink targetLink := ⟨info, hdef edit.original edit.sourceFn⟩
    exact infinite_refines_of_paired_stutter (env.tco_initial_rel call process hs ht)
      (fun _ _ _ hrel {_ _} hstep => (env.tco_step_site runtime hrel).progress hstep)

/-- Combined finite + infinite trace refinement for `opt.tco.tco` from static
`TcoProgramWf` + `TcoDefBeforeUse`. -/
theorem tco_core_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize} {before after : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : Program}
    (run : opt.tco.tco p fi before = ok (count, q, after))
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (hpwf : TcoProgramWf p fi external)
    (hdef : ∀ f, p.functions.val[fi.val]? = some f → TcoDefBeforeUse f)
    (call : ExportedCall) (process : Process World) {s t : Point}
    (hs : call.entry source = some s) (ht : call.entry target = some t) :
    ForwardRewrite.Refines runtime source target
        (State.initial s process call.args) (State.initial t process call.args) ∧
      InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source)
        (State.initial t process call.args) (State.initial s process call.args) :=
  ⟨tco_core_refines runtime run sourceLink targetLink hpwf hdef call process hs ht,
   tco_core_infinite runtime run sourceLink targetLink hpwf hdef call process hs ht⟩

end BeamcProofs.Opt.Extracted.TcoConcrete

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.TcoConcrete

/-- **Zero-Callback Concrete `NativeTco` (`opt.tco.tco`) Production Stage:**
Constructs a full `ProductionOptStage contract source target` (finite `ObservableTraceRefines`
+ `InfiniteTraceRefinesAt` + `PreemptionCertificate` + `StageBoundary`) directly from
`opt.tco.tco p fi before = ok (count, q, after)`, `CoreToFullSsa.program` lowerings of
`p` and `q`, and purely static `TcoProgramWf` + `TcoDefBeforeUse`, with ZERO manual
`boundary`, `links`, `layout`, `rank`, `StateAgreement`, or `NativeSite` callbacks. -/
theorem ProductionOptStage.ofNativeTcoConcrete {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {before after : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : FullSsa.Program}
    (run : opt.tco.tco p fi before = ok (count, q, after))
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (hpwf : TcoProgramWf p fi external)
    (hdef : ∀ f, p.functions.val[fi.val]? = some f → TcoDefBeforeUse f) :
    ProductionOptStage contract source target :=
  .ofRefines (tco_stageBoundary run sourceLink targetLink hpwf)
    (fun {_} runtime _ _ call process {_ _} _ ht hs =>
      tco_core_refines runtime run sourceLink targetLink hpwf hdef call process hs ht)
    (.ofCoreLowering targetLink fun {_} runtime _ _ call process {_ _} _ ht hs =>
      tco_core_infinite runtime run sourceLink targetLink hpwf hdef call process hs ht)

/-- **Verified-Entry Zero-Callback `NativeTco` (`opt.tco.tco`) Production Stage:**
Constructs a full `ProductionOptStage contract source target` directly from
`ssa.verify.verify_code f = ok 0#u8` and the `U32` total-instruction bound, automatically
discharging `blocksBound` (`verify_code_blocks_bound`), `entryParamLenEq` (`verify_struct`),
`defsInBounds` and `usesInBounds` (`VerifyBounds.verify_code_value_bounds`), and
`TcoDefBeforeUse` (`TcoDefBeforeUse.ofVerifyCode`). -/
theorem ProductionOptStage.ofNativeTcoVerified {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {before after : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : FullSsa.Program}
    (run : opt.tco.tco p fi before = ok (count, q, after))
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (hverify : ∀ f, p.functions.val[fi.val]? = some f → ssa.verify.verify_code f = ok 0#u8)
    (hinstrSumBound : ∀ f, p.functions.val[fi.val]? = some f →
      (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (idMatchesIndex : ∀ (i : Nat) (f : ssa.SsaFunction),
      p.functions.val[i]? = some f → f.id.val = i)
    (exportArityFi : ∀ m n a id, (CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = some id →
      id.val = fi.val → ∀ f, p.functions.val[fi.val]? = some f → a = f.param_types.val.length)
    (externalNoMod : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ n a pc, external f.mod_atom.val n a = .function pc → False)
    (valTypesBound : ∀ f eb, p.functions.val[fi.val]? = some f →
      f.blocks.val[0]? = some eb → f.val_types.val.length + eb.params.val.length ≤ U32.max)
    (entryParamsNodup : ∀ f eb, p.functions.val[fi.val]? = some f →
      f.blocks.val[0]? = some eb → eb.params.val.Nodup)
    (convBoxed : ∀ f, p.functions.val[fi.val]? = some f → f.conv = .Boxed) :
    ProductionOptStage contract source target :=
  ProductionOptStage.ofNativeTcoConcrete run sourceLink targetLink
    { idMatchesIndex,
      entryParamLenEq := fun f eb hf heb => by
        obtain ⟨⟨h0, _, hp0, hpt, _⟩, _⟩ := BeamcProofs.Ssa.verify_struct f (hverify f hf)
        have heb0 : f.blocks.val[0]'h0 = eb := Option.some.inj ((List.getElem?_eq_getElem h0).symm.trans heb)
        rw [← heb0, hpt, hp0],
      exportArityFi, externalNoMod,
      blocksBound := fun f hf => by
        have := BeamcProofs.Ssa.verify_code_blocks_bound (hverify f hf)
        scalar_tac,
      valTypesBound, entryParamsNodup, convBoxed
      defsInBounds := fun f hf b hb => by
        obtain ⟨params, instrs, _⟩ := VerifyBounds.verify_code_value_bounds (hverify f hf) b hb
        refine ⟨params, fun ins hins v hv => (instrs ins hins).1 v ?_⟩
        cases ins <;> exact hv
      usesInBounds := fun f hf b hb => by
        obtain ⟨_, instrs, term⟩ := VerifyBounds.verify_code_value_bounds (hverify f hf) b hb
        refine ⟨fun ins hins u hu => (instrs ins hins).2 u ?_, fun u hu => term u ?_⟩
        · cases ins <;> exact hu
        · cases h : b.term <;> rw [h] at hu <;> exact hu }
    (fun f hf => TcoDefBeforeUse.ofVerifyCode (hverify f hf) (hinstrSumBound f hf))

end BeamcProofs.Opt.FullPassSound

import BeamcProofs.Top.RecheckFacts
import BeamcProofs.Top.ProgCheckedExports
import BeamcProofs.Top.CutMachBoot
import BeamcProofs.Sim.BeamToSsa.LiftFunction
import BeamcProofs.Ssa.VerifyWF

/-!
# A lowered function's entry parameters are `Term`, in every certified mode (G7)

`CutMachBoot.machBoot_wiring_cut`'s premises `ne` and `terms`. The strict route reads them off the
strict checker (`CertBridge.entryParamsTerm_of_strict`, reason 67), which a CUT build does not
run. They hold without it (V5, 12-21):
* the lift gives every function `Term` parameter types (`lift_function_emission`);
* a certified build does not optimize (`optimized_eq_core`), and certified lowering keeps the
  parameter types (`certified_ids`);
* the re-check of the lowered program (`CompileSpec.rechecked`, every certified mode) runs
  `verify_code`, whose header check (`HeaderOK`) gives a block, and entry parameters of the
  declared types.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.CutEntryTerms

open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Ssa (add1_ok bind_eq_ok vidx_ok)
open BeamcProofs.Sim
open BeamcProofs.Top BeamcProofs.Top.General

/-- `recheck_program`'s loop accepting: every function passed `verify_code`. -/
theorem program_loop_code {q : ssa.SsaProgram}
    (ran : BeamcCore.Orch.recheck_program q = ok (.Ok ())) :
    ∀ (i : Nat) (f : ssa.SsaFunction), q.functions.val[i]? = some f →
      ssa.verify.verify_code f = ok 0#u8 := by
  unfold BeamcCore.Orch.recheck_program BeamcCore.Orch.recheck_program_loop at ran
  have post := BeamcProofs.Opt.Extracted.loop_partial _
    (fun (k : Usize) => ∀ (i : Nat) (f : ssa.SsaFunction), i < k.val →
      q.functions.val[i]? = some f → ssa.verify.verify_code f = ok 0#u8)
    (fun (r : core.result.Result Unit CompileError) => r = .Ok () →
      ∀ (i : Nat) (f : ssa.SsaFunction), q.functions.val[i]? = some f →
        ssa.verify.verify_code f = ok 0#u8) ?_ 0#usize
    (by intro i f h; simp at h) _ ran
  · exact post rfl
  intro k prior
  constructor
  · intro y hy ok' i f hf
    subst ok'
    simp only [BeamcCore.Orch.recheck_program_loop.body] at hy
    split at hy
    · obtain ⟨r, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases r with
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hy
        obtain ⟨sf, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨c, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        split at hy
        · obtain ⟨s1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨ce, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases Result.ok_injective hy
        · obtain ⟨k1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases Result.ok_injective hy
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          bind_ok] at hy
    · rename_i outside
      have := (List.getElem?_eq_some_iff.mp hf).1
      exact prior i f (by simp at outside; omega) hf
  · intro k' hk' i f hi hf
    simp only [BeamcCore.Orch.recheck_program_loop.body] at hk'
    split at hk'
    · obtain ⟨r, -, hk'⟩ := (bind_eq_ok _ _ _).mp hk'
      cases r with
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hk'
        obtain ⟨sf, hsf, hk'⟩ := (bind_eq_ok _ _ _).mp hk'
        obtain ⟨c, hc, hk'⟩ := (bind_eq_ok _ _ _).mp hk'
        split at hk'
        · obtain ⟨s1, -, hk'⟩ := (bind_eq_ok _ _ _).mp hk'
          obtain ⟨ce, -, hk'⟩ := (bind_eq_ok _ _ _).mp hk'
          cases Result.ok_injective hk'
        · rename_i hne
          have hc0 : c = 0#u8 := by
            unfold BeamcCore.Orch.ssa.verify.VERIFY_OK at hne
            exact UScalar.eq_of_val_eq (by simpa using hne)
          subst hc0
          obtain ⟨k1, hk1, hk'⟩ := (bind_eq_ok _ _ _).mp hk'
          cases Result.ok_injective hk'
          have hadd := add1_ok _ _ hk1
          obtain ⟨hlt, hsfv⟩ := vidx_ok _ _ _ hsf
          by_cases same : i = k.val
          · subst same
            rw [List.getElem?_eq_getElem hlt] at hf
            cases Option.some.inj hf
            rw [← hsfv]
            exact hc
          · exact prior i f (by omega) hf
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          bind_ok] at hk'
    · cases Result.ok_injective hk'

/-- **The re-check accepting**: every lowered function passed `verify_code`. -/
theorem recheck_code {low : lower_rt.LowProgram}
    (h : BeamcCore.Orch.recheck_lowered low = ok (.Ok ())) :
    ∀ (g : Nat) (lf : lower_rt.LowFunction), low.functions.val[g]? = some lf →
      ssa.verify.verify_code lf.ssa = ok 0#u8 := by
  unfold BeamcCore.Orch.recheck_lowered at h
  obtain ⟨fs, hfs, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v4, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have hcopy := RecheckFacts.copy_loop hfs (by simp [alloc.vec.Vec.with_capacity])
  intro g lf hlf
  refine program_loop_code h g lf.ssa ?_
  show fs.val[g]? = some lf.ssa
  rw [hcopy, List.getElem?_map, hlf, Option.map_some]

/-- The lift gives every function `Term` parameter types. -/
theorem lift_param_types {prog : BeamcCore.Lift.beam.BeamProgram} {mode : Std.U64}
    {p : ssa.SsaProgram}
    (compiled : BeamcCore.Lift.ssa.program.lift_program_mode prog mode = ok (.Ok p)) :
    ∀ (g : Nat) (f : ssa.SsaFunction), p.functions.val[g]? = some f →
      ∀ ty ∈ f.param_types.val, ty = .Term := by
  obtain ⟨plan, -, -, functionsRun, -⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables compiled
  have rows := (BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_functions_rows functionsRun).2
  intro g f hf ty hty
  have hg : g < p.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  let gu : Usize := UScalar.ofNatCore g (by have := p.functions.property; scalar_tac)
  have hgu : gu.val = g := by simp [gu]
  obtain ⟨_, _, run, _⟩ := rows gu f (by rw [hgu]; exact hf)
  obtain ⟨info, _, _, _, _, _, _, _, _, _, _, params, _⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftFunction.lift_function_emission run
  rw [params] at hty
  exact (List.mem_replicate.mp hty).2

/-- **Every lowered function has a block, and its entry parameters are `Term`**, in every certified
mode. -/
theorem entry_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    (certLow : mode &&& build_mode.CERTIFIED ≠ 0#u64) :
    ∀ (g : Nat) (lf : lower_rt.LowFunction), st.low.functions.val[g]? = some lf →
      ∃ b0, lf.ssa.blocks.val[0]? = some b0 ∧
        ∀ v ∈ b0.params.val, SsaSym.TyIs lf.ssa v .Term := by
  intro g lf hlf
  have code := recheck_code (compiled.rechecked cert) g lf hlf
  obtain ⟨⟨h0, -, hpar, htyl, hty⟩, -⟩ := BeamcProofs.Ssa.verify_struct lf.ssa code
  obtain ⟨_, -, hlen, each⟩ := Sim.SsaToMach.LowerRtProgram.lower_program_functions compiled.lowered
  obtain ⟨hg, hgv⟩ := List.getElem?_eq_some_iff.mp hlf
  have hp : g < st.optimized.functions.val.length := by omega
  have same := (Sim.SsaToMach.LowerRtProgram.DomainShape.certified_ids certLow (each g hg hp)).2
  rw [hgv] at same
  have hcore : st.core.functions.val[g]? = some st.optimized.functions.val[g] := by
    rw [← optimized_eq_core compiled.optimized cert]
    exact List.getElem?_eq_getElem hp
  have all := lift_param_types compiled.lifted g _ hcore
  refine ⟨lf.ssa.blocks.val[0], List.getElem?_eq_getElem h0, fun v hv => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨hvt, hvv⟩ := hty k hk (by omega)
  unfold SsaSym.TyIs
  rw [List.getElem?_eq_getElem hvt, hvv]
  refine congrArg some (all _ ?_)
  rw [← same]
  exact List.getElem_mem _

/-- `machBoot_wiring_cut`'s `ne`. -/
theorem ne_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    (certLow : mode &&& build_mode.CERTIFIED ≠ 0#u64) :
    ∀ (g : Nat) (lf : lower_rt.LowFunction), st.low.functions.val[g]? = some lf →
      lf.ssa.blocks.val ≠ [] := by
  intro g lf hlf e
  obtain ⟨b0, hb0, -⟩ := entry_of_compileSpec compiled cert certLow g lf hlf
  rw [e] at hb0
  cases hb0

/-- `machBoot_wiring_cut`'s `terms`. -/
theorem terms_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    (certLow : mode &&& build_mode.CERTIFIED ≠ 0#u64) :
    ∀ (g : Nat) (fc : MachRel.FuncCert), (CutCtxOf.certCut st.low (lowOf st)).funcs g = some fc →
      F0.Narrow.EntryParamsTerm fc := by
  intro g fc hfc id hid
  simp only [CutCtxOf.certCut, Option.map_eq_some_iff] at hfc
  obtain ⟨lf, hlf, rfl⟩ := hfc
  obtain ⟨b0, hb0, all⟩ := entry_of_compileSpec compiled cert certLow g lf hlf
  have hid' : id ∈ BeamcProofs.Top.General.entryOf lf.ssa := hid
  simp only [BeamcProofs.Top.General.entryOf, hb0, Option.map_some, Option.getD_some] at hid'
  exact all id hid'

end BeamcProofs.Top.CutEntryTerms

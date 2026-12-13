/-
# What the certified build's re-check of the lowered program gives (`CompileSpec.rechecked`)

`recheck_lowered` (`crates/beamc-core/src/lib.rs`) copies the lowered functions into an
`SsaProgram` and runs `opt::wf::check_function` on each (then `ssa::verify::verify_code`).
`recheck_checks`: on `Ok`, every lowered function passed `check_function` in a program whose
functions are exactly the lowered SSA functions. `recheck_ids`: the lowered functions' ids are
their indices (`check_function`'s first check), the `FunctionIds` the narrow `machSim` needs.
-/
import BeamcCore.Orch.Funs
import BeamcProofs.Opt.Extracted.WellFormed
import BeamcProofs.Opt.Extracted.MergeBlocks
import BeamcProofs.Opt.FullPassSound.TypedWf

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.RecheckFacts

open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok vidx_ok push_ok)

/-- The copy loop of `recheck_lowered` returns the lowered SSA functions. -/
theorem copy_loop {v : alloc.vec.Vec BeamcCore.Mach.lower_rt.LowFunction}
    {acc r : alloc.vec.Vec ssa.SsaFunction}
    (ran : BeamcCore.Orch.recheck_lowered_loop v (alloc.vec.Vec.len v) acc 0#usize = ok r)
    (empty : acc.val = []) :
    r.val = v.val.map (·.ssa) := by
  unfold BeamcCore.Orch.recheck_lowered_loop at ran
  refine Opt.Extracted.loop_partial _
    (fun (x : alloc.vec.Vec ssa.SsaFunction × Usize) =>
      x.1.val = (v.val.take x.2.val).map (·.ssa) ∧ x.2.val ≤ v.val.length)
    (fun r => r.val = v.val.map (·.ssa)) ?_ (acc, 0#usize) ⟨by simp [empty], by simp⟩ r ran
  rintro ⟨fs, i⟩ ⟨hfs, hi⟩
  constructor
  · intro y hy
    simp only [BeamcCore.Orch.recheck_lowered_loop.body] at hy
    split at hy
    · obtain ⟨lf, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨sf, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨fs1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨i1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i outside
      cases Result.ok_injective hy
      have : v.val.length ≤ i.val := by simpa using outside
      rw [hfs, List.take_of_length_le this]
  · intro x' hx'
    simp only [BeamcCore.Orch.recheck_lowered_loop.body] at hx'
    split at hx'
    · rename_i inside
      have lt : i.val < v.val.length := by simpa using inside
      obtain ⟨lf, hlf, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨hi', hlfv⟩ := vidx_ok _ _ _ hlf
      obtain ⟨sf, hsf, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      have hsf' : sf = lf.ssa := by
        have := Opt.Extracted.MergeBlocks.clone_function lf.ssa
        exact Result.ok_injective (hsf.symm.trans this)
      obtain ⟨fs1, hfs1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      obtain ⟨i1, hi1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
      cases Result.ok_injective hx'
      have hpush := push_ok _ _ _ hfs1
      have hadd := add1_ok _ _ hi1
      refine ⟨?_, by simp only; omega⟩
      simp only
      rw [hpush, hfs, hadd, hsf', hlfv, List.take_succ_eq_append_getElem lt, List.map_append]
      simp only [List.map_cons, List.map_nil]
    · cases Result.ok_injective hx'

/-- `recheck_program`'s loop accepting: every function passed `check_function`. -/
theorem program_loop {q : ssa.SsaProgram}
    (ran : BeamcCore.Orch.recheck_program q = ok (.Ok ())) :
    ∀ i : Usize, i.val < q.functions.val.length →
      BeamcCore.Opt.opt.wf.check_function q i = ok (.Ok ()) := by
  unfold BeamcCore.Orch.recheck_program BeamcCore.Orch.recheck_program_loop at ran
  have post := Opt.Extracted.loop_partial _
    (fun (k : Usize) => ∀ i : Usize, i.val < k.val →
      BeamcCore.Opt.opt.wf.check_function q i = ok (.Ok ()))
    (fun (r : core.result.Result Unit CompileError) => r = .Ok () →
      ∀ i : Usize, i.val < q.functions.val.length →
        BeamcCore.Opt.opt.wf.check_function q i = ok (.Ok ())) ?_ 0#usize
    (by intro i h; simp at h) _ ran
  · exact post rfl
  intro k prior
  constructor
  · intro y hy ok' i hi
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
      exact prior i (by simp at outside; omega)
  · intro k' hk' i hi
    simp only [BeamcCore.Orch.recheck_program_loop.body] at hk'
    split at hk'
    · obtain ⟨r, hr, hk'⟩ := (bind_eq_ok _ _ _).mp hk'
      cases r with
      | Ok u =>
        cases u
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hk'
        obtain ⟨sf, -, hk'⟩ := (bind_eq_ok _ _ _).mp hk'
        obtain ⟨c, -, hk'⟩ := (bind_eq_ok _ _ _).mp hk'
        split at hk'
        · obtain ⟨s1, -, hk'⟩ := (bind_eq_ok _ _ _).mp hk'
          obtain ⟨ce, -, hk'⟩ := (bind_eq_ok _ _ _).mp hk'
          cases Result.ok_injective hk'
        · obtain ⟨k1, hk1, hk'⟩ := (bind_eq_ok _ _ _).mp hk'
          cases Result.ok_injective hk'
          have := add1_ok _ _ hk1
          by_cases same : i.val = k.val
          · have : i = k := UScalar.eq_of_val_eq same
            subst this
            exact hr
          · exact prior i (by omega)
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          bind_ok] at hk'
    · cases Result.ok_injective hk'

/-- **The re-check accepting**: every lowered function passed `check_function` in a program
whose functions are the lowered SSA functions. -/
theorem recheck_checks {low : BeamcCore.Mach.lower_rt.LowProgram}
    (h : BeamcCore.Orch.recheck_lowered low = ok (.Ok ())) :
    ∃ q : ssa.SsaProgram, q.functions.val = low.functions.val.map (·.ssa) ∧
      ∀ i : Usize, i.val < q.functions.val.length →
        BeamcCore.Opt.opt.wf.check_function q i = ok (.Ok ()) := by
  unfold BeamcCore.Orch.recheck_lowered at h
  obtain ⟨fs, hfs, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v4, -, h⟩ := (bind_eq_ok _ _ _).mp h
  refine ⟨_, copy_loop hfs (by simp [alloc.vec.Vec.with_capacity]), program_loop h⟩

/-- **The lowered functions' ids are their indices** (`check_function`'s first check), when the
program has fewer than `2^32` functions. -/
theorem recheck_ids {low : BeamcCore.Mach.lower_rt.LowProgram}
    (h : BeamcCore.Orch.recheck_lowered low = ok (.Ok ()))
    (small : low.functions.val.length < 2 ^ 32) :
    ∀ (i : Nat) (f : ssa.SsaFunction), (low.functions.val.map (·.ssa))[i]? = some f →
      f.id.val = i := by
  obtain ⟨q, hq, checks⟩ := recheck_checks h
  intro i f hf
  have hi : i < q.functions.val.length := by
    rw [hq]; exact (List.getElem?_eq_some_iff.mp hf).1
  have hb : i ≤ Usize.max := by
    have := q.functions.property
    scalar_tac
  let iu : Usize := UScalar.ofNatCore i (by scalar_tac)
  have hiu : iu.val = i := by simp [iu]
  obtain ⟨g, hg, fc⟩ := Opt.Extracted.WellFormed.function_checks (checks iu (by rw [hiu]; exact hi))
  rw [hiu, hq, hf] at hg
  cases Option.some.inj hg
  have := congrArg UScalar.val fc.id
  rw [this]
  simp [UScalar.cast_val_eq, hiu]
  rw [hq, List.length_map] at hi
  omega

/-- **A lowered tail call names a lowered function** (`wf::check_function`'s terminator check
indexes the program's functions with the callee). -/
theorem recheck_tail_targets {low : BeamcCore.Mach.lower_rt.LowProgram}
    (h : BeamcCore.Orch.recheck_lowered low = ok (.Ok ())) :
    ∀ (g : Nat) (f : ssa.SsaFunction), (low.functions.val.map (·.ssa))[g]? = some f →
      ∀ (row : Nat) (blk : ssa.SsaBlock) (id : ssa.FuncId) (args : alloc.vec.Vec ssa.ValId),
      f.blocks.val[row]? = some blk → blk.term = .TailCallDirect id args →
      id.val < (low.functions.val.map (·.ssa)).length := by
  obtain ⟨q, hq, checks⟩ := recheck_checks h
  intro g f hf row blk id args hb ht
  have hg : g < q.functions.val.length := by
    rw [hq]; exact (List.getElem?_eq_some_iff.mp hf).1
  let gu : Usize := UScalar.ofNatCore g (by have := q.functions.property; scalar_tac)
  have hgu : gu.val = g := by simp [gu]
  obtain ⟨f', hf', fc⟩ :=
    Opt.Extracted.WellFormed.function_checks (checks gu (by rw [hgu]; exact hg))
  rw [hgu, hq, hf] at hf'
  cases Option.some.inj hf'
  have hrow : row < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
  let ru : Usize := UScalar.ofNatCore row (by have := f.blocks.property; scalar_tac)
  have hru : ru.val = row := by simp [ru]
  have typing := fc.blocks ru blk (by rw [hru]; exact hb)
  have h := typing.terminator
  rw [ht] at h
  simp only [BeamcCore.Opt.opt.wf.Ctx.term] at h
  peel_try uc hc
  obtain ⟨g2, hg2, -⟩ := SsaSym.callee_ok hc
  have := (List.getElem?_eq_some_iff.mp hg2).1
  rw [hq] at this
  exact this

end BeamcProofs.Top.RecheckFacts

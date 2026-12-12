/-
`ORCH`: `compile_program` is the extracted stages in the order of `crates/beamc-core/src/lib.rs`.

`compile_program` is `compile_program_with` (extracted: `proofs/BeamcCore/Orch`) at the
production `PipelineEnds` (module reflection, `encode_program`, `module_reflection::attach`,
which stay outside the extraction: `META-EXTRACT-ENCODE`) over the raw modules.
`compile_program_with_spec` reads one successful run of the extracted orchestration, for any
`RawModules` / `PipelineEnds` instances, as a `CompileSpec` (decode, take the reflection chunks,
lift, optimize, lower, select and validate) followed by the ends' `extra_external` and `finish`.
-/
import BeamcCore.Orch.Funs
import BeamcProofs.Top.Pipeline

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcProofs.Top.Orch
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt BeamcProofs.Top

theorem bind_eq_ok {α β} (x : Result α) (g : α → Result β) (y : β) :
    Std.bind x g = ok y ↔ ∃ a, x = ok a ∧ g a = ok y := by
  cases x with
  | ret a => simp
  | vis e k => simp
  | div => simp

/-- Partial-correctness induction for a loop, from `= ok`. -/
theorem loop_ind {α β} (body : α → Result (ControlFlow α β)) (μ : α → Nat) (I : α → Prop)
    (Q : β → Prop)
    (hstep : ∀ x, I x → (∀ y, body x = ok (done y) → Q y) ∧
      (∀ x', body x = ok (cont x') → I x' ∧ μ x' < μ x)) :
    ∀ x y, I x → loop body x = ok y → Q y := by
  intro x
  induction h : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro y hx hl
    rw [loop.eq_1] at hl
    rw [bind_eq_ok] at hl
    obtain ⟨r, hr, hl⟩ := hl
    cases r with
    | done z => simp at hl; subst hl; exact (hstep x hx).1 z hr
    | cont x' =>
      simp only at hl
      obtain ⟨hi, hμ⟩ := (hstep x hx).2 x' hr
      exact ih (μ x') (h ▸ hμ) x' rfl y hi hl

theorem add1_ok (k k1 : Std.Usize) (h : k + 1#usize = ok k1) : k1.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#usize
  rw [h] at this; simp at this; simpa using this.2.1

theorem push_ok {α} (v : alloc.vec.Vec α) (x : α) (w : alloc.vec.Vec α)
    (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp at h; subst h; simp
  · simp at h

/-! ## `?` on a `Result` -/

theorem branch_ok {T : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok v : core.result.Result T CompileError)
      = ok (core.ops.control_flow.ControlFlow.Continue v) := rfl

theorem branch_err {T : Type} (e : CompileError) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T CompileError)
      = ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) := rfl

theorem residual_err {O : Type} (e : CompileError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      O (core.convert.FromSame CompileError) (core.result.Result.Err e) = ok (core.result.Result.Err e) := by
  change Std.bind (ok e) _ = _
  rw [bind_ok]

/-- `x ← r?` followed by `k`: either `r` failed (and so does the whole), or `k` runs on its
value. -/
theorem try_ok {T O E : Type} (r : core.result.Result T CompileError)
    (k : T → Result (ControlFlow (E × alloc.vec.Vec beamc_core.beam.BeamModule × Std.Usize)
      (core.result.Result O CompileError × E)))
    (ends : E) (y) :
    Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) (fun cf => match cf with
      | core.ops.control_flow.ControlFlow.Continue val => k val
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          O (core.convert.FromSame CompileError) residual
        ok (done (r1, ends))) = ok y →
    (∃ e, r = .Err e ∧ y = done (.Err e, ends)) ∨ (∃ v, r = .Ok v ∧ k v = ok y) := by
  intro h
  cases r with
  | Err e =>
    left; refine ⟨e, rfl, ?_⟩
    rw [branch_err, bind_ok] at h
    simp only at h
    rw [residual_err, bind_ok] at h
    exact (Result.ok_injective h).symm
  | Ok v =>
    right; refine ⟨v, rfl, ?_⟩
    rw [branch_ok, bind_ok] at h
    exact h

/-! ## The stage calls are the stage slices' functions -/

theorem decode_ok (raw : Slice Std.U8) (m : beamc_core.beam.BeamModule)
    (h : BeamcCore.Orch.beam.decode_module raw = ok (.Ok m)) :
    beamc_core.beam.decode_module raw = ok (.Ok m) := by
  unfold BeamcCore.Orch.beam.decode_module at h
  rw [bind_eq_ok] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | Ok m' => simp at h; subst h; exact hr
  | Err e => simp at h

theorem lift_ok (prog : BeamcCore.Lift.beam.BeamProgram) (p : ssa.SsaProgram)
    (h : BeamcCore.Orch.ssa.program.lift_program prog = ok (.Ok p)) :
    BeamcCore.Lift.ssa.program.lift_program prog = ok (.Ok p) := by
  unfold BeamcCore.Orch.ssa.program.lift_program at h
  rw [bind_eq_ok] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | Ok p' => simp at h; subst h; exact hr
  | Err e => simp at h

theorem forall₂_append {α β : Type} {R : α → β → Prop} :
    ∀ {l1 l2 : List α} {m1 m2 : List β}, List.Forall₂ R l1 m1 → List.Forall₂ R l2 m2 →
      List.Forall₂ R (l1 ++ l2) (m1 ++ m2)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hab h1, h2 => .cons hab (forall₂_append h1 h2)

/-! ## The orchestration -/

/-- What the decode loop has done after `i` modules: read `raw` (the first `i` raw modules),
decoded each and taken its reflection chunks (`stripReflection`). -/
def Decoded {I : Type} (inp : BeamcCore.Orch.RawModules I) (inputs : I) (i : Nat)
    (raw : List (Slice Std.U8)) (modules : List beamc_core.beam.BeamModule) : Prop :=
  raw.length = i ∧
  (∀ k (hk : k < raw.length), ∃ uk : Std.Usize, uk.val = k ∧ inp.module inputs uk = ok raw[k]) ∧
  List.Forall₂ (fun r m => ∃ decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
    m = stripReflection decoded) raw modules

/-- One iteration of the decode loop, or its exit into the stages. -/
theorem step {I E O : Type} (inp : BeamcCore.Orch.RawModules I)
    (ends : BeamcCore.Orch.PipelineEnds E O) (inputs : I) (target : Target)
    (w : witness.ProgramWitness) (mode : Std.U64) (n : Std.Usize) (e1 : E) (img : O) :
    ∀ x : E × alloc.vec.Vec beamc_core.beam.BeamModule × Std.Usize,
      (x.2.2.val ≤ n.val ∧ ∃ raw, Decoded inp inputs x.2.2.val raw x.2.1.val) →
      (∀ y, BeamcCore.Orch.compile_program_with_loop.body inp ends inputs target w mode n x.1 x.2.1
          x.2.2
          = ok (done y) →
        y = (.Ok img, e1) → ∃ (raw : List (Slice Std.U8)) (st : Stages) (eR : E)
          (extra : alloc.vec.Vec ssa.FuncId),
          Decoded inp inputs n.val raw st.modules ∧
          CompileSpec mode raw target w (alloc.vec.Vec.deref extra) st ∧
          ends.extra_external eR st.low = ok extra ∧
          ends.finish eR st.mach target = ok (.Ok img, e1)) ∧
      (∀ x', BeamcCore.Orch.compile_program_with_loop.body inp ends inputs target w mode n x.1 x.2.1
          x.2.2
          = ok (cont x') →
        (x'.2.2.val ≤ n.val ∧ ∃ raw, Decoded inp inputs x'.2.2.val raw x'.2.1.val) ∧
          n.val - x'.2.2.val < n.val - x.2.2.val) := by
  rintro ⟨ends0, modules, i⟩ ⟨hle, raw, hdec⟩
  dsimp only at hle hdec ⊢
  simp only [BeamcCore.Orch.compile_program_with_loop.body]
  by_cases hlt : i < n
  · have hi : i.val < n.val := hlt
    simp only [hlt, ite_true]
    constructor
    · -- inside the loop a module failed to decode: an error, not `img`
      intro y hy
      rw [bind_eq_ok] at hy
      obtain ⟨r0, hr0, hy⟩ := hy
      rw [bind_eq_ok] at hy
      obtain ⟨r, hr, hy⟩ := hy
      cases r
      case Err e =>
        simp only [branch_err, bind_ok, residual_err] at hy
        intro hc; subst hc; simp at hy
      rename_i v
      simp only [branch_ok, bind_ok] at hy
      rw [bind_eq_ok] at hy
      obtain ⟨⟨⟨_, _⟩, _⟩, -, hy⟩ := hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      rw [bind_eq_ok] at hy
      obtain ⟨_, -, hy⟩ := hy
      rw [bind_eq_ok] at hy
      obtain ⟨_, -, hy⟩ := hy
      simp at hy
    · intro x' hx
      rw [bind_eq_ok] at hx
      obtain ⟨r0, hr0, hx⟩ := hx
      rw [bind_eq_ok] at hx
      obtain ⟨r, hr, hx⟩ := hx
      cases r
      case Err e => simp [branch_err, bind_ok, residual_err] at hx
      rename_i v
      simp only [branch_ok, bind_ok] at hx
      · rw [bind_eq_ok] at hx
        obtain ⟨⟨⟨attr, cinf⟩, v1⟩, ht, hx⟩ := hx
        obtain ⟨ends1, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        rw [bind_eq_ok] at hx
        obtain ⟨modules1, hpush, hx⟩ := hx
        rw [bind_eq_ok] at hx
        obtain ⟨i1, hi1, hx⟩ := hx
        simp at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        have v1eq : v1 = stripReflection v := by
          have := BeamcProofs.Frontend.take_reflection_chunks_eq v
          simp only [BeamcCore.Orch.beam.take_reflection_chunks] at ht
          rw [this] at ht
          have := Result.ok_injective ht
          simp at this
          exact this.2.2.symm
        have hdk := decode_ok _ _ hr
        have hi1v := add1_ok _ _ hi1
        have hpv := push_ok _ _ _ hpush
        obtain ⟨hlen, hraw, hforall⟩ := hdec
        try dsimp only
        refine ⟨⟨by omega, raw ++ [r0], ?_, ?_, ?_⟩, by omega⟩
        · simp [hlen, hi1v]
        · intro k hk
          simp only [List.length_append, List.length_singleton] at hk
          by_cases hkr : k < raw.length
          · obtain ⟨uk, huk, hm⟩ := hraw k hkr
            exact ⟨uk, huk, by rw [List.getElem_append_left hkr]; exact hm⟩
          · have hk' : k = raw.length := by omega
            subst hk'
            refine ⟨i, by omega, ?_⟩
            rw [List.getElem_append_right (by omega)]
            simpa using hr0
        · rw [hpv]
          exact forall₂_append hforall (List.Forall₂.cons ⟨v, hdk, v1eq⟩ List.Forall₂.nil)
  · have hge : n.val ≤ i.val := by
      have : ¬ i.val < n.val := hlt
      omega
    simp only [hlt, ite_false]
    constructor
    · intro y hy hyimg
      subst hyimg
      rw [bind_eq_ok] at hy
      obtain ⟨r, hr, hy⟩ := hy
      cases r
      case Err e => simp [branch_err, bind_ok, residual_err] at hy
      rename_i core
      simp only [branch_ok, bind_ok] at hy
      simp only [lift, bind_ok] at hy
      obtain ⟨hlen, hraw, hforall⟩ := hdec
      have hin : i.val = n.val := by omega
      split at hy
      · rename_i hc
        rw [bind_eq_ok] at hy
        obtain ⟨rwf, hwf, hy⟩ := hy
        cases rwf
        case Err e => simp [branch_err, bind_ok, residual_err] at hy
        rename_i checked
        cases checked
        simp only [branch_ok, bind_ok] at hy
        try simp only [lift, bind_ok] at hy
        split at hy
        · rename_i ho
          rw [bind_eq_ok] at hy
          obtain ⟨r1, hr1, hy⟩ := hy
          cases r1
          case Err e => simp [branch_err, bind_ok, residual_err] at hy
          rename_i optd
          simp only [branch_ok, bind_ok] at hy
          rw [bind_eq_ok] at hy
          obtain ⟨r2, hr2, hy⟩ := hy
          cases r2
          case Err e => simp [branch_err, bind_ok, residual_err] at hy
          rename_i low
          simp only [branch_ok, bind_ok] at hy
          try simp only [lift, bind_ok] at hy
          rw [bind_eq_ok] at hy
          obtain ⟨r5, hr5, hy⟩ := hy
          cases r5
          case Err e => simp [branch_err, bind_ok, residual_err] at hy
          rename_i u
          cases u
          simp only [branch_ok, bind_ok] at hy
          have rechecked : certified mode = true → BeamcCore.Orch.recheck_lowered low = ok (.Ok ()) :=
            fun _ => hr5
          rw [bind_eq_ok] at hy
          obtain ⟨extra, hextra, hy⟩ := hy
          rw [bind_eq_ok] at hy
          obtain ⟨r3, hr3, hy⟩ := hy
          cases r3
          case Err e => simp [branch_err, bind_ok, residual_err] at hy
          rename_i mach
          simp only [branch_ok, bind_ok] at hy
          try simp only [lift, bind_ok] at hy
          by_cases hc3 : certified mode = true
          · first
            | exact absurd hc3 hc
            | exact absurd hc3 (by simpa [certified] using hc)
            | (have hc3' := hc3
               unfold certified at hc3'
               try simp only [hc3', ↓reduceIte] at hy
               rw [bind_eq_ok] at hy
               obtain ⟨mc, hmc, hy⟩ := hy
               rw [bind_eq_ok] at hy
               obtain ⟨rs, hrs, hy⟩ := hy
               cases rs
               case Err e => simp [branch_err, bind_ok, residual_err] at hy
               rename_i u
               cases u
               simp only [branch_ok, bind_ok] at hy
               have strict : certified mode = true → ∃ mc,
                BeamcCore.Orch.mach.match_read.facts.compute_match_ctx_params_with_external low
                  (alloc.vec.Vec.deref extra) = ok mc ∧
                BeamcCore.Orch.mach_verify.linear.check_program_strict low target mach
                  (alloc.vec.Vec.deref mc) = ok (.Ok ()) := fun _ => ⟨mc, hmc, hrs⟩
               rw [bind_eq_ok] at hy
               obtain ⟨⟨r4, ends1⟩, hfin, hy⟩ := hy
               simp at hy
               obtain ⟨rfl, rfl⟩ := hy
               have hopt : OptimizeStep mode w core optd := by
                 unfold OptimizeStep certified certifiedOpt; rw [if_pos hc, if_pos ho]; exact ⟨hwf, hr1⟩
               exact ⟨raw, ⟨modules.val, ⟨modules⟩, core, optd, low, mach⟩, ends0, extra,
                 ⟨by rw [hlen, hin], hraw, hforall⟩, ⟨hforall, rfl, lift_ok _ _ hr, hopt, hr2, rechecked, hr3, strict⟩,
                 hextra, hfin⟩)
          · first
            | exact absurd hc hc3
            | exact absurd (by simpa [certified] using hc) hc3
            | (have hc3' := hc3
               unfold certified at hc3'
               try simp only [Bool.not_eq_true] at hc3'
               try simp only [hc3', Bool.false_eq_true, ↓reduceIte] at hy
               have strict : certified mode = true → ∃ mc,
                   BeamcCore.Orch.mach.match_read.facts.compute_match_ctx_params_with_external low
                     (alloc.vec.Vec.deref extra) = ok mc ∧
                   BeamcCore.Orch.mach_verify.linear.check_program_strict low target mach
                     (alloc.vec.Vec.deref mc) = ok (.Ok ()) := fun c => absurd c hc3
               rw [bind_eq_ok] at hy
               obtain ⟨⟨r4, ends1⟩, hfin, hy⟩ := hy
               simp at hy
               obtain ⟨rfl, rfl⟩ := hy
               have hopt : OptimizeStep mode w core optd := by
                 unfold OptimizeStep certified certifiedOpt; rw [if_pos hc, if_pos ho]; exact ⟨hwf, hr1⟩
               exact ⟨raw, ⟨modules.val, ⟨modules⟩, core, optd, low, mach⟩, ends0, extra,
                 ⟨by rw [hlen, hin], hraw, hforall⟩, ⟨hforall, rfl, lift_ok _ _ hr, hopt, hr2, rechecked, hr3, strict⟩,
                 hextra, hfin⟩)
        · rename_i ho
          rw [bind_eq_ok] at hy
          obtain ⟨r2, hr2, hy⟩ := hy
          cases r2
          case Err e => simp [branch_err, bind_ok, residual_err] at hy
          rename_i low
          simp only [branch_ok, bind_ok] at hy
          try simp only [lift, bind_ok] at hy
          rw [bind_eq_ok] at hy
          obtain ⟨r5, hr5, hy⟩ := hy
          cases r5
          case Err e => simp [branch_err, bind_ok, residual_err] at hy
          rename_i u
          cases u
          simp only [branch_ok, bind_ok] at hy
          have rechecked : certified mode = true → BeamcCore.Orch.recheck_lowered low = ok (.Ok ()) :=
            fun _ => hr5
          rw [bind_eq_ok] at hy
          obtain ⟨extra, hextra, hy⟩ := hy
          rw [bind_eq_ok] at hy
          obtain ⟨r3, hr3, hy⟩ := hy
          cases r3
          case Err e => simp [branch_err, bind_ok, residual_err] at hy
          rename_i mach
          simp only [branch_ok, bind_ok] at hy
          try simp only [lift, bind_ok] at hy
          by_cases hc3 : certified mode = true
          · first
            | exact absurd hc3 hc
            | exact absurd hc3 (by simpa [certified] using hc)
            | (have hc3' := hc3
               unfold certified at hc3'
               try simp only [hc3', ↓reduceIte] at hy
               rw [bind_eq_ok] at hy
               obtain ⟨mc, hmc, hy⟩ := hy
               rw [bind_eq_ok] at hy
               obtain ⟨rs, hrs, hy⟩ := hy
               cases rs
               case Err e => simp [branch_err, bind_ok, residual_err] at hy
               rename_i u
               cases u
               simp only [branch_ok, bind_ok] at hy
               have strict : certified mode = true → ∃ mc,
                BeamcCore.Orch.mach.match_read.facts.compute_match_ctx_params_with_external low
                  (alloc.vec.Vec.deref extra) = ok mc ∧
                BeamcCore.Orch.mach_verify.linear.check_program_strict low target mach
                  (alloc.vec.Vec.deref mc) = ok (.Ok ()) := fun _ => ⟨mc, hmc, hrs⟩
               rw [bind_eq_ok] at hy
               obtain ⟨⟨r4, ends1⟩, hfin, hy⟩ := hy
               simp at hy
               obtain ⟨rfl, rfl⟩ := hy
               have hopt : OptimizeStep mode w core core := by
                 unfold OptimizeStep certified certifiedOpt; rw [if_pos hc, if_neg ho]; exact ⟨hwf, rfl⟩
               exact ⟨raw, ⟨modules.val, ⟨modules⟩, core, core, low, mach⟩, ends0, extra,
                 ⟨by rw [hlen, hin], hraw, hforall⟩, ⟨hforall, rfl, lift_ok _ _ hr, hopt, hr2, rechecked, hr3, strict⟩,
                 hextra, hfin⟩)
          · first
            | exact absurd hc hc3
            | exact absurd (by simpa [certified] using hc) hc3
            | (have hc3' := hc3
               unfold certified at hc3'
               try simp only [Bool.not_eq_true] at hc3'
               try simp only [hc3', Bool.false_eq_true, ↓reduceIte] at hy
               have strict : certified mode = true → ∃ mc,
                   BeamcCore.Orch.mach.match_read.facts.compute_match_ctx_params_with_external low
                     (alloc.vec.Vec.deref extra) = ok mc ∧
                   BeamcCore.Orch.mach_verify.linear.check_program_strict low target mach
                     (alloc.vec.Vec.deref mc) = ok (.Ok ()) := fun c => absurd c hc3
               rw [bind_eq_ok] at hy
               obtain ⟨⟨r4, ends1⟩, hfin, hy⟩ := hy
               simp at hy
               obtain ⟨rfl, rfl⟩ := hy
               have hopt : OptimizeStep mode w core core := by
                 unfold OptimizeStep certified certifiedOpt; rw [if_pos hc, if_neg ho]; exact ⟨hwf, rfl⟩
               exact ⟨raw, ⟨modules.val, ⟨modules⟩, core, core, low, mach⟩, ends0, extra,
                 ⟨by rw [hlen, hin], hraw, hforall⟩, ⟨hforall, rfl, lift_ok _ _ hr, hopt, hr2, rechecked, hr3, strict⟩,
                 hextra, hfin⟩)
      · rename_i hc
        rw [bind_eq_ok] at hy
        obtain ⟨r1, hr1, hy⟩ := hy
        cases r1
        case Err e => simp [branch_err, bind_ok, residual_err] at hy
        rename_i optd
        simp only [branch_ok, bind_ok] at hy
        rw [bind_eq_ok] at hy
        obtain ⟨r2, hr2, hy⟩ := hy
        cases r2
        case Err e => simp [branch_err, bind_ok, residual_err] at hy
        rename_i low
        simp only [branch_ok, bind_ok] at hy
        try simp only [lift, bind_ok] at hy
        have rechecked : certified mode = true → BeamcCore.Orch.recheck_lowered low = ok (.Ok ()) := by
          intro c; unfold certified at c; exact absurd c (by simpa using hc)
        rw [bind_eq_ok] at hy
        obtain ⟨extra, hextra, hy⟩ := hy
        rw [bind_eq_ok] at hy
        obtain ⟨r3, hr3, hy⟩ := hy
        cases r3
        case Err e => simp [branch_err, bind_ok, residual_err] at hy
        rename_i mach
        simp only [branch_ok, bind_ok] at hy
        try simp only [lift, bind_ok] at hy
        by_cases hc3 : certified mode = true
        · first
          | exact absurd hc3 hc
          | exact absurd hc3 (by simpa [certified] using hc)
          | (have hc3' := hc3
             unfold certified at hc3'
             try simp only [hc3', ↓reduceIte] at hy
             rw [bind_eq_ok] at hy
             obtain ⟨mc, hmc, hy⟩ := hy
             rw [bind_eq_ok] at hy
             obtain ⟨rs, hrs, hy⟩ := hy
             cases rs
             case Err e => simp [branch_err, bind_ok, residual_err] at hy
             rename_i u
             cases u
             simp only [branch_ok, bind_ok] at hy
             have strict : certified mode = true → ∃ mc,
              BeamcCore.Orch.mach.match_read.facts.compute_match_ctx_params_with_external low
                (alloc.vec.Vec.deref extra) = ok mc ∧
              BeamcCore.Orch.mach_verify.linear.check_program_strict low target mach
                (alloc.vec.Vec.deref mc) = ok (.Ok ()) := fun _ => ⟨mc, hmc, hrs⟩
             rw [bind_eq_ok] at hy
             obtain ⟨⟨r4, ends1⟩, hfin, hy⟩ := hy
             simp at hy
             obtain ⟨rfl, rfl⟩ := hy
             have hopt : OptimizeStep mode w core optd := by
               unfold OptimizeStep certified; rw [if_neg hc]; exact hr1
             exact ⟨raw, ⟨modules.val, ⟨modules⟩, core, optd, low, mach⟩, ends0, extra,
               ⟨by rw [hlen, hin], hraw, hforall⟩, ⟨hforall, rfl, lift_ok _ _ hr, hopt, hr2, rechecked, hr3, strict⟩,
               hextra, hfin⟩)
        · first
          | exact absurd hc hc3
          | exact absurd (by simpa [certified] using hc) hc3
          | (have hc3' := hc3
             unfold certified at hc3'
             try simp only [Bool.not_eq_true] at hc3'
             try simp only [hc3', Bool.false_eq_true, ↓reduceIte] at hy
             have strict : certified mode = true → ∃ mc,
                 BeamcCore.Orch.mach.match_read.facts.compute_match_ctx_params_with_external low
                   (alloc.vec.Vec.deref extra) = ok mc ∧
                 BeamcCore.Orch.mach_verify.linear.check_program_strict low target mach
                   (alloc.vec.Vec.deref mc) = ok (.Ok ()) := fun c => absurd c hc3
             rw [bind_eq_ok] at hy
             obtain ⟨⟨r4, ends1⟩, hfin, hy⟩ := hy
             simp at hy
             obtain ⟨rfl, rfl⟩ := hy
             have hopt : OptimizeStep mode w core optd := by
               unfold OptimizeStep certified; rw [if_neg hc]; exact hr1
             exact ⟨raw, ⟨modules.val, ⟨modules⟩, core, optd, low, mach⟩, ends0, extra,
               ⟨by rw [hlen, hin], hraw, hforall⟩, ⟨hforall, rfl, lift_ok _ _ hr, hopt, hr2, rechecked, hr3, strict⟩,
               hextra, hfin⟩)
    · intro x' hx
      rw [bind_eq_ok] at hx
      obtain ⟨r, -, hx⟩ := hx
      cases r
      case Err e => simp [branch_err, bind_ok, residual_err] at hx
      simp only [branch_ok, bind_ok] at hx
      simp only [lift, bind_ok] at hx
      split at hx
      · rw [bind_eq_ok] at hx
        obtain ⟨rwf, -, hx⟩ := hx
        cases rwf
        case Err e => simp [branch_err, bind_ok, residual_err] at hx
        simp only [branch_ok, bind_ok] at hx
        try simp only [lift, bind_ok] at hx
        split at hx
        · rw [bind_eq_ok] at hx
          obtain ⟨r1, -, hx⟩ := hx
          cases r1
          case Err e => simp [branch_err, bind_ok, residual_err] at hx
          simp only [branch_ok, bind_ok] at hx
          rw [bind_eq_ok] at hx
          obtain ⟨r2, -, hx⟩ := hx
          cases r2
          case Err e => simp [branch_err, bind_ok, residual_err] at hx
          simp only [branch_ok, bind_ok] at hx
          try simp only [lift, bind_ok] at hx
          rw [bind_eq_ok] at hx
          obtain ⟨r5, -, hx⟩ := hx
          cases r5
          case Err e => simp [branch_err, bind_ok, residual_err] at hx
          simp only [branch_ok, bind_ok] at hx
          rw [bind_eq_ok] at hx
          obtain ⟨extra, -, hx⟩ := hx
          rw [bind_eq_ok] at hx
          obtain ⟨r3, -, hx⟩ := hx
          cases r3
          case Err e => simp [branch_err, bind_ok, residual_err] at hx
          simp only [branch_ok, bind_ok] at hx
          try simp only [lift, bind_ok] at hx
          try split at hx
          try (
            rw [bind_eq_ok] at hx
            obtain ⟨_, -, hx⟩ := hx
            rw [bind_eq_ok] at hx
            obtain ⟨rs, -, hx⟩ := hx
            cases rs
            case Err e => simp [branch_err, bind_ok, residual_err] at hx
            simp only [branch_ok, bind_ok] at hx)
          all_goals
            rw [bind_eq_ok] at hx
            obtain ⟨⟨r4, ends1⟩, -, hx⟩ := hx
            simp at hx
        · rw [bind_eq_ok] at hx
          obtain ⟨r2, -, hx⟩ := hx
          cases r2
          case Err e => simp [branch_err, bind_ok, residual_err] at hx
          simp only [branch_ok, bind_ok] at hx
          try simp only [lift, bind_ok] at hx
          rw [bind_eq_ok] at hx
          obtain ⟨r5, -, hx⟩ := hx
          cases r5
          case Err e => simp [branch_err, bind_ok, residual_err] at hx
          simp only [branch_ok, bind_ok] at hx
          rw [bind_eq_ok] at hx
          obtain ⟨extra, -, hx⟩ := hx
          rw [bind_eq_ok] at hx
          obtain ⟨r3, -, hx⟩ := hx
          cases r3
          case Err e => simp [branch_err, bind_ok, residual_err] at hx
          simp only [branch_ok, bind_ok] at hx
          try simp only [lift, bind_ok] at hx
          try split at hx
          try (
            rw [bind_eq_ok] at hx
            obtain ⟨_, -, hx⟩ := hx
            rw [bind_eq_ok] at hx
            obtain ⟨rs, -, hx⟩ := hx
            cases rs
            case Err e => simp [branch_err, bind_ok, residual_err] at hx
            simp only [branch_ok, bind_ok] at hx)
          all_goals
            rw [bind_eq_ok] at hx
            obtain ⟨⟨r4, ends1⟩, -, hx⟩ := hx
            simp at hx
      · rw [bind_eq_ok] at hx
        obtain ⟨r1, -, hx⟩ := hx
        cases r1
        case Err e => simp [branch_err, bind_ok, residual_err] at hx
        simp only [branch_ok, bind_ok] at hx
        rw [bind_eq_ok] at hx
        obtain ⟨r2, -, hx⟩ := hx
        cases r2
        case Err e => simp [branch_err, bind_ok, residual_err] at hx
        simp only [branch_ok, bind_ok] at hx
        try simp only [lift, bind_ok] at hx
        rw [bind_eq_ok] at hx
        obtain ⟨extra, -, hx⟩ := hx
        rw [bind_eq_ok] at hx
        obtain ⟨r3, -, hx⟩ := hx
        cases r3
        case Err e => simp [branch_err, bind_ok, residual_err] at hx
        simp only [branch_ok, bind_ok] at hx
        try simp only [lift, bind_ok] at hx
        try split at hx
        try (
          rw [bind_eq_ok] at hx
          obtain ⟨_, -, hx⟩ := hx
          rw [bind_eq_ok] at hx
          obtain ⟨rs, -, hx⟩ := hx
          cases rs
          case Err e => simp [branch_err, bind_ok, residual_err] at hx
          simp only [branch_ok, bind_ok] at hx)
        all_goals
          rw [bind_eq_ok] at hx
          obtain ⟨⟨r4, ends1⟩, -, hx⟩ := hx
          simp at hx

/-- **ORCH** (for the extracted `compile_program_with`): a successful run read `count` raw
modules, and its result is a `CompileSpec` run of the extracted stages over them followed by the
ends' `extra_external` and `finish` (at the ends' state after recording every module). -/
theorem compile_program_with_spec {I E O : Type} (inp : BeamcCore.Orch.RawModules I)
    (ends : BeamcCore.Orch.PipelineEnds E O) (inputs : I) (target : Target)
    (w : witness.ProgramWitness) (mode : Std.U64) (e0 e1 : E) (img : O)
    (h : BeamcCore.Orch.compile_program_with inp ends inputs target w mode e0 = ok (.Ok img, e1)) :
    ∃ (n : Std.Usize) (raw : List (Slice Std.U8)) (st : Stages) (eR : E)
      (extra : alloc.vec.Vec ssa.FuncId),
      inp.count inputs = ok n ∧ Decoded inp inputs n.val raw st.modules ∧
      CompileSpec mode raw target w (alloc.vec.Vec.deref extra) st ∧
      ends.extra_external eR st.low = ok extra ∧
      ends.finish eR st.mach target = ok (.Ok img, e1) := by
  unfold BeamcCore.Orch.compile_program_with at h
  rw [bind_eq_ok] at h
  obtain ⟨n, hn, h⟩ := h
  unfold BeamcCore.Orch.compile_program_with_loop at h
  have key := loop_ind _ (fun (z : E × alloc.vec.Vec beamc_core.beam.BeamModule × Std.Usize) => n.val - z.2.2.val)
    (fun z => z.2.2.val ≤ n.val ∧ ∃ raw, Decoded inp inputs z.2.2.val raw z.2.1.val)
    (fun y => y = (.Ok img, e1) → ∃ (raw : List (Slice Std.U8)) (st : Stages) (eR : E)
      (extra : alloc.vec.Vec ssa.FuncId),
      Decoded inp inputs n.val raw st.modules ∧
      CompileSpec mode raw target w (alloc.vec.Vec.deref extra) st ∧
      ends.extra_external eR st.low = ok extra ∧
      ends.finish eR st.mach target = ok (.Ok img, e1))
    (step inp ends inputs target w mode n e1 img) (e0, alloc.vec.Vec.with_capacity _ n, 0#usize) _
    ⟨by simp, [], by simp [Decoded, alloc.vec.Vec.with_capacity]⟩ h rfl
  obtain ⟨raw, st, eR, extra, hd, hs, hx, hf⟩ := key
  exact ⟨n, raw, st, eR, extra, hn, hd, hs, hx, hf⟩

end BeamcProofs.Top.Orch

namespace BeamcProofs.Top.Orch
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt BeamcProofs.Top

/-- `listModules` reads back the list it is given. -/
theorem listModules_raw (l : List (Slice Std.U8)) (n : Std.Usize) (raw : List (Slice Std.U8))
    (mods : List beamc_core.beam.BeamModule)
    (hn : listModules.count l = ok n) (hd : Decoded listModules l n.val raw mods) : raw = l := by
  obtain ⟨hlen, hraw, -⟩ := hd
  have hnl : n.val = l.length := by
    simp only [listModules] at hn
    split at hn
    · rename_i h
      have := Result.ok_injective hn
      subst this
      simp only [UScalar.val]
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt h
    · simp at hn
  apply List.ext_getElem (by omega)
  intro k hk hk'
  obtain ⟨uk, huk, hm⟩ := hraw k hk
  simp only [listModules] at hm
  rw [huk] at hm
  split at hm
  · rename_i m hm'
    have := Result.ok_injective hm
    rw [List.getElem?_eq_getElem hk'] at hm'
    simp at hm'
    rw [← this, hm']
  · simp at hm

/-- **ORCH**, discharged: a `compile_program` result (`Production.compileProgram`, the extracted
orchestration at the production ends) is a `CompileSpec` run of the extracted stages over the
same raw modules followed by the production ends' `extra_external` and `finish`. -/
theorem compileProgram_spec (prod : Production) (mode : Std.U64) (raw : List (Slice Std.U8))
    (target : Target)
    (witness : witness.ProgramWitness) (img : Image)
    (h : prod.compileProgram mode raw target witness = some img) :
    ∃ (st : Stages) (eR : prod.Ends) (extra : alloc.vec.Vec ssa.FuncId) (e1 : prod.Ends),
      CompileSpec mode raw target witness (alloc.vec.Vec.deref extra) st ∧
      prod.ends.extra_external eR st.low = ok extra ∧
      prod.ends.finish eR st.mach target = ok (.Ok img, e1) := by
  unfold Production.compileProgram at h
  split at h
  · rename_i hex
    cases h
    obtain ⟨e1, hrun⟩ := hex.choose_spec
    obtain ⟨n, raw', st, eR, extra, hn, hd, hs, hx, hf⟩ :=
      compile_program_with_spec listModules prod.ends raw target witness mode prod.ends0 e1 _ hrun
    have := listModules_raw raw n raw' st.modules hn hd
    subst this
    exact ⟨st, eR, extra, e1, hs, hx, hf⟩
  · simp at h

end BeamcProofs.Top.Orch

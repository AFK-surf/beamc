/-
`ORCH`: `compile_program` is the extracted stages in the order of `crates/beamc-core/src/lib.rs`.

`compile_program` is `compile_program_with` (extracted: `proofs/BeamcCore/Orch`) at the
production `PipelineEnds` (module reflection, the encoder and the reflection table's contents,
which stay outside the extraction and are not trusted) over the raw modules.
`compile_program_with_spec` reads one successful run of the extracted orchestration, for any
`RawModules` / `PipelineEnds` instances, as a `CompileSpec` (decode, take the reflection chunks,
lift, optimize, lower, select and validate) followed by the ends' `extra_external` and
`finish_checked` (the ends' encoding validated by `verify_encoded_layout`, the reflection table
linked by `link_reflection`).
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

theorem fragment_ok (s : Slice beamc_core.beam.BeamModule) (b : Bool) (u : Unit)
    (h : BeamcCore.Orch.beam.check_fragment s b = ok (.Ok u)) :
    beamc_core.beam.check_fragment s b = ok (.Ok ()) := by
  unfold BeamcCore.Orch.beam.check_fragment at h
  rw [bind_eq_ok] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | Ok u' => cases u'; exact hr
  | Err e => simp at h

theorem narrow_ok (prog : BeamcCore.Lift.beam.BeamProgram) (p : ssa.SsaProgram) (b : Bool) (u : Unit)
    (h : BeamcCore.Orch.ssa.program.check_narrow prog p b = ok (.Ok u)) :
    BeamcCore.Lift.ssa.program.check_narrow prog p b = ok (.Ok ()) := by
  unfold BeamcCore.Orch.ssa.program.check_narrow at h
  rw [bind_eq_ok] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | Ok u' => cases u'; exact hr
  | Err e => simp at h

/-- **The certified build's Attr / CInf allowlist** held for a decoded module: both reflection
chunks are empty or one ETF term of allowed tags (`reflection_etf::allowed`, META-RT
`RT-MODULE-INFO-ETF`). -/
def EtfAllowed (m : beamc_core.beam.BeamModule) : Prop :=
  BeamcCore.Orch.reflection_etf.allowed (alloc.vec.Vec.deref m.attr_chunk) = ok true ∧
    BeamcCore.Orch.reflection_etf.allowed (alloc.vec.Vec.deref m.cinf_chunk) = ok true

/-- `certified_reflection_etf` passed in the certified build: both chunks are allowed. -/
theorem certified_reflection_etf_ok {a c : Slice Std.U8} {mode : Std.U64}
    (h : BeamcCore.Orch.certified_reflection_etf a c mode = ok (.Ok ()))
    (hc : certified mode = true) :
    BeamcCore.Orch.reflection_etf.allowed a = ok true ∧
      BeamcCore.Orch.reflection_etf.allowed c = ok true := by
  unfold BeamcCore.Orch.certified_reflection_etf at h
  simp only [lift, bind_ok] at h
  rw [bind_eq_ok] at h
  obtain ⟨b, hb, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨b1, hb1, h⟩ := h
  unfold certified at hc
  split at h
  · exfalso
    rw [bind_eq_ok] at h
    obtain ⟨_, -, h⟩ := h
    rw [bind_eq_ok] at h
    obtain ⟨_, -, h⟩ := h
    simp at h
  · rename_i hcond
    have hbb : b = true ∧ b1 = true := by
      revert hcond hc
      cases b <;> cases b1 <;> simp
    rw [hb, hb1, hbb.1, hbb.2]
    exact ⟨rfl, rfl⟩

theorem forall₂_append {α β : Type} {R : α → β → Prop} :
    ∀ {l1 l2 : List α} {m1 m2 : List β}, List.Forall₂ R l1 m1 → List.Forall₂ R l2 m2 →
      List.Forall₂ R (l1 ++ l2) (m1 ++ m2)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hab h1, h2 => .cons hab (forall₂_append h1 h2)

/-! ## The atom-table check -/

theorem orch_slice_index_ok {α} {s : Slice α} {i : Usize} {x : α} (h : Slice.index_usize s i = ok x) :
    ∃ hi : i.val < s.val.length, x = s.val[i.val] := by
  unfold Slice.index_usize at h
  rcases hx : s.val[i.val]? with _ | y
  · have : s[i]? = s.val[i.val]? := rfl
    rw [this, hx] at h; simp at h
  · have : s[i]? = s.val[i.val]? := rfl
    rw [this, hx] at h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨hi, (Result.ok_injective h).symm⟩

theorem deref_val_orch {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  first | rfl | simp [alloc.vec.Vec.deref]

theorem orch_string_clone (s : String) :
    BeamcCore.Orch.alloc.string.String.Insts.CoreCloneClone.clone s = ok s := rfl

/-- The orchestration's `core_atoms` (`core_ssa.atom_table.clone()`) is the lifted table. -/
theorem clone_atoms (v c : alloc.vec.Vec String)
    (h : alloc.vec.CloneVec.clone BeamcCore.Orch.alloc.string.String.Insts.CoreCloneClone v = ok c) :
    c.val = v.val := by
  have spec := List.clone_spec (l := v.slice.val)
    (clone := BeamcCore.Orch.alloc.string.String.Insts.CoreCloneClone.clone)
    (fun x _ => orch_string_clone x)
  obtain ⟨l', hl', hp⟩ : ∃ l', List.clone BeamcCore.Orch.alloc.string.String.Insts.CoreCloneClone.clone
      v.slice.val = ok l' ∧ l'.val = v.slice.val := by
    cases hc : List.clone BeamcCore.Orch.alloc.string.String.Insts.CoreCloneClone.clone v.slice.val <;>
      rw [hc] at spec <;> simp_all [Aeneas.Std.WP.spec_ok]
  have hl'' : List.clone (core.clone.Clone.clone BeamcCore.Orch.alloc.string.String.Insts.CoreCloneClone)
      v.slice.val = ok l' := hl'
  simp [alloc.vec.CloneVec.clone, Slice.clone, hl', hl''] at h
  subst h
  simp [alloc.vec.Vec.val, hp]

/-- `extends_strings_loop` returning `true`: every index below the prefix's length agrees. -/
theorem extends_strings_loop_true (v p : Slice String) (same : Bool) (i : Std.Usize)
    (hi : i.val ≤ p.val.length)
    (hpre : same = true → ∀ k, k < i.val → v.val[k]? = p.val[k]?)
    (h : BeamcCore.Orch.extends_strings_loop v p same i = ok true) :
    ∀ k, k < p.val.length → v.val[k]? = p.val[k]? := by
  unfold BeamcCore.Orch.extends_strings_loop at h
  have key := loop_ind _ (fun (z : Bool × Std.Usize) => p.val.length - z.2.val)
    (fun z => z.2.val ≤ p.val.length ∧ (z.1 = true → ∀ k, k < z.2.val → v.val[k]? = p.val[k]?))
    (fun b => b = true → ∀ k, k < p.val.length → v.val[k]? = p.val[k]?)
    (by
      rintro ⟨sm, j⟩ ⟨hj, hinv⟩
      dsimp only at hj hinv
      simp only [BeamcCore.Orch.extends_strings_loop.body]
      by_cases hlt : j < Slice.len p
      · have hjv : j.val < p.val.length := hlt
        simp only [hlt, ite_true]
        constructor
        · intro y hy
          rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
          rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
          rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
          rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
          simp at hy
        · intro x' hx
          rw [bind_eq_ok] at hx; obtain ⟨s, hs, hx⟩ := hx
          rw [bind_eq_ok] at hx; obtain ⟨s1, hs1, hx⟩ := hx
          rw [bind_eq_ok] at hx; obtain ⟨b, hb, hx⟩ := hx
          rw [bind_eq_ok] at hx; obtain ⟨j1, hj1, hx⟩ := hx
          have hx' := Result.ok_injective hx
          simp only [cont.injEq] at hx'
          subst hx'
          have hj1v := add1_ok _ _ hj1
          obtain ⟨hsl, hsv⟩ := orch_slice_index_ok hs
          obtain ⟨hs1l, hs1v⟩ := orch_slice_index_ok hs1
          have hbv : b = (s == s1) := by
            have : BeamcCore.Orch.alloc.string.String.Insts.CoreCmpPartialEqString.eq s s1 = ok (s == s1) := rfl
            exact Result.ok_injective (hb.symm.trans this)
          refine ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
          dsimp only
          intro hand k hk
          simp only [Bool.and_eq_true] at hand
          obtain ⟨hsm, hbt⟩ := hand
          rw [hj1v] at hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
          · exact hinv hsm k hk
          · subst hk
            rw [hbv, beq_iff_eq] at hbt
            rw [List.getElem?_eq_getElem hsl, List.getElem?_eq_getElem hs1l, ← hsv, ← hs1v, hbt]
      · have hge : p.val.length ≤ j.val := by
          have : ¬ j.val < p.val.length := hlt
          omega
        simp only [hlt, ite_false]
        constructor
        · intro y hy hyt
          have := Result.ok_injective hy
          simp only [done.injEq] at this
          subst this
          intro k hk
          exact hinv hyt k (by omega)
        · intro x' hx
          simp at hx)
    (same, i) true ⟨hi, hpre⟩ h
  exact key rfl

/-- `same_strings` returning `true`: the two tables are the same list. -/
theorem same_strings_true (a b : Slice String)
    (h : BeamcCore.Orch.same_strings a b = ok true) : a.val = b.val := by
  unfold BeamcCore.Orch.same_strings at h
  rw [bind_eq_ok] at h
  obtain ⟨e, he, h⟩ := h
  have h' := Result.ok_injective h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨hlen, rfl⟩ := h'
  have hl : a.val.length = b.val.length := by
    have : (Slice.len a).val = (Slice.len b).val := by rw [hlen]
    simpa using this
  unfold BeamcCore.Orch.extends_strings at he
  have hnl : ¬ Slice.len a < Slice.len b := by
    intro c
    have : a.val.length < b.val.length := c
    omega
  simp only [hnl, ite_false] at he
  have agree := extends_strings_loop_true a b true 0#usize (by simp)
    (fun _ k hk => by simp at hk) he
  apply List.ext_getElem? 
  intro k
  by_cases hk : k < b.val.length
  · exact agree k hk
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The orchestration's `core_exports` (`core_ssa.exports.clone()`) is the lifted export rows. -/
theorem clone_exports (v c : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32 × BeamcCore.Opt.ssa.FuncId))
    (h : alloc.vec.CloneVec.clone (BuiltinClone (Std.U32 × Std.U32 × Std.U32 × BeamcCore.Opt.ssa.FuncId))
      v = ok c) : c.val = v.val := by
  have spec := List.clone_spec (l := v.slice.val)
    (clone := (BuiltinClone (Std.U32 × Std.U32 × Std.U32 × BeamcCore.Opt.ssa.FuncId)).clone)
    (fun x _ => rfl)
  obtain ⟨l', hl', hp⟩ : ∃ l', List.clone (BuiltinClone (Std.U32 × Std.U32 × Std.U32 ×
      BeamcCore.Opt.ssa.FuncId)).clone v.slice.val = ok l' ∧ l'.val = v.slice.val := by
    cases hc : List.clone (BuiltinClone (Std.U32 × Std.U32 × Std.U32 × BeamcCore.Opt.ssa.FuncId)).clone
        v.slice.val <;> rw [hc] at spec <;> simp_all [Aeneas.Std.WP.spec_ok]
  simp [alloc.vec.CloneVec.clone, Slice.clone, hl'] at h
  subst h
  simp [alloc.vec.Vec.val, hp]

/-- `same_exports` returning `true`: the two export tables are the same list. -/
theorem same_exports_true (a b : Slice (Std.U32 × Std.U32 × Std.U32 × BeamcCore.Opt.ssa.FuncId))
    (h : BeamcCore.Orch.same_exports a b = ok true) : a.val = b.val := by
  unfold BeamcCore.Orch.same_exports at h
  have hlen : a.val.length = b.val.length := by
    by_contra hne
    have : (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro e; apply hne; have := congrArg UScalar.val e; simpa [Slice.len] using this
    simp [this] at h
  have hne : ¬ (Slice.len a != Slice.len b) = true := by
    simp only [bne_iff_ne, ne_eq, not_not]
    apply UScalar.eq_of_val_eq; simpa [Slice.len] using hlen
  simp only [hne, ↓reduceIte] at h
  unfold BeamcCore.Orch.same_exports_loop at h
  have key := loop_ind _ (fun (z : Bool × Std.Usize) => a.val.length + 1 - z.2.val)
    (fun z => z.2.val ≤ a.val.length ∧ (z.1 = true → ∀ k < z.2.val, a.val[k]? = b.val[k]?))
    (fun r => r = true → ∀ k < a.val.length, a.val[k]? = b.val[k]?)
    (by
      rintro ⟨same, i⟩ ⟨hle, hinv⟩
      dsimp only at hle hinv
      simp only [BeamcCore.Orch.same_exports_loop.body]
      by_cases hlt : i < Slice.len a
      · have hltv : i.val < a.val.length := by simpa [Slice.len] using hlt
        simp only [hlt, ↓reduceIte]
        constructor
        · intro y hy
          obtain ⟨⟨_, _, _, _⟩, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨⟨_, _, _, _⟩, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases Result.ok_injective hy
        · intro x' hx
          obtain ⟨⟨i2, i3, i4, fi⟩, hxa, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨⟨i5, i6, i7, fi1⟩, hxb, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨i8, hi8, hx⟩ := (bind_eq_ok _ _ _).mp hx
          have hi8v := add1_ok _ _ hi8
          have hx' := Result.ok_injective hx
          simp only [cont.injEq] at hx'
          subst hx'
          obtain ⟨_, ea⟩ := orch_slice_index_ok hxa
          obtain ⟨hib, eb⟩ := orch_slice_index_ok hxb
          dsimp only
          refine ⟨⟨by omega, fun hs k hk => ?_⟩, by omega⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
          obtain ⟨hs0, ⟨⟨e2, e3⟩, e4⟩, e5⟩ := hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show k < i.val + 1 by omega) with hk' | hk'
          · exact hinv hs0 k hk'
          · subst hk'
            rw [List.getElem?_eq_getElem hltv, List.getElem?_eq_getElem hib, ← ea, ← eb, e2, e3, e4, e5]
      · simp only [hlt, ↓reduceIte]
        constructor
        · intro y hy hyt
          have hy' := Result.ok_injective hy
          simp only [done.injEq] at hy'
          subst hy'
          have : ¬ i.val < a.val.length := by simpa [Slice.len] using hlt
          intro k hk
          exact hinv hyt k (by omega)
        · intro x' hx
          cases Result.ok_injective hx)
    (true, 0#usize) true ⟨by simp, fun _ k hk => by simp at hk⟩ h
  have hall := key rfl
  apply List.ext_getElem? 
  intro k
  by_cases hk : k < a.val.length
  · exact hall k hk
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! ## The orchestration -/

/-- What the decode loop has done after `i` modules: read `raw` (the first `i` raw modules),
decoded each and taken its reflection chunks (`stripReflection`). -/
def Decoded {I : Type} (inp : BeamcCore.Orch.RawModules I) (inputs : I) (mode : Std.U64) (i : Nat)
    (raw : List (Slice Std.U8)) (modules : List beamc_core.beam.BeamModule) : Prop :=
  raw.length = i ∧
  (∀ k (hk : k < raw.length), ∃ uk : Std.Usize, uk.val = k ∧ inp.module inputs uk = ok raw[k]) ∧
  List.Forall₂ (fun r m => ∃ decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
    m = stripReflection decoded) raw modules ∧
  (certified mode = true → ∀ r ∈ raw, ∃ decoded,
    beamc_core.beam.decode_module r = ok (.Ok decoded) ∧ EtfAllowed decoded)

-- The certified branch splits again on CUT-SWITCH: two copies of the stage tail.
set_option maxHeartbeats 800000 in
/-- One iteration of the decode loop, or its exit into the stages. -/
theorem step {I E : Type} (inp : BeamcCore.Orch.RawModules I)
    (ends : BeamcCore.Orch.PipelineEnds E) (inputs : I) (target : Target)
    (w : witness.ProgramWitness) (mode : Std.U64) (n : Std.Usize) (e1 : E) (img : BeamcCore.Verify.encode.CompiledProgram) :
    ∀ x : E × alloc.vec.Vec beamc_core.beam.BeamModule × Std.Usize,
      (x.2.2.val ≤ n.val ∧ ∃ raw, Decoded inp inputs mode x.2.2.val raw x.2.1.val) →
      (∀ y, BeamcCore.Orch.compile_program_with_loop.body inp ends inputs target w mode n x.1 x.2.1
          x.2.2
          = ok (done y) →
        y = (.Ok img, e1) → ∃ (raw : List (Slice Std.U8)) (st : Stages) (eR : E)
          (extra : alloc.vec.Vec ssa.FuncId),
          Decoded inp inputs mode n.val raw st.modules ∧
          CompileSpec mode raw target w (alloc.vec.Vec.deref extra) st ∧
          ends.extra_external eR st.low = ok extra ∧
          (BeamcCore.Orch.finish_checked ends eR st.mach target (certified mode) = ok (.Ok img, e1) ∧
            LinkedRowsChecked st.beam st.mach img)) ∧
      (∀ x', BeamcCore.Orch.compile_program_with_loop.body inp ends inputs target w mode n x.1 x.2.1
          x.2.2
          = ok (cont x') →
        (x'.2.2.val ≤ n.val ∧ ∃ raw, Decoded inp inputs mode x'.2.2.val raw x'.2.1.val) ∧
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
      obtain ⟨r1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases r1
      case Err e =>
        simp only [branch_err, bind_ok, residual_err] at hy
        intro hc; subst hc; simp at hy
      simp only [branch_ok, bind_ok] at hy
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
        obtain ⟨r1, hr1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        cases r1
        case Err e => simp [branch_err, bind_ok, residual_err] at hx
        rename_i u1
        cases u1
        simp only [branch_ok, bind_ok] at hx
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
        have hchunks : attr = v.attr_chunk ∧ cinf = v.cinf_chunk := by
          have := BeamcProofs.Frontend.take_reflection_chunks_eq v
          simp only [BeamcCore.Orch.beam.take_reflection_chunks] at ht
          rw [this] at ht
          have := Result.ok_injective ht
          simp at this
          exact ⟨this.1.symm, this.2.1.symm⟩
        have hdk := decode_ok _ _ hr
        have hi1v := add1_ok _ _ hi1
        have hpv := push_ok _ _ _ hpush
        obtain ⟨hlen, hraw, hforall, hallow⟩ := hdec
        try dsimp only
        refine ⟨⟨by omega, raw ++ [r0], ?_, ?_, ?_, ?_⟩, by omega⟩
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
        · intro hc r hmem
          rcases List.mem_append.mp hmem with hm | hm
          · exact hallow hc r hm
          · rw [List.mem_singleton] at hm
            subst hm
            refine ⟨v, hdk, ?_⟩
            have := certified_reflection_etf_ok hr1 hc
            unfold EtfAllowed
            rw [← hchunks.1, ← hchunks.2]
            exact this
  · have hge : n.val ≤ i.val := by
      have : ¬ i.val < n.val := hlt
      omega
    simp only [hlt, ite_false]
    constructor
    · intro y hy hyimg
      subst hyimg
      simp only [lift, bind_ok] at hy
      rw [bind_eq_ok] at hy
      obtain ⟨rf, hrf, hy⟩ := hy
      cases rf
      case Err e => simp [branch_err, bind_ok, residual_err] at hy
      rename_i u
      simp only [branch_ok, bind_ok] at hy
      have hfrag := fragment_ok _ _ u hrf
      -- `certified_no_on_load` (the certified build refuses a module with an on_load hook)
      try simp only [lift, bind_ok] at hy
      rw [bind_eq_ok] at hy
      obtain ⟨rol, _, hy⟩ := hy
      cases rol
      case Err e => simp [branch_err, bind_ok, residual_err] at hy
      simp only [branch_ok, bind_ok] at hy
      rw [bind_eq_ok] at hy
      obtain ⟨r, hr, hy⟩ := hy
      cases r
      case Err e => simp [branch_err, bind_ok, residual_err] at hy
      rename_i core
      simp only [branch_ok, bind_ok] at hy
      rw [bind_eq_ok] at hy
      obtain ⟨ca, hca, hy⟩ := hy
      try simp only [lift, bind_ok] at hy
      rw [bind_eq_ok] at hy
      obtain ⟨rn, hrn, hy⟩ := hy
      cases rn
      case Err e => simp [branch_err, bind_ok, residual_err] at hy
      rename_i un
      simp only [branch_ok, bind_ok] at hy
      have hnarrow := narrow_ok _ _ _ un hrn
      try simp only [lift, bind_ok] at hy
      rw [bind_eq_ok] at hy
      obtain ⟨cx, hcx, hy⟩ := hy
      try simp only [lift, bind_ok] at hy
      obtain ⟨hlen, hraw, hforall, hallow⟩ := hdec
      have hin : i.val = n.val := by omega
      by_cases hc : ((mode &&& BeamcCore.Orch.build_mode.CERTIFIED) != 0#u64) = true
      · simp only [hc, ↓reduceIte] at hy
        rw [bind_eq_ok] at hy
        obtain ⟨rwf, hwf, hy⟩ := hy
        cases rwf
        case Err e => simp [branch_err, bind_ok, residual_err] at hy
        rename_i checked
        cases checked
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
        try simp only [lift, bind_ok] at hy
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
             try simp only [lift, bind_ok] at hy
             by_cases hcs : cutSwitch mode = true
             · have hcs' := hcs
               unfold cutSwitch at hcs'
               try simp only [hcs', ↓reduceIte] at hy
               rw [bind_eq_ok] at hy
               obtain ⟨⟨cfi, code⟩, hcut, hy⟩ := hy
               change (if (code != BeamcCore.Orch.opt_verify.VALID) = true then _ else _) = _ at hy
               by_cases hv : (code != BeamcCore.Orch.opt_verify.VALID) = true
               · simp only [hv, ↓reduceIte] at hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 simp at hy
               · have hv' : (code != BeamcCore.Orch.opt_verify.VALID) = false := Bool.eq_false_iff.mpr hv
                 simp only [hv', Bool.false_eq_true, ↓reduceIte] at hy
                 have strict : certified mode = true → cutSwitch mode = false → ∃ mc,
                   BeamcCore.Orch.mach.match_read.facts.compute_match_ctx_params_with_external low
                     (alloc.vec.Vec.deref extra) = ok mc ∧
                   BeamcCore.Orch.mach_verify.linear.check_program_strict low target mach
                     (alloc.vec.Vec.deref mc) = ok (.Ok ()) := fun _ h => absurd hcs (by simp [h])
                 have cut : certified mode = true → cutSwitch mode = true → ∃ fi code,
                   BeamcCore.Orch.certcheck_mach.path_check.check_program_cut low target mach
                     (alloc.vec.Vec.deref w.cut_certs) = ok (fi, code) ∧ (code != BeamcCore.Orch.opt_verify.VALID) = false := fun _ _ => ⟨cfi, code, hcut, hv'⟩
                 rw [bind_eq_ok] at hy
                 obtain ⟨bsame, hsame, hy⟩ := hy
                 cases bsame
                 case false =>
                   simp only [Bool.false_eq_true, ↓reduceIte] at hy
                   rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                   rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                   simp at hy
                 simp only [↓reduceIte] at hy
                 try simp only [lift, bind_ok] at hy
                 rw [bind_eq_ok] at hy
                 obtain ⟨bx, hsx, hy⟩ := hy
                 cases bx
                 case false =>
                   simp only [Bool.false_eq_true, ↓reduceIte] at hy
                   rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                   rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                   simp at hy
                 simp only [↓reduceIte] at hy
                 try simp only [lift, bind_ok] at hy
                 rw [bind_eq_ok] at hy
                 obtain ⟨⟨r4, ends1⟩, hfin, hy⟩ := hy
                 cases r4
                 case Err e => simp [branch_err, bind_ok, residual_err] at hy
                 rename_i img'
                 first
                 | simp only [branch_ok, bind_ok] at hy
                 | (beta_reduce at hy; simp only [branch_ok, bind_ok] at hy)
                 | (simp only [] at hy; simp only [branch_ok, bind_ok] at hy)
                 | (simp at hy; try simp only [branch_ok, bind_ok] at hy)
                 -- FUNINDEX-NEWINDEX-CHECK / IMAGE-FUNS: `fun_keys`, `fun_index_table`, `check_linked_indices`
                 rw [bind_eq_ok] at hy; obtain ⟨keys, hkeys, hy⟩ := hy
                 rw [bind_eq_ok] at hy; obtain ⟨rt, hrt, hy⟩ := hy
                 cases rt
                 case Err e => simp [branch_err, bind_ok, residual_err] at hy
                 rename_i fiff
                 obtain ⟨fi, ff⟩ := fiff
                 try simp only [branch_ok, bind_ok] at hy
                 simp at hy
                 rw [bind_eq_ok] at hy; obtain ⟨b2, hb2, hy⟩ := hy
                 cases b2
                 case false =>
                   simp only [Bool.false_eq_true, ↓reduceIte] at hy
                   rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                   rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                   simp at hy
                 simp only [↓reduceIte] at hy
                 -- CLOSURE-KEY-UNIQUE: `check_linked_keys_unique` (a refusal is an `Err`, not this `Ok`)
                 rw [bind_eq_ok] at hy; obtain ⟨b3, -, hy⟩ := hy
                 cases b3
                 case false =>
                   simp only [Bool.false_eq_true, ↓reduceIte] at hy
                   rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                   rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                   simp at hy
                 simp only [↓reduceIte] at hy
                 simp at hy
                 obtain ⟨rfl, rfl⟩ := hy
                 have linked : LinkedRowsChecked ⟨modules⟩ mach _ := ⟨keys, fi, ff, hkeys, hrt, hb2⟩
                 have hatoms : mach.atom_table.val = core.atom_table.val := by
                   have h1 := same_strings_true _ _ hsame
                   rw [deref_val_orch, deref_val_orch] at h1
                   rw [h1]
                   exact clone_atoms _ _ hca
                 have hexports : mach.exports.val = core.exports.val := by
                   have h1 := same_exports_true _ _ hsx
                   rw [deref_val_orch, deref_val_orch] at h1
                   rw [h1]
                   exact clone_exports _ _ hcx
                 have hopt : OptimizeStep mode w core core := by
                   unfold OptimizeStep certified; rw [if_pos hc]; exact ⟨hwf, rfl⟩
                 exact ⟨raw, ⟨modules.val, ⟨modules⟩, core, core, low, mach⟩, ends0, extra,
                   ⟨by rw [hlen, hin], hraw, hforall, hallow⟩, ⟨hforall, rfl, lift_ok _ _ hr, hopt, hr2, rechecked, (by have e : certified mode = true := (by first | exact hc | (unfold certified; simpa using hc) | simpa [certified] using hc); rw [e]; exact hr3), strict, cut, hatoms, hfrag, hnarrow, hexports⟩,
                   hextra, (by have e : certified mode = true := (by first | exact hc | (unfold certified; simpa using hc) | simpa [certified] using hc); rw [e]; exact hfin), linked⟩
             · have hcs' := hcs
               unfold cutSwitch at hcs'
               try simp only [Bool.not_eq_true] at hcs'
               try simp only [hcs', Bool.false_eq_true, ↓reduceIte] at hy
               rw [bind_eq_ok] at hy
               obtain ⟨mc, hmc, hy⟩ := hy
               rw [bind_eq_ok] at hy
               obtain ⟨rs, hrs, hy⟩ := hy
               cases rs
               case Err e => simp [branch_err, bind_ok, residual_err] at hy
               rename_i u
               cases u
               simp only [branch_ok, bind_ok] at hy
               have strict : certified mode = true → cutSwitch mode = false → ∃ mc,
                 BeamcCore.Orch.mach.match_read.facts.compute_match_ctx_params_with_external low
                   (alloc.vec.Vec.deref extra) = ok mc ∧
                 BeamcCore.Orch.mach_verify.linear.check_program_strict low target mach
                   (alloc.vec.Vec.deref mc) = ok (.Ok ()) := fun _ _ => ⟨mc, hmc, hrs⟩
               have cut : certified mode = true → cutSwitch mode = true → ∃ fi code,
                 BeamcCore.Orch.certcheck_mach.path_check.check_program_cut low target mach
                   (alloc.vec.Vec.deref w.cut_certs) = ok (fi, code) ∧ (code != BeamcCore.Orch.opt_verify.VALID) = false := fun _ h => absurd h hcs
               rw [bind_eq_ok] at hy
               obtain ⟨bsame, hsame, hy⟩ := hy
               cases bsame
               case false =>
                 simp only [Bool.false_eq_true, ↓reduceIte] at hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 simp at hy
               simp only [↓reduceIte] at hy
               try simp only [lift, bind_ok] at hy
               rw [bind_eq_ok] at hy
               obtain ⟨bx, hsx, hy⟩ := hy
               cases bx
               case false =>
                 simp only [Bool.false_eq_true, ↓reduceIte] at hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 simp at hy
               simp only [↓reduceIte] at hy
               try simp only [lift, bind_ok] at hy
               rw [bind_eq_ok] at hy
               obtain ⟨⟨r4, ends1⟩, hfin, hy⟩ := hy
               cases r4
               case Err e => simp [branch_err, bind_ok, residual_err] at hy
               rename_i img'
               first
               | simp only [branch_ok, bind_ok] at hy
               | (beta_reduce at hy; simp only [branch_ok, bind_ok] at hy)
               | (simp only [] at hy; simp only [branch_ok, bind_ok] at hy)
               | (simp at hy; try simp only [branch_ok, bind_ok] at hy)
               -- FUNINDEX-NEWINDEX-CHECK / IMAGE-FUNS: `fun_keys`, `fun_index_table`, `check_linked_indices`
               rw [bind_eq_ok] at hy; obtain ⟨keys, hkeys, hy⟩ := hy
               rw [bind_eq_ok] at hy; obtain ⟨rt, hrt, hy⟩ := hy
               cases rt
               case Err e => simp [branch_err, bind_ok, residual_err] at hy
               rename_i fiff
               obtain ⟨fi, ff⟩ := fiff
               try simp only [branch_ok, bind_ok] at hy
               simp at hy
               rw [bind_eq_ok] at hy; obtain ⟨b2, hb2, hy⟩ := hy
               cases b2
               case false =>
                 simp only [Bool.false_eq_true, ↓reduceIte] at hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 simp at hy
               simp only [↓reduceIte] at hy
               -- CLOSURE-KEY-UNIQUE: `check_linked_keys_unique` (a refusal is an `Err`, not this `Ok`)
               rw [bind_eq_ok] at hy; obtain ⟨b3, -, hy⟩ := hy
               cases b3
               case false =>
                 simp only [Bool.false_eq_true, ↓reduceIte] at hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 simp at hy
               simp only [↓reduceIte] at hy
               simp at hy
               obtain ⟨rfl, rfl⟩ := hy
               have linked : LinkedRowsChecked ⟨modules⟩ mach _ := ⟨keys, fi, ff, hkeys, hrt, hb2⟩
               have hatoms : mach.atom_table.val = core.atom_table.val := by
                 have h1 := same_strings_true _ _ hsame
                 rw [deref_val_orch, deref_val_orch] at h1
                 rw [h1]
                 exact clone_atoms _ _ hca
               have hexports : mach.exports.val = core.exports.val := by
                 have h1 := same_exports_true _ _ hsx
                 rw [deref_val_orch, deref_val_orch] at h1
                 rw [h1]
                 exact clone_exports _ _ hcx
               have hopt : OptimizeStep mode w core core := by
                 unfold OptimizeStep certified; rw [if_pos hc]; exact ⟨hwf, rfl⟩
               exact ⟨raw, ⟨modules.val, ⟨modules⟩, core, core, low, mach⟩, ends0, extra,
                 ⟨by rw [hlen, hin], hraw, hforall, hallow⟩, ⟨hforall, rfl, lift_ok _ _ hr, hopt, hr2, rechecked, (by have e : certified mode = true := (by first | exact hc | (unfold certified; simpa using hc) | simpa [certified] using hc); rw [e]; exact hr3), strict, cut, hatoms, hfrag, hnarrow, hexports⟩,
                 hextra, (by have e : certified mode = true := (by first | exact hc | (unfold certified; simpa using hc) | simpa [certified] using hc); rw [e]; exact hfin), linked⟩)
        · first
          | exact absurd hc hc3
          | exact absurd (by simpa [certified] using hc) hc3
          | (have hc3' := hc3
             unfold certified at hc3'
             try simp only [Bool.not_eq_true] at hc3'
             try simp only [hc3', Bool.false_eq_true, ↓reduceIte] at hy
             have strict : certified mode = true → cutSwitch mode = false → ∃ mc,
               BeamcCore.Orch.mach.match_read.facts.compute_match_ctx_params_with_external low
                 (alloc.vec.Vec.deref extra) = ok mc ∧
               BeamcCore.Orch.mach_verify.linear.check_program_strict low target mach
                 (alloc.vec.Vec.deref mc) = ok (.Ok ()) := fun c => absurd c hc3
             have cut : certified mode = true → cutSwitch mode = true → ∃ fi code,
               BeamcCore.Orch.certcheck_mach.path_check.check_program_cut low target mach
                 (alloc.vec.Vec.deref w.cut_certs) = ok (fi, code) ∧ (code != BeamcCore.Orch.opt_verify.VALID) = false := fun c => absurd c hc3
             rw [bind_eq_ok] at hy
             obtain ⟨bsame, hsame, hy⟩ := hy
             cases bsame
             case false =>
               simp only [Bool.false_eq_true, ↓reduceIte] at hy
               rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
               rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
               simp at hy
             simp only [↓reduceIte] at hy
             try simp only [lift, bind_ok] at hy
             rw [bind_eq_ok] at hy
             obtain ⟨bx, hsx, hy⟩ := hy
             cases bx
             case false =>
               simp only [Bool.false_eq_true, ↓reduceIte] at hy
               rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
               rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
               simp at hy
             simp only [↓reduceIte] at hy
             try simp only [lift, bind_ok] at hy
             rw [bind_eq_ok] at hy
             obtain ⟨⟨r4, ends1⟩, hfin, hy⟩ := hy
             cases r4
             case Err e => simp [branch_err, bind_ok, residual_err] at hy
             rename_i img'
             first
             | simp only [branch_ok, bind_ok] at hy
             | (beta_reduce at hy; simp only [branch_ok, bind_ok] at hy)
             | (simp only [] at hy; simp only [branch_ok, bind_ok] at hy)
             | (simp at hy; try simp only [branch_ok, bind_ok] at hy)
             -- FUNINDEX-NEWINDEX-CHECK / IMAGE-FUNS: `fun_keys`, `fun_index_table`, `check_linked_indices`
             rw [bind_eq_ok] at hy; obtain ⟨keys, hkeys, hy⟩ := hy
             rw [bind_eq_ok] at hy; obtain ⟨rt, hrt, hy⟩ := hy
             cases rt
             case Err e => simp [branch_err, bind_ok, residual_err] at hy
             rename_i fiff
             obtain ⟨fi, ff⟩ := fiff
             try simp only [branch_ok, bind_ok] at hy
             simp at hy
             rw [bind_eq_ok] at hy; obtain ⟨b2, hb2, hy⟩ := hy
             cases b2
             case false =>
               simp only [Bool.false_eq_true, ↓reduceIte] at hy
               rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
               rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
               simp at hy
             simp only [↓reduceIte] at hy
             -- CLOSURE-KEY-UNIQUE: `check_linked_keys_unique` (a refusal is an `Err`, not this `Ok`)
             rw [bind_eq_ok] at hy; obtain ⟨b3, -, hy⟩ := hy
             cases b3
             case false =>
               simp only [Bool.false_eq_true, ↓reduceIte] at hy
               rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
               rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
               simp at hy
             simp only [↓reduceIte] at hy
             simp at hy
             obtain ⟨rfl, rfl⟩ := hy
             have linked : LinkedRowsChecked ⟨modules⟩ mach _ := ⟨keys, fi, ff, hkeys, hrt, hb2⟩
             have hatoms : mach.atom_table.val = core.atom_table.val := by
               have h1 := same_strings_true _ _ hsame
               rw [deref_val_orch, deref_val_orch] at h1
               rw [h1]
               exact clone_atoms _ _ hca
             have hexports : mach.exports.val = core.exports.val := by
               have h1 := same_exports_true _ _ hsx
               rw [deref_val_orch, deref_val_orch] at h1
               rw [h1]
               exact clone_exports _ _ hcx
             have hopt : OptimizeStep mode w core core := by
               unfold OptimizeStep certified; rw [if_pos hc]; exact ⟨hwf, rfl⟩
             exact ⟨raw, ⟨modules.val, ⟨modules⟩, core, core, low, mach⟩, ends0, extra,
               ⟨by rw [hlen, hin], hraw, hforall, hallow⟩, ⟨hforall, rfl, lift_ok _ _ hr, hopt, hr2, rechecked, (by have e : certified mode = true := (by first | exact hc | (unfold certified; simpa using hc) | simpa [certified] using hc); rw [e]; exact hr3), strict, cut, hatoms, hfrag, hnarrow, hexports⟩,
               hextra, hfin, linked⟩)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hy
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
        try simp only [lift, bind_ok] at hy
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
             try simp only [lift, bind_ok] at hy
             by_cases hcs : cutSwitch mode = true
             · have hcs' := hcs
               unfold cutSwitch at hcs'
               try simp only [hcs', ↓reduceIte] at hy
               rw [bind_eq_ok] at hy
               obtain ⟨⟨cfi, code⟩, hcut, hy⟩ := hy
               change (if (code != BeamcCore.Orch.opt_verify.VALID) = true then _ else _) = _ at hy
               by_cases hv : (code != BeamcCore.Orch.opt_verify.VALID) = true
               · simp only [hv, ↓reduceIte] at hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 simp at hy
               · have hv' : (code != BeamcCore.Orch.opt_verify.VALID) = false := Bool.eq_false_iff.mpr hv
                 simp only [hv', Bool.false_eq_true, ↓reduceIte] at hy
                 have strict : certified mode = true → cutSwitch mode = false → ∃ mc,
                   BeamcCore.Orch.mach.match_read.facts.compute_match_ctx_params_with_external low
                     (alloc.vec.Vec.deref extra) = ok mc ∧
                   BeamcCore.Orch.mach_verify.linear.check_program_strict low target mach
                     (alloc.vec.Vec.deref mc) = ok (.Ok ()) := fun _ h => absurd hcs (by simp [h])
                 have cut : certified mode = true → cutSwitch mode = true → ∃ fi code,
                   BeamcCore.Orch.certcheck_mach.path_check.check_program_cut low target mach
                     (alloc.vec.Vec.deref w.cut_certs) = ok (fi, code) ∧ (code != BeamcCore.Orch.opt_verify.VALID) = false := fun _ _ => ⟨cfi, code, hcut, hv'⟩
                 rw [bind_eq_ok] at hy
                 obtain ⟨bsame, hsame, hy⟩ := hy
                 cases bsame
                 case false =>
                   simp only [Bool.false_eq_true, ↓reduceIte] at hy
                   rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                   rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                   simp at hy
                 simp only [↓reduceIte] at hy
                 try simp only [lift, bind_ok] at hy
                 rw [bind_eq_ok] at hy
                 obtain ⟨bx, hsx, hy⟩ := hy
                 cases bx
                 case false =>
                   simp only [Bool.false_eq_true, ↓reduceIte] at hy
                   rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                   rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                   simp at hy
                 simp only [↓reduceIte] at hy
                 try simp only [lift, bind_ok] at hy
                 rw [bind_eq_ok] at hy
                 obtain ⟨⟨r4, ends1⟩, hfin, hy⟩ := hy
                 cases r4
                 case Err e => simp [branch_err, bind_ok, residual_err] at hy
                 rename_i img'
                 first
                 | simp only [branch_ok, bind_ok] at hy
                 | (beta_reduce at hy; simp only [branch_ok, bind_ok] at hy)
                 | (simp only [] at hy; simp only [branch_ok, bind_ok] at hy)
                 | (simp at hy; try simp only [branch_ok, bind_ok] at hy)
                 -- FUNINDEX-NEWINDEX-CHECK / IMAGE-FUNS: `fun_keys`, `fun_index_table`, `check_linked_indices`
                 rw [bind_eq_ok] at hy; obtain ⟨keys, hkeys, hy⟩ := hy
                 rw [bind_eq_ok] at hy; obtain ⟨rt, hrt, hy⟩ := hy
                 cases rt
                 case Err e => simp [branch_err, bind_ok, residual_err] at hy
                 rename_i fiff
                 obtain ⟨fi, ff⟩ := fiff
                 try simp only [branch_ok, bind_ok] at hy
                 simp at hy
                 rw [bind_eq_ok] at hy; obtain ⟨b2, hb2, hy⟩ := hy
                 cases b2
                 case false =>
                   simp only [Bool.false_eq_true, ↓reduceIte] at hy
                   rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                   rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                   simp at hy
                 simp only [↓reduceIte] at hy
                 -- CLOSURE-KEY-UNIQUE: `check_linked_keys_unique` (a refusal is an `Err`, not this `Ok`)
                 rw [bind_eq_ok] at hy; obtain ⟨b3, -, hy⟩ := hy
                 cases b3
                 case false =>
                   simp only [Bool.false_eq_true, ↓reduceIte] at hy
                   rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                   rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                   simp at hy
                 simp only [↓reduceIte] at hy
                 simp at hy
                 obtain ⟨rfl, rfl⟩ := hy
                 have linked : LinkedRowsChecked ⟨modules⟩ mach _ := ⟨keys, fi, ff, hkeys, hrt, hb2⟩
                 have hatoms : mach.atom_table.val = core.atom_table.val := by
                   have h1 := same_strings_true _ _ hsame
                   rw [deref_val_orch, deref_val_orch] at h1
                   rw [h1]
                   exact clone_atoms _ _ hca
                 have hexports : mach.exports.val = core.exports.val := by
                   have h1 := same_exports_true _ _ hsx
                   rw [deref_val_orch, deref_val_orch] at h1
                   rw [h1]
                   exact clone_exports _ _ hcx
                 have hopt : OptimizeStep mode w core optd := by
                   unfold OptimizeStep certified; rw [if_neg hc]; exact hr1
                 exact ⟨raw, ⟨modules.val, ⟨modules⟩, core, optd, low, mach⟩, ends0, extra,
                   ⟨by rw [hlen, hin], hraw, hforall, hallow⟩, ⟨hforall, rfl, lift_ok _ _ hr, hopt, hr2, rechecked, (by cases e : certified mode with | true => (unfold certified at e; exact absurd e (by simpa using hc)) | false => exact hr3), strict, cut, hatoms, hfrag, hnarrow, hexports⟩,
                   hextra, hfin, linked⟩
             · have hcs' := hcs
               unfold cutSwitch at hcs'
               try simp only [Bool.not_eq_true] at hcs'
               try simp only [hcs', Bool.false_eq_true, ↓reduceIte] at hy
               rw [bind_eq_ok] at hy
               obtain ⟨mc, hmc, hy⟩ := hy
               rw [bind_eq_ok] at hy
               obtain ⟨rs, hrs, hy⟩ := hy
               cases rs
               case Err e => simp [branch_err, bind_ok, residual_err] at hy
               rename_i u
               cases u
               simp only [branch_ok, bind_ok] at hy
               have strict : certified mode = true → cutSwitch mode = false → ∃ mc,
                 BeamcCore.Orch.mach.match_read.facts.compute_match_ctx_params_with_external low
                   (alloc.vec.Vec.deref extra) = ok mc ∧
                 BeamcCore.Orch.mach_verify.linear.check_program_strict low target mach
                   (alloc.vec.Vec.deref mc) = ok (.Ok ()) := fun _ _ => ⟨mc, hmc, hrs⟩
               have cut : certified mode = true → cutSwitch mode = true → ∃ fi code,
                 BeamcCore.Orch.certcheck_mach.path_check.check_program_cut low target mach
                   (alloc.vec.Vec.deref w.cut_certs) = ok (fi, code) ∧ (code != BeamcCore.Orch.opt_verify.VALID) = false := fun _ h => absurd h hcs
               rw [bind_eq_ok] at hy
               obtain ⟨bsame, hsame, hy⟩ := hy
               cases bsame
               case false =>
                 simp only [Bool.false_eq_true, ↓reduceIte] at hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 simp at hy
               simp only [↓reduceIte] at hy
               try simp only [lift, bind_ok] at hy
               rw [bind_eq_ok] at hy
               obtain ⟨bx, hsx, hy⟩ := hy
               cases bx
               case false =>
                 simp only [Bool.false_eq_true, ↓reduceIte] at hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 simp at hy
               simp only [↓reduceIte] at hy
               try simp only [lift, bind_ok] at hy
               rw [bind_eq_ok] at hy
               obtain ⟨⟨r4, ends1⟩, hfin, hy⟩ := hy
               cases r4
               case Err e => simp [branch_err, bind_ok, residual_err] at hy
               rename_i img'
               first
               | simp only [branch_ok, bind_ok] at hy
               | (beta_reduce at hy; simp only [branch_ok, bind_ok] at hy)
               | (simp only [] at hy; simp only [branch_ok, bind_ok] at hy)
               | (simp at hy; try simp only [branch_ok, bind_ok] at hy)
               -- FUNINDEX-NEWINDEX-CHECK / IMAGE-FUNS: `fun_keys`, `fun_index_table`, `check_linked_indices`
               rw [bind_eq_ok] at hy; obtain ⟨keys, hkeys, hy⟩ := hy
               rw [bind_eq_ok] at hy; obtain ⟨rt, hrt, hy⟩ := hy
               cases rt
               case Err e => simp [branch_err, bind_ok, residual_err] at hy
               rename_i fiff
               obtain ⟨fi, ff⟩ := fiff
               try simp only [branch_ok, bind_ok] at hy
               simp at hy
               rw [bind_eq_ok] at hy; obtain ⟨b2, hb2, hy⟩ := hy
               cases b2
               case false =>
                 simp only [Bool.false_eq_true, ↓reduceIte] at hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 simp at hy
               simp only [↓reduceIte] at hy
               -- CLOSURE-KEY-UNIQUE: `check_linked_keys_unique` (a refusal is an `Err`, not this `Ok`)
               rw [bind_eq_ok] at hy; obtain ⟨b3, -, hy⟩ := hy
               cases b3
               case false =>
                 simp only [Bool.false_eq_true, ↓reduceIte] at hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
                 simp at hy
               simp only [↓reduceIte] at hy
               simp at hy
               obtain ⟨rfl, rfl⟩ := hy
               have linked : LinkedRowsChecked ⟨modules⟩ mach _ := ⟨keys, fi, ff, hkeys, hrt, hb2⟩
               have hatoms : mach.atom_table.val = core.atom_table.val := by
                 have h1 := same_strings_true _ _ hsame
                 rw [deref_val_orch, deref_val_orch] at h1
                 rw [h1]
                 exact clone_atoms _ _ hca
               have hexports : mach.exports.val = core.exports.val := by
                 have h1 := same_exports_true _ _ hsx
                 rw [deref_val_orch, deref_val_orch] at h1
                 rw [h1]
                 exact clone_exports _ _ hcx
               have hopt : OptimizeStep mode w core optd := by
                 unfold OptimizeStep certified; rw [if_neg hc]; exact hr1
               exact ⟨raw, ⟨modules.val, ⟨modules⟩, core, optd, low, mach⟩, ends0, extra,
                 ⟨by rw [hlen, hin], hraw, hforall, hallow⟩, ⟨hforall, rfl, lift_ok _ _ hr, hopt, hr2, rechecked, (by cases e : certified mode with | true => (unfold certified at e; exact absurd e (by simpa using hc)) | false => exact hr3), strict, cut, hatoms, hfrag, hnarrow, hexports⟩,
                 hextra, hfin, linked⟩)
        · first
          | exact absurd hc hc3
          | exact absurd (by simpa [certified] using hc) hc3
          | (have hc3' := hc3
             unfold certified at hc3'
             try simp only [Bool.not_eq_true] at hc3'
             try simp only [hc3', Bool.false_eq_true, ↓reduceIte] at hy
             have strict : certified mode = true → cutSwitch mode = false → ∃ mc,
               BeamcCore.Orch.mach.match_read.facts.compute_match_ctx_params_with_external low
                 (alloc.vec.Vec.deref extra) = ok mc ∧
               BeamcCore.Orch.mach_verify.linear.check_program_strict low target mach
                 (alloc.vec.Vec.deref mc) = ok (.Ok ()) := fun c => absurd c hc3
             have cut : certified mode = true → cutSwitch mode = true → ∃ fi code,
               BeamcCore.Orch.certcheck_mach.path_check.check_program_cut low target mach
                 (alloc.vec.Vec.deref w.cut_certs) = ok (fi, code) ∧ (code != BeamcCore.Orch.opt_verify.VALID) = false := fun c => absurd c hc3
             rw [bind_eq_ok] at hy
             obtain ⟨bsame, hsame, hy⟩ := hy
             cases bsame
             case false =>
               simp only [Bool.false_eq_true, ↓reduceIte] at hy
               rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
               rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
               simp at hy
             simp only [↓reduceIte] at hy
             try simp only [lift, bind_ok] at hy
             rw [bind_eq_ok] at hy
             obtain ⟨bx, hsx, hy⟩ := hy
             cases bx
             case false =>
               simp only [Bool.false_eq_true, ↓reduceIte] at hy
               rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
               rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
               simp at hy
             simp only [↓reduceIte] at hy
             try simp only [lift, bind_ok] at hy
             rw [bind_eq_ok] at hy
             obtain ⟨⟨r4, ends1⟩, hfin, hy⟩ := hy
             cases r4
             case Err e => simp [branch_err, bind_ok, residual_err] at hy
             rename_i img'
             first
             | simp only [branch_ok, bind_ok] at hy
             | (beta_reduce at hy; simp only [branch_ok, bind_ok] at hy)
             | (simp only [] at hy; simp only [branch_ok, bind_ok] at hy)
             | (simp at hy; try simp only [branch_ok, bind_ok] at hy)
             -- FUNINDEX-NEWINDEX-CHECK / IMAGE-FUNS: `fun_keys`, `fun_index_table`, `check_linked_indices`
             rw [bind_eq_ok] at hy; obtain ⟨keys, hkeys, hy⟩ := hy
             rw [bind_eq_ok] at hy; obtain ⟨rt, hrt, hy⟩ := hy
             cases rt
             case Err e => simp [branch_err, bind_ok, residual_err] at hy
             rename_i fiff
             obtain ⟨fi, ff⟩ := fiff
             try simp only [branch_ok, bind_ok] at hy
             simp at hy
             rw [bind_eq_ok] at hy; obtain ⟨b2, hb2, hy⟩ := hy
             cases b2
             case false =>
               simp only [Bool.false_eq_true, ↓reduceIte] at hy
               rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
               rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
               simp at hy
             simp only [↓reduceIte] at hy
             -- CLOSURE-KEY-UNIQUE: `check_linked_keys_unique` (a refusal is an `Err`, not this `Ok`)
             rw [bind_eq_ok] at hy; obtain ⟨b3, -, hy⟩ := hy
             cases b3
             case false =>
               simp only [Bool.false_eq_true, ↓reduceIte] at hy
               rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
               rw [bind_eq_ok] at hy; obtain ⟨_, -, hy⟩ := hy
               simp at hy
             simp only [↓reduceIte] at hy
             simp at hy
             obtain ⟨rfl, rfl⟩ := hy
             have linked : LinkedRowsChecked ⟨modules⟩ mach _ := ⟨keys, fi, ff, hkeys, hrt, hb2⟩
             have hatoms : mach.atom_table.val = core.atom_table.val := by
               have h1 := same_strings_true _ _ hsame
               rw [deref_val_orch, deref_val_orch] at h1
               rw [h1]
               exact clone_atoms _ _ hca
             have hexports : mach.exports.val = core.exports.val := by
               have h1 := same_exports_true _ _ hsx
               rw [deref_val_orch, deref_val_orch] at h1
               rw [h1]
               exact clone_exports _ _ hcx
             have hopt : OptimizeStep mode w core optd := by
               unfold OptimizeStep certified; rw [if_neg hc]; exact hr1
             exact ⟨raw, ⟨modules.val, ⟨modules⟩, core, optd, low, mach⟩, ends0, extra,
               ⟨by rw [hlen, hin], hraw, hforall, hallow⟩, ⟨hforall, rfl, lift_ok _ _ hr, hopt, hr2, rechecked, (by cases e : certified mode with | true => (unfold certified at e; exact absurd e (by simpa using hc)) | false => exact hr3), strict, cut, hatoms, hfrag, hnarrow, hexports⟩,
               hextra, (by cases e : certified mode with
                 | true => (unfold certified at e; exact absurd e (by simpa using hc))
                 | false => exact hfin), linked⟩)
    · intro x' hx
      simp only [lift, bind_ok] at hx
      rw [bind_eq_ok] at hx
      obtain ⟨rf, -, hx⟩ := hx
      cases rf
      case Err e => simp [branch_err, bind_ok, residual_err] at hx
      simp only [branch_ok, bind_ok] at hx
      -- `certified_no_on_load`
      try simp only [lift, bind_ok] at hx
      rw [bind_eq_ok] at hx
      obtain ⟨rol, -, hx⟩ := hx
      cases rol
      case Err e => simp [branch_err, bind_ok, residual_err] at hx
      simp only [branch_ok, bind_ok] at hx
      rw [bind_eq_ok] at hx
      obtain ⟨r, -, hx⟩ := hx
      cases r
      case Err e => simp [branch_err, bind_ok, residual_err] at hx
      simp only [branch_ok, bind_ok] at hx
      rw [bind_eq_ok] at hx
      obtain ⟨ca, -, hx⟩ := hx
      try simp only [lift, bind_ok] at hx
      rw [bind_eq_ok] at hx
      obtain ⟨rn, -, hx⟩ := hx
      cases rn
      case Err e => simp [branch_err, bind_ok, residual_err] at hx
      simp only [branch_ok, bind_ok] at hx
      try simp only [lift, bind_ok] at hx
      rw [bind_eq_ok] at hx
      obtain ⟨cx, -, hx⟩ := hx
      try simp only [lift, bind_ok] at hx
      by_cases hcx : ((mode &&& BeamcCore.Orch.build_mode.CERTIFIED) != 0#u64) = true
      · simp only [hcx, ↓reduceIte] at hx
        rw [bind_eq_ok] at hx
        obtain ⟨rwf, -, hx⟩ := hx
        cases rwf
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
        try simp only [lift, bind_ok] at hx
        rw [bind_eq_ok] at hx
        obtain ⟨r3, -, hx⟩ := hx
        cases r3
        case Err e => simp [branch_err, bind_ok, residual_err] at hx
        simp only [branch_ok, bind_ok] at hx
        try simp only [lift, bind_ok] at hx
        by_cases hcs : ((mode &&& BeamcCore.Orch.build_mode.CUT_SWITCH) != 0#u64) = true
        all_goals (try simp only [hcs, ↓reduceIte] at hx)
        all_goals (try simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hx)
        all_goals try (
          rw [bind_eq_ok] at hx
          obtain ⟨_, -, hx⟩ := hx
          rw [bind_eq_ok] at hx
          obtain ⟨rs, -, hx⟩ := hx
          cases rs
          case Err e => simp [branch_err, bind_ok, residual_err] at hx
          simp only [branch_ok, bind_ok] at hx)
        -- CUT-SWITCH: the Route B check, then the same tail.
        all_goals try (
          rw [bind_eq_ok] at hx
          obtain ⟨⟨_, code⟩, -, hx⟩ := hx
          change (if (code != BeamcCore.Orch.opt_verify.VALID) = true then _ else _) = _ at hx
          by_cases hv : (code != BeamcCore.Orch.opt_verify.VALID) = true
          · simp only [hv, ↓reduceIte] at hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            simp at hx
          have hv' : (code != BeamcCore.Orch.opt_verify.VALID) = false := Bool.eq_false_iff.mpr hv
          simp only [hv', Bool.false_eq_true, ↓reduceIte] at hx)
        all_goals
          rw [bind_eq_ok] at hx
          obtain ⟨bsame, -, hx⟩ := hx
          cases bsame
          case false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            simp at hx
          simp only [↓reduceIte] at hx
          try simp only [lift, bind_ok] at hx
          rw [bind_eq_ok] at hx
          obtain ⟨bx, -, hx⟩ := hx
          cases bx
          case false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            simp at hx
          simp only [↓reduceIte] at hx
          try simp only [lift, bind_ok] at hx
          rw [bind_eq_ok] at hx
          obtain ⟨⟨r4, ends1⟩, -, hx⟩ := hx
          cases r4
          case Err e => simp [branch_err, bind_ok, residual_err] at hx
          rename_i img'
          first
          | simp only [branch_ok, bind_ok] at hx
          | (beta_reduce at hx; simp only [branch_ok, bind_ok] at hx)
          | (simp only [] at hx; simp only [branch_ok, bind_ok] at hx)
          | (simp at hx; try simp only [branch_ok, bind_ok] at hx)
          -- FUNINDEX-NEWINDEX-CHECK / IMAGE-FUNS: `fun_keys`, `fun_index_table`, `check_linked_indices`
          rw [bind_eq_ok] at hx; obtain ⟨keys, hkeys, hx⟩ := hx
          rw [bind_eq_ok] at hx; obtain ⟨rt, hrt, hx⟩ := hx
          cases rt
          case Err e => simp [branch_err, bind_ok, residual_err] at hx
          rename_i fiff
          obtain ⟨fi, ff⟩ := fiff
          try simp only [branch_ok, bind_ok] at hx
          simp at hx
          rw [bind_eq_ok] at hx; obtain ⟨b2, hb2, hx⟩ := hx
          cases b2
          case false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            simp at hx
          simp only [↓reduceIte] at hx
          -- CLOSURE-KEY-UNIQUE: `check_linked_keys_unique` (a refusal is an `Err`, not this `Ok`)
          rw [bind_eq_ok] at hx; obtain ⟨b3, -, hx⟩ := hx
          cases b3
          case false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            simp at hx
          simp only [↓reduceIte] at hx
          simp at hx
      · simp only [hcx, Bool.false_eq_true, ↓reduceIte] at hx
        rw [bind_eq_ok] at hx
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
        try simp only [lift, bind_ok] at hx
        rw [bind_eq_ok] at hx
        obtain ⟨r3, -, hx⟩ := hx
        cases r3
        case Err e => simp [branch_err, bind_ok, residual_err] at hx
        simp only [branch_ok, bind_ok] at hx
        try simp only [lift, bind_ok] at hx
        by_cases hcs : ((mode &&& BeamcCore.Orch.build_mode.CUT_SWITCH) != 0#u64) = true
        all_goals (try simp only [hcs, ↓reduceIte] at hx)
        all_goals (try simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hx)
        all_goals try (
          rw [bind_eq_ok] at hx
          obtain ⟨_, -, hx⟩ := hx
          rw [bind_eq_ok] at hx
          obtain ⟨rs, -, hx⟩ := hx
          cases rs
          case Err e => simp [branch_err, bind_ok, residual_err] at hx
          simp only [branch_ok, bind_ok] at hx)
        -- CUT-SWITCH: the Route B check, then the same tail.
        all_goals try (
          rw [bind_eq_ok] at hx
          obtain ⟨⟨_, code⟩, -, hx⟩ := hx
          change (if (code != BeamcCore.Orch.opt_verify.VALID) = true then _ else _) = _ at hx
          by_cases hv : (code != BeamcCore.Orch.opt_verify.VALID) = true
          · simp only [hv, ↓reduceIte] at hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            simp at hx
          have hv' : (code != BeamcCore.Orch.opt_verify.VALID) = false := Bool.eq_false_iff.mpr hv
          simp only [hv', Bool.false_eq_true, ↓reduceIte] at hx)
        all_goals
          rw [bind_eq_ok] at hx
          obtain ⟨bsame, -, hx⟩ := hx
          cases bsame
          case false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            simp at hx
          simp only [↓reduceIte] at hx
          try simp only [lift, bind_ok] at hx
          rw [bind_eq_ok] at hx
          obtain ⟨bx, -, hx⟩ := hx
          cases bx
          case false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            simp at hx
          simp only [↓reduceIte] at hx
          try simp only [lift, bind_ok] at hx
          rw [bind_eq_ok] at hx
          obtain ⟨⟨r4, ends1⟩, -, hx⟩ := hx
          cases r4
          case Err e => simp [branch_err, bind_ok, residual_err] at hx
          rename_i img'
          first
          | simp only [branch_ok, bind_ok] at hx
          | (beta_reduce at hx; simp only [branch_ok, bind_ok] at hx)
          | (simp only [] at hx; simp only [branch_ok, bind_ok] at hx)
          | (simp at hx; try simp only [branch_ok, bind_ok] at hx)
          -- FUNINDEX-NEWINDEX-CHECK / IMAGE-FUNS: `fun_keys`, `fun_index_table`, `check_linked_indices`
          rw [bind_eq_ok] at hx; obtain ⟨keys, hkeys, hx⟩ := hx
          rw [bind_eq_ok] at hx; obtain ⟨rt, hrt, hx⟩ := hx
          cases rt
          case Err e => simp [branch_err, bind_ok, residual_err] at hx
          rename_i fiff
          obtain ⟨fi, ff⟩ := fiff
          try simp only [branch_ok, bind_ok] at hx
          simp at hx
          rw [bind_eq_ok] at hx; obtain ⟨b2, hb2, hx⟩ := hx
          cases b2
          case false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            simp at hx
          simp only [↓reduceIte] at hx
          -- CLOSURE-KEY-UNIQUE: `check_linked_keys_unique` (a refusal is an `Err`, not this `Ok`)
          rw [bind_eq_ok] at hx; obtain ⟨b3, -, hx⟩ := hx
          cases b3
          case false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            rw [bind_eq_ok] at hx; obtain ⟨_, -, hx⟩ := hx
            simp at hx
          simp only [↓reduceIte] at hx
          simp at hx

/-- **ORCH** (for the extracted `compile_program_with`): a successful run read `count` raw
modules, and its result is a `CompileSpec` run of the extracted stages over them followed by the
ends' `extra_external` and `finish` (at the ends' state after recording every module). -/
theorem compile_program_with_spec {I E : Type} (inp : BeamcCore.Orch.RawModules I)
    (ends : BeamcCore.Orch.PipelineEnds E) (inputs : I) (target : Target)
    (w : witness.ProgramWitness) (mode : Std.U64) (e0 e1 : E) (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.compile_program_with inp ends inputs target w mode e0 = ok (.Ok img, e1)) :
    ∃ (n : Std.Usize) (raw : List (Slice Std.U8)) (st : Stages) (eR : E)
      (extra : alloc.vec.Vec ssa.FuncId),
      inp.count inputs = ok n ∧ Decoded inp inputs mode n.val raw st.modules ∧
      CompileSpec mode raw target w (alloc.vec.Vec.deref extra) st ∧
      ends.extra_external eR st.low = ok extra ∧
      (BeamcCore.Orch.finish_checked ends eR st.mach target (certified mode) = ok (.Ok img, e1) ∧
            LinkedRowsChecked st.beam st.mach img) := by
  unfold BeamcCore.Orch.compile_program_with at h
  rw [bind_eq_ok] at h
  obtain ⟨rc, -, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨cfc, hcfc, h⟩ := h
  cases rc
  case Err e =>
    exfalso
    have hcf' := Result.ok_injective ((branch_err e).symm.trans hcfc)
    subst hcf'
    simp [residual_err, bind_ok] at h
  rename_i u
  have hcf' := Result.ok_injective ((branch_ok u).symm.trans hcfc)
  subst hcf'
  try dsimp only at h
  rw [bind_eq_ok] at h
  obtain ⟨n, hn, h⟩ := h
  unfold BeamcCore.Orch.compile_program_with_loop at h
  have key := loop_ind _ (fun (z : E × alloc.vec.Vec beamc_core.beam.BeamModule × Std.Usize) => n.val - z.2.2.val)
    (fun z => z.2.2.val ≤ n.val ∧ ∃ raw, Decoded inp inputs mode z.2.2.val raw z.2.1.val)
    (fun y => y = (.Ok img, e1) → ∃ (raw : List (Slice Std.U8)) (st : Stages) (eR : E)
      (extra : alloc.vec.Vec ssa.FuncId),
      Decoded inp inputs mode n.val raw st.modules ∧
      CompileSpec mode raw target w (alloc.vec.Vec.deref extra) st ∧
      ends.extra_external eR st.low = ok extra ∧
      (BeamcCore.Orch.finish_checked ends eR st.mach target (certified mode) = ok (.Ok img, e1) ∧
            LinkedRowsChecked st.beam st.mach img))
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
    (hn : listModules.count l = ok n) {mode : Std.U64} (hd : Decoded listModules l mode n.val raw mods) : raw = l := by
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
      prod.Finished mode eR st.beam st.mach target img e1 := by
  unfold Production.compileProgram at h
  split at h
  · rename_i hex
    cases h
    obtain ⟨e1, hrun⟩ := hex.choose_spec
    obtain ⟨n, raw', st, eR, extra, hn, hd, hs, hx, hf⟩ :=
      compile_program_with_spec listModules prod.ends raw target witness mode prod.ends0 e1 _ hrun
    have := listModules_raw raw n raw' st.modules hn hd
    subst this
    exact ⟨st, eR, extra, e1, hs, hx, _, hf.1, rfl, hf.2⟩
  · simp at h

/-- **The certified build's Attr / CInf allowlist** (META-RT `RT-MODULE-INFO-ETF`, compiler
side): a certified `compile_program` result was compiled from raw modules each of which decodes
to a module whose `Attr` and `CInf` chunks hold only allowed ETF tags (`reflection_etf::allowed`),
the bytes the runtime's `get_module_info/2` decodes. -/
theorem compileProgram_etfAllowed (prod : Production) (mode : Std.U64) (raw : List (Slice Std.U8))
    (target : Target) (witness : witness.ProgramWitness) (img : Image)
    (h : prod.compileProgram mode raw target witness = some img) (hc : certified mode = true) :
    ∀ r ∈ raw, ∃ decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧ EtfAllowed decoded := by
  unfold Production.compileProgram at h
  split at h
  · rename_i hex
    obtain ⟨e1, hrun⟩ := hex.choose_spec
    obtain ⟨n, raw', st, eR, extra, hn, hd, -, -, -⟩ :=
      compile_program_with_spec listModules prod.ends raw target witness mode prod.ends0 e1 _ hrun
    have := listModules_raw raw n raw' st.modules hn hd
    subst this
    exact hd.2.2.2 hc
  · simp at h

end BeamcProofs.Top.Orch

import BeamcProofs.Opt.Extracted.UnboxScalarSequence

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Specret (Functions)

abbrev ScanState := Functions × opt.facts.Facts × U32 × Usize
abbrev ScanOutput := Functions × opt.facts.Facts × U32

private theorem skip_scan {body : ScanState → Result (ControlFlow ScanState ScanOutput)}
    {functions : Functions} {facts : opt.facts.Facts} {out : ScanOutput}
    (step : ∀ i result, body (functions, facts, 0#u32, i) = ok result →
      match result with
      | .done finished => finished = (functions, facts, 0#u32)
      | .cont (next, updated, n, _) => (next, updated, n) = (functions, facts, 0#u32))
    (run : loop body (functions, facts, 0#u32, 0#usize) = ok out) :
    out = (functions, facts, 0#u32) := by
  refine loop_partial _ (fun (v, fx, n, _) => (v, fx, n) = (functions, facts, 0#u32))
    (fun out => out = (functions, facts, 0#u32)) ?_ _ rfl _ run
  rintro ⟨v, fx, n, i⟩ same
  cases same
  exact ⟨fun _ stopped => step i _ stopped, fun _ next => step i _ next⟩

def NoConversion (p : ssa.SsaProgram) (fi : Usize) (facts : opt.facts.Facts) : Prop :=
  ∀ (f : ssa.SsaFunction) ,
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) p.functions fi = ok f →
    ∀ b : Usize, b < f.blocks.len →
      opt.unbox.unbox_float_conv_loop0_loop0 p.atom_table p.functions fi facts b false 0#usize ≠ ok true

theorem float_conv_unchanged {p out : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {count : U32} (quiet : NoConversion p fi facts)
    (run : opt.unbox.unbox_float_conv p fi facts = ok (count, out, next)) :
    count = 0#u32 ∧ out = p ∧ next = facts := by
  unfold opt.unbox.unbox_float_conv at run
  obtain ⟨f, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨functions, updated, n⟩, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold opt.unbox.unbox_float_conv_loop0 at scanned
  have same := skip_scan ?_ scanned
  · cases same
    cases Result.ok_injective run
    exact ⟨rfl, rfl, rfl⟩
  · intro b result step
    simp only [opt.unbox.unbox_float_conv_loop0.body] at step
    by_cases inside : b < f.blocks.len
    · rw [ite_eq_left inside] at step
      obtain ⟨found, checked, step⟩ := (bind_eq_ok _ _ _).mp step
      cases found
      · simp only [Bool.false_eq_true, ↓reduceIte] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        rfl
      · exact False.elim (quiet f  read b inside checked)
    · rw [ite_eq_right inside] at step
      cases Result.ok_injective step
      rfl

def NoSqrt (p : ssa.SsaProgram) (fi : Usize) (facts : opt.facts.Facts) : Prop :=
  ∀ (f : ssa.SsaFunction) (cf : opt.util.BitSet),
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) p.functions fi = ok f →
    opt.unbox.float_certain f p.literals.deref = ok cf →
    ∀ b : Usize, b < f.blocks.len →
      opt.unbox.unbox_sqrt_loop0_loop0 p.functions fi facts cf b false 0#usize ≠ ok true

theorem sqrt_unchanged {p out : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {count : U32} (quiet : NoSqrt p fi facts)
    (run : opt.unbox.unbox_sqrt p fi facts = ok (count, out, next)) :
    count = 0#u32 ∧ out = p ∧ next = facts := by
  unfold opt.unbox.unbox_sqrt at run
  obtain ⟨f, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, classified, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨functions, updated, n⟩, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold opt.unbox.unbox_sqrt_loop0 at scanned
  have same := skip_scan ?_ scanned
  · cases same
    cases Result.ok_injective run
    exact ⟨rfl, rfl, rfl⟩
  · intro b result step
    simp only [opt.unbox.unbox_sqrt_loop0.body] at step
    by_cases inside : b < f.blocks.len
    · rw [ite_eq_left inside] at step
      obtain ⟨found, checked, step⟩ := (bind_eq_ok _ _ _).mp step
      cases found
      · simp only [Bool.false_eq_true, ↓reduceIte] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        rfl
      · exact False.elim (quiet f cf read classified b inside checked)
    · rw [ite_eq_right inside] at step
      cases Result.ok_injective step
      rfl

def NoTrunc (p : ssa.SsaProgram) (fi : Usize) (facts : opt.facts.Facts) : Prop :=
  ∀ (f : ssa.SsaFunction) (cf : opt.util.BitSet),
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) p.functions fi = ok f →
    opt.unbox.float_certain f p.literals.deref = ok cf →
    ∀ b : Usize, b < f.blocks.len →
      opt.unbox.unbox_trunc_loop0_loop0 p.functions fi facts cf b false 0#usize ≠ ok true

theorem trunc_unchanged {p out : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {count : U32} (quiet : NoTrunc p fi facts)
    (run : opt.unbox.unbox_trunc p fi facts = ok (count, out, next)) :
    count = 0#u32 ∧ out = p ∧ next = facts := by
  unfold opt.unbox.unbox_trunc at run
  obtain ⟨f, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, classified, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨functions, updated, n⟩, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold opt.unbox.unbox_trunc_loop0 at scanned
  have same := skip_scan ?_ scanned
  · cases same
    cases Result.ok_injective run
    exact ⟨rfl, rfl, rfl⟩
  · intro b result step
    simp only [opt.unbox.unbox_trunc_loop0.body] at step
    by_cases inside : b < f.blocks.len
    · rw [ite_eq_left inside] at step
      obtain ⟨found, checked, step⟩ := (bind_eq_ok _ _ _).mp step
      cases found
      · simp only [Bool.false_eq_true, ↓reduceIte] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        rfl
      · exact False.elim (quiet f cf read classified b inside checked)
    · rw [ite_eq_right inside] at step
      cases Result.ok_injective step
      rfl

def NoComparison (p : ssa.SsaProgram) (fi : Usize) (facts : opt.facts.Facts) : Prop :=
  ∀ (f : ssa.SsaFunction) (kinds : Unbox.Kinds) (cf : opt.util.BitSet),
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) p.functions fi = ok f →
    opt.unbox.float_kinds f p.literals.deref = ok (kinds, cf) →
    ∀ b : Usize, b < f.blocks.len →
      opt.unbox.unbox_float_cmp_loop0_loop0 p.functions fi facts kinds cf b false 0#usize ≠ ok true

theorem float_cmp_unchanged {p out : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {count : U32} (quiet : NoComparison p fi facts)
    (run : opt.unbox.unbox_float_cmp p fi facts = ok (count, out, next)) :
    count = 0#u32 ∧ out = p ∧ next = facts := by
  unfold opt.unbox.unbox_float_cmp at run
  obtain ⟨f, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨kinds, cf⟩, classified, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨functions, updated, n⟩, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold opt.unbox.unbox_float_cmp_loop0 at scanned
  have same := skip_scan ?_ scanned
  · cases same
    cases Result.ok_injective run
    exact ⟨rfl, rfl, rfl⟩
  · intro b result step
    simp only [opt.unbox.unbox_float_cmp_loop0.body] at step
    by_cases inside : b < f.blocks.len
    · rw [ite_eq_left inside] at step
      obtain ⟨found, checked, step⟩ := (bind_eq_ok _ _ _).mp step
      cases found
      · simp only [Bool.false_eq_true, ↓reduceIte] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        rfl
      · exact False.elim (quiet f kinds cf read classified b inside checked)
    · rw [ite_eq_right inside] at step
      cases Result.ok_injective step
      rfl

end BeamcProofs.Opt.Extracted.UnboxScalar

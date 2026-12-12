import BeamcCore.Opt.Stages
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Opt.Extracted.PipelineResult
import BeamcProofs.Lift.AtomTable

/-!
# `optimize_certified` changes only function bodies (CERT-OPT, LV)

`opt::optimize_certified` rewrites `functions[i]` in place, one function at a time, and returns
either that program or a clone of its input. Every other program field (atom table, exports,
literal table, `on_load`, record table) is the input's, and the function count is unchanged.

The pure-BIF table (F-B) and the Mach semantics (`Prog.atomName`) read the atom table of the
optimized program; `optimize_certified_keeps` is what takes them back to `st.core.atom_table`.
-/

namespace BeamcProofs.Opt.Extracted.CertifiedKeeps

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.Opt.Extracted.Pipeline (clone_program)

/-- The program fields `optimize_certified` keeps: everything but the function bodies. -/
structure Keeps (p q : ssa.SsaProgram) : Prop where
  atoms : q.atom_table = p.atom_table
  exports : q.exports = p.exports
  literals : q.literals = p.literals
  onLoad : q.on_load = p.on_load
  records : q.records = p.records
  length : q.functions.val.length = p.functions.val.length

private theorem body_spec (p : ssa.SsaProgram) {n : Usize} {st : opt.OptStats}
    {v v1 v2 : alloc.vec.Vec U32} {p1 : ssa.SsaProgram} {i : Usize} {r}
    (keep : Keeps p p1)
    (h : opt.optimize_certified_with_stats_loop0.body n st v v1 v2 p1 i = ok r) :
    (∀ x', r = cont x' → Keeps p x'.2.2.2.2.1) ∧
      (∀ y, r = done y →
        y.2.2.2.2.1 = p.atom_table ∧ y.2.2.2.2.2.1.val.length = p.functions.val.length ∧
          y.2.2.2.2.2.2.1 = p.exports ∧ y.2.2.2.2.2.2.2.1 = p.literals ∧
            y.2.2.2.2.2.2.2.2.1 = p.on_load ∧ y.2.2.2.2.2.2.2.2.2 = p.records) := by
  unfold opt.optimize_certified_with_stats_loop0.body at h
  dsimp only at h
  split at h
  · obtain ⟨seen, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨sf, back⟩, hidx, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨s, dback⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨sf1, st1, s1⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨v4, v5, v6⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i2, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    have hlen := (BeamcProofs.Lift.AtomTable.vec_index_mut_ok hidx).2 sf1
    refine ⟨fun x' hx => ?_, fun y hy => (by cases hy)⟩
    cases hx
    exact ⟨keep.atoms, keep.exports, keep.literals, keep.onLoad, keep.records,
      by simp only [hlen, List.length_set]; exact keep.length⟩
  · cases Result.ok_injective h
    refine ⟨fun x' hx => (by cases hx), fun y hy => ?_⟩
    cases hy
    exact ⟨keep.atoms, keep.length, keep.exports, keep.literals, keep.onLoad, keep.records⟩

private theorem loop0_keeps (p : ssa.SsaProgram) {st n v v1 v2 p1 i y}
    (keep : Keeps p p1)
    (h : opt.optimize_certified_with_stats_loop0 st n v v1 v2 p1 i = ok y) :
    y.2.2.2.2.1 = p.atom_table ∧ y.2.2.2.2.2.1.val.length = p.functions.val.length ∧
      y.2.2.2.2.2.2.1 = p.exports ∧ y.2.2.2.2.2.2.2.1 = p.literals ∧
        y.2.2.2.2.2.2.2.2.1 = p.on_load ∧ y.2.2.2.2.2.2.2.2.2 = p.records := by
  unfold opt.optimize_certified_with_stats_loop0 at h
  refine loop_success _
    (fun x : opt.OptStats × alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32 ×
      ssa.SsaProgram × Usize => Keeps p x.2.2.2.2.1)
    (fun y : opt.OptStats × alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32 ×
        alloc.vec.Vec String × alloc.vec.Vec ssa.SsaFunction ×
        alloc.vec.Vec (U32 × U32 × U32 × ssa.FuncId) × alloc.vec.Vec ssa.LitNode ×
        alloc.vec.Vec ssa.FuncId × alloc.vec.Vec ssa.SsaRecordDef =>
      y.2.2.2.2.1 = p.atom_table ∧ y.2.2.2.2.2.1.val.length = p.functions.val.length ∧
        y.2.2.2.2.2.2.1 = p.exports ∧ y.2.2.2.2.2.2.2.1 = p.literals ∧
          y.2.2.2.2.2.2.2.2.1 = p.on_load ∧ y.2.2.2.2.2.2.2.2.2 = p.records)
    ?_ ?_ _ _ keep h
  · rintro ⟨st1, v3, v4, v5, p2, i1⟩ x' hx hstep
    exact (body_spec p hx hstep).1 x' rfl
  · rintro ⟨st1, v3, v4, v5, p2, i1⟩ z hx hstep
    exact (body_spec p hx hstep).2 z rfl

/-- **`optimize_certified_with_stats` keeps every program field but the function bodies.** -/
theorem with_stats_keeps {prog q : ssa.SsaProgram} {st : opt.OptStats} {cs : opt.CertStats}
    (h : opt.optimize_certified_with_stats prog = ok (q, st, cs)) : Keeps prog q := by
  unfold opt.optimize_certified_with_stats at h
  obtain ⟨st0, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨p, hp, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [clone_program] at hp
  cases Result.ok_injective hp
  obtain ⟨⟨st1, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  obtain ⟨hat, hlen, hex, hlit, hol, hrec⟩ :=
    loop0_keeps prog ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hl
  dsimp only at hat hlen hex hlit hol hrec
  -- input_bad, origin, origin1, the wf check and the validity flag: peel binds up to the `if`.
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
    exact ⟨hat, hex, hlit, hol, hrec, hlen⟩
  · obtain ⟨sp, hsp, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [clone_program] at hsp
    cases Result.ok_injective hsp
    cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **CERT-OPT side lemma (V5, 12-12):** a successful `optimize_certified` keeps the atom table,
exports, literal table, `on_load`, record table and function count of its input. -/
theorem optimize_certified_keeps {prog q : ssa.SsaProgram} {w : witness.ProgramWitness}
    (h : opt.optimize_certified prog w = ok (.Ok q)) : Keeps prog q := by
  unfold opt.optimize_certified at h
  obtain ⟨⟨q', st, cs⟩, hrun, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  exact with_stats_keeps hrun

/-- What the success branch of `optimize_certified` checked of its output `q`: the kept fields,
well-formedness and `verify_code` on every function. -/
structure Accepted (prog q : ssa.SsaProgram) : Prop where
  keeps : Keeps prog q
  wf : opt.wf.check_program q = ok (.Ok ())
  verified : opt.verify_all q = ok true

/-- **`optimize_certified_with_stats` either falls back to its input or passed its checks.** -/
theorem with_stats_cases {prog q : ssa.SsaProgram} {st : opt.OptStats} {cs : opt.CertStats}
    (h : opt.optimize_certified_with_stats prog = ok (q, st, cs)) : q = prog ∨ Accepted prog q := by
  unfold opt.optimize_certified_with_stats at h
  obtain ⟨st0, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨p, hp, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [clone_program] at hp
  cases Result.ok_injective hp
  obtain ⟨⟨st1, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  obtain ⟨hat, hlen, hex, hlit, hol, hrec⟩ :=
    loop0_keeps prog ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hl
  dsimp only at hat hlen hex hlit hol hrec
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨valid, hvalid, h⟩ := (bind_eq_ok _ _ _).mp h
  cases valid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨sp, hsp, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [clone_program] at hsp
    cases Result.ok_injective hsp
    cases Result.ok_injective h
    exact .inl rfl
  | true =>
    simp only [↓reduceIte] at h
    cases Result.ok_injective h
    refine .inr ⟨⟨hat, hex, hlit, hol, hrec, hlen⟩, ?_, ?_⟩
    · cases r with
      | Ok u => cases u; exact hr
      | Err e => simp at hvalid
    · cases r with
      | Ok u =>
        obtain ⟨b, hb, hvalid⟩ := (bind_eq_ok _ _ _).mp hvalid
        cases b with
        | true => exact hb
        | false => simp at hvalid
      | Err e => simp at hvalid

/-- **`optimize_certified` either returns its input or an output that passed its checks**: the
fallback branch of `CERT-OPT` is `StageResumable.refl`. -/
theorem optimize_certified_cases {prog q : ssa.SsaProgram} {w : witness.ProgramWitness}
    (h : opt.optimize_certified prog w = ok (.Ok q)) : q = prog ∨ Accepted prog q := by
  unfold opt.optimize_certified at h
  obtain ⟨⟨q', st, cs⟩, hrun, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  exact with_stats_cases hrun

end BeamcProofs.Opt.Extracted.CertifiedKeeps

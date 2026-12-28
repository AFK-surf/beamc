import BeamcProofs.SsaSym.Extracted
import BeamcProofs.SsaSym.SrcRowTail

/-!
# Rule 8: the kind an `Add` / `Sub` row is read with

`src_row` reads a row's `instr_sym` result with `arith_kind`'s kind: a raising `Add` / `Sub` is an effect where the
path pairs it with its slow call's barrier, and is fallible (its fast path) where it does not. Every other row is read
as it is. `ReadAs` is the result as it is read: only the kind differs. The proofs about `srcTail` run on the result as
it is read, and state what they find of the result itself.
-/

namespace BeamcProofs.SsaSym.Ext

open Aeneas Aeneas.Std Result
open BeamcCore.Opt

/-- `is_add_sub`. -/
def addSub : ssa.SsaInstr → Bool
  | .Add _ _ _ _ => true
  | .Sub _ _ _ _ => true
  | .Mul _ _ _ _ => true
  | _ => false

theorem is_add_sub_eq (ins : ssa.SsaInstr) :
    BeamcCore.CertCheck.certcheck_mach.path_check.is_add_sub ins = ok (addSub ins) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.is_add_sub
  cases ins <;> rfl

/-- `s3` is `s0` as `src_row` reads it. -/
def ReadAs (ins : ssa.SsaInstr) (s0 s3 : ssa_sym.ssa.InstrSym) : Prop :=
  s3.defs = s0.defs ∧ s3.fails = s0.fails ∧ s3.exit = s0.exit ∧
    (s3.kind = s0.kind ∨ (s0.kind = .Raising ∧ addSub ins = true ∧ (s3.kind = .Effect ∨ s3.kind = .Fallible)))

theorem kind_ne {a : ssa_sym.ssa.Kind}
    (h : core.cmp.PartialEq.ne.trait_default
      BeamcCore.CertCheck.ssa_sym.ssa.Kind.Insts.CoreCmpPartialEqKind a .Raising = ok false) : a = .Raising := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨x, hx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have h := Result.ok_injective h
  have hx1 : x = true := by cases x <;> simp_all
  subst hx1
  change BeamcCore.CertCheck.ssa_sym.ssa.Kind.Insts.CoreCmpPartialEqKind.eq a .Raising = ok true at hx
  unfold BeamcCore.CertCheck.ssa_sym.ssa.Kind.Insts.CoreCmpPartialEqKind.eq at hx
  have e := of_decide_eq_true (Result.ok_injective hx)
  cases a
  all_goals first
    | rfl
    | (exfalso
       have e' := congrArg IScalar.val e
       simp [read_discriminant, BeamcCore.Opt.ssa_sym.ssa.Kind.read_discriminant] at e')
    | (exfalso
       have e' := congrArg IScalar.val e
       simp [read_discriminant, BeamcCore.Opt.ssa_sym.ssa.Kind.read_discriminant] at e'
       omega)

theorem arith_kind_cases {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {ins : ssa.SsaInstr} {s : ssa_sym.ssa.InstrSym} {k : ssa_sym.ssa.Kind}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arith_kind ps px ins s = ok k) :
    k = s.kind ∨ (s.kind = .Raising ∧ addSub ins = true ∧ (k = .Effect ∨ k = .Fallible)) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.arith_kind at h
  obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b
  case true => exact .inl (Result.ok_injective h).symm
  have hr : s.kind = .Raising := kind_ne hb
  obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  rw [is_add_sub_eq] at hb1
  have hb1 := Result.ok_injective hb1
  cases b1
  case false => exact .inl (Result.ok_injective h).symm
  refine .inr ⟨hr, hb1, ?_⟩
  change (if ps.next_pair < alloc.vec.Vec.len px.pairs then _ else _) = ok k at h
  split at h
  · obtain ⟨⟨x, i1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if i1 = ps.step then _ else _) = ok k at h
    split at h
    · exact .inl (Result.ok_injective h).symm
    · exact .inr (Result.ok_injective h).symm
  · exact .inr (Result.ok_injective h).symm

theorem readAs_exists {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {ins : ssa.SsaInstr} {s0 : ssa_sym.ssa.InstrSym} {k : ssa_sym.ssa.Kind}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arith_kind ps px ins s0 = ok k) :
    ∃ s3 : ssa_sym.ssa.InstrSym, ReadAs ins s0 s3 ∧ k = s3.kind :=
  ⟨{ s0 with kind := k }, ⟨rfl, rfl, rfl, arith_kind_cases h⟩, rfl⟩

/-- A kind the reading never gives is the row's own. -/
theorem ReadAs.same {ins : ssa.SsaInstr} {s0 s3 : ssa_sym.ssa.InstrSym} (h : ReadAs ins s0 s3)
    {k : ssa_sym.ssa.Kind} (hk : s3.kind = k) (h1 : k ≠ .Effect) (h2 : k ≠ .Fallible) : s0.kind = k := by
  rcases h.2.2.2 with e | ⟨-, -, e | e⟩
  · rw [← e, hk]
  · exact absurd (hk.symm.trans e) h1
  · exact absurd (hk.symm.trans e) h2

/-- A row read as fallible is fallible, or a raising `Add` / `Sub`. -/
theorem ReadAs.fallible {ins : ssa.SsaInstr} {s0 s3 : ssa_sym.ssa.InstrSym} (h : ReadAs ins s0 s3)
    (hk : s3.kind = .Fallible) : s0.kind = .Fallible ∨ (s0.kind = .Raising ∧ addSub ins = true) := by
  rcases h.2.2.2 with e | ⟨r, a, -⟩
  · exact .inl (by rw [← e, hk])
  · exact .inr ⟨r, a⟩

/-- A row read as raising or as an effect is one of the two. -/
theorem ReadAs.effect {ins : ssa.SsaInstr} {s0 s3 : ssa_sym.ssa.InstrSym} (h : ReadAs ins s0 s3)
    (hk : s3.kind = .Raising ∨ s3.kind = .Effect) : s0.kind = .Raising ∨ s0.kind = .Effect := by
  rcases h.2.2.2 with e | ⟨r, -, -⟩
  · rw [← e]; exact hk
  · exact .inl r

/-- `h : (do let k ← arith_kind ps px ins s0; rest) = ok y`: continue with `rest` on the result as it is read. -/
macro "kindv " h:ident " as " s0:ident ", " s3:ident " with " es:ident : tactic =>
  `(tactic| (obtain ⟨k0, hk0, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident
             obtain ⟨$s3:ident, $es:ident, ek0⟩ := readAs_exists (s0 := $s0:ident) hk0
             rw [ek0, ← And.left $es:ident, ← And.left (And.right $es:ident),
               ← And.left (And.right (And.right $es:ident))] at $h:ident
             clear hk0 ek0))

end BeamcProofs.SsaSym.Ext

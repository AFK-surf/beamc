import BeamcProofs.Opt.FactsSound
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.Spec.SsaSpec

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Opt.Extracted

open BeamcCore.Opt
open BeamcCore.Opt.FactsProofs (V gamma opInt arith_proven_small_sound)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec

/-- The CoreSSA semantic view of the instructions the Rust folder can replace
or produce. The Rust pass leaves the other instruction forms alone. -/
def foldView : ssa.SsaInstr → Option Ssa.Instr
  | .Add d x y e => some (.add d.val x.val y.val (e.map (·.val)))
  | .Sub d x y e => some (.sub d.val x.val y.val (e.map (·.val)))
  | .Mul d x y e => some (.mul d.val x.val y.val (e.map (·.val)))
  | .BoxI64 d x => some (.boxI64 d.val x.val)
  | .UnboxI64 d x e => some (.unboxI64 d.val x.val e.val)
  | .CmpEq d x y => some (.cmpEq d.val x.val y.val)
  | .CmpLt d x y => some (.cmpLt d.val x.val y.val)
  | .ConstSmall d n => some (.constSmall d.val n.val)
  | .ConstAtom d a => some (.constAtom d.val a.val)
  | _ => none

private def CheckedSmall (fi : Std.Usize) (fx : opt.facts.Facts)
    (op : Std.U8) (lhs rhs : ssa.ValId) : Prop :=
  ∃ l r result, opt.facts.Facts.val fx fi lhs = ok l ∧
    opt.facts.Facts.val fx fi rhs = ok r ∧
    opt.facts.arith_proven_small op l r = ok (some result)

inductive ClearedOverflow (fi : Std.Usize) (fx : opt.facts.Facts) :
    ssa.SsaInstr → ssa.SsaInstr → Prop
  | add {d x y exit} : CheckedSmall fi fx 0#u8 x y →
    ClearedOverflow fi fx (.Add d x y (some exit)) (.Add d x y none)
  | sub {d x y exit} : CheckedSmall fi fx 1#u8 x y →
    ClearedOverflow fi fx (.Sub d x y (some exit)) (.Sub d x y none)
  | mul {d x y exit} : CheckedSmall fi fx 2#u8 x y →
    ClearedOverflow fi fx (.Mul d x y (some exit)) (.Mul d x y none)

private theorem checked_small_of_rewrite {fi fx op lhs rhs} {changed out : ssa.SsaInstr}
    (h : (do
      let l ← opt.facts.Facts.val fx fi lhs
      let r ← opt.facts.Facts.val fx fi rhs
      let fact ← opt.facts.arith_proven_small op l r
      if fact.isSome then ok (some changed) else ok none) = ok (some out)) :
    out = changed ∧ CheckedSmall fi fx op lhs rhs := by
  rw [bind_eq_ok] at h
  obtain ⟨l, hl, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨r, hr, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨result, hsmall, h⟩ := h
  cases result with
  | none => simp at h
  | some result =>
    simp at h
    exact ⟨h.symm, l, r, result, hl, hr, hsmall⟩

theorem without_overflow_sound {fi fx} {ins out : ssa.SsaInstr}
    (h : opt.fold.without_overflow fi fx ins = ok (some out)) :
    ClearedOverflow fi fx ins out := by
  cases ins <;> simp only [opt.fold.without_overflow] at h <;>
    try (simp at h; done)
  all_goals
    rename_i dst lhs rhs exit
    cases exit with
    | none => simp at h
    | some exit =>
      simp only [opt.fold.arith_op, bind_ok, core.option.Option.is_some] at h
      obtain ⟨rfl, hsmall⟩ := checked_small_of_rewrite h
      constructor
      exact hsmall

/-- The values read by the instruction satisfy the facts that were supplied to
the Rust folder. Only the two arithmetic operands are needed for this rule. -/
def IntegerOperandFacts (fi : Std.Usize) (fx : opt.facts.Facts)
    (s : Ssa.State) (operand : ssa.ValId) : Prop :=
  ∀ fact, opt.facts.Facts.val fx fi operand = ok fact →
    ∃ x : Int, s.env operand.val = some (.int x) ∧ gamma fact (.int x)

private theorem checked_small_step {fi fx op lhs rhs} {p : Ssa.Program} {s : Ssa.State}
    (h : CheckedSmall fi fx op lhs rhs)
    (hl : IntegerOperandFacts fi fx s lhs) (hr : IntegerOperandFacts fi fx s rhs)
    (dst : Nat) (edge : Option Nat) :
    Ssa.arith p s dst lhs.val rhs.val edge (opInt op) =
      Ssa.arith p s dst lhs.val rhs.val none (opInt op) := by
  obtain ⟨l, r, result, hleft, hright, hsmall⟩ := h
  obtain ⟨x, hx, hxl⟩ := hl l hleft
  obtain ⟨y, hy, hyr⟩ := hr r hright
  have hs := arith_proven_small_sound op l r
  rw [hsmall] at hs
  obtain ⟨lo, hi, _, hlo, _, hhi, hd⟩ := (WP.spec_ok _).mp hs result rfl
  obtain ⟨hlo', hhi'⟩ := hd x y hxl hyr
  have hfix : Ssa.fixnum? (opInt op x y) = true := by
    simp only [Ssa.fixnum?, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact le_trans hlo hlo'
    · exact le_trans hhi' hhi
  simp [Ssa.arith, hx, hy, hfix]

/-- On the CoreSSA step, removing a Rust-certified overflow edge preserves
the complete result, including the exception continuation. -/
theorem cleared_overflow_step {fi fx} {before after : ssa.SsaInstr}
    {p : Ssa.Program} {s : Ssa.State} {old new : Ssa.Instr}
    (h : ClearedOverflow fi fx before after)
    (hoperands : ∀ lhs rhs dst edge,
      before = .Add dst lhs rhs (some edge) ∨
      before = .Sub dst lhs rhs (some edge) ∨
      before = .Mul dst lhs rhs (some edge) →
      IntegerOperandFacts fi fx s lhs ∧ IntegerOperandFacts fi fx s rhs)
    (hbefore : foldView before = some old) (hafter : foldView after = some new) :
    Ssa.stepInstr p s new = Ssa.stepInstr p s old := by
  cases h with
  | add hsmall =>
    obtain ⟨hl, hr⟩ := hoperands _ _ _ _ (.inl rfl)
    simp only [foldView, Option.some.injEq, Option.map_some, Option.map_none] at hbefore hafter
    subst old
    subst new
    simpa only [Ssa.stepInstr, show opInt 0#u8 = (· + ·) from rfl]
      using (checked_small_step (p := p) hsmall hl hr _ _).symm
  | sub hsmall =>
    obtain ⟨hl, hr⟩ := hoperands _ _ _ _ (.inr (.inl rfl))
    simp only [foldView, Option.some.injEq, Option.map_some, Option.map_none] at hbefore hafter
    subst old
    subst new
    simpa only [Ssa.stepInstr, show opInt 1#u8 = (· - ·) from rfl]
      using (checked_small_step (p := p) hsmall hl hr _ _).symm
  | mul hsmall =>
    obtain ⟨hl, hr⟩ := hoperands _ _ _ _ (.inr (.inr rfl))
    simp only [foldView, Option.some.injEq, Option.map_some, Option.map_none] at hbefore hafter
    subst old
    subst new
    simpa only [Ssa.stepInstr, show opInt 2#u8 = (· * ·) from rfl]
      using (checked_small_step (p := p) hsmall hl hr _ _).symm

/-- The single destination for which the production folder can read a singleton fact. -/
def foldDestination : ssa.SsaInstr → Option ssa.ValId
  | .Add d .. | .Sub d .. | .Mul d .. | .BoxI64 d .. | .UnboxI64 d ..
  | .CmpEq d .. | .CmpLt d .. => some d
  | _ => none

private theorem singleton_value {fact : witness.ValFact} {value : Std.I64}
    (h : opt.facts.singleton_int fact = ok (some value)) :
    fact = .SmallInt value value := by
  cases fact <;> simp only [opt.facts.singleton_int] at h
  all_goals try (simp at h; done)
  case SmallInt lo hi =>
    by_cases he : lo = hi
    · subst hi
      simp at h
      subst value
      rfl
    · simp [he] at h

/-- The typed destination and exact scalar fact embodied by a materialized constant. -/
def ConstantFromFact (dst : ssa.ValId) (fact : witness.ValFact) :
    ssa.SsaInstr → Prop
  | .ConstSmall d value => d = dst ∧ fact = .SmallInt value value
  | .ConstAtom d id => d = dst ∧ fact = .Atom id
  | _ => False

/-- A produced constant is exactly the singleton fact of the same destination. -/
theorem materialize_constant_sound {f fi fx} {ins out : ssa.SsaInstr}
    (h : opt.fold.materialize_constant f fi fx ins = ok (some out)) :
    ∃ d fact, foldDestination ins = some d ∧
      opt.facts.Facts.val fx fi d = ok fact ∧ ConstantFromFact d fact out := by
  unfold opt.fold.materialize_constant at h
  rw [bind_eq_ok] at h
  obtain ⟨⟨destination, canFold⟩, hoff, h⟩ := h
  cases canFold
  · simp at h
  cases destination with
  | none => simp at h
  | some d =>
    have hd : foldDestination ins = some d := by
      cases ins <;> simp [foldDestination] <;> simp [bind_eq_ok] at hoff
      all_goals try solve | aesop
      all_goals
        rename_i dst source operand last
        cases last <;> simp [bind_eq_ok] at hoff
        aesop
    change Std.bind (opt.facts.Facts.val fx fi d) _ = _ at h
    rw [bind_eq_ok] at h
    obtain ⟨fact, hfact, h⟩ := h
    rw [bind_eq_ok] at h
    obtain ⟨ty, _, h⟩ := h
    rw [bind_eq_ok] at h
    obtain ⟨value, hv, h⟩ := h
    refine ⟨d, fact, hd, hfact, ?_⟩
    cases value with
    | none =>
      cases fact <;> simp at h
      case Atom id =>
        cases ty <;> simp at h
        subst out
        exact ⟨rfl, rfl⟩
    | some value =>
      have hf := singleton_value hv
      subst fact
      cases ty <;> simp at h
      all_goals subst out; exact ⟨rfl, rfl⟩

private def factValue : Val → V
  | .int n => .int n
  | .atom id => .atom id
  | .nil => .nil
  | .tuple values => .tuple values.length
  | .floatBits _ => .float
  | _ => .other

/-- The local fact obligation for a constant replacement. If a destination
is claimed to be a singleton, its defining instruction must write a value
in that fact on the current execution. -/
def FoldResultFacts (fi : Std.Usize) (fx : opt.facts.Facts) (p : Ssa.Program) (s : Ssa.State)
    (ins : ssa.SsaInstr) (source : Ssa.Instr) : Prop :=
  ∀ d fact, foldDestination ins = some d → opt.facts.Facts.val fx fi d = ok fact →
    ((∃ value, fact = .SmallInt value value) ∨ (∃ id, fact = .Atom id)) →
    ∃ v, Ssa.stepInstr p s source = Ssa.setDst s d.val v ∧ gamma fact (factValue v)

/-- Under the local result fact obligation, the real Rust materializer
preserves the full CoreSSA instruction step. -/
theorem materialized_constant_step {f fi fx} {ins out : ssa.SsaInstr}
    {p : Ssa.Program} {s : Ssa.State} {source target : Ssa.Instr}
    (h : opt.fold.materialize_constant f fi fx ins = ok (some out))
    (hfacts : FoldResultFacts fi fx p s ins source)
    (hview : foldView out = some target) :
    Ssa.stepInstr p s target = Ssa.stepInstr p s source := by
  obtain ⟨d, fact, hd, hfact, hconst⟩ := materialize_constant_sound h
  cases out <;> try exact False.elim hconst
  case ConstSmall outDst value =>
    obtain ⟨rfl, rfl⟩ := hconst
    obtain ⟨v, hstep, hv⟩ := hfacts outDst _ hd hfact (.inl ⟨value, rfl⟩)
    cases v <;> simp [factValue, gamma] at hv
    case int n =>
      have hn : n = value.val := le_antisymm hv.2 hv.1
      simp only [foldView, Option.some.injEq] at hview
      subst target
      rw [hstep, hn]
      rfl
  case ConstAtom outDst id =>
    obtain ⟨rfl, rfl⟩ := hconst
    obtain ⟨v, hstep, hv⟩ := hfacts outDst _ hd hfact (.inr ⟨id, rfl⟩)
    cases v <;> simp [factValue, gamma] at hv
    case atom atomId =>
      simp only [foldView, Option.some.injEq] at hview
      subst target
      rw [hstep, hv]
      rfl

/-- A replacement returned by the production folder preserves the modeled
instruction step. Operand facts justify clearing the overflow edge. The
destination fact justifies constant materialization. -/
theorem fold_instr_step {f fi fx} {ins out : ssa.SsaInstr}
    {p : Ssa.Program} {s : Ssa.State} {source target : Ssa.Instr}
    (h : opt.fold.fold_instr f fi fx ins = ok (some out))
    (hoperands : ∀ lhs rhs dst edge,
      ins = .Add dst lhs rhs (some edge) ∨
      ins = .Sub dst lhs rhs (some edge) ∨
      ins = .Mul dst lhs rhs (some edge) →
      IntegerOperandFacts fi fx s lhs ∧ IntegerOperandFacts fi fx s rhs)
    (hfacts : FoldResultFacts fi fx p s ins source)
    (hsource : foldView ins = some source) (htarget : foldView out = some target) :
    Ssa.stepInstr p s target = Ssa.stepInstr p s source := by
  unfold opt.fold.fold_instr at h
  rw [bind_eq_ok] at h
  obtain ⟨candidate, hclear, h⟩ := h
  cases candidate with
  | none => exact materialized_constant_step h hfacts htarget
  | some cleared =>
    have hshape := without_overflow_sound hclear
    have hdst : foldDestination cleared = foldDestination ins := by cases hshape <;> rfl
    obtain ⟨mid, hmid⟩ : ∃ mid, foldView cleared = some mid := by
      cases hshape <;> exact ⟨_, rfl⟩
    have hstep := cleared_overflow_step (p := p) hshape hoperands hsource hmid
    change Std.bind (opt.fold.materialize_constant f fi fx cleared) _ = _ at h
    rw [bind_eq_ok] at h
    obtain ⟨constant, hc, h⟩ := h
    cases constant with
    | none =>
      have he : cleared = out := by simpa using h
      cases he
      have hv := Option.some.inj (hmid.symm.trans htarget)
      simpa only [hv] using hstep
    | some constant =>
      have he : constant = out := by simpa using h
      cases he
      have hfacts' : FoldResultFacts fi fx p s cleared mid := by
        unfold FoldResultFacts
        rw [hdst, hstep]
        exact hfacts
      exact (materialized_constant_step hc hfacts' htarget).trans hstep

end BeamcProofs.Opt.Extracted

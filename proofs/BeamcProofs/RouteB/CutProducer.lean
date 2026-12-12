import BeamcProofs.RouteB.CutRow
import BeamcProofs.RouteB.CutSym

/-!
# ⑤ ↔ ①: `f_sym` as a `Producer`, from the row invariant `EnvInv`

The checker's `f_sym` (r1 §3; `ValExpr` leaves over `f`'s values) reads value `u` of `f` as:
its symbol in the path environment `env` (rows run so far, edge bindings); else, for an SSA copy
root `(u, a)` (`Contract.copies`), `f_sym a`; else a fallback leaf node (`Val(u)`, `u`'s value at
the start cut, or the node of `u`'s constant). `fSym` is that walk (fuel bounds the copy chain,
which the global checks make acyclic).

`fProducer` packages it as a `Producer E (fVal f entry regs)`: the symbol of `u` denotes `f`'s
register of `u`. Its premises are what ① maintains along a path, plus the two facts of the
fallbacks:

* `EnvInv ar0 E f entry env fallback regs` (CutRow), with `EnvBound ar0 env`: the environment's
  symbols are nodes of `ar0` (it only holds `intern` results and `NONE`), so they keep their
  denotation in every arena extending `ar0`, the producer's `base`;
* `CopiesOk`: a copy root holds its source's value (dominance, LV ② / `Contract.copies` 8.);
* `FallbackOk`: the fallback node of an unbound, non-copy value denotes its register. For
  `Val(u)` this is `E.val u = fVal u` (`valFallback_ok`): `f` has not redefined `u` on the
  path, so its register still holds the start-cut value `Env.val` names.

`instOf (fProducer …) ks pure` is then the `Instantiator` `eqs_start` takes under ①'s invariant.
-/

namespace BeamcProofs.RouteB.Cut

open Aeneas Aeneas.Std
open BeamcCore.Opt
open BeamcProofs.SsaSym
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)

/-- Value id `u` (`ValExpr` names `f`'s values by number). -/
def vid (u : Nat) : ssa.ValId := (UScalar.mk (BitVec.ofNat UScalarTy.U32.numBits u) : Std.U32)

theorem vid_val_of_lt {u : Nat} (h : u < 2 ^ 32) : (vid u).val = u := by
  show (BitVec.ofNat UScalarTy.U32.numBits u).toNat = u
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- `f`'s register of value `u` (`none` out of range). -/
def fVal (f : ssa.SsaFunction) (entry : List ssa.ValId) (regs : RegFile) (u : Nat) :
    Option FullVal :=
  if u < f.val_types.val.length then regs (slot entry (vid u)) else none

/-- The environment's symbols are nodes of `ar` (or `NONE`). -/
def EnvBound (ar : Arena) (env : Nat → Option Nat) : Prop :=
  ∀ u s, env u = some s → s ≠ NONE → s < ar.length

/-- `f_sym`: environment, copy root, fallback leaf. -/
def fSym (f : ssa.SsaFunction) (env : Nat → Option Nat) (copies : List (Nat × Nat))
    (fb : Nat → Node) : Nat → Arena → Nat → Arena × Nat
  | 0, ar, _ => (ar, NONE)
  | fuel + 1, ar, u =>
    if u < f.val_types.val.length then
      match env u with
      | some s => (ar, s)
      | none =>
        match copies.lookup u with
        | some a => fSym f env copies fb fuel ar a
        | none => ar.intern (fb u)
    else (ar, NONE)

section
variable {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId} {regs : RegFile}
  {env : Nat → Option Nat} {copies : List (Nat × Nat)} {fb : Nat → Node}

/-- A copy root holds its source's value. -/
def CopiesOk (f : ssa.SsaFunction) (entry : List ssa.ValId) (regs : RegFile)
    (copies : List (Nat × Nat)) : Prop :=
  ∀ u a, copies.lookup u = some a → fVal f entry regs u = fVal f entry regs a

/-- The fallback node of an unbound, non-copy value keeps the arena well formed and denotes its
register, in every well-formed arena. -/
structure FallbackOk (E : Env) (f : ssa.SsaFunction) (entry : List ssa.ValId) (regs : RegFile)
    (env : Nat → Option Nat) (copies : List (Nat × Nat)) (fb : Nat → Node) : Prop where
  wf : ∀ (ar : Arena) u, ar.WF → (ar.intern (fb u)).1.WF
  sound : ∀ (ar : Arena) u, ar.WF → u < f.val_types.val.length → env u = none → copies.lookup u = none →
    Sound (ar.intern (fb u)).1 E (ar.intern (fb u)).2 (fVal f entry regs u)

theorem fSym_pre (fuel : Nat) :
    ∀ (ar : Arena) (u : Nat), ar <+: (fSym f env copies fb fuel ar u).1 := by
  induction fuel with
  | zero => intro ar u; exact List.prefix_refl _
  | succ fuel ih =>
    intro ar u
    simp only [fSym]
    split
    · split
      · exact List.prefix_refl _
      · split
        · exact ih ar _
        · exact intern_prefix _ _
    · exact List.prefix_refl _

theorem fSym_wf (fbo : FallbackOk E f entry regs env copies fb) (fuel : Nat) :
    ∀ (ar : Arena) (u : Nat), ar.WF → (fSym f env copies fb fuel ar u).1.WF := by
  induction fuel with
  | zero => intro ar u wf; exact wf
  | succ fuel ih =>
    intro ar u wf
    simp only [fSym]
    split
    · split
      · exact wf
      · split
        · exact ih ar _ wf
        · exact fbo.wf ar u wf
    · exact wf

theorem fSym_sound {ar0 : Arena} {fallback : Nat → Nat → Prop}
    (inv : EnvInv ar0 E f entry env fallback regs) (bound : EnvBound ar0 env)
    (small : f.val_types.val.length ≤ 2 ^ 32) (copiesOk : CopiesOk f entry regs copies)
    (fbo : FallbackOk E f entry regs env copies fb) (fuel : Nat) :
    ∀ (ar : Arena) (u : Nat), ar0 <+: ar → ar.WF →
      Sound (fSym f env copies fb fuel ar u).1 E (fSym f env copies fb fuel ar u).2
        (fVal f entry regs u) := by
  induction fuel with
  | zero => intro ar u _ _; exact Sound.none _ _ _
  | succ fuel ih =>
    intro ar u pre wf
    simp only [fSym]
    split
    · rename_i lt
      split
      · rename_i s hs
        intro ne
        have slt := bound u s hs ne
        refine ⟨Nat.lt_of_lt_of_le slt pre.length_le, ?_⟩
        rw [denote_prefix E pre s slt]
        have hv : (vid u).val = u := vid_val_of_lt (Nat.lt_of_lt_of_le lt small)
        have at_ : SymAt env fallback (vid u).val s := by
          unfold SymAt; rw [hv, hs]
        have := inv (vid u) s (by rw [hv]; exact lt) at_
        rw [← this]
        simp only [fVal, if_pos lt]
      · rename_i hs
        split
        · rename_i a ha
          rw [copiesOk u a ha]
          exact ih ar a pre wf
        · rename_i ha
          exact fbo.sound ar u wf lt hs ha
    · rename_i ge
      intro ne; exact absurd rfl ne

/-- **`f_sym` as a `Producer`** under ①'s invariant at `ar0`. -/
def fProducer {ar0 : Arena} {fallback : Nat → Nat → Prop}
    (inv : EnvInv ar0 E f entry env fallback regs) (bound : EnvBound ar0 env)
    (small : f.val_types.val.length ≤ 2 ^ 32) (copiesOk : CopiesOk f entry regs copies)
    (fbo : FallbackOk E f entry regs env copies fb) (fuel : Nat) :
    Producer E (fVal f entry regs) where
  base := ar0
  run := fSym f env copies fb fuel
  pre := fSym_pre fuel
  wf := fSym_wf fbo fuel
  sound := fSym_sound inv bound small copiesOk fbo fuel

end

/-- **`Val(u)` fallbacks**: sound when every unbound value still holds its start-cut value. -/
theorem valFallback_ok {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId} {regs : RegFile}
    {env : Nat → Option Nat} {copies : List (Nat × Nat)}
    (unbound : ∀ u, u < f.val_types.val.length → env u = none → copies.lookup u = none →
      E.val u = fVal f entry regs u) :
    FallbackOk E f entry regs env copies Node.val where
  wf ar u wf := intern_wf wf (by intro o a b h; rcases h with h | h <;> cases h)
  sound ar u _ lt hs ha := fun _ => ⟨intern_lt _ _, by
    rw [denote.eq_def, intern_get]
    exact unbound u lt hs ha⟩

/-! ## `konst_sym`: the symbol of a value's constant -/

/-- Nodes without operands: their denotation reads no other node. -/
def isLeaf : Node → Bool
  | .op .. | .fails .. => false
  | _ => true

/-- The denotation of a leaf node, in any arena. -/
def leafDen (E : Env) : Node → Option FullVal
  | .val v => E.val v
  | .int n => some (.int n)
  | .i64C n => some (.i64 (Int64.ofInt n))
  | .boolC b => some (.bool b)
  | .atomC a => some (.atom a)
  | .nilC => some .nil
  | .floatC bits => some (.floatBits (UInt64.ofNat bits))
  | .f64C bits => some (.f64 (UInt64.ofNat bits))
  | .litC n => E.literal n
  | .fresh k => E.fresh k
  | _ => none

theorem denote_of_leaf {ar : Arena} {E : Env} {i : Nat} {n : Node} (h : ar[i]? = some n)
    (hl : isLeaf n = true) : denote ar E i = leafDen E n := by
  rw [denote.eq_def, h]
  cases n <;> first | rfl | (simp [isLeaf] at hl)

theorem intern_wf_leaf {ar : Arena} (wf : ar.WF) {n : Node} (hl : isLeaf n = true) :
    (ar.intern n).1.WF :=
  intern_wf wf (by
    intro o a b h
    rcases h with rfl | rfl <;> simp [isLeaf] at hl)

/-- A constant row's `instrSym`, whatever the arena: one leaf definition, or unsupported. -/
theorem instrSym_const {f : ssa.SsaFunction} {c : ssa.SsaInstr} (h : isConst c = true) :
    (∃ dst n, isLeaf n = true ∧ ∀ ar, instrSym ar f c [] = pureDef ar dst n) ∨
      (∀ ar, instrSym ar f c [] = (ar, .other .unsupported)) := by
  cases c
  all_goals (try (simp only [isConst, Bool.false_eq_true] at h))
  case ConstSmall dst k =>
    rcases hty : valType f dst with _ | t
    · right; intro ar; simp only [instrSym, hty]
    · cases t
      case Term => left; exact ⟨dst, .int k.val, rfl, fun ar => by simp only [instrSym, hty]⟩
      case I64 => left; exact ⟨dst, .i64C k.val, rfl, fun ar => by simp only [instrSym, hty]⟩
      case Bool =>
        by_cases h0 : k.val = 0
        · left; exact ⟨dst, .boolC false, rfl, fun ar => by simp only [instrSym, hty, h0, if_true]⟩
        · by_cases h1 : k.val = 1
          · left
            exact ⟨dst, .boolC true, rfl, fun ar => by
              simp only [instrSym, hty, h0, h1, if_true, if_false]; rfl⟩
          · right; intro ar; simp only [instrSym, hty, h0, h1, if_false]
      all_goals (right; intro ar; simp only [instrSym, hty])
  case ConstAtom dst atom =>
    by_cases ht : hasType f dst .Term = true
    · left; exact ⟨dst, .atomC atom.val, rfl, fun ar => by simp only [instrSym, ht, if_true]⟩
    · right; intro ar; simp only [instrSym, ht, if_false, Bool.false_eq_true]
  case ConstNil dst => left; exact ⟨dst, .nilC, rfl, fun ar => by simp only [instrSym]⟩
  case ConstFloatBits dst bits =>
    rcases hty : valType f dst with _ | t
    · right; intro ar; simp only [instrSym, hty]
    · cases t
      case Term => left; exact ⟨dst, .floatC bits.val, rfl, fun ar => by simp only [instrSym, hty]⟩
      case F64 => left; exact ⟨dst, .f64C bits.val, rfl, fun ar => by simp only [instrSym, hty]⟩
      all_goals (right; intro ar; simp only [instrSym, hty])
  case ConstLiteral dst lit => left; exact ⟨dst, .litC lit.val, rfl, fun ar => by simp only [instrSym]⟩

/-- `konst_sym`: the symbol of `u`'s constant row (`konst`), `NONE` without one. -/
def kSym (f : ssa.SsaFunction) (ar : Arena) (u : Nat) : Arena × Nat :=
  match konst f u with
  | some c =>
    let r := instrSym ar f c []
    (r.1, match r.2.defs with
      | [(_, s)] => s
      | _ => NONE)
  | none => (ar, NONE)

/-- The constant `u`'s constant row denotes (`Ctx.const`). -/
def kVal (E : Env) (f : ssa.SsaFunction) (u : Nat) : Option FullVal :=
  denote (kSym f [] u).1 E (kSym f [] u).2

theorem konst_isConst {f : ssa.SsaFunction} {u : Nat} {c : ssa.SsaInstr}
    (h : konst f u = some c) : isConst c = true := by
  unfold konst at h
  have := List.find?_some h
  simp only [Bool.and_eq_true] at this
  first | exact this.1 | exact this

/-- **`konst_sym` as a `Producer`** (no base: it reads no environment). -/
def kProducer (E : Env) (f : ssa.SsaFunction) : Producer E (kVal E f) where
  base := []
  run := kSym f
  pre ar u := by
    unfold kSym
    split
    · rename_i c hc
      rcases instrSym_const (f := f) (konst_isConst hc) with ⟨dst, n, _, eq⟩ | eq
      · rw [eq ar]; exact intern_prefix _ _
      · rw [eq ar]
    · exact List.prefix_refl _
  wf ar u wf := by
    unfold kSym
    split
    · rename_i c hc
      rcases instrSym_const (f := f) (konst_isConst hc) with ⟨dst, n, hl, eq⟩ | eq
      · rw [eq ar]; exact intern_wf_leaf wf hl
      · rw [eq ar]; exact wf
    · exact wf
  sound ar u _ _ := by
    unfold kVal kSym
    split
    · rename_i c hc
      rcases instrSym_const (f := f) (konst_isConst hc) with ⟨dst, n, hl, eq⟩ | eq
      · rw [eq ar, eq []]
        simp only [pureDef]
        intro _
        refine ⟨intern_lt _ _, ?_⟩
        rw [denote_of_leaf (intern_get _ _) hl, denote_of_leaf (intern_get _ _) hl]
      · rw [eq ar]
        exact Sound.none _ _ _
    · exact Sound.none _ _ _

/-- `eqs_start` under ①'s invariant: the checker's instantiation with `f_sym` as `fProducer`. -/
theorem eqs_start_env {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId} {regs : RegFile}
    {env : Nat → Option Nat} {copies : List (Nat × Nat)} {fb : Nat → Node} {ar0 : Arena}
    {fallback : Nat → Nat → Prop} (inv : EnvInv ar0 E f entry env fallback regs)
    (bound : EnvBound ar0 env) (small : f.val_types.val.length ≤ 2 ^ 32)
    (copiesOk : CopiesOk f entry regs copies) (fbo : FallbackOk E f entry regs env copies fb)
    (fuel : Nat) {const : Nat → Option FullVal} (ks : Producer E const) (hk : ks.base <+: ar0)
    (nodes : List PureNode) {σG : Nat → Option FullVal} (eqs : List (Nat × ValExpr))
    (wf : ar0.WF)
    (fits : (instEqs (instOf (fProducer inv bound small copiesOk fbo fuel) ks nodes ar0
      (by exact List.prefix_refl ar0) hk).run ar0 eqs).1.length ≤ NONE)
    (hold : EqsHold (fun e => e.denote ⟨fVal f entry regs, const, nodes⟩) σG eqs) :
    let I := instOf (fProducer inv bound small copiesOk fbo fuel) ks nodes ar0
      (by exact List.prefix_refl ar0) hk
    (instEqs I.run ar0 eqs).1.WF ∧
      List.Forall₂ (fun (ve : Nat × ValExpr) (vs : Nat × Nat) => vs.1 = ve.1 ∧
        (ve.2.byValue = true → Sound (instEqs I.run ar0 eqs).1 E vs.2 (σG ve.1)))
        eqs (instEqs I.run ar0 eqs).2 :=
  eqs_start _ eqs ar0 (List.prefix_refl _) wf fits hold

end BeamcProofs.RouteB.Cut

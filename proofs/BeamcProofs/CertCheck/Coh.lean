import BeamcProofs.CertCheck.EvalStable
import BeamcProofs.CertCheck.RegFile
import BeamcProofs.CertCheck.PathValBridge
import BeamcProofs.CertCheck.Region

/-!
# The walk's coherence and the per-entry invariant of `subst` (rule 5)

`Coh Zn R ar st E ρ φ` (V2 / P1 12-13 21:25): `(E, ρ, φ)` is a coherent valuation of the checker's
state `(ar, st)` against the machine reads `R` of the step: the arena's equations (`PathVal`,
`FlagsVal`), the registers, flags and memory (`HoldsM`), no overflow, the arena within `u32`.

`Good R ar st x r` is stated for **every** coherent valuation (P1 21:25, decision 3): every node
`subst` creates is pinned by `Coh` (a register's fresh node by `RegHolds`, the flags' fresh node by
φ, a `Load` by `memAt`), so the universal form needs no ghost state in `SubstMemo`'s loop. That
some coherent valuation exists is a separate obligation (`PathVal.extend`).
-/

namespace BeamcProofs.CertCheck.Coh

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev MState := certcheck_mach.MState

/-- **Coherence** of a valuation with the checker's state at a step with reads `R`. -/
structure Coh (Zn : BeamcProofs.CertCheck.Region.Zones) (R : Reads) (ar : Arena) (st : MState) (E : WEnv) (ρ : Nat → BitVec 64)
    (φ : Nat → FlagState) : Prop where
  pv : PathVal (wArena ar) E ρ
  fv : FlagsVal (wArena ar) ρ φ
  hm : HoldsM ρ φ E st R
  noOvf : ar.overflow = false
  small : ar.nodes.val.length ≤ 4294967295
  /-- Every write of the epoch is 8 bytes wide (#1481 rejects narrower ones). -/
  mem8 : ∀ x ∈ st.mem.val, x.2.1 = 8#u8
  /-- **`REGION-APART`**, semantic: every known region's range lies in its zone of `Zn`, the
  epoch's zones (the machine's: stack, `ctx`, heap; from `MachEv.Separated` / `OffSeparated`). -/
  region : BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st

/-- How `rebuild` moves the state: the arena grows, registers are only added, a flags node once
set stays, memory and epoch unchanged. -/
def Step (a b : Arena × MState) : Prop :=
  (a.1.nodes.val <+: b.1.nodes.val ∧ (a.1.overflow = true → b.1.overflow = true)) ∧
  (∀ r x, RegHolds a.2 r x → RegHolds b.2 r x) ∧
  (a.2.flags ≠ ssa_sym.sym.NONE → b.2.flags = a.2.flags) ∧
  b.2.mem = a.2.mem ∧ (b.2.epoch = a.2.epoch ∧ BeamcProofs.CertCheck.Region.RegionSame a.2 b.2)

theorem step_refl (a : Arena × MState) : Step a a :=
  ⟨⟨List.prefix_refl _, id⟩, fun _ _ h => h, fun _ => rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem step_trans (a b c : Arena × MState) (h1 : Step a b) (h2 : Step b c) : Step a c :=
  ⟨⟨h1.1.1.trans h2.1.1, fun h => h2.1.2 (h1.1.2 h)⟩, fun r x h => h2.2.1 r x (h1.2.1 r x h),
    fun h => by rw [h2.2.2.1 (by rw [h1.2.2.1 h]; exact h), h1.2.2.1 h],
    by rw [h2.2.2.2.1, h1.2.2.2.1], by rw [h2.2.2.2.2.1, h1.2.2.2.2.1],
    h1.2.2.2.2.2.trans h2.2.2.2.2.2⟩

theorem wArena_prefix {ar ar' : Arena} (h : ar.nodes.val <+: ar'.nodes.val) :
    wArena ar <+: wArena ar' := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t.map ofExtractedLeaf, by rw [wArena, wArena, ← ht, List.map_append]⟩

/-- `PathVal` restricts to a prefix of the arena. -/
theorem PathVal.of_prefix {ar ar' : WArena} (pre : ar <+: ar') {E : WEnv} {ρ : Nat → BitVec 64}
    (h : PathVal ar' E ρ) : PathVal ar E ρ := by
  have g := fun {i : Nat} {w : WNode} (hi : ar[i]? = some w) => prefix_getElem? pre hi
  refine ⟨fun i hl hv => ?_, fun i c hi => h.imm i c (g hi), fun i k hi => h.fresh i k (g hi),
    fun i hi => h.spEntry i (g hi), fun i hi => h.ctx i (g hi), fun i k hi => h.csr i k (g hi),
    fun i c k hi => h.callRet i c k (g hi), fun i c hi => h.callExc i c (g hi),
    fun i n hi => h.literal i n (g hi), fun i n hi => h.xentry i n (g hi),
    fun i hi => h.xret i (g hi), fun i n hi => h.primDesc i n (g hi),
    fun i a b hi => h.add i a b (g hi), fun i a b hi => h.sub i a b (g hi),
    fun i a b hi => h.band i a b (g hi), fun i a b hi => h.bor i a b (g hi),
    fun i a b hi => h.bxor i a b (g hi), fun i a b hi => h.mul i a b (g hi),
    fun i s a k op hi => h.shift i s a k op (g hi), fun i a e m hi => h.load i a e m (g hi),
    fun i c a b cond r hi => h.setCC i c a b cond r (g hi),
    fun i k a b w hi => h.opaqueOp i k a b w (g hi),
    fun i k a ei c m hi hk1 hk2 hc => h.loadNarrow i k a ei c m (g hi) hk1 hk2 (g hc)⟩
  cases hw : ar[i]? with
  | none => rw [hw] at hv; simp at hv
  | some w => rw [hw] at hv; exact h.value i hl (by rw [g hw]; exact hv)

theorem FlagsVal.of_prefix {ar ar' : WArena} (pre : ar <+: ar') {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} (h : FlagsVal ar' ρ φ) : FlagsVal ar ρ φ :=
  ⟨fun fl p q hi => h.sub fl p q (prefix_getElem? pre hi),
   fun fl p q hi => h.add fl p q (prefix_getElem? pre hi),
   fun fl p q hi => h.mul fl p q (prefix_getElem? pre hi),
   fun i k ci fl c cond hi hk hc => h.cond i k ci fl c cond (prefix_getElem? pre hi) hk
     (prefix_getElem? pre hc)⟩

theorem none_val : ssa_sym.sym.NONE.val = 4294967295 := by
  unfold ssa_sym.sym.NONE
  first | rfl | (unfold core.num.U32.MAX; rfl) | decide

/-- **Coherence restricts along `Step`** (back to an earlier state). -/
theorem Coh.back {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {a b : Arena × MState} (hs : Step a b) {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (h : Coh Zn R b.1 b.2 E ρ φ) : Coh Zn R a.1 a.2 E ρ φ where
  pv := PathVal.of_prefix (wArena_prefix hs.1.1) h.pv
  fv := FlagsVal.of_prefix (wArena_prefix hs.1.1) h.fv
  hm := ⟨fun r x hr => h.hm.regs r x (hs.2.1 r x hr),
    fun hf => by
      have e := hs.2.2.1 (fun e => hf (by rw [e]; exact none_val))
      rw [← e]; exact h.hm.flags (by rw [e]; exact hf),
    by rw [← hs.2.2.2.2.1, ← hs.2.2.2.1]; exact h.hm.mem,
    by
      have em := hs.2.2.2.1
      have ee := hs.2.2.2.2.1
      have ef := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨hlen, hf⟩ := h.hm.facts
      refine ⟨by rw [← em, ← ef]; exact hlen, fun M hM j hj hjf => ?_⟩
      have hb := hf M (by rw [ee]; exact hM)
      simp only [em, ef] at hb
      exact hb j hj hjf,
    by rw [← hs.2.2.2.2.1]; exact h.hm.view⟩
  noOvf := by
    cases ho : a.1.overflow
    · rfl
    · have := hs.1.2 ho; rw [h.noOvf] at this; cases this
  small := le_trans (hs.1.1.length_le) h.small
  mem8 := by rw [← hs.2.2.2.1]; exact h.mem8
  region := h.region.mono rfl rfl (fun _ _ => rfl) hs.2.2.2.2.2.symm

/-- What a result means for a segment node: the flags leaf resolves to the flags node whose `φ`
is the machine's flag state; any other node to a node whose word is the segment node's word at
this step. -/
def GoodV (R : Reads) (ar : Arena) (E : WEnv) (ρ : Nat → BitVec 64) (φ : Nat → FlagState)
    (x r : U32) : Prop :=
  if isFlagsLeaf ((wArena ar)[x.val]?) = true then R.CondEquiv (φ r.val)
  else ρ r.val = evalC (wArena ar) E ρ R x.val

/-- **The per-entry invariant of `subst`**: `x` is a node of the arena, and on a machine tree the
result is right for every coherent valuation. -/
def Good (R : Reads) (ar : Arena) (st : MState) (x r : U32) : Prop :=
  x.val < ar.nodes.val.length ∧
    (MachTree (wArena ar) x.val → ∀ {Zn} E ρ φ, Coh Zn R ar st E ρ φ → GoodV R ar E ρ φ x r)

theorem wArena_getElem?_of_lt {ar ar' : Arena} (pre : ar.nodes.val <+: ar'.nodes.val) {x : Nat}
    (hx : x < ar.nodes.val.length) : (wArena ar')[x]? = (wArena ar)[x]? := by
  obtain ⟨t, ht⟩ := pre
  rw [wArena, wArena, ← ht, List.map_append, List.getElem?_append_left (by simpa using hx)]

/-- **`Good` is monotone along `Step`.** -/
theorem good_mono (R : Reads) (ar : Arena) (st : MState) (ar' : Arena) (st' : MState) (x r : U32)
    (hs : Step (ar, st) (ar', st')) (hg : Good R ar st x r) : Good R ar' st' x r := by
  obtain ⟨hx, hg⟩ := hg
  have pre := hs.1.1
  refine ⟨lt_of_lt_of_le hx pre.length_le, fun mt {Zn} E ρ φ hc => ?_⟩
  have mt0 := MachTree.down (wArena_prefix pre) (by simpa [wArena] using hx) mt
  have g := hg mt0 (Zn := Zn) E ρ φ (Coh.back hs hc)
  unfold GoodV at g ⊢
  rw [wArena_getElem?_of_lt pre hx]
  unfold evalC at g ⊢
  rw [evalW_stable (wArena_prefix pre) mt0 (x.val + 1) (by omega)]
  exact g

end BeamcProofs.CertCheck.Coh

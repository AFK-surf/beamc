/-
**CMPMEM-COH at a substitution** (P1, 12-16). `subst` records the step's memory for the current
`(epoch, writes)` slot (`E.cmpMem`), so every term comparison it resolves there gets the word of
the memory the runtime compares in (`R.mem`, `HoldsM.mem`), and L1's `TermCmpVal` extends.

The invariant `CmpInv` the walk carries (with `Coh`):
* `TermCmpVal` (L1, #1787): a path-code node's word is the comparison of its slot's memory;
* `CmpCover` (from **`TERMCMP-PROVENANCE`**): every path-code node's slot is recorded;
* `CmpCur`: a recorded slot of the current epoch is the epoch's entry memory with its first `n`
  writes, the memory `subst` sees there (so a second record of the same slot agrees);
* `CmpFuture`: no slot of a later epoch is recorded (a new epoch starts with none);
* `TermCmpOpqFree` (`TERMCMP-OPQ-FREE`): no uninterpreted operation at the term-comparison codes.
-/
import BeamcProofs.CertCheck.Walk
import BeamcProofs.CertCheck.TermCmpCoh

namespace BeamcProofs.CertCheck.TermCmpWalk

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.SegStep
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.TermCmpCoh
open BeamcProofs.RouteB.E2.TermCmp
open BeamcProofs.Sim (Memory)

variable {Zn : BeamcProofs.CertCheck.Region.Zones}

/-- A recorded slot of the current epoch is the memory `subst` sees there. -/
def CmpCur (E : WEnv) (ρ : Nat → BitVec 64) (st : MState) : Prop :=
  ∀ n M, E.cmpMem st.epoch.val n = some M → ∃ M0, E.memAt st.epoch.val = some M0 ∧
    n ≤ st.mem.val.length ∧ M = applyWrites ρ M0 (st.mem.val.take n)

/-- No slot of a later epoch is recorded. -/
def CmpFuture (E : WEnv) (st : MState) : Prop :=
  ∀ e n, st.epoch.val < e → E.cmpMem e n = none

/-- **The walk's term-comparison invariant.** -/
def CmpInv (floor : Nat) (ar : Arena) (st : MState) (E : WEnv) (ρ : Nat → BitVec 64) : Prop :=
  TermCmpValFrom floor (wArena ar) E ρ ∧ CmpCover (wArena ar) E ∧ CmpCur E ρ st ∧
    CmpFuture E st ∧ TermCmpOpqFree E ∧ floor ≤ st.epoch.val

/-- **`TERMCMP-PROVENANCE`** at one substitution (named premise, OPEN, P1): a path-code node the
substitution adds is at the current slot `(epoch, writes so far)` (`certcheck_mach.rs:644-653`:
`subst` makes one only from a segment's term comparison, with `st.epoch` and `st.mem.len()`;
segments carry no path code, `opt_verify/seg.rs` `mach_tree_ok` / `term_cmp_write_ok`). -/
def SubstProvenance (ar ar' : Arena) (st : MState) : Prop :=
  ∀ (i : Nat) (k a b : U32) (e n x : Nat), ar.nodes.val.length ≤ i →
    (wArena ar')[i]? = some (WNode.Opaque k a b) → u k = termCmpCode e n x → x < 2 →
    e < termCmpEpochs → n < termCmpWrites → e = st.epoch.val ∧ n = st.mem.val.length

/-- The environment with the current slot recorded as the step's memory. -/
def recordSlot (E : WEnv) (st : MState) (M : Memory) : WEnv :=
  { E with cmpMem := fun e n =>
      if e = st.epoch.val ∧ n = st.mem.val.length then some M else E.cmpMem e n }

/-- `recordSlot` changes only `cmpMem`, which `Coh` does not read. -/
theorem pathVal_recordSlot {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64} {st : MState}
    (M : Memory) (h : PathVal A E ρ) : PathVal A (recordSlot E st M) ρ := by
  cases h; constructor <;> assumption

theorem holdsM_recordSlot {ρ : Nat → BitVec 64} {φ : Nat → FlagState} {E : WEnv} {st st0 : MState}
    {R : Reads} (M : Memory) (h : HoldsM ρ φ E st R) : HoldsM ρ φ (recordSlot E st0 M) st R := by
  cases h; constructor <;> assumption

theorem regionFacts_recordSlot {E : WEnv} {ρ : Nat → BitVec 64} {st st0 : MState} (M : Memory)
    (h : BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st) :
    BeamcProofs.CertCheck.Region.RegionFacts Zn (recordSlot E st0 M) ρ st := by
  cases h; constructor <;> assumption

theorem coh_recordSlot {R : Reads} {ar : Arena} {st : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (M : Memory) (hc : Coh Zn R ar st E ρ φ) :
    Coh Zn R ar st (recordSlot E st M) ρ φ :=
  ⟨pathVal_recordSlot M hc.pv, hc.fv, holdsM_recordSlot M hc.hm, hc.noOvf, hc.small, hc.mem8,
    regionFacts_recordSlot M hc.region⟩

theorem opqFree_recordSlot {E : WEnv} {st : MState} (M : Memory) (h : OpqFree E) :
    OpqFree (recordSlot E st M) := h

/-- Recording the current slot as `R.mem` keeps every recorded entry (`CmpCur`: a current-slot
entry already was `R.mem`). -/
theorem recordSlot_keeps {R : Reads} {ar : Arena} {st : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ)
    (cur : CmpCur E ρ st) {e n : Nat} {M : Memory} (hM : E.cmpMem e n = some M) :
    (recordSlot E st R.mem).cmpMem e n = some M := by
  show (if e = st.epoch.val ∧ n = st.mem.val.length then some R.mem else E.cmpMem e n) = some M
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨M0, h0, -, hMe⟩ := cur _ M hM
    obtain ⟨M1, h1, hR⟩ := hc.hm.mem
    rw [h0] at h1; cases h1
    rw [hMe, hR, List.take_length]
  · exact hM

/-- **CMPMEM-COH, `subst`**: a substitution keeps `Coh` and the term-comparison invariant, with
the current slot recorded as the step's memory. -/
theorem cohSubst_cmp (R : Reads) {ar ar' : Arena} {st st' : MState} {n r : U32}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : Coh Zn R ar st E ρ φ) {floor : Nat} (ci : CmpInv floor ar st E ρ) (ba : Below (ar, st))
    (bm : BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (h : certcheck_mach.subst ar st n = ok (r, ar', st'))
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar')) (opq : OpqFree E)
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295)
    (prov : SubstProvenance ar ar' st) :
    (r ≠ ssa_sym.sym.NONE → Good R ar' st' n r) ∧
    ∃ E' ρ' φ', Coh Zn R ar' st' E' ρ' φ' ∧ OpqFree E' ∧ E'.memAt = E.memAt ∧
      E'.view = E.view ∧ (∀ x, x < ar.nodes.val.length → ρ' x = ρ x) ∧
      (∀ i, E.live i → E'.live i) ∧ CmpInv floor ar' st' E' ρ' := by
  obtain ⟨hs, hg⟩ := substS R h
  obtain ⟨tv, cc, cur, fut, opf, hfl⟩ := ci
  set E1 := recordSlot E st R.mem with hE1
  obtain ⟨hc', opq', hmem, hview, hold, hlive⟩ :=
    cohMove_ex R (coh_recordSlot R.mem hc) ba bm rb hs wf fu (opqFree_recordSlot R.mem opq)
      noOvf small
  refine ⟨hg, _, _, _, hc', opq', hmem, hview, hold, hlive, ?_⟩
  have st_eq : st'.mem = st.mem ∧ st'.epoch = st.epoch := ⟨hs.1.2.2.2.1, hs.1.2.2.2.2.1⟩
  have pre : wArena ar <+: wArena ar' := wArena_prefix hs.1.1.1
  have hn0 : (wArena ar).length = ar.nodes.val.length := by simp [wArena]
  -- `TermCmpVal` for the old arena under `E1`: old entries are kept.
  have tv1 : TermCmpValFrom floor (wArena ar) E1 ρ := by
    intro i k a b e n' x M hn hk hx hf he hw hM
    obtain ⟨M0, hM0⟩ := Option.isSome_iff_exists.mp (cc i k a b e n' x hn hk hx he hw)
    have k1 := recordSlot_keeps hc cur hM0
    rw [hM] at k1; cases k1
    exact tv i k a b e n' x M hn hk hx hf he hw hM0
  refine ⟨termCmpValFrom_extend (E := E1) wf pre hn0 opf tv1, ?_, ?_, ?_, opf,
    by rw [st_eq.2]; exact hfl⟩
  · -- `CmpCover`: old nodes by `cc`, new ones at the current slot.
    intro i k a b e n' x hn hk hx he hw
    show Option.isSome (E1.cmpMem e n')
    by_cases hi : i < ar.nodes.val.length
    · have ho : (wArena ar)[i]? = some (.Opaque k a b) := by
        rw [← old_at pre (i := i) (by omega)]; exact hn
      obtain ⟨M0, hM0⟩ := Option.isSome_iff_exists.mp (cc i k a b e n' x ho hk hx he hw)
      rw [recordSlot_keeps hc cur hM0]; rfl
    · obtain ⟨rfl, rfl⟩ := prov i k a b e n' x (by omega) hn hk hx he hw
      show Option.isSome (if st.epoch.val = st.epoch.val ∧ st.mem.val.length = st.mem.val.length
        then some R.mem else E.cmpMem st.epoch.val st.mem.val.length)
      rw [if_pos ⟨rfl, rfl⟩]; rfl
  · -- `CmpCur`: the current slot is `R.mem` (`HoldsM.mem`), the rest as before; `ρ'` agrees on
    -- the write nodes (`BelowM`).
    intro n' M hM
    obtain ⟨M1, h1, hR⟩ := hc.hm.mem
    have agree : ∀ e ∈ st.mem.val.take n', _ := fun e he =>
      let b := bm e (List.mem_of_mem_take he)
      (⟨hold _ b.1, hold _ b.2⟩ : _ ∧ _)
    rw [st_eq.1, st_eq.2] at *
    change (if st.epoch.val = st.epoch.val ∧ n' = st.mem.val.length then some R.mem
      else E.cmpMem st.epoch.val n') = some M at hM
    have hmem' : E1.memAt = E.memAt := rfl
    refine ⟨M1, by rw [show (Ex (wArena ar') ar.nodes.val.length E1 ρ φ
      (moveWord R ar.nodes.val.length st') (moveFlags R st st')).memAt = E.memAt from hmem]; exact h1,
      ?_, ?_⟩
    · split at hM
      · rename_i hh; omega
      · obtain ⟨M0, -, hle, -⟩ := cur n' M hM; exact hle
    · rw [applyWrites_congr _ _ agree]
      split at hM
      · rename_i hh
        cases hM; rw [hh.2, List.take_length, hR]
      · obtain ⟨M0, h0, -, hMe⟩ := cur n' M hM
        rw [h0] at h1; cases h1; exact hMe
  · -- `CmpFuture`: only the current slot was recorded.
    intro e n' he
    rw [st_eq.2] at he
    show (if e = st.epoch.val ∧ n' = st.mem.val.length then some R.mem else E.cmpMem e n') = none
    rw [if_neg (by omega)]
    exact fut e n' he

/-- **`TERMCMP-PROVENANCE`** at a step that is not a substitution (named premise, OPEN, P1): it adds
no path-code node (`apply_writes`, barriers and collections intern only `Fresh` / register nodes;
`subst` is the only maker, `certcheck_mach.rs:644-653`). -/
def NoNewCmp (ar ar' : Arena) : Prop :=
  ∀ (i : Nat) (k a b : U32) (e n x : Nat), ar.nodes.val.length ≤ i →
    (wArena ar')[i]? = some (WNode.Opaque k a b) → u k = termCmpCode e n x → x < 2 →
    e < termCmpEpochs → n < termCmpWrites → False

/-- **CMPMEM-COH at a machine step** (`apply_writes`, `segStep`): the extension keeps the
term-comparison environment, the epoch's writes only grow and the epoch stays. -/
theorem cmpInv_write {ar ar' : Arena} {st st' : MState} {E E' : WEnv}
    {ρ ρ' : Nat → BitVec 64} {floor : Nat} (ci : CmpInv floor ar st E ρ)
    (bm : BelowM (ar, st)) (pre : ar.nodes.val <+: ar'.nodes.val)
    (memPre : st.mem.val <+: st'.mem.val) (ep : st'.epoch = st.epoch)
    (hmemAt : E'.memAt = E.memAt) (hold : ∀ x, x < ar.nodes.val.length → ρ' x = ρ x)
    (hcmp : E'.cmpMem = E.cmpMem) (hopq : E'.opaqueOp = E.opaqueOp)
    (htv : TermCmpOpqFree E → TermCmpValFrom floor (wArena ar) E ρ →
      TermCmpValFrom floor (wArena ar') E' ρ')
    (nn : NoNewCmp ar ar') : CmpInv floor ar' st' E' ρ' := by
  obtain ⟨tv, cc, cur, fut, opf, hfl⟩ := ci
  have preW : wArena ar <+: wArena ar' := wArena_prefix pre
  refine ⟨htv opf tv, ?_, ?_, ?_, ?_, by rw [ep]; exact hfl⟩
  · intro i k a b e n x hn hk hx he hw
    rw [hcmp]
    by_cases hi : i < ar.nodes.val.length
    · have hn0 : (wArena ar).length = ar.nodes.val.length := by simp [wArena]
      have ho : (wArena ar)[i]? = some (.Opaque k a b) := by
        rw [← old_at preW (i := i) (by omega)]; exact hn
      exact cc i k a b e n x ho hk hx he hw
    · exact (nn i k a b e n x (by omega) hn hk hx he hw).elim
  · intro n M hM
    rw [hcmp, ep] at hM
    obtain ⟨M0, h0, hle, hMe⟩ := cur n M hM
    obtain ⟨t, ht⟩ := memPre
    refine ⟨M0, by rw [hmemAt, ep]; exact h0, by rw [← ht, List.length_append]; omega, ?_⟩
    rw [← ht, List.take_append_of_le_length hle, hMe]
    exact (applyWrites_congr _ _ (fun e he =>
      let b := bm e (List.mem_of_mem_take he)
      ⟨hold _ b.1, hold _ b.2⟩)).symm
  · intro e n he
    rw [hcmp]; rw [ep] at he; exact fut e n he
  · intro k wa wb hk; rw [hopq]; exact opf k wa wb hk

/-- `cmpInv_write` for the extension a machine step builds (`segStep`'s `Ex` / `ρx`). -/
theorem cmpInv_write_ex {ar ar' : Arena} {st st' : MState} {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} {fv : Nat → BitVec 64} {flv : Nat → FlagState} {floor : Nat}
    (ci : CmpInv floor ar st E ρ) (bm : BelowM (ar, st)) (pre : ar.nodes.val <+: ar'.nodes.val)
    (wf : Arena.WF (wArena ar')) (memPre : st.mem.val <+: st'.mem.val) (ep : st'.epoch = st.epoch)
    (nn : NoNewCmp ar ar') :
    CmpInv floor ar' st'
      (Ex (wArena ar') ar.nodes.val.length E ρ φ fv flv)
      (ρx (wArena ar') ar.nodes.val.length E ρ φ fv flv) :=
  cmpInv_write ci bm pre memPre ep rfl (fun _ hx => ρx_old hx) rfl rfl
    (fun opf tv => termCmpValFrom_extend wf (wArena_prefix pre) (by simp [wArena]) opf tv) nn

/-- Every path-code node is of the current epoch or an earlier one (its slot is recorded,
`CmpCover`; no later slot is, `CmpFuture`). -/
theorem cmp_epoch_le {floor : Nat} {ar : Arena} {st : MState} {E : WEnv} {ρ : Nat → BitVec 64}
    (ci : CmpInv floor ar st E ρ) {i : Nat} {k a b : U32} {e n x : Nat}
    (hn : (wArena ar)[i]? = some (.Opaque k a b)) (hk : u k = termCmpCode e n x) (hx : x < 2)
    (he : e < termCmpEpochs) (hw : n < termCmpWrites) : e ≤ st.epoch.val := by
  obtain ⟨-, cc, -, fut, -, -⟩ := ci
  by_contra hlt
  have := cc i k a b e n x hn hk hx he hw
  rw [fut e n (by omega)] at this
  cases this

/-- **CMPMEM-COH at a new epoch** (a collection, or a non-collecting boundary such as `B_BIFCMP`):
the new epoch `ep` is later than the current one and starts with no recorded slot.
* A **collection** (`collects`) relocates the operands' words (`relocW`), so the floor moves to
  `ep`; every older path-code node is then unconstrained (`cmp_epoch_le`).
* A **non-collecting** boundary keeps the words of the old nodes (`hold`), so the floor stays. -/
theorem cmpInv_newEpoch {ar ar' : Arena} {st st' : MState} {E E' : WEnv}
    {ρ ρ' : Nat → BitVec 64} {floor : Nat} (ci : CmpInv floor ar st E ρ)
    (pre : ar.nodes.val <+: ar'.nodes.val) (hep : st.epoch.val < st'.epoch.val)
    (hcmp : E'.cmpMem = E.cmpMem) (hopq : E'.opaqueOp = E.opaqueOp)
    (hword : E'.termCmpWord = E.termCmpWord) (nn : NoNewCmp ar ar') (collects : Bool)
    (hold : collects = false → ∀ x, x < ar.nodes.val.length → ρ' x = ρ x)
    (wf : Arena.WF (wArena ar)) :
    CmpInv (if collects then st'.epoch.val else floor) ar' st' E' ρ' := by
  have ci0 := ci
  obtain ⟨tv, cc, cur, fut, opf, hfl⟩ := ci
  have preW : wArena ar <+: wArena ar' := wArena_prefix pre
  have hn0 : (wArena ar).length = ar.nodes.val.length := by simp [wArena]
  have oldN : ∀ {i : Nat} {k a b : U32}, (wArena ar')[i]? = some (.Opaque k a b) →
      ∀ {e n x : Nat}, u k = termCmpCode e n x → x < 2 → e < termCmpEpochs → n < termCmpWrites →
      i < ar.nodes.val.length ∧ (wArena ar)[i]? = some (.Opaque k a b) := by
    intro i k a b hn e n x hk hx he hw
    by_cases hi : i < ar.nodes.val.length
    · exact ⟨hi, by rw [← old_at preW (i := i) (by omega)]; exact hn⟩
    · exact (nn i k a b e n x (by omega) hn hk hx he hw).elim
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k a b e n x M hn hk hx hf he hw hM
    obtain ⟨hi, ho⟩ := oldN hn hk hx he hw
    have hle := cmp_epoch_le ci0 ho hk hx he hw
    cases hc : collects
    · rw [hc] at hf
      simp only [Bool.false_eq_true, if_false] at hf
      have kids := wf i _ ho
      have hM' : E.cmpMem e n = some M := by rw [← hcmp]; exact hM
      rw [hold hc i hi, hold hc _ (lt_trans kids.1 hi), hold hc _ (lt_trans kids.2 hi), hword]
      exact tv i k a b e n x M ho hk hx hf he hw hM'
    · rw [hc] at hf
      simp only [if_true] at hf
      omega
  · intro i k a b e n x hn hk hx he hw
    obtain ⟨-, ho⟩ := oldN hn hk hx he hw
    rw [hcmp]; exact cc i k a b e n x ho hk hx he hw
  · intro n M hM
    rw [hcmp, fut _ n hep] at hM; cases hM
  · intro e n he
    rw [hcmp]; exact fut e n (by omega)
  · intro k wa wb hk; rw [hopq]; exact opf k wa wb hk
  · split
    · exact le_refl _
    · omega

end BeamcProofs.CertCheck.TermCmpWalk

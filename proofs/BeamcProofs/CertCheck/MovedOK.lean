import BeamcProofs.CertCheck.GcClose
import BeamcProofs.CertCheck.GcMachBarrier
import BeamcProofs.RouteB.Checker.JustifiesSound

/-!
# The words a collection moved (MOVED-OK; G7)

A collection gives every root's old word `w` a new name `k` (a `Fresh` node), and the walk records
`(e, w, k)`, `e` the epoch the collection opens. What the record means: a term `w`'s word represented at
the end of epoch `e - 1` is represented by `k`'s word in epoch `e`. The src side then finds a value's word
in epoch `e` from its word in epoch `e - 1` and one look at the record (`Chain`), by recursion on the epoch.

The record speaks of epochs that are over, so the walk remembers of each of them (`Hist`) the view it
opened with, the machine's view when it closed, and the words its nodes had. The words are those every
coherent valuation gives (`detWord`), so they do not depend on the valuation chosen when the epoch closes.

* `MovedOK`: the invariant inside epoch `cur`; `ClosedOK`: the same between two epochs.
* `MovedOK.close`, `ClosedOK.open`: across a collection (`movedOK_hop` is both; the new entries' premise is
  `namesOK_reg` / `namesOK_slot`, from the roots' clauses of `GcSite.move` / `BarSite.move`).
* `EpochWords`: an epoch's valuation, at any later src arena, gives its nodes the remembered words;
  `epochWords_close` when it closes, `EpochWords.extend` as the arena grows.
* `chain_sound`: every word the record leads to represents the value.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.Moved

open BeamcCore.CertCheck
open BeamcProofs.Sim (HeapView FullRepr LaneRepr)
open BeamcProofs.Spec (FullVal)
open BeamcProofs.SsaSym (Env EnvTyped denote valLane)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.RouteB.Cut.Wexpand (SrcFreshNone wexpandSideAt_of liveVals_of_alive wexpandSoundThm)
open BeamcProofs.CertCheck.Walk (Pinned Facts)
open BeamcProofs.CertCheck.Coh (Coh)
open BeamcProofs.CertCheck.EvalStable (evalC)
open BeamcProofs.CertCheck.CutWalk (ValLinkV)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

/-! ## What is remembered of the epochs that are over -/

/-- Of each epoch: the view it opened with (`lo`, its environment's), the machine's view when it closed
(`hi`, which has the objects built in it too), and its nodes' words. -/
structure Hist where
  lo : Nat → HeapView
  hi : Nat → HeapView
  word : Nat → Nat → Option (BitVec 64)

/-- Node `w`'s word represents `x` where epoch `e` ended. -/
def Hist.Hi (H : Hist) (e w : Nat) (x : FullVal) : Prop :=
  ∃ b, H.word e w = some b ∧ FullRepr (H.hi e) b x

/-- Node `w`'s word represents `x` already where epoch `e` opened. -/
def Hist.Lo (H : Hist) (e w : Nat) (x : FullVal) : Prop :=
  ∃ b, H.word e w = some b ∧ FullRepr (H.lo e) b x

/-- Epoch `e` ends: opened with `lo`, closed with `hi`, its nodes' words `wd`. -/
def Hist.close (H : Hist) (e : Nat) (lo hi : HeapView) (wd : Nat → Option (BitVec 64)) : Hist where
  lo i := if i = e then lo else H.lo i
  hi i := if i = e then hi else H.hi i
  word i := if i = e then wd else H.word i

variable {H : Hist} {e i : Nat} {lo hi : HeapView} {wd : Nat → Option (BitVec 64)}

theorem Hist.close_lo : (H.close e lo hi wd).lo e = lo := by simp [Hist.close]
theorem Hist.close_hi : (H.close e lo hi wd).hi e = hi := by simp [Hist.close]
theorem Hist.close_word : (H.close e lo hi wd).word e = wd := by simp [Hist.close]
theorem Hist.close_lo_ne (h : i ≠ e) : (H.close e lo hi wd).lo i = H.lo i := by
  simp [Hist.close, h]
theorem Hist.close_hi_ne (h : i ≠ e) : (H.close e lo hi wd).hi i = H.hi i := by
  simp [Hist.close, h]
theorem Hist.close_word_ne (h : i ≠ e) : (H.close e lo hi wd).word i = H.word i := by
  simp [Hist.close, h]

/-! ## The record -/

/-- One entry: the epoch the collection opened, the root's old word, its new name. -/
abbrev Entry := Nat × Nat × Nat

/-- An entry of an epoch that is over: the old word is remembered, and what it represented the new one does. -/
def EntryOK (H : Hist) (m : Entry) : Prop :=
  0 < m.1 ∧ (H.word (m.1 - 1) m.2.1).isSome ∧ ∀ x, H.Hi (m.1 - 1) m.2.1 x → H.Lo m.1 m.2.2 x

/-- **An entry of the current epoch**: its name is pinned to a word that represents, in the epoch's view `v`, what the
old word did where the last epoch ended (`hi`, `wd`). It names no valuation, so it can be a fact of the walk's
environment, beside `ViewFacts`. -/
def EntryNow (hi : HeapView) (wd npin : Nat → Option (BitVec 64)) (v : HeapView) (m : Entry) : Prop :=
  ∃ b b0, npin m.2.2 = some b ∧ wd m.2.1 = some b0 ∧ ∀ x, FullRepr hi b0 x → FullRepr v b x

/-- **The record between two epochs**, those up to `cur` over. -/
def ClosedOK (H : Hist) (mv : List Entry) (cur : Nat) : Prop :=
  ∀ m ∈ mv, m.1 ≤ cur ∧ EntryOK H m

/-- **The record inside epoch `cur`** (MOVED-OK), whose view is `v` and pins `npin`. -/
def MovedOK (H : Hist) (mv : List Entry) (cur : Nat) (npin : Nat → Option (BitVec 64)) (v : HeapView) : Prop :=
  ∀ m ∈ mv, (m.1 < cur ∧ EntryOK H m) ∨
    (m.1 = cur ∧ 0 < cur ∧ EntryNow (H.hi (cur - 1)) (H.word (cur - 1)) npin v m)

theorem movedOK_nil {cur : Nat} {npin : Nat → Option (BitVec 64)} {v : HeapView} : MovedOK H [] cur npin v :=
  fun _ h => absurd h List.not_mem_nil

/-- Inside an epoch: the view only grows and a pin stays. -/
theorem MovedOK.keep {mv : List Entry} {cur : Nat} {npin npin' : Nat → Option (BitVec 64)} {v v' : HeapView}
    (h : MovedOK H mv cur npin v) (le : v.Le v') (hp : ∀ x w, npin x = some w → npin' x = some w) :
    MovedOK H mv cur npin' v' := fun m hm =>
  (h m hm).imp id fun ⟨e, p, b, b0, h1, h2, h3⟩ => ⟨e, p, b, b0, hp _ _ h1, h2, fun x hx => (h3 x hx).mono le⟩

/-- An entry reads only its epoch and the one before. -/
theorem EntryOK.close {m : Entry} (h : EntryOK H m) (lt : m.1 < e) : EntryOK (H.close e lo hi wd) m := by
  obtain ⟨p, s, f⟩ := h
  have n1 : m.1 - 1 ≠ e := by omega
  have n2 : m.1 ≠ e := by omega
  refine ⟨p, by rwa [Hist.close_word_ne n1], fun x hx => ?_⟩
  unfold Hist.Hi at hx
  unfold Hist.Lo
  rw [Hist.close_word_ne n1, Hist.close_hi_ne n1] at hx
  rw [Hist.close_word_ne n2, Hist.close_lo_ne n2]
  exact f x hx

/-- **The epoch ends**: its entries become entries of an epoch that is over. `pins`: the words remembered of it
have its pinned nodes'. -/
theorem MovedOK.close {mv : List Entry} {cur : Nat} {npin : Nat → Option (BitVec 64)} {v hv : HeapView}
    {wd : Nat → Option (BitVec 64)} (h : MovedOK H mv cur npin v)
    (pins : ∀ x w, npin x = some w → wd x = some w) : ClosedOK (H.close cur v hv wd) mv cur := by
  intro m hm
  rcases h m hm with ⟨lt, ok⟩ | ⟨eq, pos, b, b0, h1, h2, h3⟩
  · exact ⟨lt.le, ok.close lt⟩
  · obtain ⟨e, w, k⟩ := m
    simp only at eq h1 h2
    subst eq
    have n1 : e - 1 ≠ e := by omega
    refine ⟨le_rfl, pos, by simp [Hist.close_word_ne n1, h2], fun x hx => ?_⟩
    unfold Hist.Hi at hx
    simp only [Hist.close_word_ne n1, Hist.close_hi_ne n1] at hx
    obtain ⟨b1, hb1, r⟩ := hx
    rw [h2] at hb1
    cases hb1
    refine ⟨b, ?_, ?_⟩
    · simp only [Hist.close_word]; exact pins _ _ h1
    · simp only [Hist.close_lo]; exact h3 x r

/-- **The next epoch opens** with the entries `nw` its collection made (none at an epoch no collection opens). -/
theorem ClosedOK.open {mv nw : List Entry} {cur : Nat} {npin : Nat → Option (BitVec 64)} {v : HeapView}
    (h : ClosedOK H mv cur) (hn : ∀ m ∈ nw, m.1 = cur + 1 ∧ EntryNow (H.hi cur) (H.word cur) npin v m) :
    MovedOK H (mv ++ nw) (cur + 1) npin v := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · exact .inl ⟨Nat.lt_succ_of_le (h m hm).1, (h m hm).2⟩
  · exact .inr ⟨(hn m hm).1, Nat.succ_pos _, by simpa using (hn m hm).2⟩

/-- **`MovedOK` across a collection**: the epoch `cur` closes with the machine's view `hv` and words `wd`, the next one
opens with view `v'` and pins `npin'`. -/
theorem movedOK_hop {mv nw : List Entry} {cur : Nat} {npin npin' : Nat → Option (BitVec 64)} {v hv v' : HeapView}
    {wd : Nat → Option (BitVec 64)} (h : MovedOK H mv cur npin v)
    (pins : ∀ x w, npin x = some w → wd x = some w)
    (hn : ∀ m ∈ nw, m.1 = cur + 1 ∧ EntryNow hv wd npin' v' m) :
    MovedOK (H.close cur v hv wd) (mv ++ nw) (cur + 1) npin' v' :=
  (h.close pins).open (by simpa only [Hist.close_hi, Hist.close_word] using hn)

/-! ## The words an epoch's nodes have: those every coherent valuation gives -/

open Classical in
/-- The word of node `w` (below `n`) that every valuation satisfying `C` gives, if they agree. -/
noncomputable def detWord (C : (Nat → BitVec 64) → Prop) (n w : Nat) : Option (BitVec 64) :=
  if h : w < n ∧ ∃ b, ∀ ρ, C ρ → ρ w = b then some h.2.choose else none

theorem detWord_agrees {C : (Nat → BitVec 64) → Prop} {n w : Nat} {b : BitVec 64} {ρ : Nat → BitVec 64} (hC : C ρ)
    (h : detWord C n w = some b) : w < n ∧ ρ w = b := by
  unfold detWord at h
  split at h
  · rename_i hd
    cases h
    exact ⟨hd.1, hd.2.choose_spec ρ hC⟩
  · cases h

theorem detWord_eq {C : (Nat → BitVec 64) → Prop} {n w : Nat} {b : BitVec 64} {ρ : Nat → BitVec 64} (hC : C ρ)
    (lt : w < n) (det : ∀ ρ, C ρ → ρ w = b) : detWord C n w = some b := by
  have hd : w < n ∧ ∃ b, ∀ ρ, C ρ → ρ w = b := ⟨lt, b, det⟩
  unfold detWord
  rw [dif_pos hd]
  exact congrArg some ((hd.2.choose_spec ρ hC).symm.trans (det ρ hC))

/-- The valuations coherent at a collection's base `(ar1, st1)`, in the walk's environment `P`, with its pins. -/
def CohVal (Zn : BeamcProofs.CertCheck.Region.Zones) (R : Reads) (P : WEnv → Prop) (npin : Nat → Option (BitVec 64))
    (ar1 : Arena) (st1 : certcheck_mach.MState) (ρ : Nat → BitVec 64) : Prop :=
  ∃ E φ, Coh Zn R ar1 st1 E ρ φ ∧ P E ∧ Pinned npin ar1.nodes.val.length ρ

/-- The words of a collection's base. -/
noncomputable abbrev baseWord (Zn : BeamcProofs.CertCheck.Region.Zones) (R : Reads) (P : WEnv → Prop)
    (npin : Nat → Option (BitVec 64)) (ar1 : Arena) (st1 : certcheck_mach.MState) : Nat → Option (BitVec 64) :=
  detWord (CohVal Zn R P npin ar1 st1) ar1.nodes.val.length

section Base
variable {Zn : BeamcProofs.CertCheck.Region.Zones} {R R' : Reads} {P : WEnv → Prop}
  {npin npin' : Nat → Option (BitVec 64)} {ar1 : Arena} {st1 : certcheck_mach.MState} {E : WEnv}
  {ρ : Nat → BitVec 64} {φ : Nat → FlagState} {roots : Slice opt_verify.seg.Loc} {hv v' : HeapView}

theorem baseWord_pin (hC : CohVal Zn R P npin ar1 st1 ρ) {x : Nat} {w : BitVec 64} (h : npin x = some w) :
    baseWord Zn R P npin ar1 st1 x = some w := by
  have hp := hC
  obtain ⟨-, -, -, -, pn⟩ := hp
  exact detWord_eq hC (pn x w h).1 fun ρ' ⟨_, _, _, _, pn'⟩ => (pn' x w h).2

/-- A register's node has the register's word. -/
theorem baseWord_reg (hC : CohVal Zn R P npin ar1 st1 ρ) {r w : Nat} (lt : w < ar1.nodes.val.length)
    (h : RegHolds st1 r w) : baseWord Zn R P npin ar1 st1 w = some (R.reg r) :=
  detWord_eq hC lt fun _ ⟨_, _, hc, _, _⟩ => (hc.hm.regs r w h).symm

/-- A stack slot's node has the slot's word, the slot's address being the machine's `a`. -/
theorem baseWord_slot (hC : CohVal Zn R P npin ar1 st1 ρ) {w : Nat} (lt : w < ar1.nodes.val.length) {a : BitVec 64}
    (h : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → P E → R.mem.read64 a = ρ w) :
    baseWord Zn R P npin ar1 st1 w = some (R.mem.read64 a) :=
  detWord_eq hC lt fun ρ' ⟨E, φ, hc, hP, _⟩ => (h E ρ' φ hc hP).symm

/-- **What a collection does to its roots' words**, as `GcSite.move` and `BarSite.move` say it. -/
def RootsMoved (R R' : Reads) (hv v' : HeapView) (ar1 : Arena) (E : WEnv) (ρ : Nat → BitVec 64)
    (roots : Slice opt_verify.seg.Loc) : Prop :=
  (∀ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true →
    ∀ x, FullRepr hv (R.reg r.val) x → FullRepr v' (R'.reg r.val) x) ∧
  ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
    ∀ x, FullRepr hv (R.mem.read64 (evalC (wArena ar1) E ρ R ad.val)) x →
      FullRepr v' (R'.mem.read64 (evalC (wArena ar1) E ρ R ad.val)) x

/-- A root register's new name, pinned to the register's word after the collection. -/
theorem namesOK_reg (hC : CohVal Zn R P npin ar1 st1 ρ) (rm : RootsMoved R R' hv v' ar1 E ρ roots) {r : U32}
    (hr : certcheck_mach.loc_in roots (.Reg r) = ok true) {e w k : Nat} (lt : w < ar1.nodes.val.length)
    (hw : RegHolds st1 r.val w) (hk : npin' k = some (R'.reg r.val)) :
    EntryNow hv (baseWord Zn R P npin ar1 st1) npin' v' (e, w, k) :=
  ⟨_, _, hk, baseWord_reg hC lt hw, rm.1 r hr⟩

/-- A root slot's new name, pinned to the slot's word after the collection. -/
theorem namesOK_slot (hC : CohVal Zn R P npin ar1 st1 ρ) (rm : RootsMoved R R' hv v' ar1 E ρ roots) {ad : U32}
    {wd : U8} (hm : opt_verify.seg.Loc.Mem ad wd ∈ roots.val) {e w k : Nat} (lt : w < ar1.nodes.val.length)
    (hw : ∀ E' ρ' φ', Coh Zn R ar1 st1 E' ρ' φ' → P E' →
      R.mem.read64 (evalC (wArena ar1) E ρ R ad.val) = ρ' w)
    (hk : npin' k = some (R'.mem.read64 (evalC (wArena ar1) E ρ R ad.val))) :
    EntryNow hv (baseWord Zn R P npin ar1 st1) npin' v' (e, w, k) :=
  ⟨_, _, hk, baseWord_slot hC lt hw, rm.2 ad wd hm⟩

end Base

/-- **`RootsMoved` at a collection step.** -/
theorem rootsMoved_gc {Zn Zn' : BeamcProofs.CertCheck.Region.Zones} {R R' : Reads} {hv hv' : HeapView}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {roots saved : Slice opt_verify.seg.Loc}
    {ar1 : Arena} {st1 st' : certcheck_mach.MState} {csrW : Nat → BitVec 64} {en : Bool} {P P' : WEnv → Prop}
    (site : BeamcProofs.CertCheck.GcMachProd.GcSite Zn Zn' R R' hv hv' vn roots saved ar1 st1 st' csrW en P P')
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar1 st1 E ρ φ) (hP : P E)
    (evn : E.valNode = vn) (cv : BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1) (le : E.view.Le hv) :
    RootsMoved R R' hv hv' ar1 E ρ roots := by
  obtain ⟨g, view', vle, -, -, gReg, gSlot, -⟩ := site.move E ρ φ hc hP evn cv le
  exact ⟨fun r hr x h => ((gReg r hr).2 x h).mono vle, fun ad w hm x h => ((gSlot ad w hm).2 x h).mono vle⟩

/-- **`RootsMoved` at a collecting barrier.** -/
theorem rootsMoved_barrier {Zn Zn' : BeamcProofs.CertCheck.Region.Zones} {R R' : Reads} {hv hv' : HeapView}
    {pin : Nat → Option (BitVec 64)} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {roots saved : Slice opt_verify.seg.Loc} {results : Slice U32} {arB : Arena}
    {stB st' : certcheck_mach.MState} {csrW : Nat → BitVec 64} {P P' : WEnv → Prop}
    (site : BeamcProofs.CertCheck.GcMachBarrier.BarSite Zn Zn' R R' hv hv' pin vn roots saved results arB stB st' csrW
      P P') {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R arB stB E ρ φ) (hP : P E)
    (pn : Pinned pin arB.nodes.val.length ρ) (evn : E.valNode = vn)
    (cv : BeamcProofs.CertCheck.LiveWalk.Cov E.live arB stB) (le : E.view.Le hv) :
    RootsMoved R R' hv hv' arB E ρ roots := by
  obtain ⟨g, view', vle, -, -, gReg, gSlot, -⟩ := site.move E ρ φ hc hP pn evn cv le
  exact ⟨fun r hr x h => ((gReg r hr).2 x h).mono vle, fun ad w hm x h => ((gSlot ad w hm).2 x h).mono vle⟩

/-! ## An epoch's valuation in the src arena, with the remembered words -/

/-- **What the src side reads of an epoch that is over**: `EpochOk`'s valuation of it, in the view it opened with, giving
its nodes the words remembered. -/
def EpochWords (H : Hist) (S : Nat → Prop) (f : BeamcCore.Opt.ssa.SsaFunction) (V : Env) (a : Arena)
    (q : certcheck_mach.path_check.P) (ep : U32) : Prop :=
  ∃ (Ew : WEnv) (ρ : Nat → BitVec 64),
    PathVal (wArena a) Ew ρ ∧ Ew.epoch = ep.val ∧ ValSem f V a Ew ∧ EnvSide S V Ew ∧ AliveLive a q ep Ew ∧
    (∀ now, certcheck_mach.path_check.lits_at q ep = ok now → ∀ p ∈ now.v.val,
      BeamcProofs.RouteB.Cut.Word.LitTrue ρ p.1.val p.2 ∧ LiveSub Ew a p.1 ∧ p.1.val < a.nodes.val.length ∧
        LitFlag (wArena a) ρ p.1.val) ∧
    (Ew.view = H.lo ep.val ∧ (H.lo ep.val).Le (H.hi ep.val)) ∧
    ∀ w b, H.word ep.val w = some b → w < a.nodes.val.length ∧ ρ w = b

/-- It reads the history only at its epoch. -/
theorem EpochWords.close {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} {a : Arena}
    {q : certcheck_mach.path_check.P} {ep : U32} (h : EpochWords H S f V a q ep) (ne : ep.val ≠ e) :
    EpochWords (H.close e lo hi wd) S f V a q ep := by
  unfold EpochWords
  simp only [Hist.close_lo_ne ne, Hist.close_hi_ne ne, Hist.close_word_ne ne]
  exact h

/-- It reads the src walk's record only through its literals and alive nodes. -/
theorem EpochWords.record {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} {a : Arena}
    {q q' : certcheck_mach.path_check.P} {ep : U32} (hl : q'.lits = q.lits) (he : q'.lits_ep = q.lits_ep)
    (hv : q'.alive = q.alive) (h : EpochWords H S f V a q ep) : EpochWords H S f V a q' ep := by
  have sameL : certcheck_mach.path_check.lits_at q' ep = certcheck_mach.path_check.lits_at q ep := by
    simp only [certcheck_mach.path_check.lits_at, hl, he]
  obtain ⟨Ew, ρ, pv, hep, vs, es, al, lts, rest⟩ := h
  exact ⟨Ew, ρ, pv, hep, vs, es, al.record hv, fun now hn => lts now (by rw [← sameL]; exact hn), rest⟩

/-- **It survives any growth of the arena** (as `EpochOk.extend`). -/
theorem EpochWords.extend {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} {a a' : Arena}
    {q : certcheck_mach.path_check.P} {ep : U32} (pre : a.nodes.val <+: a'.nodes.val) (kids : KidsIn a)
    (kids' : KidsIn a') (wf' : ArenaWF a') (typed : BeamcProofs.SsaSym.TypedOps f (absArena a'))
    (envT : EnvTyped f V) (h : EpochWords H S f V a q ep) : EpochWords H S f V a' q ep := by
  obtain ⟨Ew, ρ, pv, hep, vs, es, al, lts, view, words⟩ := h
  have hn : (wArena a).length = a.nodes.val.length := by simp [wArena]
  have bdw : (wArena a').length ≤ 4294967295 := by simpa [wArena] using wf'.2
  have pv' := PathVal.extend (wArena_pre pre) bdw kids' pv
  rw [hn] at pv'
  have hold : ∀ x, x < a.nodes.val.length →
      extV (wArena a') Ew ρ a.nodes.val.length x = ρ x := fun x hx => extV_old (.inl hx)
  have len := pre.length_le
  have bdN : a'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE := wf'.2
  have absP := absArena_pre pre
  refine ⟨extEnv Ew a.nodes.val.length, extV (wArena a') Ew ρ a.nodes.val.length, pv', hep,
    ⟨fun i t v hv => ?_, typed, BeamcProofs.SsaSym.denoteTyped_of_envTyped envT typed wf'.1⟩,
    (es.keep rfl rfl rfl rfl (fun n w h => congrArg some (getD_of_some h))),
    al.grow len (fun _ h hi => ⟨h, hi⟩), fun now hn' p hp => ?_, view,
    fun w b hb => ⟨Nat.lt_of_lt_of_le (words w b hb).1 len, (hold w (words w b hb).1).trans (words w b hb).2⟩⟩
  · change (if i < a.nodes.val.length then Ew.valNode i else none) = some (t, v) at hv
    split at hv
    · rename_i il
      have il' : i < (absArena a).length := by simpa [absArena] using il
      have same : a'.nodes.val[i]? = a.nodes.val[i]? := by
        obtain ⟨t, ht⟩ := pre; rw [← ht, List.getElem?_append_left il]
      obtain ⟨hl, hf, hnf⟩ := vs.sem i t v hv
      refine ⟨hl, fun e => ?_, fun e => ?_⟩
      · rw [same] at e
        obtain ⟨b, hb, hd⟩ := hf e
        exact ⟨b, hb, by rw [BeamcProofs.SsaSym.denoteFails_prefix V absP il']; exact hd⟩
      · rw [same] at e
        rw [BeamcProofs.SsaSym.denote_prefix V absP i il']
        exact hnf e
    · cases hv
  · obtain ⟨l1, ls, lt, lf⟩ := lts now hn' p hp
    refine ⟨?_, LiveSub.pre pre kids bdN lt ls, Nat.lt_of_lt_of_le lt len,
      LitFlag.grow (wArena_pre pre) bdw kids' (fun x hx => extV_old (by rwa [hn] at hx)) (by rw [hn]; exact lt) lf⟩
    unfold BeamcProofs.RouteB.Cut.Word.LitTrue; rw [hold _ lt]; exact l1

/-- **When the epoch closes**, from the walk's coherent valuation `(E, ρ)` at the state it closes in (a collection's
base): the premises are `CutWalk.epochOk_close`'s, with that valuation given; `agree`: the words remembered are its. -/
theorem epochWords_close {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction} {ar arS : Arena}
    {ep : U32} {psS : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {hv : HeapView}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} {Es : Env} (pv : PathVal (wArena ar) E ρ) (fv : FlagsVal (wArena ar) ρ φ) (fa : Facts ar)
    (lb : ∀ p ∈ lits.v.val, p.1.val < ar.nodes.val.length) (lt : BeamcProofs.RouteB.Checker.MachInv.LitsTrue ρ lits)
    (ll : BeamcProofs.CertCheck.LiveWalk.LitsRL E.live ar lits) (vw : E.view.Le hv) (evn : E.valNode = vn)
    (termL : ∀ w v, LaneRepr hv .Term w v → valLane v = .Term)
    (pre : ar.nodes.val <+: arS.nodes.val) (okS : ArOK S arS) (hep : E.epoch = ep.val) (es : EnvSide S Es E)
    (al : ∀ alv, certcheck_mach.path_check.alive_at psS ep = ok alv → ∀ u ∈ alv.val,
      u.val < ar.nodes.val.length ∧ (((wArena ar)[u.val]?.any isValueNode) = true → E.live u.val))
    (envT : EnvTyped f Es) (link : ValLinkV arS arS vn Es)
    (typed : BeamcProofs.SsaSym.TypedOps f (absArena arS))
    (now : ∀ now, certcheck_mach.path_check.lits_at psS ep = ok now → now.v.val = lits.v.val)
    {wd : Nat → Option (BitVec 64)} (agree : ∀ w b, wd w = some b → w < ar.nodes.val.length ∧ ρ w = b) :
    EpochWords (H.close ep.val E.view hv wd) S f Es arS psS ep := by
  obtain ⟨nov, bd, fu⟩ := okS
  obtain ⟨kidsS, wfS, -⟩ := fu _ (List.prefix_refl _)
  obtain ⟨E', ρ', pv', hep', vs, es', al', one, old, view', -⟩ :=
    coh_extend_val (q := psS) pre (fu _ pre).1 kidsS wfS typed envT pv hep
      (fun i t v hi hv => by
        rw [evn] at hv
        exact link i t v (Nat.lt_of_lt_of_le hi pre.length_le) hv)
      (fun w v hr => termL w v (BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono vw hr)) lt
      (fun p hp => ll p hp ar ⟨List.prefix_refl _, id⟩ fa.2.2.1 fa.2.2.2.1 fa.1) lb es al fv
  refine ⟨E', ρ', pv', hep', vs, es', al', fun nw hn p hp => ?_, ?_, ?_⟩
  · rw [now nw hn] at hp
    exact one p hp
  · rw [Hist.close_lo, Hist.close_hi]
    exact ⟨view', vw⟩
  · rw [Hist.close_word]
    intro w b hb
    obtain ⟨l, e⟩ := agree w b hb
    exact ⟨Nat.lt_of_lt_of_le l pre.length_le, (old w l).trans e⟩

/-! ## What the src side reads off the record -/

/-- An accepted `wexpand` of node `n` in epoch `ep`, on the literals and alive nodes the record keeps for it, that
gave the word node `w`. -/
def Expands (a : Arena) (q : certcheck_mach.path_check.P) (ep : U32) (n : U32) (w : Nat) : Prop :=
  ∃ now alv ar0 ar1 work work1, ∃ wn : U32, certcheck_mach.path_check.lits_at q ep = ok now ∧
    certcheck_mach.path_check.alive_at q ep = ok alv ∧
    certcheck_word.wexpand ar0 now (alloc.vec.Vec.deref alv) n ep work = ok (wn, ar1, work1) ∧
    wn ≠ ssa_sym.sym.NONE ∧ wn.val = w ∧ ar1.nodes.val <+: a.nodes.val ∧ (ar1.overflow = true → a.overflow = true)

/-- **A node's word in an epoch**: `wexpand`'s, or the new name the record gives its word in the epoch before. The
epoch goes down by one at each look, so the search is a recursion on it. -/
inductive Chain (a : Arena) (q : certcheck_mach.path_check.P) (mv : List Entry) (n : U32) : U32 → Nat → Prop
  | word {ep : U32} {w : Nat} : Expands a q ep n w → Chain a q mv n ep w
  | moved {e e' : U32} {w k : Nat} : e'.val = e.val + 1 → Chain a q mv n e w → (e'.val, w, k) ∈ mv →
      Chain a q mv n e' k

section Read
variable {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} {a : Arena}
  {q : certcheck_mach.path_check.P}

/-- A term's word from `wexpand` represents it where its epoch opened, if the word is remembered. -/
theorem expands_sound {ep n : U32} {w : Nat} {x : FullVal} (h : EpochWords H S f V a q ep)
    (small : a.nodes.val.length ≤ 4294967295) (nov : a.overflow = false) (wf : ArenaWF a) (lin : LitsIn S a)
    (src : SrcFreshNone V) (hx : Expands a q ep n w) (hs : (H.word ep.val w).isSome)
    (hd : denote (absArena a) V n.val = some x) (term : valLane x = .Term) : H.Lo ep.val w x := by
  obtain ⟨now, alv, ar0, ar1, work, work1, wn, hnow, halv, run, ne, rfl, pre, ovf⟩ := hx
  obtain ⟨Ew, ρ, pv, hep, vs, es, al, lts, ⟨view, -⟩, words⟩ := h
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
  have nov1 : ar1.overflow = false := by
    cases ho : ar1.overflow with
    | false => rfl
    | true => exact absurd (nov.symm.trans (ovf ho)) Bool.false_ne_true
  have side := wexpandSideAt_of (f := f) (lits := now) pv small nov es lin src hep
    (fun p hp => (lts now hnow p hp).2.2.2) (alloc.vec.Vec.deref alv)
  have live : LiveVals Ew a n := liveVals_of_alive small run ne
    ⟨pre, ovf⟩ fun u hu =>
    (al alv halv u (by rwa [BeamcProofs.Ssa.deref_val] at hu)).1
  have r := wexpandSoundThm f V Ew ρ a now (alloc.vec.Vec.deref alv) ep nov pv hep vs
    (fun p hp => (lts now hnow p hp).1) wf side ar0 n work wn ar1 work1 run ne pre nov1 live x hd
  rw [term, (words _ b hb).2, view] at r
  exact ⟨b, hb, r⟩

/-- **Every word the record leads to represents the term**, where its epoch opened, if the word is remembered: at an
entry's old word always (`EntryOK`). -/
theorem chain_sound {mv : List Entry} {cur : Nat} (cl : ClosedOK H mv cur)
    (eps : ∀ ep : U32, ep.val ≤ cur → EpochWords H S f V a q ep)
    (small : a.nodes.val.length ≤ 4294967295) (nov : a.overflow = false) (wf : ArenaWF a) (lin : LitsIn S a)
    (src : SrcFreshNone V) {n : U32} {x : FullVal} (hd : denote (absArena a) V n.val = some x)
    (term : valLane x = .Term) {e : U32} {w : Nat} (h : Chain a q mv n e w) (le : e.val ≤ cur)
    (hs : (H.word e.val w).isSome) : H.Lo e.val w x := by
  induction h with
  | word hx => exact expands_sound (eps _ le) small nov wf lin src hx hs hd term
  | @moved e e' w k he h hm ih =>
    obtain ⟨-, -, s, f⟩ := cl _ hm
    simp only [he, Nat.add_sub_cancel] at s f
    obtain ⟨b, hb, r⟩ := ih (by omega) s
    obtain ⟨_, _, -, -, -, -, -, -, ⟨-, lohi⟩, -⟩ := eps e (by omega)
    rw [he]
    exact f x ⟨b, hb, r.mono lohi⟩

/-- **The same in the current epoch**: the entry's name is pinned, so every coherent valuation of the walk gives it a
word that represents the term in the epoch's view. -/
theorem chain_now {mv : List Entry} {cur : Nat} {npin : Nat → Option (BitVec 64)} {v : HeapView}
    (h : MovedOK H mv (cur + 1) npin v) (lohi : (H.lo cur).Le (H.hi cur)) {w k : Nat} {x : FullVal}
    (hm : (cur + 1, w, k) ∈ mv) (old : (H.word cur w).isSome → H.Lo cur w x) {m : Nat} {ρ : Nat → BitVec 64}
    (pn : Pinned npin m ρ) : k < m ∧ FullRepr v (ρ k) x := by
  rcases h _ hm with ⟨lt, -⟩ | ⟨-, -, b, b0, h1, h2, h3⟩
  · exact absurd lt (lt_irrefl _)
  simp only [Nat.add_sub_cancel] at h2 h3
  obtain ⟨b1, hb1, r⟩ := old (by rw [h2]; rfl)
  rw [h2] at hb1
  cases hb1
  obtain ⟨l, e⟩ := pn _ _ h1
  exact ⟨l, e ▸ h3 x (r.mono lohi)⟩

end Read

end BeamcProofs.CertCheck.Moved

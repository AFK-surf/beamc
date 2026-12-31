import BeamcProofs.RouteB.Checker.WordRule
import BeamcProofs.RouteB.Checker.ViewMem
import BeamcProofs.RouteB.E2.TermCmpCarry
import BeamcProofs.CertCheck.Tactics
import BeamcProofs.CertCheck.LoopSamples

/-!
# What an epoch's valuation must carry for the word rules (B3; EVENT-STEP)

A src decision may name a target literal of an earlier epoch. `RuleSound` then needs, at that
epoch's valuation, `Side` (`Wexpand.WexpandSideAt`) and the liveness of the epoch's alive leaves.
`Side` speaks of every node of one arena, so it does not survive the src walk's growth. The run
invariant carries what it follows from instead, facts that do survive:

* `EnvSide S V E`: about the environment alone;
* `AliveLive a q ep E`: the leaves `alive_at q ep` names are live old nodes;
* `LitFlag A ρ l`, for each recorded literal: a flags condition over an addition is that
  addition's condition.

`SideOf.lean` derives `WexpandSideAt` from them, at any arena, for any literals with `LitFlag`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Cut.Word

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal optWord)

/-- **LIT-NONIMM of the epoch's environment**: every linked literal (`S`) has a word, and it is no
immediate (a literal-pool address is a list or boxed pointer). -/
def LitPtr (S : Nat → Prop) (E : WEnv) : Prop :=
  ∀ n, S n → ∃ w, E.literal n = some w ∧ w &&& 3#64 ≠ 3#64

theorem LitPtr.keep {S : Nat → Prop} {E E' : WEnv} (h : LitPtr S E)
    (hl : ∀ n w, E.literal n = some w → E'.literal n = some w) : LitPtr S E' := fun n hs =>
  let ⟨w, hw, ne⟩ := h n hs
  ⟨w, hl n w hw, ne⟩

/-- **The environment's side facts**: the epoch's entry memory holds the view's stable words
(`ViewMem`), the word of every linked literal (`S n`) represents the literal's value, and the
comparison has the runtime row's contract in the view (`CmpLaw`, at the names of `V`). `S` is the
set of literals the image has an address for (`(X.litAddr n).isSome` at the composition): a literal
no `LeaSym` names has none, and its environment word means nothing. -/
structure EnvSide (S : Nat → Prop) (V : BeamcProofs.SsaSym.Env) (E : WEnv) : Prop where
  view : ViewMem E
  lit : ∀ n v, S n → V.literal n = some v →
    ∃ w, E.literal n = some w ∧ BeamcProofs.Sim.LaneRepr E.view (BeamcProofs.SsaSym.valLane v) w v
  ptr : LitPtr S E
  cmp : BeamcProofs.RouteB.E2.TermCmp.CmpLaw V.names E

/-- `EnvSide` reads only the view, the epoch, its memory, the comparison and the known literal words. -/
theorem EnvSide.keep {S : Nat → Prop} {V : BeamcProofs.SsaSym.Env} {E E' : WEnv}
    (h : EnvSide S V E) (hv : E'.view = E.view) (he : E'.epoch = E.epoch) (hm : E'.memAt = E.memAt)
    (hc : E'.termCmpWord = E.termCmpWord)
    (hl : ∀ n w, E.literal n = some w → E'.literal n = some w) : EnvSide S V E' where
  view := viewMem_keep h.view hv he hm
  lit n v hs hn := by
    obtain ⟨w, hw, r⟩ := h.lit n v hs hn
    exact ⟨w, hl n w hw, by rw [hv]; exact r⟩
  ptr := h.ptr.keep hl
  cmp := fun x M wa wb => by rw [hv, hc]; exact h.cmp x M wa wb

/-- **Epoch `y` is not separated from `e` by a collection**: none of the recorded collection epochs lies in
`(y, e]`. -/
def NoGc (gcs : List Std.U32) (y e : Nat) : Prop := y ≤ e ∧ ∀ g ∈ gcs, g.val ≤ y ∨ e < g.val

/-- A longer record has fewer such pairs. -/
theorem NoGc.sub {gcs gcs' : List Std.U32} {y e : Nat} (hs : ∀ g ∈ gcs, g ∈ gcs') (h : NoGc gcs' y e) :
    NoGc gcs y e := ⟨h.1, fun g hg => h.2 g (hs g hg)⟩

/-- **`gc_floor` is at or after every collection up to `ep`.** -/
theorem gc_floor_le {gcs : Slice Std.U32} {ep floor : Std.U32}
    (h : certcheck_mach.path_check.gc_floor gcs ep = ok floor) :
    ∀ g ∈ gcs.val, g.val ≤ ep.val → g.val ≤ floor.val := by
  unfold certcheck_mach.path_check.gc_floor certcheck_mach.path_check.gc_floor_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : Std.U32 × Std.Usize => ∀ (j : Nat) (hj : j < gcs.val.length), j < x.2.val →
      gcs.val[j].val ≤ ep.val → gcs.val[j].val ≤ x.1.val)
    (fun y => ∀ g ∈ gcs.val, g.val ≤ ep.val → g.val ≤ y.val) ?_ ?_ _ _ (fun j _ h0 => by simp at h0) h
  · rintro ⟨f, i⟩ x' hI hb
    unfold certcheck_mach.path_check.gc_floor_loop.body at hb
    dsimp only at hb hI
    rw [ite_eq_iff] at hb
    rcases hb with ⟨-, hb⟩ | ⟨-, hb⟩
    · peel_bind hb as i2 with hx
      peel_bind hb as f1 with hf
      peel_bind hb as i3 with h3
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      obtain ⟨hlt, hget⟩ := BeamcProofs.CertCheck.Samples.sidx_ok hx
      have hi3 : i3.val = i.val + 1 := by
        have := UScalar.add_equiv i 1#usize; rw [h3] at this; simp at this; omega
      have hf1 : f.val ≤ f1.val ∧ (i2.val ≤ ep.val → i2.val ≤ f1.val) := by
        split at hf
        · split at hf
          · rename_i hgt
            obtain rfl := Result.ok_injective hf
            have : f.val < i2.val := hgt
            exact ⟨by omega, fun _ => le_rfl⟩
          · rename_i hgt
            obtain rfl := Result.ok_injective hf
            have : ¬ f.val < i2.val := hgt
            exact ⟨le_rfl, fun _ => by omega⟩
        · rename_i hle
          obtain rfl := Result.ok_injective hf
          exact ⟨le_rfl, fun h => absurd h hle⟩
      intro j hj hji hle
      simp only at hji ⊢
      rcases Nat.lt_or_eq_of_le (show j ≤ i.val by omega) with hl | rfl
      · exact (hI j hj hl hle).trans hf1.1
      · rw [← hget] at hle ⊢
        exact hf1.2 hle
    · simp at hb
  · rintro ⟨f, i⟩ y hI hb
    unfold certcheck_mach.path_check.gc_floor_loop.body at hb
    dsimp only at hb hI
    rw [ite_eq_iff] at hb
    rcases hb with ⟨-, hb⟩ | ⟨hn, hb⟩
    · peel_bind hb
      peel_bind hb
      peel_bind hb
      simp at hb
    · have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      intro g hg hle
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
      have hn' : ¬ i.val < gcs.val.length := by simpa [Slice.len] using hn
      exact hI j hj (by omega) hle

/-- The epochs from the floor on are not separated from `ep` by a collection. -/
theorem noGc_of_floor {q : certcheck_mach.path_check.P} {ep floor y : Std.U32}
    (h : certcheck_mach.path_check.gc_floor (alloc.vec.Vec.deref q.gc_epochs) ep = ok floor)
    (h1 : floor.val ≤ y.val) (h2 : y.val ≤ ep.val) : NoGc q.gc_epochs.val y.val ep.val :=
  ⟨h2, fun g hg => (Nat.lt_or_ge ep.val g.val).symm.imp
    (fun hl => (gc_floor_le h g (by rw [BeamcProofs.Ssa.deref_val]; exact hg) hl).trans h1) id⟩

/-- **The memories since the last collection hold the view**: a comparison's call opens an epoch and moves no
term, so every epoch back to the last collection opened with the view, and its entry memory has the view's
stable words. A non-collecting barrier's result may be a new term, which the view grows by: it ends the
span like a collection (`gc_epochs` records every barrier). -/
def SpanMem (mem : BeamcProofs.SsaSym.W.Openings) (gcs : List Std.U32) (e : Nat)
    (v : BeamcProofs.Sim.HeapView) : Prop :=
  ∀ y, NoGc gcs y e → mem.view y = v ∧ ∃ m, mem y = some m ∧
    ∀ a x, v.stable a = some x → BeamcProofs.Sim.Memory.words m a = some x

/-- The span of an epoch no earlier one reaches: its own memory. -/
theorem SpanMem.here {mem : BeamcProofs.SsaSym.W.Openings} {gcs : List Std.U32} {e : Nat}
    {v : BeamcProofs.Sim.HeapView} (one : ∀ y, NoGc gcs y e → y = e)
    (h : mem.view e = v ∧ ∃ m, mem e = some m ∧ ∀ a x, v.stable a = some x → BeamcProofs.Sim.Memory.words m a = some x) :
    SpanMem mem gcs e v := fun y hy => by rw [one y hy]; exact h

/-- **Where a collection opens the epoch**, the span is that epoch. -/
theorem SpanMem.gc {mem : BeamcProofs.SsaSym.W.Openings} {gcs : List Std.U32} {g : Std.U32}
    {v : BeamcProofs.Sim.HeapView} (hg : g ∈ gcs)
    (h : mem.view g.val = v ∧ ∃ m, mem g.val = some m ∧ ∀ a x, v.stable a = some x → BeamcProofs.Sim.Memory.words m a = some x) :
    SpanMem mem gcs g.val v := .here (fun y hy => by have := hy.1; have := hy.2 g hg; omega) h

/-- **Where a call that moves nothing opens the epoch**, the span goes on. -/
theorem SpanMem.next {mem : BeamcProofs.SsaSym.W.Openings} {gcs gcs' : List Std.U32} {e e' : Nat}
    {v : BeamcProofs.Sim.HeapView} (h : SpanMem mem gcs e v) (hs : ∀ g ∈ gcs, g ∈ gcs') (he : e + 1 = e')
    (hn : mem.view e' = v ∧ ∃ m, mem e' = some m ∧ ∀ a x, v.stable a = some x → BeamcProofs.Sim.Memory.words m a = some x) :
    SpanMem mem gcs' e' v := fun y hy => by
  rcases Nat.lt_or_eq_of_le hy.1 with hl | rfl
  · refine h y ⟨by omega, fun g hg => ?_⟩
    have := hy.2 g (hs g hg)
    omega
  · exact hn

/-- **The environment's side facts, with the memories since the last collection** (`gcs`: the record's
`gc_epochs`). -/
structure EnvSpan (S : Nat → Prop) (V : BeamcProofs.SsaSym.Env) (gcs : List Std.U32) (E : WEnv) : Prop
    extends EnvSide S V E where
  span : SpanMem E.memAt gcs E.epoch E.view

theorem EnvSpan.keep {S : Nat → Prop} {V : BeamcProofs.SsaSym.Env} {gcs : List Std.U32} {E E' : WEnv}
    (h : EnvSpan S V gcs E) (hv : E'.view = E.view) (he : E'.epoch = E.epoch) (hm : E'.memAt = E.memAt)
    (hc : E'.termCmpWord = E.termCmpWord)
    (hl : ∀ n w, E.literal n = some w → E'.literal n = some w) : EnvSpan S V gcs E' where
  toEnvSide := h.toEnvSide.keep hv he hm hc hl
  span := by rw [hv, he, hm]; exact h.span

theorem EnvSpan.sub {S : Nat → Prop} {V : BeamcProofs.SsaSym.Env} {gcs gcs' : List Std.U32} {E : WEnv}
    (hs : ∀ g ∈ gcs, g ∈ gcs') (h : EnvSpan S V gcs E) : EnvSpan S V gcs' E where
  toEnvSide := h.toEnvSide
  span := fun y hy => h.span y (hy.sub hs)

/-- The side facts at an earlier epoch of the span. -/
theorem EnvSpan.at_ {S : Nat → Prop} {V : BeamcProofs.SsaSym.Env} {gcs : List Std.U32} {E : WEnv}
    (h : EnvSpan S V gcs E) {y : Nat} (hy : NoGc gcs y E.epoch) : EnvSide S V { E with epoch := y } where
  view := (h.span y hy).2
  lit := h.lit
  ptr := h.ptr
  cmp := h.cmp

/-- **The epochs from the floor on opened with the view.** -/
theorem EnvSpan.view_of_floor {S : Nat → Prop} {V : BeamcProofs.SsaSym.Env} {E : WEnv}
    {q : certcheck_mach.path_check.P} {ep floor : Std.U32} (h : EnvSpan S V q.gc_epochs.val E)
    (hep : E.epoch = ep.val)
    (hf : certcheck_mach.path_check.gc_floor (alloc.vec.Vec.deref q.gc_epochs) ep = ok floor) :
    ∀ e, floor.val ≤ e → e ≤ ep.val → E.memAt.view e = E.view := fun e h1 h2 =>
  (h.span e (by
    rw [hep]
    exact ⟨h2, fun g hg => (Nat.lt_or_ge ep.val g.val).symm.imp
      (fun hl => (gc_floor_le hf g (by rw [BeamcProofs.Ssa.deref_val]; exact hg) hl).trans h1) id⟩)).1

/-- **`lit_ep_of` reads the log.** -/
theorem _root_.BeamcProofs.CertCheck.WalkRecord.lit_ep_mem {q : certcheck_mach.path_check.P} {step : Std.U32} {lit : Std.U32} {pol : Bool}
    {ep : Std.U32} (h : certcheck_mach.path_check.lit_ep_of q step = ok (some (lit, pol, ep))) :
    (step, lit, pol, ep) ∈ q.lit_at.val := by
  unfold certcheck_mach.path_check.lit_ep_of certcheck_mach.path_check.lit_ep_of_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : Option (Std.U32 × Bool × Std.U32) × Std.Usize =>
      ∀ r, x.1 = some r → (step, r) ∈ q.lit_at.val)
    (fun y => ∀ r, y = some r → (step, r) ∈ q.lit_at.val) ?_ ?_ _ _ (by simp) h _ rfl
  · rintro ⟨w, i⟩ x' hI hb
    unfold certcheck_mach.path_check.lit_ep_of_loop.body at hb
    dsimp only at hb hI
    rw [ite_eq_iff] at hb
    rcases hb with ⟨-, hb⟩ | ⟨-, hb⟩
    · peel_bind hb as ⟨i2, i3, b, i4⟩ with hx
      change (Std.bind _ _) = _ at hb
      peel_bind hb as o with h3
      peel_bind hb as i5
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      obtain ⟨hlt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
      intro r hr
      simp only at hr
      by_cases hh : i2 = step
      · rw [ite_eq_left hh] at h3
        rw [← Result.ok_injective h3] at hr
        cases hr
        rw [← hh, hget]
        exact List.getElem_mem hlt
      · rw [ite_eq_right hh] at h3
        rw [← Result.ok_injective h3] at hr
        exact hI r hr
    · simp at hb
  · rintro ⟨w, i⟩ y hI hb
    unfold certcheck_mach.path_check.lit_ep_of_loop.body at hb
    dsimp only at hb hI
    rw [ite_eq_iff] at hb
    rcases hb with ⟨-, hb⟩ | ⟨-, hb⟩
    · peel_bind hb as ⟨i2, i3, b, i4⟩
      change (Std.bind _ _) = _ at hb
      peel_bind hb
      peel_bind hb
      simp at hb
    · have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact hI

/-- **`AliveLive`** (WORD-ALIVE): every leaf alive in epoch `ep` of the walk record `q` is a node of
`a`, live in `E`. -/
def AliveLive (a : BeamcCore.Opt.ssa_sym.sym.Arena) (q : certcheck_mach.path_check.P) (ep : Std.U32)
    (E : WEnv) : Prop :=
  ∀ alv, certcheck_mach.path_check.alive_at q ep = ok alv →
    ∀ u ∈ alv.val, E.live u.val ∧ u.val < a.nodes.val.length

/-- `alive_at` reads the record only through `alive`. -/
theorem alive_at_congr {q q' : certcheck_mach.path_check.P} (h : q'.alive = q.alive) (ep : Std.U32) :
    certcheck_mach.path_check.alive_at q' ep = certcheck_mach.path_check.alive_at q ep := by
  simp only [certcheck_mach.path_check.alive_at, certcheck_mach.path_check.alive_at_loop,
    certcheck_mach.path_check.alive_at_loop.body, h]

theorem AliveLive.record {a : BeamcCore.Opt.ssa_sym.sym.Arena} {q q' : certcheck_mach.path_check.P}
    {ep : Std.U32} {E : WEnv} (ha : q'.alive = q.alive) (h : AliveLive a q ep E) :
    AliveLive a q' ep E := fun alv e => h alv (by rw [← alive_at_congr ha]; exact e)

/-- The environments the growth lemmas build keep the old live nodes live. -/
theorem AliveLive.grow {a a' : BeamcCore.Opt.ssa_sym.sym.Arena} {q : certcheck_mach.path_check.P}
    {ep : Std.U32} {E E' : WEnv} (len : a.nodes.val.length ≤ a'.nodes.val.length)
    (live : ∀ i, E.live i → i < a.nodes.val.length → E'.live i) (h : AliveLive a q ep E) :
    AliveLive a' q ep E' := fun alv e u hu =>
  ⟨live _ (h alv e u hu).1 (h alv e u hu).2, Nat.lt_of_lt_of_le (h alv e u hu).2 len⟩

/-- **A recorded literal that is a flags condition over an addition or multiplication says that
operation's condition** (`OPQ_FLAGS_COND`; `PathVal` leaves the reserved code free, `FlagsVal` fixes it). -/
def LitFlag (A : WArena) (ρ : Nat → BitVec 64) (l : Nat) : Prop :=
  (∀ (k ci fl p q : Std.U32) (c : Std.U64) (cond : beamc_core.mach.Cond),
    A[l]? = some (.Opaque k ci fl) → k.val = 61862 → A[u ci]? = some (.Imm c) → c.val ≤ 11 →
    condOfCode c.val = some cond → A[u fl]? = some (.Add p q) →
    ρ l = optWord ((BeamcProofs.Sim.FlagSrc.add (ρ (u p)) (ρ (u q))).condition cond)) ∧
  (∀ (k ci fl p q : Std.U32) (c : Std.U64) (cond : beamc_core.mach.Cond),
    A[l]? = some (.Opaque k ci fl) → k.val = 61862 → A[u ci]? = some (.Imm c) → c.val = 12 →
    condOfCode c.val = some cond → A[u fl]? = some (.Mul p q) →
    ρ l = optWord ((BeamcProofs.Sim.FlagSrc.mul (BeamcProofs.Sim.mulOverflow64 (ρ (u p)) (ρ (u q)))).condition cond))

/-- From the walk's flags valuation (`Coh.fv`), for every node. -/
theorem litFlag_of_flagsVal {A : WArena} {ρ : Nat → BitVec 64}
    {φ : Nat → BeamcProofs.RouteB.Checker.MachInv.FlagState}
    (h : BeamcProofs.RouteB.Checker.MachInv.FlagsVal A ρ φ) (l : Nat) : LitFlag A ρ l := by
  refine ⟨fun k ci fl p q c cond hl hk hci h11 hcc hfl => ?_,
    fun k ci fl p q c cond hl hk hci h12 hcc hfl => ?_⟩
  · rw [h.cond l k ci fl c cond hl hk hci (Nat.le_trans h11 (by decide)) hcc, h.add _ p q hfl]
    rfl
  · rw [h.cond l k ci fl c cond hl hk hci (by omega) hcc, h.mul _ p q hfl]
    rfl

/-- **`LitFlag` of an old node survives growth**: its children, and theirs, are old nodes, whose
words the longer valuation keeps. -/
theorem LitFlag.grow {A A' : WArena} {ρ ρ' : Nat → BitVec 64} {l : Nat} (pre : A <+: A')
    (bd : A'.length ≤ 4294967295)
    (kids : ∀ (x : Nat) (w : WNode), A'[x]? = some w →
      ∀ k ∈ BeamcProofs.CertCheck.EvalStable.kidsW w, k ≠ ssa_sym.sym.NONE → k.val < x)
    (hold : ∀ x, x < A.length ∨ A'.length ≤ x → ρ' x = ρ x) (hl : l < A.length)
    (h : LitFlag A ρ l) : LitFlag A' ρ' l := by
  have none_v : (ssa_sym.sym.NONE : Std.U32).val = 4294967295 := BeamcProofs.CertCheck.Coh.none_val
  have old : ∀ {i : Nat}, i < A.length → A'[i]? = A[i]? := by
    intro i hi; obtain ⟨t, rfl⟩ := pre; exact List.getElem?_append_left hi
  -- a child of a node below the old length: an old node, or `NONE`, which names none
  have kid : ∀ {x : Nat} {w : WNode} {k : Std.U32}, A'[x]? = some w → x < A.length →
      k ∈ BeamcProofs.CertCheck.EvalStable.kidsW w → u k < A.length ∨ A'.length ≤ u k := by
    intro x w k hx xl hk
    by_cases hn : k = ssa_sym.sym.NONE
    · right; subst hn; simp only [u, none_v]; exact bd
    · left; exact Nat.lt_trans (kids x w hx k hk hn) xl
  have old_of : ∀ {k : Std.U32} {w : WNode}, A'[u k]? = some w →
      (u k < A.length ∨ A'.length ≤ u k) → u k < A.length := by
    intro k w hw h
    rcases h with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hw; cases hw
  refine ⟨fun k ci fl p q c cond hn hk hci h11 hcc hfl => ?_,
    fun k ci fl p q c cond hn hk hci h12 hcc hfl => ?_⟩
  · have cil := old_of hci (kid hn hl (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]))
    have fll := old_of hfl (kid hn hl (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]))
    have hp := hold _ (kid hfl fll (k := p) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]))
    have hq := hold _ (kid hfl fll (k := q) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]))
    rw [hold l (.inl hl), hp, hq]
    rw [old hl] at hn; rw [old cil] at hci; rw [old fll] at hfl
    exact h.1 k ci fl p q c cond hn hk hci h11 hcc hfl
  · have cil := old_of hci (kid hn hl (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]))
    have fll := old_of hfl (kid hn hl (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]))
    have hp := hold _ (kid hfl fll (k := p) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]))
    have hq := hold _ (kid hfl fll (k := q) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]))
    rw [hold l (.inl hl), hp, hq]
    rw [old hl] at hn; rw [old cil] at hci; rw [old fll] at hfl
    exact h.2 k ci fl p q c cond hn hk hci h12 hcc hfl

end BeamcProofs.RouteB.Cut.Word

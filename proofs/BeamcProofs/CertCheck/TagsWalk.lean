import BeamcProofs.CertCheck.StartGrows
import BeamcProofs.CertCheck.LiveStep
import BeamcProofs.CertCheck.FactDefs
import BeamcProofs.CertCheck.FinishBarrier

/-!
# A tag fact names a node of the arena, along the target walk (TAGS-BELOW; BAR-RES-REPR's zone clause, LV)

`MState.tags` starts empty (`startRun_facts`, as `MState.sizes`). Only a branch adds to it, for a node its condition reaches
(`LiveWalk.branchFacts_tags`), and in a well formed arena a reached node is no later than the condition. A
collection drops entries; every other move keeps them. So at every state of an accepted path's walk each tag
fact names a node the arena has (`tagsBelow_tgtAt`): a node a barrier then adds has none.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.TagsWalk

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Region
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.YoungBelowHeap0 (newEpoch_shape)
open BeamcProofs.CertCheck.FactDefs (FactsKept)

/-- The record of closed epochs stays (only a collection adds to it: `MovedRec`). -/
abbrev RecEq (st st' : MState) : Prop := st'.moved = st.moved ∧ st'.past = st.past

/-- The two fact tables stay, and the record of closed epochs. -/
abbrev FactsEq (st st' : MState) : Prop := (st'.tags = st.tags ∧ st'.sizes = st.sizes) ∧ RecEq st st'

theorem FactsEq.refl (st : MState) : FactsEq st st := ⟨⟨rfl, rfl⟩, rfl, rfl⟩

theorem FactsEq.trans {a b c : MState} (h1 : FactsEq a b) (h2 : FactsEq b c) : FactsEq a c :=
  ⟨⟨h2.1.1.trans h1.1.1, h2.1.2.trans h1.1.2⟩, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- Every tag fact of `st` names a node of `ar`. -/
def TagsBelow (ar : Arena) (st : MState) : Prop := ∀ e ∈ st.tags.val, e.1.val < ar.nodes.val.length

/-- Every tag fact of `st'` is one of `st` or, `ar'` well formed, names a node of `ar'`. -/
def TagsFrom (ar' : Arena) (st st' : MState) : Prop :=
  ∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ (Arena.WF (wArena ar') → e.1.val < ar'.nodes.val.length)

theorem TagsFrom.of_sub {ar' : Arena} {st st' : MState} (h : ∀ e ∈ st'.tags.val, e ∈ st.tags.val) :
    TagsFrom ar' st st' := fun e he => .inl (h e he)

theorem TagsFrom.of_eq {ar' : Arena} {st st' : MState} (h : st'.tags = st.tags) : TagsFrom ar' st st' :=
  .of_sub fun e he => by rw [← h]; exact he

theorem TagsBelow.next {ar ar' : Arena} {st st' : MState} (h : TagsBelow ar st) (t : TagsFrom ar' st st')
    (pre : ar.nodes.val <+: ar'.nodes.val) (wf : Arena.WF (wArena ar')) : TagsBelow ar' st' := by
  intro e he
  rcases t e he with h1 | h1
  · exact lt_of_lt_of_le (h e h1) pre.length_le
  · exact h1 wf

/-- In a well formed arena a node reaches no later node. -/
theorem reaches_le {A : WArena} (wf : Arena.WF A) {x y : Nat} (h : Reaches A x y) : y ≤ x := by
  induction h with
  | refl => exact le_refl _
  | tail _ k ih => exact le_trans (le_of_lt (BeamcProofs.CertCheck.LiveStep.Kid.lt wf k)) ih

/-- A branch's new tag facts, over a state with `st`'s. -/
theorem branch_tagsFrom {ar1 ar2 : Arena} {st st1 st2 : MState} {c : U32} {taken : Bool}
    (e1 : st1.tags = st.tags) (hb : certcheck_mach.branch_facts ar1 st1 c taken = ok (ar2, st2)) :
    TagsFrom ar2 st st2 := by
  obtain ⟨rfl, -, -, -, -, -, ht⟩ := BeamcProofs.CertCheck.LiveWalk.branchFacts_tags hb
  have hc : c.val < ar2.nodes.val.length := by
    unfold certcheck_mach.branch_facts at hb
    obtain ⟨n, hn, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
    exact (List.getElem?_eq_some_iff.mp (BeamcProofs.CertCheck.ArenaFacts.get_ok hn)).1
  intro e he
  rcases ht e he with h | h
  · exact .inl (e1 ▸ h)
  · exact .inr fun wf => lt_of_le_of_lt (reaches_le wf h) hc

theorem step_tags {a b : Arena × MState} (h : Step a b) : b.2.tags = a.2.tags :=
  h.2.2.2.2.2.2.2.2.1

theorem step_facts {a b : Arena × MState} (h : Step a b) : FactsEq a.2 b.2 :=
  ⟨⟨step_tags h, h.2.2.2.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- `reg_set` changes only the register table. -/
theorem regSet_facts {st st' : MState} {r x : U32} (h : certcheck_mach.reg_set st r x = ok st') :
    FactsEq st st' := by
  unfold certcheck_mach.reg_set at h
  obtain ⟨i, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · obtain ⟨⟨k, v⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if k = r then _ else _) = _ at h
    split at h
    · obtain ⟨⟨⟨k3, _⟩, back⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      rw [← Result.ok_injective h]; exact .refl _
    · obtain ⟨w, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      rw [← Result.ok_injective h]; exact .refl _
  · obtain ⟨w, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rw [← Result.ok_injective h]; exact .refl _

theorem regSet_tags {st st' : MState} {r x : U32} (h : certcheck_mach.reg_set st r x = ok st') :
    st'.tags = st.tags := (regSet_facts h).1.1

/-- `new_epoch` keeps the facts. -/
theorem newEpoch_facts {st st' : MState} (h : certcheck_mach.new_epoch st = ok st') :
    FactsEq st st' := by
  unfold certcheck_mach.new_epoch at h
  peel_bind h
  peel_bind h
  ok_inj h
  rw [← h]
  exact .refl _

/-- Loop 1 of `apply_writes` keeps the facts. -/
theorem loop1_facts {st1 st2 : MState} {ws : Slice SegWrite} {vals addrs : alloc.vec.Vec U32}
    {ok1 : Bool} (h : certcheck_mach.apply_writes_loop1 st1 ws vals addrs ok1 0#usize = ok st2) :
    FactsEq st1 st2 := by
  unfold certcheck_mach.apply_writes_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : MState × Usize => FactsEq st1 x.1)
    (fun st => FactsEq st1 st) ?cont ?done _ _ (.refl _) h
  case done =>
    rintro ⟨st, i⟩ y hinv hb
    unfold certcheck_mach.apply_writes_loop1.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        ok_inj hb
      · ok_inj hb; subst hb; exact hinv
    · ok_inj hb; subst hb; exact hinv
  case cont =>
    rintro ⟨st, i⟩ x' hinv hb
    unfold certcheck_mach.apply_writes_loop1.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · obtain ⟨w, -, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        clear hb
        obtain ⟨st3, hst3, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
        obtain ⟨i2, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        ok_inj hb
        subst hb
        refine FactsEq.trans hinv ?_
        cases hloc : w.loc with
        | Reg rr =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨x, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          exact regSet_facts hst3
        | Mem an wd =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨_, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          obtain ⟨_, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          obtain ⟨m, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          ok_inj hst3
          subst hst3
          exact .refl _
        | Flags =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨_, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          ok_inj hst3
          subst hst3
          exact .refl _
      · ok_inj hb
    · ok_inj hb

/-- `apply_writes` keeps the facts. -/
theorem applyWrites_facts (R : BeamcProofs.SsaSym.W.Reads) {ar ar' : Arena} {st st' : MState}
    {ws : Slice SegWrite} {b : Bool} (h : certcheck_mach.apply_writes ar st ws = ok (b, ar', st')) :
    FactsEq st st' := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨st2, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, -, rfl⟩ := e
  have e1 : FactsEq st st1 :=
    step_facts (a := (ar, st)) (b := (ar1, st1)) (BeamcProofs.CertCheck.ApplyWrites.loop0_sstep R h0).1
  exact e1.trans (loop1_facts h1)

/-- Every tag/size fact of `st'` is one of `st` or was carried by `carry_known_moved` onto a moved target. -/
abbrev FactsKeptOrMoved (st st' : MState) : Prop :=
  (∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ ∃ ep' w, (ep', w, e.1) ∈ st'.moved.val) ∧
  (∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨ ∃ ep' w, (ep', w, e.1) ∈ st'.moved.val)

/-- An accepted collection only drops facts, or carries known ones onto moved targets. -/
theorem applyGc_facts (R : BeamcProofs.SsaSym.W.Reads) {ar arF : Arena} {st stF : MState}
    {roots kept : Slice opt_verify.seg.Loc} {room : U32} {en : Bool}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF)) :
    (∀ e ∈ stF.tags.val, e ∈ st.tags.val ∨ ∃ ep' w, (ep', w, e.1) ∈ stF.moved.val) ∧
    (∀ e ∈ stF.sizes.val, e ∈ st.sizes.val ∨ ∃ ep' w, (ep', w, e.1) ∈ stF.moved.val) := by
  obtain ⟨saved, ar1, st1, ar2, st2, sv, carry, v, ep, er, T, G, Z, Mv, Pa, -, -, hst2, -, ch, -, -, -, -,
    -, -, hG, -, hZ, -, -, hfin⟩ :=
    BeamcProofs.CertCheck.ApplyGcSpec.apply_gc_spec (lits := ⟨alloc.vec.Vec.new _⟩) R h
  have eh1 : FactsEq st st1 := step_facts (a := (ar, st)) (b := (ar1, st1)) ch.1
  have sub : (∀ e ∈ st2.tags.val, e ∈ st.tags.val ∨ ∃ ep' w, (ep', w, e.1) ∈ st2.moved.val) ∧
      (∀ e ∈ st2.sizes.val, e ∈ st.sizes.val ∨ ∃ ep' w, (ep', w, e.1) ∈ st2.moved.val) := by
    subst hst2
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rcases hG e he with ⟨h1, _⟩ | ⟨ep', w, _, _, hm, _, _⟩
      · exact .inl (by rw [← eh1.1.1]; exact h1)
      · exact .inr ⟨ep', w, hm⟩
    · rcases hZ e he with ⟨h1, _⟩ | ⟨ep', w, _, _, hm, _, _⟩
      · exact .inl (by rw [← eh1.1.2]; exact h1)
      · exact .inr ⟨ep', w, hm⟩
  rcases hfin with ⟨rfl, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
  · exact sub
  · have e4 : FactsEq st2 st4 := step_facts (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1
    exact ⟨fun e he => by
        rw [e4.2.1]; exact sub.1 e (by rw [← e4.1.1]; exact he),
      fun e he => by
        rw [e4.2.1]; exact sub.2 e (by rw [← e4.1.2]; exact he)⟩

/-- `finish_barrier`'s write loop keeps the facts. -/
theorem finishBarrierLoop2_facts {ws : alloc.vec.Vec opt_verify.seg.Write}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState} {ok1 : Bool}
    {j : Std.Usize}
    (h : certcheck_mach.finish_barrier_loop2 ar st ws ok1 j = ok (ar', st')) :
    FactsEq st st' := by
  unfold certcheck_mach.finish_barrier_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => FactsEq st x.2.1)
    (fun y => FactsEq st y.2) ?_ ?_ _ _ (.refl _) h
  · rintro ⟨a, s, k⟩ x' hp step
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · peel_bind step as w
        peel_bind step as ⟨a1, v⟩
        change (Std.bind _ _) = _ at step
        peel_bind step as s1 with hm
        peel_bind step as j1
        ok_inj step; subst step
        have g : FactsEq s s1 := by
          split at hm
          · exact regSet_facts hm
          · ok_inj hm; subst hm
            exact .refl _
          · ok_inj hm; subst hm
            exact .refl _
        exact FactsEq.trans hp g
      · simp at step
    · simp at step
  · rintro ⟨a, s, k⟩ y hp step
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · peel_bind step
        peel_bind step
        change (Std.bind _ _) = _ at step
        peel_bind step
        peel_bind step
        simp at step
      · ok_inj step; subst step; exact hp
    · ok_inj step; subst step; exact hp

/-- A barrier's collection step (`barrier_gc_step`, `gc_boundary` or none) keeps or drops the facts,
or carries known ones onto moved targets. -/
theorem barrierGcStep_facts (R : BeamcProofs.SsaSym.W.Reads) {ar ar1 : Arena} {st st1 : MState}
    {kind : opt_verify.seg.StepKind} {ws : Slice opt_verify.seg.Write} {o}
    (hbg : certcheck_mach.barrier_gc_step ar st kind ws = ok (o, ar1, st1)) :
    (∀ e ∈ st1.tags.val, e ∈ st.tags.val ∨ ∃ ep' w, (ep', w, e.1) ∈ st1.moved.val) ∧
    (∀ e ∈ st1.sizes.val, e ∈ st.sizes.val ∨ ∃ ep' w, (ep', w, e.1) ∈ st1.moved.val) := by
  unfold certcheck_mach.barrier_gc_step at hbg
  cases kind with
  | Barrier op imm args roots =>
    try dsimp only at hbg
    obtain ⟨b, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
    split at hbg
    · obtain ⟨_, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
      split at hbg
      swap
      · have e := Result.ok_injective hbg
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, rfl⟩ := e
        exact ⟨fun _ => Or.inl, fun _ => Or.inl⟩
      obtain ⟨sv, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
      rcases BeamcProofs.CertCheck.ApplyGcSpec.gc_boundary_spec
          (lits := ⟨alloc.vec.Vec.new _⟩) R hbg with
        ⟨-, -, rfl⟩ | ⟨cy, okb, arA, stA, -, v, T, G, Z, Mv, Pa, rfl, -, ch, -, -, -, -, -, -, hG, -, hZ, -⟩
      · exact ⟨fun _ => Or.inl, fun _ => Or.inl⟩
      · have eh := step_facts (a := (ar, st)) (b := (arA, stA)) ch.1
        refine ⟨fun e he => ?_, fun e he => ?_⟩
        · rcases hG e he with ⟨h1, _⟩ | ⟨ep', w, _, _, hm, _, _⟩
          · exact .inl (by rw [← eh.1.1]; exact h1)
          · exact .inr ⟨ep', w, hm⟩
        · rcases hZ e he with ⟨h1, _⟩ | ⟨ep', w, _, _, hm, _, _⟩
          · exact .inl (by rw [← eh.1.2]; exact h1)
          · exact .inr ⟨ep', w, hm⟩
    · obtain ⟨b1, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
      split at hbg
      · obtain ⟨_, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
        have e := Result.ok_injective hbg
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, rfl⟩ := e
        exact ⟨fun _ => Or.inl, fun _ => Or.inl⟩
      · have e := Result.ok_injective hbg
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, rfl⟩ := e
        exact ⟨fun _ => Or.inl, fun _ => Or.inl⟩
  | _ =>
    try dsimp only at hbg
    have e := Result.ok_injective hbg
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, rfl⟩ := e
    exact ⟨fun _ => Or.inl, fun _ => Or.inl⟩

/-- **`finish_barrier` keeps or drops the facts**, or carries known ones onto moved targets. -/
theorem finishBarrier_facts (R : BeamcProofs.SsaSym.W.Reads)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {s : opt_verify.seg.Segment}
    {st st' : certcheck_mach.MState} {step : Std.U32} {results terms : Slice Std.U32}
    {cur cur' : certcheck_mach.Cursor} {b : Bool}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (b, ar', st', cur')) :
    (∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ ∃ ep' w, (ep', w, e.1) ∈ st'.moved.val) ∧
    (∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨ ∃ ep' w, (ep', w, e.1) ∈ st'.moved.val) := by
  unfold certcheck_mach.finish_barrier at h
  peel_bind h as i
  peel_bind h as stp
  peel_bind h as bw
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · peel_bind h as ⟨ws, k, ok1⟩
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · peel_bind h as ⟨o, ar1, st1⟩ with hg
        have g1 := barrierGcStep_facts R hg
        rcases o with _ | c
        · have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, -, rfl, -⟩ := e
          exact g1
        · change (Std.bind _ _) = _ at h
          peel_bind h as nc
          peel_bind h as st2a with hnk
          have hst2a : FactsEq st1 st2a := by
            split at hnk
            · obtain ⟨T', -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hnk
              exact .refl _
            · cases Result.ok_injective hnk; exact .refl _
          peel_bind h as st2 with hne
          peel_bind h as cm
          peel_bind h as v
          peel_bind h as ⟨ar2, st3⟩ with hl
          peel_bind h as v1
          ok_inj h
          obtain ⟨-, -, rfl, -⟩ := h
          have e1 := newEpoch_facts hne
          have e2 := finishBarrierLoop2_facts hl
          have eq := hst2a.trans (e1.trans e2)
          exact ⟨fun e he => by rw [eq.2.1]; exact g1.1 e (by rw [← eq.1.1]; exact he),
            fun e he => by rw [eq.2.1]; exact g1.2 e (by rw [← eq.1.2]; exact he)⟩
      · ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; exact ⟨fun _ => Or.inl, fun _ => Or.inl⟩
    · ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; exact ⟨fun _ => Or.inl, fun _ => Or.inl⟩
  · ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; exact ⟨fun _ => Or.inl, fun _ => Or.inl⟩

set_option maxHeartbeats 3000000 in
/-- **One walk iteration keeps or drops the facts** (a collection by `applyGc_facts`; `B_BIFCMP`'s writes and
`new_epoch`; every other step along `Step` and `apply_writes`), **but at a `Branch` event**, whose state is
`branch_facts`' on the substituted condition. The record of closed epochs stays, but at an accepted collection. -/
theorem iter_facts (R : BeamcProofs.SsaSym.W.Reads) (s : opt_verify.seg.Segment)
    (choices : Slice U32) {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k) :
    (FactsKeptOrMoved st st' ∧ ((RecEq st st' ∧ FactsKept st st') ∨ ∃ roots kept room en,
        (∃ k ro ke rm, stp.kind = .Gc k ro ke rm) ∧
          certcheck_mach.apply_gc ar st roots kept room en = ok (true, ar', st'))) ∨
      (RecEq st st' ∧ ∃ step cc taken, ev' = .Branch step cc taken ∧ run' = false ∧ ∃ cond ar1 st1,
      certcheck_mach.subst ar st cond = ok (cc, ar1, st1) ∧
      certcheck_mach.branch_facts ar1 st1 cc taken = ok (ar', st')) := by
  have viaEq : FactsEq st st' → FactsKeptOrMoved st st' ∧ ((RecEq st st' ∧ FactsKept st st') ∨ ∃ roots kept room en,
        (∃ k ro ke rm, stp.kind = .Gc k ro ke rm) ∧
          certcheck_mach.apply_gc ar st roots kept room en = ok (true, ar', st')) := fun h =>
    ⟨⟨fun e he => .inl (by rw [← h.1.1]; exact he), fun e he => .inl (by rw [← h.1.2]; exact he)⟩,
      .inl ⟨h.2, .of_eq h.1⟩⟩
  have viaStep : ∀ {a : Arena} {t : MState}, Step (ar, st) (a, t) → a = ar' → t = st' →
      FactsKeptOrMoved st st' ∧ ((RecEq st st' ∧ FactsKept st st') ∨ ∃ roots kept room en,
        (∃ k ro ke rm, stp.kind = .Gc k ro ke rm) ∧
          certcheck_mach.apply_gc ar st roots kept room en = ok (true, ar', st')) := by
    intro a t hs ea et
    subst ea et
    exact viaEq (step_facts hs)
  by_cases hgc : ∃ k ro ke rm, stp.kind = .Gc k ro ke rm
  · obtain ⟨k, ro, ke, rm, hk⟩ := hgc
    have hg := BeamcProofs.CertCheck.WalkGcStep.iter_applyGc s choices stp h hstp nobad hk
    exact .inl ⟨applyGc_facts R hg, .inr ⟨_, _, _, _, ⟨_, _, _, _, hk⟩, hg⟩⟩
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  obtain ⟨stp', hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est] at h
  split at h
  case h_1 hk =>
    -- Float
    split at h
    · split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨e1, e2, -, -, -⟩ := e
        exact .inl <| viaStep (substS R hs).1.1 e1 e2
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · try simp only [h81, ↓reduceIte] at h
          have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, -, -⟩ := e
          have s1 := (substS R hs).1
          exact .inl (viaEq ((step_facts s1.1).trans (applyWrites_facts R hw)))
        · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        exact .inl (viaEq (applyWrites_facts R hw))
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_2 hk =>
    -- Stutter
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      exact .inl (viaEq (applyWrites_facts R hw))
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_3 op imm args hk =>
    -- Barrier
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · -- `B_BIFCMP`: the writes, then `new_epoch`
      obtain ⟨⟨a, ar0, st0⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨hb, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      -- CMP-OPERANDS: both operands are terms
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      swap
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · obtain ⟨carry, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st2a, hnk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨T', -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hnk
        obtain ⟨st2, hne, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        have s0 := (BeamcProofs.CertCheck.Walk.chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1
        have e1 := (step_facts s0).trans (applyWrites_facts R hw)
        have e2 := newEpoch_facts hne
        exact .inl (viaEq (e1.trans e2))
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, -, -, -⟩ := e
    exact .inl <| viaStep (BeamcProofs.CertCheck.Walk.chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1 e1 e2
  case h_4 k ro ke rm hk =>
    exact (hgc ⟨k, ro, ke, rm, by first | exact hk | simpa using hk⟩).elim
  case h_5 cond th el hk =>
    -- Branch
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨⟨ar2, st2⟩, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    right
    by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨ea, es, -, rfl, er⟩ := e
      have hb' : certcheck_mach.branch_facts ar1 st1 cc (decide (i8 = 0#u32)) = ok (ar', st') := by
        rw [ea, es] at hb; exact hb
      obtain ⟨-, t, z, tm, e3, -⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hb'
      have k := (step_facts (substS R hs).1.1).2
      exact ⟨by rw [e3]; exact k, cur.step, cc, decide (i8 = 0#u32), by simp [h80], er.symm, cond, ar1, st1, hs, hb'⟩
  case h_6 hk =>
    -- Join
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      exact .inl (viaEq (applyWrites_facts R hw))
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_7 hk =>
    -- End
    obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨⟨o1, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (match o1 with | none => _ | some r => _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, -, -, -⟩ := e
    exact .inl <| viaStep (BeamcProofs.CertCheck.Walk.chain_resolveEnd (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1 e1 e2

/-- **One walk iteration names only nodes of its arena in new tag facts** (or moved targets from
`carry_known_moved`). -/
theorem iter_tags (R : BeamcProofs.SsaSym.W.Reads) (s : opt_verify.seg.Segment)
    (choices : Slice U32) {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (hmv : ∀ m ∈ st'.moved.val, m.2.2.val < ar'.nodes.val.length) :
    TagsFrom ar' st st' := by
  rcases iter_facts R s choices stp h hstp nobad with k | ⟨-, _, _, _, -, -, _, _, _, hs, hb⟩
  · intro e he
    rcases k.1.1 e he with h1 | ⟨_, _, hm⟩
    · exact .inl h1
    · exact .inr fun _ => hmv _ hm
  · exact branch_tagsFrom (step_tags (substS R hs).1.1) hb

open BeamcProofs.RouteB.Checker.Walk (WState Iter) in
/-- **A walk iteration that stops at no branch keeps or drops the facts** (or carries known ones onto
moved targets): `iter_facts` at walk states. -/
theorem iter_factsKept (R : BeamcProofs.SsaSym.W.Reads) {s : opt_verify.seg.Segment} {choices : Slice U32}
    {y y' : WState} (hi : Iter s choices y y')
    (nobad : y'.2.2.2.2 = false → ∀ k, y'.2.2.2.1 ≠ certcheck_mach.Ev.Bad k)
    (nobr : y'.2.2.2.2 = false → ∀ a c t, y'.2.2.2.1 ≠ certcheck_mach.Ev.Branch a c t) :
    FactsKeptOrMoved y.2.1 y'.2.1 := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ar, st, cur, ev, run⟩ := y
  obtain ⟨ar', st', cur', ev', run'⟩ := y'
  simp only at hr
  subst hr
  unfold Iter at hi
  rcases hs : s.steps.val[cur.step.val]? with _ | stp
  · have e : st' = st := (BeamcProofs.CertCheck.CutWalk.iter_nostep hi hs).2
    subst e
    exact ⟨fun _ => Or.inl, fun _ => Or.inl⟩
  · rcases iter_facts R s choices stp hi hs nobad with k | ⟨-, a, c, t, he, hf, -⟩
    · exact k.1
    · exact absurd he (nobr hf a c t)

open BeamcProofs.RouteB.Checker.Walk (WState Iter) in
/-- A walk iteration that stops at no bad/branch/gc step keeps or drops facts (never runs `apply_gc`). -/
theorem iter_factsKept_of_not_gc (R : BeamcProofs.SsaSym.W.Reads) {s : opt_verify.seg.Segment} {choices : Slice U32}
    {y y' : WState} (hi : Iter s choices y y')
    (nobad : y'.2.2.2.2 = false → ∀ k, y'.2.2.2.1 ≠ certcheck_mach.Ev.Bad k)
    (nobr : y'.2.2.2.2 = false → ∀ a c t, y'.2.2.2.1 ≠ certcheck_mach.Ev.Branch a c t)
    (nogc : ∀ stp, s.steps.val[y.2.2.1.step.val]? = some stp → ∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) :
    FactsKept y.2.1 y'.2.1 := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ar, st, cur, ev, run⟩ := y
  obtain ⟨ar', st', cur', ev', run'⟩ := y'
  simp only at hr
  subst hr
  unfold Iter at hi
  rcases hs : s.steps.val[cur.step.val]? with _ | stp
  · have e : st' = st := (BeamcProofs.CertCheck.CutWalk.iter_nostep hi hs).2
    subst e
    exact ⟨fun _ h => h, fun _ h => h⟩
  · rcases iter_facts R s choices stp hi hs nobad with
      ⟨-, ⟨-, hf⟩ | ⟨_, _, _, _, ⟨g1, g2, g3, g4, hgk⟩, _⟩⟩ | ⟨-, a, c, t, he, hf, -⟩
    · exact hf
    · exact absurd hgk (nogc stp hs g1 g2 g3 g4)
    · exact absurd he (nobr hf a c t)

/-- `apply_src_projs` only keeps existing tag/size facts or adds ones for words in `ar'`
(from `st.terms` or `ps.src_proj_words`). -/
private theorem apply_src_projs_tags {ar ar' : Arena} {st st' : MState}
    {ps ps' : certcheck_mach.path_check.P} {at_ : U32}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar', st', ps'))
    (htr : ∀ t ∈ st.terms.val, t.val < ar.nodes.val.length)
    (hpw : ∀ p ∈ ps.src_proj_words.val, p.2.val < ar.nodes.val.length)
    (no : ar'.overflow = false) :
    TagsFrom ar' st st' := by
  have htv : ∀ {a : Arena} {ts : Slice U32} {v w : U32},
      certcheck_mach.path_check.term_val_lookup a ts v = ok w →
      w = ssa_sym.sym.NONE ∨ w ∈ ts.val := by
    intro a ts v w hw
    unfold certcheck_mach.path_check.term_val_lookup certcheck_mach.path_check.term_val_lookup_loop at hw
    refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
      (fun r => r = ssa_sym.sym.NONE ∨ r ∈ ts.val) ?_ ?_ _ _ trivial hw
    · intro i i' _ step
      unfold certcheck_mach.path_check.term_val_lookup_loop.body at step
      dsimp only at step
      split at step
      · peel_bind step as x
        peel_bind step as n
        peel_bind step as b
        change (if b then _ else _) = ok (cont i') at step
        split at step
        · cases Result.ok_injective step
        · trivial
      · cases Result.ok_injective step
    · intro i r _ step
      unfold certcheck_mach.path_check.term_val_lookup_loop.body at step
      dsimp only at step
      split at step
      · peel_bind step as x with hx
        peel_bind step as n
        peel_bind step as b
        change (if b then _ else _) = ok (done r) at step
        split at step
        · ok_inj step; subst step
          obtain ⟨hl, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
          exact .inr (by rw [he]; exact List.getElem_mem hl)
        · peel_bind step as i'
          cases Result.ok_injective step
      · ok_inj step; subst step; exact .inl rfl
  have hpwl : ∀ {ws : Slice (U32 × U32)} {v w : U32},
      certcheck_mach.path_check.proj_word_lookup ws v = ok w →
      w = ssa_sym.sym.NONE ∨ ∃ p ∈ ws.val, p.2 = w := by
    intro ws v w hw
    unfold certcheck_mach.path_check.proj_word_lookup certcheck_mach.path_check.proj_word_lookup_loop at hw
    simp only [bind_ok] at hw
    refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
      (fun r => r = ssa_sym.sym.NONE ∨ ∃ p ∈ ws.val, p.2 = r) ?_ ?_ _ _ trivial hw
    · intro i i' _ step
      unfold certcheck_mach.path_check.proj_word_lookup_loop.body at step
      dsimp only at step
      split at step
      · peel_bind step as i1
        peel_bind step as p
        rcases p with ⟨p1, p2⟩
        change (if p1 = v then _ else _) = ok (cont i') at step
        split at step
        · cases Result.ok_injective step
        · trivial
      · cases Result.ok_injective step
    · intro i r _ step
      unfold certcheck_mach.path_check.proj_word_lookup_loop.body at step
      dsimp only at step
      split at step
      · peel_bind step as i1
        peel_bind step as p with hp
        rcases p with ⟨p1, p2⟩
        change (if p1 = v then _ else _) = ok (done r) at step
        split at step
        · ok_inj step; subst step
          obtain ⟨hl, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hp
          exact .inr ⟨(p1, p2), by rw [he]; exact List.getElem_mem hl, rfl⟩
        · cases Result.ok_injective step
      · ok_inj step; subst step; exact .inl rfl
  unfold certcheck_mach.path_check.apply_src_projs at h
  obtain ⟨⟨ar1, st1, v1⟩, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, -⟩ := e
  unfold certcheck_mach.path_check.apply_src_projs_loop at hl
  let Inv := fun y : Arena × MState × alloc.vec.Vec (U32 × U32) × alloc.vec.Vec U32 × Usize =>
    ar.nodes.val <+: y.1.nodes.val ∧
    (y.1.overflow = false → ∀ t ∈ y.2.1.terms.val, t.val < y.1.nodes.val.length) ∧
    (y.1.overflow = false → ∀ p ∈ y.2.2.1.val, p.2.val < y.1.nodes.val.length) ∧
    (y.1.overflow = false → TagsFrom y.1 st y.2.1)
  let Post := fun y : Arena × MState × alloc.vec.Vec (U32 × U32) =>
    ar.nodes.val <+: y.1.nodes.val ∧ (y.1.overflow = false → TagsFrom y.1 st y.2.1)
  suffices Post (ar1, st1, v1) from this.2 no
  refine BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ _ _
    ⟨List.prefix_refl _, fun _ => htr, fun _ => hpw, fun _ => .of_eq rfl⟩ hl
  · rintro ⟨a, s, ws, kl, i⟩ x' ⟨pre, tsIn, wsIn, tf⟩ step
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step as p
      peel_bind step as ⟨a1, s1, ws1, kl1⟩ with hbr
      peel_bind step as i1
      ok_inj step; subst step
      split at hbr
      · peel_bind hbr as bk
        peel_bind hbr as ⟨s2, w1⟩ with hw1
        have es2 : s2 = s := by
          split at hw1
          · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
          · peel_bind hw1 as w_p
            split at hw1
            · peel_bind hw1 as w'; exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
            · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
        change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a1, s1, ws1, kl1) at hbr
        split at hbr
        · rename_i hne
          have hwn : w1 ≠ ssa_sym.sym.NONE := by simpa using hne
          have hw1_in : a.overflow = false → w1.val < a.nodes.val.length := by
            intro hno
            split at hw1
            · have ew : ssa_sym.sym.NONE = w1 := (Prod.mk.inj (Result.ok_injective hw1)).2
              exact absurd ew.symm hwn
            · peel_bind hw1 as w with hw
              split at hw1
              · peel_bind hw1 as w2 with htv'
                have ew : w2 = w1 := (Prod.mk.inj (Result.ok_injective hw1)).2
                rw [← ew]
                rcases htv htv' with rfl | hmem
                · exact absurd ew.symm hwn
                · exact tsIn hno w2 (by simpa [BeamcProofs.Ssa.deref_val] using hmem)
              · have ew : w = w1 := (Prod.mk.inj (Result.ok_injective hw1)).2
                rw [← ew]
                rcases hpwl hw with rfl | ⟨q, hq, hq2⟩
                · exact absurd ew.symm hwn
                · rw [← hq2]; exact wsIn hno q (by simpa [BeamcProofs.Ssa.deref_val] using hq)
          peel_bind hbr as b
          peel_bind hbr as v3 with hv3
          peel_bind hbr as b1
          peel_bind hbr as v4 with hv4
          peel_bind hbr as v5
          peel_bind hbr as i1'
          obtain ⟨⟨k, a2⟩, himm, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          obtain ⟨⟨ad, a3⟩, hadd, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          obtain ⟨⟨l, a4⟩, hint, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          peel_bind hbr as v6 with hv6
          have e3 := Result.ok_injective hbr
          simp only [Prod.mk.injEq] at e3
          obtain ⟨rfl, rfl, rfl⟩ := e3
          have g1 := BeamcProofs.CertCheck.AddSound.imm_grows himm
          have g2 := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) hadd
          have g3 := BeamcProofs.CertCheck.AddSound.intern_grows hint
          have p_a : a.nodes.val <+: a4.nodes.val := g1.1.trans (g2.1.trans g3.1)
          have hno_back : a4.overflow = false → a.overflow = false := by
            intro h4
            cases ha : a.overflow with
            | false => rfl
            | true => rw [g3.2 (g2.2.1 (g1.2 ha))] at h4; cases h4
          refine ⟨pre.trans p_a, ?_, ?_, ?_⟩
          · intro h4 t ht
            have hno := hno_back h4
            split at hv3
            · rw [← Result.ok_injective hv3] at ht
              rw [es2] at ht; exact lt_of_lt_of_le (tsIn hno t ht) p_a.length_le
            · rw [BeamcProofs.Ssa.push_ok _ _ _ hv3] at ht
              rcases List.mem_append.mp ht with ht | ht
              · rw [es2] at ht; exact lt_of_lt_of_le (tsIn hno t ht) p_a.length_le
              · rw [List.mem_singleton] at ht; subst ht
                exact lt_of_lt_of_le (hw1_in hno) p_a.length_le
          · intro h4 q hq
            have hno := hno_back h4
            have hl_in : l.val < a4.nodes.val.length :=
              (List.getElem?_eq_some_iff.mp ((BeamcProofs.CertCheck.ArenaFacts.intern_ok hint).2.2 h4)).1
            rw [BeamcProofs.Ssa.push_ok _ _ _ hv6] at hq
            rcases List.mem_append.mp hq with hq | hq
            · exact lt_of_lt_of_le (wsIn hno q hq) p_a.length_le
            · rw [List.mem_singleton] at hq; subst hq; exact hl_in
          · intro h4 e he
            have hno := hno_back h4
            split at hv4
            · rw [← Result.ok_injective hv4] at he
              rw [es2] at he
              rcases tf hno e he with h1 | h1
              · exact .inl h1
              · exact .inr fun wf =>
                  lt_of_lt_of_le (h1 (fun i n hi => wf i n (BeamcProofs.CertCheck.AddSound.prefix_getElem? (wArena_prefix p_a) hi))) p_a.length_le
            · rw [BeamcProofs.Ssa.push_ok _ _ _ hv4] at he
              rcases List.mem_append.mp he with he | he
              · rw [es2] at he
                rcases tf hno e he with h1 | h1
                · exact .inl h1
                · exact .inr fun wf =>
                    lt_of_lt_of_le (h1 (fun i n hi => wf i n (BeamcProofs.CertCheck.AddSound.prefix_getElem? (wArena_prefix p_a) hi))) p_a.length_le
              · rw [List.mem_singleton] at he; subst he
                exact .inr fun _ => lt_of_lt_of_le (hw1_in hno) p_a.length_le
        · peel_bind hbr as kl2
          have e3 := Result.ok_injective hbr
          simp only [Prod.mk.injEq] at e3
          obtain ⟨rfl, rfl, rfl, -⟩ := e3
          rw [es2]; exact ⟨pre, tsIn, wsIn, tf⟩
      · have e3 := Result.ok_injective hbr
        simp only [Prod.mk.injEq] at e3
        obtain ⟨rfl, rfl, rfl, -⟩ := e3
        exact ⟨pre, tsIn, wsIn, tf⟩
    · simp at step
  · rintro ⟨a, s, ws, kl, i⟩ y ⟨pre, -, -, tf⟩ step
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step as p; peel_bind step as ⟨a1, s1, ws1, kl1⟩; peel_bind step as i1; simp at step
    · ok_inj step; subst step; exact ⟨pre, tf⟩

/-- **An accepted event keeps or drops the facts** (a barrier: `finish_barrier` + `apply_src_projs`;
every other event keeps the state). -/
theorem tgt_event_facts (R : BeamcProofs.SsaSym.W.Reads) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {seg : opt_verify.seg.Segment} {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (hmid : ∀ arB stB psB,
      certcheck_mach.path_check.apply_src_projs arB stB psB (match ev with | .Barrier step _ _ _ => step | _ => 0#u32) =
        ok (ar2, st2, ps1) →
      (∀ m ∈ stB.moved.val, m.2.2.val < arB.nodes.val.length) ∧
      (∀ t ∈ stB.terms.val, t.val < arB.nodes.val.length) ∧
      (∀ p ∈ psB.src_proj_words.val, p.2.val < arB.nodes.val.length))
    (no : ar2.overflow = false) :
    TagsFrom ar2 st st2 := by
  unfold certcheck_mach.path_check.tgt_event at h
  cases ev with
  | Barrier step op imm args =>
    simp only at h
    peel_bind h as i
    peel_bind h as ss
    peel_bind h as nres
    peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', v9t, v10g, v11a, vmv, vps, vsd, vals⟩
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨ar1, res⟩ with hl
    change (Std.bind _ _) = _ at h
    peel_bind h as prev
    change (Std.bind _ _) = _ at h
    peel_bind h as terms
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨b, ar3, st1, cur1⟩ with hf
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨hb, h⟩ | ⟨-, h⟩
    · peel_bind h as L
      peel_bind h as v13
      peel_bind h as b1
      obtain ⟨psB, hap⟩ : ∃ psB,
          certcheck_mach.path_check.apply_src_projs ar3 st1 psB step = ok (ar2, st2, ps1) := by
        change (ite _ _ _) = _ at h
        rw [ite_eq_iff] at h
        rcases h with ⟨-, h⟩ | ⟨-, h⟩
        · peel_bind h as l1'
          peel_bind h as v11
          peel_bind h as now
          peel_bind h as v12
          peel_bind h as v16
          peel_bind h as psB
          peel_bind h as ⟨ar4, st3, ps2⟩ with hap
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, rfl, rfl, -⟩ := e
          exact ⟨psB, hap⟩
        · peel_bind h as now
          peel_bind h as now1
          peel_bind h as v11
          peel_bind h as v16
          peel_bind h as psB
          peel_bind h as ⟨ar4, st3, ps2⟩ with hap
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, rfl, rfl, -⟩ := e
          exact ⟨psB, hap⟩
      obtain ⟨hmv, htr, hpw⟩ := hmid ar3 st1 psB hap
      have tf1 : TagsFrom ar3 st st1 := by
        intro e he
        rcases (finishBarrier_facts R hf).1 e he with h1 | ⟨_, _, hm⟩
        · exact .inl h1
        · exact .inr fun _ => hmv _ hm
      have tf2 := apply_src_projs_tags hap htr hpw no
      have pre : ar3.nodes.val <+: ar2.nodes.val := by
        unfold certcheck_mach.path_check.apply_src_projs at hap
        obtain ⟨⟨a', s', w'⟩, hl', hap⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hap
        have e := Result.ok_injective hap
        simp only [Prod.mk.injEq] at e; obtain ⟨rfl, -, -⟩ := e
        unfold certcheck_mach.path_check.apply_src_projs_loop at hl'
        refine BeamcProofs.Opt.Escape.loop_success _ (fun y => ar3.nodes.val <+: y.1.nodes.val)
          (fun y => ar3.nodes.val <+: y.1.nodes.val) ?_ ?_ _ _ (List.prefix_refl _) hl'
        · rintro ⟨a, s, ws, kl, i⟩ x' p step
          unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
          dsimp only at step
          split at step
          · peel_bind step as q; peel_bind step as ⟨a1, s1, ws1, kl1⟩ with hbr; peel_bind step as i1'
            ok_inj step; subst step
            split at hbr
            · peel_bind hbr as bk; peel_bind hbr as ⟨s2, w1⟩
              change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a1, s1, ws1, kl1) at hbr
              split at hbr
              · peel_bind hbr as b'; peel_bind hbr as v3; peel_bind hbr as b1'; peel_bind hbr as v4
                peel_bind hbr as v5; peel_bind hbr as i1''
                obtain ⟨⟨k, a2⟩, himm, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
                obtain ⟨⟨ad, a3⟩, hadd, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
                obtain ⟨⟨l, a4⟩, hint, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
                peel_bind hbr as v6
                have e3 := Result.ok_injective hbr
                simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3
                have g1 := BeamcProofs.CertCheck.AddSound.imm_grows himm
                have g2 := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) hadd
                have g3 := BeamcProofs.CertCheck.AddSound.intern_grows hint
                exact p.trans (g1.1.trans (g2.1.trans g3.1))
              · peel_bind hbr as kl2
                have e3 := Result.ok_injective hbr
                simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3; exact p
            · have e3 := Result.ok_injective hbr
              simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3; exact p
          · simp at step
        · rintro ⟨a, s, ws, kl, i⟩ y p step
          unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
          dsimp only at step
          split at step
          · peel_bind step as q; peel_bind step as ⟨a1, s1, ws1, kl1⟩; peel_bind step as i1'; simp at step
          · ok_inj step; subst step; exact p
      intro e he
      rcases tf2 e he with h1 | h1
      · rcases tf1 e h1 with h2 | h2
        · exact .inl h2
        · exact .inr fun wf =>
            lt_of_lt_of_le (h2 (fun i n hi => wf i n (BeamcProofs.CertCheck.AddSound.prefix_getElem? (wArena_prefix pre) hi))) pre.length_le
      · exact .inr h1
    · ok_inj h
      exact absurd h.1.1 (by simp [certcheck.CC_SYNC, opt_verify.VALID])
  | Branch step cond taken =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; exact .of_eq rfl
  | Fails step fails failed =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      (ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; exact .of_eq rfl)
  | Gc _ =>
    try simp only at h
    peel_bind h as ep
    peel_bind h as L
    peel_bind h as v1
    peel_bind h as l
    peel_bind h as b
    peel_bind h as v
    peel_bind h as prev
    peel_bind h as now
    peel_bind h as v3
    ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; exact .of_eq rfl
  | End _ e => simp only at h; ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; exact .of_eq rfl
  | Bad x => simp only at h; ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; exact .of_eq rfl

open BeamcProofs.CertCheck.Walk (Grow iter_grows_v) in
open BeamcProofs.CertCheck.CutWalk in
/-- **TAGS-BELOW along the target walk.** -/
theorem tagsBelow_run (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {s : opt_verify.seg.Segment}
    {choices : Slice Std.U32} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} (h : WalkRun s choices x0 ps0 n y ps)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID)
    (wf : Arena.WF (wArena y.1)) (no : y.1.overflow = false) (h0 : TagsBelow x0.1 x0.2.1)
    (hstep : ∀ ar st ps' ar2 st2 ps1 cur cur2 ev,
      certcheck_mach.path_check.tgt_event ar s st ps' cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2) →
      ∀ arB stB psB,
        certcheck_mach.path_check.apply_src_projs arB stB psB
          (match ev with | .Barrier step _ _ _ => step | _ => 0#u32) = ok (ar2, st2, ps1) →
        (∀ m ∈ stB.moved.val, m.2.2.val < arB.nodes.val.length) ∧
        (∀ t ∈ stB.terms.val, t.val < arB.nodes.val.length) ∧
        (∀ p ∈ psB.src_proj_words.val, p.2.val < arB.nodes.val.length))
    (hmv : ∀ n' y' ps', WalkRun s choices x0 ps0 n' y' ps' →
      ∀ m ∈ y'.2.1.moved.val, m.2.2.val < y'.1.nodes.val.length) :
    TagsBelow y.1 y.2.1 := by
  have back : ∀ {a b : Arena}, a.nodes.val <+: b.nodes.val → Arena.WF (wArena b) → Arena.WF (wArena a) :=
    fun pre w i n hi => w i n (BeamcProofs.CertCheck.AddSound.prefix_getElem? (wArena_prefix pre) hi)
  induction h with
  | refl => exact h0
  | @iter n y z ps hw hi ih =>
    have hrun := iter_running hi
    rcases y with ⟨ar, st, cur, ev, run⟩
    rcases z with ⟨ar', st', cur', ev', run'⟩
    have hr : run = true := hrun
    subst hr
    unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
    rcases hs : s.steps.val[cur.step.val]? with _ | stp
    · obtain ⟨rfl, rfl⟩ := iter_nostep hi hs
      exact ih (.inl rfl) wf no
    · have hv : run' = false → ∀ k, ev' = certcheck_mach.Ev.Bad k → k = opt_verify.VALID := by
        intro hf k hk
        rcases hy with hy | hy
        · simp only at hy; rw [hy] at hf; cases hf
        · exact hy k hk
      have g : Grow (ar, st) (ar', st') := iter_grows_v R s choices stp hi hs hv
        (fun roots kept room en arF stF hg => gcG.1 _ _ _ _ roots kept room en hg)
      have no0 : ar.overflow = false := by
        cases h : ar.overflow with
        | false => rfl
        | true => rw [g.2 h] at no; cases no
      refine (ih (.inl rfl) (back g.1 wf) no0).next (iter_tags R s choices stp hi hs ?_
        (hmv _ _ _ (.iter hw hi))) g.1 wf
      intro hf k hk
      subst hk
      exact BeamcProofs.CertCheck.CutEndLabel.body_bad hi hf (hv hf k rfl)
  | @event n ar st cur ev ps ar2 st2 ps1 cur2 hw ht ih =>
    have hb : ∀ k, ev = .Bad k → k = opt_verify.VALID := by
      intro k hk
      subst hk
      unfold certcheck_mach.path_check.tgt_event at ht
      simp only at ht
      ok_inj ht
      first | exact ht.1.1 | exact ht.1
    have g := tgt_event_grow (barGrows gcG) ht
    have no0 : ar.overflow = false := by
      cases h : ar.overflow with
      | false => rfl
      | true => rw [g.2 h] at no; cases no
    exact (ih (.inr hb) (back g.1 wf) no0).next (tgt_event_facts R ht (by
      cases ev <;> exact hstep _ _ _ _ _ _ _ _ _ ht) no) g.1 wf

/-! ## The walk's start -/

section
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.CertCheck.CutWalk

variable {World : Type}

local macro "injh " h:ident : tactic =>
  `(tactic| (have e := Result.ok_injective $h:ident
             simp only [Prod.mk.injEq] at e
             obtain ⟨-, e2⟩ := e
             subst e2
             exact .refl _))

/-- `start_term` only adds to the state's terms. -/
theorem startTerm_facts {ar ar' : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {mng : BeamcCore.Opt.certfmt.LocMeaning} {st st' : MState}
    (h : certcheck_mach.path_check.start_term ar f mng st = ok (ar', st')) :
    FactsEq st st' := by
  unfold certcheck_mach.path_check.start_term at h
  cases mng with
  | EntryWord _ =>
    try simp only at h
    injh h
  | Val a ve =>
    cases ve with
    | Val u =>
      try simp only at h
      obtain ⟨ui, -, h⟩ := (bind_eq_ok _ _ _).mp h
      try simp only at h
      split at h
      · obtain ⟨vt, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨⟨x, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          try simp only at h
          obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · injh h
          · obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
            injh h
        · injh h
      · injh h
    | _ =>
      try simp only at h
      injh h

/-- **`start_loc` keeps the facts.** -/
theorem startLoc_facts {ar ar' : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {p : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning} {st st' : MState} {work work' : U64} {code : U8}
    {alive : Slice U32} (h : certcheck_mach.path_check.start_loc ar f p st alive work = ok (code, ar', st', work')) :
    FactsEq st st' := by
  obtain ⟨l, mng⟩ := p
  unfold certcheck_mach.path_check.start_loc at h
  change Aeneas.Std.bind (certcheck_mach.path_check.meaning_node ar f mng) _ = _ at h
  obtain ⟨⟨v, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if v = ssa_sym.sym.NONE then _ else _) = _ at h
  by_cases hv : v = ssa_sym.sym.NONE
  · rw [if_pos hv] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, e2, -⟩ := e
    subst e2
    exact .refl _
  rw [if_neg hv] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar2, work1, w⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if w = ssa_sym.sym.NONE then _ else _) = _ at h
  by_cases hw : w = ssa_sym.sym.NONE
  · rw [if_pos hw] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, e2, -⟩ := e
    subst e2
    exact .refl _
  rw [if_neg hw] at h
  obtain ⟨⟨ar3, st1⟩, hst, h⟩ := (bind_eq_ok _ _ _).mp h
  have eh := startTerm_facts hst
  cases l with
  | Reg r =>
    change Aeneas.Std.bind (certcheck_mach.reg_set st1 r w) _ = _ at h
    obtain ⟨st2, hs2, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, e2, -⟩ := e
    subst e2
    exact eh.trans (regSet_facts hs2)
  | Slot a =>
    change Aeneas.Std.bind (certcheck_mach.path_check.loc_node ar3 _) _ = _ at h
    obtain ⟨⟨o, ar4⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases o with
    | none =>
      change ok _ = _ at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, e2, -⟩ := e
      subst e2
      exact eh
    | some pr =>
      change Aeneas.Std.bind (alloc.vec.Vec.push st1.mem _) _ = _ at h
      obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change ok _ = _ at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, e2, -⟩ := e
      subst e2
      exact eh
  | CtxWord a =>
    change Aeneas.Std.bind (certcheck_mach.path_check.loc_node ar3 _) _ = _ at h
    obtain ⟨⟨o, ar4⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases o with
    | none =>
      change ok _ = _ at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, e2, -⟩ := e
      subst e2
      exact eh
    | some pr =>
      change Aeneas.Std.bind (alloc.vec.Vec.push st1.mem _) _ = _ at h
      obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change ok _ = _ at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, e2, -⟩ := e
      subst e2
      exact eh

/-- **The start-contract loop keeps the facts.** -/
theorem pathLoop0_facts {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {work : U64} {k : BeamcCore.Opt.certfmt.ContractExt} {st : MState} {alive0 : alloc.vec.Vec U32} {code : U8} {i : Usize}
    {r : Arena × U64 × alloc.vec.Vec (U32 × U32) × alloc.vec.Vec BeamcCore.Opt.certfmt.Claim ×
      alloc.vec.Vec (U32 × U32) × alloc.vec.Vec U32 × alloc.vec.Vec U32 × BeamcCore.Opt.certfmt.MachCarry ×
      alloc.vec.Vec (BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning) × MState × U8}
    (h : certcheck_mach.path_check.path_loop0 ar f work k st alive0 code i = ok r) :
    FactsEq st r.2.2.2.2.2.2.2.2.2.1 := by
  unfold certcheck_mach.path_check.path_loop0 at h
  refine loop_success _
    (fun y => FactsEq st y.2.2.1)
    (fun r => FactsEq st r.2.2.2.2.2.2.2.2.2.1)
    ?_ ?_ (ar, work, st, code, i) r (.refl _) h
  · rintro ⟨a1, w1, s1, c1, i1⟩ y' hy hb
    unfold certcheck_mach.path_check.path_loop0.body at hb
    dsimp only at hb
    by_cases hc : i1 < alloc.vec.Vec.len k.mach_locs
    · rw [if_pos hc] at hb
      by_cases hv : c1 = opt_verify.VALID
      · rw [if_pos hv] at hb
        obtain ⟨p, hp, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨c2, a2, s2, w2⟩, hsl, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only at hb
        obtain ⟨i2, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.cont.injEq] at e
        subst e
        exact hy.trans (startLoc_facts hsl)
      · rw [if_neg hv] at hb
        cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      cases Result.ok_injective hb
  · rintro ⟨a1, w1, s1, c1, i1⟩ b hy hb
    unfold certcheck_mach.path_check.path_loop0.body at hb
    dsimp only at hb
    by_cases hc : i1 < alloc.vec.Vec.len k.mach_locs
    · rw [if_pos hc] at hb
      by_cases hv : c1 = opt_verify.VALID
      · rw [if_pos hv] at hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨_, _, _, _⟩, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only at hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases Result.ok_injective hb
      · rw [if_neg hv] at hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e
        subst e
        exact hy
    · rw [if_neg hc] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact hy

/-- **The preamble leaves no fact**, and no epoch is closed yet. -/
theorem startRun_facts {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {bifs : Slice (U32 × U32 × Usize)} {c : Nat}
    {ar0 : Arena} {work work1 : U64} {ar : Arena} {st : MState} {env : alloc.vec.Vec U32}
    {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits}
    (h : StartRun f cert abi bifs c ar0 work work1 ar st env rd lits) :
    (st.tags.val = [] ∧ st.sizes.val = []) ∧ st.moved.val = [] ∧ st.past.val = [] := by
  obtain ⟨hkc, hic, st0, st1, st2, ar1, ar2, ar3, vub, homes, v11, v14, l0, bf0,
    h0, -, hch, ⟨alive0, arA, -, _, -, hloop⟩, hheapRd, -, hst, -⟩ := h
  have e0 : (st0.tags.val = [] ∧ st0.sizes.val = []) ∧ st0.moved.val = [] ∧ st0.past.val = [] := by
    unfold certcheck_mach.MState.new at h0
    rw [← Result.ok_injective h0]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  have e1 : FactsEq st0 st1 := pathLoop0_facts hloop
  have e2 : FactsEq st1 st2 := by
    by_cases hc : (abi.heap_reg != ssa_sym.sym.NONE) = true
    · rw [if_pos hc] at hheapRd
      obtain ⟨⟨_, a, s⟩, hg, hheapRd⟩ := (bind_eq_ok _ _ _).mp hheapRd
      have e := Result.ok_injective hheapRd
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact step_facts (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1
    · rw [if_neg hc] at hheapRd
      have e := Result.ok_injective hheapRd
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact .refl _
  have e3 : FactsEq st0 st2 := e1.trans e2
  have e4 : (st2.tags.val = [] ∧ st2.sizes.val = []) ∧ st2.moved.val = [] ∧ st2.past.val = [] :=
    ⟨⟨by rw [e3.1.1]; exact e0.1.1, by rw [e3.1.2]; exact e0.1.2⟩, by rw [e3.2.1]; exact e0.2.1,
      by rw [e3.2.2]; exact e0.2.2⟩
  rw [hst]
  exact e4

/-- **TAGS-BELOW**: at every state of an accepted path's target walk with a well formed arena, a tag fact names
a node of the arena. -/
theorem tagsBelow_tgtAt (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {X : CutCtx World}
    {pi ci : Std.Usize} {ar0 : Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID)
    (wf : Arena.WF (wArena y.1)) (no : y.1.overflow = false)
    (hstep : ∀ ar st ps' ar2 st2 ps1 cur cur2 ev,
      ∀ s, certcheck_mach.path_check.tgt_event ar s st ps' cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2) →
      ∀ arB stB psB,
        certcheck_mach.path_check.apply_src_projs arB stB psB
          (match ev with | .Barrier step _ _ _ => step | _ => 0#u32) = ok (ar2, st2, ps1) →
        (∀ m ∈ stB.moved.val, m.2.2.val < arB.nodes.val.length) ∧
        (∀ t ∈ stB.terms.val, t.val < arB.nodes.val.length) ∧
        (∀ p ∈ psB.src_proj_words.val, p.2.val < arB.nodes.val.length))
    (hmv : ∀ s choices x0 ps0 n' y' ps', WalkRun s choices x0 ps0 n' y' ps' →
      ∀ m ∈ y'.2.1.moved.val, m.2.2.val < y'.1.nodes.val.length)
    (htr0 : ∀ w1 ar3 st env rd, StartRun X.f X.cert X.abi X.bifs ci.val ar0 w0 w1 ar3 st env rd lits →
      ∀ t ∈ st.terms.val, t.val < ar3.nodes.val.length) : TagsBelow y.1 y.2.1 := by
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, hsr, -, hpr, htr, hsm, hbf, hsp, hasp, hw⟩ := ht
  have gw := walkRun_grow R gcG (barGrows gcG) hw hy
  have no4s : ar4s.overflow = false := by
    cases ho : ar4s.overflow with
    | false => rfl
    | true => rw [gw.2 ho] at no; cases no
  have g34 := paired_results_grow hpr
  have htf := apply_src_projs_tags hasp
    (fun t ht' => by
      have hm := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
      rw [show stM.terms = st.terms by unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hm; rw [hm]] at ht'
      exact Nat.lt_of_lt_of_le (htr0 w1 ar3 st env rd hsr t ht') g34.1.length_le)
    (fun p hp => by simp [startP] at hp) no4s
  refine tagsBelow_run R gcG hw hy wf no (fun e he => ?_) (fun ar st ps' ar2 st2 ps1 cur cur2 ev ht' =>
    hstep ar st ps' ar2 st2 ps1 cur cur2 ev _ ht') (fun n' y' ps' hw' => hmv _ _ _ _ n' y' ps' hw')
  rcases htf e he with h0 | h0
  · rcases (BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_below hsm).2.1 e h0 with h1 | ⟨_, hlt⟩
    · rw [(startRun_facts hsr).1.1] at h1; cases h1
    · exact Nat.lt_of_lt_of_le hlt (by
        obtain ⟨p4s, -, -, -⟩ := apply_src_projs_fields hasp; exact p4s.length_le)
  · exact h0 (fun i w hi => wf i w (BeamcProofs.CertCheck.AddSound.prefix_getElem?
      (BeamcProofs.CertCheck.Coh.wArena_prefix gw.1) hi))

end

end BeamcProofs.CertCheck.TagsWalk

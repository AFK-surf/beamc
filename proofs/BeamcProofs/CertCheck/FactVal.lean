import BeamcProofs.CertCheck.HeapZoneOf
import BeamcProofs.CertCheck.TagsWalk
import BeamcProofs.RouteB.Checker.TypeSet
import BeamcProofs.CertCheck.SegprodSound

/-!
# A tag fact is the primary tag of its node's value (TAG-VAL; LV)

`st.tags` records `(w, k)` when a branch on `w & 3 == k` is taken. A value node's word represents its value
(`PathVal.value`), and a value determines the primary tag of its words (`HeapZoneOf.repr_tag`), so the fact holds of
the value: it stays true when a collection moves the object. `TagVal` says so; `branch_tagVal` is the one step that
adds a fact, `TagVal.of_sub` every other step (`TagsWalk`: they keep or drop facts). Consumer: HEAP-ZONE's proof (V2).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.FactVal

open BeamcCore.CertCheck
open BeamcProofs.Sim (boolWord)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.EvalStable (kidsW)
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.LiveStep
open BeamcProofs.CertCheck.LiveWalk (RL kid_plain)
open BeamcProofs.CertCheck.Rebuild (w_plain)
open BeamcProofs.CertCheck.HeapZoneOf (ptag repr_tag)

/-- **Every tag fact on a value node with a `Term` value is that value's primary tag.** Conditional on the lane:
`branch_facts` does not look at it. -/
def TagVal (ar : Arena) (st : MState)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)) : Prop :=
  ∀ e ∈ st.tags.val, ((wArena ar)[e.1.val]?.any isValueNode) = true →
    ∀ v, vn e.1.val = some (.Term, v) → ptag v = e.2.val

/-- A walk starts with no tag fact. -/
theorem TagVal.nil {ar : Arena} {st : MState} {vn} (h : st.tags.val = []) : TagVal ar st vn := by
  intro e he; rw [h] at he; cases he

/-- A move that adds no tag fact and grows the arena keeps `TagVal`. `below`: `TagsWalk.TagsBelow`. -/
theorem TagVal.of_sub {ar ar' : Arena} {st st' : MState} {vn} (h : TagVal ar st vn) (below : TagsWalk.TagsBelow ar st)
    (sub : ∀ e ∈ st'.tags.val, e ∈ st.tags.val) (pre : ar.nodes.val <+: ar'.nodes.val) : TagVal ar' st' vn := by
  intro e he hv
  refine h e (sub e he) ?_
  have lt := below e (sub e he)
  have hl : e.1.val < (wArena ar).length := by simpa [wArena] using lt
  rwa [BeamcProofs.CertCheck.AddSound.prefix_getElem? (wArena_prefix pre) (List.getElem?_eq_getElem hl),
    ← List.getElem?_eq_getElem hl] at hv

theorem and3_toNat (w : BitVec 64) : (w &&& 3#64).toNat = w.toNat % 4 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod w.toNat 2

/-- The condition's word says the compared words are equal, when `branch_facts` reads it as an equality. -/
theorem cond_eq {ar : Arena} {E : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar) E ρ) {c p q : U32} {cc i : U8}
    {taken : Bool} (hn : ar.nodes.val[c.val]? = some (.SetCC cc p q)) (lt : LitTrue ρ c.val taken)
    (hi : ssa_sym.sym.cond_code beamc_core.mach.Cond.Eq = ok i)
    (he : (if cc = i then
        if taken then ok true
        else do
          let i1 ← ssa_sym.sym.cond_code beamc_core.mach.Cond.Ne
          if cc = i1 then ok (¬ taken : Bool) else ok false
      else do
        let i1 ← ssa_sym.sym.cond_code beamc_core.mach.Cond.Ne
        if cc = i1 then ok (¬ taken : Bool) else ok false : Result Bool) = ok true) :
    ρ p.val = ρ q.val := by
  have hw : (wArena ar)[c.val]? = some (.SetCC cc p q) := by
    simpa [ofExtracted] using w_plain hn (by simp [decodeLeaf])
  have ci := (BeamcProofs.CertCheck.SegprodSound.cond_code_ok hi).1
  have bw : ∀ a b : Bool, boolWord a = boolWord b → a = b := by decide
  unfold LitTrue at lt
  have ne : ∀ i1, ssa_sym.sym.cond_code beamc_core.mach.Cond.Ne = ok i1 → cc = i1 → taken = false →
      ρ p.val = ρ q.val := by
    rintro i1 h1 rfl rfl
    have r := pv.setCC _ _ _ _ _ _ hw (BeamcProofs.CertCheck.SegprodSound.cond_code_ok h1).1 rfl
    exact not_not.mp (of_decide_eq_false (bw _ _ (lt.symm.trans r)).symm)
  have viaNe : ((do
        let i1 ← ssa_sym.sym.cond_code beamc_core.mach.Cond.Ne
        if cc = i1 then ok (¬ taken : Bool) else ok false : Result Bool) = ok true) → ρ p.val = ρ q.val := by
    intro h
    obtain ⟨i1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i e
      exact ne i1 h1 e (by simpa using Result.ok_injective h)
    · cases Result.ok_injective h
  split at he
  · rename_i e
    subst e
    split at he
    · rename_i t
      have r := pv.setCC _ _ _ _ _ _ hw ci rfl
      exact of_decide_eq_true ((bw _ _ (lt.symm.trans r)).symm.trans t)
    · exact viaNe he
  · exact viaNe he

set_option maxHeartbeats 2000000 in
/-- **`branch_facts`' tag facts**: none new, or `(w, k)` with `w & 3 = k` under any valuation of the arena that makes
the branch's literal true, `w` a node the condition reaches. -/
theorem branchFacts_tag {ar ar' : Arena} {st st' : MState} {c : U32} {taken : Bool}
    (h : certcheck_mach.branch_facts ar st c taken = ok (ar', st')) :
    st'.tags = st.tags ∨ ∃ w k, st'.tags.val = st.tags.val ++ [(w, k)] ∧ Reaches (wArena ar) c.val w.val ∧
      ∀ E ρ, PathVal (wArena ar) E ρ → LitTrue ρ c.val taken → (ρ w.val).toNat % 4 = k.val := by
  have triv : (ok (ar, st) : Result (Arena × MState)) = ok (ar', st') → st'.tags = st.tags := by
    intro e
    have e := Result.ok_injective e
    simp only [Prod.mk.injEq] at e
    rw [e.2]
  unfold certcheck_mach.branch_facts at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  cases n
  case SetCC cc p q =>
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨eq, heq, h⟩ := (bind_eq_ok _ _ _).mp h
    cases eq
    · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact .inl (triv h)
    simp only [↓reduceIte] at h
    obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hn1' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn1
    cases n1
    case Imm k =>
      obtain ⟨n2, hn2, h⟩ := (bind_eq_ok _ _ _).mp h
      have hn2' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn2
      cases n2
      case And x y =>
        dsimp only at h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨w, m⟩, hwm, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
        have hw : (w = x ∧ m = y) ∨ (w = y ∧ m = x) := by
          split at hwm
          · have e := Result.ok_injective hwm; simp only [Prod.mk.injEq] at e; exact .inl ⟨e.1.symm, e.2.symm⟩
          · have e := Result.ok_injective hwm; simp only [Prod.mk.injEq] at e; exact .inr ⟨e.1.symm, e.2.symm⟩
        have reach : Reaches (wArena ar) c.val w.val := by
          have k1 : Kid (wArena ar) c.val p.val :=
            kid_plain hn' (by simp [decodeLeaf]) (by simp [ofExtracted, isValueNode])
              (by simp [ofExtracted, kidsW])
          have k2 : Kid (wArena ar) p.val w.val :=
            kid_plain hn2' (by simp [decodeLeaf]) (by simp [ofExtracted, isValueNode])
              (by rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [ofExtracted, kidsW])
          exact Relation.ReflTransGen.head k1 (Relation.ReflTransGen.single k2)
        cases b1
        · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact .inl (triv h)
        simp only [↓reduceIte] at h
        have eo : o1 = some abi.TAG_PRIMARY_MASK := BeamcProofs.RouteB.Cut.Wexpand.eq_some_true_u64 hb1 rfl
        have hm := BeamcProofs.CertCheck.AddSound.imm_of_some (eo ▸ ho1)
        have mv : abi.TAG_PRIMARY_MASK.val = 3 := by unfold abi.TAG_PRIMARY_MASK; rfl
        have sem : ∀ E ρ, PathVal (wArena ar) E ρ → LitTrue ρ c.val taken → (ρ w.val).toNat % 4 = k.val := by
          intro E ρ pv lt
          have e := cond_eq pv hn' lt hi heq
          have wq : (wArena ar)[q.val]? = some (.Imm k) := by
            simpa [ofExtracted] using w_plain hn1' (by simp [decodeLeaf])
          have wm : (wArena ar)[m.val]? = some (.Imm abi.TAG_PRIMARY_MASK) := by
            simpa [ofExtracted] using w_plain hm (by simp [decodeLeaf])
          have wp : (wArena ar)[p.val]? = some (.And x y) := by
            simpa [ofExtracted] using w_plain hn2' (by simp [decodeLeaf])
          have eq' := pv.imm _ _ wq
          have em := pv.imm _ _ wm
          rw [mv] at em
          have ep : ρ p.val = ρ w.val &&& 3#64 := by
            rw [pv.band _ _ _ wp]
            rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact congrArg _ em
            · rw [BitVec.and_comm]; exact congrArg _ em
          rw [← and3_toNat, ← ep, e, eq', BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt k.bv.isLt
        have pushed : ∀ v, alloc.vec.Vec.push st.tags (w, k) = ok v →
            (ok (ar, { st with tags := v }) : Result (Arena × MState)) = ok (ar', st') →
            st'.tags.val = st.tags.val ++ [(w, k)] := by
          intro v hv e
          have e := Result.ok_injective e
          simp only [Prod.mk.injEq] at e
          rw [← e.2]
          exact BeamcProofs.Ssa.push_ok _ _ _ hv
        by_cases hk1 : k = abi.TAG_PRIMARY_BOXED
        · rw [if_pos hk1] at h
          obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
          exact .inr ⟨w, k, pushed v hv h, reach, sem⟩
        rw [if_neg hk1] at h
        by_cases hk2 : k = abi.TAG_PRIMARY_LIST
        · rw [if_pos hk2] at h
          obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
          exact .inr ⟨w, k, pushed v hv h, reach, sem⟩
        rw [if_neg hk2] at h
        exact .inl (triv h)
      case Load a e =>
        dsimp only at h
        obtain ⟨⟨w, off⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
        change (if off = (-2)#i64 then _ else _) = ok (ar', st') at h
        split at h
        swap
        · exact .inl (triv h)
        split at h
        swap
        · exact .inl (triv h)
        obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        swap
        · exact .inl (triv h)
        obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        swap
        · exact .inl (triv h)
        obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i4, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        exact .inl (by rw [← e.2])
      all_goals exact .inl (triv h)
    all_goals exact .inl (triv h)
  all_goals exact .inl (triv h)

/-- **A branch keeps `TagVal`**, at the environment the walk has there: its literal is true (`lt`) and the value nodes
its condition reaches are live (`live`; from `Walk.cohAtP_branch`'s `RL`, at the arena itself). -/
theorem branch_tagVal {ar ar' : Arena} {st st' : MState} {c : U32} {taken : Bool}
    (h : certcheck_mach.branch_facts ar st c taken = ok (ar', st')) {E : WEnv} {ρ : Nat → BitVec 64}
    (pv : PathVal (wArena ar) E ρ) (lt : LitTrue ρ c.val taken) (live : ReachL E.live (wArena ar) c.val)
    (tv : TagVal ar st E.valNode) : TagVal ar' st' E.valNode := by
  obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.LiveWalk.branchFacts_tags h
  intro e he hv v hvn
  rcases branchFacts_tag h with ht | ⟨w, k, ht, reach, sem⟩
  · exact tv e (ht ▸ he) hv v hvn
  · rw [ht] at he
    rcases List.mem_append.mp he with he | he
    · exact tv e he hv v hvn
    · rw [List.mem_singleton.mp he] at hv hvn ⊢
      obtain ⟨t, v', h1, h2⟩ := pv.value w.val (live _ reach hv) hv
      rw [hvn] at h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
      exact (repr_tag h2).1.symm.trans (sem E ρ pv lt)

/-- **A boxed word whose header is a tuple's represents a tuple of the header's arity** (SIZE-VAL, BRANCH-FACTS). -/
theorem tuple_of_header {h : BeamcProofs.Sim.HeapView} {w : BitVec 64} {v : BeamcProofs.Spec.FullVal}
    (r : BeamcProofs.Sim.FullRepr h w v) (t : w.toNat % 4 = 2) {hd : UInt64}
    (hh : h.stable (w.toNat - 2) = some hd) (tu : hd.toNat % 64 = 0) :
    ∃ es, v = .tuple es ∧ hd.toNat / 64 = es.length := by
  have ew : (w - 2#64).toNat = w.toNat - 2 :=
    BeamcProofs.Sim.ReprRules.TypeShape.sub2_toNat (p := w.toNat - 2) (by omega)
  have ht : ∃ es, v = .tuple es := by
    rcases BeamcProofs.Sim.ReprRules.TypeShape.classify r with
      ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, st, ar, ha, hs, k⟩ | ⟨_, _, _, _, e⟩
    all_goals try omega
    rw [ew, hh] at hs
    have e := Option.some.inj hs
    have st0 : st < 64 → st = 0 := fun lt => by
      rw [e, BeamcProofs.Spec.makeHeader_toNat st ar lt ha] at tu; omega
    rcases k with ⟨_, k⟩ | ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ | ⟨rfl | rfl | rfl, _⟩ | ⟨rfl | rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl | rfl | rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact k
    all_goals exact absurd (st0 (by decide)) (by decide)
  obtain ⟨es, rfl⟩ := ht
  refine ⟨es, rfl, ?_⟩
  cases r with
  | legacy hl hc => simp [BeamcProofs.Sim.isCell] at hc
  | entity al lt e => cases e
  | @tuple p _ al lt len h1 he =>
    rw [HeapZoneOf.ofNat_sub al lt (by omega), Nat.add_sub_cancel, h1] at hh
    rw [← Option.some.inj hh, BeamcProofs.Spec.makeHeader_toNat _ _ (by decide) len]
    simp only [BeamcProofs.Spec.hdrTuple]
    omega

end BeamcProofs.CertCheck.FactVal

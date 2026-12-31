import BeamcProofs.CertCheck.HeapZoneOf
import BeamcProofs.CertCheck.TagsWalk
import BeamcProofs.RouteB.Checker.TypeSet
import BeamcProofs.CertCheck.SegprodSound
import BeamcProofs.ScalarEval

/-!
# What a branch's new fact says of its node's value (TAG-VAL, SIZE-VAL, BRANCH-FACTS; LV)

`branch_facts` records `(w, k)` in `st.tags` when a branch on `w & 3 == k` is taken, and `(w, n + 1)` in `st.sizes` when
a branch on the word at `w - 2`, the header of a boxed `w`, equals an `n`-tuple's header. A value node's word represents
its value (`PathVal.value`), a value determines the primary tag of its words (`HeapZoneOf.repr_tag`), and the header a
boxed word points at determines that the value is a tuple and its length (`tuple_of_header`). So both facts hold of the
value (`FactDefs.ObjFacts`), and stay true when a collection moves the object. `branchFacts_obj` is the step for one node's
value; `nodeFacts_branch` for every value node (`NodeFacts`). Every other step keeps or drops facts (`TagsWalk`).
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
open BeamcProofs.CertCheck.FactDefs (ObjFacts NodeFacts FactsKept)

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

/-- `is_tuple_header` accepts only a word whose low six bits are a tuple's: all zero. -/
theorem tuple_header_mod {k : U64} (h : certcheck_mach.is_tuple_header k = ok true) : k.val % 64 = 0 := by
  have ht : abi.HDR_TUPLE = ok ⟨BitVec.ofNat 64 (0 * 4)⟩ := by simp only [abi.HDR_TUPLE]; rfl
  unfold certcheck_mach.is_tuple_header at h
  rw [ht] at h
  simp only [lift, bind_ok, abi.TAG_PRIMARY_MASK, abi.HDR_SUBTAG_MASK, abi.TAG_PRIMARY_HEADER] at h
  have e := congrArg UScalar.bv (of_decide_eq_true (Result.ok_injective h))
  have e2 : k.bv &&& 63#64 = 0#64 := e
  have e3 := congrArg BitVec.toNat e2
  rw [BitVec.toNat_and] at e3
  exact (Nat.and_two_pow_sub_one_eq_mod k.bv.toNat 6).symm.trans e3

/-- The size `branch_facts` records for the header `k`: its arity and one. -/
theorem size_val {k i2 : U64} {i4 : I64} (h2 : k >>> abi.HDR_ARITY_SHIFT = ok i2)
    (h4 : (1#i64 : I64) + UScalar.hcast .I64 i2 = ok i4) : i4.val = (k.val / 64 : Nat) + 1 := by
  have s6 : abi.HDR_ARITY_SHIFT.val = 6 := by unfold abi.HDR_ARITY_SHIFT; rfl
  rw [BeamcProofs.ushr_u_ok k abi.HDR_ARITY_SHIFT (by rw [s6]; decide)] at h2
  have e := Result.ok_injective h2
  subst e
  have v := (BeamcProofs.CertCheck.SegprodSound.i64_add h4).1
  rw [BeamcProofs.RouteB.Cut.Wexpand.hcast_i64_val'] at v
  have tn : (k.bv >>> abi.HDR_ARITY_SHIFT.val).toNat = k.val / 64 := by
    rw [s6, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have lt : k.val < 2 ^ 64 := k.bv.isLt
  have ti : (k.bv >>> abi.HDR_ARITY_SHIFT.val).toInt = ((k.val / 64 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [tn]; omega), tn]
  have one : ((1#i64 : I64)).val = 1 := by decide
  rw [one] at v
  have v' : i4.val = 1 + (k.bv >>> abi.HDR_ARITY_SHIFT.val).toInt := v
  rw [v', ti]
  omega

set_option maxHeartbeats 2000000 in
/-- **`branch_facts`' new fact**: none, or about one node `w` that has a tag fact now, and true of any value `w`'s word
represents where the branch's literal is true and the epoch's memory holds its view. -/
theorem branchFacts_new {ar ar' : Arena} {st st' : MState} {c : U32} {taken : Bool}
    (h : certcheck_mach.branch_facts ar st c taken = ok (ar', st')) :
    FactsKept st st' ∨ ∃ w, (∃ e ∈ st'.tags.val, e.1 = w) ∧
      (∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ e.1 = w) ∧
      (∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨ (e.1 = w ∧ 1#i64 ≤ e.2)) ∧
      ∀ E ρ m x, PathVal (wArena ar) E ρ → LitTrue ρ c.val taken → E.memAt st.epoch.val = some m →
        (∀ a y, E.view.stable a = some y → BeamcProofs.Sim.Memory.words m a = some y) →
        BeamcProofs.Sim.FullRepr E.view (ρ w.val) x → ObjFacts st w x → ObjFacts st' w x := by
  have triv : (ok (ar, st) : Result (Arena × MState)) = ok (ar', st') → FactsKept st st' := by
    intro e
    have e := Result.ok_injective e
    simp only [Prod.mk.injEq] at e
    rw [e.2]
    exact .of_eq ⟨rfl, rfl⟩
  have trivCrb : ∀ crb, (ok (ar, { st with ctx_rem_bounds := crb }) : Result (Arena × MState)) = ok (ar', st') → FactsKept st st' := by
    intro crb e
    have e := Result.ok_injective e
    simp only [Prod.mk.injEq] at e
    rw [← e.2]
    exact .of_eq ⟨rfl, rfl⟩
  have ugeLoad : ∀ {a e : U32} {size_off : I64} {k : U64},
      (do
        let (b, off) ← certcheck_mach.base_off ar a
        if e = st.epoch then
          if off = size_off then
            let s := alloc.vec.Vec.deref st.ctx_slots
            let b1 ← certcheck_mach.contains s b
            if b1 then
              let b2 ← certcheck_mach.mem_unmodified_base_off ar st b size_off 8#u8
              if b2 then
                let v ← alloc.vec.Vec.push st.ctx_rem_bounds (b, st.epoch, k)
                ok (ar, { st with ctx_rem_bounds := v })
              else ok (ar, st)
            else ok (ar, st)
          else ok (ar, st)
        else ok (ar, st)) = ok (ar', st') → FactsKept st st' := by
    intro a e size_off k hu
    obtain ⟨⟨b, off⟩, -, hu⟩ := (bind_eq_ok _ _ _).mp hu
    split at hu
    · change (if off = size_off then _ else _) = ok (ar', st') at hu
      split at hu
      · obtain ⟨b1, -, hu⟩ := (bind_eq_ok _ _ _).mp hu
        split at hu
        · obtain ⟨b2, -, hu⟩ := (bind_eq_ok _ _ _).mp hu
          split at hu
          · obtain ⟨v, -, hu⟩ := (bind_eq_ok _ _ _).mp hu
            exact trivCrb v hu
          · exact triv hu
        · exact triv hu
      · exact triv hu
    · exact triv hu
  unfold certcheck_mach.branch_facts at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  cases n
  case SetCC cc p q =>
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨eq, heq, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨uge, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases eq
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases uge
      · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact .inl (triv h)
      · simp only [↓reduceIte] at h
        obtain ⟨n1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases n1
        case Imm k =>
          dsimp only at h
          obtain ⟨flag, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨size_off, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · obtain ⟨n2, -, h⟩ := (bind_eq_ok _ _ _).mp h
            cases n2
            case Load a e => exact .inl (ugeLoad h)
            all_goals exact .inl (triv h)
          · exact .inl (triv h)
        all_goals exact .inl (triv h)
    simp only [↓reduceIte] at h
    obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hn1' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn1
    cases n1
    case Imm k =>
      cases uge
      case true =>
        simp only [↓reduceIte] at h
        obtain ⟨flag, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨size_off, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨n2, -, h⟩ := (bind_eq_ok _ _ _).mp h
          cases n2
          case Load a e => exact .inl (ugeLoad h)
          all_goals exact .inl (triv h)
        · exact .inl (triv h)
      case false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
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
        have pushed : ∀ v tm, alloc.vec.Vec.push st.tags (w, k) = ok v →
            (ok (ar, { st with tags := v, terms := tm }) : Result (Arena × MState)) = ok (ar', st') →
            FactsKept st st' ∨ ∃ w, (∃ e ∈ st'.tags.val, e.1 = w) ∧
              (∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ e.1 = w) ∧
      (∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨ (e.1 = w ∧ 1#i64 ≤ e.2)) ∧
              ∀ E ρ m x, PathVal (wArena ar) E ρ → LitTrue ρ c.val taken → E.memAt st.epoch.val = some m →
                (∀ a y, E.view.stable a = some y → BeamcProofs.Sim.Memory.words m a = some y) →
                BeamcProofs.Sim.FullRepr E.view (ρ w.val) x → ObjFacts st w x → ObjFacts st' w x := by
          intro v tm hv e
          have e := Result.ok_injective e
          simp only [Prod.mk.injEq] at e
          have hv' := BeamcProofs.Ssa.push_ok _ _ _ hv
          rw [← e.2]
          have pmem : ∀ e ∈ v.val, e ∈ st.tags.val ∨ e = (w, k) := fun e he => by
            rw [hv'] at he
            exact (List.mem_append.mp he).imp id List.mem_singleton.mp
          refine .inr ⟨w, ⟨(w, k), by show _ ∈ v.val; rw [hv']; simp, rfl⟩,
            fun e he => (pmem e he).imp id fun h => by rw [h], fun e he => .inl he, ?_⟩
          intro E ρ m x pv lt _ _ r hf
          refine ⟨fun e he ht => ?_, hf.2⟩
          rcases pmem e he with he | he
          · exact hf.1 e he ht
          · rw [he]
            exact (repr_tag r).1.symm.trans (sem E ρ pv lt)
        by_cases hk1 : k = abi.TAG_PRIMARY_BOXED
        · rw [if_pos hk1] at h
          obtain ⟨st1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨tm, rfl, -⟩ := BeamcProofs.CertCheck.NameField.nameField_grown h1
          obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
          exact pushed v tm hv h
        rw [if_neg hk1] at h
        by_cases hk2 : k = abi.TAG_PRIMARY_LIST
        · rw [if_pos hk2] at h
          obtain ⟨st1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨tm, rfl, -⟩ := BeamcProofs.CertCheck.NameField.nameField_grown h1
          obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
          exact pushed v tm hv h
        rw [if_neg hk2] at h
        exact .inl (triv h)
      case Load a e =>
        dsimp only at h
        obtain ⟨⟨w, off⟩, hbo, h⟩ := (bind_eq_ok _ _ _).mp h
        change (if off = (-2)#i64 then _ else _) = ok (ar', st') at h
        split at h
        swap
        · exact .inl (triv h)
        rename_i hoff
        subst hoff
        split at h
        swap
        · exact .inl (triv h)
        rename_i hep
        obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        swap
        · exact .inl (triv h)
        rename_i hbt
        obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        swap
        · exact .inl (triv h)
        rename_i hbx
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · exact .inl (triv h)
        obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
        have es := Result.ok_injective h
        simp only [Prod.mk.injEq] at es
        have hv' := BeamcProofs.Ssa.push_ok _ _ _ hv
        rw [← es.2]
        have pmem : ∀ e ∈ v.val, e ∈ st.sizes.val ∨ e = (w, i4) := fun e he => by
          rw [hv'] at he
          exact (List.mem_append.mp he).imp id List.mem_singleton.mp
        -- the base has the tag fact `BOXED`
        obtain ⟨f, hf, hfw, hfk⟩ : ∃ f ∈ st.tags.val, f.1 = w ∧ f.2 = i1 := by
          rcases HeapZoneOf.fact_of_entry hi1 with h0 | ⟨f, hf, h1, h2⟩
          · have := congrArg UScalar.val (hbx.symm.trans h0)
            rw [HeapZoneOf.tag_boxed, HeapZoneOf.max_val] at this
            exact absurd this (by decide)
          · exact ⟨f, by simpa [BeamcProofs.Ssa.deref_val] using hf, h1, h2⟩
        refine .inr ⟨w, ⟨f, hf, hfw⟩, fun e he => .inl he,
          fun e he => (pmem e he).imp id fun h => by
            rw [h]; refine ⟨rfl, ?_⟩
            have hi3' : UScalar.hcast .I64 i2 = i3 := Result.ok_injective hi3
            subst hi3'
            have hz := size_val hi2 hi4
            show (1 : Int) ≤ i4.val
            rw [hz]; omega, ?_⟩
        intro E ρ m x pv lt hm vw r hfx
        refine ⟨hfx.1, fun s hs ht => ?_⟩
        rcases pmem s hs with hs | hs
        · exact hfx.2 s hs ht
        rw [hs]
        -- the word is boxed, its header in the view, so in the epoch's memory: the word compared
        have t2 : (ρ w.val).toNat % 4 = 2 := by
          rw [(repr_tag r).1, hfx.1 f hf hfw, hfk, hbx, HeapZoneOf.tag_boxed]
        obtain ⟨hd, hhd⟩ := (repr_tag r).2 t2
        have hw := vw _ _ hhd
        unfold BeamcProofs.Sim.Memory.words at hw
        rw [ite_eq_iff] at hw
        rcases hw with ⟨⟨-, hlt⟩, hw⟩ | ⟨-, hw⟩
        swap
        · cases hw
        have hdn : hd.toNat = (m.read64 (BitVec.ofNat 64 ((ρ w.val).toNat - 2))).toNat := by
          rw [← Option.some.inj hw, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (BitVec.isLt _)]
        have hpq := cond_eq pv hn' lt hi heq
        have wq : (wArena ar)[q.val]? = some (.Imm k) := by
          simpa [ofExtracted] using w_plain hn1' (by simp [decodeLeaf])
        have wp : (wArena ar)[p.val]? = some (.Load a e) := by
          simpa [ofExtracted] using w_plain hn2' (by simp [decodeLeaf])
        have eq' := pv.imm _ _ wq
        have el := pv.load _ _ _ m wp (by rw [hep]; exact hm)
        have ea := BeamcProofs.RouteB.Cut.Wexpand.base_off_m2 pv (ar := ar) ⟨List.prefix_refl _, id⟩ hbo
        have eaddr : BitVec.ofNat 64 ((ρ w.val).toNat - 2) = ρ a.val := by
          have e2 : (ρ w.val - 2#64).toNat = (ρ w.val).toNat - 2 :=
            BeamcProofs.Sim.ReprRules.TypeShape.sub2_toNat (p := (ρ w.val).toNat - 2) (by omega)
          rw [ea, ← e2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        have hdk : hd.toNat = k.val := by
          have e1 : m.read64 (ρ a.val) = BitVec.ofNat 64 k.val := (el.symm.trans hpq).trans eq'
          rw [hdn, eaddr, e1, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt k.bv.isLt
        have hb1 : certcheck_mach.is_tuple_header k = ok true := by rw [hb, hbt]
        obtain ⟨vs, hvs, hlen⟩ := tuple_of_header r t2 hhd (by rw [hdk]; exact tuple_header_mod hb1)
        refine ⟨vs, hvs, ?_⟩
        have hi3' : UScalar.hcast .I64 i2 = i3 := Result.ok_injective hi3
        subst hi3'
        have hz := size_val hi2 hi4
        rw [hdk] at hlen
        show i4.val ≤ ((vs.length : Nat) : Int) + 1
        rw [hz, hlen]
      all_goals exact .inl (triv h)
    all_goals exact .inl (triv h)
  all_goals exact .inl (triv h)

/-- **The facts after a branch are true of a value** a node's word represents, if the facts before it were. `r`: asked only
of a node with a tag fact after the branch, which is a node the state names (so live, `Cov`). -/
theorem branchFacts_obj {ar ar' : Arena} {st st' : MState} {c : U32} {taken : Bool}
    (h : certcheck_mach.branch_facts ar st c taken = ok (ar', st')) {E : WEnv} {ρ : Nat → BitVec 64}
    {m : BeamcProofs.Sim.Memory} (pv : PathVal (wArena ar) E ρ) (lt : LitTrue ρ c.val taken)
    (hm : E.memAt st.epoch.val = some m)
    (vw : ∀ a y, E.view.stable a = some y → BeamcProofs.Sim.Memory.words m a = some y)
    {t : U32} {x : BeamcProofs.Spec.FullVal}
    (r : (∃ e ∈ st'.tags.val, e.1 = t) → BeamcProofs.Sim.FullRepr E.view (ρ t.val) x) (hf : ObjFacts st t x) :
    ObjFacts st' t x := by
  rcases branchFacts_new h with k | ⟨w, hw, ht, hz, sem⟩
  · exact hf.keep k
  by_cases e : t = w
  · subst e
    exact sem E ρ m x pv lt hm vw (r hw) hf
  · refine ⟨fun f hm' h1 => ?_, fun f hm' h1 => ?_⟩
    · exact hf.1 f ((ht f hm').resolve_right fun h2 => e (h1.symm.trans h2)) h1
    · exact hf.2 f ((hz f hm').resolve_right fun h2 => e (h1.symm.trans h2.1)) h1

/-- **A branch keeps `NodeFacts`**, at the environment the walk has there: its literal is true (`lt`), the epoch's memory
holds the view (`vw`), and the value nodes the new state's tag facts name are live (`live`, from `Cov`). -/
theorem nodeFacts_branch {ar ar' : Arena} {st st' : MState} {c : U32} {taken : Bool}
    (h : certcheck_mach.branch_facts ar st c taken = ok (ar', st'))
    (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar)) {E : WEnv} {ρ : Nat → BitVec 64} {m : BeamcProofs.Sim.Memory}
    (pv : PathVal (wArena ar) E ρ) (lt : LitTrue ρ c.val taken) (hm : E.memAt st.epoch.val = some m)
    (vw : ∀ a y, E.view.stable a = some y → BeamcProofs.Sim.Memory.words m a = some y)
    (live : ∀ e ∈ st'.tags.val, ((wArena ar)[e.1.val]?.any isValueNode) = true → E.live e.1.val)
    (nf : NodeFacts ar st E.valNode) : NodeFacts ar' st' E.valNode := by
  obtain ⟨rfl, -, -, -, -, -, htg⟩ := BeamcProofs.CertCheck.LiveWalk.branchFacts_tags h
  have hc : c.val < ar'.nodes.val.length := by
    have h' := h
    unfold certcheck_mach.branch_facts at h'
    obtain ⟨n, hn, -⟩ := (bind_eq_ok _ _ _).mp h'
    exact (List.getElem?_eq_some_iff.mp (BeamcProofs.CertCheck.ArenaFacts.get_ok hn)).1
  have tin : ∀ e ∈ st'.tags.val, e.1.val < ar'.nodes.val.length := fun e he => by
    rcases htg e he with h1 | h1
    · exact nf.tagsIn e h1
    · exact lt_of_le_of_lt (TagsWalk.reaches_le wf h1) hc
  refine ⟨tin, fun e he => ?_, fun e he => ?_, fun t v hv hvn => ?_⟩
  · rcases branchFacts_new h with k | ⟨w, ⟨f, hf, hfw⟩, -, hz, -⟩
    · exact nf.sizesIn e (k.2 e he)
    · rcases hz e he with h1 | ⟨h1, -⟩
      · exact nf.sizesIn e h1
      · rw [h1, ← hfw]; exact tin f hf
  · rcases branchFacts_new h with k | ⟨w, -, -, hz, -⟩
    · exact nf.sizesPos e (k.2 e he)
    · rcases hz e he with h1 | ⟨-, hp⟩
      · exact nf.sizesPos e h1
      · exact hp
  · refine branchFacts_obj h pv lt hm vw ?_ (nf.val t v hv hvn)
    rintro ⟨e, he, rfl⟩
    obtain ⟨t', v', h1, h2⟩ := pv.value e.1.val (live e he hv) hv
    rw [hvn] at h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
    exact h2

end BeamcProofs.CertCheck.FactVal

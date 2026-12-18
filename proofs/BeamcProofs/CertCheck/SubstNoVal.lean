import BeamcProofs.CertCheck.LiveRebuild
import BeamcProofs.CertCheck.Collect

/-!
# `subst` of a leaf-free address (SLOT-ADDR-NOVAL)

`gc_boundary` carries a root slot at `subst` of the slot's address. When the address reaches no
read leaf (`InReg` / `InFlags` / `InMem`) and only value nodes satisfying `L`, so does the result:
`rebuild` only rebuilds such a node's operations over the memoized results (`LiveRebuild`'s
cases; the leaf cases do not arise). With `L = False`: a carried root slot address reaches no
value node (`subst_noVal`), the SLOT-ADDR-NOVAL premise of `gcMach_of_site` for root slots.
-/

namespace BeamcProofs.CertCheck.SubstNoVal

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.LiveStep
open BeamcProofs.CertCheck.Rebuild
open BeamcProofs.CertCheck.AddReach
open BeamcProofs.CertCheck.LiveRebuild
open BeamcProofs.CertCheck.SubstMemo (KidsDone memo_get_mem RebuildSound)
open BeamcProofs.CertCheck.Collect (isReadLeaf)

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

local macro "okv " h:ident : tactic =>
  `(tactic| (have e := Result.ok_injective $h:ident
             simp only [Prod.mk.injEq] at e
             obtain ⟨e1, e2, e3⟩ := e
             subst e1 e2 e3))

/-- `c` is an operand of `x` (value node or not). -/
def KidA (A : WArena) (x c : Nat) : Prop :=
  ∃ w, A[x]? = some w ∧ ∃ k ∈ kidsW w, u k = c

/-- `x` reaches, through operands, no read leaf. -/
def NoLeaf (A : WArena) (x : Nat) : Prop :=
  ∀ y w, Relation.ReflTransGen (KidA A) x y → A[y]? = some w → isReadLeaf w = false

variable (L : Nat → Prop)

/-- The per-entry predicate for `subst_sound`: as `GoodL`, with `NoLeaf` of the entry in place of
`StateL` of the state. -/
def GoodN (ar : Arena) (st : MState) (x r : U32) : Prop :=
  x.val < ar.nodes.val.length ∧
    ∀ T st', Step (ar, st) (T, st') → T.overflow = false → T.nodes.val.length ≤ 4294967295 →
      BeamcProofs.SsaSym.W.Arena.WF (wArena T) → MachTree (wArena T) x.val → NoLeaf (wArena T) x.val →
      ReachL L (wArena T) r.val

theorem goodN_mono (ar : Arena) (st : MState) (ar' : Arena) (st' : MState)
    (x r : U32) (hs : Step (ar, st) (ar', st')) (hg : GoodN L ar st x r) : GoodN L ar' st' x r :=
  ⟨lt_of_lt_of_le hg.1 hs.1.1.length_le,
    fun T st2 hs2 no sm wf mt nl => hg.2 T st2 (step_trans _ _ _ hs hs2) no sm wf mt nl⟩

set_option maxHeartbeats 3000000 in
/-- **`rebuild` keeps `GoodN`** (the proof of `LiveRebuild.rebuild_goodL`, the read-leaf cases
excluded by `NoLeaf` instead of answered by `StateL`). -/
theorem rebuild_goodN (R : Reads) : RebuildSound (GoodN L) Step := by
  intro ar st memo top r ar' st' h
  have hstep := (rebuild_sound R (BeamcProofs.CertCheck.MemLeaf.memLeafOK R) ar st memo top r ar'
    st' h).1
  refine ⟨hstep, fun hrn hgood kd => ?_⟩
  unfold certcheck_mach.rebuild at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  have hlt : top.val < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp hn').1
  have dec := BeamcProofs.CertCheck.LeafDecode.leaf_decode ho
  refine ⟨lt_of_lt_of_le hlt hstep.1.1.length_le, fun T st2 hs2 no sm wf mt nl => ?_⟩
  have hsT : Step (ar, st) (T, st2) := step_trans _ _ _ hstep hs2
  have preT := hsT.1.1
  obtain ⟨w, hwT, hal, -, hklt, hkmt⟩ := machTree_inv mt
  have hwT0 := hwT
  have hwT' : (wArena T)[top.val]? = (wArena ar)[top.val]? := wArena_getElem?_of_lt preT hlt
  -- a memoized child's result reaches only `L` value nodes in `T`
  have kidR : ∀ (kids : Array U32 3#usize) (k : Nat) (hk : k < kids.val.length) (c i : U32),
      certcheck_mach.children n = ok kids → kids.val[k] = c → c ∈ kidsW w →
      certcheck_mach.m memo c = ok i → ReachL L (wArena T) i.val := by
    intro kids k hk c i hc hkc hmem hm
    subst hkc
    have hlen : top.val < T.nodes.val.length := lt_of_lt_of_le hlt preT.length_le
    have hne : kids.val[k] ≠ ssa_sym.sym.NONE := fun e => by
      have := hklt _ hmem; rw [e, none_val] at this; omega
    obtain ⟨v, hv, hvne⟩ := kd n kids hn hc k hk hne
    have hm' := m_of_ne hne hm
    rw [hm'] at hv
    have e := Result.ok_injective hv
    subst e
    exact (hgood _ (memo_get_mem hm' hvne)).2 T st2 hsT no sm wf (hkmt _ hmem)
      (fun y w' hy hw' => nl y w' (Relation.ReflTransGen.head ⟨w, hwT, _, hmem, rfl⟩ hy) hw')
  cases o with
  | some l =>
    have hwl : (wArena ar)[top.val]? = some (BeamcProofs.CertCheck.LeafDecode.leafW l) := by
      rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hn']
      simp [ofExtractedLeaf, dec]
    rw [hwT', hwl] at hwT
    cases hwT
    exfalso
    have := nl _ _ .refl hwT0
    cases l <;> simp [BeamcProofs.CertCheck.LeafDecode.leafW, isReadLeaf] at this
  | none =>
    have hd : decodeLeaf n = none := by simpa using dec
    have hw := w_plain hn' hd
    have hwTop : (wArena T)[top.val]? = some (ofExtracted n) := hwT'.trans hw
    rw [hwT', hw] at hwT
    cases hwT
    cases n with
    | Add a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have ra := kidR _ 0 (by simp [Array.make]) a i rfl (by simp [Array.make])
        (by simp [ofExtracted, kidsW, Array.make]) hi
      have rb := kidR _ 1 (by simp [Array.make]) b i1 rfl (by simp [Array.make])
        (by simp [ofExtracted, kidsW, Array.make]) hi1
      exact (add_reach (rl_closed L (At T)) (reach_at L ra rb) hop).2 T rfl hs2.1.1 (ovf_back hs2 no)
    | Sub a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have ra := kidR _ 0 (by simp [Array.make]) a i rfl (by simp [Array.make])
        (by simp [ofExtracted, kidsW, Array.make]) hi
      have rb := kidR _ 1 (by simp [Array.make]) b i1 rfl (by simp [Array.make])
        (by simp [ofExtracted, kidsW, Array.make]) hi1
      exact (add_reach (rl_closed L (At T)) (reach_at L ra rb) hop).2 T rfl hs2.1.1 (ovf_back hs2 no)
    | And a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have ra := kidR _ 0 (by simp [Array.make]) a i rfl (by simp [Array.make])
        (by simp [ofExtracted, kidsW, Array.make]) hi
      have rb := kidR _ 1 (by simp [Array.make]) b i1 rfl (by simp [Array.make])
        (by simp [ofExtracted, kidsW, Array.make]) hi1
      exact (alu_reach (rl_closed L (At T)) (rl_bin L (At T)) (reach_at L ra rb) hop).2 T rfl
        hs2.1.1 (ovf_back hs2 no)
    | Or a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have ra := kidR _ 0 (by simp [Array.make]) a i rfl (by simp [Array.make])
        (by simp [ofExtracted, kidsW, Array.make]) hi
      have rb := kidR _ 1 (by simp [Array.make]) b i1 rfl (by simp [Array.make])
        (by simp [ofExtracted, kidsW, Array.make]) hi1
      exact (alu_reach (rl_closed L (At T)) (rl_bin L (At T)) (reach_at L ra rb) hop).2 T rfl
        hs2.1.1 (ovf_back hs2 no)
    | Xor a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have ra := kidR _ 0 (by simp [Array.make]) a i rfl (by simp [Array.make])
        (by simp [ofExtracted, kidsW, Array.make]) hi
      have rb := kidR _ 1 (by simp [Array.make]) b i1 rfl (by simp [Array.make])
        (by simp [ofExtracted, kidsW, Array.make]) hi1
      exact (alu_reach (rl_closed L (At T)) (rl_bin L (At T)) (reach_at L ra rb) hop).2 T rfl
        hs2.1.1 (ovf_back hs2 no)
    | Mul a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have ra := kidR _ 0 (by simp [Array.make]) a i rfl (by simp [Array.make])
        (by simp [ofExtracted, kidsW, Array.make]) hi
      have rb := kidR _ 1 (by simp [Array.make]) b i1 rfl (by simp [Array.make])
        (by simp [ofExtracted, kidsW, Array.make]) hi1
      exact (alu_reach (rl_closed L (At T)) (rl_bin L (At T)) (reach_at L ra rb) hop).2 T rfl
        hs2.1.1 (ovf_back hs2 no)
    | Shift sc a k =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have ra := kidR _ 0 (by simp [Array.make]) a i rfl (by simp [Array.make]) (by simp [ofExtracted, kidsW, Array.make]) hi
      exact rl_node L (intern_at hint hs2 no) (by simp [decodeLeaf])
        (by simp [ofExtracted, isValueNode])
        (by intro c hc; simp [ofExtracted, kidsW] at hc; subst hc; exact ra)
    | SetCC c a b =>
      try dsimp only at h
      obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨n2, hn2, h⟩ := (bind_eq_ok _ _ _).mp h
      rw [in_flags_eq] at hn2
      have e2 := Result.ok_injective hn2
      subst e2
      obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨fa, hfa, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · -- a branch on the flags: the flags node `fl` (memoized `a`)
        obtain ⟨fl, hfl, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨n3, hn3, h⟩ := (bind_eq_ok _ _ _).mp h
        have hn3' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn3
        have rfa := kidR _ 0 (by simp [Array.make]) a fl rfl (by simp [Array.make]) (by simp [ofExtracted, kidsW, Array.make]) hfl
        by_cases hsub : ∃ p q, n3 = .Sub p q
        · obtain ⟨p, q, rfl⟩ := hsub
          try dsimp only at h
          obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
          okv h
          have ks := kid_sub hn3'
          have preW := wArena_prefix preT
          have rp : ReachL L (wArena T) p.val := fun y hy hv =>
            rfa y ((Reaches.of_prefix preW (Relation.ReflTransGen.single ks.1)).trans hy) hv
          have rq : ReachL L (wArena T) q.val := fun y hy hv =>
            rfa y ((Reaches.of_prefix preW (Relation.ReflTransGen.single ks.2)).trans hy) hv
          exact rl_node L (intern_at hint hs2 no) (by simp [decodeLeaf])
            (by simp [ofExtracted, isValueNode])
            (by intro k hk; simp [ofExtracted, kidsW] at hk; rcases hk with rfl | rfl
                · exact rp
                · exact rq)
        · split at h
          all_goals first
            | (exfalso; exact hsub ⟨_, _, by assumption⟩)
            | (exfalso; exact hsub ⟨_, _, rfl⟩)
            | (try dsimp only at h
               obtain ⟨ci0, hci0, h⟩ := (bind_eq_ok _ _ _).mp h
               obtain ⟨ci, ar1, himm, h⟩ := bind2 h
               obtain ⟨x1, ar2, hint, h⟩ := bind2 h
               okv h
               have hs1 : Step (ar1, st) (T, st2) := step_trans _ _ _
                 (step_of_grows (BeamcProofs.CertCheck.AddSound.intern_grows hint)) hs2
               unfold ssa_sym.sym.Arena.imm at himm
               have rci : ReachL L (wArena T) ci.val :=
                 rl_node L (intern_at himm hs1 no) (by simp [decodeLeaf])
                   (by simp [ofExtracted, isValueNode]) (by intro k hk; simp [ofExtracted, kidsW] at hk)
               obtain ⟨nv, ks⟩ := opaque_leaf certcheck_mach.OPQ_FLAGS_COND ci fl
               exact rl_built L (intern_at hint hs2 no) nv (fun k hk => by
                 rcases ks k hk with rfl | rfl
                 · exact rci
                 · exact rfa))
      · -- an ordinary compare
        obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
        okv h
        have ra := kidR _ 0 (by simp [Array.make]) a i rfl (by simp [Array.make])
          (by simp [ofExtracted, kidsW, Array.make]) hi
        have rb := kidR _ 1 (by simp [Array.make]) b i1 rfl (by simp [Array.make])
          (by simp [ofExtracted, kidsW, Array.make]) hi1
        exact rl_node L (intern_at hint hs2 no) (by simp [decodeLeaf])
          (by simp [ofExtracted, isValueNode])
          (by intro k hk; simp [ofExtracted, kidsW] at hk; rcases hk with rfl | rfl
              · exact ra
              · exact rb)
    | _ =>
      first
        | (simp [allowedW, ofExtracted] at hal; done)
        | (try dsimp only at h
           okc h
           exact reachL_node hwTop (by simp [ofExtracted, isValueNode]) (by simp [ofExtracted, kidsW]))


/-- **`subst` keeps `GoodN`.** -/
theorem subst_goodN (R : Reads) {ar : Arena} {st : MState} {n r : U32} {ar' : Arena} {st' : MState}
    (h : certcheck_mach.subst ar st n = ok (r, ar', st')) :
    Step (ar, st) (ar', st') ∧ (r ≠ ssa_sym.sym.NONE → GoodN L ar' st' n r) :=
  BeamcProofs.CertCheck.SubstMemo.subst_sound step_refl step_trans (goodN_mono L)
    (rebuild_goodN L R) h

end BeamcProofs.CertCheck.SubstNoVal

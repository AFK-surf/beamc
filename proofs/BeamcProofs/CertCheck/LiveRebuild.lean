import BeamcProofs.CertCheck.AddReach
import BeamcProofs.CertCheck.MemLeaf

/-!
# `rebuild` keeps `GoodL` (for `LiveCover`)

`RebuildSound (GoodL L) Step`: on a machine tree, a `rebuild` result reaches only value nodes the
state or the memoized children already reach (`L`). By node:
* read leaves: a register / the flags node / a memory write of the state, or a new non-value node
  (`Load`, the narrow-load `Opaque`, a `Fresh` is a register entry) over the rebuilt address;
* `Add` / `Sub` / ALU: `AddReach.add_reach` / `alu_reach` (the simplifiers only build `Imm` / `Add` /
  `Sub` / ALU nodes over what the operands reach);
* `Shift`, `SetCC`, the flags condition `Opaque`: one new non-value node over memoized children
  (or the flags node's `Sub` operands);
* value-side and `Load` / `Opaque` nodes are not on a machine tree.
-/

namespace BeamcProofs.CertCheck.LiveRebuild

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
open BeamcProofs.CertCheck.SubstMemo (KidsDone memo_get_mem RebuildSound)

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

local macro "okv " h:ident : tactic =>
  `(tactic| (have e := Result.ok_injective $h:ident
             simp only [Prod.mk.injEq] at e
             obtain ⟨e1, e2, e3⟩ := e
             subst e1 e2 e3))

variable (L : Nat → Prop)

theorem ovf_back {A T : Arena} {st st2 : MState} (hs : Step (A, st) (T, st2))
    (no : T.overflow = false) : A.overflow = false := by
  cases e : A.overflow
  · rfl
  · have := hs.1.2 e; rw [no] at this; cases this

/-- An interned node, read in a later arena without overflow. -/
theorem intern_at {A A' T : Arena} {n : BeamcCore.Opt.ssa_sym.sym.Node} {x : U32} {st st2 : MState}
    (h : ssa_sym.sym.Arena.intern A n = ok (x, A')) (hs : Step (A', st) (T, st2))
    (no : T.overflow = false) : T.nodes.val[x.val]? = some n :=
  (BeamcProofs.CertCheck.AddSound.intern_node h hs.1.1 (ovf_back hs no)).1

/-- An `Opaque` node, read leaves decoded, is no value node and has only its operands as children. -/
theorem opaque_leaf (k a b : U32) :
    isValueNode (ofExtractedLeaf (.Opaque k a b)) = false ∧
      ∀ c ∈ kidsW (ofExtractedLeaf (.Opaque k a b)), c = a ∨ c = b := by
  simp only [ofExtractedLeaf, decodeLeaf]
  split_ifs <;> simp [ofExtracted, kidsW, isValueNode]

/-- The memory leaf's children: the address. -/
theorem mem_children {n : BeamcCore.Opt.ssa_sym.sym.Node} {a : U32} {wd : U8}
    (dec : decodeLeaf n = (some (certcheck_mach.Leaf.Mem a wd)).map BeamcProofs.CertCheck.LeafDecode.leafW) :
    certcheck_mach.children n = ok (Array.make 3#usize [a, ssa_sym.sym.NONE, ssa_sym.sym.NONE]) := by
  obtain ⟨k0, a0, b0, rfl⟩ : ∃ k0 a0 b0, n = .Opaque k0 a0 b0 := by
    cases n <;> simp_all [decodeLeaf]
  simp only [decodeLeaf] at dec
  split_ifs at dec with h1 h2 h3
  · simp [Option.map, BeamcProofs.CertCheck.LeafDecode.leafW] at dec
  · simp [Option.map, BeamcProofs.CertCheck.LeafDecode.leafW] at dec
  · simp only [Option.map, BeamcProofs.CertCheck.LeafDecode.leafW, Option.some.injEq,
      WNode.InMem.injEq] at dec
    obtain ⟨rfl, -⟩ := dec
    have hb : b0 = ssa_sym.sym.NONE := by
      have e := none_val
      scalar_tac
    subst hb; rfl
  · simp at dec

/-- **`mem_read` returns a write of the state or a new non-value node over the address.** -/
theorem mem_read_reach {ar ar1 T : Arena} {st st2 : MState} {addr : U32} {wd : U8} {x1 : U32}
    (h : certcheck_mach.mem_read ar st addr wd = ok (x1, ar1)) (hs : Step (ar1, st) (T, st2))
    (no : T.overflow = false) (sl : StateL L T st) (ha : ReachL L (wArena T) addr.val)
    (hne : x1 ≠ ssa_sym.sym.NONE) : ReachL L (wArena T) x1.val := by
  unfold certcheck_mach.mem_read at h
  obtain ⟨bm, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · -- a NIF bitmap word: refused (`NONE`)
    okc h
    exact absurd rfl hne
  obtain ⟨rl, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · -- a word the runtime may have left in the address: refused (`NONE`, BITMAP-RT-LEAK)
    okc h
    exact absurd rfl hne
  obtain ⟨out, dn, hloop, h⟩ := bind2 h
  have post := BeamcProofs.CertCheck.MemRead.mem_read_loop_spec hloop
  split at h
  · rename_i hdn
    okc h
    obtain ⟨k, hk, hv, -, -⟩ := post.1 (by simpa using hdn) hne
    have := (sl.2.2 _ (List.getElem_mem hk)).2
    rw [hv] at this
    exact this
  · obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨e, ar2, himm, h⟩ := bind2 h
    split at h
    · exact rl_node L (intern_at h hs no) (by simp [decodeLeaf]) (by simp [ofExtracted, isValueNode])
        (by intro c hc; simp [ofExtracted, kidsW] at hc; subst hc; exact ha)
    · obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have hs1 : Step (ar2, st) (T, st2) :=
        step_trans _ _ _ (step_of_grows (BeamcProofs.CertCheck.AddSound.intern_grows h)) hs
      unfold ssa_sym.sym.Arena.imm at himm
      have re : ReachL L (wArena T) e.val :=
        rl_node L (intern_at himm hs1 no) (by simp [decodeLeaf]) (by simp [ofExtracted, isValueNode])
          (by intro c hc; simp [ofExtracted, kidsW] at hc)
      obtain ⟨nv, ks⟩ := opaque_leaf i3 addr e
      exact rl_built L (intern_at h hs no) nv (fun c hc => by
        rcases ks c hc with rfl | rfl
        · exact ha
        · exact re)

set_option maxHeartbeats 3000000 in
/-- **`rebuild` keeps `GoodL`.** -/
theorem rebuild_goodL (R : Reads) : RebuildSound (GoodL L) Step := by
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
  refine ⟨lt_of_lt_of_le hlt hstep.1.1.length_le, fun T st2 hs2 no sm wf mt sl => ?_⟩
  have hsT : Step (ar, st) (T, st2) := step_trans _ _ _ hstep hs2
  have preT := hsT.1.1
  obtain ⟨w, hwT, hal, -, hklt, hkmt⟩ := machTree_inv mt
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
      (stateL_sub (a := (ar, st)) (b := (ar', st')) hstep sl)
  cases o with
  | some l =>
    have hwl : (wArena ar)[top.val]? = some (BeamcProofs.CertCheck.LeafDecode.leafW l) := by
      rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hn']
      simp [ofExtractedLeaf, dec]
    rw [hwT', hwl] at hwT
    cases hwT
    cases l with
    | Reg rg =>
      obtain ⟨-, hold⟩ := reg_get_holds h
      exact sl.1 _ _ hold
    | Flags =>
      try dsimp only at h
      split at h
      · obtain ⟨⟨x1, ar1⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
        okv h
        exact sl.2.1 hrn
      · okc h
        exact sl.2.1 hrn
    | Mem a wd =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have ra := kidR _ 0 (by simp [Array.make]) a i (mem_children dec) (by simp [Array.make])
        (by simp [Array.make, BeamcProofs.CertCheck.LeafDecode.leafW, kidsW]) hi
      exact mem_read_reach L hm hs2 no sl ra hrn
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
          split at h
          · obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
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
          · obtain ⟨ci0, hci0, h⟩ := (bind_eq_ok _ _ _).mp h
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
              · exact rfa)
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

/-- **`subst` keeps `GoodL`**: an accepted substitution's result reaches only value nodes the state
already reaches. -/
theorem subst_goodL (R : Reads) {ar : Arena} {st : MState} {n r : U32} {ar' : Arena} {st' : MState}
    (h : certcheck_mach.subst ar st n = ok (r, ar', st')) :
    Step (ar, st) (ar', st') ∧ (r ≠ ssa_sym.sym.NONE → GoodL L ar' st' n r) :=
  BeamcProofs.CertCheck.SubstMemo.subst_sound step_refl step_trans (goodL_mono L)
    (rebuild_goodL L R) h

end BeamcProofs.CertCheck.LiveRebuild

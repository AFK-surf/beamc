import BeamcProofs.CertCheck.LiveRebuild
import BeamcProofs.CertCheck.Walk

/-!
# `apply_writes` puts nodes of its arena in the state (LV; EVENT-REST's STATE-IN-ARENA, CUT-P-ENDS' END-WORDS)

`Coh.Good` speaks of the node a substitution was asked for, not of the node it returns. `subst_lt`: the returned node is
in the arena, when the state's own nodes are (`InArena`): a read leaf returns a node of the state or a new one, the
simplifiers return an operand or an interned node (`AddReach.add_reach` at the predicate "is a node").
`applyWrites_inArena`: an accepted `apply_writes` keeps `InArena`.
-/

namespace BeamcProofs.CertCheck.SubstBound

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok sidx_ok push_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.LiveStep
open BeamcProofs.CertCheck.LiveRebuild (ovf_back intern_at)
open BeamcProofs.CertCheck.Rebuild
open BeamcProofs.CertCheck.AddReach
open BeamcProofs.CertCheck.SubstMemo (KidsDone memo_get_mem RebuildSound)
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Walk (InArena)

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

local macro "okv " h:ident : tactic =>
  `(tactic| (have e := Result.ok_injective $h:ident
             simp only [Prod.mk.injEq] at e
             obtain ⟨e1, e2, e3⟩ := e
             subst e1 e2 e3))

theorem lt_of_node {T : Arena} {x : Nat} {n : BeamcCore.Opt.ssa_sym.sym.Node} (h : T.nodes.val[x]? = some n) :
    x < T.nodes.val.length := (List.getElem?_eq_some_iff.mp h).1

/-- `x` is a node of the arena. -/
def In (T : Arena) (x : U32) : Prop := x.val < T.nodes.val.length

theorem in_closed (C : Arena → Prop) : Closed C In :=
  ⟨fun _ _ _ _ _ h _ _ => lt_of_node h, fun _ _ _ _ _ h _ _ => lt_of_node h, fun _ _ _ _ h => lt_of_node h⟩

theorem in_bin (C : Arena → Prop) : ∀ T, C T → ∀ (id a b : U32) (n : BeamcCore.Opt.ssa_sym.sym.Node),
    T.nodes.val[id.val]? = some n → AluNode n a b → In T a → In T b → In T id :=
  fun _ _ _ _ _ _ h _ _ _ => lt_of_node h

/-- What an operand reaches, in a well formed later arena where the operand is a node, is a node. -/
theorem in_reach {ar T : Arena} {a b : U32} (wf : Arena.WF (wArena T)) (ha : In T a) (hb : In T b) :
    ∀ t : U32, (Reaches (wArena ar) a.val t.val ∨ Reaches (wArena ar) b.val t.val) → Later (At T) In ar t := by
  intro t ht T' hT pre _
  cases hT
  have preW := wArena_prefix pre
  rcases ht with ht | ht
  · exact lt_of_le_of_lt (Reaches.le wf (Reaches.of_prefix preW ht)) ha
  · exact lt_of_le_of_lt (Reaches.le wf (Reaches.of_prefix preW ht)) hb

/-- The state's registers, flags node and memory writes are nodes of `T`. -/
def Low (T : Arena) (st : MState) : Prop :=
  (∀ r x, RegHolds st r x → x < T.nodes.val.length) ∧
  (st.flags ≠ ssa_sym.sym.NONE → st.flags.val < T.nodes.val.length) ∧
  (∀ e ∈ st.mem.val, e.2.2.val < T.nodes.val.length)

theorem low_of_inArena {ar : Arena} {st : MState} (h : InArena (ar, st)) : Low ar st :=
  ⟨h.1.2.1, fun hf => h.1.2.2.resolve_left hf, fun e he => (h.2.1 e he).2⟩

/-- The per-entry predicate for `subst_sound`: the result is a node of every later well formed arena whose state is
in it. -/
def GoodB (ar : Arena) (st : MState) (_x r : U32) : Prop :=
  ∀ T st2, Step (ar, st) (T, st2) → T.overflow = false → Arena.WF (wArena T) → Low T st2 → In T r

theorem goodB_mono (ar : Arena) (st : MState) (ar' : Arena) (st' : MState) (x r : U32)
    (hs : Step (ar, st) (ar', st')) (hg : GoodB ar st x r) : GoodB ar' st' x r :=
  fun T st2 hs2 no wf sl => hg T st2 (step_trans _ _ _ hs hs2) no wf sl

/-- **`mem_read` returns a write of the state or a new node.** -/
theorem mem_read_lt {ar ar1 T : Arena} {st st2 : MState} {addr : U32} {wd : U8} {x1 : U32}
    (h : certcheck_mach.mem_read ar st addr wd = ok (x1, ar1)) (hs : Step (ar1, st) (T, st2))
    (no : T.overflow = false) (sl : ∀ e ∈ st.mem.val, e.2.2.val < T.nodes.val.length)
    (hne : x1 ≠ ssa_sym.sym.NONE) : In T x1 := by
  unfold certcheck_mach.mem_read at h
  obtain ⟨bm, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · okc h
    exact absurd rfl hne
  obtain ⟨rl, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · okc h
    exact absurd rfl hne
  obtain ⟨out, dn, hloop, h⟩ := bind2 h
  have post := BeamcProofs.CertCheck.MemRead.mem_read_loop_spec hloop
  split at h
  · rename_i hdn
    okc h
    obtain ⟨k, hk, hv, -, -⟩ := post.1 (by simpa using hdn) hne
    have := sl _ (List.getElem_mem hk)
    rw [hv] at this
    exact this
  · obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨e, ar2, himm, h⟩ := bind2 h
    split at h
    · exact lt_of_node (intern_at h hs no)
    · obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
      exact lt_of_node (intern_at h hs no)

set_option maxHeartbeats 3000000 in
/-- **`rebuild` returns a node.** -/
theorem rebuild_goodB (R : Reads) : RebuildSound GoodB Step := by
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
  intro T st2 hs2 no wf sl
  have hsT : Step (ar, st) (T, st2) := step_trans _ _ _ hstep hs2
  have preT := hsT.1.1
  have topT : In T top := lt_of_lt_of_le hlt preT.length_le
  have hwT' : (wArena T)[top.val]? = (wArena ar)[top.val]? := wArena_getElem?_of_lt preT hlt
  -- a memoized child's result is a node of `T`
  have kidR : ∀ (w : WNode) (kids : Array U32 3#usize) (k : Nat) (hk : k < kids.val.length) (c i : U32),
      (wArena T)[top.val]? = some w → isValueNode w = false →
      certcheck_mach.children n = ok kids → kids.val[k] = c → c ∈ kidsW w →
      certcheck_mach.m memo c = ok i → In T i := by
    intro w kids k hk c i hw nv hc hkc hmem hm
    subst hkc
    have clt : kids.val[k].val < top.val := Kid.lt wf ⟨w, hw, nv, _, hmem, rfl⟩
    have hne : kids.val[k] ≠ ssa_sym.sym.NONE := fun e => by
      rw [e, none_val] at clt; scalar_tac
    obtain ⟨v, hv, hvne⟩ := kd n kids hn hc k hk hne
    have hm' := m_of_ne hne hm
    rw [hm'] at hv
    have e := Result.ok_injective hv
    subst e
    exact hgood _ (memo_get_mem hm' hvne) T st2 hsT no wf sl
  cases o with
  | some l =>
    cases l with
    | Reg rg =>
      obtain ⟨-, hold⟩ := reg_get_holds h
      exact sl.1 _ _ (hs2.2.1 _ _ hold)
    | Flags =>
      try dsimp only at h
      split at h
      · obtain ⟨⟨x1, ar1⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
        okv h
        have e := hs2.2.2.1 hrn
        have l := sl.2.1 (by rw [e]; exact hrn)
        rw [e] at l
        exact l
      · okc h
        have e := hs2.2.2.1 hrn
        have l := sl.2.1 (by rw [e]; exact hrn)
        rw [e] at l
        exact l
    | Mem a wd =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have em := hs2.2.2.2.1
      exact mem_read_lt hm hs2 no (fun e he => sl.2.2 e (by rw [em]; exact he)) hrn
  | none =>
    have hd : decodeLeaf n = none := by simpa using dec
    have hw := w_plain hn' hd
    have hwT := hwT'.trans hw
    cases n with
    | Add a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have ra := kidR _ _ 0 (by simp [Array.make]) a i hwT (by simp [ofExtracted, isValueNode]) rfl
        (by simp [Array.make]) (by simp [ofExtracted, kidsW, Array.make]) hi
      have rb := kidR _ _ 1 (by simp [Array.make]) b i1 hwT (by simp [ofExtracted, isValueNode]) rfl
        (by simp [Array.make]) (by simp [ofExtracted, kidsW, Array.make]) hi1
      exact (add_reach (in_closed (At T)) (in_reach wf ra rb) hop).2 T rfl hs2.1.1 (ovf_back hs2 no)
    | Sub a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have ra := kidR _ _ 0 (by simp [Array.make]) a i hwT (by simp [ofExtracted, isValueNode]) rfl
        (by simp [Array.make]) (by simp [ofExtracted, kidsW, Array.make]) hi
      have rb := kidR _ _ 1 (by simp [Array.make]) b i1 hwT (by simp [ofExtracted, isValueNode]) rfl
        (by simp [Array.make]) (by simp [ofExtracted, kidsW, Array.make]) hi1
      exact (add_reach (in_closed (At T)) (in_reach wf ra rb) hop).2 T rfl hs2.1.1 (ovf_back hs2 no)
    | And a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have ra := kidR _ _ 0 (by simp [Array.make]) a i hwT (by simp [ofExtracted, isValueNode]) rfl
        (by simp [Array.make]) (by simp [ofExtracted, kidsW, Array.make]) hi
      have rb := kidR _ _ 1 (by simp [Array.make]) b i1 hwT (by simp [ofExtracted, isValueNode]) rfl
        (by simp [Array.make]) (by simp [ofExtracted, kidsW, Array.make]) hi1
      exact (alu_reach (in_closed (At T)) (in_bin (At T)) (in_reach wf ra rb) hop).2 T rfl hs2.1.1
        (ovf_back hs2 no)
    | Or a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have ra := kidR _ _ 0 (by simp [Array.make]) a i hwT (by simp [ofExtracted, isValueNode]) rfl
        (by simp [Array.make]) (by simp [ofExtracted, kidsW, Array.make]) hi
      have rb := kidR _ _ 1 (by simp [Array.make]) b i1 hwT (by simp [ofExtracted, isValueNode]) rfl
        (by simp [Array.make]) (by simp [ofExtracted, kidsW, Array.make]) hi1
      exact (alu_reach (in_closed (At T)) (in_bin (At T)) (in_reach wf ra rb) hop).2 T rfl hs2.1.1
        (ovf_back hs2 no)
    | Xor a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have ra := kidR _ _ 0 (by simp [Array.make]) a i hwT (by simp [ofExtracted, isValueNode]) rfl
        (by simp [Array.make]) (by simp [ofExtracted, kidsW, Array.make]) hi
      have rb := kidR _ _ 1 (by simp [Array.make]) b i1 hwT (by simp [ofExtracted, isValueNode]) rfl
        (by simp [Array.make]) (by simp [ofExtracted, kidsW, Array.make]) hi1
      exact (alu_reach (in_closed (At T)) (in_bin (At T)) (in_reach wf ra rb) hop).2 T rfl hs2.1.1
        (ovf_back hs2 no)
    | Mul a b =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      have ra := kidR _ _ 0 (by simp [Array.make]) a i hwT (by simp [ofExtracted, isValueNode]) rfl
        (by simp [Array.make]) (by simp [ofExtracted, kidsW, Array.make]) hi
      have rb := kidR _ _ 1 (by simp [Array.make]) b i1 hwT (by simp [ofExtracted, isValueNode]) rfl
        (by simp [Array.make]) (by simp [ofExtracted, kidsW, Array.make]) hi1
      exact (alu_reach (in_closed (At T)) (in_bin (At T)) (in_reach wf ra rb) hop).2 T rfl hs2.1.1
        (ovf_back hs2 no)
    | Shift sc a k =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      exact lt_of_node (intern_at hint hs2 no)
    | Load a k =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
      okv h
      exact lt_of_node (intern_at hint hs2 no)
    | Opaque o a b =>
      try dsimp only at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · split at h
        · okc h
          exact absurd rfl hrn
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · okc h
          exact absurd rfl hrn
        iterate 9 obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
        okv h
        exact lt_of_node (intern_at hint hs2 no)
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
        okv h
        exact lt_of_node (intern_at hint hs2 no)
    | SetCC c a b =>
      try dsimp only at h
      obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨n2, hn2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨fa, hfa, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨fl, hfl, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨n3, hn3, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        all_goals (try split at h)
        all_goals first
          | (try dsimp only at h
             obtain ⟨ci0, hci0, h⟩ := (bind_eq_ok _ _ _).mp h
             obtain ⟨ci, ar1, himm, h⟩ := bind2 h
             obtain ⟨x1, ar2, hint, h⟩ := bind2 h
             okv h
             exact lt_of_node (intern_at hint hs2 no))
          | (try dsimp only at h
             obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
             okv h
             exact lt_of_node (intern_at hint hs2 no))
      · obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
        okv h
        exact lt_of_node (intern_at hint hs2 no)
    | _ =>
      first
        | (try dsimp only at h
           okc h
           exact absurd rfl hrn)
        | (try dsimp only at h
           okc h
           exact topT)

/-- Along an `SStep` the state stays in its arena. -/
theorem inArena_sstep {a b : Arena × MState} (s : SStep a b) (no : b.1.overflow = false) (h : InArena a) :
    InArena b :=
  ⟨(s.2 h.1 no).1, BeamcProofs.CertCheck.Walk.belowM_mono s.1 h.2.1,
    BeamcProofs.CertCheck.Walk.regionBelow_mono s.1 h.2.2⟩

theorem wf_back {a b : Arena × MState} (s : Step a b) (h : Arena.WF (wArena b.1)) : Arena.WF (wArena a.1) :=
  fun i n hi => h i n (BeamcProofs.CertCheck.AddSound.prefix_getElem? (wArena_prefix s.1.1) hi)

/-- **An accepted substitution's result is a node.** -/
theorem subst_lt (R : Reads) {ar : Arena} {st : MState} {n r : U32} {ar' : Arena} {st' : MState}
    (h : certcheck_mach.subst ar st n = ok (r, ar', st')) (ia : InArena (ar, st))
    (no : ar'.overflow = false) (wf : Arena.WF (wArena ar')) (hr : r ≠ ssa_sym.sym.NONE) :
    r.val < ar'.nodes.val.length :=
  (BeamcProofs.CertCheck.SubstMemo.subst_sound step_refl step_trans goodB_mono (rebuild_goodB R) h).2 hr
    ar' st' (step_refl _) no wf (low_of_inArena (inArena_sstep (substS R h).1 no ia))

/-- **… and `subst_flags`'s.** -/
theorem substFlags_lt (R : Reads) {ar : Arena} {st : MState} {n v : U32} {ar' : Arena} {st' : MState}
    (h : certcheck_mach.subst_flags ar st n = ok (v, ar', st')) (ia : InArena (ar, st))
    (no : ar'.overflow = false) (wf : Arena.WF (wArena ar')) (hv : v ≠ ssa_sym.sym.NONE) :
    v.val < ar'.nodes.val.length := by
  rcases (substFlags R h).2 hv with ⟨_, _, _, _, -, hn, -⟩ | ⟨_, _, _, _, -, hn, -⟩ |
      ⟨_, _, _, _, -, hn, -⟩ | ⟨n1, hn, ns, na, nm, -⟩
  · exact lt_of_node (hn no)
  · exact lt_of_node (hn no)
  · exact lt_of_node (hn no)
  unfold certcheck_mach.subst_flags at h
  obtain ⟨n2, hn2, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn2' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn2
  rw [hn] at hn2'
  cases hn2'
  cases n1
  case Add a b => exact absurd rfl (na a b)
  case Sub a b => exact absurd rfl (ns a b)
  case Mul a b => exact absurd rfl (nm a b)
  all_goals exact subst_lt R h ia no wf hv

open BeamcProofs.CertCheck.ApplyWrites (writeVal writeAddr loc_eq_flags) in
theorem writeVal_lt (R : Reads) {ar ar' : Arena} {st st' : MState} {w : SegWrite} {v : U32}
    (h : certcheck_mach.write_val ar st w = ok (v, ar', st')) (ia : InArena (ar, st))
    (no : ar'.overflow = false) (wf : Arena.WF (wArena ar')) (hv : v ≠ ssa_sym.sym.NONE) :
    v.val < ar'.nodes.val.length := by
  by_cases hn : w.val = ssa_sym.sym.NONE
  · obtain ⟨-, k, hk⟩ := ((writeVal R h).2.1 hn).2 no
    exact lt_of_node hk
  unfold certcheck_mach.write_val at h
  rw [if_neg hn] at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact substFlags_lt R h ia no wf hv
  · exact subst_lt R h ia no wf hv

theorem writeAddr_lt (R : Reads) {ar ar' : Arena} {st st' : MState} {w : SegWrite} {a : U32}
    (h : certcheck_mach.write_addr ar st w = ok (a, ar', st')) (ia : InArena (ar, st))
    (no : ar'.overflow = false) (wf : Arena.WF (wArena ar')) (ha : a ≠ ssa_sym.sym.NONE) :
    a.val = 0 ∨ a.val < ar'.nodes.val.length := by
  unfold certcheck_mach.write_addr at h
  split at h
  · okc h; exact .inl rfl
  · exact .inr (subst_lt R h ia no wf ha)
  · okc h; exact .inl rfl

/-- What loop 0 collects: value nodes and address nodes (`0` for a write that has no address). -/
def Coll (ar : Arena) (vals addrs : List U32) : Prop :=
  (∀ v ∈ vals, v ≠ ssa_sym.sym.NONE → v.val < ar.nodes.val.length) ∧
    ∀ a ∈ addrs, a ≠ ssa_sym.sym.NONE → a.val = 0 ∨ a.val < ar.nodes.val.length

theorem Coll.mono {ar ar' : Arena} {vs ads : List U32} (h : Coll ar vs ads) (pre : ar.nodes.val <+: ar'.nodes.val) :
    Coll ar' vs ads :=
  ⟨fun v hv hn => lt_of_lt_of_le (h.1 v hv hn) pre.length_le,
    fun a ha hn => (h.2 a ha hn).imp id fun l => lt_of_lt_of_le l pre.length_le⟩

open BeamcProofs.CertCheck.ApplyWrites (writeVal writeAddr) in
set_option maxHeartbeats 3000000 in
/-- **Loop 0 collects nodes.** -/
theorem loop0_lt (R : Reads) {ar : Arena} {st : MState} {ws : Slice SegWrite} (ia : InArena (ar, st))
    {y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool}
    (h : certcheck_mach.apply_writes_loop0 ar st ws (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.new U32) true 0#usize = ok y) :
    y.1.overflow = false → Arena.WF (wArena y.1) → Coll y.1 y.2.2.1.val y.2.2.2.1.val := by
  unfold certcheck_mach.apply_writes_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool × Usize =>
      SStep (ar, st) (x.1, x.2.1) ∧
        (x.1.overflow = false → Arena.WF (wArena x.1) → Coll x.1 x.2.2.1.val x.2.2.2.1.val))
    (fun y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool =>
      y.1.overflow = false → Arena.WF (wArena y.1) → Coll y.1 y.2.2.1.val y.2.2.2.1.val)
    ?cont ?done _ _ ⟨sstep_refl _, fun _ _ => ⟨fun v hv => (by simp at hv), fun v hv => (by simp at hv)⟩⟩ h
  case done =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ y ⟨-, hs⟩ hb
    dsimp only at hs
    unfold certcheck_mach.apply_writes_loop0.body at hb
    change (if i < Slice.len ws then if ok1 = true then _ else _ else _) = _ at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok : ok1 = true
      · rw [if_pos hok] at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        okc hb
      · rw [if_neg hok] at hb; okc hb
        exact hs
    · rw [if_neg hlt] at hb; okc hb
      exact hs
  case cont =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ x' ⟨s0, hs⟩ hb
    dsimp only at s0 hs
    unfold certcheck_mach.apply_writes_loop0.body at hb
    change (if i < Slice.len ws then if ok1 = true then _ else _ else _) = _ at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok : ok1 = true
      · rw [if_pos hok] at hb
        obtain ⟨w, hw, hb1⟩ := (bind_eq_ok _ _ _).mp hb
        clear hb
        obtain ⟨⟨v, ar1, st1⟩, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb1
        try dsimp only at hb
        obtain ⟨⟨a, ar2, st2⟩, ha, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨s1, -, -⟩ := writeVal R hv
        obtain ⟨s2, -⟩ := writeAddr R ha
        obtain ⟨⟨ar3, st3, ok2⟩, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨vals1, hvals, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨addrs1, haddrs, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        have hv' := push_ok _ _ _ hvals
        have ha' := push_ok _ _ _ haddrs
        okc hb
        have hst : ar3 = ar2 ∧ st3 = st2 := by
          split at hok2
          · okc hok2; exact ⟨rfl, rfl⟩
          · split at hok2
            · okc hok2; exact ⟨rfl, rfl⟩
            · obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              obtain ⟨⟨m, b1⟩, hb1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              okc hok2
              split at hb1
              · okc hb1; exact ⟨rfl, rfl⟩
              · obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                split at hb1
                · okc hb1; exact ⟨rfl, rfl⟩
                · obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  okc hb1; exact ⟨rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := hst
        have s12 := sstep_trans _ _ _ s1 s2
        refine ⟨sstep_trans _ _ _ s0 s12, fun no wf => ?_⟩
        dsimp only at no wf ⊢
        have no1 := ovf_back s2.1 no
        have wf1 := wf_back (a := (ar1, st1)) s2.1 wf
        have no0 := ovf_back s1.1 no1
        have iaC := inArena_sstep s0 no0 ia
        have ia1 := inArena_sstep s1 no1 iaC
        have c0 := (hs no0 (wf_back (a := (arC, stC)) s1.1 wf1)).mono s12.1.1.1
        rw [hv', ha']
        refine ⟨fun x hx hn => ?_, fun x hx hn => ?_⟩
        · rcases List.mem_append.mp hx with hx | hx
          · exact c0.1 x hx hn
          · obtain rfl := List.mem_singleton.mp hx
            exact lt_of_lt_of_le (writeVal_lt R hv iaC no1 wf1 hn) s2.1.1.1.length_le
        · rcases List.mem_append.mp hx with hx | hx
          · exact c0.2 x hx hn
          · obtain rfl := List.mem_singleton.mp hx
            exact writeAddr_lt R ha ia1 no wf hn
      · rw [if_neg hok] at hb; okc hb
    · rw [if_neg hlt] at hb; okc hb

open BeamcProofs.CertCheck.ApplyWrites (loop0_spec loop1_spec memList) in
set_option maxHeartbeats 1000000 in
/-- **An accepted `apply_writes` keeps the state in its arena.** -/
theorem applyWrites_inArena (R : Reads) {ar ar' : Arena} {st st' : MState} {ws : Slice SegWrite}
    (ia : InArena (ar, st)) (no : ar'.overflow = false) (wf : Arena.WF (wArena ar'))
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st')) : InArena (ar', st') := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st2, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  subst ok1 ar1 st2
  obtain ⟨cv, ca⟩ := loop0_lt R ia h0 no wf
  obtain ⟨s01, hpost⟩ := loop0_spec R ia.1 h0
  dsimp only at s01 hpost cv ca
  obtain ⟨hlv, hla, hok, -⟩ := hpost rfl
  have ia1 : InArena (ar', st1) := inArena_sstep s01 no ia
  obtain ⟨-, ⟨-, rs⟩, srt2, hmem, hreg, hfl⟩ := loop1_spec ia1.1.1 hlv hla h1
  have val : ∀ k (hk : k < vals.val.length), vals.val[k].val < ar'.nodes.val.length := fun k hk =>
    cv _ (List.getElem_mem hk) (hok k hk (by omega) (by omega)).1
  refine ⟨⟨srt2, fun r x hx => ?_, ?_⟩, fun e he => ?_, ?_⟩
  · rcases hreg r x hx with ⟨k, hk, -, rfl⟩ | ⟨-, hx1⟩
    · exact val k hk
    · exact ia1.1.2.1 r x hx1
  · rcases hfl with ⟨k, hk, -, e⟩ | ⟨-, e⟩
    · right; show st'.flags.val < _; rw [e]; exact val k hk
    · show st'.flags = _ ∨ st'.flags.val < _; rw [e]; exact ia1.1.2.2
  · have he' : e ∈ st1.mem.val ++ memList (ws.val.take ws.val.length) (vals.val.take ws.val.length)
        (addrs.val.take ws.val.length) := by rw [← hmem]; exact he
    rcases List.mem_append.mp he' with hm | hm
    · exact ia1.2.1 e hm
    · unfold memList at hm
      rw [List.take_of_length_le (le_refl _), List.take_of_length_le (le_of_eq hlv),
        List.take_of_length_le (le_of_eq hla)] at hm
      obtain ⟨p, hp, hpe⟩ := List.mem_filterMap.mp hm
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      simp only [List.length_zip] at hk
      have k1 : k < ws.val.length := by omega
      have k2 : k < vals.val.length := by omega
      have k3 : k < addrs.val.length := by omega
      simp only [List.getElem_zip] at hpe
      obtain ⟨-, -, hw⟩ := hok k k2 k3 k1
      split at hpe
      · rename_i an wd hloc
        rw [hloc] at hw
        have hne := hw.2.1
        cases Option.some.inj hpe
        have l1 := val k k2
        refine ⟨?_, l1⟩
        rcases ca _ (List.getElem_mem k3) hne with z | l
        · show addrs.val[k].val < _
          rw [z]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) l1
        · exact l
      · cases hpe
  · obtain ⟨-, -, e3, -, -, e6, e7, -, -, -, -, -, -, -, e15⟩ := rs
    exact ⟨fun hr => by
        have hr' : st'.room > 0#i64 := hr
        rw [e7] at hr'
        show st'.heap0.val < _
        rw [e6]; exact ia1.2.2.1 hr',
      fun t ht => by
        have ht' : t ∈ st'.terms.val := ht
        rw [e3] at ht'
        exact ia1.2.2.2.1 t ht',
      fun b hb => by
        have hb' : b ∈ st'.ctx_slots.val := hb
        rw [e15] at hb'
        exact ia1.2.2.2.2 b hb'⟩

end BeamcProofs.CertCheck.SubstBound

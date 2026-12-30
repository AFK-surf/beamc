import BeamcProofs.CertCheck.BootRun

/-!
# What a path's preamble builds at any cut (rule 12, CUT-P-ENDS)

`BootRun.startRun_entry` reads the entry cut's preamble. This file reads every cut's, for a contract whose
meanings are simple (`SimpleMean`: `Val u` or an entry word, all that the checker lets a cut's end leave, and all
that `entry_ok` lets the entry have) and an invariant without facts (`cut_format_ok`): `startRun_words`.

* a register binds the node of a contract location at that register (`LocReg`), or is the heap-top register's
  `Fresh`;
* a memory entry is a contract location's `[SpEntry + off]` or `[Ctx + off]` with that location's node (`LocMem`);
* a start term is the `Val u` node of a `Term`-lane value that the contract names.

Consumer: the run clause of `CutContract` at a cut that a path ends in (`StepW`'s `.plain` clause).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.StartWords

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds wArena ofExtractedLeaf)
open BeamcProofs.CertCheck.RegFile (Sorted reg_set_spec reg_get_spec)
open BeamcProofs.RouteB.Cut.Wexpand (Grows prefix_get wexpand_sound_of)
open BeamcProofs.CertCheck.BootEntry (wexpand_val ValSelf valSelf_mono rowSound_valSelf start_term_spec)
open BeamcProofs.CertCheck.AddSound (SumVal)
open BeamcProofs.CertCheck.LiveStep (ReachL)
open BeamcProofs.CertCheck.EvalStable (kidsW)
open BeamcProofs.SsaSym.W (isValueNode)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev Node := BeamcCore.Opt.ssa_sym.sym.Node
abbrev MachLoc := BeamcCore.Opt.certfmt.MachLoc
abbrev LocMeaning := BeamcCore.Opt.certfmt.LocMeaning

/-- A contract meaning with a node of its own: a source value or an entry word. -/
def SimpleMean (m : LocMeaning) : Prop := (∃ lane u, m = .Val lane (.Val u)) ∨ ∃ reg, m = .EntryWord reg

/-- Node `x` is meaning `m`'s: `Val u`, or the entry word's `Csr`. -/
def MeanNode (A : Arena) (m : LocMeaning) (x : Nat) : Prop :=
  (∃ lane u, m = .Val lane (.Val u) ∧ A.nodes.val[x]? = some (.Val u)) ∨
    ∃ reg, m = .EntryWord reg ∧ A.nodes.val[x]? = some (.Csr (UScalar.cast .U8 reg))

theorem MeanNode.mono {A A' : Arena} {m x} (p : A.nodes.val <+: A'.nodes.val) (h : MeanNode A m x) :
    MeanNode A' m x := by
  rcases h with ⟨lane, u, e, h⟩ | ⟨reg, e, h⟩
  · exact Or.inl ⟨lane, u, e, prefix_get p h⟩
  · exact Or.inr ⟨reg, e, prefix_get p h⟩

/-- A memory location's base node and displacement (`loc_node`). -/
def locLeaf : MachLoc → Option (Node × BitVec 64)
  | .Reg _ => none
  | .Slot off => some (.SpEntry, (IScalar.hcast .U64 (IScalar.cast .I64 off) : U64).bv)
  | .CtxWord off => some (.Ctx, (UScalar.cast .U64 off).bv)

/-- Register `r` binds `x`, the node of a contract location at `r`. -/
def LocReg (A : Arena) (locs : List (MachLoc × LocMeaning)) (r x : Nat) : Prop :=
  ∃ (rg : U32) (m : LocMeaning), (.Reg rg, m) ∈ locs ∧ rg.val = r ∧ MeanNode A m x

/-- The memory entry of a contract location `[base + d]`: 8 bytes, the location's node, an address that is
the base's word plus `d` in every later arena and reaches no value node. -/
def LocMem (A : Arena) (locs : List (MachLoc × LocMeaning)) (x : U32 × U8 × U32) : Prop :=
  x.2.1 = 8#u8 ∧ ∃ (l : MachLoc) (m : LocMeaning) (leaf : Node) (d : BitVec 64) (c : U32), (l, m) ∈ locs ∧
    locLeaf l = some (leaf, d) ∧
    (A.overflow = false → MeanNode A m x.2.2.val ∧ A.nodes.val[c.val]? = some leaf) ∧
    (∀ (ρ : Nat → BitVec 64) (T : Arena), SumVal ρ T → A.nodes.val <+: T.nodes.val → A.overflow = false →
      ρ x.1.val = ρ c.val + d) ∧
    ∀ T : Arena, A.nodes.val <+: T.nodes.val → A.overflow = false →
      x.1.val < T.nodes.val.length ∧ ReachL (fun _ => False) (wArena T) x.1.val

/-- A start term is the `Val u` node of a `Term`-lane value that the contract names. -/
def LocTerm (A : Arena) (f : BeamcCore.Opt.ssa.SsaFunction) (locs : List (MachLoc × LocMeaning)) (t : U32) : Prop :=
  ∃ (l : MachLoc) (lane : U8) (u : U32), (l, .Val lane (.Val u)) ∈ locs ∧
    f.val_types.val[u.val]? = some BeamcCore.Opt.ssa.ValType.Term ∧
    (A.overflow = false → A.nodes.val[t.val]? = some (.Val u))

theorem Grows.ov {A A' : Arena} (g : Grows A A') (h : A'.overflow = false) : A.overflow = false := by
  cases e : A.overflow
  · rfl
  · rw [g.2 e] at h; cases h

theorem LocMem.mono {A A' : Arena} {locs x} (g : Grows A A') (h : LocMem A locs x) : LocMem A' locs x := by
  obtain ⟨h8, l, m, leaf, d, c, hm, hl, hn, ha, hr⟩ := h
  refine ⟨h8, l, m, leaf, d, c, hm, hl, fun ov => ?_, fun ρ T hv hT ov => ha ρ T hv (g.1.trans hT) (Grows.ov g ov),
    fun T hT ov => hr T (g.1.trans hT) (Grows.ov g ov)⟩
  obtain ⟨h1, h2⟩ := hn (Grows.ov g ov)
  exact ⟨h1.mono g.1, prefix_get g.1 h2⟩

theorem LocTerm.mono {A A' : Arena} {f locs t} (g : Grows A A') (h : LocTerm A f locs t) : LocTerm A' f locs t := by
  obtain ⟨l, lane, u, hm, hty, hn⟩ := h
  exact ⟨l, lane, u, hm, hty, fun ov => prefix_get g.1 (hn (Grows.ov g ov))⟩

/-- **A leaf plus an immediate** (`loc_node`'s address, folded by `Arena::add`): its word in every later arena, and
that it reaches no value node. -/
theorem leaf_addr {ar ar1 ar2 ar3 : Arena} {leaf : Node} {c k a : U32} {i : U64}
    (nv : isValueNode (ofExtractedLeaf leaf) = false) (nk : kidsW (ofExtractedLeaf leaf) = [])
    (hc : ssa_sym.sym.Arena.intern ar leaf = ok (c, ar1)) (hk : ssa_sym.sym.Arena.imm ar1 i = ok (k, ar2))
    (ha : ssa_sym.sym.Arena.add ar2 c k false = ok (a, ar3)) :
    Grows ar ar3 ∧ (ar3.overflow = false → ar3.nodes.val[c.val]? = some leaf) ∧
      (∀ (ρ : Nat → BitVec 64) (T : Arena), SumVal ρ T → ar3.nodes.val <+: T.nodes.val → ar3.overflow = false →
        ρ a.val = ρ c.val + i.bv) ∧
      ∀ T : Arena, ar3.nodes.val <+: T.nodes.val → ar3.overflow = false →
        a.val < T.nodes.val.length ∧ ReachL (fun _ => False) (wArena T) a.val := by
  obtain ⟨p1, n1, s1⟩ := ArenaOk.intern_ok hc
  obtain ⟨p2, s2⟩ := AddSound.imm_grow hk
  obtain ⟨p3, s3, -⟩ := AddSound.add_sound (ρ := fun _ => 0) ha
  have hkn : ar2.overflow = true ∨ ar2.nodes.val[k.val]? = some (.Imm i) := by
    unfold ssa_sym.sym.Arena.imm at hk
    exact (ArenaOk.intern_ok hk).2.1
  have g3 : Grows ar2 ar3 := ⟨p3, s3⟩
  have g2 : Grows ar1 ar2 := ⟨p2, s2⟩
  refine ⟨⟨p1.trans (p2.trans p3), fun e => s3 (s2 (s1 e))⟩, fun ov => ?_, fun ρ T hv hT ov => ?_, fun T hT ov => ?_⟩
  · rcases n1 with o1 | n1
    · rw [s3 (s2 o1)] at ov; cases ov
    · exact prefix_get (p2.trans p3) n1
  · rw [(AddSound.add_sound (ρ := ρ) ha).2.2 T hv hT ov,
      (AddSound.imm_node (ρ := ρ) hk (p3.trans hT) (Grows.ov g3 ov) hv).1]
    simp only [AddSound.sgn, Bool.false_eq_true, ite_false]
  · let G : Arena → U32 → Prop := fun T x =>
      x.val < T.nodes.val.length ∧ AddReach.RLG (fun _ => False) T x
    have cl : AddReach.Closed (fun _ => True) G :=
      { add := fun T _ id a b hn ha hb => ⟨(List.getElem?_eq_some_iff.mp hn).1,
          (AddReach.rl_closed (fun _ => False) (fun _ => True)).add T trivial id a b hn ha.2 hb.2⟩
        sub := fun T _ id a b hn ha hb => ⟨(List.getElem?_eq_some_iff.mp hn).1,
          (AddReach.rl_closed (fun _ => False) (fun _ => True)).sub T trivial id a b hn ha.2 hb.2⟩
        imm := fun T _ id c hn => ⟨(List.getElem?_eq_some_iff.mp hn).1,
          (AddReach.rl_closed (fun _ => False) (fun _ => True)).imm T trivial id c hn⟩ }
    have leafG : ∀ {T : Arena} {x : U32} {n : Node}, T.nodes.val[x.val]? = some n →
        isValueNode (ofExtractedLeaf n) = false → kidsW (ofExtractedLeaf n) = [] →
        G T x ∧ ∀ t, Live.Reaches (wArena T) x.val t → t = x.val := by
      intro T x n hn nv nk
      have hw : (wArena T)[x.val]? = some (ofExtractedLeaf n) := by simp [wArena, hn]
      refine ⟨⟨(List.getElem?_eq_some_iff.mp hn).1, LiveStep.reachL_leaf hw nv nk⟩, fun t ht => ?_⟩
      rcases Relation.ReflTransGen.cases_head ht with e | ⟨y, ⟨w', hw', -, kk, hk, -⟩, -⟩
      · exact e.symm
      · rw [hw] at hw'; cases hw'; rw [nk] at hk; cases hk
    have ov2 := Grows.ov g3 ov
    have ov1 := Grows.ov g2 ov2
    have nc2 : ar2.nodes.val[c.val]? = some leaf := by
      rcases n1 with o1 | n1
      · rw [o1] at ov1; cases ov1
      · exact prefix_get p2 n1
    have nk2 : ar2.nodes.val[k.val]? = some (.Imm i) := by
      rcases hkn with o2 | n2
      · rw [o2] at ov2; cases ov2
      · exact n2
    have hr : ∀ t : U32, (Live.Reaches (wArena ar2) c.val t.val ∨ Live.Reaches (wArena ar2) k.val t.val) →
        AddReach.Later (fun _ => True) G ar2 t := by
      intro t ht T _ hT _
      rcases ht with ht | ht
      · have et : t = c := UScalar.eq_of_val_eq ((leafG nc2 nv nk).2 _ ht)
        subst et
        exact (leafG (prefix_get hT nc2) nv nk).1
      · have et : t = k := UScalar.eq_of_val_eq ((leafG nk2 (by rfl) (by rfl)).2 _ ht)
        subst et
        exact (leafG (prefix_get hT nk2) (by rfl) (by rfl)).1
    exact (AddReach.add_reach cl hr ha).2 T trivial hT ov

/-- **`loc_node`** of a memory location. -/
theorem loc_node_spec {ar ar' : Arena} {l : MachLoc} {o : Option (U32 × U8)} (hl : ∀ r, l ≠ .Reg r)
    (h : certcheck_mach.path_check.loc_node ar l = ok (o, ar')) :
    Grows ar ar' ∧ ∃ (a c : U32) (leaf : Node) (d : BitVec 64), o = some (a, 8#u8) ∧ locLeaf l = some (leaf, d) ∧
      (ar'.overflow = false → ar'.nodes.val[c.val]? = some leaf) ∧
      (∀ (ρ : Nat → BitVec 64) (T : Arena), SumVal ρ T → ar'.nodes.val <+: T.nodes.val → ar'.overflow = false →
        ρ a.val = ρ c.val + d) ∧
      ∀ T : Arena, ar'.nodes.val <+: T.nodes.val → ar'.overflow = false →
        a.val < T.nodes.val.length ∧ ReachL (fun _ => False) (wArena T) a.val := by
  unfold certcheck_mach.path_check.loc_node at h
  cases l with
  | Reg r => exact absurd rfl (hl r)
  | Slot off =>
    obtain ⟨⟨c, ar1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i0, hi0, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨k, ar2⟩, hk, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨a, ar3⟩, ha, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    injection e with e1 e2
    subst e1 e2
    change ok _ = ok _ at hi0
    have e0 := (Result.ok_injective hi0).symm
    subst e0
    change ok _ = ok _ at hi
    have ei := (Result.ok_injective hi).symm
    subst ei
    obtain ⟨g, hn, hw, hr⟩ := leaf_addr (by rfl) (by rfl) hc hk ha
    exact ⟨g, a, c, _, _, rfl, rfl, hn, hw, hr⟩
  | CtxWord off =>
    obtain ⟨⟨c, ar1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨k, ar2⟩, hk, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨a, ar3⟩, ha, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    injection e with e1 e2
    subst e1 e2
    change ok _ = ok _ at hi
    have ei := (Result.ok_injective hi).symm
    subst ei
    obtain ⟨g, hn, hw, hr⟩ := leaf_addr (by rfl) (by rfl) hc hk ha
    exact ⟨g, a, c, _, _, rfl, rfl, hn, hw, hr⟩

/-- What one contract location changes. -/
structure LocStep (f : BeamcCore.Opt.ssa.SsaFunction) (locs : List (MachLoc × LocMeaning)) (ar ar' : Arena)
    (st st' : certcheck_mach.MState) : Prop where
  grows : Grows ar ar'
  sorted : Sorted st'.regs.val
  frame : st' = { st with regs := st'.regs, terms := st'.terms, mem := st'.mem }
  regs : ∀ r x, RegHolds st' r x → RegHolds st r x ∨ (ar'.overflow = false → LocReg ar' locs r x)
  terms : ∀ t ∈ st'.terms.val, t ∈ st.terms.val ∨ LocTerm ar' f locs t
  mem : ∀ x ∈ st'.mem.val, x ∈ st.mem.val ∨ LocMem ar' locs x

theorem LocStep.keep {f locs} {ar ar' : Arena} {st : certcheck_mach.MState} (g : Grows ar ar')
    (hs : Sorted st.regs.val) : LocStep f locs ar ar' st st :=
  ⟨g, hs, rfl, fun _ _ h => Or.inl h, fun _ h => Or.inl h, fun _ h => Or.inl h⟩

theorem LocStep.before {f locs} {ar0 ar ar' : Arena} {st st' : certcheck_mach.MState} (g : Grows ar0 ar)
    (h : LocStep f locs ar ar' st st') : LocStep f locs ar0 ar' st st' :=
  ⟨g.trans h.grows, h.sorted, h.frame, h.regs, h.terms, h.mem⟩

/-- The end of `start_loc`: the location's node `w` stored in its register or memory entry. -/
theorem store_loc {f : BeamcCore.Opt.ssa.SsaFunction} {locs : List (MachLoc × LocMeaning)} {l : MachLoc}
    {mng : LocMeaning} {ar ar3 ar' : Arena} {st st1 st' : certcheck_mach.MState} {w : U32}
    (hin : (l, mng) ∈ locs) (hs : Sorted st.regs.val) (hw : ar.overflow = false → MeanNode ar mng w.val)
    (hst : certcheck_mach.path_check.start_term ar f mng st = ok (ar3, st1))
    (h : (∃ r, l = .Reg r ∧ certcheck_mach.reg_set st1 r w = ok st' ∧ ar' = ar3) ∨
      ((∀ r, l ≠ .Reg r) ∧ ∃ o, certcheck_mach.path_check.loc_node ar3 l = ok (o, ar') ∧
        ∀ a wd, o = some (a, wd) → ∃ v1, alloc.vec.Vec.push st1.mem (a, wd, w) = ok v1 ∧
          st' = { st1 with mem := v1 })) :
    LocStep f locs ar ar' st st' := by
  obtain ⟨g3, frm3, terms3⟩ := start_term_spec hst
  have t3 : ∀ t ∈ st1.terms.val, t ∈ st.terms.val ∨ LocTerm ar3 f locs t := fun t ht => by
    rcases terms3 t ht with h | ⟨lane, u, rfl, hty, hn⟩
    · exact Or.inl h
    · exact Or.inr ⟨l, lane, u, hin, hty, hn⟩
  have hr3 : st1.regs = st.regs := by rw [frm3]
  have hm3 : st1.mem = st.mem := by rw [frm3]
  have hs3 : Sorted st1.regs.val := by rw [hr3]; exact hs
  rcases h with ⟨r, rfl, hset, rfl⟩ | ⟨hl, o, hln, h⟩
  · obtain ⟨srt, frm, holds⟩ := reg_set_spec hs3 hset
    refine ⟨g3, srt, ?_, fun r' x hx => ?_, fun t ht => ?_, fun x hx => Or.inl ?_⟩
    · rw [frm]; conv_lhs => rw [frm3]
      all_goals simp only [hm3]
    · rcases (holds r' x).mp hx with ⟨rfl, rfl⟩ | ⟨-, hx⟩
      · exact Or.inr fun ov => ⟨r, mng, hin, rfl, (hw (Grows.ov g3 ov)).mono g3.1⟩
      · left
        obtain ⟨en, hen, h1, h2⟩ := hx
        exact ⟨en, hr3 ▸ hen, h1, h2⟩
    · rw [frm] at ht; exact t3 t ht
    · rw [frm] at hx; rw [← hm3]; exact hx
  · obtain ⟨g4, a, c, leaf, d, rfl, hlf, hcn, haddr, hreach⟩ := loc_node_spec hl hln
    obtain ⟨v1, hpush, rfl⟩ := h a _ rfl
    have hv1 := BeamcProofs.Ssa.push_ok _ _ _ hpush
    refine ⟨g3.trans g4, hs3, ?_, fun r x hx => Or.inl ?_, fun t ht => ?_, fun x hx => ?_⟩
    · show { st1 with mem := v1 } = _
      conv_lhs => rw [frm3]
      all_goals simp only [hr3]
    · obtain ⟨en, hen, h1, h2⟩ := hx
      exact ⟨en, by rw [← hr3]; exact hen, h1, h2⟩
    · rcases t3 t ht with h | h
      · exact Or.inl h
      · exact Or.inr (h.mono g4)
    · change x ∈ v1.val at hx
      rw [hv1] at hx
      rcases List.mem_append.mp hx with hx | hx
      · left; rw [← hm3]; exact hx
      · right
        simp only [List.mem_singleton] at hx
        subst hx
        exact ⟨rfl, l, mng, leaf, d, c, hin, hlf,
          fun ov => ⟨(hw (Grows.ov (g3.trans g4) ov)).mono (g3.trans g4).1, hcn ov⟩, haddr, hreach⟩

/-- **One contract location** (`start_loc`) of a simple meaning. -/
theorem start_loc_words {f : BeamcCore.Opt.ssa.SsaFunction} {locs : List (MachLoc × LocMeaning)}
    {e : MachLoc × LocMeaning} {ar ar' : Arena} {st st' : certcheck_mach.MState} {alive : Slice U32}
    {work work' : U64} {code : U8} (hin : e ∈ locs) (hsm : SimpleMean e.2) (hs : Sorted st.regs.val)
    (h : certcheck_mach.path_check.start_loc ar f e st alive work = ok (code, ar', st', work')) :
    LocStep f locs ar ar' st st' := by
  obtain ⟨l, mng⟩ := e
  unfold certcheck_mach.path_check.start_loc at h
  try dsimp only at h
  obtain ⟨⟨v, ar1⟩, hmn, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases hsm with ⟨lane, u, hm⟩ | ⟨reg, hm⟩
  · try dsimp only at hm
    subst hm
    simp only [certcheck_mach.path_check.meaning_node, certcheck_mach.path_check.val_expr,
      ssa_sym.sym.Arena.val] at hmn
    obtain ⟨p1, n1, s1⟩ := ArenaOk.intern_ok hmn
    change (if v = ssa_sym.sym.NONE then _ else _) = _ at h
    split at h
    · ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h
      exact LocStep.keep ⟨p1, s1⟩ hs
    · obtain ⟨lits0, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work1, w⟩, hwx, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at hwx
      change Std.bind (certcheck_word.wexpand _ _ _ _ _ _) _ = _ at hwx
      obtain ⟨⟨w1, ar3, work2⟩, hwe, hwx⟩ := (bind_eq_ok _ _ _).mp hwx
      change ok _ = ok _ at hwx
      ok_inj hwx; obtain ⟨rfl, rfl, rfl⟩ := hwx
      have g2 := (wexpand_sound_of (Good := ValSelf) (fun _ _ _ _ g v => valSelf_mono g v)
        (rowSound_valSelf _ _ _) hwe).1
      have g12 := (show Grows ar ar1 from ⟨p1, s1⟩).trans g2
      change (if _ = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h
        exact LocStep.keep g12 hs
      · rename_i hw
        obtain ⟨⟨ar5, st5⟩, hst, h⟩ := (bind_eq_ok _ _ _).mp h
        refine LocStep.before g12 (store_loc (w := w1) hin hs (fun ov => ?_) hst (by
          rcases l with r | off | off
          · try dsimp only at h
            obtain ⟨st2, hset, h⟩ := (bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h
            simp only [Prod.mk.injEq] at e
            obtain ⟨-, rfl, rfl, -⟩ := e
            exact Or.inl ⟨r, rfl, hset, rfl⟩
          all_goals
            try dsimp only at h
            obtain ⟨⟨o, ar4⟩, hln, h⟩ := (bind_eq_ok _ _ _).mp h
            refine Or.inr ⟨by simp, o, ?_⟩
            rcases o with _ | ⟨a, wd⟩
            · have e := Result.ok_injective h
              simp only [Prod.mk.injEq] at e
              obtain ⟨-, rfl, rfl, -⟩ := e
              exact ⟨hln, fun _ _ e => by cases e⟩
            · try dsimp only at h
              obtain ⟨v1, hpush, h⟩ := (bind_eq_ok _ _ _).mp h
              have e := Result.ok_injective h
              simp only [Prod.mk.injEq] at e
              obtain ⟨-, rfl, rfl, -⟩ := e
              refine ⟨hln, fun a' wd' e => ?_⟩
              cases e
              exact ⟨v1, hpush, rfl⟩))
        rcases n1 with o | n1
        · rw [g2.2 o] at ov; cases ov
        obtain ⟨hwv, -⟩ := wexpand_val hwe n1 hw
        subst hwv
        exact Or.inl ⟨lane, u, rfl, prefix_get g2.1 n1⟩
  · try dsimp only at hm
    subst hm
    simp only [certcheck_mach.path_check.meaning_node] at hmn
    obtain ⟨c8, hc8, hmn⟩ := (bind_eq_ok _ _ _).mp hmn
    change ok _ = ok _ at hc8
    have e8 := (Result.ok_injective hc8).symm
    subst e8
    obtain ⟨p1, n1, s1⟩ := ArenaOk.intern_ok hmn
    change (if v = ssa_sym.sym.NONE then _ else _) = _ at h
    split at h
    · ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h
      exact LocStep.keep ⟨p1, s1⟩ hs
    · obtain ⟨lits0, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work1, w⟩, hwx, h⟩ := (bind_eq_ok _ _ _).mp h
      change ok _ = ok _ at hwx
      ok_inj hwx; obtain ⟨rfl, rfl, rfl⟩ := hwx
      change (if _ = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h
        exact LocStep.keep ⟨p1, s1⟩ hs
      · obtain ⟨⟨ar5, st5⟩, hst, h⟩ := (bind_eq_ok _ _ _).mp h
        refine LocStep.before ⟨p1, s1⟩ (store_loc (w := v) hin hs (fun ov => ?_) hst (by
          rcases l with r | off | off
          · try dsimp only at h
            obtain ⟨st2, hset, h⟩ := (bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h
            simp only [Prod.mk.injEq] at e
            obtain ⟨-, rfl, rfl, -⟩ := e
            exact Or.inl ⟨r, rfl, hset, rfl⟩
          all_goals
            try dsimp only at h
            obtain ⟨⟨o, ar4⟩, hln, h⟩ := (bind_eq_ok _ _ _).mp h
            refine Or.inr ⟨by simp, o, ?_⟩
            rcases o with _ | ⟨a, wd⟩
            · have e := Result.ok_injective h
              simp only [Prod.mk.injEq] at e
              obtain ⟨-, rfl, rfl, -⟩ := e
              exact ⟨hln, fun _ _ e => by cases e⟩
            · try dsimp only at h
              obtain ⟨v1, hpush, h⟩ := (bind_eq_ok _ _ _).mp h
              have e := Result.ok_injective h
              simp only [Prod.mk.injEq] at e
              obtain ⟨-, rfl, rfl, -⟩ := e
              refine ⟨hln, fun a' wd' e => ?_⟩
              cases e
              exact ⟨v1, hpush, rfl⟩))
        rcases n1 with o | n1
        · rw [o] at ov; cases ov
        exact Or.inr ⟨reg, rfl, n1⟩

/-- The start-contract loop's invariant from start state `st0`. -/
structure LoopWords (f : BeamcCore.Opt.ssa.SsaFunction) (locs : List (MachLoc × LocMeaning)) (ar0 : Arena)
    (st0 : certcheck_mach.MState) (ar : Arena) (st : certcheck_mach.MState) : Prop where
  grows : Grows ar0 ar
  sorted : Sorted st.regs.val
  frame : st = { st0 with regs := st.regs, terms := st.terms, mem := st.mem }
  regs : ar.overflow = false → ∀ r x, RegHolds st r x → LocReg ar locs r x
  terms : ∀ t ∈ st.terms.val, LocTerm ar f locs t
  mem : ∀ x ∈ st.mem.val, LocMem ar locs x

theorem LoopWords.step {f locs ar0 st0 ar st ar' st'} (h : LoopWords f locs ar0 st0 ar st)
    (s : LocStep f locs ar ar' st st') : LoopWords f locs ar0 st0 ar' st' := by
  refine ⟨h.grows.trans s.grows, s.sorted, ?_, fun ov r x hx => ?_, fun t ht => ?_, fun x hx => ?_⟩
  · rw [s.frame]; conv_lhs => rw [h.frame]
  · rcases s.regs r x hx with hx | e
    · obtain ⟨rg, m, h1, h2, h3⟩ := h.regs (Grows.ov s.grows ov) r x hx
      exact ⟨rg, m, h1, h2, h3.mono s.grows.1⟩
    · exact e ov
  · rcases s.terms t ht with ht | e
    · exact (h.terms t ht).mono s.grows
    · exact e
  · rcases s.mem x hx with hx | e
    · exact (h.mem x hx).mono s.grows
    · exact e

/-- **The start-contract loop** (`path_loop0`) of a contract with simple meanings. -/
theorem path_loop0_words {f : BeamcCore.Opt.ssa.SsaFunction} {k : BeamcCore.Opt.certfmt.ContractExt}
    {ar0 work st0 alive0 code i3 res} (hk : ∀ x ∈ k.mach_locs.val, SimpleMean x.2) (h0 : st0.regs.val = [])
    (ht0 : st0.terms.val = []) (hm0 : st0.mem.val = [])
    (h : certcheck_mach.path_check.path_loop0 ar0 f work k st0 alive0 code i3 = ok res) :
    LoopWords f k.mach_locs.val ar0 st0 res.1 res.2.2.2.2.2.2.2.2.2.1 := by
  unfold certcheck_mach.path_check.path_loop0 at h
  refine loop_success _ (fun x => LoopWords f k.mach_locs.val ar0 st0 x.1 x.2.2.1)
    (fun y => LoopWords f k.mach_locs.val ar0 st0 y.1 y.2.2.2.2.2.2.2.2.2.1) ?_ ?_ _ _ ?_ h
  · rintro ⟨ar1, w1, st1, c1, j⟩ x' inv step
    unfold certcheck_mach.path_check.path_loop0.body at step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨p, hp, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨code2, ar2, st2, w2⟩, hsl, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        ok_inj step; subst step
        obtain ⟨hl, hp'⟩ := vidx_ok _ _ _ hp
        have hpm : p ∈ k.mach_locs.val := by rw [hp']; exact List.getElem_mem hl
        exact inv.step (start_loc_words hpm (hk p hpm) inv.sorted hsl)
      · ok_inj step
    · ok_inj step
  · rintro ⟨ar1, w1, st1, c1, j⟩ y inv step
    unfold certcheck_mach.path_check.path_loop0.body at step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨p, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        ok_inj step
      · ok_inj step; subst step; exact inv
    · ok_inj step; subst step; exact inv
  · refine ⟨Grows.refl _, by simp [h0, Sorted], rfl, fun _ r x hx => ?_, fun t ht => ?_, fun x hx => ?_⟩
    · obtain ⟨e, he, -⟩ := hx
      simp [h0] at he
    · simp [ht0] at ht
    · simp [hm0] at hx

/-- `start_val` of a simple meaning only grows the arena. -/
theorem start_val_grows {ar ar' : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {m : LocMeaning} {v : U32}
    (hm : SimpleMean m) (h : certcheck_mach.path_check.start_val ar f m = ok (v, ar')) : Grows ar ar' := by
  rcases hm with ⟨lane, u, rfl⟩ | ⟨reg, rfl⟩
  · simp only [certcheck_mach.path_check.start_val, certcheck_mach.path_check.val_expr,
      ssa_sym.sym.Arena.val] at h
    obtain ⟨p1, -, s1⟩ := ArenaOk.intern_ok h
    exact ⟨p1, s1⟩
  · simp only [certcheck_mach.path_check.start_val] at h
    ok_inj h; obtain ⟨-, rfl⟩ := h; exact Grows.refl _

/-- `start_alive` of simple meanings only grows the arena. -/
theorem start_alive_grows {f : BeamcCore.Opt.ssa.SsaFunction} {k : BeamcCore.Opt.certfmt.ContractExt}
    {ar ar' : Arena} {out : alloc.vec.Vec U32} (hk : ∀ x ∈ k.mach_locs.val, SimpleMean x.2)
    (h : certcheck_mach.path_check.start_alive ar f k = ok (out, ar')) : Grows ar ar' := by
  simp only [certcheck_mach.path_check.start_alive] at h
  unfold certcheck_mach.path_check.start_alive_loop at h
  refine loop_success _ (fun x => Grows ar x.1) (fun y => Grows ar y.2) ?_ ?_ _ _ (Grows.refl _) h
  · rintro ⟨ar1, out1, j⟩ x' inv step
    unfold certcheck_mach.path_check.start_alive_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨pr, hp, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨v, ar2⟩, hv, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨out2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step; subst step
      obtain ⟨hl, hp'⟩ := vidx_ok _ _ _ hp
      have hpm : pr ∈ k.mach_locs.val := by rw [hp']; exact List.getElem_mem hl
      exact inv.trans (start_val_grows (hk pr hpm) hv)
    · ok_inj step
  · rintro ⟨ar1, out1, j⟩ y inv step
    unfold certcheck_mach.path_check.start_alive_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
    · ok_inj step; subst step; exact inv

/-- **What a cut's preamble builds.** -/
structure StartWords (f : BeamcCore.Opt.ssa.SsaFunction) (locs : List (MachLoc × LocMeaning)) (hr : U32)
    (ar0 ar : Arena) (st : certcheck_mach.MState) (lits : certcheck_word.Lits) : Prop where
  grows : Grows ar0 ar
  lits : lits.v.val = []
  flags : st.flags = ssa_sym.sym.NONE
  mem : ∀ x ∈ st.mem.val, LocMem ar locs x
  epoch : st.epoch = 0#u32
  tags : st.tags.val = []
  ctx_slots : st.ctx_slots.val = []
  sizes : st.sizes.val = []
  room : st.room = 0#i64
  heap0 : st.heap0 = ssa_sym.sym.NONE
  eregs : st.epoch_regs = st.regs
  sorted : Sorted st.regs.val
  regs : ar.overflow = false → ∀ r x, RegHolds st r x →
    LocReg ar locs r x ∨ (r = hr.val ∧ ∃ k, ar.nodes.val[x]? = some (.Fresh k))
  terms : ∀ t ∈ st.terms.val, LocTerm ar f locs t
  memFacts : st.mem_facts.val ≤ st.mem.val.length

/-- **The preamble of any cut** (`StartRun`) whose contract has simple meanings and whose invariant has no facts. -/
theorem startRun_words {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {bifs : Slice (U32 × U32 × Usize)} {c : Nat} {ar0 ar : Arena}
    {work work1 : U64} {st : certcheck_mach.MState} {env : alloc.vec.Vec U32} {rd : alloc.vec.Vec Bool}
    {lits : certcheck_word.Lits} (hc : c < cert.contracts.val.length)
    (hk : ∀ x ∈ (cert.contracts.val[c]).mach_locs.val, SimpleMean x.2)
    (hfacts : ∀ (hi : c < cert.cut.inv.val.length), (cert.cut.inv.val[c]).facts.val = [])
    (h : CutWalk.StartRun f cert abi bifs c ar0 work work1 ar st env rd lits) :
    StartWords f (cert.contracts.val[c]).mach_locs.val abi.heap_reg ar0 ar st lits ∧
      st.stack_lo = abi.stack_lo ∧ st.stack_hi = abi.stack_hi := by
  obtain ⟨hkc, hic, st0, st1, st2, arH, ar1, ar2, vub, homes, v11, v14, l0, bf, hnew, -, hhome,
    ⟨alive0, arA, hal0, _, -, hl0⟩, hhr, hcl, rfl, hlits, -, -, -, -, hsf⟩ := h
  have g0 := (BootRun.csr_home_nodes_grows hhome).trans (start_alive_grows hk hal0)
  unfold certcheck_mach.MState.new at hnew
  have e0 := Result.ok_injective hnew
  subst e0
  have L := path_loop0_words (f := f) hk rfl rfl rfl hl0
  have g2 := L.grows
  have srt2 := L.sorted
  have frm2 := L.frame
  have reg2 := L.regs
  have terms2 := L.terms
  have mem2 := L.mem
  try dsimp only at g2
  try dsimp only at srt2
  try dsimp only at frm2
  try dsimp only at reg2
  try dsimp only at terms2
  try dsimp only at mem2
  obtain ⟨har, hlt⟩ := BootRun.start_facts_nil (by simpa using hfacts hic) hsf
  subst ar
  subst hlt
  unfold certcheck_word.Lits.new at hlits
  ok_inj hlits
  subst hlits
  rw [BootRun.vec_clone_id (fun _ => rfl)] at hcl
  have hv11 := (Result.ok_injective hcl).symm
  subst hv11
  -- the heap-top register
  have heap : Grows ar1 ar2 ∧ Sorted st2.regs.val ∧
      st2 = { st1 with mem_facts := alloc.vec.Vec.len st1.mem, regs := st2.regs } ∧
      (ar2.overflow = false → ∀ r x, RegHolds st2 r x →
        RegHolds st1 r x ∨ (r = abi.heap_reg.val ∧ ∃ k, ar2.nodes.val[x]? = some (.Fresh k))) := by
    split at hhr
    · obtain ⟨⟨x, a, s⟩, hg, hhr⟩ := (bind_eq_ok _ _ _).mp hhr
      change ok _ = ok _ at hhr
      ok_inj hhr; obtain ⟨rfl, rfl⟩ := hhr
      obtain ⟨srt, hc⟩ := reg_get_spec (st := { st1 with mem_facts := alloc.vec.Vec.len st1.mem }) srt2 hg
      rcases hc with ⟨rfl, rfl, -⟩ | ⟨hf, -, frm, holds⟩
      · exact ⟨Grows.refl _, srt, rfl, fun _ _ _ hx => Or.inl hx⟩
      · obtain ⟨pre, ovf, -⟩ := Rebuild.fresh_grow hf
        refine ⟨⟨pre, ovf⟩, srt, frm, fun ov r y hy => ?_⟩
        rcases (holds r y).mp hy with ⟨rfl, rfl⟩ | hy
        · obtain ⟨hid, hn⟩ := SubstState.fresh_node hf ov
          refine Or.inr ⟨rfl, ?_⟩
          rw [hn, hid, List.getElem?_append_right (Nat.le_refl _)]
          simp
        · exact Or.inl hy
    · ok_inj hhr; obtain ⟨rfl, rfl⟩ := hhr
      exact ⟨Grows.refl _, srt2, rfl, fun _ _ _ hx => Or.inl hx⟩
  obtain ⟨g3, srt3, frm3, reg3⟩ := heap
  refine ⟨⟨g0.trans (g2.trans g3), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, srt3, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals try (rw [frm3, frm2] <;> rfl)
  all_goals try (rw [frm3]; exact Nat.le_refl _)
  · intro x hx
    have hx' : x ∈ st1.mem.val := by rw [frm3] at hx; exact hx
    exact (mem2 x hx').mono g3
  · intro ov r x hx
    rcases reg3 ov r x hx with hx | e
    · obtain ⟨rg, m, h1, h2, h3⟩ := reg2 (Grows.ov g3 ov) r x hx
      exact Or.inl ⟨rg, m, h1, h2, h3.mono g3.1⟩
    · exact Or.inr e
  · intro t ht
    have ht' : t ∈ st1.terms.val := by rw [frm3] at ht; exact ht
    exact (terms2 t ht').mono g3

end BeamcProofs.CertCheck.StartWords

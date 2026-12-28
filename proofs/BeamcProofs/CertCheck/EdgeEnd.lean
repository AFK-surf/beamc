import BeamcProofs.CertCheck.PathWords
import BeamcProofs.CertCheck.StartCoh

/-!
# The words of a cut's end (CUT-P-ENDS; LV)

An accepted path that ends at a cut compared each location of the cut's contract with its meaning's node
(`EndLocs`). At the end checks' valuation (`EndVal`, from `PathWords.path_val`) this file reads what that says of the
machine and of the source:

* `endRead_of_endSt`: the state the checks read is `path`'s state after the heap register's read;
* `endLocs_words`: every location holds the word of its meaning's node, one node per named value;
* `want_word_val` / `want_word_entry`: that word represents the named value, or is the activation's entry word;
* `want_word_leaf`: a value the contract names whose node is its own `Val` leaf is defined; `want_word_defined`: so is
  one the walk has not bound but that is readable.

Consumer: `StartCoh.cut_run`'s premises `hloc` and `hP` at a path's last step (`StepW`'s `.plain` clause).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.EdgeEnd

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.EndLocs
open BeamcProofs.CertCheck.StartWords (loc_node_spec locLeaf)
open BeamcProofs.CertCheck.StartCoh (locWord slotDisp ctxDisp)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal RegHolds)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.RouteB.Checker.ExitFrame (fr_down)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.SsaSym (Env EnvTyped valLane denote)
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (absArena envOf ext_prefix cast_usize_val none_val)

variable {World : Type}

/-! ## The state the checks read -/

/-- **`EndSt` is `EndRead`**: both are the target walk's last state after the read of the heap register. -/
theorem endRead_of_endSt {X : CutCtx World} {arE ar6 arS0 : Arena} {stE st6 st4 : certcheck_mach.MState}
    {psS0 : certcheck_mach.path_check.P} (h : EndSt X arE stE ar6 st6)
    (er : EndRead X.abi.heap_reg arE stE arS0 st4 psS0) : ar6 = arS0 ∧ st6 = st4 := by
  obtain ⟨s4, heap, s5, heap0, room, h1, h2, h3⟩ := h
  have e65 : st6 = s5 := by
    split at h3 <;>
      · have e := Result.ok_injective h3
        simp only [Prod.mk.injEq] at e
        exact e.1.symm
  have e54 : s5 = s4 := by
    split at h2
    · have e := Result.ok_injective h2
      simp only [Prod.mk.injEq] at e
      exact e.1.symm
    · obtain ⟨_, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
      have e := Result.ok_injective h2
      simp only [Prod.mk.injEq] at e
      exact e.1.symm
  subst e65 e54
  rcases er.read with ⟨hn, rfl, rfl⟩ | ⟨hn, hg⟩
  · rw [if_pos hn] at h1
    have e := Result.ok_injective h1
    simp only [Prod.mk.injEq] at e
    exact ⟨e.1.symm, e.2.1.symm⟩
  · rw [if_neg hn, hg] at h1
    simp only [Std.bind_ok, uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h1
    exact ⟨h1.1.symm, h1.2.1.symm⟩

/-! ## The arenas along the checks -/

theorem endRead_fr {ar1 ar2 : Arena} {st : certcheck_mach.MState} {l : MachLoc} {got : U32}
    (h : BeamcProofs.RouteB.Checker.EndLoc.EndRead ar1 st l got ar2) : Fr ar1 ar2 := by
  rcases h with ⟨r, -, rfl, -⟩ | ⟨a, wd, ar3, h1, h2⟩
  · exact Fr.refl _
  · exact (PathGrows.gt_loc_node _ h1).trans (PathGrows.gt_mem_read _ h2)

theorem endLocs_fr {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P} {wd : U32 → U32}
    {locs : List (MachLoc × LocMeaning)} {ar arF : Arena} {st : certcheck_mach.MState}
    (h : EndLocs f ps wd locs ar st arF) : Fr ar arF := by
  induction h with
  | nil => exact Fr.refl _
  | cons _ read _ wanted _ _ ih => exact ((endRead_fr read).trans wanted.fr).trans ih

/-! ## The word a location holds -/

variable {X : CutCtx World} {Es : Env} {hv : BeamcProofs.Sim.HeapView} {RT : Reads}
  {ma : Nat → Option BeamcProofs.Sim.Memory} {npin : Nat → Option (BitVec 64)} {entryCsr : Nat → BitVec 64}
  {st4 : certcheck_mach.MState} {arF : Arena} {psF : certcheck_mach.path_check.P} {E : WEnv} {ρ : Nat → BitVec 64}

theorem bound_of (fF : EndFacts X.f X.linked arF) : (absArena arF).length < BeamcProofs.SsaSym.NONE := by
  simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
  have := fF.2.1; omega

/-- **An accepted read**: the location holds the node's word. -/
theorem endRead_word (ev : EndVal X Es hv RT ma npin entryCsr st4 arF psF E ρ) (fF : EndFacts X.f X.linked arF)
    {ar1 ar2 : Arena} {l : MachLoc} {got : U32}
    (h : BeamcProofs.RouteB.Checker.EndLoc.EndRead ar1 st4 l got ar2)
    (ne : got ≠ ssa_sym.sym.NONE) (g : Fr ar2 arF) :
    locWord RT E.spEntry E.ctx l = ρ got.val := by
  have nov := fF.1.2.2.1
  have bd := bound_of fF
  obtain ⟨ov2, p2⟩ := fr_down g nov bd
  have p2' : ar2.nodes.val <+: arF.nodes.val := ext_prefix p2
  rcases h with ⟨r, rfl, -, hg⟩ | ⟨a, wd, ar3, hl, hm⟩
  · exact ev.regs _ _ (BeamcProofs.RouteB.Checker.EndLoc.reg_held_holds hg ne)
  · have g3 : Fr ar3 arF := (PathGrows.gt_mem_read _ hm).trans g
    obtain ⟨ov3, p3⟩ := fr_down g3 nov bd
    have p3' : ar3.nodes.val <+: arF.nodes.val := ext_prefix p3
    have hnr : ∀ r, l ≠ .Reg r := by
      rintro r rfl
      unfold certcheck_mach.path_check.loc_node at hl
      cases Result.ok_injective hl
    obtain ⟨-, a', c, leaf, d, ho, hlf, hcn, haddr, -⟩ := loc_node_spec hnr hl
    cases ho
    have sv := BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal ev.pv (by have := fF.2.1; omega)
    have hw := haddr ρ arF sv p3' ov3
    have hc := BeamcProofs.CertCheck.BootCoh.wA (BeamcProofs.RouteB.Cut.Wexpand.prefix_get p3' (hcn ov3))
    have hmr := ev.mread hm ne p2' ov2
    rw [hw] at hmr
    cases l with
    | Reg r => exact absurd rfl (hnr r)
    | Slot off =>
      cases hlf
      rw [ev.pv.spEntry _ hc] at hmr
      exact hmr
    | CtxWord off =>
      cases hlf
      rw [ev.pv.ctx _ hc] at hmr
      exact hmr

/-- **Every location of an accepted end contract holds its meaning's word**, and that is one word per named value. -/
theorem endLocs_words (ev : EndVal X Es hv RT ma npin entryCsr st4 arF psF E ρ) (fF : EndFacts X.f X.linked arF)
    {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P} {wd : U32 → U32}
    {locs : List (MachLoc × LocMeaning)} {ar ar' : Arena} (h : EndLocs f ps wd locs ar st4 ar') (g : Fr ar' arF) :
    ∀ e ∈ locs, ∃ a a1 got, Fr ar a ∧
      BeamcProofs.RouteB.Checker.EndLoc.WantRun f ps e.2 st4.epoch got a a1 ∧
      got ≠ ssa_sym.sym.NONE ∧ Fr a1 arF ∧ locWord RT E.spEntry E.ctx e.1 = ρ got.val ∧
      ∀ lane u, e.2 = .Val lane (.Val u) → got = wd u := by
  generalize hst : st4 = st at h
  induction h with
  | nil => simp
  | @cons l m ls ar ar1 ar2 arF' st got named read ne wanted one rest ih =>
    subst hst
    have g2 : Fr ar2 arF := (endLocs_fr rest).trans g
    have hw := endRead_word ev fF read ne (wanted.fr.trans g2)
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨ar1, ar2, got, endRead_fr read, wanted, ne, g2, hw, one⟩
    · obtain ⟨a, a1, x, h1, h2⟩ := ih g rfl e he
      exact ⟨a, a1, x, ((endRead_fr read).trans wanted.fr).trans h1, h2⟩

/-! ## What the word means -/

/-- **`src_val`'s three answers**: the value's bound node, its `Val` leaf when it is readable, or (else) a constant
row's node. -/
theorem src_val_cases {ar ar' : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P}
    {u i : U32} (h : certcheck_mach.path_check.src_val ar f ps u = ok (i, ar')) (ne : i ≠ ssa_sym.sym.NONE) :
    ((envOf ps)[u.val]? = some i.val ∧ i.val ≠ BeamcProofs.SsaSym.NONE ∧ ar' = ar) ∨
      ((envOf ps)[u.val]? = some BeamcProofs.SsaSym.NONE ∧ ((ps.readable.val[u.val]? = some true ∧
        ssa_sym.sym.Arena.intern ar (.Val u) = ok (i, ar')) ∨
        (ps.readable.val[u.val]? = some false ∧ certcheck_mach.path_check.const_node ar f u = ok (i, ar')))) := by
  have ne' : i.val ≠ BeamcProofs.SsaSym.NONE := fun e => ne (UScalar.eq_of_val_eq (by rw [e, none_val]))
  unfold certcheck_mach.path_check.src_val at h
  obtain ⟨iu, hiu, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).1
    exact absurd rfl ne
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  have i2v := cast_usize_val hi2
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lt3, rfl⟩ := vidx_ok _ _ _ hi3
  have get : (envOf ps)[u.val]? = some (ps.env.val[i2.val]'lt3).val := by
    simp [envOf, ← i2v, List.getElem?_eq_getElem lt3]
  split at h
  · obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨lt5, rfl⟩ := vidx_ok _ _ _ hi5
    have i4v := cast_usize_val hi4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have same : (ps.env.val[i4.val]'lt5) = (ps.env.val[i2.val]'lt3) := by simp only [i4v, i2v]
    refine .inl ⟨?_, ne', rfl⟩
    rw [get, same]
  · rename_i heq
    have isNone : (ps.env.val[i2.val]'lt3).val = BeamcProofs.SsaSym.NONE := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
      rw [heq]; exact none_val
    obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
    have i4v := cast_usize_val hi4
    obtain ⟨rb, hrb, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ltb, rfl⟩ := vidx_ok _ _ _ hrb
    have getr : ps.readable.val[u.val]? = some (ps.readable.val[i4.val]'ltb) := by
      simp [← i4v, List.getElem?_eq_getElem ltb]
    refine .inr ⟨by rw [get, isNone], ?_⟩
    split at h
    · rename_i hr
      exact .inl ⟨by rw [getr, hr], h⟩
    · rename_i hr
      exact .inr ⟨by rw [getr]; simpa using hr, h⟩

/-- **The source's values where a path ends**: the node a value is bound to denotes it, in the walk's last arena; a
readable value that is not bound is the environment's. `vx` is the source state's register of each value. -/
structure SrcVals (Es : Env) (ar : Arena) (ps : certcheck_mach.path_check.P)
    (vx : BeamcCore.Opt.ssa.ValId → Option BeamcProofs.Spec.FullVal) (N : Nat → Prop) : Prop where
  bound : ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat), N v.val → (envOf ps)[v.val]? = some i →
    i ≠ BeamcProofs.SsaSym.NONE → i < (absArena ar).length ∧ denote (absArena ar) Es i = vx v
  readable : ∀ v : BeamcCore.Opt.ssa.ValId, N v.val → (envOf ps)[v.val]? = some BeamcProofs.SsaSym.NONE →
    ps.readable.val[v.val]? = some true → Es.val v.val = vx v

/-- **What the walk's environment sees of value `v`**: the word its node denotes, or the readable value. A marked
value (EXC-RAW) is the tuple it is in memory; any other is its register's (`RegIs`). -/
def seenVal (Es : Env) (ar : Arena) (ps : certcheck_mach.path_check.P) (v : Nat) :
    Option BeamcProofs.Spec.FullVal :=
  match (envOf ps)[v]? with
  | some i => if i = BeamcProofs.SsaSym.NONE then Es.val v else denote (absArena ar) Es i
  | none => none

theorem seenVal_bound {Es : Env} {ar : Arena} {ps : certcheck_mach.path_check.P} {v i : Nat}
    (h : (envOf ps)[v]? = some i) (ne : i ≠ BeamcProofs.SsaSym.NONE) :
    seenVal Es ar ps v = denote (absArena ar) Es i := by
  unfold seenVal; rw [h]; exact if_neg ne

theorem seenVal_readable {Es : Env} {ar : Arena} {ps : certcheck_mach.path_check.P} {v : Nat}
    (h : (envOf ps)[v]? = some BeamcProofs.SsaSym.NONE) : seenVal Es ar ps v = Es.val v := by
  unfold seenVal; rw [h]; exact if_pos rfl

/-- The seen values are the path's, where the bound ones have nodes. -/
theorem srcVals_seen {Es : Env} {ar : Arena} {ps : certcheck_mach.path_check.P} {N : Nat → Prop}
    (lt : ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat), N v.val → (envOf ps)[v.val]? = some i →
      i ≠ BeamcProofs.SsaSym.NONE → i < (absArena ar).length) :
    SrcVals Es ar ps (fun v => seenVal Es ar ps v.val) N :=
  ⟨fun v i hN hv ne => ⟨lt v i hN hv ne, (seenVal_bound hv ne).symm⟩, fun _ _ hv _ => (seenVal_readable hv).symm⟩

/-- `src_val`'s node of a named value denotes it, in any later arena of the checks. -/
theorem src_val_named {ar a arA : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P}
    {vx : BeamcCore.Opt.ssa.ValId → Option BeamcProofs.Spec.FullVal} {N : Nat → Prop}
    (S : SrcVals Es ar ps vx N) {u vn : U32} (hN : N u.val) (br : BoundOrReadable ps u.val) (g : Fr ar a)
    (h : certcheck_mach.path_check.src_val a f ps u = ok (vn, arA)) (nov : arA.overflow = false)
    (bd : (absArena arA).length < BeamcProofs.SsaSym.NONE) (ne : vn.val ≠ BeamcProofs.SsaSym.NONE) :
    vn.val < (absArena arA).length ∧ denote (absArena arA) Es vn.val = vx u := by
  have ne' : vn ≠ ssa_sym.sym.NONE := by rintro rfl; exact ne none_val
  rcases src_val_cases h ne' with ⟨he, hne, rfl⟩ | ⟨he, ⟨hr, hi⟩ | ⟨hr, -⟩⟩
  · obtain ⟨lt, d⟩ := S.bound u _ hN he hne
    have p := (fr_down g nov bd).2
    exact ⟨lt_of_lt_of_le lt p.length_le, by rw [BeamcProofs.SsaSym.denote_prefix Es p _ lt, d]⟩
  · have r := BeamcProofs.SsaSym.Ext.intern_spec hi nov bd
    refine ⟨(List.getElem?_eq_some_iff.mp r.get).1, ?_⟩
    rw [denote.eq_def, r.get]
    exact S.readable u hN he hr
  · rcases br with ⟨i, hi, hin⟩ | hr'
    · rw [he] at hi; exact absurd (Option.some.inj hi).symm hin
    · rw [hr] at hr'; cases hr'

/-- **A named value's word represents it** through the machine's heap view. -/
theorem want_word_val (ev : EndVal X Es hv RT ma npin entryCsr st4 arF psF E ρ) (fF : EndFacts X.f X.linked arF)
    (hep : st4.epoch = psF.epoch) {ar a a1 : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} (hf : f = X.f)
    {vx : BeamcCore.Opt.ssa.ValId → Option BeamcProofs.Spec.FullVal} {N : Nat → Prop}
    (S : SrcVals Es ar psF vx N) {u w : U32} (hN : N u.val) (br : BoundOrReadable psF u.val) (g : Fr ar a)
    {lane : U8} (h : BeamcProofs.RouteB.Checker.EndLoc.WantRun f psF (.Val lane (.Val u)) st4.epoch w a a1)
    (ne : w ≠ ssa_sym.sym.NONE) (fin : Fr a1 arF) :
    ∀ x, vx u = some x → BeamcProofs.Sim.LaneRepr hv (valLane x) (ρ w.val) x := by
  subst hf
  rw [hep] at h
  exact BeamcProofs.RouteB.Checker.EndLoc.want_val_sound BeamcProofs.RouteB.Cut.Wexpand.wexpandSoundThm h ne fin
    fF.1.2.2.1 (bound_of fF) (fun a' arA vn g' hs nov bd hne => src_val_named S hN br (g.trans g') hs nov bd hne) ev.pv
    ev.hep ev.vsem ev.lt ev.vle ev.asound ev.moved ev.ws

/-- **An entry word's location** holds the activation's entry word. -/
theorem want_word_entry (ev : EndVal X Es hv RT ma npin entryCsr st4 arF psF E ρ) (fF : EndFacts X.f X.linked arF)
    {a a1 : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P} {reg ep w : U32}
    (h : BeamcProofs.RouteB.Checker.EndLoc.WantRun f ps (.EntryWord reg) ep w a a1) (fin : Fr a1 arF) : ρ w.val = entryCsr (UScalar.cast .U8 reg).val := by
  obtain ⟨k, k1, h⟩ : ∃ k k1, certcheck_mach.path_check.want_word a f ps (.EntryWord reg) ep k = ok (w, a1, k1) := by
    cases h with
    | word h => exact ⟨_, _, h⟩
    | moved hm => cases hm
  obtain ⟨c, rfl, hi⟩ := BeamcProofs.RouteB.Checker.EndLoc.want_entry_run h
  obtain ⟨nov, p⟩ := fr_down fin fF.1.2.2.1 (bound_of fF)
  rcases (ArenaOk.intern_ok hi).2.1 with o | n
  · rw [nov] at o; cases o
  have hw := BeamcProofs.CertCheck.BootCoh.wA (BeamcProofs.RouteB.Cut.Wexpand.prefix_get (ext_prefix p) n)
  have h1 := ev.pv.csr _ _ hw
  rw [ev.csr] at h1
  exact (Option.some.inj h1).symm

/-- `alloc_word` answers for a tuple's or a cons's node only. -/
theorem alloc_word_val {ar a1 : Arena} {ps : certcheck_mach.path_check.P} {v d w u : U32} {k k1 : U64}
    (h : certcheck_mach.path_check.alloc_word ar ps v d k = ok (w, a1, k1))
    (hv : ar.nodes.val[v.val]? = some (.Val u)) : w = ssa_sym.sym.NONE := by
  have none_of : ∀ {b : Arena} {c : U64}, ok (ssa_sym.sym.NONE, b, c) = ok (w, a1, k1) → w = ssa_sym.sym.NONE :=
    fun h => by have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact e.1.symm
  unfold certcheck_mach.path_check.alloc_word at h
  by_cases c1 : d > 8#u32
  · rw [if_pos c1] at h; exact none_of h
  rw [if_neg c1] at h
  by_cases c2 : ps.heap = ssa_sym.sym.NONE
  · rw [if_pos c2] at h; exact none_of h
  rw [if_neg c2] at h
  by_cases c3 : ps.heap0 = ssa_sym.sym.NONE
  · rw [if_pos c3] at h; exact none_of h
  rw [if_neg c3] at h
  by_cases c4 : ps.room <= 0#i64
  · rw [if_pos c4] at h; exact none_of h
  rw [if_neg c4] at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  rw [hv] at this
  cases this
  exact none_of h

/-- **A contract value whose node is its own `Val` leaf is defined**: the leaf's word exists only when the leaf is
alive, and an alive leaf has a value. -/
theorem want_word_leaf (ev : EndVal X Es hv RT ma npin entryCsr st4 arF psF E ρ) (fF : EndFacts X.f X.linked arF)
    (hep : st4.epoch = psF.epoch) {a a1 : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {u w : U32}
    {lane : U8} (h : BeamcProofs.RouteB.Checker.EndLoc.WantRun f psF (.Val lane (.Val u)) st4.epoch w a a1)
    (ne : w ≠ ssa_sym.sym.NONE) (fin : Fr a1 arF)
    (notDead : ∀ (vn : U32) (a' arA : Arena), Fr a a' →
      certcheck_mach.path_check.src_val a' f psF u = ok (vn, arA) → vn ≠ ssa_sym.sym.NONE →
      ¬ ((envOf psF)[u.val]? ≠ some vn.val ∧ psF.readable.val[u.val]? ≠ some true))
    (leaf : ∀ (vn : U32) (a' arA : Arena), Fr a a' → certcheck_mach.path_check.src_val a' f psF u = ok (vn, arA) →
      vn ≠ ssa_sym.sym.NONE → arA.overflow = false → (absArena arA).length < BeamcProofs.SsaSym.NONE →
      arA.nodes.val[vn.val]? = some (.Val u)) :
    ∃ x, Es.val u.val = some x := by
  have nov := fF.1.2.2.1
  have bd := bound_of fF
  obtain ⟨nov1, p1⟩ := fr_down fin nov bd
  have p1' : a1.nodes.val <+: arF.nodes.val := ext_prefix p1
  have bd1 := lt_of_le_of_lt p1.length_le bd
  obtain ⟨k, k1, h⟩ : ∃ k k1,
      certcheck_mach.path_check.want_word a f psF (.Val lane (.Val u)) st4.epoch k = ok (w, a1, k1) := by
    cases h with
    | word h => exact ⟨_, _, h⟩
    | moved hm fW hs h =>
      -- a value's own leaf has no moved word
      cases hm
      obtain ⟨vne, -, no⟩ := BeamcProofs.RouteB.Checker.MovedFrame.moved_is_leaf h
      obtain ⟨novA, pA⟩ := fr_down (BeamcProofs.RouteB.Checker.MovedFrame.gt_moved_is _ h) nov1 bd1
      exact absurd (leaf _ _ _ fW hs vne novA (lt_of_le_of_lt pA.length_le bd1)) (no _).1
  unfold certcheck_mach.path_check.want_word at h
  dsimp only at h
  obtain ⟨⟨arA, vn⟩, hv0, h⟩ := (bind_eq_ok _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨vn', arA'⟩, hs, hv0⟩ := (bind_eq_ok _ _ _).mp hv0
  cases Result.ok_injective hv0
  split at h
  · cases Result.ok_injective h; exact absurd rfl ne
  rename_i vne
  have fA : Fr arA a1 := PathGrows.gt_vword _ h
  obtain ⟨novA, pA⟩ := fr_down fA nov1 bd1
  have pA' : arA.nodes.val <+: a1.nodes.val := ext_prefix pA
  have hn := leaf vn a arA (Fr.refl _) hs vne novA (lt_of_le_of_lt pA.length_le bd1)
  -- its word came from `wexpand`, so the leaf is alive
  unfold certcheck_mach.path_check.vword certcheck_mach.path_check.vword_at at h
  obtain ⟨alive, hal, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w0, arW, workW⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  replace h : (if (w0 != ssa_sym.sym.NONE) = true then ok (w0, arW, workW)
    else if psF.epoch = psF.epoch then certcheck_mach.path_check.alloc_word arW psF vn 0#u32 workW
      else ok (ssa_sym.sym.NONE, arW, workW)) = ok (w, a1, k1) := h
  have gW : Fr arA arW := BeamcProofs.RouteB.Checker.ArenaFrame.gt_wexpand _ hw
  by_cases h0 : w0 = ssa_sym.sym.NONE
  · subst h0
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    have gw1 : Fr arW a1 := BeamcProofs.RouteB.Checker.ExitFrame.gt_alloc_word _ h
    obtain ⟨novW, pW⟩ := fr_down gw1 nov1 (lt_of_le_of_lt p1.length_le bd)
    have pAW := ext_prefix (gW.2 novW (lt_of_le_of_lt (pW.trans p1).length_le bd))
    exact absurd (alloc_word_val h (BeamcProofs.RouteB.Cut.Wexpand.prefix_get pAW hn)) ne
  · rw [if_pos (by simpa using h0)] at h
    cases Result.ok_injective h
    have live := BeamcProofs.RouteB.Cut.Wexpand.liveVals_of_alive (E := E) ev.ws.1.2 hw h0
      ⟨p1', fun h => absurd (nov1.symm.trans h) Bool.false_ne_true⟩ (ev.ws.2 _ hal).2
    have hF : arF.nodes.val[vn.val]? = some (.Val u) :=
      BeamcProofs.RouteB.Cut.Wexpand.prefix_get (pA'.trans p1') hn
    have hl := live vn.val .refl u hF
    obtain ⟨t, x, hvn, -⟩ := ev.pv.value vn.val hl (by
      rw [BeamcProofs.CertCheck.BootCoh.wA hF]; rfl)
    have hd : denote (absArena arF) Es vn.val = some x :=
      (ev.vsem.sem _ _ _ hvn).2.2 (by rintro ⟨o, a, b, h⟩; rw [hF] at h; cases h) |>.resolve_right
        fun hdr => notDead vn a arA (Fr.refl _) hs vne (ev.noDeadLeaf vn.val u t x hF hvn hdr)
    refine ⟨x, ?_⟩
    rw [denote.eq_def] at hd
    have : (absArena arF)[vn.val]? = some (.val u) := by
      simp only [absArena, List.getElem?_map, hF, Option.map_some]; rfl
    rw [this] at hd
    exact hd

/-- **A readable value the contract names is defined**: `src_val` interns its `Val` leaf. -/
theorem want_word_defined (ev : EndVal X Es hv RT ma npin entryCsr st4 arF psF E ρ) (fF : EndFacts X.f X.linked arF)
    (hep : st4.epoch = psF.epoch) {a a1 : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {u w : U32}
    (he : (envOf psF)[u.val]? = some BeamcProofs.SsaSym.NONE) (hr : psF.readable.val[u.val]? = some true)
    {lane : U8} (h : BeamcProofs.RouteB.Checker.EndLoc.WantRun f psF (.Val lane (.Val u)) st4.epoch w a a1)
    (ne : w ≠ ssa_sym.sym.NONE) (fin : Fr a1 arF) : ∃ x, Es.val u.val = some x := by
  refine want_word_leaf ev fF hep h ne fin (fun _ _ _ _ _ _ hc => hc.2 hr) (fun vn _ arA _ hs vne nov _ => ?_)
  rcases src_val_cases hs vne with ⟨h1, h2, -⟩ | ⟨-, ⟨-, hi⟩ | ⟨h2, -⟩⟩
  · rw [he] at h1; exact absurd (Option.some.inj h1).symm h2
  · rcases (ArenaOk.intern_ok hi).2.1 with o | n
    · rw [nov] at o; cases o
    · exact n
  · rw [hr] at h2; cases h2

end BeamcProofs.CertCheck.EdgeEnd

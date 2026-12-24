import BeamcProofs.RouteB.Checker.ExitWords
import BeamcProofs.CertCheck.Rebuild

/-!
# Rule 11, contracts at cut ends (LV): `end_loc` / `want_word`

At an `Edge` end the path re-establishes the end cut's contract: for each `(MachLoc, LocMeaning)`
of `contracts[ec].mach_locs`, `end_loc` computes the wanted word node (`want_word`) and the node
the location holds in the walk's final state (`reg_get` for a register, `loc_node` + `mem_read`
for a slot / ctx word), and accepts only when they are the **same node**.

This file reads off an accepted `end_loc`:
* `end_loc_run`: the wanted node is not `NONE`, the location's read returned that node
  (`EndRead`), and the two checks on a named value passed (`end_named`, CUT-NAMED-DEFINED;
  `one_word`, CUT-ONE-WORD);
* `want_val_sound`: for a `Val(Val u)` meaning, the wanted word represents the value `src_val`'s node of
  `u` denotes, in the last epoch through `vword` (`ExitWords.vword_sound`,
  hence `W-ALLOC-SOUND`), in an earlier one through `wexpand` (`WexpandSoundThm`);
* `want_entry_run`: an `EntryWord reg` meaning wants the interned `Csr reg` node.

What remains of rule 11 is the machine side of `EndRead` (the node `reg_get` / `mem_read` returns
denotes the location's machine word: the walk invariant's `HoldsM` / `mem_read_sem`), composed at
the cut end with step_glue (LV, 13:00); and the `Val(Const u)` meaning (`const_node`, row
`END-LOC-CONST`, LV with step_glue). Other `ValExpr`s make `want_word` return `NONE`, which
`end_loc` rejects (`CC_UNDEF`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.EndLoc

open BeamcCore.CertCheck
open BeamcProofs.SsaSym BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (absArena EnvDenote DefDominates ext_prefix src_val_sound)
open BeamcProofs.Spec.FullMachine (RegFile)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.Sim (LaneRepr HeapView)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.RouteB.Checker.ExitFrame (gt_src_val fr_down)
open BeamcProofs.RouteB.Checker.ExitWords

theorem valid_ne_end'' : opt_verify.VALID ≠ certcheck.CC_END := by
  unfold opt_verify.VALID certcheck.CC_END; decide

theorem valid_ne_undef : opt_verify.VALID ≠ certcheck.CC_UNDEF := by
  unfold opt_verify.VALID certcheck.CC_UNDEF; decide

/-- How the location's node was read at the end, returning `got` in arena `ar'`. -/
def EndRead (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena) (st : certcheck_mach.MState)
    (l : BeamcCore.Opt.certfmt.MachLoc) (got : Std.U32) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st' : certcheck_mach.MState) : Prop :=
  (∃ r, l = .Reg r ∧ certcheck_mach.reg_get ar1 st r = ok (got, ar', st')) ∨
  (st' = st ∧ ∃ a wd ar3, certcheck_mach.path_check.loc_node ar1 l = ok (some (a, wd), ar3) ∧
    certcheck_mach.mem_read ar3 st a wd = ok (got, ar'))

/-- **`end_loc` answering `VALID`**: the meaning's value is bound or readable (`end_named`), the wanted node is
not `NONE`, the location's read returned it, and it is the word the locations checked before hold for that value
(`one_word`, on the list `held` of them). -/
theorem end_loc_run {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {st st' : certcheck_mach.MState}
    {l : BeamcCore.Opt.certfmt.MachLoc} {mng : BeamcCore.Opt.certfmt.LocMeaning}
    {held held' : alloc.vec.Vec (Std.U32 × Std.U32)} {work work' : Std.U64}
    (h : certcheck_mach.path_check.end_loc ar f ps st (l, mng) held work =
      ok (opt_verify.VALID, ar', st', held', work')) :
    certcheck_mach.path_check.end_named ps mng = ok true ∧
    ∃ want ar1 work1, certcheck_mach.path_check.want_word ar f ps mng st.epoch work =
        ok (want, ar1, work1) ∧ want ≠ ssa_sym.sym.NONE ∧ EndRead ar1 st l want ar' st' ∧
      certcheck_mach.path_check.one_word held mng want = ok (opt_verify.VALID, held') := by
  simp only [certcheck_mach.path_check.end_loc] at h
  obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  rcases b with _ | _
  · rw [if_neg Bool.false_ne_true] at h
    exact absurd (congrArg Prod.fst (Result.ok_injective h)).symm valid_ne_undef
  rw [if_pos rfl] at h
  refine ⟨hb, ?_⟩
  obtain ⟨⟨want, ar1, work1⟩, hw, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  clear h
  try simp only [uncurry_apply_pair] at h1
  by_cases wn : want = ssa_sym.sym.NONE
  · simp only [wn, ↓reduceIte] at h1
    have := congrArg Prod.fst (Result.ok_injective h1); exact absurd this.symm valid_ne_undef
  · have wne := wn
    simp only [wn, ↓reduceIte] at h1
    refine ⟨want, ar1, work1, hw, wne, ?_⟩
    obtain ⟨⟨ar2, st1, work2, got⟩, hr, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
    clear h1
    try simp only [uncurry_apply_pair] at h2
    -- `end_word_code`: `CC_END` unless `got = want` (and the word reaches no term comparison)
    obtain ⟨code, hcode, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
    split at h2
    swap
    · rename_i hv
      exact absurd (congrArg Prod.fst (Result.ok_injective h2)) hv
    rename_i hv
    subst hv
    obtain ⟨⟨code1, held1⟩, h1w, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
    cases Result.ok_injective h2
    unfold certcheck_mach.path_check.end_word_code at hcode
    by_cases hc : (got != want) = true
    · simp only [hc, ↓reduceIte] at hcode
      exact absurd (Result.ok_injective hcode).symm valid_ne_end''
    · simp only [hc, ↓reduceIte, Bool.false_eq_true] at hcode
      have gw : got = want := by
        try simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hc
        first | exact hc | exact UScalar.eq_of_val_eq hc | simpa using hc
      subst gw
      cases l
      case Reg r =>
        obtain ⟨⟨g1, ar3, st2⟩, hg, hr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr
        cases Result.ok_injective hr
        exact ⟨.inl ⟨r, rfl, hg⟩, h1w⟩
      all_goals
        obtain ⟨⟨o, ar3⟩, hl, hr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr
        try simp only [uncurry_apply_pair] at hr
        obtain ⟨⟨a4, i4⟩, hm, hr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr
        cases Result.ok_injective hr
        cases o with
        | none =>
          cases Result.ok_injective hm
          exact absurd rfl wne
        | some p =>
          obtain ⟨a, wd⟩ := p
          obtain ⟨⟨g1, ar4⟩, hg, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
          cases Result.ok_injective hm
          exact ⟨.inr ⟨rfl, a, wd, ar3, hl, hg⟩, h1w⟩

/-- **The wanted word of a `Val(Val u)` meaning represents `u`'s value** `vx`, the value `src_val`'s node
denotes (`sv`), in any view `hv` above the epoch's view. -/
theorem want_val_sound {Side : SideT} (wsound : WexpandSoundThm Side)
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {lane : Std.U8} {u ep w : Std.U32} {work work1 : Std.U64}
    (h : certcheck_mach.path_check.want_word ar f ps (.Val lane (.Val u)) ep work =
      ok (w, ar1, work1))
    (ne : w ≠ ssa_sym.sym.NONE) (fin : Fr ar1 ar') (nov : ar'.overflow = false)
    (bd : (absArena ar').length < NONE)
    {vx : Option BeamcProofs.Spec.FullVal}
    (sv : ∀ arA vn, certcheck_mach.path_check.src_val ar f ps u = ok (vn, arA) → arA.overflow = false →
      (absArena arA).length < NONE → vn.val ≠ NONE →
      vn.val < (absArena arA).length ∧ denote (absArena arA) V vn.val = vx)
    {Ew : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar') Ew ρ) (hep : Ew.epoch = ep.val)
    (vsem : ValSem f V ar' Ew) (lt : LitsTrue ρ ps.lits)
    {hv : HeapView} (vle : Ew.view.Le hv) (asound : AllocWordSound V Ew ps ρ ar' hv)
    (ws : WSide Side f V Ew ρ ar' ps ep) :
    ∀ x, vx = some x → LaneRepr hv (valLane x) (ρ w.val) x := by
  unfold certcheck_mach.path_check.want_word at h
  dsimp only at h
  obtain ⟨⟨arA, vn⟩, hv0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨vn', arA'⟩, hs, hv0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hv0
  cases Result.ok_injective hv0
  split at h
  · cases Result.ok_injective h; exact absurd rfl ne
  · rename_i vne
    -- the arena after `src_val` is framed in the end arena
    have fA : Fr arA ar' := by
      split at h
      · exact (BeamcProofs.RouteB.Checker.ExitFrame.gt_vword_at _
          (by unfold certcheck_mach.path_check.vword at h; exact h)).trans fin
      · obtain ⟨alive, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        exact (BeamcProofs.RouteB.Checker.ArenaFrame.gt_wexpand _ h).trans fin
    obtain ⟨novA, preA⟩ := fr_down fA nov bd
    have bdA : (absArena arA).length < NONE := Nat.lt_of_le_of_lt preA.length_le bd
    have vne' : vn.val ≠ NONE := fun e =>
      vne (UScalar.eq_of_val_eq (by rw [e, BeamcProofs.SsaSym.Ext.none_val]))
    obtain ⟨inA, den⟩ := sv _ _ hs novA bdA vne'
    intro x hx
    have dx : denote (absArena ar') V vn.val = some x := by
      rw [denote_prefix V preA vn.val inA, den, hx]
    split at h
    · rename_i hepe
      rw [hepe] at hep ws
      exact vword_sound wsound h ne fin nov bd pv hep vsem lt vle asound ws x dx
    · obtain ⟨alive, halv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨novW, preW⟩ := fr_down fin nov bd
      have live := BeamcProofs.RouteB.Cut.Wexpand.liveVals_of_alive (E := Ew) ws.1.2 h ne
        ⟨ext_prefix preW, fun h => absurd (novW.symm.trans h) Bool.false_ne_true⟩ (ws.2 _ halv).2
      exact laneRepr_mono vle (wsound f V Ew ρ ar' ps.lits _ ep nov pv hep vsem lt ws.1 (ws.2 _ halv).1
        _ _ _ _ _ _ h ne (ext_prefix preW) novW live x dx)

/-- **The wanted word of a `Val(Const u)` meaning** (row `END-LOC-CONST`) represents the value of the
constant row defining `u` (its register, by `EnvDenote`'s `ConstRegs`), as `want_val_sound`. -/
theorem want_const_sound {Side : SideT} (wsound : WexpandSoundThm Side)
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {lane : Std.U8} {u ep w : Std.U32} {work work1 : Std.U64}
    (h : certcheck_mach.path_check.want_word ar f ps (.Val lane (.Const u)) ep work =
      ok (w, ar1, work1))
    (ne : w ≠ ssa_sym.sym.NONE) (fin : Fr ar1 ar') (nov : ar'.overflow = false)
    (bd : (absArena ar').length < NONE)
    {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote (absArena ar) V f entry ps regs pos) (dom : DefDominates f u pos)
    {Ew : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar') Ew ρ) (hep : Ew.epoch = ep.val)
    (vsem : ValSem f V ar' Ew) (lt : LitsTrue ρ ps.lits)
    {hv : HeapView} (vle : Ew.view.Le hv) (asound : AllocWordSound V Ew ps ρ ar' hv)
    (ws : WSide Side f V Ew ρ ar' ps ep) :
    ∀ x, regs (slot entry u) = some x → LaneRepr hv (valLane x) (ρ w.val) x := by
  unfold certcheck_mach.path_check.want_word at h
  dsimp only at h
  obtain ⟨⟨arA, vn⟩, hv0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨vn', arA'⟩, hs, hv0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hv0
  cases Result.ok_injective hv0
  split at h
  · cases Result.ok_injective h; exact absurd rfl ne
  · rename_i vne
    -- the arena after `const_node` is framed in the end arena
    have fA : Fr arA ar' := by
      split at h
      · exact (BeamcProofs.RouteB.Checker.ExitFrame.gt_vword_at _
          (by unfold certcheck_mach.path_check.vword at h; exact h)).trans fin
      · obtain ⟨alive, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        exact (BeamcProofs.RouteB.Checker.ArenaFrame.gt_wexpand _ h).trans fin
    obtain ⟨novA, preA⟩ := fr_down fA nov bd
    have bdA : (absArena arA).length < NONE := Nat.lt_of_le_of_lt preA.length_le bd
    have vne' : vn.val ≠ NONE := fun e =>
      vne (UScalar.eq_of_val_eq (by rw [e, BeamcProofs.SsaSym.Ext.none_val]))
    obtain ⟨-, inA, den⟩ := BeamcProofs.SsaSym.Ext.const_node_sound hs novA bdA env.2.2.1 dom vne'
    intro x hx
    have dx : denote (absArena ar') V vn.val = some x := by
      rw [denote_prefix V preA vn.val inA, den, hx]
    split at h
    · rename_i hepe
      rw [hepe] at hep ws
      exact vword_sound wsound h ne fin nov bd pv hep vsem lt vle asound ws x dx
    · obtain ⟨alive, halv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨novW, preW⟩ := fr_down fin nov bd
      have live := BeamcProofs.RouteB.Cut.Wexpand.liveVals_of_alive (E := Ew) ws.1.2 h ne
        ⟨ext_prefix preW, fun h => absurd (novW.symm.trans h) Bool.false_ne_true⟩ (ws.2 _ halv).2
      exact laneRepr_mono vle (wsound f V Ew ρ ar' ps.lits _ ep nov pv hep vsem lt ws.1 (ws.2 _ halv).1
        _ _ _ _ _ _ h ne (ext_prefix preW) novW live x dx)

/-- An `EntryWord reg` meaning wants the interned `Csr reg` node. -/
theorem want_entry_run {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {reg : Std.U32} {ep w : Std.U32} {work work1 : Std.U64}
    (h : certcheck_mach.path_check.want_word ar f ps (.EntryWord reg) ep work = ok (w, ar1, work1)) :
    ∃ k, UScalar.cast .U8 reg = k ∧
      ssa_sym.sym.Arena.intern ar (BeamcCore.Opt.ssa_sym.sym.Node.Csr k) = ok (w, ar1) := by
  unfold certcheck_mach.path_check.want_word at h
  dsimp only at h
  obtain ⟨k, hk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨i1, a1⟩, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  refine ⟨k, ?_, hi⟩
  simpa [lift] using (Result.ok_injective hk)

/-- **`EndRead`, the machine side of a register location**: in any state the walk's `HoldsM`
describes after the read, the register holds the word of the node the read returned
(`reg_get_holds` + `HoldsM.regs`). With `end_loc_run`, the location holds the wanted node's word.
The slot / ctx case (`mem_read`) is the named premise `END-READ-MEM` (LV, with `MemReadSem`). -/
theorem endRead_reg_word {ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {r got : Std.U32}
    (h : certcheck_mach.reg_get ar1 st r = ok (got, ar', st'))
    {ρ : Nat → BitVec 64} {φ : Nat → BeamcProofs.RouteB.Checker.MachInv.FlagState} {E : WEnv} {R : Reads}
    (hm : BeamcProofs.RouteB.Checker.MachInv.HoldsM ρ φ E st' R) : R.reg r.val = ρ got.val :=
  hm.regs _ _ (BeamcProofs.CertCheck.Rebuild.reg_get_holds h).2

end BeamcProofs.RouteB.Checker.EndLoc

import BeamcProofs.RouteB.Checker.ExitWords
import BeamcProofs.CertCheck.StartGrows

/-!
# Rule 11, contracts at cut ends (LV): `end_loc` / `want_word`

At an `Edge` end the path re-establishes the end cut's contract: for each `(MachLoc, LocMeaning)`
of `contracts[ec].mach_locs`, `end_loc` reads the node the location holds in the walk's final state (`reg_held` for a
register, `loc_node` + `mem_read` for a slot / ctx word) and accepts only when it is the meaning's word: the **same node**
as `want_word`'s, or a moved word of the named value (`moved_is`).

This file reads off an accepted `end_loc`:
* `end_loc_run`: the location's read returned a node (`EndRead`), the node is the meaning's word (`WantRun`), and the
  two checks on a named value passed (`end_named`, CUT-NAMED-DEFINED; `one_word`, CUT-ONE-WORD);
* `want_val_sound`: for a `Val(Val u)` meaning, the word represents the value `src_val`'s node of
  `u` denotes, in the last epoch through `vword` (`ExitWords.vword_sound`,
  hence `W-ALLOC-SOUND`), in an earlier one through `wexpand` (`WexpandSoundThm`), a moved one by `MovedIsSound`;
* `want_entry_run`: an `EntryWord reg` meaning wants the interned `Csr reg` node;
* `reg_held_holds`: a register's node is the one the state holds.

The machine side of `EndRead` is composed at the cut end (`CertCheck/EdgeEnd.lean`). Other `ValExpr`s make `want_word`
return `NONE`, which `end_loc` rejects (`CC_UNDEF`).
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
open BeamcProofs.RouteB.Checker.Rule6Args (MovedIsSound)
open BeamcProofs.RouteB.Checker.SrcFrame

theorem valid_ne_end'' : opt_verify.VALID ≠ certcheck.CC_END := by
  unfold opt_verify.VALID certcheck.CC_END; decide

theorem valid_ne_undef : opt_verify.VALID ≠ certcheck.CC_UNDEF := by
  unfold opt_verify.VALID certcheck.CC_UNDEF; decide

/-- How the location's node `got` was read at the end, in arena `ar`: the node the state holds in the register, or a read
of the memory. -/
def EndRead (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st : certcheck_mach.MState)
    (l : BeamcCore.Opt.certfmt.MachLoc) (got : Std.U32) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  (∃ r, l = .Reg r ∧ ar' = ar ∧ certcheck_mach.reg_held st r = ok got) ∨
  (∃ a wd ar3, certcheck_mach.path_check.loc_node ar l = ok (some (a, wd), ar3) ∧
    certcheck_mach.mem_read ar3 st a wd = ok (got, ar'))

/-- How `got` was found to be the meaning's word: it is the wanted node, or a moved word of the named value. -/
inductive WantRun (f : BeamcCore.Opt.ssa.SsaFunction) (ps : certcheck_mach.path_check.P)
    (mng : BeamcCore.Opt.certfmt.LocMeaning) (ep got : Std.U32) (ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop
  | word {w w1 : Std.U64} (h : certcheck_mach.path_check.want_word ar f ps mng ep w = ok (got, ar', w1)) :
      WantRun f ps mng ep got ar ar'
  | moved {lane : Std.U8} {u v : Std.U32} {aW aV : BeamcCore.Opt.ssa_sym.sym.Arena} {w w1 : Std.U64}
      (hm : mng = .Val lane (.Val u)) (fW : Fr ar aW) (hv : certcheck_mach.path_check.src_val aW f ps u = ok (v, aV))
      (h : certcheck_mach.path_check.moved_is aV ps v ep got w = ok (true, ar', w1)) :
      WantRun f ps mng ep got ar ar'

theorem gt_want_word {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {mng : BeamcCore.Opt.certfmt.LocMeaning} {epoch : Std.U32} {work : Std.U64} :
    BeamcProofs.RouteB.Checker.ArenaFrame.GT ar (certcheck_mach.path_check.want_word ar f ps mng epoch work)
      (fun x => x.2.1) := by
  rintro ⟨w, arW, wW⟩ h
  unfold certcheck_mach.path_check.want_word at h
  have tail : ∀ {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {v : Std.U32}, Fr ar ar1 →
      (if v = ssa_sym.sym.NONE then ok (ssa_sym.sym.NONE, ar1, work)
        else if epoch = ps.epoch then certcheck_mach.path_check.vword ar1 ps v work
        else do
          let alive ← certcheck_mach.path_check.alive_at ps epoch
          certcheck_word.wexpand ar1 ps.lits (alloc.vec.Vec.deref alive) v epoch work) = ok (w, arW, wW) →
      Fr ar arW := by
    intro ar1 v f1 h
    split at h
    · cases Result.ok_injective h; exact f1
    split at h
    · unfold certcheck_mach.path_check.vword at h
      exact f1.trans (BeamcProofs.RouteB.Checker.ExitFrame.gt_vword_at _ h)
    · obtain ⟨alive, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      exact f1.trans (BeamcProofs.RouteB.Checker.ArenaFrame.gt_wexpand _ h)
  cases mng with
  | Val lane e =>
    try dsimp only at h
    obtain ⟨⟨ar1, v⟩, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    refine tail ?_ h
    cases e with
    | Val u =>
      try dsimp only at h0
      obtain ⟨⟨v', a'⟩, hs, h0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h0
      cases Result.ok_injective h0
      exact gt_src_val _ hs
    | Const u =>
      try dsimp only at h0
      obtain ⟨⟨v', a'⟩, hs, h0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h0
      cases Result.ok_injective h0
      have g := BeamcProofs.CertCheck.StartGrows.constNode_grows hs
      exact Fr.of_grows ⟨g.1, g.2⟩
    | _ => cases Result.ok_injective h0; exact Fr.refl _
  | EntryWord r =>
    try dsimp only at h
    obtain ⟨k, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨i1, a1⟩, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    exact BeamcProofs.RouteB.Checker.ArenaFrame.gt_intern _ hi

theorem WantRun.fr {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P}
    {mng : BeamcCore.Opt.certfmt.LocMeaning} {ep got : Std.U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : WantRun f ps mng ep got ar ar') : Fr ar ar' := by
  cases h with
  | word h => exact gt_want_word _ h
  | moved _ fW hv h =>
    have fV := gt_src_val _ hv
    exact fW.trans (fV.trans (BeamcProofs.RouteB.Checker.MovedFrame.gt_moved_is _ h))

/-- `end_want` answering the node the location holds. -/
theorem end_want_run {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {mng : BeamcCore.Opt.certfmt.LocMeaning} {ep got : Std.U32}
    {work work' : Std.U64}
    (h : certcheck_mach.path_check.end_want ar f ps mng ep got work = ok (got, ar', work')) :
    WantRun f ps mng ep got ar ar' := by
  unfold certcheck_mach.path_check.end_want at h
  obtain ⟨⟨want, arW, wW⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  simp only [uncurry_apply_pair] at h
  have same : ok (want, arW, wW) = ok (got, ar', work') → WantRun f ps mng ep got ar ar' := by
    intro h
    cases Result.ok_injective h
    exact .word hw
  split at h
  · exact same h
  rename_i wne
  cases mng with
  | EntryWord r => exact same h
  | Val lane e =>
    cases e with
    | Val u =>
      dsimp only at h
      obtain ⟨⟨v, aV⟩, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨b, aM, wM⟩, hm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      simp only [uncurry_apply_pair] at h
      split at h
      · rename_i hb
        cases Result.ok_injective h
        subst hb
        exact .moved rfl (gt_want_word _ hw) hv hm
      · cases Result.ok_injective h
        exact absurd rfl wne
    | _ => exact same h

/-- **`end_loc` answering `VALID`**: the meaning's value is bound or readable (`end_named`), the location holds a node,
that node is a word of the meaning (`WantRun`), and it is the word the locations checked before hold for that value
(`one_word`, on the list `held` of them). -/
theorem end_loc_run {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {st : certcheck_mach.MState}
    {l : BeamcCore.Opt.certfmt.MachLoc} {mng : BeamcCore.Opt.certfmt.LocMeaning}
    {held held' : alloc.vec.Vec (Std.U32 × Std.U32)} {work work' : Std.U64}
    (h : certcheck_mach.path_check.end_loc ar f ps st (l, mng) held work =
      ok (opt_verify.VALID, ar', held', work')) :
    certcheck_mach.path_check.end_named ps mng = ok true ∧
    ∃ got ar1, EndRead ar st l got ar1 ∧ got ≠ ssa_sym.sym.NONE ∧ WantRun f ps mng st.epoch got ar1 ar' ∧
      certcheck_mach.path_check.one_word held mng got = ok (opt_verify.VALID, held') := by
  simp only [certcheck_mach.path_check.end_loc] at h
  obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  rcases b with _ | _
  · rw [if_neg Bool.false_ne_true] at h
    exact absurd (congrArg Prod.fst (Result.ok_injective h)).symm valid_ne_undef
  rw [if_pos rfl] at h
  refine ⟨hb, ?_⟩
  obtain ⟨⟨ar1, got⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨want, ar2, work1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  simp only [uncurry_apply_pair] at h
  by_cases wn : want = ssa_sym.sym.NONE
  · rw [if_pos wn] at h
    exact absurd (congrArg Prod.fst (Result.ok_injective h)).symm valid_ne_undef
  rw [if_neg wn] at h
  -- `end_word_code`: `CC_END` unless `got = want` (and the word reaches no term comparison)
  obtain ⟨code, hcode, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  swap
  · rename_i hv
    exact absurd (congrArg Prod.fst (Result.ok_injective h)) hv
  rename_i hv
  subst hv
  obtain ⟨⟨code1, held1⟩, h1w, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  unfold certcheck_mach.path_check.end_word_code at hcode
  by_cases hc : (got != want) = true
  · simp only [hc, ↓reduceIte] at hcode
    exact absurd (Result.ok_injective hcode).symm valid_ne_end''
  have gw : got = want := UScalar.eq_of_val_eq (by simpa using hc)
  subst gw
  refine ⟨got, ar1, ?_, wn, end_want_run hw, h1w⟩
  rcases l with r | s | s
  · obtain ⟨g1, hg, hr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr
    cases Result.ok_injective hr
    exact .inl ⟨r, rfl, rfl, hg⟩
  all_goals
    obtain ⟨⟨o, ar3⟩, hl, hr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr
    try simp only [uncurry_apply_pair] at hr
    cases o with
    | none =>
      cases Result.ok_injective hr
      exact absurd rfl wn
    | some p =>
      obtain ⟨a, wd⟩ := p
      obtain ⟨⟨g1, ar4⟩, hg, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr
      cases Result.ok_injective hm
      exact .inr ⟨a, wd, ar3, hl, hg⟩

/-- **The wanted word of a `Val(Val u)` meaning represents `u`'s value** `vx`, the value `src_val`'s node
denotes (`sv`), in any view `hv` above the epoch's view. -/
theorem want_val_sound {Side : SideT} (wsound : WexpandSoundThm Side)
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {lane : Std.U8} {u ep w : Std.U32} (run : WantRun f ps (.Val lane (.Val u)) ep w ar ar1)
    (ne : w ≠ ssa_sym.sym.NONE) (fin : Fr ar1 ar') (nov : ar'.overflow = false)
    (bd : (absArena ar').length < NONE)
    {vx : Option BeamcProofs.Spec.FullVal}
    (sv : ∀ a arA vn, Fr ar a → certcheck_mach.path_check.src_val a f ps u = ok (vn, arA) → arA.overflow = false →
      (absArena arA).length < NONE → vn.val ≠ NONE →
      vn.val < (absArena arA).length ∧ denote (absArena arA) V vn.val = vx)
    {Ew : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar') Ew ρ) (hep : Ew.epoch = ep.val)
    (vsem : ValSem f V ar' Ew) (lt : LitsTrue ρ ps.lits)
    {hv : HeapView} (vle : Ew.view.Le hv) (asound : AllocWordSound V Ew ps ρ ar' hv)
    (msound : MovedIsSound V ρ ar' ps ep hv) (ws : WSide Side f V Ew ρ ar' ps ep) :
    ∀ x, vx = some x → LaneRepr hv (valLane x) (ρ w.val) x := by
  cases run with
  | @moved lane' u' v aW aV w0 w1 hm fW hs h =>
    cases hm
    have fA := (BeamcProofs.RouteB.Checker.MovedFrame.gt_moved_is _ h).trans fin
    obtain ⟨novA, preA⟩ := fr_down fA nov bd
    have vne' : v.val ≠ NONE := fun e => (BeamcProofs.RouteB.Checker.MovedFrame.moved_is_leaf h).1
      (UScalar.eq_of_val_eq (by rw [e, BeamcProofs.SsaSym.Ext.none_val]))
    obtain ⟨inA, den⟩ := sv _ _ _ fW hs novA (Nat.lt_of_le_of_lt preA.length_le bd) vne'
    intro x hx
    exact msound _ _ _ _ _ _ h fin x (by rw [denote_prefix V preA _ inA, den, hx])
  | @word work work1 h =>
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
      obtain ⟨inA, den⟩ := sv _ _ _ (Fr.refl _) hs novA bdA vne'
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

/-- **`reg_held` answers with the node the state holds** in the register. -/
theorem reg_held_holds {st : certcheck_mach.MState} {r got : Std.U32}
    (h : certcheck_mach.reg_held st r = ok got) (ne : got ≠ ssa_sym.sym.NONE) :
    BeamcProofs.RouteB.Checker.MachInv.RegHolds st r.val got.val := by
  unfold certcheck_mach.reg_held at h
  obtain ⟨i, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · obtain ⟨⟨k, v⟩, hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨hl, hkv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
    simp only [uncurry_apply_pair] at h
    split at h
    · rename_i hk
      exact ⟨(k, v), by rw [hkv]; exact List.getElem_mem hl, by rw [hk],
        congrArg (fun x : Std.U32 => x.val) (Result.ok_injective h)⟩
    · exact absurd (Result.ok_injective h).symm ne
  · exact absurd (Result.ok_injective h).symm ne

end BeamcProofs.RouteB.Checker.EndLoc

import BeamcProofs.CertCheck.BifCmpWalk
import BeamcProofs.CertCheck.SegprodGrows
import BeamcProofs.CertCheck.BarNcKeep
import BeamcProofs.CertCheck.RegsIn
import BeamcProofs.CertCheck.SegprodGcSite
import BeamcProofs.RouteB.E2.Barrier
import BeamcProofs.RouteB.E2.TermCmp

/-!
# BIFCMP-WALK's `eff` at the producer's `B_BIFCMP` step (P1; lead 12-21 22:49)

* `pinnedKept_shape`: `call_clobbers_pinned_kept` for one return register writes that register,
  then only registers with no value (`NONE`), then the flags with no value.
* `stepEffect_call`: such a step leads from the reads before the call to `callReads`, given the
  return register's word.
* `eff_bifCmp`: `cohAtP_bifcmp`'s `eff` for the step `one_op` makes of `CallRt BifCmp`, from the
  runtime's row (`R-RT-BifCmp`). `E.termCmpWord` is the runtime's as the walk reads it (`Walk.WalkEnv`,
  `viewCmp`).
* `regs1_of_roles`: its `regs1`, from the checker's register roles.
* `bifcmp_prems_sat`: `eff`, `swf`, `regs1` and `cmp` hold together at such a row's writes.
* `cohAtP_bifcmp_producer`: `cohAtP_bifcmp` at the producer's step, `eff` and `regs1` discharged;
  `x86_conv`: its register conventions on x86-64; `row_of_rowSat`: its `row` from the runtime's row,
  signals arriving during the comparison included.
-/

namespace BeamcProofs.CertCheck.BifCmpEff

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.CertCheck.SubstMemo (vec_push_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Coh (Arena MState)
open BeamcProofs.CertCheck.AddSound (Grows)
open BeamcProofs.CertCheck.LiveWalk (grows_trans ovf_of_grows)
open BeamcProofs.CertCheck.BifCmpWalk
open BeamcProofs.CertCheck.SegprodSound (WFC PinInv XA)
open BeamcProofs.RouteB.E2.TermCmp

/-! ## The clobber list's shape -/

/-- A register write with no value. -/
def NoneReg (w : opt_verify.seg.Write) : Prop := w.val = opt_verify.seg.NONE ∧ ∃ r, w.loc = .Reg r

/-- `ws` is `ws0` followed by register writes with no value. -/
def Adds (ws0 ws : List opt_verify.seg.Write) : Prop := ∃ t, ws = ws0 ++ t ∧ ∀ w ∈ t, NoneReg w

theorem Adds.refl (ws : List opt_verify.seg.Write) : Adds ws ws := ⟨[], by simp, by simp⟩

theorem Adds.trans {a b c : List opt_verify.seg.Write} (h1 : Adds a b) (h2 : Adds b c) : Adds a c := by
  obtain ⟨t1, rfl, n1⟩ := h1
  obtain ⟨t2, rfl, n2⟩ := h2
  exact ⟨t1 ++ t2, by simp, fun w hw => (List.mem_append.mp hw).elim (n1 w) (n2 w)⟩

theorem push_adds {r : U32} {ws ws' : alloc.vec.Vec opt_verify.seg.Write}
    (h : alloc.vec.Vec.push ws
      ({ loc := (opt_verify.seg.Loc.Reg r), val := opt_verify.seg.NONE } : opt_verify.seg.Write) =
      ok ws') : Adds ws.val ws'.val :=
  ⟨_, vec_push_ok h, fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; exact ⟨rfl, _, rfl⟩⟩

theorem unless_adds {b : Bool} {r : U32} {ws ws' : alloc.vec.Vec opt_verify.seg.Write}
    (h : (if b = true then ok ws else alloc.vec.Vec.push ws
      ({ loc := (opt_verify.seg.Loc.Reg r), val := opt_verify.seg.NONE } : opt_verify.seg.Write)) =
      ok ws') : Adds ws.val ws'.val := by
  by_cases hk : b = true
  · rw [if_pos hk] at h; cases Result.ok_injective h; exact Adds.refl _
  · rw [if_neg hk] at h; exact push_adds h

theorem pool_adds {p : mach_verify.segprod.Prod} {keep : Slice U32}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    {y : alloc.vec.Vec U8 × U8 × U8 × U8 × U8 × U8 × U8 × alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.push_caller_saved_none_loop0 p ws keep 0#usize = ok y) :
    Adds ws.val y.2.2.2.2.2.2.2.val := by
  unfold mach_verify.segprod.push_caller_saved_none_loop0 at h
  refine loop_success
    (fun (x : alloc.vec.Vec opt_verify.seg.Write × Usize) =>
      mach_verify.segprod.push_caller_saved_none_loop0.body p keep x.1 x.2)
    (fun x => Adds ws.val x.1.val) (fun y => Adds ws.val y.2.2.2.2.2.2.2.val)
    ?_ ?_ (ws, 0#usize) y (Adds.refl _) h
  · rintro ⟨v, j⟩ y' inv hb
    dsimp only at inv hb ⊢
    unfold mach_verify.segprod.push_caller_saved_none_loop0.body at hb
    by_cases hc : j < alloc.vec.Vec.len p.ri.pool
    · rw [if_pos hc] at hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨r, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨b, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨ws1, hws1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      refine inv.trans ?_
      by_cases hbc : b = true
      · rw [if_pos hbc] at hws1
        cases Result.ok_injective hws1
        exact Adds.refl _
      · rw [if_neg hbc] at hws1
        obtain ⟨_, -, hws1⟩ := (bind_eq_ok _ _ _).mp hws1
        exact unless_adds hws1
    · rw [if_neg hc] at hb; cases Result.ok_injective hb
  · rintro ⟨v, j⟩ y inv hb
    dsimp only at inv hb ⊢
    unfold mach_verify.segprod.push_caller_saved_none_loop0.body at hb
    by_cases hc : j < alloc.vec.Vec.len p.ri.pool
    · rw [if_pos hc] at hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact inv

theorem f_adds {v : alloc.vec.Vec U8} {keep : Slice U32}
    {ws y : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.push_caller_saved_none_loop1 v ws keep 0#usize = ok y) :
    Adds ws.val y.val := by
  unfold mach_verify.segprod.push_caller_saved_none_loop1 at h
  refine loop_success
    (fun (x : alloc.vec.Vec opt_verify.seg.Write × Usize) =>
      mach_verify.segprod.push_caller_saved_none_loop1.body v keep x.1 x.2)
    (fun x => Adds ws.val x.1.val) (fun y => Adds ws.val y.val)
    ?_ ?_ (ws, 0#usize) y (Adds.refl _) h
  · rintro ⟨u, j⟩ y' inv hb
    dsimp only at inv hb ⊢
    unfold mach_verify.segprod.push_caller_saved_none_loop1.body at hb
    by_cases hc : j < alloc.vec.Vec.len v
    · rw [if_pos hc] at hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨ws1, hws1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      exact inv.trans (unless_adds hws1)
    · rw [if_neg hc] at hb; cases Result.ok_injective hb
  · rintro ⟨u, j⟩ y inv hb
    dsimp only at inv hb ⊢
    unfold mach_verify.segprod.push_caller_saved_none_loop1.body at hb
    by_cases hc : j < alloc.vec.Vec.len v
    · rw [if_pos hc] at hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact inv

set_option maxHeartbeats 1000000 in
/-- `push_caller_saved_none` with the pinned registers kept adds only writes with no value. -/
theorem pushNone_adds {p : mach_verify.segprod.Prod}
    {ws ws' : alloc.vec.Vec opt_verify.seg.Write} {keep : Slice U32}
    (h : mach_verify.segprod.push_caller_saved_none p ws keep true = ok ws') :
    Adds ws.val ws'.val := by
  unfold mach_verify.segprod.push_caller_saved_none at h
  obtain ⟨y, hy, h⟩ := (bind_eq_ok _ _ _).mp h
  have a0 := pool_adds hy
  obtain ⟨v, i, i1, i2, i3, i4, i5, ws1⟩ := y
  simp only [BeamcProofs.CertCheck.SegprodTrace.uncurry_eq] at h
  try dsimp only at h a0
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws2, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws3, h3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws4, h4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws5, h5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws6, h6, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [if_true] at h
  cases Result.ok_injective h
  exact ((((a0.trans (unless_adds h2)).trans (unless_adds h3)).trans (f_adds h4)).trans
    (unless_adds h5)).trans (unless_adds h6)

/-- The return registers' loop: one register write each. -/
theorem rets_loop {rets : Slice U32} {ph : U32} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.call_clobbers_loop rets (alloc.vec.Vec.new opt_verify.seg.Write) ph
      0#usize = ok ws) : ws.val = rets.val.map (fun r => ⟨.Reg r, ph⟩) := by
  unfold mach_verify.segprod.call_clobbers_loop at h
  refine loop_success
    (fun (y : alloc.vec.Vec opt_verify.seg.Write × Usize) =>
      mach_verify.segprod.call_clobbers_loop.body rets ph y.1 y.2)
    (fun y => y.2.val ≤ rets.val.length ∧ y.1.val = (rets.val.take y.2.val).map (fun r => ⟨.Reg r, ph⟩))
    (fun ws => ws.val = rets.val.map (fun r => ⟨.Reg r, ph⟩))
    ?_ ?_ (alloc.vec.Vec.new opt_verify.seg.Write, 0#usize) ws ?_ h
  · rintro ⟨v, i⟩ y' ⟨hle, hy⟩ hb
    dsimp only at hle hy hb
    unfold mach_verify.segprod.call_clobbers_loop.body at hb
    by_cases hc : i < Slice.len rets
    · rw [if_pos hc] at hb
      obtain ⟨x, hx, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨v1, hv1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i3, hi3, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      have gx := BeamcProofs.CertCheck.RegRoles.sget hx
      have hi := BeamcProofs.CertCheck.RegRoles.add1 hi3
      have hlt := (List.getElem?_eq_some_iff.mp gx).1
      dsimp only
      refine ⟨by omega, ?_⟩
      rw [vec_push_ok hv1, hy, hi, List.take_succ, gx]
      simp
    · rw [if_neg hc] at hb; cases Result.ok_injective hb
  · rintro ⟨v, i⟩ b ⟨hle, hy⟩ hb
    dsimp only at hle hy hb
    unfold mach_verify.segprod.call_clobbers_loop.body at hb
    by_cases hc : i < Slice.len rets
    · rw [if_pos hc] at hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      have : ¬ i.val < (Slice.len rets).val := hc
      simp only [Slice.len_val, Slice.length] at this
      rw [hy, List.take_of_length_le (by omega)]
  · exact ⟨by simp, by simp [alloc.vec.Vec.new]⟩

/-- **The clobbers of a call that returns in `c` and keeps the pinned registers**: `c`, registers
with no value, the flags with no value. -/
theorem pinnedKept_shape {p : mach_verify.segprod.Prod} {ar ar' : XA} {rets : Slice U32} {c : U32}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : rets.val = [c])
    (h : mach_verify.segprod.call_clobbers_pinned_kept p ar rets = ok (ws, ar')) :
    ∃ ph t, ws.val = ⟨.Reg c, ph⟩ :: (t ++ [⟨.Flags, opt_verify.seg.NONE⟩]) ∧
      ∀ w ∈ t, NoneReg w := by
  unfold mach_verify.segprod.call_clobbers_pinned_kept at h
  obtain ⟨⟨ph, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨ws1, hws1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [BeamcProofs.CertCheck.BarNcKeep.pk_loop_eq] at hws1
  obtain ⟨ws2, hws2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨w, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws3, hws3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨e1, -⟩ := Prod.mk.inj (Result.ok_injective h)
  subst e1
  unfold mach_verify.segprod.flags_none at hw
  have ew := Result.ok_injective hw
  subst ew
  obtain ⟨t, ht, hn⟩ := pushNone_adds hws2
  refine ⟨ph, t, ?_, hn⟩
  rw [vec_push_ok hws3, ht, rets_loop hws1, hr]
  simp

/-! ## The step effect -/

theorem none_idx : opt_verify.seg.NONE.val = noneIdx := by
  unfold opt_verify.seg.NONE noneIdx
  first | rfl | (unfold core.num.U32.MAX; rfl) | decide

/-- A write with a value is the return register's. -/
theorem valued_write {ws t : List SegWrite} {c i4 : U32}
    (hws : ws = ⟨.Reg c, i4⟩ :: (t ++ [⟨.Flags, opt_verify.seg.NONE⟩])) (ht : ∀ w ∈ t, NoneReg w) :
    ∀ w ∈ ws, w.val.val ≠ noneIdx → w = ⟨.Reg c, i4⟩ := by
  intro w hw hn
  rw [hws] at hw
  rcases List.mem_cons.mp hw with h | h
  · exact h
  · rcases List.mem_append.mp h with h | h
    · exact absurd (by rw [(ht w h).1, none_idx]) hn
    · rw [List.mem_singleton] at h; subst h; exact absurd none_idx hn

/-- **A call's writes lead to `callReads`**: the return register with the word its node has, the
other registers and the flags with no value. -/
theorem stepEffect_call {A : WArena} {E : WEnv} {R R' : Reads} {ws t : List SegWrite} {c i4 : U32}
    (hws : ws = ⟨.Reg c, i4⟩ :: (t ++ [⟨.Flags, opt_verify.seg.NONE⟩])) (ht : ∀ w ∈ t, NoneReg w)
    (word : ∀ ρ, PathVal A E ρ → R'.reg c.val = evalW A E ρ R (i4.val + 1) i4.val) :
    StepEffect A E R (callReads ws R R') ws := by
  have valued := valued_write hws ht
  have nomem : memW ws = [] := by
    unfold memW
    rw [List.filterMap_eq_nil_iff]
    intro w hw
    rw [hws] at hw
    rcases List.mem_cons.mp hw with h | h
    · subst h; rfl
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨-, r, hr⟩ := ht w h; rw [hr]
      · rw [List.mem_singleton] at h; subst h; rfl
  refine ⟨?_, fun r h => callReads_regK r h, ?_, ?_, ?_⟩
  · rintro r i ⟨k, hk, hl, hv, hne, -⟩ ρ pv
    have hw := valued _ (List.getElem_mem hk) (by rw [hv]; exact hne)
    rw [hw] at hl hv
    cases hl
    subst hv
    rw [callReads_written ⟨⟨.Reg c, i4⟩, by rw [hws]; exact List.mem_cons_self, c, rfl, rfl⟩]
    exact word ρ pv
  · rintro i ⟨k, hk, hl, hv, hne, -⟩
    have hw := valued _ (List.getElem_mem hk) (by rw [hv]; exact hne)
    rw [hw] at hl
    cases hl
  · intro h
    exact absurd rfl (h ⟨.Flags, opt_verify.seg.NONE⟩ (by rw [hws]; simp))
  · intro ρ _
    refine ⟨[], by rw [nomem]; rfl, fun k hk => ?_, ?_⟩
    · rw [nomem] at hk; simp at hk
    · rw [nomem]; rfl

set_option maxHeartbeats 2000000 in
/-- **BIFCMP-WALK's `eff` at the producer's step**: the `B_BIFCMP` step `one_op` makes of
`CallRt BifCmp` leads from the reads before the call to `callReads`, in any arena `T` the producer's
grows to. Given: the runtime's row (`row`), the walk's environment takes the runtime's comparison
(`hE`, `Walk.WalkEnv`), the producer's pins (`pin`), its register conventions are the machine's
(`hret`, `hargs`), and argument 3 holds the constant `const_before` found (`h3`). -/
theorem eff_bifCmp {W : Type} {arch : BeamcProofs.Sim.MachEv.Arch} {abi : BeamcProofs.Sim.MachEv.Abi}
    {prog : BeamcProofs.Sim.MachEv.Prog} {runtime : BeamcProofs.Spec.Runtime W}
    {s s' : BeamcProofs.Sim.MachEv.State W} {tr : BeamcProofs.Spec.Trace} {w₁ : W}
    {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' T : XA} {k : U32} {pos : Usize}
    {sp sp' : I64} {start : Usize} {on_path on' : alloc.vec.Vec U32} {first prev first' prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BifCmp k) pos sp start on_path
      first prev sub = ok (.Ok (.Step (.Barrier mach_verify.segprod.B_BIFCMP imm args ro) ws), p', ar',
        sp', on', first', prev', sub'))
    (g : Grows ar' T) (wf : WFC T) (no : T.overflow = false) (sm : T.nodes.val.length ≤ 4294967295)
    {E : WEnv} (row : BeamcProofs.Sim.MachEv.RowSem.holds arch abi prog runtime .termCmp s tr w₁ s')
    {names : List String}
    (hE : E.termCmpWord = BeamcProofs.RouteB.E2.TermCmp.viewCmp names runtime.termCmpWord)
    (hnm : BeamcProofs.RouteB.E2.TermCmp.AtomNames names prog)
    (vle : E.view.Le (BeamcProofs.Sim.MachEv.heapView arch prog s)) (pin : PinInv p E s.m sp)
    (hret : p.ri.cret.val = arch.retReg)
    (hargs : ∀ i r, p.ri.args.val[i]? = some r → arch.arg s.m i = s.m.regs r.val)
    (h3 : ∀ r ex, p.ri.args.val[3]? = some r →
      mach_verify.segprod.const_before mf pos r = ok (some ex) →
      s.m.regs r.val = BitVec.ofNat 64 ex.val) :
    StepEffect (wArena T) E (Reads.ofState s.m)
      (callReads ws.val (Reads.ofState s.m) (Reads.ofState s'.m)) ws.val := by
  obtain ⟨-, -, a3, ex, x, y, z, a1, a2, ar1, ar2, ar3, ws0, ar4, n, i4, ar5, q, ws1, args1, v,
    ha3, hex, ha1, ha2, hx, hy, hz, hcc, e, he, hseg, hint, hsp, h0, hset, -, -, ho⟩ :=
    BeamcProofs.RouteB.E2.one_op_bifCmp h
  simp only [mach_verify.segprod.Op.Step.injEq] at ho
  obtain ⟨-, rfl⟩ := ho
  -- the arenas on the way to `T`
  have g5 : Grows ar5 T := grows_trans (BeamcProofs.CertCheck.SegprodTrace.sp_node_grows hsp) g
  have g4 : Grows ar4 T := grows_trans (BeamcProofs.CertCheck.AddSound.intern_grows hint) g5
  have g3 : Grows ar3 T := grows_trans (BeamcProofs.CertCheck.SegprodTrace.call_clobbers_pinned_kept_grows hcc) g4
  have g2 : Grows ar2 T := grows_trans (BeamcProofs.CertCheck.SegprodTrace.reg_grows hz) g3
  have g1 : Grows ar1 T := grows_trans (BeamcProofs.CertCheck.SegprodTrace.reg_grows hy) g2
  -- the write list
  obtain ⟨ph, t, hshape, hnone⟩ := pinnedKept_shape (c := UScalar.cast .U32 p.ri.cret) (by
    simp [Array.to_slice, Array.make]) hcc
  have hws : ws.val = ⟨.Reg (UScalar.cast .U32 p.ri.cret), i4⟩ ::
      (t ++ [⟨.Flags, opt_verify.seg.NONE⟩]) := by
    rw [hset]
    simp only [hshape, List.set_cons_zero, List.getElem_cons_zero]
  -- the comparison's node
  have hS : certcheck_mach.OPQ_TERM_CMP_SEG.val = 2080374784 := by
    simp [certcheck_mach.OPQ_TERM_CMP_SEG]
  have hn : ∃ c : U32, n = .Opaque c x y ∧ c.val = 2080374784 + e.val := by
    unfold certcheck_mach.term_cmp_seg at hseg
    obtain ⟨i, hi, hseg⟩ := (bind_eq_ok _ _ _).mp hseg
    obtain ⟨c, hc, hseg⟩ := (bind_eq_ok _ _ _).mp hseg
    have hiv : i.val = e.val := by
      rw [← Result.ok_injective hi]
      rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    exact ⟨c, (Result.ok_injective hseg).symm, by
      rw [BeamcProofs.CertCheck.TermCmpSubst.addVal hc, hS, hiv]⟩
  obtain ⟨c, rfl, hcv⟩ := hn
  have he2 : e.val < 2 ∧ ex.val = e.val := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, rfl⟩
  have hnode := (BeamcProofs.CertCheck.AddSound.intern_node hint g5.1 (ovf_of_grows g5 no)).1
  have hnw : (wArena T)[i4.val]? = some (.Opaque c x y) := by
    have := BeamcProofs.CertCheck.Rebuild.w_plain hnode (by
      simp only [decodeLeaf]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])
    simpa [ofExtracted] using this
  have kl := wf _ _ hnw
  refine stepEffect_call hws hnone fun ρ pv => ?_
  -- the operands' words are arguments 1 and 2
  have Wx := (BeamcProofs.CertCheck.SegprodSound.reg_writes hx).2 T wf g1.1 (ovf_of_grows g1 no) sm E ρ s.m pv pin
  have Wy := (BeamcProofs.CertCheck.SegprodSound.reg_writes hy).2 T wf g2.1 (ovf_of_grows g2 no) sm E ρ s.m pv pin
  have wx : evalW (wArena T) E ρ (Reads.ofState s.m) i4.val (u x) = arch.arg s.m 1 := by
    rw [hargs 1 a1 ha1, ← Wx.eval pv]
    exact evalW_stable (List.prefix_refl _) Wx.tree _ kl.1
  have wy : evalW (wArena T) E ρ (Reads.ofState s.m) i4.val (u y) = arch.arg s.m 2 := by
    rw [hargs 2 a2 ha2, ← Wy.eval pv]
    exact evalW_stable (List.prefix_refl _) Wy.tree _ kl.2
  have h3' : arch.arg s.m 3 = BitVec.ofNat 64 e.val := by
    rw [hargs 3 a3 ha3, h3 a3 ex ha3 hex, he2.2]
  have hcr : (UScalar.cast .U32 p.ri.cret : U32).val = arch.retReg := by
    rw [← hret]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  show s'.m.regs (UScalar.cast .U32 p.ri.cret : U32).val = _
  rw [hcr]
  exact bifCmp_cret_word hnw (show u c = opqTermCmpSeg + e.val from hcv) he2.1 row hE hnm vle wx wy h3'

/-! ## `regs1` -/

/-- **`cohAtP_bifcmp`'s `regs1`** from the registers the walk may name (`Q`: the checker's register
roles, `BarNcKeepRun.InRoles`): the state before the step names only those (`hin`), so do the step's
writes (`hW`, `RegRoles.checkMach_segWrites`) and the read leaves of the arena after them (`hL`,
`RegRoles.checkMach_leaves`), and the call keeps those the step does not write (`keep`, P4's
`keepRoles_bifcmp`). -/
theorem regs1_of_roles {Q : Nat → Prop} {R R' : Reads} {ar A0 A : Arena} {st S0 S : MState}
    {args : Slice U32} {ws : Slice SegWrite} {a : alloc.vec.Vec U32}
    (hin : BeamcProofs.CertCheck.RegsIn.SIn Q st) (hW : BeamcProofs.CertCheck.RegsIn.WritesIn Q ws)
    (hr : certcheck_mach.resolve_all ar st args = ok (a, A0, S0))
    (hw : certcheck_mach.apply_writes A0 S0 ws = ok (true, A, S))
    (hL : BeamcProofs.CertCheck.RegsIn.LeavesIn Q A)
    (keep : ∀ r, Q r → ¬ WritesReg ws.val r → R'.reg r = R.reg r) :
    ∀ r x, RegHolds S r x → ¬ WritesReg ws.val r → R'.reg r = R.reg r := by
  have ks := BeamcProofs.CertCheck.RegsIn.ks_trans
    (BeamcProofs.CertCheck.RegsIn.ks_resolveAll Q R hr)
    (BeamcProofs.CertCheck.RegsIn.ks_applyWrites Q R hW hw)
  exact fun r x hx hn => keep r ((ks.2.1 hL hin).1 r x hx) hn

/-! ## The premises hold together -/

/-- **`eff`, `swf`, `regs1` and `cmp` hold together at a `B_BIFCMP` row's writes** (Fable 12-21: each was
once stated so that no real step met it): `cret` takes the comparison of two registers' words, every
other write has no value, the flags are clobbered. For the reads `R` before the call and the
runtime's comparison `tcw` there are reads `R'` after it such that `eff` holds in **every**
environment with that comparison (what `Walk.WalkEnv` fixes) and the view `v`, `swf` holds, every register the step
does not write is kept, and a prophecy that takes the point's memory meets `cmp` at every state. The
operands are register leaves, as at every step of the producer: it reads
arguments 1 and 2 with `reg`, which gives another node only for the `ctx` and `sp` registers. -/
theorem bifcmp_prems_sat {A : WArena} {R : Reads}
    {tcw : BeamcProofs.Sim.HeapView → BitVec 64 → BeamcProofs.Sim.Memory → BitVec 64 → BitVec 64 → BitVec 64}
    (v : BeamcProofs.Sim.HeapView)
    {ws : Slice SegWrite} {t : List SegWrite} {c i4 k x y r1 r2 : U32} {j : Nat} (wf : Arena.WF A)
    (hws : ws.val = ⟨.Reg c, i4⟩ :: (t ++ [⟨.Flags, opt_verify.seg.NONE⟩])) (ht : ∀ w ∈ t, NoneReg w)
    (hn : A[i4.val]? = some (.Opaque k x y)) (hk : u k = opqTermCmpSeg + j) (hj : j < 2)
    (hx : A[x.val]? = some (.InReg r1)) (hy : A[y.val]? = some (.InReg r2))
    (nx : x ≠ ssa_sym.sym.NONE) (ny : y ≠ ssa_sym.sym.NONE) :
    ∃ R' : Reads,
      (∀ E ρ, E.termCmpWord = tcw → E.view = v → PathVal A E ρ →
        StepEffect A E R (callReads ws.val R R') ws.val) ∧
      BeamcProofs.CertCheck.Walk.SegWF A ws ∧
      (∀ r, ¬ WritesReg ws.val r → R'.reg r = R.reg r) ∧ R'.flags = none ∧
      ∀ st : MState,
        BeamcProofs.CertCheck.TermCmpSubst.CmpAt (fun _ _ => some R.mem) R st := by
  have mt : ∀ {z r : U32}, A[z.val]? = some (.InReg r) → MachTree A z.val := fun h =>
    .mk h (by simp [allowedW]) (by simp [flagsPlaced, kidsW]) (by simp [kidsW]) (by simp [kidsW])
  have kl := wf _ _ hn
  have tc : BeamcProofs.CertCheck.TermCmpSubst.TermCmpNode A i4.val :=
    ⟨k, x, y, j, hn, hk, hj, nx, ny, mt hx, mt hy, by rw [hx]; rfl, by rw [hy]; rfl⟩
  have seg_none : opt_verify.seg.NONE = ssa_sym.sym.NONE := by
    unfold opt_verify.seg.NONE ssa_sym.sym.NONE; rfl
  have valued : ∀ n (hl : n < ws.val.length), ws.val[n].val ≠ ssa_sym.sym.NONE →
      ws.val[n] = ⟨.Reg c, i4⟩ := fun n hl hv =>
    valued_write hws ht _ (List.getElem_mem hl) (fun e => hv (UScalar.eq_of_val_eq (by
      rw [e, ← seg_none, none_idx])))
  refine ⟨{ R with
    reg := Function.update R.reg c.val (tcw v (BitVec.ofNat 64 j) R.mem (R.reg r1.val) (R.reg r2.val))
    flags := none, xflags := none, mulOverflow := none }, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, rfl,
    fun st => rfl⟩
  · intro E ρ hE hv pv
    refine stepEffect_call hws ht fun ρ' _ => ?_
    have leaf : ∀ {z r : U32}, A[z.val]? = some (.InReg r) → z.val < i4.val →
        evalW A E ρ' R i4.val (u z) = R.reg r.val := fun {z r} h hl => by
      obtain ⟨f, hf⟩ : ∃ f, i4.val = f + 1 := ⟨i4.val - 1, by omega⟩
      rw [hf]
      show evalNode A E ρ' R (fun j => evalW A E ρ' R f j) z.val A[z.val]? = _
      rw [h]; rfl
    rw [termCmpSeg_evalW hn hk hj, leaf hx kl.1, leaf hy kl.2, hE, hv]
    simp
  · intro n hl hv
    rw [valued n hl hv]
    exact .inr ⟨⟨c, rfl⟩, tc⟩
  · intro n hl hv _
    rw [valued n hl hv, hn]
    rfl
  · intro n hl a wd hloc
    exfalso
    have hm : ws.val[n] ∈ (⟨.Reg c, i4⟩ :: (t ++ [⟨.Flags, opt_verify.seg.NONE⟩]) : List SegWrite) :=
      Eq.mp (congrArg (fun l => ws.val[n] ∈ l) hws) (List.getElem_mem hl)
    generalize ws.val[n] = w at hm hloc
    rcases List.mem_cons.mp hm with h | h
    · subst h; cases hloc
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨-, r, hr⟩ := ht _ h; rw [hr] at hloc; cases hloc
      · rw [List.mem_singleton] at h; subst h; cases hloc
  · intro n hl hloc hv
    rw [valued n hl hv] at hloc
    cases hloc
  · intro r hr
    have hne : r ≠ c.val := fun e => hr ⟨⟨.Reg c, i4⟩, by rw [hws]; exact List.mem_cons_self, c, rfl, e.symm⟩
    exact Function.update_of_ne hne _ _

/-! ## BIFCMP-WALK at the producer's step -/

/-- **An accepted `B_BIFCMP` iteration, with its operand check** (CMP-OPERANDS): the arguments resolved, the first two
known terms, the writes applied, and the walk stops with the arena the writes leave. -/
theorem bifcmp_inv_ops {s : opt_verify.seg.Segment} {choices : Slice U32} {ar ar' : Arena} {st st' : MState}
    {cur cur' : certcheck_mach.Cursor} {ev ev' : certcheck_mach.Ev} {run' : Bool}
    {stp : opt_verify.seg.SymStep} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro)
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k) :
    ∃ a A0 S0 S, certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) = ok (a, A0, S0) ∧
      certcheck_mach.cmp_operands_ok A0 S0 (alloc.vec.Vec.deref a) = ok true ∧
      certcheck_mach.apply_writes A0 S0 (alloc.vec.Vec.deref stp.writes) = ok (true, ar', S) ∧ run' = false := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  obtain ⟨stp', hidx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est, hk] at h
  simp only [↓reduceIte] at h
  rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
  simp only [decide_eq_true_eq, ↓reduceIte] at h
  obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  -- CMP-OPERANDS: both operands are terms
  obtain ⟨b2, hops, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  rename_i hb2
  subst hb2
  obtain ⟨⟨b1, ar2, st2⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if b1 = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
  split at h
  swap
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  rename_i hb1
  subst hb1
  obtain ⟨carry, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st4, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, -, -, -, hrun⟩ := e
  exact ⟨a, ar1, st1, st2, hr, hops, hw, hrun.symm⟩

/-- `bifcmp_inv_ops` without the operand check. -/
theorem bifcmp_inv {s : opt_verify.seg.Segment} {choices : Slice U32} {ar ar' : Arena} {st st' : MState}
    {cur cur' : certcheck_mach.Cursor} {ev ev' : certcheck_mach.Ev} {run' : Bool}
    {stp : opt_verify.seg.SymStep} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro)
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k) :
    ∃ a A0 S0 S, certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) = ok (a, A0, S0) ∧
      certcheck_mach.apply_writes A0 S0 (alloc.vec.Vec.deref stp.writes) = ok (true, ar', S) :=
  let ⟨a, A0, S0, S, hr, _, hw, _⟩ := bifcmp_inv_ops h hstp hk nobad
  ⟨a, A0, S0, S, hr, hw⟩

/-- **The producer's x86-64 register conventions are the machine's**: the return register and the
argument registers (`eff_bifCmp`'s `hret`, `hargs`). -/
theorem x86_conv {r : mach_verify.segprod.Regs}
    (h : mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok r) :
    r.cret.val = BeamcProofs.Sim.MachEv.Arch.x86.retReg ∧
      ∀ (m : BeamcProofs.Sim.MState) i q, r.args.val[i]? = some q →
        BeamcProofs.Sim.MachEv.Arch.x86.arg m i = m.regs q.val := by
  have ha := (BeamcProofs.CertCheck.SegprodGcSite.regs_of_fields h).1
  have hc : r.cret = beamc_core.mach.X86_REGS.cret := by
    unfold mach_verify.segprod.regs_of at h
    obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v2, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v3, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    rfl
  refine ⟨by rw [hc]; unfold beamc_core.mach.X86_REGS; rfl, fun m i q hq => ?_⟩
  have e : BeamcProofs.Sim.MachEv.Arch.x86.cArgs = r.args.val.map (fun q => q.val) := by
    rw [ha]
    unfold beamc_core.mach.X86_REGS beamc_core.mach.X86_ARGS
    rfl
  unfold BeamcProofs.Sim.MachEv.Arch.arg
  rw [e, List.getElem?_map, hq]
  rfl

/-- **The comparison's row covers signals that arrive during it**: `RowSat` lets signals arrive
after the row's own effect (`mayExhaust`: messages appended, the world moved, an exit pending), and
its `s'` is the state after them. The row's effect holds at that `s'` (`cohAtP_bifcmp_producer`'s
`row`), so the walk's `CohAtP` is kept across the arrivals too. Pairing them with a source event is
not said here. -/
theorem row_of_rowSat {W : Type} {arch : BeamcProofs.Sim.MachEv.Arch}
    {abi : BeamcProofs.Sim.MachEv.Abi} {prog : BeamcProofs.Sim.MachEv.Prog}
    {runtime : BeamcProofs.Spec.Runtime W}
    -- the type is left to `RowSat` (#1947 changes it)
    {signals : _} {row : BeamcProofs.Sim.MachEv.AbiRow} {m m' : BeamcProofs.Sim.MachEv.State W}
    {tr : BeamcProofs.Spec.Trace}
    (h : BeamcProofs.Sim.MachEv.RowSat arch abi prog runtime signals row m tr m')
    (hs : row.sem = .termCmp) :
    ∃ w₁, BeamcProofs.Sim.MachEv.RowSem.holds arch abi prog runtime .termCmp m tr w₁ m' := by
  unfold BeamcProofs.Sim.MachEv.RowSat at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hr, -⟩ := h
  exact ⟨w₁, hs ▸ hr⟩

variable {Zn : BeamcProofs.CertCheck.Region.Zones} {hv : BeamcProofs.Sim.HeapView}
  {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
  {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
  {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}

open BeamcProofs.CertCheck.Walk in
set_option maxHeartbeats 2000000 in
/-- **BIFCMP-WALK at the producer's step**: an accepted `B_BIFCMP` iteration on the step `one_op`
makes of `CallRt BifCmp` keeps `CohAtP Q0`, `Q0` within the walk's `WalkEnv …`, from the reads before the runtime's
comparison to those after it. `cohAtP_bifcmp` with `eff` (`eff_bifCmp`) and `regs1` (`regs1_of_roles`) discharged.
What is left, by row: `swf` (`segWF_of_check_segment`), `cmp` (CMPMEM-PROPHECY),
`kept` (FRAME-KEPT, BIFCMP-SP-ARG), `memOpen` (MEMAT-PROPHECY),
`h3` (`const_before`'s constant is in its register at the call: a fact of the straight-line run into
it), the register roles (`hin`: `RegsIn` along the walk, `BarNcKeepRun.regsIn_checkMach` / `sIn_start`;
`hW`: `RegRoles.checkMach_segWrites`; `hL`: `RegRoles.checkMach_leaves`), and the machine's facts at
the call (`row`, `row_of_rowSat`; `hctx`, `hsp`, `keep`), `hY` and `hnm` (TERMCMP-ENV-WORD), `vle` (the walk's view is below the machine's), and that the step
is the producer's (`hone`, `g`). -/
theorem cohAtP_bifcmp_producer {W : Type} {arch : BeamcProofs.Sim.MachEv.Arch}
    {abi : BeamcProofs.Sim.MachEv.Abi} {prog : BeamcProofs.Sim.MachEv.Prog}
    {runtime : BeamcProofs.Spec.Runtime W} {m m' : BeamcProofs.Sim.MachEv.State W}
    {tr : BeamcProofs.Spec.Trace} {w₁ : W}
    {entryCsr : Nat → BitVec 64} {spE ctxE : BitVec 64} {Y : Syms}
    -- the walk's predicate on its environment
    {Q0 : WEnv → Prop} (hQ0 : FrameStable Q0) (walk : ∀ E, Q0 E → WalkEnv entryCsr spE ctxE Y E)
    -- the iteration
    (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro)
    (c : CohAtP Q0 Zn (Reads.ofState m.m) hv cm ma vn pin lits (ar, st))
    (fa : Facts ar') (sia : InArena (ar', st'))
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar'))
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    -- the producer's step
    {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {arP arP' : XA} {k : U32} {pos : Usize}
    {sp sp' : I64} {start : Usize} {on_path on' : alloc.vec.Vec U32} {first prev first1 prev1 : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    (hone : mach_verify.segprod.one_op p mf sigs atoms arP (.CallRt .BifCmp k) pos sp start on_path
      first prev sub = ok (.Ok (.Step (.Barrier mach_verify.segprod.B_BIFCMP imm args ro) stp.writes),
        p', arP', sp', on', first1, prev1, sub'))
    (g : Grows arP' ar)
    -- the runtime's comparison
    (row : BeamcProofs.Sim.MachEv.RowSem.holds arch abi prog runtime .termCmp m tr w₁ m')
    {names : List String}
    (hY : Y.termCmpWord = BeamcProofs.RouteB.E2.TermCmp.viewCmp names runtime.termCmpWord)
    (hnm : BeamcProofs.RouteB.E2.TermCmp.AtomNames names prog)
    (vle : hv.Le (BeamcProofs.Sim.MachEv.heapView arch prog m))
    (hctx : m.m.regs p.ri.ctx.val = ctxE) (hsp : m.m.regs p.ri.sp.val = spE + sp.bv)
    (hret : p.ri.cret.val = arch.retReg)
    (hargs : ∀ i r, p.ri.args.val[i]? = some r → arch.arg m.m i = m.m.regs r.val)
    (h3 : ∀ r ex, p.ri.args.val[3]? = some r →
      mach_verify.segprod.const_before mf pos r = ok (some ex) →
      m.m.regs r.val = BitVec.ofNat 64 ex.val)
    -- the registers the walk may name
    {Q : Nat → Prop} (hin : BeamcProofs.CertCheck.RegsIn.SIn Q st)
    (hW : BeamcProofs.CertCheck.RegsIn.WritesIn Q (alloc.vec.Vec.deref stp.writes))
    (hL : BeamcProofs.CertCheck.RegsIn.LeavesIn Q ar')
    (keep : ∀ r, Q r → ¬ WritesReg (alloc.vec.Vec.deref stp.writes).val r →
      m'.m.regs r = m.m.regs r)
    -- the other rows
    (swf : SegWF (wArena ar) (alloc.vec.Vec.deref stp.writes))
    (cmp : BeamcProofs.CertCheck.TermCmpSubst.CmpAt cm (Reads.ofState m.m) st)
    (kept : ∀ a A0 S0 A S carry,
      certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) = ok (a, A0, S0) →
      certcheck_mach.apply_writes A0 S0 (alloc.vec.Vec.deref stp.writes) = ok (true, A, S) →
      certcheck_mach.noncollect_frame_carry A { S with flags := ssa_sym.sym.NONE }
        mach_verify.segprod.B_BIFCMP (alloc.vec.Vec.deref args) = ok carry →
      ∀ E ρ φ, BeamcProofs.CertCheck.Coh.Coh Zn
          { Reads.ofState m'.m with mem := (Reads.ofState m.m).mem } A S E ρ φ →
        Q0 E → ∀ e ∈ carry.val,
        (Reads.ofState m'.m).mem.read64 (ρ e.1.val) = (Reads.ofState m.m).mem.read64 (ρ e.1.val))
    (memOpen : ma.Carries st.epoch.val st'.epoch.val (Reads.ofState m'.m).mem) :
    CohAtP Q0 Zn (Reads.ofState m'.m) hv cm ma vn pin lits (ar', st') := by
  obtain ⟨a, A0, S0, S1, hr, hw⟩ := bifcmp_inv h hstp hk nobad
  have g2 := applyWrites_grows (Reads.ofState m.m) hw
  have fa0 : Facts A0 := facts_back' (a := (A0, S0)) (b := (ar', S1)) g2 fa
  obtain ⟨wf0, -, no0, sm0, -⟩ := fa0
  have g1 : Grows ar A0 :=
    (BeamcProofs.CertCheck.RegsIn.ks_resolveAll (fun _ => True) (Reads.ofState m.m) hr).1
  -- the environment's view stays below the call's
  have cv : CohAtP (fun E => Q0 E ∧ E.view.Le hv) Zn (Reads.ofState m.m) hv cm ma
      vn pin lits (ar, st) := by
    obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cov, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
    exact ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cov, lt, ll, vw, ci, ecm, ema, evn, pn, hp, vw⟩
  have hP : FrameStable (fun E => Q0 E ∧ E.view.Le hv) :=
    fun E E' a h => ⟨hQ0 E E' a h.1, by rw [a.2.1]; exact h.2⟩
  refine CohAtP.imp (fun _ h => h.1) (cohAtP_bifcmp hP (Reads.ofState m.m)
    (Reads.ofState m'.m) s choices stp h hstp hk cv fa sia nnv nobad ?_ ?_ swf cmp
    (fun a A0 S0 A S carry hr hw hcar E ρ φ hc hp => kept a A0 S0 A S carry hr hw hcar E ρ φ hc hp.1)
    memOpen)
  · rintro Zn' A S ⟨a', A', S', hr', rfl, rfl⟩ E ρ φ hc ⟨hE, vE⟩
    obtain ⟨⟨-, hsE, hcE⟩, hYE⟩ := walk E hE
    rw [hr] at hr'
    have e := Result.ok_injective hr'
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    have := eff_bifCmp hone (grows_trans g g1) wf0 no0 sm0 (E := E) row (hYE.1.trans hY) hnm (vE.trans vle)
      ⟨by rw [hctx, hcE], by rw [hsp, hsE]⟩ hret hargs h3
    simpa only [BeamcProofs.Ssa.deref_val] using this
  · intro a' A' S' A S hr' hw' r x hx hn
    rw [hr] at hr'
    have e := Result.ok_injective hr'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have hw2 := hw'
    rw [hw] at hw2
    have e := Result.ok_injective hw2
    simp only [Prod.mk.injEq, true_and] at e
    obtain ⟨rfl, rfl⟩ := e
    exact regs1_of_roles (R := Reads.ofState m.m) (R' := Reads.ofState m'.m) hin hW hr hw' hL keep r x hx hn

end BeamcProofs.CertCheck.BifCmpEff

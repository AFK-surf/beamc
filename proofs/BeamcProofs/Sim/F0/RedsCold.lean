/-
# F0 templates: `cold_yield`

Table entry `cold_yield: Moves; CallRt Yield sp; Moves; Jmp back | at call: A(0)=CTX, roots of the
RedsCheck` (`table.rs`): the cold path of `reds_check` when the decremented budget is exhausted.

The `Yield` row is a collecting OSBODY row: after it, a `Term` value is still represented only at
a root of the call's StackMap row (`Relocated`), a raw value only where nothing writes it (a CSR or a
frame slot that is not a root), and caller-saved registers are lost. The certificate places every
value live after the `RedsCheck` accordingly at the call (`CallSafe`), and the moves after the call
bring the values to the next row's locations, the same as the fall-through path's.

**Lemma** (`reds_cold`): from the cold label, the run reaches the `Yield` call with `CallSiteOk`;
for every step the row allows, the call emits `[.evYield]` (erased by `eraseInternalEvents`) and the
run continues to the next row's boundary, where `MachRel` holds with the source's `RedsCheck` step.
-/
import BeamcProofs.Sim.F0.Reds
import BeamcProofs.Sim.F0.Shared
import BeamcProofs.Sim.F0.Guard
import BeamcProofs.Sim.F0.Rows

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open MachEv MachRel

variable {W : Type}
variable {runtime : Runtime W}

/-- A word that represents the same value in every heap view (an immediate). -/
def ImmStable (w : BitVec 64) : Prop :=
  ∀ (h h' : HeapView) (v : FullVal), FullRepr h w v → FullRepr h' w v

/-- Where a value of `fn` may sit across a collecting call whose StackMap row is `row`: an
immediate (stable when it is a term), a CSR or an 8-aligned frame slot, a root when the value is a
term and not a root otherwise. -/
def CallSafe (arch : Arch) (fn : ssa.SsaFunction) (row : List FLoc) (id : ssa.ValId) : Src → Prop
  | .imm w => SsaSym.TyIs fn id .Term → ImmStable w
  | .reg r => r ∈ arch.csrs ∧ (SsaSym.TyIs fn id .Term → FLoc.reg r ∈ row) ∧
      (¬ SsaSym.TyIs fn id .Term → FLoc.reg r ∉ row)
  | .slot o => o.toNat % 8 = 0 ∧ (SsaSym.TyIs fn id .Term → FLoc.slot o.toNat ∈ row) ∧
      (¬ SsaSym.TyIs fn id .Term → FLoc.slot o.toNat ∉ row)
  | _ => False

/-- **The certificate of `cold_yield`** for the `RedsCheck` row at `pc` whose moves are `moves`,
whose decrement writes `reds`, whose cold label is at `kc` and whose rejoin label is at `p`.

A hand-written Lean mirror of the linear checker's entry `Form::ColdYield` (`table.rs:349`)
(`crates/beamc-core/src/mach_verify/linear/`). That the extracted `linear_check` accepting implies
it is the open scoreboard row `VERIFY-LINEAR-ROWS`. -/
structure RedsColdOk (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (g : Nat)
    (fc : FuncCert) (pc : Nat) (moves : List mach.MachOp) (reds kc p : Nat) : Prop where
  ops : ∃ (ops cm1 cm2 : List mach.MachOp) (sym gl back : Std.U32) (rs : List FLoc),
    prog.funcs[g]? = some ops ∧
    (∃ l, ops[kc]? = some (.Label l)) ∧
    (∀ i (h : i < cm1.length), ops[kc + 1 + i]? = some cm1[i]) ∧
    (MovesOk arch abi prog g cm1) ∧
    ops[kc + 1 + cm1.length]? = some (.CallRt .Yield sym) ∧
    prog.stackRoots g (kc + 1 + cm1.length + 1) = some rs ∧
    CallCert arch prog tbl g (kc + 1 + cm1.length) (.rt .Yield) ∧
    (∀ i (h : i < cm2.length), ops[kc + 1 + cm1.length + 1 + i]? = some cm2[i]) ∧
    (MovesOk arch abi prog g cm2) ∧
    ops[kc + 1 + cm1.length + 1 + cm2.length]? = some (.Jmp gl) ∧ LabelAt ops gl p ∧
    ops[p]? = some (.Label back) ∧ fc.opAt (pc + 1) = some (p + 1) ∧
    ∀ id l', fc.loc (pc + 1) id = some l' → ∃ l c, fc.loc pc id = some l ∧
      SrcOk arch abi prog g (Src.ofVLoc l') ∧ movesSrc arch cm2 (Src.ofVLoc l') = c ∧
      CallSafe arch fc.fn rs id c ∧ SrcOk arch abi prog g c ∧
      SrcOk arch abi prog g (movesSrc arch cm1 c) ∧
      (∀ r, movesSrc arch cm1 c = .reg r → r ≠ reds) ∧
      movesSrc arch moves (movesSrc arch cm1 c) = Src.ofVLoc l
  roots : RootsInFrame arch prog g
  raFrame : ∀ r, arch.raReg = some r → prog.frameSize g ≠ 0

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- A register is a root of a top-level call exactly when its StackMap row names it. -/
theorem reg_root_iff (top : s.frames = []) {k liveX : Nat} {written : CtxField → Bool}
    {rs : List FLoc} (hrs : prog.stackRoots s.func k = some rs) (r : Nat) :
    Loc.reg r ∈ machRoots arch abi prog s k liveX written ↔ FLoc.reg r ∈ rs := by
  simp only [machRoots, top, List.zipIdx_nil, List.flatMap_nil, List.append_nil, List.mem_append,
    List.mem_map, hrs, Option.getD_some]
  constructor
  · rintro ((⟨fl, hfl, e⟩ | ⟨f, hf, e⟩) | ⟨i, hi, e⟩)
    · cases fl with
      | reg r' => cases e; exact hfl
      | slot off => cases e
    · cases e
    · cases e
  · intro h; exact .inl (.inl ⟨_, h, rfl⟩)

/-- A frame slot named by the row is a root; one not named by it is not. -/
theorem slot_root_iff {lim : Nat} (env : MoveEnv arch abi prog s lim) (top : s.frames = [])
    (roots : RootsInFrame arch prog s.func)
    {k liveX : Nat} {written : CtxField → Bool} {rs : List FLoc}
    (hrs : prog.stackRoots s.func k = some rs) {o : BitVec 64}
    (slot : SlotIn arch prog s.func o) :
    Loc.slot (s.m.regs arch.spReg + o) ∈ machRoots arch abi prog s k liveX written ↔
      FLoc.slot o.toNat ∈ rs := by
  have room := env.room
  have lo := env.lo
  have topLt := s.stackTop.isLt
  unfold SlotIn at slot
  have oNat : (s.m.regs arch.spReg + o).toNat = (s.m.regs arch.spReg).toNat + o.toNat :=
    toNat_add_small _ _ (by omega)
  simp only [machRoots, top, List.zipIdx_nil, List.flatMap_nil, List.append_nil, List.mem_append,
    List.mem_map, hrs, Option.getD_some]
  constructor
  · rintro ((⟨fl, hfl, e⟩ | ⟨f, hf, e⟩) | ⟨i, hi, e⟩)
    · cases fl with
      | reg r' => cases e
      | slot off =>
        simp only [FLoc.at, Loc.slot.injEq] at e
        have bound := roots k rs hrs _ hfl off rfl
        have := congrArg BitVec.toNat e
        rw [oNat, toNat_add_small _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        have hoff : off = o.toNat := by omega
        rw [← hoff]; exact hfl
    · exfalso
      have hr : CtxReal abi f := by
        have hf' : f = .excReason ∨ f = .excTrace := by simp [List.mem_filter] at hf; tauto
        rcases hf' with rfl | rfl <;> trivial
      obtain ⟨_, _, outside⟩ := env.ctxw f hr
      have := congrArg BitVec.toNat (Loc.slot.inj e)
      simp only [ctxA] at outside
      rw [oNat] at this
      omega
    · exfalso
      obtain ⟨_, _, outside⟩ := env.ctxw (.xReg i) (show i < abi.xRegs by simp at hi; omega)
      have := congrArg BitVec.toNat (Loc.slot.inj e)
      simp only [ctxA] at outside
      rw [oNat] at this
      omega
  · intro h
    refine .inl (.inl ⟨_, h, ?_⟩)
    show Loc.slot (s.m.regs arch.spReg + BitVec.ofNat 64 o.toNat) = _
    rw [bv_ofNat_toNat]

/-- **`cold_yield`.** From the cold label (`RedsCold`), the run reaches the `Yield` call with
`CallSiteOk`; for every step the row allows, the call emits `[.evYield]` and the run continues to
the rejoin label, after which `MachRel` holds with the source's `RedsCheck` step. -/
theorem reds_cold (runtime : Runtime W) (one : runtime.ArrivalsOk prog.f0Adm) (code : Program)
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert runtime bootSp s t)
    (parity : prog.frameSize s.func = 0 ∨ (prog.frameSize s.func + arch.raPush) % 16 = 0)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = []) {cost : Nat}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.checkReductions cost)))
    {moves : List mach.MachOp} {reds kc p : Nat} {mc : MState}
    (cold : RedsCold arch abi prog s moves reds mc) (hkc : mc.pc = kc)
    (ok : RedsColdOk arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s.func fc
      t.frame.point.pc moves reds kc p) :
    let tbl := abiTable (W := W) arch thunkOf unpack exportOf
    ∃ tr t', FullSsa.step runtime code t = .next tr t' ∧ eraseInternalEvents tr = [] ∧
      ∃ sc, Run arch abi prog tbl runtime { s with m := mc } [] sc ∧
        sc.proc.pendingExit = s.proc.pendingExit ∧
        tbl.calleeAt prog sc.func sc.m.pc = some (.rt .Yield) ∧
        CallSiteOk arch abi prog (tbl.row (.rt .Yield)) (.rt .Yield) sc ∧
        ChainHereF arch prog tbl sc ∧
        ∀ trY sy, RowSat arch abi prog runtime tbl.signals (tbl.row (.rt .Yield)) sc trY sy →
          trY = [.evYield] ∧ ∃ sf, Run arch abi prog tbl runtime sy [] sf ∧
            MachRel arch abi prog cert runtime bootSp sf t' := by
  intro tbl
  obtain ⟨tr, t', step, htr, hpoint, hregs, hhand, hcaught, hstack, hworld, hmail⟩ :=
    step_reds runtime code t row
  refine ⟨tr, t', step, htr, ?_⟩
  obtain ⟨ops, cm1, cm2, sym, gl, back, rs, hops, ⟨lc, hlc⟩, laid1, ok1, hcall, hrs, hcc, laid2, ok2,
    hjmp, hgl, hback, hnext, locs⟩ := ok.ops
  obtain ⟨fc0, hfc0, -, -, henv, vals, typed⟩ := rel.here
  have efc : fc0 = fc := Option.some.inj (hfc0.symm.trans hfc)
  subst fc0
  have spP : arch.spReg ∈ pinned arch := by simp [pinned]
  have ctxP : arch.ctxReg ∈ pinned arch := by simp [pinned]
  have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
  have envS := machRel_moveEnv rel
  -- The cold label and the moves before the call.
  have eLab : MachEvStep arch abi prog tbl runtime { s with m := mc } [] { s with m := mc.adv } :=
    .localOp rel.running hops (.label (by rw [hkc]; exact hlc)) (.of_mem rfl)
  have deLab : Det arch abi prog tbl runtime { s with m := mc } [] { s with m := mc.adv } :=
    step_local' (s := { s with m := mc }) pok rel.running hops (.label (by rw [hkc]; exact hlc)) (wkAt_ops (s := { s with m := mc }) hops (by rw [hkc]; exact hlc) (by simp [Quiet]))
  have envL : MoveEnv arch abi prog ({ s with m := mc.adv } : MachEv.State W)
      (ctxWord abi s .heapLimit).toNat :=
    envS.with (cold.pinned _ spP) (cold.pinned _ ctxP) (cold.pinned _ heapP)
      (cold.untouched _ (untouched_ctx abiOk envS (fun _ h => by cases h)))
  obtain ⟨m1, run1, pc1, env1, keep1, view1, untouched1, words1⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok cm1
      ({ s with m := mc.adv } : MachEv.State W) rel.running hops
      (by intro i h; show ops[mc.pc + 1 + i]? = _; rw [hkc]; exact laid1 i h) ok1 envL
  have pin1 : ∀ r ∈ pinned arch, m1.regs r = s.m.regs r := fun r hr => by
    rw [keep1 r hr]; exact cold.pinned r hr
  have untL : ∀ a, Untouched arch abi prog s a →
      Untouched arch abi prog ({ s with m := mc.adv } : MachEv.State W) a := by
    intro a ⟨f1, f2, f3, f4⟩
    refine ⟨f1, ?_, f3, f4⟩
    show a.toNat + 8 ≤ (mc.regs arch.spReg).toNat ∨
      (mc.regs arch.spReg).toNat + (prog.frameSize s.func - saveBytes arch prog s.func) ≤ a.toNat
    rw [cold.pinned _ spP]; exact f2
  have unt1 : ∀ a, Untouched arch abi prog s a → m1.mem.read64 a = s.m.mem.read64 a :=
    fun a ua => by rw [untouched1 a (untL a ua)]; exact cold.untouched a ua
  let sc : MachEv.State W := { s with m := m1 }
  have pcC : m1.pc = kc + 1 + cm1.length := by rw [pc1]; show mc.pc + 1 + _ = _; rw [hkc]
  have callAt : prog.opAt s.func m1.pc = some (.CallRt .Yield sym) :=
    opAt_of hops (by rw [pcC]; exact hcall)
  have callee : tbl.calleeAt prog sc.func sc.m.pc = some (.rt .Yield) := by
    show (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt prog s.func m1.pc = _
    simp [AbiTable.calleeAt, callAt]
  have siteOk : CallSiteOk arch abi prog (tbl.row (.rt .Yield)) (.rt .Yield) sc :=
    machRel_callSiteOk rel parity (pin1 _ spP) (pin1 _ ctxP) (by rw [pcC]; exact hcc)
      (by intro fr h; rw [top] at h; cases h) (by have := archOk.raPush_le; omega)
  refine ⟨sc, by simpa only [List.nil_append] using (Run.single eLab deLab).trans run1, rfl, callee, siteOk,
    chainHereF_of_rel rel top pin1 unt1, ?_⟩
  intro trY sy sat
  obtain ⟨cr, w₁, holds, hw⟩ :=
    osBody_collect rfl (by intro h; cases h) (Nat.zero_le _) (show RowSat arch abi prog runtime tbl.signals
      (osBodyRow true true [] (fun _ => 0) .yield) sc trY sy from sat) rel.noExit
  obtain ⟨htrY, rfl⟩ := holds
  refine ⟨htrY, ?_⟩
  -- The values at the call.
  have envC : MoveEnv arch abi prog sc (ctxWord abi s .heapLimit).toNat :=
    envS.with (pin1 _ spP) (pin1 _ ctxP) (pin1 _ heapP)
      (unt1 _ (untouched_ctx abiOk envS (fun _ h => by cases h)))
  have viewC : heapView arch prog sc = heapView arch prog s :=
    view1.trans ((heapView_eq (arch := arch) (prog := prog) (s := ({ s with m := mc } : MachEv.State W))
      (s' := ({ s with m := mc.adv } : MachEv.State W)) rfl rfl rfl).trans cold.view)
  have hrsC : prog.stackRoots sc.func (sc.m.pc + 1) = some rs := by
    show prog.stackRoots s.func (m1.pc + 1) = _; rw [pcC]; exact hrs
  -- After the call.
  have funcY : sy.func = s.func := cr.func
  have spY : sy.m.regs arch.spReg = s.m.regs arch.spReg := by rw [cr.sp]; exact pin1 _ spP
  have sepC : Separated arch abi sc := sep_after abiOk rel pin1 unt1
  have sepY : Separated arch abi sy := cr.sep sepC
  have xpY : XExtraPlaced abi sy := cr.xplace (xplace_after abiOk rel unt1)
  have envY : MoveEnv arch abi prog sy (ctxWord abi sy .heapLimit).toNat :=
    { ctx := by rw [cr.ctxReg, cr.ctxAddr]; exact envC.ctx
      lo := by rw [spY, cr.stackLo]; exact envS.lo
      room := by rw [spY, cr.stackTop, funcY]; exact envS.room
      heap := sepY.1
      stackYoung := sepY.2.1
      ctxw := sepY.2.2.1
      ent := by rw [cr.entered, funcY]; exact rel.entered
      xpin := xpY.1
      xctx := xpY.2.2
      xyoung := xpY.2.1 }
  obtain ⟨m2, run2, pc2, env2, keep2, view2, untouched2, words2⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok cm2 sy cr.running
      (by rw [funcY]; exact hops)
      (by intro i h; rw [cr.pc, show sc.m.pc = m1.pc from rfl, pcC]; exact laid2 i h)
      (by rw [funcY]; exact ok2) envY
  -- `Jmp back` and the rejoin label.
  let m3 := (m2.goto p).adv
  have eJ : MachEvStep arch abi prog tbl runtime { sy with m := m2 } [] { sy with m := m2.goto p } :=
    .localOp cr.running (by rw [funcY]; exact hops)
      (.jmp (by show ops[m2.pc]? = _; rw [pc2, cr.pc, show sc.m.pc = m1.pc from rfl, pcC]; exact hjmp)
        hgl) (.of_mem rfl)
  have deJ : Det arch abi prog tbl runtime { sy with m := m2 } [] { sy with m := m2.goto p } :=
    step_local' (s := { sy with m := m2 }) pok cr.running (by rw [funcY]; exact hops)
      (.jmp (by show ops[m2.pc]? = _; rw [pc2, cr.pc, show sc.m.pc = m1.pc from rfl, pcC]; exact hjmp)
        hgl) (wkAt_ops (s := { sy with m := m2 }) (by rw [funcY]; exact hops) (by show ops[m2.pc]? = _; rw [pc2, cr.pc, show sc.m.pc = m1.pc from rfl, pcC]; exact hjmp) (by simp [Quiet]))
  have eB : MachEvStep arch abi prog tbl runtime { sy with m := m2.goto p } [] { sy with m := m3 } :=
    .localOp cr.running (by rw [funcY]; exact hops) (.label hback) (.of_mem rfl)
  have deB : Det arch abi prog tbl runtime { sy with m := m2.goto p } [] { sy with m := m3 } :=
    step_local' (s := { sy with m := m2.goto p }) pok cr.running (by rw [funcY]; exact hops) (.label hback) (wkAt_ops (s := { sy with m := m2.goto p }) (by rw [funcY]; exact hops) hback (by simp [Quiet]))
  have eta : ({ sy with m := m3 } : MachEv.State W) = { s with m := m3, proc := sy.proc } :=
    state_eta funcY (by rw [cr.frames]) (by rw [cr.running]; exact rel.running.symm) cr.stackTop
      cr.stackLo cr.entered
  have untY : ∀ a, Untouched arch abi prog s a → Untouched arch abi prog sy a := by
    intro a ⟨f1, f2, f3, xb⟩
    refine ⟨f1, ?_, ?_,
      (show a.toNat + 8 + 8 * xExtraCap abi ≤ sy.stackLo.toNat ∨ sy.stackLo.toNat ≤ a.toNat
        by rw [cr.stackLo]; exact xb)⟩
    · rw [spY, funcY]; exact f2
    · intro i hi; simp only [ctxA, cr.ctxAddr]; exact f3 i hi
  -- Stack words above the slot area survive the call.
  have stackWord : ∀ a, Untouched arch abi prog s a → (s.m.regs arch.spReg).toNat ≤ a.toNat →
      a.toNat + 8 ≤ s.stackTop.toNat → a.toNat % 8 = 0 → m3.mem.read64 a = s.m.mem.read64 a := by
    intro a ua lo hi al
    show m2.mem.read64 a = _
    rw [untouched2 a (untY a ua)]
    have inS : InStack arch sc a.toNat := ⟨by show (m1.regs _).toNat ≤ _; rw [pin1 _ spP]; exact lo, hi⟩
    rcases cr.stack a.toNat inS al with h | h
    · rw [bv_ofNat_toNat] at h; rw [h]; exact unt1 a ua
    · rw [bv_ofNat_toNat] at h
      exfalso
      obtain ⟨-, frame, -⟩ := ua
      refine not_root envC ok.roots top ?_ hi (machRoots_sub h)
      show (m1.regs arch.spReg).toNat + _ ≤ _
      rw [pin1 _ spP]
      rcases frame with h' | h'
      · omega
      · exact h'
  have notXsl : ∀ i, CtxField.stackLimit ≠ .xReg i := fun _ h => by cases h
  have limitY : ctxWord abi sy .stackLimit = ctxWord abi s .stackLimit := by
    rw [cr.ctxKept _ (by simp [List.not_mem_nil]) notXsl (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]
    exact unt1 _ (untouched_ctx abiOk envS notXsl)
  have viewF : heapView arch prog ({ s with m := m3, proc := sy.proc } : MachEv.State W) =
      heapView arch prog sy :=
    (heapView_eq (arch := arch) (prog := prog) (s := { sy with m := m2 })
      (s' := { s with m := m3, proc := sy.proc }) rfl rfl rfl).trans view2
  obtain ⟨ra, hra, raAbove, raBelow, raAl⟩ :=
    raLoc_slot (bootSp := bootSp) archOk fits rel top ok.raFrame
  have runF : Run arch abi prog tbl runtime sy [] { sy with m := m3 } := by
    simpa only [List.nil_append] using run2.trans ((Run.single eJ deJ).trans (Run.single eB deB))
  refine ⟨{ sy with m := m3 }, runF, ?_⟩
  rw [eta]
  apply machRel_rebuild rel top hfc
    (by show m2.regs _ = _; rw [keep2 _ spP]; exact spY)
    (by show m2.regs _ = _; rw [keep2 _ ctxP, cr.ctxReg]; exact pin1 _ ctxP) cr.ctxAddr
    (fun a h => by
      rw [hra] at h; cases h
      have ua : Untouched arch abi prog s ra := by
        have := envS.ctxw
        exact untouched_of_stack envS raAbove raBelow
      exact stackWord ra ua (by omega) raBelow raAl)
    (fun r h => by rw [hra] at h; cases h)
    (by
      show m2.mem.read64 (ctxA abi sy .stackLimit) = _
      rw [untouched2 _ (untouched_ctx abiOk envY notXsl)]
      exact limitY)
    (by
      have := sep_kept abiOk envY sepY keep2 untouched2
      rw [← eta]
      exact this)
    (by
      have := xplace_kept abiOk envY xpY untouched2
      rw [← eta]
      exact this)
    (by show m2.env = _; rw [env2, cr.env, funcY]; exact henv.symm)
    (by rw [hpoint]) hstack hhand hcaught
    ?_ (by rw [cr.pending]; exact rel.noExit)
    (by rw [hpoint]; show fc.opAt (t.frame.point.pc + 1) = some ((m2.goto p).pc + 1)
        exact hnext)
    ?_ (by rw [hregs]; exact typed)
  · -- The arrivals ahead: the boundary's pending ones, then the Yield row's.
    obtain ⟨pending, hfp, mail0⟩ := rel.ahead
    obtain ⟨msgs, hfm, lenLe, argsNew⟩ := hw
    refine ⟨pending ++ msgs, ?_, ?_⟩
    · show runtime.Fetches sy.proc.pid t'.process.world (pending ++ msgs) none sy.proc.world
      rw [hworld, cr.pid]
      exact Runtime.Fetches.trans hfp hfm
    · rw [viewF, hmail, List.map_append, ← List.append_assoc,
        ← List.take_append_drop sc.proc.mailbox.length sy.proc.mailbox]
      refine List.rel_append ?_ ?_
      · rw [show heapView arch prog s = heapView arch prog sc from viewC.symm] at mail0
        obtain ⟨-, keep⟩ := cr.relocated.2.1
        have lenT : (sy.proc.mailbox.take sc.proc.mailbox.length).length =
            sc.proc.mailbox.length := by
          rw [List.length_take]; omega
        apply List.forall₂_iff_get.mpr
        refine ⟨by rw [lenT]; exact (List.forall₂_iff_get.mp mail0).1, fun i h1 h2 => ?_⟩
        have h1' : i < sc.proc.mailbox.length := by rw [← lenT]; exact h1
        have repr := (List.forall₂_iff_get.mp mail0).2 i h1' h2
        obtain ⟨w', hw', repr'⟩ := keep i _ _ (List.getElem?_eq_getElem h1') repr
        have hi : i < sy.proc.mailbox.length := by omega
        rw [List.getElem?_eq_getElem hi] at hw'
        cases hw'
        simpa only [List.get_eq_getElem, List.getElem_take] using repr'
      · exact argsNew
  · -- The values at the next row.
    rw [hregs, hpoint]
    intro id x l' read hl'
    obtain ⟨l, c, hl, okL', hc, safe, okC, okC1, notReds, hsrc⟩ := locs id l' hl'
    obtain ⟨ty, hty, lane⟩ := vals id x l read hl
    -- The word at `c` before the call is the word at `l` at the boundary.
    have c1None : movesSrc arch cm1 c ≠ .none := by
      intro h; rw [h, movesSrc_none] at hsrc; exact ofVLoc_ne_none l hsrc.symm
    have cNone : c ≠ .none := by
      intro h; rw [h, movesSrc_none] at c1None; exact c1None rfl
    have wordC : srcWord arch m1 c = vlocWord arch s l := by
      rw [words1 c okC c1None, show srcWord arch mc.adv (movesSrc arch cm1 c) =
          srcWord arch mc (movesSrc arch cm1 c) by cases movesSrc arch cm1 c <;> rfl,
        cold.words _ okC1 notReds (by rw [hsrc]; exact ofVLoc_ne_none l), hsrc, srcWord_ofVLoc]
    -- The word at `l'` at the end is the word at `c` after the call.
    have wordF : vlocWord arch ({ s with m := m3, proc := sy.proc } : MachEv.State W) l' =
        srcWord arch sy.m c := by
      rw [← srcWord_ofVLoc]
      show srcWord arch ((m2.goto p).adv) _ = _
      rw [show srcWord arch ((m2.goto p).adv) (Src.ofVLoc l') = srcWord arch m2 (Src.ofVLoc l') by
          cases Src.ofVLoc l' <;> rfl,
        words2 _ (by rw [funcY]; exact okL') (by rw [hc]; exact cNone), hc]
    rw [viewF, wordF]
    have viewS : heapView arch prog s = heapView arch prog sc := viewC.symm
    rw [viewS] at lane
    have lane' : LaneRepr (heapView arch prog sc) ty (srcWord arch m1 c) x := by
      rw [wordC]; exact lane
    have spCY : sy.m.regs arch.spReg = sc.m.regs arch.spReg := cr.sp
    have tyFun : ∀ t1 t2, SsaSym.TyIs fc.fn id t1 → SsaSym.TyIs fc.fn id t2 → t1 = t2 :=
      fun t1 t2 h1 h2 => Option.some.inj ((show _ = _ from h1).symm.trans (show _ = _ from h2))
    refine ⟨ty, hty, ?_⟩
    cases c with
    | none => exact absurd rfl cNone
    | ctxw o => exact absurd safe (by simp [CallSafe])
    | xw o => exact absurd safe (by simp [CallSafe])
    | imm w =>
      cases ty with
      | Term => exact safe hty _ _ _ lane'
      | _ => exact lane'
    | reg r =>
      obtain ⟨rCsr, rootT, rootN⟩ := safe
      by_cases isT : SsaSym.TyIs fc.fn id .Term
      · obtain rfl := tyFun _ _ hty isT
        have inRoots : Loc.reg r ∈ machRoots arch abi prog sc (sc.m.pc + 1) 0 (osBodyWrites []) :=
          (reg_root_iff (s := sc) top hrsC r).mpr (rootT isT)
        exact cr.relocated.1 _ inRoots x lane'
      · have notRoot : Loc.reg r ∉ machRoots arch abi prog sc (sc.m.pc + 1) 0 (osBodyWrites []) :=
          fun h => rootN isT ((reg_root_iff (s := sc) top hrsC r).mp h)
        show LaneRepr _ ty (sy.m.regs r) x
        rw [cr.csrs r rCsr notRoot]
        cases ty with
        | Term => exact absurd hty isT
        | _ => exact lane'
    | slot o =>
      obtain ⟨oAl, rootT, rootN⟩ := safe
      have slotIn : SlotIn arch prog sc.func o := okC
      by_cases isT : SsaSym.TyIs fc.fn id .Term
      · obtain rfl := tyFun _ _ hty isT
        have inRoots : Loc.slot (sc.m.regs arch.spReg + o) ∈
            machRoots arch abi prog sc (sc.m.pc + 1) 0 (osBodyWrites []) :=
          (slot_root_iff (s := sc) envC top ok.roots hrsC slotIn).mpr (rootT isT)
        have := cr.relocated.1 _ inRoots x lane'
        show FullRepr _ (sy.m.mem.read64 (sy.m.regs arch.spReg + o)) x
        rw [spCY]; exact this
      · have notRoot : Loc.slot (sc.m.regs arch.spReg + o) ∉
            machRoots arch abi prog sc (sc.m.pc + 1) 0 (osBodyWrites []) :=
          fun h => rootN isT ((slot_root_iff (s := sc) envC top ok.roots hrsC slotIn).mp h)
        have room := envC.room
        have lo := envC.lo
        have topLt := sc.stackTop.isLt
        unfold SlotIn at slotIn
        have aNat : (sc.m.regs arch.spReg + o).toNat = (sc.m.regs arch.spReg).toNat + o.toNat :=
          toNat_add_small _ _ (by omega)
        have spAl : (sc.m.regs arch.spReg).toNat % 8 = 0 := by
          have := siteOk.2.2.1
          rcases (show CallCert arch prog tbl s.func m1.pc (.rt .Yield) by rw [pcC]; exact hcc).align with h | h <;> rw [h] at this <;> omega
        have inS : InStack arch sc (sc.m.regs arch.spReg + o).toNat := ⟨by omega, by omega⟩
        rcases cr.stack _ inS (by omega) with h | h
        · rw [bv_ofNat_toNat] at h
          show LaneRepr _ ty (sy.m.mem.read64 (sy.m.regs arch.spReg + o)) x
          rw [spCY, h]
          cases ty with
          | Term => exact absurd hty isT
          | _ => exact lane'
        · rw [bv_ofNat_toNat] at h; exact absurd h notRoot

end BeamcProofs.Sim.F0

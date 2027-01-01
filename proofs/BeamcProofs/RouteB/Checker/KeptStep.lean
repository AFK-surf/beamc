import BeamcProofs.RouteB.Checker.CalleeStep
import BeamcProofs.RouteB.Checker.RunSites
import BeamcProofs.RouteB.Checker.StoreRun

/-!
# A step that stays keeps the pending callers (`AheadStay.KeepsCallers`; CUT-P-CALLEE's `own`; LV; x86-64)

What the running activation has kept of a pending caller (`CalleeRun.Kept`) is kept by every machine step that stays in
it (`AheadStay.StaysAt`): read off the frames and the stack limit at the two ends (`StoreRun.RunHere`), no walk.

* `silent_mem`: a step at no runtime call that keeps the frames and the outcome changes no byte of `[entry slot,
  stackTop)`, not the stack limit and none of the exception words;
* `kept_off`: so it keeps the caller, whose live stack starts right above the entry slot (`RunSites.entrySlot_of_run`);
* `kept_row`: a quiet runtime row keeps it: one that collects by `CalleeKept.kept_call`, any other by `kept_call_nc`;
* `excOf_off`, `excOf_row`: the pending exception too (`MachEv.ExcOf`). A step at no runtime call leaves its three words, the
  heap view growing, so the reason's word represents the same value. A runtime row that writes none of them may collect: the
  reason's word is one of its roots (`machRoots`), so it represents the same value after (`Relocated`); the class word is
  no root and stays. The trace is the erased one on both sides (`abiReal.traceRepr`), whatever its word is;
* `keeps_stay`: a step that stays, either way;
* `slots_stay`: and one that is no collection's leaves the caller's slot roots as they are (`AheadStay.KeepsSlots`).
-/

namespace BeamcProofs.RouteB.Checker.KeptStep

open BeamcProofs.RouteB.Checker.AheadStay (KeepsCallers KeepsSlots NoMove StaysAt)
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee
open BeamcProofs.RouteB.Checker.CalleeRun
open BeamcProofs.RouteB.Checker.CutWhole (WProg)
open BeamcProofs.RouteB.Checker.MacroEmit (QuietCallee)
open BeamcProofs.RouteB.Checker.RowStep (running_of_step)
open BeamcProofs.RouteB.Checker.RunFrames
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic StoreFacts)
open BeamcProofs.RouteB.Checker.RunProbe
open BeamcProofs.RouteB.Checker.ExcField (IsExc exc_congr exc_stack exc_xentry)
open BeamcProofs.RouteB.Checker.RunSites (entrySlot_of_run)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere limFacts_of tblFacts_of)
open BeamcProofs.RouteB.Checker.WholeStep (ProgStat)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.SsaSym (Sigs)

section Machine
variable {W : Type} {prog : Prog} {tbl : AbiTable W} {dep : Nat → Nat → Bool} {runtime : Runtime W}

/-- **What a step at no runtime call that stays in its activation writes**: no byte from the entry slot up, not the stack
limit and none of the exception words. -/
theorem silent_mem {s s' : MachEv.State W} {tr : Trace} (st : RunStatic prog tbl dep)
    (I : FrInv abiReal prog tbl dep s) (x : XExtraSep abiReal prog s)
    (store : ∀ r b off, prog.opAt s.func s.m.pc = some (.Store r b off) →
      StoreFacts prog dep s (s.m.addr b.val off))
    (noDiv : ∀ rem, prog.opAt s.func s.m.pc ≠ some (.DivRem rem))
    (noc : tbl.calleeAt prog s.func s.m.pc = none) (h : MachEvStep Arch.x86 abiReal prog tbl runtime s tr s')
    (fr : s'.frames = s.frames) (out : s'.outcome = s.outcome) :
    KeepsAbove (entrySlot prog dep s) s.stackTop.toNat s.m.mem s'.m.mem ∧ lim s' = lim s ∧
      ∀ f, IsExc f → ctxWord abiReal s' f = ctxWord abiReal s f := by
  have ap : CtxApart abiReal s := I.ctxOut
  have top := I.chain.top
  have low := I.low
  have ht := s.stackTop.isLt
  have hsp : (s.m.regs 4).toNat < 2 ^ 64 := (s.m.regs 4).isLt
  have ge : (s.m.regs 4).toNat ≤ entrySlot prog dep s := by
    unfold entrySlot; exact Nat.le_add_right _ _
  cases h with
  | localOp _ hops hstep _ =>
    rename_i ops m' _ _
    have opAt : ∀ o, ops[s.m.pc]? = some o → prog.opAt s.func s.m.pc = some o := fun o ho => by
      simp [Prog.opAt, hops, ho]
    rcases machStep_mem hstep with e | ⟨r, b, off, hop, e⟩ | ⟨rem, hop, -, -⟩
    · refine ⟨?_, lim_congr rfl fun i _ => ?_, fun f _ => exc_congr rfl fun i _ => ?_⟩
      · show KeepsAbove _ _ _ m'.mem
        rw [e]; exact KeepsAbove.refl
      all_goals
        show m'.mem _ = _
        rw [e]
    · have w := store r b off (opAt _ hop)
      refine ⟨?_, lim_congr rfl fun j hj => ?_, fun f hf => exc_congr rfl fun j hj => ?_⟩
      · show KeepsAbove _ _ _ m'.mem
        rw [e]; exact KeepsAbove.refl.write w.low
      · show m'.mem _ = s.m.mem _
        rw [e]
        by_contra hne
        obtain ⟨i, hi, e'⟩ := write64_changed hne
        exact w.limit i hi j hj e'.symm
      · show m'.mem _ = s.m.mem _
        rw [e]
        by_contra hne
        obtain ⟨i, hi, e'⟩ := write64_changed hne
        exact w.exc f hf i hi j hj e'.symm
    · exact absurd (opAt _ hop) (noDiv rem)
  | rtCall _ hc => rw [noc] at hc; cases hc
  | callFunc => have l := congrArg List.length fr; simp at l
  | callInd => have l := congrArg List.length fr; simp at l
  | ret _ _ hfr => have l := congrArg List.length fr; simp [hfr] at l
  | xret _ _ _ hfr => have l := congrArg List.length fr; simp [hfr] at l
  | retTop run => simp [run] at out
  | xretTop run => simp [run] at out
  | trap run => simp [run] at out
  | tailFunc _ _ _ _ post =>
    rename_i f m' _ _ _ _
    obtain ⟨-, mem, -⟩ := post
    refine ⟨?_, lim_congr rfl fun i _ => ?_, fun f _ => exc_congr rfl fun i _ => ?_⟩
    · show KeepsAbove _ _ _ m'.mem
      rw [mem]; exact KeepsAbove.refl
    all_goals
      show m'.mem _ = _
      rw [mem]
  | tailInd _ _ _ _ post xp =>
    rename_i r f m₁ m' _ _ _ _
    obtain ⟨-, mem, -⟩ := post
    obtain ⟨hn, -, -, -, xm, -⟩ := xp
    refine ⟨?_, lim_congr rfl fun i hi => ?_, fun f hf => exc_congr rfl fun i hi => ?_⟩
    · show KeepsAbove _ _ _ m'.mem
      rw [xm, mem]
      exact keepsAbove_xentry x hn low I.ctxOut KeepsAbove.refl
    · show m'.mem _ = _
      rw [xm, lim_xentry ap x hn i hi, mem]
    · show m'.mem _ = _
      rw [xm, exc_xentry ap x hn hf i hi, mem]
  | callXret _ _ _ _ room post rpost =>
    rename_i r n m₁ m' _ _ _ _
    obtain ⟨-, mem, -⟩ := post
    obtain ⟨-, -, mem2, -⟩ := rpost
    have e : m'.mem = s.m.mem.write64 (s.m.regs 4 - BitVec.ofNat 64 8) (prog.retAddr s.func (s.m.pc + 1)) :=
      mem2.trans mem
    have room' : s.stackLo.toNat + 8 ≤ (s.m.regs 4).toNat := room
    have sub8 : (s.m.regs 4 - BitVec.ofNat 64 8).toNat = (s.m.regs 4).toNat - 8 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have wr := stack_word (s := s) (b := s.m.regs 4 - BitVec.ofNat 64 8) (by omega) (by omega) e
    refine ⟨?_, lim_stack ap rfl wr, fun f hf => exc_stack ap hf rfl wr⟩
    show KeepsAbove _ _ _ m'.mem
    rw [e]
    exact KeepsAbove.refl.write (below_bytes (by omega) (by omega))
  | frameNop => exact ⟨KeepsAbove.refl, lim_congr rfl fun _ _ => rfl, fun _ _ => rfl⟩
  | frameEnter _ _ _ room post =>
    rename_i frame m' _ _ _
    obtain ⟨-, -, -, -, mem, -⟩ := post
    have room' : s.stackLo.toNat + frame.val ≤ (s.m.regs 4).toNat := room
    have hl := s.stackLo.isLt
    have esub : (s.m.regs 4 - BitVec.ofNat 64 frame.val).toNat = (s.m.regs 4).toNat - frame.val := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have wr : ∀ p, m'.mem p ≠ s.m.mem p → s.stackLo.toNat ≤ p.toNat ∧ p.toNat < (s.m.regs 4).toNat := by
      intro p hp
      by_contra hc
      refine hp (mem p fun hlt => hc ?_)
      have hlt' : (p - (s.m.regs 4 - BitVec.ofNat 64 frame.val)).toNat < frame.val := hlt
      rw [BitVec.toNat_sub, esub] at hlt'
      have := p.isLt
      omega
    exact ⟨fun p hp => .inl (by have := (wr p hp).2; omega),
      lim_stack ap rfl fun p hp => ⟨(wr p hp).1, by have := (wr p hp).2; omega⟩,
      fun f hf => exc_stack ap hf rfl fun p hp => ⟨(wr p hp).1, by have := (wr p hp).2; omega⟩⟩
  | frameExit _ _ _ post =>
    rename_i frame m' _ _ _
    obtain ⟨-, -, -, -, mem, -⟩ := post
    refine ⟨?_, lim_congr rfl fun i _ => ?_, fun f _ => exc_congr rfl fun i _ => ?_⟩
    · show KeepsAbove _ _ _ m'.mem
      rw [mem]; exact KeepsAbove.refl
    all_goals
      show m'.mem _ = _
      rw [mem]
  | jumpTable _ hop hdense => rw [noDense st hop] at hdense; cases hdense

/-- The stack limit's bound between two positions whose limits are ordered. -/
theorem stackLim_of {s s' : MachEv.State W} (lo : s'.stackLo = s.stackLo) (P' : ProbeInv prog tbl dep s')
    (le : (lim s').toNat ≤ (lim s).toNat) : StackLim abiReal s s' := fun _ => by
  have f := P'.floor
  rw [lo] at f
  exact ⟨lo, f, le⟩

/-- **A step at no runtime call that stays keeps a pending caller.** -/
theorem kept_off {s s' : MachEv.State W} {tr : Trace} (st : RunStatic prog tbl dep) (fc : FrameCert Arch.x86 prog)
    (I : FrInv abiReal prog tbl dep s) (I' : FrInv abiReal prog tbl dep s') (P' : ProbeInv prog tbl dep s')
    (x : XExtraSep abiReal prog s)
    (store : ∀ r b off, prog.opAt s.func s.m.pc = some (.Store r b off) →
      StoreFacts prog dep s (s.m.addr b.val off))
    (noDiv : ∀ rem, prog.opAt s.func s.m.pc ≠ some (.DivRem rem))
    (noc : tbl.calleeAt prog s.func s.m.pc = none) (h : MachEvStep Arch.x86 abiReal prog tbl runtime s tr s')
    (fr : s'.frames = s.frames) (out : s'.outcome = s.outcome)
    (view : (heapView Arch.x86 prog s).Le (heapView Arch.x86 prog s')) {q : MachEv.State W}
    (site : SiteOk Arch.x86 abiReal prog q) (k : Kept Arch.x86 abiReal prog q s) :
    Kept Arch.x86 abiReal prog q s' := by
  obtain ⟨ka, L, -⟩ := silent_mem st I x store noDiv noc h fr out
  have lims := stack_step h
  have proc : s'.proc = s.proc := by
    cases h with
    | rtCall _ hc => rw [noc] at hc; cases hc
    | _ => rfl
  have es := (entrySlot_of_run I k.frames).2
  have ctx : s'.m.regs Arch.x86.ctxReg = s.m.regs Arch.x86.ctxReg := by rw [I'.ctx, I.ctx, proc]
  refine kept_silent_of saveLayout_x86 fc site.chain k fr proc ctx view (fun b h1 h2 => ?_)
    (stackLim_of lims.2 P' (by rw [L])) lims
  have r := ka.read (b := b.toNat) (by omega) (by rw [k.lims.1]; exact h2) s.stackTop.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at r

/-- **Such a step leaves the slot roots of a pending caller as they are**: they lie above the entry slot. -/
theorem slots_off {s s' : MachEv.State W} {tr : Trace} (st : RunStatic prog tbl dep) (fc : FrameCert Arch.x86 prog)
    (I : FrInv abiReal prog tbl dep s) (x : XExtraSep abiReal prog s)
    (store : ∀ r b off, prog.opAt s.func s.m.pc = some (.Store r b off) →
      StoreFacts prog dep s (s.m.addr b.val off))
    (noDiv : ∀ rem, prog.opAt s.func s.m.pc ≠ some (.DivRem rem))
    (noc : tbl.calleeAt prog s.func s.m.pc = none) (h : MachEvStep Arch.x86 abiReal prog tbl runtime s tr s')
    (fr : s'.frames = s.frames) (out : s'.outcome = s.outcome) {q : MachEv.State W}
    (site : SiteOk Arch.x86 abiReal prog q) (k : Kept Arch.x86 abiReal prog q s) :
    SameRoots Arch.x86 prog q s s' := by
  obtain ⟨ka, -⟩ := silent_mem st I x store noDiv noc h fr out
  have es := (entrySlot_of_run I k.frames).2
  intro i y b hi hy hl
  obtain ⟨h1, h2⟩ := slotsIn_of saveLayout_x86 fc site.chain i y b hi hy hl
  have r := ka.read (b := b.toNat) (by omega) (by rw [k.lims.1]; exact h2) s.stackTop.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at r

/-- **So does a runtime row that resumes at the next op and does not collect.** -/
theorem slots_row {s s' : MachEv.State W} {tr : Trace} (st : RunStatic prog tbl dep)
    (tf : TblFacts tbl) (fc : FrameCert Arch.x86 prog)
    (I : FrInv abiReal prog tbl dep s) (x : XExtraSep abiReal prog s) {c : Callee}
    (hc : tbl.calleeAt prog s.func s.m.pc = some c)
    (next : (tbl.row c).resumes = .next) (hcol : (tbl.row c).collects = false)
    (sat : RowSat Arch.x86 abiReal prog runtime tbl.signals (tbl.row c) s tr s') {q : MachEv.State W}
    (site : SiteOk Arch.x86 abiReal prog q) (k : Kept Arch.x86 abiReal prog q s) :
    SameRoots Arch.x86 prog q s s' := by
  have es := (entrySlot_of_run I k.frames).2
  have ge : (s.m.regs Arch.x86.spReg).toNat ≤ entrySlot prog dep s := by
    unfold entrySlot; exact Nat.le_add_right _ _
  exact sameRoots_nc hcol (fun a ha => not_written_above st tf hc sat (by have := ha.1; omega))
    saveLayout_x86 fc site.chain k.lims.1 (by omega) (rowSat_callBack sat next x)

/-- A runtime row that resumes at the next op raises no stack limit. -/
theorem lim_row {s s' : MachEv.State W} {tr : Trace} (lf : LimFacts tbl) {c : Callee}
    (sat : RowSat Arch.x86 abiReal prog runtime tbl.signals (tbl.row c) s tr s') :
    (lim s').toNat ≤ (lim s).toNat := by
  unfold RowSat at sat
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, wr, -, -, w₁, hold, -⟩ := sat
  by_cases hg : c = .grow
  · subst hg
    rw [lf.growSem] at hold
    obtain ⟨-, -, frame, -, h1, -⟩ := hold
    have h1' : (lim s').toNat + (frame.val + 15) / 16 * 16 ≤ (lim s).toNat := h1
    omega
  · have L : lim s' = lim s := by
      rcases wr .stackLimit trivial (lf.other c hg) with h | ⟨-, h | h | ⟨i, h⟩⟩
      · exact h
      · cases h
      · cases h
      · cases h
    rw [L]

theorem wordsKeep_view {h h' : HeapView} (le : h.Le h') (ws : List (BitVec 64)) : WordsKeep h h' ws ws :=
  ⟨Nat.le_refl _, fun _ w _ hw hr => ⟨w, hw, hr.mono le⟩⟩

/-- **A runtime row that resumes at the next op and leaves the mailbox to the arrivals keeps a pending caller.** -/
theorem kept_row {s s' : MachEv.State W} {tr : Trace} (st : RunStatic prog tbl dep) (ps : ProbeStatic prog tbl)
    (tf : TblFacts tbl) (lf : LimFacts tbl) (fc : FrameCert Arch.x86 prog) (I : FrInv abiReal prog tbl dep s)
    (P : ProbeInv prog tbl dep s) (P' : ProbeInv prog tbl dep s') (sep : Separated Arch.x86 abiReal s)
    (x : XExtraSep abiReal prog s) {c : Callee} (hc : tbl.calleeAt prog s.func s.m.pc = some c)
    (next : (tbl.row c).resumes = .next) (own : (tbl.row c).sem.ownsMailbox = false)
    (sat : RowSat Arch.x86 abiReal prog runtime tbl.signals (tbl.row c) s tr s') {q : MachEv.State W}
    (site : SiteOk Arch.x86 abiReal prog q) (k : Kept Arch.x86 abiReal prog q s) :
    Kept Arch.x86 abiReal prog q s' := by
  have cb := rowSat_callBack sat next x
  have le := lim_row lf sat
  have lims : s'.stackTop = s.stackTop ∧ s'.stackLo = s.stackLo := by
    unfold RowSat at sat
    exact ⟨sat.2.2.1, sat.2.2.2.1⟩
  have sl := stackLim_of lims.2 P' le
  have es := (entrySlot_of_run I k.frames).2
  cases hcol : (tbl.row c).collects
  · have v := sat.viewLe_of_nc hcol fun _ => x
    have ge : (s.m.regs Arch.x86.spReg).toNat ≤ entrySlot prog dep s := by
      unfold entrySlot; exact Nat.le_add_right _ _
    refine kept_call_nc hcol (fun a ha => not_written_above st tf hc sat (by have := ha.1; omega))
      saveLayout_x86 fc site.chain k (by omega) cb sl lims ?_
    unfold RowSat at sat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hh, -⟩ := sat
    rw [hcol, if_neg Bool.false_ne_true] at hh
    obtain ⟨-, -, -, dict, peers, mail, -⟩ := hh
    have mail := mail own
    refine ⟨⟨?_, fun i w u hi hr => ⟨w, ?_, hr.mono v⟩⟩, ?_, ?_, ?_⟩
    · have l := congrArg List.length mail
      rw [List.length_take] at l
      omega
    · rw [← mail, List.getElem?_take] at hi
      split at hi
      · exact hi
      · cases hi
    · rw [dict]; exact wordsKeep_view v _
    · rw [dict]; exact wordsKeep_view v _
    · rw [peers]; exact wordsKeep_view v _
  · have hg : c ≠ .grow := by rintro rfl; rw [tf.grow] at hcol; cases hcol
    obtain ⟨body, up⟩ := body_of_callee st hc hg
    have w := P.window ps
    have e8 : Arch.x86.raPush = 8 := rfl
    exact kept_call hcol (fun a ha => not_written_above st tf hc sat (by have := ha.1; omega))
      saveLayout_x86 fc site.chain site.up k
      ⟨up.elim (fun h => .inl (I.entered h)) (fun h => .inr (fc.noSave0 _ h)), by omega, k.lims.1⟩ sep (by omega) cb sl
      lims

/-- **A step at no runtime call keeps the pending exception.** -/
theorem excOf_off {s s' : MachEv.State W} {tr : Trace} (st : RunStatic prog tbl dep)
    (I : FrInv abiReal prog tbl dep s) (x : XExtraSep abiReal prog s)
    (store : ∀ r b off, prog.opAt s.func s.m.pc = some (.Store r b off) →
      StoreFacts prog dep s (s.m.addr b.val off))
    (noDiv : ∀ rem, prog.opAt s.func s.m.pc ≠ some (.DivRem rem))
    (noc : tbl.calleeAt prog s.func s.m.pc = none) (h : MachEvStep Arch.x86 abiReal prog tbl runtime s tr s')
    (fr : s'.frames = s.frames) (out : s'.outcome = s.outcome)
    (view : (heapView Arch.x86 prog s).Le (heapView Arch.x86 prog s')) {e : BeamcProofs.Spec.Exception}
    (he : ExcOf Arch.x86 abiReal prog s e) : ExcOf Arch.x86 abiReal prog s' e := by
  obtain ⟨-, -, w⟩ := silent_mem st I x store noDiv noc h fr out
  obtain ⟨hc, hr, ht⟩ := he
  refine ⟨?_, ?_, ht⟩
  · rw [w .excClass (.inl rfl)]; exact hc
  · rw [w .excReason (.inr (.inl rfl))]; exact FullRepr.mono view hr

/-- **A runtime row that writes none of the exception words keeps the pending exception**, whether it collects or
not. -/
theorem excOf_row {arch : Arch} {signals : Runtime W → W → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop} {row : AbiRow}
    {s s' : MachEv.State W} {tr : Trace} (sat : RowSat arch abiReal prog runtime signals row s tr s')
    (keeps : ∀ f, IsExc f → row.ctxWrites f = false) (buf : row.TouchesBuf abiReal s.m → XExtraSep abiReal prog s)
    {e : BeamcProofs.Spec.Exception} (he : ExcOf arch abiReal prog s e) : ExcOf arch abiReal prog s' e := by
  obtain ⟨hc, hr, ht⟩ := he
  unfold RowSat at sat
  obtain ⟨-, -, -, -, -, -, -, -, ca, -, -, ctx, -, heap, -⟩ := sat
  refine ⟨?_, ?_, ht⟩
  · rcases ctx .excClass trivial (keeps _ (.inl rfl)) with h | ⟨-, h | h | ⟨_, h⟩⟩
    · rw [h]; exact hc
    all_goals cases h
  · cases hcol : row.collects with
    | true =>
      rw [if_pos hcol] at heap
      have root : MachEv.Loc.slot (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff .excReason)) ∈
          machRoots arch abiReal prog s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites := by
        simp only [machRoots, List.mem_append, List.mem_map, List.mem_filter]
        exact .inl (.inr ⟨.excReason, ⟨by simp, by rw [keeps _ (.inr (.inl rfl))]; rfl⟩, rfl⟩)
      have r := (heap.1 buf).1 _ root _ hr
      unfold ctxWord
      rw [ca]
      exact r
    | false =>
      rw [if_neg (by rw [hcol]; decide)] at heap
      rcases ctx .excReason trivial (keeps _ (.inr (.inl rfl))) with h | ⟨h, -⟩
      · rw [h]; exact (heap.2.2.1 buf).1 _ _ hr
      · rw [hcol] at h; cases h

end Machine

variable {World : Type} {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {dep : Nat → Nat → Bool}
  {fl : Nat → Nat → beamc_core.mach.Cond → Bool}

/-- A step that stays goes to a running state. -/
theorem running_stay {mabi : MachEv.Abi} {s s' : MachEv.State World} {tr : Trace}
    (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') (q : StaysAt P s s') : s'.outcome = .running := by
  rcases q with ⟨-, -, out, -⟩ | ⟨c, hc, -⟩
  · exact out.trans (running_of_step h)
  · have sat := (BeamcProofs.Sim.F0.step_call' hc h).2
    unfold RowSat at sat
    exact sat.2.1

/-- **A step that stays keeps the pending callers.** -/
theorem keeps_stay (S : ProgStat P abiReal row sigs) (cs : CodeStatic P.prog P.tbl dep fl)
    (x86 : P.arch = MachEv.Arch.x86) {s s' : MachEv.State World} {tr : Trace} (R : RunHere P dep s)
    (R' : RunHere P dep s')
    (store : ∀ r b off, P.prog.opAt s.func s.m.pc = some (.Store r b off) → b.val ≠ 4 →
      StoreFacts P.prog dep s (s.m.addr b.val off))
    (h : MachEvStep P.arch abiReal P.prog P.tbl P.runtime s tr s') (q : StaysAt P s s') :
    KeepsCallers P abiReal s s' := by
  refine ⟨?_, ?_⟩
  swap
  · intro e he
    rw [x86] at he ⊢
    rcases q with ⟨noc, fr, out, view⟩ | ⟨cal, hc, q, nr⟩
    · rw [x86] at view h
      exact excOf_off cs.run R.frames R.extra (RunGuard.store_of cs R.frames R.probe store R.off R.bins)
        (fun rem => cs.noDiv rem) noc h fr out view he
    · have sat := (BeamcProofs.Sim.F0.step_call' hc h).2
      rw [x86] at sat
      obtain ⟨thunkOf, unpack, exportOf, et⟩ := S.tbl
      refine excOf_row sat ?_ (fun _ => R.extra) he
      rw [et]
      rintro f (rfl | rfl | rfl) <;> rcases q with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd rfl nr
  intro c site k
  have fc := S.ret.fc
  rw [x86] at site k fc ⊢
  rcases q with ⟨noc, fr, out, view⟩ | ⟨cal, hc, q, -⟩
  · rw [x86] at view h
    exact kept_off cs.run fc R.frames R'.frames R'.probe R.extra
      (RunGuard.store_of cs R.frames R.probe store R.off R.bins) (fun rem => cs.noDiv rem) noc h fr out view site k
  · have sat := (BeamcProofs.Sim.F0.step_call' hc h).2
    rw [x86] at sat
    obtain ⟨thunkOf, unpack, exportOf, e⟩ := S.tbl
    refine kept_row cs.run cs.probe (tblFacts_of S x86) (limFacts_of S) fc R.frames R.probe R'.probe R.heap.sep R.extra hc
      ?_ ?_ sat site k
    · rw [e]; rcases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [e]; rcases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **A step that stays and is no collection's leaves the pending callers' slot roots as they are.** -/
theorem slots_stay (S : ProgStat P abiReal row sigs) (cs : CodeStatic P.prog P.tbl dep fl)
    (x86 : P.arch = MachEv.Arch.x86) {s s' : MachEv.State World} {tr : Trace} (R : RunHere P dep s)
    (store : ∀ r b off, P.prog.opAt s.func s.m.pc = some (.Store r b off) → b.val ≠ 4 →
      StoreFacts P.prog dep s (s.m.addr b.val off))
    (h : MachEvStep P.arch abiReal P.prog P.tbl P.runtime s tr s') (q : StaysAt P s s') (nm : NoMove P s) :
    KeepsSlots P abiReal s s' := by
  intro c site k
  have fc := S.ret.fc
  rw [x86] at site k fc ⊢
  rcases q with ⟨noc, fr, out, -⟩ | ⟨cal, hc, q, -⟩
  · rw [x86] at h
    exact slots_off cs.run fc R.frames R.extra
      (RunGuard.store_of cs R.frames R.probe store R.off R.bins) (fun rem => cs.noDiv rem) noc h fr out site k
  · have sat := (BeamcProofs.Sim.F0.step_call' hc h).2
    rw [x86] at sat
    obtain ⟨thunkOf, unpack, exportOf, e⟩ := S.tbl
    refine slots_row cs.run (tblFacts_of S x86) fc R.frames R.extra hc ?_ (nm cal hc) sat site k
    rw [e]; rcases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end BeamcProofs.RouteB.Checker.KeptStep

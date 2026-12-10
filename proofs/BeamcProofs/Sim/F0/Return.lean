/-
# F0 templates: the top-level `return`

Table entry `return: Moves; FrameExit FRAME (iff FRAME != 0); Ret [R(0) ~ v]; Trap* | at Ret:
R(0) ~ v, frame left, unsaved CSRs intact` (`table.rs`), for the entry function (no ghost frame:
the `Ret` returns to the boot trampoline, `MachEvStep.retTop`).

**Certificate** (`ReturnRowOk`): the returned value has type `Term`; the ops from the row's
boundary are a covered `Moves` run (`F0/Moves.lean`) whose backward source of `R(0)` is the
location of `v`, then `FrameExit FRAME` when the frame is nonzero, then `Ret`.

**Lemma** (`return_top`): from `MachRel s t` with `t` at the lowered `Return [v]` row and no
frames, the source step is `.done [.evReturn x] (.returned x)`, and `s` runs without events to a
state `s'` with `outcome = returned w`, the process part unchanged, `w` representing `x`, and
`Ends s' [.evReturn x] (.returned x)`.

**Every end of `s'` is that one** (`ends_returned_unique`), given two facts about `FullRepr` that
do not hold for today's `RefinesVal` and are therefore named premises:

* `FullReprFunctional`: `RefinesVal.tuple` / `.bignum` (`Spec/Value.lean:274-288`) do not bound
  the arity, and `makeHeader` wraps modulo `2^64`, so one header word decodes to two arities;
* `FullReprNotNonValue`: `encodePid n = n * 16 + 3` (`Spec/Value.lean:239`) makes
  `encodePid 1 = 0x13 = THE_NON_VALUE`; the runtime's pid word is `id << 6 | 0x3`
  (`crates/beamrt/src/term.rs:304-305`).

Both become theorems once `Spec/Value.lean` is fixed (bounded arities, pid shift 6): B3's
`FullRepr.functional` and `FullRepr.not_theNonValue` (`Sim/FullReprFacts.lean`, branch
`feat/b3-value-abi`) have exactly these shapes, so each premise is discharged by
`fun _ _ _ _ => FullRepr.functional` / `fun _ _ => FullRepr.not_theNonValue`.

**Premises of `return_top` that `MachRel` does not supply yet:** `entered` (the current
activation has run `FrameEnter`, or the frame is zero): `MachRel` does not record that every
boundary after the entry row is after `FrameEnter`. The entry template's lemma establishes it.
The architecture facts are `ArchOk`, proved for both targets.
-/
import BeamcProofs.Sim.F0.Moves

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand)
open MachEv MachRel

variable {W : Type}

/-! ## `FullRepr` facts, as named premises -/

/-- A word represents at most one value. -/
def FullReprFunctional : Prop :=
  ∀ (h : HeapView) (w : BitVec 64) (v v' : FullVal), FullRepr h w v → FullRepr h w v' → v = v'

/-- `THE_NON_VALUE` represents no value. -/
def FullReprNotNonValue : Prop :=
  ∀ (h : HeapView) (v : FullVal), ¬ FullRepr h theNonValue v

/-! ## Architecture facts -/

/-- The register facts the template lemmas use. -/
structure ArchOk (arch : Arch) : Prop where
  heap_sp : arch.heapReg ≠ arch.spReg
  heap_csr : arch.heapReg ∉ arch.csrs
  ret_sp : arch.retReg ≠ arch.spReg
  ret_csr : arch.retReg ∉ arch.csrs
  sp_csr : arch.spReg ∉ arch.csrs
  csr_nodup : arch.csrs.Nodup
  /-- x86-64: the return address on the stack; AArch64: in the link register, saved in its frame
  slot. -/
  ra : (arch.raReg = none ∧ arch.lr = none) ∨
    ∃ r slot, arch.raReg = some r ∧ arch.lr = some (r, slot) ∧ r ∉ arch.csrs ∧
      r ≠ arch.spReg ∧ r ≠ arch.heapReg ∧ r ≠ arch.retReg

theorem archOk_x86 : ArchOk Arch.x86 where
  heap_sp := by decide
  heap_csr := by decide
  ret_sp := by decide
  ret_csr := by decide
  sp_csr := by decide
  csr_nodup := by decide
  ra := .inl ⟨rfl, rfl⟩

theorem archOk_a64 : ArchOk Arch.a64 where
  heap_sp := by decide
  heap_csr := by decide
  ret_sp := by decide
  ret_csr := by decide
  sp_csr := by decide
  csr_nodup := by decide
  ra := .inr ⟨30, fun frame => frame - 8, rfl, rfl, by decide, by decide, by decide, by decide⟩

theorem savedCsrs_sublist : ∀ (rs : List Nat) (mask : Nat), (savedCsrs rs mask).Sublist rs
  | [], _ => by simp [savedCsrs]
  | r :: rs, mask => by
    unfold savedCsrs
    split
    · simpa using (savedCsrs_sublist rs (mask / 2)).cons₂ r
    · simpa using (savedCsrs_sublist rs (mask / 2)).cons r

/-! ## `FrameExit` -/

/-- The registers after `FrameExit frame`: SP up by `frame`, the saved CSRs and the link register
reloaded from their slots. -/
def exitRegs (arch : Arch) (saved : List Nat) (frame : Nat) (m : MState) (r : Nat) : BitVec 64 :=
  if r = arch.spReg then m.regs arch.spReg + BitVec.ofNat 64 frame
  else match saved.idxOf? r with
    | some k => m.mem.read64
        (m.regs arch.spReg + BitVec.ofNat 64 (arch.csrSaveSlotOffset frame saved.length k))
    | none =>
      match arch.lr with
      | some (lr, slot) =>
        if r = lr then m.mem.read64 (m.regs arch.spReg + BitVec.ofNat 64 (slot frame))
        else m.regs r
      | none => m.regs r

/-- The machine state after `FrameExit frame`. -/
def exitState (arch : Arch) (saved : List Nat) (frame : Nat) (m : MState) : MState :=
  { m with regs := exitRegs arch saved frame m, pc := m.pc + 1, flags := none,
           mulOverflow := none, xflags := none }

theorem exitRegs_other {arch : Arch} {saved : List Nat} {frame : Nat} {m : MState} {r : Nat}
    (sp : r ≠ arch.spReg) (notSaved : r ∉ saved)
    (notLr : ∀ lr slot, arch.lr = some (lr, slot) → r ≠ lr) :
    exitRegs arch saved frame m r = m.regs r := by
  unfold exitRegs
  rw [if_neg sp, List.idxOf?_eq_none_iff.mpr notSaved]
  cases hlr : arch.lr with
  | none => rfl
  | some p =>
    obtain ⟨lr, slot⟩ := p
    simp only
    rw [if_neg (notLr lr slot hlr)]

/-- `exitState` is a `FrameExit` post-state. -/
theorem exitState_post {arch : Arch} {saved : List Nat} {frame : Nat} {m : MState}
    (nodup : saved.Nodup) (spNotSaved : arch.spReg ∉ saved)
    (lrOk : ∀ lr slot, arch.lr = some (lr, slot) → lr ∉ saved ∧ lr ≠ arch.spReg) :
    FrameExitPost arch saved frame m (exitState arch saved frame m) := by
  unfold FrameExitPost
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp [exitState, exitRegs]
  · intro k hk
    have ne : saved[k] ≠ arch.spReg := fun e => spNotSaved (e ▸ List.getElem_mem hk)
    have idx : saved.idxOf? saved[k] = some k := by
      refine List.idxOf?_eq_some_iff.mpr ⟨hk, rfl, fun j hj e => ?_⟩
      have := (List.Nodup.getElem_inj_iff nodup).mp e
      omega
    simp only [exitState, exitRegs, if_neg ne, idx]
  · intro lr slot hlr
    obtain ⟨notSaved, ne⟩ := lrOk lr slot hlr
    simp only [exitState, exitRegs, if_neg ne, List.idxOf?_eq_none_iff.mpr notSaved, hlr, if_true]
  · intro r sp notSaved notLr
    exact exitRegs_other sp notSaved notLr

/-! ## The heap view -/

theorem heapView_eq {arch : Arch} {prog : Prog} {s s' : MachEv.State W}
    (proc : s'.proc = s.proc) (heap : s'.m.regs arch.heapReg = s.m.regs arch.heapReg)
    (mem : s'.m.mem = s.m.mem) : heapView arch prog s' = heapView arch prog s := by
  simp only [heapView, proc, heap, mem]

/-! ## The template -/

/-- **The certificate of a top-level `Return [v]` row** at `pc` of function `g`. -/
structure ReturnRowOk (arch : Arch) (prog : Prog) (g : Nat) (fc : FuncCert) (pc : Nat)
    (v : ssa.ValId) : Prop where
  /-- `R(0) ~ v` is a term word. -/
  term : SsaSym.TyIs fc.fn v .Term
  /-- `Moves; FrameExit FRAME (iff FRAME != 0); Ret`, with `R(0)` moved from `v`'s location. -/
  ops : ∃ ops k moves l, prog.funcs[g]? = some ops ∧ fc.opAt pc = some k ∧
    (∀ i (h : i < moves.length), ops[k + i]? = some moves[i]) ∧ (∀ op ∈ moves, MoveOk arch op) ∧
    fc.loc pc v = some l ∧ movesSrc moves (.reg arch.retReg) = Src.ofVLoc l ∧
    ((prog.frameSize g = 0 ∧ ops[k + moves.length]? = some .Ret) ∨
      (prog.frameSize g ≠ 0 ∧ ∃ fr : Std.U32, fr.val = prog.frameSize g ∧
        ops[k + moves.length]? = some (.FrameExit fr) ∧ ops[k + moves.length + 1]? = some .Ret))

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

private theorem opAt_of {prog : Prog} {g pc : Nat} {ops : List mach.MachOp} {op : mach.MachOp}
    (hops : prog.funcs[g]? = some ops) (h : ops[pc]? = some op) : prog.opAt g pc = some op := by
  simp [Prog.opAt, hops, h]

/-- **`return`, top level.** The source returns `x`; the Mach state runs the template without
events to a returned state whose word represents `x` and which ends with the same result. -/
theorem return_top (runtime : Runtime W) (code : Program) {tbl : AbiTable W}
    (archOk : ArchOk arch) (rel : MachRel arch abi prog cert bootSp s t)
    (hfc : cert.funcs s.func = some fc) {v : ssa.ValId}
    (ok : ReturnRowOk arch prog s.func fc t.frame.point.pc v)
    (top : s.frames = [])
    (entered : s.entered = true ∨ prog.frameSize s.func = 0)
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.retMany [operand fc.entry v])))
    {x : FullVal} (defined : (operand fc.entry v).read t.frame.regs = some x) :
    FullSsa.step runtime code t = .done [.evReturn x] (.returned x) ∧
    ∃ s' w, Run arch abi prog tbl runtime s [] s' ∧ s'.outcome = .returned w ∧
      s'.proc = s.proc ∧ FullRepr (heapView arch prog s') w x ∧
      MachEv.Ends arch abi prog tbl s' [.evReturn x] (.returned x) := by
  -- The source side.
  have stack : t.stack = [] := by
    have frames := rel.frames
    rw [top] at frames
    cases hst : t.stack with
    | nil => rfl
    | cons c cs => rw [hst] at frames; simp [FramesRel] at frames
  refine ⟨?_, ?_⟩
  · simp [FullSsa.step, State.currentModule, row, exec, execTerm, defined, returnValues, stack]
  -- The Mach side: the moves.
  obtain ⟨ops, k, moves, l, hops, hk, laid, movesOk, hl, hsrc, frameCase⟩ := ok.ops
  obtain ⟨fc', hfc', -, hop, -, vals, -⟩ := rel.here
  obtain rfl : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  obtain rfl : k = s.m.pc := Option.some.inj (hk.symm.trans hop)
  obtain ⟨m1, run1, pc1, mem1, -, keep1, words1⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) (abi := abi) moves s rel.running hops laid movesOk
  have spPinned : arch.spReg ∈ pinned arch := by simp [pinned]
  have heapPinned : arch.heapReg ∈ pinned arch := by simp [pinned]
  have hw : m1.regs arch.retReg = vlocWord arch s l := by
    have := words1 (.reg arch.retReg)
    rw [hsrc, srcWord_ofVLoc] at this
    exact this
  -- The value.
  obtain ⟨ty, hty, lane⟩ := vals v x l defined hl
  obtain rfl : ty = .Term :=
    Option.some.inj ((show _ = _ from hty).symm.trans (show _ = _ from ok.term))
  have repr : FullRepr (heapView arch prog s) (m1.regs arch.retReg) x := by rw [hw]; exact lane
  -- The return address, as `MachRel` records it.
  have ra0 : s.read (raLoc arch prog s bootSp 0) = prog.entryRet := by
    rw [rel.ras 0 (Nat.zero_le _)]
    simp [retAddrAt, top]
  have sp0 := rel.sp
  -- Saved CSRs.
  have sub := savedCsrs_sublist arch.csrs (prog.savedCsrMask s.func)
  have savedSub : ∀ r, r ∈ prog.saved arch s.func → r ∈ arch.csrs := fun r h => sub.subset h
  let s1 : MachEv.State W := { s with m := m1 }
  rcases frameCase with ⟨hf0, hret⟩ | ⟨hf, fr, hfr, hexit, hret⟩
  · -- No frame: `Ret` right after the moves.
    have spEntry : s.m.regs arch.spReg = entrySpAt s bootSp 0 := by
      rw [sp0]; split <;> simp [bodySp, hf0]
    have raOk : raOf arch m1 = prog.entryRet := by
      rcases archOk.ra with ⟨hra, hlr⟩ | ⟨r, slot, hra, hlr, -, -, -, -⟩
      · have loc : raLoc arch prog s bootSp 0 = .slot (entrySpAt s bootSp 0) := by
          simp [raLoc, hra]
        rw [loc] at ra0
        simp only [raOf, hra, mem1, keep1 _ spPinned, spEntry]
        exact ra0
      · have loc : raLoc arch prog s bootSp 0 = .reg r := by
          simp [raLoc, hra, hlr, calleeAt, hf0]
        rw [loc] at ra0
        have rPinned : r ∈ pinned arch := by simp [pinned, hra]
        simp only [raOf, hra, keep1 _ rPinned]
        exact ra0
    have eRet : MachEvStep arch abi prog tbl runtime s1 []
        { s1 with outcome := .returned (s1.m.regs arch.retReg) } :=
      .retTop rel.running (opAt_of hops (by show ops[m1.pc]? = _; rw [pc1]; exact hret)) top raOk
    have run := run1.trans (Run.single eRet)
    have hv1 : heapView arch prog { s1 with outcome := .returned (s1.m.regs arch.retReg) } =
        heapView arch prog s := heapView_eq rfl (keep1 _ heapPinned) mem1
    refine ⟨{ s1 with outcome := .returned (s1.m.regs arch.retReg) }, m1.regs arch.retReg, by simpa only [List.nil_append] using run, rfl, rfl, ?_, ?_⟩
    · rw [hv1]; exact repr
    · exact .returned rfl rel.noExit (by rw [hv1]; exact repr)
  · -- A frame: `FrameExit FRAME`, then `Ret`.
    have hent : s.entered = true := entered.resolve_right hf
    have spBody : s.m.regs arch.spReg = bodySp prog s.func (entrySpAt s bootSp 0) := by
      rw [sp0, if_pos hent]
    let saved := prog.saved arch s.func
    have nodup : saved.Nodup := archOk.csr_nodup.sublist sub
    have spNot : arch.spReg ∉ saved := fun h => archOk.sp_csr (savedSub _ h)
    have lrOk : ∀ lr slot, arch.lr = some (lr, slot) → lr ∉ saved ∧ lr ≠ arch.spReg := by
      intro lr slot hlr
      rcases archOk.ra with ⟨-, hnone⟩ | ⟨r, slot', -, hlr', notCsr, ne, -, -⟩
      · rw [hnone] at hlr; cases hlr
      · rw [hlr'] at hlr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hlr)
        exact ⟨fun h => notCsr (savedSub _ h), ne⟩
    let m2 := exitState arch saved fr.val m1
    have post : FrameExitPost arch saved fr.val m1 m2 := exitState_post nodup spNot lrOk
    have frNe : fr.val ≠ 0 := by rw [hfr]; exact hf
    have eExit : MachEvStep arch abi prog tbl runtime s1 [] { s1 with m := m2 } :=
      .frameExit rel.running (opAt_of hops (by show ops[m1.pc]? = _; rw [pc1]; exact hexit)) frNe post
    let s2 : MachEv.State W := { s1 with m := m2 }
    have keep2 : ∀ r, r ≠ arch.spReg → r ∉ arch.csrs →
        (∀ lr slot, arch.lr = some (lr, slot) → r ≠ lr) → m2.regs r = m1.regs r :=
      fun r sp notCsr notLr => exitRegs_other sp (fun h => notCsr (savedSub _ h)) notLr
    have heapNotLr : ∀ lr slot, arch.lr = some (lr, slot) → arch.heapReg ≠ lr := by
      intro lr slot hlr
      rcases archOk.ra with ⟨-, hnone⟩ | ⟨r, slot', -, hlr', -, -, ne, -⟩
      · rw [hnone] at hlr; cases hlr
      · rw [hlr'] at hlr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hlr)
        exact Ne.symm ne
    have retNotLr : ∀ lr slot, arch.lr = some (lr, slot) → arch.retReg ≠ lr := by
      intro lr slot hlr
      rcases archOk.ra with ⟨-, hnone⟩ | ⟨r, slot', -, hlr', -, -, -, ne⟩
      · rw [hnone] at hlr; cases hlr
      · rw [hlr'] at hlr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hlr)
        exact Ne.symm ne
    have heap2 : m2.regs arch.heapReg = s.m.regs arch.heapReg := by
      rw [keep2 _ archOk.heap_sp archOk.heap_csr heapNotLr, keep1 _ heapPinned]
    have ret2 : m2.regs arch.retReg = m1.regs arch.retReg :=
      keep2 _ archOk.ret_sp archOk.ret_csr retNotLr
    have mem2 : m2.mem = s.m.mem := mem1
    have raOk : raOf arch m2 = prog.entryRet := by
      rcases archOk.ra with ⟨hra, hlr⟩ | ⟨r, slot, hra, hlr, -, -, -, -⟩
      · have loc : raLoc arch prog s bootSp 0 = .slot (entrySpAt s bootSp 0) := by
          simp [raLoc, hra]
        rw [loc] at ra0
        have sp2 : m2.regs arch.spReg = entrySpAt s bootSp 0 := by
          rw [post.1, keep1 _ spPinned, spBody, hfr]
          simp [bodySp]
        simp only [raOf, hra, mem2, sp2]
        exact ra0
      · have loc : raLoc arch prog s bootSp 0 = .slot (bodySp prog s.func (entrySpAt s bootSp 0) +
            BitVec.ofNat 64 (slot (prog.frameSize s.func))) := by
          simp [raLoc, hra, hlr, calleeAt, enteredAt, hent, hf]
        rw [loc] at ra0
        have r2 := post.2.2.1 r slot hlr
        simp only [raOf, hra, r2, mem1, keep1 _ spPinned, spBody, hfr]
        exact ra0
    have eRet : MachEvStep arch abi prog tbl runtime s2 []
        { s2 with outcome := .returned (s2.m.regs arch.retReg) } :=
      .retTop rel.running (opAt_of hops (by
        show ops[m1.pc + 1]? = some .Ret
        rw [pc1]; exact hret)) top raOk
    have hv2 : heapView arch prog { s2 with outcome := .returned (s2.m.regs arch.retReg) } =
        heapView arch prog s := heapView_eq rfl heap2 mem2
    have run := run1.trans ((Run.single eExit).trans (Run.single eRet))
    refine ⟨{ s2 with outcome := .returned (s2.m.regs arch.retReg) }, m2.regs arch.retReg,
      by simpa only [List.nil_append] using run, rfl, rfl, ?_, ?_⟩
    · rw [hv2, ret2]; exact repr
    · exact .returned rfl rel.noExit (by rw [hv2, ret2]; exact repr)

/-- **The end is unique**, given the two `FullRepr` facts (see the module doc): a returned state
whose word represents `x`, with no pending exit, ends only with `[.evReturn x]` / `.returned x`. -/
theorem ends_returned_unique {tbl : AbiTable W} (functional : FullReprFunctional)
    (notNonValue : FullReprNotNonValue) {s' : MachEv.State W} {w : BitVec 64} {x : FullVal}
    (out : s'.outcome = .returned w) (noExit : s'.proc.pendingExit = none)
    (repr : FullRepr (heapView arch prog s') w x) {output : Trace} {final : Final}
    (e : MachEv.Ends arch abi prog tbl s' output final) :
    output = [.evReturn x] ∧ final = .returned x := by
  cases e with
  | pendingAtReturn _ hp => rw [noExit] at hp; cases hp
  | returned hw _ hr =>
    rw [out] at hw
    cases hw
    rw [functional _ _ _ _ hr repr]
    exact ⟨rfl, rfl⟩
  | uncaught hw _ _ _ =>
    rw [out] at hw
    cases hw
    exact (notNonValue _ _ repr).elim
  | exited hr _ _ _ _ => rw [out] at hr; cases hr

end BeamcProofs.Sim.F0

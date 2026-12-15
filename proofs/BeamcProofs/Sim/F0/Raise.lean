/-
# F0 templates: `raise` and the uncaught end

Table entry `raise: Moves; CallRt Raise sp; Moves; FrameExit FRAME (iff FRAME != 0);
Ret [R(0) = THE_NON_VALUE]; Trap* | at call: A(0)=CTX, A(1)=class, A(2) ~ reason, roots; at Ret:
R(0) = THE_NON_VALUE` (`table.rs`), for the entry function.

The lowered row of `Raise tag reason` is `throwException cls reason nil` (`termExt`,
`CoreToFullSsaExt.lean:297`): with no handler and no caller the source ends with
`[.evExit ⟨cls, reason, nil⟩]`.

The Mach side records the exception in `ctx` (`RowSem.raise`) and returns `THE_NON_VALUE` to the
boot trampoline: `Ends.uncaught` with the exception `ExcOf` decodes. **The comparison is modulo
the stack trace** (Front C's ruling, V5's `observe`): `Abi.traceRepr` is opaque, so the lemma
compares the class and the reason, and the end exists for every trace the recorded words denote.
The uniqueness of the reason uses `FullReprFunctional` (B3's `FullRepr.functional`).

**Open for the assembly**: progress needs one trace `st` with `Abi.traceRepr … st` for the
recorded words (an `Abi` premise, `R-RT-Raise`). Named premises (see `Moves.lean`):
`FullReprFunctional`, `HeapViewWriteOutside`, `AbiOk`.
-/
import BeamcProofs.Sim.F0.Shared
import BeamcProofs.Sim.F0.Frame
import BeamcProofs.Sim.F0.Boundary
import BeamcProofs.Sim.F0.Guard
import BeamcProofs.Sim.F0.Rows
import BeamcProofs.Sim.F0.Return
import BeamcProofs.Sim.F0.Jump
import BeamcProofs.Opt.Extracted.CoreToFullSsaExt

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand)
open MachEv MachRel

variable {W : Type}
variable {runtime : Runtime W}

/-- The source step of a lowered `Raise` at the top level: the uncaught exit. -/
theorem step_raise (runtime : Runtime W) (code : Program) (t : FullMachine.State W)
    {cls : ExcClass} {reason : Operand}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.throwException cls reason (.constant .nil))))
    {x : FullVal} (defined : reason.read t.frame.regs = some x)
    (handlers : t.frame.handlers = []) (stack : t.stack = []) :
    FullSsa.step runtime code t = .done [.evExit ⟨cls, x, .nil⟩] (.exited ⟨cls, x, .nil⟩) := by
  have hnil : (Operand.constant FullVal.nil).read t.frame.regs = some .nil := rfl
  simp only [FullSsa.step, State.currentModule, row, exec, execTerm, defined, hnil, State.raise]
  rw [unwind.eq_def]
  simp [handlers, stack]

/-- **The certificate of a top-level `Raise tag reason` row** at `pc` of function `g`: the moves
put the class word in `A(1)` and the reason in `A(2)`, the call, moves (`post`), the edge ops to a
shared tail (`EdgeOps`: none, or `Jmp l` to the `Label l` of a tail other raise rows share) and its
moves (`tail`), the frame exit and `Ret`. The two runs of moves leave `R(0)` (or put
`THE_NON_VALUE` in it): the tail puts `THE_NON_VALUE` in it, or keeps it and so does `post` (or
`post` puts `THE_NON_VALUE` in it). Without a shared tail (`kt` the end of `post`, `tail = []`)
this is the contiguous template.

A hand-written Lean mirror of the linear checker's entry `Form::Raise` (`table.rs:327`)
(`crates/beamc-core/src/mach_verify/linear/`). That the extracted `linear_check` accepting implies
it is the open scoreboard row `VERIFY-LINEAR-ROWS`. -/
structure RaiseRowOk (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (g : Nat)
    (fc : FuncCert) (pc : Nat) (cls : ExcClass) (reason : ssa.ValId) : Prop where
  ops : ∃ ops k pre post tail a1 a2 l sym kt kRet, prog.funcs[g]? = some ops ∧
    fc.opAt pc = some k ∧
    (∀ i (h : i < pre.length), ops[k + i]? = some pre[i]) ∧
    (∀ op ∈ pre, MoveOk arch abi prog g op) ∧
    ops[k + pre.length]? = some (.CallRt .Raise sym) ∧
    (∀ i (h : i < post.length), ops[k + pre.length + 1 + i]? = some post[i]) ∧
    (∀ op ∈ post, MoveOk arch abi prog g op) ∧
    EdgeOps ops (k + pre.length + 1 + post.length) kt ∧
    (∀ i (h : i < tail.length), ops[kt + i]? = some tail[i]) ∧
    (∀ op ∈ tail, MoveOk arch abi prog g op) ∧
    ExitOps prog g ops (kt + tail.length) kRet ∧ ops[kRet]? = some .Ret ∧
    arch.cArgs[1]? = some a1 ∧ arch.cArgs[2]? = some a2 ∧
    (∃ w, movesSrc arch pre (.reg a1) = .imm w ∧ abi.excClassOf w = some cls ∧ w ≠ 0) ∧
    fc.loc pc reason = some l ∧ movesSrc arch pre (.reg a2) = Src.ofVLoc l ∧
    (movesSrc arch tail (.reg arch.retReg) = .imm theNonValue ∨
      (movesSrc arch tail (.reg arch.retReg) = .reg arch.retReg ∧
        (movesSrc arch post (.reg arch.retReg) = .reg arch.retReg ∨
          movesSrc arch post (.reg arch.retReg) = .imm theNonValue))) ∧
    CallCert arch prog tbl g (k + pre.length) (.rt .Raise)
  term : SsaSym.TyIs fc.fn reason .Term
  /-- A call clobbers the AArch64 link register: the function has a frame. -/
  raFrame : ∀ r, arch.raReg = some r → prog.frameSize g ≠ 0

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- **`raise`, top level.** The source exits with `⟨cls, x, nil⟩`. The Mach state runs the moves
to the `Raise` call, where `CallSiteOk` holds; after every step the `Raise` row allows, it runs to
a returned `THE_NON_VALUE` with no pending exit, the class word of `cls` and a reason word
representing `x`, and ends with `⟨cls, x, st⟩` for every trace `st` the recorded trace words
denote. -/
theorem raise_top (runtime : Runtime W) (one : runtime.ArrivalsOk prog.f0Adm) (code : Program)
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert runtime bootSp s t)
    (parity : prog.frameSize s.func = 0 ∨ (prog.frameSize s.func + arch.raPush) % 16 = 0)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = [])
    {cls : ExcClass} {reasonId : ssa.ValId}
    (ok : RaiseRowOk arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s.func fc
      t.frame.point.pc cls reasonId)
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.throwException cls (operand fc.entry reasonId) (.constant .nil))))
    {x : FullVal} (defined : (operand fc.entry reasonId).read t.frame.regs = some x) :
    let tbl := abiTable (W := W) arch thunkOf unpack exportOf
    FullSsa.step runtime code t = .done [.evExit ⟨cls, x, .nil⟩] (.exited ⟨cls, x, .nil⟩) ∧
    ∃ sc, Run arch abi prog tbl runtime s [] sc ∧
      tbl.calleeAt prog sc.func sc.m.pc = some (.rt .Raise) ∧
      CallSiteOk arch abi prog (tbl.row (.rt .Raise)) (.rt .Raise) sc ∧
      ChainHereF arch prog tbl sc ∧
      ∀ tr sr, RowSat arch abi prog runtime tbl.signals (tbl.row (.rt .Raise)) sc tr sr →
        tr = [] ∧ ∃ se, Run arch abi prog tbl runtime sr [] se ∧
          se.outcome = .returned theNonValue ∧ se.proc.pendingExit = none ∧
          ctxWord abi se .excClass ≠ 0 ∧ abi.excClassOf (ctxWord abi se .excClass) = some cls ∧
          FullRepr (heapView arch prog se) (ctxWord abi se .excReason) x ∧
          ∀ st, abi.traceRepr (heapView arch prog se) (ctxWord abi se .excTrace) se.proc.excTrace
              st →
            MachEv.Ends arch abi prog tbl se [.evExit ⟨cls, x, st⟩] (.exited ⟨cls, x, st⟩) := by
  intro tbl
  have stack : t.stack = [] := by
    have frames := rel.frames
    rw [top] at frames
    cases hst : t.stack with
    | nil => rfl
    | cons c cs => rw [hst] at frames; simp [FramesRel] at frames
  refine ⟨step_raise runtime code t row defined rel.plain.1 stack, ?_⟩
  obtain ⟨ops, k, pre, post, tail, a1, a2, l, sym, kt, kRet, hops, hk, laidPre, preOk, hcall,
    laidPost, postOk, edge, laidTail, tailOk, exitOps, hret, ha1, ha2, ⟨w, hw, hcls, hw0⟩, hl, hsrc2,
    hretT, hcc⟩ := ok.ops
  obtain ⟨fc', hfc', -, hop, -, vals, -⟩ := rel.here
  have efc : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  subst fc'
  obtain rfl : k = s.m.pc := Option.some.inj (hk.symm.trans hop)
  have spP : arch.spReg ∈ pinned arch := by simp [pinned]
  have ctxP : arch.ctxReg ∈ pinned arch := by simp [pinned]
  have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
  obtain ⟨m1, run1, pc1, env1, keep1, view1, untouched1, words1⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok pre s rel.running hops laidPre
      preOk (machRel_moveEnv rel)
  let sc : MachEv.State W := { s with m := m1 }
  have callAt : prog.opAt s.func m1.pc = some (.CallRt .Raise sym) :=
    opAt_of hops (by rw [pc1]; exact hcall)
  have callee : tbl.calleeAt prog sc.func sc.m.pc = some (.rt .Raise) := by
    show (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt prog s.func m1.pc = _
    simp [AbiTable.calleeAt, callAt]
  have siteOk : CallSiteOk arch abi prog (tbl.row (.rt .Raise)) (.rt .Raise) sc :=
    machRel_callSiteOk rel parity (keep1 _ spP) (keep1 _ ctxP) (by rw [pc1]; exact hcc)
      (by intro fr h; rw [top] at h; cases h) (by have := archOk.raPush_le; omega)
  refine ⟨sc, run1, callee, siteOk, chainHereF_of_rel rel top keep1 untouched1, ?_⟩
  intro tr sr sat
  obtain ⟨quiet, w₁, holds, -, -⟩ :=
    osBody_quiet (fun _ _ _ _ _ h => Runtime.Fetches.exit_none one.noExit h) rfl (show RowSat arch abi prog runtime tbl.signals
      (osBodyRow false false [.excClass, .excReason, .excTrace] (fun _ => 0) .raise) sc tr sr
      from sat)
  obtain ⟨htr, -, hret', hexc⟩ := holds
  -- The arguments.
  have arg1 : arch.arg sc.m 1 = w := by
    have := words1 (.reg a1) trivial (by rw [hw]; simp)
    rw [hw] at this
    simpa [Arch.arg, ha1, srcWord] using this
  have arg2 : arch.arg sc.m 2 = vlocWord arch s l := by
    have := words1 (.reg a2) trivial (by rw [hsrc2]; exact ofVLoc_ne_none l)
    rw [hsrc2, srcWord_ofVLoc] at this
    simpa [Arch.arg, ha2, srcWord] using this
  rw [arg1, if_neg hw0, arg2] at hexc
  obtain ⟨hclass, hreason, -⟩ := hexc
  obtain ⟨ty, hty, lane⟩ := vals reasonId x l defined hl
  obtain rfl : ty = .Term :=
    Option.some.inj ((show _ = _ from hty).symm.trans (show _ = _ from ok.term))
  have laneC : FullRepr (heapView arch prog sc) (vlocWord arch s l) x := by
    show FullRepr (heapView arch prog { s with m := m1 }) (vlocWord arch s l) x
    rw [view1]
    exact lane
  have reprR : FullRepr (heapView arch prog sr) (vlocWord arch s l) x := quiet.repr _ _ laneC
  refine ⟨htr, ?_⟩
  -- The moves after the call.
  have sepC : Separated arch abi sc := sep_after abiOk rel keep1 untouched1
  have sepR : Separated arch abi sr := quiet.sep sepC
  have spR : sr.m.regs arch.spReg = s.m.regs arch.spReg := by rw [quiet.sp]; exact keep1 _ spP
  have envR : MoveEnv arch abi prog sr (ctxWord abi sr .heapLimit).toNat := {
    ctx := by rw [quiet.ctxReg, quiet.ctxAddr]; exact (keep1 _ ctxP).trans rel.ctx.1,
    lo := by
      rw [spR, quiet.stackLo]
      exact (machRel_moveEnv rel).lo,
    room := by
      rw [spR, quiet.stackTop, quiet.func]
      exact (machRel_moveEnv rel).room,
    heap := sepR.1,
    stackYoung := sepR.2.1,
    ctxw := sepR.2.2,
    ent := by rw [quiet.entered, quiet.func]; exact rel.entered }
  have funcR : sr.func = s.func := quiet.func
  have hopsR : prog.funcs[sr.func]? = some ops := by rw [funcR]; exact hops
  have laidR : ∀ i (h : i < post.length), ops[sr.m.pc + i]? = some post[i] := by
    intro i h; rw [quiet.pc, show sc.m.pc = m1.pc from rfl, pc1]; exact laidPost i h
  obtain ⟨m2, run2, pc2, -, keep2, view2, untouched2, words2⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok post sr quiet.running hopsR laidR
      (by rw [funcR]; exact postOk) envR
  -- The edge ops to the shared tail, and its moves.
  have edge' : EdgeOps ops m2.pc kt := by
    rw [pc2, quiet.pc, show sc.m.pc = m1.pc from rfl, pc1]; exact edge
  obtain ⟨m2e, runE, pcE, regsE, memE, -⟩ :=
    edge_run (arch := arch) (abi := abi) (prog := prog) (tbl := tbl) (runtime := runtime) (s := sr)
      pok quiet.running hopsR edge'
  have keepE : ∀ r ∈ pinned arch, m2e.regs r = sr.m.regs r := fun r h => by
    rw [regsE]; exact keep2 r h
  have envY : MoveEnv arch abi prog { sr with m := m2e } (ctxWord abi sr .heapLimit).toNat := {
    ctx := by show m2e.regs _ = _; rw [keepE _ ctxP]; exact envR.ctx,
    lo := by show _ ≤ (m2e.regs _).toNat; rw [keepE _ spP]; exact envR.lo,
    room := by show (m2e.regs _).toNat + _ ≤ _; rw [keepE _ spP]; exact envR.room,
    heap := by show (m2e.regs _).toNat ≤ _; rw [keepE _ heapP]; exact envR.heap,
    stackYoung := envR.stackYoung,
    ctxw := envR.ctxw,
    ent := envR.ent }
  have laidT : ∀ i (h : i < tail.length), ops[m2e.pc + i]? = some tail[i] := by
    intro i h; rw [pcE]; exact laidTail i h
  obtain ⟨mT, runT, pcT, -, keepT, viewT, untouchedT, wordsT⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok tail { sr with m := m2e }
      quiet.running hopsR laidT (by rw [funcR]; exact tailOk) envY
  have spT : mT.regs arch.spReg = s.m.regs arch.spReg := by
    rw [keepT _ spP]; show m2e.regs _ = _; rw [keepE _ spP]; exact spR
  have untouchedY : ∀ a, Untouched arch abi prog sr a →
      Untouched arch abi prog { sr with m := m2e } a := by
    intro a ⟨fits', frame, xs⟩
    refine ⟨fits', ?_, ?_⟩
    · show _ ∨ _
      have e : m2e.regs arch.spReg = sr.m.regs arch.spReg := keepE _ spP
      simp only [e]; exact frame
    · intro i hi; exact xs i hi
  -- The frame exit and the return.
  have eta : ({ sr with m := mT } : MachEv.State W) = { s with m := mT, proc := sr.proc } :=
    state_eta funcR quiet.frames (by rw [quiet.running]; exact rel.running.symm) quiet.stackTop
      quiet.stackLo quiet.entered
  have untouchedR : ∀ a, Untouched arch abi prog s a → Untouched arch abi prog sr a := by
    intro a ⟨fits', frame, xs⟩
    refine ⟨fits', ?_, ?_⟩
    · rw [spR, funcR]; exact frame
    · intro i hi; simp only [ctxA, quiet.ctxAddr]; exact xs i hi
  have exitOps' : ExitOps prog s.func ops mT.pc kRet := by
    rw [pcT]; show ExitOps prog s.func ops (m2e.pc + tail.length) kRet; rw [pcE]; exact exitOps
  obtain ⟨m3, run3, pc3, ra3, mem3, -, -, regs3⟩ :=
    exit_frame (tbl := tbl) (runtime := runtime) (m1 := mT) archOk fits rel top sr.proc spT
      (fun r hr hf => absurd hf (ok.raFrame r hr)) parity
      (fun a ha lo hi al => by
        rw [untouchedT a (untouchedY a (untouchedR a ha))]
        show m2e.mem.read64 a = _
        rw [memE, untouched2 a (untouchedR a ha)]
        have spC : sc.m.regs arch.spReg = s.m.regs arch.spReg := keep1 _ spP
        have inStack : InStack arch sc a.toNat := by
          refine ⟨?_, hi⟩
          rw [spC]; exact lo
        have := quiet.stack a.toNat inStack al
        rw [bv_ofNat_toNat] at this
        rw [this]
        exact untouched1 a ha)
      hops exitOps'
  let u3 : MachEv.State W := { s with m := m3, proc := sr.proc }
  have eRet : MachEvStep arch abi prog tbl runtime u3 []
      { u3 with outcome := .returned (u3.m.regs arch.retReg) } :=
    .retTop rel.running (opAt_of hops (by show ops[m3.pc]? = _; rw [pc3]; exact hret)) top ra3
  have retNotRa : ∀ x, arch.raReg = some x → arch.retReg ≠ x := by
    intro x hx
    rcases archOk.ra with ⟨hnone, -⟩ | ⟨r, -, hra, -, -, -, -, ne, -⟩
    · rw [hnone] at hx; cases hx
    · rw [hra] at hx; cases hx; exact Ne.symm ne
  have heapNotRa : ∀ x, arch.raReg = some x → arch.heapReg ≠ x := by
    intro x hx
    rcases archOk.ra with ⟨hnone, -⟩ | ⟨r, -, hra, -, -, -, ne, -⟩
    · rw [hnone] at hx; cases hx
    · rw [hra] at hx; cases hx; exact Ne.symm ne
  have ret3 : m3.regs arch.retReg = theNonValue := by
    rw [regs3 _ archOk.ret_sp archOk.ret_csr (notLr_of archOk retNotRa)]
    have wT := wordsT (.reg arch.retReg) trivial
      (by rcases hretT with h | ⟨h, -⟩ <;> rw [h] <;> simp)
    show srcWord arch mT (.reg arch.retReg) = _
    rw [wT]
    rcases hretT with h | ⟨h, hpost⟩
    · rw [h]; rfl
    · rw [h]
      have e : srcWord arch m2e (.reg arch.retReg) = srcWord arch m2 (.reg arch.retReg) := by
        simp [srcWord, regsE]
      show srcWord arch m2e (.reg arch.retReg) = _
      rw [e]
      have := words2 (.reg arch.retReg) trivial (by rcases hpost with h | h <;> rw [h] <;> simp)
      rw [this]
      rcases hpost with h | h <;> rw [h]
      · exact hret'
      · rfl
  have heap3 : m3.regs arch.heapReg = mT.regs arch.heapReg :=
    regs3 _ archOk.heap_sp archOk.heap_csr (notLr_of archOk heapNotRa)
  let se : MachEv.State W := { u3 with outcome := .returned (u3.m.regs arch.retReg) }
  have viewE2 : heapView arch prog { sr with m := m2e } = heapView arch prog sr :=
    (heapView_eq (arch := arch) (prog := prog) (s := { sr with m := m2 }) (s' := { sr with m := m2e })
      rfl (by show m2e.regs _ = _; rw [regsE]) memE).trans view2
  have viewE : heapView arch prog se = heapView arch prog sr :=
    ((heapView_eq (arch := arch) (prog := prog) (s := { sr with m := mT }) (s' := se) rfl heap3
      mem3).trans viewT).trans viewE2
  have ctxE : ∀ f, (∀ i, f ≠ .xReg i) → ctxWord abi se f = ctxWord abi sr f := by
    intro f notX
    show m3.mem.read64 _ = _
    rw [mem3]
    refine (untouchedT _ (untouched_ctx abiOk envY notX)).trans ?_
    show m2e.mem.read64 _ = _
    rw [memE]
    exact untouched2 _ (untouched_ctx abiOk envR notX)
  have notXc : ∀ i, CtxField.excClass ≠ .xReg i := fun _ h => by cases h
  have notXr : ∀ i, CtxField.excReason ≠ .xReg i := fun _ h => by cases h
  have classE : ctxWord abi se .excClass = w := by rw [ctxE _ notXc, hclass]
  have reasonE : ctxWord abi se .excReason = vlocWord arch s l := by rw [ctxE _ notXr, hreason]
  have pendE : se.proc.pendingExit = none := by
    show sr.proc.pendingExit = none; rw [quiet.pending]; exact rel.noExit
  have outE : se.outcome = .returned theNonValue := by
    show MachEv.Outcome.returned (m3.regs arch.retReg) = _; rw [ret3]
  have run := (run2.trans (runE.trans (runT.trans (by rw [eta]; exact run3 : Run arch abi prog tbl
    runtime { sr with m := mT } [] u3)))).trans (Run.single eRet (step_retTop rel.running (opAt_of hops (by show ops[m3.pc]? = _; rw [pc3]; exact hret)) top))
  refine ⟨se, by simpa only [List.nil_append] using run, outE, pendE, by rw [classE]; exact hw0,
    by rw [classE]; exact hcls, by rw [reasonE, viewE]; exact reprR, ?_⟩
  intro st trace
  exact .uncaught outE pendE (by rw [classE]; exact hw0)
    ⟨by rw [classE]; exact hcls, by rw [reasonE, viewE]; exact reprR, trace⟩

/-- **The uncaught end is unique up to the stack trace**, given `FullReprFunctional`: a returned
`THE_NON_VALUE` with no pending exit, whose class word decodes to `cls` and whose reason word
represents `x`, ends only with an exit of class `cls` and reason `x`. -/
theorem ends_uncaught_unique {tbl : AbiTable W} (noClassZero : abi.excClassOf 0 = none)
    (functional : FullReprFunctional)
    {se : MachEv.State W} {cls : ExcClass} {x : FullVal}
    (out : se.outcome = .returned theNonValue) (noExit : se.proc.pendingExit = none)
    (hcls : abi.excClassOf (ctxWord abi se .excClass) = some cls)
    (repr : FullRepr (heapView arch prog se) (ctxWord abi se .excReason) x)
    (notNonValue : FullReprNotNonValue) {output : Trace} {final : Final}
    (e : MachEv.Ends arch abi prog tbl se output final) :
    ∃ exc, output = [.evExit exc] ∧ final = .exited exc ∧ exc.cls = cls ∧ exc.reason = x := by
  cases e with
  | pendingAtReturn _ hp => rw [noExit] at hp; cases hp
  | returned hw _ hr =>
    rw [out] at hw
    cases hw
    exact (notNonValue _ _ hr).elim
  | uncaught _ _ _ exc =>
    obtain ⟨hc, hr, -⟩ := exc
    refine ⟨_, rfl, rfl, Option.some.inj (hc.symm.trans hcls), functional _ _ _ _ hr repr⟩
  | nonValueNormal _ _ h0 => rw [h0, noClassZero] at hcls; cases hcls
  | exited hr _ _ _ _ => rw [out] at hr; cases hr

/-- **The `normal` fallback end is unique**: a returned `THE_NON_VALUE` with no pending exit and
class word `0` ends only with `exit(normal)` (`MachEv.Ends.nonValueNormal`). -/
theorem ends_nonValueNormal_unique {tbl : AbiTable W} (notNonValue : FullReprNotNonValue)
    {se : MachEv.State W} (out : se.outcome = .returned theNonValue)
    (noExit : se.proc.pendingExit = none) (h0 : ctxWord abi se .excClass = 0)
    {output : Trace} {final : Final} (e : MachEv.Ends arch abi prog tbl se output final) :
    output = [.evExit (exitOf normalReason)] ∧ final = .exited (exitOf normalReason) := by
  cases e with
  | pendingAtReturn _ hp => rw [noExit] at hp; cases hp
  | returned hw _ hr =>
    rw [out] at hw
    cases hw
    exact (notNonValue _ _ hr).elim
  | uncaught _ _ hc _ => exact (hc h0).elim
  | nonValueNormal => exact ⟨rfl, rfl⟩
  | exited hr _ _ _ _ => rw [out] at hr; cases hr

end BeamcProofs.Sim.F0

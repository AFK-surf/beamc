/-
# F0 templates: `tail_mfa` and `cold_propagate`

Table entries `tail_mfa: Moves; CallFunc ApplyMfaPacked sp; CmpRI CRET,0; Jcc Eq -> cold_propagate;
FrameExit FRAME (iff FRAME != 0); TailJmpInd CRET; Trap* | at call: A(1)=packed(m,f,n), X(i) ~ arg
i, roots; at jump: CRET = result, X(i) ~ arg i` and `cold_propagate: Moves; FrameExit FRAME (iff
FRAME != 0); Ret [R(0) = THE_NON_VALUE]; Trap*` (`table.rs`), for the entry function and an F0
builtin (`F0ApplyBifOnly`: the resolver runs the BIF itself and returns `beamc_xret`, or `0` with a
pending exception).

The lowered row of `TailCallBif m f args` is `callImport m f args .tail` (`termExt`). At the top
level, with `m:f/n` a builtin of the program's exports, the source charges a reduction, calls the
builtin and ends: `[ev, .evReturn v]` / `.returned v`, or `[ev, .evExit e]` / `.exited e`, where
`ev` is the builtin's event.

**The builtin's event is emitted mid-instance** (the owed-events case of `TemplateSim`): the Mach
run emits `[ev]` at the call, then ends with `[.evReturn v]` (`Ends.returned`, through `xretTop`)
or `[.evExit e]` (`Ends.uncaught`, through `cold_propagate`); the source's step is the whole
`.done` at the boundary state. The two sides call the same `runtime.invokeBif` on the same world
and request: the argument values agree because the `x_regs` words represent the source's
arguments and `FullRepr` is functional (`FullReprFunctional`, B3's `FullRepr.functional`).
-/
import BeamcProofs.Sim.F0.Raise
import BeamcProofs.Sim.F0.Jump

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand)
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)
open MachEv MachRel

variable {W : Type}

/-! ## The source side -/

/-- The source step of a lowered top-level builtin tail call. -/
theorem step_tail_bif (runtime : Runtime W) (code : Program) (t : FullMachine.State W)
    {m f : Nat} {args : List Operand}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.callImport m f args .tail)))
    {vals : List FullVal} (reads : args.mapM (Operand.read t.frame.regs) = some vals)
    (builtin : code.exports m f vals.length = .builtin)
    (handlers : t.frame.handlers = []) (stack : t.stack = []) :
    ∃ trc, eraseRuntimeEvents trc = [] ∧
      let req := BifRequest.at runtime.atoms t.frame.point.modAtom m f vals
      FullSsa.step runtime code t =
        match (runtime.invokeBif t.process.world req).1 with
        | .returned v => .done (trc ++ [req.event (.returned v), .evReturn v]) (.returned v)
        | .raised e => .done (trc ++ [req.event (.raised e), .evExit e]) (.exited e) := by
  obtain ⟨tr, reds, hc, htr⟩ := charge_spec runtime.sliceReds t.process.reds 1
  refine ⟨tr, htr, ?_⟩
  intro req
  simp only [FullSsa.step, State.currentModule, row, exec, execTerm, reads, callExt,
    State.charge, hc, invokeExport, builtin, Runtime.callBif]
  cases hb : runtime.invokeBif t.process.world req with
  | mk outcome w =>
    have hreq : BifRequest.at runtime.atoms t.frame.point.modAtom m f vals = req := rfl
    cases outcome with
    | returned v =>
      simp [hreq, hb, returnCall, returnValue, returnValues, stack, TracedStep.prepend]
    | raised e =>
      simp [hreq, hb, State.raise, TracedStep.prepend]
      rw [unwind.eq_def]
      simp [handlers, stack]

/-! ## The certificate -/

/-- The StackMap rows of function `g` name frame slots below the save area, or registers. -/
def RootsInFrame (arch : Arch) (prog : Prog) (g : Nat) : Prop :=
  ∀ p rs, prog.stackRoots g p = some rs → ∀ fl ∈ rs, ∀ off, fl = .slot off →
    off + 8 + saveBytes arch prog g ≤ prog.frameSize g

/-- **The certificate of a top-level `TailCallBif m f args` row** resolved through
`ApplyMfaPacked`, with its cold fragment `cold_propagate` at `kCold`. -/
structure TailMfaRowOk (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (g : Nat)
    (fc : FuncCert) (pc : Nat) (m f : Nat) (args : List ssa.ValId)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat)) : Prop where
  ops : ∃ (ops : List mach.MachOp) (k : Nat) (moves : List mach.MachOp) (thunk sym : Std.U32)
      (cret : Std.U8) (cmp : Std.I32) (cold : Std.U32) (kCold kTail a1 : Nat) (packed : BitVec 64)
      (cm : List mach.MachOp) (kRet : Nat),
    prog.funcs[g]? = some ops ∧ fc.opAt pc = some k ∧
    (∀ i (h : i < moves.length), ops[k + i]? = some moves[i]) ∧
    (∀ op ∈ moves, MoveOk arch abi prog g op) ∧
    ops[k + moves.length]? = some (.CallFunc thunk sym) ∧
    tbl.thunkOf thunk.val = some .applyMfaPacked ∧
    ops[k + moves.length + 1]? = some (.CmpRI cret cmp) ∧ cmp.bv.signExtend 64 = 0 ∧
    IsGpr cret ∧ cret.val = arch.retReg ∧
    ops[k + moves.length + 2]? = some (.Jcc .Eq cold) ∧ LabelAt ops cold kCold ∧
    ExitOps prog g ops (k + moves.length + 3) kTail ∧ ops[kTail]? = some (.TailJmpInd cret) ∧
    arch.cArgs[1]? = some a1 ∧ movesSrc arch moves (.reg a1) = .imm packed ∧
    unpack packed = some (m, f, args.length) ∧
    (∀ i a, args[i]? = some a → i < abi.xRegs ∧ SsaSym.TyIs fc.fn a .Term ∧
      ∃ l, fc.loc pc a = some l ∧
        movesSrc arch moves (.ctxw (BitVec.ofNat 64 (abi.ctxOff (.xReg i)))) = Src.ofVLoc l) ∧
    (∀ i (h : i < cm.length), ops[kCold + 1 + i]? = some cm[i]) ∧
    (∀ op ∈ cm, MoveOk arch abi prog g op) ∧
    movesSrc arch cm (.reg arch.retReg) = .imm theNonValue ∧
    ExitOps prog g ops (kCold + 1 + cm.length) kRet ∧ ops[kRet]? = some .Ret
  call : ∀ p, CallCert arch prog tbl g p (.thunk .applyMfaPacked)
  roots : RootsInFrame arch prog g
  raFrame : ∀ r, arch.raReg = some r → prog.frameSize g ≠ 0

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- A word of the live stack above the frame's slot area is no root of a call at the top level:
the StackMap slots lie in the slot area and the `ctx` words outside the stack. -/
theorem not_root {lim : Nat} (env : MoveEnv arch abi prog s lim) (roots : RootsInFrame arch prog s.func)
    (top : s.frames = []) {k liveX : Nat} {a : BitVec 64}
    (above : (s.m.regs arch.spReg).toNat + (prog.frameSize s.func - saveBytes arch prog s.func) ≤
      a.toNat)
    (below : a.toNat + 8 ≤ s.stackTop.toNat) :
    Loc.slot a ∉ machRoots arch abi prog s k liveX := by
  have room := env.room
  have lo := env.lo
  intro mem
  simp only [machRoots, top, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map]
    at mem
  have ctxOut : ∀ f, ¬ (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f) = a) := by
    intro f e
    obtain ⟨_, _, outside⟩ := env.ctxw f
    simp only [ctxA, e] at outside
    omega
  rcases mem with (⟨fl, hfl, e⟩ | ⟨f, -, e⟩) | ⟨i, -, e⟩
  · cases fl with
    | reg r => cases e
    | slot off =>
      simp only [FLoc.at, Loc.slot.injEq] at e
      cases hrs : prog.stackRoots s.func k with
      | none => rw [hrs] at hfl; cases hfl
      | some rs =>
        rw [hrs] at hfl
        have bound := roots k rs hrs _ hfl off rfl
        have lt : (s.m.regs arch.spReg).toNat + (BitVec.ofNat 64 off).toNat < 2 ^ 64 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := s.stackTop.isLt; omega)]
          have := s.stackTop.isLt; omega
        have := toNat_add_small _ _ lt
        rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := s.stackTop.isLt; omega)] at this
        omega
  · exact ctxOut f (Loc.slot.inj e)
  · exact ctxOut (.xReg i) (Loc.slot.inj e)

/-- **`tail_mfa`, top level, with an F0 builtin.** The source calls the builtin and ends. The
Mach state runs the moves to the `ApplyMfaPacked` call, where `CallSiteOk` holds; for every step
the resolver's row allows, the call emits the builtin's event `[ev]` (the source's, on the same
request and world) and the run continues to an end with the source's result: `[.evReturn v]`
through `beamc_xret`, or `[.evExit e]` through `cold_propagate`. -/
theorem tail_mfa_top (runtime : Runtime W) (code : Program)
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside)
    (functional : FullReprFunctional)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert bootSp s t)
    (parity : prog.frameSize s.func = 0 ∨ (prog.frameSize s.func + arch.raPush) % 16 = 0)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = [])
    (modAgree : prog.modAtom s.func = fc.modAtom) (bifOnly : F0ApplyBifOnly prog exportOf)
    (xretNe : prog.xret ≠ 0)
    {m f : Nat} {args : List ssa.ValId}
    (ok : TailMfaRowOk arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s.func fc
      t.frame.point.pc m f args unpack)
    (f0 : F0Builtin (prog.atomName m) (prog.atomName f) args.length)
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.callImport m f (args.map (operand fc.entry)) .tail)))
    {vals : List FullVal}
    (reads : (args.map (operand fc.entry)).mapM (Operand.read t.frame.regs) = some vals)
    (builtin : code.exports m f vals.length = .builtin) :
    let tbl := abiTable (W := W) arch thunkOf unpack exportOf
    let req := BifRequest.at runtime.atoms t.frame.point.modAtom m f vals
    let outcome := (runtime.invokeBif t.process.world req).1
    (∃ trc, eraseRuntimeEvents trc = [] ∧
      FullSsa.step runtime code t =
        match outcome with
        | .returned v => .done (trc ++ [req.event (.returned v), .evReturn v]) (.returned v)
        | .raised e => .done (trc ++ [req.event (.raised e), .evExit e]) (.exited e)) ∧
    ∃ sc, Run arch abi prog tbl runtime s [] sc ∧
      tbl.calleeAt prog sc.func sc.m.pc = some (.thunk .applyMfaPacked) ∧
      CallSiteOk arch abi prog (tbl.row (.thunk .applyMfaPacked)) (.thunk .applyMfaPacked) sc ∧
      ∀ tr sr, RowSat arch abi prog runtime tbl.signals (tbl.row (.thunk .applyMfaPacked)) sc tr
          sr →
        tr = [req.event outcome] ∧ ∃ se, Run arch abi prog tbl runtime sr [] se ∧
          match outcome with
          | .returned v => MachEv.Ends arch abi prog tbl se [.evReturn v] (.returned v)
          | .raised e => MachEv.Ends arch abi prog tbl se [.evExit e] (.exited e) := by
  intro tbl req outcome
  have stack : t.stack = [] := by
    have frames := rel.frames
    rw [top] at frames
    cases hst : t.stack with
    | nil => rfl
    | cons c cs => rw [hst] at frames; simp [FramesRel] at frames
  refine ⟨step_tail_bif runtime code t row reads builtin rel.plain.1 stack, ?_⟩
  obtain ⟨ops, k, moves, thunk, sym, cret, cmp, cold, kCold, kTail, a1, packed, cm, kRet, hops,
    hk, laid, movesOk, hcall, hthunk, hcmp, hcmp0, hcretGpr, hcret, hjcc, hcold, exitOps, htail,
    ha1, hpacked, hunpack, argLocs, laidCold, cmOk, hcmRet, exitCold, hret⟩ := ok.ops
  obtain ⟨fc', hfc', hmod, hop, -, vals0, -⟩ := rel.here
  have efc : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  subst fc'
  obtain rfl : k = s.m.pc := Option.some.inj (hk.symm.trans hop)
  have spP : arch.spReg ∈ pinned arch := by simp [pinned]
  have ctxP : arch.ctxReg ∈ pinned arch := by simp [pinned]
  have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
  obtain ⟨m1, run1, pc1, env1, keep1, view1, untouched1, words1⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv moves s rel.running hops laid
      movesOk (machRel_moveEnv rel)
  let sc : MachEv.State W := { s with m := m1 }
  have callAt : prog.opAt s.func m1.pc = some (.CallFunc thunk sym) :=
    opAt_of hops (by rw [pc1]; exact hcall)
  have callee : tbl.calleeAt prog sc.func sc.m.pc = some (.thunk .applyMfaPacked) := by
    show (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt prog s.func m1.pc = _
    simp only [AbiTable.calleeAt, callAt]
    show Option.map _ (thunkOf thunk.val) = _
    rw [show thunkOf thunk.val = some .applyMfaPacked from hthunk]; rfl
  have siteOk : CallSiteOk arch abi prog (tbl.row (.thunk .applyMfaPacked)) (.thunk .applyMfaPacked)
      sc :=
    machRel_callSiteOk rel parity (keep1 _ spP) (keep1 _ ctxP) (ok.call m1.pc)
      (by intro fr h; rw [top] at h; cases h)
  refine ⟨sc, run1, callee, siteOk, ?_⟩
  intro tr sr sat
  obtain ⟨cr, w₁, holds, hworld⟩ :=
    osBody_collect (fun _ _ _ _ h => h) (show RowSat arch abi prog runtime tbl.signals
      (osBodyRow true true [.excClass, .excReason, .excTrace]
        (fun mm => ((unpack (arch.arg mm 1)).map (fun t => t.2.2)).getD 0)
        (.applyMfa unpack exportOf)) sc tr sr from sat)
  -- The request the resolver runs.
  have arg1 : arch.arg sc.m 1 = packed := by
    have := words1 (.reg a1) trivial (by rw [hpacked]; simp)
    rw [hpacked] at this
    simpa [Arch.arg, ha1, srcWord] using this
  obtain ⟨mA, fA, nA, hun, branch⟩ := holds
  rw [arg1, hunpack] at hun
  obtain ⟨rfl, rfl, rfl⟩ : m = mA ∧ f = fA ∧ args.length = nA := by
    simp only [Option.some.injEq, Prod.mk.injEq] at hun; exact ⟨hun.1, hun.2.1, hun.2.2⟩
  rw [bifOnly _ _ _ f0] at branch
  obtain ⟨-, mvals, mout, argsRepr, hinv, htr, hres⟩ := branch
  -- The source's argument values are the resolver's.
  have lenVals : vals.length = args.length := by
    have := (List.mapM_eq_some_iff_forall₂.mp reads).length_eq
    simpa using this.symm
  have sameVals : mvals = vals := by
    have rel1 := List.mapM_eq_some_iff_forall₂.mp reads
    apply List.ext_getElem?
    intro i
    by_cases hi : i < args.length
    · have ha : args[i]? = some args[i] := List.getElem?_eq_getElem hi
      obtain ⟨hix, hterm, l, hl, hsrc⟩ := argLocs i args[i] ha
      have hvi : vals[i]? = some vals[i] := List.getElem?_eq_getElem (by omega)
      have readI : (operand fc.entry args[i]).read t.frame.regs = some vals[i] := by
        have := (List.forall₂_iff_get.mp rel1).2 i (by simp; omega) (by omega)
        simpa using this
      obtain ⟨ty, hty, lane⟩ := vals0 args[i] vals[i] l readI hl
      obtain rfl : ty = .Term :=
        Option.some.inj ((show _ = _ from hty).symm.trans (show _ = _ from hterm))
      have word : ctxWord abi sc (.xReg i) = vlocWord arch s l := by
        have := words1 (.ctxw (BitVec.ofNat 64 (abi.ctxOff (.xReg i))))
          ⟨i, hix, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := abiOk.small (.xReg i); omega)]⟩
          (by rw [hsrc]; exact ofVLoc_ne_none l)
        rw [hsrc, srcWord_ofVLoc] at this
        show m1.mem.read64 _ = _
        rw [← this]
        show _ = m1.mem.read64 (m1.regs arch.ctxReg + _)
        rw [keep1 _ ctxP, rel.ctx.1]
      have mrepr := (List.forall₂_iff_get.mp argsRepr).2 i (by simp; omega)
        (by have := (List.forall₂_iff_get.mp argsRepr).1; simp at this; omega)
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at mrepr
      rw [word] at mrepr
      have : mvals[i]'(by have := (List.forall₂_iff_get.mp argsRepr).1; simp at this; omega) =
          vals[i] :=
        functional _ _ _ _ mrepr (by rw [view1] at lane ⊢; exact lane)
      rw [List.getElem?_eq_getElem (by have := (List.forall₂_iff_get.mp argsRepr).1; simp at this;
        omega), hvi, this]
    · have l1 : mvals.length = args.length := by
        have := (List.forall₂_iff_get.mp argsRepr).1; simpa using this.symm
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  subst sameVals
  have sameReq : BifRequest.at runtime.atoms (prog.modAtom sc.func) m f mvals = req := by
    show BifRequest.at runtime.atoms (prog.modAtom s.func) m f mvals =
      BifRequest.at runtime.atoms t.frame.point.modAtom m f mvals
    rw [modAgree, hmod]
  have sameWorld : sc.proc.world = t.process.world := rel.world
  rw [sameReq, sameWorld] at hinv
  have hout : mout = outcome := by show mout = (runtime.invokeBif t.process.world req).1; rw [hinv]
  subst hout
  rw [sameReq] at htr
  refine ⟨htr, ?_⟩
  -- Common facts after the call.
  have envS := machRel_moveEnv rel
  have envC : MoveEnv arch abi prog sc (ctxWord abi s .heapLimit).toNat :=
    envS.with (keep1 _ spP) (keep1 _ ctxP) (keep1 _ heapP)
  have funcR : sr.func = s.func := cr.func
  have spR : sr.m.regs arch.spReg = s.m.regs arch.spReg := by rw [cr.sp]; exact keep1 _ spP
  have ctxR : sr.m.regs arch.ctxReg = sr.proc.ctxAddr := by
    rw [cr.ctxReg, cr.ctxAddr]; exact (keep1 _ ctxP).trans rel.ctx.1
  have eta : ∀ mm : MState, ({ sr with m := mm } : MachEv.State W) =
      { s with m := mm, proc := sr.proc } := fun mm =>
    state_eta funcR cr.frames (by rw [cr.running]; exact rel.running.symm) cr.stackTop cr.stackLo
      cr.entered
  have raWord : ∀ a, Untouched arch abi prog s a → (s.m.regs arch.spReg).toNat ≤ a.toNat →
      a.toNat + 8 ≤ s.stackTop.toNat → a.toNat % 8 = 0 → sr.m.mem.read64 a = s.m.mem.read64 a := by
    intro a ua lo hi al
    have inStack : InStack arch sc a.toNat :=
      ⟨by show (m1.regs arch.spReg).toNat ≤ _; rw [keep1 _ spP]; exact lo, hi⟩
    rcases cr.stack a.toNat inStack al with h | h
    · rw [bv_ofNat_toNat] at h; rw [h]; exact untouched1 a ua
    · rw [bv_ofNat_toNat] at h
      exfalso
      obtain ⟨-, frame, -⟩ := ua
      refine not_root envC ok.roots top ?_ hi h
      show (m1.regs arch.spReg).toNat + _ ≤ _
      rw [keep1 _ spP]
      rcases frame with h' | h'
      · omega
      · exact h'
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
  -- `CmpRI CRET, 0`.
  let m4 := (sr.m.setFlags (some (sr.m.regs cret.val, cmp.bv.signExtend 64))).adv
  have pcR : sr.m.pc = s.m.pc + moves.length + 1 := by rw [cr.pc]; show m1.pc + 1 = _; rw [pc1]
  have eCmp : MachEvStep arch abi prog tbl runtime sr [] { sr with m := m4 } := by
    have := MachEvStep.localOp (arch := arch) (abi := abi) (tbl := tbl) (runtime := runtime)
      (s := sr) cr.running (by rw [funcR]; exact hops)
      (MachStep.cmpRI (by rw [pcR]; exact hcmp) hcretGpr)
    exact this
  have cond4 : m4.condition .Eq = some (decide (sr.m.regs arch.retReg = 0)) := by
    simp [m4, MState.condition, MState.setFlags, MState.adv, cmpCond, hcmp0, hcret]
  cases hcase : outcome with
  | returned v =>
    rw [hcase] at hres
    obtain ⟨hxret, hrepr⟩ := hres
    have cond : m4.condition .Eq = some false := by
      rw [cond4, hxret]; simp [xretNe]
    let m5 := m4.adv
    have eJcc : MachEvStep arch abi prog tbl runtime { sr with m := m4 } [] { sr with m := m5 } :=
      .localOp cr.running (by rw [funcR]; exact hops)
        (.jccNot (by show ops[sr.m.pc + 1]? = _; rw [pcR]; exact hjcc) cond)
    have pc5 : m5.pc = s.m.pc + moves.length + 3 := by
      show sr.m.pc + 1 + 1 = _; rw [pcR]
    rw [← pc5] at exitOps
    obtain ⟨m6, run6, pc6, ra6, mem6, -, -, regs6⟩ :=
      exit_frame (tbl := tbl) (runtime := runtime) archOk fits rel top sr.proc
        (by show sr.m.regs arch.spReg = _; exact spR)
        (fun r hr hf => absurd hf (ok.raFrame r hr)) parity raWord hops exitOps
    have ret6 : m6.regs cret.val = prog.xret := by
      rw [hcret, regs6 _ archOk.ret_sp archOk.ret_csr (notLr_of archOk retNotRa)]
      exact hxret
    let u6 : MachEv.State W := { s with m := m6, proc := sr.proc }
    have eX : MachEvStep arch abi prog tbl runtime u6 []
        { u6 with outcome := .returned (ctxWord abi u6 (.xReg 0)) } :=
      .xretTop rel.running (opAt_of hops (by show ops[m6.pc]? = _; rw [pc6]; exact htail))
        ret6 top ra6
    have heap6 : m6.regs arch.heapReg = sr.m.regs arch.heapReg :=
      regs6 _ archOk.heap_sp archOk.heap_csr (notLr_of archOk heapNotRa)
    have viewE : heapView arch prog { u6 with outcome := .returned (ctxWord abi u6 (.xReg 0)) } =
        heapView arch prog sr :=
      heapView_eq rfl heap6 mem6
    have x0 : ctxWord abi u6 (.xReg 0) = ctxWord abi sr (.xReg 0) := by
      show m6.mem.read64 _ = sr.m.mem.read64 _; rw [mem6]; rfl
    refine ⟨_, ?_, ?_⟩
    · have run := (Run.single eCmp).trans ((Run.single eJcc).trans
        ((by rw [eta]; exact run6 : Run arch abi prog tbl runtime { sr with m := m5 } [] u6).trans
          (Run.single eX)))
      simpa only [List.nil_append] using run
    · show MachEv.Ends arch abi prog tbl _ [.evReturn v] (.returned v)
      exact .returned rfl (by show sr.proc.pendingExit = none; rw [cr.pending]; exact rel.noExit)
        (by rw [viewE, x0]; exact hrepr)
  | raised e =>
    rw [hcase] at hres
    obtain ⟨hzero, hexc⟩ := hres
    have cond : m4.condition .Eq = some true := by rw [cond4, hzero]; simp
    let m5 := (m4.goto kCold).adv
    have eJcc : MachEvStep arch abi prog tbl runtime { sr with m := m4 } []
        { sr with m := m4.goto kCold } :=
      .localOp cr.running (by rw [funcR]; exact hops)
        (.jccTaken (by show ops[sr.m.pc + 1]? = _; rw [pcR]; exact hjcc) cond hcold)
    have eLab : MachEvStep arch abi prog tbl runtime { sr with m := m4.goto kCold } []
        { sr with m := m5 } :=
      .localOp cr.running (by rw [funcR]; exact hops) (.label hcold)
    -- The moves of `cold_propagate`.
    have sepR : Separated arch abi sr := cr.sep (sep_after abiOk rel keep1 untouched1)
    have regs5 : m5.regs = sr.m.regs := rfl
    have envR : MoveEnv arch abi prog { sr with m := m5 } (ctxWord abi sr .heapLimit).toNat where
      ctx := by show m5.regs _ = _; rw [regs5]; exact ctxR
      lo := by
        show _ ≤ (m5.regs _).toNat; rw [regs5, spR, cr.stackLo]; exact envS.lo
      room := by
        show (m5.regs _).toNat + prog.frameSize sr.func ≤ _
        rw [regs5, spR, cr.stackTop, funcR]; exact envS.room
      heap := by show (m5.regs _).toNat ≤ _; rw [regs5]; exact sepR.1
      stackYoung := sepR.2.1
      ctxw := sepR.2.2
    have laidCm : ∀ i (h : i < cm.length), ops[m5.pc + i]? = some cm[i] := by
      intro i h; show ops[kCold + 1 + i]? = _; exact laidCold i h
    obtain ⟨m6, run6, pc6, -, keep6, view6, untouched6, words6⟩ :=
      moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv cm { sr with m := m5 }
        cr.running (by rw [show ({ sr with m := m5 } : MachEv.State W).func = s.func from funcR];
          exact hops) laidCm (by rw [show ({ sr with m := m5 } : MachEv.State W).func = s.func
          from funcR]; exact cmOk) envR
    have pc6' : m6.pc = kCold + 1 + cm.length := by rw [pc6]
    rw [← pc6'] at exitCold
    have untR : ∀ a, Untouched arch abi prog s a →
        Untouched arch abi prog ({ sr with m := m5 } : MachEv.State W) a := by
      intro a ⟨fits', frame, xs⟩
      refine ⟨fits', ?_, ?_⟩
      · show _ ∨ (m5.regs arch.spReg).toNat + (prog.frameSize sr.func - _) ≤ _
        rw [regs5, spR, funcR]; exact frame
      · intro i hi; simp only [ctxA, cr.ctxAddr]; exact xs i hi
    obtain ⟨m7, run7, pc7, ra7, mem7, -, -, regs7⟩ :=
      exit_frame (tbl := tbl) (runtime := runtime) archOk fits rel top sr.proc
        (by rw [keep6 _ spP]; exact spR)
        (fun r hr hf => absurd hf (ok.raFrame r hr)) parity
        (fun a ua lo hi al => by
          rw [untouched6 a (untR a ua)]
          exact raWord a ua lo hi al)
        hops exitCold
    let u7 : MachEv.State W := { s with m := m7, proc := sr.proc }
    have eRet : MachEvStep arch abi prog tbl runtime u7 []
        { u7 with outcome := .returned (u7.m.regs arch.retReg) } :=
      .retTop rel.running (opAt_of hops (by show ops[m7.pc]? = _; rw [pc7]; exact hret)) top ra7
    have ret7 : m7.regs arch.retReg = theNonValue := by
      rw [regs7 _ archOk.ret_sp archOk.ret_csr (notLr_of archOk retNotRa)]
      have := words6 (.reg arch.retReg) trivial (by rw [hcmRet]; simp)
      show srcWord arch m6 (.reg arch.retReg) = _
      rw [this, hcmRet]; rfl
    have heap7 : m7.regs arch.heapReg = m6.regs arch.heapReg :=
      regs7 _ archOk.heap_sp archOk.heap_csr (notLr_of archOk heapNotRa)
    let se : MachEv.State W := { u7 with outcome := .returned (u7.m.regs arch.retReg) }
    have viewE : heapView arch prog se = heapView arch prog sr :=
      ((heapView_eq (arch := arch) (prog := prog) (s := { sr with m := m6 }) (s' := se) rfl heap7 mem7).trans view6)
    have ctxE : ∀ f, (∀ i, f ≠ .xReg i) → ctxWord abi se f = ctxWord abi sr f := by
      intro f notX
      show m7.mem.read64 _ = _
      rw [mem7]
      exact untouched6 _ (untouched_ctx abiOk envR notX)
    have notXc : ∀ i, CtxField.excClass ≠ .xReg i := fun _ h => by cases h
    have notXr : ∀ i, CtxField.excReason ≠ .xReg i := fun _ h => by cases h
    have notXt : ∀ i, CtxField.excTrace ≠ .xReg i := fun _ h => by cases h
    obtain ⟨hcls, hrsn, htrc⟩ := hexc
    have excE : ExcOf arch abi prog se e :=
      ⟨by rw [ctxE _ notXc]; exact hcls, by rw [ctxE _ notXr, viewE]; exact hrsn,
        by rw [ctxE _ notXt, viewE]; exact htrc⟩
    have classNe : ctxWord abi se .excClass ≠ 0 := by
      intro h0
      have := excE.1
      rw [h0, abiOk.noClassZero] at this
      cases this
    refine ⟨se, ?_, ?_⟩
    · have run := (Run.single eCmp).trans ((Run.single eJcc).trans ((Run.single eLab).trans
        (run6.trans ((by rw [eta]; exact run7 : Run arch abi prog tbl runtime { sr with m := m6 } []
          u7).trans (Run.single eRet)))))
      simpa only [List.nil_append] using run
    · show MachEv.Ends arch abi prog tbl se [.evExit e] (.exited e)
      exact .uncaught (by show MachEv.Outcome.returned (m7.regs arch.retReg) = _; rw [ret7])
        (by show sr.proc.pendingExit = none; rw [cr.pending]; exact rel.noExit) classNe excE

end BeamcProofs.Sim.F0

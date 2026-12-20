/-
# F0 templates: `tail_fun`

Certificate row `tail_fun_row` (`crates/beamc-core/src/mach_verify/cert.rs`, `TailFunRowOk`):
`Moves; CallRt ApplyFun sp; CmpRI CRET, 0; Jcc Eq -> cold_propagate; FrameExit FRAME (iff FRAME
!= 0); TailJmpInd CRET` with the cold fragment `cold_propagate` of `tail_mfa`: the arguments in
`X(i)`, `A(1) ~ fun`, `A(2) = n` (`ctx` implicit), `TailMfaRowOk`'s continuation.

`CallRt ApplyFun` is the collecting OSBODY row `osBodyRow true true excFields Arity
(.applyFun exportOf) xWritesX0` writing the overflow buffer (`entryOf (.rt .ApplyFun)`,
R-RT-ApplyFun, #1949; the row's step is taken under `XExtraSep` at the call): a local closure of the call's arity returns
its x-entry (the lambda with the closure's module and FunT index) with the arguments and then the
captures in x registers `0..` (`x_regs`, from `xRegs` on the overflow buffer); a wrong arity is `badarity`, a non-closure `badfun` (return `0`, exception
pending); no event (the source's `evFunCall` is internal).

**Lemma** (`tail_fun_top`, at the top level like `tail_mfa_top`): the source calls the closure
(`callFun`). The Mach run reaches the `ApplyFun` call with `CallSiteOk` and the row's `pre`; for
every step the row allows, the call emits no event and
* a local closure of the call's arity: the run leaves the frame and stands at `TailJmpInd CRET`
  with the boot return address and the entry SP, `CRET` the x-entry of a function with the
  closure's module and FunT index, and the arguments then the captures represented in the x
  registers (`xWord`: `x_regs`, then the overflow buffer; what the closure's x-entry reads, `XEntryPost`; the source enters the closure's function on the
  same values, `enterCall`);
* a wrong arity or a non-closure: the run ends through `cold_propagate` with the source's
  exception (`[.evExit e]` / `.exited e`).

**Named premises**: `funcAtZero` (`0` is no x-entry: the layout of `FUNINDEX-OF-IMAGE`'s image,
as `xretNotEntry` for `beamc_xret`), `notLegacy` (the source fun is no `.legacy` one: a legacy fun
only comes from ETF decoding, and a certified program's closures are built only by its own
`MakeFun`, META-LOAD `ValidEntryValue.localFun`; `RowSem.applyFun` has no step for a non-local
fun either), `notExport` (the source fun is no export fun: `RowSem.applyFun`'s export arm goes
through the MFA loop `resolveMfa` (#1829), which is `tail_mfa`'s route, not this template's; it is
no fact of the runtime: an export fun reaches a `TailCallFun` through `erlang:make_fun/3` or a
message, so wiring this row into the dispatch gives the export case a hop of its own instead of
proving `notExport`; B on #1829), `capsFit` (a local closure of the call's arity has at most
`CTX_X_MAX_ARGS` arguments and captures: no `system_limit`, which the source has no step for),
`xSmall` (`abi.xRegs < 2 ^ 32`, decided on a concrete ABI), `FullReprFunctional`, and the closure's function being the
source's (`FUNINDEX-OF-IMAGE`, consumed by the x-entry hop that follows). `ApplyFun`'s admission
(`CERTIFIED_RT_THUNKS`) stays closed (`U-LOAD-CLOSURE-KEY`, `U-RT-FUN-ROWS`).
-/
import BeamcProofs.Sim.F0.TailMfa
import BeamcProofs.Sim.F0.MakeFun

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open MachEv MachRel

variable {W : Type}

/-! ## The source side -/

/-- The source step of a lowered closure tail call: `callFun` on the closure and the arguments. -/
theorem step_tail_fun (runtime : Runtime W) (code : Program) (t : FullMachine.State W)
    {fo : Operand} {args : List Operand}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.callClosure fo args .tail)))
    {fv : FullVal} (rf : fo.read t.frame.regs = some fv)
    {vals : List FullVal} (reads : args.mapM (Operand.read t.frame.regs) = some vals) :
    FullSsa.step runtime code t = callFun runtime code.exports code.funs t fv vals .tail := by
  simp only [FullSsa.step, State.currentModule, row, exec, execTerm, rf, reads]

/-- **A raising closure call at the top level ends the instance**: the charge (and `evFunCall`),
then `.exited e`. -/
theorem callFun_raise_top (runtime : Runtime W) (code : Program) (t : FullMachine.State W)
    {fv : FullVal} {vals : List FullVal} {e : Exception}
    (raises : (∀ target caps, fv ≠ .fn target caps) ∧
        e = ⟨.error, .tuple [.atom atomBadfun, fv], .nil⟩ ∨
      ∃ m index arity caps, fv = .fn (.local m index arity) caps ∧ vals.length ≠ arity ∧
        e = ⟨.error, .tuple [.atom atomBadarity, .tuple [fv, vals.foldr FullVal.cons .nil]], .nil⟩)
    (handlers : t.frame.handlers = []) (stack : t.stack = []) :
    ∃ trc, eraseInternalEvents trc = [] ∧
      callFun runtime code.exports code.funs t fv vals .tail = .done (trc ++ [.evExit e]) (.exited e) := by
  obtain ⟨tr, reds, hc, htr⟩ := charge_spec runtime.sliceReds t.process.reds 1
  rcases raises with ⟨notFn, rfl⟩ | ⟨m, index, arity, caps, rfl, ne, rfl⟩
  · refine ⟨tr, htr, ?_⟩
    cases fv with
    | fn target caps => exact absurd rfl (notFn target caps)
    | _ =>
      simp [callFun, State.charge, hc, State.raise, TracedStep.prepend, List.append_assoc]
      rw [unwind.eq_def]
      simp [handlers, stack]
  · refine ⟨tr ++ [.evFunCall (.local m index arity) vals], ?_, ?_⟩
    · simp [eraseInternalEvents] at htr ⊢; exact htr
    · simp [callFun, State.charge, hc, ne, State.raise, TracedStep.prepend, List.append_assoc]
      rw [unwind.eq_def]
      simp [handlers, stack]

/-- A closure `FullRepr` represents is local, a `.legacy` one (an embedded core `Val`) or an
export fun (`HDR_EXPORT`, `FullRepr.exportFun`). -/
theorem FullRepr.fn_cases {h : HeapView} {w : BitVec 64} {k : FunRef} {caps : List FullVal}
    (r : FullRepr h w (.fn k caps)) :
    (∃ m index arity, k = .local m index arity) ∨ (∃ e, k = .legacy e) ∨
      ∃ m f arity, k = .exported m f arity := by
  cases r with
  | legacy hl _ =>
    obtain ⟨old, -, hof⟩ := hl
    cases old <;> simp [FullVal.ofVal] at hof
    first
      | exact .inr (.inl ⟨_, hof.1.symm⟩)
      | exact .inr (.inl ⟨_, hof.1⟩)
  | closure => exact .inl ⟨_, _, _, rfl⟩
  | exportFun => exact .inr (.inr ⟨_, _, _, rfl⟩)

/-! ## The certificate -/

/-- **The certificate of a top-level `TailCallFun fun args` row** resolved through `ApplyFun`,
with its cold fragment `cold_propagate` at `kCold`.

A hand-written Lean mirror of the certificate checker's `tail_fun_row`
(`crates/beamc-core/src/mach_verify/cert.rs`). That the extracted checker accepting implies it is
the open scoreboard row `VERIFY-LINEAR-ROWS`. -/
structure TailFunRowOk (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (g : Nat)
    (fc : FuncCert) (pc : Nat) (fn : ssa.ValId) (args : List ssa.ValId) : Prop where
  ops : ∃ (ops : List mach.MachOp) (k : Nat) (moves : List mach.MachOp) (spt : Std.U32)
      (cret : Std.U8) (cmp : Std.I32) (cold : Std.U32) (kCold kTail a1 a2 : Nat)
      (cm : List mach.MachOp) (kRet : Nat),
    prog.funcs[g]? = some ops ∧ fc.opAt pc = some k ∧
    (∀ i (h : i < moves.length), ops[k + i]? = some moves[i]) ∧
    (∀ op ∈ moves, MoveOk arch abi prog g op) ∧
    ops[k + moves.length]? = some (.CallRt .ApplyFun spt) ∧
    ops[k + moves.length + 1]? = some (.CmpRI cret cmp) ∧ cmp.bv.signExtend 64 = 0 ∧
    IsGpr cret ∧ cret.val = arch.retReg ∧
    ops[k + moves.length + 2]? = some (.Jcc .Eq cold) ∧ LabelAt ops cold kCold ∧
    ExitOps prog g ops (k + moves.length + 3) kTail ∧ ops[kTail]? = some (.TailJmpInd cret) ∧
    arch.cArgs[1]? = some a1 ∧ arch.cArgs[2]? = some a2 ∧
    (∃ l, fc.loc pc fn = some l ∧ movesSrc arch moves (.reg a1) = Src.ofVLoc l) ∧
    movesSrc arch moves (.reg a2) = .imm (BitVec.ofNat 64 args.length) ∧
    (∀ i a, args[i]? = some a → i < abi.xRegs ∧ SsaSym.TyIs fc.fn a .Term ∧
      ∃ l, fc.loc pc a = some l ∧ movesSrc arch moves (.ctxw (xOff abi i)) = Src.ofVLoc l) ∧
    (∀ i (h : i < cm.length), ops[kCold + 1 + i]? = some cm[i]) ∧
    (∀ op ∈ cm, MoveOk arch abi prog g op) ∧
    movesSrc arch cm (.reg arch.retReg) = .imm theNonValue ∧
    ExitOps prog g ops (kCold + 1 + cm.length) kRet ∧ ops[kRet]? = some .Ret ∧
    CallCert arch prog tbl g (k + moves.length) (.rt .ApplyFun)
  fnTerm : SsaSym.TyIs fc.fn fn .Term
  argsLe : args.length ≤ abi.xRegs
  roots : RootsInFrame arch prog g
  raFrame : ∀ r, arch.raReg = some r → prog.frameSize g ≠ 0

/-- **Where a resolved closure tail call stands**: at `TailJmpInd CRET` with the frame left (the
boot return address, the entry SP), `CRET` the x-entry of a function `f` of the closure's module
and FunT index, and the arguments then the captures in the x registers (`xWord`). -/
def TailFunAt (arch : Arch) (abi : Abi) (prog : Prog) (bootSp : BitVec 64) (s0 se : MachEv.State W)
    (m index : Nat) (vals caps : List FullVal) : Prop :=
  ∃ cret : Std.U8, cret.val = arch.retReg ∧
    prog.opAt se.func se.m.pc = some (.TailJmpInd cret) ∧ se.frames = [] ∧
    raOf arch se.m = prog.entryRet ∧ se.m.regs arch.spReg = entrySpAt s0 bootSp 0 ∧
    ∃ f, prog.modAtom f = m ∧ prog.funIndexAt f = some index ∧
      prog.funcAt (se.m.regs arch.retReg) = some f ∧
      ArgsRepr (heapView arch prog se)
        ((List.range (vals.length + caps.length)).map (fun i => xWord abi se i))
        (vals ++ caps)

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- **`tail_fun`, top level.** The source calls the closure (`callFun`). The Mach state runs the
moves to the `ApplyFun` call, where `CallSiteOk` and the row's `pre` hold; for every step the row
allows, the call emits no event and the run reaches `TailFunAt` (a local closure of the call's
arity) or ends with the source's exception (`badarity`, `badfun`). -/
theorem tail_fun_top (runtime : Runtime W) (code : Program)
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (functional : FullReprFunctional) (xSmall : abi.xRegs < 2 ^ 32)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert bootSp s t)
    (parity : prog.frameSize s.func = 0 ∨ (prog.frameSize s.func + arch.raPush) % 16 = 0)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = [])
    (funcAtZero : prog.funcAt 0 = none)
    {fn : ssa.ValId} {args : List ssa.ValId} {fv : FullVal}
    (notLegacy : ∀ e caps, fv ≠ .fn (.legacy e) caps)
    (notExport : ∀ m f arity caps, fv ≠ .fn (.exported m f arity) caps)
    (ok : TailFunRowOk arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s.func fc
      t.frame.point.pc fn args)
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.callClosure (operand fc.entry fn) (args.map (operand fc.entry)) .tail)))
    (rf : (operand fc.entry fn).read t.frame.regs = some fv)
    {vals : List FullVal}
    (reads : (args.map (operand fc.entry)).mapM (Operand.read t.frame.regs) = some vals)
    (capsFit : ∀ m index arity caps, fv = .fn (.local m index arity) caps → arity = vals.length →
      vals.length + caps.length ≤ abi.xMax) :
    let tbl := abiTable (W := W) arch thunkOf unpack exportOf
    FullSsa.step runtime code t = callFun runtime code.exports code.funs t fv vals .tail ∧
    ∃ sc, Run arch abi prog tbl runtime s [] sc ∧
      tbl.calleeAt prog sc.func sc.m.pc = some (.rt .ApplyFun) ∧
      CallSiteOk arch abi prog (tbl.row (.rt .ApplyFun)) (.rt .ApplyFun) sc ∧
      ChainHereF arch prog tbl sc ∧
      (tbl.row (.rt .ApplyFun)).sem.pre arch abi prog sc ∧
      ∀ tr sr, XExtraSep abi prog sc →
        RowSat arch abi prog runtime tbl.signals (tbl.row (.rt .ApplyFun)) sc tr sr →
        tr = [] ∧ ∃ se, Run arch abi prog tbl runtime sr [] se ∧
          match (generalizing := false) fv with
          | .fn (.local m index arity) caps =>
            if arity = vals.length then TailFunAt arch abi prog bootSp s se m index vals caps
            else
              let e : Exception := ⟨.error, .tuple [.atom atomBadarity,
                .tuple [fv, vals.foldr FullVal.cons .nil]], .nil⟩
              (∃ trc, eraseInternalEvents trc = [] ∧
                FullSsa.step runtime code t = .done (trc ++ [.evExit e]) (.exited e)) ∧
              MachEv.Ends arch abi prog tbl se [.evExit e] (.exited e)
          | .fn _ _ => False
          | _ =>
            let e : Exception := ⟨.error, .tuple [.atom atomBadfun, fv], .nil⟩
            (∃ trc, eraseInternalEvents trc = [] ∧
              FullSsa.step runtime code t = .done (trc ++ [.evExit e]) (.exited e)) ∧
            MachEv.Ends arch abi prog tbl se [.evExit e] (.exited e) := by
  intro tbl
  have stack : t.stack = [] := by
    have frames := rel.frames
    rw [top] at frames
    cases hst : t.stack with
    | nil => rfl
    | cons c cs => rw [hst] at frames; simp [FramesRel] at frames
  have srcStep := step_tail_fun runtime code t row rf reads
  refine ⟨srcStep, ?_⟩
  obtain ⟨ops, k, moves, spt, cret, cmp, cold, kCold, kTail, a1, a2, cm, kRet, hops, hk, laid,
    movesOk, hcall, hcmp, hcmp0, hcretGpr, hcret, hjcc, hcold, exitOps, htail, ha1, ha2,
    ⟨lf, hlf, hmf⟩, hmn, argLocs, laidCold, cmOk, hcmRet, exitCold, hret, hcc⟩ := ok.ops
  obtain ⟨fc', hfc', hmod, hop, -, vals0, -⟩ := rel.here
  have efc : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  subst fc'
  obtain rfl : k = s.m.pc := Option.some.inj (hk.symm.trans hop)
  have spP : arch.spReg ∈ pinned arch := by simp [pinned]
  have ctxP : arch.ctxReg ∈ pinned arch := by simp [pinned]
  have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
  obtain ⟨m1, run1, pc1, env1, keep1, view1, untouched1, words1⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok moves s rel.running hops laid
      movesOk (machRel_moveEnv rel)
  let sc : MachEv.State W := { s with m := m1 }
  have callAt : prog.opAt s.func m1.pc = some (.CallRt .ApplyFun spt) :=
    opAt_of hops (by rw [pc1]; exact hcall)
  have callee : tbl.calleeAt prog sc.func sc.m.pc = some (.rt .ApplyFun) := by
    show (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt prog s.func m1.pc = _
    simp [AbiTable.calleeAt, callAt]
  have siteOk : CallSiteOk arch abi prog (tbl.row (.rt .ApplyFun)) (.rt .ApplyFun) sc :=
    machRel_callSiteOk rel parity (keep1 _ spP) (keep1 _ ctxP) (by rw [pc1]; exact hcc)
      (by intro fr h; rw [top] at h; cases h) (by have := archOk.raPush_le; omega)
  -- The call's arguments.
  have lenVals : vals.length = args.length := by
    have := (List.mapM_eq_some_iff_forall₂.mp reads).length_eq
    simpa using this.symm
  have nSmall : args.length < 2 ^ 64 := by have := ok.argsLe; omega
  have arg2 : (arch.arg sc.m 2).toNat = vals.length := by
    have w := words1 (.reg a2) trivial (by rw [hmn]; simp)
    rw [hmn] at w
    simp only [Arch.arg, ha2]
    show (srcWord arch m1 (.reg a2)).toNat = _
    rw [w]
    show (BitVec.ofNat 64 args.length).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nSmall, lenVals]
  have fnRep : FullRepr (heapView arch prog sc) (arch.arg sc.m 1) fv := by
    obtain ⟨ty, hty, lane⟩ := vals0 fn fv lf rf hlf
    obtain rfl : ty = .Term :=
      Option.some.inj ((show _ = _ from hty).symm.trans (show _ = _ from ok.fnTerm))
    have w := words1 (.reg a1) trivial (by rw [hmf]; exact ofVLoc_ne_none lf)
    rw [hmf, srcWord_ofVLoc] at w
    simp only [Arch.arg, ha1]
    show FullRepr (heapView arch prog { s with m := m1 }) (srcWord arch m1 (.reg a1)) fv
    rw [w, view1]; exact lane
  have argsRep : ArgsRepr (heapView arch prog sc)
      ((List.range vals.length).map (fun i => xWord abi sc i)) vals := by
    have rel1 := List.mapM_eq_some_iff_forall₂.mp reads
    refine List.forall₂_iff_get.mpr ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.length_map, List.length_range] at h1
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    have hi : i < args.length := by omega
    have ha : args[i]? = some args[i] := List.getElem?_eq_getElem hi
    obtain ⟨hix, hterm, l, hl, hsrc⟩ := argLocs i args[i] ha
    have readI : (operand fc.entry args[i]).read t.frame.regs = some vals[i] := by
      have := (List.forall₂_iff_get.mp rel1).2 i (by simp; omega) h2
      simpa using this
    obtain ⟨ty, hty, lane⟩ := vals0 args[i] vals[i] l readI hl
    obtain rfl : ty = .Term :=
      Option.some.inj ((show _ = _ from hty).symm.trans (show _ = _ from hterm))
    have word : ctxWord abi sc (.xReg i) = vlocWord arch s l := by
      have := words1 (.ctxw (xOff abi i))
        ⟨i, hix, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := abiOk.small (.xReg i) hix; omega)]⟩
        (by rw [hsrc]; exact ofVLoc_ne_none l)
      rw [hsrc, srcWord_ofVLoc] at this
      show m1.mem.read64 _ = _
      rw [← this]
      show _ = m1.mem.read64 (m1.regs arch.ctxReg + _)
      rw [keep1 _ ctxP, rel.ctx.1]
    rw [xWord_lt hix, word]
    show FullRepr (heapView arch prog { s with m := m1 }) _ _
    rw [view1]; exact lane
  have pre : (tbl.row (.rt .ApplyFun)).sem.pre arch abi prog sc := by
    show RowSem.pre arch abi prog (.applyFun exportOf) sc
    refine ⟨fv, vals, fnRep, arg2, Nat.le_trans (by rw [lenVals]; exact ok.argsLe) abi.xRegs_le,
      argsRep, ?_, notLegacy⟩
    -- no export fun (`notExport`)
    exact fun m f arity caps hfv _ => absurd hfv (notExport m f arity caps)
  refine ⟨sc, run1, callee, siteOk, chainHereF_of_rel rel top keep1 untouched1, pre, ?_⟩
  intro tr sr xsep sat
  obtain ⟨cr, w₁, holds, hworld⟩ :=
    osBody_collect_buf (fun _ _ _ _ h => h) xsep (show RowSat arch abi prog runtime tbl.signals
      { osBodyRow true true [.excClass, .excReason, .excTrace] (fun m => (arch.arg m 2).toNat)
          (.applyFun exportOf) xWritesX0 with bufWrites := fun _ => true } sc tr sr
      from sat)
  obtain ⟨fv', vals', fnRep', hlen', -, argsRep', branch⟩ := holds
  obtain rfl : fv = fv' := functional _ _ _ _ fnRep fnRep'
  have lenV' : vals'.length = vals.length := by rw [← hlen', arg2]
  rw [lenV'] at argsRep'
  obtain rfl : vals = vals' := argsRepr_functional functional argsRep argsRep'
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
      refine not_root envC ok.roots top ?_ hi (machRoots_sub h)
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
  have eCmp : MachEvStep arch abi prog tbl runtime sr [] { sr with m := m4 } :=
    MachEvStep.localOp (arch := arch) (abi := abi) (tbl := tbl) (runtime := runtime)
      (s := sr) cr.running (by rw [funcR]; exact hops)
      (MachStep.cmpRI (by rw [pcR]; exact hcmp) hcretGpr) (.of_mem rfl)
  have deCmp : Det arch abi prog tbl runtime sr [] { sr with m := m4 } :=
    step_local' pok (arch := arch) (abi := abi) (tbl := tbl) (runtime := runtime)
      (s := sr) cr.running (by rw [funcR]; exact hops)
      (MachStep.cmpRI (by rw [pcR]; exact hcmp) hcretGpr)
      (wkAt_ops (s := sr) (by rw [funcR]; exact hops) (by rw [pcR]; exact hcmp) (by simp [Quiet]))
  have cond4 : m4.condition .Eq = some (decide (sr.m.regs arch.retReg = 0)) := by
    simp [m4, MState.condition, MState.setFlags, MState.adv, cmpCond, hcmp0, hcret]
  -- A raising resolver: through `cold_propagate` to the end.
  have raiseEnd : ∀ e, sr.m.regs arch.retReg = 0 → ExcOf arch abi prog sr e →
      ∃ se, Run arch abi prog tbl runtime sr [] se ∧
        MachEv.Ends arch abi prog tbl se [.evExit e] (.exited e) := by
    intro e hzero hexc
    have cond : m4.condition .Eq = some true := by rw [cond4, hzero]; simp
    let m5 := (m4.goto kCold).adv
    have eJcc : MachEvStep arch abi prog tbl runtime { sr with m := m4 } []
        { sr with m := m4.goto kCold } :=
      .localOp cr.running (by rw [funcR]; exact hops)
        (.jccTaken (by show ops[sr.m.pc + 1]? = _; rw [pcR]; exact hjcc) cond hcold) (.of_mem rfl)
    have deJcc : Det arch abi prog tbl runtime { sr with m := m4 } []
        { sr with m := m4.goto kCold } :=
      step_local' (s := { sr with m := m4 }) pok cr.running (by rw [funcR]; exact hops)
        (.jccTaken (by show ops[sr.m.pc + 1]? = _; rw [pcR]; exact hjcc) cond hcold)
        (wkAt_ops (s := { sr with m := m4 }) (by rw [funcR]; exact hops)
          (by show ops[sr.m.pc + 1]? = _; rw [pcR]; exact hjcc) (by simp [Quiet]))
    have eLab : MachEvStep arch abi prog tbl runtime { sr with m := m4.goto kCold } []
        { sr with m := m5 } :=
      .localOp cr.running (by rw [funcR]; exact hops) (.label hcold) (.of_mem rfl)
    have deLab : Det arch abi prog tbl runtime { sr with m := m4.goto kCold } []
        { sr with m := m5 } :=
      step_local' (s := { sr with m := m4.goto kCold }) pok cr.running (by rw [funcR]; exact hops)
        (.label hcold) (wkAt_ops (s := { sr with m := m4.goto kCold }) (by rw [funcR]; exact hops)
          hcold (by simp [Quiet]))
    have sepR : Separated arch abi sr := cr.sep (sep_after abiOk rel keep1 untouched1)
    have regs5 : m5.regs = sr.m.regs := rfl
    have envR : MoveEnv arch abi prog { sr with m := m5 } (ctxWord abi sr .heapLimit).toNat := {
      ctx := by show m5.regs _ = _; rw [regs5]; exact ctxR,
      lo := by
        show _ ≤ (m5.regs _).toNat; rw [regs5, spR, cr.stackLo]; exact envS.lo,
      room := by
        show (m5.regs _).toNat + prog.frameSize sr.func ≤ _
        rw [regs5, spR, cr.stackTop, funcR]; exact envS.room,
      heap := by show (m5.regs _).toNat ≤ _; rw [regs5]; exact sepR.1,
      stackYoung := sepR.2.1,
      ctxw := sepR.2.2,
      ent := by
        show sr.entered = true ∨ prog.frameSize sr.func = 0
        rw [cr.entered, funcR]; exact rel.entered }
    have laidCm : ∀ i (h : i < cm.length), ops[m5.pc + i]? = some cm[i] := by
      intro i h; show ops[kCold + 1 + i]? = _; exact laidCold i h
    have hopsR : prog.funcs[sr.func]? = some ops := by rw [funcR]; exact hops
    have cmOkR : ∀ op ∈ cm, MoveOk arch abi prog sr.func op := by rw [funcR]; exact cmOk
    obtain ⟨m6, run6, pc6, -, keep6, view6, untouched6, words6⟩ :=
      moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok cm { sr with m := m5 }
        cr.running hopsR laidCm cmOkR envR
    have pc6' : m6.pc = kCold + 1 + cm.length := by rw [pc6]; rfl
    rw [← pc6'] at exitCold
    have untR : ∀ a, Untouched arch abi prog s a →
        Untouched arch abi prog ({ sr with m := m5 } : MachEv.State W) a := by
      intro a ⟨fits', frame, xs⟩
      refine ⟨fits', ?_, ?_⟩
      · show _ ∨ (m5.regs arch.spReg).toNat + (prog.frameSize sr.func - _) ≤ _
        rw [regs5, spR, funcR]; exact frame
      · intro i hi; simp only [ctxA, cr.ctxAddr]; exact xs i hi
    obtain ⟨m7, run7, pc7, ra7, mem7, -, -, regs7⟩ :=
      exit_frame (tbl := tbl) (runtime := runtime) (m1 := m6) archOk fits rel top sr.proc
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
      ((heapView_eq (arch := arch) (prog := prog) (s := { sr with m := m6 }) (s' := se) rfl heap7
        mem7).trans view6)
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
    · have run := (Run.single eCmp deCmp).trans ((Run.single eJcc deJcc).trans
        ((Run.single eLab deLab).trans (run6.trans
          ((by rw [eta]; exact run7 : Run arch abi prog tbl runtime { sr with m := m6 } [] u7).trans
            (Run.single eRet (step_retTop rel.running
              (opAt_of hops (by show ops[m7.pc]? = _; rw [pc7]; exact hret)) top))))))
      simpa only [List.nil_append] using run
    · exact .uncaught (by show MachEv.Outcome.returned (m7.regs arch.retReg) = _; rw [ret7])
        (by show sr.proc.pendingExit = none; rw [cr.pending]; exact rel.noExit) classNe excE
  have handlers : t.frame.handlers = [] := rel.plain.1
  -- The resolver's branches.
  cases hfv : fv with
  | fn target caps =>
    rw [hfv] at branch
    cases target with
    | «local» m index arity =>
      simp only at branch
      by_cases har : arity = vals.length
      · rw [if_pos har] at branch
        have hfit := capsFit m index arity caps hfv har
        rw [if_neg (Nat.not_lt.mpr hfit)] at branch
        obtain ⟨htr, -, f, hmf, hidx, hentry, xs⟩ := branch
        refine ⟨htr, ?_⟩
        simp only [if_pos har]
        have hnz : sr.m.regs arch.retReg ≠ 0 := by
          intro h0; rw [h0, funcAtZero] at hentry; cases hentry
        have cond : m4.condition .Eq = some false := by
          rw [cond4, decide_eq_false hnz]
        let m5 := m4.adv
        have eJcc : MachEvStep arch abi prog tbl runtime { sr with m := m4 } [] { sr with m := m5 } :=
          .localOp cr.running (by rw [funcR]; exact hops)
            (.jccNot (by show ops[sr.m.pc + 1]? = _; rw [pcR]; exact hjcc) cond) (.of_mem rfl)
        have deJcc : Det arch abi prog tbl runtime { sr with m := m4 } [] { sr with m := m5 } :=
          step_local' (s := { sr with m := m4 }) pok cr.running (by rw [funcR]; exact hops)
            (.jccNot (by show ops[sr.m.pc + 1]? = _; rw [pcR]; exact hjcc) cond)
            (wkAt_ops (s := { sr with m := m4 }) (by rw [funcR]; exact hops)
              (by show ops[sr.m.pc + 1]? = _; rw [pcR]; exact hjcc) (by simp [Quiet]))
        have pc5 : m5.pc = s.m.pc + moves.length + 3 := by
          show sr.m.pc + 1 + 1 = _; rw [pcR]
        rw [← pc5] at exitOps
        obtain ⟨m6, run6, pc6, ra6, mem6, -, sp6, regs6⟩ :=
          exit_frame (tbl := tbl) (runtime := runtime) (m1 := m5) archOk fits rel top sr.proc
            (by show sr.m.regs arch.spReg = _; exact spR)
            (fun r hr hf => absurd hf (ok.raFrame r hr)) parity raWord hops exitOps
        have ret6 : m6.regs arch.retReg = sr.m.regs arch.retReg :=
          regs6 _ archOk.ret_sp archOk.ret_csr (notLr_of archOk retNotRa)
        have heap6 : m6.regs arch.heapReg = sr.m.regs arch.heapReg :=
          regs6 _ archOk.heap_sp archOk.heap_csr (notLr_of archOk heapNotRa)
        let u6 : MachEv.State W := { s with m := m6, proc := sr.proc }
        have viewE : heapView arch prog u6 = heapView arch prog sr := heapView_eq rfl heap6 mem6
        have hm : u6.m.mem = sr.m.mem := by show m6.mem = _; rw [mem6]; rfl
        -- the x registers, `ctx.x_regs` and the overflow buffer, are memory words
        have xE : ∀ i, xWord abi u6 i = xWord abi sr i := by
          intro i
          show (if i < abi.xRegs then u6.m.mem.read64 _ else
              u6.m.mem.read64 (u6.m.mem.read64 _ + _)) = _
          rw [hm]; rfl
        refine ⟨u6, ?_, ?_⟩
        · have run := (Run.single eCmp deCmp).trans ((Run.single eJcc deJcc).trans
            (by rw [eta]; exact run6 : Run arch abi prog tbl runtime { sr with m := m5 } [] u6))
          simpa only [List.nil_append] using run
        · refine ⟨cret, hcret, opAt_of hops (by show ops[m6.pc]? = _; rw [pc6]; exact htail), top,
            ra6, sp6, f, hmf, hidx, by show prog.funcAt (m6.regs arch.retReg) = _; rw [ret6]; exact hentry, ?_⟩
          rw [viewE]
          simp only [xE]
          exact xs
      · rw [if_neg har] at branch
        obtain ⟨htr, -, hzero, hexc⟩ := branch
        obtain ⟨se, runE, ends⟩ := raiseEnd _ hzero hexc
        refine ⟨htr, se, runE, ?_⟩
        simp only [if_neg har]
        refine ⟨?_, ends⟩
        rw [srcStep, hfv]
        exact callFun_raise_top runtime code t
          (.inr ⟨m, index, arity, caps, rfl, Ne.symm har, rfl⟩) handlers stack
    | exported m f arity => exact absurd hfv (notExport m f arity caps)
    | legacy e => exact absurd hfv (notLegacy e caps)
  | _ =>
    rw [hfv] at branch
    obtain ⟨htr, -, hzero, hexc⟩ := branch
    obtain ⟨se, runE, ends⟩ := raiseEnd _ hzero hexc
    refine ⟨htr, se, runE, ?_, ends⟩
    rw [srcStep, hfv]
    exact callFun_raise_top runtime code t (.inl ⟨(fun _ _ h => by cases h), rfl⟩) handlers stack

end BeamcProofs.Sim.F0

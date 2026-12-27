/-
# F0 templates: `tail_fun`

Certificate row `tail_fun_row` (`crates/beamc-core/src/mach_verify/cert.rs`, `TailFunRowOk`):
`Moves; CallRt ApplyFun sp; CmpRI CRET, 0; Jcc Eq -> cold_propagate; FrameExit FRAME (iff FRAME
!= 0); TailJmpInd CRET` with the cold fragment `cold_propagate` of `tail_mfa`: the arguments in
`X(i)`, `A(1) ~ fun`, `A(2) = n` (`ctx` implicit), `TailMfaRowOk`'s continuation.

`CallRt ApplyFun` is the collecting OSBODY row `osBodyRow true true excFields Arity
(.applyFun exportOf) xWritesX0` writing the overflow buffer (`entryOf (.rt .ApplyFun)`,
R-RT-ApplyFun, #1949; the row's step is taken under `XExtraSep` at the call): a local closure of
the call's arity returns its x-entry (the lambda with the closure's module and FunT index) with
the arguments and then the captures in x registers `0..` (`x_regs`, from `xRegs` on the overflow
buffer); an export fun of the call's arity goes through the MFA loop (`resolveMfa`, #1829): an
admitted builtin runs there (its trace, then `beamc_xret` or `0` with the exception), else the
export's x-entry is returned with the arguments kept, else `undef`; a wrong arity is `badarity`, a
non-closure `badfun` (return `0`, exception pending).

**Lemma** (`tail_fun_top`, at the top level like `tail_mfa_top`): the source calls the closure
(`callFun`). The Mach run reaches the `ApplyFun` call with `CallSiteOk` and the row's `pre`; for
every step the row allows:
* a local closure of the call's arity: no event; the run leaves the frame and stands at
  `TailJmpInd CRET` with the boot return address and the entry SP, `CRET` the x-entry of a
  function with the closure's module and FunT index, and the arguments then the captures
  represented in the x registers (`TailFunAt`; `xWord`: `x_regs`, then the overflow buffer; what
  the closure's x-entry reads, `XEntryPost`; the source enters the closure's function on the same
  values, `enterCall`);
* an export fun `m:f/n` of the call's arity, by the resolver's arm:
  - an admitted builtin (`F0Builtin`, or `F0ArgBuiltin` on arguments a row admits): the call emits the builtin's trace (the source's: the same
    request, on a world a few fetches ahead, `FETCH-LOCAL`) and the run ends with its result, `[.evReturn v]` through
    `beamc_xret` or `[.evExit e]` through `cold_propagate`; the source, at a builtin export, ends
    the same way (`tail_mfa_top`'s shape);
  - an export's x-entry: no event; the run stands at `TailJmpInd CRET` with `CRET` that x-entry
    and the arguments kept in the x registers (`TailExportAt`); the source, at a function export
    `pc`, enters `m` at `pc` on the same values. That the image's entry is the source's function
    is APPLY-CALLEE-AGREE's (`Top/ExportsAgree.lean`), consumed by the x-entry hop that follows,
    as `FUNINDEX-OF-IMAGE` is for a local closure;
  - neither: no event; the run ends with `undef`, as the source does at an undefined name;
* a wrong arity or a non-closure: no event; the run ends through `cold_propagate` with the
  source's exception (`[.evExit e]` / `.exited e`).

**Named premises**: `funcAtZero` (`0` is no x-entry: the layout of `FUNINDEX-OF-IMAGE`'s image,
as `xretNotEntry` for `beamc_xret`), `exportEntry` (an export's entry is a function's x-entry,
`MachEvInst.exportEntry`), `xretNe` and `modAgree` (as for `tail_mfa_top`), `notLegacy` (the
source fun is no `.legacy` one: a legacy fun only comes from ETF decoding, and a certified
program's closures are built only by its own `MakeFun`, META-LOAD `ValidEntryValue.localFun`;
`RowSem.applyFun` has no step for a non-local fun either), `notApplyFun` (an export fun of the
call's arity is no `erlang:apply/2,3`: `resolveMfa` has no successor for those names, which
beamrt unwraps before any lookup; this is APPLY-VIA-CALLFUN-MACH's (a), owner L1, whose
derivation closes it), `ApplyNamesAgree` (the runtime's `erlang:apply/2,3` names are the
program's: `General.applyNamesAgree_of_table`), `capsFit` (a local closure of the call's arity has
at most `CTX_X_MAX_ARGS` arguments and captures: no `system_limit`, which the source has no step
for), `argLocal` (`FETCH-LOCAL` for the calls an argument row
admits, `F0ArgFetchLocal`; probe F1 on `ARG_ADMITTED`), `xSmall` (`abi.xRegs < 2 ^ 32`, decided on a concrete ABI), `FullReprFunctional`, and the
closure's function being the source's (`FUNINDEX-OF-IMAGE`, consumed by the x-entry hop that
follows). `ApplyFun` is not admitted (`CERTIFIED_RT_THUNKS`; the closure identity gate is
`Top/ClosureKeyUnique.lean`, `U-RT-FUN-ROWS` is open).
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

/-- **`FETCH-LOCAL` for the calls an argument row admits** (`F0ArgCall`; `Runtime.FetchLocal` is stated
by name, and says nothing of `process_flag/2`, admitted on some arguments only): such a call by the process
`pid` answers the same whether or not `pid`'s inbound queue was drained before it. Trusted with
`R-RT-FETCH-LOCAL`; machev-probe F1 holds every `ARG_ADMITTED` call to no fetch inside. -/
def F0ArgFetchLocal (prog : MachEv.Prog) (runtime : Runtime W) : Prop :=
  ∀ pid w w' msgs callerMod modAtom funAtom args,
    F0ArgCall prog.atomName pid (prog.atomName modAtom) (prog.atomName funAtom) args →
    runtime.Fetches pid w msgs none w' →
    (runtime.bifStep w' callerMod modAtom funAtom args).1 =
      (runtime.bifStep w callerMod modAtom funAtom args).1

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
      (∃ m index arity caps, fv = .fn (.local m index arity) caps ∧ vals.length ≠ arity ∧
        e = ⟨.error, .tuple [.atom atomBadarity, .tuple [fv, vals.foldr FullVal.cons .nil]], .nil⟩) ∨
      ∃ m f arity caps, fv = .fn (.exported m f arity) caps ∧ vals.length ≠ arity ∧
        e = ⟨.error, .tuple [.atom atomBadarity, .tuple [fv, vals.foldr FullVal.cons .nil]], .nil⟩)
    (handlers : t.frame.handlers = []) (stack : t.stack = []) :
    ∃ trc, eraseInternalEvents trc = [] ∧
      callFun runtime code.exports code.funs t fv vals .tail = .done (trc ++ [.evExit e]) (.exited e) := by
  obtain ⟨tr, reds, hc, htr⟩ := charge_spec runtime.sliceReds t.process.reds 1
  rcases raises with ⟨notFn, rfl⟩ | ⟨m, index, arity, caps, rfl, ne, rfl⟩ |
      ⟨m, f, arity, caps, rfl, ne, rfl⟩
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
  · refine ⟨tr ++ [.evFunCall (.exported m f arity) vals], ?_, ?_⟩
    · simp [eraseInternalEvents] at htr ⊢; exact htr
    · simp [callFun, State.charge, hc, ne, State.raise, TracedStep.prepend, List.append_assoc]
      rw [unwind.eq_def]
      simp [handlers, stack]

/-- **An export-fun call of the right arity at the top level** (`callFun`'s export arm with
`isApply = false`): the charge and `evFunCall`, then the source export table at `m:f/n`
(`invokeResolved`): a builtin ends the instance with its result, an undefined name with `undef`,
and a function is entered with the arguments. -/
theorem callFun_export_top (runtime : Runtime W) (code : Program) (t : FullMachine.State W)
    {m f : Nat} {caps vals : List FullVal}
    (notApply : runtime.isApply m f vals.length = false)
    (handlers : t.frame.handlers = []) (stack : t.stack = []) :
    ∃ trc, eraseInternalEvents trc = [] ∧
      (code.exports m f vals.length = .builtin →
        let result := runtime.bifCall t.process t.frame.point.modAtom m f vals
        callFun runtime code.exports code.funs t (.fn (.exported m f vals.length) caps) vals .tail =
          match result.1 with
          | .returned v => .done (trc ++ result.2.2 ++ [.evReturn v]) (.returned v)
          | .raised e => .done (trc ++ result.2.2 ++ [.evExit e]) (.exited e)) ∧
      (code.exports m f vals.length = .undefined →
        callFun runtime code.exports code.funs t (.fn (.exported m f vals.length) caps) vals .tail =
          .done (trc ++ [.evExit ⟨.error, .atom atomUndef, .nil⟩])
            (.exited ⟨.error, .atom atomUndef, .nil⟩)) ∧
      (∀ pc, code.exports m f vals.length = .function pc →
        callFun runtime code.exports code.funs t (.fn (.exported m f vals.length) caps) vals .tail =
          (enterCall (t.charge runtime 1).2 ⟨m, pc⟩ vals .tail).prepend trc) := by
  obtain ⟨tr, reds, hc, htr⟩ := charge_spec runtime.sliceReds t.process.reds 1
  refine ⟨tr ++ [.evFunCall (.exported m f vals.length) vals], ?_, ?_, ?_, ?_⟩
  · simp [eraseInternalEvents] at htr ⊢; exact htr
  · intro builtin result
    simp only [callFun, State.charge, hc, if_pos rfl,
      invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, builtin, State.currentModule,
      Runtime.callBif_bifStep, Runtime.bifCall_with_reds]
    cases hb : runtime.bifCall t.process t.frame.point.modAtom m f vals with
    | mk outcome rest =>
      obtain ⟨w, bt⟩ := rest
      have hres : result = (outcome, w, bt) := hb
      rw [hres]
      cases outcome with
      | returned v =>
        simp [returnCall, returnValue, returnValues, stack, TracedStep.prepend, List.append_assoc]
      | raised e =>
        simp [State.raise, TracedStep.prepend, List.append_assoc]
        rw [unwind.eq_def]
        simp [handlers, stack]
  · intro undefined
    simp only [callFun, State.charge, hc, if_pos rfl,
      invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, undefined]
    simp [State.raise, TracedStep.prepend, List.append_assoc]
    rw [unwind.eq_def]
    simp [handlers, stack]
  · intro pc function
    simp only [callFun, State.charge, hc, if_pos rfl,
      invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, function]
    simp [enterCall, TracedStep.prepend, List.append_assoc]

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
  | entity _ _ e => cases e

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
    (MovesOk arch abi prog g moves) ∧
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
    (MovesOk arch abi prog g cm) ∧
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

/-- **Where a resolved export-fun tail call stands**: at `TailJmpInd CRET` with the frame left (the
boot return address, the entry SP), `CRET` the export's x-entry `entry` (`exportOf`), and the
arguments in the x registers (`xWord`), as the MFA loop kept them. -/
def TailExportAt (arch : Arch) (abi : Abi) (prog : Prog) (bootSp : BitVec 64)
    (s0 se : MachEv.State W) (entry : BitVec 64) (vals : List FullVal) : Prop :=
  ∃ cret : Std.U8, cret.val = arch.retReg ∧
    prog.opAt se.func se.m.pc = some (.TailJmpInd cret) ∧ se.frames = [] ∧
    raOf arch se.m = prog.entryRet ∧ se.m.regs arch.spReg = entrySpAt s0 bootSp 0 ∧
    se.m.regs arch.retReg = entry ∧
    ArgsRepr (heapView arch prog se) ((List.range vals.length).map (fun i => xWord abi se i)) vals

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- **`tail_fun`, top level.** The source calls the closure (`callFun`). The Mach state runs the
moves to the `ApplyFun` call, where `CallSiteOk` and the row's `pre` hold; for every step the row
allows, the run reaches `TailFunAt` (a local closure of the call's arity), follows the MFA loop's
arm for an export fun of the call's arity (a builtin's result, `TailExportAt`, or `undef`), or ends
with the source's exception (`badarity`, `badfun`). -/
theorem tail_fun_top (runtime : Runtime W) (one : runtime.ArrivalsOk prog.f0Adm)
    (argLocal : F0ArgFetchLocal prog runtime) (code : Program)
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (functional : FullReprFunctional) (xSmall : abi.xRegs < 2 ^ 32)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert runtime bootSp s t)
    (parity : prog.frameSize s.func = 0 ∨ (prog.frameSize s.func + arch.raPush) % 16 = 0)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = [])
    (funcAtZero : prog.funcAt 0 = none)
    (modAgree : prog.modAtom s.func = fc.modAtom) (xretNe : prog.xret ≠ 0)
    (exportEntry : ∀ m f a w, exportOf m f a = some w → ∃ g, prog.funcAt w = some g)
    (applyNames : ApplyNamesAgree runtime prog)
    {fn : ssa.ValId} {args : List ssa.ValId} {fv : FullVal}
    (notLegacy : ∀ e caps, fv ≠ .fn (.legacy e) caps)
    (ok : TailFunRowOk arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s.func fc
      t.frame.point.pc fn args)
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.callClosure (operand fc.entry fn) (args.map (operand fc.entry)) .tail)))
    (rf : (operand fc.entry fn).read t.frame.regs = some fv)
    {vals : List FullVal}
    (reads : (args.map (operand fc.entry)).mapM (Operand.read t.frame.regs) = some vals)
    (capsFit : ∀ m index arity caps, fv = .fn (.local m index arity) caps → arity = vals.length →
      vals.length + caps.length ≤ abi.xMax)
    (notApplyFun : ∀ m f caps, fv = .fn (.exported m f vals.length) caps →
      ¬ (prog.atomName m = "erlang" ∧ prog.atomName f = "apply" ∧
        (vals.length = 2 ∨ vals.length = 3))) :
    let tbl := abiTable (W := W) arch thunkOf unpack exportOf
    FullSsa.step runtime code t = callFun runtime code.exports code.funs t fv vals .tail ∧
    ∃ sc, Run arch abi prog tbl runtime s [] sc ∧
      tbl.calleeAt prog sc.func sc.m.pc = some (.rt .ApplyFun) ∧
      CallSiteOk arch abi prog (tbl.row (.rt .ApplyFun)) (.rt .ApplyFun) sc ∧
      ChainHereF arch prog tbl sc ∧
      (tbl.row (.rt .ApplyFun)).sem.pre arch abi prog sc ∧
      ∀ tr sr, XExtraSep abi prog sc →
        RowSat arch abi prog runtime tbl.signals (tbl.row (.rt .ApplyFun)) sc tr sr →
        ∃ se, Run arch abi prog tbl runtime sr [] se ∧
          match (generalizing := false) fv with
          | .fn (.local m index arity) caps =>
            tr = [] ∧
            if arity = vals.length then TailFunAt arch abi prog bootSp s se m index vals caps
            else
              let e : Exception := ⟨.error, .tuple [.atom atomBadarity,
                .tuple [fv, vals.foldr FullVal.cons .nil]], .nil⟩
              (∃ trc, eraseInternalEvents trc = [] ∧
                FullSsa.step runtime code t = .done (trc ++ [.evExit e]) (.exited e)) ∧
              MachEv.Ends arch abi prog tbl se [.evExit e] (.exited e)
          | .fn (.exported m f arity) _ =>
            if arity = vals.length then
              -- an admitted builtin: the resolver runs it (its trace at the call), then the end
              (F0Builtin (prog.atomName m) (prog.atomName f) arity ∨
                  F0ArgBuiltin (prog.atomName m) (prog.atomName f) arity →
                let result := runtime.bifCall t.process t.frame.point.modAtom m f vals
                tr = result.2.2 ∧
                (code.exports m f vals.length = .builtin → ∃ trc, eraseInternalEvents trc = [] ∧
                  FullSsa.step runtime code t =
                    match result.1 with
                    | .returned v => .done (trc ++ result.2.2 ++ [.evReturn v]) (.returned v)
                    | .raised e => .done (trc ++ result.2.2 ++ [.evExit e]) (.exited e)) ∧
                match result.1 with
                | .returned v => MachEv.Ends arch abi prog tbl se [.evReturn v] (.returned v)
                | .raised e => MachEv.Ends arch abi prog tbl se [.evExit e] (.exited e)) ∧
              (¬ (F0Builtin (prog.atomName m) (prog.atomName f) arity ∨
                  F0ArgBuiltin (prog.atomName m) (prog.atomName f) arity) → tr = [] ∧
                match exportOf m f arity with
                -- the export's x-entry, the arguments kept (APPLY-CALLEE-AGREE ties it to the
                -- source's export, consumed by the x-entry hop that follows)
                | some entry => TailExportAt arch abi prog bootSp s se entry vals ∧
                  ∀ pc, code.exports m f vals.length = .function pc →
                    ∃ trc, eraseInternalEvents trc = [] ∧
                      FullSsa.step runtime code t =
                        (enterCall (t.charge runtime 1).2 ⟨m, pc⟩ vals .tail).prepend trc
                | none =>
                  let e : Exception := ⟨.error, .atom atomUndef, .nil⟩
                  (code.exports m f vals.length = .undefined → ∃ trc,
                    eraseInternalEvents trc = [] ∧
                    FullSsa.step runtime code t = .done (trc ++ [.evExit e]) (.exited e)) ∧
                  MachEv.Ends arch abi prog tbl se [.evExit e] (.exited e))
            else
              let e : Exception := ⟨.error, .tuple [.atom atomBadarity,
                .tuple [fv, vals.foldr FullVal.cons .nil]], .nil⟩
              tr = [] ∧ (∃ trc, eraseInternalEvents trc = [] ∧
                FullSsa.step runtime code t = .done (trc ++ [.evExit e]) (.exited e)) ∧
              MachEv.Ends arch abi prog tbl se [.evExit e] (.exited e)
          | .fn _ _ => False
          | _ =>
            let e : Exception := ⟨.error, .tuple [.atom atomBadfun, fv], .nil⟩
            tr = [] ∧ (∃ trc, eraseInternalEvents trc = [] ∧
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
    -- an export fun of the call's arity: no `erlang:apply/2,3` (`notApplyFun`), and the
    -- arguments are values
    intro m f arity caps hfv har
    subst har
    exact ⟨notApplyFun m f caps hfv, fun _ => ⟨vals, argsRep⟩⟩
  refine ⟨sc, run1, callee, siteOk, chainHereF_of_rel rel top keep1 untouched1, pre, ?_⟩
  intro tr sr xsep sat
  obtain ⟨cr, w₁, holds, hworld⟩ :=
    osBody_collect_buf rfl (by simp) xsep (show RowSat arch abi prog runtime tbl.signals
      { osBodyRow true true [.excClass, .excReason, .excTrace] (fun m => (arch.arg m 2).toNat)
          (.applyFun exportOf) xWritesX0 with bufWrites := fun _ => true } sc tr sr
      from sat) rel.noExit
  obtain ⟨fv', vals', fnRep', hlen', -, argsRep', branch⟩ := holds
  obtain rfl : fv = fv' := functional _ _ _ _ fnRep fnRep'
  have lenV' : vals'.length = vals.length := by rw [← hlen', arg2]
  rw [lenV'] at argsRep'
  obtain rfl : vals = vals' := argsRepr_functional functional argsRep argsRep'
  -- Common facts after the call.
  have envS := machRel_moveEnv rel
  have envC : MoveEnv arch abi prog sc (ctxWord abi s .heapLimit).toNat :=
    envS.with (keep1 _ spP) (keep1 _ ctxP) (keep1 _ heapP)
      (untouched1 _ (untouched_ctx abiOk envS (fun _ h => by cases h)))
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
    have xpR : XExtraPlaced abi sr := cr.xplace (xplace_after abiOk rel untouched1)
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
      ctxw := sepR.2.2.1,
      ent := by
        show sr.entered = true ∨ prog.frameSize sr.func = 0
        rw [cr.entered, funcR]; exact rel.entered,
      xpin := xpR.1,
      xctx := xpR.2.2,
      xyoung := xpR.2.1 }
    have laidCm : ∀ i (h : i < cm.length), ops[m5.pc + i]? = some cm[i] := by
      intro i h; show ops[kCold + 1 + i]? = _; exact laidCold i h
    have hopsR : prog.funcs[sr.func]? = some ops := by rw [funcR]; exact hops
    have cmOkR : MovesOk arch abi prog sr.func cm := by rw [funcR]; exact cmOk
    obtain ⟨m6, run6, pc6, -, keep6, view6, untouched6, words6⟩ :=
      moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok cm { sr with m := m5 }
        cr.running hopsR laidCm cmOkR envR
    have pc6' : m6.pc = kCold + 1 + cm.length := by rw [pc6]; rfl
    rw [← pc6'] at exitCold
    have untR : ∀ a, Untouched arch abi prog s a →
        Untouched arch abi prog ({ sr with m := m5 } : MachEv.State W) a := by
      intro a ⟨fits', frame, xs, xb⟩
      refine ⟨fits', ?_, ?_,
        (show a.toNat + 8 + 8 * xExtraCap abi ≤ sr.stackLo.toNat ∨ sr.stackLo.toNat ≤ a.toNat
          by rw [cr.stackLo]; exact xb)⟩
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
  -- A resolver returning a non-zero code address: past `Jcc`, out of the frame, at `TailJmpInd`.
  have jumpEnd : sr.m.regs arch.retReg ≠ 0 → ∃ m6 : MState,
      Run arch abi prog tbl runtime sr [] { s with m := m6, proc := sr.proc } ∧
      m6.pc = kTail ∧ raOf arch m6 = prog.entryRet ∧ m6.regs arch.spReg = entrySpAt s bootSp 0 ∧
      m6.regs arch.retReg = sr.m.regs arch.retReg ∧
      m6.regs arch.heapReg = sr.m.regs arch.heapReg ∧ m6.mem = sr.m.mem := by
    intro hnz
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
    have exitOps5 := exitOps
    rw [← pc5] at exitOps5
    obtain ⟨m6, run6, pc6, ra6, mem6, -, sp6, regs6⟩ :=
      exit_frame (tbl := tbl) (runtime := runtime) (m1 := m5) archOk fits rel top sr.proc
        (by show sr.m.regs arch.spReg = _; exact spR)
        (fun r hr hf => absurd hf (ok.raFrame r hr)) parity raWord hops exitOps5
    refine ⟨m6, ?_, pc6, ra6, sp6,
      regs6 _ archOk.ret_sp archOk.ret_csr (notLr_of archOk retNotRa),
      regs6 _ archOk.heap_sp archOk.heap_csr (notLr_of archOk heapNotRa),
      by rw [mem6]; rfl⟩
    have run := (Run.single eCmp deCmp).trans ((Run.single eJcc deJcc).trans
      (by rw [eta]; exact run6 : Run arch abi prog tbl runtime { sr with m := m5 } []
        { s with m := m6, proc := sr.proc }))
    simpa only [List.nil_append] using run
  -- The x registers, `ctx.x_regs` and the overflow buffer, are memory words.
  have xEq : ∀ (u : MachEv.State W), u.m.mem = sr.m.mem → u.proc = sr.proc →
      ∀ i, xWord abi u i = xWord abi sr i := by
    intro u hm hp i
    show (if i < abi.xRegs then u.m.mem.read64 _ else
        u.m.mem.read64 (u.m.mem.read64 _ + _)) = _
    rw [hm, hp]
    rfl
  have handlers : t.frame.handlers = [] := rel.plain.1
  -- The resolver's branches.
  cases hfv : fv with
  | fn target caps =>
    rw [hfv] at branch
    cases target with
    | «local» m index arity =>
      simp only [resolveLocal] at branch
      by_cases har : arity = vals.length
      · rw [if_pos har] at branch
        have hfit := capsFit m index arity caps hfv har
        rw [if_neg (Nat.not_lt.mpr hfit)] at branch
        obtain ⟨htr, -, f, hmf, hidx, hentry, xs⟩ := branch
        have hnz : sr.m.regs arch.retReg ≠ 0 := by
          intro h0; rw [h0, funcAtZero] at hentry; cases hentry
        obtain ⟨m6, run6, pc6, ra6, sp6, ret6, heap6, mem6⟩ := jumpEnd hnz
        let u6 : MachEv.State W := { s with m := m6, proc := sr.proc }
        have viewE : heapView arch prog u6 = heapView arch prog sr := heapView_eq rfl heap6 mem6
        refine ⟨u6, run6, htr, ?_⟩
        simp only [if_pos har]
        refine ⟨cret, hcret, opAt_of hops (by show ops[m6.pc]? = _; rw [pc6]; exact htail), top,
          ra6, sp6, f, hmf, hidx, by show prog.funcAt (m6.regs arch.retReg) = _; rw [ret6]; exact hentry, ?_⟩
        rw [viewE]
        simp only [xEq u6 mem6 rfl]
        exact xs
      · rw [if_neg har] at branch
        obtain ⟨htr, -, hzero, hexc⟩ := branch
        obtain ⟨se, runE, ends⟩ := raiseEnd _ hzero hexc
        refine ⟨se, runE, htr, ?_⟩
        simp only [if_neg har]
        refine ⟨?_, ends⟩
        rw [srcStep, hfv]
        exact callFun_raise_top runtime code t
          (.inr (.inl ⟨m, index, arity, caps, rfl, Ne.symm har, rfl⟩)) handlers stack
    | exported m f arity =>
      simp only at branch
      by_cases har : arity = vals.length
      · rw [if_pos har] at branch
        subst har
        obtain ⟨-, -, br⟩ := branch
        have notApply : runtime.isApply m f vals.length = false := by
          cases h : runtime.isApply m f vals.length with
          | false => rfl
          | true => exact absurd (applyNames _ _ _ h) (notApplyFun m f caps hfv)
        obtain ⟨trc, htrc, srcBif, srcUndef, srcFun⟩ :=
          callFun_export_top (caps := caps) runtime code t notApply handlers stack
        by_cases hb : F0Builtin (prog.atomName m) (prog.atomName f) vals.length ∨
            F0ArgBuiltin (prog.atomName m) (prog.atomName f) vals.length
        · rw [if_pos hb] at br
          obtain ⟨mvals, mout, argsRepr, call, hinv, hres⟩ := br
          obtain rfl : mvals = vals := (argsRepr_functional functional argsRep argsRepr).symm
          have sameCaller : prog.modAtom sc.func = t.frame.point.modAtom := by
            show prog.modAtom s.func = t.frame.point.modAtom
            rw [modAgree, hmod]
          rw [sameCaller] at hinv
          -- The machine calls the BIF on its world, a few fetches ahead of the source's: an
          -- admitted BIF answers the same (`FETCH-LOCAL`), as in `tail_mfa_top`; an argument row's
          -- call by `argLocal`.
          obtain ⟨pending, hfp, -⟩ := rel.ahead
          have eo : (runtime.bifStep s.proc.world t.frame.point.modAtom m f mvals).1 =
              (runtime.bifStep t.process.world t.frame.point.modAtom m f mvals).1 := by
            rcases call with byName | byArgs
            · exact one.fetchLocal s.proc.pid _ _ pending t.frame.point.modAtom m f mvals byName hfp
            · exact argLocal s.proc.pid _ _ pending t.frame.point.modAtom m f mvals byArgs hfp
          let result := runtime.bifCall t.process t.frame.point.modAtom m f mvals
          have reads' := Runtime.bifCall_of_no_ctx (runtime := runtime) (process := t.process)
            (argsRepr_no_ctx argsRepr) t.frame.point.modAtom m f
          have hout : mout = result.1 :=
            ((congrArg Prod.fst hinv).symm.trans eo).trans (congrArg Prod.fst reads').symm
          have htr : tr = result.2.2 :=
            ((congrArg (fun r => r.2.2) hinv).symm.trans (runtime.bifStep_trace_of_outcome eo)).trans
              (congrArg (fun r => r.2.2) reads').symm
          have src : code.exports m f mvals.length = .builtin → ∃ trc, eraseInternalEvents trc = [] ∧
              FullSsa.step runtime code t =
                match result.1 with
                | .returned v => .done (trc ++ result.2.2 ++ [.evReturn v]) (.returned v)
                | .raised e => .done (trc ++ result.2.2 ++ [.evExit e]) (.exited e) :=
            fun builtin => ⟨trc, htrc, by rw [srcStep, hfv]; exact srcBif builtin⟩
          cases hcase : mout with
          | returned v =>
            rw [hcase] at hres
            obtain ⟨hxret, hrepr⟩ := hres
            obtain ⟨m6, run6, pc6, ra6, sp6, ret6, heap6, mem6⟩ :=
              jumpEnd (by rw [hxret]; exact xretNe)
            let u6 : MachEv.State W := { s with m := m6, proc := sr.proc }
            have retC : m6.regs cret.val = prog.xret := by rw [hcret, ret6]; exact hxret
            have tailAt : prog.opAt u6.func m6.pc = some (.TailJmpInd cret) :=
              opAt_of hops (by show ops[m6.pc]? = _; rw [pc6]; exact htail)
            have eX : MachEvStep arch abi prog tbl runtime u6 []
                { u6 with outcome := .returned (ctxWord abi u6 (.xReg 0)) } :=
              .xretTop rel.running tailAt retC top ra6
            have viewE : heapView arch prog
                { u6 with outcome := .returned (ctxWord abi u6 (.xReg 0)) } =
                heapView arch prog sr :=
              heapView_eq rfl heap6 mem6
            have x0 : ctxWord abi u6 (.xReg 0) = ctxWord abi sr (.xReg 0) := by
              show m6.mem.read64 _ = sr.m.mem.read64 _; rw [mem6]
            refine ⟨{ u6 with outcome := .returned (ctxWord abi u6 (.xReg 0)) }, ?_, ?_⟩
            · have run := run6.trans
                (Run.single eX (step_xretTop pok rel.running tailAt retC top))
              simpa only [List.nil_append] using run
            · simp only [if_pos rfl]
              refine ⟨fun _ => ⟨htr, src, ?_⟩, fun nb => absurd hb nb⟩
              rw [← hout, hcase]
              exact .returned rfl (by show sr.proc.pendingExit = none; rw [cr.pending]; exact rel.noExit)
                (by rw [viewE, x0]; exact hrepr)
          | raised e =>
            rw [hcase] at hres
            obtain ⟨hzero, hexc⟩ := hres
            obtain ⟨se, runE, ends⟩ := raiseEnd _ hzero hexc
            refine ⟨se, runE, ?_⟩
            simp only [if_pos rfl]
            refine ⟨fun _ => ⟨htr, src, ?_⟩, fun nb => absurd hb nb⟩
            rw [← hout, hcase]
            exact ends
        · rw [if_neg hb] at br
          cases hx : exportOf m f vals.length with
          | some entry =>
            rw [hx] at br
            obtain ⟨htr, -, hret, keep⟩ := br
            obtain ⟨g, hg⟩ := exportEntry _ _ _ _ hx
            have hnz : sr.m.regs arch.retReg ≠ 0 := by
              intro h0; rw [hret] at h0; rw [h0, funcAtZero] at hg; cases hg
            obtain ⟨m6, run6, pc6, ra6, sp6, ret6, heap6, mem6⟩ := jumpEnd hnz
            let u6 : MachEv.State W := { s with m := m6, proc := sr.proc }
            have viewE : heapView arch prog u6 = heapView arch prog sr := heapView_eq rfl heap6 mem6
            refine ⟨u6, run6, ?_⟩
            simp only [if_pos rfl]
            refine ⟨fun hb' => absurd hb' hb, fun _ => ⟨htr, ?_⟩⟩
            simp only [hx]
            refine ⟨⟨cret, hcret, opAt_of hops (by show ops[m6.pc]? = _; rw [pc6]; exact htail), top,
              ra6, sp6, by show m6.regs arch.retReg = _; rw [ret6]; exact hret, ?_⟩,
              fun pc function => ⟨trc, htrc, by rw [srcStep, hfv]; exact srcFun pc function⟩⟩
            rw [viewE]
            simp only [xEq u6 mem6 rfl]
            refine List.forall₂_iff_get.mpr ⟨by simp, fun i h1 h2 => ?_⟩
            simp only [List.length_map, List.length_range] at h1
            simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
            have before := (List.forall₂_iff_get.mp argsRep).2 i (by simp; omega) h2
            simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at before
            exact keep i h1 _ before
          | none =>
            rw [hx] at br
            obtain ⟨htr, -, hzero, hexc, -⟩ := br
            obtain ⟨se, runE, ends⟩ := raiseEnd _ hzero hexc
            refine ⟨se, runE, ?_⟩
            simp only [if_pos rfl]
            refine ⟨fun hb' => absurd hb' hb, fun _ => ⟨htr, ?_⟩⟩
            simp only [hx]
            exact ⟨fun undefined => ⟨trc, htrc, by rw [srcStep, hfv]; exact srcUndef undefined⟩, ends⟩
      · rw [if_neg har] at branch
        obtain ⟨htr, -, hzero, hexc⟩ := branch
        obtain ⟨se, runE, ends⟩ := raiseEnd _ hzero hexc
        refine ⟨se, runE, ?_⟩
        simp only [if_neg har]
        refine ⟨htr, ?_, ends⟩
        rw [srcStep, hfv]
        exact callFun_raise_top runtime code t
          (.inr (.inr ⟨m, f, arity, caps, rfl, Ne.symm har, rfl⟩)) handlers stack
    | legacy e => exact absurd hfv (notLegacy e caps)
  | _ =>
    rw [hfv] at branch
    obtain ⟨htr, -, hzero, hexc⟩ := branch
    obtain ⟨se, runE, ends⟩ := raiseEnd _ hzero hexc
    refine ⟨se, runE, htr, ?_, ends⟩
    rw [srcStep, hfv]
    exact callFun_raise_top runtime code t (.inl ⟨(fun _ _ h => by cases h), rfl⟩) handlers stack

end BeamcProofs.Sim.F0

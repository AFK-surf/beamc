/-
# F0 templates: `call_bif_direct` (CALLBIF widening, `LOWER-CALLBIF-FAIL`)

Table entry `call_bif_direct: Moves; CallFunc CallBifDirect sp; CmpRI R(0),THE_NON_VALUE;
Jcc Eq -> cold_propagate | L; (R(0) is dst)` (`table.rs`), for `CallBif dst m f args edge` with a
direct-BIF key that the selector does not inline (`sel_call_bif`, `mach/inline_bif.rs`), and
`edge` none (an exception propagates) or a plain fail label (`{f,L}`, `bifFailure`).

The lowered row (`instrExt`, `CoreToFullSsaExt.lean`) is
* (a) `edge = none`: `.control (.callImport m f xs (.keep d))`; at the top level, with `m:f/n` a
  builtin, the source charges a reduction and calls the builtin: `.returned v` writes `d` and
  continues at the next row, `.raised e` ends the run (`State.raise`, no handler, no caller);
* (c) a fail label `L` (`handlerAt f L = none`): `.prim ⟨.callBif m f, xs, [d], some L⟩`; no
  reduction; `.returned v` writes `d` and continues, a failure jumps to `L` with no arguments.

The Mach side is the `.bifDirect` row (`R-RT-CallBifDirect`): a collecting OSBODY row, so a
`Term` value live after the call is represented only at a root of the call's StackMap row
(`CallSafe`, as in `cold_yield`), and the result is `R(0)`: the BIF's value, or `THE_NON_VALUE`
with the exception recorded in `ctx`.

**Draft (CALLBIF, C2):** the certificate (`CallBifRowOk`, the mirror of `cert.rs` `callbif_row`)
and the statement of the row lemma; the proof is the Ready deliverable (12-14 06:00 UTC).
-/
import BeamcProofs.Sim.F0.RedsCold
import BeamcProofs.Sim.F0.TailMfa

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot)
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)
open MachEv MachRel

variable {W : Type}

/-- **The certificate of a `CallBif dst m f args edge` row** through `CallBifDirect`.

A hand-written Lean mirror of `cert.rs` `callbif_row` / `across_ok`: the moves to the call, the
call, the result test and branch; `A(1)` is the direct key of `m:f/n` and `A(2+j)` argument `j`;
every value at the next row other than `dst` (which is `R(0)` there) and, on a fail edge, every
value at `L`'s first row is in a location the call keeps (`CallSafe`, not `R(0)`) that the moves
filled from the value's location here. Without an edge the branch goes to a `cold_propagate`
fragment that returns with `R(0)` still `THE_NON_VALUE`. -/
structure CallBifRowOk (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (g : Nat)
    (fc : FuncCert) (pc : Nat) (key : BitVec 64) (dst : ssa.ValId) (args : List ssa.ValId)
    (edge : Option Nat) : Prop where
  ops : ∃ (ops : List mach.MachOp) (k : Nat) (moves : List mach.MachOp) (thunk sym : Std.U32)
      (r0 : Std.U8) (cmp : Std.I32) (label : Std.U32) (a1 : Nat) (rs : List FLoc),
    prog.funcs[g]? = some ops ∧ fc.opAt pc = some k ∧
    (∀ i (h : i < moves.length), ops[k + i]? = some moves[i]) ∧
    (∀ op ∈ moves, MoveOk arch abi prog g op) ∧
    ops[k + moves.length]? = some (.CallFunc thunk sym) ∧
    tbl.thunkOf thunk.val = some .bifDirect ∧
    ops[k + moves.length + 1]? = some (.CmpRI r0 cmp) ∧ r0.val = arch.retReg ∧
    cmp.bv.signExtend 64 = theNonValue ∧
    ops[k + moves.length + 2]? = some (.Jcc .Eq label) ∧
    fc.opAt (pc + 1) = some (k + moves.length + 3) ∧
    arch.cArgs[1]? = some a1 ∧ movesSrc arch moves (.reg a1) = .imm key ∧
    (∀ j a, args[j]? = some a → SsaSym.TyIs fc.fn a .Term ∧ ∃ aj l, arch.cArgs[2 + j]? = some aj ∧
      fc.loc pc a = some l ∧ movesSrc arch moves (.reg aj) = Src.ofVLoc l) ∧
    SsaSym.TyIs fc.fn dst .Term ∧
    prog.stackRoots g (k + moves.length + 1) = some rs ∧
    CallCert arch prog tbl g (k + moves.length) (.thunk .bifDirect) ∧
    -- the next row
    fc.loc (pc + 1) dst = some (.at (.reg arch.retReg)) ∧
    (∀ id l', id ≠ dst → fc.loc (pc + 1) id = some l' →
      Src.ofVLoc l' ≠ .reg arch.retReg ∧ SrcOk arch abi prog g (Src.ofVLoc l') ∧
      CallSafe arch fc.fn rs id (Src.ofVLoc l') ∧
      ∃ l, fc.loc pc id = some l ∧ movesSrc arch moves (Src.ofVLoc l') = Src.ofVLoc l) ∧
    -- the exception branch
    (match edge with
      | none => ∃ kCold cm kRet, LabelAt ops label kCold ∧
          (∀ i (h : i < cm.length), ops[kCold + 1 + i]? = some cm[i]) ∧
          (∀ op ∈ cm, MoveOk arch abi prog g op) ∧
          (movesSrc arch cm (.reg arch.retReg) = .imm theNonValue ∨
            movesSrc arch cm (.reg arch.retReg) = .reg arch.retReg) ∧
          ExitOps prog g ops (kCold + 1 + cm.length) kRet ∧ ops[kRet]? = some .Ret
      | some tpc => ∃ kL, LabelAt ops label kL ∧ fc.opAt tpc = some (kL + 1) ∧
          ∀ id l', fc.loc tpc id = some l' →
            Src.ofVLoc l' ≠ .reg arch.retReg ∧ SrcOk arch abi prog g (Src.ofVLoc l') ∧
            CallSafe arch fc.fn rs id (Src.ofVLoc l') ∧
            ∃ l, fc.loc pc id = some l ∧ movesSrc arch moves (Src.ofVLoc l') = Src.ofVLoc l)
  roots : RootsInFrame arch prog g
  raFrame : ∀ r, arch.raReg = some r → prog.frameSize g ≠ 0

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-! ## The source side -/

/-- **Shape (c)**, a BIF call with a fail label `tpc`: the call's event, then the result in
`d` at the next row, or the jump to `tpc`. No reduction is charged. -/
theorem step_call_bif_fail (runtime : Runtime W) (code : Program) (t : FullMachine.State W)
    {m f d tpc : Nat} {args : List Operand}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.prim ⟨.callBif m f, args, [d], some tpc⟩))
    {vals : List FullVal} (reads : args.mapM (Operand.read t.frame.regs) = some vals) :
    let r := runtime.callBif t.process t.currentModule m f vals
    FullSsa.step runtime code t =
      match r.1 with
      | .returned v => .next [r.2.2] ({ t with process := r.2.1 }.advance.withRegs
          (t.frame.regs.write d v))
      | .raised _ => (jump runtime { t with process := r.2.1 } tpc).prepend [r.2.2] := by
  intro r
  simp only [FullSsa.step, State.currentModule, row, exec, execPrim, reads, Prim.eval]
  rcases hr : runtime.callBif t.process t.frame.point.modAtom m f vals with ⟨outcome, p, ev⟩
  cases outcome <;> simp_all [r, State.currentModule, bindResults]

/-- **Shape (a)**, a top-level BIF call without an edge: a reduction (erased), the call's event,
then the result in `d` at the next row, or the run ends with the exception. -/
theorem step_call_bif_keep (runtime : Runtime W) (code : Program) (t : FullMachine.State W)
    {m f d : Nat} {args : List Operand}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.callImport m f args (.keep d))))
    {vals : List FullVal} (reads : args.mapM (Operand.read t.frame.regs) = some vals)
    (builtin : code.exports m f vals.length = .builtin)
    (handlers : t.frame.handlers = []) (stack : t.stack = []) :
    ∃ trc reds, eraseRuntimeEvents trc = [] ∧
      let req := BifRequest.at runtime.atoms t.frame.point.modAtom m f vals
      let r := runtime.invokeBif t.process.world req
      FullSsa.step runtime code t =
        match r.1 with
        | .returned v => .next (trc ++ [req.event (.returned v)])
            ({ t with process := { t.process with reds, world := r.2 } }.advance.withRegs
              (t.frame.regs.write d v))
        | .raised e => .done (trc ++ [req.event (.raised e), .evExit e]) (.exited e) := by
  obtain ⟨tr, reds, hc, htr⟩ := charge_spec runtime.sliceReds t.process.reds 1
  refine ⟨tr, reds, htr, ?_⟩
  intro req r
  simp only [FullSsa.step, State.currentModule, row, exec, execTerm, reads, callExt,
    State.charge, hc, invokeExport, builtin, Runtime.callBif]
  cases hb : runtime.invokeBif t.process.world req with
  | mk outcome w =>
    have hreq : BifRequest.at runtime.atoms t.frame.point.modAtom m f vals = req := rfl
    have hr : r = (outcome, w) := hb
    cases outcome with
    | returned v =>
      simp [hreq, hb, hr, returnCall, TracedStep.prepend]
    | raised e =>
      simp [hreq, hb, hr, State.raise, TracedStep.prepend]
      rw [unwind.eq_def]
      simp [handlers, stack]

/-- **`call_bif_direct`, top level** (the statement `call_bif_row` will prove). The source runs the `CallBif` row (shape
(a) `callImport … (.keep d)` with a builtin export, or shape (c) `prim callBif` with a fail label
`tpc`); the Mach state runs the moves to the `CallBifDirect` call, where `CallSiteOk` holds; for
every step the row allows, the call emits the builtin's event and the run continues:
* `.returned v`: to the next row's boundary, where `MachRel` holds with the source's step;
* `.raised e`, shape (a): to an end with `[.evExit e]` through `cold_propagate`;
* `.raised e`, shape (c): to `L`'s boundary, where `MachRel` holds with the source's jump. -/
def CallBifRowGoal (runtime : Runtime W) (code : Program)
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (functional : FullReprFunctional)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert bootSp s t)
    (parity : prog.frameSize s.func = 0 ∨ (prog.frameSize s.func + arch.raPush) % 16 = 0)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = [])
    (modAgree : prog.modAtom s.func = fc.modAtom)
    {key : BitVec 64} {m f : Nat} {dst : ssa.ValId} {args : List ssa.ValId} {edge : Option Nat}
    (keyOf : prog.bifOfKey key.toNat = some (prog.modAtom s.func, m, f) ∨
      prog.bifOfKey key.toNat = some (m, f, args.length))
    (ok : CallBifRowOk arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s.func fc
      t.frame.point.pc key dst args edge)
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (match edge with
        | none => .control (.callImport m f (args.map (operand fc.entry)) (.keep (slot fc.entry dst)))
        | some tpc => .prim ⟨.callBif m f, args.map (operand fc.entry), [slot fc.entry dst], some tpc⟩))
    {vals : List FullVal}
    (reads : (args.map (operand fc.entry)).mapM (Operand.read t.frame.regs) = some vals)
    (builtin : edge = none → code.exports m f vals.length = .builtin) :
    Prop :=
    let tbl := abiTable (W := W) arch thunkOf unpack exportOf
    let req := BifRequest.at runtime.atoms t.frame.point.modAtom m f vals
    let outcome := (runtime.invokeBif t.process.world req).1
    ∃ sc, Run arch abi prog tbl runtime s [] sc ∧
      tbl.calleeAt prog sc.func sc.m.pc = some (.thunk .bifDirect) ∧
      CallSiteOk arch abi prog (tbl.row (.thunk .bifDirect)) (.thunk .bifDirect) sc ∧
      ∀ tr sr, RowSat arch abi prog runtime tbl.signals (tbl.row (.thunk .bifDirect)) sc tr sr →
        tr = [req.event outcome] ∧ ∃ se, Run arch abi prog tbl runtime sr [] se ∧
          match outcome, edge with
          | .raised e, none =>
            (∃ trc, eraseRuntimeEvents trc = [] ∧
              FullSsa.step runtime code t = .done (trc ++ [req.event (.raised e), .evExit e])
                (.exited e)) ∧
            MachEv.Ends arch abi prog tbl se [.evExit e] (.exited e)
          | _, _ => ∃ trs t', FullSsa.step runtime code t = .next trs t' ∧
            eraseRuntimeEvents trs = eraseRuntimeEvents [req.event outcome] ∧
            MachRel arch abi prog cert bootSp se t'

end BeamcProofs.Sim.F0

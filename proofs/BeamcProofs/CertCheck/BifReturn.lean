import BeamcProofs.CertCheck.SameRequest
import BeamcProofs.CertCheck.SrcBarRow
import BeamcProofs.CertCheck.CutInv
import BeamcProofs.Sim.F0.Shared

/-!
# A builtin call that returns, on both sides (BAR-RES-REPR `row`, SRC-RET, SRC-TAIL-LEFT `gone`; LV)

The machine made a builtin call at a paired barrier and it returned (`BifBack`, read off the row by
`bifDirect_back` / `resolve_back`: the word in the result register is not the non-value, or not `0`). The source,
some messages behind (`Ahead`), makes the same request, so it gets the same answer (`Runtime.FetchApart`):

* at a `CallBif` row it lands at the next row with the answer in the destination, which the machine's word
  represents (`callBif_both`: `SrcRet`, and `RetWord.pwVal_at`'s `row` for this value);
* at a `TailCallBif` its next step returns from the function with the answer (`tailBif_both`: `SrcGone`).

Named premises: `same` (the machine's argument words represent the source's arguments, SAME-REQUEST: the paired
barrier's key and `bar_args_ok`), `builtin` (the export table has the builtin the checker admitted) and `notApply`
(`TailBifKey`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.BifReturn

open BeamcCore.CertCheck
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch Abi Prog RowSem heapView ArgsRepr F0BifCall xWord ctxWord resolveMfa
  theNonValue)
open BeamcProofs.CertCheck.SrcBif (Called charge_keeps)
open BeamcProofs.CertCheck.WorldAhead (argsRepr_functional Ahead)
open BeamcProofs.CertCheck.CutWalk (CutCtx SrcRet SrcGone)
open BeamcProofs.RouteB.Cut.Word (SrcAtPos)
open BeamcProofs.SsaSym.Ext (RowsAt step_at safeFrom_next)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot operand blockPc)

variable {World : Type}

/-! ## The machine's side -/

/-- **A row's builtin call returned `v`**: the call it made, with the values of the words `argWord`, and the word
`ret` that represents the answer after it. -/
structure BifBack (arch : Arch) (prog : Prog) (runtime : Runtime World) (s s' : MachEv.State World) (tr : Trace)
    (w₁ : World) (argWord : Nat → BitVec 64) (ret : BitVec 64) (modAtom funAtom arity : Nat) (args : List FullVal)
    (v : FullVal) : Prop where
  len : args.length = arity
  adm : F0BifCall prog s.proc.pid modAtom funAtom args
  repr : ArgsRepr (heapView arch prog s) ((List.range arity).map argWord) args
  step : runtime.bifStep s.proc.world (prog.modAtom s.func) modAtom funAtom args = (.returned v, w₁, tr)
  word : FullRepr (heapView arch prog s') ret v

/-- **`CallBifDirect` came back with a value**: the return register does not hold the non-value. -/
theorem bifDirect_back {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime World}
    {s s' : MachEv.State World} {tr : Trace} {w₁ : World}
    (h : RowSem.holds arch abi prog runtime .bifDirect s tr w₁ s')
    (value : s'.m.regs arch.retReg ≠ theNonValue) :
    ∃ modAtom funAtom arity args v,
      prog.bifOfKey (arch.arg s.m 1).toNat = some (modAtom, funAtom, arity) ∧
      BifBack arch prog runtime s s' tr w₁ (fun i => arch.arg s.m (2 + i)) (s'.m.regs arch.retReg)
        modAtom funAtom arity args v := by
  obtain ⟨modAtom, funAtom, arity, args, outcome, key, -, adm, repr, step, out⟩ := h
  cases outcome with
  | raised e => exact absurd out.1 value
  | returned v =>
    exact ⟨modAtom, funAtom, arity, args, v, key, by simpa using (List.Forall₂.length_eq repr).symm, adm, repr,
      step, out⟩

/-- **The resolver ran a builtin and came back with a value**: it did not return `0`. The answer is in
`x_regs[0]`. -/
theorem resolve_back {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime World}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s s' : MachEv.State World} {tr : Trace} {w₁ : World}
    {modAtom funAtom arity : Nat} (h : resolveMfa arch abi prog runtime exportOf s tr w₁ s' modAtom funAtom arity)
    (adm : F0Builtin (prog.atomName modAtom) (prog.atomName funAtom) arity)
    (value : s'.m.regs arch.retReg ≠ 0) :
    ∃ args v, s'.m.regs arch.retReg = prog.xret ∧
      BifBack arch prog runtime s s' tr w₁ (fun i => xWord abi s i) (ctxWord abi s' (.xReg 0))
        modAtom funAtom arity args v := by
  obtain ⟨-, -, h⟩ := h
  rw [if_pos (Or.inl adm)] at h
  obtain ⟨args, outcome, repr, call, step, out⟩ := h
  cases outcome with
  | raised e => exact absurd out.1 value
  | returned v =>
    exact ⟨args, v, out.1, by simpa using (List.Forall₂.length_eq repr).symm, call, repr, step, out.2⟩

/-- **The source gets the machine's answer**: the same request, from a world some messages behind. -/
theorem BifBack.answer {arch : Arch} {prog : Prog} {runtime : Runtime World} {s s' : MachEv.State World}
    {tr : Trace} {w₁ : World} {argWord : Nat → BitVec 64} {ret : BitVec 64} {modAtom funAtom arity : Nat}
    {args vs : List FullVal} {v : FullVal}
    (b : BifBack arch prog runtime s s' tr w₁ argWord ret modAtom funAtom arity args v)
    {admitted : Nat → Nat → Nat → Prop} {pid : EntityId} (fa : runtime.FetchApart pid admitted)
    (adm : admitted modAtom funAtom arity) {σ : State World} {msgs : List (Bool × FullVal)}
    (behind : runtime.Apart pid admitted σ.process.world msgs s.proc.world)
    (hmod : prog.modAtom s.func = σ.currentModule)
    (same : ArgsRepr (heapView arch prog s) ((List.range arity).map argWord) vs) :
    vs = args ∧ (runtime.bifStep σ.process.world σ.currentModule modAtom funAtom vs).1 = .returned v := by
  obtain rfl := argsRepr_functional b.repr same
  refine ⟨rfl, ?_⟩
  have e := fa.builtin (prog.modAtom s.func) modAtom funAtom args (by rw [b.len]; exact adm) behind
  rw [b.step] at e
  rw [← hmod]
  exact e.symm

/-! ## The source's side -/

/-- **An import call of a builtin that returns `v`**, in any mode. -/
theorem callImport_ret {runtime : Runtime World} {p : Program} {s : State World} {modAtom funAtom : Nat}
    {ops : List Operand} {args : List FullVal} {v : FullVal} (mode : CallMode)
    (reads : ops.mapM (Operand.read s.frame.regs) = some args)
    (notApply : runtime.isApply modAtom funAtom args.length = false)
    (builtin : p.exports modAtom funAtom args.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ args)
    (ret : (runtime.bifStep s.process.world s.currentModule modAtom funAtom args).1 = .returned v) :
    ∃ process tr tr', process.world = (runtime.bifStep s.process.world s.currentModule modAtom funAtom args).2.1 ∧
      process.mailbox = s.process.mailbox ∧ process.pid = s.process.pid ∧
      (tr = (runtime.bifStep s.process.world s.currentModule modAtom funAtom args).2.2 ∧
        eraseInternalEvents tr' = []) ∧
      execTerm runtime p s (.callImport modAtom funAtom ops mode) =
        ((returnCall { s with process } mode v).prepend tr).prepend tr' := by
  obtain ⟨c1, c2, c3, c4⟩ := charge_keeps s runtime 1
  rcases hb : runtime.bifStep s.process.world s.currentModule modAtom funAtom args with ⟨o, w, tb⟩
  rw [hb] at ret
  simp only at ret
  subst ret
  have hcb : runtime.callBif (s.charge runtime 1).2.process s.currentModule modAtom funAtom args =
      (.returned v, { (s.charge runtime 1).2.process with world := w }, tb) := by
    unfold Runtime.callBif
    rw [Runtime.bifCall_of_no_ctx plain, c1, hb]
  refine ⟨{ (s.charge runtime 1).2.process with world := w }, tb, (s.charge runtime 1).1, rfl, c2, c3, ⟨rfl, ?_⟩, ?_⟩
  · simp only [State.charge, Spec.charge]
    split <;> rfl
  simp only [execTerm, reads, callExt, invokeExport, notApply, Bool.false_eq_true, ↓reduceIte, invokeResolved,
    builtin]
  rw [show s.charge runtime 1 = ((s.charge runtime 1).1, (s.charge runtime 1).2) from rfl]
  simp only [show (s.charge runtime 1).2.currentModule = s.currentModule from rfl, hcb]
  rfl

section
variable {X : CutCtx World} {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}

/-- The source's code at a `CallBif` row. -/
theorem step_callBif {σ : State World} (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k) {dst : BeamcCore.Opt.ssa.ValId} {m fn : Std.U32}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (hk : sb.instrs.val[k]? = some (.CallBif dst m fn args none)) :
    FullSsa.step X.runtime X.code σ = execTerm X.runtime X.code σ
      (.callImport m.val fn.val (args.val.map (operand X.entry)) (.keep (slot X.entry dst))) := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  have e : rw' = .control (.callImport m.val fn.val (args.val.map (operand X.entry)) (.keep (slot X.entry dst))) := by
    simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using lowered.symm
  rw [step_at (by rw [md, pc]; exact hcode k rw' hrw), e]
  rfl

/-- The source's code at a `CallApply` row without a handler edge: it has no failure edge at all, its lowering takes
none (`CallVals.step_callDirect`). -/
theorem step_callApply {σ : State World} (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k) {dst m fn : BeamcCore.Opt.ssa.ValId}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail : Option BeamcCore.Opt.ssa.BlockId}
    (hk : sb.instrs.val[k]? = some (.CallApply dst m fn args fail))
    (nc : BeamcProofs.SsaSym.Ext.NoCaughtEdge X.f X.base (.CallApply dst m fn args fail)) :
    fail = none ∧ FullSsa.step X.runtime X.code σ = execTerm X.runtime X.code σ
      (.callApply (operand X.entry m) (operand X.entry fn) (args.val.map (operand X.entry))
        (.keep (slot X.entry dst))) := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  have hf : fail = none := by
    cases fail with
    | none => rfl
    | some e =>
      exfalso
      have nc' : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base e = none := nc
      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge, nc',
        BeamcProofs.Opt.Extracted.CoreToFullSsa.bifFailure] at lowered
  subst hf
  have e : rw' = .control (.callApply (operand X.entry m) (operand X.entry fn) (args.val.map (operand X.entry))
      (.keep (slot X.entry dst))) := by
    simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using lowered.symm
  refine ⟨rfl, ?_⟩
  rw [step_at (by rw [md, pc]; exact hcode k rw' hrw), e]
  rfl

/-- The source's code at a `CallFun` row without a handler edge (`step_callApply` for a fun call). -/
theorem step_callFun {σ : State World} (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k) {dst fn : BeamcCore.Opt.ssa.ValId}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail : Option BeamcCore.Opt.ssa.BlockId}
    (hk : sb.instrs.val[k]? = some (.CallFun dst fn args fail))
    (nc : BeamcProofs.SsaSym.Ext.NoCaughtEdge X.f X.base (.CallFun dst fn args fail)) :
    fail = none ∧ FullSsa.step X.runtime X.code σ = execTerm X.runtime X.code σ
      (.callClosure (operand X.entry fn) (args.val.map (operand X.entry)) (.keep (slot X.entry dst))) := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  have hf : fail = none := by
    cases fail with
    | none => rfl
    | some e =>
      exfalso
      have nc' : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base e = none := nc
      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge, nc',
        BeamcProofs.Opt.Extracted.CoreToFullSsa.bifFailure] at lowered
  subst hf
  have e : rw' = .control (.callClosure (operand X.entry fn) (args.val.map (operand X.entry))
      (.keep (slot X.entry dst))) := by
    simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using lowered.symm
  refine ⟨rfl, ?_⟩
  rw [step_at (by rw [md, pc]; exact hcode k rw' hrw), e]
  rfl

/-- The source's code at a `TailCallBif`. -/
theorem step_tailBif {σ : State World} (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length) {m fn : Std.U32}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (hbif : sb.term = .TailCallBif m fn args) :
    FullSsa.step X.runtime X.code σ = execTerm X.runtime X.code σ
      (.callImport m.val fn.val (args.val.map (operand X.entry)) .tail) := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨hrl, -, back⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw⟩ : ∃ row, rws[sb.instrs.val.length]? = some row := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have lowered : BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt X.f X.base X.entry sb.term X.link
      (blockPc X.f X.base b + sb.instrs.val.length) = some rw' := by
    rcases back _ rw' hrw with ⟨i, hi, -⟩ | ⟨-, htb⟩
    · simp at hi
    · exact htb
  have e : rw' = .control (.callImport m.val fn.val (args.val.map (operand X.entry)) .tail) := by
    rw [hbif] at lowered
    simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.termExt,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.term] using lowered.symm
  rw [step_at (by rw [md, pc]; exact hcode _ rw' hrw), e]
  rfl

/-- The source's code at a `TailCallApply`. -/
theorem step_tailApply {σ : State World} (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length) {m fn : BeamcCore.Opt.ssa.ValId}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (happ : sb.term = .TailCallApply m fn args) :
    FullSsa.step X.runtime X.code σ = execTerm X.runtime X.code σ
      (.callApply (operand X.entry m) (operand X.entry fn) (args.val.map (operand X.entry)) .tail) := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨hrl, -, back⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw⟩ : ∃ row, rws[sb.instrs.val.length]? = some row := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have lowered : BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt X.f X.base X.entry sb.term X.link
      (blockPc X.f X.base b + sb.instrs.val.length) = some rw' := by
    rcases back _ rw' hrw with ⟨i, hi, -⟩ | ⟨-, htb⟩
    · simp at hi
    · exact htb
  have e : rw' = .control (.callApply (operand X.entry m) (operand X.entry fn)
      (args.val.map (operand X.entry)) .tail) := by
    rw [happ] at lowered
    simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.termExt,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.term] using lowered.symm
  rw [step_at (by rw [md, pc]; exact hcode _ rw' hrw), e]
  rfl

/-- The source's code at a `TailCallFun` (`step_tailApply` for a fun call). -/
theorem step_tailFun {σ : State World} (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length) {fn : BeamcCore.Opt.ssa.ValId}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (hfun : sb.term = .TailCallFun fn args) :
    FullSsa.step X.runtime X.code σ = execTerm X.runtime X.code σ
      (.callClosure (operand X.entry fn) (args.val.map (operand X.entry)) .tail) := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨hrl, -, back⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw⟩ : ∃ row, rws[sb.instrs.val.length]? = some row := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have lowered : BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt X.f X.base X.entry sb.term X.link
      (blockPc X.f X.base b + sb.instrs.val.length) = some rw' := by
    rcases back _ rw' hrw with ⟨i, hi, -⟩ | ⟨-, htb⟩
    · simp at hi
    · exact htb
  have e : rw' = .control (.callClosure (operand X.entry fn) (args.val.map (operand X.entry)) .tail) := by
    rw [hfun] at lowered
    simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.termExt,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.term] using lowered.symm
  rw [step_at (by rw [md, pc]; exact hcode _ rw' hrw), e]
  rfl

/-- **`CallBif`, the source's side of a returned call**: it lands at the next row with the answer in the
destination. -/
theorem callBif_lands {σ : State World} (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ) {dst : BeamcCore.Opt.ssa.ValId}
    {m fn : Std.U32} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (hk : sb.instrs.val[k]? = some (.CallBif dst m fn args none)) {vs : List FullVal} {v : FullVal}
    (reads : (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (builtin : X.code.exports m.val fn.val vs.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ vs)
    (ret : (X.runtime.bifStep σ.process.world σ.currentModule m.val fn.val vs).1 = .returned v) :
    ∃ tr σ', FullSsa.step X.runtime X.code σ = .next tr σ' ∧
      SrcRet X.runtime X.code X.entry (.CallBif dst m fn args none) σ σ' ∧
      Called X.runtime σ σ' m.val fn.val vs ∧ σ'.frame.regs (slot X.entry dst) = some v ∧
      eraseInternalEvents tr =
        eraseInternalEvents (X.runtime.bifStep σ.process.world σ.currentModule m.val fn.val vs).2.2 ∧
      σ'.stack = σ.stack ∧ σ'.frame.handlers = σ.frame.handlers ∧
      σ'.frame.caught = σ.frame.caught := by
  obtain ⟨process, tr, tr', w1, w2, w3, ⟨e1, e2⟩, ex⟩ := callImport_ret (p := X.code) (.keep (slot X.entry dst)) reads
    notApply builtin plain ret
  have hs := (step_callBif rows hb md pc hk).trans ex
  have hs' : FullSsa.step X.runtime X.code σ = .next (tr' ++ (tr ++ []))
      (({ σ with process } : State World).advance.withRegs (σ.frame.regs.write (slot X.entry dst) v)) := hs
  refine ⟨_, _, hs', ⟨rfl, rfl, fun h => ?_, fun d hd => ?_, ?_, (by intros; simp), (by intros; simp)⟩, ⟨w1, w2, w3⟩, ?_, ?_, rfl, rfl, rfl⟩
  · simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] at h
  · obtain rfl : dst = d := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
    exact ⟨v, rfl⟩
  · exact safeFrom_next safe (BeamcProofs.Top.resumeStep_next hs')
  · simp [State.withRegs, RegFile.write]
  · rw [List.append_nil, eraseInternalEvents_append, e2, List.nil_append, e1]

/-- **A step that returns `v` from the function after a builtin's call**: to the caller or as the end of the run.
`process` is the source's process after the call in both cases, and the step's events, those of the run's end left out,
are the call's (`tr`). -/
theorem leaves_of_return {σ : State World} {process : Process World} {v : FullVal} {tr tr' : Trace}
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ) (quiet : eraseInternalEvents tr' = [])
    (hs : FullSsa.step X.runtime X.code σ =
      ((returnValue ({ σ with process } : State World) v).prepend tr).prepend tr') :
    SrcGone X σ v ∧
      ((∃ evs σ', FullSsa.step X.runtime X.code σ = .next evs σ' ∧ σ'.process = process ∧
          eraseInternalEvents evs = eraseInternalEvents tr) ∨
        (σ.stack = [] ∧ ∃ evs, FullSsa.step X.runtime X.code σ = .done (evs ++ [.evReturn v]) (.returned v) ∧
          eraseInternalEvents evs = eraseInternalEvents tr)) := by
  cases hr : returnValue ({ σ with process } : State World) v with
  | next t σ' =>
    rw [hr] at hs
    have hn : FullSsa.step X.runtime X.code σ = .next (tr' ++ (tr ++ t)) σ' := hs
    have shape : t = [] ∧ σ'.process = process := by
      unfold returnValue returnValues at hr
      split at hr
      · split at hr <;> cases hr
      · split at hr
        · cases hr; exact ⟨rfl, rfl⟩
        · cases hr
    obtain ⟨rfl, hp⟩ := shape
    exact ⟨.inl ⟨_, { σ with process }, σ', hn, rfl, hr⟩, .inl ⟨_, σ', hn, hp, by
      rw [List.append_nil, eraseInternalEvents_append, quiet, List.nil_append]⟩⟩
  | done t o =>
    rw [hr] at hs
    have hd : FullSsa.step X.runtime X.code σ = .done (tr' ++ (tr ++ t)) o := hs
    have shape : o = .returned v ∧ σ.stack = [] ∧ t = [.evReturn v] := by
      unfold returnValue returnValues at hr
      split at hr
      · rename_i hst
        cases hr; exact ⟨rfl, hst, rfl⟩
      · split at hr <;> cases hr
    obtain ⟨rfl, hst, rfl⟩ := shape
    rw [← List.append_assoc] at hd
    exact ⟨.inr ⟨hst, _, hd⟩, .inr ⟨hst, _, hd, by
      rw [eraseInternalEvents_append, quiet, List.nil_append]⟩⟩
  | stuck =>
    rw [hr] at hs
    exact absurd hs (BeamcProofs.SsaSym.Ext.safeFrom_now safe)
  | blocked t σ' =>
    exfalso
    unfold returnValue returnValues at hr
    split at hr
    · split at hr <;> cases hr
    · split at hr <;> cases hr

/-- **`TailCallBif`, the source's side of a returned call**: its step returns from the function with the answer, to
the caller or as the end of the run. `pr` is the source's process after the call, in both cases, and the step's events,
those of the run's end left out, are the call's. -/
theorem tailBif_leaves {σ : State World} (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ) {m fn : Std.U32}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (hbif : sb.term = .TailCallBif m fn args) {vs : List FullVal}
    {v : FullVal} (reads : (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (builtin : X.code.exports m.val fn.val vs.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ vs)
    (ret : (X.runtime.bifStep σ.process.world σ.currentModule m.val fn.val vs).1 = .returned v) :
    SrcGone X σ v ∧ ∃ pr, Called X.runtime σ { σ with process := pr } m.val fn.val vs ∧
      ((∃ tr σ', FullSsa.step X.runtime X.code σ = .next tr σ' ∧ σ'.process = pr ∧ eraseInternalEvents tr =
          eraseInternalEvents (X.runtime.bifStep σ.process.world σ.currentModule m.val fn.val vs).2.2) ∨
        (σ.stack = [] ∧ ∃ evs, FullSsa.step X.runtime X.code σ = .done (evs ++ [.evReturn v]) (.returned v) ∧
          eraseInternalEvents evs =
            eraseInternalEvents (X.runtime.bifStep σ.process.world σ.currentModule m.val fn.val vs).2.2)) := by
  obtain ⟨process, tr, tr', w1, w2, w3, ⟨e1, e2⟩, ex⟩ := callImport_ret (p := X.code) .tail reads notApply builtin plain ret
  have hs := (step_tailBif rows hb md pc hbif).trans ex
  obtain ⟨gone, out⟩ := leaves_of_return safe e2 hs
  rw [e1] at out
  exact ⟨gone, process, ⟨w1, w2, w3⟩, out⟩

/-! ## Both -/

/-- **A paired `CallBif` that returned**: the source lands (`SrcRet`), and the machine's result word represents
what its destination holds then; the step shows the events the machine's call showed. -/
theorem callBif_both {σ : State World} {σt σt' : MachEv.State World}
    (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ) {dst : BeamcCore.Opt.ssa.ValId}
    {m fn : Std.U32} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (hk : sb.instrs.val[k]? = some (.CallBif dst m fn args none)) {vs : List FullVal}
    (reads : (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (builtin : X.code.exports m.val fn.val vs.length = .builtin) {tr : Trace} {w₁ : World}
    {argWord : Nat → BitVec 64} {ret : BitVec 64} {arity : Nat} {us : List FullVal} {v : FullVal}
    (back : BifBack X.arch X.prog X.runtime σt σt' tr w₁ argWord ret m.val fn.val arity us v)
    (fa : X.runtime.FetchApart σt.proc.pid X.prog.f0Adm) (adm : X.prog.f0Adm m.val fn.val arity)
    (ahead : Ahead X.runtime X.arch X.prog σ σt) (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range arity).map argWord) vs) :
    ∃ tr' σ', FullSsa.step X.runtime X.code σ = .next tr' σ' ∧
      SrcRet X.runtime X.code X.entry (.CallBif dst m fn args none) σ σ' ∧
      Called X.runtime σ σ' m.val fn.val vs ∧
      (∃ v, σ'.frame.regs (slot X.entry dst) = some v ∧ LaneRepr (heapView X.arch X.prog σt') .Term ret v) ∧
      eraseInternalEvents tr' = eraseInternalEvents tr ∧ σ'.stack = σ.stack ∧
      σ'.frame.handlers = σ.frame.handlers ∧ σ'.frame.caught = σ.frame.caught := by
  obtain ⟨-, pending, f, -⟩ := ahead
  obtain ⟨heq, ans⟩ := back.answer fa adm f (hmod.trans md.symm) same
  obtain ⟨tr', σ', h1, h2, h3, h4, h5, h6⟩ := callBif_lands rows hb md pc safe hk reads notApply builtin
    (BeamcProofs.Sim.F0.argsRepr_no_ctx same) ans
  have st := back.step
  rw [hmod.trans md.symm, ← heq] at st
  have e : (X.runtime.bifStep σ.process.world σ.currentModule m.val fn.val vs).2.2 = tr := by
    rw [← X.runtime.bifStep_trace_of_outcome (w := σ.process.world) (w' := σt.proc.world)
      (by rw [st, ans]), st]
  exact ⟨tr', σ', h1, h2, h3, ⟨v, h4, back.word⟩, by rw [h5, e], h6⟩

/-- **A paired `TailCallBif` that returned**: the source's next step returns a value
(`SrcTail.srcLeft_of_row`'s `gone`), which the machine's result word represents, with the events the machine's call
showed. -/
theorem tailBif_both {σ : State World} {σt σt' : MachEv.State World}
    (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ) {m fn : Std.U32}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (hbif : sb.term = .TailCallBif m fn args) {vs : List FullVal}
    (reads : (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (builtin : X.code.exports m.val fn.val vs.length = .builtin) {tr : Trace} {w₁ : World}
    {argWord : Nat → BitVec 64} {ret : BitVec 64} {arity : Nat} {us : List FullVal} {v : FullVal}
    (back : BifBack X.arch X.prog X.runtime σt σt' tr w₁ argWord ret m.val fn.val arity us v)
    (fa : X.runtime.FetchApart σt.proc.pid X.prog.f0Adm) (adm : X.prog.f0Adm m.val fn.val arity)
    (ahead : Ahead X.runtime X.arch X.prog σ σt) (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range arity).map argWord) vs) :
    ∃ pr, (∃ v, SrcGone X σ v ∧ BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ ∧
        LaneRepr (heapView X.arch X.prog σt') .Term ret v) ∧
      Called X.runtime σ { σ with process := pr } m.val fn.val vs ∧
      ((∃ evs σ', FullSsa.step X.runtime X.code σ = .next evs σ' ∧ σ'.process = pr ∧
          eraseInternalEvents evs = eraseInternalEvents tr) ∨
        (σ.stack = [] ∧ ∃ evs v, FullSsa.step X.runtime X.code σ = .done (evs ++ [.evReturn v]) (.returned v) ∧
          eraseInternalEvents evs = eraseInternalEvents tr)) := by
  obtain ⟨-, pending, f, -⟩ := ahead
  obtain ⟨heq, ans⟩ := back.answer fa adm f (hmod.trans md.symm) same
  obtain ⟨h1, pr, h2, h3⟩ := tailBif_leaves rows hb md pc safe hbif reads notApply builtin
    (BeamcProofs.Sim.F0.argsRepr_no_ctx same) ans
  have st := back.step
  rw [hmod.trans md.symm, ← heq] at st
  have e : (X.runtime.bifStep σ.process.world σ.currentModule m.val fn.val vs).2.2 = tr := by
    rw [← X.runtime.bifStep_trace_of_outcome (w := σ.process.world) (w' := σt.proc.world)
      (by rw [st, ans]), st]
  rw [e] at h3
  exact ⟨pr, ⟨v, h1, safe, back.word⟩, h2, h3.imp_right fun ⟨a, evs, h, he⟩ => ⟨a, evs, v, h, he⟩⟩

/-- **`callBif_both` after an explicit `SyncStep`** (`Wall 1 A2`, `f0SyncOnly` path): when
`σsync.process.world = σt.proc.world`, the builtin call steps identically on both sides without
requiring `FetchApart` or `f0Adm`. -/
theorem callBif_both_sync {σsync : State World} {σt σt' : MachEv.State World}
    (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σsync.currentModule = X.m)
    (pc : σsync.frame.point.pc = blockPc X.f X.base b + k)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σsync) {dst : BeamcCore.Opt.ssa.ValId}
    {m fn : Std.U32} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (hk : sb.instrs.val[k]? = some (.CallBif dst m fn args none)) {vs : List FullVal}
    (reads : (args.val.map (operand X.entry)).mapM (Operand.read σsync.frame.regs) = some vs)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (builtin : X.code.exports m.val fn.val vs.length = .builtin) {tr : Trace} {w₁ : World}
    {argWord : Nat → BitVec 64} {ret : BitVec 64} {arity : Nat} {us : List FullVal} {v : FullVal}
    (back : BifBack X.arch X.prog X.runtime σt σt' tr w₁ argWord ret m.val fn.val arity us v)
    (sameWorld : σsync.process.world = σt.proc.world) (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range arity).map argWord) vs) :
    ∃ tr' σ', FullSsa.step X.runtime X.code σsync = .next tr' σ' ∧
      SrcRet X.runtime X.code X.entry (.CallBif dst m fn args none) σsync σ' ∧
      Called X.runtime σsync σ' m.val fn.val vs ∧
      (∃ v, σ'.frame.regs (slot X.entry dst) = some v ∧ LaneRepr (heapView X.arch X.prog σt') .Term ret v) ∧
      eraseInternalEvents tr' = eraseInternalEvents tr ∧ σ'.stack = σsync.stack ∧
      σ'.frame.handlers = σsync.frame.handlers ∧ σ'.frame.caught = σsync.frame.caught := by
  have hus : us = vs := argsRepr_functional back.repr same
  have st : X.runtime.bifStep σsync.process.world σsync.currentModule m.val fn.val vs = (.returned v, w₁, tr) := by
    rw [sameWorld, md, ← hmod, ← hus]; exact back.step
  have ans : (X.runtime.bifStep σsync.process.world σsync.currentModule m.val fn.val vs).1 = .returned v := by
    rw [st]
  obtain ⟨tr', σ', h1, h2, h3, h4, h5, h6⟩ := callBif_lands rows hb md pc safe hk reads notApply builtin
    (BeamcProofs.Sim.F0.argsRepr_no_ctx same) ans
  exact ⟨tr', σ', h1, h2, h3, ⟨v, h4, back.word⟩, by rw [h5, st], h6⟩

/-- **`tailBif_both` after an explicit `SyncStep`** (`Wall 1 A2`, `f0SyncOnly` path). -/
theorem tailBif_both_sync {σsync : State World} {σt σt' : MachEv.State World}
    (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σsync.currentModule = X.m)
    (pc : σsync.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σsync) {m fn : Std.U32}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (hbif : sb.term = .TailCallBif m fn args) {vs : List FullVal}
    (reads : (args.val.map (operand X.entry)).mapM (Operand.read σsync.frame.regs) = some vs)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (builtin : X.code.exports m.val fn.val vs.length = .builtin) {tr : Trace} {w₁ : World}
    {argWord : Nat → BitVec 64} {ret : BitVec 64} {arity : Nat} {us : List FullVal} {v : FullVal}
    (back : BifBack X.arch X.prog X.runtime σt σt' tr w₁ argWord ret m.val fn.val arity us v)
    (sameWorld : σsync.process.world = σt.proc.world) (hmod : X.prog.modAtom σt.func = X.m)
    (same : ArgsRepr (heapView X.arch X.prog σt) ((List.range arity).map argWord) vs) :
    ∃ pr, (∃ v, SrcGone X σsync v ∧ BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σsync ∧
        LaneRepr (heapView X.arch X.prog σt') .Term ret v) ∧
      Called X.runtime σsync { σsync with process := pr } m.val fn.val vs ∧
      ((∃ evs σ', FullSsa.step X.runtime X.code σsync = .next evs σ' ∧ σ'.process = pr ∧
          eraseInternalEvents evs = eraseInternalEvents tr) ∨
        (σsync.stack = [] ∧ ∃ evs v, FullSsa.step X.runtime X.code σsync = .done (evs ++ [.evReturn v]) (.returned v) ∧
          eraseInternalEvents evs = eraseInternalEvents tr)) := by
  have hus : us = vs := argsRepr_functional back.repr same
  have st : X.runtime.bifStep σsync.process.world σsync.currentModule m.val fn.val vs = (.returned v, w₁, tr) := by
    rw [sameWorld, md, ← hmod, ← hus]; exact back.step
  have ans : (X.runtime.bifStep σsync.process.world σsync.currentModule m.val fn.val vs).1 = .returned v := by
    rw [st]
  obtain ⟨h1, pr, h2, h3⟩ := tailBif_leaves rows hb md pc safe hbif reads notApply builtin
    (BeamcProofs.Sim.F0.argsRepr_no_ctx same) ans
  rw [st] at h3
  exact ⟨pr, ⟨v, h1, safe, back.word⟩, h2, h3.imp_right fun ⟨a, evs, h, he⟩ => ⟨a, evs, v, h, he⟩⟩

end

end BeamcProofs.CertCheck.BifReturn

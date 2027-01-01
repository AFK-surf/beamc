/-
# F0: every boundary of the MachEv → lowered FullSsa hop finishes

The boundary relation of the hop (`HopR`) is `MachRel` with the source at the top level
(`t.stack = []`: F0 has no non-tail call) and safe (`SafeFrom`: the source never gets stuck from
`t`, the premise `BackendSim.simulates` has; it gives the operands the rows read). From every
boundary the template instance of the current row finishes (`boundary_flight`, `Flight` of
`Refine/TemplateFlight.lean`), row by row:

* `line`, `const` (`silent_line`, `silent_const`): no Mach step; the source step is prepended to
  the next row's instance (`Flight.prepend`);
* `reds_check` (`reds_elided`, `reds_full`, `reds_cold`), `jump` (`jump_top`): a determined run
  to the next boundary, which completes the instance with the source step; a jump or an elided
  check whose instance is empty is prepended to the next row's instance like a silent row;
* `return` (`return_top`): a determined run to the top-level return, whose end the source matches;
* `raise` (`raise_top`), `tail_mfa` (`tail_mfa_top`): a determined run to the runtime call, then
  for every post-state the row allows a determined run to the end.

Empty instances chain within one Mach op; the certificate ranks the rows so that such a chain is
finite (`RowCert`'s `rank`): a row whose successor's boundary is the same op has a successor of
smaller rank (silent rows always; a jump or an elided check without ops). Without it a cycle of
empty instances (a jump to itself with no ops) would leave the op at that boundary unconstrained.

**Premises.**
* `HopOk`: the template lemmas' named premises (`ArchOk`, `AbiOk`, `HeapViewWriteOutside`,
  `FullReprFunctional`, `FullReprNotNonValue`), determinism (`ProgOk`), `FrameFits`,
  `Cert.WellFormed`, `beamc_xret ≠ 0`, and `F0Rows`: every
  certified boundary is one of the F0 rows above, given by its SSA form (`fc.InstrAt` /
  `fc.TermAt`) and its `*RowOk` (open with `VERIFY-LINEAR-ROWS`). The lowered `FullSsa` row
  follows from `Cert.WellFormed.loweredInstr` / `loweredTerm` (`lowered_reds`, `lowered_return`,
  `lowered_tail`, `lowered_raise`, `lowered_jump`).

The ends of `raise` (`raise_ends`) and of `tail_mfa`'s raised branch (`tail_raised_ends`) are
matched up to the exit's stack trace (`EndsUpTo`, `TemplateSim.ends`, `SCOPE-STACKTRACE`): beamrt
records the frames it walks, the source the raise operand. Class and reason are matched exactly.

F0 ledger rows 21 and 22 (`proofs/F0.md`).
-/
import BeamcProofs.Sim.F0.FinishMach
import BeamcProofs.Sim.F0.HopInv
import BeamcProofs.Sim.F0.Silent
import BeamcProofs.Sim.F0.Reds
import BeamcProofs.Sim.F0.RedsCold
import BeamcProofs.Sim.F0.Jump
import BeamcProofs.Sim.F0.Return
import BeamcProofs.Sim.F0.Raise
import BeamcProofs.Sim.F0.TailMfa
import BeamcProofs.Sim.F0.TailBifDirect
import BeamcProofs.Sim.F0.CertWF
import BeamcProofs.Sim.F0.Entry
import BeamcProofs.Sim.F0.EntryProbe

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa BeamcProofs.Top
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot instrExt termBlockExt termExt term edge
  exceptionClass blockPc callEdge instr)
open BeamcProofs.Opt.FullPassSound (StepFn Segment eraseInternalEvents eraseInternalEvents_append)
open MachEv MachRel

variable {W : Type}

/-! ## Premises -/

/-- **The certificate of one F0 row** at `pc` of function `g`: its SSA form (an instruction or
terminator of the function there), its `*RowOk` (the hand-written mirror of the linear checker's
table entry) and what the lowering does not fix (the edge's parameters distinct and typed like
its arguments, the builtin's export); `rank` orders the rows whose instance is empty (see the file
header). The lowered `FullSsa` row follows from `Cert.WellFormed` (`lowered_*`). -/
def RowCert (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat)) (code : FullSsa.Program) (g : Nat)
    (fc : FuncCert) (rank : Nat → Nat) (pc : Nat) : Prop :=
  -- `line`
  (∃ n, fc.InstrAt pc (.Line n) ∧ SilentRowOk fc pc (.Line n) ∧ rank (pc + 1) < rank pc) ∨
  -- `const`
  (∃ d ins sigs,
    ((∃ n, ins = .ConstSmall d n) ∨ (∃ a, ins = .ConstAtom d a) ∨ ins = .ConstNil d) ∧
    SsaSym.RowTyped sigs fc.fn ins ∧ fc.InstrAt pc ins ∧ SilentRowOk fc pc ins ∧
    rank (pc + 1) < rank pc) ∨
  -- `reds_check`
  (∃ cost ops moves k, fc.InstrAt pc (.RedsCheck cost) ∧
    RedsRowOk arch abi prog g fc pc ops moves k ∧
    (∀ (reds : Std.U8) (imm : Std.I32) (cold : Std.U32) (kc : Nat),
      ops[k + moves.length]? = some (.AluRI .Sub reds imm) →
      ops[k + moves.length + 1]? = some (.Jcc .Le cold) → LabelAt ops cold kc →
      RedsColdOk arch abi prog tbl g fc pc moves reds.val kc (k + moves.length + 2)) ∧
    (fc.opAt (pc + 1) = fc.opAt pc → rank (pc + 1) < rank pc)) ∨
  -- `jump`
  (∃ target args b empty, fc.TermAt pc (.Jump target args) ∧
    fc.fn.blocks.val[target.val]? = some b ∧
    JumpRowOk arch abi prog g fc pc b.params.val args.val (blockPc fc.fn fc.base target.val) empty ∧
    b.params.val.Nodup ∧
    List.Forall₂ (fun a p => ∃ ty, SsaSym.TyIs fc.fn a ty ∧ SsaSym.TyIs fc.fn p ty) args.val
      b.params.val ∧
    (empty = true → rank (blockPc fc.fn fc.base target.val) < rank pc)) ∨
  -- `return`
  (∃ vs v, fc.TermAt pc (.Return vs) ∧ vs.val = [v] ∧ ReturnRowOk arch abi prog g fc pc v) ∨
  -- `raise`
  (∃ tag reason cls, fc.TermAt pc (.Raise tag reason) ∧ exceptionClass tag = some cls ∧
    RaiseRowOk arch abi prog tbl g fc pc cls reason) ∨
  -- `tail_mfa` / `tail_bif_direct`
  (∃ m f args, fc.TermAt pc (.TailCallBif m f args) ∧
    (TailMfaRowOk arch abi prog tbl g fc pc m.val f.val args.val unpack ∨
      TailBifDirectRowOk arch abi prog tbl g fc pc m.val f.val args.val) ∧
    F0Commutes (prog.atomName m.val) (prog.atomName f.val) args.val.length ∧
    code.exports m.val f.val args.val.length = .builtin)

/-- **Every certified boundary is an F0 row** (`RowCert`), with a rank per function. -/
def F0Rows (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat)) (code : FullSsa.Program) (cert : Cert) :
    Prop :=
  ∀ g fc, cert.funcs g = some fc → ∃ rank : Nat → Nat, ∀ pc k, fc.opAt pc = some k →
    RowCert arch abi prog tbl unpack code g fc rank pc

/-- **The certificate of a function's entry template**: the stack check elided (a leaf whose
frame is within the guard) and the body from op 0, or the probe at ops 0–4 and the body from
op 5 (`EntryBodyOk`, `ProbeOk`: hand-written mirrors of `table.rs` `entry` / `cold_grow`). -/
def EntryCert (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (g : Nat)
    (fc : FuncCert) : Prop :=
  ∃ ops moves, prog.funcs[g]? = some ops ∧
    ((prog.frameSize g ≤ abi.stackGuard ∧ EntryBodyOk arch abi prog g fc ops moves 0) ∨
      (ProbeOk arch abi prog tbl g ops ∧ EntryBodyOk arch abi prog g fc ops moves 5))

/-- **The premises of the hop but its rows** (`HopOk` without `rows`; the template lemmas take
these, the row case split takes `HopOk.rows` or `HopOkT.rows`). -/
structure HopCore (W : Type) (arch : Arch) (abi : Abi) (prog : Prog) (cert : Cert)
    (p : ssa.SsaProgram) (funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable)
    (code : FullSsa.Program) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : Prop where
  archOk : ArchOk arch
  abiOk : AbiOk abi
  hv : HeapViewWriteOutside
  functional : FullReprFunctional
  notNonValue : FullReprNotNonValue
  pok : ProgOk prog
  fits : prog.FrameFits arch
  certWf : Cert.WellFormed arch prog p funIndex code cert
  entries : ∀ g fc, cert.funcs g = some fc →
    EntryCert arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) g fc
  xretNe : prog.xret ≠ 0

/-- **The premises of the hop**: `HopCore` and the F0 rows. -/
structure HopOk (W : Type) (arch : Arch) (abi : Abi) (prog : Prog) (cert : Cert)
    (p : ssa.SsaProgram) (funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable)
    (code : FullSsa.Program) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : Prop
    extends HopCore W arch abi prog cert p funIndex code thunkOf unpack exportOf where
  rows : F0Rows arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) unpack code cert

/-- **The boundary relation of the hop.** The source stack is empty: this hop (the linear route, the strict build)
covers top-level activations only. That is an invariant of the fragment: the linear checker has no form for a non-tail
call and the certified build refuses every function it does not cover, so a certified run enters a function by a tail
jump or from the boot frame. Non-tail activations are the CUT route's (`Stmt.endToEndCut`). A PR that admits a non-tail
call form on this route generalises `HopR` to a non-empty source stack with `FramesRel`, and carries the non-top version
of every row lemma (tail_mfa, return, raise, jump, tail_direct), in the same PR. -/
def HopR (arch : Arch) (abi : Abi) (prog : Prog) (cert : Cert) (bootSp : BitVec 64)
    (runtime : Runtime W) (code : FullSsa.Program) (s : MachEv.State W)
    (t : FullMachine.State W) : Prop :=
  MachRel arch abi prog cert runtime bootSp s t ∧ t.stack = [] ∧ SafeFrom (FullSsa.step runtime code) t

/-- The in-flight states of the hop. -/
abbrev HopFlight (arch : Arch) (abi : Abi) (prog : Prog) (cert : Cert) (bootSp : BitVec 64)
    (thunkOf : Nat → Option ThunkKind) (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) (runtime : Runtime W)
    (code : FullSsa.Program) (stop : MachEv.State W → Prop) :
    Nat × Nat → MachEv.State W → FullMachine.State W → Trace → Prop :=
  MFlight arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime
    (FullSsa.step runtime code) (HopR arch abi prog cert bootSp runtime code) stop

/-! ## The lowered rows -/

section Lowered

variable {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
  {link : Opt.Extracted.CoreToFullSsa.Link} {pc : Nat} {blk : FullSsa.Block}

theorem lowered_reds {names : BeamcProofs.Opt.Extracted.CoreToFullSsa.ExtCtx} {cost : Std.U32} {resume : Option FullSsa.Edge}
    (h : instrExt names f base entry (.RedsCheck cost) link resume = some blk) :
    blk = .control (.checkReductions cost.val) := by
  have e : instrExt names f base entry (.RedsCheck cost) link resume =
      some (.control (.checkReductions cost.val)) := by
    first | rfl | simp [instrExt, callEdge, instr]
  rw [e] at h
  exact (Option.some.inj h).symm

theorem lowered_return {vs : alloc.vec.Vec ssa.ValId}
    (h : termBlockExt f base entry (.Return vs) link pc = some blk) :
    blk = .control (.retMany (vs.val.map (operand entry))) := by
  have e : termBlockExt f base entry (.Return vs) link pc =
      some (.control (.retMany (vs.val.map (operand entry)))) := by
    first | rfl | simp [termBlockExt, termExt, term]
  rw [e] at h
  exact (Option.some.inj h).symm

theorem lowered_tail {m fn : Std.U32} {args : alloc.vec.Vec ssa.ValId}
    (h : termBlockExt f base entry (.TailCallBif m fn args) link pc = some blk) :
    blk = .control (.callImport m.val fn.val (args.val.map (operand entry)) .tail) := by
  have e : termBlockExt f base entry (.TailCallBif m fn args) link pc =
      some (.control (.callImport m.val fn.val (args.val.map (operand entry)) .tail)) := by
    first | rfl | simp [termBlockExt, termExt, term]
  rw [e] at h
  exact (Option.some.inj h).symm

theorem lowered_raise {tag : Std.U64} {reason : ssa.ValId}
    (h : termBlockExt f base entry (.Raise tag reason) link pc = some blk) :
    ∃ cls, exceptionClass tag = some cls ∧
      blk = .control (.throwException cls (operand entry reason) (.constant .nil)) := by
  cases hc : exceptionClass tag with
  | none => simp [termBlockExt, termExt, hc] at h
  | some cls =>
    simp [termBlockExt, termExt, hc] at h
    subst h
    exact ⟨cls, rfl, rfl⟩

theorem lowered_jump {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId} {b : ssa.SsaBlock}
    (hb : f.blocks.val[target.val]? = some b)
    (h : termBlockExt f base entry (.Jump target args) link pc = some blk) :
    b.params.val.length = args.val.length ∧
      blk = .control (.condBr (.constant (.bool true))
        ⟨blockPc f base target.val,
          (b.params.val.zip args.val).map (fun q => (slot entry q.1, operand entry q.2))⟩
        ⟨blockPc f base target.val,
          (b.params.val.zip args.val).map (fun q => (slot entry q.1, operand entry q.2))⟩) := by
  cases he : edge f base entry target args.val with
  | none => simp [termBlockExt, termExt, term, he] at h
  | some d =>
    simp [termBlockExt, termExt, term, he] at h
    subst h
    simp [edge, hb] at he
    obtain ⟨hl, rfl⟩ := he
    exact ⟨hl, rfl⟩

end Lowered

/-! ## The source side -/

section Source

variable {runtime : Runtime W} {code : FullSsa.Program}

theorem safe_now {t : FullMachine.State W} (safe : SafeFrom (FullSsa.step runtime code) t) :
    FullSsa.step runtime code t ≠ .stuck :=
  safe 0 [] t (.nil t)

theorem safe_after {t t' : FullMachine.State W} {n : Nat} {tr : Trace}
    (safe : SafeFrom (FullSsa.step runtime code) t)
    (seg : Segment (resumeStep (FullSsa.step runtime code)) t n tr t') :
    SafeFrom (FullSsa.step runtime code) t' :=
  fun _ _ _ seg' => safe _ _ _ (seg.append seg')

theorem mapM_some_all {α β : Type} (f : α → Option β) :
    ∀ (l : List α) {vs : List β}, l.mapM f = some vs → ∀ a ∈ l, ∃ b, f a = some b
  | [], _, _, a, ha => absurd ha List.not_mem_nil
  | x :: xs, vs, h, a, ha => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => rw [hx] at h; simp at h
    | some b =>
      cases hxs : xs.mapM f with
      | none => rw [hx, hxs] at h; simp at h
      | some bs =>
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨b, hx⟩
        · exact mapM_some_all f xs hxs a ha'

theorem mapM_some_length {α β : Type} (f : α → Option β) :
    ∀ (l : List α) {vs : List β}, l.mapM f = some vs → vs.length = l.length
  | [], vs, h => by
    simp only [List.mapM_nil] at h
    cases h; rfl
  | x :: xs, vs, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => rw [hx] at h; simp at h
    | some b =>
      cases hxs : xs.mapM f with
      | none => rw [hx, hxs] at h; simp at h
      | some bs =>
        rw [hx, hxs] at h
        simp at h
        subst h
        simp [mapM_some_length f xs hxs]

variable {t : FullMachine.State W}

/-- A safe `return` row reads a defined operand. -/
theorem ret_defined {op : Operand}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? = some (.control (.retMany [op])))
    (safe : FullSsa.step runtime code t ≠ .stuck) : ∃ x, op.read t.frame.regs = some x := by
  cases h : [op].mapM (Operand.read t.frame.regs) with
  | none =>
    exact (safe (by
      simp only [FullSsa.step, State.currentModule, row, FullSsa.exec, FullSsa.execTerm, h])).elim
  | some vs => exact mapM_some_all _ [op] h op (List.mem_singleton_self op)

/-- A safe `raise` row reads a defined reason. -/
theorem raise_defined {cls : ExcClass} {reason : Operand}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.throwException cls reason (.constant .nil))))
    (safe : FullSsa.step runtime code t ≠ .stuck) : ∃ x, reason.read t.frame.regs = some x := by
  cases h : reason.read t.frame.regs with
  | none =>
    exact (safe (by
      simp only [FullSsa.step, State.currentModule, row, FullSsa.exec, FullSsa.execTerm, h])).elim
  | some x => exact ⟨x, rfl⟩

/-- A safe tail call reads defined arguments. -/
theorem call_defined {m f : Nat} {args : List Operand} {mode : CallMode}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.callImport m f args mode)))
    (safe : FullSsa.step runtime code t ≠ .stuck) :
    ∃ vals, args.mapM (Operand.read t.frame.regs) = some vals := by
  cases h : args.mapM (Operand.read t.frame.regs) with
  | none =>
    exact (safe (by
      simp only [FullSsa.step, State.currentModule, row, FullSsa.exec, FullSsa.execTerm, h])).elim
  | some vals => exact ⟨vals, rfl⟩

/-- A safe edge reads defined arguments. -/
theorem execEdge_defined {u : FullMachine.State W} {e : FullSsa.Edge}
    (h : FullSsa.execEdge runtime u e ≠ .stuck) :
    ∀ q ∈ e.arguments, ∃ v, q.2.read u.frame.regs = some v := by
  unfold FullSsa.execEdge at h
  split at h
  · exact absurd rfl h
  · rename_i args hargs
    intro q hq
    obtain ⟨b, hb⟩ := mapM_some_all _ _ hargs q hq
    obtain ⟨dst, op⟩ := q
    simp only at hb
    cases hr : op.read u.frame.regs with
    | none => rw [hr] at hb; cases hb
    | some v => exact ⟨v, rfl⟩

/-- A safe jump reads defined arguments. -/
theorem jump_defined {params args : List ssa.ValId} {tpc : Nat} {entry : List ssa.ValId}
    (sameLen : params.length = args.length)
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? = some (.control (.condBr
      (.constant (.bool true))
      ⟨tpc, (params.zip args).map (fun q => (slot entry q.1, operand entry q.2))⟩
      ⟨tpc, (params.zip args).map (fun q => (slot entry q.1, operand entry q.2))⟩)))
    (safe : FullSsa.step runtime code t ≠ .stuck) :
    ∀ a ∈ args, ∃ v, (operand entry a).read t.frame.regs = some v := by
  intro a ha
  have hs : FullSsa.step runtime code t = FullSsa.execEdge runtime t
      ⟨tpc, (params.zip args).map (fun q => (slot entry q.1, operand entry q.2))⟩ := by
    simp only [FullSsa.step, State.currentModule, row, FullSsa.exec, FullSsa.execTerm]
    rfl
  rw [hs] at safe
  have defined := execEdge_defined safe
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hjp : j < params.length := by omega
  have mem : (slot entry params[j], operand entry args[j]) ∈
      (params.zip args).map (fun q => (slot entry q.1, operand entry q.2)) := by
    apply List.mem_map.mpr
    refine ⟨(params[j], args[j]), ?_, rfl⟩
    exact List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩
  exact defined _ mem

end Source

/-! ## Facts of a boundary -/

section Boundary

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W}

/-- At the top level of the source, the Mach state has no ghost frames. -/
theorem frames_nil (rel : MachRel arch abi prog cert runtime bootSp s t) (stk : t.stack = []) :
    s.frames = [] := by
  have h := rel.frames
  rw [stk] at h
  cases hf : s.frames with
  | nil => rfl
  | cons fr frs => rw [hf] at h; simp [FramesRel] at h

theorem here_fc (rel : MachRel arch abi prog cert runtime bootSp s t) {fc : FuncCert}
    (hfc : cert.funcs s.func = some fc) :
    t.frame.point.modAtom = fc.modAtom ∧ fc.opAt t.frame.point.pc = some s.m.pc := by
  obtain ⟨fc', hfc', hmod, hop, -⟩ := rel.here
  obtain rfl : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  exact ⟨hmod, hop⟩

end Boundary

/-! ## The rows -/

section Rows

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {p : ssa.SsaProgram} {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  {code : FullSsa.Program} {runtime : Runtime W}
  {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {stop : MachEv.State W → Prop}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert} {rank : Nat → Nat}

/-- What every row case assumes: the boundary, its function's certificate and rank, and the
rows of smaller rank at the same Mach state finishing. -/
structure At (arch : Arch) (abi : Abi) (prog : Prog) (cert : Cert) (bootSp : BitVec 64)
    (runtime : Runtime W) (code : FullSsa.Program) (s : MachEv.State W)
    (t : FullMachine.State W) (fc : FuncCert) : Prop where
  rel : MachRel arch abi prog cert runtime bootSp s t
  stk : t.stack = []
  safe : SafeFrom (FullSsa.step runtime code) t
  hfc : cert.funcs s.func = some fc
  /-- Every boundary keeps the heap-limit word at its next write (`hopR_storeKept`): what a
  flight whose last step is a `Label` needs of the boundary it completes at. -/
  kept : ∀ {m : MachEv.State W} {t' : FullMachine.State W},
    HopR arch abi prog cert bootSp runtime code m t' →
      MachEv.StoreKept abi prog m ∧ MachEv.RetKept arch prog m ∧
        ∀ tbl' : AbiTable W, ChainHereF arch prog tbl' m
  /-- The hop's boundary invariant (`HopInv`, carried by the hop's boundary relation): the heap
  outside the young generation is in memory (what `cons_get` reads) and separated (what
  `LitWords` reads, B3's `heapView_sees_literals`). -/
  inv : HopInv abi prog s
  /-- SIGNAL-FETCH-COMMUTE, message half (named premise of the hop): no exit signal arrives
  (`NO-EXIT-SIGNAL`) and the admitted BIFs answer the same after an early drain (`FETCH-LOCAL`). -/
  one : runtime.ArrivalsOk prog.f0Adm

theorem At.off (h : At arch abi prog cert bootSp runtime code s t fc) : OffSeparated abi prog s :=
  h.inv.2.1

theorem At.top (h : At arch abi prog cert bootSp runtime code s t fc) : s.frames = [] :=
  frames_nil h.rel h.stk

theorem At.mod (h : At arch abi prog cert bootSp runtime code s t fc) :
    t.frame.point.modAtom = fc.modAtom := (here_fc h.rel h.hfc).1

theorem At.op (h : At arch abi prog cert bootSp runtime code s t fc) :
    fc.opAt t.frame.point.pc = some s.m.pc := (here_fc h.rel h.hfc).2

theorem At.noExit (h : At arch abi prog cert bootSp runtime code s t fc) :
    s.proc.pendingExit = none := h.rel.noExit

/-- The induction hypothesis: boundaries at the same Mach state with a row of smaller rank. -/
def IH (arch : Arch) (abi : Abi) (prog : Prog) (cert : Cert) (bootSp : BitVec 64)
    (thunkOf : Nat → Option ThunkKind) (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) (runtime : Runtime W)
    (code : FullSsa.Program) (stop : MachEv.State W → Prop) (s : MachEv.State W)
    (t : FullMachine.State W) (rank : Nat → Nat) : Prop :=
  ∀ t', HopR arch abi prog cert bootSp runtime code s t' →
    rank t'.frame.point.pc < rank t.frame.point.pc →
    ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (4, b) s t'
      []

/-- **A source step without language-level events to the next boundary**, with a determined run
of the Mach state to it: the run completes the instance, or, when it is empty, the next row's
instance follows (of smaller rank). -/
theorem flight_next (at_ : At arch abi prog cert bootSp runtime code s t fc)
    (ih : IH arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop s t rank)
    {tr : Trace} {t' : FullMachine.State W}
    (step : FullSsa.step runtime code t = .next tr t') (htr : eraseInternalEvents tr = [])
    (stk' : t'.stack = []) {s' : MachEv.State W}
    (run : Run arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime s [] s')
    (rel' : MachRel arch abi prog cert runtime bootSp s' t')
    (rk : fc.opAt t'.frame.point.pc = fc.opAt t.frame.point.pc →
      rank t'.frame.point.pc < rank t.frame.point.pc) :
    ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (4, b) s t
      [] := by
  have seg : Segment (resumeStep (FullSsa.step runtime code)) t 1 (tr ++ []) t' :=
    .cons (resumeStep_next step) (.nil t')
  have safe' := safe_after at_.safe seg
  have done : Completes (FullSsa.step runtime code) (HopR arch abi prog cert bootSp runtime code)
      t [] s' :=
    ⟨1, tr ++ [], t', Nat.one_pos, seg, by rw [List.append_nil, htr]; rfl, rel', stk', safe'⟩
  refine MFlight.ofRunTo (fun h => (h rfl).elim) at_.kept 4 run rfl done (fun heq => ?_)
  rw [heq] at rel'
  have sameOp : fc.opAt t'.frame.point.pc = fc.opAt t.frame.point.pc := by
    rw [(here_fc rel' at_.hfc).2, at_.op]
  obtain ⟨b, h⟩ := ih t' ⟨rel', stk', safe'⟩ (rk sameOp)
  exact ⟨b, Flight.prepend (resumeStep_next step) htr h⟩

/-- **`line`.** -/
theorem flight_line (at_ : At arch abi prog cert bootSp runtime code s t fc)
    (ih : IH arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop s t rank)
    {n : Std.U32} {blk : FullSsa.Block} {names : BeamcProofs.Opt.Extracted.CoreToFullSsa.ExtCtx}
    {link : Opt.Extracted.CoreToFullSsa.Link} {resume : Option FullSsa.Edge}
    (row : (code.blocks fc.modAtom)[t.frame.point.pc]? = some blk)
    (lowered : instrExt names fc.fn fc.base fc.entry (.Line n) link resume = some blk)
    (ok : SilentRowOk fc t.frame.point.pc (.Line n))
    (rk : rank (t.frame.point.pc + 1) < rank t.frame.point.pc) :
    ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (4, b) s t
      [] := by
  obtain ⟨step, rel'⟩ := silent_line runtime code at_.rel at_.hfc
    (by rw [at_.mod]; exact row) lowered ok
  have seg : Segment (resumeStep (FullSsa.step runtime code)) t 1 ([] ++ [])
      (t.advance.withRegs t.frame.regs) := .cons (resumeStep_next step) (.nil _)
  obtain ⟨b, h⟩ := ih _ ⟨rel', at_.stk, safe_after at_.safe seg⟩ rk
  exact ⟨b, Flight.prepend (resumeStep_next step) rfl h⟩

/-- **`const`.** -/
theorem flight_const (at_ : At arch abi prog cert bootSp runtime code s t fc)
    (ih : IH arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop s t rank)
    {sigs : SsaSym.Sigs} {d : ssa.ValId} {ins : ssa.SsaInstr}
    (kind : (∃ n, ins = .ConstSmall d n) ∨ (∃ a, ins = .ConstAtom d a) ∨ ins = .ConstNil d)
    (typedRow : SsaSym.RowTyped sigs fc.fn ins)
    {blk : FullSsa.Block} {names : BeamcProofs.Opt.Extracted.CoreToFullSsa.ExtCtx}
    {link : Opt.Extracted.CoreToFullSsa.Link} {resume : Option FullSsa.Edge}
    (row : (code.blocks fc.modAtom)[t.frame.point.pc]? = some blk)
    (lowered : instrExt names fc.fn fc.base fc.entry ins link resume = some blk)
    (ok : SilentRowOk fc t.frame.point.pc ins)
    (rk : rank (t.frame.point.pc + 1) < rank t.frame.point.pc) :
    ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (4, b) s t
      [] := by
  obtain ⟨v, step, rel'⟩ := silent_const runtime code at_.rel at_.hfc kind typedRow
    (by rw [at_.mod]; exact row) lowered ok
  have seg : Segment (resumeStep (FullSsa.step runtime code)) t 1 ([] ++ [])
      (t.advance.withRegs (t.frame.regs.write (slot fc.entry d) v)) :=
    .cons (resumeStep_next step) (.nil _)
  obtain ⟨b, h⟩ := ih _ ⟨rel', at_.stk, safe_after at_.safe seg⟩ rk
  exact ⟨b, Flight.prepend (resumeStep_next step) rfl h⟩

/-- The source step of a `RedsCheck` row keeps the (empty) stack. -/
theorem reds_stack {cost : Nat} (stk : t.stack = [])
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.checkReductions cost)))
    {tr : Trace} {t' : FullMachine.State W} (step : FullSsa.step runtime code t = .next tr t') :
    t'.stack = [] := by
  obtain ⟨tr2, t2, step2, -, -, -, -, -, hstack2, -, -⟩ := step_reds runtime code t row
  rw [step] at step2
  cases step2
  rw [hstack2, stk]

/-- The realization of an owed `evYield`: nothing language-level is owed. -/
theorem realized_yield (t : FullMachine.State W) :
    Realized (stepEdge (resumeStep (FullSsa.step runtime code)))
      (stepEnds (resumeStep (FullSsa.step runtime code))) t [.evYield] :=
  ⟨0, [], t, .nil t, .inl (by simp [eraseInternalEvents])⟩

/-- **`reds_check`.** -/
theorem flight_reds (ok : HopCore W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (hHalt : ∀ m, Halts arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m → stop m)
    (at_ : At arch abi prog cert bootSp runtime code s t fc)
    (ih : IH arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop s t rank)
    {cost : Nat} {ops moves : List mach.MachOp} {k : Nat}
    (row : (code.blocks fc.modAtom)[t.frame.point.pc]? = some (.control (.checkReductions cost)))
    (rok : RedsRowOk arch abi prog s.func fc t.frame.point.pc ops moves k)
    (coldOk : ∀ (reds : Std.U8) (imm : Std.I32) (cold : Std.U32) (kc : Nat),
      ops[k + moves.length]? = some (.AluRI .Sub reds imm) →
      ops[k + moves.length + 1]? = some (.Jcc .Le cold) → LabelAt ops cold kc →
      RedsColdOk arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s.func fc
        t.frame.point.pc moves reds.val kc (k + moves.length + 2))
    (rk : fc.opAt (t.frame.point.pc + 1) = fc.opAt t.frame.point.pc →
      rank (t.frame.point.pc + 1) < rank t.frame.point.pc) :
    ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (4, b) s t
      [] := by
  have row' : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.checkReductions cost)) := by rw [at_.mod]; exact row
  have parity := ((ok.certWf s.func fc at_.hfc).2).parity
  rcases rok.shape with elided | ⟨reds, imm, cold, back, kc, full⟩
  · obtain ⟨tr, t', step, htr, hpoint, s', run, rel'⟩ :=
      reds_elided (tbl := abiTable (W := W) arch thunkOf unpack exportOf) runtime code ok.archOk
        ok.abiOk ok.hv ok.pok ok.fits at_.rel at_.hfc at_.top row' rok elided
    exact flight_next at_ ih step htr (reds_stack at_.stk row' step) run rel'
      (by rw [hpoint]; exact rk)
  · obtain ⟨tr, t', step, htr, hpoint, hot | ⟨mc, run1, hkc, rc⟩⟩ :=
      reds_full (tbl := abiTable (W := W) arch thunkOf unpack exportOf) runtime code ok.archOk
        ok.abiOk ok.hv ok.pok ok.fits at_.rel at_.hfc at_.top row' rok full
    · obtain ⟨s', run, rel'⟩ := hot
      exact flight_next at_ ih step htr (reds_stack at_.stk row' step) run rel'
        (by rw [hpoint]; exact rk)
    · obtain ⟨_, _, hsub, hjcc, hcold, -⟩ := full
      obtain ⟨tr', t'', step', htr', sc, run2, pendC, callee, site, chain, post⟩ :=
        reds_cold runtime at_.one code ok.archOk ok.abiOk ok.hv ok.pok ok.fits at_.rel parity at_.hfc
          at_.top row' rc hkc (coldOk reds imm cold kc hsub hjcc hcold)
      have stk'' := reds_stack at_.stk row' step'
      have seg : Segment (resumeStep (FullSsa.step runtime code)) t 1 (tr' ++ []) t'' :=
        .cons (resumeStep_next step') (.nil t'')
      have safe' := safe_after at_.safe seg
      have runC := run1.trans run2
      have running := Run.running_of_callee runC at_.rel.running callee
      have noExit : sc.proc.pendingExit = none := by rw [pendC]; exact at_.noExit
      have callAt := MFlight.atCall (archOk := ok.archOk) (low := FullSsa.step runtime code)
        (R := HopR arch abi prog cert bootSp runtime code) (stop := stop) (s := t) (owed := [])
        running callee site chain trivial noExit (fun h => (h rfl).elim)
        (.inr (hHalt sc ⟨running, _, callee, site, rfl⟩)) (a := 3) (fun trY sy sat => by
          obtain ⟨rfl, sf, run3, rel3⟩ := post trY sy sat
          have done : Completes (FullSsa.step runtime code)
              (HopR arch abi prog cert bootSp runtime code) t ([] ++ [.evYield]) sf :=
            ⟨1, tr' ++ [], t'', Nat.one_pos, seg, by rw [List.append_nil, htr']; rfl, rel3, stk'',
              safe'⟩
          exact MFlight.postRun (fun _ => realized_yield t) at_.kept 3 run3 rfl done)
      obtain ⟨b, h⟩ := MFlight.ofRun (fun h => (h rfl).elim) runC (by simp) callAt
      exact ⟨b, h⟩

/-- **`jump`.** An empty instance is followed by the target row's (of smaller rank); a nonempty
one completes with the source step. -/
theorem flight_jump (ok : HopCore W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (at_ : At arch abi prog cert bootSp runtime code s t fc)
    (ih : IH arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop s t rank)
    {params args : List ssa.ValId} {tpc : Nat} {empty : Bool}
    (row : (code.blocks fc.modAtom)[t.frame.point.pc]? = some (.control (.condBr
      (.constant (.bool true))
      ⟨tpc, (params.zip args).map (fun q => (slot fc.entry q.1, operand fc.entry q.2))⟩
      ⟨tpc, (params.zip args).map (fun q => (slot fc.entry q.1, operand fc.entry q.2))⟩)))
    (jok : JumpRowOk arch abi prog s.func fc t.frame.point.pc params args tpc empty)
    (paramsNodup : params.Nodup) (sameLen : params.length = args.length)
    (typedEdge : List.Forall₂ (fun a p => ∃ ty, SsaSym.TyIs fc.fn a ty ∧ SsaSym.TyIs fc.fn p ty)
      args params)
    (rk : empty = true → rank tpc < rank t.frame.point.pc) :
    ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (4, b) s t
      [] := by
  have row' := row
  rw [← at_.mod] at row'
  have defined := jump_defined sameLen row' (safe_now at_.safe)
  obtain ⟨tr, t', step, htr, hpoint, hstack, s', hEm, hNe, rel'⟩ :=
    jump_top (tbl := abiTable (W := W) arch thunkOf unpack exportOf) runtime code ok.archOk
      ok.abiOk ok.hv ok.pok ok.fits at_.rel at_.hfc at_.top jok paramsNodup sameLen typedEdge
      row' defined
  have stk' : t'.stack = [] := by rw [hstack]; exact at_.stk
  have seg : Segment (resumeStep (FullSsa.step runtime code)) t 1 (tr ++ []) t' :=
    .cons (resumeStep_next step) (.nil t')
  have safe' := safe_after at_.safe seg
  cases empty with
  | true =>
    have e := hEm rfl
    subst e
    obtain ⟨b, h⟩ := ih t' ⟨rel', stk', safe'⟩ (by rw [hpoint]; exact rk rfl)
    exact ⟨b, Flight.prepend (resumeStep_next step) htr h⟩
  | false =>
    obtain ⟨s₁, e, d, run⟩ := hNe rfl
    have done : Completes (FullSsa.step runtime code) (HopR arch abi prog cert bootSp runtime code)
        t [] s' :=
      ⟨1, tr ++ [], t', Nat.one_pos, seg, by rw [List.append_nil, htr]; rfl, rel', stk', safe'⟩
    exact MFlight.ofRunDone (fun h => (h rfl).elim) at_.kept 4 run rfl e d done

/-- The ends of a top-level return. -/
theorem flight_return (ok : HopCore W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (at_ : At arch abi prog cert bootSp runtime code s t fc) {v : ssa.ValId}
    (row : (code.blocks fc.modAtom)[t.frame.point.pc]? =
      some (.control (.retMany [operand fc.entry v])))
    (rok : ReturnRowOk arch abi prog s.func fc t.frame.point.pc v) :
    ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (4, b) s t
      [] := by
  have row' := row
  rw [← at_.mod] at row'
  obtain ⟨x, defined⟩ := ret_defined row' (safe_now at_.safe)
  have parity := ((ok.certWf s.func fc at_.hfc).2).parity
  obtain ⟨step, s', w, run, out, hproc, repr, ends⟩ :=
    return_top (tbl := abiTable (W := W) arch thunkOf unpack exportOf) runtime code ok.archOk
      ok.abiOk ok.hv ok.pok ok.fits at_.rel parity at_.hfc rok at_.top row' defined
  have stopped : s'.outcome ≠ .running := by rw [out]; simp
  have noExit : s'.proc.pendingExit = none := by rw [hproc]; exact at_.noExit
  have term := MFlight.terminal (runtime := runtime) (low := FullSsa.step runtime code)
    (R := HopR arch abi prog cert bootSp runtime code) (stop := stop) (s := t) (owed := [])
    stopped (fun out' fin' e => by
      obtain ⟨rfl, rfl⟩ := ends_returned_unique ok.functional ok.notNonValue out noExit repr e
      exact ⟨0, [], [.evReturn x], t, .nil t, EndsUpTo.exact (resumeStep_done step), rfl⟩)
    (fun h => (h rfl).elim) (.inl ⟨_, _, ends⟩) (Run.guard_end run at_.rel.running stopped) (Run.wkAt_end run at_.rel.running stopped) (4, 0)
  exact MFlight.ofRun (fun h => (h rfl).elim) run rfl term

theorem exception_ext {a b : Exception} (h1 : a.cls = b.cls) (h2 : a.reason = b.reason)
    (h3 : a.stacktrace = b.stacktrace) : a = b := by
  cases a; cases b; simp_all

/-- **The end of `raise`**, up to the stack trace: every end of the state `raise` returns to is
the uncaught exception of the raised class and reason, with whatever stack trace beamrt decodes
(`Event.strip` / `Final.strip` drop only the exit's stack trace; class and reason are exact). -/
theorem raise_ends (noClassZero : abi.excClassOf 0 = none)
    (functional : FullReprFunctional)
    (notNonValue : FullReprNotNonValue) {tbl : AbiTable W} {se : MachEv.State W} {cls : ExcClass}
    {x : FullVal} (out : se.outcome = .returned theNonValue) (noExit : se.proc.pendingExit = none)
    (hcls : abi.excClassOf (ctxWord abi se .excClass) = some cls)
    (repr : FullRepr (heapView arch prog se) (ctxWord abi se .excReason) x)
    {output : Trace} {final : Final} (e : MachEv.Ends arch abi prog tbl se output final) :
    output.map Event.strip = [.evExit ⟨cls, x, .nil⟩] ∧ final.strip = .exited ⟨cls, x, .nil⟩ := by
  obtain ⟨exc, rfl, rfl, hc, hr⟩ :=
    ends_uncaught_unique noClassZero functional out noExit hcls repr notNonValue e
  obtain ⟨c, r, st⟩ := exc
  simp only at hc hr
  subst hc hr
  exact ⟨rfl, rfl⟩

/-- **`raise`.** -/
theorem flight_raise (ok : HopCore W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (hHalt : ∀ m, Halts arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m → stop m)
    (hTrace : ∀ se : MachEv.State W, stop se ∨ ∃ st, abi.traceRepr (heapView arch prog se)
      (ctxWord abi se .excTrace) se.proc.excTrace st)
    (at_ : At arch abi prog cert bootSp runtime code s t fc) {cls : ExcClass} {reason : ssa.ValId}
    (row : (code.blocks fc.modAtom)[t.frame.point.pc]? =
      some (.control (.throwException cls (operand fc.entry reason) (.constant .nil))))
    (rok : RaiseRowOk arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s.func fc
      t.frame.point.pc cls reason) :
    ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (4, b) s t
      [] := by
  have row' := row
  rw [← at_.mod] at row'
  obtain ⟨x, defined⟩ := raise_defined row' (safe_now at_.safe)
  have parity := ((ok.certWf s.func fc at_.hfc).2).parity
  obtain ⟨step, sc, run, pendC, callee, site, chain, post⟩ :=
    raise_top runtime at_.one code ok.archOk ok.abiOk ok.hv ok.pok ok.fits at_.rel parity at_.hfc at_.top
      rok row' defined
  have running := Run.running_of_callee run at_.rel.running callee
  have noExit : sc.proc.pendingExit = none := by rw [pendC]; exact at_.noExit
  have callAt := MFlight.atCall (archOk := ok.archOk) (low := FullSsa.step runtime code)
    (R := HopR arch abi prog cert bootSp runtime code) (stop := stop) (s := t) (owed := [])
    running callee site chain trivial noExit (fun h => (h rfl).elim)
    (.inr (hHalt sc ⟨running, _, callee, site, rfl⟩)) (a := 3) (fun tr sr sat => by
      obtain ⟨rfl, se, run2, out, noExit2, hcls0, hcls, repr, ends⟩ := post tr sr sat
      have srRun : sr.outcome = .running := sat.2.1
      have stopped : se.outcome ≠ .running := by rw [out]; simp
      have term := MFlight.terminal (runtime := runtime) (low := FullSsa.step runtime code)
        (R := HopR arch abi prog cert bootSp runtime code) (stop := stop) (s := t)
        (owed := [] ++ []) stopped (fun out' fin' e => by
          obtain ⟨ho, hf⟩ := raise_ends ok.abiOk.noClassZero ok.functional ok.notNonValue out noExit2 hcls repr e
          exact ⟨0, [], out', t, .nil t, ⟨_, _, resumeStep_done step, by rw [ho]; rfl, by rw [hf]; rfl⟩, rfl⟩)
        (fun h => (h rfl).elim)
        (by
          rcases hTrace se with sp | ⟨st, hst⟩
          · exact .inr sp
          · exact .inl ⟨_, _, ends st hst⟩)
        (Run.guard_end run2 srRun stopped) (Run.wkAt_end run2 srRun stopped) (3, 0)
      exact .inr (MFlight.ofRun (fun h => (h rfl).elim) run2 rfl term))
  exact MFlight.ofRun (fun h => (h rfl).elim) run rfl callAt

/-- **The end of `tail_mfa`'s raised branch**, up to the stack trace: every end of the state the
cold path returns from is the exception the BIF raised, of the same class and reason (only the
exit's stack trace is dropped). -/
theorem tail_raised_ends (noClassZero : abi.excClassOf 0 = none)
    (functional : FullReprFunctional)
    (notNonValue : FullReprNotNonValue) {tbl : AbiTable W} {se : MachEv.State W} {e : Exception}
    (noExit : se.proc.pendingExit = none) (stopped : se.outcome ≠ .running)
    (given : MachEv.Ends arch abi prog tbl se [.evExit e] (.exited e))
    {output : Trace} {final : Final} (other : MachEv.Ends arch abi prog tbl se output final) :
    output.map Event.strip = [Event.evExit e].map Event.strip ∧
      final.strip = (Final.exited e).strip := by
  cases given with
  | uncaught out _ _ hexc =>
    obtain ⟨exc, rfl, rfl, hc, hr⟩ :=
      ends_uncaught_unique noClassZero functional out noExit hexc.1 hexc.2.1 notNonValue other
    obtain ⟨c, r, st⟩ := exc
    simp only at hc hr
    subst hc hr
    exact ⟨rfl, rfl⟩
  | nonValueNormal out _ h0 =>
    obtain ⟨rfl, rfl⟩ := ends_nonValueNormal_unique notNonValue out noExit h0 other
    exact ⟨rfl, rfl⟩

theorem erase_pair (a b : Event) :
    eraseInternalEvents [a, b] = eraseInternalEvents [a] ++ eraseInternalEvents [b] :=
  eraseInternalEvents_append [a] [b]

/-- A state with no pending exit that ends has stopped running. -/
theorem stopped_of_ends {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {se : MachEv.State W} (noExit : se.proc.pendingExit = none) {out : Trace} {fin : Final}
    (e : MachEv.Ends arch abi prog tbl se out fin) : se.outcome ≠ .running := by
  cases e with
  | returned ho => rw [ho]; simp
  | uncaught ho => rw [ho]; simp
  | nonValueNormal ho => rw [ho]; simp

/-- The ends of a state that returns a value. -/
theorem returned_ends {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    (functional : FullReprFunctional) (notNonValue : FullReprNotNonValue) {se : MachEv.State W}
    {v : FullVal} (given : MachEv.Ends arch abi prog tbl se [.evReturn v] (.returned v))
    {out : Trace} {fin : Final} (other : MachEv.Ends arch abi prog tbl se out fin) :
    out = [.evReturn v] ∧ fin = .returned v := by
  cases given with
  | returned ho hp hrepr => exact ends_returned_unique functional notNonValue ho hp hrepr other

/-- The BIF event owed after the call is emitted by the source's final step. -/
theorem owed_prefix {trc : Trace} (htrc : eraseInternalEvents trc = []) (owed : Trace) (ret : Event) :
    eraseInternalEvents ([] ++ owed) <+: eraseInternalEvents ([] ++ (trc ++ owed ++ [ret])) := by
  simp only [List.nil_append, eraseInternalEvents_append, htrc]
  exact List.prefix_append _ _

theorem owed_ends {trc : Trace} (htrc : eraseInternalEvents trc = []) (owed : Trace) (ret : Event) :
    eraseInternalEvents ([] ++ (trc ++ owed ++ [ret])) = eraseInternalEvents (([] ++ owed) ++ [ret]) := by
  simp only [List.nil_append, eraseInternalEvents_append, htrc]

theorem owed_ends' {trc : Trace} (htrc : eraseInternalEvents trc = []) (owed rest : Trace) :
    eraseInternalEvents ([] ++ (trc ++ owed ++ rest)) = eraseInternalEvents (([] ++ owed) ++ rest) := by
  simp only [List.nil_append, eraseInternalEvents_append, htrc]

/-- **`tail_mfa` / `tail_bif_direct`.** -/
theorem flight_tail (ok : HopCore W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (hHalt : ∀ m, Halts arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m → stop m)
    (at_ : At arch abi prog cert bootSp runtime code s t fc) {m f : Nat} {args : List ssa.ValId}
    (row : (code.blocks fc.modAtom)[t.frame.point.pc]? =
      some (.control (.callImport m f (args.map (operand fc.entry)) .tail)))
    (rok : TailMfaRowOk arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s.func fc
        t.frame.point.pc m f args unpack ∨
      TailBifDirectRowOk arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s.func fc
        t.frame.point.pc m f args)
    (f0 : F0Commutes (prog.atomName m) (prog.atomName f) args.length)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    (builtin : code.exports m f args.length = .builtin) :
    ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (4, b) s t
      [] := by
  have row' := row
  rw [← at_.mod] at row'
  obtain ⟨vals, reads⟩ := call_defined row' (safe_now at_.safe)
  have hlen : vals.length = args.length := by
    rw [mapM_some_length _ _ reads, List.length_map]
  have wf := (ok.certWf s.func fc at_.hfc).2
  obtain ⟨⟨trc, htrc, step⟩, c, exh, sc, run, pendC, callee, site, chain, pre, post⟩ :=
    tail_bif_any_top runtime at_.one code ok.archOk ok.abiOk ok.hv ok.pok ok.functional ok.fits at_.rel
      wf.parity at_.hfc at_.top wf.modAtom.2 ok.xretNe rok f0 applyFree exportsFree row' reads
      (by rw [hlen]; exact builtin)
  have running := Run.running_of_callee run at_.rel.running callee
  have noExit : sc.proc.pendingExit = none := by rw [pendC]; exact at_.noExit
  have callAt := MFlight.atCall (archOk := ok.archOk) (low := FullSsa.step runtime code)
    (R := HopR arch abi prog cert bootSp runtime code) (stop := stop) (s := t) (owed := [])
    running callee site chain pre noExit (fun h => (h rfl).elim)
    (.inr (hHalt sc ⟨running, _, callee, site, exh⟩)) (a := 3) (fun tr sr sat => by
      obtain ⟨htr, se, run2, ends⟩ := post tr sr sat
      have srRun : sr.outcome = .running := sat.2.1
      cases hout : (runtime.bifCall t.process t.frame.point.modAtom m f vals).1 with
      | returned v =>
        simp only [hout] at step htr ends
        subst htr
        have noExit2 := ends.pending_none
        have stopped := stopped_of_ends noExit2 ends
        have re : ∀ _ : [] ++ (runtime.bifCall t.process t.frame.point.modAtom m f vals).2.2 ≠ [],
            Realized (stepEdge (resumeStep (FullSsa.step runtime code)))
              (stepEnds (resumeStep (FullSsa.step runtime code))) t ([] ++ (runtime.bifCall t.process t.frame.point.modAtom m f vals).2.2) :=
          fun _ => ⟨0, [], t, .nil t, .inr ⟨_, _, resumeStep_done step, owed_prefix htrc _ _⟩⟩
        exact .inr (MFlight.ofRun re run2 rfl (MFlight.terminal (runtime := runtime) stopped
          (fun out fin e => by
            obtain ⟨rfl, rfl⟩ := returned_ends ok.functional ok.notNonValue ends e
            exact ⟨0, [], _, t, .nil t, EndsUpTo.exact (resumeStep_done step), owed_ends htrc _ _⟩)
          re (.inl ⟨_, _, ends⟩) (Run.guard_end run2 srRun stopped) (Run.wkAt_end run2 srRun stopped) (3, 0)))
      | raised e =>
        simp only [hout] at step htr ends
        subst htr
        have noExit2 := ends.pending_none
        have stopped := stopped_of_ends noExit2 ends
        have re : ∀ _ : [] ++ (runtime.bifCall t.process t.frame.point.modAtom m f vals).2.2 ≠ [],
            Realized (stepEdge (resumeStep (FullSsa.step runtime code)))
              (stepEnds (resumeStep (FullSsa.step runtime code))) t ([] ++ (runtime.bifCall t.process t.frame.point.modAtom m f vals).2.2) :=
          fun _ => ⟨0, [], t, .nil t, .inr ⟨_, _, resumeStep_done step, owed_prefix htrc _ _⟩⟩
        exact .inr (MFlight.ofRun re run2 rfl (MFlight.terminal (runtime := runtime) stopped
          (fun out fin e' => by
            obtain ⟨ho, hf⟩ :=
              tail_raised_ends ok.abiOk.noClassZero ok.functional ok.notNonValue noExit2 stopped ends e'
            refine ⟨0, [], trc ++ (runtime.bifCall t.process t.frame.point.modAtom m f vals).2.2 ++ out, t,
              .nil t, ⟨_, _, resumeStep_done step, ?_, hf⟩, owed_ends' htrc _ _⟩
            simp only [List.map_append, ho])
          re (.inl ⟨_, _, ends⟩) (Run.guard_end run2 srRun stopped) (Run.wkAt_end run2 srRun stopped) (3, 0))))
  exact MFlight.ofRun (fun h => (h rfl).elim) run rfl callAt

end Rows

end BeamcProofs.Sim.F0

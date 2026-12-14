import BeamcProofs.RouteB.E2.Control
import BeamcProofs.RouteB.E2.Barrier
import BeamcProofs.RouteB.E2.Apply
import BeamcProofs.RouteB.Checker.MachInv
import BeamcProofs.CertCheck.Coh
import BeamcProofs.Sim.MachEv

/-!
# E2 glue: what the machine does on L1's producer patterns (statement Draft, P1 12-14 20:54)

The producer half (`Control` / `Barrier` / `Apply`, #1618 / #1623 / #1627) says which segment
rows `segprod.one_op` emits for an op. This file states, per pattern, what the **machine**
(`MachEvStep` / `MachEv.Ends`) does from a state at that op, in the vocabulary the walk consumes:

* **steps** (T13): `StepEffect` over the segment arena (V2's `MachInv`), `Pins` kept;
* **ends** (T10, T4 edges): the end's words are `evalW` of the end's nodes at the reads before the
  op, so with `Coh` (`HoldsM.regs`: `RegHolds st r x → R.reg r = ρ x`) the returned / passed word
  is `ρ` of the checker's node (LV's `exit_sound`, rule 10, E 12-16 18:00);
* **barriers** (T7 / T8 / T9 `Send`): the machine's call outcome from the barrier's op to the op
  after it, the three cases P1 rules for rule 6: returned, raised (both resuming at the next op,
  live roots `Relocated` when the call collects), or no return (an `Ends` / `Halts` /
  `StackExit` inside). P1 composes it with `walk_coh`'s `bar` parameter.

Statement Draft: the proofs are `sorry` on this branch only; nothing here goes into a PR before
every `sorry` is gone.
-/

namespace BeamcProofs.RouteB.E2.Glue

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {tbl : MachEv.AbiTable W} {runtime : Runtime W}

/-! ## The common context -/

/-- The producer's register roles are the architecture's (`mach::reg_info`): SP, `ctx`, the
return register, the argument registers. -/
structure RegsAgree (arch : MachEv.Arch) (ri : mach_verify.segprod.Regs) : Prop where
  sp : ri.sp.val = arch.spReg
  ctx : ri.ctx.val = arch.ctxReg
  cret : ri.cret.val = arch.retReg
  args : ri.args.val.map (·.val) = arch.cArgs
  ret0 : ri.rets.val[0]?.map (·.val) = some arch.retReg

/-- The machine state `s` is at op `pos` of a running function whose ops are the producer's
`mf`. -/
structure At (prog : MachEv.Prog) (mf : BeamcCore.Mach.mach.PhysMachFunction) (s : State W)
    (pos : Std.Usize) : Prop where
  ops : prog.funcs[s.func]? = some mf.ops.val
  pc : s.m.pc = pos.val
  running : s.outcome = .running

/-- The producer's SP offset as the machine word `Pins` adds to the entry SP. -/
def spWord (sp : Std.I64) : BitVec 64 := BitVec.ofInt 64 sp.val

/-- The machine word of boxed-call argument `j` (`mach.rs` `arg_loc`): an argument register, then
the `ctx` x registers. Beyond them (`x_extra`, nparams → 256) once K2's `XEntryPost` reads it. -/
def argWord (arch : MachEv.Arch) (abi : MachEv.Abi) (s : State W) (j : Nat) : BitVec 64 :=
  match arch.cArgs[j]? with
  | some r => s.m.regs r
  | none => ctxWord abi s (.xReg (j - arch.cArgs.length))

/-! ## T10: exits -/

/-- **T10 `Ret`, the returned word.** The segment ends `Return vals`; with one return value, its
node evaluates at the reads before the op (any coherent ρ) to the machine's return register, the
word `ret` / `retTop` return. -/
theorem ret_word {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs atoms} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {sp : Std.I64}
    {start on_path first prev sub o p' ar' sp' on' first' prev' sub'}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Ret pos sp start on_path first prev sub =
      ok (.Ok o, p', ar', sp', on', first', prev', sub'))
    (ra : RegsAgree arch p.ri) (n1 : mf.nrets.val = 1)
    {s : State W} (at_ : At prog mf s pos) {E : WEnv} {ρ : Nat → BitVec 64}
    (pv : PathVal (wArena ar') E ρ) :
    ∃ vals i, p'.ends.val = p.ends.val ++ [(i, .Return vals)] ∧
      ∃ v, vals.val = [v] ∧
        s.m.regs arch.retReg = evalW (wArena ar') E ρ (Reads.ofState s.m) (v.val + 1) v.val := by
  sorry

/-- **T10 `Ret`, with `Coh`** (the shape LV's `exit_sound` reads): the checker's node `x` that its
register table gives the return register is the returned word. -/
theorem ret_word_coh {R : Reads} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : BeamcProofs.CertCheck.Coh.Coh R ar st E ρ φ)
    {s : State W} (hR : R = Reads.ofState s.m) {x : Nat} (hx : RegHolds st arch.retReg x) :
    s.m.regs arch.retReg = ρ x := by
  subst hR; exact hc.hm.regs _ _ hx

/-- **T10 `TailJmpFunc f`, the passed words.** The segment ends `TailCall (Direct f) [] args` with
`args.length = sigs[f].1`; argument `j`'s node evaluates at the reads before the op to the word in
`f`'s argument location `j` (`argWord`), which `tailFunc`'s `TailPost` hands `f` unchanged. -/
theorem tailJmpFunc_words {p : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs atoms} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pos : Std.Usize} {sp : Std.I64} {func : Std.U32}
    {start on_path first prev sub o p' ar' sp' on' first' prev' sub'}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpFunc func) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub'))
    (ra : RegsAgree arch p.ri) {s : State W} (at_ : At prog mf s pos) {E : WEnv}
    {ρ : Nat → BitVec 64} (pins : Pins arch.spReg arch.ctxReg (spWord sp) E (Reads.ofState s.m))
    (pv : PathVal (wArena ar') E ρ) :
    ∃ np nr, sigs.val[func.val]? = some (np, nr) ∧
    ∃ args i, p'.ends.val = p.ends.val ++
        [(i, .TailCall (.Direct func) (alloc.vec.Vec.new Std.U64) args)] ∧
      args.val.length = np.val ∧
      ∀ j (hj : j < args.val.length),
        argWord arch abi s j =
          evalW (wArena ar') E ρ (Reads.ofState s.m) (args.val[j].val + 1) args.val[j].val := by
  sorry

/-- **T10 `Trap`**: the machine's only edge at a `Trap` is to `fault` (`MachEvStep.trap`), which
has no edge and no end: the segment's `Unreachable` end is never followed by a run that goes on. -/
theorem trap_faults {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize} {s : State W}
    (at_ : At prog mf s pos) (op : mf.ops.val[pos.val]? = some .Trap) {tr s'}
    (st : MachEvStep arch abi prog tbl runtime s tr s') :
    tr = [] ∧ s'.outcome = .fault := by
  have hop : prog.opAt s.func s.m.pc = some .Trap := by
    simp [MachEv.Prog.opAt, at_.ops, at_.pc, op]
  have hpc : mf.ops.val[s.m.pc]? = some .Trap := by rw [at_.pc]; exact op
  cases st with
  | localOp hr hf hs hk =>
    rw [at_.ops] at hf; cases hf
    cases hs <;> simp_all
  | rtCall hr hc _ _ => simp [MachEv.AbiTable.calleeAt, hop] at hc
  | trap => exact ⟨rfl, rfl⟩
  | _ => simp_all

/-! ## T4: edges -/

theorem opAt_of {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize} {s : State W}
    (at_ : At prog mf s pos) {op : beamc_core.mach.MachOp} (h : mf.ops.val[pos.val]? = some op) :
    prog.opAt s.func s.m.pc = some op := by
  simp [MachEv.Prog.opAt, at_.ops, at_.pc, h]

theorem reads_goto (m : BeamcProofs.Sim.MState) (k : Nat) :
    Reads.ofState (m.goto k) = Reads.ofState m := rfl

theorem reads_adv (m : BeamcProofs.Sim.MState) : Reads.ofState m.adv = Reads.ofState m := rfl

theorem condition_ofState (m : BeamcProofs.Sim.MState) (c : beamc_core.mach.Cond) :
    (Reads.ofState m).condition c = m.condition c := by
  cases c <;> rfl

/-- **T4 `Jmp L`**: the machine's step goes to a `Label L` op and keeps every read. -/
theorem jmp_step {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize} {label : Std.U32}
    {s : State W} (at_ : At prog mf s pos) (op : mf.ops.val[pos.val]? = some (.Jmp label)) {tr s'}
    (st : MachEvStep arch abi prog tbl runtime s tr s') :
    tr = [] ∧ s'.func = s.func ∧ mf.ops.val[s'.m.pc]? = some (.Label label) ∧
      Reads.ofState s'.m = Reads.ofState s.m := by
  have hop := opAt_of at_ op
  have hpc : mf.ops.val[s.m.pc]? = some (.Jmp label) := by rw [at_.pc]; exact op
  cases st with
  | localOp hr hf hs hk =>
    rw [at_.ops] at hf; cases hf
    cases hs <;> simp_all [LabelAt, MState.goto, Reads.ofState]
  | rtCall hr hc _ _ => simp [MachEv.AbiTable.calleeAt, hop] at hc
  | _ => simp_all

/-- **T4 a `Label`** (fall-through): the machine's step goes to the next op and keeps every read. -/
theorem label_step {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize} {l : Std.U32}
    {s : State W} (at_ : At prog mf s pos) (op : mf.ops.val[pos.val]? = some (.Label l)) {tr s'}
    (st : MachEvStep arch abi prog tbl runtime s tr s') :
    tr = [] ∧ s'.func = s.func ∧ s'.m.pc = pos.val + 1 ∧ Reads.ofState s'.m = Reads.ofState s.m := by
  have hop := opAt_of at_ op
  have hpos := at_.pc
  have hpc : mf.ops.val[s.m.pc]? = some (.Label l) := by rw [at_.pc]; exact op
  cases st with
  | localOp hr hf hs hk =>
    rw [at_.ops] at hf; cases hf
    cases hs <;> simp_all [MState.adv, Reads.ofState]
  | rtCall hr hc _ _ => simp [MachEv.AbiTable.calleeAt, hop] at hc
  | _ => simp_all

/-- **T4 `Jcc cond L`, the branch**: the producer's branch node `c = SetCC(cond, InFlags, InFlags)`
evaluates at the reads before the op to the condition the machine takes: the step goes to a
`Label L` op when it is `1`, to the next op when it is `0`, and keeps every read. -/
theorem jcc_step {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pos : Std.Usize} {cond : beamc_core.mach.Cond} {label : Std.U32} {c f : Std.U32} {code : Std.U8}
    (hc : ar'.nodes.val[c.val]? = some (.SetCC code f f)) (hcode : ssa_sym.sym.cond_code cond = ok code)
    (hf : (wArena ar')[f.val]? = some .InFlags)
    {s : State W} (at_ : At prog mf s pos) (op : mf.ops.val[pos.val]? = some (.Jcc cond label))
    {E : WEnv} {ρ : Nat → BitVec 64} {tr s'} (st : MachEvStep arch abi prog tbl runtime s tr s') :
    tr = [] ∧ s'.func = s.func ∧ Reads.ofState s'.m = Reads.ofState s.m ∧
      ∃ b, (Reads.ofState s.m).condition cond = some b ∧
        evalW (wArena ar') E ρ (Reads.ofState s.m) (c.val + 1) c.val = boolWord b ∧
        (if b then mf.ops.val[s'.m.pc]? = some (.Label label) else s'.m.pc = pos.val + 1) := by
  have hop := opAt_of at_ op
  have hpos := at_.pc
  have hpc : mf.ops.val[s.m.pc]? = some (.Jcc cond label) := by rw [hpos]; exact op
  have hcw : (wArena ar')[c.val]? = some (.SetCC code f f) := by
    rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hc]
    simp [ofExtractedLeaf, decodeLeaf, ofExtracted]
  have hcc : condOfCode code.val = some cond := by
    cases cond <;> simp only [ssa_sym.sym.cond_code] at hcode <;>
      (have e := Result.ok_injective hcode; subst e; rfl)
  have hev : ∀ R : Reads, evalW (wArena ar') E ρ R (c.val + 1) c.val = optWord (R.condition cond) := by
    intro R
    simp [evalW, evalNode, hcw, hcc, isFlagsLeaf, u, hf]
  cases st with
  | localOp hr hf' hs hk =>
    rw [at_.ops] at hf'; cases hf'
    cases hs
    case jccTaken =>
      rename_i c' l' k h1 h2 h3
      rw [hpc] at h1
      simp only [Option.some.injEq, beamc_core.mach.MachOp.Jcc.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      refine ⟨rfl, rfl, rfl, true, by rw [condition_ofState]; exact h2, ?_, ?_⟩
      · rw [hev, condition_ofState, h2]; rfl
      · exact h3
    case jccNot =>
      rename_i c' l' h1 h2
      rw [hpc] at h1
      simp only [Option.some.injEq, beamc_core.mach.MachOp.Jcc.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      refine ⟨rfl, rfl, rfl, false, by rw [condition_ofState]; exact h2, ?_, ?_⟩
      · rw [hev, condition_ofState, h2]; rfl
      · show s.m.pc + 1 = pos.val + 1
        rw [hpos]
    all_goals simp_all
  | rtCall hr hc _ _ => simp [MachEv.AbiTable.calleeAt, hop] at hc
  | _ => simp_all

/-! ## T13: `CallRt BifCmp` -/

/-- **T13 `CallRt BifCmp`**: the `rtCall` edge under R-RT-BifCmp (`BifCmpResult`, W_TERM_CMP)
is the `Float` step's effect: `cret` gets the `TermCmp` node's word, the other caller-saved
registers and the flags are clobbered, the callee-saved registers, SP / `ctx` and memory kept;
`Pins` kept. -/
theorem bifCmp_effect {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs atoms} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {sp : Std.I64} {k : Std.U32}
    {start on_path first prev sub o p' ar' sp' on' first' prev' sub'}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BifCmp k) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub'))
    (ra : RegsAgree arch p.ri) {s : State W} (at_ : At prog mf s pos) {E : WEnv}
    (pins : Pins arch.spReg arch.ctxReg (spWord sp) E (Reads.ofState s.m)) {tr s'}
    (st : MachEvStep arch abi prog tbl runtime s tr s') :
    ∃ ws, o = .Step .Float ws ∧
      StepEffect (wArena ar') E (Reads.ofState s.m) (Reads.ofState s'.m) ws.val ∧
      Pins arch.spReg arch.ctxReg (spWord sp) E (Reads.ofState s'.m) ∧
      tr = [] ∧ s'.func = s.func ∧ s'.m.pc = pos.val + 1 := by
  sorry

/-! ## Barriers (T7 / T8 / T9 `Send`): the call outcome -/

/-- Runs of the machine: the trace is the concatenation of the edges'. -/
inductive Run (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (tbl : MachEv.AbiTable W)
    (runtime : Runtime W) : State W → Trace → State W → Prop where
  | refl (s) : Run arch abi prog tbl runtime s [] s
  | step {s tr s' tr' s''} : MachEvStep arch abi prog tbl runtime s tr s' →
      Run arch abi prog tbl runtime s' tr' s'' → Run arch abi prog tbl runtime s (tr ++ tr') s''

/-- **What a barrier's call does** (P1's rule 6/10 ruling): from `s` at the call op, every run
that comes back to the op after it, in the same function and frames, resumes there either with a
returned word (`ret` is not `THE_NON_VALUE`) or raised (`THE_NON_VALUE` and the exception
`ExcOf`); SP and `ctx` are kept, every callee-saved register and every stack word outside the
call's written slots is kept, and when the call collects only `Relocated` (`collects`). The third
case, no return, is the runs that end (`MachEv.Ends`), halt (`Halts`) or exit on the stack
(`StackExit`) before coming back: not this predicate's (the walk stops there). -/
structure CallBack (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (collects : Bool) (k liveX : Nat) (s s' : State W) : Prop where
  pc : s'.m.pc = s.m.pc + 1
  func : s'.func = s.func
  frames : s'.frames = s.frames
  running : s'.outcome = .running
  sp : s'.m.regs arch.spReg = s.m.regs arch.spReg
  ctx : s'.m.regs arch.ctxReg = s.m.regs arch.ctxReg
  csrs : collects = false → ∀ r ∈ arch.csrs, s'.m.regs r = s.m.regs r
  kept : collects = false → ReprKept arch prog s s'
  relocated : collects = true → Relocated arch abi prog k liveX s s'
  outcome : (s'.m.regs arch.retReg ≠ theNonValue ∧
      ∃ v, FullRepr (heapView arch prog s') (s'.m.regs arch.retReg) v) ∨
    (s'.m.regs arch.retReg = theNonValue ∧ ∃ e, ExcOf arch abi prog s' e)

/-- The first return of a run to the op after `s`'s, in `s`'s function and frames. -/
def BackAt (s s' : State W) : Prop :=
  s'.func = s.func ∧ s'.frames = s.frames ∧ s'.m.pc = s.m.pc + 1

/-- **T7 `CallFunc f`** (a compiled function): the segment's `Barrier B_CALL_DIRECT [f] args` step;
the callee's arguments are the barrier's `args` words (`argWord` = `evalW` of each node at the reads
before the op), and every run back to the next op is a `CallBack` (non-collecting: a compiled
callee is a Mach function, its own collections are inside the run and keep the caller's roots
`Relocated`, so `collects := true`). -/
theorem callFunc_back {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs atoms} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {sp : Std.I64}
    {func k : Std.U32} (direct : func.val < 4294967040)
    {start on_path first prev sub o p' ar' sp' on' first' prev' sub'}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc func k) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub'))
    (ra : RegsAgree arch p.ri) {s : State W} (at_ : At prog mf s pos) {E : WEnv}
    {ρ : Nat → BitVec 64} (pins : Pins arch.spReg arch.ctxReg (spWord sp) E (Reads.ofState s.m))
    (pv : PathVal (wArena ar') E ρ) :
    ∃ imm args ws, o = .Step (.Barrier mach_verify.segprod.B_CALL_DIRECT imm args) ws ∧
      (∀ j (hj : j < args.val.length), argWord arch abi s j =
        evalW (wArena ar') E ρ (Reads.ofState s.m) (args.val[j].val + 1) args.val[j].val) ∧
      ∀ (tr : Trace) s', Run arch abi prog tbl runtime s tr s' → BackAt s s' →
        (∀ (tr₁ : Trace) s₁ (tr₂ : Trace), tr = tr₁ ++ tr₂ → Run arch abi prog tbl runtime s tr₁ s₁ → BackAt s s₁ →
          s₁ = s') →
        CallBack arch abi prog true (s.m.pc + 1) (prog.nparams func.val) s s' := by
  sorry

/-- **T9 `CallRt Send`** and **T8** (`call_bif_direct`, `ApplyMfaPacked` + `CallInd`): one `rtCall`
edge (or the resolver's edge then the x-entry call) back to the next op, a `CallBack` with the
row's `collects`. Stated per op once T7's shape is agreed (same conclusion, the row's `collects`
and `liveX`). -/
theorem send_back {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs atoms} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {sp : Std.I64} {k : Std.U32}
    {start on_path first prev sub o p' ar' sp' on' first' prev' sub'}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .Send k) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub'))
    (ra : RegsAgree arch p.ri) {s : State W} (at_ : At prog mf s pos) {tr s'}
    (st : MachEvStep arch abi prog tbl runtime s tr s') :
    (tbl.row (.rt .Send)).resumes = .next →
    CallBack arch abi prog (tbl.row (.rt .Send)).collects (s.m.pc + 1)
      ((tbl.row (.rt .Send)).liveX s.m) s s' := by
  sorry

end BeamcProofs.RouteB.E2.Glue

import BeamcProofs.RouteB.Checker.SegEnds

/-!
# The exits of a segment, the machine side (E2 T10, L1 12-14)

At an `End` op the machine takes exactly the exit edge: `Ret` returns to the caller's frame
(`ret`) or, in the entry function, to the boot trampoline (`retTop`, then `MachEv.Ends`);
`TailJmpFunc f` enters `f` (`tailFunc`); `Trap` faults. No local step, runtime row or other edge
leaves these ops (`MachStep` has none of them; `calleeAt` is `none` there).
-/

namespace BeamcProofs.RouteB.Checker.ExitEffect

open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.Checker.SegEnds
open BeamcProofs.Top (RelSeg)

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}

theorem ops_at {f pc : Nat} {op : beamc_core.mach.MachOp} {ops : List beamc_core.mach.MachOp}
    (hop : prog.opAt f pc = some op) (hops : prog.funcs[f]? = some ops) : ops[pc]? = some op := by
  simpa [Prog.opAt, hops] using hop

/-- No local step at an exit op. -/
theorem no_local {ops : List beamc_core.mach.MachOp} {m m' : MState} (st : MachStep ops m m')
    (hop : ops[m.pc]? = some .Ret ∨ ops[m.pc]? = some .Trap ∨
      ∃ f, ops[m.pc]? = some (.TailJmpFunc f)) : False := by
  rcases hop with h | h | ⟨f, h⟩ <;> cases st <;> simp_all

/-- No runtime row at an exit op. -/
theorem no_callee {s : State W} {c : Callee}
    (hop : prog.opAt s.func s.m.pc = some .Ret ∨ prog.opAt s.func s.m.pc = some .Trap ∨
      ∃ f, prog.opAt s.func s.m.pc = some (.TailJmpFunc f))
    (hc : tbl.calleeAt prog s.func s.m.pc = some c) : False := by
  unfold AbiTable.calleeAt at hc
  rcases hop with h | h | ⟨f, h⟩ <;> rw [h] at hc <;> cases hc

/-- **T10, `Ret` in a callee**: the one edge returns to the caller's frame. -/
theorem ret_exit {s : State W} {tr : Trace} {s' : State W} {fr : MachFrame} {rest : List MachFrame}
    (hop : prog.opAt s.func s.m.pc = some .Ret) (frames : s.frames = fr :: rest)
    (step : MachEvStep arch abi prog tbl runtime s tr s') :
    tr = [] ∧ ExitStep arch abi prog tbl runtime s [] (some s') none ∧ s'.func = fr.func ∧
      s'.frames = rest := by
  have hstep := step
  cases step
  case ret =>
    refine ⟨rfl, .ret (fr := fr) hop ?_ hstep, ?_, ?_⟩ <;> simp_all
  all_goals first
    | exact (no_local (by assumption) (.inl (ops_at hop (by assumption)))).elim
    | exact (no_callee (.inl hop) (by assumption)).elim
    | (exfalso; simp_all; done)

/-- **T10, `Ret` in the entry function**: the one edge returns to the boot trampoline; the
function then ends as `MachEv.Ends` says. -/
theorem retTop_exit {s : State W} {tr : Trace} {s' : State W}
    (hop : prog.opAt s.func s.m.pc = some .Ret) (frames : s.frames = [])
    (step : MachEvStep arch abi prog tbl runtime s tr s') :
    tr = [] ∧ s'.outcome = .returned (s.m.regs arch.retReg) ∧
      ∀ tr' fin, MachEv.Ends arch abi prog tbl s' tr' fin →
        ExitStep arch abi prog tbl runtime s tr' none (some fin) := by
  have hstep := step
  cases step
  case retTop =>
    exact ⟨rfl, rfl, fun tr' fin ends => .ends hop frames hstep ends⟩
  all_goals first
    | exact (no_local (by assumption) (.inl (ops_at hop (by assumption)))).elim
    | exact (no_callee (.inl hop) (by assumption)).elim
    | (exfalso; simp_all; done)

/-- **T10, `TailJmpFunc f`**: the one edge enters `f`. -/
theorem tail_exit {s : State W} {tr : Trace} {s' : State W} {f : Aeneas.Std.U32}
    (hop : prog.opAt s.func s.m.pc = some (.TailJmpFunc f))
    (step : MachEvStep arch abi prog tbl runtime s tr s') :
    tr = [] ∧ ExitStep arch abi prog tbl runtime s [] (some s') none ∧ s'.func = f.val := by
  have hstep := step
  cases step
  case tailFunc =>
    refine ⟨rfl, .tail (f := f) hop hstep ?_, ?_⟩ <;> simp_all
  all_goals first
    | exact (no_local (by assumption) (.inr (.inr ⟨f, ops_at hop (by assumption)⟩))).elim
    | exact (no_callee (.inr (.inr ⟨f, hop⟩)) (by assumption)).elim
    | (exfalso; simp_all; done)

/-- **T10, `Trap`**: the one edge faults; the function ends with no final. -/
theorem trap_exit {s : State W} {tr : Trace} {s' : State W}
    (hop : prog.opAt s.func s.m.pc = some .Trap)
    (step : MachEvStep arch abi prog tbl runtime s tr s') :
    tr = [] ∧ s'.outcome = .fault ∧ ExitStep arch abi prog tbl runtime s [] none none := by
  cases step
  case trap => exact ⟨rfl, rfl, .trap hop⟩
  all_goals first
    | exact (no_local (by assumption) (.inr (.inl (ops_at hop (by assumption))))).elim
    | exact (no_callee (.inr (.inl hop)) (by assumption)).elim
    | (exfalso; simp_all; done)

/-! ## Runtime rows (T6 cold path, T8, T9) -/

/-- The ops a runtime row stands at. -/
theorem callee_op {s : State W} {c : Callee} (hc : tbl.calleeAt prog s.func s.m.pc = some c) :
    (∃ sym k, prog.opAt s.func s.m.pc = some (.CallRt sym k)) ∨
      (∃ fr, prog.opAt s.func s.m.pc = some (.GrowStack fr)) ∨
      (∃ g sp t, prog.opAt s.func s.m.pc = some (.CallFunc g sp) ∧ tbl.thunkOf g.val = some t) := by
  unfold AbiTable.calleeAt at hc
  split at hc
  · rename_i sym k h; exact .inl ⟨sym, k, h⟩
  · rename_i fr h; exact .inr (.inl ⟨fr, h⟩)
  · rename_i g sp h
    cases ht : tbl.thunkOf g.val with
    | none => rw [ht] at hc; cases hc
    | some t => exact .inr (.inr ⟨g, sp, t, h, ht⟩)
  · cases hc

/-- **T6 (cold path) / T8 / T9: at a runtime row's op the one edge is the row's** (`RowStep`). -/
theorem row_step {s : State W} {tr : Trace} {s' : State W} {c : Callee}
    (hc : tbl.calleeAt prog s.func s.m.pc = some c)
    (step : MachEvStep arch abi prog tbl runtime s tr s') :
    RowStep arch abi prog runtime tbl c s tr s' := by
  have op := callee_op hc
  cases step
  case rtCall =>
    rename_i c' _ hc' site sat
    rw [hc] at hc'
    obtain rfl := Option.some.inj hc'
    exact ⟨site, sat⟩
  case localOp =>
    rename_i ops m' _ hops st _
    exfalso
    rcases op with ⟨sym, k, h⟩ | ⟨fr, h⟩ | ⟨g, sp, t, h, -⟩ <;>
      (have := ops_at h hops; cases st <;> simp_all)
  all_goals
    exfalso
    rcases op with ⟨sym, k, h⟩ | ⟨fr, h⟩ | ⟨g, sp, t, h, ht⟩ <;> simp_all

/-! ## A direct call and its return (T7) -/

/-- The `callFunc` edge at a `CallFunc f` to a compiled function: the callee's activation, the
caller's frame pushed, SP lowered by the return address. -/
theorem callFunc_enter {s : State W} {tr : Trace} {s1 : State W} {f sp : Aeneas.Std.U32}
    (hop : prog.opAt s.func s.m.pc = some (.CallFunc f sp)) (noThunk : tbl.thunkOf f.val = none)
    (step : MachEvStep arch abi prog tbl runtime s tr s1) :
    tr = [] ∧ s1.func = f.val ∧
      s1.frames = ⟨s.func, s.m.pc + 1, s1.m.regs arch.spReg⟩ :: s.frames ∧
      s1.m.regs arch.spReg = s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush ∧
      (∀ r, r ∉ arch.havoc → r ≠ arch.spReg → arch.raReg ≠ some r → s1.m.regs r = s.m.regs r) ∧
      s1.stackTop = s.stackTop ∧ s1.stackLo = s.stackLo ∧ s1.proc = s.proc := by
  have callee : tbl.calleeAt prog s.func s.m.pc = none := by
    unfold AbiTable.calleeAt; rw [hop]; simp [noThunk]
  cases step
  case callFunc =>
    rename_i f' sp' m' _ hop' _ _ _ post
    rw [hop] at hop'
    obtain ⟨rfl, rfl⟩ : f = f' ∧ sp = sp' := by simpa using hop'
    obtain ⟨hsp, -, keep, -⟩ := post
    exact ⟨rfl, rfl, rfl, hsp, keep, rfl, rfl, rfl⟩
  case rtCall => rename_i hc _ _; rw [callee] at hc; cases hc
  case localOp =>
    rename_i ops m' _ hops st _
    exfalso
    have := ops_at hop hops
    cases st <;> simp_all
  all_goals (exfalso; simp_all)

/-- The two edges of a direct call (`callFunc` in, the callee's `Ret` out) and what the callee
keeps give `CallBack`; `callBack` adds the callee's run between them. The machine enters `f`
(`callFunc`), runs the callee to the `Ret` that pops the caller's frame, and returns (`ret`). What the callee keeps (the
CSRs and `ctx`, the stack bounds, the caller's frame words or relocated roots) is the function-level
induction's hypothesis about `f` (`CalleeOk`), given here at the callee's `Ret` (`s2`). -/
theorem callBack_edges {s s1 s2 s3 : State W} {tr : Trace} {f sp : Aeneas.Std.U32} {liveX : Nat}
    (hop : prog.opAt s.func s.m.pc = some (.CallFunc f sp)) (noThunk : tbl.thunkOf f.val = none)
    (call : MachEvStep arch abi prog tbl runtime s [] s1)
    (atRet : prog.opAt s2.func s2.m.pc = some .Ret)
    (frames2 : s2.frames = ⟨s.func, s.m.pc + 1, s1.m.regs arch.spReg⟩ :: s.frames)
    (back : MachEvStep arch abi prog tbl runtime s2 tr s3)
    (entered : s.entered = true) (env : s.m.env = prog.consts s.func)
    (noHavoc : ∀ r, r ∈ arch.csrs ∨ r = arch.ctxReg → r ∉ arch.havoc ∧ r ≠ arch.spReg)
    (kept : ∀ r, r ∈ arch.csrs ∨ r = arch.ctxReg → s2.m.regs r = s.m.regs r)
    (stack : s2.stackTop = s.stackTop ∧ s2.stackLo = s.stackLo ∧ s2.proc.ctxAddr = s.proc.ctxAddr)
    (callerStack : ∀ a, InCallerFrame arch s a → a % 8 = 0 →
      s2.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) ∨
        Loc.slot (BitVec.ofNat 64 a) ∈ machRoots arch abi prog s (s.m.pc + 1) liveX)
    (roots : ∀ l ∈ machRoots arch abi prog s (s.m.pc + 1) liveX, ∀ v,
      FullRepr (heapView arch prog s) (s.read l) v → FullRepr (heapView arch prog s3) (s3.read l) v) :
    tr = [] ∧ CallBack arch abi prog liveX s s3 := by
  obtain ⟨-, -, -, sp1, -⟩ := callFunc_enter hop noThunk call
  obtain ⟨rfl, -, func3, frames3⟩ := ret_exit atRet frames2 back
  cases back
  case ret =>
    rename_i fr rest m' running _ hframes hsp _ post
    rw [frames2] at hframes
    obtain ⟨rfl, rfl⟩ := List.cons.inj hframes
    obtain ⟨spPost, keepPost, memPost, pcPost, envPost, -⟩ := post
    refine ⟨rfl, ⟨pcPost, rfl, rfl, entered.symm, running, ?_, ?_, ?_, ?_, stack.1, stack.2.1,
      stack.2.2, ?_, roots⟩⟩
    · show m'.regs arch.spReg = s.m.regs arch.spReg
      rw [spPost, hsp, sp1]; simp
    · show m'.regs arch.ctxReg = s.m.regs arch.ctxReg
      have h := noHavoc arch.ctxReg (.inr rfl)
      rw [keepPost _ h.1 h.2, kept _ (.inr rfl)]
    · intro r hr
      have h := noHavoc r (.inl hr)
      show m'.regs r = s.m.regs r
      rw [keepPost _ h.1 h.2, kept _ (.inl hr)]
    · show m'.env = s.m.env
      rw [envPost, env]
    · intro a inFrame aligned
      show m'.mem.read64 _ = _ ∨ _
      rw [memPost]
      exact callerStack a inFrame aligned
  all_goals first
    | exact (no_local (by assumption) (.inl (ops_at atRet (by assumption)))).elim
    | exact (no_callee (.inl atRet) (by assumption)).elim
    | (exfalso; simp_all; done)

/-- **T7: a direct call comes back** (`CallBack`), with the run: the `callFunc` edge, the callee's
run `trC` (`CalleeOk f`'s returning branch), and the `ret` edge are one run of trace `trC` from the
call to the op after it. `callerStack` is about the callee's last state `s2` (the `ret` edge
writes no memory), `roots` about the state after the return `s3`. -/
theorem callBack {s s1 s2 s3 : State W} {tr trC : Trace} {n : Nat} {f sp : Aeneas.Std.U32}
    {liveX : Nat}
    (hop : prog.opAt s.func s.m.pc = some (.CallFunc f sp)) (noThunk : tbl.thunkOf f.val = none)
    (call : MachEvStep arch abi prog tbl runtime s [] s1)
    (calleeRun : RelSeg (MachEvStep arch abi prog tbl runtime) s1 n trC s2)
    (atRet : prog.opAt s2.func s2.m.pc = some .Ret)
    (frames2 : s2.frames = ⟨s.func, s.m.pc + 1, s1.m.regs arch.spReg⟩ :: s.frames)
    (back : MachEvStep arch abi prog tbl runtime s2 tr s3)
    (entered : s.entered = true) (env : s.m.env = prog.consts s.func)
    (noHavoc : ∀ r, r ∈ arch.csrs ∨ r = arch.ctxReg → r ∉ arch.havoc ∧ r ≠ arch.spReg)
    (kept : ∀ r, r ∈ arch.csrs ∨ r = arch.ctxReg → s2.m.regs r = s.m.regs r)
    (stack : s2.stackTop = s.stackTop ∧ s2.stackLo = s.stackLo ∧ s2.proc.ctxAddr = s.proc.ctxAddr)
    (callerStack : ∀ a, InCallerFrame arch s a → a % 8 = 0 →
      s2.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) ∨
        Loc.slot (BitVec.ofNat 64 a) ∈ machRoots arch abi prog s (s.m.pc + 1) liveX)
    (roots : ∀ l ∈ machRoots arch abi prog s (s.m.pc + 1) liveX, ∀ v,
      FullRepr (heapView arch prog s) (s.read l) v → FullRepr (heapView arch prog s3) (s3.read l) v) :
    RelSeg (MachEvStep arch abi prog tbl runtime) s (n + 2) trC s3 ∧
      CallOutcome arch abi prog tbl runtime liveX s trC := by
  obtain ⟨rfl, cb⟩ := callBack_edges hop noThunk call atRet frames2 back entered env noHavoc kept stack
    callerStack roots
  have run : RelSeg (MachEvStep arch abi prog tbl runtime) s (n + 2) trC s3 := by
    have tail := calleeRun.append (RelSeg.cons back (RelSeg.nil s3))
    have whole := RelSeg.cons call tail
    simpa using whole
  exact ⟨run, .back run cb⟩

/-- The callee registers `CallBack.csrs` / `.ctx` read are outside x86-64's havoc set and not SP. -/
theorem x86_noHavoc : ∀ r, r ∈ Arch.x86.csrs ∨ r = Arch.x86.ctxReg →
    r ∉ Arch.x86.havoc ∧ r ≠ Arch.x86.spReg := by
  intro r h
  simp only [Arch.x86] at h ⊢
  rcases h with h | rfl
  · simp at h; rcases h with rfl | rfl | rfl <;> decide
  · decide

end BeamcProofs.RouteB.Checker.ExitEffect

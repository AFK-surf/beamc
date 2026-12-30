import BeamcProofs.Sim.F0.Det

/-!
# E2-APPLYMFA-RESTATE, the machine half: the resolver's tail is one call

T8's builtin path (`segprod` T8, `resolver_call_at`) is
`CallFunc ApplyMfaPacked; CmpRI cret, 0; Jcc Eq prop; CallInd cret`. The resolver row
(`RowSem.applyMfa`, the builtin branch) runs the BIF and returns `beamc_xret` in `cret` with the
result in `x_regs[0]`. This file proves what the three ops after it do on `MachEv`:

* `step_cmpRI`, `step_jccNot`, `step_callXret`: the only edges at those ops (the compare, the
  untaken `Jcc`, the call to `beamc_xret`);
* `xret_tail`: with `cret = beamc_xret ≠ 0`, the three edges emit nothing, keep the function, the
  frames, the outcome, the process, SP and every register but the return register (and what a call
  havocs), and leave `x_regs[0]` in the return register at the op after the `CallInd`.

So the resolver row's edge is the call's only event, and the result is back in `cret` four ops
after the resolver: the barrier's one call (`B_CALL_BIF [m, f]` at the resolver).
-/

namespace BeamcProofs.RouteB.E2

open Aeneas Aeneas.Std beamc_core BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}

/-- The only edge at a `CmpRI`: the compare, nothing emitted. -/
theorem step_cmpRI {s s' : State W} {tr : Trace} {c : Std.U8} {imm : Std.I32}
    (hop : prog.opAt s.func s.m.pc = some (.CmpRI c imm))
    (e : MachEvStep arch abi prog tbl runtime s tr s') :
    tr = [] ∧ s' = { s with m := (s.m.setFlags (some (s.m.regs c.val, imm.bv.signExtend 64))).adv } := by
  cases e with
  | localOp _ hops h _ =>
    simp only [Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some] at hop
    cases h <;> simp_all
  | rtCall _ hc => simp [AbiTable.calleeAt, hop] at hc
  | _ => simp_all

/-- The only edge at a `Jcc` whose condition is false: the fall-through, nothing emitted. -/
theorem step_jccNot {s s' : State W} {tr : Trace} {c : mach.Cond} {l : Std.U32}
    (hop : prog.opAt s.func s.m.pc = some (.Jcc c l)) (hcond : s.m.condition c = some false)
    (e : MachEvStep arch abi prog tbl runtime s tr s') :
    tr = [] ∧ s' = { s with m := s.m.adv } := by
  cases e with
  | localOp _ hops h _ =>
    simp only [Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some] at hop
    cases h <;> simp_all
  | rtCall _ hc => simp [AbiTable.calleeAt, hop] at hc
  | _ => simp_all

/-- The only edge at a `CallInd r` with `r = beamc_xret` (no function entry): `callXret`. -/
theorem step_callXret {s s' : State W} {tr : Trace} {r : Std.U8} {n : Std.U32}
    (hop : prog.opAt s.func s.m.pc = some (.CallInd r n)) (hx : s.m.regs r.val = prog.xret)
    (hnone : prog.funcAt prog.xret = none)
    (e : MachEvStep arch abi prog tbl runtime s tr s') :
    tr = [] ∧ ∃ m₁ m', CallPost arch (prog.retAddr s.func (s.m.pc + 1)) s.m (prog.consts s.func) m₁ ∧
      RetPost arch (m₁.set arch.retReg (ctxWord abi s (.xReg 0))) (prog.consts s.func) (s.m.pc + 1) m' ∧
      s' = { s with m := m' } := by
  cases e with
  | localOp _ hops h _ => exact (F0.opAt_nonLocal hops h hop trivial).elim
  | rtCall _ hc => simp [AbiTable.calleeAt, hop] at hc
  | callInd _ hop' hf =>
    rw [hop] at hop'; cases hop'
    rw [hx, hnone] at hf; cases hf
  | callXret _ hop' _ _ _ post rpost =>
    rw [hop] at hop'; cases hop'
    exact ⟨rfl, _, _, post, rpost, rfl⟩
  | _ => simp_all

/-- **E2-APPLYMFA-RESTATE, the tail after the resolver**: from the state after the resolver row
(at the `CmpRI cret, 0`, `cret` holding `beamc_xret`), the `CmpRI`, the untaken `Jcc Eq` and the
`CallInd cret` (`callXret`) emit nothing and land at the op after the `CallInd` in the same
function and frames, with the return register holding `x_regs[0]` (the BIF's result), SP and every
register a call keeps unchanged, the process and the outcome unchanged, and the flags unknown (the
stub's return forgets them, so the resolver's compare does not reach the op after the call). -/
theorem xret_tail {s1 s2 s3 s4 : State W} {tr1 tr2 tr3 : Trace} {c : Std.U8} {l n : Std.U32}
    (hcmp : prog.opAt s1.func s1.m.pc = some (.CmpRI c 0#i32))
    (hjcc : prog.opAt s1.func (s1.m.pc + 1) = some (.Jcc .Eq l))
    (hind : prog.opAt s1.func (s1.m.pc + 2) = some (.CallInd c n))
    (hx : s1.m.regs c.val = prog.xret) (hxne : prog.xret ≠ 0) (hnone : prog.funcAt prog.xret = none)
    (hrh : arch.retReg ∉ arch.havoc) (hrs : arch.retReg ≠ arch.spReg)
    (e1 : MachEvStep arch abi prog tbl runtime s1 tr1 s2)
    (e2 : MachEvStep arch abi prog tbl runtime s2 tr2 s3)
    (e3 : MachEvStep arch abi prog tbl runtime s3 tr3 s4) :
    tr1 = [] ∧ tr2 = [] ∧ tr3 = [] ∧
      s4.m.pc = s1.m.pc + 3 ∧ s4.func = s1.func ∧ s4.frames = s1.frames ∧ s4.entered = s1.entered ∧
      s4.outcome = s1.outcome ∧ s4.proc = s1.proc ∧
      s4.stackLo = s1.stackLo ∧ s4.stackTop = s1.stackTop ∧
      s4.m.regs arch.retReg = ctxWord abi s1 (.xReg 0) ∧
      s4.m.regs arch.spReg = s1.m.regs arch.spReg ∧
      (∀ q, q ∉ arch.havoc → q ≠ arch.spReg → arch.raReg ≠ some q → q ≠ arch.retReg →
        s4.m.regs q = s1.m.regs q) ∧
      s4.m.flags = none ∧ s4.m.mulOverflow = none ∧ s4.m.xflags = none := by
  obtain ⟨rfl, rfl⟩ := step_cmpRI hcmp e1
  have hcond : ((s1.m.setFlags (some (s1.m.regs c.val, (0#i32).bv.signExtend 64))).adv).condition .Eq =
      some false := by
    simp [MState.condition, MState.setFlags, MState.adv, cmpCond]
    rw [hx]; exact hxne
  obtain ⟨rfl, rfl⟩ := step_jccNot (s := { s1 with m := _ }) hjcc hcond e2
  obtain ⟨rfl, m₁, m', post, rpost, rfl⟩ := step_callXret (s := { s1 with m := _ }) hind
    (by simp [MState.adv, MState.setFlags, hx]) hnone e3
  obtain ⟨hsp1, hmem1, hkeep1, hpc1, -, -, -, -⟩ := post
  obtain ⟨hsp2, hkeep2, -, hpc2, -, hfl, hmo, hxf⟩ := rpost
  have hctx : ctxWord abi { s1 with m := (((s1.m.setFlags
      (some (s1.m.regs c.val, (0#i32).bv.signExtend 64))).adv).adv) } (.xReg 0) =
      ctxWord abi s1 (.xReg 0) := rfl
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, hfl, hmo, hxf⟩
  · simp only at hpc2 ⊢; rw [hpc2]; simp [MState.adv, MState.setFlags]
  · show m'.regs arch.retReg = _
    rw [hkeep2 _ hrh hrs]
    simp [MState.set]
    rfl
  · show m'.regs arch.spReg = _
    rw [hsp2]
    simp only [MState.set]
    rw [Function.update_of_ne (Ne.symm hrs), hsp1]
    simp [MState.adv, MState.setFlags]
  · intro q hq1 hq2 hq3 hq4
    show m'.regs q = _
    rw [hkeep2 q hq1 hq2]
    simp only [MState.set]
    rw [Function.update_of_ne hq4, hkeep1 q hq1 hq2 hq3]
    simp [MState.adv, MState.setFlags]

/-- **The resolver row's builtin branch** (`RowSem.applyMfa`, R-RT-ApplyMfaPacked): at a builtin
target, the row's edge leaves `beamc_xret` in the return register (the BIF returned, its result in
`x_regs[0]`) or `0` with a pending exception (it raised). -/
theorem applyMfa_builtin_ret {sig} {row : AbiRow} {s s' : State W} {tr : Trace}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {m f a : Nat}
    (h : RowSat arch abi prog runtime sig row s tr s') (hsem : row.sem = .applyMfa (.packed unpack) exportOf)
    (hm : unpack (arch.arg s.m 1) = some (m, f, a))
    (hb : F0Builtin (prog.atomName m) (prog.atomName f) a) :
    (s'.m.regs arch.retReg = prog.xret ∧ ∃ v, FullRepr (heapView arch prog s') (ctxWord abi s' (.xReg 0)) v) ∨
      (s'.m.regs arch.retReg = 0 ∧ ∃ e, ExcOf arch abi prog s' e) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hs, -⟩ := h
  rw [hsem] at hs
  simp only [RowSem.holds] at hs
  obtain ⟨m', f', a', hm', hs⟩ := hs
  rw [hm] at hm'
  simp only [Option.some.injEq, Prod.mk.injEq] at hm'
  obtain ⟨rfl, rfl, rfl⟩ := hm'
  by_cases ha : a < abi.xMax
  · simp only [ha, ↓reduceIte, resolveMfa, hb, true_or] at hs
    obtain ⟨-, -, vals, outcome, -, -, -, hout⟩ := hs
    cases outcome with
    | returned v => exact .inl ⟨hout.1, v, hout.2⟩
    | raised e => exact .inr ⟨hout.1, e, hout.2⟩
  · simp only [ha, ↓reduceIte] at hs
    exact .inr ⟨hs.2.2.1, _, hs.2.2.2⟩

/-- What the MFA loop returns: `beamc_xret` (a builtin returned), `0` (it raised, or there is no such function), or
the export's entry. -/
theorem resolveMfa_answer {s s' : State W} {tr : Trace} {w₁ : W}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {m f a : Nat}
    (h : resolveMfa arch abi prog runtime exportOf s tr w₁ s' m f a) :
    s'.m.regs arch.retReg = prog.xret ∨ s'.m.regs arch.retReg = 0 ∨
      exportOf m f a = some (s'.m.regs arch.retReg) := by
  unfold resolveMfa at h
  obtain ⟨-, -, h⟩ := h
  split at h
  · obtain ⟨vals, outcome, -, -, -, hout⟩ := h
    cases outcome with
    | returned v => exact .inl hout.1
    | raised e => exact .inr (.inl hout.1)
  · split at h
    · rename_i w hw
      exact .inr (.inr (by rw [h.2.2.1]; exact hw))
    · exact .inr (.inl h.2.2.1)

/-- `resolveMfa_answer` of what `erlang:apply/2,3` unwraps to: a local fun answers its function's x-entry. -/
theorem resolveUnwrapped_answer {s s' : State W} {tr : Trace} {w₁ : W}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {u : FullMachine.Unwrapped}
    (h : resolveUnwrapped arch abi prog runtime exportOf s tr w₁ s' u) :
    s'.m.regs arch.retReg = prog.xret ∨ s'.m.regs arch.retReg = 0 ∨
      (∃ m f a, exportOf m f a = some (s'.m.regs arch.retReg)) ∨
      ∃ g, prog.funcAt (s'.m.regs arch.retReg) = some g := by
  cases u with
  | call m f xs evs cost =>
    obtain ⟨-, -, h⟩ := h
    split at h
    · obtain ⟨outcome, -, -, hout⟩ := h
      cases outcome with
      | returned v => exact .inl hout.1
      | raised e => exact .inr (.inl hout.1)
    · split at h
      · rename_i w hw
        exact .inr (.inr (.inl ⟨m, f, xs.length, by rw [h.2.2.1]; exact hw⟩))
      · exact .inr (.inl h.2.2.1)
  | localFun fv m index arity caps xs evs cost =>
    simp only [resolveUnwrapped, resolveLocal] at h
    split at h
    · split at h
      · exact .inr (.inl h.2.2.1)
      · obtain ⟨-, -, g, -, -, hg, -⟩ := h
        exact .inr (.inr (.inr ⟨g, hg⟩))
    · exact .inr (.inl h.2.2.1)
  | raise e evs cost => exact .inr (.inl h.2.2.1)

/-- **The resolver row's answer** (`RowSem.applyMfa`, of a packed key or of terms), whatever it is called with. -/
theorem applyMfa_answer {sig} {row : AbiRow} {s s' : State W} {tr : Trace} {src : MfaSrc}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (h : RowSat arch abi prog runtime sig row s tr s') (hsem : row.sem = .applyMfa src exportOf) :
    s'.m.regs arch.retReg = prog.xret ∨ s'.m.regs arch.retReg = 0 ∨
      (∃ m f a, exportOf m f a = some (s'.m.regs arch.retReg)) ∨
      ∃ g, prog.funcAt (s'.m.regs arch.retReg) = some g := by
  have lift : ∀ {tr' : Trace} {w : W} {m f a : Nat}, resolveMfa arch abi prog runtime exportOf s tr' w s' m f a →
      s'.m.regs arch.retReg = prog.xret ∨ s'.m.regs arch.retReg = 0 ∨
        (∃ m f a, exportOf m f a = some (s'.m.regs arch.retReg)) ∨
        ∃ g, prog.funcAt (s'.m.regs arch.retReg) = some g := fun h =>
    (resolveMfa_answer h).imp_right (Or.imp_right fun h => .inl ⟨_, _, _, h⟩)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hs, -⟩ := h
  rw [hsem] at hs
  cases src with
  | packed unpack =>
    simp only [RowSem.holds] at hs
    obtain ⟨m, f, a, -, hs⟩ := hs
    split at hs
    · exact lift hs
    · exact .inr (.inl hs.2.2.1)
  | terms =>
    simp only [RowSem.holds] at hs
    obtain ⟨vm, vf, -, -, hs⟩ := hs
    split at hs
    · split at hs
      · split at hs
        · obtain ⟨-, vals, -, hs⟩ := hs
          exact resolveUnwrapped_answer hs
        · exact lift hs.2
      · exact .inr (.inl hs.2.2.1)
    · exact .inr (.inl hs.2.2.1)

end BeamcProofs.RouteB.E2

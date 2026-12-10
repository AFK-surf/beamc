/-
# F0 templates: the top-level `return`

Table entry `return: Moves; FrameExit FRAME (iff FRAME != 0); Ret [R(0) ~ v]; Trap* | at Ret:
R(0) ~ v, frame left, unsaved CSRs intact` (`table.rs`), for the entry function (no ghost frame:
the `Ret` returns to the boot trampoline, `MachEvStep.retTop`).

**Certificate** (`ReturnRowOk`): the returned value has type `Term`; the ops from the row's
boundary are a covered `Moves` run (`F0/Moves.lean`) whose backward source of `R(0)` is the
location of `v`, then `FrameExit FRAME` when the frame is nonzero, then `Ret`.

**Lemma** (`return_top`): from `MachRel s t` with `t` at the lowered `Return [v]` row and no
frames, the source step is `.done [.evReturn x] (.returned x)`, and `s` runs without events to a
state `s'` with `outcome = returned w`, the process part unchanged, `w` representing `x`, and
`Ends s' [.evReturn x] (.returned x)`.

**Every end of `s'` is that one** (`ends_returned_unique`), given two facts about `FullRepr` that
do not hold for today's `RefinesVal` and are therefore named premises:

* `FullReprFunctional`: `RefinesVal.tuple` / `.bignum` (`Spec/Value.lean:274-288`) do not bound
  the arity, and `makeHeader` wraps modulo `2^64`, so one header word decodes to two arities;
* `FullReprNotNonValue`: `encodePid n = n * 16 + 3` (`Spec/Value.lean:239`) makes
  `encodePid 1 = 0x13 = THE_NON_VALUE`; the runtime's pid word is `id << 6 | 0x3`
  (`crates/beamrt/src/term.rs:304-305`).

Both become theorems once `Spec/Value.lean` is fixed (bounded arities, pid shift 6): B3's
`FullRepr.functional` and `FullRepr.not_theNonValue` (`Sim/FullReprFacts.lean`, branch
`feat/b3-value-abi`) have exactly these shapes, so each premise is discharged by
`fun _ _ _ _ => FullRepr.functional` / `fun _ _ => FullRepr.not_theNonValue`.

The architecture facts are `ArchOk`, proved for both targets. That the frame has been entered
(or is zero) is `MachRel.entered`.
-/
import BeamcProofs.Sim.F0.Frame

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand)
open MachEv MachRel

variable {W : Type}

/-! ## `FullRepr` facts, as named premises -/

/-- A word represents at most one value. -/
def FullReprFunctional : Prop :=
  ∀ (h : HeapView) (w : BitVec 64) (v v' : FullVal), FullRepr h w v → FullRepr h w v' → v = v'

/-- `THE_NON_VALUE` represents no value. -/
def FullReprNotNonValue : Prop :=
  ∀ (h : HeapView) (v : FullVal), ¬ FullRepr h theNonValue v

/-! ## The template -/

/-- **The certificate of a top-level `Return [v]` row** at `pc` of function `g`.

A hand-written Lean mirror of the linear checker's entry `Form::Return` (`table.rs:293`)
(`crates/beamc-core/src/mach_verify/linear/`). That the extracted `linear_check` accepting implies
it is the open scoreboard row `VERIFY-LINEAR-ROWS`. -/
structure ReturnRowOk (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) (fc : FuncCert) (pc : Nat)
    (v : ssa.ValId) : Prop where
  /-- `R(0) ~ v` is a term word. -/
  term : SsaSym.TyIs fc.fn v .Term
  /-- `Moves; FrameExit FRAME (iff FRAME != 0); Ret`, with `R(0)` moved from `v`'s location. -/
  ops : ∃ ops k moves l kRet, prog.funcs[g]? = some ops ∧ fc.opAt pc = some k ∧
    (∀ i (h : i < moves.length), ops[k + i]? = some moves[i]) ∧
    (∀ op ∈ moves, MoveOk arch abi prog g op) ∧
    fc.loc pc v = some l ∧ movesSrc arch moves (.reg arch.retReg) = Src.ofVLoc l ∧
    ExitOps prog g ops (k + moves.length) kRet ∧ ops[kRet]? = some .Ret

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- A register outside SP, the CSRs and the return-address register survives `FrameExit`. -/
theorem notLr_of {arch : Arch} (archOk : ArchOk arch) {r : Nat}
    (ne : ∀ x, arch.raReg = some x → r ≠ x) : ∀ lr slot, arch.lr = some (lr, slot) → r ≠ lr := by
  intro lr slot hlr
  rcases archOk.ra with ⟨-, hnone, -⟩ | ⟨x, slot', hra, hlr', -⟩
  · rw [hnone] at hlr; cases hlr
  · rw [hlr'] at hlr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hlr)
    exact ne _ hra

/-- **`return`, top level.** The source returns `x`; the Mach state runs the template without
events to a returned state whose word represents `x` and which ends with the same result. -/
theorem return_top (runtime : Runtime W) (code : Program) {tbl : AbiTable W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert bootSp s t)
    (parity : prog.frameSize s.func = 0 ∨ (prog.frameSize s.func + arch.raPush) % 16 = 0)
    (hfc : cert.funcs s.func = some fc) {v : ssa.ValId}
    (ok : ReturnRowOk arch abi prog s.func fc t.frame.point.pc v)
    (top : s.frames = [])
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.retMany [operand fc.entry v])))
    {x : FullVal} (defined : (operand fc.entry v).read t.frame.regs = some x) :
    FullSsa.step runtime code t = .done [.evReturn x] (.returned x) ∧
    ∃ s' w, Run arch abi prog tbl runtime s [] s' ∧ s'.outcome = .returned w ∧
      s'.proc = s.proc ∧ FullRepr (heapView arch prog s') w x ∧
      MachEv.Ends arch abi prog tbl s' [.evReturn x] (.returned x) := by
  -- The source side.
  have stack : t.stack = [] := by
    have frames := rel.frames
    rw [top] at frames
    cases hst : t.stack with
    | nil => rfl
    | cons c cs => rw [hst] at frames; simp [FramesRel] at frames
  refine ⟨?_, ?_⟩
  · simp [FullSsa.step, State.currentModule, row, exec, execTerm, defined, returnValues, stack]
  -- The Mach side: the moves.
  obtain ⟨ops, k, moves, l, kRet, hops, hk, laid, movesOk, hl, hsrc, exitOps, hret⟩ := ok.ops
  obtain ⟨fc', hfc', -, hop, -, vals, -⟩ := rel.here
  have efc : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  subst fc'
  obtain rfl : k = s.m.pc := Option.some.inj (hk.symm.trans hop)
  obtain ⟨m1, run1, pc1, -, keep1, view1, untouched1, words1⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok moves s rel.running hops laid
      movesOk (machRel_moveEnv rel)
  have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
  have hw : m1.regs arch.retReg = vlocWord arch s l := by
    have := words1 (.reg arch.retReg) trivial (by rw [hsrc]; exact ofVLoc_ne_none l)
    rw [hsrc, srcWord_ofVLoc] at this
    exact this
  -- The value.
  obtain ⟨ty, hty, lane⟩ := vals v x l defined hl
  obtain rfl : ty = .Term :=
    Option.some.inj ((show _ = _ from hty).symm.trans (show _ = _ from ok.term))
  -- The frame exit and the return.
  rw [← pc1] at exitOps
  obtain ⟨m2, run2, pc2, ra2, mem2, -, -, regs2⟩ :=
    exit_frame (tbl := tbl) (runtime := runtime) archOk fits rel top s.proc (keep1 _ (by simp [pinned]))
      (fun r hr _ => keep1 r (by simp [pinned, hr])) parity (fun a ha _ _ _ => untouched1 a ha) hops exitOps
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
  have ret2 : m2.regs arch.retReg = m1.regs arch.retReg :=
    regs2 _ archOk.ret_sp archOk.ret_csr (notLr_of archOk retNotRa)
  have heap2 : m2.regs arch.heapReg = m1.regs arch.heapReg :=
    regs2 _ archOk.heap_sp archOk.heap_csr (notLr_of archOk heapNotRa)
  let s2 : MachEv.State W := { s with m := m2 }
  have eRet : MachEvStep arch abi prog tbl runtime s2 []
      { s2 with outcome := .returned (s2.m.regs arch.retReg) } :=
    .retTop rel.running (opAt_of hops (by show ops[m2.pc]? = _; rw [pc2]; exact hret)) top ra2
  have hvFinal : heapView arch prog { s2 with outcome := .returned (s2.m.regs arch.retReg) } =
      heapView arch prog s :=
    (heapView_eq (arch := arch) (prog := prog) (s := { s with m := m1 })
      (s' := { s2 with outcome := .returned (s2.m.regs arch.retReg) }) rfl heap2 mem2).trans view1
  have run := run1.trans (run2.trans (Run.single eRet (step_retTop rel.running (opAt_of hops (by show ops[m2.pc]? = _; rw [pc2]; exact hret)) top)))
  refine ⟨{ s2 with outcome := .returned (s2.m.regs arch.retReg) }, m2.regs arch.retReg,
    by simpa only [List.nil_append] using run, rfl, rfl, ?_, ?_⟩
  · rw [hvFinal, ret2, hw]; exact lane
  · exact .returned rfl rel.noExit (by rw [hvFinal, ret2, hw]; exact lane)

/-- **The end is unique**, given the two `FullRepr` facts (see the module doc): a returned state
whose word represents `x`, with no pending exit, ends only with `[.evReturn x]` / `.returned x`. -/
theorem ends_returned_unique {tbl : AbiTable W} (functional : FullReprFunctional)
    (notNonValue : FullReprNotNonValue) {s' : MachEv.State W} {w : BitVec 64} {x : FullVal}
    (out : s'.outcome = .returned w) (noExit : s'.proc.pendingExit = none)
    (repr : FullRepr (heapView arch prog s') w x) {output : Trace} {final : Final}
    (e : MachEv.Ends arch abi prog tbl s' output final) :
    output = [.evReturn x] ∧ final = .returned x := by
  cases e with
  | pendingAtReturn _ hp => rw [noExit] at hp; cases hp
  | returned hw _ hr =>
    rw [out] at hw
    cases hw
    rw [functional _ _ _ _ hr repr]
    exact ⟨rfl, rfl⟩
  | uncaught hw _ _ _ =>
    rw [out] at hw
    cases hw
    exact (notNonValue _ _ repr).elim
  | exited hr _ _ _ _ => rw [out] at hr; cases hr

end BeamcProofs.Sim.F0

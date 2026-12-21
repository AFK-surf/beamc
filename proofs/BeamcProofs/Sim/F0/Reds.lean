/-
# F0 templates: `reds_check`

Table entry `reds_check: Moves; [unless RedsCheck{1} at (0,0) of an acyclic call-free function:
AluRI Sub REDS,cost; Jcc Le -> cold_yield; Label back]? | decrement = cost (<= 4095); state after =
meet(fall-through, cold)` (`table.rs`).

The lowered row of `RedsCheck cost` is `checkReductions cost`: the source charges its abstract
reduction counter and goes to the next row; its only possible event is `evYield`, which
`eraseInternalEvents` drops. `MachRel` does not relate the machine's REDS register to the source
counter, so both machine paths are matched by the same source step.

* `reds_elided`: the optional group is absent (`ElidableEntryReds`): the moves only.
* `reds_fast`: the `Jcc` is not taken: the moves, the decrement, the `Jcc`, the rejoin label.
* `reds_cold_entry` (`Sim/F0/RedsCold.lean`): the `Jcc` is taken; the cold fragment calls
  `Yield`.
-/
import BeamcProofs.Sim.F0.Shared
import BeamcProofs.Sim.F0.Boundary
import BeamcProofs.Opt.Extracted.CoreToFullSsaExt
import BeamcProofs.Opt.FullPassSound.Trace

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open MachEv MachRel

variable {W : Type}
variable {runtime : Runtime W}

/-- The step of a lowered `RedsCheck` row: the next row, the same frame and process up to the
reduction counter, no language-level events. -/
theorem step_reds (runtime : Runtime W) (code : Program) (t : FullMachine.State W) {cost : Nat}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.checkReductions cost))) :
    ∃ tr t', FullSsa.step runtime code t = .next tr t' ∧ eraseInternalEvents tr = [] ∧
      t'.frame.point = { t.frame.point with pc := t.frame.point.pc + 1 } ∧
      t'.frame.regs = t.frame.regs ∧ t'.frame.handlers = t.frame.handlers ∧
      t'.frame.caught = t.frame.caught ∧ t'.stack = t.stack ∧
      t'.process.world = t.process.world ∧ t'.process.mailbox = t.process.mailbox := by
  obtain ⟨tr, reds, hc, htr⟩ := charge_spec runtime.sliceReds t.process.reds cost
  simp only [FullSsa.step, State.currentModule, row, exec, execTerm, State.charge, hc]
  exact ⟨_, _, rfl, htr, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The locations at the next row come, through the moves, from the locations at this row. -/
def MovesLocs (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) (fc : FuncCert) (pc pc' : Nat)
    (moves : List mach.MachOp) (avoid : Nat → Prop) : Prop :=
  ∀ id l', fc.loc pc' id = some l' → ∃ l, SrcOk arch abi prog g (Src.ofVLoc l') ∧
    (∀ r, Src.ofVLoc l' = .reg r → ¬ avoid r) ∧
    movesSrc arch moves (Src.ofVLoc l') = Src.ofVLoc l ∧ fc.loc pc id = some l

/-- **The certificate of a `RedsCheck` row** at `pc` of function `g`: the moves from the row's
boundary, then either nothing (elided) or the decrement of `reds`, the `Jcc Le` to the cold
label `cold` and the rejoin label; the next row's boundary is after them.

A hand-written Lean mirror of the linear checker's entry `Form::RedsCheck` (`table.rs:273`)
(`crates/beamc-core/src/mach_verify/linear/`). That the extracted `linear_check` accepting implies
it is the open scoreboard row `VERIFY-LINEAR-ROWS`. -/
structure RedsRowOk (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) (fc : FuncCert) (pc : Nat)
    (ops moves : List mach.MachOp) (k : Nat) : Prop where
  funcs : prog.funcs[g]? = some ops
  start : fc.opAt pc = some k
  laid : ∀ i (h : i < moves.length), ops[k + i]? = some moves[i]
  movesOk : MovesOk arch abi prog g moves
  shape : (fc.opAt (pc + 1) = some (k + moves.length) ∧
      MovesLocs arch abi prog g fc pc (pc + 1) moves (fun _ => False)) ∨
    ∃ (reds : Std.U8) (imm : Std.I32) (cold back : Std.U32) (kc : Nat),
      IsGpr reds ∧ reds.val ∉ pinned arch ∧
      ops[k + moves.length]? = some (.AluRI .Sub reds imm) ∧
      ops[k + moves.length + 1]? = some (.Jcc .Le cold) ∧ LabelAt ops cold kc ∧
      ops[k + moves.length + 2]? = some (.Label back) ∧
      fc.opAt (pc + 1) = some (k + moves.length + 3) ∧
      MovesLocs arch abi prog g fc pc (pc + 1) moves (fun r => r = reds.val)

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- `MachRel` at the next row from words that the moves (and, besides, a register outside the
locations) produced. -/
theorem reds_next {runtime : Runtime W} (code : Program)
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (fits : prog.FrameFits arch)
    (rel : MachRel arch abi prog cert runtime bootSp s t) (hfc : cert.funcs s.func = some fc)
    (top : s.frames = []) {cost : Nat}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.checkReductions cost)))
    {moves : List mach.MachOp} {avoid : Nat → Prop}
    (locs : MovesLocs arch abi prog s.func fc t.frame.point.pc (t.frame.point.pc + 1) moves avoid)
    {m1 m' : MState}
    (keep1 : ∀ r ∈ pinned arch, m1.regs r = s.m.regs r)
    (view1 : heapView arch prog { s with m := m1 } = heapView arch prog s)
    (untouched1 : ∀ a, Untouched arch abi prog s a → m1.mem.read64 a = s.m.mem.read64 a)
    (env1 : m1.env = s.m.env)
    (words1 : ∀ l, SrcOk arch abi prog s.func l → movesSrc arch moves l ≠ .none →
      srcWord arch m1 l = srcWord arch s.m (movesSrc arch moves l))
    (regs' : ∀ r, ¬ avoid r → m'.regs r = m1.regs r) (pinnedNot : ∀ r ∈ pinned arch, ¬ avoid r)
    (mem' : m'.mem = m1.mem) (env' : m'.env = m1.env)
    (op' : fc.opAt (t.frame.point.pc + 1) = some m'.pc) :
    ∃ tr t', FullSsa.step runtime code t = .next tr t' ∧ eraseInternalEvents tr = [] ∧
      t'.frame.point = { t.frame.point with pc := t.frame.point.pc + 1 } ∧
      MachRel arch abi prog cert runtime bootSp { s with m := m' } t' := by
  obtain ⟨tr, t', step, htr, hpoint, hregs, hhand, hcaught, hstack, hworld, hmail⟩ :=
    step_reds runtime code t row
  obtain ⟨fc', hfc', -, -, -, vals, typed⟩ := rel.here
  have efc : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  subst fc'
  have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
  refine ⟨tr, t', step, htr, hpoint, ?_⟩
  apply machRel_after archOk abiOk fits rel top hfc
    (fun r hr => by rw [regs' r (pinnedNot r hr)]; exact keep1 r hr)
    (fun a ha => by rw [mem']; exact untouched1 a ha)
    (by rw [show heapView arch prog { s with m := m' } = heapView arch prog { s with m := m1 } from
      heapView_eq rfl (regs' _ (pinnedNot _ heapP)) mem']; exact view1)
    (by rw [env', env1]) (by rw [hpoint]) hstack hhand hcaught hworld hmail
  · rw [hpoint]; exact op'
  · rw [hregs, hpoint]
    intro id x l' read hl'
    obtain ⟨l, srcOk, notAvoid, hsrc, hl⟩ := locs id l' hl'
    have word : vlocWord arch { s with m := m' } l' = vlocWord arch s l := by
      rw [← srcWord_ofVLoc, ← srcWord_ofVLoc]
      have : srcWord arch m' (Src.ofVLoc l') = srcWord arch m1 (Src.ofVLoc l') := by
        rcases l' with (r | off) | w
        · exact regs' r (notAvoid r rfl)
        · simp only [Src.ofVLoc, srcWord, mem', regs' arch.spReg (pinnedNot arch.spReg (by simp [pinned]))]
        · rfl
      show srcWord arch m' _ = _
      rw [this, words1 _ srcOk (by rw [hsrc]; exact ofVLoc_ne_none l), hsrc]
    rw [word]
    exact vals id x l read hl
  · rw [hregs]; exact typed

/-- **`reds_check`, elided.** -/
theorem reds_elided (runtime : Runtime W) (code : Program) {tbl : AbiTable W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert runtime bootSp s t)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = []) {cost : Nat}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.checkReductions cost)))
    {ops moves : List mach.MachOp} {k : Nat}
    (ok : RedsRowOk arch abi prog s.func fc t.frame.point.pc ops moves k)
    (elided : fc.opAt (t.frame.point.pc + 1) = some (k + moves.length) ∧
      MovesLocs arch abi prog s.func fc t.frame.point.pc (t.frame.point.pc + 1) moves
        (fun _ => False)) :
    ∃ tr t', FullSsa.step runtime code t = .next tr t' ∧ eraseInternalEvents tr = [] ∧
      t'.frame.point = { t.frame.point with pc := t.frame.point.pc + 1 } ∧
      ∃ s', Run arch abi prog tbl runtime s [] s' ∧ MachRel arch abi prog cert runtime bootSp s' t' := by
  obtain ⟨fc', hfc', -, hop, -, -, -⟩ := rel.here
  have efc : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  subst fc'
  obtain rfl : k = s.m.pc := Option.some.inj (ok.start.symm.trans hop)
  obtain ⟨m1, run1, pc1, env1, keep1, view1, untouched1, words1⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok moves s rel.running ok.funcs
      ok.laid ok.movesOk (machRel_moveEnv rel)
  obtain ⟨tr, t', step, htr, hpoint, hrel⟩ :=
    reds_next (runtime := runtime) code archOk abiOk fits rel hfc top row elided.2
      keep1 view1 untouched1 env1 words1 (m' := m1) (fun _ _ => rfl) (fun _ _ h => h) rfl rfl
      (by rw [pc1]; exact elided.1)
  exact ⟨tr, t', step, htr, hpoint, _, run1, hrel⟩

/-- Where the cold path of `reds_check` starts: at the cold label, after the moves and the
decrement, with the moves' words for every source but `reds`. -/
structure RedsCold (arch : Arch) (abi : Abi) (prog : Prog) (s : MachEv.State W)
    (moves : List mach.MachOp) (reds : Nat) (mc : MState) : Prop where
  pinned : ∀ r ∈ pinned arch, mc.regs r = s.m.regs r
  view : heapView arch prog { s with m := mc } = heapView arch prog s
  untouched : ∀ a, Untouched arch abi prog s a → mc.mem.read64 a = s.m.mem.read64 a
  env : mc.env = s.m.env
  words : ∀ l, SrcOk arch abi prog s.func l → (∀ r, l = .reg r → r ≠ reds) →
    movesSrc arch moves l ≠ .none → srcWord arch mc l = srcWord arch s.m (movesSrc arch moves l)

/-- **`reds_check` with the decrement.** The source steps to the next row; the Mach state runs the
moves and the decrement, then either falls through the `Jcc Le` and the rejoin label to the next
row's boundary, where `MachRel` holds, or takes it to the cold label (`RedsCold`; the cold
fragment is `RedsCold.lean`). -/
theorem reds_full (runtime : Runtime W) (code : Program) {tbl : AbiTable W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert runtime bootSp s t)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = []) {cost : Nat}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.checkReductions cost)))
    {ops moves : List mach.MachOp} {k : Nat}
    (ok : RedsRowOk arch abi prog s.func fc t.frame.point.pc ops moves k)
    {reds : Std.U8} {imm : Std.I32} {cold back : Std.U32} {kc : Nat}
    (full : IsGpr reds ∧ reds.val ∉ pinned arch ∧
      ops[k + moves.length]? = some (.AluRI .Sub reds imm) ∧
      ops[k + moves.length + 1]? = some (.Jcc .Le cold) ∧ LabelAt ops cold kc ∧
      ops[k + moves.length + 2]? = some (.Label back) ∧
      fc.opAt (t.frame.point.pc + 1) = some (k + moves.length + 3) ∧
      MovesLocs arch abi prog s.func fc t.frame.point.pc (t.frame.point.pc + 1) moves
        (fun r => r = reds.val)) :
    ∃ tr t', FullSsa.step runtime code t = .next tr t' ∧ eraseInternalEvents tr = [] ∧
      t'.frame.point = { t.frame.point with pc := t.frame.point.pc + 1 } ∧
      ((∃ s', Run arch abi prog tbl runtime s [] s' ∧ MachRel arch abi prog cert runtime bootSp s' t') ∨
       (∃ mc, Run arch abi prog tbl runtime s [] { s with m := mc } ∧ mc.pc = kc ∧
          RedsCold arch abi prog s moves reds.val mc)) := by
  obtain ⟨hreds, notPinned, hsub, hjcc, hcold, hback, hnext, locs⟩ := full
  obtain ⟨fc', hfc', -, hop, -, -, -⟩ := rel.here
  have efc : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  subst fc'
  obtain rfl : k = s.m.pc := Option.some.inj (ok.start.symm.trans hop)
  obtain ⟨m1, run1, pc1, env1, keep1, view1, untouched1, words1⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok moves s rel.running ok.funcs
      ok.laid ok.movesOk (machRel_moveEnv rel)
  let m2 := (m1.alu .Sub reds.val (m1.regs reds.val) (imm.bv.signExtend 64)).adv
  have eSub : MachEvStep arch abi prog tbl runtime { s with m := m1 } [] { s with m := m2 } :=
    .localOp rel.running ok.funcs (.aluRI (by show ops[m1.pc]? = _; rw [pc1]; exact hsub) hreds) (.of_mem rfl)
  have deSub : Det arch abi prog tbl runtime { s with m := m1 } [] { s with m := m2 } :=
    step_local' (s := { s with m := m1 }) pok rel.running ok.funcs (.aluRI (by show ops[m1.pc]? = _; rw [pc1]; exact hsub) hreds) (wkAt_ops (s := { s with m := m1 }) ok.funcs (by show ops[m1.pc]? = _; rw [pc1]; exact hsub) (by simp [Quiet]))
  have regs2 : ∀ r, r ≠ reds.val → m2.regs r = m1.regs r := by
    intro r hr
    show (m1.alu .Sub reds.val (m1.regs reds.val) (imm.bv.signExtend 64)).regs r = _
    simp [MState.alu, MState.set, MState.setFlags, Function.update_of_ne hr]
  have mem2 : m2.mem = m1.mem := by
    show (m1.alu .Sub reds.val (m1.regs reds.val) (imm.bv.signExtend 64)).mem = _; simp [MState.alu, MState.set, MState.setFlags]
  have env2 : m2.env = m1.env := by
    show (m1.alu .Sub reds.val (m1.regs reds.val) (imm.bv.signExtend 64)).env = _; exact MState.alu_env _ _ _ _ _
  have pc2 : m2.pc = m1.pc + 1 := by
    show (m1.alu .Sub reds.val (m1.regs reds.val) (imm.bv.signExtend 64)).pc + 1 = _; rw [MState.alu_pc]
  have flags2 : m2.flags = some (m1.regs reds.val, imm.bv.signExtend 64) ∧ m2.xflags = none := by
    show (m1.alu .Sub reds.val (m1.regs reds.val) (imm.bv.signExtend 64)).flags = _ ∧ (m1.alu .Sub reds.val (m1.regs reds.val) (imm.bv.signExtend 64)).xflags = _
    simp [MState.alu, MState.set, MState.setFlags, aluFlags]
  have hcond : m2.condition .Le = some ((m1.regs reds.val).sle (imm.bv.signExtend 64)) := by
    simp [MState.condition, flags2.1, cmpCond]
  obtain ⟨tr, t', step, htr, hpoint, -⟩ :=
    step_reds runtime code t row
  cases hb : (m1.regs reds.val).sle (imm.bv.signExtend 64) with
  | false =>
    rw [hb] at hcond
    let m3 := m2.adv
    let m4 := m3.adv
    have eJcc : MachEvStep arch abi prog tbl runtime { s with m := m2 } [] { s with m := m3 } :=
      .localOp rel.running ok.funcs
        (.jccNot (by show ops[m2.pc]? = _; rw [pc2, pc1]; exact hjcc) hcond) (.of_mem rfl)
    have deJcc : Det arch abi prog tbl runtime { s with m := m2 } [] { s with m := m3 } :=
      step_local' (s := { s with m := m2 }) pok rel.running ok.funcs
        (.jccNot (by show ops[m2.pc]? = _; rw [pc2, pc1]; exact hjcc) hcond) (wkAt_ops (s := { s with m := m2 }) ok.funcs (by show ops[m2.pc]? = _; rw [pc2, pc1]; exact hjcc) (by simp [Quiet]))
    have eLabel : MachEvStep arch abi prog tbl runtime { s with m := m3 } [] { s with m := m4 } :=
      .localOp rel.running ok.funcs
        (.label (by show ops[m2.pc + 1]? = _; rw [pc2, pc1]; exact hback)) (.of_mem rfl)
    have deLabel : Det arch abi prog tbl runtime { s with m := m3 } [] { s with m := m4 } :=
      step_local' (s := { s with m := m3 }) pok rel.running ok.funcs
        (.label (by show ops[m2.pc + 1]? = _; rw [pc2, pc1]; exact hback)) (wkAt_ops (s := { s with m := m3 }) ok.funcs (by show ops[m2.pc + 1]? = _; rw [pc2, pc1]; exact hback) (by simp [Quiet]))
    obtain ⟨tr', t'', step', htr', hpoint', hrel⟩ :=
      reds_next (runtime := runtime) code archOk abiOk fits rel hfc top row locs
        keep1 view1 untouched1 env1 words1 (m' := m4) (fun r hr => regs2 r hr)
        (fun r hr e => notPinned (e ▸ hr)) mem2 env2
        (by show _ = some (m2.pc + 1 + 1); rw [pc2, pc1]; exact hnext)
    refine ⟨tr', t'', step', htr', hpoint', .inl ⟨_, ?_, hrel⟩⟩
    have := run1.trans ((Run.single eSub deSub).trans ((Run.single eJcc deJcc).trans (Run.single eLabel deLabel)))
    simpa only [List.nil_append] using this
  | true =>
    rw [hb] at hcond
    have eJcc : MachEvStep arch abi prog tbl runtime { s with m := m2 } [] { s with m := m2.goto kc } :=
      .localOp rel.running ok.funcs (.jccTaken (by show ops[m2.pc]? = _; rw [pc2, pc1]; exact hjcc) hcond hcold) (.of_mem rfl)
    have deJcc : Det arch abi prog tbl runtime { s with m := m2 } [] { s with m := m2.goto kc } :=
      step_local' (s := { s with m := m2 }) pok rel.running ok.funcs (.jccTaken (by show ops[m2.pc]? = _; rw [pc2, pc1]; exact hjcc) hcond hcold) (wkAt_ops (s := { s with m := m2 }) ok.funcs (by show ops[m2.pc]? = _; rw [pc2, pc1]; exact hjcc) (by simp [Quiet]))
    refine ⟨tr, t', step, htr, hpoint, .inr ⟨m2.goto kc, ?_, rfl, ?_⟩⟩
    · have := run1.trans ((Run.single eSub deSub).trans (Run.single eJcc deJcc))
      simpa only [List.nil_append] using this
    · have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
      have spP : arch.spReg ∈ pinned arch := by simp [pinned]
      have ctxP : arch.ctxReg ∈ pinned arch := by simp [pinned]
      have pinNe : ∀ r ∈ pinned arch, r ≠ reds.val := fun r hr e => notPinned (e ▸ hr)
      refine ⟨fun r hr => by show m2.regs r = _; rw [regs2 r (pinNe r hr)]; exact keep1 r hr,
        ?_, fun a ha => by show m2.mem.read64 a = _; rw [mem2]; exact untouched1 a ha,
        by show m2.env = _; rw [env2, env1], ?_⟩
      · rw [show heapView arch prog { s with m := m2.goto kc } =
            heapView arch prog { s with m := m1 } from
          heapView_eq rfl (regs2 _ (pinNe _ heapP)) mem2]
        exact view1
      · intro l lok notReds notNone
        rw [← words1 l lok notNone]
        cases l with
        | reg r => exact regs2 r (notReds r rfl)
        | slot o =>
          show m2.mem.read64 (m2.regs arch.spReg + o) = _
          rw [mem2, regs2 _ (pinNe _ spP)]; rfl
        | ctxw o =>
          show m2.mem.read64 (m2.regs arch.ctxReg + o) = _
          rw [mem2, regs2 _ (pinNe _ ctxP)]; rfl
        | xw o =>
          show m2.mem.read64 (m2.mem.read64 (m2.regs arch.ctxReg + xExtraOffW) + o) = _
          rw [mem2, regs2 _ (pinNe _ ctxP)]; rfl
        | imm w => rfl
        | none => rfl

end BeamcProofs.Sim.F0

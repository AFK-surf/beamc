/-
# F0 templates: `heap_check`

The lowered row of `HeapCheck words` is `.prim ⟨.gcSafepoint words, [], [], none⟩`: the source goes
to the next row with the event `evGcSafepoint words`, which `eraseRuntimeEvents` drops, and changes
nothing else. `MachRel` does not relate the heap room to the source, so both machine paths are
matched by the same source step.

The certificate (`HeapRowOk`): the moves from the row's boundary, then either nothing (`words = 0`,
elided) or the inline check

```
Lea   s0, [heap + 8·words]
Load  s1, [ctx + heap_limit]
CmpRR s0, s1
Jcc   Ugt, cold
back:
```

* `heap_elided`: the moves only.
* `heap_full`: the `Jcc` is not taken (the moves, the check, the rejoin label; the room is E2's
  `GcEffect.heapCheck_room`), or it is taken to the cold label (`HeapCold`), whose fragment calls
  `GcAlloc` (`HeapCold.lean`).
-/
import BeamcProofs.Sim.F0.Reds

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)
open MachEv MachRel

variable {W : Type}

/-- The step of a lowered `HeapCheck` row: the next row, nothing else changed, no language-level
events. -/
theorem step_heap (runtime : Runtime W) (code : Program) (t : FullMachine.State W) {words : Nat}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.prim ⟨.gcSafepoint words, [], [], none⟩)) :
    ∃ tr t', FullSsa.step runtime code t = .next tr t' ∧ eraseRuntimeEvents tr = [] ∧
      t'.frame.point = { t.frame.point with pc := t.frame.point.pc + 1 } ∧
      t'.frame.regs = t.frame.regs ∧ t'.frame.handlers = t.frame.handlers ∧
      t'.frame.caught = t.frame.caught ∧ t'.stack = t.stack ∧
      t'.process.world = t.process.world ∧ t'.process.mailbox = t.process.mailbox := by
  refine ⟨[.evGcSafepoint words], t.advance, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [FullSsa.step, State.currentModule, row, exec]
  simp [execPrim, Prim.eval, bindResults, State.advance, State.withRegs, State.atPc]

/-- **The certificate of a `HeapCheck` row** at `pc` of function `g`: the moves from the row's
boundary, then either nothing (elided) or `Lea s0, [heap + off]`, `Load s1, [ctx + loff]` (the heap
limit), `CmpRR s0, s1`, the `Jcc Ugt` to the cold label `cold` and the rejoin label; the next row's
boundary is after them, the locations there not in `s0` / `s1`.

A hand-written Lean mirror of the linear checker's `heap_check` entry. -/
structure HeapRowOk (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) (fc : FuncCert) (pc : Nat)
    (ops moves : List mach.MachOp) (k : Nat) : Prop where
  funcs : prog.funcs[g]? = some ops
  start : fc.opAt pc = some k
  laid : ∀ i (h : i < moves.length), ops[k + i]? = some moves[i]
  movesOk : ∀ op ∈ moves, MoveOk arch abi prog g op
  shape : (fc.opAt (pc + 1) = some (k + moves.length) ∧
      MovesLocs arch abi prog g fc pc (pc + 1) moves (fun _ => False)) ∨
    ∃ (s0 s1 heap ctx : Std.U8) (off loff : Std.I32) (cold back : Std.U32) (kc : Nat),
      IsGpr s0 ∧ IsGpr s1 ∧ IsGpr heap ∧ IsGpr ctx ∧
      s0.val ∉ pinned arch ∧ s1.val ∉ pinned arch ∧ s0.val ≠ s1.val ∧
      heap.val = arch.heapReg ∧ ctx.val = arch.ctxReg ∧
      (loff.bv.signExtend 64).toNat = abi.ctxOff .heapLimit ∧
      ops[k + moves.length]? = some (.Lea s0 heap off) ∧
      ops[k + moves.length + 1]? = some (.Load s1 ctx loff) ∧
      ops[k + moves.length + 2]? = some (.CmpRR s0 s1) ∧
      ops[k + moves.length + 3]? = some (.Jcc .Ugt cold) ∧ LabelAt ops cold kc ∧
      ops[k + moves.length + 4]? = some (.Label back) ∧
      fc.opAt (pc + 1) = some (k + moves.length + 5) ∧
      MovesLocs arch abi prog g fc pc (pc + 1) moves (fun r => r = s0.val ∨ r = s1.val)

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- `MachRel` at the next row from words that the moves (and, besides, registers outside the
locations) produced. -/
theorem heap_next {runtime : Runtime W} (code : Program)
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (fits : prog.FrameFits arch)
    (rel : MachRel arch abi prog cert bootSp s t) (hfc : cert.funcs s.func = some fc)
    (top : s.frames = []) {words : Nat}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.prim ⟨.gcSafepoint words, [], [], none⟩))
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
    ∃ tr t', FullSsa.step runtime code t = .next tr t' ∧ eraseRuntimeEvents tr = [] ∧
      t'.frame.point = { t.frame.point with pc := t.frame.point.pc + 1 } ∧
      MachRel arch abi prog cert bootSp { s with m := m' } t' := by
  obtain ⟨tr, t', step, htr, hpoint, hregs, hhand, hcaught, hstack, hworld, hmail⟩ :=
    step_heap runtime code t row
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

/-- **`heap_check`, elided.** -/
theorem heap_elided (runtime : Runtime W) (code : Program) {tbl : AbiTable W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert bootSp s t)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = []) {words : Nat}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.prim ⟨.gcSafepoint words, [], [], none⟩))
    {ops moves : List mach.MachOp} {k : Nat}
    (ok : HeapRowOk arch abi prog s.func fc t.frame.point.pc ops moves k)
    (elided : fc.opAt (t.frame.point.pc + 1) = some (k + moves.length) ∧
      MovesLocs arch abi prog s.func fc t.frame.point.pc (t.frame.point.pc + 1) moves
        (fun _ => False)) :
    ∃ tr t', FullSsa.step runtime code t = .next tr t' ∧ eraseRuntimeEvents tr = [] ∧
      t'.frame.point = { t.frame.point with pc := t.frame.point.pc + 1 } ∧
      ∃ s', Run arch abi prog tbl runtime s [] s' ∧ MachRel arch abi prog cert bootSp s' t' := by
  obtain ⟨fc', hfc', -, hop, -, -, -⟩ := rel.here
  have efc : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  subst fc'
  obtain rfl : k = s.m.pc := Option.some.inj (ok.start.symm.trans hop)
  obtain ⟨m1, run1, pc1, env1, keep1, view1, untouched1, words1⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok moves s rel.running ok.funcs
      ok.laid ok.movesOk (machRel_moveEnv rel)
  obtain ⟨tr, t', step, htr, hpoint, hrel⟩ :=
    heap_next (runtime := runtime) code archOk abiOk fits rel hfc top row elided.2
      keep1 view1 untouched1 env1 words1 (m' := m1) (fun _ _ => rfl) (fun _ _ h => h) rfl rfl
      (by rw [pc1]; exact elided.1)
  exact ⟨tr, t', step, htr, hpoint, _, run1, hrel⟩

/-- Where the cold path of `heap_check` starts: at the cold label, after the moves and the check,
with the moves' words for every source but `s0` and `s1`. -/
structure HeapCold (arch : Arch) (abi : Abi) (prog : Prog) (s : MachEv.State W)
    (moves : List mach.MachOp) (s0 s1 : Nat) (mc : MState) : Prop where
  pinned : ∀ r ∈ pinned arch, mc.regs r = s.m.regs r
  view : heapView arch prog { s with m := mc } = heapView arch prog s
  untouched : ∀ a, Untouched arch abi prog s a → mc.mem.read64 a = s.m.mem.read64 a
  env : mc.env = s.m.env
  words : ∀ l, SrcOk arch abi prog s.func l → (∀ r, l = .reg r → r ≠ s0 ∧ r ≠ s1) →
    movesSrc arch moves l ≠ .none → srcWord arch mc l = srcWord arch s.m (movesSrc arch moves l)

/-- **`heap_check` with the inline check.** The source steps to the next row; the Mach state runs
the moves, `Lea` / `Load` / `CmpRR`, then either falls through the `Jcc Ugt` and the rejoin label
to the next row's boundary, where `MachRel` holds, or takes it to the cold label (`HeapCold`). -/
theorem heap_full (runtime : Runtime W) (code : Program) {tbl : AbiTable W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert bootSp s t)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = []) {words : Nat}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.prim ⟨.gcSafepoint words, [], [], none⟩))
    {ops moves : List mach.MachOp} {k : Nat}
    (ok : HeapRowOk arch abi prog s.func fc t.frame.point.pc ops moves k)
    {s0 s1 heap ctx : Std.U8} {off loff : Std.I32} {cold back : Std.U32} {kc : Nat}
    (full : IsGpr s0 ∧ IsGpr s1 ∧ IsGpr heap ∧ IsGpr ctx ∧
      s0.val ∉ pinned arch ∧ s1.val ∉ pinned arch ∧ s0.val ≠ s1.val ∧
      heap.val = arch.heapReg ∧ ctx.val = arch.ctxReg ∧
      (loff.bv.signExtend 64).toNat = abi.ctxOff .heapLimit ∧
      ops[k + moves.length]? = some (.Lea s0 heap off) ∧
      ops[k + moves.length + 1]? = some (.Load s1 ctx loff) ∧
      ops[k + moves.length + 2]? = some (.CmpRR s0 s1) ∧
      ops[k + moves.length + 3]? = some (.Jcc .Ugt cold) ∧ LabelAt ops cold kc ∧
      ops[k + moves.length + 4]? = some (.Label back) ∧
      fc.opAt (t.frame.point.pc + 1) = some (k + moves.length + 5) ∧
      MovesLocs arch abi prog s.func fc t.frame.point.pc (t.frame.point.pc + 1) moves
        (fun r => r = s0.val ∨ r = s1.val)) :
    ∃ tr t', FullSsa.step runtime code t = .next tr t' ∧ eraseRuntimeEvents tr = [] ∧
      t'.frame.point = { t.frame.point with pc := t.frame.point.pc + 1 } ∧
      ((∃ s', Run arch abi prog tbl runtime s [] s' ∧ MachRel arch abi prog cert bootSp s' t') ∨
       (∃ mc, Run arch abi prog tbl runtime s [] { s with m := mc } ∧ mc.pc = kc ∧
          HeapCold arch abi prog s moves s0.val s1.val mc)) := by
  obtain ⟨g0, g1, gh, gc, np0, np1, ne01, -, -, -, hlea, hload, hcmp, hjcc, hcold, hback, hnext,
    locs⟩ := full
  obtain ⟨fc', hfc', -, hop, -, -, -⟩ := rel.here
  have efc : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  subst fc'
  obtain rfl : k = s.m.pc := Option.some.inj (ok.start.symm.trans hop)
  obtain ⟨m1, run1, pc1, env1, keep1, view1, untouched1, words1⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok moves s rel.running ok.funcs
      ok.laid ok.movesOk (machRel_moveEnv rel)
  -- `Lea`, `Load`, `CmpRR`.
  let ma := (m1.set s0.val (m1.addr heap.val off)).adv
  let mb := (ma.load64 s1.val ctx.val loff).adv
  let m2 := (mb.setFlags (some (mb.regs s0.val, mb.regs s1.val))).adv
  have hLea : ops[m1.pc]? = some (.Lea s0 heap off) := by rw [pc1]; exact hlea
  have hLoad : ops[ma.pc]? = some (.Load s1 ctx loff) := by
    show ops[m1.pc + 1]? = _; rw [pc1]; exact hload
  have hCmp : ops[mb.pc]? = some (.CmpRR s0 s1) := by
    show ops[m1.pc + 1 + 1]? = _; rw [pc1]; exact hcmp
  have eLea : MachEvStep arch abi prog tbl runtime { s with m := m1 } [] { s with m := ma } :=
    .localOp rel.running ok.funcs (.lea hLea g0 gh) (.of_mem rfl)
  have deLea : Det arch abi prog tbl runtime { s with m := m1 } [] { s with m := ma } :=
    step_local' (s := { s with m := m1 }) pok rel.running ok.funcs (.lea hLea g0 gh)
      (wkAt_ops (s := { s with m := m1 }) ok.funcs hLea (by simp [Quiet]))
  have eLoad : MachEvStep arch abi prog tbl runtime { s with m := ma } [] { s with m := mb } :=
    .localOp rel.running ok.funcs (.load hLoad g1 gc) (.of_mem rfl)
  have deLoad : Det arch abi prog tbl runtime { s with m := ma } [] { s with m := mb } :=
    step_local' (s := { s with m := ma }) pok rel.running ok.funcs (.load hLoad g1 gc)
      (wkAt_ops (s := { s with m := ma }) ok.funcs hLoad (by simp [Quiet]))
  have eCmp : MachEvStep arch abi prog tbl runtime { s with m := mb } [] { s with m := m2 } :=
    .localOp rel.running ok.funcs (.cmpRR hCmp g0 g1) (.of_mem rfl)
  have deCmp : Det arch abi prog tbl runtime { s with m := mb } [] { s with m := m2 } :=
    step_local' (s := { s with m := mb }) pok rel.running ok.funcs (.cmpRR hCmp g0 g1)
      (wkAt_ops (s := { s with m := mb }) ok.funcs hCmp (by simp [Quiet]))
  have regs2 : ∀ r, r ≠ s0.val → r ≠ s1.val → m2.regs r = m1.regs r := by
    intro r h0 h1
    simp [m2, mb, ma, MState.adv, MState.set, MState.setFlags, MState.load64,
      Function.update_of_ne h0, Function.update_of_ne h1]
  have mem2 : m2.mem = m1.mem := by
    simp [m2, mb, ma, MState.adv, MState.set, MState.setFlags, MState.load64]
  have env2 : m2.env = m1.env := by
    simp [m2, mb, ma, MState.adv, MState.set, MState.setFlags, MState.load64]
  have pc2 : m2.pc = m1.pc + 3 := by
    simp [m2, mb, ma, MState.adv, MState.set, MState.setFlags, MState.load64]
  have hJcc : ops[m2.pc]? = some (.Jcc .Ugt cold) := by rw [pc2, pc1]; exact hjcc
  obtain ⟨tr, t', step, htr, hpoint, -⟩ := step_heap runtime code t row
  have pinNe : ∀ r ∈ pinned arch, r ≠ s0.val ∧ r ≠ s1.val :=
    fun r hr => ⟨fun e => np0 (e ▸ hr), fun e => np1 (e ▸ hr)⟩
  cases hb : m2.condition .Ugt with
  | none =>
    -- `CmpRR` set the flags: the condition is defined.
    simp [m2, MState.condition, MState.adv, MState.setFlags, cmpCond] at hb
  | some b =>
    cases b with
    | false =>
      let m3 := m2.adv
      let m4 := m3.adv
      have eJcc : MachEvStep arch abi prog tbl runtime { s with m := m2 } [] { s with m := m3 } :=
        .localOp rel.running ok.funcs (.jccNot hJcc hb) (.of_mem rfl)
      have deJcc : Det arch abi prog tbl runtime { s with m := m2 } [] { s with m := m3 } :=
        step_local' (s := { s with m := m2 }) pok rel.running ok.funcs (.jccNot hJcc hb)
          (wkAt_ops (s := { s with m := m2 }) ok.funcs hJcc (by simp [Quiet]))
      have hLab : ops[m3.pc]? = some (.Label back) := by
        show ops[m2.pc + 1]? = _; rw [pc2, pc1]; exact hback
      have eLabel : MachEvStep arch abi prog tbl runtime { s with m := m3 } [] { s with m := m4 } :=
        .localOp rel.running ok.funcs (.label hLab) (.of_mem rfl)
      have deLabel : Det arch abi prog tbl runtime { s with m := m3 } [] { s with m := m4 } :=
        step_local' (s := { s with m := m3 }) pok rel.running ok.funcs (.label hLab)
          (wkAt_ops (s := { s with m := m3 }) ok.funcs hLab (by simp [Quiet]))
      obtain ⟨tr', t'', step', htr', hpoint', hrel⟩ :=
        heap_next (runtime := runtime) code archOk abiOk fits rel hfc top row locs
          keep1 view1 untouched1 env1 words1 (m' := m4)
          (fun r hr => regs2 r (fun e => hr (.inl e)) (fun e => hr (.inr e)))
          (fun r hr e => by rcases e with e | e <;> [exact np0 (e ▸ hr); exact np1 (e ▸ hr)])
          mem2 env2
          (by show _ = some (m2.pc + 1 + 1); rw [pc2, pc1]; exact hnext)
      refine ⟨tr', t'', step', htr', hpoint', .inl ⟨_, ?_, hrel⟩⟩
      have := run1.trans ((Run.single eLea deLea).trans ((Run.single eLoad deLoad).trans
        ((Run.single eCmp deCmp).trans ((Run.single eJcc deJcc).trans (Run.single eLabel deLabel)))))
      simpa only [List.nil_append] using this
    | true =>
      have eJcc : MachEvStep arch abi prog tbl runtime { s with m := m2 } [] { s with m := m2.goto kc } :=
        .localOp rel.running ok.funcs (.jccTaken hJcc hb hcold) (.of_mem rfl)
      have deJcc : Det arch abi prog tbl runtime { s with m := m2 } [] { s with m := m2.goto kc } :=
        step_local' (s := { s with m := m2 }) pok rel.running ok.funcs (.jccTaken hJcc hb hcold)
          (wkAt_ops (s := { s with m := m2 }) ok.funcs hJcc (by simp [Quiet]))
      refine ⟨tr, t', step, htr, hpoint, .inr ⟨m2.goto kc, ?_, rfl, ?_⟩⟩
      · have := run1.trans ((Run.single eLea deLea).trans ((Run.single eLoad deLoad).trans
          ((Run.single eCmp deCmp).trans (Run.single eJcc deJcc))))
        simpa only [List.nil_append] using this
      · have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
        have spP : arch.spReg ∈ pinned arch := by simp [pinned]
        have ctxP : arch.ctxReg ∈ pinned arch := by simp [pinned]
        refine ⟨fun r hr => by
            show m2.regs r = _; rw [regs2 r (pinNe r hr).1 (pinNe r hr).2]; exact keep1 r hr,
          ?_, fun a ha => by show m2.mem.read64 a = _; rw [mem2]; exact untouched1 a ha,
          by show m2.env = _; rw [env2, env1], ?_⟩
        · rw [show heapView arch prog { s with m := m2.goto kc } =
              heapView arch prog { s with m := m1 } from
            heapView_eq rfl (regs2 _ (pinNe _ heapP).1 (pinNe _ heapP).2) mem2]
          exact view1
        · intro l lok notS notNone
          rw [← words1 l lok notNone]
          cases l with
          | reg r => exact regs2 r (notS r rfl).1 (notS r rfl).2
          | slot o =>
            show m2.mem.read64 (m2.regs arch.spReg + o) = _
            rw [mem2, regs2 _ (pinNe _ spP).1 (pinNe _ spP).2]; rfl
          | ctxw o =>
            show m2.mem.read64 (m2.regs arch.ctxReg + o) = _
            rw [mem2, regs2 _ (pinNe _ ctxP).1 (pinNe _ ctxP).2]; rfl
          | imm w => rfl
          | none => rfl

end BeamcProofs.Sim.F0

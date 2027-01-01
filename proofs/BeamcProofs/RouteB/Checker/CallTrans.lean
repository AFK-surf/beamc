import BeamcProofs.RouteB.Checker.RtOutResolver

/-!
# Two calls in a row as one (`StepFacts.out` at a non-tail `ApplyMfa` whose resolver found an export; G7)

A dynamic apply that is no tail call collects at two safepoints: the resolver's, and the `CallInd`'s, where the export
runs. The certificate has one barrier for both, so the caller must be back from the `CallInd` as from one call at the
resolver. The producer checks that the two safepoints have the same roots (`segprod.rs` `same_safepoint`), and then two
calls compose:

* `roots_same`: the roots of a state are its frames' and its row's, whatever its pc;
* `callBack_trans`: a call at `t` that leaves the machine at `b` (its pc aside), then a call at `b` that leaves it at
  `c`, is one call at `t` that leaves it at `c`.
-/

namespace BeamcProofs.RouteB.Checker.CallTrans

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.CalleeRun
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RtOutResolver (asBack)

variable {World : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}

/-- **The roots of a state** are its frames' and its row's: two states with the same frames, SP and `ctx`, at rows with
the same roots, have the same. -/
theorem roots_same {t b : MachEv.State World} {k k' n : Nat} {w : CtxField → Bool} (func : b.func = t.func)
    (frames : b.frames = t.frames) (ent : b.entered = t.entered) (sp : b.m.regs arch.spReg = t.m.regs arch.spReg)
    (ctx : b.proc.ctxAddr = t.proc.ctxAddr) (rows : prog.stackRoots t.func k = prog.stackRoots t.func k') :
    machRoots arch abi prog b k' n w = machRoots arch abi prog t k n w := by
  have young : ∀ j, youngerFrames arch b j = youngerFrames arch t j := by
    intro j
    unfold youngerFrames
    rw [func, frames, ent, sp]
  have loc : frameLoc arch prog b = frameLoc arch prog t := by
    funext j base x
    cases x with
    | slot off => rfl
    | reg r =>
      unfold frameLoc
      rw [young]
  unfold machRoots
  rw [func, frames, sp, ctx, rows, loc]

theorem wordsKeep_trans {h h' h'' : HeapView} {a b c : List (BitVec 64)} (k : WordsKeep h h' a b)
    (k' : WordsKeep h' h'' b c) : WordsKeep h h'' a c := by
  refine ⟨k.1.trans k'.1, fun i w v hw hv => ?_⟩
  obtain ⟨w1, h1, v1⟩ := k.2 i w v hw hv
  exact k'.2 i w1 v h1 v1

/-- `asBack` with the word the register holds only moves the pc. -/
theorem asBack_self (s : MachEv.State World) (q : Nat) : asBack s (s.m.regs 0) q = movePc s q := by
  have e : Function.update s.m.regs 0 (s.m.regs 0) = s.m.regs := Function.update_eq_self 0 s.m.regs
  exact congrArg (fun f => ({ s with m := { s.m with regs := f, pc := q } } : MachEv.State World)) e

/-- **Two calls in a row are one**: the first leaves the machine at `b`, its pc aside, the second is made there, at a
row with the same roots. -/
theorem callBack_trans {row : AbiRow} (cr : CalleeRow row) {t b c : MachEv.State World} (ent : t.entered = true)
    (top : b.stackTop = t.stackTop) (h1 : CallBack arch abi prog row t (movePc b (t.m.pc + 1)))
    (h2 : CallBack arch abi prog row b c)
    (rows : prog.stackRoots t.func (t.m.pc + 1) = prog.stackRoots t.func (b.m.pc + 1)) :
    CallBack arch abi prog row t (movePc c (t.m.pc + 1)) := by
  have bf : b.func = t.func := h1.func
  have bfr : b.frames = t.frames := h1.frames
  have be : b.entered = true := h1.entered ent
  have bsp : b.m.regs arch.spReg = t.m.regs arch.spReg := h1.sp
  have bca : b.proc.ctxAddr = t.proc.ctxAddr := h1.ctxAddr
  have R : machRoots arch abi prog b (b.m.pc + 1) (row.liveX b.m) row.ctxWrites =
      machRoots arch abi prog t (t.m.pc + 1) (row.liveX t.m) row.ctxWrites := by
    rw [cr.noX, cr.noX]
    exact roots_same bf bfr (be.trans ent.symm) bsp bca rows
  have rdb : ∀ l, (movePc b (t.m.pc + 1)).read l = b.read l := fun l => by cases l <;> rfl
  have rdc : ∀ l, (movePc c (t.m.pc + 1)).read l = c.read l := fun l => by cases l <;> rfl
  have vb : heapView arch prog (movePc b (t.m.pc + 1)) = heapView arch prog b := heapView_congr rfl rfl rfl
  have vc : heapView arch prog (movePc c (t.m.pc + 1)) = heapView arch prog c := heapView_congr rfl rfl rfl
  have i1 := h1.heap
  have i2 := h2.heap
  simp only [cr.collects, ↓reduceIte] at i1 i2
  obtain ⟨⟨rep1, mb1, dk1, dv1, pe1, -⟩, csr1⟩ := i1
  obtain ⟨⟨rep2, mb2, dk2, dv2, pe2, -⟩, csr2⟩ := i2
  rw [R] at rep2 csr2
  rw [vb] at rep1 mb1 dk1 dv1 pe1
  refine ⟨rfl, h2.func.trans bf, h2.frames.trans bfr, h2.running, h2.sp.trans bsp, h2.ctx.trans h1.ctx,
    h2.ctxAddr.trans bca, fun h => h2.entered (h1.entered h), fun f _ h => ?_, fun a ha h8 => ?_, ?_, fun _ => ?_⟩
  · rw [cr.ctxWrites] at h
    cases h
  · have ha' : InStack arch b a := by
      unfold InStack
      rw [bsp, top]
      exact ha
    rcases h1.stack a ha h8 with ⟨_, _, h, -⟩ | e1 | h
    · rw [cr.noSlots] at h
      cases h
    · rcases h2.stack a ha' h8 with ⟨_, _, h, -⟩ | e2 | ⟨hc, h⟩
      · rw [cr.noSlots] at h
        cases h
      · exact .inr (.inl (e2.trans e1))
      · rw [R] at h
        exact .inr (.inr ⟨hc, h⟩)
    · exact .inr (.inr h)
  · simp only [cr.collects, ↓reduceIte]
    refine ⟨⟨fun l hl v hv => ?_, ?_, ?_, ?_, ?_, fun k hk => ?_⟩, fun r hr hn => ?_⟩
    · rw [vc, rdc]
      refine rep2 l hl v ?_
      have h := rep1 l hl v hv
      rwa [rdb] at h
    · rw [vc]
      exact wordsKeep_trans mb1 mb2
    · rw [vc]
      exact fun h => wordsKeep_trans (dk1 h) (dk2 h)
    · rw [vc]
      exact fun h => wordsKeep_trans (dv1 h) (dv2 h)
    · rw [vc]
      exact wordsKeep_trans pe1 pe2
    · rw [cr.noX] at hk
      omega
    · exact (csr2 r hr hn).trans (csr1 r hr hn)
  · obtain ⟨g1, z1, m1⟩ := h1.move cr.collects
    obtain ⟨g2, z2, m2⟩ := h2.move cr.collects
    rw [R] at m2
    refine ⟨fun x => g2 (g1 x), fun x hx => ?_, fun l hl hv => ?_⟩
    · show g2 (g1 x) = x
      rw [z1 x hx, z2 x hx]
    · have e1 := m1 l hl hv
      rw [rdb] at e1
      rw [rdc]
      show c.read l = g2 (g1 (t.read l))
      rw [← e1]
      refine m2 l hl ?_
      rcases hv with hi | ⟨v, hv⟩
      · left
        rw [e1, z1 _ hi]
        exact hi
      · right
        have h := rep1 l hl v hv
        rw [rdb] at h
        exact ⟨v, h⟩

/-- The stack bound over two calls in a row. -/
theorem stackLim_trans {a b c : MachEv.State World} (h1 : StackLim abi a b) (h2 : StackLim abi b c) :
    StackLim abi a c := by
  intro h
  obtain ⟨e1, l1, u1⟩ := h1 h
  obtain ⟨e2, l2, u2⟩ := h2 (by rw [e1]; exact l1)
  refine ⟨e2.trans e1, ?_, u2.trans u1⟩
  rw [e1] at l2
  exact l2

end BeamcProofs.RouteB.Checker.CallTrans

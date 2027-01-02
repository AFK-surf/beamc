import BeamcProofs.CertCheck.JccSteps

/-!
# The machine's frame at a cut (CUT-P-START, `TgtPc` at a path's first step; LV)

`CutContract` fixes the machine's pc at a cut and what its locations hold, not where the stack pointer is or whether the
activation has entered its frame. The walk of a path from the cut starts at the producer's stack offset of the cut's
segment (`edge_offset`: 0 at the entry's label, the frame's size below it at any other), and the walk's position there
(`TgtPc`) reads the frame at that offset. `CutFrame` says it of the machine; it is a fact of the run, so the
whole-program contract of a cut carries it beside `CutContract` (`CutWhole.CutStart`):

* at a function's entry (`cutFrame_entry`): the boot, a call, a tail call;
* at the cut an edge leads to: the producer pushes no edge from another offset (`push_edge`'s `ERR_FRAME`), and the hop
  moves the pc alone (`EdgeLand.cutFrame_edge`).

It gives `TgtPc` at the first step of every path of the cut (`tgtPc_start`).

`CutHeap` is the third part of that contract, what the walk reads of the heap at its start (`StartSide.sees`, `off`):
`CutContract` asks only that the pinned heap view be below the machine's, and nothing of the machine's memory.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.CutFrame

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.E2 (EnterInv Unent)
open BeamcProofs.Sim

variable {World : Type}

/-- **`d` is the stack offset cut `c`'s segment starts at** (`segprod.rs` `edge_offset`). -/
def CutOff (X : CutCtx World) (W : SegCalls) (c : Nat) (d : I64) : Prop :=
  ∃ l, X.cert.cut.cuts.val[c]? = some l ∧ mach_verify.segprod.edge_offset W.p0 W.mf l.1 = ok d

theorem cutOff_unique {X : CutCtx World} {W : SegCalls} {c : Nat} {a b : I64} (h1 : CutOff X W c a)
    (h2 : CutOff X W c b) : a = b := by
  obtain ⟨l, hl, h1⟩ := h1
  obtain ⟨l', hl', h2⟩ := h2
  rw [hl] at hl'
  cases hl'
  exact Result.ok_injective (h1.symm.trans h2)

/-- The entry's label is at offset 0. -/
theorem cutOff_entry {X : CutCtx World} {W : SegCalls} {c : Nat} {l : U32 × U32}
    (hl : X.cert.cut.cuts.val[c]? = some l) (h0 : l.1.val = 0) : CutOff X W c 0#i64 := by
  refine ⟨l, hl, ?_⟩
  have h : l.1 = 0#u32 := UScalar.eq_of_val_eq h0
  unfold mach_verify.segprod.edge_offset
  rw [if_pos h]

/-- Every other label is at the framed offset. -/
theorem cutOff_framed {X : CutCtx World} {W : SegCalls} {c : Nat} {l : U32 × U32}
    (hl : X.cert.cut.cuts.val[c]? = some l) (h0 : l.1.val ≠ 0) {fr : I64} (hfr : FramedOf W.mf W.p0 fr) :
    CutOff X W c fr := by
  refine ⟨l, hl, ?_⟩
  have h : ¬ l.1 = 0#u32 := fun e => h0 (by rw [e]; rfl)
  unfold mach_verify.segprod.edge_offset
  rw [if_neg h]
  cases hf : W.p0.frame with
  | none =>
    have e := hfr.2.1 (by simp [core.option.Option.is_some, hf])
    simp [core.option.Option.is_none, e]
  | some x =>
    have e := hfr.1 (by simp [core.option.Option.is_some, hf])
    simpa [core.option.Option.is_none, lift] using e

/-- **The machine's frame at cut `c`** of an activation with entry pins `pin`: SP is the entry's moved by the offset of
the cut's segment, `ctx` is the pinned word, and the activation has entered its frame just when the offset says so. -/
def CutFrame (X : CutCtx World) (W : SegCalls) (pin : EntryPin) (c : Nat) (σt : MachEv.State World) : Prop :=
  ∃ d : I64, CutOff X W c d ∧ σt.m.regs X.arch.ctxReg = pin.ctx ∧ σt.m.regs X.arch.spReg = pin.sp + d.bv ∧
    EnterInv W.mf.frame_size.val σt d.val ∧ Unent (X.prog.saved X.arch X.func) σt d.val

/-- **The heap at a cut**: the pinned heap view is the machine's own, it reads the program's literals, as its constant
area, and the words outside the young generation are in the machine's memory. -/
def CutHeap (arch : MachEv.Arch) (prog : MachEv.Prog) (view : HeapView) (σt : MachEv.State World) : Prop := 
  view.Sees prog.literals ∧ MachEv.OffInMem prog σt ∧ view = MachEv.heapView arch prog σt ∧
    ∀ a, ((σt.proc.off a).orElse fun _ => prog.literals a).isSome → a + 8 ≤ 2 ^ 64

/-- A machine whose regions are apart reads every literal in its own heap view. -/
theorem heapView_literal {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {s : MachEv.State World}
    (sep : MachEv.Separated arch abi s) (off : MachEv.OffSeparated abi prog s) {x : Nat} {w : UInt64}
    (h : prog.literals x = some w) : (MachEv.heapView arch prog s).stable x = some w ∧
      ((MachEv.heapView arch prog s).consts x).isSome := by
  have hl : (prog.literals x).isSome = true := by rw [h]; rfl
  have hoff : s.proc.off x = none := by
    cases e : s.proc.off x with
    | none => rfl
    | some v =>
      have := off.offLitsApart x (by rw [e]; rfl) x hl
      omega
  obtain ⟨-, hy, -, -, -, hctx⟩ := off x (by rw [hoff]; exact hl)
  have hr := sep.1
  refine ⟨?_, hl⟩
  show (if (List.range 8).any (fun i => s.proc.ctxAddrs (x + i)) = true then none
    else if s.proc.youngLo.toNat ≤ x ∧ x + 8 ≤ (s.m.regs arch.heapReg).toNat then Memory.words s.m.mem x
    else (s.proc.off x).orElse fun _ => prog.literals x) = some w
  have hany : (List.range 8).any (fun i => s.proc.ctxAddrs (x + i)) = false := by
    rw [List.any_eq_false]
    intro i hi
    rw [List.mem_range] at hi
    rw [hctx (x + i) (by omega) (by omega)]; decide
  rw [if_neg (by rw [hany]; decide), if_neg (by omega), hoff]
  exact h

/-- **The heap at a cut whose pinned view is the machine's own**: every cut the run enters. -/
theorem cutHeap_of {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {s : MachEv.State World}
    (sep : MachEv.Separated arch abi s) (off : MachEv.OffSeparated abi prog s) (mem : MachEv.OffInMem prog s) :
    CutHeap arch prog (MachEv.heapView arch prog s) s :=
  ⟨fun _ _ h => heapView_literal sep off h, mem, rfl, fun a h => (off a h).1⟩

/-- **At a function's entry**: a machine that has not entered its frame, whose SP and `ctx` are the pinned ones. -/
theorem cutFrame_entry {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {c : Nat} {l : U32 × U32}
    (hl : X.cert.cut.cuts.val[c]? = some l) (h0 : l.1.val = 0) {σt : MachEv.State World}
    (hctx : σt.m.regs X.arch.ctxReg = pin.ctx) (hsp : σt.m.regs X.arch.spReg = pin.sp) (he : σt.entered = false) :
    CutFrame X W pin c σt :=
  ⟨0#i64, cutOff_entry hl h0, hctx, by rw [hsp]; exact (BitVec.add_zero _).symm, .inl rfl, fun _ => .inl he⟩

/-- **The walk's position at the first step of a path of the cut**, from the segment's first call (`CallsOf.start`). -/
theorem tgtPc_start {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {c : Nat} {σt : MachEv.State World}
    (fr : CutFrame X W pin c σt) (hf : σt.func = X.func) (hpc : σt.m.pc = cutPc X c)
    (hri : W.p0.ri.sp.val = X.arch.spReg ∧ W.p0.ri.ctx.val = X.arch.ctxReg)
    (code : X.prog.funcs[X.func]? = some W.mf.ops.val) {ci : Usize} (hci : ci.val = c)
    (hs : ci.val < X.segs.val.length)
    (I : Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci)) {b : I64}
    {c0 : Call W.mf W.sigs W.atoms} (hb : CutOff X W ci.val b) (h0 : W.C ci 0 = some c0)
    (ha : Absorb W.mf W.sigs W.atoms W.p0 (cutPc X ci.val, b) c0.entry)
    {y : BeamcProofs.RouteB.Checker.Walk.WState} (hy : y.2.2.1.step.val = 0) : TgtPc X W pin ci σt y := by
  subst hci
  obtain ⟨d, hd, hctx, hsp, ei, un⟩ := fr
  obtain rfl := cutOff_unique hd hb
  have z := I.at_zero h0
  have rest := (I.lp _ _ h0).2
  refine ⟨hf, hs, c0, d, code, I, by rw [hy]; exact h0, .inl ⟨by rw [hpc]; exact ha, fun _ => by rw [hy, z],
    .inr ⟨h0, ?_, by rintro ⟨-, -, hj, -⟩; omega⟩⟩, ?_, ?_, ei, .inl un⟩
  · rintro ⟨-, ⟨cond, l, hop⟩, e, he, hk⟩
    rw [hy] at he
    obtain ⟨-, _, ks, _, _, hl, -, hj, -⟩ :=
      BeamcProofs.CertCheck.JccSteps.jcc_end c0 hop (Nat.le_of_eq z) he hk
    rcases hl with ⟨-, -, _, _, _, rfl | rfl⟩ | ⟨_, -, -, _, _, _, _, rfl⟩ <;>
      simp only [List.length_cons, List.length_nil] at hj <;> omega
  · rw [rest.ri, hri.2]; exact hctx
  · rw [rest.ri, hri.1]; exact hsp

end BeamcProofs.CertCheck.CutFrame

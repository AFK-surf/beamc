import BeamcProofs.RouteB.Checker.CalleeKept
import BeamcProofs.Sim.FullReprFacts

/-!
# Back from a packed resolver's builtin (`StepFacts.out` at `ApplyMfaPacked`; LV; x86-64)

The resolver's row lands at its compare; the macro step goes on over the untaken `Jcc` to the `CallInd` through
`beamc_xret` (or, in a tail call, stops at the `FrameExit`). `callBack_silent`: those steps write the return register
and no word of the live stack, so the machine after them is back from the call as after a compiled callee, whose summary
row (`CalleeRow`) leaves every `ctx` word open. That is what `BarTgtRun.barTgt_run` takes.

* `roots_cases`, `roots_widen`: the roots of a row are the frames' and some `ctx` words;
* `roots_reg`: a register root is callee-saved, so never the return register.
-/

namespace BeamcProofs.RouteB.Checker.ResolverBack

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee
open BeamcProofs.RouteB.Checker.CalleeRun

variable {World : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}

/-- **A root is a frame's or a `ctx` word.** -/
theorem roots_cases {s : MachEv.State World} {k liveX : Nat} {w : CtxField → Bool} {l : Loc}
    (h : l ∈ machRoots arch abi prog s k liveX w) :
    l ∈ machRoots arch abi prog s k 0 (fun _ => true) ∨
      ∃ f, CtxReal abi f ∧ l = Loc.slot (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)) := by
  unfold machRoots at h ⊢
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact .inl (List.mem_append_left _ (List.mem_append_left _ h))
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
      have hm := (List.mem_filter.mp hf).1
      refine .inr ⟨f, ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> trivial
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have hm := List.mem_range.mp (List.mem_filter.mp hi).1
    exact .inr ⟨.xReg i, (Nat.lt_min.mp hm).2, rfl⟩

/-- The frames' roots are roots of every row. -/
theorem roots_widen {s : MachEv.State World} {k liveX : Nat} {w : CtxField → Bool} {l : Loc}
    (h : l ∈ machRoots arch abi prog s k 0 (fun _ => true)) : l ∈ machRoots arch abi prog s k liveX w := by
  unfold machRoots at h ⊢
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · obtain ⟨f, hf, -⟩ := List.mem_map.mp h
      have hm := (List.mem_filter.mp hf).2
      simp at hm
  · obtain ⟨i, hi, -⟩ := List.mem_map.mp h
    have hm := (List.mem_filter.mp hi).2
    simp at hm

/-- **A register root is callee-saved.** -/
theorem roots_reg (fc : FrameCert arch prog) {s : MachEv.State World} {k : Nat} {r : Nat}
    (h : Loc.reg r ∈ machRoots arch abi prog s k 0 (fun _ => true)) : r ∈ arch.csrs := by
  have row : ∀ g p, FLoc.reg r ∈ (prog.stackRoots g p).getD [] → r ∈ arch.csrs := by
    intro g p hr
    cases hrs : prog.stackRoots g p with
    | none => rw [hrs] at hr; simp at hr
    | some rs =>
      rw [hrs] at hr
      exact (BeamcProofs.Sim.F0.savedCsrs_sublist _ _).subset (fc.regs _ _ rs hrs r (by simpa using hr))
  unfold machRoots at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨x, hx, e⟩ := List.mem_map.mp h
        cases x with
        | slot off => simp [FLoc.at] at e
        | reg q =>
          simp only [FLoc.at, Loc.reg.injEq] at e
          rw [e] at hx
          exact row _ _ hx
      · obtain ⟨⟨fr, j⟩, -, h⟩ := List.mem_flatMap.mp h
        obtain ⟨x, hx, e⟩ := List.mem_map.mp h
        cases x with
        | slot off => simp [frameLoc] at e
        | reg q =>
          simp only [frameLoc] at e
          split at e
          · cases e
          · simp only [Loc.reg.injEq] at e
            rw [e] at hx
            exact row _ _ hx
    · obtain ⟨_, -, e⟩ := List.mem_map.mp h
      cases e
  · obtain ⟨_, -, e⟩ := List.mem_map.mp h
    cases e

/-- **Back from a call whose row was followed by silent steps**: from the row's end `s1` the run moved on to `s'`, which
differs in the pc, the return register and no word of the live stack; `rowC` is the call's row, `row` a compiled
callee's summary. -/
theorem callBack_silent {row rowC : AbiRow} (cr : CalleeRow row) (fc : FrameCert Arch.x86 prog)
    {s s1 s' : MachEv.State World} (site : SiteOk Arch.x86 abi prog s) (coll : rowC.collects = true)
    (noS : rowC.writtenSlots s.m = []) (cb : CallBack Arch.x86 abi prog rowC s s1) (pc : s'.m.pc = s.m.pc + 1)
    (func : s'.func = s1.func) (frames : s'.frames = s1.frames) (out : s'.outcome = s1.outcome)
    (ent : s'.entered = s1.entered) (proc : s'.proc = s1.proc)
    (regs : ∀ r, r ≠ Arch.x86.retReg → s'.m.regs r = s1.m.regs r)
    (mem : ∀ a : BitVec 64, InStack Arch.x86 s a.toNat → s'.m.mem.read64 a = s1.m.mem.read64 a)
    (view : heapView Arch.x86 prog s' = heapView Arch.x86 prog s1) : CallBack Arch.x86 abi prog row s s' := by
  have apart := ctxApart_of_sep site.sep site.lo
  have inS := sRootsIn_of (abi := abi) (curRoots_of fc site.chain)
    (callerRoots_of saveLayout_x86 fc site.chain)
  -- a frame's root reads after the silent steps as after the row
  have rd : ∀ l ∈ machRoots Arch.x86 abi prog s (s.m.pc + 1) 0 (fun _ => true), s'.read l = s1.read l := by
    intro l hl
    cases l with
    | slot a => exact mem a (inS a hl)
    | reg r =>
      refine regs r fun e => ?_
      have h := roots_reg fc hl
      rw [e] at h
      simp [Arch.x86] at h
  have narrow : ∀ {liveX : Nat} {w : CtxField → Bool} {l : Loc},
      l ∈ machRoots Arch.x86 abi prog s (s.m.pc + 1) liveX w →
      (∀ a, l = Loc.slot a → InStack Arch.x86 s a.toNat) →
      l ∈ machRoots Arch.x86 abi prog s (s.m.pc + 1) 0 (fun _ => true) := by
    intro liveX w l hl hin
    rcases roots_cases hl with h | ⟨f, hf, h⟩
    · exact h
    · exact absurd (hin _ h) (apart f hf)
  have hh := cb.heap
  simp only [coll, ↓reduceIte] at hh
  obtain ⟨⟨rep, mb, d1, d2, pe, -⟩, csr⟩ := hh
  refine ⟨pc, func.trans cb.func, frames.trans cb.frames, out.trans cb.running,
    (regs _ (by decide)).trans cb.sp, (regs _ (by decide)).trans cb.ctx, by rw [proc]; exact cb.ctxAddr,
    fun h => ent.trans (cb.entered h), fun f _ h => ?_, fun a ha h8 => ?_, ?_, fun _ => ?_⟩
  · rw [cr.ctxWrites] at h
    cases h
  · have lt : a < 2 ^ 64 := by
      have := s.stackTop.isLt
      have := ha.2
      omega
    have ea : (BitVec.ofNat 64 a).toNat = a := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt lt
    have ha' : InStack Arch.x86 s (BitVec.ofNat 64 a).toNat := by
      rw [ea]
      exact ha
    rcases cb.stack a ha h8 with ⟨_, _, h, -⟩ | h | ⟨-, h⟩
    · rw [noS] at h
      cases h
    · exact .inr (.inl ((mem _ ha').trans h))
    · refine .inr (.inr ⟨cr.collects, ?_⟩)
      exact roots_widen (narrow h fun b hb => by cases hb; exact ha')
  · simp only [cr.collects, ↓reduceIte]
    refine ⟨⟨fun l hl v hv => ?_, ?_, ?_, ?_, ?_, fun k hk => ?_⟩, fun r hr hn => ?_⟩
    · rw [cr.ctxWrites, cr.noX] at hl
      rw [view, rd l hl]
      exact rep l (roots_widen hl) v hv
    · rw [view, proc]
      exact mb
    · rw [view, proc]
      exact d1
    · rw [view, proc]
      exact d2
    · rw [view, proc]
      exact pe
    · rw [cr.noX] at hk
      omega
    · refine (regs r fun e => ?_).trans (csr r hr fun h => hn ?_)
      · rw [e] at hr
        simp [Arch.x86] at hr
      · exact roots_widen (narrow h fun _ h => by cases h)
  · obtain ⟨gf, g0, gm⟩ := cb.move coll
    refine ⟨gf, g0, fun l hl hv => ?_⟩
    rw [cr.ctxWrites, cr.noX] at hl
    rw [rd l hl]
    exact gm l (roots_widen hl) hv

end BeamcProofs.RouteB.Checker.ResolverBack

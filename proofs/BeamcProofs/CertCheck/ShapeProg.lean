import BeamcProofs.CertCheck.ShapeFlagsRun
import BeamcProofs.CertCheck.ShapeProbe
import BeamcProofs.CertCheck.ShapeRoots
import BeamcProofs.CertCheck.StructProg

/-!
# CUT-STRUCT-UNCHECKED: the cut-only checks on the program (V1b)

`ProgStruct low mach` (every selected function passes `check_func_struct`) read on a program `P` whose
functions are the selected ones (`ProgIn`), check by check, in the terms the CUT guard takes them
(CUT-P-GUARD, K2's `CodeStatic`; CUT-P-CALLEE, P1's `FrameCert.regs`).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.CertCheck.StructProg

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck BeamcProofs.Sim.F0.CertBridge
open MachEv MachRel
open BeamcCore.MachVerify
open Result ControlFlow
open BeamcProofs.CertCheck.StructFacts BeamcProofs.CertCheck.ShapeOps
open BeamcProofs.Top (FrameDepth)

/-- The x86-64 registers of an accepted record. -/
theorem regs_x86 {mf : BeamcCore.Mach.mach.PhysMachFunction} {x : RFx}
    (a : StructAcc .LinuxX86_64 mf x) :
    x.a.sp = 4#u8 ∧ x.a.ctx = 15#u8 ∧ x.a.ret = 0#u8 ∧ x.a.lr = false := by
  have h1 := a.ar.sp
  have h2 := a.ar.ctx
  have h3 := a.ar.ret
  have h4 := a.ar.lr
  exact ⟨UScalar.eq_of_val_eq (by rw [h1]; rfl), UScalar.eq_of_val_eq (by rw [h2]; rfl),
    UScalar.eq_of_val_eq (by rw [h3]; rfl), by rw [h4]; rfl⟩

section

variable {low : BeamcCore.Mach.lower_rt.LowProgram} {mach : BeamcCore.Mach.mach.PhysMachProgram}
  {P : Prog}

/-- Function `g` of `P` with its record: the structural facts and the cut-only ones. -/
structure Rec (low : BeamcCore.Mach.lower_rt.LowProgram) (P : Prog) (g : Nat)
    (ops : List beamc_core.mach.MachOp) (x : RFx) : Prop where
  acc : StructAcc .LinuxX86_64 x.mf x
  shape : ShapeAcc .LinuxX86_64 (alloc.vec.Vec.len low.functions) x
  mfIn : MfIn Arch.x86.csrs P g x.mf
  ops : x.mf.ops.val = ops
  frame : x.frame.val = P.frameSize g

theorem rec_of {g : Nat} (hin : ProgIn mach P) (hg : g < mach.functions.val.length) {x : RFx}
    (a : StructAcc .LinuxX86_64 mach.functions.val[g] x)
    (w : BeamcCore.CertCheck.mach_verify.cert.cut_shape_why .LinuxX86_64 (alloc.vec.Vec.len low.functions) x =
      ok 0#u16) {ops : List beamc_core.mach.MachOp} (hf : P.funcs[g]? = some ops) : Rec low P g ops x := by
  have mi := hin.mfIn g hg
  have hm := a.hmf
  rw [← hm] at mi a
  have ho := mi.hops
  rw [hf] at ho
  exact ⟨a, shapeAcc_of_why w, mi, (Option.some.inj ho).symm, by rw [mi.frame]; exact a.frame⟩

theorem ProgStruct.recOf (h : ProgStruct low mach) (hin : ProgIn mach P) {g : Nat}
    {ops : List beamc_core.mach.MachOp} (hf : P.funcs[g]? = some ops) : ∃ x, Rec low P g ops x := by
  have hg := hin.funcs g ops hf
  obtain ⟨x, a, w⟩ := h.shape hg
  exact ⟨x, rec_of hin hg a w hf⟩

/-- 116 (MACHEV-JUMP-TABLE): no function has a jump table, the cut route's `check_program_strict_noTables`. -/
theorem ProgStruct.noTables (h : ProgStruct low mach) :
    ∀ g (hg : g < mach.functions.val.length), mach.functions.val[g].jump_tables.val = [] := by
  intro g hg
  obtain ⟨x, a, w⟩ := h.shape hg
  rw [← a.hmf]
  exact (shapeAcc_of_why w).no_tables

/-- 116: so no op of a program with the selected functions' tables dispatches through one: `ProgOk.noDense` on the
cut route. -/
theorem ProgStruct.noDense (h : ProgStruct low mach)
    (dense : ∀ g d, P.denseTables g d = BeamcProofs.Top.machDenseTables mach.functions.val g d) :
    ∀ f pc, P.denseAt f pc = none :=
  Prog.denseAt_none_of fun g d => by
    rw [dense]
    exact BeamcProofs.Top.machDenseTables_none h.noTables g d

/-- 111: no function is empty. -/
theorem ProgStruct.nonempty (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ (g : Nat) (ops : List beamc_core.mach.MachOp), P.funcs[g]? = some ops → 0 < ops.length := by
  intro g ops hf
  obtain ⟨x, r⟩ := h.recOf hin hf
  rw [← r.ops]; exact r.shape.last.1

/-- 111: an op that does not end the code has a successor. -/
theorem ProgStruct.inside (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ (g : Nat) (ops : List beamc_core.mach.MachOp) (k : Nat) (op : beamc_core.mach.MachOp),
      P.funcs[g]? = some ops → ops[k]? = some op → ¬ EndOp op → k + 1 < ops.length := by
  intro g ops k op hf hk hn
  obtain ⟨x, r⟩ := h.recOf hin hf
  obtain rfl := r.ops
  exact r.shape.inside hk hn

/-- 108: no division and no float arithmetic. -/
theorem ProgStruct.noArith (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ g k op, P.opAt g k = some op → ¬ ArithOp op := by
  intro g k op hop
  obtain ⟨ops, hf, hk⟩ := opAt_ops hop
  obtain ⟨x, r⟩ := h.recOf hin hf
  rw [← r.ops] at hk
  exact r.shape.no_arith hk

/-- 108: no wait for a message. -/
theorem ProgStruct.noWait (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ g k n, P.opAt g k ≠ some (.CallRt .RecvWait n) := by
  intro g k n hop
  obtain ⟨ops, hf, hk⟩ := opAt_ops hop
  obtain ⟨x, r⟩ := h.recOf hin hf
  rw [← r.ops] at hk
  exact r.shape.no_wait hk

/-- 106: every jump's label is bound. -/
theorem ProgStruct.jumpLabel (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ (g : Nat) (ops : List beamc_core.mach.MachOp) (k : Nat) (l : U32), P.funcs[g]? = some ops →
      (ops[k]? = some (.Jmp l) ∨ ∃ c, ops[k]? = some (.Jcc c l)) →
      ∃ j : Nat, ops[j]? = some (.Label l) := by
  intro g ops k l hf hk
  obtain ⟨x, r⟩ := h.recOf hin hf
  obtain rfl := r.ops
  exact r.shape.jump_label r.acc.labels hk

/-- 109 -/
theorem ProgStruct.loadSize (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ g k d b i sz, P.opAt g k = some (.LoadIdx d b i sz) → LoadIdxSize sz := by
  intro g k d b i sz hop
  obtain ⟨ops, hf, hk⟩ := opAt_ops hop
  obtain ⟨x, r⟩ := h.recOf hin hf
  rw [← r.ops] at hk
  exact r.shape.load_size hk

/-- 107: a direct call goes to a function of the lowered program or to a call thunk. -/
theorem ProgStruct.callFunc (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ g k f n, P.opAt g k = some (.CallFunc f n) →
      f.val < low.functions.val.length ∨ (BeamcProofs.Top.reservedThunk f.val).isSome := by
  intro g k f n hop
  obtain ⟨ops, hf, hk⟩ := opAt_ops hop
  obtain ⟨x, r⟩ := h.recOf hin hf
  rw [← r.ops] at hk
  simpa [alloc.vec.Vec.len] using r.shape.callFunc hk

/-- 107: a direct tail jump goes to a function of the lowered program. -/
theorem ProgStruct.tailFunc (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ g k f, P.opAt g k = some (.TailJmpFunc f) → f.val < low.functions.val.length := by
  intro g k f hop
  obtain ⟨ops, hf, hk⟩ := opAt_ops hop
  obtain ⟨x, r⟩ := h.recOf hin hf
  rw [← r.ops] at hk
  simpa [alloc.vec.Vec.len] using r.shape.tailFunc hk

/-- 105: an indirect call ends a packed resolver's call. -/
theorem ProgStruct.callInd (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ (g : Nat) (ops : List beamc_core.mach.MachOp) (k : Nat) (r : U8) (n : U32),
      P.funcs[g]? = some ops → ops[k]? = some (.CallInd r n) →
      r = 0#u8 ∧ ∃ j, k = j + 3 ∧ ResolverAt ops 0#u8 j ∧
        ∃ f n, ops[j]? = some (.CallFunc f n) ∧ f.val = 2 ^ 32 - 4 := by
  intro g ops k r n hf hk
  obtain ⟨x, rc⟩ := h.recOf hin hf
  obtain ⟨-, -, hret, -⟩ := regs_x86 rc.acc
  obtain rfl := rc.ops
  have := rc.shape.callInd hk
  rwa [hret] at this

/-- 105: an indirect tail jump ends one too, right after the frame's exit. -/
theorem ProgStruct.tailInd (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ (g : Nat) (ops : List beamc_core.mach.MachOp) (k : Nat) (r : U8),
      P.funcs[g]? = some ops → ops[k]? = some (.TailJmpInd r) →
      r = 0#u8 ∧ ∃ j, k = j + 4 ∧ (∃ fr, ops[j + 3]? = some (.FrameExit fr)) ∧ ResolverAt ops 0#u8 j := by
  intro g ops k r hf hk
  obtain ⟨x, rc⟩ := h.recOf hin hf
  obtain ⟨-, -, hret, -⟩ := regs_x86 rc.acc
  obtain rfl := rc.ops
  have := rc.shape.tailInd hk
  rwa [hret] at this

/-- 102: a function without a frame has no op that needs one. -/
theorem ProgStruct.frameless (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ (g : Nat) (ops : List beamc_core.mach.MachOp) (k : Nat) (op : beamc_core.mach.MachOp),
      P.funcs[g]? = some ops → P.frameSize g = 0 → ops[k]? = some op → NoFrameOp op := by
  intro g ops k op hf h0 hk
  obtain ⟨x, r⟩ := h.recOf hin hf
  obtain ⟨_, _, _, _, hall⟩ := r.shape.frameAt (arch := Arch.x86)
  rw [← r.ops] at hk
  exact (hall k (List.getElem?_eq_some_iff.mp hk).1 op hk).1 (by rw [r.frame]; exact h0)

/-- 103: a call that may collect names a StackMap row of its function. -/
theorem ProgStruct.rowNamed (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ g k op sp, P.opAt g k = some op →
      BeamcCore.CertCheck.mach_verify.cert.collecting_safepoint op = ok (some sp) →
      ∃ hg : g < mach.functions.val.length,
        RowNamed mach.functions.val[g].safepoints.val.length sp := by
  intro g k op sp hop hs
  obtain ⟨ops, hf, hk⟩ := opAt_ops hop
  have hg := hin.funcs g ops hf
  obtain ⟨x, a, w⟩ := h.shape hg
  have r := rec_of hin hg a w hf
  rw [← r.ops] at hk
  have := r.shape.callRow hk hs
  rw [a.hmf] at this
  exact ⟨hg, this⟩

/-- 113: every frame, with a return address, fits the guard. -/
theorem ProgStruct.window (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ g, P.frameSize g + 8 ≤ 18560 := by
  intro g
  rcases Nat.lt_or_ge g mach.functions.val.length with hg | hg
  · obtain ⟨x, a, w⟩ := h.shape hg
    have r := rec_of hin hg a w (hin.mfIn g hg).hops
    have := r.shape.window
    rw [r.frame] at this
    omega
  · rw [hin.frame0 g hg]; omega

/-- 114: in a function that calls a compiled function, the stack check is right before every
`FrameEnter`; its scratch registers are not pinned. -/
theorem ProgStruct.probe (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ (g : Nat) (ops : List beamc_core.mach.MachOp), P.funcs[g]? = some ops →
      (∃ (k : Nat) (op : beamc_core.mach.MachOp), ops[k]? = some op ∧ PushesFrame op) →
      ∀ (q : Nat) (fr : U32), ops[q]? = some (.FrameEnter fr) →
        ∃ c s0 s1 off offL lg lb fr',
          CheckAt ops 4#u8 15#u8 (P.frameSize g) q c s0 s1 off offL lg lb fr' ∧
          pinnedB Arch.x86 s0.val = false ∧ pinnedB Arch.x86 s1.val = false := by
  rintro g ops hf ⟨k, op, hk, hp⟩ q fr hq
  obtain ⟨x, r⟩ := h.recOf hin hf
  obtain ⟨hsp, hctx, -, -⟩ := regs_x86 r.acc
  obtain rfl := r.ops
  obtain ⟨c, s0, s1, off, offL, lg, lb, fr', ck, p0, p1⟩ := r.shape.probe_at hk hp hq
  rw [hsp, hctx, r.frame] at ck
  exact ⟨c, s0, s1, off, offL, lg, lb, fr', ck, (pinned_ok (x := x) (arch := Arch.x86) r.acc.ar p0).symm,
    (pinned_ok (x := x) (arch := Arch.x86) r.acc.ar p1).symm⟩

/-- 110: every function has a table of defined conditions. -/
theorem ProgStruct.flagLaws (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∃ fl : Nat → Nat → beamc_core.mach.Cond → Prop,
      ∀ (g : Nat) (ops : List beamc_core.mach.MachOp), P.funcs[g]? = some ops → FlagLaws ops (fl g) := by
  have each : ∀ g : Nat, ∃ fl : Nat → beamc_core.mach.Cond → Prop,
      ∀ (ops : List beamc_core.mach.MachOp), P.funcs[g]? = some ops → FlagLaws ops fl := by
    intro g
    cases hf : P.funcs[g]? with
    | none => exact ⟨fun _ _ => False, fun ops e => by cases e⟩
    | some ops =>
      obtain ⟨x, r⟩ := h.recOf hin hf
      obtain ⟨-, -, -, hlr⟩ := regs_x86 r.acc
      have hn : x.label_at.val.length ≤ NONE := by
        rw [r.acc.nlabels]
        have := x.mf.num_labels.hBounds
        simp [NONE]
        scalar_tac
      obtain ⟨fl, hl⟩ := r.shape.flagLaws hlr r.acc.labels hn r.acc.small
      rw [r.ops] at hl
      exact ⟨fl, fun ops' e => by rw [← Option.some.inj e]; exact hl⟩
  choose fl hfl using each
  exact ⟨fl, hfl⟩

/-- 115: a register the StackMap reads in `g` is one `g` saves. -/
theorem ProgStruct.regs (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∀ g p rs, P.stackRoots g p = some rs → ∀ r, FLoc.reg r ∈ rs → r ∈ P.saved Arch.x86 g := by
  intro g p rs hrs r hr
  rcases Nat.lt_or_ge g mach.functions.val.length with hg | hg
  · obtain ⟨x, a, w⟩ := h.shape hg
    have rc := rec_of hin hg a w (hin.mfIn g hg).hops
    exact rc.shape.regs rc.mfIn hrs hr
  · rw [hin.roots0 g p hg] at hrs; cases hrs

/-- **The frame table with the checks that read it**: `FrameDepth` (61), no frame up without one, every
runtime call of a function with a frame made with it up (102), and every store off SP made with the
frame up and inside it (112). -/
theorem ProgStruct.depthTable (h : ProgStruct low mach) (hin : ProgIn mach P) :
    ∃ dep : Nat → Nat → Bool, FrameDepth P dep ∧
      (∀ g k, dep g k = true → P.frameSize g ≠ 0) ∧
      (∀ g k sym n, P.opAt g k = some (.CallRt sym n) → P.frameSize g ≠ 0 → dep g k = true) ∧
      (∀ g k r b off, P.opAt g k = some (.Store r b off) → b.val = 4 →
        dep g k = true ∧ 0 ≤ off.val ∧ off.val + 8 ≤ (P.frameSize g : Int)) := by
  obtain ⟨dep, hd, hdep, hout⟩ := h.depth hin
  refine ⟨dep, hd, up_of_depth hin hdep hout, ?_, ?_⟩
  · intro g k sym n hop hne
    obtain ⟨ops, hf, hk⟩ := opAt_ops hop
    have hg := hin.funcs g ops hf
    obtain ⟨x, q, kc, ⟨a, w⟩, hq, hkc, ht⟩ := hdep g hg
    have r := rec_of hin hg a w hf
    obtain ⟨q', kc', hq', hkc', hall⟩ := r.shape.frameAt (arch := Arch.x86)
    rw [hq] at hq'; cases Result.ok_injective hq'
    rw [hkc] at hkc'; cases Result.ok_injective hkc'
    rw [← r.ops] at hk
    rw [ht]
    exact (hall k (List.getElem?_eq_some_iff.mp hk).1 _ hk).2 (by rw [r.frame]; exact hne) sym n rfl
  · intro g k r0 b off hop hb
    obtain ⟨ops, hf, hk⟩ := opAt_ops hop
    have hg := hin.funcs g ops hf
    obtain ⟨x, q, kc, ⟨a, w⟩, hq, hkc, ht⟩ := hdep g hg
    have r := rec_of hin hg a w hf
    obtain ⟨hsp, -, -, -⟩ := regs_x86 r.acc
    obtain ⟨q', kc', hq', hkc', hall⟩ := r.shape.spStore (arch := Arch.x86)
    rw [hq] at hq'; cases Result.ok_injective hq'
    rw [hkc] at hkc'; cases Result.ok_injective hkc'
    rw [← r.ops] at hk
    have hb' : b = x.a.sp := by rw [hsp]; exact UScalar.eq_of_val_eq (by rw [hb]; rfl)
    have := hall k (List.getElem?_eq_some_iff.mp hk).1 r0 b off hk hb'
    rw [r.frame] at this
    rw [ht]
    exact this

end

end BeamcProofs.CertCheck.StructProg

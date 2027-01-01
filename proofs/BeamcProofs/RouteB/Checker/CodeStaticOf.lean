import BeamcProofs.CertCheck.ShapeProg
import BeamcProofs.RouteB.Checker.RunGuard

/-!
# CUT-STRUCT-UNCHECKED: `CodeStatic` from an accepted CUT check (V1b)

`RunGuard.CodeStatic`, the static facts of the code that K2's run induction (CUT-P-GUARD) reads, from
`ProgStruct` (every selected function passes `check_func_struct`), on a program `P` with the selected
functions (`ProgIn`) whose StackMap rows are the selected ones (`machStackRoots`), under the concrete
runtime table.

What `check_func_struct` does not say stays a hypothesis: the instance's facts
(`beamc_xret` is no function entry; logic ops and shifts set the flags; the reserved thunk ids are
free).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.RouteB.Checker.CodeStaticOf

open beamc_core BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.CertCheck.StructProg BeamcProofs.CertCheck.ShapeOps
open BeamcProofs.RouteB.Checker.RunFrames BeamcProofs.RouteB.Checker.RunFlags
open BeamcProofs.RouteB.Checker.RunStep BeamcProofs.RouteB.Checker.RunInd
open BeamcProofs.RouteB.Checker.RunProbe BeamcProofs.RouteB.Checker.RunGuard
open BeamcProofs.Top (machStackRoots callSafepoint reservedThunk)

/-! ## The conditions (110) -/

theorem intCond_of {c : mach.Cond}
    (h : HasC BeamcCore.CertCheck.mach_verify.cert.FLAGS_INT c) : intCond c = true := by
  have e : BeamcCore.CertCheck.mach_verify.cert.FLAGS_INT.val = 4095 := by
    unfold BeamcCore.CertCheck.mach_verify.cert.FLAGS_INT; rfl
  unfold HasC at h
  rw [e] at h
  revert h
  cases c <;> decide

theorem addCond_of {c : mach.Cond}
    (h : HasC BeamcCore.CertCheck.mach_verify.cert.FLAGS_ADD c) : addCond c = true := by
  have e : BeamcCore.CertCheck.mach_verify.cert.FLAGS_ADD.val = 3075 := by
    unfold BeamcCore.CertCheck.mach_verify.cert.FLAGS_ADD; rfl
  unfold HasC at h
  rw [e] at h
  revert h
  cases c <;> decide

theorem zeroCond_of {c : mach.Cond}
    (h : HasC BeamcCore.CertCheck.mach_verify.cert.FLAGS_ZERO c) : zeroCond c = true := by
  have e : BeamcCore.CertCheck.mach_verify.cert.FLAGS_ZERO.val = 3 := by
    unfold BeamcCore.CertCheck.mach_verify.cert.FLAGS_ZERO; rfl
  unfold HasC at h
  rw [e] at h
  revert h
  cases c <;> decide

theorem aluSets_of {op : mach.AluOp} {a : U32} {c : mach.Cond}
    (h : BeamcCore.CertCheck.mach_verify.cert.alu_flags op false = .ok a) (hc : HasC a c) :
    aluSets op c = true := by
  unfold BeamcCore.CertCheck.mach_verify.cert.alu_flags at h
  cases op <;> simp only [Bool.false_eq_true, if_false] at h <;> cases Result.ok_injective h
  case Add => exact addCond_of hc
  case Mul => exact absurd hc (hasC_zero c)
  all_goals exact intCond_of hc

/-- One op's effect on the known conditions, in `FlagStatic.next`'s terms. -/
theorem sets_or_keeps {op : mach.MachOp} {b a : U32} {c : mach.Cond} (h : Follows op b a)
    (hc : HasC a c) : sets op c = true ∨ (keeps op = true ∧ HasC b c) := by
  unfold Follows at h
  cases op
  case MovRR | MovRI | Load | Store | Lea | LoadIdx | Bswap | LeaSym | PrimDesc | SetCC | Jcc =>
    cases Result.ok_injective h; exact .inr ⟨rfl, hc⟩
  case AluRR op _ _ => exact .inl (aluSets_of (op := op) h hc)
  case AluRI op _ _ => exact .inl (aluSets_of (op := op) h hc)
  case CmpRR => cases Result.ok_injective h; exact .inl (intCond_of hc)
  case CmpRI => cases Result.ok_injective h; exact .inl (intCond_of hc)
  case MulOvf =>
    left
    have e : a.val = 2 ^ condIdx .MulOvf := cond_bit_ok h
    unfold HasC at hc
    rw [e] at hc
    cases c <;> first | rfl | exact absurd hc (by decide)
  case Shift r1 r2 amt =>
    left
    unfold BeamcCore.CertCheck.mach_verify.cert.flags_after at h
    simp only [Bool.false_eq_true, if_false] at h
    obtain ⟨i, hi, h⟩ := BeamcProofs.Sim.F0.CertBridge.bind_ok_iff.mp h
    have hv : i.val = amt.val % 64 := by
      have sp := UScalar.rem_spec amt (y := 64#u8) (by decide)
      rw [hi] at sp
      simpa using (Aeneas.Std.WP.spec_ok _).mp sp
    rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨hne, h⟩
    · cases Result.ok_injective h; exact absurd hc (hasC_zero c)
    · cases Result.ok_injective h
      have h0 : amt.val % 64 ≠ 0 := fun e =>
        hne (UScalar.eq_of_val_eq (by rw [hv, e]; rfl))
      show (decide (amt.val % 64 ≠ 0) && zeroCond c) = true
      rw [zeroCond_of hc, decide_eq_true h0]; rfl
  all_goals
    cases Result.ok_injective h
    exact absurd hc (hasC_zero c)

section

variable {World : Type} {low : BeamcCore.Mach.lower_rt.LowProgram}
  {mach : BeamcCore.Mach.mach.PhysMachProgram} {P : Prog}
  {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}

theorem opAt_of {g k : Nat} {ops : List beamc_core.mach.MachOp} (hf : P.funcs[g]? = some ops) :
    P.opAt g k = ops[k]? := by
  unfold Prog.opAt; rw [hf]; rfl

/-- 110, as `FlagStatic`. -/
theorem flagStatic_of (h : ProgStruct low mach) (hin : ProgIn mach P)
    (env : ∀ g, (P.consts g).logicFlags = true ∧ (P.consts g).shiftFlags = true) :
    ∃ fl, FlagStatic P fl := by
  classical
  obtain ⟨F, hF⟩ := h.flagLaws hin
  refine ⟨fun g k c => decide ((P.funcs[g]?).isSome ∧ F g k c), ?_, ?_, ?_, ?_, env⟩
  · intro g c
    refine decide_eq_false fun hc => ?_
    obtain ⟨ops, hf⟩ := Option.isSome_iff_exists.mp hc.1
    exact (hF g ops hf).entry c hc.2
  · intro g k op c hop hj hc
    obtain ⟨hs, hc⟩ := of_decide_eq_true hc
    obtain ⟨ops, hf⟩ := Option.isSome_iff_exists.mp hs
    rw [opAt_of hf] at hop
    rcases (hF g ops hf).next k op c hop hj hc with ⟨l, rfl, hc⟩ | ⟨b, a, hfo, ha, hb⟩
    · exact .inr ⟨rfl, decide_eq_true ⟨hs, hc⟩⟩
    · rcases sets_or_keeps hfo ha with e | ⟨e, hbc⟩
      · exact .inl e
      · exact .inr ⟨e, decide_eq_true ⟨hs, hb c hbc⟩⟩
  · intro g ops k j l c hf hk hl hc
    obtain ⟨hs, hc⟩ := of_decide_eq_true hc
    exact decide_eq_true ⟨hs, (hF g ops hf).jmp k j l c hk hl hc⟩
  · intro g k c hk
    obtain ⟨ops, hf⟩ : ∃ ops, P.funcs[g]? = some ops := by
      rcases hk with ⟨d, e⟩ | ⟨l, e⟩
      · obtain ⟨ops, hf, -⟩ := BeamcProofs.Sim.F0.CertCheck.opAt_ops e; exact ⟨ops, hf⟩
      · obtain ⟨ops, hf, -⟩ := BeamcProofs.Sim.F0.CertCheck.opAt_ops e; exact ⟨ops, hf⟩
    rw [opAt_of hf] at hk
    exact decide_eq_true ⟨by rw [hf]; rfl, (hF g ops hf).use k c hk⟩

/-! ## The rows (103) -/

/-- A call that names a row has it. -/
theorem row_isSome (hin : ProgIn mach P)
    (roots : ∀ g k, P.stackRoots g k = machStackRoots Arch.x86.csrs mach g k)
    {g k : Nat} {op : beamc_core.mach.MachOp} {sp : U32} (hop : P.opAt g k = some op)
    (hsp : (∃ f, op = .CallFunc f sp) ∨ (∃ r, op = .CallInd r sp) ∨ ∃ s, op = .CallRt s sp)
    (hg : g < mach.functions.val.length)
    (hr : RowNamed mach.functions.val[g].safepoints.val.length sp) :
    SafepointCallAt P g k ∧ (P.stackRoots g (k + 1)).isSome := by
  obtain ⟨hne, hlt⟩ := hr
  constructor
  · rcases hsp with ⟨f, rfl⟩ | ⟨r, rfl⟩ | ⟨s, rfl⟩
    · exact .inl ⟨f, sp, hop, hne⟩
    · exact .inr (.inl ⟨r, sp, hop, hne⟩)
    · exact .inr (.inr ⟨s, sp, hop, hne⟩)
  · have hk : mach.functions.val[g].ops.val[k]? = some op := by
      rw [← opAt_of (hin.mfIn g hg).hops]; exact hop
    have hc : callSafepoint mach.functions.val[g] (k + 1) = some sp := by
      unfold callSafepoint
      dsimp only
      rw [hk]
      rcases hsp with ⟨f, rfl⟩ | ⟨r, rfl⟩ | ⟨s, rfl⟩ <;> rfl
    rw [roots]
    unfold machStackRoots
    rw [List.getElem?_eq_getElem hg]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hc]
    simp only [Option.bind_some, if_neg hne]
    rw [List.getElem?_eq_getElem hlt]
    rfl

/-- A runtime call whose row collects, and `Send`, names a safepoint (`collecting_safepoint`). -/
theorem collecting_of_row {thunkOf : Nat → Option ThunkKind} {g k : Nat}
    {c : BeamcProofs.Sim.MachEv.Callee}
    (hc : (abiTable (W := World) Arch.x86 thunkOf unpack exportOf).calleeAt P g k = some c)
    (hcol : ((abiTable (W := World) Arch.x86 thunkOf unpack exportOf).row c).collects = true ∨ c = .rt .Send) :
    ∃ op sp, P.opAt g k = some op ∧
      ((∃ f, op = .CallFunc f sp) ∨ (∃ r, op = .CallInd r sp) ∨ ∃ s, op = .CallRt s sp) ∧
      BeamcCore.CertCheck.mach_verify.cert.collecting_safepoint op = .ok (some sp) := by
  unfold AbiTable.calleeAt at hc
  split at hc
  · rename_i sym n hop
    refine ⟨_, n, hop, .inr (.inr ⟨sym, rfl⟩), ?_⟩
    cases hc
    cases sym
    case Raise => rcases hcol with h | h <;> cases h
    case BifCmp => rcases hcol with h | h <;> cases h
    all_goals rfl
  · cases hc; rcases hcol with h | h <;> cases h
  · rename_i f n hop
    exact ⟨_, n, hop, .inl ⟨f, rfl⟩, rfl⟩
  · cases hc

/-! ## The bundle -/

/-- A resolver's call (105), in the run induction's terms. -/
theorem resolver_of {thunkOf : Nat → Option ThunkKind} (ht : thunkOf = reservedThunk) {g j : Nat}
    {ops : List beamc_core.mach.MachOp} (hf : P.funcs[g]? = some ops) (r : ResolverAt ops 0#u8 j)
    (last : (∃ n, P.opAt g (j + 3) = some (.CallInd 0#u8 n)) ∨
      ((∃ fr, P.opAt g (j + 3) = some (.FrameExit fr)) ∧
        P.opAt g (j + 4) = some (.TailJmpInd 0#u8))) :
    Resolver P (abiTable (W := World) Arch.x86 thunkOf unpack exportOf) g j where
  call := by
    rcases r.call with ⟨f, n, e, hv⟩ | ⟨n, e⟩ | ⟨n, e⟩
    · refine ⟨_, by rw [opAt_of hf]; exact e, .inl ⟨f, n, rfl, ?_⟩⟩
      show thunkOf f.val = _
      rw [ht, hv]
      unfold reservedThunk
      rw [if_neg (by decide), if_pos rfl]
    · exact ⟨_, by rw [opAt_of hf]; exact e, .inr (.inl ⟨n, rfl⟩)⟩
    · exact ⟨_, by rw [opAt_of hf]; exact e, .inr (.inr ⟨n, rfl⟩)⟩
  cmp := by rw [opAt_of hf]; exact r.cmp
  jcc := by obtain ⟨l, e⟩ := r.jcc; exact ⟨l, by rw [opAt_of hf]; exact e⟩
  last := last

/-- **`CodeStatic` of a CUT build's program**, from `check_func_struct` accepting every selected
function. -/
theorem codeStatic_of_progStruct (h : ProgStruct low mach) (hin : ProgIn mach P)
    (len : low.functions.val.length = mach.functions.val.length)
    (small : mach.functions.val.length ≤ 2 ^ 32 - 25)
    (roots : ∀ g k, P.stackRoots g k = machStackRoots Arch.x86.csrs mach g k)
    (xret : P.funcAt P.xret = none)
    (env : ∀ g, (P.consts g).logicFlags = true ∧ (P.consts g).shiftFlags = true) :
    ∃ dep fl, CodeStatic P (abiTable (W := World) Arch.x86 reservedThunk unpack exportOf) dep fl := by
  obtain ⟨dep, hd, up, callRt, spStore⟩ := h.depthTable hin
  obtain ⟨fl, hfl⟩ := flagStatic_of h hin env
  have hlen : ∀ {n : Nat}, n < low.functions.val.length → n < P.funcs.length := by
    intro n hn
    exact (List.getElem?_eq_some_iff.mp (hin.mfIn n (by omega)).hops).1
  refine ⟨dep, fl, ?run, ?step, hfl, ?ind, ?probe, h.nonempty hin, spStore⟩
  case run =>
    refine
      { cs := ⟨h.opClasses hin, ⟨h.rootsInFrame hin, h.frameFits hin, h.noSave0 hin⟩,
          h.frameAlign hin, fun g ops k op hf h0 hk => ?_⟩
        depth := hd
        up := up
        frameOp := fun g k fr hk => (h.frameOk hin hk).2.2.2.1.symm
        pinned := h.pinnedSafe hin
        callRt := callRt
        pushRoots := fun g k hk => ?_
        rowRoots := fun g k c hc hcol => ?_
        pollOnlyRecvWait := pollOnlyRecvWait_abiTable
        tail := fun g k r hop => ?_ }
    · have := h.frameless hin g ops k op hf h0 hk
      cases op <;> first | exact this | trivial
    · rcases hk with ⟨f, n, hop, -⟩ | ⟨r, n, hop⟩
      · obtain ⟨hg, hr⟩ := h.rowNamed hin g k _ n hop rfl
        exact row_isSome hin roots hop (.inl ⟨f, rfl⟩) hg hr
      · obtain ⟨hg, hr⟩ := h.rowNamed hin g k _ n hop rfl
        exact row_isSome hin roots hop (.inr (.inl ⟨r, rfl⟩)) hg hr
    · obtain ⟨op, sp, hop, hk, hs⟩ := collecting_of_row hc hcol
      obtain ⟨hg, hr⟩ := h.rowNamed hin g k op sp hop hs
      exact row_isSome hin roots hop hk hg hr
    · obtain ⟨ops, hf, hk⟩ := BeamcProofs.Sim.F0.CertCheck.opAt_ops hop
      obtain ⟨-, j, rfl, ⟨fr, e⟩, -⟩ := h.tailInd hin g ops k r hf hk
      exact ⟨j + 3, fr, rfl, by rw [opAt_of hf]; exact e⟩
  case step =>
    refine
      { label := h.jumpLabel hin
        call := fun g k f n hop => (h.callFunc hin g k f n hop).imp hlen id
        tail := fun g k f hop => ?_
        refused := fun g k op hop hr => h.noArith hin g k op hop (by cases op <;> first | exact hr | trivial)
        size := h.loadSize hin
        xret := xret
        inside := fun g ops k op hf hk hc => h.inside hin g ops k op hf hk fun he => ?_ }
    · have hlt := h.tailFunc hin g k f hop
      exact ⟨hlen hlt, BeamcProofs.Top.CutGuardInst.thunkOf_none (len ▸ hlt) small⟩
    · rcases hc with ⟨-, -, h3, h4, h5, h6, h7⟩ | ⟨fr, rfl⟩ | ⟨fr, rfl⟩
      · cases op <;> first
          | exact he
          | exact h3 rfl
          | exact h4 rfl
          | exact h5 _ rfl
          | exact h6 _ rfl
          | exact h7 _ rfl
      · exact he
      · exact he
  case ind =>
    constructor
    · intro g k r n hop
      obtain ⟨ops, hf, hk⟩ := BeamcProofs.Sim.F0.CertCheck.opAt_ops hop
      obtain ⟨rfl, j, rfl, hr⟩ := h.callInd hin g ops k r n hf hk
      exact ⟨rfl, j, rfl, resolver_of rfl hf hr (.inl ⟨n, hop⟩)⟩
    · intro g k r hop
      obtain ⟨ops, hf, hk⟩ := BeamcProofs.Sim.F0.CertCheck.opAt_ops hop
      obtain ⟨rfl, j, rfl, ⟨fr, e⟩, hr⟩ := h.tailInd hin g ops k r hf hk
      have e' : P.opAt g (j + 3) = some (.FrameExit fr) := by rw [opAt_of hf]; exact e
      exact ⟨rfl, j, rfl, ⟨fr, e'⟩, resolver_of rfl hf hr (.inr ⟨⟨fr, e'⟩, hop⟩)⟩
  case probe =>
    refine ⟨fun g hc q fr hq => ?_, h.window hin⟩
    obtain ⟨ops, hf, hqo⟩ := BeamcProofs.Sim.F0.CertCheck.opAt_ops hq
    have hp : ∃ (k : Nat) (op : beamc_core.mach.MachOp), ops[k]? = some op ∧ PushesFrame op := by
      obtain ⟨k, ⟨f, n, e, ht⟩ | ⟨r, n, e⟩⟩ := hc
      · rw [opAt_of hf] at e; exact ⟨k, _, e, ht⟩
      · rw [opAt_of hf] at e; exact ⟨k, _, e, trivial⟩
    obtain ⟨c, s0, s1, off, offL, lg, lb, fr', ck, p0, -⟩ := h.probe hin g ops hf hp q fr hqo
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 5 := ⟨q - 5, by have := ck.far; omega⟩
    have at_ : ∀ k, P.opAt g k = ops[k]? := fun k => opAt_of hf
    refine ⟨p, c, s0, s1, off, offL, lg, lb, fr', rfl, ?_⟩
    exact
      { lea := (at_ _).trans ck.lea
        load := (at_ _).trans ck.load
        cmp := (at_ _).trans ck.cmp
        jcc := (at_ _).trans ck.jcc
        label := (at_ _).trans ck.label
        enter := hq
        grow := (at_ _).trans ck.grow
        back := (at_ _).trans ck.back
        sole := fun k hk => ck.sole k (by simpa only [at_] using hk)
        limit := ck.limit
        room := ck.room
        small := by have := off.hmin; scalar_tac
        grows := ck.grows
        s0 := ⟨fun e => (by rw [e] at p0; exact absurd p0 (by decide)),
          fun e => ck.apart (UScalar.eq_of_val_eq e)⟩ }

end

end BeamcProofs.RouteB.Checker.CodeStaticOf

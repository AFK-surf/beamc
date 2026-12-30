import BeamcProofs.Sim.OffKeep
import BeamcProofs.RouteB.Checker.FrameChain
import BeamcProofs.Sim.F0.Hop
import BeamcProofs.Sim.F0.CertClass

section

/-!
# A local op whose operands are in class steps (K2, CUT-P-GUARD, GUARD-STEP)

`MachStep` has a step at every local op once the op's side conditions hold: operands in their
register class, a defined division or condition, an enabled float operation, a bound label.
`OpReady` lists them op by op (nothing for a non-local op: `False`), `machStep_of_ready` builds the
step, and `machEvStep_of_ready` the `MachEv` edge, whose heap-limit condition comes from what the
step writes (`LocalWritesKeep`). It is `CanStep`'s local half.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.CertCheck.MachTotal

open beamc_core BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type}

/-- A register of either class. -/
def IsReg (r : Std.U8) : Prop := IsGpr r ∨ IsFpr r

/-- **The side conditions of the local step at `op`**, in state `m` of the function `ops`. -/
def OpReady (ops : List mach.MachOp) (m : MState) : mach.MachOp → Prop
  | .Label _ => True
  | .MovRR d s => IsReg d ∧ IsReg s
  | .MovRI d _ => IsGpr d
  | .Load d b _ => IsReg d ∧ IsGpr b
  | .Store r b _ => IsReg r ∧ IsGpr b
  | .Lea d b _ => IsGpr d ∧ IsGpr b
  | .AluRR _ d s => IsGpr d ∧ IsGpr s
  | .AluRI _ d _ => IsGpr d
  | .MulOvf d r => IsGpr d ∧ IsGpr r
  | .Shift _ d _ => IsGpr d
  | .Bswap d _ => IsGpr d
  | .RorRI d _ => IsGpr d
  | .LoadIdx d b i size => IsGpr d ∧ IsGpr b ∧ IsGpr i ∧ LoadIdxSize size
  | .FloatNeg d s => IsFpr d ∧ IsFpr s ∧ m.fnegDefined d.val s.val
  | .DivRem _ => m.divDefined
  | .LeaSym d _ => IsGpr d
  | .PrimDesc d _ => IsGpr d
  | .FloatCmp a b => IsFpr a ∧ IsFpr b
  | .FloatBin op d a b =>
    IsFpr d ∧ IsFpr a ∧ IsFpr b ∧ F64.binEnabled op (m.regs a.val) (m.regs b.val)
  | .FloatSqrt d a => IsFpr d ∧ IsFpr a ∧ F64.sqrtEnabled (m.regs a.val)
  | .IntToFloat d s => IsFpr d ∧ IsGpr s
  | .FloatToInt d s => IsGpr d ∧ IsFpr s ∧ F64.truncInRange (m.regs s.val)
  | .CmpRR a b => IsGpr a ∧ IsGpr b
  | .CmpRI a _ => IsGpr a
  | .SetCC c d => IsGpr d ∧ (m.condition c).isSome
  | .Jmp l => ∃ k, LabelAt ops l k
  | .Jcc c l => (m.condition c).isSome ∧ ∃ k, LabelAt ops l k
  | _ => False

/-- **A ready local op steps.** -/
theorem machStep_of_ready {ops : List mach.MachOp} {m : MState} {op : mach.MachOp}
    (hop : ops[m.pc]? = some op) (h : OpReady ops m op) : ∃ m', MachStep ops m m' := by
  cases op <;> simp only [OpReady] at h
  case Label => exact ⟨_, .label hop⟩
  case MovRR =>
    rcases h with ⟨hd | hd, hs | hs⟩
    · exact ⟨_, .movRR hop hd hs⟩
    · exact ⟨_, .movGF hop hd hs⟩
    · exact ⟨_, .movFG hop hd hs⟩
    · exact ⟨_, .movFF hop hd hs⟩
  case MovRI => exact ⟨_, .movRI hop h⟩
  case Load =>
    rcases h with ⟨hd | hd, hb⟩
    · exact ⟨_, .load hop hd hb⟩
    · exact ⟨_, .loadF hop hd hb⟩
  case Store =>
    rcases h with ⟨hd | hd, hb⟩
    · exact ⟨_, .store hop hd hb⟩
    · exact ⟨_, .storeF hop hd hb⟩
  case Lea => exact ⟨_, .lea hop h.1 h.2⟩
  case AluRR => exact ⟨_, .aluRR hop h.1 h.2⟩
  case AluRI => exact ⟨_, .aluRI hop h⟩
  case MulOvf => exact ⟨_, .mulOvf hop h.1 h.2⟩
  case Shift => exact ⟨_, .shift hop h⟩
  case Bswap => exact ⟨_, .bswap hop h⟩
  case RorRI => exact ⟨_, .rorRI hop h⟩
  case LoadIdx => exact ⟨_, .loadIdx hop h.1 h.2.1 h.2.2.1 h.2.2.2⟩
  case FloatNeg => exact ⟨_, .floatNeg hop h.1 h.2.1 h.2.2⟩
  case DivRem => exact ⟨_, .divRem hop h⟩
  case LeaSym => exact ⟨_, .leaSym hop h⟩
  case PrimDesc => exact ⟨_, .primDesc hop h⟩
  case FloatCmp => exact ⟨_, .floatCmp hop h.1 h.2⟩
  case FloatBin => exact ⟨_, .floatBin hop h.1 h.2.1 h.2.2.1 h.2.2.2⟩
  case FloatSqrt => exact ⟨_, .floatSqrt hop h.1 h.2.1 h.2.2⟩
  case IntToFloat => exact ⟨_, .intToFloat hop h.1 h.2⟩
  case FloatToInt => exact ⟨_, .floatToInt hop h.1 h.2.1 h.2.2⟩
  case CmpRR => exact ⟨_, .cmpRR hop h.1 h.2⟩
  case CmpRI => exact ⟨_, .cmpRI hop h⟩
  case SetCC =>
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h.2
    exact ⟨_, .setCC hop h.1 hr⟩
  case Jmp =>
    obtain ⟨k, hk⟩ := h
    exact ⟨_, .jmp hop hk⟩
  case Jcc =>
    obtain ⟨hc, k, hk⟩ := h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hc
    cases r with
    | true => exact ⟨_, .jccTaken hop hr hk⟩
    | false => exact ⟨_, .jccNot hop hr⟩

/-- **The `MachEv` edge at a ready local op**, when what the op writes may be written. -/
theorem machEvStep_of_ready {arch : Arch} {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {s : MachEv.State W} {ops : List mach.MachOp} {op : mach.MachOp}
    (run : s.outcome = .running) (hf : prog.funcs[s.func]? = some ops)
    (hop : ops[s.m.pc]? = some op) (h : OpReady ops s.m op) (w : LocalWritesKeep abi prog s) :
    ∃ tr s', MachEvStep arch abi prog tbl runtime s tr s' := by
  obtain ⟨m', st⟩ := machStep_of_ready hop h
  refine ⟨[], _, .localOp run hf st ?_⟩
  have k := localOp_keepsOff hf st w
  refine read64_congr fun i hi => ?_
  by_contra hne
  exact (k _ hne).2.1 ⟨i, hi, rfl⟩

end BeamcProofs.CertCheck.MachTotal

end

section

/-!
# A state whose op is ready steps (K2, CUT-P-GUARD, GUARD-STEP; x86-64)

`EdgeReady` adds the non-local ops to `MachTotal.OpReady`: a direct call or tail jump to a function
of the program with room for the return address, a return to where the frames say, the frame ops
and `Trap`. `canStep_of_edgeReady` builds the edge. `ret_ready` gives the return's condition from
`FrameChain`. A `CallInd` / `TailJmpInd` is not here: the walk meets them only at the end of an
`ApplyMfa` call (GUARD-MID, P4).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.RouteB.Checker.StepReady

open beamc_core BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.CertCheck.MachTotal
open BeamcProofs.RouteB.Checker.FrameChain

variable {W : Type}

/-- The return address on the stack is the frames' (`ret` / `retTop`). -/
def RetReady (prog : Prog) (s : MachEv.State W) : Prop :=
  (∃ fr rest, s.frames = fr :: rest ∧ s.m.regs Arch.x86.spReg = fr.sp ∧
    raOf Arch.x86 s.m = prog.retAddr fr.func fr.retOp) ∨
  (s.frames = [] ∧ raOf Arch.x86 s.m = prog.entryRet)

/-- **The side conditions of the `MachEv` edge at `op`** (x86-64). -/
def EdgeReady (prog : Prog) (tbl : AbiTable W) (ops : List mach.MachOp) (s : MachEv.State W) :
    mach.MachOp → Prop
  | .CallFunc f _ => tbl.thunkOf f.val = none ∧ f.val < prog.funcs.length ∧
      s.stackLo.toNat + 8 ≤ (s.m.regs Arch.x86.spReg).toNat
  | .TailJmpFunc f => tbl.thunkOf f.val = none ∧ f.val < prog.funcs.length
  | .Ret => RetReady prog s
  | .FrameEnter frame => frame.val = 0 ∨ (frame.val = prog.frameSize s.func ∧
      s.stackLo.toNat + frame.val ≤ (s.m.regs Arch.x86.spReg).toNat)
  | .FrameExit _ => True
  | .Trap => True
  | op => OpReady ops s.m op

theorem callPost_exists (ra : BitVec 64) (m : MState) (env : MachConsts) :
    ∃ m', CallPost Arch.x86 ra m env m' := by
  refine ⟨{ m with
      regs := Function.update m.regs 4 (m.regs 4 - BitVec.ofNat 64 8)
      mem := m.mem.write64 (m.regs 4 - BitVec.ofNat 64 8) ra
      pc := 0, env := env, flags := none, mulOverflow := none, xflags := none }, ?_⟩
  refine ⟨by simp [Arch.x86], rfl, fun r _ hr _ => ?_, rfl, rfl, rfl, rfl, rfl⟩
  exact Function.update_of_ne hr _ _

theorem retPost_exists (m : MState) (env : MachConsts) (pc : Nat) :
    ∃ m', RetPost Arch.x86 m env pc m' := by
  refine ⟨{ m with
      regs := Function.update m.regs 4 (m.regs 4 + BitVec.ofNat 64 8)
      pc := pc, env := env, flags := none, mulOverflow := none, xflags := none }, ?_⟩
  unfold RetPost
  refine ⟨by simp [Arch.x86], fun r _ hr => Function.update_of_ne hr _ _, ?_⟩
  simp

theorem frameExitPost_exists {saved : List Nat} (nd : saved.Nodup) (hs : 4 ∉ saved) (frame : Nat)
    (m : MState) : ∃ m', FrameExitPost Arch.x86 saved frame m m' := by
  refine ⟨{ m with
      regs := fun r => if r = 4 then m.regs 4 + BitVec.ofNat 64 frame
        else if r ∈ saved then m.mem.read64 (m.regs 4 +
          BitVec.ofNat 64 (Arch.x86.csrSaveSlotOffset frame saved.length (saved.idxOf r)))
        else m.regs r
      pc := m.pc + 1, flags := none, mulOverflow := none, xflags := none }, ?_⟩
  refine ⟨by simp [Arch.x86], fun k hk => ?_, fun lr slot h => by simp [Arch.x86] at h,
    fun r hr hn _ => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hm : saved[k] ∈ saved := List.getElem_mem hk
    have h4 : saved[k] ≠ 4 := fun e => hs (e ▸ hm)
    show (if saved[k] = 4 then _ else if saved[k] ∈ saved then _ else _) = _
    rw [if_neg h4, if_pos hm, nd.idxOf_getElem k hk]
    rfl
  · have h4 : r ≠ 4 := hr
    show (if r = 4 then _ else if r ∈ saved then _ else _) = _
    rw [if_neg h4, if_neg hn]

theorem savedCsrs_sublist : ∀ (l : List Nat) (mask : Nat), (savedCsrs l mask).Sublist l
  | [], _ => List.Sublist.refl _
  | r :: rs, mask => by
    unfold savedCsrs
    split
    · exact (savedCsrs_sublist rs _).cons₂ r
    · exact (savedCsrs_sublist rs _).cons r

/-- **A state whose op is ready steps**: `CanStep` at an op of the walk. -/
theorem canStep_of_edgeReady {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable W}
    {s : MachEv.State W} {ops : List mach.MachOp} {op : mach.MachOp}
    (hf : prog.funcs[s.func]? = some ops) (hop : ops[s.m.pc]? = some op)
    (h : EdgeReady prog tbl ops s op) (w : s.outcome = .running → LocalWritesKeep abi prog s)
    (fits : prog.FrameFits Arch.x86) : CanStep Arch.x86 abi prog tbl s := by
  have enter := F0.frameEnterTotal_x86 fits
  have sub : (prog.saved Arch.x86 s.func).Sublist [3, 5, 12] := savedCsrs_sublist _ _
  have nd : (prog.saved Arch.x86 s.func).Nodup := sub.nodup (by decide)
  have hs : 4 ∉ prog.saved Arch.x86 s.func := fun h => absurd (sub.subset h) (by decide)
  intro run _ runtime
  have hat : prog.opAt s.func s.m.pc = some op := by simp [Prog.opAt, hf, hop]
  have loc : OpReady ops s.m op → ∃ tr s', MachEvStep Arch.x86 abi prog tbl runtime s tr s' :=
    fun r => machEvStep_of_ready run hf hop r (w run)
  cases op
  case CallFunc f sp =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨m', hm⟩ := callPost_exists (prog.retAddr s.func (s.m.pc + 1)) s.m (prog.consts f.val)
    exact ⟨_, _, .callFunc run hat h1 h2 h3 hm⟩
  case TailJmpFunc f =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨m', hm⟩ := tailPost_exists Arch.x86 s.m (prog.consts f.val)
    exact ⟨_, _, .tailFunc run hat h1 h2 hm⟩
  case Ret =>
    rcases h with ⟨fr, rest, h1, h2, h3⟩ | ⟨h1, h2⟩
    · obtain ⟨m', hm⟩ := retPost_exists s.m (prog.consts fr.func) fr.retOp
      exact ⟨_, _, .ret run hat h1 h2 h3 hm⟩
    · exact ⟨_, _, .retTop run hat h1 h2⟩
  case FrameEnter frame =>
    by_cases h0 : frame.val = 0
    · exact ⟨_, _, .frameNop run (.inl hat) h0⟩
    · obtain ⟨h1, h2⟩ := h.resolve_left h0
      obtain ⟨m', hm⟩ := enter s.func s.m (by omega)
      rw [← h1] at hm
      exact ⟨_, _, .frameEnter run hat h0 h2 hm⟩
  case FrameExit frame =>
    by_cases h0 : frame.val = 0
    · exact ⟨_, _, .frameNop run (.inr hat) h0⟩
    · obtain ⟨m', hm⟩ := frameExitPost_exists nd hs frame.val s.m
      exact ⟨_, _, .frameExit run hat h0 hm⟩
  case Trap => exact ⟨_, _, .trap run hat⟩
  all_goals exact loc h

/-- **The return's condition from the pending frames**: at a `Ret` the stack pointer is back at the
activation's entry slot. -/
theorem ret_ready {prog : Prog} {s : MachEv.State W} {a : Nat}
    (h : FrameChain Arch.x86 prog s.stackTop.toNat s.m.mem a s.frames)
    (sp : (s.m.regs Arch.x86.spReg).toNat = a) : RetReady prog s := by
  have ra : raOf Arch.x86 s.m = s.m.mem.read64 (s.m.regs Arch.x86.spReg) := rfl
  cases hfr : s.frames with
  | nil =>
    rw [hfr] at h
    refine .inr ⟨hfr, ?_⟩
    have h2 := h.2
    rw [← sp, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h2
    rw [ra]; exact h2
  | cons fr rest =>
    rw [hfr] at h
    obtain ⟨-, h1, h2, -⟩ := h
    have e : s.m.regs Arch.x86.spReg = fr.sp := BitVec.eq_of_toNat_eq (by rw [sp, h1])
    exact .inl ⟨fr, rest, hfr, e, by rw [ra, e]; exact h2⟩

end BeamcProofs.RouteB.Checker.StepReady

end

section

/-!
# `OpReady` from the register classes and the walk's state (K2, CUT-P-GUARD, GUARD-STEP)

`opReady_of_class`: the static half of `MachTotal.OpReady` is the certificate's register-class check
(`op_class_ok`, reason 66, mirrored by `opClassB`; on the CUT route through `check_func_struct`,
CUT-STRUCT-UNCHECKED, #1933). What is left is `OpDyn`: a defined condition, a bound label, an
admitted load width, and the float and division side conditions of ops the walk refuses.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.RouteB.Checker.StepClass

open beamc_core
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.CertCheck
open BeamcProofs.CertCheck.MachTotal

/-- **What the register classes do not give of `OpReady`.** -/
def OpDyn (ops : List mach.MachOp) (m : MState) : mach.MachOp → Prop
  | .LoadIdx _ _ _ size => LoadIdxSize size
  | .FloatNeg d s => IsFpr d ∧ IsFpr s ∧ m.fnegDefined d.val s.val
  | .DivRem _ => m.divDefined
  | .FloatBin op _ a b => F64.binEnabled op (m.regs a.val) (m.regs b.val)
  | .FloatSqrt _ a => F64.sqrtEnabled (m.regs a.val)
  | .FloatToInt _ s => F64.truncInRange (m.regs s.val)
  | .SetCC c _ => (m.condition c).isSome
  | .Jmp l => ∃ k, LabelAt ops l k
  | .Jcc c l => (m.condition c).isSome ∧ ∃ k, LabelAt ops l k
  | .CallFunc _ _ | .CallRt _ _ | .TailJmpFunc _ | .GrowStack _ | .FrameEnter _ | .FrameExit _
  | .Ret | .Trap | .CallInd _ _ | .TailJmpInd _ => False
  | _ => True

theorem isGpr_of {r : Std.U8} (h : gpr16B r.val = true) : IsGpr r := by
  have : r.val < 16 := by simpa [gpr16B] using h
  unfold IsGpr; omega

theorem isFpr_of {r : Std.U8} (h : xmmB r.val = true) : IsFpr r := by
  have : 32 ≤ r.val ∧ r.val < 48 := by simpa [xmmB] using h
  unfold IsFpr; omega

theorem isReg_of {r : Std.U8} (h : trackedB r.val = true) : IsReg r := by
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · exact .inl (isGpr_of h)
  · exact .inr (isFpr_of h)

/-- **`OpReady` from the classes and the dynamic part.** -/
theorem opReady_of_class {ops : List mach.MachOp} {m : MState} {op : mach.MachOp}
    (h : opClassB op = true) (d : OpDyn ops m op) : OpReady ops m op := by
  cases op <;> simp only [opClassB, Bool.and_eq_true] at h <;> simp only [OpDyn] at d <;>
    simp only [OpReady]
  case MovRR => exact ⟨isReg_of h.1, isReg_of h.2⟩
  case MovRI => exact isGpr_of h
  case Load => exact ⟨isReg_of h.1, isGpr_of h.2⟩
  case Store => exact ⟨isReg_of h.1, isGpr_of h.2⟩
  case Lea => exact ⟨isGpr_of h.1, isGpr_of h.2⟩
  case AluRR => exact ⟨isGpr_of h.1, isGpr_of h.2⟩
  case AluRI => exact isGpr_of h
  case MulOvf => exact ⟨isGpr_of h.1, isGpr_of h.2⟩
  case Shift => exact isGpr_of h
  case Bswap => exact isGpr_of h
  case RorRI => exact isGpr_of h
  case LoadIdx => exact ⟨isGpr_of h.1.1.1, isGpr_of h.1.1.2, isGpr_of h.1.2, d⟩
  case FloatNeg => exact d
  case DivRem => exact d
  case LeaSym => exact isGpr_of h
  case PrimDesc => exact isGpr_of h
  case FloatCmp => exact ⟨isFpr_of h.1, isFpr_of h.2⟩
  case FloatBin => exact ⟨isFpr_of h.1.1.1, isFpr_of h.1.1.2, isFpr_of h.1.2, d⟩
  case FloatSqrt => exact ⟨isFpr_of h.1, isFpr_of h.2, d⟩
  case IntToFloat => exact ⟨isFpr_of h.1, isGpr_of h.2⟩
  case FloatToInt => exact ⟨isGpr_of h.1, isFpr_of h.2, d⟩
  case CmpRR => exact ⟨isGpr_of h.1, isGpr_of h.2⟩
  case CmpRI => exact isGpr_of h
  case SetCC => exact ⟨isGpr_of h.1, d⟩
  case Jmp => exact d
  case Jcc => exact d

/-- **What a function without a frame may call** (x86-64): its body runs at `SP ≡ 8 mod 16`, so only
the runtime entries that take that alignment (`Arch.callAlign`, `mach.rs`
`x64_rt_allows_zero_frame`). -/
def FramelessOp : mach.MachOp → Prop
  | .CallFunc _ _ | .CallInd _ _ => False
  | .CallRt sym _ => Arch.x86.callAlign (.rt sym) = 8
  | _ => True

/-- **The static facts of a CUT build's program** (x86-64) that CUT-P-GUARD takes: the
register classes of every op (reason 66), `FrameRoots.FrameFacts` (reasons 57, 65, 70), the frames'
alignment (55), and no misaligned call in a function without a frame (a new check of
`check_func_struct`, lead 12-22 01:34; the strict route's `call_cert` has it). Named premise
CUT-STRUCT-UNCHECKED (V1b), from the acceptance of `check_func_struct` (#1933) for every function. -/
structure CutStatic (prog : Prog) : Prop where
  classes : ∀ (g : Nat) (ops : List mach.MachOp) (k : Nat) (op : mach.MachOp),
    prog.funcs[g]? = some ops → ops[k]? = some op → opClassB op = true
  frames : BeamcProofs.RouteB.Checker.FrameRoots.FrameFacts prog
  frameAlign : ∀ g, prog.frameSize g = 0 ∨ (prog.frameSize g + 8) % 16 = 0
  frameless : ∀ (g : Nat) (ops : List mach.MachOp) (k : Nat) (op : mach.MachOp),
    prog.funcs[g]? = some ops → prog.frameSize g = 0 → ops[k]? = some op → FramelessOp op

/-- **The stack is aligned at a runtime call** (`CallSiteOk`'s alignment): from the entry slot
`a ≡ 8 mod 16`, in the body (`SP + frameSize = a`), or at the entry for the stack growth. -/
theorem callAlign_of {W : Type} {prog : Prog} {tbl : AbiTable W} (cs : CutStatic prog)
    {s : MachEv.State W} {ops : List mach.MachOp} {op : mach.MachOp} {c : Callee} {a : Nat}
    (hf : prog.funcs[s.func]? = some ops) (hop : ops[s.m.pc]? = some op)
    (hc : tbl.calleeAt prog s.func s.m.pc = some c) (ha : a % 16 = 8)
    (body : (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func = a ∨
      (c = .grow ∧ (s.m.regs Arch.x86.spReg).toNat = a)) :
    (s.m.regs Arch.x86.spReg).toNat % Arch.x86.callAlign c = 0 := by
  rcases body with body | ⟨rfl, body⟩
  · rcases cs.frameAlign s.func with h0 | h16
    · have fl := cs.frameless s.func ops s.m.pc op hf h0 hop
      have h8 : Arch.x86.callAlign c = 8 := by
        have hat : prog.opAt s.func s.m.pc = some op := by simp [Prog.opAt, hf, hop]
        unfold AbiTable.calleeAt at hc
        rw [hat] at hc
        cases op <;> simp only [FramelessOp] at fl <;>
          simp only [reduceCtorEq, Option.some.injEq] at hc
        case CallRt => rw [← hc]; exact fl
        case GrowStack => rw [← hc]; rfl
      rw [h8]; omega
    · have h16' : (s.m.regs Arch.x86.spReg).toNat % 16 = 0 := by omega
      have hd : Arch.x86.callAlign c = 8 ∨ Arch.x86.callAlign c = 16 := by
        cases c with
        | rt sym => cases sym <;> first | exact .inl rfl | exact .inr rfl
        | grow => exact .inl rfl
        | _ => exact .inr rfl
      rcases hd with h | h <;> rw [h] <;> omega
  · show (s.m.regs Arch.x86.spReg).toNat % 8 = 0
    omega

end BeamcProofs.RouteB.Checker.StepClass

end

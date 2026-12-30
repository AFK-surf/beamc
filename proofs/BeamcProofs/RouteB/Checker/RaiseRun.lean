import BeamcProofs.CertCheck.RaiseProgram
import BeamcProofs.Sim.MachToIsa.AbiReal
import BeamcProofs.Sim.F0.Moves
import BeamcProofs.Top.DirectBifKey
import BeamcProofs.Top.MachEvInst

/-!
# A run that raises (`CUT-WITNESS`: `STEP-RAISED`, `WHOLE-STEP`; P1)

`f(error)` of `CertCheck/RaiseProgram.lean`, from the boot state to the exit, on x86-64 with the real ABI (`abiReal`)
and runtime table (`abiTable`), under every runtime and world: `f`'s stack check, frame and reduction check, the call
of `g`, whose clause does not match, `g`'s `CallRt Raise`, and the propagation code of both functions.
`run` is every step, `ends` the end: `error:function_clause`.
-/

namespace BeamcProofs.RouteB.Checker.RaiseRun

open Aeneas Aeneas.Std beamc_core BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Top (reservedThunk unpackMfa machStackRoots directBifKeyOf)
open BeamcProofs.CertCheck.RaiseProgram (gOps fOps low machProg)

variable {W : Type}

/-! ## The program -/

/-- x86-64's logic operations and shifts set the flags. -/
def consts : MachConsts := { logicFlags := true, shiftFlags := true }

/-- The program linked: what `check_program_cut` reads of it, read off `machProg` (`CutProg.LinkedX86`). -/
def prog : Prog where
  funcs := machProg.functions.val.map (·.ops.val)
  consts := fun _ => consts
  savedCsrMask := fun g => ((machProg.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0
  frameSize := fun g => ((machProg.functions.val[g]?).map (·.frame_size.val)).getD 0
  funcAt := fun _ => none
  xret := 1
  retAddr := fun f k => BitVec.ofNat 64 (4096 * (f + 1) + k)
  entryRet := 0
  literals := ConstArea.empty
  stackRoots := fun g k => machStackRoots Arch.x86.csrs machProg g k
  modAtom := fun g => ((machProg.functions.val[g]?).map (·.mod_atom.val)).getD 0
  bifOfKey := directBifKeyOf low.atom_table.val
  atomName := fun n => low.atom_table.val.getD n ""
  atomCount := low.atom_table.val.length
  bifFirst := fun _ _ _ => False
  nparams := fun g => ((machProg.functions.val[g]?).map (·.nparams.val)).getD 0

def tbl : AbiTable W := abiTable Arch.x86 reservedThunk unpackMfa (fun _ _ _ => none)

theorem opsG : prog.funcs[0]? = some gOps := rfl
theorem opsF : prog.funcs[1]? = some fOps := rfl

theorem saved_nil (g : Nat) (h : prog.savedCsrMask g = 0) : prog.saved Arch.x86 g = [] := by
  simp [Prog.saved, h, savedCsrs, Arch.x86]

/-! ## The boot state -/

def SP : BitVec 64 := 0x80010008
def TOP : BitVec 64 := 0x80020000
def LO : BitVec 64 := 0x80001000
def CTX : BitVec 64 := 0x100000
/-- The young generation is empty: the heap register is at its start. -/
def YOUNG : BitVec 64 := 0x200000
def HLIM : BitVec 64 := 0x300000
def LIM : BitVec 64 := 0x80008000
/-- `ctx.x_extra`: right below `stackLo` (`XExtraSep`). -/
def XE : BitVec 64 := 0x80000880

/-- The argument, in `rdi`, is the atom `error` (3); 4000 reductions. -/
def regs0 : Nat → BitVec 64 := fun r =>
  if r = 4 then SP else if r = 7 then 203 else if r = 13 then YOUNG else if r = 14 then 4000
  else if r = 15 then CTX else 0

def zeros : Memory := fun _ => 0

def mem0 : Memory :=
  ((zeros.write64 (CTX + 0xe8) XE).write64 (CTX + 8) HLIM).write64 (CTX + 16) LIM

def proc0 (w : W) : MachEv.Proc W :=
  { ctxAddr := CTX, youngLo := YOUNG, off := fun _ => none, bins := fun _ => none, excTrace := []
    mbox := {}, pid := ⟨0, 0, 0, 0⟩, dict := [], peers := [], pendingExit := none, liveX := 0
    world := w }

/-- A state of the run: only the machine part, the function, the frames and `entered` change. -/
def st (w : W) (m : MState) (g : Nat) (frames : List MachFrame) (e : Bool) : MachEv.State W where
  m := m
  func := g
  frames := frames
  outcome := .running
  stackTop := TOP
  stackLo := LO
  entered := e
  proc := proc0 w

/-! ## The machine states -/

/-- After `FrameEnter 8`. -/
def entered (m : MState) : MState :=
  { m with pc := m.pc + 1, regs := Function.update m.regs 4 (m.regs 4 - BitVec.ofNat 64 8), flags := none,
           mulOverflow := none, xflags := none }

/-- After `FrameExit 8`. -/
def left (m : MState) : MState :=
  { m with pc := m.pc + 1, regs := Function.update m.regs 4 (m.regs 4 + BitVec.ofNat 64 8), flags := none,
           mulOverflow := none, xflags := none }

/-- After `CallRt Raise`: the class and the reason in `ctx`, no trace, `THE_NON_VALUE` in `rax`. -/
def raised (m : MState) : MState :=
  { m with
    pc := m.pc + 1, regs := Function.update m.regs 0 theNonValue, flags := none, mulOverflow := none, xflags := none
    mem := ((m.mem.write64 (CTX + 0x30) (m.regs 6)).write64 (CTX + 0x38) (m.regs 2)).write64 (CTX + 0x40)
      (BitVec.ofNat 64 termNil.toNat) }

/-- `f` at its entry. -/
def a0 : MState := { pc := 0, regs := regs0, flags := none, mem := mem0, env := consts }
def a1 : MState := (a0.set 10 (a0.addr 4 (-40)#i32)).adv
def a2 : MState := (a1.load64 11 15 16#i32).adv
def a3 : MState := (a2.setFlags (some (a2.regs 10, a2.regs 11))).adv
def a4 : MState := a3.adv
def a5 : MState := a4.adv
/-- The frame of `f` is up. -/
def a6 : MState := entered a5
def a7 : MState := (a6.set 0 (a6.regs 7)).adv
def a8 : MState := (a7.alu .Sub 14 (a7.regs 14) ((1#i32).bv.signExtend 64)).adv
def a9 : MState := a8.adv
def a10 : MState := a9.adv
/-- At the call of `g`. -/
def a11 : MState := (a10.set 7 (a10.regs 0)).adv
/-- `g` at its entry. -/
def b0 : MState := { a11 with
    pc := 0, regs := Function.update a11.regs 4 (a11.regs 4 - BitVec.ofNat 64 8), flags := none,
    mem := a11.mem.write64 (a11.regs 4 - BitVec.ofNat 64 8) (prog.retAddr 1 12), mulOverflow := none,
    xflags := none }
def b1 : MState := entered b0
def b2 : MState := (b1.set 0 (b1.regs 7)).adv
def b3 : MState := (b2.alu .Sub 14 (b2.regs 14) ((1#i32).bv.signExtend 64)).adv
def b4 : MState := b3.adv
def b5 : MState := b4.adv
def b6 : MState := (b5.setFlags (some (b5.regs 0, (2123#i32).bv.signExtend 64))).adv
/-- The clause does not match. -/
def b7 : MState := b6.goto 10
def b8 : MState := b7.adv
def b9 : MState := (b8.set 0 (523#u64).bv).adv
def b10 : MState := (b9.set 2 (b9.regs 0)).adv
def b11 : MState := (b10.set 7 (b10.regs 15)).adv
/-- At the call of `Raise`. -/
def b12 : MState := (b11.set 6 (2#u64).bv).adv
/-- After the `Raise`. -/
def b13 : MState := raised b12
def b14 : MState := b13.goto 23
def b15 : MState := b14.adv
def b16 : MState := (b15.set 0 (19#u64).bv).adv
def b17 : MState := left b16
/-- Back in `f`, `THE_NON_VALUE` in `rax`. -/
def c0 : MState := { b17 with
    pc := 12, regs := Function.update b17.regs 4 (b17.regs 4 + BitVec.ofNat 64 8), flags := none,
    mulOverflow := none, xflags := none }
def c1 : MState := (c0.setFlags (some (c0.regs 0, (19#i32).bv.signExtend 64))).adv
/-- `f` propagates the exception. -/
def c2 : MState := c1.goto 27
def c3 : MState := c2.adv
def c4 : MState := (c3.set 0 (19#u64).bv).adv
/-- At the last `Ret`. -/
def c5 : MState := left c4

/-- `f`'s suspended call of `g`. -/
def caller : MachFrame := ⟨1, 12, 0x8000fff8⟩

/-- The returned state. -/
def done (w : W) : MachEv.State W := { st w c5 1 [] true with outcome := .returned (c5.regs 0) }

/-! ## The frame's steps -/

theorem enterPost (g : Nat) (m : MState) (h : prog.savedCsrMask g = 0) :
    FrameEnterPost Arch.x86 (prog.saved Arch.x86 g) 8 m (entered m) := by
  rw [saved_nil g h]
  exact ⟨rfl, fun r hr => Function.update_of_ne hr _ _, fun k hk => absurd hk (Nat.not_lt_zero k), nofun,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem leavePost (g : Nat) (m : MState) (h : prog.savedCsrMask g = 0) :
    FrameExitPost Arch.x86 (prog.saved Arch.x86 g) 8 m (left m) := by
  rw [saved_nil g h]
  exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k), nofun, fun r hr _ _ => Function.update_of_ne hr _ _,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The `Raise` -/

theorem read_apart (m : Memory) (a b w : BitVec 64) (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) : (m.write64 b w).read64 a = m.read64 a :=
  F0.read64_write64_apart m a b w (F0.apart_of_sep h ha hb)

/-- The `Raise` writes the three exception words only. -/
theorem raised_read (m : MState) (a : BitVec 64)
    (h : a.toNat + 8 ≤ 0x100030 ∨ 0x100048 ≤ a.toNat ∧ a.toNat + 8 ≤ 2 ^ 64) :
    (raised m).mem.read64 a = m.mem.read64 a := by
  have h1 : (CTX + 0x30).toNat = 0x100030 := by decide
  have h2 : (CTX + 0x38).toNat = 0x100038 := by decide
  have h3 : (CTX + 0x40).toNat = 0x100040 := by decide
  show (Memory.write64 (Memory.write64 (Memory.write64 _ _ _) _ _) _ _).read64 a = _
  rw [read_apart _ _ _ _ (by omega) (by omega) (by omega), read_apart _ _ _ _ (by omega) (by omega) (by omega),
    read_apart _ _ _ _ (by omega) (by omega) (by omega)]

theorem ctx_toNat (n : Nat) (h : n < 2 ^ 20) : (CTX + BitVec.ofNat 64 n).toNat = 0x100000 + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show CTX.toNat = 0x100000 from rfl]; omega

/-- Every other `ctx` word is kept. -/
theorem raised_ctx (w : W) (m : MState) {g g' : Nat} {fr fr' : List MachFrame} {e e' : Bool} (f : CtxField)
    (hf : CtxReal abiReal f) (h1 : f ≠ .excClass) (h2 : f ≠ .excReason) (h3 : f ≠ .excTrace) :
    ctxWord abiReal (st w (raised m) g fr e) f = ctxWord abiReal (st w m g' fr' e') f := by
  refine raised_read m _ ?_
  show (CTX + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 ≤ _ ∨ _ ≤ (CTX + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat ∧
    (CTX + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 ≤ _
  have : abiReal.ctxOff f < 0x100 ∧ (abiReal.ctxOff f + 8 ≤ 0x30 ∨ 0x48 ≤ abiReal.ctxOff f) := by
    cases f <;> simp [abiReal] at h1 h2 h3 ⊢ <;> simp [CtxReal, abiReal] at hf <;> omega
  rw [ctx_toNat _ (by omega)]
  omega

/-- The heap view of every state of the run: empty. -/
theorem view (w : W) (m : MState) (g : Nat) (fr : List MachFrame) (e : Bool) (h : m.regs 13 = YOUNG) :
    heapView Arch.x86 prog (st w m g fr e) =
      { stable := fun _ => none, bins := fun _ => none, consts := ConstArea.empty } := by
  have : ∀ a, ¬ (YOUNG.toNat ≤ a ∧ a + 8 ≤ (m.regs 13).toNat) := by
    intro a ⟨h1, h2⟩; rw [h] at h2; omega
  unfold heapView
  congr 1
  funext a
  exact ite_eq_right (this a)

theorem raise_site (w : W) :
    CallSiteOk Arch.x86 abiReal prog ((tbl (W := W)).row (.rt .Raise)) (.rt .Raise) (st w b12 0 [caller] true) := by
  refine ⟨?_, ?_, ?_, ?_, .inl rfl, nofun⟩
  · show LO.toNat + 8 ≤ (b12.regs 4).toNat; decide +kernel
  · show (b12.regs 4).toNat ≤ TOP.toNat; decide +kernel
  · show (b12.regs 4).toNat % 8 = 0; decide +kernel
  · show b12.regs 15 = CTX; decide +kernel

/-- **`b13` is a successor of the `Raise`** under its row, with no arrival. -/
theorem raise_rowSat {runtime : Runtime W} (w : W) :
    RowSat Arch.x86 abiReal prog runtime (tbl (W := W)).signals ((tbl (W := W)).row (.rt .Raise))
      (st w b12 0 [caller] true) [] (st w b13 0 [caller] true) := by
  have kept : ∀ r, r ≠ 0 → b13.regs r = b12.regs r := fun r h => Function.update_of_ne h _ _
  have ctx := fun f => raised_ctx w b12 (g := 0) (g' := 0) (fr := [caller]) (fr' := [caller]) (e := true) (e' := true) f
  have hx : ctxWord abiReal (st w b13 0 [caller] true) .xExtra = ctxWord abiReal (st w b12 0 [caller] true) .xExtra :=
    ctx _ trivial nofun nofun nofun
  have hl : ctxWord abiReal (st w b13 0 [caller] true) .heapLimit = ctxWord abiReal (st w b12 0 [caller] true) .heapLimit :=
    ctx _ trivial nofun nofun nofun
  have v0 := view w b12 0 [caller] true (by decide +kernel)
  have v1 := view w b13 0 [caller] true (by decide +kernel)
  have sp : (b12.regs 4).toNat = 0x8000fff0 := by decide +kernel
  refine ⟨⟨rfl, rfl, rfl, rfl, kept 4 (by decide)⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, kept 15 (by decide), ?_⟩
  refine ⟨fun _ h => absurd h List.not_mem_nil, ?_⟩
  refine ⟨fun f hf hw => .inl (ctx f hf ?_ ?_ ?_), ?_⟩
  · rintro rfl; cases hw
  · rintro rfl; cases hw
  · rintro rfl; cases hw
  refine ⟨fun _ a ha _ => .inr (.inl (raised_read b12 _ ?_)), ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := ha
    change (b12.regs 4).toNat ≤ a at h1
    change a + 8 ≤ TOP.toNat at h2
    have : TOP.toNat = 0x80020000 := by decide
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [ite_eq_right (show ¬ ((tbl (W := W)).row (.rt .Raise)).collects = true from nofun)]
    refine ⟨?_, rfl, fun _ => ⟨fun _ _ h => ?_, fun _ _ h => h⟩, rfl, rfl, fun _ => rfl, fun _ => ?_⟩
    · intro r hr
      exact kept r (by rintro rfl; revert hr; decide)
    · rw [v1]; rw [v0] at h; exact h
    · rw [v0, v1]; exact HeapView.Le.refl _
  refine ⟨w, ⟨rfl, rfl, rfl, ?_⟩, ?_, ⟨rfl, .inl rfl, fun _ h => h⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ite_eq_right (show ¬ Arch.x86.arg (st w b12 0 [caller] true).m 1 = 0 from (by decide +kernel : ¬ b12.regs 6 = 0))]
    refine ⟨?_, ?_, ?_⟩
    · show b13.mem.read64 (CTX + 0x30) = b12.regs 6; decide +kernel
    · show b13.mem.read64 (CTX + 0x38) = b12.regs 2; decide +kernel
    · show b13.mem.read64 (CTX + 0x40) = BitVec.ofNat 64 termNil.toNat; decide +kernel
  · rw [if_pos ⟨rfl, rfl⟩]
    exact ⟨[], none, .done _, .nil, Nat.le_refl _, rfl, rfl⟩
  · intro h
    unfold Separated at h ⊢
    rw [hl]
    exact h
  · intro _ _
    refine ⟨fun a x h => ?_, fun a h => ?_⟩
    · cases h
    · cases h
  · intro _ _
    exact ⟨nofun, nofun⟩
  · intro hp j hj _
    left
    have x : (ctxWord abiReal (st w b12 0 [caller] true) .xExtra).toNat = 0x80000880 := by
      show (b12.mem.read64 (CTX + 0xe8)).toNat = _; decide +kernel
    unfold xExtraWord
    rw [hx]
    refine raised_read b12 _ ?_
    have : xExtraCap abiReal = 240 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, x]
    omega
  · intro ⟨h, _⟩
    unfold XExtraSep at h ⊢
    rw [hx, hl]
    exact ⟨h.1, h.2.1, h.2.2.1, nofun, nofun⟩
  · intro h
    unfold XExtraPlaced at h ⊢
    rw [hx, hl]
    exact h
  · intro h
    show (b13.regs 13).toNat % 8 = 0
    decide +kernel

/-! ## The run -/

section Run

variable {runtime : Runtime W} (w : W)

/-- A step with no event. -/
abbrev Step (runtime : Runtime W) (s s' : MachEv.State W) : Prop :=
  MachEvStep Arch.x86 abiReal prog tbl runtime s [] s'

theorem step_a0 : Step runtime (st w a0 1 [] false) (st w a1 1 [] false) :=
  .localOp rfl opsF (.lea (d := 10#u8) (b := 4#u8) (off := (-40)#i32) rfl (by unfold IsGpr; decide) (by unfold IsGpr; decide)) rfl
theorem step_a1 : Step runtime (st w a1 1 [] false) (st w a2 1 [] false) :=
  .localOp rfl opsF (.load (d := 11#u8) (b := 15#u8) (off := 16#i32) rfl (by unfold IsGpr; decide) (by unfold IsGpr; decide)) rfl
theorem step_a2 : Step runtime (st w a2 1 [] false) (st w a3 1 [] false) :=
  .localOp rfl opsF (.cmpRR (a := 10#u8) (b := 11#u8) rfl (by unfold IsGpr; decide) (by unfold IsGpr; decide)) rfl
theorem step_a3 : Step runtime (st w a3 1 [] false) (st w a4 1 [] false) :=
  .localOp rfl opsF (.jccNot (c := .Ult) (l := 3#u32) rfl (by show MState.condition a3 .Ult = some false; decide +kernel)) rfl
theorem step_a4 : Step runtime (st w a4 1 [] false) (st w a5 1 [] false) :=
  .localOp rfl opsF (.label (l := 4#u32) rfl) rfl
theorem step_a5 : Step runtime (st w a5 1 [] false) (st w a6 1 [] true) :=
  .frameEnter (frame := 8#u32) rfl rfl (by decide) (by show LO.toNat + 8 ≤ (a5.regs 4).toNat; decide +kernel) (enterPost 1 _ rfl)
theorem step_a6 : Step runtime (st w a6 1 [] true) (st w a7 1 [] true) :=
  .localOp rfl opsF (.movRR (d := 0#u8) (s := 7#u8) rfl (by unfold IsGpr; decide) (by unfold IsGpr; decide)) rfl
theorem step_a7 : Step runtime (st w a7 1 [] true) (st w a8 1 [] true) :=
  .localOp rfl opsF (.aluRI (op := .Sub) (d := 14#u8) (imm := 1#i32) rfl (by unfold IsGpr; decide)) rfl
theorem step_a8 : Step runtime (st w a8 1 [] true) (st w a9 1 [] true) :=
  .localOp rfl opsF (.jccNot (c := .Le) (l := 5#u32) rfl (by show MState.condition a8 .Le = some false; decide +kernel)) rfl
theorem step_a9 : Step runtime (st w a9 1 [] true) (st w a10 1 [] true) :=
  .localOp rfl opsF (.label (l := 6#u32) rfl) rfl
theorem step_a10 : Step runtime (st w a10 1 [] true) (st w a11 1 [] true) :=
  .localOp rfl opsF (.movRR (d := 7#u8) (s := 0#u8) rfl (by unfold IsGpr; decide) (by unfold IsGpr; decide)) rfl
theorem step_a11 : Step runtime (st w a11 1 [] true) (st w b0 0 [caller] false) :=
  .callFunc (f := 0#u32) (sp := 1#u32) rfl rfl rfl (by decide)
    (by show LO.toNat + 8 ≤ (a11.regs 4).toNat; decide +kernel)
    ⟨rfl, rfl, fun r _ h _ => Function.update_of_ne h _ _, rfl, rfl, rfl, rfl, rfl⟩
theorem step_b0 : Step runtime (st w b0 0 [caller] false) (st w b1 0 [caller] true) :=
  .frameEnter (frame := 8#u32) rfl rfl (by decide) (by show LO.toNat + 8 ≤ (b0.regs 4).toNat; decide +kernel) (enterPost 0 _ rfl)
theorem step_b1 : Step runtime (st w b1 0 [caller] true) (st w b2 0 [caller] true) :=
  .localOp rfl opsG (.movRR (d := 0#u8) (s := 7#u8) rfl (by unfold IsGpr; decide) (by unfold IsGpr; decide)) rfl
theorem step_b2 : Step runtime (st w b2 0 [caller] true) (st w b3 0 [caller] true) :=
  .localOp rfl opsG (.aluRI (op := .Sub) (d := 14#u8) (imm := 1#i32) rfl (by unfold IsGpr; decide)) rfl
theorem step_b3 : Step runtime (st w b3 0 [caller] true) (st w b4 0 [caller] true) :=
  .localOp rfl opsG (.jccNot (c := .Le) (l := 7#u32) rfl (by show MState.condition b3 .Le = some false; decide +kernel)) rfl
theorem step_b4 : Step runtime (st w b4 0 [caller] true) (st w b5 0 [caller] true) :=
  .localOp rfl opsG (.label (l := 8#u32) rfl) rfl
theorem step_b5 : Step runtime (st w b5 0 [caller] true) (st w b6 0 [caller] true) :=
  .localOp rfl opsG (.cmpRI (a := 0#u8) (imm := 2123#i32) rfl (by unfold IsGpr; decide)) rfl
theorem step_b6 : Step runtime (st w b6 0 [caller] true) (st w b7 0 [caller] true) :=
  .localOp rfl opsG (.jccTaken (c := .Ne) (l := 1#u32) (k := 10) rfl (by show MState.condition b6 .Ne = some true; decide +kernel) rfl) rfl
theorem step_b7 : Step runtime (st w b7 0 [caller] true) (st w b8 0 [caller] true) :=
  .localOp rfl opsG (.label (l := 1#u32) rfl) rfl
theorem step_b8 : Step runtime (st w b8 0 [caller] true) (st w b9 0 [caller] true) :=
  .localOp rfl opsG (.movRI (d := 0#u8) (imm := 523#u64) rfl (by unfold IsGpr; decide)) rfl
theorem step_b9 : Step runtime (st w b9 0 [caller] true) (st w b10 0 [caller] true) :=
  .localOp rfl opsG (.movRR (d := 2#u8) (s := 0#u8) rfl (by unfold IsGpr; decide) (by unfold IsGpr; decide)) rfl
theorem step_b10 : Step runtime (st w b10 0 [caller] true) (st w b11 0 [caller] true) :=
  .localOp rfl opsG (.movRR (d := 7#u8) (s := 15#u8) rfl (by unfold IsGpr; decide) (by unfold IsGpr; decide)) rfl
theorem step_b11 : Step runtime (st w b11 0 [caller] true) (st w b12 0 [caller] true) :=
  .localOp rfl opsG (.movRI (d := 6#u8) (imm := 2#u64) rfl (by unfold IsGpr; decide)) rfl
theorem step_b12 : Step runtime (st w b12 0 [caller] true) (st w b13 0 [caller] true) :=
  .rtCall (c := .rt .Raise) rfl rfl (raise_site w) (raise_rowSat w)
theorem step_b13 : Step runtime (st w b13 0 [caller] true) (st w b14 0 [caller] true) :=
  .localOp rfl opsG (.jmp (l := 4#u32) (k := 23) rfl rfl) rfl
theorem step_b14 : Step runtime (st w b14 0 [caller] true) (st w b15 0 [caller] true) :=
  .localOp rfl opsG (.label (l := 4#u32) rfl) rfl
theorem step_b15 : Step runtime (st w b15 0 [caller] true) (st w b16 0 [caller] true) :=
  .localOp rfl opsG (.movRI (d := 0#u8) (imm := 19#u64) rfl (by unfold IsGpr; decide)) rfl
theorem step_b16 : Step runtime (st w b16 0 [caller] true) (st w b17 0 [caller] true) :=
  .frameExit (frame := 8#u32) rfl rfl (by decide) (leavePost 0 _ rfl)
theorem step_b17 : Step runtime (st w b17 0 [caller] true) (st w c0 1 [] true) :=
  .ret (fr := caller) (rest := []) rfl rfl rfl (by show b17.regs 4 = caller.sp; decide +kernel)
    (by show b17.mem.read64 (b17.regs 4) = prog.retAddr 1 12; decide +kernel)
    ⟨rfl, fun r _ h => Function.update_of_ne h _ _, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem step_c0 : Step runtime (st w c0 1 [] true) (st w c1 1 [] true) :=
  .localOp rfl opsF (.cmpRI (a := 0#u8) (imm := 19#i32) rfl (by unfold IsGpr; decide)) rfl
theorem step_c1 : Step runtime (st w c1 1 [] true) (st w c2 1 [] true) :=
  .localOp rfl opsF (.jccTaken (c := .Eq) (l := 2#u32) (k := 27) rfl (by show MState.condition c1 .Eq = some true; decide +kernel) rfl) rfl
theorem step_c2 : Step runtime (st w c2 1 [] true) (st w c3 1 [] true) :=
  .localOp rfl opsF (.label (l := 2#u32) rfl) rfl
theorem step_c3 : Step runtime (st w c3 1 [] true) (st w c4 1 [] true) :=
  .localOp rfl opsF (.movRI (d := 0#u8) (imm := 19#u64) rfl (by unfold IsGpr; decide)) rfl
theorem step_c4 : Step runtime (st w c4 1 [] true) (st w c5 1 [] true) :=
  .frameExit (frame := 8#u32) rfl rfl (by decide) (leavePost 1 _ rfl)
theorem step_c5 : Step runtime (st w c5 1 [] true) (done w) :=
  .retTop rfl rfl rfl (by show c5.mem.read64 (c5.regs 4) = 0; decide +kernel)

/-- The states of the run. -/
def states : List (MachEv.State W) := [
    st w a0 1 [] false, st w a1 1 [] false, st w a2 1 [] false,
    st w a3 1 [] false, st w a4 1 [] false, st w a5 1 [] false,
    st w a6 1 [] true, st w a7 1 [] true, st w a8 1 [] true,
    st w a9 1 [] true, st w a10 1 [] true, st w a11 1 [] true,
    st w b0 0 [caller] false, st w b1 0 [caller] true, st w b2 0 [caller] true,
    st w b3 0 [caller] true, st w b4 0 [caller] true, st w b5 0 [caller] true,
    st w b6 0 [caller] true, st w b7 0 [caller] true, st w b8 0 [caller] true,
    st w b9 0 [caller] true, st w b10 0 [caller] true, st w b11 0 [caller] true,
    st w b12 0 [caller] true, st w b13 0 [caller] true, st w b14 0 [caller] true,
    st w b15 0 [caller] true, st w b16 0 [caller] true, st w b17 0 [caller] true,
    st w c0 1 [] true, st w c1 1 [] true, st w c2 1 [] true,
    st w c3 1 [] true, st w c4 1 [] true, st w c5 1 [] true, done w]

def H (j : Nat) : MachEv.State W := (states w).getD j (done w)

/-- **Every step of the run**, from `f`'s entry (0) to its return (36); the `Raise` is step 24. -/
theorem run : ∀ j < 36, Step runtime (H w j) (H w (j + 1)) := by
  intro j hj
  interval_cases j
  · exact step_a0 w
  · exact step_a1 w
  · exact step_a2 w
  · exact step_a3 w
  · exact step_a4 w
  · exact step_a5 w
  · exact step_a6 w
  · exact step_a7 w
  · exact step_a8 w
  · exact step_a9 w
  · exact step_a10 w
  · exact step_a11 w
  · exact step_b0 w
  · exact step_b1 w
  · exact step_b2 w
  · exact step_b3 w
  · exact step_b4 w
  · exact step_b5 w
  · exact step_b6 w
  · exact step_b7 w
  · exact step_b8 w
  · exact step_b9 w
  · exact step_b10 w
  · exact step_b11 w
  · exact step_b12 w
  · exact step_b13 w
  · exact step_b14 w
  · exact step_b15 w
  · exact step_b16 w
  · exact step_b17 w
  · exact step_c0 w
  · exact step_c1 w
  · exact step_c2 w
  · exact step_c3 w
  · exact step_c4 w
  · exact step_c5 w

end Run

theorem ctxOff_le (f : CtxField) (hf : CtxReal abiReal f) : abiReal.ctxOff f ≤ 0xE8 := by
  cases f <;> simp [abiReal] <;> simp [CtxReal, abiReal] at hf <;> omega

/-- **The run starts at a boot state** of `f`. -/
theorem init (w : W) : MachEv.Init Arch.x86 abiReal prog 1 (H w 0) := by
  have hl : ctxWord abiReal (H w 0) .heapLimit = HLIM := by
    show mem0.read64 (CTX + 8) = HLIM; decide +kernel
  have hx : ctxWord abiReal (H w 0) .xExtra = XE := by
    show mem0.read64 (CTX + 0xe8) = XE; decide +kernel
  have hs : ctxWord abiReal (H w 0) .stackLimit = LIM := by
    show mem0.read64 (CTX + 16) = LIM; decide +kernel
  have ctx : ∀ f, CtxReal abiReal f →
      ((H w 0).proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat ≤ 0x100000 + 0xE8 := by
    intro f hf
    have hb := ctxOff_le f hf
    show (CTX + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat ≤ _
    rw [ctx_toNat _ (by omega)]; omega
  refine ⟨rfl, rfl, rfl, rfl, rfl, by show mem0.read64 SP = 0; decide +kernel, rfl, rfl, rfl, by show _ ≤ LO.toNat; decide,
    by show LO.toNat ≤ SP.toNat; decide, by show SP.toNat + 8 ≤ TOP.toNat; decide,
    by show (SP.toNat + 8) % 16 = 0; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; show LO.toNat + abiReal.stackGuard + 16 ≤ LIM.toNat; decide
  · rw [hs]; show LIM.toNat ≤ SP.toNat; decide
  · refine ⟨?_, .inr ?_, fun f hf => ?_, by show YOUNG.toNat ≤ YOUNG.toNat; exact le_rfl,
      by rw [hl]; exact ⟨by decide, fun _ _ _ => rfl⟩⟩
    · rw [hl]; show YOUNG.toNat ≤ HLIM.toNat; decide
    · rw [hl]; show HLIM.toNat ≤ LO.toNat; decide
    · have h := ctx f hf
      refine ⟨by omega, .inl ?_, .inl ?_⟩
      · show _ ≤ YOUNG.toNat
        have : YOUNG.toNat = 0x200000 := rfl
        omega
      · show _ ≤ LO.toNat
        have : LO.toNat = 0x80001000 := rfl
        omega
  · intro a x h; simp [H, states, st, proc0, prog, BeamcProofs.Sim.ConstArea.empty] at h
  · intro a h; simp [H, states, st, proc0, prog, BeamcProofs.Sim.ConstArea.empty] at h
  · intro rc bs h; cases h
  · intro rc bs h; cases h
  · refine ⟨?_, .inr ?_, fun f hf => .inl ?_, fun a x h => ?_, fun rc bs h => ?_⟩
    · rw [hx]; show XE.toNat + 8 * xExtraCap abiReal = LO.toNat; decide
    · rw [hl, hx]; show HLIM.toNat ≤ XE.toNat; decide
    · have h := ctx f hf
      rw [hx]
      have : XE.toNat = 0x80000880 := rfl
      omega
    · simp [H, states, st, proc0, prog, BeamcProofs.Sim.ConstArea.empty] at h
    · cases h

/-- `error:function_clause` (atom 8). -/
def exc : Exception := ⟨.error, .atom 8, .nil⟩

/-- **The run ends with the uncaught exception.** -/
theorem ends (w : W) : MachEv.Ends Arch.x86 abiReal prog tbl (H w 36) [.evExit exc] (.exited exc) := by
  refine .uncaught (s := done w) ?_ rfl ?_ ⟨?_, ?_, rfl⟩
  · show MachEv.Outcome.returned (c5.regs 0) = _
    rw [show c5.regs 0 = theNonValue by decide +kernel]
  · show c5.mem.read64 (CTX + 0x30) ≠ 0; decide +kernel
  · show abiReal.excClassOf (c5.mem.read64 (CTX + 0x30)) = _
    rw [show c5.mem.read64 (CTX + 0x30) = 2 by decide +kernel]; rfl
  · show FullRepr _ (c5.mem.read64 (CTX + 0x38)) _
    rw [show c5.mem.read64 (CTX + 0x38) = 523 by decide +kernel]
    exact fullRepr_atom (id := 8) (by decide)

end BeamcProofs.RouteB.Checker.RaiseRun

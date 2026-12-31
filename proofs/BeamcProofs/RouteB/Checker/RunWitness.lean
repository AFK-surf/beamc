import BeamcProofs.RouteB.Checker.RunGuard
import BeamcProofs.Sim.MachToIsa.AbiReal
import BeamcProofs.Sim.F0.Moves

/-!
# The premises of `guardRuns_of_walk` hold together (K2, CUT-P-GUARD, lead rule R10)

`RunGuard.guardRuns_of_walk` takes static facts of the code and of the runtime table, a boot state and,
of the states a run reaches, the walk's facts and the landing value. This file meets all of them on
one concrete x86-64 program:

* function `0`: the compiler's prologue (`Lea r10, [SP - 32]; Load r11, [ctx.stack_limit]; CmpRR; Jcc Ult 1;
  Label 0; FrameEnter 24`), `CallFunc 1; FrameExit 24; Ret`, and the cold `Label 1; GrowStack 32; Jmp 0`;
* function `1`: `MovRI rax 95; Ret` (`95` is the small integer `5`);

with the real ABI (`abiReal`) and the concrete runtime table (`abiTable`). `At` lists the positions a run
reaches, on both sides of the stack check, and the returned state; `on_step` follows every edge.
`guardRuns_witness` is `GuardRuns` for that boot state.

Not exercised: the program has no indirect jump and no `Store`, so `IndStatic`, `CodeStatic.spStore`,
`ResolverRows.entries` (it exports nothing) and `WalkFacts.store` hold vacuously here. That real code meets them is what
V1b's `struct_tests` (accepted functions) show for the checker.
-/

namespace BeamcProofs.RouteB.Checker.RunWitness

open Aeneas Aeneas.Std beamc_core BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Top (RelSeg)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutGuard
open BeamcProofs.RouteB.Checker.CutGuardOf
open BeamcProofs.RouteB.Checker.FrameChain
open BeamcProofs.RouteB.Checker.FrameRoots
open BeamcProofs.RouteB.Checker.RunFrames
open BeamcProofs.RouteB.Checker.RunFlags
open BeamcProofs.RouteB.Checker.RunStep
open BeamcProofs.RouteB.Checker.RunInd
open BeamcProofs.RouteB.Checker.RunProbe
open BeamcProofs.RouteB.Checker.RunGuard
open BeamcProofs.RouteB.Checker.StepClass

variable {W : Type} {runtime : Runtime W}

/-! ## The program -/

def ops0 : List mach.MachOp :=
  [.Lea 10#u8 4#u8 (-32)#i32, .Load 11#u8 15#u8 16#i32, .CmpRR 10#u8 11#u8, .Jcc .Ult 1#u32,
    .Label 0#u32, .FrameEnter 24#u32, .CallFunc 1#u32 0#u32, .FrameExit 24#u32, .Ret,
    .Label 1#u32, .GrowStack 32#u32, .Jmp 0#u32]
def ops1 : List mach.MachOp := [.MovRI 0#u8 95#u64, .Ret]

def prog : Prog where
  funcs := [ops0, ops1]
  consts := fun _ => { logicFlags := true, shiftFlags := true }
  savedCsrMask := fun _ => 0
  frameSize := fun g => if g = 0 then 24 else 0
  funcAt := fun _ => none
  xret := 1
  retAddr := fun f k => BitVec.ofNat 64 (4096 * (f + 1) + k)
  entryRet := 0
  literals := BeamcProofs.Sim.ConstArea.empty
  stackRoots := fun _ _ => some []
  modAtom := fun _ => 0
  bifOfKey := fun _ => none
  atomName := fun _ => ""
  bifFirst := fun _ _ _ => False
  nparams := fun _ => 0

def tbl : AbiTable W := abiTable Arch.x86 (fun _ => none) (fun _ => none) (fun _ _ _ => none)

/-- The frame is up at the call and at the `FrameExit`. -/
def dep (g k : Nat) : Bool := g == 0 && (k == 6 || k == 7)

/-- The compare's conditions are defined at the `Jcc`. -/
def fl (g k : Nat) (c : mach.Cond) : Bool := g == 0 && k == 3 && intCond c

/-- The one row of the StackMap: the return point of the call. -/
def rows (a : Nat) : Option (Nat × List FLoc) := if a = 4103 then some (24, []) else none

/-- Every op of the program. -/
theorem ops_cases {g k : Nat} {op : mach.MachOp} (h : prog.opAt g k = some op) :
    (g = 0 ∧ k = 0 ∧ op = .Lea 10#u8 4#u8 (-32)#i32) ∨ (g = 0 ∧ k = 1 ∧ op = .Load 11#u8 15#u8 16#i32) ∨
    (g = 0 ∧ k = 2 ∧ op = .CmpRR 10#u8 11#u8) ∨ (g = 0 ∧ k = 3 ∧ op = .Jcc .Ult 1#u32) ∨
    (g = 0 ∧ k = 4 ∧ op = .Label 0#u32) ∨ (g = 0 ∧ k = 5 ∧ op = .FrameEnter 24#u32) ∨
    (g = 0 ∧ k = 6 ∧ op = .CallFunc 1#u32 0#u32) ∨ (g = 0 ∧ k = 7 ∧ op = .FrameExit 24#u32) ∨
    (g = 0 ∧ k = 8 ∧ op = .Ret) ∨ (g = 0 ∧ k = 9 ∧ op = .Label 1#u32) ∨
    (g = 0 ∧ k = 10 ∧ op = .GrowStack 32#u32) ∨ (g = 0 ∧ k = 11 ∧ op = .Jmp 0#u32) ∨
    (g = 1 ∧ k = 0 ∧ op = .MovRI 0#u8 95#u64) ∨ (g = 1 ∧ k = 1 ∧ op = .Ret) := by
  rcases g with _ | _ | g
  · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [Prog.opAt, prog, ops0] at h <;> simp [← h]
  · rcases k with _ | _ | k <;> simp [Prog.opAt, prog, ops1] at h <;> simp [← h]
  · simp [Prog.opAt, prog] at h

theorem opAt_of {g k : Nat} {ops : List mach.MachOp} {op : mach.MachOp}
    (hf : prog.funcs[g]? = some ops) (h : ops[k]? = some op) : prog.opAt g k = some op := by
  simp [Prog.opAt, hf, h]

theorem saved_nil (g : Nat) : prog.saved Arch.x86 g = [] := by
  simp [Prog.saved, prog, savedCsrs, Arch.x86]

/-! ## The static facts -/

theorem frameFacts : FrameFacts prog where
  roots g p rs h x hx := by
    have : rs = [] := by simpa [prog] using h.symm
    subst this; cases hx
  fits g := by
    by_cases h : g = 0
    · right; subst h; rw [saved_nil]; simp [prog, Arch.x86]
    · left; simp [prog, h]
  noSave0 g _ := saved_nil g

set_option hygiene false in
/-- `ops`, closing every op the hypothesis excludes. -/
local macro "opc " h:term : tactic =>
  `(tactic| (rcases ops_cases $h with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ |
    ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ |
    ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
    try (cases e; done)))

set_option hygiene false in
/-- As `opc`, at a position that is no variable, when every op is excluded. -/
local macro "opx " h:term : tactic =>
  `(tactic| (rcases ops_cases $h with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ |
    ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ |
    ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> cases e))

theorem cutStatic : CutStatic prog where
  classes g ops k op hf h := by
    opc (opAt_of hf h) <;> subst e <;> decide +kernel
  frames := frameFacts
  frameAlign g := by
    by_cases h : g = 0
    · right; subst h; rfl
    · left; simp [prog, h]
  frameless g ops k op hf h0 h := by
    opc (opAt_of hf h) <;> subst e <;> first | trivial | (exfalso; revert h0; decide)

/-- A bound label's position. -/
theorem label_pos {g j : Nat} {ops : List mach.MachOp} {l : Std.U32} (hf : prog.funcs[g]? = some ops)
    (h : LabelAt ops l j) : (l = 0#u32 ∧ j = 4) ∨ (l = 1#u32 ∧ j = 9) := by
  opc (opAt_of hf h) <;> injection e with e
  · exact .inl ⟨e, rfl⟩
  · exact .inr ⟨e, rfl⟩

theorem frameDepth : BeamcProofs.Top.FrameDepth prog dep where
  entry f := by simp [dep]
  enter f k fr h := by opc h; exact ⟨rfl, rfl⟩
  exit f k fr h := by opc h; exact ⟨rfl, rfl⟩
  next f k op h hk := by
    opc h <;> subst e <;>
      first | rfl | exact absurd rfl (hk.1 _) | exact absurd rfl (hk.2.1 _) |
        exact absurd rfl hk.2.2.1 | exact absurd rfl (hk.2.2.2.2.1 _)
  jmp f k l j ops hf h hl := by
    opc (opAt_of hf h)
    rcases label_pos hf hl with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  jcc f k c l j ops hf h hl := by
    opc (opAt_of hf h)
    rcases label_pos hf hl with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  ret f k h := by opc h <;> rfl
  tailFunc f k g h := by opc h
  tailInd f k r h := by opc h
  callFunc f k g n h := by opc h; rfl
  callInd f k r n h := by opc h

/-- A local step writes neither SP nor `ctx`. -/
theorem local_pinned {g : Nat} {ops : List mach.MachOp} {m m' : MState}
    (hf : prog.funcs[g]? = some ops) (h : MachStep ops m m') (r : Nat) (hr : r = 4 ∨ r = 15) :
    m'.regs r = m.regs r := by
  have key : ∀ {op : mach.MachOp}, ops[m.pc]? = some op → _ := fun h => ops_cases (opAt_of hf h)
  have ne : ∀ {d : Nat} {v : BitVec 64}, d ≠ r → Function.update m.regs d v r = m.regs r :=
    fun h => Function.update_of_ne (Ne.symm h) _ _
  cases h <;>
    first
      | rfl
      | (rcases key (by assumption) with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ |
          ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ |
          ⟨-, -, e⟩ | ⟨-, -, e⟩ <;>
          first
            | (cases e; done)
            | (cases e; refine ne ?_; rcases hr with rfl | rfl <;> decide))

theorem runStatic : RunStatic prog (tbl (W := W)) dep where
  cs := cutStatic
  depth := frameDepth
  up g k h := by
    have : g = 0 := by simp [dep] at h; exact h.1
    subst this; decide
  frameOp g k fr h := by
    rcases h with h | h
    · opc h; injection e with e; subst e; rfl
    · opc h; injection e with e; subst e; rfl
  pinned g ops m m' hf h r hr := local_pinned hf h r (by simpa using hr)
  callRt g k sym n h _ := by opc h
  pushRoots g k h := by
    rcases h with ⟨f, n, h, -⟩ | ⟨r, n, h⟩
    · refine ⟨.inl ⟨f, n, h, ?_⟩, rfl⟩
      opc h
      injection e with _ e
      subst e; decide
    · opc h
  rowRoots g k c hc col := by
    exfalso
    unfold AbiTable.calleeAt at hc
    split at hc
    · rename_i h; opc h
    · cases hc; rcases col with col | col <;> cases col
    · simp [tbl, abiTable] at hc
    · cases hc
  noPoll := RunGuard.noPoll_abiTable fun g k n h => by opc h
  tail g k r h := by opc h

theorem stepStatic : StepStatic prog (tbl (W := W)) where
  label g ops k l hf h := by
    have e0 : g = 0 → ops = ops0 := by
      rintro rfl; simpa [prog] using hf.symm
    rcases h with h | ⟨c, h⟩
    · opc (opAt_of hf h)
      injection e with e
      exact ⟨4, by rw [e, e0 rfl]; rfl⟩
    · opc (opAt_of hf h)
      injection e with _ e
      exact ⟨9, by rw [e, e0 rfl]; rfl⟩
  call g k f n h := by
    left
    opc h
    injection e with e _
    subst e; decide
  tail g k f h := by opc h
  refused g k op h := by opc h <;> subst e <;> exact fun h => h
  size g k d b i sz h := by opc h
  xret := rfl
  inside g ops k op hf h hk := by
    have e0 : g = 0 → ops = ops0 := by
      rintro rfl; simpa [prog] using hf.symm
    have e1 : g = 1 → ops = ops1 := by
      rintro rfl; simpa [prog] using hf.symm
    opc (opAt_of hf h) <;> subst e <;>
      first
        | (rw [e0 rfl]; decide)
        | (rw [e1 rfl]; decide)
        | (exfalso
           rcases hk with hk | ⟨fr, hk⟩ | ⟨fr, hk⟩
           · first | exact hk.2.2.1 rfl | exact hk.2.2.2.2.1 _ rfl
           · cases hk
           · cases hk)

theorem flagStatic : FlagStatic prog fl where
  entry g c := by simp [fl]
  next g k op c h _ hc := by
    simp only [fl, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨rfl, hk⟩, hc⟩ := hc
    obtain rfl : k = 2 := by omega
    have : op = .CmpRR 10#u8 11#u8 := Option.some.inj (h.symm.trans rfl)
    subst this
    exact .inl hc
  jmp g ops k j l c hf _ hl h := by
    simp only [fl, Bool.and_eq_true, beq_iff_eq] at h
    rcases label_pos hf hl with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
  use g k c h := by
    rcases h with ⟨d, h⟩ | ⟨l, h⟩
    · opc h
    · opc h
      injection e with e _
      subst e; rfl
  env _ := ⟨rfl, rfl⟩

theorem shape : Shape prog 0 0 10 10#u8 11#u8 (-32)#i32 16#i32 1#u32 0#u32 24#u32 32#u32 where
  lea := rfl
  load := rfl
  cmp := rfl
  jcc := rfl
  label := rfl
  enter := rfl
  grow := rfl
  back := rfl
  sole k h := by
    rcases h with h | ⟨d, h⟩ <;>
      rcases ops_cases h with
        ⟨-, hk, e⟩ | ⟨-, hk, e⟩ | ⟨-, hk, e⟩ | ⟨-, hk, e⟩ | ⟨-, hk, e⟩ | ⟨-, hk, e⟩ | ⟨-, hk, e⟩ |
        ⟨-, hk, e⟩ | ⟨-, hk, e⟩ | ⟨-, hk, e⟩ | ⟨-, hk, e⟩ | ⟨-, hk, e⟩ | ⟨-, hk, e⟩ | ⟨-, hk, e⟩ <;>
      first
        | (cases e; done)
        | exact hk
        | (injection e with _ e; exact absurd e (by decide))
  limit := by decide
  room := by decide
  small := by decide
  grows := by decide
  s0 := by decide

theorem probeStatic : ProbeStatic prog (tbl (W := W)) where
  shape g _ q fr h := by
    opc h
    injection e with e
    subst e
    exact ⟨0, 10, _, _, _, _, _, _, _, rfl, shape⟩
  fits g := by simp only [prog]; split <;> omega

theorem codeStatic : CodeStatic prog (tbl (W := W)) dep fl where
  run := runStatic
  step := stepStatic
  flags := flagStatic
  ind := {
    call := fun g k r n h => by opc h
    tail := fun g k r h => by opc h }
  probe := probeStatic
  nonempty g ops h := by
    rcases g with _ | _ | g <;> simp [prog] at h <;> subst h <;> decide
  spStore g k r b off h := by opc h

theorem rowsOf : RowsOf prog rows where
  row g pc h := by
    have e : g = 0 ∧ pc = 6 := by
      rcases h.1 with ⟨f, n, h, -⟩ | ⟨r, n, h, -⟩ | ⟨s, n, h, -⟩
      · opc h; exact ⟨rfl, rfl⟩
      · opc h
      · opc h
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨[], by decide, [], rfl, List.Perm.refl _⟩
  boot := by decide

/-! ## The boot state -/

def SP : BitVec 64 := 0x80010008
def TOP : BitVec 64 := 0x80020000
def LO : BitVec 64 := 0x80001000
def CTX : BitVec 64 := 0x100000
def YOUNG : BitVec 64 := 0x200000
def HLIM : BitVec 64 := 0x300000
def LIM : BitVec 64 := 0x80008000
/-- `ctx.x_extra`: right below `stackLo`, `8 · 240` bytes (`XExtraSep`). -/
def XE : BitVec 64 := 0x80000880

def regs0 : Nat → BitVec 64 := fun r =>
  if r = 4 then SP else if r = 15 then CTX else if r = 13 then YOUNG else 0

def mem00 : Memory := fun _ => 0
def mem0 : Memory :=
  ((mem00.write64 (CTX + 0xe8) XE).write64 (CTX + 8) HLIM).write64 (CTX + 16) LIM

def s0 (w : W) : MachEv.State W where
  m := { pc := 0, regs := regs0, flags := none, mem := mem0, env := prog.consts 0 }
  func := 0
  frames := []
  outcome := .running
  stackTop := TOP
  stackLo := LO
  entered := false
  proc :=
    { ctxAddr := CTX, youngLo := YOUNG, off := fun _ => none, bins := fun _ => none, excTrace := []
      mbox := {}, pid := ⟨0, 0, 0, 0⟩, dict := [], peers := [], pendingExit := none, liveX := 0
      world := w }

theorem read_apart (m : Memory) (a b w : BitVec 64)
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) :
    (m.write64 b w).read64 a = m.read64 a :=
  BeamcProofs.Sim.F0.read64_write64_apart m a b w (BeamcProofs.Sim.F0.apart_of_sep h ha hb)

theorem read_lim : mem0.read64 (CTX + 16) = LIM := Memory.read64_write64_same _ _ _

theorem read_hlim : mem0.read64 (CTX + 8) = HLIM := by
  unfold mem0
  rw [read_apart _ _ _ _ (by decide) (by decide) (by decide)]
  exact Memory.read64_write64_same _ _ _

theorem read_xe : mem0.read64 (CTX + 0xe8) = XE := by
  unfold mem0
  rw [read_apart _ _ _ _ (by decide) (by decide) (by decide),
    read_apart _ _ _ _ (by decide) (by decide) (by decide)]
  exact Memory.read64_write64_same _ _ _

theorem read_ra : mem0.read64 SP = 0 := by
  unfold mem0
  rw [read_apart _ _ _ _ (by decide) (by decide) (by decide),
    read_apart _ _ _ _ (by decide) (by decide) (by decide),
    read_apart _ _ _ _ (by decide) (by decide) (by decide)]
  rfl

theorem ctx_toNat (n : Nat) (h : n < 2 ^ 20) : (CTX + BitVec.ofNat 64 n).toNat = 0x100000 + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show CTX.toNat = 0x100000 from rfl]; omega

theorem ctxOff_le (f : CtxField) (hf : CtxReal abiReal f) : abiReal.ctxOff f ≤ 0xE8 := by
  cases f <;> simp [abiReal] <;> simp [CtxReal, abiReal] at hf <;> omega

theorem init (w : W) : MachEv.Init Arch.x86 abiReal prog 0 (s0 w) := by
  have hl : ctxWord abiReal (s0 w) .heapLimit = HLIM := read_hlim
  have hx : ctxWord abiReal (s0 w) .xExtra = XE := read_xe
  have hs : ctxWord abiReal (s0 w) .stackLimit = LIM := read_lim
  have ctx : ∀ f, CtxReal abiReal f →
      ((s0 w).proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat ≤ 0x100000 + 0xE8 := by
    intro f hf
    have hb := ctxOff_le f hf
    show (CTX + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat ≤ _
    rw [ctx_toNat _ (by omega)]; omega
  refine ⟨rfl, rfl, rfl, rfl, rfl, read_ra, rfl, rfl, rfl, by show _ ≤ LO.toNat; decide,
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
  · intro a x h; simp [s0, prog, BeamcProofs.Sim.ConstArea.empty] at h
  · intro a h; simp [s0, prog, BeamcProofs.Sim.ConstArea.empty] at h
  · intro rc bs h; cases h
  · intro rc bs h; cases h
  · refine ⟨?_, .inr ?_, fun f hf => .inl ?_, fun a x h => ?_, fun rc bs h => ?_⟩
    · rw [hx]; show XE.toNat + 8 * xExtraCap abiReal = LO.toNat; decide
    · rw [hl, hx]; show HLIM.toNat ≤ XE.toNat; decide
    · have h := ctx f hf
      rw [hx]
      have : XE.toNat = 0x80000880 := rfl
      omega
    · simp [s0, prog, BeamcProofs.Sim.ConstArea.empty] at h
    · cases h

/-! ## The run -/

/-- The positions of the run and the returned state. `front`: function `0` before its frame, on
either side of the stack check. -/
inductive At (s : MachEv.State W) : Prop
  | front (f : s.func = 0) (pc : s.m.pc ≤ 5 ∨ 9 ≤ s.m.pc ∧ s.m.pc ≤ 11) (fr : s.frames = [])
  | call (f : s.func = 0) (pc : s.m.pc = 6) (fr : s.frames = [])
  | callee (f : s.func = 1) (pc : s.m.pc = 0) (fr : ∃ sp, s.frames = [⟨0, 7, sp⟩])
  | calleeRet (f : s.func = 1) (pc : s.m.pc = 1) (fr : ∃ sp, s.frames = [⟨0, 7, sp⟩])
      (r0 : s.m.regs 0 = 95)
  | exit (f : s.func = 0) (pc : s.m.pc = 7) (fr : s.frames = []) (r0 : s.m.regs 0 = 95)
  | ret (f : s.func = 0) (pc : s.m.pc = 8) (fr : s.frames = []) (r0 : s.m.regs 0 = 95)
  | done (out : s.outcome = .returned 95)

theorem opAt_known {g k : Nat} {op : mach.MachOp} (h : prog.opAt g k = some op) {op' : mach.MachOp}
    (h' : prog.opAt g k = some op') : op' = op := Option.some.inj (h'.symm.trans h)

/-- **Before the frame**, an edge stays there or enters the frame. -/
theorem front_step {s s' : MachEv.State W} {tr : Trace} (f : s.func = 0)
    (pc : s.m.pc ≤ 5 ∨ 9 ≤ s.m.pc ∧ s.m.pc ≤ 11) (fr : s.frames = [])
    (e : MachEvStep Arch.x86 abiReal prog tbl runtime s tr s') : At s' := by
  have key : ∀ {op : mach.MachOp}, prog.opAt s.func s.m.pc = some op → prog.opAt 0 s.m.pc = some op :=
    fun h => by rw [← f]; exact h
  cases e with
  | localOp _ hops ms _ =>
    rename_i ops m' _ _
    have at' : ∀ {op : mach.MachOp}, ops[s.m.pc]? = some op → prog.opAt 0 s.m.pc = some op :=
      fun h => key (opAt_of hops h)
    have next : m'.pc = s.m.pc + 1 → s.m.pc ≠ 5 → s.m.pc ≠ 11 →
        At ({ s with m := m' } : MachEv.State W) := by
      intro h h5 h11
      refine .front f ?_ fr
      show m'.pc ≤ 5 ∨ 9 ≤ m'.pc ∧ m'.pc ≤ 11
      omega
    have jump : ∀ {l : Std.U32} {j : Nat}, LabelAt ops l j → m'.pc = j →
        At ({ s with m := m' } : MachEv.State W) := by
      intro l j hl h
      refine .front f ?_ fr
      show m'.pc ≤ 5 ∨ 9 ≤ m'.pc ∧ m'.pc ≤ 11
      rcases label_pos hops hl with ⟨-, e⟩ | ⟨-, e⟩ <;> omega
    have h5 : s.m.pc ≠ 5 := fun h =>
      (F0.opAt_nonLocal hops ms (op := .FrameEnter 24#u32) (by rw [f, h]; rfl) trivial).elim
    by_cases h11 : s.m.pc = 11
    · have op : prog.opAt 0 s.m.pc = some (.Jmp 0#u32) := by rw [h11]; rfl
      cases ms
      case jmp hl _ => exact jump hl rfl
      all_goals
        first
          | (have := opAt_known op (at' (by assumption)); cases this; done)
    · cases ms
      case jmp hl _ => exact jump hl rfl
      case jccTaken hl _ => exact jump hl rfl
      case floatNeg =>
        exact next (by simp only [MState.adv, MState.floatNeg]; split <;> rfl) h5 h11
      case shift =>
        exact next (by simp only [MState.adv, MState.shift]; split <;> rfl) h5 h11
      all_goals exact next (by simp [MState.adv, MState.set, MState.setFlags, MState.load64,
        MState.store64, MState.mulOvf, MState.divRem, MState.fcmp]) h5 h11
  | rtCall _ hc _ sat =>
    unfold AbiTable.calleeAt at hc
    split at hc
    · rename_i h; have h := key h; opx h
    · rename_i h
      cases hc
      have hp : s.m.pc = 10 := by
        rcases ops_cases (key h) with ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ |
          ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ |
          ⟨-, h, e⟩ | ⟨-, h, e⟩ <;> first | (cases e; done) | exact h
      unfold RowSat at sat
      obtain ⟨res, -⟩ := sat
      obtain ⟨pc', f', fr', -⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := res
      exact .front (f'.trans f) (.inr (by rw [pc', hp]; omega)) (fr'.trans fr)
    · simp [tbl, abiTable] at hc
    · cases hc
  | frameEnter _ hop _ _ post =>
    have h := key hop
    have hp : s.m.pc = 5 := by
      rcases ops_cases h with ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ |
        ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ |
        ⟨-, h, e⟩ | ⟨-, h, e⟩ <;> first | (cases e; done) | exact h
    exact .call f (post.2.2.2.2.2.1.trans (by rw [hp])) fr
  | frameNop _ hop h0 =>
    exfalso
    have e := (runStatic (W := W)).frameOp _ _ _ hop
    rw [f] at e
    have e' : _ = 24 := e
    omega
  | callFunc _ hop => exact absurd pc (by
      have h := key hop
      rcases ops_cases h with ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ |
        ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ |
        ⟨-, h, e⟩ | ⟨-, h, e⟩ <;> first | (cases e; done) | (rw [h]; decide))
  | frameExit _ hop => exact absurd pc (by
      have h := key hop
      rcases ops_cases h with ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ |
        ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ |
        ⟨-, h, e⟩ | ⟨-, h, e⟩ <;> first | (cases e; done) | (rw [h]; decide))
  | ret _ hop hfr => rw [fr] at hfr; cases hfr
  | retTop _ hop => exact absurd pc (by
      have h := key hop
      rcases ops_cases h with ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ |
        ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ |
        ⟨-, h, e⟩ | ⟨h0, h, e⟩ <;> first | (cases e; done) | (cases h0; done) | (rw [h]; decide))
  | callInd _ hop => have h := key hop; opx h
  | tailFunc _ hop => have h := key hop; opx h
  | tailInd _ hop => have h := key hop; opx h
  | xret _ hop => have h := key hop; opx h
  | xretTop _ hop => have h := key hop; opx h
  | callXret _ hop => have h := key hop; opx h
  | trap _ hop => have h := key hop; opx h
  | jumpTable _ hop => have h := key hop; opx h

/-- **Every edge from a position of the run lands on one.** -/
theorem on_step {s s' : MachEv.State W} {tr : Trace} (a : At s)
    (e : MachEvStep Arch.x86 abiReal prog tbl runtime s tr s') : At s' := by
  have run : s.outcome = .running := running_of_step e
  cases a with
  | done out => rw [run] at out; cases out
  | front f pc fr => exact front_step f pc fr e
  | call f pc fr =>
    have op : prog.opAt s.func s.m.pc = some (.CallFunc 1#u32 0#u32) := by rw [f, pc]; rfl
    cases e with
    | localOp _ hops ms _ => exact (F0.opAt_nonLocal hops ms op trivial).elim
    | rtCall _ hc => simp [AbiTable.calleeAt, op, tbl, abiTable] at hc
    | frameNop _ hop h0 =>
      rcases hop with hop | hop <;> exact absurd (opAt_known op hop) (by simp)
    | callFunc _ hop _ _ _ post =>
      have := opAt_known op hop
      cases this
      rename_i m' _ _ _ _
      refine .callee rfl post.2.2.2.1 ⟨m'.regs Arch.x86.spReg, ?_⟩
      show ⟨s.func, s.m.pc + 1, _⟩ :: s.frames = _
      rw [f, pc, fr]
    | _ => first
        | exact absurd (opAt_known op (by assumption)) (by simp)
  | callee f pc fr =>
    have op : prog.opAt s.func s.m.pc = some (.MovRI 0#u8 95#u64) := by rw [f, pc]; rfl
    cases e with
    | localOp _ hops ms _ =>
      rename_i ops m' _ _
      have hm : m' = (s.m.set 0 (95#u64).bv).adv := by
        cases ms with
        | movRI hop _ =>
          have := opAt_known op (opAt_of hops hop)
          injection this with e1 e2
          subst e1 e2; rfl
        | _ =>
          exfalso
          first
            | (have := opAt_known op (opAt_of hops (by assumption)); cases this; done)
      subst hm
      refine .calleeRet f (by show s.m.pc + 1 = 1; rw [pc]) fr ?_
      show Function.update s.m.regs 0 (95#u64).bv 0 = 95
      exact (Function.update_self (0 : Nat) (95#u64).bv s.m.regs).trans (by first | rfl | decide)
    | rtCall _ hc => simp [AbiTable.calleeAt, op] at hc
    | frameNop _ hop h0 =>
      rcases hop with hop | hop <;> exact absurd (opAt_known op hop) (by simp)
    | _ => first
        | exact absurd (opAt_known op (by assumption)) (by simp)
  | calleeRet f pc fr r0 =>
    obtain ⟨sp, fr⟩ := fr
    have op : prog.opAt s.func s.m.pc = some .Ret := by rw [f, pc]; rfl
    cases e with
    | localOp _ hops ms _ => exact (F0.opAt_nonLocal hops ms op trivial).elim
    | rtCall _ hc => simp [AbiTable.calleeAt, op] at hc
    | frameNop _ hop h0 =>
      rcases hop with hop | hop <;> exact absurd (opAt_known op hop) (by simp)
    | ret _ _ hfr _ _ post =>
      rw [fr] at hfr
      simp only [List.cons.injEq] at hfr
      obtain ⟨rfl, rfl⟩ := hfr
      exact .exit rfl post.2.2.2.1 rfl
        ((post.2.1 0 (by simp [Arch.x86]) (by decide)).trans r0)
    | retTop _ _ hfr => rw [fr] at hfr; cases hfr
    | _ => first
        | exact absurd (opAt_known op (by assumption)) (by simp)
  | exit f pc fr r0 =>
    have op : prog.opAt s.func s.m.pc = some (.FrameExit 24#u32) := by rw [f, pc]; rfl
    cases e with
    | localOp _ hops ms _ => exact (F0.opAt_nonLocal hops ms op trivial).elim
    | rtCall _ hc => simp [AbiTable.calleeAt, op] at hc
    | frameNop _ hop h0 =>
      rcases hop with hop | hop <;> have := opAt_known op hop <;> cases this
      exact absurd h0 (by decide)
    | frameExit _ hop _ post =>
      obtain ⟨-, -, -, regs, -, pc', -⟩ := post
      refine .ret f (pc'.trans (by rw [pc])) fr ?_
      exact (regs 0 (by decide) (by rw [saved_nil]; simp) (by simp [Arch.x86])).trans r0
    | _ => first
        | exact absurd (opAt_known op (by assumption)) (by simp)
  | ret f pc fr r0 =>
    have op : prog.opAt s.func s.m.pc = some .Ret := by rw [f, pc]; rfl
    cases e with
    | localOp _ hops ms _ => exact (F0.opAt_nonLocal hops ms op trivial).elim
    | rtCall _ hc => simp [AbiTable.calleeAt, op] at hc
    | frameNop _ hop h0 =>
      rcases hop with hop | hop <;> exact absurd (opAt_known op hop) (by simp)
    | ret _ _ hfr => rw [fr] at hfr; cases hfr
    | retTop => exact .done (congrArg Outcome.returned r0)
    | _ => first
        | exact absurd (opAt_known op (by assumption)) (by simp)

/-- An edge of the run leaves it running, or returns `95`. -/
theorem out_step {s s' : MachEv.State W} {tr : Trace} (a : At s)
    (e : MachEvStep Arch.x86 abiReal prog tbl runtime s tr s') :
    s'.outcome = .running ∨ s'.outcome = .returned 95 := by
  have run : s.outcome = .running := running_of_step e
  cases e with
  | rtCall _ _ _ sat =>
    unfold RowSat at sat
    exact .inl sat.2.1
  | retTop _ hop hfr _ =>
    right
    have pos : s.func = 0 ∧ s.m.pc = 8 ∨ s.func = 1 := by
      rcases ops_cases hop with ⟨f, h, e⟩ | ⟨f, h, e⟩ | ⟨f, h, e⟩ | ⟨f, h, e⟩ | ⟨f, h, e⟩ |
        ⟨f, h, e⟩ | ⟨f, h, e⟩ | ⟨f, h, e⟩ | ⟨f, h, e⟩ | ⟨f, h, e⟩ | ⟨f, h, e⟩ | ⟨f, h, e⟩ |
        ⟨f, h, e⟩ | ⟨f, h, e⟩ <;>
        first | (cases e; done) | exact .inl ⟨f, h⟩ | exact .inr f
    cases a with
    | done out => rw [run] at out; cases out
    | ret _ _ _ r0 => exact congrArg Outcome.returned r0
    | callee _ _ fr => obtain ⟨_, fr⟩ := fr; rw [fr] at hfr; cases hfr
    | calleeRet _ _ fr _ => obtain ⟨_, fr⟩ := fr; rw [fr] at hfr; cases hfr
    | front f pc _ => exfalso; omega
    | call f pc _ => exfalso; omega
    | exit f pc _ _ => exfalso; omega
  | xretTop _ hop => opx hop
  | trap _ hop => opx hop
  | _ => exact .inl run

/-- A state of the run. -/
def On (s : MachEv.State W) : Prop := At s ∧ (s.outcome = .running ∨ s.outcome = .returned 95)

theorem on_reach {w : W} {t : MachEv.State W}
    (h : ReachFromM Arch.x86 abiReal prog tbl runtime (s0 w) t) : On t := by
  obtain ⟨k, tr, seg⟩ := h
  have go : ∀ {a t : MachEv.State W} {k : Nat} {tr : Trace},
      RelSeg (MachEvStep Arch.x86 abiReal prog tbl runtime) a k tr t → On a → On t := by
    intro a t k tr seg
    induction seg with
    | nil => exact id
    | cons e _ ih => exact fun h => ih ⟨on_step h.1 e, out_step h.1 e⟩
  exact go seg ⟨.front rfl (.inl (Nat.zero_le _)) rfl, .inl rfl⟩

/-- **The walk's facts** at every running state of the run. -/
theorem walkFacts (t : MachEv.State W) : WalkFacts prog tbl dep t where
  store _ _ r b off hop := by
    opx hop
  pre c hc := by
    unfold AbiTable.calleeAt at hc
    split at hc
    · rename_i hop
      opx hop
    · cases hc; exact trivial
    · simp [tbl, abiTable] at hc
    · cases hc

/-- **The landing value**: the run returns the small integer `5`. -/
theorem landing {t : MachEv.State W} (h : On t) : LandingVal Arch.x86 abiReal prog t := by
  intro w out _
  have e : w = 95 := by
    rcases h.2 with h | h
    · rw [out] at h; cases h
    · rw [out] at h; injection h
  subst e
  refine ⟨fun _ => ⟨.int 5, ?_⟩, fun h => absurd h (by decide)⟩
  have e : (95 : BitVec 64) = BitVec.ofNat 64 (BeamcProofs.Spec.encodeSmall 5).toNat := by decide
  rw [e]
  exact fullRepr_small (by simp only [BeamcProofs.Spec.IsFixnum, BeamcProofs.Spec.fixMin,
    BeamcProofs.Spec.fixMax]; omega)

/-- **`GuardRuns` on a concrete program**: every premise of `guardRuns_of_walk` is met. -/
theorem guardRuns_witness (w : W) :
    GuardRuns Arch.x86 abiReal prog tbl rows runtime (s0 w) :=
  guardRuns_of_walk (unpack := fun _ => none) (exportOf := fun _ _ _ => none) rowsOf codeStatic
    tblFacts_abiTable limFacts_abiTable (resolverRows_abiTable nofun nofun) (by decide) (init w)
    (fun t _ _ => walkFacts t) (fun _ reach => landing (on_reach reach))

end BeamcProofs.RouteB.Checker.RunWitness

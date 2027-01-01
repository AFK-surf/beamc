import BeamcProofs.RouteB.Checker.RunFrames
import BeamcProofs.Top.NativeInstX86

/-!
# Every activation is entered at or above the stack limit (K2, CUT-P-GUARD, GUARD-STACK-PROBE; x86-64)

The frame's window (`FrInv.window`) at a function's entry: along a run from boot the entry slot is at or
above `ctx.stack_limit`, which stays `STACK_GUARD + 16` above `stackLo`; a frame that fits the guard
then lies in the process stack (`ProbeInv.window`).

* `Shape`: the stack check before a `FrameEnter` (`mach.rs` `emit_function_prologue`): `Lea s0, [SP - n];
  Load s1, [ctx.stack_limit]; CmpRR s0, s1; Jcc Ult lg; Label lb; FrameEnter`, with the cold
  `GrowStack; Jmp lb`, the only jump to `lb`;
* `ProbeStatic`: a function that makes a BEAM call has it before every `FrameEnter` (static);
* `ProbeInv`: the entry slot and the limit, the room below SP in the body of a function that calls, and
  what the check has established op by op;
* `ProbeInv.step`: every edge keeps it. The growth lowers the limit by at least the frame and the
  return address below it (`RowSem.grow`: rounded up to 16, and a frame is 8 mod 16).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.RouteB.Checker.RunProbe

open beamc_core BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Top (DepthKeeping)
open BeamcProofs.RouteB.Checker.FrameChain
open BeamcProofs.RouteB.Checker.RunFrames

variable {W : Type}

/-- Function `g` makes a BEAM call. -/
def HasCall (prog : Prog) (tbl : AbiTable W) (g : Nat) : Prop :=
  ∃ k, (∃ f n, prog.opAt g k = some (.CallFunc f n) ∧ tbl.thunkOf f.val = none) ∨
    ∃ r n, prog.opAt g k = some (.CallInd r n)

/-- **The stack check at ops `p`–`p + 4`** of `g`, its cold growth at `c`, `c + 1`. -/
structure Shape (prog : Prog) (g p c : Nat) (s0 s1 : Std.U8) (off offL : Std.I32) (lg lb : Std.U32)
    (fr fr' : Std.U32) : Prop where
  lea : prog.opAt g p = some (.Lea s0 4#u8 off)
  load : prog.opAt g (p + 1) = some (.Load s1 15#u8 offL)
  cmp : prog.opAt g (p + 2) = some (.CmpRR s0 s1)
  jcc : prog.opAt g (p + 3) = some (.Jcc .Ult lg)
  label : prog.opAt g (p + 4) = some (.Label lb)
  enter : prog.opAt g (p + 5) = some (.FrameEnter fr)
  grow : prog.opAt g c = some (.GrowStack fr')
  back : prog.opAt g (c + 1) = some (.Jmp lb)
  /-- The only jump to `lb` is the growth's. -/
  sole : ∀ k, (prog.opAt g k = some (.Jmp lb) ∨ ∃ d, prog.opAt g k = some (.Jcc d lb)) → k = c + 1
  limit : offL.val = 16
  room : off.val ≤ -((prog.frameSize g : Int) + 8)
  small : -(2 ^ 31 : Int) ≤ off.val
  grows : prog.frameSize g ≤ fr'.val
  s0 : s0.val ≠ 4 ∧ s0.val ≠ s1.val

/-- **A function that calls checks the stack before its frame** (static). -/
structure ProbeStatic (prog : Prog) (tbl : AbiTable W) : Prop where
  shape : ∀ g, HasCall prog tbl g → ∀ q fr, prog.opAt g q = some (.FrameEnter fr) →
    ∃ p c s0 s1 off offL lg lb fr', q = p + 5 ∧ Shape prog g p c s0 s1 off offL lg lb fr fr'
  /-- Every frame fits the guard. -/
  fits : ∀ g, prog.frameSize g + 8 ≤ 18560

/-- The runtime rows and the stack limit: only the growth writes it. -/
structure LimFacts (tbl : AbiTable W) : Prop where
  growSem : (tbl.row .grow).sem = .grow
  growNext : (tbl.row .grow).resumes = .next
  other : ∀ c, c ≠ .grow → (tbl.row c).ctxWrites .stackLimit = false

/-- The stack limit. -/
def lim (s : MachEv.State W) : BitVec 64 := ctxWord abiReal s .stackLimit

/-- What the check has established, op by op. -/
structure PathAt (prog : Prog) (s : MachEv.State W) (p c : Nat) (s0 s1 : Std.U8) (off : Std.I32) :
    Prop where
  one : s.m.pc = p + 1 → s.m.regs s0.val = s.m.addr 4 off
  two : s.m.pc = p + 2 → s.m.regs s0.val = s.m.addr 4 off ∧ s.m.regs s1.val = lim s
  three : s.m.pc = p + 3 → s.m.flags = some (s.m.addr 4 off, lim s)
  good : s.m.pc = p + 4 ∨ s.m.pc = p + 5 ∨ s.m.pc = c + 1 →
    (lim s).toNat + prog.frameSize s.func + 8 ≤ (s.m.regs 4).toNat

/-- **The stack limit along a run.** -/
structure ProbeInv (prog : Prog) (tbl : AbiTable W) (dep : Nat → Nat → Bool) (s : MachEv.State W) :
    Prop where
  big : 2 ^ 31 ≤ s.stackLo.toNat
  floor : s.stackLo.toNat + 18560 ≤ (lim s).toNat
  entry : (lim s).toNat ≤ entrySlot prog dep s
  up : HasCall prog tbl s.func → dep s.func s.m.pc = true →
    (lim s).toNat + 8 ≤ (s.m.regs 4).toNat
  path : ∀ {p c s0 s1 off offL lg lb fr fr'}, Shape prog s.func p c s0 s1 off offL lg lb fr fr' →
    PathAt prog s p c s0 s1 off

/-- **The frame's window** at every state. -/
theorem ProbeInv.window {prog : Prog} {tbl : AbiTable W} {dep : Nat → Nat → Bool}
    {s : MachEv.State W} (ps : ProbeStatic prog tbl) (P : ProbeInv prog tbl dep s) :
    s.stackLo.toNat + prog.frameSize s.func + 8 ≤ entrySlot prog dep s := by
  have := ps.fits s.func
  have := P.floor
  have := P.entry
  omega

/-- The table's rows. -/
theorem limFacts_abiTable {arch : Arch} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} :
    LimFacts (abiTable (W := W) arch thunkOf unpack exportOf) where
  growSem := rfl
  growNext := rfl
  other c hc := by
    rcases c with sym | k | _
    · cases sym <;> rfl
    · cases k <;> rfl
    · exact absurd rfl hc

section
variable {prog : Prog} {tbl : AbiTable W} {dep : Nat → Nat → Bool} {runtime : Runtime W}

/-- The limit word reads the memory at `ctx + 16` only. -/
theorem lim_congr {s s' : MachEv.State W} (ca : s'.proc.ctxAddr = s.proc.ctxAddr)
    (h : ∀ i < 8, s'.m.mem (s.proc.ctxAddr + 16#64 + BitVec.ofNat 64 i) =
      s.m.mem (s.proc.ctxAddr + 16#64 + BitVec.ofNat 64 i)) : lim s' = lim s := by
  show s'.m.mem.read64 (s'.proc.ctxAddr + 16#64) = s.m.mem.read64 (s.proc.ctxAddr + 16#64)
  rw [ca]
  exact BeamcProofs.Sim.MachEv.read64_congr h

/-- The limit word's bytes: no wrap, and outside the process stack. -/
theorem lim_bytes {s : MachEv.State W} (ap : CtxApart abiReal s) :
    ∀ i < 8, (s.proc.ctxAddr + 16#64 + BitVec.ofNat 64 i).toNat =
        (s.proc.ctxAddr + 16#64).toNat + i ∧
      ((s.proc.ctxAddr + 16#64 + BitVec.ofNat 64 i).toNat < s.stackLo.toNat ∨
        s.stackTop.toNat ≤ (s.proc.ctxAddr + 16#64 + BitVec.ofNat 64 i).toNat) := by
  intro i hi
  obtain ⟨w, o⟩ : (s.proc.ctxAddr + 16#64).toNat + 8 ≤ 2 ^ 64 ∧
      ((s.proc.ctxAddr + 16#64).toNat + 8 ≤ s.stackLo.toNat ∨
        s.stackTop.toNat ≤ (s.proc.ctxAddr + 16#64).toNat) := ap .stackLimit trivial
  have e : (s.proc.ctxAddr + 16#64 + BitVec.ofNat 64 i).toNat = (s.proc.ctxAddr + 16#64).toNat + i := by
    rw [BitVec.toNat_add (_ + _) _, BitVec.toNat_ofNat i 64, Nat.mod_eq_of_lt (a := i) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨e, by omega⟩

/-- Bytes `mem'` changes only inside the process stack leave the limit. -/
theorem lim_stack {s s' : MachEv.State W} (ap : CtxApart abiReal s)
    (ca : s'.proc.ctxAddr = s.proc.ctxAddr)
    (h : ∀ p, s'.m.mem p ≠ s.m.mem p → s.stackLo.toNat ≤ p.toNat ∧ p.toNat < s.stackTop.toNat) :
    lim s' = lim s := by
  refine lim_congr ca fun i hi => ?_
  by_contra hne
  have := h _ hne
  have := (lim_bytes ap i hi).2
  omega

/-- A word of the stack written: its bytes lie in the stack. -/
theorem stack_word {s : MachEv.State W} {m m' : Memory} {b w : BitVec 64}
    (lo : s.stackLo.toNat ≤ b.toNat) (hi : b.toNat + 8 ≤ s.stackTop.toNat) (e : m' = m.write64 b w) :
    ∀ p, m' p ≠ m p → s.stackLo.toNat ≤ p.toNat ∧ p.toNat < s.stackTop.toNat := by
  intro p hp
  subst e
  obtain ⟨i, hi8, rfl⟩ := write64_changed hp
  have ht := s.stackTop.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- The x-entry stub's writes leave the limit. -/
theorem lim_xentry {s : MachEv.State W} {n : Nat} {xWords : Nat → BitVec 64} {m : Memory}
    (ap : CtxApart abiReal s) (x : XExtraSep abiReal prog s) (hn : n ≤ abiReal.xMax) :
    ∀ i < 8, (xentryMem Arch.x86 abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) xWords n m)
        (s.proc.ctxAddr + 16#64 + BitVec.ofNat 64 i) =
      m (s.proc.ctxAddr + 16#64 + BitVec.ofNat 64 i) := by
  intro i hi
  obtain ⟨eb, -⟩ := lim_bytes ap i hi
  have pin : (ctxWord abiReal s .xExtra).toNat + 8 * 240 = s.stackLo.toNat := x.1
  have hlo := s.stackLo.isLt
  have w16 : (s.proc.ctxAddr + 16#64).toNat + 8 ≤ 2 ^ 64 := (ap .stackLimit trivial).1
  have buf : (s.proc.ctxAddr + 16#64).toNat + 8 ≤ (ctxWord abiReal s .xExtra).toNat ∨
      s.stackLo.toNat ≤ (s.proc.ctxAddr + 16#64).toNat := x.2.2.1 .stackLimit trivial
  have hn' : n ≤ 256 := hn
  have word : ∀ j, j < n - 6 → ∀ v (m : Memory),
      (m.write64 (xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) j) v)
        (s.proc.ctxAddr + 16#64 + BitVec.ofNat 64 i) =
      m (s.proc.ctxAddr + 16#64 + BitVec.ofNat 64 i) := by
    intro j hj v m
    by_contra hne
    obtain ⟨i', hi', e⟩ := write64_changed hne
    have e' := congrArg BitVec.toNat e
    rw [eb] at e'
    unfold xAddr at e'
    split at e'
    · rename_i hx
      have w := (ap (.xReg j) hx).1
      have w' : (s.proc.ctxAddr + BitVec.ofNat 64 (0x68 + 8 * j)).toNat + 8 ≤ 2 ^ 64 := w
      have e2 : (s.proc.ctxAddr + BitVec.ofNat 64 (0x68 + 8 * j) + BitVec.ofNat 64 i').toNat =
          (s.proc.ctxAddr + 16#64).toNat + i := e'.symm
      have hx' : j < 16 := hx
      have hc := s.proc.ctxAddr.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e2 w16 w'
      omega
    · rename_i hx
      have hx' : ¬ j < 16 := hx
      have e2 : (ctxWord abiReal s .xExtra + BitVec.ofNat 64 (8 * (j - 16)) +
          BitVec.ofNat 64 i').toNat = (s.proc.ctxAddr + 16#64).toNat + i := e'.symm
      have hx2 := (ctxWord abiReal s .xExtra).isLt
      rw [BitVec.toNat_add (_ + _) _, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (a := 8 * (j - 16)) (by omega),
        Nat.mod_eq_of_lt (a := i') (by omega),
        Nat.mod_eq_of_lt (a := _ + 8 * (j - 16)) (by omega), Nat.mod_eq_of_lt (by omega)] at e2
      omega
  have six : Arch.x86.cArgs.length = 6 := rfl
  unfold xentryMem
  rw [six]
  have all : ∀ j ∈ List.range (n - 6), j < n - 6 := fun j hj => List.mem_range.mp hj
  generalize List.range (n - 6) = l at all
  induction l generalizing m with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [ih fun j' hj' => all j' (List.mem_cons_of_mem _ hj')]
    exact word j (all j (List.mem_cons_self ..)) _ _

/-! ## Where a state is no op of a check -/

/-- At op `0`, no check has begun. -/
theorem path_zero {s : MachEv.State W} (pc : s.m.pc = 0) {p c s0 s1 off} :
    PathAt prog s p c s0 s1 off :=
  ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩

/-- The ops whose fall-through a check speaks of. -/
def CheckOp : mach.MachOp → Prop
  | .Lea _ _ _ | .Load _ _ _ | .CmpRR _ _ | .Jcc _ _ | .Label _ | .GrowStack _ => True
  | _ => False

/-- Right after an op of no check. -/
theorem path_other {s : MachEv.State W} {k : Nat} {op : mach.MachOp} (pc : s.m.pc = k + 1)
    (hop : prog.opAt s.func k = some op) (hn : ¬ CheckOp op)
    {p c s0 s1 off offL lg lb fr fr'} (S : Shape prog s.func p c s0 s1 off offL lg lb fr fr') :
    PathAt prog s p c s0 s1 off := by
  have no : ∀ {j op'}, k = j → prog.opAt s.func j = some op' → CheckOp op' → False := by
    intro j op' e h hc
    subst e
    obtain rfl := Option.some.inj (hop.symm.trans h)
    exact hn hc
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact (no (j := p) (by omega) S.lea trivial).elim
  · exact (no (j := p + 1) (by omega) S.load trivial).elim
  · exact (no (j := p + 2) (by omega) S.cmp trivial).elim
  · rcases h with h | h | h
    · exact (no (j := p + 3) (by omega) S.jcc trivial).elim
    · exact (no (j := p + 4) (by omega) S.label trivial).elim
    · exact (no (j := c) (by omega) S.grow trivial).elim

/-- `SP + off` below SP, with no wrap. -/
theorem addr_neg {m : MState} {off : Std.I32} (h0 : off.val ≤ 0) (h1 : -(2 ^ 31 : Int) ≤ off.val)
    (h2 : 2 ^ 31 ≤ (m.regs 4).toNat) :
    ((m.addr 4 off).toNat : Int) = (m.regs 4).toNat + off.val := by
  have hv : (off.bv.signExtend 64).toInt = off.val :=
    BitVec.toInt_signExtend_of_le (by decide)
  have hc := BitVec.toInt_eq_toNat_cond (off.bv.signExtend 64)
  have hlt := (off.bv.signExtend 64).isLt
  have hxl := (m.regs 4).isLt
  unfold MState.addr
  rw [BitVec.toNat_add]
  split at hc <;> omega

/-- **A local step advances the check.** -/
theorem path_local {s : MachEv.State W} {ops : List mach.MachOp} {m' : MState}
    (hf : prog.funcs[s.func]? = some ops) (ctx : s.m.regs 15 = s.proc.ctxAddr)
    (sp : m'.regs 4 = s.m.regs 4) (L : lim { s with m := m' } = lim s)
    (P : ProbeInv prog tbl dep s) (big : 2 ^ 31 ≤ (s.m.regs 4).toNat) (st : MachStep ops s.m m')
    {p c s0 s1 off offL lg lb fr fr'} (S : Shape prog s.func p c s0 s1 off offL lg lb fr fr') :
    PathAt prog { s with m := m' } p c s0 s1 off := by
  have at' : ∀ {k : Nat} {op : mach.MachOp}, ops[k]? = some op → prog.opAt s.func k = some op := by
    intro k op h; simp [Prog.opAt, hf, h]
  have J := P.path S
  have ea : m'.addr 4 off = s.m.addr 4 off := by unfold MState.addr; rw [sp]
  have good : (s.m.pc = p + 4 ∨ s.m.pc = p + 5 ∨ s.m.pc = c + 1) →
      (lim ({ s with m := m' } : MachEv.State W)).toNat + prog.frameSize s.func + 8 ≤
        (m'.regs 4).toNat := by
    intro h; rw [L, sp]; exact J.good h
  -- the op at the pc is the check's op at `j` only when `j` is the pc
  have same : ∀ {op op' : mach.MachOp} {j : Nat}, ops[s.m.pc]? = some op → s.m.pc = j →
      prog.opAt s.func j = some op' → op = op' := by
    intro op op' j h e h'
    subst e
    exact Option.some.inj ((at' h).symm.trans h')
  -- landing on a label by a jump
  have jump : ∀ {l : Std.U32} {j : Nat}, LabelAt ops l j → m'.pc = j →
      (ops[s.m.pc]? = some (.Jmp l) ∨ ∃ d, ops[s.m.pc]? = some (.Jcc d l)) →
      PathAt prog { s with m := m' } p c s0 s1 off := by
    intro l j hl pc hj
    have lab : ∀ {k op}, m'.pc = k → prog.opAt s.func k = some op → op = .Label l := by
      intro k op e h
      rw [← e, pc, at' hl] at h
      exact (Option.some.inj h).symm
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := lab h S.load; cases this
    · have := lab h S.cmp; cases this
    · have := lab h S.jcc; cases this
    · rcases h with h | h | h
      · have e := lab h S.label
        injection e with e
        subst e
        have hk := S.sole s.m.pc (hj.imp at' fun ⟨d, h⟩ => ⟨d, at' h⟩)
        exact good (.inr (.inr hk))
      · have := lab h S.enter; cases this
      · have := lab h S.back; cases this
  -- falling through op `op`
  have fall : ∀ {op : mach.MachOp}, ops[s.m.pc]? = some op → m'.pc = s.m.pc + 1 →
      (∀ d b o, op = .Lea d b o → s.m.pc = p → m'.regs s0.val = s.m.addr 4 off) →
      (∀ d b o, op = .Load d b o → s.m.pc = p + 1 →
        m'.regs s0.val = s.m.addr 4 off ∧ m'.regs s1.val = lim s) →
      (∀ a b, op = .CmpRR a b → s.m.pc = p + 2 → m'.flags = some (s.m.addr 4 off, lim s)) →
      (∀ d l, op = .Jcc d l → s.m.pc = p + 3 →
        (lim s).toNat + prog.frameSize s.func + 8 ≤ (s.m.regs 4).toNat) →
      (∀ f, op ≠ .GrowStack f) → PathAt prog { s with m := m' } p c s0 s1 off := by
    intro op hop pc f1 f2 f3 f4 f5
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h' : m'.pc = p + 1 := h
      show m'.regs s0.val = m'.addr 4 off
      rw [ea]
      exact f1 _ _ _ (same hop (j := p) (by omega) S.lea) (by omega)
    · have h' : m'.pc = p + 2 := h
      show m'.regs s0.val = m'.addr 4 off ∧ m'.regs s1.val = _
      rw [ea, L]
      exact f2 _ _ _ (same hop (j := p + 1) (by omega) S.load) (by omega)
    · have h' : m'.pc = p + 3 := h
      show m'.flags = some (m'.addr 4 off, _)
      rw [ea, L]
      exact f3 _ _ (same hop (j := p + 2) (by omega) S.cmp) (by omega)
    · have h' : m'.pc = p + 4 ∨ m'.pc = p + 5 ∨ m'.pc = c + 1 := h
      rcases h' with h' | h' | h'
      · show (lim _).toNat + prog.frameSize s.func + 8 ≤ (m'.regs 4).toNat
        rw [L, sp]
        exact f4 _ _ (same hop (j := p + 3) (by omega) S.jcc) (by omega)
      · exact good (.inl (by omega))
      · exact absurd (same hop (j := c) (by omega) S.grow) (f5 _)
  -- the plain ops
  have plain : ∀ {op : mach.MachOp}, ops[s.m.pc]? = some op → m'.pc = s.m.pc + 1 →
      (∀ d b o, op ≠ .Lea d b o) → (∀ d b o, op ≠ .Load d b o) → (∀ a b, op ≠ .CmpRR a b) →
      (∀ d l, op ≠ .Jcc d l) → (∀ f, op ≠ .GrowStack f) →
      PathAt prog { s with m := m' } p c s0 s1 off := fun hop pc h1 h2 h3 h4 h5 =>
    fall hop pc (fun d b o e => absurd e (h1 d b o)) (fun d b o e => absurd e (h2 d b o))
      (fun a b e => absurd e (h3 a b)) (fun d l e => absurd e (h4 d l)) h5
  have load : ∀ {d b : Std.U8} {o : Std.I32}, ops[s.m.pc]? = some (.Load d b o) →
      m' = (s.m.load64 d.val b.val o).adv → PathAt prog { s with m := m' } p c s0 s1 off := by
    intro d b o hop e
    refine fall hop (by rw [e]; rfl) (by simp) (fun _ _ _ _ hp => ?_) (by simp) (by simp) (by simp)
    have h := same hop hp S.load
    injection h with h1 h2 h3
    subst h1 h2 h3
    subst e
    constructor
    · show Function.update s.m.regs d.val (s.m.mem.read64 (s.m.addr (15#u8 : Std.U8).val o)) s0.val = _
      rw [Function.update_of_ne S.s0.2]
      exact J.one hp
    · show Function.update s.m.regs d.val (s.m.mem.read64 (s.m.addr (15#u8 : Std.U8).val o)) d.val = _
      rw [Function.update_self]
      show s.m.mem.read64 (s.m.regs 15 + o.bv.signExtend 64) =
        s.m.mem.read64 (s.proc.ctxAddr + 16#64)
      have e16 : o.bv.signExtend 64 = 16#64 := by
        have hb : o.bv = 16#32 := BitVec.eq_of_toInt_eq (by
          have : o.bv.toInt = 16 := S.limit
          rw [this]; decide)
        rw [hb]; decide
      rw [e16, ctx]
  cases st
  case label hop => exact plain hop rfl (by simp) (by simp) (by simp) (by simp) (by simp)
  case lea d b o hop _ _ =>
    have hop' : ops[s.m.pc]? = some (.Lea d b o) := by assumption
    refine fall hop' rfl (fun _ _ _ _ hp => ?_) (by simp) (by simp) (by simp) (by simp)
    have h := same hop' hp S.lea
    injection h with h1 h2 h3
    subst h1 h2 h3
    exact Function.update_self _ _ _
  case load d b o _ _ _ => exact load (by assumption) rfl
  case loadF d b o _ _ _ => exact load (by assumption) rfl
  case cmpRR a b _ _ _ =>
    have hop' : ops[s.m.pc]? = some (.CmpRR a b) := by assumption
    refine fall hop' rfl (by simp) (by simp) (fun _ _ _ hp => ?_) (by simp) (by simp)
    have h := same hop' hp S.cmp
    injection h with h1 h2
    subst h1 h2
    obtain ⟨e1, e2⟩ := J.two hp
    show some (s.m.regs a.val, s.m.regs b.val) = _
    rw [e1, e2]
  case jccNot d l _ _ =>
    have hop' : ops[s.m.pc]? = some (.Jcc d l) := by assumption
    have hc : s.m.condition d = some false := by assumption
    refine fall hop' rfl (by simp) (by simp) (by simp) (fun _ _ _ hp => ?_) (by simp)
    have h := same hop' hp S.jcc
    injection h with h1 h2
    subst h1
    rw [MState.condition_of_flags _ _ (by simp) (J.three hp)] at hc
    have hc' : (s.m.addr 4 off).ult (lim s) = false := by simpa [cmpCond] using hc
    have ge : (lim s).toNat ≤ (s.m.addr 4 off).toNat := by
      simpa [BitVec.ult] using hc'
    have r := S.room
    have e := addr_neg (m := s.m) (off := off) (by omega) S.small big
    omega
  case jccTaken l j _ _ _ =>
    refine jump (l := l) (j := j) (by assumption) rfl (.inr ⟨_, by assumption⟩)
  case jmp l j _ _ => exact jump (l := l) (j := j) (by assumption) rfl (.inl (by assumption))
  case floatNeg =>
    exact plain (by assumption) (by simp only [MState.adv, MState.floatNeg]; split <;> rfl)
      (by simp) (by simp) (by simp) (by simp) (by simp)
  case shift =>
    exact plain (by assumption) (by simp only [MState.adv, MState.shift]; split <;> rfl)
      (by simp) (by simp) (by simp) (by simp) (by simp)
  case aluRR =>
    exact plain (by assumption) (by simp [MState.adv]) (by simp) (by simp) (by simp) (by simp)
      (by simp)
  case aluRI =>
    exact plain (by assumption) (by simp [MState.adv]) (by simp) (by simp) (by simp) (by simp)
      (by simp)
  all_goals
    exact plain (by assumption) rfl (by simp) (by simp) (by simp) (by simp) (by simp)

/-! ## The edges -/

/-- An op is one of a call that pushes a frame. -/
theorem hasCall_of_frame {s : MachEv.State W} (I : FrInv abiReal prog tbl dep s) {fr : MachFrame}
    (h : fr ∈ s.frames) : HasCall prog tbl fr.func := by
  obtain ⟨-, -, k, -, hk⟩ := I.calls fr h
  exact ⟨k, hk⟩

/-- **Every edge keeps the stack limit's facts** (x86-64), into a running state. -/
theorem ProbeInv.step {s s' : MachEv.State W} {tr : Trace} (st : RunStatic prog tbl dep)
    (ps : ProbeStatic prog tbl) (lf : LimFacts tbl) (I : FrInv abiReal prog tbl dep s)
    (x : XExtraSep abiReal prog s) (P : ProbeInv prog tbl dep s)
    (store : ∀ r b off, prog.opAt s.func s.m.pc = some (.Store r b off) → ∀ i < 8, ∀ j < 8,
      s.m.addr b.val off + BitVec.ofNat 64 i ≠ s.proc.ctxAddr + 16#64 + BitVec.ofNat 64 j)
    (noDiv : ∀ rem, prog.opAt s.func s.m.pc ≠ some (.DivRem rem))
    (h : MachEvStep Arch.x86 abiReal prog tbl runtime s tr s') (run' : s'.outcome = .running) :
    ProbeInv prog tbl dep s' := by
  have ap : CtxApart abiReal s := I.ctxOut
  have top := I.chain.top
  have ht := s.stackTop.isLt
  have hsp : (s.m.regs 4).toNat < 2 ^ 64 := (s.m.regs 4).isLt
  have ge : (s.m.regs 4).toNat ≤ entrySlot prog dep s := by
    unfold entrySlot; exact Nat.le_add_right _ _
  have w := P.window ps
  have spLo : s.stackLo.toNat + 8 ≤ (s.m.regs 4).toNat := by
    have w' := w
    unfold entrySlot at w'
    have w'' : s.stackLo.toNat + prog.frameSize s.func + 8 ≤
      (s.m.regs 4).toNat + if dep s.func s.m.pc then prog.frameSize s.func else 0 := w'
    split at w'' <;> omega
  have big4 : 2 ^ 31 ≤ (s.m.regs 4).toNat := by have := P.big; omega
  have sub8 : (s.m.regs 4 - BitVec.ofNat 64 8).toNat = (s.m.regs 4).toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  -- a state in the same activation, SP and limit kept, at an op after a non-check op
  have down : ∀ {t : MachEv.State W}, dep t.func t.m.pc = false →
      entrySlot prog dep t = (t.m.regs 4).toNat := fun h => entrySlot_down h
  -- entering a function at op `0`
  have enter0 : ∀ {t : MachEv.State W}, t.m.pc = 0 → t.stackLo = s.stackLo → lim t = lim s →
      (lim s).toNat ≤ (t.m.regs 4).toNat → ProbeInv prog tbl dep t := by
    intro t pc lo L hle
    have hd : dep t.func t.m.pc = false := by rw [pc]; exact st.depth.entry _
    exact ⟨by rw [lo]; exact P.big, by rw [lo, L]; exact P.floor, by rw [down hd, L]; exact hle,
      fun _ h => (by rw [hd] at h; cases h), fun _ => path_zero pc⟩
  -- a return to the caller of `fr`
  have pop : ∀ {t : MachEv.State W} {fr : MachFrame} {rest : List MachFrame}, s.frames = fr :: rest →
      dep s.func s.m.pc = false → t.func = fr.func → t.m.pc = fr.retOp → t.stackLo = s.stackLo →
      lim t = lim s → t.m.regs 4 = s.m.regs 4 + BitVec.ofNat 64 8 → ProbeInv prog tbl dep t := by
    intro t fr rest hfr hd fn pc lo L sp
    have hm : fr ∈ s.frames := by rw [hfr]; exact List.mem_cons_self ..
    obtain ⟨hd', -, k, hk, hc⟩ := I.calls fr hm
    have e := P.entry
    rw [down hd] at e
    have ea := entrySlot_down (prog := prog) hd
    have ea' : entrySlot prog dep s = (s.m.regs 4).toNat := ea
    have sp' : (t.m.regs 4).toNat = (s.m.regs 4).toNat + 8 := by
      rw [sp, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have ut : entrySlot prog dep t = (t.m.regs 4).toNat + prog.frameSize t.func :=
      entrySlot_up (by rw [fn, pc]; exact hd')
    refine ⟨by rw [lo]; exact P.big, by rw [lo, L]; exact P.floor, by rw [ut, L]; omega,
      fun _ _ => by rw [L]; omega, fun S => ?_⟩
    rcases hc with ⟨f, n, h, -⟩ | ⟨r, n, h⟩
    · exact path_other (pc.trans hk) (by rw [fn]; exact h) (by simp [CheckOp]) S
    · exact path_other (pc.trans hk) (by rw [fn]; exact h) (by simp [CheckOp]) S
  cases h with
  | localOp _ hops hstep _ =>
    rename_i ops m' _ _
    have hdep : dep s.func m'.pc = dep s.func s.m.pc := st.depth.step hops hstep
    have p4 : m'.regs 4 = s.m.regs 4 := st.pinned _ _ _ _ hops hstep 4 (by simp)
    have opAt : ∀ o, ops[s.m.pc]? = some o → prog.opAt s.func s.m.pc = some o := fun o ho => by
      simp [Prog.opAt, hops, ho]
    have L : lim ({ s with m := m' } : MachEv.State W) = lim s := by
      refine lim_congr rfl fun j hj => ?_
      show m'.mem _ = s.m.mem _
      rcases machStep_mem hstep with e | ⟨r, b, off, hop, e⟩ | ⟨rem, hop, -, -⟩
      · rw [e]
      · rw [e]
        by_contra hne
        obtain ⟨i, hi, e'⟩ := write64_changed hne
        exact store r b off (opAt _ hop) i hi j hj e'.symm
      · exact absurd (opAt _ hop) (noDiv rem)
    have ea : entrySlot prog dep ({ s with m := m' } : MachEv.State W) = entrySlot prog dep s := by
      show (m'.regs 4).toNat + (if dep s.func m'.pc then _ else _) = _
      rw [p4, hdep]; rfl
    refine ⟨P.big, by rw [L]; exact P.floor, by rw [L, ea]; exact P.entry, fun hc hd => ?_,
      fun S => path_local hops I.ctx p4 L P big4 hstep S⟩
    show (lim _).toNat + 8 ≤ (m'.regs 4).toNat
    rw [L, p4]
    exact P.up hc (by rw [← hdep]; exact hd)
  | rtCall _ hc _ sat =>
    rename_i c _ _
    have sat' := sat
    unfold RowSat at sat
    obtain ⟨res, -, tp, lo, -, -, -, -, ca, cr, -, wr, -, -, w₁, hold, -⟩ := sat
    cases hr : (tbl.row c).resumes with
    | next =>
      rw [hr] at res
      obtain ⟨pc, fn, fr, en, sp⟩ := res
      have sp' : s'.m.regs 4 = s.m.regs 4 := sp
      have hd : dep s'.func s'.m.pc = dep s.func s.m.pc := by rw [fn, pc, dep_callee st hc]
      have ea : entrySlot prog dep s' = entrySlot prog dep s := by
        show (s'.m.regs 4).toNat + (if dep s'.func s'.m.pc then prog.frameSize s'.func else 0) = _
        rw [hd, fn, sp']; rfl
      by_cases hg : c = .grow
      · subst hg
        rw [lf.growSem] at hold
        obtain ⟨-, -, frame, hop, h1, h2⟩ := hold
        have h1' : (lim s').toNat + (frame.val + 15) / 16 * 16 ≤ (lim s).toNat := h1
        have h2' : s.stackLo.toNat + 18560 ≤ (lim s').toNat := h2
        have e := P.entry
        refine ⟨by rw [lo]; exact P.big, by rw [lo]; exact h2', by rw [ea]; omega,
          fun hc' hd' => ?_, fun {p c' s0 s1 off offL lg lb fr0 fr'} S => ?_⟩
        · have := P.up (by rw [← fn]; exact hc') (by rw [← hd]; exact hd')
          rw [sp']; omega
        · rw [fn] at S
          have no : ∀ {j op'}, s.m.pc = j → prog.opAt s.func j = some op' → op' = .GrowStack frame := by
            intro j op' e h
            subst e
            exact (Option.some.inj (hop.symm.trans h)).symm
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have := no (j := p) (by omega) S.lea; cases this
          · have := no (j := p + 1) (by omega) S.load; cases this
          · have := no (j := p + 2) (by omega) S.cmp; cases this
          · rcases h with h | h | h
            · have := no (j := p + 3) (by omega) S.jcc; cases this
            · have := no (j := p + 4) (by omega) S.label; cases this
            · have e1 := no (j := c') (by omega) S.grow
              injection e1 with e1
              have g := S.grows
              rw [e1] at g
              -- before the frame is up the entry slot is SP
              have d0 : dep s.func s.m.pc = false := by
                have hb : dep s.func (c' + 1) = dep s.func c' :=
                  st.depth.next _ _ _ S.grow (by unfold DepthKeeping; simp)
                have h5 := (st.depth.enter _ _ _ S.enter).1
                have h4 : dep s.func (p + 5) = dep s.func (p + 4) :=
                  st.depth.next _ _ _ S.label (by unfold DepthKeeping; simp)
                cases hf : prog.funcs[s.func]? with
                | none => simp [Prog.opAt, hf] at hop
                | some ops =>
                  have lk : ∀ {k op}, prog.opAt s.func k = some op → ops[k]? = some op := by
                    intro k op h; simpa [Prog.opAt, hf] using h
                  have hj := st.depth.jmp _ _ _ _ _ hf (lk S.back) (lk S.label)
                  rw [show s.m.pc = c' by omega, ← hb, ← hj, ← h4]; exact h5
              have ed : entrySlot prog dep s = (s.m.regs 4).toNat := entrySlot_down d0
              have al := st.cs.frameAlign s.func
              have ne := st.up _ _ (st.depth.enter _ _ _ S.enter).2
              rw [fn, sp']
              omega
      · have L : lim s' = lim s := by
          rcases wr .stackLimit trivial (lf.other c hg) with h | ⟨-, h | h | ⟨i, h⟩⟩
          · exact h
          · cases h
          · cases h
          · cases h
        refine ⟨by rw [lo]; exact P.big, by rw [lo, L]; exact P.floor,
          by rw [ea, L]; exact P.entry, fun hc' hd' => ?_, fun S => ?_⟩
        · rw [L, sp']
          exact P.up (by rw [← fn]; exact hc') (by rw [← hd]; exact hd')
        · unfold AbiTable.calleeAt at hc
          split at hc
          · rename_i hop
            exact path_other pc (by rw [fn]; exact hop) (by simp [CheckOp]) S
          · cases hc; exact absurd rfl hg
          · rename_i hop
            exact path_other pc (by rw [fn]; exact hop) (by simp [CheckOp]) S
          · cases hc
    | poll =>
      rw [hr] at res
      obtain ⟨hpos, fn, fr, en, sp, -⟩ := res
      obtain ⟨rfl, n, hop⟩ := st.pollOnlyRecvWait _ _ _ hc hr
      have sp' : s'.m.regs 4 = s.m.regs 4 := sp
      have hd : dep s'.func s'.m.pc = dep s.func s.m.pc := by
        rcases hpos with pc | pc
        · rw [fn, pc, dep_callee st hc]
        · rw [fn, pc]
      have ea : entrySlot prog dep s' = entrySlot prog dep s := by
        show (s'.m.regs 4).toNat + (if dep s'.func s'.m.pc then prog.frameSize s'.func else 0) = _
        rw [hd, fn, sp']; rfl
      have hg : (.rt .RecvWait : Callee) ≠ .grow := by intro e; cases e
      have L : lim s' = lim s := by
        rcases wr .stackLimit trivial (lf.other _ hg) with h | ⟨-, h | h | ⟨i, h⟩⟩
        · exact h
        · cases h
        · cases h
        · cases h
      refine ⟨by rw [lo]; exact P.big, by rw [lo, L]; exact P.floor,
        by rw [ea, L]; exact P.entry, fun hc' hd' => ?_, fun {p c' s0 s1 off offL lg lb fr0 fr'} S => ?_⟩
      · rw [L, sp']
        exact P.up (by rw [← fn]; exact hc') (by rw [← hd]; exact hd')
      · rcases hpos with pc | pc
        · exact path_other pc (by rw [fn]; exact hop) (by simp [CheckOp]) S
        · rw [fn] at S
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
          · rw [pc] at h; rw [h, S.load] at hop; cases hop
          · rw [pc] at h; rw [h, S.cmp] at hop; cases hop
          · rw [pc] at h; rw [h, S.jcc] at hop; cases hop
          · rcases h with h | h | h
            · rw [pc] at h; rw [h, S.label] at hop; cases hop
            · rw [pc] at h; rw [h, S.enter] at hop; cases hop
            · rw [pc] at h; rw [h, S.back] at hop; cases hop
    | restart =>
      rw [hr] at res
      obtain ⟨pc, -, -, -, -, -, -, -, l1, l2⟩ := res
      have hd : dep s'.func s'.m.pc = false := by rw [pc]; exact st.depth.entry _
      have l1' : s'.stackLo.toNat + 18560 ≤ (lim s').toNat := l1
      have l2' : (lim s').toNat ≤ (s'.m.regs 4).toNat := l2
      exact ⟨by rw [lo]; exact P.big, l1', by rw [down hd]; exact l2',
        fun _ h => (by rw [hd] at h; cases h), fun _ => path_zero pc⟩
  | callFunc _ hop th _ room post =>
    rename_i f n m' _ _
    obtain ⟨sp, mem, regs, pc, -⟩ := post
    have sp' : m'.regs 4 = s.m.regs 4 - BitVec.ofNat 64 8 := sp
    have hu := P.up ⟨_, .inl ⟨_, _, hop, th⟩⟩ (st.depth.callFunc _ _ _ _ hop)
    refine enter0 pc rfl (lim_stack ap rfl (stack_word (b := s.m.regs 4 - BitVec.ofNat 64 8)
      (by omega) (by omega) mem)) ?_
    show _ ≤ (m'.regs 4).toNat
    rw [sp', sub8]; omega
  | callInd _ hop _ _ room post xp =>
    rename_i r n f m₁ m' _ _ _
    obtain ⟨sp, mem, regs, pc, -⟩ := post
    obtain ⟨hn, -, xr, xpc, xm, -⟩ := xp
    have r4 : m'.regs 4 = m₁.regs 4 :=
      xr 4 (fun hm => absurd (List.mem_of_mem_take hm) (by decide)) (fun _ => by decide +kernel)
        (fun _ => by decide +kernel)
    have sp' : m₁.regs 4 = s.m.regs 4 - BitVec.ofNat 64 8 := sp
    have hu := P.up ⟨_, .inr ⟨_, _, hop⟩⟩ (st.depth.callInd _ _ _ _ hop)
    refine enter0 (xpc.trans pc) rfl ?_ ?_
    · refine lim_congr rfl fun i hi => ?_
      show m'.mem _ = _
      rw [xm, lim_xentry ap x hn i hi]
      by_contra hne
      have h1 := stack_word (s := s) (b := s.m.regs 4 - BitVec.ofNat 64 8) (by omega) (by omega) mem
        _ hne
      have h2 := (lim_bytes ap i hi).2
      omega
    · show _ ≤ (m'.regs 4).toNat
      rw [r4, sp', sub8]; omega
  | ret _ hop hfr _ _ post =>
    obtain ⟨sp, regs, mem, pc, -⟩ := post
    exact pop hfr (st.depth.ret _ _ hop) rfl pc rfl
      (lim_congr rfl fun i _ => by show MState.mem _ _ = _; rw [mem]) sp
  | retTop => simp at run'
  | tailFunc _ hop _ _ post =>
    rename_i f m' _ _ _
    obtain ⟨regs, mem, pc, -⟩ := post
    have e := P.entry
    rw [down (st.depth.tailFunc _ _ _ hop)] at e
    refine enter0 pc rfl (lim_congr rfl fun i _ => by show m'.mem _ = _; rw [mem]) ?_
    show _ ≤ (m'.regs 4).toNat
    rw [regs 4 (by simp [Arch.x86])]; exact e
  | tailInd _ hop _ _ post xp =>
    rename_i r f m₁ m' _ _ _
    obtain ⟨regs, mem, pc, -⟩ := post
    obtain ⟨hn, -, xr, xpc, xm, -⟩ := xp
    have r4 : m'.regs 4 = m₁.regs 4 :=
      xr 4 (fun hm => absurd (List.mem_of_mem_take hm) (by decide)) (fun _ => by decide +kernel)
        (fun _ => by decide +kernel)
    have e := P.entry
    rw [down (st.depth.tailInd _ _ _ hop)] at e
    refine enter0 (xpc.trans pc) rfl (lim_congr rfl fun i hi => ?_) ?_
    · show m'.mem _ = _
      rw [xm, lim_xentry ap x hn i hi, mem]
    · show _ ≤ (m'.regs 4).toNat
      rw [r4, regs 4 (by simp [Arch.x86])]; exact e
  | xret _ hop _ hfr _ _ post =>
    obtain ⟨sp, regs, mem, pc, -⟩ := post
    have r4 : (s.m.set Arch.x86.retReg (ctxWord abiReal s (.xReg 0))).regs Arch.x86.spReg =
        s.m.regs 4 := by
      show Function.update s.m.regs 0 (ctxWord abiReal s (.xReg 0)) 4 = _
      exact Function.update_of_ne (by decide) _ _
    rw [r4] at sp
    exact pop hfr (st.depth.tailInd _ _ _ hop) rfl pc rfl
      (lim_congr rfl fun i _ => by show MState.mem _ _ = _; rw [mem]; rfl) sp
  | xretTop => simp at run'
  | callXret _ hop _ _ room post rpost =>
    rename_i r n m₁ m' _ _ _
    obtain ⟨sp, mem, regs, pc, -⟩ := post
    obtain ⟨sp2, regs2, mem2, pc2, -⟩ := rpost
    have hd := st.depth.callInd _ _ _ _ hop
    have hd1 : dep s.func (s.m.pc + 1) = dep s.func s.m.pc :=
      st.depth.next _ _ _ hop (by unfold DepthKeeping; simp)
    have r4 : m'.regs 4 = s.m.regs 4 := by
      have e : m'.regs Arch.x86.spReg = _ := sp2
      rw [show m'.regs 4 = m'.regs Arch.x86.spReg from rfl, e]
      show Function.update m₁.regs 0 (ctxWord abiReal s (.xReg 0)) 4 + BitVec.ofNat 64 8 = _
      rw [Function.update_of_ne (by decide)]
      show m₁.regs Arch.x86.spReg + _ = _
      rw [sp]; exact BitVec.sub_add_cancel _ _
    have L : lim ({ s with m := m' } : MachEv.State W) = lim s :=
      lim_stack ap rfl (stack_word (b := s.m.regs 4 - BitVec.ofNat 64 8) (by omega) (by omega)
        (mem2.trans mem))
    have ea : entrySlot prog dep ({ s with m := m' } : MachEv.State W) = entrySlot prog dep s := by
      show (m'.regs 4).toNat + (if dep s.func m'.pc then _ else _) = _
      rw [r4, pc2, hd1]; rfl
    refine ⟨P.big, by rw [L]; exact P.floor, by rw [L, ea]; exact P.entry, fun hc _ => ?_,
      fun S => path_other (s := { s with m := m' }) pc2 hop (by simp [CheckOp]) S⟩
    show (lim _).toNat + 8 ≤ (m'.regs 4).toNat
    rw [L, r4]; exact P.up hc hd
  | frameNop _ hop h0 =>
    exfalso
    have e := st.frameOp _ _ _ hop
    rcases hop with hop | hop
    · exact st.up _ _ (st.depth.enter _ _ _ hop).2 (by omega)
    · exact st.up _ _ (st.depth.exit _ _ _ hop).1 (by omega)
  | frameEnter _ hop _ room post =>
    rename_i frame m' _ _
    obtain ⟨sp, regs, -, -, mem, pc, -⟩ := post
    obtain ⟨d0, d1⟩ := st.depth.enter _ _ _ hop
    have e := st.frameOp _ _ _ (.inl hop)
    have room' : s.stackLo.toNat + frame.val ≤ (s.m.regs 4).toNat := room
    have hl := s.stackLo.isLt
    have esub : (s.m.regs 4 - BitVec.ofNat 64 frame.val).toNat =
        (s.m.regs 4).toNat - frame.val := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have sp' : (m'.regs 4).toNat = (s.m.regs 4).toNat - frame.val := by
      rw [show m'.regs 4 = s.m.regs 4 - BitVec.ofNat 64 frame.val from sp]; exact esub
    have ed : entrySlot prog dep s = (s.m.regs 4).toNat := entrySlot_down d0
    let t : MachEv.State W := { s with m := m', entered := true }
    have L : lim t = lim s := by
      refine lim_stack ap rfl fun p hp => ?_
      by_contra hc
      refine hp (mem p fun hlt => hc ?_)
      have hlt' : (p - (s.m.regs 4 - BitVec.ofNat 64 frame.val)).toNat < frame.val := hlt
      rw [BitVec.toNat_sub, esub] at hlt'
      have := p.isLt
      omega
    have ea : entrySlot prog dep t = entrySlot prog dep s := by
      rw [ed, entrySlot_up (show dep t.func t.m.pc = true by
        show dep s.func m'.pc = true; rw [pc]; exact d1)]
      show (m'.regs 4).toNat + prog.frameSize s.func = _
      omega
    refine ⟨P.big, by rw [L]; exact P.floor, by rw [L, ea]; exact P.entry, fun hc _ => ?_,
      fun S => path_other (s := t) pc hop (by simp [CheckOp]) S⟩
    obtain ⟨p, c, s0, s1, off, offL, lg, lb, fr', hq, S⟩ := ps.shape _ hc _ _ hop
    have g := (P.path S).good (.inr (.inl hq))
    show (lim t).toNat + 8 ≤ (m'.regs 4).toNat
    rw [L, sp']
    omega
  | frameExit _ hop _ post =>
    rename_i frame m' _ _
    obtain ⟨sp, -, -, regs, mem, pc, -⟩ := post
    obtain ⟨d0, d1⟩ := st.depth.exit _ _ _ hop
    have e := st.frameOp _ _ _ (.inr hop)
    have eu : entrySlot prog dep s = (s.m.regs 4).toNat + prog.frameSize s.func := entrySlot_up d0
    let t : MachEv.State W := { s with m := m' }
    have L : lim t = lim s := lim_congr rfl fun i _ => by show m'.mem _ = _; rw [mem]
    have hd : dep t.func t.m.pc = false := by show dep s.func m'.pc = false; rw [pc]; exact d1
    have sp' : (m'.regs 4).toNat = (s.m.regs 4).toNat + frame.val := by
      rw [show m'.regs 4 = s.m.regs 4 + BitVec.ofNat 64 frame.val from sp, BitVec.toNat_add,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := frame.val) (by omega), Nat.mod_eq_of_lt (by omega)]
    have en := P.entry
    refine ⟨P.big, by rw [L]; exact P.floor, ?_, fun _ h => (by rw [hd] at h; cases h),
      fun S => path_other (s := t) pc hop (by simp [CheckOp]) S⟩
    rw [down hd, L]
    show _ ≤ (m'.regs 4).toNat
    omega
  | trap => simp at run'
  | jumpTable _ hop hdense =>
    rw [noDense st hop] at hdense; cases hdense

/-- The boot state. -/
theorem ProbeInv.init {f : Nat} {s0 : MachEv.State W} (st : RunStatic prog tbl dep)
    (init : MachEv.Init Arch.x86 abiReal prog f s0) : ProbeInv prog tbl dep s0 := by
  obtain ⟨-, pc, -, -, -, -, -, -, -, big, -, -, -, l1, l2, -⟩ := init
  have hd : dep s0.func s0.m.pc = false := by rw [pc]; exact st.depth.entry _
  have l1' : s0.stackLo.toNat + 18560 ≤ (lim s0).toNat := l1
  have l2' : (lim s0).toNat ≤ (s0.m.regs 4).toNat := l2
  exact ⟨by omega, l1', by rw [entrySlot_down hd]; exact l2', fun _ h => (by rw [hd] at h; cases h),
    fun _ => path_zero pc⟩

end

end BeamcProofs.RouteB.Checker.RunProbe

/-!
## The instance's part of `CodeStatic` (K2, CUT-P-GUARD; x86-64)

`RunGuard.CodeStatic` is what `check_func_struct` accepts, but for three facts that are the native
x86-64 instance's (`instX86`): logic ops and shifts set the flags (`flagEnv_instX86`), `beamc_xret` is
no function entry (`ProgFits.xretNotEntry`, already there), and a function's own index is no reserved
thunk id (`thunkOf_none`), given that the program leaves those ids free.
-/

namespace BeamcProofs.Top.CutGuardInst

open BeamcProofs.Top

/-- `FlagStatic.env` at the instance. -/
theorem flagEnv_instX86 {st img out w addrs bootRet literals bifOfKey dataAddr} (g : Nat) :
    ((instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.consts g).logicFlags = true ∧
      ((instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.consts g).shiftFlags =
        true :=
  ⟨rfl, rfl⟩

/-- **A function's index is no reserved thunk id** (`StepStatic.tail`'s thunk clause), when the program
has at most `NativeThunk::FIRST_FUNC_ID` functions. -/
theorem thunkOf_none {n len : Nat} (h : n < len) (small : len ≤ 2 ^ 32 - 25) :
    reservedThunk n = none := by
  unfold reservedThunk
  repeat rw [if_neg (by omega)]

end BeamcProofs.Top.CutGuardInst

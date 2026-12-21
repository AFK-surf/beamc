/-
# F0 templates: `Moves` runs and finite `MachEv` runs

The linear checker (`mach_verify::linear`, `table.rs` `Pat::Moves`) executes each run of plain
data moves exactly on an abstract state. This file gives the concrete side of that execution:

* `Run`: a finite `MachEv` run with its concatenated trace;
* `Src` / `srcWord`: where a word came from at the start of a run (a register, a frame slot at
  an SP offset, a `ctx` x register at a `ctx` offset, an immediate; `none` when a store may have
  partly overwritten it);
* `movesSrc`: the backward reading of a run (`back` per op): the word in location `L` at the end
  is the word in `movesSrc arch ops L` at the start (`moves_run`);
* `MoveOk`: the moves of `table.rs`: `MovRR` / `MovRI` between GPRs, `Load` / `Store` on a frame
  slot (below the CSR / LR save area) or on a `ctx` x register, never writing a pinned register
  (SP, `ctx`, heap top, return-address register).

A store keeps `heapView` because the frame and the `ctx` words lie outside the young generation
(`MachEv.Separated`); the step from that to `heapView` is B3's `heapView_write_outside`, taken
here as the named premise `HeapViewWriteOutside` until it lands. Words outside the frame's slot
area and the `ctx` x registers are kept (`Untouched`).

**The named premises of the F0 template lemmas** (`Sim/F0/`), and the `simulates` (F0 row 21)
sub-obligation each goes to:

* `HeapViewWriteOutside` (here): B3's `MachEv.heapView_write_outside` (MachEv, G1);
* `FullReprFunctional`, `FullReprNotNonValue` (`Return.lean`): B3's `FullRepr.functional`,
  `FullRepr.not_nonValue` (`FullRepr`, G2 / P-REPR);
* `AbiOk` (here), and `ArchOk` (here, proved for x86-64 and AArch64): `AbiOk` holds of the
  `Abi` instance built from `beamc_core::abi`'s `ctx` offsets and class codes, which does not
  exist yet (the instantiation of MachEv, G1);
* `tail_mfa_top`'s `modAgree` (`Cert.WellFormed.modAtom`) and `builtin` (the lowered program's
  exports for an F0 builtin): the assembly of `simulates`, from the certificate and the
  `programExt` link; `f0` (`F0Builtin`): the certificate (`VERIFY-LINEAR-ROWS`,
  `SCOPE-VERIFY-F0-BUILTINS`) (the resolver runs a builtin before the exports, `RowSem.applyMfa`,
  as `R-RT-ApplyMfaPacked` states); `xretNe`
  (`beamc_xret` is not at address 0): the layout witness of the ISA hop (B2);
* `raise_top` ends for every trace the recorded words denote (`Abi.traceRepr` is opaque);
  progress needs one such trace: an `Abi` premise (`R-RT-Raise`), open for the assembly;
* the certificates `Cert.WellFormed` and each `*RowOk`: hand-written mirrors of
  `mach_verify::linear` (`VERIFY-LINEAR-ROWS`).
-/
import BeamcProofs.Sim.F0.Det
import BeamcProofs.Sim.MachToIsa.SpillReadWrite

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec MachEv

variable {W : Type}

/-- A finite **determined** `MachEv` run and its trace: each step is the only step from its
state (`Det`), so the run is the only way on from its start. Runtime calls and `FrameEnter` are
not determined; the template lemmas state them for every post-state, between runs. -/
inductive Run (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (runtime : Runtime W) :
    MachEv.State W → Trace → MachEv.State W → Prop where
  | refl (s : MachEv.State W) : Run arch abi prog tbl runtime s [] s
  | step {s tr s' tr' s''} : MachEvStep arch abi prog tbl runtime s tr s' →
      Det arch abi prog tbl runtime s tr s' →
      Run arch abi prog tbl runtime s' tr' s'' → Run arch abi prog tbl runtime s (tr ++ tr') s''

namespace Run

variable {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}

theorem trans {s tr s' tr' s''} (a : Run arch abi prog tbl runtime s tr s')
    (b : Run arch abi prog tbl runtime s' tr' s'') :
    Run arch abi prog tbl runtime s (tr ++ tr') s'' := by
  induction a with
  | refl => simpa using b
  | step e d _ ih => rw [List.append_assoc]; exact .step e d (ih b)

theorem single {s tr s'} (e : MachEvStep arch abi prog tbl runtime s tr s')
    (d : Det arch abi prog tbl runtime s tr s') :
    Run arch abi prog tbl runtime s tr s' := by
  simpa using Run.step e d (.refl s')

end Run

/-! ## Words that do not overlap -/

/-- The 8-byte words at `a` and `b` do not overlap (`a - b` is in `[8, 2^64 - 8]`). -/
def Apart8 (a b : BitVec 64) : Prop := 8 ≤ (a - b).toNat ∧ (a - b).toNat ≤ 2 ^ 64 - 8

theorem mem_write_byte_outside (m : Memory) (b w a : BitVec 64)
    (h : ∀ i < 8, a ≠ b + BitVec.ofNat 64 i) : (m.write64 b w) a = m a := by
  unfold Memory.write64
  have outside : ∀ i ∈ List.range 8, a ≠ b + BitVec.ofNat 64 i :=
    fun i hi => h i (List.mem_range.mp hi)
  clear h
  generalize List.range 8 = l at *
  induction l generalizing m with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun j hj => outside j (List.mem_cons_of_mem _ hj))]
    exact Function.update_of_ne (outside i (List.mem_cons_self ..)) _ m

theorem apart_byte (a b : BitVec 64) (h : Apart8 a b) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j := by
  intro he
  have ha : a = b + BitVec.ofNat 64 j - BitVec.ofNat 64 i := eq_sub_of_add_eq he
  have : a - b = BitVec.ofNat 64 j - BitVec.ofNat 64 i := by rw [ha]; abel
  unfold Apart8 at h
  rw [this, BitVec.toNat_sub] at h
  simp only [BitVec.toNat_ofNat] at h
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)] at h
  have : (2 ^ 64 - i + j) % 2 ^ 64 = if i ≤ j then j - i else 2 ^ 64 - i + j := by
    split
    · rw [show 2 ^ 64 - i + j = (j - i) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [this] at h
  split at h <;> omega

theorem read64_write64_apart (m : Memory) (a b w : BitVec 64) (h : Apart8 a b) :
    (m.write64 b w).read64 a = m.read64 a := by
  have keep (i : Nat) (hi : i < 8) :
      (m.write64 b w) (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i) :=
    mem_write_byte_outside m b w _ (fun j hj => apart_byte a b h i j hi hj)
  have k0 : (m.write64 b w) a = m a := by simpa using keep 0 (by decide)
  change (m.write64 b w) (a + BitVec.ofNat 64 7) ++ (m.write64 b w) (a + BitVec.ofNat 64 6) ++
    (m.write64 b w) (a + BitVec.ofNat 64 5) ++ (m.write64 b w) (a + BitVec.ofNat 64 4) ++
    (m.write64 b w) (a + BitVec.ofNat 64 3) ++ (m.write64 b w) (a + BitVec.ofNat 64 2) ++
    (m.write64 b w) (a + BitVec.ofNat 64 1) ++ (m.write64 b w) a =
    m (a + BitVec.ofNat 64 7) ++ m (a + BitVec.ofNat 64 6) ++ m (a + BitVec.ofNat 64 5) ++
    m (a + BitVec.ofNat 64 4) ++ m (a + BitVec.ofNat 64 3) ++ m (a + BitVec.ofNat 64 2) ++
    m (a + BitVec.ofNat 64 1) ++ m a
  rw [k0, keep 1 (by decide), keep 2 (by decide), keep 3 (by decide), keep 4 (by decide),
    keep 5 (by decide), keep 6 (by decide), keep 7 (by decide)]

/-- Two words that do not overlap as numbers (and do not wrap) do not overlap. -/
theorem apart_of_sep {a b : BitVec 64} (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) : Apart8 a b := by
  unfold Apart8
  rw [BitVec.toNat_sub]
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Two words at small offsets 8 apart from a common base do not overlap, wrapped or not. -/
theorem apart_offsets (base o o' : BitVec 64) (ho : o.toNat + 8 ≤ 2 ^ 62)
    (ho' : o'.toNat + 8 ≤ 2 ^ 62) (h : o.toNat + 8 ≤ o'.toNat ∨ o'.toNat + 8 ≤ o.toNat) :
    Apart8 (base + o) (base + o') := by
  have e : base + o - (base + o') = o - o' := by abel
  have := apart_of_sep (a := o) (b := o') h (by omega) (by omega)
  unfold Apart8 at this ⊢
  rw [e]
  exact this

/-- A word at a small offset from a base that does not wrap. -/
theorem toNat_add_small (base o : BitVec 64) (h : base.toNat + o.toNat < 2 ^ 64) :
    (base + o).toNat = base.toNat + o.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

/-! ## The heap view under stores (B3, named premise) -/

/-- **Named premise:** a store outside the young generation keeps the heap view. Proved as
`f0_hv` (`Sim/F0/HeapFacts.lean`, from `MachEv.heapView_write_outside`). -/
def HeapViewWriteOutside : Prop :=
  ∀ {W : Type} (arch : Arch) (prog : Prog) (s s' : MachEv.State W) (a w : BitVec 64),
    s'.m.mem = s.m.mem.write64 a w → s'.proc = s.proc →
    s'.m.regs arch.heapReg = s.m.regs arch.heapReg → a.toNat + 8 ≤ 2 ^ 64 →
    (a.toNat + 8 ≤ s.proc.youngLo.toNat ∨ (s.m.regs arch.heapReg).toNat ≤ a.toNat) →
    heapView arch prog s' = heapView arch prog s

theorem heapView_eq {arch : Arch} {prog : Prog} {s s' : MachEv.State W}
    (proc : s'.proc = s.proc) (heap : s'.m.regs arch.heapReg = s.m.regs arch.heapReg)
    (mem : s'.m.mem = s.m.mem) : heapView arch prog s' = heapView arch prog s := by
  simp only [heapView, proc, heap, mem]

/-! ## Facts about the ABI constants and the targets -/

/-- The `ctx` fields are distinct 8-byte words at small offsets (`beamc_core::abi`, locked by
`offset_of!` assertions). -/
structure AbiOk (abi : Abi) : Prop where
  apart : ∀ f g, f ≠ g → CtxReal abi f → CtxReal abi g →
    abi.ctxOff f + 8 ≤ abi.ctxOff g ∨ abi.ctxOff g + 8 ≤ abi.ctxOff f
  small : ∀ f, CtxReal abi f → abi.ctxOff f + 8 ≤ 2 ^ 31
  /-- Class word `0` means "no exception" (`EXC_NONE`). -/
  noClassZero : abi.excClassOf 0 = none

/-- The register facts the template lemmas use. -/
structure ArchOk (arch : Arch) : Prop where
  heap_sp : arch.heapReg ≠ arch.spReg
  heap_csr : arch.heapReg ∉ arch.csrs
  ret_sp : arch.retReg ≠ arch.spReg
  ret_csr : arch.retReg ∉ arch.csrs
  sp_csr : arch.spReg ∉ arch.csrs
  sp_ctx : arch.spReg ≠ arch.ctxReg
  ctx_csr : arch.ctxReg ∉ arch.csrs
  csr_nodup : arch.csrs.Nodup
  args_sp : arch.spReg ∉ arch.cArgs
  /-- `GrowStack` keeps the argument registers and the return-address register (R-GROW). -/
  args_grow : ∀ r ∈ arch.cArgs, r ∈ arch.growKeeps
  ra_grow : ∀ r, arch.raReg = some r → r ∈ arch.growKeeps
  /-- `GrowStack` runs at the entry SP. -/
  grow_align : arch.raPush % arch.callAlign .grow = 0 ∧ 16 % arch.callAlign .grow = 0
  /-- x86-64: the return address on the stack; AArch64: in the link register, saved in the top
  word of its frame. -/
  ra : (arch.raReg = none ∧ arch.lr = none ∧ arch.raPush = 8) ∨
    ∃ r slot, arch.raReg = some r ∧ arch.lr = some (r, slot) ∧ r ∉ arch.csrs ∧
      r ≠ arch.spReg ∧ r ≠ arch.heapReg ∧ r ≠ arch.retReg ∧ r ≠ arch.ctxReg ∧
      (∀ fr, slot fr = fr - 8) ∧ arch.raPush = 0
  /-- A tail jump (`TailPost`) keeps SP, `ctx`, the heap top, the return-address register and the
  argument registers: none is a veneer scratch register (`havoc`). -/
  havoc_keep : arch.spReg ∉ arch.havoc ∧ arch.ctxReg ∉ arch.havoc ∧ arch.heapReg ∉ arch.havoc
  args_havoc : ∀ r ∈ arch.cArgs, r ∉ arch.havoc
  ra_havoc : ∀ r, arch.raReg = some r → r ∉ arch.havoc
  /-- The argument registers are neither callee-saved nor the return-address register. -/
  args_csr : ∀ r ∈ arch.cArgs, r ∉ arch.csrs
  args_ra : ∀ r ∈ arch.cArgs, ∀ x, arch.raReg = some x → r ≠ x

theorem ArchOk.raPush_le {arch : Arch} (h : ArchOk arch) : arch.raPush ≤ 8 := by
  rcases h.ra with ⟨-, -, h⟩ | ⟨_, _, -, -, -, -, -, -, -, -, h⟩ <;> omega

theorem archOk_x86 : ArchOk Arch.x86 where
  heap_sp := by decide
  heap_csr := by decide
  ret_sp := by decide
  ret_csr := by decide
  sp_csr := by decide
  sp_ctx := by decide
  ctx_csr := by decide
  csr_nodup := by decide
  args_sp := by decide
  args_grow := by decide
  ra_grow := by intro r h; cases h
  grow_align := by decide
  ra := .inl ⟨rfl, rfl, rfl⟩
  havoc_keep := by decide
  args_havoc := by decide
  ra_havoc := by intro r h; cases h
  args_csr := by decide
  args_ra := by intro r _ x h; cases h

theorem archOk_a64 : ArchOk Arch.a64 where
  heap_sp := by decide
  heap_csr := by decide
  ret_sp := by decide
  ret_csr := by decide
  sp_csr := by decide
  sp_ctx := by decide
  ctx_csr := by decide
  csr_nodup := by decide
  args_sp := by decide
  args_grow := by decide
  ra_grow := by intro r h; cases h; decide
  grow_align := by decide
  ra := .inr ⟨30, fun frame => frame - 8, rfl, rfl, by decide, by decide, by decide, by decide,
    by decide, fun _ => rfl, rfl⟩
  havoc_keep := by decide
  args_havoc := by decide
  ra_havoc := by intro r h; cases h; decide
  args_csr := by decide
  args_ra := by
    intro r hr x h
    cases h
    have key : ∀ r ∈ Arch.a64.cArgs, r ≠ 30 := by decide
    exact key r hr

/-! ## Sources -/

/-- The registers a `Moves` run never writes: SP, `ctx`, the heap top and the return-address
register. -/
def pinned (arch : Arch) : List Nat :=
  [arch.spReg, arch.ctxReg, arch.heapReg] ++ arch.raReg.toList

/-- Where a word came from at the start of a run. -/
inductive Src where
  | reg (r : Nat)
  | slot (off : BitVec 64)
  | ctxw (off : BitVec 64)
  | imm (w : BitVec 64)
  /-- Unknown: a store partly overwrote it. -/
  | none
  deriving DecidableEq

/-- The word of a source in a machine state: `slot` is relative to SP, `ctxw` to `ctx`. -/
def srcWord (arch : Arch) (m : MState) : Src → BitVec 64
  | .reg r => m.regs r
  | .slot off => m.mem.read64 (m.regs arch.spReg + off)
  | .ctxw off => m.mem.read64 (m.regs arch.ctxReg + off)
  | .imm w => w
  | .none => 0

/-- Two offsets whose words do not overlap. -/
def apart (o o' : BitVec 64) : Bool := decide (o.toNat + 8 ≤ o'.toNat ∨ o'.toNat + 8 ≤ o.toNat)

/-- One move read backwards: the source, before the op, of location `L` after it. -/
def back (arch : Arch) : mach.MachOp → Src → Src
  | .MovRR d s, .reg r => if d.val = r then .reg s.val else .reg r
  | .MovRI d imm, .reg r => if d.val = r then .imm imm.bv else .reg r
  | .Load d b off, .reg r =>
    if d.val = r then
      (if b.val = arch.spReg then .slot (off.bv.signExtend 64) else .ctxw (off.bv.signExtend 64))
    else .reg r
  | .Store r b off, .slot o =>
    if b.val = arch.spReg then
      (if o = off.bv.signExtend 64 then .reg r.val
       else if apart o (off.bv.signExtend 64) then .slot o else .none)
    else .slot o
  | .Store r b off, .ctxw o =>
    if b.val = arch.spReg then .ctxw o
    else
      (if o = off.bv.signExtend 64 then .reg r.val
       else if apart o (off.bv.signExtend 64) then .ctxw o else .none)
  | _, l => l

/-- A run read backwards. -/
def movesSrc (arch : Arch) (ops : List mach.MachOp) (l : Src) : Src := ops.foldr (back arch) l

/-- A source a certified location or a covered move can name. -/
def SrcOk (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) : Src → Prop
  | .slot o => SlotIn arch prog g o
  | .ctxw o => XOff abi o
  | _ => True

/-- The moves `moves_run` covers. -/
def MoveOk (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) : mach.MachOp → Prop
  | .MovRR d s => IsGpr d ∧ IsGpr s ∧ d.val ∉ pinned arch
  | .MovRI d _ => IsGpr d ∧ d.val ∉ pinned arch
  | .Load d b off => IsGpr d ∧ IsGpr b ∧ d.val ∉ pinned arch ∧ AddrOk arch abi prog g b off
  | .Store r b off => IsGpr r ∧ IsGpr b ∧ AddrOk arch abi prog g b off
  | _ => False

/-- The machine effect of a covered move. -/
def moveEff : mach.MachOp → MState → MState
  | .MovRR d s, m => (m.set d.val (m.regs s.val)).adv
  | .MovRI d imm, m => (m.set d.val imm.bv).adv
  | .Load d b off, m => (m.load64 d.val b.val off).adv
  | .Store r b off, m => (m.store64 r.val b.val off).adv
  | _, m => m

theorem moveEff_step {arch : Arch} {abi : Abi} {prog : Prog} {g : Nat} {ops : List mach.MachOp}
    {m : MState} {op : mach.MachOp} (ok : MoveOk arch abi prog g op) (at_ : ops[m.pc]? = some op) :
    MachStep ops m (moveEff op m) := by
  cases op <;> simp only [MoveOk] at ok
  case MovRR d s => exact .movRR at_ ok.1 ok.2.1
  case MovRI d imm => exact .movRI at_ ok.1
  case Load d b off => exact .load at_ ok.1 ok.2.1
  case Store r b off => exact .store at_ ok.1 ok.2.1

/-! ## The run -/

/-- The `ctx` word of field `f` (as `ctxWord` reads it). -/
def ctxA (abi : Abi) (s : MachEv.State W) (f : CtxField) : BitVec 64 :=
  s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)

/-- What a run of moves relies on, and keeps: `ctx` in its register, the frame inside the
mapped stack, and the separation of the young generation (bounded by `lim`, the `heap_limit` at
the start) from the stack and the `ctx` words. Every clause reads only what moves keep. -/
structure MoveEnv (arch : Arch) (abi : Abi) (prog : Prog) (s : MachEv.State W) (lim : Nat) :
    Prop where
  ctx : s.m.regs arch.ctxReg = s.proc.ctxAddr
  lo : s.stackLo.toNat ≤ (s.m.regs arch.spReg).toNat
  room : (s.m.regs arch.spReg).toNat + prog.frameSize s.func ≤ s.stackTop.toNat
  heap : (s.m.regs arch.heapReg).toNat ≤ lim
  stackYoung : s.stackTop.toNat ≤ s.proc.youngLo.toNat ∨ lim ≤ s.stackLo.toNat
  ctxw : ∀ f, CtxReal abi f → (ctxA abi s f).toNat + 8 ≤ 2 ^ 64 ∧
    ((ctxA abi s f).toNat + 8 ≤ s.proc.youngLo.toNat ∨ lim ≤ (ctxA abi s f).toNat) ∧
    ((ctxA abi s f).toNat + 8 ≤ s.stackLo.toNat ∨ s.stackTop.toNat ≤ (ctxA abi s f).toNat)
  /-- The frame is set up (or there is none): a slot store lands in it. -/
  ent : s.entered = true ∨ prog.frameSize s.func = 0

/-- A word no covered store touches: outside the frame's slot area and apart from every `ctx`
x register. -/
def Untouched (arch : Arch) (abi : Abi) (prog : Prog) (s : MachEv.State W) (a : BitVec 64) :
    Prop :=
  a.toNat + 8 ≤ 2 ^ 64 ∧
  (a.toNat + 8 ≤ (s.m.regs arch.spReg).toNat ∨
    (s.m.regs arch.spReg).toNat + (prog.frameSize s.func - saveBytes arch prog s.func) ≤ a.toNat) ∧
  ∀ i, i < abi.xRegs → a.toNat + 8 ≤ (ctxA abi s (.xReg i)).toNat ∨
    (ctxA abi s (.xReg i)).toNat + 8 ≤ a.toNat

theorem MoveEnv.with {arch : Arch} {abi : Abi} {prog : Prog} {s : MachEv.State W} {lim : Nat}
    (env : MoveEnv arch abi prog s lim) {m : MState}
    (sp : m.regs arch.spReg = s.m.regs arch.spReg) (ctx : m.regs arch.ctxReg = s.m.regs arch.ctxReg)
    (heap : m.regs arch.heapReg = s.m.regs arch.heapReg) :
    MoveEnv arch abi prog { s with m := m } lim where
  ctx := by show m.regs _ = _; rw [ctx]; exact env.ctx
  lo := by show _ ≤ (m.regs _).toNat; rw [sp]; exact env.lo
  room := by show (m.regs _).toNat + _ ≤ _; rw [sp]; exact env.room
  heap := by show (m.regs _).toNat ≤ _; rw [heap]; exact env.heap
  stackYoung := env.stackYoung
  ctxw := env.ctxw
  ent := env.ent

/-- An x-register offset as the `ctx` word it names. -/
theorem xoff_word {abi : Abi} (abiOk : AbiOk abi) {o : BitVec 64} {i : Nat}
    (h : o.toNat = abi.ctxOff (.xReg i)) : o = BitVec.ofNat 64 (abi.ctxOff (.xReg i)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt o.isLt]

/-- A frame slot's word, as a number. -/
theorem slot_toNat {arch : Arch} {prog : Prog} {g : Nat} {sp o : BitVec 64}
    (slot : SlotIn arch prog g o) (room : sp.toNat + prog.frameSize g < 2 ^ 64) :
    (sp + o).toNat = sp.toNat + o.toNat :=
  toNat_add_small sp o (by unfold SlotIn at slot; omega)

/-- One covered move. -/
theorem moveEff_spec {arch : Arch} {abi : Abi} {prog : Prog} {s : MachEv.State W} {lim : Nat}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside)
    (env : MoveEnv arch abi prog s lim) {op : mach.MachOp} (ok : MoveOk arch abi prog s.func op) :
    let m' := moveEff op s.m
    m'.pc = s.m.pc + 1 ∧ m'.env = s.m.env ∧
    (∀ r ∈ pinned arch, m'.regs r = s.m.regs r) ∧
    heapView arch prog { s with m := m' } = heapView arch prog s ∧
    (∀ a, Untouched arch abi prog s a → m'.mem.read64 a = s.m.mem.read64 a) ∧
    ∀ l, SrcOk arch abi prog s.func l → back arch op l ≠ .none →
      srcWord arch m' l = srcWord arch s.m (back arch op l) := by
  intro m'
  have spP : arch.spReg ∈ pinned arch := by simp [pinned]
  have ctxP : arch.ctxReg ∈ pinned arch := by simp [pinned]
  have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
  have stackLt : s.stackTop.toNat < 2 ^ 64 := s.stackTop.isLt
  -- Register moves.
  have regMove : ∀ (d : Std.U8) (v : BitVec 64), d.val ∉ pinned arch →
      m' = (s.m.set d.val v).adv →
      (∀ r ∈ pinned arch, m'.regs r = s.m.regs r) ∧ m'.mem = s.m.mem ∧
      ∀ l, (∀ r, l ≠ .reg r) → srcWord arch m' l = srcWord arch s.m l := by
    intro d v notPinned hm
    have keep : ∀ r ∈ pinned arch, m'.regs r = s.m.regs r := by
      intro r hr
      have : r ≠ d.val := fun h => notPinned (h ▸ hr)
      rw [hm]; simp [MState.set, MState.adv, Function.update_of_ne this]
    refine ⟨keep, by rw [hm]; rfl, ?_⟩
    intro l notReg
    cases l with
    | reg r => exact absurd rfl (notReg r)
    | slot o => simp only [srcWord, keep _ spP]; rw [hm]; rfl
    | ctxw o => simp only [srcWord, keep _ ctxP]; rw [hm]; rfl
    | imm w => rfl
    | none => rfl
  have regWord : ∀ (d : Std.U8) (v : BitVec 64) (r : Nat), m' = (s.m.set d.val v).adv →
      m'.regs r = if d.val = r then v else s.m.regs r := by
    intro d v r hm
    rw [hm]
    by_cases h : d.val = r
    · subst h; simp [MState.set, MState.adv]
    · simp [MState.set, MState.adv, h, Function.update_of_ne (Ne.symm h)]
  cases op <;> simp only [MoveOk] at ok
  case MovRR d s' =>
    obtain ⟨keep, mem, other⟩ := regMove d (s.m.regs s'.val) ok.2.2 rfl
    refine ⟨rfl, rfl, keep, heapView_eq rfl (keep _ heapP) mem, fun a _ => by rw [mem], ?_⟩
    intro l lok _
    cases l with
    | reg r =>
      rw [srcWord, regWord d _ r rfl]
      by_cases h : d.val = r <;> simp [back, h, srcWord]
    | slot o => exact other _ (by simp)
    | ctxw o => exact other _ (by simp)
    | imm w => rfl
    | none => rfl
  case MovRI d imm =>
    obtain ⟨keep, mem, other⟩ := regMove d imm.bv ok.2 rfl
    refine ⟨rfl, rfl, keep, heapView_eq rfl (keep _ heapP) mem, fun a _ => by rw [mem], ?_⟩
    intro l lok _
    cases l with
    | reg r =>
      rw [srcWord, regWord d _ r rfl]
      by_cases h : d.val = r <;> simp [back, h, srcWord]
    | slot o => exact other _ (by simp)
    | ctxw o => exact other _ (by simp)
    | imm w => rfl
    | none => rfl
  case Load d b off =>
    obtain ⟨_, _, notPinned, addr⟩ := ok
    obtain ⟨keep, mem, other⟩ :=
      regMove d (s.m.mem.read64 (s.m.addr b.val off)) notPinned rfl
    refine ⟨rfl, rfl, keep, heapView_eq rfl (keep _ heapP) mem, fun a _ => by rw [mem], ?_⟩
    intro l lok _
    cases l with
    | reg r =>
      rw [srcWord, regWord d _ r rfl]
      by_cases h : d.val = r
      · rcases addr with ⟨hb, slot⟩ | ⟨hb, x⟩
        · simp [back, h, hb, srcWord, MState.addr]
        · have : b.val ≠ arch.spReg := by rw [hb]; exact Ne.symm archOk.sp_ctx
          simp [back, h, hb, this, srcWord, MState.addr, Ne.symm archOk.sp_ctx]
      · simp [back, h, srcWord]
    | slot o => exact other _ (by simp)
    | ctxw o => exact other _ (by simp)
    | imm w => rfl
    | none => rfl
  case Store r b off =>
    obtain ⟨_, _, addr⟩ := ok
    have regsEq : m'.regs = s.m.regs := rfl
    have memEq : m'.mem = s.m.mem.write64 (s.m.addr b.val off) (s.m.regs r.val) := rfl
    have spLt : (s.m.regs arch.spReg).toNat + prog.frameSize s.func < 2 ^ 64 := by
      have := env.room; omega
    -- Where the store writes, as a number.
    have target : (s.m.addr b.val off).toNat + 8 ≤ 2 ^ 64 ∧
        ((s.m.addr b.val off).toNat + 8 ≤ s.proc.youngLo.toNat ∨
          (s.m.regs arch.heapReg).toNat ≤ (s.m.addr b.val off).toNat) := by
      rcases addr with ⟨hb, slot⟩ | ⟨hb, i, hi, ho⟩
      · have e : s.m.addr b.val off = s.m.regs arch.spReg + off.bv.signExtend 64 := by
          simp [MState.addr, hb]
        rw [e, slot_toNat slot spLt]
        have := env.room; have := env.lo; have := env.heap; unfold SlotIn at slot
        rcases env.stackYoung with h | h
        · exact ⟨by omega, .inl (by omega)⟩
        · exact ⟨by omega, .inr (by omega)⟩
      · have e : s.m.addr b.val off = ctxA abi s (.xReg i) := by
          simp only [MState.addr, hb, env.ctx, ctxA]; rw [xoff_word abiOk ho]
        rw [e]
        obtain ⟨fits, young, -⟩ := env.ctxw (.xReg i) hi
        have := env.heap
        rcases young with h | h
        · exact ⟨fits, .inl h⟩
        · exact ⟨fits, .inr (by omega)⟩
    refine ⟨rfl, rfl, fun _ _ => by rw [regsEq], ?_, ?_, ?_⟩
    · exact hv arch prog s { s with m := m' } _ _ memEq rfl (by rw [show m'.regs = _ from regsEq])
        target.1 target.2
    · intro a ⟨fits, frame, xs⟩
      rw [memEq]
      apply read64_write64_apart
      apply apart_of_sep _ fits target.1
      rcases addr with ⟨hb, slot⟩ | ⟨hb, i, hi, ho⟩
      · have e : s.m.addr b.val off = s.m.regs arch.spReg + off.bv.signExtend 64 := by
          simp [MState.addr, hb]
        rw [e, slot_toNat slot spLt]
        unfold SlotIn at slot
        omega
      · have e : s.m.addr b.val off = ctxA abi s (.xReg i) := by
          simp only [MState.addr, hb, env.ctx, ctxA]; rw [xoff_word abiOk ho]
        rw [e]
        exact xs i hi
    · intro l lok notNone
      rcases addr with ⟨hb, slot⟩ | ⟨hb, i, hi, ho⟩
      · -- A frame-slot store.
        have e : s.m.addr b.val off = s.m.regs arch.spReg + off.bv.signExtend 64 := by
          simp [MState.addr, hb]
        cases l with
        | reg r' => simp [srcWord, back, regsEq]
        | imm w => rfl
        | none => rfl
        | slot o =>
          by_cases same : o = off.bv.signExtend 64
          · subst same
            simp only [back, hb, if_true, srcWord, regsEq, memEq, e, MState.addr]
            exact Memory.read64_write64_same _ _ _
          · by_cases ap : apart o (off.bv.signExtend 64) = true
            · simp only [back, hb, if_true, same, if_false, ap, srcWord, regsEq, memEq, e, MState.addr]
              apply read64_write64_apart
              apply apart_offsets
              · unfold SrcOk SlotIn at lok; omega
              · unfold SlotIn at slot; omega
              · simpa [apart] using ap
            · exact absurd (by simp [back, hb, same, ap]) notNone
        | ctxw o =>
          obtain ⟨i, hi, ho⟩ := lok
          simp only [back, hb, if_true, srcWord, regsEq, memEq, e, MState.addr]
          apply read64_write64_apart
          have ea : s.m.regs arch.ctxReg + o = ctxA abi s (.xReg i) := by
            rw [env.ctx, xoff_word abiOk ho]; rfl
          rw [ea]
          obtain ⟨fits, -, outside⟩ := env.ctxw (.xReg i) hi
          apply apart_of_sep _ fits
          all_goals
            rw [slot_toNat slot spLt]
            have := env.room; have := env.lo; unfold SlotIn at slot
            omega
      · -- A `ctx` x-register store.
        have hbsp : b.val ≠ arch.spReg := by rw [hb]; exact Ne.symm archOk.sp_ctx
        have hcs : arch.ctxReg ≠ arch.spReg := Ne.symm archOk.sp_ctx
        have e : s.m.addr b.val off = s.m.regs arch.ctxReg + off.bv.signExtend 64 := by
          simp [MState.addr, hb]
        cases l with
        | reg r' => simp [srcWord, back, regsEq]
        | imm w => rfl
        | none => rfl
        | slot o =>
          simp only [back, hbsp, if_false, srcWord, regsEq, memEq, e, MState.addr, hb, hcs]
          apply read64_write64_apart
          have ea : s.m.regs arch.ctxReg + off.bv.signExtend 64 = ctxA abi s (.xReg i) := by
            rw [env.ctx, xoff_word abiOk ho]; rfl
          rw [ea]
          obtain ⟨fits, -, outside⟩ := env.ctxw (.xReg i) hi
          apply apart_of_sep _ _ fits
          all_goals
            rw [slot_toNat lok spLt]
            have := env.room; have := env.lo; unfold SrcOk SlotIn at lok
            omega
        | ctxw o =>
          by_cases same : o = off.bv.signExtend 64
          · subst same
            simp only [back, hbsp, if_false, if_true, srcWord, regsEq, memEq, e, MState.addr, hb, hcs]
            exact Memory.read64_write64_same _ _ _
          · by_cases ap : apart o (off.bv.signExtend 64) = true
            · simp only [back, hbsp, if_false, same, ap, if_true, srcWord, regsEq, memEq, e, MState.addr, hb, hcs]
              apply read64_write64_apart
              apply apart_offsets
              · obtain ⟨j, hjx, hj⟩ := lok; have := abiOk.small (.xReg j) hjx; omega
              · have := abiOk.small (.xReg i) hi; omega
              · simpa [apart] using ap
            · exact absurd (by simp [back, hbsp, same, ap]) notNone

/-- A covered move maps a certified source to a certified source. -/
theorem back_ok {arch : Arch} {abi : Abi} {prog : Prog} {g : Nat} (archOk : ArchOk arch)
    {op : mach.MachOp} (ok : MoveOk arch abi prog g op) {l : Src} (lok : SrcOk arch abi prog g l) :
    SrcOk arch abi prog g (back arch op l) := by
  cases op <;> simp only [MoveOk] at ok
  case MovRR d s' =>
    cases l <;> simp only [back] <;> (try split) <;> first | exact lok | trivial
  case MovRI d imm =>
    cases l <;> simp only [back] <;> (try split) <;> first | exact lok | trivial
  case Load d b off =>
    obtain ⟨_, _, _, addr⟩ := ok
    cases l <;> simp only [back] <;> first | exact lok | skip
    split
    · rcases addr with ⟨hb, slot⟩ | ⟨hb, x⟩
      · simp only [hb, if_true]; exact slot
      · have : b.val ≠ arch.spReg := by rw [hb]; exact Ne.symm archOk.sp_ctx
        simp only [this, if_false]; exact x
    · trivial
  case Store r b off =>
    cases l <;> simp only [back] <;> first | exact lok | skip
    · split
      · split
        · trivial
        · split
          · exact lok
          · trivial
      · exact lok
    · split
      · exact lok
      · split
        · trivial
        · split
          · exact lok
          · trivial

theorem movesSrc_none (arch : Arch) : ∀ (ops : List mach.MachOp), movesSrc arch ops .none = .none
  | [] => rfl
  | op :: rest => by
    show back arch op (movesSrc arch rest .none) = .none
    rw [movesSrc_none arch rest]; cases op <;> rfl

theorem movesSrc_ok {arch : Arch} {abi : Abi} {prog : Prog} {g : Nat} (archOk : ArchOk arch) :
    ∀ {moves : List mach.MachOp}, (∀ op ∈ moves, MoveOk arch abi prog g op) →
      ∀ {l : Src}, SrcOk arch abi prog g l → SrcOk arch abi prog g (movesSrc arch moves l)
  | [], _, _, lok => lok
  | op :: rest, ok, _, lok =>
    back_ok archOk (ok op (List.mem_cons_self ..))
      (movesSrc_ok archOk (fun o h => ok o (List.mem_cons_of_mem _ h)) lok)

/-- A `ctx` word other than the x registers is untouched by the moves. -/
theorem untouched_ctx {arch : Arch} {abi : Abi} {prog : Prog} {s : MachEv.State W} {lim : Nat}
    (abiOk : AbiOk abi) (env : MoveEnv arch abi prog s lim) {f : CtxField}
    (notX : ∀ i, f ≠ .xReg i) : Untouched arch abi prog s (ctxA abi s f) := by
  obtain ⟨fits, -, outside⟩ := env.ctxw f (ctxReal_of_notX notX)
  have lo := env.lo
  have room := env.room
  refine ⟨fits, ?_, fun i hi => ?_⟩
  · omega
  · have ap := abiOk.apart f (.xReg i) (notX i) (ctxReal_of_notX notX) hi
    have small1 := abiOk.small f (ctxReal_of_notX notX)
    have small2 := abiOk.small (.xReg i) hi
    have c := s.proc.ctxAddr.isLt
    obtain ⟨fits2, -, -⟩ := env.ctxw (.xReg i) hi
    simp only [ctxA, BitVec.toNat_add, BitVec.toNat_ofNat] at fits fits2 ⊢
    rw [Nat.mod_eq_of_lt (show abi.ctxOff f < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show abi.ctxOff (.xReg i) < 2 ^ 64 by omega)] at *
    omega

/-- Two `ctx` words at offsets 8 apart (both below `2 ^ 31`) from one base, each not wrapping as a
word, are apart as numbers, whether or not the base addition wraps. -/
private theorem ctx_apart {c : BitVec 64} {o o' : Nat} (ho : o + 8 ≤ 2 ^ 31) (ho' : o' + 8 ≤ 2 ^ 31)
    (h : o + 8 ≤ o' ∨ o' + 8 ≤ o)
    (nw : (c + BitVec.ofNat 64 o).toNat + 8 ≤ 2 ^ 64)
    (nw' : (c + BitVec.ofNat 64 o').toNat + 8 ≤ 2 ^ 64) :
    (c + BitVec.ofNat 64 o).toNat + 8 ≤ (c + BitVec.ofNat 64 o').toNat ∨
      (c + BitVec.ofNat 64 o').toNat + 8 ≤ (c + BitVec.ofNat 64 o).toNat := by
  have hc := c.isLt
  have key : ∀ q : Nat, q + 8 ≤ 2 ^ 31 → (c + BitVec.ofNat 64 q).toNat =
      if c.toNat + q < 2 ^ 64 then c.toNat + q else c.toNat + q - 2 ^ 64 := by
    intro q hq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := q) (by omega)]
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [key o ho] at nw ⊢
  rw [key o' ho'] at nw' ⊢
  split_ifs at nw nw' ⊢ <;> omega

/-- **A covered store writes a writable word**: a `MoveOk` `Store` (frame slot off SP or `ctx` x
register) satisfies `WordKeeps`, under the run's `MoveEnv` and the state's `Separated` /
`OffSeparated`. -/
theorem moveOk_store_wordKeeps {arch : Arch} {abi : Abi} {prog : Prog} {s : MachEv.State W}
    {lim : Nat} (abiOk : AbiOk abi) (env : MoveEnv arch abi prog s lim)
    (hs : CtxApart abi s) (os : OffSeparated abi prog s) (bsep : BinsSeparated abi s)
    {r b : Std.U8} {off : Std.I32} (ok : MoveOk arch abi prog s.func (.Store r b off)) :
    WordKeeps abi prog s (s.m.addr b.val off) := by
  obtain ⟨-, -, addr⟩ := ok
  unfold MState.addr
  rcases addr with ⟨hb, slot⟩ | ⟨hb, i, hi, ho⟩
  · rw [hb]
    have stackLt := s.stackTop.isLt
    have room := env.room
    have e := slot_toNat (sp := s.m.regs arch.spReg) slot (by omega)
    unfold SlotIn at slot
    exact wordKeeps_stack hs os bsep (by have := env.lo; omega) (by omega)
  · rw [hb, env.ctx, xoff_word abiOk ho]
    have hf : CtxReal abi (.xReg i) := hi
    have hl : CtxReal abi .heapLimit := trivial
    have hx : CtxReal abi .xExtra := trivial
    have hsl : CtxReal abi .stackLimit := trivial
    refine wordKeeps_ctx hs os bsep hf ?_ ?_ ?_
    · have ap := abiOk.apart (.xReg i) .heapLimit (by intro h; cases h) hf hl
      exact ctx_apart (abiOk.small _ hf) (abiOk.small _ hl) ap (hs _ hf).1 (hs _ hl).1
    · have ap := abiOk.apart (.xReg i) .xExtra (by intro h; cases h) hf hx
      exact ctx_apart (abiOk.small _ hf) (abiOk.small _ hx) ap (hs _ hf).1 (hs _ hx).1
    · have ap := abiOk.apart (.xReg i) .stackLimit (by intro h; cases h) hf hsl
      exact ctx_apart (abiOk.small _ hf) (abiOk.small _ hsl) ap (hs _ hf).1 (hs _ hsl).1

/-- **The local-store clause of `StepWritesKeep` at a covered move**: when the op at the current
pc is a `MoveOk` move, `LocalWritesKeep` holds (a covered move is never `DivRem`). -/
theorem moveOk_localWritesKeep {arch : Arch} {abi : Abi} {prog : Prog} {s : MachEv.State W}
    {lim : Nat} (abiOk : AbiOk abi) (env : MoveEnv arch abi prog s lim)
    (hs : CtxApart abi s) (os : OffSeparated abi prog s) (bsep : BinsSeparated abi s)
    {op : mach.MachOp}
    (hop : prog.opAt s.func s.m.pc = some op) (ok : MoveOk arch abi prog s.func op) :
    LocalWritesKeep abi prog s := by
  refine ⟨fun r b off h => ?_, fun rem h _ => ?_⟩
  · rw [hop] at h
    cases h
    exact moveOk_store_wordKeeps abiOk env hs os bsep ok
  · rw [hop] at h
    cases h
    exact absurd ok (by simp [MoveOk])


/-- **`WKAt` at a covered move.** -/
theorem wkAt_moveOk {arch : Arch} {abi : Abi} {prog : Prog} {s : MachEv.State W}
    {lim : Nat} (abiOk : AbiOk abi) (env : MoveEnv arch abi prog s lim) {op : mach.MachOp}
    (hop : prog.opAt s.func s.m.pc = some op) (ok : MoveOk arch abi prog s.func op) :
    WKAt arch abi prog s := by
  have nl : ∀ f sp, op ≠ .CallFunc f sp := by intro f sp h; subst h; exact absurd ok (by simp [MoveOk])
  have ni : ∀ r sp, op ≠ .CallInd r sp := by intro r sp h; subst h; exact absurd ok (by simp [MoveOk])
  have ne : ∀ fr, op ≠ .FrameEnter fr := by intro fr h; subst h; exact absurd ok (by simp [MoveOk])
  have nd : ∀ rem, op ≠ .DivRem rem := by intro rem h; subst h; exact absurd ok (by simp [MoveOk])
  have nt : ∀ r, op ≠ .TailJmpInd r := by intro r h; subst h; exact absurd ok (by simp [MoveOk])
  refine ⟨fun hs os bs => ?_, fun r b off h => ?_, fun rem h => ?_⟩
  rotate_left
  · rw [hop] at h; cases h
    exact ⟨(show IsGpr r ∧ IsGpr b ∧ AddrOk arch abi prog s.func b off from ok).2.2, env.ent⟩
  · rw [hop] at h; cases h; exact absurd rfl (nd rem)
  refine ⟨moveOk_localWritesKeep abiOk env hs os bs hop ok, fun h _ => ?_, fun fr h => ?_,
    fun f ⟨_, hx⟩ j _ => ?_⟩
  · rcases h with ⟨f, sp, h⟩ | ⟨r, sp, h⟩
    · rw [hop] at h; cases h; exact absurd rfl (nl f sp)
    · rw [hop] at h; cases h; exact absurd rfl (ni r sp)
  · rw [hop] at h; cases h; exact absurd rfl (ne fr)
  · rcases hx with ⟨r, sp, h, -⟩ | ⟨r, h, -⟩
    · rw [hop] at h; cases h; exact absurd rfl (ni r sp)
    · rw [hop] at h; cases h; exact absurd rfl (nt r)

/-- **A `Moves` run.** Covered moves laid out from the current op run as local `MachEv` steps
with no events. Only the machine part changes; the pinned registers, the constants and the heap
view are kept, every untouched word is kept, and every certified location's final word is the
initial word of its backward source. -/
theorem moves_run {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {ops : List mach.MachOp} {lim : Nat}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog) :
    ∀ (moves : List mach.MachOp) (s : MachEv.State W), s.outcome = .running →
      prog.funcs[s.func]? = some ops →
      (∀ i (h : i < moves.length), ops[s.m.pc + i]? = some moves[i]) →
      (∀ op ∈ moves, MoveOk arch abi prog s.func op) →
      MoveEnv arch abi prog s lim →
      ∃ m', Run arch abi prog tbl runtime s [] { s with m := m' } ∧
        m'.pc = s.m.pc + moves.length ∧ m'.env = s.m.env ∧
        (∀ r ∈ pinned arch, m'.regs r = s.m.regs r) ∧
        heapView arch prog { s with m := m' } = heapView arch prog s ∧
        (∀ a, Untouched arch abi prog s a → m'.mem.read64 a = s.m.mem.read64 a) ∧
        ∀ l, SrcOk arch abi prog s.func l → movesSrc arch moves l ≠ .none →
          srcWord arch m' l = srcWord arch s.m (movesSrc arch moves l)
  | [], s, _, _, _, _, _ => ⟨s.m, by simpa using Run.refl s, rfl, rfl, fun _ _ => rfl,
      rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | op :: rest, s, running, hops, laid, ok, env => by
    have okOp : MoveOk arch abi prog s.func op := ok op (List.mem_cons_self ..)
    have at0 : ops[s.m.pc]? = some op := by
      have := laid 0 (by simp)
      simpa only [Nat.add_zero, List.getElem_cons_zero] using this
    obtain ⟨pc1, env1, keep1, view1, untouched1, words1⟩ :=
      moveEff_spec archOk abiOk hv env okOp
    let s1 : MachEv.State W := { s with m := moveEff op s.m }
    have e1 : MachEvStep arch abi prog tbl runtime s [] s1 :=
      .localOp running hops (moveEff_step okOp at0)
        (untouched1 _ (untouched_ctx abiOk env (f := .heapLimit) (fun _ h => by cases h)))
    have spP : arch.spReg ∈ pinned arch := by simp [pinned]
    have ctxP : arch.ctxReg ∈ pinned arch := by simp [pinned]
    have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
    have env' : MoveEnv arch abi prog s1 lim :=
      env.with (keep1 _ spP) (keep1 _ ctxP) (keep1 _ heapP)
    obtain ⟨m', run', pc', envm', keep', view', untouched', words'⟩ :=
      moves_run archOk abiOk hv pok rest s1 running hops
        (fun i h => by
          have := laid (i + 1) (by simp; omega)
          rw [List.getElem_cons_succ] at this
          show ops[(moveEff op s.m).pc + i]? = _
          rw [pc1, Nat.add_assoc, Nat.add_comm 1 i]
          exact this)
        (fun o h => ok o (List.mem_cons_of_mem _ h)) env'
    refine ⟨m', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using Run.step e1 (step_local' pok running hops (moveEff_step okOp at0)
        (wkAt_moveOk abiOk env (by simp [Prog.opAt, hops, at0]) okOp)) run'
    · rw [pc', show s1.m.pc = s.m.pc + 1 from pc1]; simp; omega
    · rw [envm']; exact env1
    · intro r hr; rw [keep' r hr]; exact keep1 r hr
    · rw [show heapView arch prog { s with m := m' } = heapView arch prog { s1 with m := m' }
        from rfl, view']
      exact view1
    · intro a ua
      have ua1 : Untouched arch abi prog s1 a := by
        have hsp1 : (moveEff op s.m).regs arch.spReg = s.m.regs arch.spReg := keep1 _ spP
        obtain ⟨fits, frame, xs⟩ := ua
        exact ⟨fits, by simp only [s1, hsp1]; exact frame, xs⟩
      rw [untouched' a ua1]
      exact untouched1 a ua
    · intro l lok notNone
      have notNone' : movesSrc arch rest l ≠ .none := by
        intro h
        apply notNone
        show back arch op (movesSrc arch rest l) = .none
        rw [h]
        cases op <;> rfl
      have restOk : SrcOk arch abi prog s.func (movesSrc arch rest l) :=
        movesSrc_ok archOk (fun o h => ok o (List.mem_cons_of_mem _ h)) lok
      rw [words' l lok notNone']
      exact words1 _ restOk notNone


/-! ## What `MachRel` gives a run of moves -/

/-- The current SP plus the frame is the entry SP, and the frame fits above `stackLo`. -/
theorem machRel_spFrame {arch : Arch} {abi : Abi} {prog : Prog} {cert : MachRel.Cert}
    {bootSp : BitVec 64} {s : MachEv.State W} {t : FullMachine.State W}
    (rel : MachRel arch abi prog cert runtime bootSp s t) :
    (s.m.regs arch.spReg).toNat + prog.frameSize s.func = (MachRel.entrySpAt s bootSp 0).toNat ∧
    s.stackLo.toNat + prog.frameSize s.func ≤ (MachRel.entrySpAt s bootSp 0).toNat := by
  obtain ⟨_, lo, _, _, fits⟩ := rel.entry
  have elt := (MachRel.entrySpAt s bootSp 0).isLt
  rcases rel.entered with h | h
  · have fits' : s.stackLo.toNat + prog.frameSize s.func ≤ (MachRel.entrySpAt s bootSp 0).toNat := by
      have := fits (by simp [MachRel.enteredAt, h]); simp only [MachRel.calleeAt] at this; omega
    refine ⟨?_, fits'⟩
    rw [rel.sp, if_pos h, MachRel.bodySp, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show prog.frameSize s.func < 2 ^ 64 by omega),
      show 2 ^ 64 - prog.frameSize s.func + (MachRel.entrySpAt s bootSp 0).toNat =
        ((MachRel.entrySpAt s bootSp 0).toNat - prog.frameSize s.func) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hsp : s.m.regs arch.spReg = MachRel.entrySpAt s bootSp 0 := by
      rw [rel.sp]; split <;> simp [MachRel.bodySp, h]
    rw [hsp, h]
    exact ⟨rfl, by simpa using lo⟩

/-- A boundary state is a valid start of a run of moves. -/
theorem machRel_moveEnv {arch : Arch} {abi : Abi} {prog : Prog} {cert : MachRel.Cert}
    {bootSp : BitVec 64} {s : MachEv.State W} {t : FullMachine.State W}
    (rel : MachRel arch abi prog cert runtime bootSp s t) :
    MoveEnv arch abi prog s (ctxWord abi s .heapLimit).toNat where
  ctx := rel.ctx.1
  lo := by obtain ⟨h1, h2⟩ := machRel_spFrame rel; omega
  room := by
    obtain ⟨h1, -⟩ := machRel_spFrame rel
    obtain ⟨_, _, top, _⟩ := rel.entry
    omega
  heap := rel.sep.1
  stackYoung := rel.sep.2.1
  ctxw := rel.sep.2.2.1
  ent := rel.entered

/-- A word of the live stack above the frame's slot area is untouched by the moves. -/
theorem untouched_of_stack {arch : Arch} {abi : Abi} {prog : Prog} {s : MachEv.State W}
    {lim : Nat} (env : MoveEnv arch abi prog s lim) {a : BitVec 64}
    (above : (s.m.regs arch.spReg).toNat + (prog.frameSize s.func - saveBytes arch prog s.func) ≤
      a.toNat)
    (below : a.toNat + 8 ≤ s.stackTop.toNat) : Untouched arch abi prog s a := by
  have := s.stackTop.isLt
  refine ⟨by omega, .inr above, fun i hi => ?_⟩
  obtain ⟨_, _, outside⟩ := env.ctxw (.xReg i) hi
  have := env.lo
  omega


/-- **The stack chain at a boundary, kept by the moves after it** (x86-64, no caller frame): with
`E` the boot SP, the word at `E` holds the boot return address (`MachRel.ras` at depth 0), SP plus
the frame is `E` (`MachRel.sp` / `entered`), `E` is a word of the stack (`MachRel.EntryOk`), and a
machine state that keeps the pinned registers
and every untouched word keeps both. -/
theorem chainHereF_of_rel {arch : Arch} {abi : Abi} {prog : Prog} {cert : MachRel.Cert}
    {tbl : AbiTable W} {bootSp : BitVec 64} {s : MachEv.State W} {t : FullMachine.State W}
    (rel : MachRel arch abi prog cert runtime bootSp s t) (frames : s.frames = []) {m' : MState}
    (pin : ∀ r ∈ pinned arch, m'.regs r = s.m.regs r)
    (unt : ∀ a, Untouched arch abi prog s a → m'.mem.read64 a = s.m.mem.read64 a) :
    ChainHereF arch prog tbl { s with m := m' } := by
  intro hx _ _ _ _ _
  subst hx
  have entry : MachRel.entrySpAt s bootSp 0 = bootSp := by simp [MachRel.entrySpAt, frames]
  have ra := rel.ras 0 (Nat.zero_le _)
  simp only [MachRel.raLoc, Arch.x86, entry, State.read, MachRel.retAddrAt, frames] at ra
  have eok := rel.entry
  simp only [MachRel.EntryOk, entry] at eok
  obtain ⟨-, -, hi8, -, fitE⟩ := eok
  have bLt := bootSp.isLt
  have fits : prog.frameSize s.func ≤ bootSp.toNat := by
    rcases rel.entered with e | z
    · have := fitE (by simpa [MachRel.enteredAt, frames] using e)
      simp only [MachRel.calleeAt, frames, List.getElem?_nil, Option.map_none, Option.getD_none] at this
      omega
    · omega
  have linked : (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func = bootSp.toNat := by
    have sp := rel.sp
    rw [entry] at sp
    rcases rel.entered with entered | empty
    · rw [entered, if_pos rfl] at sp
      rw [sp, MachRel.bodySp, BitVec.toNat_sub_of_le]
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact fits
    · rw [empty]
      split at sp <;> (rw [sp]; try simp [MachRel.bodySp, empty])
  have spP : Arch.x86.spReg ∈ pinned Arch.x86 := by simp [pinned]
  have env := machRel_moveEnv rel
  have kept := unt bootSp (untouched_of_stack env (by omega) (by simpa [Arch.x86] using hi8))
  refine ⟨bootSp.toNat, frames, ?_, ?_, by simpa [Arch.x86] using hi8⟩
  · show m'.mem.read64 _ = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, kept]
    simpa using ra
  · show (m'.regs _).toNat + _ = _
    rw [pin _ spP]; exact linked

/-- The backward source of a value location of the current function. -/
def Src.ofVLoc : MachRel.VLoc → Src
  | .at (.reg r) => .reg r
  | .at (.slot off) => .slot (BitVec.ofNat 64 off)
  | .imm w => .imm w

theorem ofVLoc_ne_none (l : MachRel.VLoc) : Src.ofVLoc l ≠ .none := by
  rcases l with (r | off) | w <;> simp [Src.ofVLoc]

theorem srcWord_ofVLoc (arch : Arch) (s : MachEv.State W) (l : MachRel.VLoc) :
    srcWord arch s.m (Src.ofVLoc l) = MachRel.vlocWord arch s l := by
  rcases l with (r | off) | w <;> rfl

end BeamcProofs.Sim.F0

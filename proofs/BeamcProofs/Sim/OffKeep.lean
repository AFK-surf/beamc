/-
# MACHEV-OFF-IN-MEM: compiled code keeps the heap outside the young generation

`OffInMem` (every word of `proc.off`, else the constant area, is the machine word at its address)
and `OffSeparated` (each such word lies apart from the young generation, the process stack and
every `ctx` word, and does not wrap) are taken at boot by `MachEv.Init` and kept by every runtime
row through `RowSat` (README `R-RT-SEPARATED`). This file proves that **every other `MachEv` edge
keeps them** (`machEvStep_off`): the local ops (`MachStep`), the call / return / tail edges, the
frame edges and `Trap`.

Those edges change no ghost state (`proc`, `stackLo`, `stackTop`), so the pair can only break
through memory. The single premise is `KeepsOff`: every byte the edge changes lies outside every
`off` word and outside the `ctx.heap_limit` word (which `OffSeparated` reads). `StepWritesKeep`
states it per edge for the bytes the edge may write: the `Store` word, the two words `DivRem`
saves below SP on x86-64, the return address a call pushes on x86-64, the frame `FrameEnter`
claims, and the `ctx` x registers an x-entry stub shifts arguments past `cArgs` into.

The region lemmas discharge it from where compiled code stores: a word of the young generation
below `heap_limit` (`wordKeeps_young`), of the process stack (`wordKeeps_stack`,
`byteKeeps_frame`), or a real `ctx` word other than `heap_limit` (`wordKeeps_ctx`), each from
`Separated` and `OffSeparated`. Which region each store of a compiled function hits is the
selection checker's and the frame layout's business, not this file's.
-/
import BeamcProofs.Sim.MachEv

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.Spec

namespace MachEv

variable {W : Type}

/-! ## Bytes that must not change -/

/-- Byte `p` belongs to a word of `proc.off` (else the constant area). -/
def OffByte (prog : Prog) (s : State W) (p : BitVec 64) : Prop :=
  ∃ a, ((s.proc.off a).orElse fun _ => prog.literals a).isSome ∧
    ∃ i < 8, p = BitVec.ofNat 64 a + BitVec.ofNat 64 i

/-- Byte `p` belongs to the `ctx.heap_limit` word (`OffSeparated` reads it). -/
def LimitByte (abi : Abi) (s : State W) (p : BitVec 64) : Prop :=
  ∃ i < 8, p = s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .heapLimit) + BitVec.ofNat 64 i

/-- Byte `p` belongs to the `ctx.x_extra` pointer word (`XExtraSep` reads it; compiled code never
writes it, nparams item 3). -/
def XPtrByte (abi : Abi) (s : State W) (p : BitVec 64) : Prop :=
  ∃ i < 8, p = s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .xExtra) + BitVec.ofNat 64 i

/-- Byte `p` belongs to the `ctx.stack_limit` word (`LimitOk` reads it; compiled code never writes
it, only the grow row and a restart move it, R-RT-STACK-LIMIT). -/
def SLimitByte (abi : Abi) (s : State W) (p : BitVec 64) : Prop :=
  ∃ i < 8, p = s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .stackLimit) + BitVec.ofNat 64 i

/-- Byte `p` belongs to an off-heap binary of `proc.bins`: its 40-byte `RcBinary` header or its
payload `[data, data + len)` (`BinsInMem` / `BinsSeparated` read them). -/
def BinsByte (s : State W) (p : BitVec 64) : Prop :=
  ∃ rc bs, s.proc.bins rc = some bs ∧
    ((rc ≤ p.toNat ∧ p.toNat < rc + 40) ∨
      ∃ d, Memory.words s.m.mem (rc + 32) = some d ∧ d.toNat ≤ p.toNat ∧
        p.toNat < d.toNat + bs.length)

/-- Byte `p` may be written without touching `OffInMem` / `OffSeparated` / `BinsInMem` /
`BinsSeparated`. -/
def ByteKeeps (abi : Abi) (prog : Prog) (s : State W) (p : BitVec 64) : Prop :=
  ¬ OffByte prog s p ∧ ¬ LimitByte abi s p ∧ ¬ BinsByte s p ∧ ¬ XPtrByte abi s p ∧
    ¬ SLimitByte abi s p

/-- The word at `a` may be written. -/
def WordKeeps (abi : Abi) (prog : Prog) (s : State W) (a : BitVec 64) : Prop :=
  ∀ i < 8, ByteKeeps abi prog s (a + BitVec.ofNat 64 i)

/-- **The premise**: every byte `mem` changes from the memory of `s` may be written. -/
def KeepsOff (abi : Abi) (prog : Prog) (s : State W) (mem : Memory) : Prop :=
  ∀ p, mem p ≠ s.m.mem p → ByteKeeps abi prog s p

theorem keepsOff_refl {abi : Abi} {prog : Prog} {s : State W} : KeepsOff abi prog s s.m.mem :=
  fun _ hp => absurd rfl hp

private theorem write64_outside (m : Memory) (b w a : BitVec 64)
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

/-- `write64` changes only the eight bytes of its word. -/
theorem write64_changed {m : Memory} {b w p : BitVec 64} (h : (m.write64 b w) p ≠ m p) :
    ∃ i < 8, p = b + BitVec.ofNat 64 i := by
  by_cases hp : ∃ i < 8, p = b + BitVec.ofNat 64 i
  · exact hp
  · exact absurd (write64_outside m b w p fun i hi he => hp ⟨i, hi, he⟩) h

/-- A write of a word that may be written keeps the premise. -/
theorem keepsOff_write64 {abi : Abi} {prog : Prog} {s : State W} {mem : Memory} {a w : BitVec 64}
    (h : KeepsOff abi prog s mem) (ha : WordKeeps abi prog s a) :
    KeepsOff abi prog s (mem.write64 a w) := by
  intro p hp
  by_cases e : (mem.write64 a w) p = mem p
  · rw [e] at hp; exact h p hp
  · obtain ⟨i, hi, rfl⟩ := write64_changed e
    exact ha i hi

/-- A word read whose eight bytes are unchanged. -/
theorem read64_congr {m m' : Memory} {p : BitVec 64}
    (h : ∀ i < 8, m' (p + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i)) :
    m'.read64 p = m.read64 p := by
  have h0 : m' p = m p := by simpa using h 0 (by decide)
  change m' (p + BitVec.ofNat 64 7) ++ m' (p + BitVec.ofNat 64 6) ++ m' (p + BitVec.ofNat 64 5) ++
    m' (p + BitVec.ofNat 64 4) ++ m' (p + BitVec.ofNat 64 3) ++ m' (p + BitVec.ofNat 64 2) ++
    m' (p + BitVec.ofNat 64 1) ++ m' p =
    m (p + BitVec.ofNat 64 7) ++ m (p + BitVec.ofNat 64 6) ++ m (p + BitVec.ofNat 64 5) ++
    m (p + BitVec.ofNat 64 4) ++ m (p + BitVec.ofNat 64 3) ++ m (p + BitVec.ofNat 64 2) ++
    m (p + BitVec.ofNat 64 1) ++ m p
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide)]

/-! ## The core lemma -/

/-- **`OffInMem` and `OffSeparated` survive a step that keeps the ghost state** (`proc`, the stack
bounds) and changes only bytes that may be written. -/
theorem off_keep {abi : Abi} {prog : Prog} {s s' : State W}
    (proc : s'.proc = s.proc) (lo : s'.stackLo = s.stackLo) (top : s'.stackTop = s.stackTop)
    (keep : KeepsOff abi prog s s'.m.mem) (h : OffInMem prog s ∧ OffSeparated abi prog s) :
    OffInMem prog s' ∧ OffSeparated abi prog s' := by
  obtain ⟨inMem, sep⟩ := h
  have same : ∀ p, ¬ ByteKeeps abi prog s p → s'.m.mem p = s.m.mem p := fun p hp => by
    by_contra hne
    exact hp (keep p hne)
  have hl : ctxWord abi s' .heapLimit = ctxWord abi s .heapLimit := by
    unfold ctxWord
    rw [proc]
    exact read64_congr fun i hi => same _ fun hk => hk.2.1 ⟨i, hi, rfl⟩
  refine ⟨fun a x hx => ?_, ?_⟩
  · rw [proc] at hx
    have e := inMem a x hx
    have r : s'.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) :=
      read64_congr fun i hi => same _ fun hk => hk.1 ⟨a, by rw [hx]; rfl, i, hi, rfl⟩
    unfold Memory.words at e ⊢
    rw [r]
    exact e
  · unfold OffSeparated
    rw [hl, proc, lo, top]
    exact sep

/-! ## What the edges write -/

theorem _root_.BeamcProofs.Sim.MState.floatNeg_mem (m : MState) (d s : Nat) :
    (m.floatNeg d s).mem = m.mem := by
  unfold MState.floatNeg; split <;> rfl

theorem divRem_adv_mem (m : MState) (rem : Bool) :
    (m.divRem rem).adv.mem = if m.divCfg.save = true then
      (m.mem.write64 (m.regs 4 - 8) (m.regs 0)).write64 (m.regs 4 - 8 - 8) (m.regs 2)
    else m.mem := rfl

/-- A local op leaves memory alone, or writes its `Store` word, or (`DivRem` on x86-64) saves
RAX and RDX below SP. -/
theorem machStep_mem {ops : List mach.MachOp} {m m' : MState} (h : MachStep ops m m') :
    m'.mem = m.mem ∨
    (∃ r b off, ops[m.pc]? = some (.Store r b off) ∧
      m'.mem = m.mem.write64 (m.addr b.val off) (m.regs r.val)) ∨
    (∃ rem, ops[m.pc]? = some (.DivRem rem) ∧ m.divCfg.save = true ∧
      m'.mem = (m.mem.write64 (m.regs 4 - 8) (m.regs 0)).write64 (m.regs 4 - 8 - 8) (m.regs 2)) := by
  cases h with
  | store hop _ _ => exact .inr (.inl ⟨_, _, _, hop, rfl⟩)
  | storeF hop _ _ => exact .inr (.inl ⟨_, _, _, hop, rfl⟩)
  | divRem hop _ =>
    rw [divRem_adv_mem]
    split
    · exact .inr (.inr ⟨_, hop, ‹_›, rfl⟩)
    · exact .inl rfl
  | _ =>
    left
    simp [MState.adv, MState.set, MState.load64, MState.setFlags, MState.goto, MState.fcmp,
      MState.mulOvf, MState.floatNeg_mem]

/-- **The local stores keep the heap outside the young generation**: the `Store` word and, on
x86-64, the two words `DivRem` saves at `RSP - 8` and `RSP - 16`. -/
def LocalWritesKeep (abi : Abi) (prog : Prog) (s : State W) : Prop :=
  (∀ r b off, prog.opAt s.func s.m.pc = some (.Store r b off) →
    WordKeeps abi prog s (s.m.addr b.val off)) ∧
  (∀ rem, prog.opAt s.func s.m.pc = some (.DivRem rem) → s.m.divCfg.save = true →
    WordKeeps abi prog s (s.m.regs 4 - 8) ∧ WordKeeps abi prog s (s.m.regs 4 - 8 - 8))

theorem localOp_keepsOff {abi : Abi} {prog : Prog} {s : State W} {ops : List mach.MachOp}
    {m' : MState} (hf : prog.funcs[s.func]? = some ops) (h : MachStep ops s.m m')
    (w : LocalWritesKeep abi prog s) : KeepsOff abi prog s m'.mem := by
  have opAt : ∀ o, ops[s.m.pc]? = some o → prog.opAt s.func s.m.pc = some o := fun o ho => by
    simp [Prog.opAt, hf, ho]
  rcases machStep_mem h with e | ⟨r, b, off, hop, e⟩ | ⟨rem, hop, hs, e⟩
  · rw [e]; exact keepsOff_refl
  · rw [e]; exact keepsOff_write64 keepsOff_refl (w.1 r b off (opAt _ hop))
  · rw [e]
    obtain ⟨k1, k2⟩ := w.2 rem (opAt _ hop) hs
    exact keepsOff_write64 (keepsOff_write64 keepsOff_refl k1) k2

/-- An indirect call or tail jump from `s` enters function `f` through its x-entry stub. -/
def XEntryTo (prog : Prog) (s : State W) (f : Nat) : Prop :=
  s.outcome = .running ∧
    ((∃ r sp, prog.opAt s.func s.m.pc = some (.CallInd r sp) ∧ prog.funcAt (s.m.regs r.val) = some f) ∨
      ∃ r, prog.opAt s.func s.m.pc = some (.TailJmpInd r) ∧ prog.funcAt (s.m.regs r.val) = some f)

/-- **What a non-runtime edge from `s` may write**, per edge: the local stores, the return address
a call pushes on x86-64 (at `SP - raPush`), the frame `[SP - frame, SP)` a `FrameEnter`
claims, and the x registers `x[j]`, `|cArgs| + j < nparams f`, an x-entry stub into `f` shifts arguments
into (`XEntryPost`: `ctx.x_regs[j]`, or the overflow buffer at `ctx.x_extra`). Return, direct tail, `FrameExit` and `Trap` write nothing. -/
def StepWritesKeep (arch : Arch) (abi : Abi) (prog : Prog) (s : State W) : Prop :=
  LocalWritesKeep abi prog s ∧
  ((∃ f sp, prog.opAt s.func s.m.pc = some (.CallFunc f sp)) ∨
      (∃ r sp, prog.opAt s.func s.m.pc = some (.CallInd r sp)) →
    arch.raReg = none →
    WordKeeps abi prog s (s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush)) ∧
  (∀ frame, prog.opAt s.func s.m.pc = some (.FrameEnter frame) →
    ∀ p, (p - (s.m.regs arch.spReg - BitVec.ofNat 64 frame.val)).toNat < frame.val →
      ByteKeeps abi prog s p) ∧
  (∀ f, XEntryTo prog s f → ∀ j, arch.cArgs.length + j < prog.nparams f →
    WordKeeps abi prog s (xAddr abi s.proc.ctxAddr (ctxWord abi s .xExtra) j))

/-- The x-entry stub's shift writes only words that may be written. -/
theorem keepsOff_xentryMem {arch : Arch} {abi : Abi} {prog : Prog} {s : State W} {mem : Memory}
    {xeA : BitVec 64} {xWords : Nat → BitVec 64} {n : Nat} (h : KeepsOff abi prog s mem)
    (w : ∀ j, arch.cArgs.length + j < n → WordKeeps abi prog s (xAddr abi s.proc.ctxAddr xeA j)) :
    KeepsOff abi prog s (xentryMem arch abi s.proc.ctxAddr xeA xWords n mem) := by
  unfold xentryMem
  have hw : ∀ j ∈ List.range (n - arch.cArgs.length),
      WordKeeps abi prog s (xAddr abi s.proc.ctxAddr xeA j) :=
    fun j hj => w j (by have := List.mem_range.mp hj; omega)
  clear w
  generalize List.range (n - arch.cArgs.length) = l at hw
  induction l generalizing mem with
  | nil => exact h
  | cons j l ih =>
    simp only [List.foldl_cons]
    exact ih (keepsOff_write64 h (hw j (List.mem_cons_self ..)))
      fun j' hj' => hw j' (List.mem_cons_of_mem _ hj')

private theorem call_keepsOff {arch : Arch} {abi : Abi} {prog : Prog} {s : State W}
    {ra : BitVec 64} {env : MachConsts} {m' : MState}
    (hpost : CallPost arch ra s.m env m')
    (w : arch.raReg = none →
      WordKeeps abi prog s (s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush)) :
    KeepsOff abi prog s m'.mem := by
  unfold CallPost at hpost
  obtain ⟨-, hmem, -⟩ := hpost
  cases hra : arch.raReg with
  | some r =>
    simp only [hra] at hmem
    rw [hmem.2]; exact keepsOff_refl
  | none =>
    simp only [hra] at hmem
    rw [hmem]; exact keepsOff_write64 keepsOff_refl (w hra)

/-- `machEvStep_frame` with the runtime call named: every `MachEv` edge is a runtime call, at a
call site (`calleeAt`), satisfying its row, or keeps `proc` and the stack bounds and changes only
bytes that may be written. At a state on no runtime call (`calleeAt = none`) the second case
holds. -/
theorem machEvStep_frame_at {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {s s' : State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (w : StepWritesKeep arch abi prog s) :
    (∃ c, tbl.calleeAt prog s.func s.m.pc = some c ∧
      RowSat arch abi prog runtime tbl.signals (tbl.row c) s tr s') ∨
    (s'.proc = s.proc ∧ s'.stackLo = s.stackLo ∧ s'.stackTop = s.stackTop ∧
      KeepsOff abi prog s s'.m.mem) := by
  cases h with
  | localOp _ hf hstep => exact .inr ⟨rfl, rfl, rfl, localOp_keepsOff hf hstep w.1⟩
  | rtCall _ hc _ hrow => exact .inl ⟨_, hc, hrow⟩
  | callFunc _ hop _ _ _ hpost =>
    exact .inr ⟨rfl, rfl, rfl, call_keepsOff hpost (w.2.1 (.inl ⟨_, _, hop⟩))⟩
  | callInd running hop hf _ _ hpost hx =>
    have k := call_keepsOff hpost (w.2.1 (.inr ⟨_, _, hop⟩))
    refine .inr ⟨rfl, rfl, rfl, ?_⟩
    dsimp only
    rw [hx.2.2.2.2.1]
    exact keepsOff_xentryMem k (w.2.2.2 _ ⟨running, .inl ⟨_, _, hop, hf⟩⟩)
  | ret _ _ _ _ _ hpost =>
    obtain ⟨-, -, hmem, -⟩ := hpost
    refine .inr ⟨rfl, rfl, rfl, ?_⟩
    dsimp only
    rw [hmem]; exact keepsOff_refl
  | retTop => exact .inr ⟨rfl, rfl, rfl, keepsOff_refl⟩
  | tailFunc _ _ _ _ hpost =>
    obtain ⟨-, hmem, -⟩ := hpost
    refine .inr ⟨rfl, rfl, rfl, ?_⟩
    dsimp only
    rw [hmem]; exact keepsOff_refl
  | tailInd running hop hf _ hpost hx =>
    obtain ⟨-, hmem, -⟩ := hpost
    refine .inr ⟨rfl, rfl, rfl, ?_⟩
    dsimp only
    rw [hx.2.2.2.2.1, hmem]
    exact keepsOff_xentryMem keepsOff_refl (w.2.2.2 _ ⟨running, .inr ⟨_, hop, hf⟩⟩)
  | xret _ _ _ _ _ _ hpost =>
    obtain ⟨-, -, hmem, -⟩ := hpost
    refine .inr ⟨rfl, rfl, rfl, ?_⟩
    dsimp only
    rw [hmem]; exact keepsOff_refl
  | xretTop => exact .inr ⟨rfl, rfl, rfl, keepsOff_refl⟩
  | callXret _ hop _ _ _ hpost hret =>
    have k := call_keepsOff hpost (w.2.1 (.inr ⟨_, _, hop⟩))
    obtain ⟨-, -, hmem, -⟩ := hret
    refine .inr ⟨rfl, rfl, rfl, ?_⟩
    dsimp only
    rw [hmem]; exact k
  | frameNop => exact .inr ⟨rfl, rfl, rfl, keepsOff_refl⟩
  | frameEnter _ hop _ _ hpost =>
    unfold FrameEnterPost at hpost
    obtain ⟨-, -, -, -, hout, -⟩ := hpost
    refine .inr ⟨rfl, rfl, rfl, ?_⟩
    intro p hp
    by_contra hk
    exact hp (hout p fun hin => hk (w.2.2.1 _ hop p hin))
  | frameExit _ _ _ hpost =>
    unfold FrameExitPost at hpost
    obtain ⟨-, -, -, -, hmem, -⟩ := hpost
    refine .inr ⟨rfl, rfl, rfl, ?_⟩
    dsimp only
    rw [hmem]; exact keepsOff_refl
  | trap => exact .inr ⟨rfl, rfl, rfl, keepsOff_refl⟩
  | jumpTable _ _ _ _ _ _ _ hpost =>
    obtain ⟨-, hmem, -⟩ := hpost
    refine .inr ⟨rfl, rfl, rfl, ?_⟩
    dsimp only
    rw [hmem]; exact keepsOff_refl

/-- **A non-runtime edge keeps the ghost state and writes only writable bytes**: every `MachEv`
edge is a runtime call satisfying its row (`RowSat`), or keeps `proc` and the stack bounds and
changes only bytes that may be written, when what it writes may be written (`StepWritesKeep`). -/
theorem machEvStep_frame {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {s s' : State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (w : StepWritesKeep arch abi prog s) :
    (∃ c, RowSat arch abi prog runtime tbl.signals (tbl.row c) s tr s') ∨
    (s'.proc = s.proc ∧ s'.stackLo = s.stackLo ∧ s'.stackTop = s.stackTop ∧
      KeepsOff abi prog s s'.m.mem) :=
  (machEvStep_frame_at h w).imp_left fun ⟨c, _, hrow⟩ => ⟨c, hrow⟩

/-- **A step that keeps `proc` and changes only bytes that may be written keeps the
`ctx.heap_limit` word** (`LimitByte`). -/
theorem heapLimit_keep {abi : Abi} {prog : Prog} {s s' : State W} (proc : s'.proc = s.proc)
    (keep : KeepsOff abi prog s s'.m.mem) :
    ctxWord abi s' .heapLimit = ctxWord abi s .heapLimit := by
  unfold ctxWord
  rw [proc]
  refine read64_congr fun i hi => ?_
  by_contra hne
  exact (keep _ hne).2.1 ⟨i, hi, rfl⟩

/-- **Every `MachEv` edge keeps `OffInMem` and `OffSeparated`** (MACHEV-OFF-IN-MEM): the runtime
rows by their contract (`RowSat`, R-RT-SEPARATED; given `XExtraSep`, which a row that writes or
roots the overflow buffer needs, `AbiRow.TouchesBuf`), every other edge when what it writes may be
written (`StepWritesKeep`). -/
theorem machEvStep_off {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {s s' : State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (w : StepWritesKeep arch abi prog s) (inv : OffInMem prog s ∧ OffSeparated abi prog s)
    (xs : XExtraSep abi prog s) :
    OffInMem prog s' ∧ OffSeparated abi prog s' := by
  rcases machEvStep_frame h w with ⟨_, hrow⟩ | ⟨proc, lo, top, keep⟩
  · unfold RowSat at hrow
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, _, -, -, -, -, hoff, -⟩ := hrow
    exact hoff (fun _ => xs) inv
  · exact off_keep proc lo top keep inv

/-! ## Where compiled code stores -/

private theorem add_toNat {b : BitVec 64} {i : Nat} (hb : b.toNat + 8 ≤ 2 ^ 64) (hi : i < 8) :
    (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem ofNat_add_toNat {a i : Nat} (ha : a + 8 ≤ 2 ^ 64) (hi : i < 8) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 i).toNat = a + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a) (by omega),
    Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A byte outside every range `BinsSeparated` keeps apart is no binary byte. -/
theorem not_binsByte {abi : Abi} {s : State W} {p : BitVec 64} (bsep : BinsSeparated abi s)
    (h : ∀ a len, RangeApart abi s a len → a ≤ p.toNat → p.toNat < a + len → False) :
    ¬ BinsByte s p := by
  rintro ⟨rc, bs, hb, ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩⟩
  · exact h _ _ (bsep rc bs hb).1 h1 h2
  · exact h _ _ ((bsep rc bs hb).2 d hd) h1 h2

/-- A byte of the young generation below `heap_limit` may be written. -/
theorem byteKeeps_young {arch : Arch} {abi : Abi} {prog : Prog} {s : State W} {p : BitVec 64}
    (hs : Separated arch abi s) (os : OffSeparated abi prog s) (bsep : BinsSeparated abi s)
    (lo : s.proc.youngLo.toNat ≤ p.toNat) (hi : p.toNat < (ctxWord abi s .heapLimit).toNat) :
    ByteKeeps abi prog s p := by
  refine ⟨?_, ?_, not_binsByte bsep fun a len ⟨_, hy, _⟩ h1 h2 => by omega, ?_, ?_⟩
  · rintro ⟨a, ha, i, hi8, rfl⟩
    obtain ⟨nw, hy, -, -⟩ := os a ha
    rw [ofNat_add_toNat nw hi8] at lo hi
    omega
  · rintro ⟨i, hi8, rfl⟩
    obtain ⟨nw, hy, -⟩ := hs.2.2.1 .heapLimit trivial
    rw [add_toNat nw hi8] at lo hi
    omega
  · rintro ⟨i, hi8, rfl⟩
    obtain ⟨nw, hy, -⟩ := hs.2.2.1 .xExtra trivial
    rw [add_toNat nw hi8] at lo hi
    omega
  · rintro ⟨i, hi8, rfl⟩
    obtain ⟨nw, hy, -⟩ := hs.2.2.1 .stackLimit trivial
    rw [add_toNat nw hi8] at lo hi
    omega

/-- **The `ctx` words lie outside the process stack and do not wrap** (the address part of
`Separated`, kept by every `MachEv` edge: none moves `ctx` or the stack bounds). -/
def CtxApart (abi : Abi) (s : State W) : Prop :=
  ∀ f, CtxReal abi f → (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ 2 ^ 64 ∧
    ((s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ s.stackLo.toNat ∨
      s.stackTop.toNat ≤ (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat)

theorem Separated.ctxApart {arch : Arch} {abi : Abi} {s : State W} (hs : Separated arch abi s) :
    CtxApart abi s :=
  fun f hf => ⟨(hs.2.2.1 f hf).1, (hs.2.2.1 f hf).2.2⟩

/-- A byte of the process stack may be written. -/
theorem byteKeeps_stack {abi : Abi} {prog : Prog} {s : State W} {p : BitVec 64}
    (hs : CtxApart abi s) (os : OffSeparated abi prog s) (bsep : BinsSeparated abi s)
    (lo : s.stackLo.toNat ≤ p.toNat) (hi : p.toNat < s.stackTop.toNat) :
    ByteKeeps abi prog s p := by
  refine ⟨?_, ?_, not_binsByte bsep fun a len ⟨_, _, hst, _⟩ h1 h2 => by omega, ?_, ?_⟩
  · rintro ⟨a, ha, i, hi8, rfl⟩
    obtain ⟨nw, -, hst, -⟩ := os a ha
    rw [ofNat_add_toNat nw hi8] at lo hi
    omega
  · rintro ⟨i, hi8, rfl⟩
    obtain ⟨nw, hst⟩ := hs .heapLimit trivial
    rw [add_toNat nw hi8] at lo hi
    omega
  · rintro ⟨i, hi8, rfl⟩
    obtain ⟨nw, hst⟩ := hs .xExtra trivial
    rw [add_toNat nw hi8] at lo hi
    omega
  · rintro ⟨i, hi8, rfl⟩
    obtain ⟨nw, hst⟩ := hs .stackLimit trivial
    rw [add_toNat nw hi8] at lo hi
    omega

/-- A word of the young generation below `heap_limit` may be written. -/
theorem wordKeeps_young {arch : Arch} {abi : Abi} {prog : Prog} {s : State W} {a : BitVec 64}
    (hs : Separated arch abi s) (os : OffSeparated abi prog s) (bsep : BinsSeparated abi s)
    (lo : s.proc.youngLo.toNat ≤ a.toNat) (hi : a.toNat + 8 ≤ (ctxWord abi s .heapLimit).toNat) :
    WordKeeps abi prog s a := fun i hi8 => by
  have := (ctxWord abi s .heapLimit).isLt
  have e := add_toNat (b := a) (by omega) hi8
  exact byteKeeps_young hs os bsep (by omega) (by omega)

/-- A word of the process stack may be written. -/
theorem wordKeeps_stack {abi : Abi} {prog : Prog} {s : State W} {a : BitVec 64}
    (hs : CtxApart abi s) (os : OffSeparated abi prog s) (bsep : BinsSeparated abi s)
    (lo : s.stackLo.toNat ≤ a.toNat) (hi : a.toNat + 8 ≤ s.stackTop.toNat) :
    WordKeeps abi prog s a := fun i hi8 => by
  have := s.stackTop.isLt
  have e := add_toNat (b := a) (by omega) hi8
  exact byteKeeps_stack hs os bsep (by omega) (by omega)

/-- **A frame inside the process stack may be written**: every byte `p` with
`(p - sp').toNat < frame` when `[sp', sp' + frame)` lies in `[stackLo, stackTop)` (the
`FrameEnter` clause of `StepWritesKeep`). -/
theorem byteKeeps_frame {abi : Abi} {prog : Prog} {s : State W}
    {sp' p : BitVec 64} {frame : Nat}
    (hs : CtxApart abi s) (os : OffSeparated abi prog s) (bsep : BinsSeparated abi s)
    (lo : s.stackLo.toNat ≤ sp'.toNat) (hi : sp'.toNat + frame ≤ s.stackTop.toNat)
    (hp : (p - sp').toNat < frame) : ByteKeeps abi prog s p := by
  have := s.stackTop.isLt
  have e : p.toNat = sp'.toNat + (p - sp').toNat := by
    have h2 : (sp' + (p - sp')).toNat = sp'.toNat + (p - sp').toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rwa [show sp' + (p - sp') = p by abel] at h2
  exact byteKeeps_stack hs os bsep (by omega) (by omega)

/-- **A real `ctx` word other than `heap_limit` may be written** (the `ctx` x registers), when it
lies apart from the `heap_limit` word (`hapart`: distinct `ProcessCtx` fields, `offset_of!`;
`AbiOk.apart` with no wrap of the `ctx` base). -/
theorem wordKeeps_ctx {abi : Abi} {prog : Prog} {s : State W} {f : CtxField}
    (hs : CtxApart abi s) (os : OffSeparated abi prog s) (bsep : BinsSeparated abi s)
    (hf : CtxReal abi f)
    (hapart : (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤
        (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .heapLimit)).toNat ∨
      (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .heapLimit)).toNat + 8 ≤
        (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat)
    (hapartX : (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤
        (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .xExtra)).toNat ∨
      (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .xExtra)).toNat + 8 ≤
        (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat)
    (hapartS : (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤
        (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .stackLimit)).toNat ∨
      (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .stackLimit)).toNat + 8 ≤
        (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat) :
    WordKeeps abi prog s (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)) := by
  intro j hj
  obtain ⟨nwf, -⟩ := hs f hf
  obtain ⟨nwl, -⟩ := hs .heapLimit trivial
  obtain ⟨nwx, -⟩ := hs .xExtra trivial
  obtain ⟨nws, -⟩ := hs .stackLimit trivial
  have ep := add_toNat (b := s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)) nwf hj
  refine ⟨?_, ?_, not_binsByte bsep fun a len ⟨_, _, _, hc⟩ h1 h2 => ?_, ?_, ?_⟩
  · rintro ⟨a, ha, i, hi8, he⟩
    obtain ⟨nw, -, -, hc, -⟩ := os a ha
    have := hc f hf
    have e2 := congrArg BitVec.toNat he
    rw [ep, ofNat_add_toNat nw hi8] at e2
    omega
  · rintro ⟨i, hi8, he⟩
    have e2 := congrArg BitVec.toNat he
    rw [ep, add_toNat nwl hi8] at e2
    omega
  · have := hc f hf
    rw [ep] at h1 h2
    omega
  · rintro ⟨i, hi8, he⟩
    have e2 := congrArg BitVec.toNat he
    rw [ep, add_toNat nwx hi8] at e2
    omega
  · rintro ⟨i, hi8, he⟩
    have e2 := congrArg BitVec.toNat he
    rw [ep, add_toNat nws hi8] at e2
    omega

end MachEv

end BeamcProofs.Sim

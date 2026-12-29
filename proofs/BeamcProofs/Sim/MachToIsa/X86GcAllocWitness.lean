/-
**Witness of `RowSem.gcAlloc` and of `RT-COLLECT-CONTRACT` at a compiled heap-check site** (x86-64): a
collection that moves a live value and makes room.

The site is the `CallRt GcAlloc` of `g/1` in `crates/beamc-bench/tests/fixtures/gc_alloc.erl`
(`g(X) when is_integer(X) -> {X, X}`), op 51, safepoint 2, reached from the failed inline heap check at ops 20-23
(`heap + 24 > ctx.heap_limit`). `fOps` / `gOps` and the StackMap rows are the ones the production selection
(`beamc_bench::headline::selected_program`) gives for that module, printed from Rust and written here by a script; no
check compares them with that output again. Its caller `f/1` is the one suspended frame (its row at op 12 is empty).

* **Before**: the young generation `[0x200000, 0x200010)` holds one bignum, `2^60`; the limit is `0x200020`, so the
  three words of the tuple do not fit (`no_room_before`). `X`, a pointer to the bignum, is in the spill slot `[SP]`,
  the row's one root.
* **After** (`beamrt_gc_alloc` with a collection, R-RT-GcAlloc): the bignum copied to a new young block at `0x300000`,
  its old header replaced by the forwarding word (`gc.rs` `evacuate_non_immed_impl`), the root rewritten, every
  `ctx.x_regs` entry NIL, the synchronised `ctx` fields written, and `0x300400` as the new limit.

`gcAlloc_collect_consistent` proves both halves of the contract and the whole `RowSat` of the table's own row for that
step, so the row is satisfiable where it has something to say: with room missing before and a root that must move. It
does not say that beamrt behaves like this (trusted, `META-RT`; probed by machev-probe), and not that a run of the
certified image reaches the site: `put_tuple2` is admitted (`NARROW` (1)), but no such run is followed here. Parts of
`RowSat` that say little on this sample, so are not witnessed here: the process has no old generation or heap fragment (`off`), no off-heap binary
(`bins`), an empty mailbox and process dictionary, no peer term, no pending exception, and no root in a callee-saved
register or in a caller's frame.
-/
import BeamcProofs.Sim.MachToIsa.X86YieldWitness
import BeamcProofs.Sim.FullReprFacts

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.X86GcAllocWitness

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv
open BeamcProofs.Sim BeamcProofs.Sim.F0.AbiWitness
open BeamcProofs.Sim.X86YieldWitness (CTX SP RA FL ctx_toNat)

/-! ## The program -/

/-- The selected ops of `f/1`. -/
def fOps : List mach.MachOp :=
  [.Lea 10#u8 4#u8 (-40)#i32, .Load 11#u8 15#u8 16#i32, .CmpRR 10#u8 11#u8, .Jcc .Ult 3#u32, .Label 4#u32,
    .FrameEnter 8#u32, .MovRR 0#u8 7#u8, .AluRI .Sub 14#u8 1#i32, .Jcc .Le 5#u32, .Label 6#u32,
    .MovRR 7#u8 0#u8, .CallFunc 1#u32 1#u32, .CmpRI 0#u8 19#i32, .Jcc .Eq 2#u32, .MovRI 0#u8 139#u64,
    .FrameExit 8#u32, .Ret, .Trap, .Label 3#u32, .GrowStack 8#u32, .Jmp 4#u32, .Label 5#u32,
    .Store 0#u8 4#u8 0#i32, .MovRR 7#u8 15#u8, .CallRt .Yield 0#u32, .Load 0#u8 4#u8 0#i32, .Jmp 6#u32,
    .Label 2#u32, .MovRI 0#u8 19#u64, .FrameExit 8#u32, .Ret]

/-- The selected ops of `g/1`. -/
def gOps : List mach.MachOp :=
  [.FrameEnter 8#u32, .MovRR 0#u8 7#u8, .AluRI .Sub 14#u8 1#i32, .Jcc .Le 7#u32, .Label 8#u32,
    .MovRR 10#u8 0#u8, .AluRI .And 10#u8 15#i32, .CmpRI 10#u8 15#i32, .Jcc .Eq 3#u32, .MovRR 10#u8 0#u8,
    .AluRI .And 10#u8 3#i32, .CmpRI 10#u8 2#i32, .Jcc .Ne 1#u32, .Load 10#u8 0#u8 (-2)#i32,
    .AluRI .And 10#u8 60#i32, .CmpRI 10#u8 8#i32, .Jcc .Eq 3#u32, .CmpRI 10#u8 12#i32, .Jcc .Ne 1#u32,
    .Label 3#u32, .Lea 10#u8 13#u8 24#i32, .Load 11#u8 15#u8 8#i32, .CmpRR 10#u8 11#u8, .Jcc .Ugt 9#u32,
    .Label 10#u32, .Store 0#u8 13#u8 8#i32, .Store 0#u8 13#u8 16#i32, .MovRI 10#u8 128#u64,
    .Store 10#u8 13#u8 0#i32, .Lea 0#u8 13#u8 2#i32, .AluRI .Add 13#u8 24#i32, .FrameExit 8#u32, .Ret,
    .Trap, .Label 1#u32, .MovRI 0#u8 523#u64, .MovRR 2#u8 0#u8, .MovRR 7#u8 15#u8, .MovRI 6#u8 2#u64,
    .CallRt .Raise 1#u32, .Jmp 4#u32, .Label 7#u32, .Store 0#u8 4#u8 0#i32, .MovRR 7#u8 15#u8,
    .CallRt .Yield 0#u32, .Load 0#u8 4#u8 0#i32, .Jmp 8#u32, .Label 9#u32, .Store 0#u8 4#u8 0#i32,
    .MovRR 7#u8 15#u8, .MovRI 6#u8 3#u64, .CallRt .GcAlloc 2#u32, .Load 0#u8 4#u8 0#i32, .Jmp 10#u32,
    .Label 4#u32, .MovRI 0#u8 19#u64, .FrameExit 8#u32, .Ret]

/-- The StackMap rows of the two functions, by safepoint (`StackSlot 0`, a tagged term, or no root). -/
def rows : Nat → List (List FLoc)
  | 0 => [[.slot 0], []]
  | 1 => [[.slot 0], [], [.slot 0]]
  | _ => []

/-- The ops by function. -/
def opsOf : Nat → List mach.MachOp
  | 0 => fOps
  | 1 => gOps
  | _ => []

/-- The StackMap row of the call returning to op `k` of function `f`: the safepoint the call at `k - 1` names. -/
def rootsAt (f k : Nat) : Option (List FLoc) :=
  match (opsOf f)[k - 1]? with
  | some (.CallRt _ sp) | some (.CallFunc _ sp) => (rows f)[sp.val]?
  | _ => none

/-- The Mach program of `f/1` and `g/1` (the fields the contract does not read are trivial). -/
def progG : Prog where
  funcs := [fOps, gOps]
  consts _ := {}
  savedCsrMask _ := 0
  frameSize _ := 8
  funcAt _ := none
  xret := 0
  retAddr _ _ := 0
  entryRet := 0
  literals := .empty
  stackRoots := rootsAt
  modAtom _ := 0
  bifOfKey _ := none
  atomName _ := ""
  bifFirst := fun _ _ _ => False
  nparams _ := 1

theorem progG_gcAlloc : progG.opAt 1 51 = some (.CallRt .GcAlloc 2#u32) := rfl

theorem progG_roots : progG.stackRoots 1 52 = some [FLoc.slot 0] := rfl

theorem progG_caller : progG.opAt 0 11 = some (.CallFunc 1#u32 1#u32) ∧ progG.stackRoots 0 12 = some [] :=
  ⟨rfl, rfl⟩

/-- The table's own row of `CallRt GcAlloc`. -/
def rowG : AbiRow := osBodyRow true true [] (fun _ => 0) .gcAlloc

theorem rowG_table {W : Type} (thunkOf : Nat → Option ThunkKind) (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) :
    (abiTable (W := W) Arch.x86 thunkOf unpack exportOf).row (.rt .GcAlloc) = rowG := rfl

/-! ## Memory as a list of word writes -/

/-- `m` with the words of `l` written (the head last). -/
def wr (m : Memory) : List (BitVec 64 × BitVec 64) → Memory
  | [] => m
  | e :: l => (wr m l).write64 e.1 e.2

/-- A byte the writes changed lies in one of their words. -/
theorem wr_ne {m : Memory} {a : BitVec 64} : ∀ {l : List (BitVec 64 × BitVec 64)},
    (∀ e ∈ l, e.1.toNat + 8 ≤ 2 ^ 64) → wr m l a ≠ m a → ∃ e ∈ l, InWord e.1 a
  | [], _, h => absurd rfl h
  | e :: l, hw, h => by
    by_cases hin : InWord e.1 a
    · exact ⟨e, List.mem_cons_self .., hin⟩
    · have hkeep : wr m (e :: l) a = wr m l a := by
        refine write64_byte_outside _ _ _ _ fun i hi ha => hin ?_
        have := byte_toNat e.1 i hi (hw e (List.mem_cons_self ..))
        rw [ha]
        exact ⟨by omega, by omega⟩
      obtain ⟨e', he', h'⟩ := wr_ne (l := l) (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (hkeep ▸ h)
      exact ⟨e', List.mem_cons_of_mem _ he', h'⟩

/-! ## The state at the call -/

/-- `X` before: the boxed pointer to the bignum at `0x200000`. -/
def Xold : BitVec 64 := 0x200002
/-- `X` after: the boxed pointer to its copy at `0x300000`. -/
def Xnew : BitVec 64 := 0x300002

/-- The memory at the call op: the bignum `2^60` (header, limb), the `ctx` words, the spilled `X`, `g`'s return
address. -/
def Mb : Memory := wr (fun _ => 0)
  [(0x200000, 0x48), (0x200008, 0x1000000000000000), (CTX + 0x08, 0x200020), (CTX + 0x10, 0x6000),
    (CTX + 0x38, 0x1B), (CTX + 0x40, 0x1B), (CTX + 0xe8, 0x880), (SP, Xold), (SP + 8, 0x3105)]

/-- The registers at the call: SP, `ctx`, the heap top, the reductions, `rdi = ctx`, `rsi = 3` words, and what the
heap check left in `rax`, `r10`, `r11`. -/
def Rb : Nat → BitVec 64
  | 0 => Xold
  | 4 => SP
  | 6 => 3
  | 7 => CTX
  | 10 => 0x200028
  | 11 => 0x200020
  | 13 => 0x200010
  | 14 => 100
  | 15 => CTX
  | _ => 0

def procB : Proc Unit where
  ctxAddr := CTX
  youngLo := 0x200000
  off _ := none
  bins _ := none
  excTrace := []
  mbox := {}
  pid := ⟨0, 0, 0, 0⟩
  dict := []
  peers := []
  pendingExit := none
  liveX := 0
  world := ()

/-- The Mach state at the `CallRt GcAlloc`. -/
def msB : State Unit where
  m := { pc := 51, regs := Rb, flags := none, mem := Mb }
  func := 1
  frames := [⟨0, 12, SP + 8⟩]
  outcome := .running
  stackTop := 0x10000
  stackLo := 0x1000
  entered := true
  proc := procB

/-! ## The thunk's entry and return -/

/-- The thunk entry (after the site's `call`). -/
def tG : X86St :=
  { pc := externPc 0, r := Function.update Rb 4 (SP - 8), flags := FL, mem := Mb.write64 (SP - 8) RA }

/-- The `ctx` words the helper writes: the synchronised fields and NIL in every x register. -/
def ctxPost : List (CtxField × BitVec 64) :=
  [(.heapTop, 0x300010), (.heapLimit, 0x300400), (.savedPc, RA), (.savedSp, SP), (.redsLeft, 100)] ++
    (List.range 16).map fun i => (.xReg i, 0x1B)

/-- The heap words the collection writes: the copy, and the forwarding word over the old header. -/
def heapPost : List (BitVec 64 × BitVec 64) :=
  [(0x300000, 0x48), (0x300008, 0x1000000000000000), (0x200000, Xnew)]

/-- Every write of the helper: `ctx`, the heap, the relocated root. -/
def post : List (BitVec 64 × BitVec 64) :=
  ctxPost.map (fun e => (CTX + BitVec.ofNat 64 (abiReal.ctxOff e.1), e.2)) ++ (heapPost ++ [(SP, Xnew)])

/-- The registers at the return: SP, `ctx`, the new heap top and the reductions; the others clobbered. -/
def Ra : Nat → BitVec 64
  | 4 => SP
  | 13 => 0x300010
  | 14 => 100
  | 15 => CTX
  | _ => 0

/-- The return to compiled code. -/
def tG' : X86St := { tG with pc := RA.toNat, r := Ra, mem := wr tG.mem post }

/-- The process after: its young generation is the new block. -/
def procA : Proc Unit := { procB with youngLo := 0x300000 }

/-- The Mach state after the row. -/
def msA : State Unit := { msB with m := x86GrowM msB.m tG', proc := procA }

/-! ## What the writes touch -/

theorem ctxOff_le {f : CtxField} (hf : CtxReal abiReal f) : abiReal.ctxOff f ≤ 0xe8 := by
  cases f <;> simp_all [abiReal, CtxReal]
  omega

/-- Every byte the step changes (the pushed return address included) lies in one of the writes' words. -/
theorem changed {a : BitVec 64} (h : tG'.mem a ≠ Mb a) :
    ∃ e ∈ post ++ [(SP - 8, RA)], InWord e.1 a :=
  wr_ne (m := Mb) (l := post ++ [(SP - 8, RA)]) (by decide +kernel) h

theorem ctxPost_ok : ∀ e ∈ ctxPost, CtxReal abiReal e.1 ∧ rowG.ctxWrites e.1 = true := by
  intro e he
  simp only [ctxPost, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range] at he
  rcases he with (rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩
  all_goals first | exact ⟨trivial, rfl⟩ | exact ⟨hi, rfl⟩

/-- **The roots at the call**: `g`'s spilled `X`, the two exception words; `f`'s frame adds none. -/
theorem roots_eq : machRoots Arch.x86 abiReal progG msB 52 0 rowG.ctxWrites =
    [.slot SP, .slot (CTX + 0x38), .slot (CTX + 0x40)] := by decide +kernel

theorem mem_roots {l : MachEv.Loc}
    (h : l ∈ machRoots Arch.x86 abiReal progG msB (msB.m.pc + 1) (rowG.liveX msB.m) rowG.ctxWrites) :
    l = .slot SP ∨ l = .slot (CTX + 0x38) ∨ l = .slot (CTX + 0x40) := by
  have h' : l ∈ machRoots Arch.x86 abiReal progG msB 52 0 rowG.ctxWrites := h
  rw [roots_eq] at h'
  simpa using h'

/-- A word of the heap, outside the stack and past every `ctx` word, may be written. -/
theorem heap_writable {p a : BitVec 64} (hp : 0x200000 ≤ p.toNat) (h : InWord p a) :
    RtWritable Arch.x86 abiReal progG rowG msB a := by
  have ha := h.1
  refine .inr (.inr (.inr ⟨fun hs => ?_, fun f hf hin => ?_⟩))
  · have h2 : a.toNat < 0x10000 := hs.2
    omega
  · have h2 : a.toNat < (CTX + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 := hin.2
    rw [ctx_toNat f hf] at h2
    have := ctxOff_le hf
    omega

/-- **Every byte the step changes is one the row may write.** -/
theorem changed_writable {a : BitVec 64} (h : tG'.mem a ≠ Mb a) :
    RtWritable Arch.x86 abiReal progG rowG msB a := by
  obtain ⟨e, he, hin⟩ := changed h
  simp only [post, List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with (⟨c, hc, rfl⟩ | hh | rfl) | rfl
  · obtain ⟨h1, h2⟩ := ctxPost_ok c hc
    exact .inr (.inl ⟨c.1, h1, h2, hin⟩)
  · refine heap_writable ?_ hin
    clear hin
    revert e
    decide +kernel
  · refine .inr (.inr (.inl ⟨SP, ?_, hin⟩))
    show _ ∈ machRoots Arch.x86 abiReal progG msB 52 0 rowG.ctxWrites
    rw [roots_eq]
    exact List.mem_cons_self ..
  · have h1 : (0x7ff8 : Nat) ≤ a.toNat := hin.1
    have h2 : a.toNat < 0x7ff8 + 8 := hin.2
    exact .inl ⟨by show 0x1000 ≤ a.toNat; omega, by show a.toNat < 0x8000; omega⟩

/-- Below the pushed return address nothing changes. -/
theorem low_kept {p : BitVec 64} (h : p.toNat + 8 ≤ 0x7ff8) : tG'.mem.read64 p = Mb.read64 p := by
  refine read64_keep (by omega) fun a _ h2 => ?_
  by_contra hne
  obtain ⟨e, he, hin⟩ := changed hne
  have hlow : ∀ e ∈ post ++ [(SP - 8, RA)], 0x7ff8 ≤ e.1.toNat := by decide +kernel
  have h3 := hlow e he
  have h4 := hin.1
  omega

/-! ## The value -/

/-- A one-limb bignum `2^60` at `p`. -/
theorem big_repr {h : HeapView} {p : Nat} (al : p % 8 = 0) (lt : p < 2 ^ 64)
    (h1 : h.stable p = some 0x48) (h2 : h.stable (p + 8) = some 0x1000000000000000)
    {w : BitVec 64} (hw : wordU w = UInt64.ofNat (p + 2)) : FullRepr h w (.int (2 ^ 60)) := by
  refine .of_legacy ⟨.int (2 ^ 60), ?_, rfl⟩
  rw [hw]
  exact .bignum (limbs := [0x1000000000000000]) al lt (by unfold IsFixnum fixMin fixMax; omega) (by simp)
    (by rw [h1]; decide) (.cons h2 .nil) (by decide)

/-- `X` is `2^60` before the call, in the old young generation. -/
theorem repr_before : FullRepr (heapView Arch.x86 progG msB) Xold (.int (2 ^ 60)) :=
  big_repr (p := 0x200000) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

/-- The relocated `X` is `2^60` after it, in the new one. -/
theorem repr_after : FullRepr (heapView Arch.x86 progG msA) Xnew (.int (2 ^ 60)) :=
  big_repr (p := 0x300000) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

theorem repr_nil (h : HeapView) : FullRepr h 0x1B .nil := .of_legacy ⟨.nil, .nil, rfl⟩

/-- The old block is out of the heap view after the collection: the root had to move. -/
theorem old_dead : (heapView Arch.x86 progG msA).stable 0x200000 = none := by decide +kernel

theorem read_X : msB.read (.slot SP) = Xold := by decide +kernel
theorem read_X' : msA.read (.slot SP) = Xnew := by decide +kernel
theorem read_exc : msB.read (.slot (CTX + 0x38)) = 0x1B ∧ msB.read (.slot (CTX + 0x40)) = 0x1B := by
  decide +kernel
theorem read_exc' : msA.read (.slot (CTX + 0x38)) = 0x1B ∧ msA.read (.slot (CTX + 0x40)) = 0x1B := by
  decide +kernel

/-! ## Placement -/

theorem ctx_far {f : CtxField} (hf : CtxReal abiReal f) :
    (CTX + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat = 0x100000 + abiReal.ctxOff f ∧
      abiReal.ctxOff f ≤ 0xe8 := ⟨ctx_toNat f hf, ctxOff_le hf⟩

theorem sep_before : Separated Arch.x86 abiReal msB := by
  refine ⟨by decide +kernel, .inl (by decide +kernel), fun f hf => ?_, by decide +kernel, by decide +kernel, fun _ _ _ => rfl⟩
  obtain ⟨h1, h2⟩ := ctx_far hf
  show (CTX + _).toNat + 8 ≤ _ ∧ ((CTX + _).toNat + 8 ≤ 0x200000 ∨ _) ∧ (_ ∨ 0x10000 ≤ (CTX + _).toNat)
  rw [h1]
  exact ⟨by omega, .inl (by omega), .inr (by omega)⟩

theorem sep_after : Separated Arch.x86 abiReal msA := by
  refine ⟨by decide +kernel, .inl (by decide +kernel), fun f hf => ?_, by decide +kernel, by decide +kernel, fun _ _ _ => rfl⟩
  obtain ⟨h1, h2⟩ := ctx_far hf
  show (CTX + _).toNat + 8 ≤ _ ∧ ((CTX + _).toNat + 8 ≤ 0x300000 ∨ _) ∧ (_ ∨ 0x10000 ≤ (CTX + _).toNat)
  rw [h1]
  exact ⟨by omega, .inl (by omega), .inr (by omega)⟩

theorem xExtra_word : ctxWord abiReal msB .xExtra = 0x880 ∧ ctxWord abiReal msA .xExtra = 0x880 := by
  decide +kernel

/-- The overflow buffer is where `XExtraPlaced` wants it, after the call as before. -/
theorem placed_after : XExtraPlaced abiReal msA := by
  refine ⟨by decide +kernel, .inl (by decide +kernel), fun f hf => .inr ?_⟩
  obtain ⟨h1, -⟩ := ctx_far hf
  show 0x1000 ≤ (CTX + _).toNat
  rw [h1]
  omega

theorem xsep_after : XExtraSep abiReal progG msA :=
  ⟨placed_after.1, placed_after.2.1, placed_after.2.2, fun _ _ h => (Option.some_ne_none _ h.symm).elim,
    fun _ _ h => (Option.some_ne_none _ h.symm).elim⟩

/-- The three words of the tuple do not fit before the call: the inline check at ops 20-23 fails. -/
theorem no_room_before : (ctxWord abiReal msB .heapLimit).toNat <
    (msB.m.regs Arch.x86.heapReg).toNat + 8 * (Arch.x86.arg msB.m 1).toNat := by decide +kernel

/-- The relocation of the step (`RelocFn`). -/
def moveW (w : BitVec 64) : BitVec 64 := if w = Xold then Xnew else w

/-! ## The contract and the row -/

/-- **(II) for the step.** -/
theorem gcAlloc_sem (runtime : Runtime Unit) {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)} :
    RtCollectSem Arch.x86 abiReal progG runtime
      (abiTable (W := Unit) Arch.x86 thunkOf unpack exportOf).signals rowG msB [] msA where
  ctxAddr := rfl
  excTrace _ := rfl
  liveX := rfl
  reloc := by
    have none_kept : ∀ h h' : HeapView, WordsKeep h h' [] [] :=
      fun _ _ => ⟨le_refl _, fun i w v hw => by simp at hw⟩
    refine ⟨fun l hl v hrep => ?_, none_kept _ _, none_kept _ _, none_kept _ _, none_kept _ _,
      fun k hk => (Nat.not_lt_zero k hk).elim⟩
    rcases mem_roots hl with rfl | rfl | rfl
    · rw [read_X] at hrep
      rw [read_X', hrep.functional repr_before]
      exact repr_after
    · rw [read_exc.1] at hrep
      rw [read_exc'.1, hrep.functional (repr_nil _)]
      exact repr_nil _
    · rw [read_exc.2] at hrep
      rw [read_exc'.2, hrep.functional (repr_nil _)]
      exact repr_nil _
  relocFn := by
    refine ⟨moveW, fun w hw => ite_eq_right ?_, fun l hl _ => ?_⟩
    · rintro rfl
      exact absurd hw (by decide)
    · rcases mem_roots hl with rfl | rfl | rfl
      · rw [read_X, read_X']; rfl
      · rw [read_exc.1, read_exc'.1]; rfl
      · rw [read_exc.2, read_exc'.2]; rfl
  sem := by
    refine ⟨(), ⟨rfl, rfl, by decide +kernel⟩, ?_⟩
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact ⟨[], none, Spec.Runtime.Fetches.done _, .nil, le_refl _, rfl, rfl⟩
  mboxCtl := ⟨rfl, .inl rfl, fun _ h => h⟩
  sep _ := sep_after
  off _ := ⟨fun _ _ h => (Option.some_ne_none _ h.symm).elim, fun _ h => (Bool.false_ne_true h).elim⟩
  bins _ := ⟨fun _ _ h => (Option.some_ne_none _ h.symm).elim,
    fun _ _ h => (Option.some_ne_none _ h.symm).elim⟩
  buf _ j hj _ := by
    left
    have hj' : j < 240 := hj
    unfold xExtraWord
    rw [xExtra_word.1, xExtra_word.2]
    refine low_kept ?_
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0x880 : BitVec 64).toNat = 0x880 from rfl]
    omega
  xsep _ := xsep_after
  xplaced _ := placed_after
  align _ := by decide +kernel

theorem kept_regs {r : Nat} (h : r ∈ rtKept Arch.x86 abiReal progG rowG msB) :
    r = 15 ∨ r = 3 ∨ r = 5 ∨ r = 12 := by
  simp only [rtKept, List.mem_cons, List.mem_filter] at h
  rcases h with h | ⟨h, -⟩
  · exact .inl h
  · exact .inr (by simpa [Arch.x86] using h)

/-- **`RowSem.gcAlloc` is satisfiable, with its whole row.** At the compiled `CallRt GcAlloc` of `g/1`
(`progG_gcAlloc`, its StackMap row `progG_roots`), with too little room for the words asked for, a thunk entry / return
pair and a process satisfy both halves of `RT-COLLECT-CONTRACT` and `RowSat` of the table's row. The step moves the
live `X` from one young block to another; both words represent `2^60`. -/
theorem gcAlloc_collect_consistent (runtime : Runtime Unit) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat)) (exportOf : Nat → Nat → Nat → Option (BitVec 64)) :
    let table := abiTable (W := Unit) Arch.x86 thunkOf unpack exportOf
    let row := table.row (.rt .GcAlloc)
    progG.opAt msB.func msB.m.pc = some (.CallRt .GcAlloc 2#u32) ∧
    (ctxWord abiReal msB .heapLimit).toNat <
      (msB.m.regs Arch.x86.heapReg).toNat + 8 * (Arch.x86.arg msB.m 1).toNat ∧
    X86RtThunk (rtKept Arch.x86 abiReal progG row msB) (RtWritable Arch.x86 abiReal progG row msB) tG tG' ∧
    RtCollectSem Arch.x86 abiReal progG runtime table.signals row msB [] msA ∧
    RowSat Arch.x86 abiReal progG runtime table.signals row msB [] msA ∧
    (msB.read (.slot SP) ≠ msA.read (.slot SP) ∧
      FullRepr (heapView Arch.x86 progG msB) (msB.read (.slot SP)) (.int (2 ^ 60)) ∧
      FullRepr (heapView Arch.x86 progG msA) (msA.read (.slot SP)) (.int (2 ^ 60))) := by
  intro table row
  have hsem := gcAlloc_sem runtime (thunkOf := thunkOf) (unpack := unpack) (exportOf := exportOf)
  refine ⟨rfl, no_room_before, ⟨?_, by decide +kernel, fun r hr => ?_, fun a ha => ?_⟩, hsem, ?_, ?_⟩
  · show RA.toNat = _
    decide +kernel
  · rcases kept_regs hr with rfl | rfl | rfl | rfl <;> rfl
  · -- A byte the helper changed: either the call had not changed it, or it is the pushed return address.
    by_cases h : tG'.mem a = Mb a
    · have hcall : wr Mb [(SP - 8, RA)] a ≠ Mb a := fun h' => ha (h.trans h'.symm)
      obtain ⟨e, he, hin⟩ := wr_ne (by decide +kernel) hcall
      rw [List.mem_singleton] at he
      subst he
      have h1 : (0x7ff8 : Nat) ≤ a.toNat := hin.1
      have h2 : a.toNat < 0x7ff8 + 8 := hin.2
      exact .inl ⟨by show 0x1000 ≤ a.toNat; omega, by show a.toNat < 0x8000; omega⟩
    · exact changed_writable h
  · refine x86_collect_rowSat rowG rfl rfl rfl msB tG' procA [] rfl rfl sep_before (by decide +kernel)
      (by decide +kernel) (fun p hp => ?_) (fun f g hf hg hne => ?_) rfl
      (fun r hr => by rcases kept_regs hr with rfl | rfl | rfl | rfl <;> rfl)
      (fun a ha => changed_writable ha) hsem
    · rcases mem_roots hp with h | h | h <;> cases h
      · exact .inl (by decide +kernel)
      · exact .inr ⟨.excReason, .inl rfl, trivial, rfl⟩
      · exact .inr ⟨.excTrace, .inr (.inl rfl), trivial, rfl⟩
    · show (CTX + _).toNat + 8 ≤ (CTX + _).toNat ∨ (CTX + _).toNat + 8 ≤ (CTX + _).toNat
      rw [ctx_toNat f hf, ctx_toNat g hg]
      have := abiOk_real.apart f g hne hf hg
      omega
  · rw [read_X, read_X']
    exact ⟨by decide, repr_before, repr_after⟩

end BeamcProofs.Sim.X86GcAllocWitness

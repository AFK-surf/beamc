import BeamcProofs.Top.MakeFunObject
import BeamcProofs.Sim.MachToIsa.X86GcAllocWitness

/-!
# Witness of `RowSem.makeFun` at a compiled `MakeFun` (`CUT-WITNESS`, R10, x86-64)

`makeFun_consistent`: at op 9 of `make/1` in the object the production driver writes for `closure.beam` with
`--certified --cut-switch` (`Top/MakeFunObject.lean`), a thunk entry / return pair and a process satisfy both halves of
`RT-COLLECT-CONTRACT` and the whole `RowSat` of the table's own `MakeFun` row, for the program the object describes. So
the row `CUT-SWITCH` admits is satisfiable where it is used, with a lambda table the compiler wrote.

* **Before** (`msB`): `X` is a bignum, `2^60`, in the young generation `[0x200000, 0x200010)`; its pointer is in
  `ctx.x_regs[0]`, where op 5 stores the capture. `rsi` is the lambda's x-entry (445), `rdx` its one argument, `rcx` its
  one capture (ops 6 to 8). The lambda's `FunEntry` (`program.rs`) is outside the young generation, in `proc.off`.
* **After** (`msA`): the three words of the closure at the old heap top, `[header][FunEntry][X]`, and in `rax` the
  boxed pointer to them, which represents the closure of `make/1`'s lambda (`-make/1-fun-0-`, arity 1) with the capture
  `2^60`. There was room, so nothing was collected and no root moves.

## What it does not show

* That beamrt behaves like this (trusted, `META-RT`; probed by machev-probe's `cutrt`), or that a run from the boot
  reaches this state: it is chosen, as the other witnesses' are.
* A `MakeFun` that collects: `X86GcAllocWitness` has the collection.
* The stack and `ctx` addresses are `X86YieldWitness`'s. The `FunEntry`'s words are the ones `FullRepr.closure` reads
  (offsets 0, 8, 24 and 32; `uniq`, the high half of the last, is 0); its `name`, at offset 16, is left out.
-/

namespace BeamcProofs.Top.MakeFunWitness

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.F0.AbiWitness
open BeamcProofs.Sim.X86YieldWitness (CTX SP FL ctx_toNat)
open BeamcProofs.Sim.X86GcAllocWitness (wr wr_ne big_repr repr_nil ctxOff_le ctx_far)
open BeamcProofs.Top.LoadsImageWitness (bootRetBV)
open BeamcProofs.Top.MakeFunObject

set_option maxRecDepth 100000

/-- The table's own row of `CallRt MakeFun`. -/
def rowM : AbiRow := osBodyRow true true [] (fun _ => 0) .makeFun

theorem rowM_table : (tblMk Unit).row (.rt .MakeFun) = rowM := rfl

/-! ## The state at the call -/

/-- Where the call returns: byte 37 of the object's code (`makeFun_op`). -/
def RET : BitVec 64 := 37

/-- `X`: the boxed pointer to the bignum at `0x200000`. -/
def Xw : BitVec 64 := 0x200002

/-- The memory at the call op: the bignum `2^60` (header, limb), the `ctx` words, the capture in `x_regs[0]`, the
return address of `make/1`, and the lambda's `FunEntry` at `0x400000`. -/
def Mb : Memory := wr (fun _ => 0)
  [(0x200000, 0x48), (0x200008, 0x1000000000000000), (CTX + 0x08, 0x200400), (CTX + 0x10, 0x6000),
    (CTX + 0x38, 0x1B), (CTX + 0x40, 0x1B), (CTX + 0x68, Xw), (CTX + 0xe8, 0x880), (SP + 8, bootRetBV),
    (0x400000, 445), (0x400008, 1995), (0x400018, 0x100000001), (0x400020, 0)]

/-- The registers at the call: SP, `ctx`, the heap top, the reductions, and what ops 1 and 6 to 8 left in `rax`, `rsi`,
`rdx` and `rcx`. -/
def Rb : Nat → BitVec 64
  | 0 => Xw
  | 1 => 1
  | 2 => 1
  | 4 => SP
  | 6 => 445
  | 7 => Xw
  | 13 => 0x200010
  | 14 => 99
  | 15 => CTX
  | _ => 0

/-- The `FunEntry` of the lambda `(31, 0)`: its x-entry, its module, its one argument and one capture, its index. -/
def funEntry : Mem := fun a =>
  if a = 0x400000 then some 445
  else if a = 0x400008 then some (encodeAtom 31)
  else if a = 0x400018 then some (UInt64.ofNat (1 + 1 * 2 ^ 32))
  else if a = 0x400020 then some (UInt64.ofNat (0 + 0 * 2 ^ 32))
  else none

def procB : Proc Unit where
  ctxAddr := CTX
  youngLo := 0x200000
  off := funEntry
  bins _ := none
  excTrace := []
  mbox := {}
  pid := ⟨0, 0, 0, 0⟩
  dict := []
  peers := []
  pendingExit := none
  liveX := 0
  world := ()

/-- The Mach state at the `CallRt MakeFun`. -/
noncomputable def msB : State Unit where
  m := { pc := 9, regs := Rb, flags := none, mem := Mb, env := progMk.consts 0 }
  func := 0
  frames := []
  outcome := .running
  stackTop := 0x10000
  stackLo := 0x1000
  entered := true
  proc := procB

/-! ## The thunk's entry and return -/

/-- The thunk entry (after the site's `call`, whose relocation is at 33, `reloc_makeFun`). -/
def tM : X86St :=
  { pc := externPc 33, r := Function.update Rb 4 (SP - 8), flags := FL, mem := Mb.write64 (SP - 8) RET }

/-- The `ctx` words the helper writes: the synchronised fields. -/
def ctxPost : List (CtxField × BitVec 64) :=
  [(.heapTop, 0x200028), (.savedPc, RET), (.savedSp, SP), (.redsLeft, 99)]

/-- The closure: its header, the `FunEntry`, the capture. -/
def heapPost : List (BitVec 64 × BitVec 64) :=
  [(0x200010, 0x94), (0x200018, 0x400000), (0x200020, Xw)]

/-- Every write of the helper. -/
def post : List (BitVec 64 × BitVec 64) :=
  ctxPost.map (fun e => (CTX + BitVec.ofNat 64 (abiReal.ctxOff e.1), e.2)) ++ heapPost

/-- The registers at the return: the closure in `rax`, SP, `ctx`, the new heap top and the reductions; the others
clobbered. -/
def Ra : Nat → BitVec 64
  | 0 => 0x200012
  | 4 => SP
  | 13 => 0x200028
  | 14 => 99
  | 15 => CTX
  | _ => 0

/-- The return to compiled code. -/
def tM' : X86St := { tM with pc := RET.toNat, r := Ra, mem := wr tM.mem post }

/-- The Mach state after the row. -/
noncomputable def msA : State Unit := { msB with m := x86GrowM msB.m tM', proc := procB }

/-! ## What the writes touch -/

/-- Every byte the step changes (the pushed return address included) lies in one of the writes' words. -/
theorem changed {a : BitVec 64} (h : tM'.mem a ≠ Mb a) :
    ∃ e ∈ post ++ [(SP - 8, RET)], InWord e.1 a :=
  wr_ne (m := Mb) (l := post ++ [(SP - 8, RET)]) (by decide +kernel) h

theorem ctxPost_ok : ∀ e ∈ ctxPost, CtxReal abiReal e.1 ∧ rowM.ctxWrites e.1 = true := by
  intro e he
  simp only [ctxPost, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact ⟨trivial, rfl⟩

/-- **The roots at the call**: the two exception words; the site's stack-map row has none, and `make/1` has no caller
in compiled code. -/
theorem roots_eq : machRoots Arch.x86 abiReal progMk msB 10 0 rowM.ctxWrites =
    [.slot (CTX + 0x38), .slot (CTX + 0x40)] := by decide +kernel

theorem mem_roots {l : MachEv.Loc}
    (h : l ∈ machRoots Arch.x86 abiReal progMk msB (msB.m.pc + 1) (rowM.liveX msB.m) rowM.ctxWrites) :
    l = .slot (CTX + 0x38) ∨ l = .slot (CTX + 0x40) := by
  have h' : l ∈ machRoots Arch.x86 abiReal progMk msB 10 0 rowM.ctxWrites := h
  rw [roots_eq] at h'
  simpa using h'

/-- A word of the heap, outside the stack and past every `ctx` word, may be written. -/
theorem heap_writable {p a : BitVec 64} (hp : 0x200000 ≤ p.toNat) (h : InWord p a) :
    RtWritable Arch.x86 abiReal progMk rowM msB a := by
  have ha := h.1
  refine .inr (.inr (.inr ⟨fun hs => ?_, fun f hf hin => ?_⟩))
  · have h2 : a.toNat < 0x10000 := hs.2
    omega
  · have h2 : a.toNat < (CTX + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 := hin.2
    rw [ctx_toNat f hf] at h2
    have := ctxOff_le hf
    omega

/-- **Every byte the step changes is one the row may write.** -/
theorem changed_writable {a : BitVec 64} (h : tM'.mem a ≠ Mb a) :
    RtWritable Arch.x86 abiReal progMk rowM msB a := by
  obtain ⟨e, he, hin⟩ := changed h
  simp only [post, List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with (⟨c, hc, rfl⟩ | hh) | rfl
  · obtain ⟨h1, h2⟩ := ctxPost_ok c hc
    exact .inr (.inl ⟨c.1, h1, h2, hin⟩)
  · refine heap_writable ?_ hin
    clear hin
    revert e
    decide +kernel
  · have h1 : (0x7ff8 : Nat) ≤ a.toNat := hin.1
    have h2 : a.toNat < 0x7ff8 + 8 := hin.2
    exact .inl ⟨by show 0x1000 ≤ a.toNat; omega, by show a.toNat < 0x8000; omega⟩

/-- Below the pushed return address nothing changes. -/
theorem low_kept {p : BitVec 64} (h : p.toNat + 8 ≤ 0x7ff8) : tM'.mem.read64 p = Mb.read64 p := by
  refine read64_keep (by omega) fun a _ h2 => ?_
  by_contra hne
  obtain ⟨e, he, hin⟩ := changed hne
  have hlow : ∀ e ∈ post ++ [(SP - 8, RET)], 0x7ff8 ≤ e.1.toNat := by decide +kernel
  have h3 := hlow e he
  have h4 := hin.1
  omega

/-! ## The values -/

/-- `X` is `2^60` before the call. -/
theorem capture_before : FullRepr (heapView Arch.x86 progMk msB) Xw (.int (2 ^ 60)) :=
  big_repr (p := 0x200000) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

/-- It still is after it. -/
theorem capture_after : FullRepr (heapView Arch.x86 progMk msA) Xw (.int (2 ^ 60)) :=
  big_repr (p := 0x200000) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

/-- **The word in `rax` after the call is the closure**: the lambda `(31, 0)` of one argument, over the capture
`2^60`. -/
theorem closure_after : FullRepr (heapView Arch.x86 progMk msA) (BitVec.ofNat 64 (0x200010 + 2))
    (.fn (.local 31 0 1) [.int (2 ^ 60)]) :=
  .closure (p := 0x200010) (fe := 0x400000) (hi := 0) (code := 445) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) lambdaCode_mk
    (.cons (w := 0x200002) (by decide +kernel) capture_after .nil)

theorem read_exc : msB.read (.slot (CTX + 0x38)) = 0x1B ∧ msB.read (.slot (CTX + 0x40)) = 0x1B := by
  decide +kernel
theorem read_exc' : msA.read (.slot (CTX + 0x38)) = 0x1B ∧ msA.read (.slot (CTX + 0x40)) = 0x1B := by
  decide +kernel

/-! ## Placement -/

theorem sep_before : Separated Arch.x86 abiReal msB := by
  refine ⟨by decide +kernel, .inl (by decide +kernel), fun f hf => ?_, by decide +kernel, by decide +kernel, fun _ _ _ => rfl⟩
  obtain ⟨h1, h2⟩ := ctx_far hf
  show (CTX + _).toNat + 8 ≤ _ ∧ ((CTX + _).toNat + 8 ≤ 0x200000 ∨ _) ∧ (_ ∨ 0x10000 ≤ (CTX + _).toNat)
  rw [h1]
  exact ⟨by omega, .inl (by omega), .inr (by omega)⟩

theorem sep_after : Separated Arch.x86 abiReal msA := by
  refine ⟨by decide +kernel, .inl (by decide +kernel), fun f hf => ?_, by decide +kernel, by decide +kernel, fun _ _ _ => rfl⟩
  obtain ⟨h1, h2⟩ := ctx_far hf
  show (CTX + _).toNat + 8 ≤ _ ∧ ((CTX + _).toNat + 8 ≤ 0x200000 ∨ _) ∧ (_ ∨ 0x10000 ≤ (CTX + _).toNat)
  rw [h1]
  exact ⟨by omega, .inl (by omega), .inr (by omega)⟩

theorem xExtra_word : ctxWord abiReal msB .xExtra = 0x880 ∧ ctxWord abiReal msA .xExtra = 0x880 := by
  decide +kernel

theorem limit_word : (ctxWord abiReal msB .heapLimit).toNat = 0x200400 ∧
    (ctxWord abiReal msA .heapLimit).toNat = 0x200400 := by decide +kernel

/-- The words of the heap outside the young generation: the `FunEntry`'s. -/
theorem off_cases {a : Nat} {x : UInt64} (h : ((funEntry a).orElse fun _ => progMk.literals a) = some x) :
    (a = 0x400000 ∧ x = 445) ∨ (a = 0x400008 ∧ x = encodeAtom 31) ∨
      (a = 0x400018 ∧ x = UInt64.ofNat (1 + 1 * 2 ^ 32)) ∨
      (a = 0x400020 ∧ x = UInt64.ofNat (0 + 0 * 2 ^ 32)) := by
  have lits : progMk.literals a = none := rfl
  rw [lits] at h
  unfold funEntry at h
  split at h
  · exact .inl ⟨by assumption, (Option.some.inj h).symm⟩
  split at h
  · exact .inr (.inl ⟨by assumption, (Option.some.inj h).symm⟩)
  split at h
  · exact .inr (.inr (.inl ⟨by assumption, (Option.some.inj h).symm⟩))
  split at h
  · exact .inr (.inr (.inr ⟨by assumption, (Option.some.inj h).symm⟩))
  · exact absurd h (by simp)

theorem off_range {a : Nat} {x : UInt64} (h : ((funEntry a).orElse fun _ => progMk.literals a) = some x) :
    0x400000 ≤ a ∧ a ≤ 0x400020 := by
  rcases off_cases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨by omega, by omega⟩

theorem off_before : OffInMem progMk msB := by
  intro a x h
  rcases off_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

theorem off_after : OffInMem progMk msA := by
  intro a x h
  rcases off_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

/-- The `FunEntry` lies apart from the young generation (up to a limit of `0x200400`), the stack and `ctx`. -/
theorem offSep_of {s : State Unit} (off : s.proc.off = funEntry) (ctx : s.proc.ctxAddr = CTX)
    (lim : (ctxWord abiReal s .heapLimit).toNat = 0x200400) (top : s.stackTop = 0x10000)
    (hca : ∀ a, s.proc.ctxAddrs a = false) :
    OffSeparated abiReal progMk s := by
  intro a ha
  rw [off] at ha
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨h1, h2⟩ := off_range hx
  refine ⟨by omega, .inr (by omega), .inr ?_, fun f hf => .inr ?_, fun _ b hb => (Bool.false_ne_true hb).elim, hca a⟩
  · rw [top]
    show 0x10000 ≤ a
    omega
  · obtain ⟨h3, h4⟩ := ctx_far hf
    rw [ctx, h3]
    omega

theorem offSep_before : OffSeparated abiReal progMk msB := offSep_of rfl rfl limit_word.1 rfl (fun _ => rfl)

theorem offSep_after : OffSeparated abiReal progMk msA := offSep_of rfl rfl limit_word.2 rfl (fun _ => rfl)

/-- The overflow buffer is where `XExtraPlaced` wants it, before the call and after it. -/
theorem placed_before : XExtraPlaced abiReal msB := by
  refine ⟨by decide +kernel, .inl (by decide +kernel), fun f hf => .inr ?_⟩
  obtain ⟨h1, -⟩ := ctx_far hf
  show 0x1000 ≤ (CTX + _).toNat
  rw [h1]
  omega

theorem placed_after : XExtraPlaced abiReal msA := by
  refine ⟨by decide +kernel, .inl (by decide +kernel), fun f hf => .inr ?_⟩
  obtain ⟨h1, -⟩ := ctx_far hf
  show 0x1000 ≤ (CTX + _).toNat
  rw [h1]
  omega

theorem xsep_before : XExtraSep abiReal progMk msB :=
  ⟨placed_before.1, placed_before.2.1, placed_before.2.2,
    fun a _ h => .inr (by have := (off_range h).1; show 0x1000 ≤ a; omega),
    fun _ _ h => (Option.some_ne_none _ h.symm).elim⟩

theorem xsep_after : XExtraSep abiReal progMk msA :=
  ⟨placed_after.1, placed_after.2.1, placed_after.2.2,
    fun a _ h => .inr (by have := (off_range h).1; show 0x1000 ≤ a; omega),
    fun _ _ h => (Option.some_ne_none _ h.symm).elim⟩

/-! ## The row -/

/-- **`RowSem.makeFun` for the step**: the closure of the lambda at the x-entry in `rsi`, function 3, over the capture
in `x_regs[0]`. -/
theorem makeFun_holds (runtime : Runtime Unit) :
    RowSem.makeFun.holds Arch.x86 abiReal progMk runtime msB [] () msA := by
  have modAtom : progMk.modAtom 3 = 31 := by decide +kernel
  have arity : (Arch.x86.arg msB.m 2).toNat = 1 := by decide +kernel
  have capture : xWord abiReal msB 0 = Xw := by decide +kernel
  refine ⟨rfl, rfl, 3, 0, [.int (2 ^ 60)], by decide +kernel, funIndexOf_mk, by decide +kernel, by decide,
    ?_, ?_, ?_⟩
  · show List.Forall₂ _ [xWord abiReal msB 0] _
    rw [capture]
    exact .cons capture_before .nil
  · rw [modAtom, arity]
    exact closure_after
  · rw [modAtom, arity]
    exact lambdaCode_mk.trans (by decide +kernel)

/-- **(II) for the step.** -/
theorem makeFun_sem (runtime : Runtime Unit) :
    RtCollectSem Arch.x86 abiReal progMk runtime (tblMk Unit).signals rowM msB [] msA where
  ctxAddr := rfl
  excTrace _ := rfl
  liveX := rfl
  reloc := by
    have none_kept : ∀ h h' : HeapView, WordsKeep h h' [] [] :=
      fun _ _ => ⟨le_refl _, fun i w v hw => by simp at hw⟩
    refine ⟨fun l hl v hrep => ?_, none_kept _ _, none_kept _ _, none_kept _ _, none_kept _ _,
      fun k hk => (Nat.not_lt_zero k hk).elim⟩
    rcases mem_roots hl with rfl | rfl
    · rw [read_exc.1] at hrep
      rw [read_exc'.1, hrep.functional (repr_nil _)]
      exact repr_nil _
    · rw [read_exc.2] at hrep
      rw [read_exc'.2, hrep.functional (repr_nil _)]
      exact repr_nil _
  relocFn := by
    refine ⟨fun w => w, fun _ _ => rfl, fun l hl _ => ?_⟩
    rcases mem_roots hl with rfl | rfl
    · rw [read_exc.1, read_exc'.1]
    · rw [read_exc.2, read_exc'.2]
  sem := by
    refine ⟨(), makeFun_holds runtime, ?_⟩
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact ⟨[], none, Spec.Runtime.Fetches.done _, .nil, le_refl _, rfl, rfl⟩
  mboxCtl := ⟨rfl, .inl rfl, fun _ h => h⟩
  sep _ := sep_after
  off _ := ⟨off_after, offSep_after⟩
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

theorem kept_regs {r : Nat} (h : r ∈ rtKept Arch.x86 abiReal progMk rowM msB) :
    r = 15 ∨ r = 3 ∨ r = 5 ∨ r = 12 := by
  simp only [rtKept, List.mem_cons, List.mem_filter] at h
  rcases h with h | ⟨h, -⟩
  · exact .inl h
  · exact .inr (by simpa [Arch.x86] using h)

/-- **`RowSem.makeFun` is satisfiable at a compiled `MakeFun`, with its whole row.** For `progMk`, which the driver's
`--cut-switch` object describes (`progOfImage_mk`), at the `CallRt MakeFun` of `make/1` (`makeFun_op`), where the
certified build's look-back reads the lambda, its arity and its capture count (`makeFun_site`) and the call is linked
(`link_mk`):

* the state meets the row's `pre`, and what `RowSat` takes of the state before a call: `Separated`, the heap outside the
  young generation in memory and apart, the overflow buffer apart;
* a thunk entry at the call's relocation and a return to the object's return address meet both halves of
  `RT-COLLECT-CONTRACT`, and the step meets `RowSat` of the table's row;
* the return register is the closure, over the value the capture had before. -/
theorem makeFun_consistent (runtime : Runtime Unit) :
    let row := (tblMk Unit).row (.rt .MakeFun)
    (ProgOfImage Arch.x86 objMk litsMk bootRetBV progMk (tblMk Unit) ∧
      BeamcProofs.Sim.F0.MakeFunLink progMk 0 3 31 0 1 1) ∧
    (progMk.opAt msB.func msB.m.pc = some (.CallRt .MakeFun 1#u32) ∧
      RelocAtX86 objMk.relocs 33 "beamrt_make_fun_thunk" ∧ tM.pc = externPc 33 ∧
      tM'.pc = (progMk.retAddr msB.func (msB.m.pc + 1)).toNat) ∧
    (row.sem.pre Arch.x86 abiReal progMk msB ∧ Separated Arch.x86 abiReal msB ∧ OffInMem progMk msB ∧
      OffSeparated abiReal progMk msB ∧ XExtraSep abiReal progMk msB) ∧
    X86RtThunk (rtKept Arch.x86 abiReal progMk row msB) (RtWritable Arch.x86 abiReal progMk row msB) tM tM' ∧
    RtCollectSem Arch.x86 abiReal progMk runtime (tblMk Unit).signals row msB [] msA ∧
    RowSat Arch.x86 abiReal progMk runtime (tblMk Unit).signals row msB [] msA ∧
    (FullRepr (heapView Arch.x86 progMk msB) (ctxWord abiReal msB (.xReg 0)) (.int (2 ^ 60)) ∧
      FullRepr (heapView Arch.x86 progMk msA) (msA.m.regs Arch.x86.retReg)
        (.fn (.local 31 0 1) [.int (2 ^ 60)])) := by
  intro row
  have hsem := makeFun_sem runtime
  refine ⟨⟨progOfImage_mk Unit, link_mk⟩, ⟨makeFun_op.1, reloc_makeFun, rfl, by decide +kernel⟩,
    ⟨RowSem.pre_of_holds (makeFun_holds runtime), sep_before, off_before, offSep_before, xsep_before⟩,
    ⟨?_, by decide +kernel, fun r hr => ?_, fun a ha => ?_⟩, hsem, ?_, ?_, closure_after⟩
  · show RET.toNat = _
    decide +kernel
  · rcases kept_regs hr with rfl | rfl | rfl | rfl <;> rfl
  · -- A byte the helper changed: either the call had not changed it, or it is the pushed return address.
    by_cases h : tM'.mem a = Mb a
    · have hcall : wr Mb [(SP - 8, RET)] a ≠ Mb a := fun h' => ha (h.trans h'.symm)
      obtain ⟨e, he, hin⟩ := wr_ne (by decide +kernel) hcall
      rw [List.mem_singleton] at he
      subst he
      have h1 : (0x7ff8 : Nat) ≤ a.toNat := hin.1
      have h2 : a.toNat < 0x7ff8 + 8 := hin.2
      exact .inl ⟨by show 0x1000 ≤ a.toNat; omega, by show a.toNat < 0x8000; omega⟩
    · exact changed_writable h
  · refine x86_collect_rowSat rowM rfl rfl rfl msB tM' procB [] rfl rfl sep_before (by decide +kernel)
      (by decide +kernel) (fun p hp => ?_) (fun f g hf hg hne => ?_) rfl
      (fun r hr => by rcases kept_regs hr with rfl | rfl | rfl | rfl <;> rfl)
      (fun a ha => changed_writable ha) hsem
    · rcases mem_roots hp with h | h <;> cases h
      · exact .inr ⟨.excReason, .inl rfl, trivial, rfl⟩
      · exact .inr ⟨.excTrace, .inr (.inl rfl), trivial, rfl⟩
    · show (CTX + _).toNat + 8 ≤ (CTX + _).toNat ∨ (CTX + _).toNat + 8 ≤ (CTX + _).toNat
      rw [ctx_toNat f hf, ctx_toNat g hg]
      have := abiOk_real.apart f g hne hf hg
      omega
  · have capture : ctxWord abiReal msB (.xReg 0) = Xw := by decide +kernel
    rw [capture]
    exact capture_before

end BeamcProofs.Top.MakeFunWitness

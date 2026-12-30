import BeamcProofs.Sim.MachToIsa.X86GcAllocWitness
import BeamcProofs.Top.ThunkReturnLive
import BeamcProofs.Top.R10.SaveSlotObject

/-!
# A collection that moves a caller's root in its callee's save slot (`CSR-SAVESLOT-NONDEGENERATE`, x86-64)

The callee `g/2` saves `rbx`, in which its caller `f/2` keeps a live term, so a collection inside `g/2` must update
the word in `g/2`'s save slot. `saveSlot_moves` gives, on the object the driver writes for `saveslot.beam`
(`Top/R10/SaveSlotObject.lean`), one runtime that satisfies `ThunkReturnX86` for every program `ProgOfImage` allows,
as the headline's `ThunkReturnAllX86` asks, and one state at `g/2`'s call of the collector where a collection changes
that word: the cell `[[]]` is copied to the heap top, and the slot and `rbx` get the copy's address. The runtime
answers for every state and every call site the clause allows; anywhere but at that entry it fail-stops.

What this does not show:
- **No run reaches the state.** It is written down, not reached from the boot: its registers, stack and heap are
  chosen.
- **The runtime is not beamrt.** It copies one cell and leaves the old one as it was, with no forwarding word, and
  there was room in the young generation before the collection. `ThunkReturnX86` asks for neither.
-/

namespace BeamcProofs.Top.R10.SaveSlotCollect

open Aeneas Aeneas.Std Result
open beamc_core
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal abiOk_real)
open BeamcProofs.Sim.X86YieldWitness (CTX SP FL ctx_toNat)
open BeamcProofs.Sim.X86GcAllocWitness (wr ctxOff_le ctx_far)
open BeamcProofs.Sim.VerifyLocalX86 (rt_u32_add rt_u32_sub thunk_first_func_id)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Top.OpFactsX86Cert (symOfId thunkIdOf rtIdOf growId x86CalleeSym)
open BeamcProofs.Top.LoadsImageWitness (bootRetBV bootRetNat noLiterals runtimeF0 landingReturn landingExit)
open BeamcProofs.Top.ThunkReturnLive
open BeamcProofs.Top.R10.SaveSlotObject (objS progS tblS progOfImage_saveSlot caller_root_in_save_slot)

set_option maxRecDepth 100000

variable {dataAddr : String → Option (BitVec 64)}

/-! ## The callee of a relocation to the collector's thunk -/

/-- The symbol of `CallRt GcAlloc`'s thunk. -/
def gcSym : String := "beamrt_gc_alloc_thunk"

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- No native thunk kind's symbol is `gcSym`. -/
theorem thunk_not_gc (k : ThunkKind)
    (h : abi_names.native_thunk.thunk_symbol (thunkIdOf k) = ok (some gcSym)) : False := by
  cases k <;>
  (unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol
     thunkIdOf at h
   rw [thunk_first_func_id] at h
   simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
     UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
     alloc.string.String.Insts.CoreConvertFromShared0Str.from, gcSym, strText_toStr] at h)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `GcAlloc`'s id names `gcSym`. -/
theorem nt_of_gcSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some gcSym)) : nt = .GcAlloc := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, gcSym, strText_toStr] at h2)

theorem symOfId_zero_ne_gc : symOfId 0#u32 ≠ gcSym := by
  intro h
  have := thunk_symbol_of_symOfId h (by decide)
  rw [thunk_symbol_zero] at this
  exact absurd (Result.ok_injective this) (by simp)

/-- **The callee of a relocation to `gcSym` is `CallRt GcAlloc`.** -/
theorem x86CalleeSym_gc_inj (c : Callee) (h : x86CalleeSym c = gcSym) : c = .rt .GcAlloc := by
  cases c with
  | thunk k => exact (thunk_not_gc k (thunk_symbol_of_symOfId h (by decide))).elim
  | rt s =>
    change symOfId (rtIdOf s) = gcSym at h
    by_cases hex : ∃ nt g, abi_names.native_thunk.NativeThunk.from_rt s = ok nt ∧
        abi_names.native_thunk.NativeThunk.func_id nt = ok g
    · obtain ⟨nt, g, h1, h2⟩ := hex
      rw [rtIdOf_eq h1 h2] at h
      have := nt_of_gcSym nt h2 (thunk_symbol_of_symOfId h (by decide))
      subst this
      cases s <;> first | rfl | (simp [abi_names.native_thunk.NativeThunk.from_rt] at h1)
    · exfalso
      have : rtIdOf s = 0#u32 := by
        unfold rtIdOf
        rw [dite_eq_right_of_eq_false (eq_false hex)]
      rw [this] at h
      exact symOfId_zero_ne_gc h
  | grow =>
    exfalso
    change symOfId growId = gcSym at h
    by_cases hex : ∃ g, abi_names.native_thunk.NativeThunk.func_id .GrowStack = ok g
    · have e : growId = hex.choose := by
        unfold growId
        rw [dite_eq_left_of_eq_true (eq_true hex)]
      rw [e] at h
      have := nt_of_gcSym _ hex.choose_spec (thunk_symbol_of_symOfId h (by decide))
      cases this
    · have : growId = 0#u32 := by
        unfold growId
        rw [dite_eq_right_of_eq_false (eq_false hex)]
      rw [this] at h
      exact symOfId_zero_ne_gc h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- `CallRt GcAlloc`'s thunk is `beamrt_gc_alloc_thunk`. -/
theorem gc_callee_sym : x86CalleeSym (.rt .GcAlloc) = gcSym := by
  have hrt : abi_names.native_thunk.NativeThunk.from_rt .GcAlloc = ok .GcAlloc := by
    unfold abi_names.native_thunk.NativeThunk.from_rt; rfl
  obtain ⟨g, hg⟩ : ∃ g, abi_names.native_thunk.NativeThunk.func_id .GcAlloc = ok g := by
    unfold abi_names.native_thunk.NativeThunk.func_id
    rw [thunk_first_func_id]
    simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
      rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
      Result.ofOption, lift, IScalar.hcast_val_eq]
  have hid := rtIdOf_eq hrt hg
  change symOfId (rtIdOf .GcAlloc) = gcSym
  rw [hid]
  suffices hS : abi_names.native_thunk.thunk_symbol g = ok (some gcSym) by
    have hex : ∃ S, abi_names.native_thunk.thunk_symbol g = ok (some S) := ⟨_, hS⟩
    unfold symOfId
    rw [dite_eq_left hex]
    exact Option.some.inj (Result.ok_injective (hex.choose_spec.symm.trans hS))
  unfold abi_names.native_thunk.NativeThunk.func_id at hg
  rw [thunk_first_func_id] at hg
  simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
    rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
    Result.ofOption, lift, IScalar.hcast_val_eq] at hg
  subst hg
  unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol
  rw [thunk_first_func_id]
  simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
    UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
    alloc.string.String.Insts.CoreConvertFromShared0Str.from, gcSym, strText_toStr]

/-! ## The object -/

/-- No two relocations of the object at one offset name different symbols. -/
theorem relocs_S : (objS.relocs.all fun a => objS.relocs.all fun b =>
    a.offset.val != b.offset.val || a.symbol == b.symbol) = true := by
  decide +kernel

theorem relocSym_S {off : Nat} {S T : String} (h1 : RelocAtX86 objS.relocs off S)
    (h2 : RelocAtX86 objS.relocs off T) : S = T := by
  obtain ⟨r1, m1, o1, s1, -, -⟩ := h1
  obtain ⟨r2, m2, o2, s2, -, -⟩ := h2
  have h := List.all_eq_true.mp (List.all_eq_true.mp relocs_S r1 m1) r2 m2
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd (o1.trans o2.symm) (by simpa using h)
  · exact s1.symm.trans ((beq_iff_eq.mp h).trans s2)

/-- `g/2`'s call of the collector (op 44) is the relocation at 308. -/
theorem reloc_308 : RelocAtX86 objS.relocs 308 gcSym :=
  ⟨⟨308#u32, "beamrt_gc_alloc_thunk", .X86PcRel32, (-4)#i64⟩, List.mem_of_getElem? (i := 5) rfl, rfl, rfl, rfl, rfl⟩

/-- No reduction site of the object is an external address. -/
theorem redsSites_S (off : Nat) : objS.redsSites (externPc off) = none := by
  have ne : ∀ n, n < 1000 → (n == externPc off) = false := by
    intro n hn
    rw [beq_eq_false_iff_ne]
    unfold externPc
    omega
  change (([(25, 1), (191, 1), (339, 1), (629, 1), (700, 1)] : List (Nat × Nat)).find?
    (fun s => s.1 == externPc off)).map (·.2) = none
  simp [List.find?, ne 25 (by decide), ne 191 (by decide), ne 339 (by decide), ne 629 (by decide),
    ne 700 (by decide)]

theorem textLe_S : objS.text.length ≤ 2 ^ 64 := by
  have h : objS.text.length < 100000 := by decide +kernel
  omega

/-- The row at `g/2`'s call: `rbx` and the slot at `SP`, in a frame of 24 bytes. -/
theorem row_312 : objRows Arch.x86 objS 312 = some (24, [.reg 3, .slot 0]) := by decide +kernel
/-- That row says the frame saved `rbx`. -/
theorem mask_312 : (objS.stackMap 312).map (fun e => (savedCsrs Arch.x86.csrs (rowCsrMask e), e.frame_size.val)) =
    some ([3], 24) := by decide +kernel
/-- The row at `f/2`'s call of `g/2`: `rbx`, in a frame of 24 bytes. -/
theorem row_48 : objRows Arch.x86 objS 48 = some (24, [.reg 3]) := by decide +kernel
/-- The boot landing has no row: the walk ends there. -/
theorem row_boot : objRows Arch.x86 objS bootRetBV.toNat = none := by decide +kernel

/-! ## The state at the call -/

/-- `X`, `f/2`'s root, before: the list pointer to the cell at `0x200000`. -/
def Xold : BitVec 64 := 0x200001
/-- `X` after: the list pointer to its copy at the old heap top, `0x200010`. -/
def Xnew : BitVec 64 := 0x200011

/-- The memory at the call: the cell `[[]]`, the `ctx` words, `g/2`'s frame at `SP` (its spilled value, a free slot, the
saved `rbx`), the return address into `f/2` (48), `f/2`'s frame at `SP + 32`, and its return address, the boot's. -/
def memS : Memory := wr (fun _ => 0)
  [(0x200000, 0x1B), (0x200008, 0x1B),
    (CTX + 0x08, 0x200400), (CTX + 0x10, 0x6000), (CTX + 0x38, 0x1B), (CTX + 0x40, 0x1B), (CTX + 0xe8, 0x880),
    (SP, 0x1B), (SP + 8, 0x1B), (SP + 16, Xold), (SP + 24, 48),
    (SP + 32, 0x1B), (SP + 40, 0x1B), (SP + 48, 0x1B), (SP + 56, bootRetBV)]

/-- The registers at the call: `g/2`'s second argument, the same `X`, in `rbx`; two words asked for in `rsi`. -/
def regsS : Nat → BitVec 64
  | 0 => 0x1B
  | 3 => Xold
  | 4 => SP
  | 6 => 2
  | 7 => CTX
  | 13 => 0x200010
  | 14 => 100
  | 15 => CTX
  | _ => 0

/-- The process: the cell is its young generation. -/
def procS : Proc Unit where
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

/-- The state at op 44 of `g/2` (function 1), called from op 15 of `f/2` (function 0), called from the boot. -/
noncomputable def msS : MachEv.State Unit where
  m := { pc := 44, regs := regsS, flags := none, mem := memS, env := progS.consts 1 }
  func := 1
  frames := [⟨0, 16, SP + 24⟩]
  outcome := .running
  stackTop := 0x10000
  stackLo := 0x1000
  entered := true
  proc := procS

/-- The thunk's entry: the call pushed 312. -/
def tS : X86St :=
  { pc := externPc 308, r := Function.update regsS 4 (SP - 8), flags := FL, mem := memS.write64 (SP - 8) 312 }

/-! ## The collection -/

/-- What the collection writes: the copy of the cell at the heap top, and `X` in the save slot. -/
def moved (m : Memory) : Memory :=
  ((m.write64 0x200010 0x1B).write64 0x200018 0x1B).write64 (SP + 16) Xnew

/-- **The runtime's collection and return** from the entry `s`: the cell `rbx` points at is copied to the heap top,
the two roots that hold `X` (`rbx` and the save slot, 24 bytes above the pushed address) get the new pointer, the heap
top moves past the copy, and the pushed address is popped. -/
def collect (s : X86St) : X86St :=
  { pc := (s.mem.read64 (s.r 4)).toNat
    r := Function.update (Function.update (Function.update s.r 4 (s.r 4 + 8)) 3 (s.r 13 + 1)) 13 (s.r 13 + 16)
    flags := s.flags
    mem := ((s.mem.write64 (s.r 13) (s.mem.read64 (s.r 3 - 1))).write64 (s.r 13 + 8)
      (s.mem.read64 (s.r 3 + 7))).write64 (s.r 4 + 24) (s.r 13 + 1) }

theorem collect_pc : (collect tS).pc = 312 := by decide +kernel

theorem collect_mem : (collect tS).mem = moved tS.mem := by
  have a1 : tS.mem.read64 (tS.r 3 - 1) = 0x1B := by decide +kernel
  have a2 : tS.mem.read64 (tS.r 3 + 7) = 0x1B := by decide +kernel
  show ((tS.mem.write64 (tS.r 13) (tS.mem.read64 (tS.r 3 - 1))).write64 (tS.r 13 + 8)
      (tS.mem.read64 (tS.r 3 + 7))).write64 (tS.r 4 + 24) (tS.r 13 + 1) = _
  rw [a1, a2]
  rfl

/-- The model: at the entry `tS` the collection, elsewhere at a thunk entry a stop; the landing's return and exit. -/
noncomputable def abiCollect : EventABI X86St Unit where
  definingModule _ := 0
  bifAt _ := none
  resumeBif _ _ _ := False
  gcAt s words t := s = tS ∧ words = 0 ∧ t = collect s
  exitAt := landingExit
  returnAt := landingReturn
  otherEvent _ _ _ _ _ := False
  failStopAt s := (∃ off sym, s.pc = externPc off ∧ RelocAtX86 objS.relocs off sym) ∧ s ≠ tS

/-! ## What the collection leaves alone -/

theorem moved_read {m : Memory} {x : BitVec 64} (hx : x.toNat + 8 ≤ 2 ^ 64)
    (h : x.toNat + 8 ≤ 0x8010 ∨ (0x8018 ≤ x.toNat ∧ x.toNat + 8 ≤ 0x200010) ∨ 0x200020 ≤ x.toNat) :
    (moved m).read64 x = m.read64 x := by
  have e1 : (SP + 16).toNat = 0x8010 := by decide
  have e2 : (0x200018 : BitVec 64).toNat = 0x200018 := by decide
  have e3 : (0x200010 : BitVec 64).toNat = 0x200010 := by decide
  unfold moved
  rw [read64_far hx (by rw [e1]; omega) (by rw [e1]; omega), read64_far hx (by rw [e2]; omega) (by rw [e2]; omega),
    read64_far hx (by rw [e3]; omega) (by rw [e3]; omega)]

theorem moved_byte {m : Memory} {x : BitVec 64}
    (h : x.toNat + 1 ≤ 0x8010 ∨ (0x8018 ≤ x.toNat ∧ x.toNat + 1 ≤ 0x200010) ∨ 0x200020 ≤ x.toNat) :
    (moved m) x = m x := by
  have e1 : (SP + 16).toNat = 0x8010 := by decide
  have e2 : (0x200018 : BitVec 64).toNat = 0x200018 := by decide
  have e3 : (0x200010 : BitVec 64).toNat = 0x200010 := by decide
  unfold moved
  rw [byte_far (by rw [e1]; omega) (by rw [e1]; omega), byte_far (by rw [e2]; omega) (by rw [e2]; omega),
    byte_far (by rw [e3]; omega) (by rw [e3]; omega)]

/-! ## A list pointer's cell -/

/-- A word with the list tag that represents a value is a pointer to a cell. -/
theorem cons_of_list {h : HeapView} {w : BitVec 64} {v : FullVal} (tag : w.toNat % 4 = 1) (r : FullRepr h w v) :
    ∃ p hw tw hv tv, p % 8 = 0 ∧ p < 2 ^ 64 ∧ w.toNat = p + 1 ∧ h.stable p = some hw ∧ h.stable (p + 8) = some tw ∧
      FullRepr h (BitVec.ofNat 64 hw.toNat) hv ∧ FullRepr h (BitVec.ofNat 64 tw.toNat) tv ∧ v = .cons hv tv := by
  have box : ∀ p, p % 8 = 0 → p < 2 ^ 64 → (BitVec.ofNat 64 (p + 2)).toNat % 4 ≠ 1 := by
    intro p al lt
    rw [bv_ptr_toNat al lt (by decide)]
    omega
  cases r with
  | legacy r hc =>
    exfalso
    obtain ⟨o, ro, rfl⟩ := r
    have t : (wordU w).toNat % 4 = 1 := by
      unfold wordU
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt w.isLt]
      exact tag
    have box' : ∀ p, p % 8 = 0 → p < 2 ^ 64 → (UInt64.ofNat (p + 2)).toNat % 4 ≠ 1 := by
      intro p al lt
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show p + 2 < 2 ^ 64 by omega)]
      omega
    generalize wordU w = u at ro t
    cases ro with
    | @small n _ =>
      have := encodeSmall_toNat_mod n
      omega
    | atom hn =>
      rw [encodeAtom_toNat _ hn] at t
      omega
    | nil => exact absurd t (by decide)
    | pid hn =>
      rw [encodePid_toNat _ hn] at t
      omega
    | cons => simp [FullVal.ofVal, isCell] at hc
    | tuple => simp [FullVal.ofVal, isCell] at hc
    | float al lt => exact box' _ al lt t
    | bignum al lt => exact box' _ al lt t
  | cons al lt hh ht rh rt => exact ⟨_, _, _, _, _, al, lt, bv_ptr_toNat al lt (by decide), hh, ht, rh, rt, rfl⟩
  | port hn =>
    exfalso
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at tag
    omega
  | _ => exact absurd tag (box _ (by assumption) (by assumption))

/-! ## The row -/

/-- The table's row of `CallRt GcAlloc`. -/
def rowGc : AbiRow := osBodyRow true true [] (fun _ => 0) .gcAlloc

/-- The state after the collection. -/
def afterOf (prog : Prog) (s : MachEv.State Unit) : MachEv.State Unit :=
  { s with m := { pc := s.m.pc + 1, regs := (collect tS).r, flags := none, mem := moved tS.mem,
                  mulOverflow := none, xflags := none, env := prog.consts s.func } }

/-- A return point with roots follows a call with a safepoint. -/
theorem safeAt {prog : Prog} {tbl : AbiTable Unit} (hp : ProgOfImage Arch.x86 objS noLiterals bootRetBV prog tbl)
    {g k : Nat} (h : (prog.stackRoots g (k + 1)).isSome) : SafepointCallAt prog g k := by
  obtain ⟨j, e, safe⟩ := hp.safepoint g (k + 1) h
  obtain rfl := Nat.succ.inj e
  exact safe

/-- What `THUNK-RETURN` gives about a state related to the entry `tS`. -/
structure Related (prog : Prog) (s : MachEv.State Unit) : Prop where
  running : s.outcome = .running
  sep : Separated Arch.x86 abiReal s
  ctx : s.m.regs 15 = s.proc.ctxAddr
  lo : s.stackLo.toNat + 8 ≤ (s.m.regs 4).toNat
  entered : s.entered = true ∨ prog.frameSize s.func = 0
  safe : (prog.stackRoots s.func (s.m.pc + 1)).isSome → SafepointCallAt prog s.func s.m.pc
  chain : GcChain Arch.x86 prog (objRows Arch.x86 objS) s.m.pc s
  roots : RootsInStack Arch.x86 prog s
  inMem : InMem abiReal prog s
  enter : X86RtEnter prog [] s tS

section Related

variable {prog : Prog} {tbl : AbiTable Unit} {s : MachEv.State Unit}

theorem Related.sp (h : Related prog s) : s.m.regs 4 = SP := by
  have e : SP - 8 = s.m.regs 4 - 8 := h.enter.1
  have := congrArg (· + 8) e
  simpa using this.symm

theorem Related.reg (h : Related prog s) {r : Nat} (lt : r < 16) (ne : r ≠ 4) : s.m.regs r = regsS r := by
  have e := h.enter.2.2.1 r lt ne List.not_mem_nil
  rw [← e]
  exact Function.update_of_ne ne _ _

theorem Related.mem (h : Related prog s) :
    tS.mem = s.m.mem.write64 (SP - 8) (prog.retAddr s.func (s.m.pc + 1)) := by
  have := h.enter.2.1
  rwa [h.sp] at this

theorem Related.ra (h : Related prog s) : prog.retAddr s.func (s.m.pc + 1) = 312 := by
  have e := congrArg (·.read64 (SP - 8)) h.mem
  have e1 : tS.mem.read64 (SP - 8) = 312 := by decide +kernel
  simp only [Memory.read64_write64_same] at e
  rw [← e, e1]

/-- Off the pushed address the entry's memory is the call's. -/
theorem Related.read (h : Related prog s) {x : BitVec 64} (hx : x.toNat + 8 ≤ 2 ^ 64)
    (hd : x.toNat + 8 ≤ 0x7ff8 ∨ 0x8000 ≤ x.toNat) : s.m.mem.read64 x = tS.mem.read64 x := by
  have e : SP.toNat = 0x8000 := by decide
  rw [h.mem, read64_ret_write (by rw [e]; omega) hx (by rw [e]; omega)]

/-- Off the pushed address, the save slot and the copy, the memory after is the call's. -/
theorem Related.keep (h : Related prog s) {x : BitVec 64} (hx : x.toNat + 8 ≤ 2 ^ 64)
    (hs : x.toNat + 8 ≤ 0x7ff8 ∨ 0x8000 ≤ x.toNat)
    (hd : x.toNat + 8 ≤ 0x8010 ∨ (0x8018 ≤ x.toNat ∧ x.toNat + 8 ≤ 0x200010) ∨ 0x200020 ≤ x.toNat) :
    (moved tS.mem).read64 x = s.m.mem.read64 x := by
  rw [moved_read hx hd, h.read hx hs]

theorem Related.keepWord (h : Related prog s) {a : Nat} (hx : a + 8 ≤ 2 ^ 64) (hs : a + 8 ≤ 0x7ff8 ∨ 0x8000 ≤ a)
    (hd : a + 8 ≤ 0x8010 ∨ (0x8018 ≤ a ∧ a + 8 ≤ 0x200010) ∨ 0x200020 ≤ a) :
    Memory.words (moved tS.mem) a = Memory.words s.m.mem a := by
  unfold Memory.words
  split_ifs with hal
  · have e : (BitVec.ofNat 64 a).toNat = a := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [h.keep (by rw [e]; exact hx) (by rw [e]; exact hs) (by rw [e]; exact hd)]
  · rfl

theorem Related.keepByte (h : Related prog s) {x : BitVec 64} (hs : x.toNat + 1 ≤ 0x7ff8 ∨ 0x8000 ≤ x.toNat)
    (hd : x.toNat + 1 ≤ 0x8010 ∨ (0x8018 ≤ x.toNat ∧ x.toNat + 1 ≤ 0x200010) ∨ 0x200020 ≤ x.toNat) :
    (moved tS.mem) x = s.m.mem x := by
  have e : SP.toNat = 0x8000 := by decide
  rw [moved_byte hd, h.mem, byte_ret_write (by rw [e]; omega) (by rw [e]; omega)]

theorem Related.ctxAddr (h : Related prog s) : s.proc.ctxAddr = CTX := by
  rw [← h.ctx, h.reg (by decide) (by decide)]
  rfl

theorem Related.limit (h : Related prog s) : (ctxWord abiReal s .heapLimit).toNat = 0x200400 := by
  unfold ctxWord
  have e : (CTX + BitVec.ofNat 64 (abiReal.ctxOff .heapLimit)).toNat = 0x100008 := by decide
  rw [h.ctxAddr, h.read (by rw [e]; omega) (by rw [e]; omega)]
  decide +kernel

/-! ### The frames -/

/-- **The frames**: one, `f/2`'s, whose return address is above `g/2`'s frame and whose row is the one at 48. -/
theorem Related.frame (h : Related prog s) :
    ∃ fr, s.frames = [fr] ∧ ∃ l, prog.stackRoots fr.func fr.retOp = some l ∧ l.Perm [.reg 3] := by
  obtain ⟨fs, l0, hrow, -, walk⟩ := h.chain
  have hra : (prog.retAddr s.func (s.m.pc + 1)).toNat = 312 := by rw [h.ra]; decide
  rw [hra, row_312] at hrow
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrow)
  have hsp : (s.m.regs Arch.x86.spReg).toNat = 0x8000 := by
    show (s.m.regs 4).toNat = _
    rw [h.sp]; decide
  rw [hsp] at walk
  have w48 : s.m.mem.read64 0x8018 = 48 := by
    rw [h.read (by decide) (by decide)]; decide +kernel
  have wB : s.m.mem.read64 0x8038 = bootRetBV := by
    rw [h.read (by decide) (by decide)]; decide +kernel
  cases hf : s.frames with
  | nil =>
    rw [hf] at walk
    change objRows Arch.x86 objS (s.m.mem.read64 0x8018).toNat = none at walk
    rw [w48, show (48 : BitVec 64).toNat = 48 from rfl, row_48] at walk
    cases walk
  | cons fr rest =>
    rw [hf] at walk
    obtain ⟨hfs, hrd, fs', l', hrow', ⟨l1, hl1, perm⟩, walk'⟩ := walk
    have efs : fr.sp = 0x8018 := BitVec.eq_of_toNat_eq (by rw [hfs]; decide)
    rw [efs, w48] at hrd
    rw [← hrd, show (48 : BitVec 64).toNat = 48 from rfl, row_48] at hrow'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrow')
    cases rest with
    | nil => exact ⟨fr, rfl, l1, hl1, perm⟩
    | cons fr2 rest2 =>
      exfalso
      obtain ⟨hfs2, hrd2, fs2, l2, hrow2, -, -⟩ := walk'
      have efs2 : fr2.sp = 0x8038 := BitVec.eq_of_toNat_eq (by rw [hfs2]; decide)
      rw [efs2, wB] at hrd2
      rw [← hrd2, row_boot] at hrow2
      cases hrow2

/-- The current row's roots. -/
theorem Related.current (h : Related prog s) :
    ∃ l, prog.stackRoots s.func (s.m.pc + 1) = some l ∧ l.Perm [.reg 3, .slot 0] := by
  obtain ⟨fs, l0, hrow, ⟨l, hl, perm⟩, -⟩ := h.chain
  have hra : (prog.retAddr s.func (s.m.pc + 1)).toNat = 312 := by rw [h.ra]; decide
  rw [hra, row_312] at hrow
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hrow)
  exact ⟨l, hl, perm⟩

/-- **The caller's `rbx` is in the save slot** at `SP + 16`: the program saves what the object's row says. -/
theorem Related.saveLoc (h : Related prog s) (hp : ProgOfImage Arch.x86 objS noLiterals bootRetBV prog tbl)
    (base : BitVec 64) : frameLoc Arch.x86 prog s 0 base (.reg 3) = .slot (SP + 16) := by
  obtain ⟨l, hl, -⟩ := h.current
  have safe := h.safe (by rw [hl]; rfl)
  have hra : (prog.retAddr s.func (s.m.pc + 1)).toNat = 312 := by rw [h.ra]; decide
  obtain ⟨e, he, hm⟩ := Option.map_eq_some_iff.mp mask_312
  obtain ⟨hmask, hsize⟩ := Prod.mk.inj hm
  have he' : objS.stackMap (prog.retAddr s.func (s.m.pc + 1)).toNat = some e := by rw [hra]; exact he
  have saved : prog.saved Arch.x86 s.func = [3] := (hp.csrMask _ _ e safe he').1.symm.trans hmask
  have size : prog.frameSize s.func = 24 := (hp.frameSize _ _ e safe he').symm.trans hsize
  have up : s.entered = true := h.entered.resolve_right (by rw [size]; decide)
  have slot : saveSlot Arch.x86 prog s.func (s.m.regs 4) 3 = some (SP + 16) := by
    unfold saveSlot
    rw [saved, size, h.sp]
    rfl
  have young : youngerFrames Arch.x86 s 0 = [(s.func, s.m.regs 4)] := by
    unfold youngerFrames
    rw [up]
    rfl
  unfold frameLoc
  dsimp only
  rw [young, List.findSome?_cons, slot]

theorem mem_perm {l l' : List FLoc} (h : l.Perm l') {x : FLoc} : x ∈ l ↔ x ∈ l' := h.mem_iff

/-- **The roots of the collection**: `g/2`'s own (`rbx`, the slot at `SP`), `f/2`'s in the save slot, the exception
words. -/
theorem Related.rootCases (h : Related prog s) (hp : ProgOfImage Arch.x86 objS noLiterals bootRetBV prog tbl)
    {l : MachEv.Loc} (hl : l ∈ machRoots Arch.x86 abiReal prog s (s.m.pc + 1) (rowGc.liveX s.m) rowGc.ctxWrites) :
    l = .reg 3 ∨ l = .slot SP ∨ l = .slot (SP + 16) ∨ l = .slot (CTX + 0x38) ∨ l = .slot (CTX + 0x40) := by
  obtain ⟨l0, hl0, perm0⟩ := h.current
  obtain ⟨fr, hf, l1, hl1, perm1⟩ := h.frame
  unfold machRoots at hl
  rw [hl0, hf] at hl
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap, Option.getD_some] at hl
  rcases hl with ((⟨x, hx, rfl⟩ | ⟨⟨fr', j⟩, hfr, x, hx, rfl⟩) | ⟨f, ⟨hf', -⟩, rfl⟩) | ⟨i, ⟨hi, -⟩, rfl⟩
  · rw [mem_perm perm0] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl rfl
    · refine .inr (.inl ?_)
      show MachEv.Loc.slot (s.m.regs 4 + BitVec.ofNat 64 0) = _
      rw [h.sp]
      rfl
  · simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton, Prod.mk.injEq] at hfr
    obtain ⟨rfl, rfl⟩ := hfr
    simp only [hl1, Option.getD_some] at hx
    rw [mem_perm perm1, List.mem_singleton] at hx
    subst hx
    exact .inr (.inr (.inl (h.saveLoc hp _)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
    rw [h.ctxAddr]
    rcases hf' with rfl | rfl
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr rfl)))
  · exact absurd (List.mem_range.mp hi) (Nat.not_lt_zero _)

/-- `rbx` is a root, for the current row. -/
theorem Related.regRoot (h : Related prog s) :
    MachEv.Loc.reg 3 ∈ machRoots Arch.x86 abiReal prog s (s.m.pc + 1) (rowGc.liveX s.m) rowGc.ctxWrites := by
  obtain ⟨l0, hl0, perm0⟩ := h.current
  unfold machRoots
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  rw [hl0]
  exact List.mem_map.mpr ⟨.reg 3, (mem_perm perm0).mpr (List.mem_cons_self ..), rfl⟩

/-- The save slot is a root, for the caller's row. -/
theorem Related.slotRoot (h : Related prog s) (hp : ProgOfImage Arch.x86 objS noLiterals bootRetBV prog tbl) :
    MachEv.Loc.slot (SP + 16) ∈
      machRoots Arch.x86 abiReal prog s (s.m.pc + 1) (rowGc.liveX s.m) rowGc.ctxWrites := by
  obtain ⟨fr, hf, l1, hl1, perm1⟩ := h.frame
  unfold machRoots
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  rw [hf]
  refine List.mem_flatMap.mpr ⟨(fr, 0), by simp, ?_⟩
  dsimp only
  rw [hl1, Option.getD_some]
  exact List.mem_map.mpr ⟨.reg 3, (mem_perm perm1).mpr (List.mem_cons_self ..), h.saveLoc hp _⟩

/-! ### Placement -/

/-- The bounds the process's ghosts have: the stack holds both frames' words up to the save slot, and lies below the
young generation, which ends at or below the heap top. -/
theorem Related.bounds (h : Related prog s) (hp : ProgOfImage Arch.x86 objS noLiterals bootRetBV prog tbl) :
    s.stackLo.toNat ≤ 0x7ff8 ∧ 0x8018 ≤ s.stackTop.toNat ∧ s.stackTop.toNat ≤ s.proc.youngLo.toNat ∧
      s.proc.youngLo.toNat ≤ 0x200010 := by
  have eS : SP.toNat = 0x8000 := by decide
  have lo := h.lo
  rw [h.sp, eS] at lo
  obtain ⟨fr, hf, l1, hl1, perm1⟩ := h.frame
  have slot := h.roots (fr, 0) (by rw [hf]; simp) (.reg 3)
    (by rw [hl1, Option.getD_some, mem_perm perm1]; exact List.mem_cons_self ..) (SP + 16) (h.saveLoc hp _)
  have e16 : (SP + 16).toNat = 0x8010 := by decide
  rw [e16] at slot
  have h13 : (s.m.regs 13).toNat = 0x200010 := by rw [h.reg (by decide) (by decide)]; decide
  have y := h.sep.2.2.2.1
  change s.proc.youngLo.toNat ≤ (s.m.regs 13).toNat at y
  have apart := h.sep.2.1
  rw [h.limit] at apart
  refine ⟨by omega, slot.2, by omega, by omega⟩

/-- A range apart from the stack and the young generation is one the collection leaves alone. -/
theorem Related.apart (h : Related prog s) (hp : ProgOfImage Arch.x86 objS noLiterals bootRetBV prog tbl) {a n : Nat}
    (stack : a + n ≤ s.stackLo.toNat ∨ s.stackTop.toNat ≤ a)
    (young : a + n ≤ s.proc.youngLo.toNat ∨ (ctxWord abiReal s .heapLimit).toNat ≤ a) :
    (a + n ≤ 0x7ff8 ∨ 0x8000 ≤ a) ∧
      (a + n ≤ 0x8010 ∨ (0x8018 ≤ a ∧ a + n ≤ 0x200010) ∨ 0x200020 ≤ a) := by
  obtain ⟨b1, b2, b3, b4⟩ := h.bounds hp
  rw [h.limit] at young
  omega

theorem Related.ctxKeep (h : Related prog s) (hp : ProgOfImage Arch.x86 objS noLiterals bootRetBV prog tbl)
    {f : CtxField} (hf : CtxReal abiReal f) : ctxWord abiReal (afterOf prog s) f = ctxWord abiReal s f := by
  obtain ⟨w, y, st⟩ := h.sep.2.2.1 f hf
  obtain ⟨a1, a2⟩ := h.apart hp st y
  exact h.keep w a1 a2

theorem Related.top (h : Related prog s) : (s.m.regs 13).toNat = 0x200010 := by
  rw [h.reg (by decide) (by decide)]; decide

theorem after_top (prog : Prog) (s : MachEv.State Unit) : ((afterOf prog s).m.regs 13).toNat = 0x200020 := by
  show ((collect tS).r 13).toNat = _
  decide

/-! ### The heap -/

/-- **The heap view only grows**: nothing represented before was in the words the copy takes. -/
theorem Related.viewLe (h : Related prog s) (hp : ProgOfImage Arch.x86 objS noLiterals bootRetBV prog tbl) :
    (heapView Arch.x86 prog s).Le (heapView Arch.x86 prog (afterOf prog s)) := by
  obtain ⟨b1, b2, b3, b4⟩ := h.bounds hp
  have hT := h.top
  have hT' := after_top prog s
  refine ⟨fun a x hx => ?_, fun a bs hb => ⟨bs, hb, List.prefix_refl _⟩, rfl⟩
  change (if s.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (s.m.regs 13).toNat then Memory.words s.m.mem a
    else (s.proc.off a).orElse fun _ => prog.literals a) = some x at hx
  change (if s.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ ((afterOf prog s).m.regs 13).toNat then
      Memory.words (moved tS.mem) a
    else (s.proc.off a).orElse fun _ => prog.literals a) = some x
  rw [hT] at hx
  rw [hT']
  by_cases hin : s.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ 0x200010
  · rw [ite_eq_left hin] at hx
    rw [ite_eq_left ⟨hin.1, by omega⟩, h.keepWord (by omega) (by omega) (by omega)]
    exact hx
  · rw [ite_eq_right hin] at hx
    have sepA := (h.inMem.1.2 a (by rw [hx]; rfl)).2.1
    rw [h.limit] at sepA
    rw [ite_eq_right (by omega)]
    exact hx

/-- A stable word of the view is in memory. -/
theorem Related.stableMem (h : Related prog s) {a : Nat} {x : UInt64}
    (hx : (heapView Arch.x86 prog s).stable a = some x) : Memory.words s.m.mem a = some x := by
  change (if s.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (s.m.regs 13).toNat then Memory.words s.m.mem a
    else (s.proc.off a).orElse fun _ => prog.literals a) = some x at hx
  split_ifs at hx with hin
  · exact hx
  · exact h.inMem.1.1 a x hx

/-- **The moved pointer represents what the old one did.** -/
theorem Related.moveRepr (h : Related prog s) (hp : ProgOfImage Arch.x86 objS noLiterals bootRetBV prog tbl)
    {v : FullVal} (r : FullRepr (heapView Arch.x86 prog s) Xold v) :
    FullRepr (heapView Arch.x86 prog (afterOf prog s)) Xnew v := by
  have le := h.viewLe hp
  obtain ⟨-, -, -, b4⟩ := h.bounds hp
  obtain ⟨p, hw, tw, hv, tv, al, lt, ep, hh, ht, rh, rt, rfl⟩ := cons_of_list (by decide) r
  have eX : Xold.toNat = 0x200001 := by decide
  obtain rfl : p = 0x200000 := by omega
  have old : ∀ a x, a = 0x200000 ∨ a = 0x200008 → (heapView Arch.x86 prog s).stable a = some x → x = 0x1B := by
    intro a x ha hx
    have m := h.stableMem hx
    have m' : Memory.words tS.mem a = Memory.words s.m.mem a := by
      rw [h.mem]
      have e : SP.toNat = 0x8000 := by decide
      exact words_ret_write (by rw [e]; omega) (by omega) (by rw [e]; omega)
    rw [← m'] at m
    have c1 : Memory.words tS.mem 0x200000 = some 0x1B := by decide +kernel
    have c2 : Memory.words tS.mem 0x200008 = some 0x1B := by decide +kernel
    rcases ha with rfl | rfl
    · exact Option.some.inj (m.symm.trans c1)
    · exact Option.some.inj (m.symm.trans c2)
  obtain rfl := old _ _ (.inl rfl) hh
  obtain rfl := old _ _ (.inr rfl) ht
  have new : ∀ a, 0x200010 ≤ a → a + 8 ≤ 0x200020 →
      (heapView Arch.x86 prog (afterOf prog s)).stable a = Memory.words (moved tS.mem) a := by
    intro a ha ha'
    change (if s.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ ((afterOf prog s).m.regs 13).toNat then
        Memory.words (moved tS.mem) a else _) = _
    rw [after_top, ite_eq_left ⟨by omega, ha'⟩]
  have n1 : Memory.words (moved tS.mem) 0x200010 = some 0x1B := by decide +kernel
  have n2 : Memory.words (moved tS.mem) (0x200010 + 8) = some 0x1B := by decide +kernel
  exact FullRepr.cons (p := 0x200010) (by decide) (by decide)
    ((new _ (by decide) (by decide)).trans n1) ((new _ (by decide) (by decide)).trans n2) (rh.mono le) (rt.mono le)

/-! ### The roots' words -/

/-- The relocation of the collection (`RelocFn`). -/
def moveW (w : BitVec 64) : BitVec 64 := if w = Xold then Xnew else w

/-- **Each root is moved by `moveW`**; every root but `X`'s two holds an immediate. -/
theorem Related.rootWord (h : Related prog s) (hp : ProgOfImage Arch.x86 objS noLiterals bootRetBV prog tbl)
    {l : MachEv.Loc} (hl : l ∈ machRoots Arch.x86 abiReal prog s (s.m.pc + 1) (rowGc.liveX s.m) rowGc.ctxWrites) :
    (s.read l = Xold ∧ (afterOf prog s).read l = Xnew) ∨ (s.read l = 0x1B ∧ (afterOf prog s).read l = 0x1B) := by
  rcases h.rootCases hp hl with rfl | rfl | rfl | rfl | rfl
  · refine .inl ⟨h.reg (by decide) (by decide), ?_⟩
    show (collect tS).r 3 = _
    decide
  · refine .inr ⟨(h.read (by decide) (by decide)).trans (by decide +kernel), ?_⟩
    show (moved tS.mem).read64 SP = _
    decide +kernel
  · refine .inl ⟨(h.read (by decide) (by decide)).trans (by decide +kernel), ?_⟩
    show (moved tS.mem).read64 (SP + 16) = _
    decide +kernel
  · refine .inr ⟨(h.read (by decide) (by decide)).trans (by decide +kernel), ?_⟩
    show (moved tS.mem).read64 (CTX + 0x38) = _
    decide +kernel
  · refine .inr ⟨(h.read (by decide) (by decide)).trans (by decide +kernel), ?_⟩
    show (moved tS.mem).read64 (CTX + 0x40) = _
    decide +kernel

/-! ### The whole row -/

theorem repr_nil (h : HeapView) : FullRepr h 0x1B .nil := .of_legacy ⟨.nil, .nil, rfl⟩

/-- **`RowSat` of `GcAlloc`'s row** from every state related to the entry `tS`, for every program the object
describes. -/
theorem Related.rowSat (h : Related prog s) (hp : ProgOfImage Arch.x86 objS noLiterals bootRetBV prog tbl) :
    RowSat Arch.x86 abiReal prog runtimeF0 tbl.signals rowGc s [] (afterOf prog s) := by
  have htbl := hp.table
  subst htbl
  have le := h.viewLe hp
  obtain ⟨b1, b2, b3, b4⟩ := h.bounds hp
  have hT := h.top
  have hT' := after_top prog s
  have cwH : ctxWord abiReal (afterOf prog s) .heapLimit = ctxWord abiReal s .heapLimit := h.ctxKeep hp trivial
  have cwX : ctxWord abiReal (afterOf prog s) .xExtra = ctxWord abiReal s .xExtra := h.ctxKeep hp trivial
  have reg' : ∀ r, r < 16 → r ≠ 3 → r ≠ 4 → r ≠ 13 → (afterOf prog s).m.regs r = s.m.regs r := by
    intro r lt h3 h4 h13
    rw [h.reg lt h4]
    show Function.update (Function.update (Function.update tS.r 4 _) 3 _) 13 _ r = _
    rw [Function.update_of_ne h13, Function.update_of_ne h3, Function.update_of_ne h4]
    exact Function.update_of_ne h4 _ _
  have sp' : (afterOf prog s).m.regs 4 = s.m.regs 4 := by
    rw [h.sp]
    show (collect tS).r 4 = _
    decide
  refine ⟨⟨rfl, rfl, rfl, rfl, sp'⟩, h.running, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    reg' 15 (by decide) (by decide) (by decide) (by decide), fun _ hr => absurd hr List.not_mem_nil,
    fun f hf _ => .inl (h.ctxKeep hp hf), ?_, ?_, ?_⟩
  · -- the stack: the save slot is a root, every other word is unchanged
    intro _ a hin al
    obtain ⟨hin1, hin2⟩ := hin
    change (s.m.regs 4).toNat ≤ a at hin1
    rw [h.sp, show SP.toNat = 0x8000 by decide] at hin1
    have topLt := s.stackTop.isLt
    by_cases ha : a = 0x8010
    · subst ha
      exact .inr (.inr ⟨rfl, h.slotRoot hp⟩)
    · refine .inr (.inl ?_)
      have e : (BitVec.ofNat 64 a).toNat = a := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      exact h.keep (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega)
  · -- the collection
    refine ⟨fun _ => ⟨fun l hl v r => ?_, wordsKeep_le le _, wordsKeep_le le _, wordsKeep_le le _, wordsKeep_le le _,
      fun k hk => absurd hk (show ¬ k < 0 - abiReal.xRegs by omega)⟩, fun _ => ?_, ?_⟩
    · rcases h.rootWord hp hl with ⟨e, e'⟩ | ⟨e, e'⟩
      · rw [e] at r
        rw [e']
        exact h.moveRepr hp r
      · rw [e] at r
        rw [e', r.functional (repr_nil _)]
        exact repr_nil _
    · refine ⟨moveW, fun w hw => ite_eq_right ?_, fun l hl _ => ?_⟩
      · rintro rfl
        exact absurd hw (by decide)
      · rcases h.rootWord hp hl with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> decide
    · intro r hr hno
      simp only [Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact absurd h.regRoot hno
      · exact reg' _ (by decide) (by decide) (by decide) (by decide)
      · exact reg' _ (by decide) (by decide) (by decide) (by decide)
  · refine ⟨s.proc.world, ⟨rfl, rfl, ?_⟩, ?_, ⟨rfl, .inl rfl, fun _ h => h⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- room for the two words asked for
      show ((afterOf prog s).m.regs 13).toNat + 8 * (s.m.regs 6).toNat ≤ _
      rw [hT', cwH, h.limit, h.reg (by decide) (by decide)]
      decide
    · rw [ite_eq_left ⟨rfl, rfl⟩]
      refine ⟨[], none, Spec.Runtime.Fetches.done _, ?_, le_refl _, ?_, ?_⟩
      · change List.Forall₂ _ (s.proc.mailbox.drop s.proc.mailbox.length) _
        rw [List.drop_length, List.map_nil]; exact List.Forall₂.nil
      · change s.proc.mbox.ctl =
          (s.proc.mbox.arrive (s.proc.mailbox.drop s.proc.mailbox.length) _).ctl
        rw [List.drop_length]; rfl
      · change s.proc.pendingExit = _
        cases s.proc.pendingExit <;> rfl
    · rintro ⟨hs1, hs2, hs3, hs4, hs5⟩
      refine ⟨?_, by rw [cwH]; exact hs2, fun f hf => by rw [cwH]; exact hs3 f hf, ?_, by rw [cwH]; exact hs5⟩
      · change ((afterOf prog s).m.regs 13).toNat ≤ _
        rw [hT', cwH, h.limit]; decide
      · change _ ≤ ((afterOf prog s).m.regs 13).toNat
        rw [hT']; show s.proc.youngLo.toNat ≤ _; omega
    · rintro _ ⟨hin, hsep⟩
      refine ⟨fun a x hx => ?_, fun a ha => ?_⟩
      · obtain ⟨w1, w2, w3, -⟩ := hsep a (Option.isSome_iff_exists.mpr ⟨x, hx⟩)
        obtain ⟨a1, a2⟩ := h.apart hp w3 w2
        exact (h.keepWord w1 a1 a2).trans (hin a x hx)
      · obtain ⟨w1, w2, w3, w4⟩ := hsep a ha
        exact ⟨w1, by rw [cwH]; exact w2, w3, w4⟩
    · rintro _ ⟨hin, hsep⟩
      have ra : ∀ a len, RangeApart abiReal s a len → RangeApart abiReal (afterOf prog s) a len := by
        rintro a len ⟨r1, r2, r3, r4⟩
        exact ⟨r1, by rw [cwH]; exact r2, r3, r4⟩
      have wd : ∀ rc bs, s.proc.bins rc = some bs →
          Memory.words (moved tS.mem) (rc + 32) = Memory.words s.m.mem (rc + 32) := by
        intro rc bs hb
        obtain ⟨⟨q1, q2, q3, -⟩, -⟩ := hsep rc bs hb
        obtain ⟨a1, a2⟩ := h.apart hp (a := rc + 32) (n := 8) (by omega) (by omega)
        exact h.keepWord (by omega) a1 a2
      refine ⟨fun rc bs hb => ?_, fun rc bs hb => ?_⟩
      · obtain ⟨d, hd, hbytes⟩ := hin rc bs hb
        refine ⟨d, (wd rc bs hb).trans hd, fun i hi => ?_⟩
        obtain ⟨-, hpay⟩ := hsep rc bs hb
        obtain ⟨p1, p2, p3, -⟩ := hpay d hd
        have e : (BitVec.ofNat 64 (d.toNat + i)).toNat = d.toNat + i := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        obtain ⟨a1, a2⟩ := h.apart hp (a := d.toNat + i) (n := 1) (by omega) (by omega)
        exact (h.keepByte (by rw [e]; exact a1) (by rw [e]; exact a2)).trans (hbytes i hi)
      · obtain ⟨h1, h2⟩ := hsep rc bs hb
        exact ⟨ra _ _ h1, fun d hd => ra _ _ (h2 d ((wd rc bs hb).symm.trans hd))⟩
    · -- the overflow x registers lie below the stack
      intro hpl j hj _
      left
      have pin := hpl.1
      have hj' : j < 240 := hj
      have hcap : xExtraCap abiReal = 240 := rfl
      rw [hcap] at pin
      have e : (ctxWord abiReal s .xExtra + BitVec.ofNat 64 (8 * j)).toNat =
          (ctxWord abiReal s .xExtra).toNat + 8 * j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * j) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      unfold xExtraWord
      rw [cwX]
      exact h.keep (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega)
    · rintro ⟨⟨pin, young, ctxs, offs, bins⟩, bsep⟩
      refine ⟨by rw [cwX]; exact pin, by rw [cwX, cwH]; exact young,
        fun f hf => by rw [cwX]; exact ctxs f hf, fun a x hx => by rw [cwX]; exact offs a x hx,
        fun rc bs hb => ?_⟩
      obtain ⟨⟨q1, q2, q3, -⟩, -⟩ := bsep rc bs hb
      obtain ⟨a1, a2⟩ := h.apart hp (a := rc + 32) (n := 8) (by omega) (by omega)
      have wd : Memory.words (moved tS.mem) (rc + 32) = Memory.words s.m.mem (rc + 32) := h.keepWord (by omega) a1 a2
      obtain ⟨r1, r2⟩ := bins rc bs hb
      exact ⟨by rw [cwX]; exact r1, fun d hd => by rw [cwX]; exact r2 d (wd.symm.trans hd)⟩
    · rintro ⟨pin, young, ctxs⟩
      exact ⟨by rw [cwX]; exact pin, by rw [cwX, cwH]; exact young, fun f hf => by rw [cwX]; exact ctxs f hf⟩
    · intro _
      show ((afterOf prog s).m.regs 13).toNat % 8 = 0
      rw [hT']

end Related

/-! ## `THUNK-RETURN` -/

/-- **`ThunkReturnX86` with a collection that moves a root in a save slot**: for every program the object describes,
at every call site the clause admits. -/
theorem thunkReturn_collect (prog : Prog) (tbl : AbiTable Unit)
    (hp : ProgOfImage Arch.x86 objS noLiterals bootRetBV prog tbl) :
    ThunkReturnX86 objS.text objS.relocs dataAddr abiCollect runtimeF0 (x86RedsBackend objS.text) objS.redsSites abiReal
      prog tbl x86CalleeSym x86Scratch (objRows Arch.x86 objS) := by
  intro c off hrel t ms1 hpc running hc csok _pre sep hctx _lim _hlo _hhi _guard inmem _pend _env _al chain enter
  have notLanding : t.pc ≠ bootRetNat := by
    rw [hpc]; unfold externPc bootRetNat; omega
  refine ⟨fun out v edge => ?_, fun _ h => notLanding h.1, fun out final ended => ?_, ?_, fun h => h.elim⟩
  · cases edge with
    | instruction _ step => exact absurd step (x86LTSR_stuck_extern textLe_S off hpc)
    | reduction hcost _ =>
      change objS.redsSites t.pc = _ at hcost
      rw [hpc, redsSites_S] at hcost
      cases hcost
    | «bif» h _ _ => cases h
    | observable _ h => exact h.elim
    | gc h =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain rfl : 308 = off := externPc_inj hpc
      obtain rfl := x86CalleeSym_gc_inj c (relocSym_S hrel reloc_308)
      have htbl := hp.table
      have hrow : tbl.row (.rt .GcAlloc) = rowGc := by rw [htbl]; rfl
      rw [hrow] at chain csok
      obtain ⟨ch, rootsIn, -⟩ := chain rfl
      have rel : Related prog ms1 :=
        { running := running, sep := sep, ctx := hctx, lo := csok.1, entered := csok.2.2.2.2.1
          safe := safeAt hp, chain := ch, roots := rootsIn, inMem := inmem, enter := enter }
      unfold X86RtReturn
      rw [hrow]
      refine ⟨[], afterOf prog ms1, rel.rowSat hp, rfl, rfl, fun h => h, ?_, ?_⟩
      · show (collect tS).pc = (prog.retAddr ms1.func (ms1.m.pc + 1)).toNat
        rw [collect_pc, rel.ra]
        rfl
      · exact
          { tracked := fun _ _ => rfl
            cmp := fun _ _ h => by simp [afterOf] at h
            mem := collect_mem
            overflow := fun _ h => by simp [afterOf] at h
            xflags := fun _ h => by simp [afterOf] at h }
  · exfalso
    cases ended with
    | exited h => exact notLanding h.1
    | returned h => exact notLanding h.1
  · by_cases ht : t = tS
    · exact .inl ⟨_, _, .gc (words := 0) (t := collect t) ⟨ht, rfl, rfl⟩⟩
    · exact .inr (.inr (.inl ⟨⟨off, _, hpc, hrel⟩, ht⟩))

/-! ## The state -/

theorem op_44 : progS.opAt 1 44 = some (.CallRt .GcAlloc 2#u32) := rfl

theorem callee_44 : (tblS Unit).calleeAt progS 1 44 = some (.rt .GcAlloc) := by
  unfold AbiTable.calleeAt
  rw [op_44]

theorem roots_45 : progS.stackRoots 1 45 = some [.reg 3, .slot 0] := by decide +kernel
theorem roots_16 : progS.stackRoots 0 16 = some [.reg 3] := by decide +kernel
theorem ret_45 : progS.retAddr 1 45 = 312 := by decide +kernel
theorem ret_16 : progS.retAddr 0 16 = 48 := by decide +kernel

theorem csok_S : CallSiteOk Arch.x86 abiReal progS ((tblS Unit).row (.rt .GcAlloc)) (.rt .GcAlloc) msS := by
  refine ⟨by decide, by decide, by decide, rfl, .inl rfl, fun _ => ⟨?_, fun fr hfr => ?_⟩⟩
  · show (progS.stackRoots 1 45).isSome = true
    rw [roots_45]; rfl
  · obtain rfl := List.mem_singleton.mp hfr
    show (progS.stackRoots 0 16).isSome = true
    rw [roots_16]; rfl

theorem sep_S : Separated Arch.x86 abiReal msS := by
  have hl : ctxWord abiReal msS .heapLimit = 0x200400 := by decide +kernel
  refine ⟨by rw [hl]; decide, .inl (by decide), fun f hf => ?_, by decide, by rw [hl]; decide, fun _ _ _ => rfl⟩
  obtain ⟨h1, h2⟩ := ctx_far hf
  show (CTX + _).toNat + 8 ≤ _ ∧ ((CTX + _).toNat + 8 ≤ 0x200000 ∨ _) ∧ (_ ∨ 0x10000 ≤ (CTX + _).toNat)
  rw [h1]
  exact ⟨by omega, .inl (by omega), .inr (by omega)⟩

theorem limit_S : LimitOk abiReal msS := by
  have h1 : ctxWord abiReal msS .stackLimit = 0x6000 := by decide +kernel
  have h2 : ctxWord abiReal msS .xExtra = 0x880 := by decide +kernel
  exact ⟨by rw [h1]; decide, by rw [h2]; decide⟩

theorem inMem_S : InMem abiReal progS msS := by
  have none_ : ∀ {a : Nat} {x : UInt64}, ((msS.proc.off a).orElse fun _ => progS.literals a) = some x → False :=
    fun h => (Option.some_ne_none _ h.symm).elim
  have h2 : ctxWord abiReal msS .xExtra = 0x880 := by decide +kernel
  refine ⟨⟨fun a x h => (none_ h).elim, fun a h => ?_⟩, ⟨fun _ _ h => (Option.some_ne_none _ h.symm).elim,
    fun _ _ h => (Option.some_ne_none _ h.symm).elim⟩, ?_⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    exact (none_ hx).elim
  · refine ⟨by rw [h2]; decide, .inl (by decide), fun f hf => .inr ?_, fun a x h => (none_ h).elim,
      fun _ _ h => (Option.some_ne_none _ h.symm).elim⟩
    obtain ⟨h1, -⟩ := ctx_far hf
    show 0x1000 ≤ (CTX + _).toNat
    rw [h1]
    omega

theorem guard_S : Guard Arch.x86 abiReal progS (tblS Unit) msS := by
  refine ⟨fun c hc => ?_, fun ops hops => ?_, fun _ _ h => (by cases h), fun _ h => ?_,
    noIndirect_of_op (s := msS) (op := .CallRt .GcAlloc 2#u32) op_44 (fun _ _ h => by cases h) (fun _ h => by cases h)⟩
  · obtain rfl := Option.some.inj (callee_44.symm.trans hc)
    exact csok_S
  · have hk : ops[44]? = some (.CallRt .GcAlloc 2#u32) := by
      have e : (progS.funcs[1]?).bind (fun ops => ops[44]?) = _ := op_44
      change progS.funcs[1]? = some ops at hops
      rw [hops] at e
      exact e
    have hn : nextNonLabel ops msS.m.pc = 44 := by
      show nextNonLabel ops 44 = 44
      obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp hk
      unfold nextNonLabel
      rw [dite_eq_left hlt]
      simp only [e]
    rw [hn]
    exact ⟨fun _ _ _ h => (by rw [hk] at h; cases h), fun _ h => (by rw [hk] at h; cases h)⟩
  · rw [show (tblS Unit).calleeAt progS msS.func msS.m.pc = _ from callee_44] at h
    cases h

/-- The frames of the state are the collector's walk: `g/2`'s row at 312, `f/2`'s at 48, then the boot's landing. -/
theorem chain_S : GcChain Arch.x86 progS (objRows Arch.x86 objS) msS.m.pc msS := by
  refine ⟨24, [.reg 3, .slot 0], ?_, ⟨_, roots_45, List.Perm.refl _⟩, ?_⟩
  · show objRows Arch.x86 objS (progS.retAddr 1 45).toNat = _
    rw [ret_45]
    exact row_312
  · refine ⟨by decide, ?_, 24, [.reg 3], ?_, ⟨_, roots_16, List.Perm.refl _⟩, ?_⟩
    · show memS.read64 (SP + 24) = progS.retAddr 0 16
      rw [ret_16]
      decide +kernel
    · show objRows Arch.x86 objS (progS.retAddr 0 16).toNat = _
      rw [ret_16]
      exact row_48
    · show objRows Arch.x86 objS (memS.read64 0x8038).toNat = none
      rw [show memS.read64 0x8038 = bootRetBV by decide +kernel]
      exact row_boot

theorem saveLoc_S (base : BitVec 64) : frameLoc Arch.x86 progS msS 0 base (.reg 3) = .slot (SP + 16) := by
  have h := (caller_root_in_save_slot abiReal msS (SP + 24) [] rfl rfl rfl 0 (fun _ => false)).1
  exact h

theorem rootsIn_S : RootsInStack Arch.x86 progS msS := by
  intro p hp x hx a ha
  change p ∈ [((⟨0, 16, SP + 24⟩ : MachFrame), 0)] at hp
  obtain rfl := List.mem_singleton.mp hp
  change x ∈ (progS.stackRoots 0 16).getD [] at hx
  rw [roots_16] at hx
  obtain rfl := List.mem_singleton.mp hx
  have e := (saveLoc_S _).symm.trans ha
  cases e
  show SP.toNat ≤ (SP + 16).toNat ∧ (SP + 16).toNat + 8 ≤ 0x10000
  decide

theorem curIn_S : CurRootsInStack Arch.x86 progS msS.m.pc msS := by
  intro off h
  change FLoc.slot off ∈ (progS.stackRoots 1 45).getD [] at h
  rw [roots_45] at h
  simp only [Option.getD_some, List.mem_cons, FLoc.slot.injEq, List.not_mem_nil, or_false, reduceCtorEq, false_or] at h
  subst h
  show SP.toNat + 0 + 8 ≤ 0x10000
  decide

theorem enter_S : X86RtEnter progS (x86Scratch (.rt .GcAlloc)) msS tS := by
  refine ⟨rfl, ?_, fun r _ ne _ => Function.update_of_ne ne _ _, fun fr h => ?_⟩
  · show memS.write64 (SP - 8) 312 = memS.write64 (SP - 8) (progS.retAddr 1 45)
    rw [ret_45]
  · rw [show progS.opAt msS.func msS.m.pc = _ from op_44] at h
    cases h

/-- The state is related to the entry. -/
theorem related_S : Related progS msS where
  running := rfl
  sep := sep_S
  ctx := rfl
  lo := csok_S.1
  entered := .inl rfl
  safe := safeAt (progOfImage_saveSlot Unit)
  chain := chain_S
  roots := rootsIn_S
  inMem := inMem_S
  enter := enter_S

/-- `X` before the collection. -/
theorem repr_before : FullRepr (heapView Arch.x86 progS msS) Xold (.cons .nil .nil) := by
  have h1 : (heapView Arch.x86 progS msS).stable 0x200000 = some 0x1B := by decide +kernel
  have h2 : (heapView Arch.x86 progS msS).stable (0x200000 + 8) = some 0x1B := by decide +kernel
  exact FullRepr.cons (p := 0x200000) (by decide) (by decide) h1 h2 (repr_nil _) (repr_nil _)

/-- The runtime collects at the entry and returns. -/
theorem edge_S : X86Edge objS.text objS.relocs dataAddr abiCollect runtimeF0 (x86RedsBackend objS.text) objS.redsSites
    ⟨tS, ()⟩ [.evGcSafepoint 0] ⟨collect tS, ()⟩ := by
  have h : abiCollect.gcAt tS 0 (collect tS) := ⟨rfl, rfl, rfl⟩
  exact .gc h

/-- **`CSR-SAVESLOT-NONDEGENERATE`.** On the object the driver writes for `saveslot.beam` with `--certified
--cut-switch`, one runtime satisfies `ThunkReturnX86` for every program the object describes, and at the call of the
collector in `g/2`, called from `f/2`: -/
theorem saveSlot_moves :
    (∀ (prog : Prog) (tbl : AbiTable Unit), ProgOfImage Arch.x86 objS noLiterals bootRetBV prog tbl →
      ThunkReturnX86 objS.text objS.relocs dataAddr abiCollect runtimeF0 (x86RedsBackend objS.text) objS.redsSites abiReal
        prog tbl x86CalleeSym x86Scratch (objRows Arch.x86 objS)) ∧
      -- the state meets every premise the clause puts on a call site
      (RelocAtX86 objS.relocs 308 (x86CalleeSym (.rt .GcAlloc)) ∧ tS.pc = externPc 308 ∧ msS.outcome = .running ∧
        (tblS Unit).calleeAt progS msS.func msS.m.pc = some (.rt .GcAlloc) ∧
        CallSiteOk Arch.x86 abiReal progS ((tblS Unit).row (.rt .GcAlloc)) (.rt .GcAlloc) msS ∧
        ((tblS Unit).row (.rt .GcAlloc)).sem.pre Arch.x86 abiReal progS msS ∧ Separated Arch.x86 abiReal msS ∧
        msS.m.regs Arch.x86.ctxReg = msS.proc.ctxAddr ∧ LimitOk abiReal msS ∧
        msS.stackLo.toNat ≤ (msS.m.regs Arch.x86.spReg).toNat ∧
        (msS.m.regs Arch.x86.spReg).toNat ≤ msS.stackTop.toNat ∧
        Guard Arch.x86 abiReal progS (tblS Unit) msS ∧ InMem abiReal progS msS ∧ msS.proc.pendingExit = none ∧
        msS.m.env = progS.consts msS.func ∧ (msS.m.regs Arch.x86.spReg).toNat % 8 = 0 ∧
        (GcChain Arch.x86 progS (objRows Arch.x86 objS) msS.m.pc msS ∧ RootsInStack Arch.x86 progS msS ∧
          CurRootsInStack Arch.x86 progS msS.m.pc msS) ∧
        X86RtEnter progS (x86Scratch (.rt .GcAlloc)) msS tS) ∧
      -- the runtime collects there and returns, and the instance does not stop
      (EventEdge (x86LTSR objS.text objS.relocs dataAddr) abiCollect runtimeF0 (x86RedsBackend objS.text) objS.redsSites
          ⟨tS, ()⟩ [.evGcSafepoint 0] ⟨collect tS, ()⟩ ∧ ¬ abiCollect.failStopAt tS) ∧
      -- the return is the row's successor, whose memory is the machine's
      (RowSat Arch.x86 abiReal progS runtimeF0 (tblS Unit).signals ((tblS Unit).row (.rt .GcAlloc)) msS []
          (afterOf progS msS) ∧ (collect tS).mem = (afterOf progS msS).m.mem) ∧
      -- the caller's root is the word in the callee's save slot, among the collection's roots
      (frameLoc Arch.x86 progS msS 0 (SP + 24 + 8) (.reg 3) = .slot (SP + 16) ∧
        MachEv.Loc.slot (SP + 16) ∈ machRoots Arch.x86 abiReal progS msS 45 0 rowGc.ctxWrites) ∧
      -- the collection changes that word, and it is the same term
      (msS.read (.slot (SP + 16)) ≠ (afterOf progS msS).read (.slot (SP + 16)) ∧
        FullRepr (heapView Arch.x86 progS msS) (msS.read (.slot (SP + 16))) (.cons .nil .nil) ∧
        FullRepr (heapView Arch.x86 progS (afterOf progS msS)) ((afterOf progS msS).read (.slot (SP + 16)))
          (.cons .nil .nil)) := by
  have hp := progOfImage_saveSlot Unit
  have sym := gc_callee_sym
  have r1 : msS.read (.slot (SP + 16)) = Xold := by decide +kernel
  have r2 : (afterOf progS msS).read (.slot (SP + 16)) = Xnew := by
    show (moved tS.mem).read64 (SP + 16) = _
    decide +kernel
  refine ⟨thunkReturn_collect,
    ⟨by rw [sym]; exact reloc_308, rfl, rfl, callee_44, csok_S, trivial, sep_S, rfl, limit_S, by decide, by decide,
      guard_S, inMem_S, rfl, rfl, by decide, ⟨chain_S, rootsIn_S, curIn_S⟩, enter_S⟩,
    ⟨edge_S, fun h => h.2 rfl⟩,
    ⟨related_S.rowSat hp, collect_mem⟩, ⟨saveLoc_S _, related_S.slotRoot hp⟩, ?_⟩
  rw [r1, r2]
  exact ⟨by decide, repr_before, related_S.moveRepr hp repr_before⟩

/-- The headline's clause on `objS`, for a native model with this runtime. -/
theorem thunkReturnAll_collect (model : NativeModel (X86StOf objS.text objS.relocs) Unit)
    (abi : model.abi = abiCollect) (runtime : model.runtime = runtimeF0) :
    General.ThunkReturnAllX86 model bootRetBV noLiterals := by
  intro prog tbl hp
  rw [abi, runtime]
  exact thunkReturn_collect prog tbl hp

end BeamcProofs.Top.R10.SaveSlotCollect

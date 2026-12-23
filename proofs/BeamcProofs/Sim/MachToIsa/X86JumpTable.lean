/-
The x86-64 dense jump-table dispatch (`x86_64.rs` `emit_jump_table`), run on the pre-link machine
(`x86LTSR`) and stated as `MachEvStep.jumpTable` (MACHEV-JUMP-TABLE, x86-64 half).

`lea r, [rip+T]; movsxd r10, dword [r + 4*r10]; add r, r10; jmp r` reads the index `r10` (`s0`),
loads entry `r10` of the table at `T` and jumps to `T + entry`. The bytes are `X86TableStub` (the
emitter's, `x86_emit_jumpTable`), the entries `X86TableWords` (`patch_jump_table`: label address
minus `T`, as a signed doubleword).

`TextLoaded` is a premise: the model's instruction fetch reads `code` and its loads read `mem`, and
the table lies in the text section, so the load needs the table's bytes to be in memory. It is what
the loader provides (the text section is mapped readable at its address, and no compiled store writes
it); nothing in the headline uses it yet (no certified build selects a jump table). Registered in
MACHEV-JUMP-TABLE.

The dispatch register: `MachEvStep.jumpTable` allows every `r ≠ s0`; the `mod = 00` SIB form of the
load has no base when `r % 8 = 5` (`rbp`, `r13`), so the stub needs `r % 8 ≠ 5`. Production
dispatches through `r11` (`switch_opt::jump_table`: `ri.s1`).
-/
import BeamcProofs.EncodeX86.JumpTable
import BeamcProofs.Sim.MachToIsa.X86GrowSite
import BeamcProofs.Sim.MachToIsa.X86BlockSym
import BeamcProofs.Sim.MachToIsa.X86Frame
import BeamcProofs.Sim.MachEv

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach MachEv

variable {dataAddr : String → Option (BitVec 64)}

/-- `emit_jump_table`'s instructions at `pc`, dispatching through `r` with the table at `T`; no
relocation patches them. -/
structure X86TableStub (code : List Std.U8) (relocs : List Reloc) (pc : Nat) (r : Std.U8)
    (T : Nat) where
  disp : BitVec 32
  add : List Std.U8
  jmp : List Std.U8
  bytes : X86BytesAt code pc
    (leaRipBytes r disp ++ (movsxdTableBytes 10#u8 r ++ (add ++ jmp)))
  target : ((pc + 7 : Nat) : Int) + disp.toInt = T
  addLen : 2 ≤ add.length
  addDec : decodeX86 (add.map (·.bv)) =
    some (x86RegAlu .Add (r.bv.setWidth 4) ((10#u8 : Std.U8).bv.setWidth 4))
  jmpLen : 2 ≤ jmp.length
  jmpDec : decodeX86 (jmp.map (·.bv)) =
    some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩
  local_ : NoRelocIn relocs pc
    (leaRipBytes r disp ++ (movsxdTableBytes 10#u8 r ++ (add ++ jmp))).length

/-- The words `patch_jump_table` writes at `T`: entry `i` is the signed distance from `T` to the
address `addr l` of the target label `l = ts[i]`. -/
def X86TableWords (code : List Std.U8) (T : Nat) (ts : List Std.U32) (addr : Std.U32 → Nat) : Prop :=
  ∀ i l, ts[i]? = some l → ∃ d : BitVec 32,
    X86BytesAt code (T + 4 * i) (le32 d) ∧ (T : Int) + d.toInt = addr l

/-- The `n` text bytes at `lo` are in memory at their addresses (see the file's header). -/
def TextLoaded (code : List Std.U8) (mem : Memory) (lo n : Nat) : Prop :=
  ∀ a b, lo ≤ a → a < lo + n → code[a]? = some b → mem (BitVec.ofNat 64 a) = b.bv

theorem bytesAt_get {code : List Std.U8} {pc : Nat} {bs : List Std.U8} (h : X86BytesAt code pc bs)
    {j : Nat} {b : Std.U8} (hj : bs[j]? = some b) : code[pc + j]? = some b := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  have hlt : j < bs.length := (List.getElem?_eq_some_iff.mp hj).1
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hlt, hj]

/-- A little-endian doubleword of the loaded text, read back from memory. -/
theorem read32_text {code : List Std.U8} {mem : Memory} {lo n p : Nat} {d : BitVec 32}
    (loaded : TextLoaded code mem lo n) (h0 : lo ≤ p) (h1 : p + 4 ≤ lo + n)
    (hb : X86BytesAt code p (le32 d)) : mem.read32 (BitVec.ofNat 64 p) = d.setWidth 64 := by
  have at_ (j : Nat) (hj : j < 4) (b : Std.U8) (hg : (le32 d)[j]? = some b) :
      mem (BitVec.ofNat 64 p + BitVec.ofNat 64 j) = b.bv := by
    rw [← BitVec.ofNat_add]
    exact loaded _ _ (by omega) (by omega) (bytesAt_get hb hg)
  have b0 := at_ 0 (by decide) _ rfl
  have b1 := at_ 1 (by decide) _ rfl
  have b2 := at_ 2 (by decide) _ rfl
  have b3 := at_ 3 (by decide) _ rfl
  have e0 : BitVec.ofNat 64 p + BitVec.ofNat 64 0 = BitVec.ofNat 64 p := by simp
  rw [e0] at b0
  have hv := le32val_le32 d
  unfold le32val at hv
  unfold Memory.read32
  change (mem (BitVec.ofNat 64 p + BitVec.ofNat 64 3) ++ mem (BitVec.ofNat 64 p + BitVec.ofNat 64 2) ++
    mem (BitVec.ofNat 64 p + BitVec.ofNat 64 1) ++ mem (BitVec.ofNat 64 p)).setWidth 64 = _
  rw [b0, b1, b2, b3]
  exact congrArg (BitVec.setWidth 64) hv

/-- A signed 32-bit displacement added to an address, without wrapping. -/
theorem addr_add_disp {a t : Nat} {d : BitVec 32} (h : (a : Int) + d.toInt = t) :
    BitVec.ofNat 64 a + d.signExtend 64 = BitVec.ofNat 64 t := by
  have h1 : d.signExtend 64 = BitVec.ofInt 64 d.toInt := rfl
  rw [h1, ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add, h]

/-- **The dispatch run.** From the stub, with the table entry `r10` in memory, four steps reach the
address `T + entry` (`t`): `r` holds `t`, `r10` the entry, the flags are those of the `add`, every
other register and the memory are kept. -/
theorem x86R_jumpTable_run {code : List Std.U8} {relocs : List Reloc} {s : X86St} {r : Std.U8}
    {T t : Nat} {d : BitVec 32} (stub : X86TableStub code relocs s.pc r T) (hr16 : r.val < 16)
    (hr : r.val ≠ 10) (h5 : r.val % 8 ≠ 5)
    (load : s.mem.read32 (BitVec.ofNat 64 (T + 4 * (s.r 10).toNat)) = d.setWidth 64)
    (ht : (T : Int) + d.toInt = t) (ht64 : t < 2 ^ 64) :
    ∃ f, Star (x86LTSR code relocs dataAddr) s []
      { pc := t
        r := Function.update (Function.update s.r r.val (BitVec.ofNat 64 t)) 10 (d.signExtend 64)
        flags := f, mem := s.mem } := by
  obtain ⟨disp, add, jmp, bytes, target, addLen, addDec, jmpLen, jmpDec, noReloc⟩ := stub
  have r4 := x86_reg4 r hr16
  have s4 : ((10#u8 : Std.U8).bv.setWidth 4 : BitVec 4).toNat = 10 := by decide
  have ne : (10 : Nat) ≠ r.val := fun h => hr h.symm
  have llen := leaRipBytes_length r disp
  have mlen : (movsxdTableBytes 10#u8 r).length = 4 := rfl
  have rest := bytesAt_right bytes
  have rest2 := bytesAt_right rest
  rw [llen] at rest rest2
  rw [mlen] at rest2
  simp only [List.length_append, llen, mlen] at noReloc
  have sub {o n : Nat} (hn : o + n ≤ 7 + (4 + (add.length + jmp.length))) :
      NoRelocIn relocs (s.pc + o) n := fun q hq => by
    rcases noReloc q hq with h | h
    · exact .inl (by omega)
    · exact .inr (by omega)
  -- `lea r, [rip + disp]`
  let s1 : X86St := (s.write (r.bv.setWidth 4) (BitVec.ofNat 64 T)).adv 7
  have h1 : Star (x86LTSR code relocs dataAddr) s [] s1 := by
    have := x86R_run_one (relocs := relocs) (dataAddr := dataAddr) (s := s)
      (by rw [llen]; exact sub (o := 0) (by omega)) (by rw [llen]; decide)
      (bytesAt_left bytes) (lea_rip_decode r disp) ExecX86.leaRip
    rw [llen, addr_add_disp target] at this
    exact this
  have s1r : s1.r = Function.update s.r r.val (BitVec.ofNat 64 T) := by
    simp only [s1, X86St.adv, X86St.write, r4]
  -- `movsxd r10, dword [r + 4*r10]`
  let s2 : X86St := (s1.write ((10#u8 : Std.U8).bv.setWidth 4) (d.signExtend 64)).adv 4
  have addr : s1.addrIdx4 (r.bv.setWidth 4) ((10#u8 : Std.U8).bv.setWidth 4) 0 =
      BitVec.ofNat 64 (T + 4 * (s.r 10).toNat) := by
    simp only [X86St.addrIdx4, r4, s4, s1r, Function.update_self, Function.update_of_ne ne]
    rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp
  have h2 : Star (x86LTSR code relocs dataAddr) s1 [] s2 := by
    have := x86R_run_one (relocs := relocs) (dataAddr := dataAddr) (s := s1)
      (by rw [mlen]; exact sub (o := 7) (by omega)) (by rw [mlen]; decide)
      (bytesAt_left rest) (movsxdTable_decode 10#u8 r (by decide) (by decide) h5) ExecX86.movsxdIdx4
    rw [mlen, addr, show s1.mem = s.mem from rfl, load,
      BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq] at this
    exact this
  have s2r : s2.r = Function.update (Function.update s.r r.val (BitVec.ofNat 64 T)) 10
      (d.signExtend 64) := by
    simp only [s2, X86St.adv, X86St.write, s4, s1r]
  have s2pc : s2.pc = s.pc + 7 + 4 := rfl
  -- `add r, r10`
  let s3 : X86St := (s2.alu .Add (r.bv.setWidth 4) (d.signExtend 64)).adv add.length
  have h3 : Star (x86LTSR code relocs dataAddr) s2 [] s3 := by
    have := x86R_run_one (relocs := relocs) (dataAddr := dataAddr) (s := s2)
      (by rw [s2pc, Nat.add_assoc]; exact sub (by omega)) addLen
      (by rw [s2pc]; exact bytesAt_left rest2) addDec ExecX86.aluRR
    rw [s4, s2r, Function.update_self] at this
    exact this
  have s3r : s3.r = Function.update s2.r r.val (BitVec.ofNat 64 t) := by
    simp only [s3, X86St.adv, X86St.alu, X86St.write, r4, aluVal]
    rw [s2r, Function.update_of_ne hr, Function.update_self, addr_add_disp ht]
  have s3pc : s3.pc = s.pc + 7 + 4 + add.length := rfl
  -- `jmp r`
  have h4 := x86R_run_one (relocs := relocs) (dataAddr := dataAddr) (s := s3)
    (by rw [s3pc, Nat.add_assoc, Nat.add_assoc]; exact sub (by omega)) jmpLen
    (by rw [s3pc]; exact bytesAt_right rest2) jmpDec ExecX86.jmpReg
  refine ⟨s3.flags, ?_⟩
  have final : ({ s3 with pc := (s3.r (r.bv.setWidth 4).toNat).toNat } : X86St) =
      { pc := t
        r := Function.update (Function.update s.r r.val (BitVec.ofNat 64 t)) 10 (d.signExtend 64)
        flags := s3.flags, mem := s.mem } := by
    have v : (s3.r (r.bv.setWidth 4).toNat).toNat = t := by
      rw [r4, s3r, Function.update_self, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht64]
    rw [v]
    have regs : s3.r = Function.update (Function.update s.r r.val (BitVec.ofNat 64 t)) 10
        (d.signExtend 64) := by
      rw [s3r, s2r]
      funext q
      by_cases hq : q = r.val
      · subst hq; simp [Function.update_of_ne hr]
      · by_cases h10 : q = 10
        · subst h10; simp [Function.update_of_ne ne]
        · simp [Function.update_of_ne hq, Function.update_of_ne h10]
    rw [← regs]
    rfl
  rw [final] at h4
  exact x86_star_trans0 h1 (x86_star_trans0 h2 (x86_star_trans0 h3 h4))

/-- The Mach state after a dispatch to op `k`: `r` and `s0` hold what the stub leaves, the flags are
forgotten. -/
def x86TableState (m : MState) (r k : Nat) (vr v0 : BitVec 64) : MState :=
  { m with
    pc := k
    regs := Function.update (Function.update m.regs r vr) 10 v0
    flags := none
    mulOverflow := none
    xflags := none }

/-- **MACHEV-JUMP-TABLE on x86-64.** At a dispatch site of a dense table with targets `ts`, from
related states, the stub's machine run is a `MachEvStep.jumpTable` step: it reaches the address of
the target label `ts[s0]`, whose op is `k`, in a state related to the edge's. -/
theorem x86_jumpTable_machEv {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : Abi}
    {prog : Prog} {tbl : AbiTable W} {runtime : BeamcProofs.Spec.Runtime W} {s : State W}
    {x : X86St} {r : Std.U8} {ts : List Std.U32} {l : Std.U32} {k T : Nat}
    {ops : List mach.MachOp} {addr : Std.U32 → Nat}
    (running : s.outcome = .running) (hop : prog.opAt s.func s.m.pc = some (.TailJmpInd r))
    (dense : prog.denseAt s.func s.m.pc = some ts) (hr : r.val ≠ Arch.x86.xScratch)
    (entry : ts[(s.m.regs Arch.x86.xScratch).toNat]? = some l) (hops : prog.funcs[s.func]? = some ops)
    (label : LabelAt ops l k) (hr16 : r.val < 16) (h5 : r.val % 8 ≠ 5)
    (stub : X86TableStub code relocs x.pc r T) (words : X86TableWords code T ts addr)
    (loaded : TextLoaded code s.m.mem T (4 * ts.length)) (small : addr l < 2 ^ 64)
    (rel : RegsRelX86 s.m x) :
    ∃ x' m', Star (x86LTSR code relocs dataAddr) x [] x' ∧ x'.pc = addr l ∧
      MachEvStep Arch.x86 abi prog tbl runtime s [] { s with m := m' } ∧ m'.pc = k ∧
      RegsRelX86 m' x' := by
  have hr' : r.val ≠ 10 := hr
  have x10 : x.r 10 = s.m.regs 10 := rel.regs 10 (by decide)
  obtain ⟨d, hbytes, ht⟩ := words _ _ entry
  have hi : (s.m.regs 10).toNat < ts.length := (List.getElem?_eq_some_iff.mp entry).1
  have load : x.mem.read32 (BitVec.ofNat 64 (T + 4 * (x.r 10).toNat)) = d.setWidth 64 := by
    rw [x10, rel.mem]
    exact read32_text loaded (by omega) (by omega) hbytes
  obtain ⟨f, run⟩ := x86R_jumpTable_run (dataAddr := dataAddr) stub hr16 hr' h5 load ht small
  refine ⟨_, x86TableState s.m r.val k (BitVec.ofNat 64 (addr l)) (d.signExtend 64), run, rfl,
    .jumpTable running hop dense hr entry hops label ⟨rfl, rfl, rfl, fun q hq h0 => ?_⟩, rfl, ?_⟩
  · have h0' : q ≠ 10 := h0
    simp only [x86TableState, Function.update_of_ne h0', Function.update_of_ne hq]
  · refine ⟨fun q hq => ?_, fun a b hab => ?_, rel.mem, fun ov hov => ?_, fun src hs => ?_⟩
    · simp only [x86TableState]
      by_cases h0 : q = 10
      · subst h0; simp
      · by_cases hqr : q = r.val
        · subst hqr; simp [Function.update_of_ne h0]
        · simp only [Function.update_of_ne h0, Function.update_of_ne hqr]
          exact rel.tracked q hq
    · simp [x86TableState] at hab
    · simp [x86TableState] at hov
    · simp [x86TableState] at hs

end BeamcProofs.Sim

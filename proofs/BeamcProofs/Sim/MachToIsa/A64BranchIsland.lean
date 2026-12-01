import BeamcProofs.Sim.MachToIsa.FunctionFixup

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.A64
open Spec.Mach (LTS Star)

/-- The four instructions in branch_islands::emit_veneer. The signed
displacement is stored in a fifth word, at offset 16 from ADR. -/
def islandInstructions : List (BitVec 32) :=
  [0x10000010, 0xB9801211, 0x8B110210, 0xD61F0200]

def islandWords (displacement : Int) : List (BitVec 32) :=
  islandInstructions ++ [BitVec.ofInt 32 displacement]

/-- The extracted instruction encoders produce the three veneer words
constructed by Rust helpers. Rust writes the LDRSW word directly. -/
theorem a64_island_encoder_words :
    encode.aarch64.adr 16#u8 0#i32 = ok 0x10000010#u32 ∧
    encode.aarch64.addsub_reg false false 16#u8 16#u8 17#u8 0#u32 0#u32 =
      ok 0x8B110210#u32 ∧
    encode.aarch64.br 16#u8 = ok 0xD61F0200#u32 := by
  simp (disch := decide) only [encode.aarch64.adr, encode.aarch64.addsub_reg, encode.aarch64.br,
    encode.aarch64.r, lift, bind_ok, ushl_lit, ushr_lit, Bool.false_eq_true, ite_false]
  exact ⟨rfl, rfl, rfl⟩

/-- The Rust veneer writes each of the four instruction words and the
literal with the extracted A64Emitter.w. -/
def emitIsland (e : encode.aarch64.A64Emitter) (displacement : Int) :
    Result encode.aarch64.A64Emitter :=
  (islandWords displacement).foldlM (fun emitter w => encode.aarch64.A64Emitter.w emitter ⟨w⟩) e

private theorem writeWords (e : encode.aarch64.A64Emitter) (words : List (BitVec 32))
    (room : e.buf.val.length + 4 * words.length ≤ U32.max) :
    ∃ out, words.foldlM (fun emitter w => encode.aarch64.A64Emitter.w emitter ⟨w⟩) e = ok out ∧
      out.buf.val = e.buf.val ++ (words.map le32).flatten := by
  induction words generalizing e with
  | nil => exact ⟨e, rfl, by simp⟩
  | cons w words ih =>
    obtain ⟨next, written, bytes⟩ := w_spec e ⟨w⟩ (by simp only [List.length_cons] at room; omega)
    have bound : next.buf.val.length + 4 * words.length ≤ U32.max := by
      rw [bytes, List.length_append]
      simp only [le32, List.length_cons, List.length_nil] at room ⊢
      omega
    obtain ⟨out, result, suffix⟩ := ih next bound
    refine ⟨out, ?_, ?_⟩
    · simpa only [List.foldlM_cons, written, bind_tc_eq, bind_ok] using result
    · simp [suffix, bytes, List.append_assoc]

theorem a64_emit_branch_island (e : encode.aarch64.A64Emitter) (displacement : Int)
    (room : e.buf.val.length + 20 ≤ U32.max) :
    ∃ out, emitIsland e displacement = ok out ∧
      CodeAt out.buf.val e.buf.val.length (islandWords displacement) := by
  obtain ⟨out, result, bytes⟩ := writeWords e (islandWords displacement) (by exact room)
  exact ⟨out, result, e.buf.val, [], by simpa using bytes, rfl⟩

/-- Bridge the additional native instructions used by veneers and helper
calls. Normal instructions still use the repository's decoder and ISA
semantics. Fetch addresses, including the read-only literal, are absolute. -/
inductive A64NativeStep (fetch : Nat → Option (BitVec 32)) : A64St → A64St → Prop where
  | isa {s t w i} : fetch s.pc = some w → decodeA64 w = some i → ExecA64 s i t →
      A64NativeStep fetch s t
  | adr {s w rd lo hi} : fetch s.pc = some w →
      decodeA64 w = some (.adr false rd lo hi) →
      A64NativeStep fetch s (s.wz rd (BitVec.ofNat 64 s.pc + (hi ++ lo).signExtend 64)).adv
  | islandLoad {s w} : fetch s.pc = some 0xB9801211 →
      fetch ((s.x 16 + 16).toNat) = some w →
      A64NativeStep fetch s (s.wz 17 (w.signExtend 64)).adv
  | islandBranch {s} : fetch s.pc = some 0xD61F0200 → (s.x 16).toNat % 4 = 0 →
      A64NativeStep fetch s { s with pc := (s.x 16).toNat }

def a64NativeLTS (fetch : Nat → Option (BitVec 32)) : LTS where
  St := A64St
  step s e t := e = none ∧ A64NativeStep fetch s t
  final _ _ := False

theorem A64NativeStep.asStep {fetch s t} (step : A64NativeStep fetch s t) :
    (a64NativeLTS fetch).step s none t := ⟨rfl, step⟩

private theorem island_target (pc target : Nat) (targetFits : target < 2 ^ 64)
    (signedRange : -(2 ^ 31 : Int) ≤ (target : Int) - pc ∧ (target : Int) - pc < 2 ^ 31) :
    (BitVec.ofNat 64 pc +
      (BitVec.ofInt 32 ((target : Int) - pc)).signExtend 64).toNat = target := by
  have hs := BitVec.toInt_ofInt_eq_self (w := 32) (by decide) signedRange.1 signedRange.2
  rw [BitVec.signExtend, hs, ← BitVec.ofInt_natCast 64 pc, ← BitVec.ofInt_add]
  have sum : (pc : Int) + ((target : Int) - pc) = target := by omega
  rw [sum, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt targetFits]

/-- Execute the actual four-word veneer. The signed 32-bit literal is relative
to the full 64-bit ADR address, so both positive and negative deltas work. -/
theorem a64_execute_branch_island {fetch : Nat → Option (BitVec 32)} (s : A64St) (target : Nat)
    (targetFits : target < 2 ^ 64) (targetAligned : target % 4 = 0) (fetchFits : s.pc + 16 < 2 ^ 64)
    (signedRange : -(2 ^ 31 : Int) ≤ (target : Int) - s.pc ∧ (target : Int) - s.pc < 2 ^ 31)
    (words : ∀ i w, (islandWords ((target : Int) - s.pc))[i]? = some w →
      fetch (s.pc + 4 * i) = some w) :
    ∃ t, Star (a64NativeLTS fetch) s [] t ∧ t.pc = target ∧
      (∀ r, r ≠ 16 → r ≠ 17 → t.x r = s.x r) ∧
      t.sp = s.sp ∧ t.nzcv = s.nzcv ∧ t.mem = s.mem := by
  let delta := BitVec.ofInt 32 ((target : Int) - s.pc)
  let address := BitVec.ofNat 64 s.pc
  let adr := (s.wz 16 address).adv
  let load := (adr.wz 17 (delta.signExtend 64)).adv
  let add := (load.wz 16 (address + delta.signExtend 64)).adv
  let finish := { add with pc := (add.x 16).toNat }
  have stepAdr : A64NativeStep fetch s adr := by
    have h := A64NativeStep.adr (words 0 0x10000010 rfl) (show
      decodeA64 0x10000010 = some (.adr false 16 0 0) from rfl)
    have zero : ((0 : BitVec 19) ++ (0 : BitVec 2)).signExtend 64 = 0 := by decide
    have addr : BitVec.ofNat 64 s.pc + 0 = address := by simp [address]
    rw [zero, addr] at h
    exact h
  have literal : (adr.x 16 + 16).toNat = s.pc + 16 := by
    change (address + 16).toNat = s.pc + 16
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show s.pc < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt fetchFits
  have stepLoad : A64NativeStep fetch adr load :=
    A64NativeStep.islandLoad (words 1 0xB9801211 rfl) (by rw [literal]; exact words 4 delta rfl)
  have stepAdd : A64NativeStep fetch load add := by
    refine .isa (words 2 0x8B110210 rfl) (show
      decodeA64 0x8B110210 = some (.addSubReg false false 0 16 16 17 0) from rfl) ?_
    have h := ExecA64.addSubReg (s := load) (sub := false) (flags := false) (sh := 0)
      (rd := 16) (rn := 16) (rm := 17) (amt := 0) (by decide)
    simpa [add, load, adr, A64St.wz, A64St.rz, A64St.adv, shiftReg, Function.update] using h
  have dest : (add.x 16).toNat = target := island_target s.pc target targetFits signedRange
  have stepBr : A64NativeStep fetch add finish :=
    .islandBranch (words 3 0xD61F0200 rfl) (by rw [dest]; exact targetAligned)
  refine ⟨finish, .step stepAdr.asStep (.step stepLoad.asStep
    (.step stepAdd.asStep (.step stepBr.asStep (.refl _)))), dest, ?_, rfl, rfl, rfl⟩
  intro r h16 h17
  simp [finish, add, load, adr, A64St.adv, A64St.wz, Function.update, h16, h17]

/-- A patched B or BL reaches an in-range island. The veneer then reaches
the far function, preserving the incoming x30 for B or the new link for BL. -/
theorem a64_linked_branch_island {fetch : Nat → Option (BitVec 32)} (s : A64St)
    (island target : Nat) (pos : Usize) (old : BitVec 32) (words : Int) (link : Bool)
    (opcode : old &&& 0xFC000000 = a64CallOpcode link)
    (patched : fetch s.pc = some (a64CallFixup pos old words).bits)
    (aligned : (island : Int) - s.pc = 4 * words)
    (inRange : -(2 ^ 25 : Int) ≤ words ∧ words < 2 ^ 25)
    (targetFits : target < 2 ^ 64) (targetAligned : target % 4 = 0) (fetchFits : island + 16 < 2 ^ 64)
    (signedRange : -(2 ^ 31 : Int) ≤ (target : Int) - island ∧ (target : Int) - island < 2 ^ 31)
    (veneer : ∀ i w, (islandWords ((target : Int) - island))[i]? = some w →
      fetch (island + 4 * i) = some w) :
    ∃ t, Star (a64NativeLTS fetch) s [] t ∧ t.pc = target ∧
      t.x 30 = (if link then BitVec.ofNat 64 (s.pc + 4) else s.x 30) ∧
      (∀ r, r ≠ 16 → r ≠ 17 → r ≠ 30 → t.x r = s.x r) ∧
      t.sp = s.sp ∧ t.nzcv = s.nzcv ∧ t.mem = s.mem := by
  let entry := if link then { s.wz 30 (BitVec.ofNat 64 (s.pc + 4)) with pc := island }
    else { s with pc := island }
  have entryPc : entry.pc = island := by cases link <;> rfl
  have dest := a64_function_target s.pc island words aligned inRange
  have step : A64NativeStep fetch s entry := by
    refine .isa patched (a64_decode_function_fixup pos old words link opcode) ?_
    cases link
    · exact .branch dest
    · exact .branchLink dest
  obtain ⟨t, run, pc, preserved, sp, flags, mem⟩ :=
    a64_execute_branch_island (fetch := fetch) entry target targetFits targetAligned
      (by simpa only [entryPc]) (by simpa only [entryPc]) (by simpa only [entryPc])
  refine ⟨t, .step step.asStep run, pc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [preserved 30 (by decide) (by decide)]
    cases link <;> rfl
  · intro r h16 h17 h30
    rw [preserved r h16 h17]
    cases link <;> simp [entry, A64St.wz, Function.update, h30]
  · exact sp.trans (by cases link <;> rfl)
  · exact flags.trans (by cases link <;> rfl)
  · exact mem.trans (by cases link <;> rfl)

private theorem codeAt_index {code : List U8} {words : List (BitVec 32)} {pc : Nat}
    (image : CodeAt code pc words) (i : Nat) (w : BitVec 32) (word : words[i]? = some w) :
    fetch32 code (pc + 4 * i) = some w := by
  induction words generalizing pc i with
  | nil => simp at word
  | cons head tail ih =>
    cases i with
    | zero =>
      have h : head = w := by simpa using word
      subst w
      simpa using codeAt_head image
    | succ i =>
      have position : pc + 4 * (i + 1) = pc + 4 + 4 * i := by omega
      rw [position]
      exact ih (codeAt_tail image) i (by simpa using word)

/-- Link a B/BL to an emitted island in the same image with the extracted
four-byte patch, then execute straight through the decoded veneer. -/
theorem a64_patch_branch_island (code : Slice U8) (s : A64St) (pos : Usize)
    (old : BitVec 32) (link : Bool) (island target : Nat) (words : Int) (pc : pos.val = s.pc)
    (branch : CodeAt code.val pos.val [old]) (opcode : old &&& 0xFC000000 = a64CallOpcode link)
    (veneer : CodeAt code.val island (islandWords ((target : Int) - island)))
    (disjoint : pos.val + 4 ≤ island ∨ island + 20 ≤ pos.val)
    (aligned : (island : Int) - s.pc = 4 * words)
    (inRange : -(2 ^ 25 : Int) ≤ words ∧ words < 2 ^ 25)
    (targetFits : target < 2 ^ 64) (targetAligned : target % 4 = 0) (fetchFits : island + 16 < 2 ^ 64)
    (signedRange : -(2 ^ 31 : Int) ≤ (target : Int) - island ∧ (target : Int) - island < 2 ^ 31) :
    ∃ linked t, encode.patch_u32 code pos ⟨(a64CallFixup pos old words).bits⟩ = ok linked ∧
      Star (a64NativeLTS (fetch32 linked.val)) s [] t ∧ t.pc = target ∧
      t.x 30 = (if link then BitVec.ofNat 64 (s.pc + 4) else s.x 30) ∧
      (∀ r, r ≠ 16 → r ≠ 17 → r ≠ 30 → t.x r = s.x r) ∧
      t.sp = s.sp ∧ t.nzcv = s.nzcv ∧ t.mem = s.mem := by
  obtain ⟨linked, _, patch, contents, site, _, _⟩ :=
    a64_patch_function code pos old island words link branch opcode (by simpa [pc]) inRange
  let bytes := ((islandWords ((target : Int) - island)).map le32).flatten
  have original : BytesAt code.val island bytes := veneer
  have size : bytes.length = 20 := by simp [bytes, islandWords, islandInstructions, le32]
  have kept : CodeAt linked.val island (islandWords ((target : Int) - island)) :=
    contents.preserve_instruction original (by
      intro j hj
      have : j = 0 := by omega
      subst j
      rw [size]
      exact disjoint.symm)
  obtain ⟨t, run, rest⟩ := a64_linked_branch_island s island target pos old words link opcode
    (by simpa only [pc] using site) aligned inRange targetFits targetAligned fetchFits signedRange
    (codeAt_index kept)
  exact ⟨linked, t, patch, run, rest⟩

private def farCall : A64St :=
  ⟨0x100000000, fun _ => 0, 0, ⟨false, false, false, false⟩, fun _ => 0⟩

private def farCallImage (pc : Nat) : Option (BitVec 32) :=
  if pc = 0x100000000 then some 0x94000001
  else if 0x100000004 ≤ pc then (islandWords 0x08000004)[(pc - 0x100000004) / 4]?
  else none

/-- A target beyond the signed branch-immediate range, at a 64-bit address.
A sparse word image represents the untouched gap between the island and target. -/
theorem a64_far_call_witness :
    (2 ^ 27 : Int) < (0x108000008 : Int) - farCall.pc ∧
    ∃ t, Star (a64NativeLTS farCallImage) farCall [] t ∧
      t.pc = 0x108000008 ∧ t.x 30 = 0x100000004 := by
  refine ⟨by decide, ?_⟩
  have veneer : ∀ i w, (islandWords 0x08000004)[i]? = some w →
      farCallImage (0x100000004 + 4 * i) = some w := by
    intro i w word
    have ne : 0x100000004 + 4 * i ≠ 0x100000000 := by omega
    have ge : 0x100000004 ≤ 0x100000004 + 4 * i := by omega
    have index : (0x100000004 + 4 * i - 0x100000004) / 4 = i := by omega
    simpa only [farCallImage, ite_eq_right ne, ite_eq_left ge, index] using word
  obtain ⟨t, run, target, link, _⟩ := a64_linked_branch_island (fetch := farCallImage) farCall
    0x100000004 0x108000008 0#usize 0x94000000 1 true rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) veneer
  exact ⟨t, run, target, link⟩

end BeamcProofs.Sim

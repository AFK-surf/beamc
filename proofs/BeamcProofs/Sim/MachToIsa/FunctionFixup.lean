/- Direct cross-function relocations in the assembled text section. -/
import BeamcProofs.Sim.MachToIsa.A64FinalLayout
import BeamcProofs.Sim.MachToIsa.X86FinalLayout

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs
open BeamcProofs.X86 (decodeX86 le32val le32val_le32)
open BeamcProofs.A64 (decodeA64 decode_fixed)

structure RelocationWord where
  pos : Std.Usize
  bits : BitVec 32

/-- A four-byte relocation writes the extracted encoder's little-endian
word in place. The text section and every offset outside the word survive. -/
theorem patch_relocation (code : Slice Std.U8) (fix : RelocationWord)
    (bound : fix.pos.val + 4 ≤ code.length) :
    ∃ linked, encode.patch_u32 code fix.pos ⟨fix.bits⟩ = ok linked ∧
      PatchedWords code.val (fun _ => fix.pos.val) (fun _ => fix.bits) 1 linked.val := by
  obtain ⟨linked, patched, hlen, bytes⟩ :=
    Patch.patch_u32_spec code fix.pos ⟨fix.bits⟩ bound
  have initial : PatchedWords code.val (fun _ => fix.pos.val) (fun _ => fix.bits) 0 code.val :=
    ⟨rfl, by simp, fun _ _ => rfl⟩
  exact ⟨linked, patched, initial.step bound (by simp) hlen bytes⟩

/-- Apply the in-range layout fixups in program order. Each write is the
same extracted operation used by the Rust encoders. -/
def linkFunctions (fix : Nat → RelocationWord) : Nat → Slice Std.U8 → Result (Slice Std.U8)
  | 0, code => ok code
  | n + 1, code => do
    let linked ← linkFunctions fix n code
    encode.patch_u32 linked (fix n).pos ⟨(fix n).bits⟩

theorem link_functions_spec (code : Slice Std.U8) (fix : Nat → RelocationWord) (n : Nat)
    (bounds : ∀ k, k < n → (fix k).pos.val + 4 ≤ code.length)
    (disjoint : ∀ k l, l < k → k < n →
      (fix k).pos.val + 4 ≤ (fix l).pos.val ∨ (fix l).pos.val + 4 ≤ (fix k).pos.val) :
    ∃ linked, linkFunctions fix n code = ok linked ∧
      PatchedWords code.val (fun k => (fix k).pos.val) (fun k => (fix k).bits) n linked.val := by
  induction n with
  | zero => exact ⟨code, rfl, rfl, by simp, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨previous, hp, hwords⟩ := ih (fun k hk => bounds k (by omega))
      (fun k l hl hk => disjoint k l hl (by omega))
    have bound := bounds n (by omega)
    obtain ⟨linked, hlinked, hlen, hbytes⟩ :=
      Patch.patch_u32_spec previous (fix n).pos ⟨(fix n).bits⟩ (by change (fix n).pos.val + 4 ≤ previous.val.length; rw [hwords.len]; exact bound)
    exact ⟨linked, by simp only [linkFunctions, hp, bind_ok, hlinked],
      hwords.step bound (fun l hl => disjoint n l hl (by omega)) hlen hbytes⟩

/-- Linking keeps an instruction whose byte range misses every relocation word. -/
theorem PatchedWords.preserve_instruction {original linked pos words n pc bytes}
    (h : PatchedWords original pos words n linked) (atPC : BytesAt original pc bytes)
    (disjoint : ∀ k, k < n → pc + bytes.length ≤ pos k ∨ pos k + 4 ≤ pc) :
    BytesAt linked pc bytes := by
  apply atPC.preserve h.len
  intro j hj he
  apply h.unchanged j
  intro k hk hin
  rcases disjoint k hk with hd | hd <;> omega

/-- The one-byte opcode precedes the x86 displacement field.
AArch64's link bit instead lives inside the patched word. -/
def x86CallOpcode (link : Bool) : Std.U8 := if link then 232#u8 else 233#u8

def x86CallBytes (link : Bool) (disp : BitVec 32) : List Std.U8 :=
  x86CallOpcode link :: le32 disp

def x86CallFixup (pos target : Std.U32) : RelocationWord :=
  ⟨UScalar.cast .Usize pos, x86Displacement pos target⟩

/-- The program rel32 patch completes a CALL or tail JMP using the original
opcode and the extracted `patch_u32`. -/
theorem x86_patch_function (code : Slice Std.U8) (pc : Nat) (pos target : Std.U32)
    (link : Bool) (hpos : pos.val = pc + 1)
    (opcode : BytesAt code.val pc [x86CallOpcode link])
    (bound : pos.val + 4 ≤ code.length) :
    ∃ linked, encode.patch_u32 code (x86CallFixup pos target).pos
      ⟨(x86CallFixup pos target).bits⟩ = ok linked ∧
      PatchedWords code.val (fun _ => pos.val) (fun _ => x86Displacement pos target) 1 linked.val ∧
      BytesAt linked.val pc (x86CallBytes link (x86Displacement pos target)) := by
  have castPos : (x86CallFixup pos target).pos.val = pos.val := U32.cast_Usize_val_eq pos
  obtain ⟨linked, patched, hbytes⟩ := patch_relocation code (x86CallFixup pos target)
    (by rw [castPos]; exact bound)
  simp only [x86CallFixup, U32.cast_Usize_val_eq] at hbytes
  have stillOpcode := opcode.preserve hbytes.len (fun j _ hj => hbytes.unchanged j (by
    intro n _ hn
    change j < pc + 1 at hj
    omega))
  have displacement := hbytes.words 0 (by decide)
  rw [hpos] at displacement
  exact ⟨linked, patched, hbytes, stillOpcode.append displacement⟩

/-- Direct AArch64 B/BL keeps the top six bits of the original instruction,
as in `branch_islands::set_branch`. -/
def a64CallFixup (pos : Std.Usize) (old : BitVec 32) (words : Int) : RelocationWord :=
  ⟨pos, (old &&& 0xFC000000#32) ||| (BitVec.ofInt 32 words &&& 0x03FFFFFF#32)⟩

def a64CallOpcode (link : Bool) : BitVec 32 := if link then 0x94000000 else 0x14000000

theorem a64_decode_function_fixup (pos : Std.Usize) (old : BitVec 32) (words : Int)
    (link : Bool) (opcode : old &&& 0xFC000000#32 = a64CallOpcode link) :
    decodeA64 (a64CallFixup pos old words).bits = some (.branch link ((BitVec.ofInt 32 words).setWidth 26)) := by
  have htop : (a64CallFixup pos old words).bits &&& 0xFC000000#32 = a64CallOpcode link := by
    rw [← opcode]
    simp only [a64CallFixup]
    bitblast
  have low : (a64CallFixup pos old words).bits.extractLsb' 0 26 = (BitVec.ofInt 32 words).setWidth 26 := by
    simp only [a64CallFixup]
    bitblast
  cases link with
  | false =>
    rw [decode_fixed (M := 0xFC000000#32) (P := 0x14000000#32)
      (fun w h => by unfold decodeA64; decode_with h; rfl) htop]
    have hb := congrArg (fun w : BitVec 32 => w.getLsbD 31) htop
    have hb' : (a64CallFixup pos old words).bits.getLsbD 31 = false := by
      simpa [a64CallOpcode] using hb
    rw [hb', low]
  | true =>
    rw [decode_fixed (M := 0xFC000000#32) (P := 0x94000000#32)
      (fun w h => by unfold decodeA64; decode_with h; rfl) htop]
    have hb := congrArg (fun w : BitVec 32 => w.getLsbD 31) htop
    have hb' : (a64CallFixup pos old words).bits.getLsbD 31 = true := by
      simpa [a64CallOpcode] using hb
    rw [hb', low]

theorem a64_function_target (pc target : Nat) (words : Int)
    (aligned : (target : Int) - pc = 4 * words)
    (range : -(2 ^ 25 : Int) ≤ words ∧ words < 2 ^ 25) :
    brTarget pc ((BitVec.ofInt 32 words).setWidth 26).toInt = some target := by
  have signed : ((BitVec.ofInt 32 words).setWidth 26).toInt = words := by
    rw [← BitVec.signExtend_eq_setWidth_of_le _ (by decide : 26 ≤ 32),
      BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ (by decide : 26 ≤ 32),
      BitVec.toInt_ofInt, Int.bmod_bmod_of_dvd (by decide : 2 ^ 26 ∣ 2 ^ 32)]
    simpa only [BitVec.toInt_ofInt] using BitVec.toInt_ofInt_eq_self (by decide : 0 < 26) range.1 range.2
  rw [signed]
  have h : (pc : Int) + 4 * words = target := by omega
  simp [brTarget, h]

/-- In-range branch-island resolution uses the original word and one
four-byte patch. The target is the function entry supplied by the layout. -/
theorem a64_patch_function (code : Slice Std.U8) (pos : Std.Usize)
    (old : BitVec 32) (target : Nat) (words : Int) (link : Bool)
    (original : CodeAt code.val pos.val [old])
    (opcode : old &&& 0xFC000000#32 = a64CallOpcode link)
    (aligned : (target : Int) - pos.val = 4 * words)
    (range : -(2 ^ 25 : Int) ≤ words ∧ words < 2 ^ 25) :
    ∃ linked, encode.read_u32 code pos = ok ⟨old⟩ ∧
      encode.patch_u32 code pos ⟨(a64CallFixup pos old words).bits⟩ = ok linked ∧
      PatchedWords code.val (fun _ => pos.val) (fun _ => (a64CallFixup pos old words).bits)
        1 linked.val ∧
      fetch32 linked.val pos.val = some (a64CallFixup pos old words).bits ∧
      decodeA64 (a64CallFixup pos old words).bits = some (.branch link ((BitVec.ofInt 32 words).setWidth 26)) ∧
      brTarget pos.val ((BitVec.ofInt 32 words).setWidth 26).toInt = some target := by
  obtain ⟨bound, bytes⟩ := codeAt_single_bytes original
  obtain ⟨linked, patched, hbytes⟩ := patch_relocation code (a64CallFixup pos old words) bound
  have hcode : CodeAt linked.val pos.val [(a64CallFixup pos old words).bits] :=
    hbytes.words 0 (by decide)
  exact ⟨linked, Patch.read_u32_spec code pos old bound bytes, patched, hbytes,
    codeAt_head hcode, a64_decode_function_fixup pos old words link opcode,
    a64_function_target pos.val target words aligned range⟩

/-- Decode and execute a patched x86 call or tail jump. The source continuation
is the instruction following CALL, while the JMP leaves RSP untouched. -/
theorem x86_linked_transfer {code : List Std.U8} (s : X86St) (pos target : Std.U32)
    (link : Bool) (hpos : pos.val = s.pc + 1)
    (range : -(2 ^ 31 : Int) ≤ (target.val : Int) - (pos.val + 4 : Nat) ∧
      (target.val : Int) - (pos.val + 4 : Nat) < 2 ^ 31)
    (bytes : BytesAt code s.pc (x86CallBytes link (x86Displacement pos target))) :
    (x86LTS code).step s none
      (if link then s.call 5 target.val else { s with pc := target.val }) := by
  have dest := x86_branch_target s.pc 5 pos target (by omega) range
  let w := x86Displacement pos target
  have hreassemble : le32val (w.setWidth 8) ((w >>> 8).setWidth 8) ((w >>> 16).setWidth 8)
      ((w >>> 24).setWidth 8) = w := le32val_le32 w
  have htarget : x86Target s.pc 5
      (le32val (w.setWidth 8) ((w >>> 8).setWidth 8) ((w >>> 16).setWidth 8)
        ((w >>> 24).setWidth 8)) = some target.val := hreassemble.symm ▸ dest
  cases link with
  | false =>
    refine x86_step bytes ?_ (ExecX86.jmp htarget)
    change decodeX86 ((x86CallBytes false w).map (·.bv)) = _
    simp (config := {decide := true}) [x86CallBytes, x86CallOpcode, le32, decodeX86, X86.kind]
  | true =>
    refine x86_step bytes ?_ (ExecX86.call htarget)
    change decodeX86 ((x86CallBytes true w).map (·.bv)) = _
    simp (config := {decide := true}) [x86CallBytes, x86CallOpcode, le32, decodeX86, X86.kind]

/-- Execute the in-range B or BL from the linked text. BL sets the return
address in x30, and B leaves it intact. -/
theorem a64_linked_transfer {code : List Std.U8} (s : A64St) (w : BitVec 32)
    (link : Bool) (words : BitVec 26) (target : Nat)
    (fetch : fetch32 code s.pc = some w)
    (decoded : decodeA64 w = some (.branch link words))
    (dest : brTarget s.pc words.toInt = some target) :
    (a64LTS code).step s none
      (if link then { s.wz 30 (BitVec.ofNat 64 (s.pc + 4)) with pc := target }
        else { s with pc := target }) := by
  cases link with
  | false => exact a64_step fetch decoded (ExecA64.branch dest)
  | true => exact a64_step fetch decoded (ExecA64.branchLink dest)

/-- The extracted emitter supplies a function id and code offset. Program
layout resolves the id before applying the in-range relocation. -/
def x86ResolveFunction (entries : Array Std.U32) (fix : encode.FuncFixup) : Option RelocationWord :=
  entries[fix.func.val]?.map (x86CallFixup fix.pos)

def a64ResolveFunction (entries : Array Std.U32) (text : Slice Std.U8) (fix : encode.FuncFixup) :
    Result (Option RelocationWord) :=
  match entries[fix.func.val]? with
  | none => ok none
  | some target => do
    let pos := UScalar.cast .Usize fix.pos
    let old ← encode.read_u32 text pos
    ok (some (a64CallFixup pos old.bv (((target.val : Int) - fix.pos.val) / 4)))

/-- The linked x86 image preserves the one-byte opcode and changes only its
displacement, even when other function sites have also been linked. -/
theorem x86_program_transfer {code linked : List Std.U8} {fix : Nat → RelocationWord}
    {n k : Nat} (hpatch : PatchedWords code (fun k => (fix k).pos.val)
      (fun k => (fix k).bits) n linked)
    (s : X86St) (entries : Array Std.U32) (fx : encode.FuncFixup) (target : Std.U32)
    (site : k < n) (resolved : x86ResolveFunction entries fx = some (fix k))
    (entry : entries[fx.func.val]? = some target) (link : Bool) (pos : fx.pos.val = s.pc + 1)
    (opcode : BytesAt code s.pc [x86CallOpcode link])
    (disjoint : ∀ j, j < n → s.pc + 1 ≤ (fix j).pos.val ∨ (fix j).pos.val + 4 ≤ s.pc)
    (range : -(2 ^ 31 : Int) ≤ (target.val : Int) - (fx.pos.val + 4 : Nat) ∧
      (target.val : Int) - (fx.pos.val + 4 : Nat) < 2 ^ 31) :
    (x86LTS linked).step s none
      (if link then s.call 5 target.val else { s with pc := target.val }) := by
  have word : fix k = x86CallFixup fx.pos target := by
    simpa only [x86ResolveFunction, entry, Option.map_some, Option.some.injEq] using resolved.symm
  have h := hpatch.words k site
  rw [word] at h
  change BytesAt linked (UScalar.cast .Usize fx.pos).val
    (le32 (x86Displacement fx.pos target)) at h
  rw [U32.cast_Usize_val_eq, pos] at h
  have code := hpatch.preserve_instruction opcode (fun j hj => disjoint j hj)
  exact x86_linked_transfer s fx.pos target link pos range (code.append h)

/-- A final in-range AArch64 function site decodes to the layout entry and
preserves the link bit from the original word. -/
theorem a64_program_transfer {code : Slice Std.U8} {linked : List Std.U8} {fix : Nat → RelocationWord}
    {n k : Nat} (hpatch : PatchedWords code.val (fun k => (fix k).pos.val)
      (fun k => (fix k).bits) n linked)
    (s : A64St) (entries : Array Std.U32) (fx : encode.FuncFixup) (target : Std.U32)
    (site : k < n) (old : BitVec 32) (resolved : a64ResolveFunction entries code fx = ok (some (fix k)))
    (entry : entries[fx.func.val]? = some target) (link : Bool) (pos : fx.pos.val = s.pc)
    (original : CodeAt code.val fx.pos.val [old])
    (opcode : old &&& 0xFC000000#32 = a64CallOpcode link) (words : Int)
    (aligned : (target.val : Int) - fx.pos.val = 4 * words)
    (range : -(2 ^ 25 : Int) ≤ words ∧ words < 2 ^ 25) :
    (a64LTS linked).step s none
      (if link then { s.wz 30 (BitVec.ofNat 64 (s.pc + 4)) with pc := target.val }
        else { s with pc := target.val }) := by
  have scale : ((target.val : Int) - fx.pos.val) / 4 = words := by omega
  obtain ⟨bound, bytes⟩ := codeAt_single_bytes original
  have read : encode.read_u32 code (UScalar.cast .Usize fx.pos) = ok ⟨old⟩ := by
    apply Patch.read_u32_spec
    · simpa only [U32.cast_Usize_val_eq] using bound
    · simpa only [U32.cast_Usize_val_eq] using bytes
  simp only [a64ResolveFunction, entry, read, bind_ok, scale] at resolved
  have word : fix k = a64CallFixup (UScalar.cast .Usize fx.pos) old words :=
    Option.some.inj (Result.ok_injective resolved).symm
  let fixup := a64CallFixup (UScalar.cast .Usize fx.pos) old words
  have h := hpatch.words k site
  rw [word] at h
  change CodeAt linked (UScalar.cast .Usize fx.pos).val [fixup.bits] at h
  rw [U32.cast_Usize_val_eq, pos] at h
  apply a64_linked_transfer s fixup.bits link ((BitVec.ofInt 32 words).setWidth 26) target.val
  · exact codeAt_head h
  · exact a64_decode_function_fixup _ old words link opcode
  · apply a64_function_target
    · simpa only [pos] using aligned
    · exact range

end BeamcProofs.Sim

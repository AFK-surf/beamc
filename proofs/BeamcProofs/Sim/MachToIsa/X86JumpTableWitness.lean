/- R10 witness of the x86-64 jump-table premises (`X86JumpTable.lean`): the bytes `emit_jump_table`
writes at offset 0 for `r = r11` and two targets, its table patched as `patch_jump_table` does
(targets at offsets 0 and 19). `X86TableStub`, `X86TableWords` and `TextLoaded` hold together, and
both entries run to their targets. -/
import BeamcProofs.Sim.MachToIsa.X86JumpTable

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.JumpTableWitness

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

/-- `add r11, r10`. -/
def addBytes : List Std.U8 := [0x4D#u8, 0x01#u8, 0xD3#u8]
/-- `jmp r11`. -/
def jmpBytes : List Std.U8 := [0x41#u8, 0xFF#u8, 0xE3#u8]

/-- The stub (17 bytes), `ud2`, one padding byte and the table at 20: entries `0 - 20`, `19 - 20`. -/
def code : List Std.U8 :=
  (leaRipBytes 11#u8 13#32 ++ (movsxdTableBytes 10#u8 11#u8 ++ (addBytes ++ jmpBytes))) ++
    ([15#u8, 11#u8, 0#u8] ++ (le32 (BitVec.ofInt 32 (-20)) ++ le32 (BitVec.ofInt 32 (-1))))

def targets : List Std.U32 := [7#u32, 8#u32]
def addr (l : Std.U32) : Nat := if l = 7#u32 then 0 else 19
def mem : Memory := fun a => ((code[a.toNat]?).map (·.bv)).getD 0

def stub : X86TableStub code [] 0 11#u8 20 where
  disp := 13#32
  add := addBytes
  jmp := jmpBytes
  bytes := ⟨[], _, rfl, rfl⟩
  target := by decide
  addLen := by decide
  addDec := by decide
  jmpLen := by decide
  jmpDec := by decide
  local_ := by intro q hq; cases hq

theorem words : X86TableWords code 20 targets addr := by
  intro i l h
  rcases i with _ | _ | i
  · cases h
    exact ⟨BitVec.ofInt 32 (-20), ⟨code.take 20, code.drop 24, rfl, rfl⟩, by decide⟩
  · cases h
    exact ⟨BitVec.ofInt 32 (-1), ⟨code.take 24, [], rfl, rfl⟩, by decide⟩
  · simp [targets] at h

theorem loaded : TextLoaded code mem 20 (4 * targets.length) := by
  intro a b _ h1 hb
  have h2 : a < 28 := h1
  simp only [mem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), hb,
    Option.map_some, Option.getD_some]

/-- Every index of the table dispatches to its target on the witness bytes. -/
theorem dispatches (i : Nat) (l : Std.U32) (h : targets[i]? = some l) :
    ∃ x, Star (x86LTSR code [] fun _ => none)
      { pc := 0, r := fun _ => BitVec.ofNat 64 i, flags := ⟨none, none, none, none, none⟩, mem := mem }
      [] x ∧ x.pc = addr l := by
  obtain ⟨d, hb, ht⟩ := words i l h
  have hi : i < 2 := (List.getElem?_eq_some_iff.mp h).1
  have hm : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  have small : addr l < 2 ^ 64 := by unfold addr; split <;> decide
  obtain ⟨f, run⟩ := x86R_jumpTable_run (dataAddr := fun _ => none) (relocs := [])
    (s := { pc := 0, r := fun _ => BitVec.ofNat 64 i, flags := ⟨none, none, none, none, none⟩,
            mem := mem })
    stub (by decide) (by decide) (by decide)
    (by
      simp only [BitVec.toNat_ofNat, hm]
      exact read32_text loaded (by omega) (by simp only [targets, List.length]; omega) hb) ht small
  exact ⟨_, run, rfl⟩

end BeamcProofs.Sim.JumpTableWitness

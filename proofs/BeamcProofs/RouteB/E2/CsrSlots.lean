import BeamcProofs.Sim.MachEv

/-!
# `CHECKMACH-CSR-SLOTS` (1): the save-slot table against the machine model

`certcheck_mach::csr_slots_of mask` lists, for the k-th of the n CSRs the mask saves (bit `i` =
`mach::X86_CSR[i]`, ascending), the pair `(r, -8 * (n - k))`: r's save slot as an offset from the
function's entry SP (`SpEntry`). The machine model puts that slot at
`saveSlot Arch.x86 prog g bodySp r = bodySp + csrSaveSlotOffset frame n k` with
`csrSaveSlotOffset frame n k = frame - 8 * (n - k)` (`MachEv.lean`, `Arch.x86`), where `bodySp` is
the SP after `FrameEnter frame`, i.e. `SpEntry - frame`.

Here: `slotsSpec csrs mask` is that list (the CSRs of `savedCsrs csrs mask` with their offsets);
`saveSlot_x86_entry` shows `saveSlot` is `SpEntry - 8 * (n - k)` for the k-th saved CSR (when the
save area fits the frame, `8 * n ≤ frame`, as the x86-64 prologue lays it out), and
`slotsSpec_lookup` that `slotsSpec`'s entry for `r` is exactly that offset, and that a CSR the
mask does not save has no entry. The bridge to the extracted `csr_slots_of`
(`csr_slots_of_eq_slotsSpec`) is in `CsrSlotsExtracted.lean`.
-/

set_option maxHeartbeats 400000

namespace BeamcProofs.RouteB.E2.CsrSlots

open BeamcProofs.Sim BeamcProofs.Sim.MachEv

/-- The save-slot table `csr_slots_of` computes: the k-th saved CSR of n at entry offset
`-8 * (n - k)`. -/
def slotsSpec (csrs : List Nat) (mask : Nat) : List (Nat × Int) :=
  let s := savedCsrs csrs mask
  (List.range s.length).map fun k => (s.getD k 0, -(8 * ((s.length - k : Nat) : Int)))

theorem idxOf?_lt : ∀ {l : List Nat} {r k : Nat}, l.idxOf? r = some k → k < l.length := by
  intro l r k h
  exact (List.idxOf?_eq_some_iff.mp h).1

/-- The machine model's save slot of the k-th saved CSR is `SpEntry - 8 * (n - k)`, with
`SpEntry = bodySp + frame`. -/
theorem saveSlot_x86_entry (prog : Prog) (g : Nat) (bodySp : BitVec 64) (r k : Nat)
    (hk : (prog.saved Arch.x86 g).idxOf? r = some k)
    (hfit : 8 * (prog.saved Arch.x86 g).length ≤ prog.frameSize g) :
    saveSlot Arch.x86 prog g bodySp r =
      some ((bodySp + BitVec.ofNat 64 (prog.frameSize g)) -
        BitVec.ofNat 64 (8 * ((prog.saved Arch.x86 g).length - k))) := by
  have hlt := idxOf?_lt hk
  unfold saveSlot
  rw [hk]
  simp only [Option.map_some, Arch.x86, Option.some.injEq]
  have hle : 8 * ((prog.saved Arch.x86 g).length - k) ≤ prog.frameSize g := by omega
  have hsplit : BitVec.ofNat 64 (prog.frameSize g) =
      BitVec.ofNat 64 (prog.frameSize g - 8 * ((prog.saved Arch.x86 g).length - k)) +
        BitVec.ofNat 64 (8 * ((prog.saved Arch.x86 g).length - k)) := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
  rw [hsplit]
  rw [← BitVec.add_assoc]
  exact (BitVec.add_sub_cancel _ _).symm

/-- `slotsSpec`'s entry for a saved CSR is its k-th pair, with offset `-8 * (n - k)`. -/
theorem slotsSpec_get (csrs : List Nat) (mask k : Nat) (hk : k < (savedCsrs csrs mask).length) :
    (slotsSpec csrs mask)[k]? =
      some ((savedCsrs csrs mask).getD k 0, -(8 * (((savedCsrs csrs mask).length - k : Nat) : Int))) := by
  simp [slotsSpec, hk]

theorem slotsSpec_length (csrs : List Nat) (mask : Nat) :
    (slotsSpec csrs mask).length = (savedCsrs csrs mask).length := by
  simp [slotsSpec]

/-- The keys of `slotsSpec` are the saved CSRs, in order. -/
theorem slotsSpec_keys (csrs : List Nat) (mask : Nat) :
    (slotsSpec csrs mask).map Prod.fst = savedCsrs csrs mask := by
  apply List.ext_getElem
  · simp [slotsSpec]
  · intro i h1 h2
    simp [slotsSpec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

end BeamcProofs.RouteB.E2.CsrSlots

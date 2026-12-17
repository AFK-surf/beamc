import BeamcProofs.CertCheck.MemAtProphecy
import BeamcProofs.CertCheck.SegStep

/-!
# `SLOT-MONO` / `SLOT-MEM-SAME` per walk step (LV)

The two step facts under `CMPMEM-PROPHECY` and `MEMAT-PROPHECY`, stated for one step of the walk
(`SlotStep`) and lifted to a run (`slotMono_of_steps`):

* **`SlotStep a b`**: the step keeps the epoch and only appends to the write list, or it raises the
  epoch. Every kind of walk step is one:
  - `rebuild` / substitution / branch facts (`Coh.Step`: memory and epoch unchanged): `slotStep_of_step`;
  - `apply_writes` (loop 0 keeps memory and epoch, loop 1 appends `memList …`): `slotStep_applyWrites`;
  - a collection (`ApplyGcSpec`: `ep = st1.epoch + 1`) or a barrier (`new_epoch`: `epoch + 1`):
    `slotStep_of_epoch_lt`.
* **Same slot, same memory** (`SLOT-MEM-SAME`): a `SlotStep` that keeps the slot keeps the write list
  (`mem_eq_of_sameSlot`), and then `HoldsM` at both ends reads the same machine memory when the
  step keeps the epoch's entry memory and the written nodes' words (`machMem_eq_of_holds`; both are
  what `segStep` and `Ex` / `ρx` give: `E'.memAt = E.memAt`, `ρ' x = ρ x` below the old arena).
-/

namespace BeamcProofs.CertCheck.SlotStep

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.ApplyWrites
open BeamcProofs.CertCheck.CmpProphecyRun

/-- One walk step's effect on the slot: same epoch with the write list extended, or a later epoch. -/
def SlotStep (a b : MState) : Prop :=
  (b.epoch.val = a.epoch.val ∧ a.mem.val <+: b.mem.val) ∨ a.epoch.val < b.epoch.val

theorem slotLe_of_slotStep {a b : MState} (h : SlotStep a b) : SlotLe (slotOf a) (slotOf b) := by
  unfold SlotLe slotOf
  rcases h with ⟨he, hp⟩ | hl
  · exact Or.inr ⟨he.symm, hp.length_le⟩
  · exact Or.inl hl

/-- **`SLOT-MONO`** for a run whose consecutive points are walk steps. -/
theorem slotMono_of_steps {st : Nat → MState} {i : Nat}
    (h : ∀ j, j < i → SlotStep (st j) (st (j + 1))) : SlotMono st i :=
  fun j hj => slotLe_of_slotStep (h j hj)

/-- `rebuild`, substitution and branch-fact moves keep memory and epoch. -/
theorem slotStep_of_step {a b : Arena × MState} (s : Step a b) : SlotStep a.2 b.2 := by
  refine .inl ⟨by rw [s.2.2.2.2.1], ?_⟩
  rw [s.2.2.2.1]

/-- A collection or a barrier raises the epoch. -/
theorem slotStep_of_epoch_lt {a b : MState} (h : a.epoch.val < b.epoch.val) : SlotStep a b := .inr h

/-- **`apply_writes`** keeps the epoch and appends to the write list. -/
theorem slotStep_applyWrites (R : Reads) {ar ar' : Arena} {st st' : MState} {ws : Slice SegWrite}
    (ba : Below (ar, st)) (noOvf : ar'.overflow = false)
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st')) : SlotStep st st' := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st2, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  subst ok1 ar1 st2
  obtain ⟨s01, hpost⟩ := loop0_spec R ba h0
  dsimp only at s01 hpost
  obtain ⟨hlv, hla, -, -⟩ := hpost rfl
  have b1 : Below (ar', st1) := below_of ba s01 noOvf
  obtain ⟨-, hep, -, hmem2, -, -⟩ := loop1_spec b1.1 hlv hla h1
  have stmem : st1.mem = st.mem := s01.1.2.2.2.1
  have step : st1.epoch = st.epoch := s01.1.2.2.2.2.1
  refine .inl ⟨by rw [hep.1, step], ?_⟩
  rw [hmem2, stmem]
  exact List.prefix_append _ _

/-- **Same slot, same write list.** -/
theorem mem_eq_of_sameSlot {a b : MState} (h : SlotStep a b) (same : slotOf b = slotOf a) :
    b.mem.val = a.mem.val := by
  unfold slotOf at same
  simp only [Prod.mk.injEq] at same
  rcases h with ⟨_, hp⟩ | hl
  · exact (hp.eq_of_length same.2.symm).symm
  · omega

/-- **`SLOT-MEM-SAME`** for one step: the same epoch and write list, the epoch's entry memory kept
and the written nodes' words kept, so `HoldsM` reads the same machine memory at both ends. -/
theorem machMem_eq_of_holds {ρ ρ' : Nat → BitVec 64} {φ φ' : Nat → FlagState} {E E' : WEnv}
    {st st' : MState} {R R' : Reads} (h1 : HoldsM ρ φ E st R) (h2 : HoldsM ρ' φ' E' st' R')
    (ep : st'.epoch = st.epoch) (mem : st'.mem.val = st.mem.val)
    (mAt : E'.memAt st.epoch.val = E.memAt st.epoch.val)
    (words : ∀ e ∈ st.mem.val, ρ' e.1.val = ρ e.1.val ∧ ρ' e.2.2.val = ρ e.2.2.val) :
    R'.mem = R.mem := by
  obtain ⟨M, hM, hR⟩ := h1.mem
  obtain ⟨M', hM', hR'⟩ := h2.mem
  rw [ep, mAt, hM] at hM'
  cases hM'
  rw [hR, hR', mem]
  exact BeamcProofs.CertCheck.SegStep.applyWrites_congr _ _ words

end BeamcProofs.CertCheck.SlotStep

import BeamcProofs.RouteB.Checker.MachInv

/-!
# `HOLDSM-FACTS` at the path start (owner LV)

`certcheck_mach::path` (`certcheck_mach.rs`, after the `start_loc` loop) sets
`st.mem_facts = st.mem.len()`: every entry of the start write list is an entry-memory fact, the
contract's memory location (`MachLoc::Slot` / `MachLoc::CtxWord`, `start_loc`) at its meaning's
word. `HoldsM.facts` at the start is then the contract's memory half: each such location of the
entry memory holds the word (`StartMemHolds`, named premise: at the entry cut the start write list
is empty (`BootEntry.EntryStart.mem`), so it holds vacuously (`startMemHolds_nil`); at a later cut
it is what the path that exits there checked, `cut_sound`).
-/

namespace BeamcProofs.RouteB.Checker.MachInv

open Aeneas.Std
open BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.SsaSym.W

/-- **The contract's memory half at the start** (named premise, owner LV / `cut_sound`): every
entry `(a, w, x)` of the start write list holds in the epoch's entry memory under `ρ`. -/
def StartMemHolds (ρ : Nat → BitVec 64) (E : WEnv)
    (st : BeamcCore.CertCheck.certcheck_mach.MState) : Prop :=
  ∀ M, E.memAt st.epoch.val = some M → ∀ e ∈ st.mem.val, M.read64 (ρ e.1.val) = ρ e.2.2.val

/-- With an empty start write list (the entry cut) the contract's memory half is vacuous. -/
theorem startMemHolds_nil {ρ : Nat → BitVec 64} {E : WEnv}
    {st : BeamcCore.CertCheck.certcheck_mach.MState} (h : st.mem.val = []) :
    StartMemHolds ρ E st := by
  intro M _ e he
  rw [h] at he
  cases he

/-- **`HoldsM.facts` at the path start**: `path` makes every start write an entry-memory fact
(`mem_facts = mem.len()`), and each holds in the entry memory (`StartMemHolds`). -/
theorem holdsM_facts_start {ρ : Nat → BitVec 64} {E : WEnv}
    {st : BeamcCore.CertCheck.certcheck_mach.MState}
    (hlen : st.mem_facts.val = st.mem.val.length) (hm : StartMemHolds ρ E st) :
    st.mem_facts.val ≤ st.mem.val.length ∧
    ∀ M, E.memAt st.epoch.val = some M → ∀ j (hj : j < st.mem.val.length),
      j < st.mem_facts.val → M.read64 (ρ st.mem.val[j].1.val) = ρ st.mem.val[j].2.2.val :=
  ⟨hlen.le, fun M hM j hj _ => hm M hM _ (List.getElem_mem hj)⟩

/-- **`HoldsM` at the path start** from its other three fields and the start's facts. -/
theorem holdsM_start {ρ : Nat → BitVec 64} {φ : Nat → FlagState} {E : WEnv}
    {st : BeamcCore.CertCheck.certcheck_mach.MState} {R' : Reads}
    (regs : ∀ r x, RegHolds st r x → R'.reg r = ρ x)
    (flags : st.flags.val ≠ 4294967295 → R'.flagState.Equiv (φ st.flags.val))
    (mem : ∃ M, E.memAt st.epoch.val = some M ∧ R'.mem = applyWrites ρ M st.mem.val)
    (hlen : st.mem_facts.val = st.mem.val.length) (hm : StartMemHolds ρ E st) :
    HoldsM ρ φ E st R' :=
  ⟨regs, flags, mem, holdsM_facts_start hlen hm⟩

end BeamcProofs.RouteB.Checker.MachInv

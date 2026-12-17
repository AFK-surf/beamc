import BeamcProofs.RouteB.Checker.JustifiesWord

/-!
# `DERIVE-ALIVE-LIVE` at the path start (owner LV)

`certcheck_mach::path` opens the path with `ps.alive = [(0, alive0)]`, `alive0 = start_alive(..)`:
the leaves of the values the start contract binds (`LocMeaning::Val`, WORD-ALIVE epoch 0). Before
any boundary pushes another entry, `AliveLive ps ep Ew` is then exactly: every leaf of `alive0` is
live in the start valuation's environment (`StartLeavesLive`, named premise; at the entry cut the
leaves are the parameters' `Val` nodes, live in `BootStart.bootLive`; discharged where
`BootCoh.boot_cohAtE_entry` and the extracted `start_alive` meet, with `HOLDSM-FACTS`).
-/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W

/-- **The start leaves are live** (named premise, owner LV): every leaf `start_alive` returns is
live in `Ew`. -/
def StartLeavesLive (alive0 : alloc.vec.Vec Std.U32) (Ew : WEnv) : Prop :=
  ∀ x ∈ alive0.val, Ew.live x.val

/-- At the start the only alive entry is epoch 0's. -/
theorem pAlive_start {ps : certcheck_mach.path_check.P} {alive0 : alloc.vec.Vec Std.U32}
    (h : ps.alive.val = [(0#u32, alive0)]) {ep : Std.U32} {u : Nat} (hp : PAlive ps ep u) :
    ep = 0#u32 ∧ ∃ x ∈ alive0.val, x.val = u := by
  obtain ⟨e, he, hep, hx⟩ := hp
  rw [h] at he
  simp only [List.mem_singleton] at he
  subst he
  exact ⟨hep.symm, hx⟩

/-- **`AliveLive` at the path start**, every epoch: from `StartLeavesLive`. -/
theorem aliveLive_start {ps : certcheck_mach.path_check.P} {alive0 : alloc.vec.Vec Std.U32}
    {Ew : WEnv} (h : ps.alive.val = [(0#u32, alive0)]) (hl : StartLeavesLive alive0 Ew)
    (ep : Std.U32) : AliveLive ps ep Ew := by
  intro u hp
  obtain ⟨-, x, hx, rfl⟩ := pAlive_start h hp
  exact hl x hx

end BeamcProofs.RouteB.Cut.Word

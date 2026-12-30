import BeamcProofs.Top.ThunkReturnLive

/-!
# A process killed at the boot landing (`SCOPE-LANDING-PENDING`)

One model, `ThunkReturnLive.modelLive`, for which the whole loader premise `LoadsImageX86` holds and
a fetch does deliver an exit, shows both ends of the landing (`killed_landing`):

* a process boots in a world where no exit has been fetched (`Runtime.fetchedExit = none`), so the
  hypothesis of `LandingAlive.landing_alive_x86` is not empty in such a model, and its premise on the
  argument rows' calls (`MachEv.F0ArgKeepsExit`) holds there too, by whatever names;
* at the landing, in that world, the run ends by its return and is not marked `killed`;
* at the same landing state in the world the fetch leaves, the process is marked `killed` and the
  run has no `EventFinal`: `NativeRefines.terminal` asks nothing of it and `progress` covers it by
  `envEndAt`.

Not shown: a native run that reaches the landing with an exit fetched. A run of a certified x86-64
program from a world without one cannot (`landing_alive_x86`).
-/

namespace BeamcProofs.Top.KilledLandingWitness

open BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Sim
open BeamcProofs.Top BeamcProofs.Top.LoadsImageWitness BeamcProofs.Top.ThunkReturnLive
open BeamcProofs.Top.F0.RunData (objF0)

/-- A process at the landing. -/
def landed : X86St := { bootState 0 [] [] with pc := bootRetNat }

/-- A process that has fetched no exit. -/
def fresh : Process Bool := ⟨⟨0, 0, 0, 0⟩, 0, #[], {}, false⟩

theorem fresh_boots : ∃ native, modelLive.boot objF0 ⟨31, 32, []⟩ fresh native :=
  exportBootF0.boot_nonempty (img := objF0) (call := ⟨31, 32, []⟩) (entry := 342)
    (BootArgs.of_immediate (by decide) (fun _ m => (List.not_mem_nil m).elim) rfl rfl rfl) (by decide)

/-- **The joint witness** of the landing laws: the booted world holds no exit, the next fetch brings
one, and the same landing state is a return in the first world and a kill in the second. -/
theorem killed_landing :
    General.LoadsImageX86 (obj := objF0) modelLive noFuns bootRetBV noLiterals ∧
    (∃ native, modelLive.boot objF0 ⟨31, 32, []⟩ fresh native) ∧
    runtimeLive.fetchedExit fresh.world = none ∧
    (∀ names, MachEv.F0ArgKeepsExit names runtimeLive) ∧
    (∀ pid, (runtimeLive.fetch fresh.world pid).1.exit = some .nil ∧
      (runtimeLive.fetch fresh.world pid).2 = true) ∧
    ¬ abiLive.envEndAt landed false .killed ∧
    (∃ last final, EventFinal abiLive ⟨landed, false⟩ last final) ∧
    abiLive.envEndAt landed true .killed ∧
    ∀ last final, ¬ EventFinal abiLive ⟨landed, true⟩ last final := by
  have pc : x86View.pc landed = bootRetBV.toNat := by rw [bootRetBV_toNat]; rfl
  have alive : ¬ abiLive.envEndAt landed false .killed := fun h => by
    have := (returnLanding_live.killed landed false pc).mp h
    cases this
  have killed : abiLive.envEndAt landed true .killed :=
    (returnLanding_live.killed landed true pc).mpr rfl
  refine ⟨loadsImage_live, fresh_boots, rfl,
    fun _ _ _ _ _ _ _ _ => by rw [runtimeLive_bifStep_world], fun _ => ⟨rfl, rfl⟩,
    alive, ?_, killed, ?_⟩
  · rcases returnLanding_live.done landed false pc with ⟨v, h⟩ | ⟨e, h⟩ | h
    · exact ⟨_, _, .returned (s := ⟨landed, false⟩) h alive⟩
    · exact ⟨_, _, .exited (s := ⟨landed, false⟩) h alive⟩
    · exact absurd h alive
  · intro last final ended
    cases ended with
    | exited _ h => exact h killed
    | returned _ h => exact h killed

end BeamcProofs.Top.KilledLandingWitness

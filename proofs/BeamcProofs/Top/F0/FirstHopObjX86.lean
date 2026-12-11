/-
**The first hop on F0 as `Compose.lean`'s `FirstHop`** (B4, x86-64): `firstHopF0` on the object
the top theorem runs (`x86LTSR obj.text obj.relocs`, reduction sites `obj.redsSites`), and the
boot relation B3's `BootNative` uses.

* The object's text is the certified text, padded (`BodyPlain obj.text obj.relocs`: `∃ pad,
  obj.text = imgF0.text ++ pad`, the shape the trace's `agrees` gives).
* `obj.redsSites = imgF0.redsSites` is a premise: the reduction-site table stays a headline
  parameter (lead ruling 12-11, `REDS-SITES-SOURCE`).
-/
import BeamcProofs.Top.F0.Compose
import BeamcProofs.Top.F0.FirstHopX86

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.F0.FirstHopObjX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Sim BeamcProofs.Spec BeamcProofs.Spec.Mach
open MachEv RunData FirstHopX86

variable {World : Type} {model : NativeModel X86St World} {obj : Image} {mabi : Abi} {prog : Prog}
  {ret : Nat} {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)}

/-- The `MachEv` runtime table of the top theorem. -/
abbrev tblOf (thunkOf : Nat → Option ThunkKind) (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : AbiTable World :=
  abiTable (W := World) Arch.x86 thunkOf unpack exportOf

/-- **The first hop of `f0_end_to_end`** on F0, x86-64. -/
noncomputable def firstHopObjF0 (quiet : CodeQuietX86 obj.text model.abi)
    (plain : BodyPlain obj.text obj.relocs) (hreds : obj.redsSites = imgF0.redsSites)
    (P : ProgF0 mabi prog ret) (T : TblF0 (tblOf (World := World) thunkOf unpack exportOf) thunkOf unpack exportOf)
    (yrel : RelocAtX86 obj.relocs 350 "beamrt_yield_thunk")
    (thunk : ThunkReturnX86 obj.text obj.relocs model.abi model.runtime (x86RedsBackend obj.text)
      costsF0 (yieldClass mabi prog model.runtime (tblOf thunkOf unpack exportOf)))
    (kill : YieldKillEnd model.abi model.runtime mabi prog (tblOf thunkOf unpack exportOf))
    (apply : ApplyPlanX86 obj.text obj.relocs model.abi model.runtime (x86RedsBackend obj.text)
      costsF0 mabi prog (tblOf thunkOf unpack exportOf) ret depF0 startF0)
    (land : ReturnLandingX86 obj.text model.abi mabi prog ret)
    (landOk : ∀ {ms : State World}, Guard Arch.x86 mabi prog (tblOf thunkOf unpack exportOf) ms →
      OffInMemX86 prog ms ∧ LandingValX86 mabi prog ms) (noSite : costsF0 ret = none) :
    FirstHop (x86LTSR obj.text obj.relocs) (x86RedsBackend obj.text) model obj mabi prog thunkOf
      unpack exportOf := by
  obtain ⟨text, sm, rs, en, rl⟩ := obj
  cases hreds
  exact firstHopF0 quiet plain P T yrel thunk kill apply land landOk noSite

/-- **F0-BOOT for `BootNative`**: a booted native state at the x-entry of `f`, whose state after
the x-entry (`xentryPostF0`) is related by `IsaMachEvRelX86` to a `MachEv` initial state `s0`, is
related to `s0` by the first hop, with nothing owed. -/
theorem firstHopObjF0_related_boot (quiet : CodeQuietX86 obj.text model.abi)
    (plain : BodyPlain obj.text obj.relocs) (hreds : obj.redsSites = imgF0.redsSites)
    (P : ProgF0 mabi prog ret) (T : TblF0 (tblOf (World := World) thunkOf unpack exportOf) thunkOf unpack exportOf)
    (yrel : RelocAtX86 obj.relocs 350 "beamrt_yield_thunk")
    (thunk : ThunkReturnX86 obj.text obj.relocs model.abi model.runtime (x86RedsBackend obj.text)
      costsF0 (yieldClass mabi prog model.runtime (tblOf thunkOf unpack exportOf)))
    (kill : YieldKillEnd model.abi model.runtime mabi prog (tblOf thunkOf unpack exportOf))
    (apply : ApplyPlanX86 obj.text obj.relocs model.abi model.runtime (x86RedsBackend obj.text)
      costsF0 mabi prog (tblOf thunkOf unpack exportOf) ret depF0 startF0)
    (land : ReturnLandingX86 obj.text model.abi mabi prog ret)
    (landOk : ∀ {ms : State World}, Guard Arch.x86 mabi prog (tblOf thunkOf unpack exportOf) ms →
      OffInMemX86 prog ms ∧ LandingValX86 mabi prog ms) (noSite : costsF0 ret = none)
    {f : Nat} (f3 : f < 3) {native : EventState X86St World} {s0 : State World}
    (init : MachEv.Init Arch.x86 mabi prog f s0) (entry : native.cpu.pc = xentryAddrF0 f)
    (rel : IsaMachEvRelX86 mabi prog s0 (xentryPostF0 f native.cpu)) :
    (firstHopObjF0 quiet plain hreds P T yrel thunk kill apply land landOk noSite).related native s0 [] := by
  obtain ⟨text, sm, rs, en, rl⟩ := obj
  cases hreds
  exact firstHopF0_related_boot quiet plain P T yrel thunk kill apply land landOk noSite f3 init entry rel

/-- The same at a native state already at op 0 (`firstHopF0_related_init`). -/
theorem firstHopObjF0_related_init (quiet : CodeQuietX86 obj.text model.abi)
    (plain : BodyPlain obj.text obj.relocs) (hreds : obj.redsSites = imgF0.redsSites)
    (P : ProgF0 mabi prog ret) (T : TblF0 (tblOf (World := World) thunkOf unpack exportOf) thunkOf unpack exportOf)
    (yrel : RelocAtX86 obj.relocs 350 "beamrt_yield_thunk")
    (thunk : ThunkReturnX86 obj.text obj.relocs model.abi model.runtime (x86RedsBackend obj.text)
      costsF0 (yieldClass mabi prog model.runtime (tblOf thunkOf unpack exportOf)))
    (kill : YieldKillEnd model.abi model.runtime mabi prog (tblOf thunkOf unpack exportOf))
    (apply : ApplyPlanX86 obj.text obj.relocs model.abi model.runtime (x86RedsBackend obj.text)
      costsF0 mabi prog (tblOf thunkOf unpack exportOf) ret depF0 startF0)
    (land : ReturnLandingX86 obj.text model.abi mabi prog ret)
    (landOk : ∀ {ms : State World}, Guard Arch.x86 mabi prog (tblOf thunkOf unpack exportOf) ms →
      OffInMemX86 prog ms ∧ LandingValX86 mabi prog ms) (noSite : costsF0 ret = none)
    {f : Nat} (f3 : f < 3) {t : EventState X86St World} {s0 : State World}
    (init : MachEv.Init Arch.x86 mabi prog f s0) (rel : IsaMachEvRelX86 mabi prog s0 t.cpu) :
    (firstHopObjF0 quiet plain hreds P T yrel thunk kill apply land landOk noSite).related t s0 [] := by
  obtain ⟨text, sm, rs, en, rl⟩ := obj
  cases hreds
  exact firstHopF0_related_init quiet plain P T yrel thunk kill apply land landOk noSite f3 init rel

/-- **`FirstHopLocal` of `firstHopObjF0`** (the first hop's local progress, `Compose.lean`): a
native state related to a guarded `MachEv` state from which no path reaches a `fault` steps, ends or
is at `failStopAt` (`firstHopF0_live`; `NoFaultAhead` rules out its `fault` disjunct). -/
theorem firstHopObjF0_local (quiet : CodeQuietX86 obj.text model.abi)
    (plain : BodyPlain obj.text obj.relocs) (hreds : obj.redsSites = imgF0.redsSites)
    (P : ProgF0 mabi prog ret) (T : TblF0 (tblOf (World := World) thunkOf unpack exportOf) thunkOf unpack exportOf)
    (yrel : RelocAtX86 obj.relocs 350 "beamrt_yield_thunk")
    (thunk : ThunkReturnX86 obj.text obj.relocs model.abi model.runtime (x86RedsBackend obj.text)
      costsF0 (yieldClass mabi prog model.runtime (tblOf thunkOf unpack exportOf)))
    (kill : YieldKillEnd model.abi model.runtime mabi prog (tblOf thunkOf unpack exportOf))
    (apply : ApplyPlanX86 obj.text obj.relocs model.abi model.runtime (x86RedsBackend obj.text)
      costsF0 mabi prog (tblOf thunkOf unpack exportOf) ret depF0 startF0)
    (land : ReturnLandingX86 obj.text model.abi mabi prog ret)
    (landOk : ∀ {ms : State World}, Guard Arch.x86 mabi prog (tblOf thunkOf unpack exportOf) ms →
      OffInMemX86 prog ms ∧ LandingValX86 mabi prog ms) (noSite : costsF0 ret = none) :
    FirstHopLocal (firstHopObjF0 quiet plain hreds P T yrel thunk kill apply land landOk noSite) := by
  obtain ⟨text, sm, rs, en, rl⟩ := obj
  cases hreds
  intro t m owed related guarded noFault _
  rcases firstHopF0_live quiet plain P T yrel thunk kill apply land landOk noSite related guarded with
    live | ⟨k, pre, m', path, faulted⟩
  · exact live
  · exact absurd faulted (noFault k pre m' path)

end BeamcProofs.Top.F0.FirstHopObjX86

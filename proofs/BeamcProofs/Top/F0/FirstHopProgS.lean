/-
**The F0 data of the first hop on `progS`** (B4): `ProgF0` and `TblF0`, the program and table
facts `firstHopF0` reads, discharged on V2's `progS er` / `thunkOfS` / `unpackS` / `exportOfS`
(`Sim/F0/WitnessStF0.lean`) by evaluation; no data premise is left.
-/
import BeamcProofs.Top.F0.FirstHopObjX86
import BeamcProofs.Sim.F0.WitnessStF0

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.F0.FirstHopProgS

open beamc_core BeamcProofs BeamcProofs.Sim BeamcProofs.Spec.Mach MachEv RunData
open BeamcProofs.Top.F0.LocalLayoutX86 BeamcProofs.Top.F0.FirstHopX86
open BeamcProofs.Sim.F0.WitnessStF0 BeamcProofs.Sim.F0.AbiWitness

local macro "er_decide" : tactic =>
  `(tactic| first | decide | (simp only [progS]; decide) | (simp only [Prog.saved, progS]; decide))

/-- At every step start, the program's op address is the layout's. -/
theorem retAddr_firsts : ∀ f, f < 3 → ∀ st ∈ stepsOf f,
    (BeamcProofs.Sim.F0.RetAddr.retAddrX86 f st.first.val).toNat = addrF0 f st.first.val := by
  decide

theorem addrAgree_progS (er : BitVec 64) : AddrAgree (progS er) := by
  intro f k f3 hk
  unfold firstF0 at hk
  obtain ⟨st, hm, he⟩ := List.any_eq_true.mp hk
  simp only [beq_iff_eq] at he
  subst he
  exact retAddr_firsts f f3 st hm

theorem frame_progS (er : BitVec 64) : ∀ f, f = 1 ∨ f = 2 → (progS er).frameSize f = 8 := by
  rintro f (rfl | rfl) <;> er_decide

theorem saved_progS (er : BitVec 64) : ∀ f, f = 1 ∨ f = 2 → (progS er).saved Arch.x86 f = [] := by
  rintro f (rfl | rfl) <;> er_decide

/-- **`ProgF0` on `progS er`**, with the boot return address `er`. -/
theorem progF0_progS (er : BitVec 64) : ProgF0 abiReal (progS er) er.toNat where
  funcs := rfl
  addr := addrAgree_progS er
  frame := frame_progS er
  saved := saved_progS er
  xret := by er_decide
  entryRet := rfl
  funcAt _ := rfl
  xoff := rfl
  guard := by decide
  real := rfl
  roots1 := by er_decide
  roots2 := by er_decide

/-- Op `k`, if a `CallFunc`, calls `ApplyMfaPacked`. -/
def callsApply : Option mach.MachOp → Bool
  | some (.CallFunc g _) => thunkOfS g.val == some .applyMfaPacked
  | _ => true

/-- Every `CallFunc` of F0 calls thunk `-4` (`ApplyMfaPacked`). -/
theorem callFunc_thunks : ∀ f, f < 3 → ∀ k, k < (opsF0 f).length → callsApply (opsF0 f)[k]? = true := by
  decide

/-- **`TblF0` on V2's table.** -/
theorem tblF0_S {World : Type} :
    TblF0 (abiTable (W := World) Arch.x86 thunkOfS unpackS exportOfS) thunkOfS unpackS exportOfS where
  table := rfl
  apply {f k g sp} f3 h := by
    have := callFunc_thunks f f3 k (List.getElem?_eq_some_iff.mp h).1
    rw [h] at this; simpa [callsApply] using this
  noExport _ _ _ := rfl

open BeamcProofs.Top.F0.FirstHopObjX86 in
/-- **The first hop of `f0_end_to_end` on `progS er`**: `firstHopObjF0` with the F0 data
discharged (`progF0_progS`, `tblF0_S`). -/
noncomputable def firstHopS {World : Type} {model : NativeModel X86St World} {obj : Image}
    (er : BitVec 64) (quiet : CodeQuietX86 obj.text model.abi)
    (plain : BodyPlain obj.text obj.relocs) (hreds : obj.redsSites = imgF0.redsSites)
    (yrel : RelocAtX86 obj.relocs 350 "beamrt_yield_thunk")
    (thunk : ThunkReturnX86 obj.text obj.relocs model.abi model.runtime (x86RedsBackend obj.text)
      costsF0 (yieldClass abiReal (progS er) model.runtime (tblOf thunkOfS unpackS exportOfS)))
    (kill : YieldKillEnd model.abi model.runtime abiReal (progS er) (tblOf thunkOfS unpackS exportOfS))
    (apply : ApplyPlanX86 obj.text obj.relocs model.abi model.runtime (x86RedsBackend obj.text)
      costsF0 abiReal (progS er) (tblOf thunkOfS unpackS exportOfS) er.toNat depF0 startF0)
    (land : ReturnLandingX86 obj.text model.abi (progS er) er.toNat)
    (noSite : costsF0 er.toNat = none) :
    FirstHop (x86LTSR obj.text obj.relocs) (x86RedsBackend obj.text) model obj abiReal (progS er)
      thunkOfS unpackS exportOfS :=
  firstHopObjF0 quiet plain hreds (progF0_progS er) tblF0_S yrel thunk kill apply land noSite

end BeamcProofs.Top.F0.FirstHopProgS

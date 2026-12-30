import BeamcProofs.Top.Pipeline
import BeamcProofs.Sim.MachEv
import BeamcCore.Verify.Funs

/-!
# The linker symbols of the runtime callees, and which of them may end the process

`x86CalleeSym` names each runtime callee's thunk as `thunk_symbol` (beamc-core
`abi_names/native_thunk.rs`) does; the names are the same on every native target (the `x86` in
the identifiers is historical: the A64 premise reads the same names). Moved here from
`NativeOpFactsX86Cert` (same constant names) so that `MarksRuntime` can state Q5's `killed` branch
over them: `mayExitSym` is the set of thunk symbols whose `abiTable` row `mayExit`. That is the
Lean `abiTable` column, kept in step by `calleeMayExit_row`; K2's entry table has no `may_exit`
column yet (ENV-END v4 P2-3 asks for one, the same source as the certified callee list).
-/

namespace BeamcProofs.Top.OpFactsX86Cert

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach BeamcCore.Verify

/-! ## The linker symbols of the runtime callees -/

/-- The symbol `thunk_symbol` names for id `g` (empty when it names none). -/
noncomputable def symOfId (g : Std.U32) : String :=
  open Classical in
  if h : ∃ S, abi_names.native_thunk.thunk_symbol g = .ok (some S) then h.choose else ""

/-- The reserved id of a native thunk (`NativeThunk::FIRST_FUNC_ID + index`, the `@native` group). -/
def thunkIdOf : ThunkKind → Std.U32
  | .bifDirect => ⟨BitVec.ofNat 32 (2 ^ 32 - 5)⟩
  | .applyMfaPacked => ⟨BitVec.ofNat 32 (2 ^ 32 - 4)⟩
  | .recvNext => ⟨BitVec.ofNat 32 (2 ^ 32 - 3)⟩
  | .flatMapPut1 => ⟨BitVec.ofNat 32 (2 ^ 32 - 2)⟩
  | .flatMapGet1 => ⟨BitVec.ofNat 32 (2 ^ 32 - 1)⟩

/-- The id `runtime_call` lowers `CallRt s` to (`NativeThunk::from_rt`, `func_id`). -/
noncomputable def rtIdOf (s : mach.RtSym) : Std.U32 :=
  open Classical in
  if h : ∃ nt g, abi_names.native_thunk.NativeThunk.from_rt s = .ok nt ∧
      abi_names.native_thunk.NativeThunk.func_id nt = .ok g then h.choose_spec.choose else 0#u32

/-- The grow thunk's id. -/
noncomputable def growId : Std.U32 :=
  open Classical in
  if h : ∃ g, abi_names.native_thunk.NativeThunk.func_id .GrowStack = .ok g then h.choose else 0#u32

/-- **The x86-64 linker symbol of a runtime callee**: a `CallRt s`'s thunk (`runtime_call`), a native
thunk's, the grow thunk's, each as `thunk_symbol` names its id. -/
noncomputable def x86CalleeSym : Callee → String
  | .rt s => symOfId (rtIdOf s)
  | .thunk k => symOfId (thunkIdOf k)
  | .grow => symOfId growId

/-- Whether the runtime callee's row may end the process with a pending exit (`abiTable`'s `mayExit`
column, `calleeMayExit_row`). -/
def calleeMayExit : Callee → Bool
  | .rt .Yield | .thunk .bifDirect | .thunk .applyMfaPacked | .rt .RecvPeek
  | .rt .RecvWait => true
  -- main's rows (rt-row-family table): `GcAlloc`, `MakeFun`, `ApplyFun`, `ApplyMfa` may exit; `BifCmp` does not.
  | .rt .GcAlloc | .rt .MakeFun | .rt .ApplyFun | .rt .ApplyMfa => true
  | .rt .Prim => true
  | .grow => false
  | .rt .Raise | .rt .Send => false
  | .thunk .recvNext | .rt .RecvRemove => false
  | _ => false

/-- `calleeMayExit` is `abiTable`'s `mayExit` column, on every target and for every instance. -/
theorem calleeMayExit_row {W : Type} (arch : Arch) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) (c : Callee) :
    ((abiTable (W := W) arch thunkOf unpack exportOf).row c).mayExit = calleeMayExit c := by
  cases c with
  | rt s => cases s <;> rfl
  | thunk k => cases k <;> rfl
  | grow => rfl

/-- **The thunk symbols that may end the process** (ENV-END v4, P2-3): the linker symbols of the
callees whose row `mayExit`. -/
def mayExitSym (sym : String) : Prop :=
  ∃ c, calleeMayExit c = true ∧ x86CalleeSym c = sym

end BeamcProofs.Top.OpFactsX86Cert

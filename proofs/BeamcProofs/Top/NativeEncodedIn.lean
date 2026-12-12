import BeamcProofs.EncodeVerifyFacts
import BeamcProofs.Sim.MachToIsa.LocalLayout

/-!
# The strengthened encoding facts `nativeMachEv` reads (narrow scope: `NarrowKinds`)

`EncodeVerify.EncodedFacts` (#1278) gives, for a kind-0 step, `x86BlockAt` / `a64BlockAt`: the
op's effect is reached by *some* run of its bytes (`BlockX86`). The native ⇒ `MachEv` direction
needs the native run to be *forced* through the block: every step inside the block's bytes and
the only one from its state (`BlockInX86` / `BlockInA64`, `RunWithin`), the pinned debit encoded
exactly (`X86DebitEncoding`), local branches decoded to their label addresses, and fall-through
addresses contiguous. That is the shape of `X86LocalLayout` / `A64LocalLayout` (B3), which
`x86_local_machEv` / `a64_local_machEv` (`MachEvLocal.lean`) take.

V5's ruling (12-12 05:06, (a)+(b)): Front B proves the In versions of the block lemmas and the
`Jmp` / `Jcc` branch decoding (target = `lpc`); V1b adds E7' (debit encoding) and updates
`EncodedFacts`. Until those land, `nativeMachEv`'s proof takes the statements below as named
hypotheses (`ENC-IN-X86`, `ENC-IN-A64` in the tsv comment rows), to be replaced by V1b's theorem.

**Narrow scope (`NarrowKinds`).** Every step covers one op (`count = 1`); with E1 (`StepsCover`
from 0) step `j` of function `i` is op `j`, so `stepAddr addrs i` is the op address function the
local layout is stated over. A64 narrow steps never defer a move (`pending = none`). The local
layout constrains only the local ops (`LocalStraight`, labels, `Jmp` / `Jcc`); PRIM / RT /
GROW_CALL steps (call and grow sequences leaving the block) get a site clause, added with the
call / grow edges (milestone 2).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim BeamcProofs.EncodeVerify
open BeamcProofs.Sim.StepEncodedF0 (fnSteps fnOps)

/-- The step kinds of the narrow certified build (V5 / V1b, 12-12 05:27): `OP = 0`,
`PRIM = 2`, `RT = 4`, `GROW_CALL = 9` (`encode::verify::STEP_GROW_CALL`, per-op stack growth;
not the shared a64 stub `STEP_GROW = 5`), nothing outlined. Not a premise: V1b's
`verify_certified_narrowKinds` (12-13 18:00) gives it from `verify_encoded_layout_certified … = ok`,
together with `verify_encoded_layout … = ok`. -/
def NarrowKinds (w : encode.EncodeWitness) : Prop :=
  ∀ (i j : Nat) (st : EncStep), (fnSteps w.steps i)[j]? = some st →
    st.kind.val = 0 ∨ st.kind.val = 2 ∨ st.kind.val = 4 ∨ st.kind.val = 9

/-- **`ENC-IN-X86`**: `verify_encoded_layout` accepting an x86-64 program with `NarrowKinds` steps gives
each function's local layout at the validated step addresses. -/
def EncodedInX86 : Prop :=
  ∀ (prog : mach.PhysMachProgram) (out : encode.CompiledProgram) (w : encode.EncodeWitness)
    (reds : alloc.vec.Vec (Std.U32 × Std.U32)) (addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))),
    out.target = .LinuxX86_64 → NarrowKinds w →
    encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, addrs, rets)) →
    ∀ i < prog.functions.val.length,
      X86LocalLayout (fnOps prog i) out.text.val (stepAddr addrs i) (fun _ => True)

/-- **`ENC-IN-A64`**: as `EncodedInX86`, AArch64 (Linux, macOS), no deferred moves. -/
def EncodedInA64 : Prop :=
  ∀ (prog : mach.PhysMachProgram) (out : encode.CompiledProgram) (w : encode.EncodeWitness)
    (reds : alloc.vec.Vec (Std.U32 × Std.U32)) (addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))),
    out.target ≠ .LinuxX86_64 → NarrowKinds w →
    encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, addrs, rets)) →
    ∀ i < prog.functions.val.length,
      A64LocalLayout (fnOps prog i) out.text.val (stepAddr addrs i) (fun _ => none) (fun _ => True)

end BeamcProofs.Top

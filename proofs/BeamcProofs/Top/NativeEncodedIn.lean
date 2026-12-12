import BeamcProofs.EncodeVerifyFacts
import BeamcProofs.Sim.MachToIsa.LocalLayout

/-!
# The strengthened encoding facts `nativeMachEv` reads (narrow scope: kind-0 steps)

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

**Narrow scope (kind-0).** Every step of the witness is kind 0 (one op, `count = 1`); with E1
(`StepsCover` from 0) step `j` of function `i` is op `j`, so `stepAddr addrs i` is the op address
function the local layout is stated over. A64 kind-0 steps never defer a move (`pending = none`).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim BeamcProofs.EncodeVerify
open BeamcProofs.Sim.StepEncodedF0 (fnSteps fnOps)

/-- Every step of the witness is kind 0 (narrow scope). -/
def AllKind0 (w : encode.EncodeWitness) : Prop :=
  ∀ (i j : Nat) (st : EncStep), (fnSteps w.steps i)[j]? = some st → st.kind.val = 0

/-- **`ENC-IN-X86`**: `verify_encoded_layout` accepting an x86-64 program with kind-0 steps gives
each function's local layout at the validated step addresses. -/
def EncodedInX86 : Prop :=
  ∀ (prog : mach.PhysMachProgram) (out : encode.CompiledProgram) (w : encode.EncodeWitness)
    (reds : alloc.vec.Vec (Std.U32 × Std.U32)) (addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))),
    out.target = .LinuxX86_64 → AllKind0 w →
    encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, addrs, rets)) →
    ∀ i < prog.functions.val.length,
      X86LocalLayout (fnOps prog i) out.text.val (stepAddr addrs i) (fun _ => True)

/-- **`ENC-IN-A64`**: as `EncodedInX86`, AArch64 (Linux, macOS), no deferred moves. -/
def EncodedInA64 : Prop :=
  ∀ (prog : mach.PhysMachProgram) (out : encode.CompiledProgram) (w : encode.EncodeWitness)
    (reds : alloc.vec.Vec (Std.U32 × Std.U32)) (addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))),
    out.target ≠ .LinuxX86_64 → AllKind0 w →
    encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, addrs, rets)) →
    ∀ i < prog.functions.val.length,
      A64LocalLayout (fnOps prog i) out.text.val (stepAddr addrs i) (fun _ => none) (fun _ => True)

end BeamcProofs.Top

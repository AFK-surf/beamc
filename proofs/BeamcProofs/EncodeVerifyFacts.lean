/-
`EncodedFacts` (workflow E, E1–E7; statement only, V1b, 12-12 02:00; proof with the E batches by
12-14 22:00): what `verify_encoded` accepting `out` for `prog` gives, for every program and every
witness `w` (the encoder is not trusted). E8 is `verify_object_tables`'s (`DriverAgrees`).

Read by `Stmt.nativeMachEv` (K2): the native run of a validated `.text` simulates the Mach
program step by step, each step `StepEncoded` at its validated address, labels at validated
addresses, the stack maps at the validated return addresses (`P-B2`, 乙) and the reduction-check
sites exactly the reduction-check steps.

The step and label addresses are the validator's own outputs (`step_addrs`, #1231); no statement
reads `Step.off`. A step's address is where its run starts: for an outlined step that is the call
site, not the stub (`StepEncoded`'s group run starts at the `bl` / `call`). Today `step_addrs` gives
the stub's address for an outlined step; batch B2 of workflow E (12-13 20:00) makes it the site's
(the stub's kept beside it), and E2–E5 are stated for that output. The proof lands after B2. That `verify_encoded_layout`'s `= ok` holds on the certified build's `out` (the
driver runs the same functions chunked, `assemble_verified`) is `META-EXTRACT-ENCODE`.
-/
import BeamcProofs.Sim.MachToIsa.StepEncodedF0
import BeamcProofs.EncodeVerify

namespace BeamcProofs.EncodeVerify

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Mach BeamcCore.Verify BeamcProofs.Sim
open BeamcProofs.Sim.StepEncodedF0 (fnSteps fnOps)

/-- The ISA's `StepEncoded` block predicate over `out`'s text. -/
def blockOf (out : encode.CompiledProgram) : Nat → mach.MachOp → Prop :=
  match out.target with
  | .LinuxX86_64 => x86BlockAt out.text.val
  | _ => a64BlockAt out.text.val

/-- The ISA's group-run predicate over `out`'s text, with label addresses `lpc`. -/
def runOf (out : encode.CompiledProgram) (lpc : Nat → Nat) :
    Nat → List mach.MachOp → List mach.MachOp → Drop → Prop :=
  match out.target with
  | .LinuxX86_64 => x86GroupRunP out.text.val lpc
  | _ => a64GroupRunP out.text.val lpc

/-- The pinned reductions register the validator passes to `reds_cost` (`X86_REGS.reds` = r14,
`A64_REGS.reds` = x27). -/
def redsReg (out : encode.CompiledProgram) : Std.U8 :=
  match out.target with
  | .LinuxX86_64 => mach.X86_REGS.reds
  | _ => mach.A64_REGS.reds

/-- **`EncodedFacts`** (E1–E7 for every program `verify_encoded` accepts). For the steps `w.steps`
and the validator's outputs `(reds, addrs, rets)` (`reds_sites`, `step_addrs`,
`safepoint_rets`), there are label addresses `lpc i l` such that

* labels: every `Label l` of function `i` starts a step, and `lpc i l` is that step's address;
* E1 `StepsCover`: function `i`'s steps tile its ops in order;
* E2–E5 `StepEncoded`: every step is encoded at its validated address: a kind-0 step's op by
  `emit_op`'s block, a group by a run of its prefix (fields resolved: branches to `lpc`, symbols
  and primitives inside the block predicates);
* E6 `P-B2`: `EncodedRowsSound`'s conclusion, the stack-map rows at the return addresses;
* E7 `RedsSites`: `reds` is exactly the `(address, cost)` of the steps where the extracted
  `reds_site_cost` is non-zero. -/
def EncodedFacts : Prop :=
  ∀ (prog : mach.PhysMachProgram) (out : encode.CompiledProgram) (w : encode.EncodeWitness)
    (reds : alloc.vec.Vec (Std.U32 × Std.U32)) (addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))),
    encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, addrs, rets)) →
    ∃ lpc : Nat → Nat → Nat,
      -- labels at validated addresses
      (∀ i k l, (fnOps prog i)[k]? = some (.Label l) →
        ∃ j st, (fnSteps w.steps i)[j]? = some st ∧ st.first.val = k ∧
          lpc i l.val = stepAddr addrs i j) ∧
      -- E1 StepsCover
      (∀ i < prog.functions.val.length,
        stepsCover (fnOps prog i).length (fnSteps w.steps i) 0 = true) ∧
      -- E2–E5 StepEncoded at the walked address
      (∀ i j st, (fnSteps w.steps i)[j]? = some st →
        StepEncoded (blockOf out) (runOf out (lpc i)) (fnOps prog i) (stepAddr addrs i j) st) ∧
      -- E6 P-B2 (乙, `EncodedRowsSound`)
      (∀ i (g : mach.PhysMachFunction), prog.functions.val[i]? = some g →
        BeamcProofs.Sim.SsaToMach.P_B2 (stackMapOf out) (retOf (retsRow rets i))
          (keptOf (retsRow rets i)) g.safepoints.val g.frame_size.val) ∧
      -- E7 RedsSites (the extracted `reds_site_cost`, the one definition of a site)
      (∀ a c, (∃ r ∈ reds.val, r.1.val = a ∧ r.2.val = c) ↔
        ∃ (i : Nat) (g : mach.PhysMachFunction) (j : Nat) (st : EncStep) (k : Std.Usize)
          (c' : Std.U32),
          prog.functions.val[i]? = some g ∧ (fnSteps w.steps i)[j]? = some st ∧
          stepAddr addrs i j = a ∧ k.val = st.first.val ∧
          encode.verify.reds_site_cost (alloc.vec.Vec.deref g.ops) k (redsReg out) = ok c' ∧
          c'.val = c ∧ c ≠ 0)

end BeamcProofs.EncodeVerify

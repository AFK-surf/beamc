/-
**B1 (draft): the state relation of the first hop, native ISA ⇒ `MachEv`** (Front B, for V2's
BACKEND-COMPOSE; K2 assembles the x86-64 function-level hop, P2 the AArch64 one).

`IsaMachEvRelX86 abi prog ms x` / `IsaMachEvRelA64 abi prog ms x` relate a `MachEv` state to an
ISA state. They are built in layers, so K2's local lemmas apply unchanged:

1. **`match_`**: `X86Match (opAddrOf prog ms.func)` / `A64FusedMatch (opAddrOf prog ms.func) pending`
   (`X86Forward` / `A64Forward`, the forms K2's `x86_local_machEv` / `a64_local_machEv` take, #1162):
   the pc is the code address of the current op, `prog.retAddr ms.func ms.m.pc` (the one `Prog`
   field the `Ret` edge already reads, so the layout has a single source), and the registers,
   flags and memory agree (`RegsRelX86`; AArch64 `A64RegsAt (pending m.pc)`: a fused pair's pending
   move is part of the match, and `a64_fused_match_boundary` turns it into the plain match where
   `pending m.pc = none`, which holds at every boundary of F0's encoder `Step`s).
2. **`ctx`**: the `ctx` register holds `proc.ctxAddr` (r15 / x28): `CallSiteOk`'s fourth clause
   and the `Separated`-based frame rules read it.
3. **`stack`**: `stackLo ≤ SP ≤ stackTop` (`CallSiteOk`'s first two clauses; alignment is per
   call site and stays a site premise).
4. **`sep`**: `Separated` (MachEv's own invariant: heap, stack and `ctx` words apart).
5. **`ret` / `retTop` / `retSaved`**: every ghost frame's return address is where the `Ret` edge
   reads it: on x86-64 the word at the frame's entry SP (`ret`); on AArch64 `x30` for the
   innermost frame before its `FrameEnter` (`retTop`, `entered = false`) and the saved LR slot
   `fr.sp - 8` once the frame's function has run `FrameEnter` (`retSaved`: every outer frame, and
   the innermost one when `entered`; F0's functions have one frame, but the clause covers any
   depth).

**Status (review of #1163).** Draft: definitions and the table. **Not instantiated on F0 yet**: the
pc clause reads `prog.retAddr`, and F0's `progS` (#1155) still sets it to 0, so on F0 the relation
is empty until B5 defines `progS.retAddr` as the `opAddr` from `stepsF0` + `text_offset`; a
non-emptiness witness (the F0 boot state satisfies it) comes from G1. Registered as
`ISA-MACHEV-REL` in `COMPOSE_PREMISES`. Owned by B4 (K2), not here: the projection of the native
state to `FirstHop`'s `cpu` and the preservation of `MachEv.Guard`.

**Concrete addresses (V2).** `match_` reads the pc as `prog.retAddr ms.func ms.m.pc`. For the first
hop this must be the real code address: on F0, `prog.retAddr` is to be *defined* as the `opAddr`
computed from P3's `stepsF0` / `stepsF0A64` and `text_offset` (V2 makes `progS.retAddr` that
function in B5), so no separate agreement proof is needed; the model value B5's witnesses carry
today is replaced, not related.

**The boot frame (G1).** The boot frame is not a ghost frame: `MachEv.Init` has `frames = []`, and
its return word is `MachEv`'s own `raOf = prog.entryRet` (`Init`), carried afterwards by
`retAddrAt … getD prog.entryRet` (`MachRel.lean`). `match_`'s `RegsRel*` (memory word for word,
`x30` tracked) makes it the ISA's return word too, so no relation clause is needed for it. The boot
lemmas are `isaMachEvRel_boot_x86` / `isaMachEvRel_boot_a64` (`Sim/MachToIsa/BootRel.lean`), from
G1 (`BootEnteredCore`, `Sim/MachToIsa/BootEntered.lean`, `ExportBoot.entered_isa`).

Not in the relation (per-edge premises, as now): the bytes of the op or site at the pc
(`ENCODE`, `ENC-STUB-BYTES`), the call targets (`hra` / `hent` / `htgt`, B2's layout witness),
runtime-owned memory (`hown`, R-RT-SEPARATED), the R-GROW / yield / apply thunk contracts.

**Premise table** (existing bridge lemmas; how each premise follows from the relation):

| lemma | premises | from the relation |
|---|---|---|
| `x86_emit_op_block` / K2's `x86_local_machEv` | bytes, `RegsRelX86`, layout | `match_` (+ ENCODE bytes) |
| `x86_frameEnter_machEv` / `x86_frameExit_machEv` | bytes, frame bounds, `RegsRelX86` | `match_` (+ `x86FrameOk_production`) |
| `x86_ret_machEv` | `retBytes`, `RegsRelX86` | `match_`; the edge's `raOf = prog.retAddr` from `ret` |
| `x86_callFunc_machEv` / `x86_tailJmpFunc_machEv` / `x86_callInd_machEv` / `x86_tailJmpInd_machEv` | bytes, target, `hra`, `hent`, `RegsRelX86` | `match_` (+ B2 layout for `hra` / `hent`) |
| `x86_trap_machEv` | `ud2` bytes | none |
| `x86_growStack_machEv` | site/stub bytes, `Separated`, `hslot`, `htop`, `hapart`, `hown`, ctx in r15 | `sep`, `stack` (`htop`), `ctx`; `hslot` from `stack` + the frame-entry SP bound; `hapart` from `AbiOk` (+ ctx address bound) |
| `F0SiteWitness` (x86 sites) | site/stub bytes | `match_` gives the pc; the effects compose with the edges above |
| A64 counterparts (`a64_*_machEv`, `a64_growStack_machEv`, `F0SiteWitnessA64`) | the same with `RegsRel`, x28, `A64GrowStub` | as above |

**External relocation sites (`ENC-EXTERN-RELOC`, META-IMAGE; B0a / B0b).** The pc clause is
over the pre-link text, so the ISA side of the first hop is `x86LTSR code relocs` /
`a64LTSR code relocs` (`ExternReloc.lean`), not `x86LTS` / `a64LTS`:
* in-function code (every op lemma above, site → stub `call rel32` / `bl`, branch islands) runs
  unchanged: `x86LTSR_star_of` / `a64LTSR_star_of` lift a run that does not stand at an external
  branch;
* the stub's branch to a runtime thunk (`beamrt_grow_stack_thunk`, `beamrt_yield_thunk`,
  `beamrt_apply_mfa_packed_thunk`) is `x86_extern_call_run` / `x86_extern_jmp_run` /
  `a64_extern_b_run` / `a64_extern_bl_run`: it ends at `externPc off`, never decoding the
  placeholder displacement; the thunk contracts (`X86GrowThunk` / `A64GrowThunk`, B3's yield and
  applyMfa) are stated at `externPc off` with `RelocAtX86` / `RelocAtA64 relocs off S`;
* affected premises today: `X86GrowBytes.hthunk`, `A64GrowStub`, `f0_x86_callImm_site` /
  `f0_x86_yield_site` (#1122), `f0_a64_callImm_site` / `f0_a64_yield_site`: their
  `x86Target … = some thunk` / `brTarget … = some thunk` become `RelocAtX86` / `RelocAtA64 relocs off S` (B0b, P4);
* the data: `relocsF0` / `relocsF0A64 : List encode.Relocation` (P4, from `f0-trace`'s RELOC rows,
  guarded by `f0-rundata.sh --check`); that the linker resolves `S` to the runtime function is
  `TCB-LINK`.

**Boot (G2)**: `isaMachEvRel_boot_x86` / `_a64` (`Sim/MachToIsa/BootRel.lean`): from G1 on an ISA
state at op 0 of `g` (the image's entry is the x-entry stub, `encode_xentry`, which loads the
arguments from `ctx.x_regs`; B4's first hop runs it), the relation holds of `bootState` with
`MachEv.Init`. Against P2's `BootNative` (`Top/F0/BootEntry.lean`): `outer.related native s0 []`
comes from B4's boot lemma for the first hop; `LaneRepr` of the argument registers, `world` and
`mailbox` from G1's `args` / `world` / `mailbox` through the stub.
-/
import BeamcProofs.Sim.MachToIsa.X86GrowMachEv
import BeamcProofs.Sim.MachToIsa.A64GrowMachEv
import BeamcProofs.Sim.MachToIsa.X86Forward
import BeamcProofs.Sim.MachToIsa.A64Forward

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv

variable {W : Type}

/-- The code address of op `k` of the current function: `prog.retAddr` (one source of layout). -/
def opAddrOf (prog : Prog) (f : Nat) : Nat → Nat := fun k => (prog.retAddr f k).toNat

/-- The pc-valued match K2's B4 states its per-instruction steps with: pc at `pc`, registers /
flags / memory related. `X86Match addr m x` is `x86Match (addr m.pc) m x` by definition. -/
def x86Match (pc : Nat) (m : MState) (x : X86St) : Prop :=
  x.pc = pc ∧ RegsRelX86 m x

theorem x86Match_iff {addr : Nat → Nat} {m : MState} {x : X86St} :
    X86Match addr m x ↔ x86Match (addr m.pc) m x := Iff.rfl

/-- **The first-hop relation on x86-64** (draft, B1). -/
structure IsaMachEvRelX86 (abi : Abi) (prog : Prog) (ms : State W) (x : X86St) : Prop where
  match_ : X86Match (opAddrOf prog ms.func) ms.m x
  ctx : ms.m.regs Arch.x86.ctxReg = ms.proc.ctxAddr
  stackLo : ms.stackLo.toNat ≤ (ms.m.regs Arch.x86.spReg).toNat
  stackTop : (ms.m.regs Arch.x86.spReg).toNat ≤ ms.stackTop.toNat
  sep : Separated Arch.x86 abi ms
  /-- x86-64: each ghost frame's return address is the word at its entry SP. -/
  ret : ∀ fr ∈ ms.frames, ms.m.mem.read64 fr.sp = prog.retAddr fr.func fr.retOp

/-- **The first-hop relation on AArch64** (draft, B1). The return-address clause follows the
LR convention: the innermost frame keeps it in `x30` until its `FrameEnter` saves it at
`frame - 8` (`Arch.a64.lr`); outer frames always have it saved. -/
structure IsaMachEvRelA64 (abi : Abi) (prog : Prog) (pending : Nat → A64PendingMove)
    (ms : State W) (x : A64St) : Prop where
  match_ : A64FusedMatch (opAddrOf prog ms.func) pending ms.m x
  ctx : ms.m.regs Arch.a64.ctxReg = ms.proc.ctxAddr
  stackLo : ms.stackLo.toNat ≤ (ms.m.regs Arch.a64.spReg).toNat
  stackTop : (ms.m.regs Arch.a64.spReg).toNat ≤ ms.stackTop.toNat
  sep : Separated Arch.a64 abi ms
  /-- The innermost frame while its function has not saved LR (before its `FrameEnter`, or a
  frameless function: `FrameEnter 0` saves nothing, `frameNop`): the return address is in `x30`. -/
  retTop : (ms.entered = false ∨ prog.frameSize ms.func = 0) → ∀ fr, ms.frames.head? = some fr →
    ms.m.regs 30 = prog.retAddr fr.func fr.retOp
  /-- Every frame whose function has saved LR (a nonzero frame that has run its `FrameEnter`: all
  outer frames, whose functions made a call; the innermost one once `entered`): the return address
  is in the LR slot `frame - 8` above the post-`FrameEnter` SP, i.e. the word just below the
  frame's entry SP, `fr.sp - 8` (`Arch.a64.lr`). The encoder writes it there in both forms:
  `encode/aarch64.rs:969-1000` (`sub sp, sp, #frame`, then `str lr, [sp, #frame - 8]`, or with
  CSRs the pair ending in `stp csr, lr, [sp, #frame - 16]`) and the compact 16-byte frame of
  `native/a64_pairs.rs` (`stp xzr, lr, [sp, #-16]!`). `frameOf k` is the function that returns
  through frame `k` (the current one for `k = 0`, else the callee recorded at `k - 1`). -/
  retSaved : ∀ k fr, ms.frames[k]? = some fr →
    prog.frameSize (if k = 0 then ms.func else (ms.frames[k - 1]?.map (·.func)).getD ms.func) ≠ 0 →
    (k = 0 → ms.entered = true) →
    ms.m.mem.read64 (fr.sp - 8) = prog.retAddr fr.func fr.retOp

/-- From the relation, the `CallSiteOk` clauses it covers (all but alignment and the per-row
ones). -/
theorem IsaMachEvRelX86.callSite_base {abi : Abi} {prog : Prog} {ms : State W} {x : X86St}
    (h : IsaMachEvRelX86 abi prog ms x) :
    ms.stackLo.toNat ≤ (ms.m.regs Arch.x86.spReg).toNat ∧
      (ms.m.regs Arch.x86.spReg).toNat ≤ ms.stackTop.toNat ∧
      ms.m.regs Arch.x86.ctxReg = ms.proc.ctxAddr :=
  ⟨h.stackLo, h.stackTop, h.ctx⟩

theorem IsaMachEvRelA64.callSite_base {abi : Abi} {prog : Prog} {pending : Nat → A64PendingMove}
    {ms : State W} {x : A64St} (h : IsaMachEvRelA64 abi prog pending ms x) :
    ms.stackLo.toNat ≤ (ms.m.regs Arch.a64.spReg).toNat ∧
      (ms.m.regs Arch.a64.spReg).toNat ≤ ms.stackTop.toNat ∧
      ms.m.regs Arch.a64.ctxReg = ms.proc.ctxAddr :=
  ⟨h.stackLo, h.stackTop, h.ctx⟩

end BeamcProofs.Sim

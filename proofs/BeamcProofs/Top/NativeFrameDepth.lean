import BeamcProofs.Sim.MachEv
import BeamcProofs.Sim.MachToIsa

/-!
# The static frame depth of a Mach program (`FRAME-DEPTH`)

The first hop's block starts (`X86Block`, `TopRet`) place SP by a static table `dep f k`: the
frame of function `f` is up at op `k`. F0 gave the table by evaluation (`depF0`). For any program
of the narrow certified build the table is the one the linear checker's templates fix: the entry
template ends in `FrameEnter`, every row after it runs with the frame up, and `FrameExit` only
stands in the return / tail templates, right before their `Ret` / `TailJmp*`.

`FrameDepth prog dep` is the local consistency the plans read: each op's successor op (and each
local jump's label) has the depth the op leaves. It is a fixed premise of `nativeMachEv`'s proof
(tsv row `FRAME-DEPTH`), to be discharged from the linear check (`VERIFY-LINEAR-ROWS`).
-/

namespace BeamcProofs.Top

open beamc_core BeamcProofs.Sim BeamcProofs.Sim.MachEv

/-- Ops after which the function goes on at the next op with the same frame depth. -/
def DepthKeeping (op : mach.MachOp) : Prop :=
  (∀ fr, op ≠ .FrameEnter fr) ∧ (∀ fr, op ≠ .FrameExit fr) ∧ op ≠ .Ret ∧ op ≠ .Trap ∧
    (∀ l, op ≠ .Jmp l) ∧ (∀ g, op ≠ .TailJmpFunc g) ∧ (∀ r, op ≠ .TailJmpInd r)

/-- **`FRAME-DEPTH`**: `dep` is a frame-depth table of `prog`. -/
structure FrameDepth (prog : Prog) (dep : Nat → Nat → Bool) : Prop where
  /-- A function is entered with its frame down. -/
  entry : ∀ f, dep f 0 = false
  /-- `FrameEnter` raises the frame. -/
  enter : ∀ f k fr, prog.opAt f k = some (.FrameEnter fr) → dep f k = false ∧ dep f (k + 1) = true
  /-- `FrameExit` lowers it. -/
  exit : ∀ f k fr, prog.opAt f k = some (.FrameExit fr) → dep f k = true ∧ dep f (k + 1) = false
  /-- Every other op that falls through keeps it (calls return to the next op, frame up). -/
  next : ∀ f k op, prog.opAt f k = some op → DepthKeeping op → dep f (k + 1) = dep f k
  /-- A local jump lands at a label of the same depth. -/
  jmp : ∀ f k l j ops, prog.funcs[f]? = some ops → ops[k]? = some (.Jmp l) → LabelAt ops l j →
    dep f j = dep f k
  jcc : ∀ f k c l j ops, prog.funcs[f]? = some ops → ops[k]? = some (.Jcc c l) →
    LabelAt ops l j → dep f j = dep f k
  /-- Returns and tail jumps leave with the frame down. -/
  ret : ∀ f k, prog.opAt f k = some .Ret → dep f k = false
  tailFunc : ∀ f k g, prog.opAt f k = some (.TailJmpFunc g) → dep f k = false
  tailInd : ∀ f k r, prog.opAt f k = some (.TailJmpInd r) → dep f k = false
  /-- Calls run with the frame up. -/
  callFunc : ∀ f k g n, prog.opAt f k = some (.CallFunc g n) → dep f k = true
  callInd : ∀ f k r n, prog.opAt f k = some (.CallInd r n) → dep f k = true

/-- The registers no local op may write on x86-64: `rsp`, `r13` (heap top), `r14` (reds),
`r15` (`ctx`). -/
def pinnedX86 : List Nat := [4, 13, 14, 15]

/-- On AArch64: `x26` (heap top), `x27` (reds), `x28` (`ctx`), `x30` (link), `sp`. -/
def pinnedA64 : List Nat := [26, 27, 28, 30, 31]

/-- **`PINNED-SAFE`** (owner V2, with `FRAME-DEPTH`): a local step keeps every pinned register.
Closes from strict `linear_check` (local op destinations are allocatable or template scratch
registers, never pinned). -/
def PinnedSafe (pinned : List Nat) (prog : Prog) : Prop :=
  ∀ (f : Nat) ops (m m' : MState), prog.funcs[f]? = some ops → MachStep ops m m' →
    ∀ r ∈ pinned, m'.regs r = m.regs r

end BeamcProofs.Top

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

/-- The registers no local op may write on x86-64: `rsp`, `r13` (heap top), `r15` (`ctx`); the
cert's `pinned` set (`cert.rs:208`, `Moves.lean:266`). The reductions register `r14` is written by
the reds template (`AluRI Sub`) and is `RedsContract`'s (lead ruling 12-12 09:34, (i)). -/
def pinnedX86 : List Nat := [4, 13, 15]

/-- **The cut route's pinned registers on x86-64** (`CUT-HEAP-BUMP`; the cut form of
`PINNED-SAFE`, checked by `check_func_struct` under reason 62, `CUT-STRUCT-UNCHECKED`):
`rsp` and `r15` (`ctx`). The heap top `r13` is the cut checker's (`heap_bump_ok`): a local op may
write it, and the first hop asks only that it stay between `youngLo` and the heap limit (`HeapRegOk`). -/
def pinnedX86Cut : List Nat := [4, 15]

/-- On AArch64: `x26` (heap top), `x28` (`ctx`), `x30` (link), `sp`; not `x27` (reds). -/
def pinnedA64 : List Nat := [26, 28, 30, 31]

/-- **`PINNED-SAFE`** (owner V2, with `FRAME-DEPTH`): a local step keeps every pinned register.
Closes from strict `linear_check` (local op destinations are allocatable or template scratch
registers, never pinned). -/
def PinnedSafe (pinned : List Nat) (prog : Prog) : Prop :=
  ∀ (f : Nat) ops (m m' : MState), prog.funcs[f]? = some ops → MachStep ops m m' →
    ∀ r ∈ pinned, m'.regs r = m.regs r

/-- Fewer pinned registers: `PinnedSafe` for a sublist. -/
theorem PinnedSafe.mono {pinned pinned' : List Nat} {prog : Prog} (h : PinnedSafe pinned prog)
    (sub : ∀ r ∈ pinned', r ∈ pinned) : PinnedSafe pinned' prog :=
  fun f ops m m' fn st r hr => h f ops m m' fn st r (sub r hr)

/-- The strict pinned set gives the cut one. -/
theorem PinnedSafe.cutX86 {prog : Prog} (h : PinnedSafe pinnedX86 prog) : PinnedSafe pinnedX86Cut prog :=
  h.mono (by simp [pinnedX86, pinnedX86Cut])

/-- **Every local step keeps the depth table**: straight steps fall through to an op of the same
depth (`next`), local jumps land on a label of the same depth (`jmp`, `jcc`). -/
theorem FrameDepth.step {prog : Prog} {dep : Nat → Nat → Bool} (D : FrameDepth prog dep)
    {f : Nat} {ops : List mach.MachOp} {m m' : MState} (fn : prog.funcs[f]? = some ops)
    (mstep : MachStep ops m m') : dep f m'.pc = dep f m.pc := by
  have opAt : ∀ op, ops[m.pc]? = some op → prog.opAt f m.pc = some op := by
    intro op h; simp only [Prog.opAt, fn, Option.bind_eq_bind, Option.bind_some]; exact h
  have shiftPc : ∀ op d n amt, (m.shift op d n amt).pc = m.pc := by
    intro op d n amt; simp only [MState.shift]; split <;> rfl
  have negPc : ∀ d s, (m.floatNeg d s).pc = m.pc := by
    intro d s; unfold MState.floatNeg; split <;> rfl
  cases mstep with
  | jmp h hl => exact D.jmp f m.pc _ _ ops fn h hl
  | jccTaken h _ hl => exact D.jcc f m.pc _ _ _ ops fn h hl
  | _ =>
    all_goals
      refine (congrArg (dep f) (?_ : _ = m.pc + 1)).trans
        (D.next f m.pc _ (opAt _ (by assumption)) (by unfold DepthKeeping; simp))
      first
        | rfl
        | simp only [MState.adv, MState.alu_pc, shiftPc, negPc]
        | simp [MState.adv, MState.set, MState.setFlags, MState.load64]

/-- A local step goes on at the next op, or jumps to a label. -/
theorem _root_.BeamcProofs.Sim.MachStep.pc_cases {ops : List mach.MachOp} {m m' : MState} (h : MachStep ops m m') :
    m'.pc = m.pc + 1 ∨ ∃ l k, (ops[m.pc]? = some (.Jmp l) ∨ ∃ c, ops[m.pc]? = some (.Jcc c l)) ∧
      LabelAt ops l k ∧ m'.pc = k := by
  have shiftPc : ∀ op d n amt, (m.shift op d n amt).pc = m.pc := by
    intro op d n amt; simp only [MState.shift]; split <;> rfl
  have negPc : ∀ d s, (m.floatNeg d s).pc = m.pc := by
    intro d s; unfold MState.floatNeg; split <;> rfl
  cases h with
  | jmp h hl => exact .inr ⟨_, _, .inl h, hl, rfl⟩
  | jccTaken h _ hl => exact .inr ⟨_, _, .inr ⟨_, h⟩, hl, rfl⟩
  | _ =>
    all_goals
      refine .inl ?_
      first
        | rfl
        | simp only [MState.adv, MState.alu_pc, shiftPc, negPc]
        | simp [MState.adv, MState.set, MState.setFlags, MState.load64]

/-- A local step is at no frame op. -/
theorem _root_.BeamcProofs.Sim.MachStep.not_frame {ops : List mach.MachOp} {m m' : MState} (h : MachStep ops m m')
    (fr : Aeneas.Std.U32) : ops[m.pc]? ≠ some (.FrameEnter fr) ∧ ops[m.pc]? ≠ some (.FrameExit fr) := by
  cases h <;> simp_all

/-- **`MOVES-ENC`** (owner V1b, encoding side, lead ruling 12-12 09:33): in the plain encoding
(`count == 1`, no fusion, #1323) every op but a `Label` and a zero `FrameEnter` / `FrameExit`
has bytes: the next op's address is not its own. -/
def MovesEnc (addr : Nat → Nat → Nat) (prog : Prog) : Prop :=
  ∀ f ops k op, prog.funcs[f]? = some ops → ops[k]? = some op → (∀ l, op ≠ .Label l) →
    (∀ fr, op = .FrameEnter fr ∨ op = .FrameExit fr → fr.val ≠ 0) → addr f (k + 1) ≠ addr f k

/-- **`MOVES-JUMP`** (owner V2, program side, lead ruling 12-12 09:33): a jump's target label is
not at the jump's own address (no `L: Jmp L` loop of zero-byte ops: a back edge of the strict
linear check has a reductions check in front of it, which has bytes). -/
def MovesJump (addr : Nat → Nat → Nat) (prog : Prog) : Prop :=
  ∀ f ops k l j, prog.funcs[f]? = some ops →
    (ops[k]? = some (.Jmp l) ∨ ∃ c, ops[k]? = some (.Jcc c l)) → LabelAt ops l j →
    addr f j ≠ addr f k

/-- Every local step but a `Label` moves the address (`MovesEnc`, `MovesJump`). -/
theorem moves_of {addr : Nat → Nat → Nat} {prog : Prog} (enc : MovesEnc addr prog)
    (jump : MovesJump addr prog) {f : Nat} {ops : List mach.MachOp} {m m' : MState}
    (fn : prog.funcs[f]? = some ops) (mstep : MachStep ops m m')
    (nl : ∀ l, ops[m.pc]? ≠ some (.Label l)) : addr f m'.pc ≠ addr f m.pc := by
  rcases mstep.pc_cases with hpc | ⟨l, k, hj, hl, hpc⟩
  · obtain ⟨op, hop⟩ : ∃ op, ops[m.pc]? = some op := by
      cases mstep <;> exact ⟨_, by assumption⟩
    rw [hpc]
    exact enc f ops m.pc op fn hop (fun l h => nl l (h ▸ hop))
      (fun fr h => by
        rcases h with rfl | rfl
        · exact absurd hop (mstep.not_frame fr).1
        · exact absurd hop (mstep.not_frame fr).2)
  · rw [hpc]; exact jump f ops m.pc l k fn hj hl

end BeamcProofs.Top

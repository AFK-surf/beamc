/-
**Local layouts: the byte layout of a function's local ops only** (B2, interface for the F0
native hop).

`X86Layout` / `A64Layout` (`X86Forward.lean` / `A64Forward.lean`) ask every `Straight` op (every op
but `Label` / `Jmp` / `Jcc`) for bytes whose run has the effect `effOp op`. For the call, return,
frame and runtime ops (`CallFunc`, `CallRt`, `CallInd`, `Ret`, `TailJmp*`, `FrameEnter`,
`FrameExit`, `GrowStack`, ...) `effOp` is the identity, so those layouts hold only of op lists
without such ops: they are empty on any function of the F0 sample. The ops that are not local are
taken by their own `MachEv` edges (`*_machEv` of Front B and B0b), so a layout for the local-op
edge (`MachEv.localOp`) only has to speak about the local ops:

* `LocalStraight op`: `op` is straight and some `MachStep` executes it. This reuses `MachStep`, so
  the local ops of the layout are exactly the non-control ops of `MachEv.localOp`, by
  definition (no second list).
* `RunWithin L pcOf lo hi s s'`: a run from `s` to `s'` each of whose steps starts at a pc in
  `[lo, hi)` and is the only step from its state. Every state of the run but the last is such a
  starting point, so a block run that ends at `hi` passes only through pcs inside its own bytes,
  each with a single successor (what `FirstHop` needs to call each intermediate state a quiet
  point; on x86-64 determinism is conditional, `x86_step_det` needs `¬ X86NanSelfAt`).
* `BlockInX86` / `BlockInA64`: `BlockX86` / `BlockA64` with the run inside the block's bytes,
  instruction by instruction (`RunWithin` from the start pc to the end pc).
* `X86LocalLayout` / `A64LocalLayout`: `X86Layout` / `A64Layout` with `straight` restricted to
  `LocalStraight` ops and its block run inside the bytes (`BlockIn*`); labels and local branches
  as before. Every field but `label` (labels are never part of a group, and a branch target must be one) is asked only at the op indices the layout **owns** (`own i`): the encoder
  emits some local ops as part of a call / return site group whose bytes are not one block per
  op (F0: the `MovRI` / `MovRR` before a `CallFunc` / `CallRt`, the `MovRI` before the epilogue),
  and those ops are taken by the site's edge, not by a local step. The F0 instance owns the ops
  the encoder emitted in a step of their own (`count = 1`).

`Layout → LocalLayout` does not follow: `BlockX86` / `BlockA64` give only a `Star` from the block
start to its end, which says nothing about the pcs in between, and `BlockIn*` asks for them.
The other direction (`BlockIn*` gives `Block*`) is `BlockInX86.block` / `BlockInA64.block`.
-/
import BeamcProofs.Sim.MachToIsa.X86Forward
import BeamcProofs.Sim.MachToIsa.A64Forward

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.A64 BeamcProofs.Spec.Mach

/-- A straight op that a `MachStep` executes: the non-control ops of `MachEv.localOp`. -/
def LocalStraight (op : mach.MachOp) : Prop :=
  Straight op ∧ ∃ (ops : List mach.MachOp) (m m' : MState), ops[m.pc]? = some op ∧ MachStep ops m m'

theorem LocalStraight.straight {op : mach.MachOp} (h : LocalStraight op) : Straight op := h.1

/-- A straight op at the pc of a `MachStep` is local. -/
theorem localStraight_of_step {ops : List mach.MachOp} {m m' : MState} {op : mach.MachOp}
    (hop : ops[m.pc]? = some op) (hs : Straight op) (step : MachStep ops m m') : LocalStraight op :=
  ⟨hs, ops, m, m', hop, step⟩

/-- A run each of whose steps starts at a pc in `[lo, hi)` (silent steps) and is the only step
from its state (`det`: every step from `s` reaches `s1`), so each state of the run but the last
has exactly one successor. -/
inductive RunWithin (L : LTS) (pcOf : L.St → Nat) (lo hi : Nat) : L.St → L.St → Prop where
  | refl (s : L.St) : RunWithin L pcOf lo hi s s
  | step {s s1 s' : L.St} : lo ≤ pcOf s → pcOf s < hi → L.step s none s1 →
      (∀ e u, L.step s e u → u = s1) →
      RunWithin L pcOf lo hi s1 s' → RunWithin L pcOf lo hi s s'

theorem RunWithin.star {L : LTS} {pcOf : L.St → Nat} {lo hi : Nat} {s s' : L.St}
    (h : RunWithin L pcOf lo hi s s') : Star L s [] s' := by
  induction h with
  | refl s => exact Star.refl s
  | step _ _ hstep _ _ ih => simpa using Star.step hstep ih

theorem RunWithin.trans {L : LTS} {pcOf : L.St → Nat} {lo hi : Nat} {s1 s2 s3 : L.St}
    (h1 : RunWithin L pcOf lo hi s1 s2) (h2 : RunWithin L pcOf lo hi s2 s3) :
    RunWithin L pcOf lo hi s1 s3 := by
  induction h1 with
  | refl _ => exact h2
  | step hlo hhi hstep hdet _ ih => exact .step hlo hhi hstep hdet (ih h2)

theorem RunWithin.mono {L : LTS} {pcOf : L.St → Nat} {lo hi lo' hi' : Nat} {s s' : L.St}
    (h : RunWithin L pcOf lo hi s s') (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    RunWithin L pcOf lo' hi' s s' := by
  induction h with
  | refl s => exact .refl s
  | step h1 h2 hstep hdet _ ih => exact .step (by omega) (by omega) hstep hdet ih

/-- `BlockX86` with the run inside the block's bytes: every step starts in
`[s.pc, s.pc + bs.length)`. -/
def BlockInX86 (bs : List Std.U8) (eff : MState → MState)
    (enabled : MState → Prop := fun _ => True) : Prop :=
  ∀ code (s : X86St) m, X86BytesAt code s.pc bs → RegsRelX86 m s → enabled m →
    ∃ s', RunWithin (x86LTS code) X86St.pc s.pc (s.pc + bs.length) s s' ∧
      s'.pc = s.pc + bs.length ∧ RegsRelX86 (eff m) s'

theorem BlockInX86.block {bs : List Std.U8} {eff : MState → MState} {enabled : MState → Prop}
    (h : BlockInX86 bs eff enabled) : BlockX86 bs eff enabled := by
  intro code s m hb hr he
  obtain ⟨s', run, hpc, hr'⟩ := h code s m hb hr he
  exact ⟨s', run.star, hpc, hr'⟩

/-- `BlockA64` with the run inside the block's words: every step starts in
`[p, p + 4 * ws.length)`. -/
def BlockInA64 (ws : List (BitVec 32)) (eff : MState → MState)
    (enabled : MState → Prop := fun _ => True) : Prop :=
  ∀ code p (s : A64St) m, CodeAt code p ws → s.pc = p → RegsRel m s → enabled m →
    ∃ s', RunWithin (a64LTS code) A64St.pc p (p + 4 * ws.length) s s' ∧
      s'.pc = p + 4 * ws.length ∧ RegsRel (eff m) s'

theorem BlockInA64.block {ws : List (BitVec 32)} {eff : MState → MState} {enabled : MState → Prop}
    (h : BlockInA64 ws eff enabled) : BlockA64 ws eff enabled := by
  intro code p s m hc hp hr he
  obtain ⟨s', run, hpc, hr'⟩ := h code p s m hc hp hr he
  exact ⟨s', run.star, hpc, hr'⟩

/-- `A64StraightEffect` with the block run inside its words (`BlockInA64`); the deferred move of
a fused pair emits no word and runs nothing. -/
inductive A64StraightEffectIn : mach.MachOp → A64PendingMove → A64PendingMove → List (BitVec 32) → Prop
  | ordinary {op ws} : BlockInA64 ws (effOp op) (EffPre op) → A64StraightEffectIn op none none ws
  | defer {d a} : A64StraightEffectIn (.MovRR d a) none (some (d, a)) []
  | fused {op d a ws} : BlockInA64 ws (effFusedMove d a op)
      (fun m => EffPre op (m.set d.val (m.regs a.val))) →
      A64StraightEffectIn op (some (d, a)) none ws

theorem A64StraightEffectIn.effect {op : mach.MachOp} {before after : A64PendingMove}
    {ws : List (BitVec 32)} (h : A64StraightEffectIn op before after ws) :
    A64StraightEffect op before after ws := by
  cases h with
  | ordinary h => exact .ordinary h.block
  | defer => exact .defer
  | fused h => exact .fused h.block

/-- The byte layout of a function's **local** ops on x86-64: labels, local branches, and the
`LocalStraight` ops, each run instruction by instruction inside its bytes. Call, return, frame
and runtime ops are unconstrained (their edges have their own byte premises). -/
structure X86LocalLayout (ops : List mach.MachOp) (code : List Std.U8) (addr : Nat → Nat)
    (own : Nat → Prop) : Prop where
  label : ∀ i l, LabelAt ops l i → addr (i + 1) = addr i
  straight : ∀ i op, own i → ops[i]? = some op → LocalStraight op → ∃ bs,
    X86BytesAt code (addr i) bs ∧ addr (i + 1) = addr i + bs.length ∧
      BlockInX86 bs (effOp op) (EffPre op) ∧ X86DebitEncoding op bs
  jmp : ∀ i l, own i → ops[i]? = some (.Jmp l) → ∃ bs disp,
    X86BytesAt code (addr i) bs ∧ X86BranchDecode none (bs.map (·.bv)) disp ∧
    ∀ k, LabelAt ops l k → x86Target (addr i) bs.length disp = some (addr k)
  jcc : ∀ i cc l, own i → ops[i]? = some (.Jcc cc l) → ∃ bs disp,
    X86BytesAt code (addr i) bs ∧ X86BranchDecode (some cc) (bs.map (·.bv)) disp ∧
    addr (i + 1) = addr i + bs.length ∧
    ∀ k, LabelAt ops l k → x86Target (addr i) bs.length disp = some (addr k)

/-- The byte layout of a function's **local** ops on AArch64, with the deferred move of each
fused pair (`pending`); as `X86LocalLayout`. -/
/-- The local conditional branch `Jcc c l` of op `i` at `addr i`, in one of the two shapes the
encoder emits and `verify_encoded` accepts (`field_local`):
* `short`: one `B.cond` to the label (`addr (i + 1) = addr i + 4`);
* `relaxed` (`a64_relax`, a label beyond the ±1 MiB reach of `B.cond`): `B.!cond +8` over a
  `B` to the label (`addr (i + 1) = addr i + 8`); the inverted condition is `condBits c ^^^ 1`
  (`invert_skip`, `a64_condition_flip`). -/
inductive A64JccAt (ops : List mach.MachOp) (code : List Std.U8) (addr : Nat → Nat) (i : Nat)
    (c : mach.Cond) (l : Std.U32) : Prop where
  | short {w : BitVec 32} {d : BitVec 19} : fetch32 code (addr i) = some w →
      decodeA64 w = some (.bcond (condBits c) d) → addr (i + 1) = addr i + 4 →
      (∀ k, LabelAt ops l k → brTarget (addr i) d.toInt = some (addr k)) →
      A64JccAt ops code addr i c l
  | relaxed {w w' : BitVec 32} {d : BitVec 26} : fetch32 code (addr i) = some w →
      decodeA64 w = some (.bcond (condBits c ^^^ 1) 2) → fetch32 code (addr i + 4) = some w' →
      decodeA64 w' = some (.branch false d) → addr (i + 1) = addr i + 8 →
      (∀ k, LabelAt ops l k → brTarget (addr i + 4) d.toInt = some (addr k)) →
      A64JccAt ops code addr i c l

structure A64LocalLayout (ops : List mach.MachOp) (code : List Std.U8)
    (addr : Nat → Nat) (pending : Nat → A64PendingMove) (own : Nat → Prop) : Prop where
  label : ∀ i l, LabelAt ops l i →
    pending i = none ∧ pending (i + 1) = none ∧ addr (i + 1) = addr i
  straight : ∀ i op, own i → ops[i]? = some op → LocalStraight op → ∃ ws,
    CodeAt code (addr i) ws ∧ addr (i + 1) = addr i + 4 * ws.length ∧
    A64StraightEffectIn op (pending i) (pending (i + 1)) ws ∧
    (pending i = none → A64DebitEncoding op ws)
  jmp : ∀ i l, own i → ops[i]? = some (.Jmp l) → pending i = none ∧ ∃ w d,
    fetch32 code (addr i) = some w ∧ decodeA64 w = some (.branch false d) ∧
    ∀ k, LabelAt ops l k → brTarget (addr i) d.toInt = some (addr k)
  jcc : ∀ i c l, own i → ops[i]? = some (.Jcc c l) → pending i = none ∧ pending (i + 1) = none ∧
    A64JccAt ops code addr i c l

end BeamcProofs.Sim

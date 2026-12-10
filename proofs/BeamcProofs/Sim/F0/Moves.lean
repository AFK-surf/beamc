/-
# F0 templates: `Moves` runs and finite `MachEv` runs

The linear checker (`mach_verify::linear`, `table.rs` `Pat::Moves`) executes each run of plain
data moves exactly on an abstract state. This file gives the concrete side of the register part
of that execution:

* `Run`: a finite `MachEv` run with its concatenated trace;
* `Src` / `srcWord`: where a word came from at the start of a run (a register, an SP-relative
  stack word, an immediate);
* `movesSrc`: the backward reading of a run (`back` per op): the word in location `L` at the end
  is the word in `movesSrc ops L` at the start (`moves_run`);
* `MoveOk`: the moves this lemma covers: `MovRR` / `MovRI` between GPRs and `Load` from an
  SP-relative slot, into a register that is not pinned (SP, `ctx`, heap top, return-address
  register).

**Not covered here: `Store` (and `X(i)` moves).** A store into a frame slot changes machine
memory, and `MachRel` has no clause that the process stack is disjoint from the young generation
(which `heapView` reads from machine memory) or from `ctx`, so no lemma can show that a store
keeps the representations of live values. Stores are covered once `MachRel` (or `MachEv.Init` and
an invariant) carries that disjointness.
-/
import BeamcProofs.Sim.MachRel

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec MachEv

variable {W : Type}

/-- A finite `MachEv` run and its trace. -/
inductive Run (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (runtime : Runtime W) :
    MachEv.State W → Trace → MachEv.State W → Prop where
  | refl (s : MachEv.State W) : Run arch abi prog tbl runtime s [] s
  | step {s tr s' tr' s''} : MachEvStep arch abi prog tbl runtime s tr s' →
      Run arch abi prog tbl runtime s' tr' s'' → Run arch abi prog tbl runtime s (tr ++ tr') s''

namespace Run

variable {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}

theorem trans {s tr s' tr' s''} (a : Run arch abi prog tbl runtime s tr s')
    (b : Run arch abi prog tbl runtime s' tr' s'') :
    Run arch abi prog tbl runtime s (tr ++ tr') s'' := by
  induction a with
  | refl => simpa using b
  | step e _ ih => rw [List.append_assoc]; exact .step e (ih b)

theorem single {s tr s'} (e : MachEvStep arch abi prog tbl runtime s tr s') :
    Run arch abi prog tbl runtime s tr s' := by
  simpa using Run.step e (.refl s')

end Run

/-- The registers a `Moves` run never writes: SP, `ctx`, the heap top and the return-address
register. -/
def pinned (arch : Arch) : List Nat :=
  [arch.spReg, arch.ctxReg, arch.heapReg] ++ arch.raReg.toList

/-- Where a word came from at the start of a run. -/
inductive Src where
  | reg (r : Nat)
  | slot (off : BitVec 64)
  | imm (w : BitVec 64)
  deriving DecidableEq

/-- The word of a source in a machine state: `slot` is relative to the current SP. -/
def srcWord (arch : Arch) (m : MState) : Src → BitVec 64
  | .reg r => m.regs r
  | .slot off => m.mem.read64 (m.regs arch.spReg + off)
  | .imm w => w

/-- One move read backwards: the source, before the op, of location `L` after it. -/
def back : mach.MachOp → Src → Src
  | .MovRR d s, .reg r => if d.val = r then .reg s.val else .reg r
  | .MovRI d imm, .reg r => if d.val = r then .imm imm.bv else .reg r
  | .Load d _ off, .reg r => if d.val = r then .slot (off.bv.signExtend 64) else .reg r
  | _, l => l

/-- A run read backwards. -/
def movesSrc (ops : List mach.MachOp) (l : Src) : Src := ops.foldr back l

/-- The moves `moves_run` covers (see the module doc for `Store`). -/
def MoveOk (arch : Arch) : mach.MachOp → Prop
  | .MovRR d s => IsGpr d ∧ IsGpr s ∧ d.val ∉ pinned arch
  | .MovRI d _ => IsGpr d ∧ d.val ∉ pinned arch
  | .Load d b _ => IsGpr d ∧ IsGpr b ∧ b.val = arch.spReg ∧ d.val ∉ pinned arch
  | _ => False

/-- The machine effect of a covered move. -/
def moveEff : mach.MachOp → MState → MState
  | .MovRR d s, m => (m.set d.val (m.regs s.val)).adv
  | .MovRI d imm, m => (m.set d.val imm.bv).adv
  | .Load d b off, m => (m.load64 d.val b.val off).adv
  | _, m => m

theorem moveEff_step {arch : Arch} {ops : List mach.MachOp} {m : MState} {op : mach.MachOp}
    (ok : MoveOk arch op) (at_ : ops[m.pc]? = some op) : MachStep ops m (moveEff op m) := by
  cases op <;> simp only [MoveOk] at ok
  case MovRR d s => exact .movRR at_ ok.1 ok.2.1
  case MovRI d imm => exact .movRI at_ ok.1
  case Load d b off => exact .load at_ ok.1 ok.2.1

/-- What a covered move keeps and how it moves words. -/
theorem moveEff_spec {arch : Arch} {m : MState} {op : mach.MachOp} (ok : MoveOk arch op) :
    (moveEff op m).pc = m.pc + 1 ∧ (moveEff op m).mem = m.mem ∧ (moveEff op m).env = m.env ∧
    (∀ r ∈ pinned arch, (moveEff op m).regs r = m.regs r) ∧
    ∀ l, srcWord arch (moveEff op m) l = srcWord arch m (back op l) := by
  have sp : arch.spReg ∈ pinned arch := by simp [pinned]
  cases op <;> simp only [MoveOk] at ok
  case MovRR d s =>
    obtain ⟨_, _, notPinned⟩ := ok
    have keep : ∀ r ∈ pinned arch, (moveEff (.MovRR d s) m).regs r = m.regs r := by
      intro r hr
      have : r ≠ d.val := fun h => notPinned (h ▸ hr)
      simp [moveEff, MState.set, MState.adv, Function.update_of_ne this]
    refine ⟨rfl, rfl, rfl, keep, ?_⟩
    intro l
    cases l with
    | reg r =>
      by_cases h : d.val = r
      · subst h; simp [back, srcWord, moveEff, MState.set, MState.adv]
      · simp [back, srcWord, moveEff, MState.set, MState.adv, h, Function.update_of_ne (Ne.symm h)]
    | slot off =>
      show (moveEff _ m).mem.read64 ((moveEff _ m).regs arch.spReg + off) =
        m.mem.read64 (m.regs arch.spReg + off)
      rw [keep _ sp]; rfl
    | imm w => rfl
  case MovRI d imm =>
    obtain ⟨_, notPinned⟩ := ok
    have keep : ∀ r ∈ pinned arch, (moveEff (.MovRI d imm) m).regs r = m.regs r := by
      intro r hr
      have : r ≠ d.val := fun h => notPinned (h ▸ hr)
      simp [moveEff, MState.set, MState.adv, Function.update_of_ne this]
    refine ⟨rfl, rfl, rfl, keep, ?_⟩
    intro l
    cases l with
    | reg r =>
      by_cases h : d.val = r
      · subst h; simp [back, srcWord, moveEff, MState.set, MState.adv]
      · simp [back, srcWord, moveEff, MState.set, MState.adv, h, Function.update_of_ne (Ne.symm h)]
    | slot off =>
      show (moveEff _ m).mem.read64 ((moveEff _ m).regs arch.spReg + off) =
        m.mem.read64 (m.regs arch.spReg + off)
      rw [keep _ sp]; rfl
    | imm w => rfl
  case Load d b off =>
    obtain ⟨_, _, base, notPinned⟩ := ok
    have keep : ∀ r ∈ pinned arch, (moveEff (.Load d b off) m).regs r = m.regs r := by
      intro r hr
      have : r ≠ d.val := fun h => notPinned (h ▸ hr)
      simp [moveEff, MState.load64, MState.set, MState.adv, Function.update_of_ne this]
    refine ⟨rfl, rfl, rfl, keep, ?_⟩
    intro l
    cases l with
    | reg r =>
      by_cases h : d.val = r
      · subst h
        simp [back, srcWord, moveEff, MState.load64, MState.set, MState.adv, MState.addr, base]
      · simp [back, srcWord, moveEff, MState.load64, MState.set, MState.adv, h,
          Function.update_of_ne (Ne.symm h)]
    | slot off' =>
      show (moveEff _ m).mem.read64 ((moveEff _ m).regs arch.spReg + off') =
        m.mem.read64 (m.regs arch.spReg + off')
      rw [keep _ sp]; rfl
    | imm w => rfl

/-- **A `Moves` run.** Covered moves laid out from the current op run as local `MachEv` steps
with no events; only the machine part changes; SP, memory, the pinned registers and the
constants are kept; and every location's final word is the initial word of its backward
source. -/
theorem moves_run {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {ops : List mach.MachOp} :
    ∀ (moves : List mach.MachOp) (s : MachEv.State W), s.outcome = .running →
      prog.funcs[s.func]? = some ops →
      (∀ i (h : i < moves.length), ops[s.m.pc + i]? = some moves[i]) →
      (∀ op ∈ moves, MoveOk arch op) →
      ∃ m', Run arch abi prog tbl runtime s [] { s with m := m' } ∧
        m'.pc = s.m.pc + moves.length ∧ m'.mem = s.m.mem ∧ m'.env = s.m.env ∧
        (∀ r ∈ pinned arch, m'.regs r = s.m.regs r) ∧
        ∀ l, srcWord arch m' l = srcWord arch s.m (movesSrc moves l)
  | [], s, _, _, _, _ => ⟨s.m, by simpa using Run.refl s, rfl, rfl, rfl, fun _ _ => rfl,
      fun _ => rfl⟩
  | op :: rest, s, running, hops, laid, ok => by
    have okOp : MoveOk arch op := ok op (List.mem_cons_self ..)
    have at0 : ops[s.m.pc]? = some op := by
      have := laid 0 (by simp)
      simpa only [Nat.add_zero, List.getElem_cons_zero] using this
    obtain ⟨pc1, mem1, env1, keep1, words1⟩ := moveEff_spec (m := s.m) okOp
    let s1 : MachEv.State W := { s with m := moveEff op s.m }
    have e1 : MachEvStep arch abi prog tbl runtime s [] s1 :=
      .localOp running hops (moveEff_step okOp at0)
    obtain ⟨m', run', pc', mem', env', keep', words'⟩ :=
      moves_run rest s1 running hops
        (fun i h => by
          have := laid (i + 1) (by simp; omega)
          rw [List.getElem_cons_succ] at this
          show ops[(moveEff op s.m).pc + i]? = _
          rw [pc1, Nat.add_assoc, Nat.add_comm 1 i]
          exact this)
        (fun o h => ok o (List.mem_cons_of_mem _ h))
    refine ⟨m', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using Run.step e1 run'
    · simp [s1, pc', pc1]; omega
    · simp [s1, mem', mem1]
    · simp [s1, env', env1]
    · intro r hr; rw [keep' r hr]; exact keep1 r hr
    · intro l
      rw [words' l]
      exact words1 _

/-- The backward source of a value location of the current function. -/
def Src.ofVLoc : MachRel.VLoc → Src
  | .at (.reg r) => .reg r
  | .at (.slot off) => .slot (BitVec.ofNat 64 off)
  | .imm w => .imm w

theorem srcWord_ofVLoc (arch : Arch) (s : MachEv.State W) (l : MachRel.VLoc) :
    srcWord arch s.m (Src.ofVLoc l) = MachRel.vlocWord arch s l := by
  rcases l with (r | off) | w <;> rfl

end BeamcProofs.Sim.F0

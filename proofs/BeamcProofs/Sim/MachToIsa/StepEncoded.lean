/-
`ENCODE` per encoder step (`ENCODE-FUSED-SHAPE`, plan r2 signed off by V5): the shape that replaces
`encodedOps`' per-op statement. The encoder emits a function as a list of `Step`s
(`encode::verify::Step`: ops `first .. first + count`, emitted by rule `kind`); a kind-0 step
(`STEP_OP`) is one op through `emit_op`, every other kind is a fused group whose bytes implement
the group, not each op.

* `stepOps` is the slice of a function's ops a step covers; `stepsCover` (decidable) says the
  steps tile the ops in order without gaps.
* `effOps` / `PreOps`: the composite effect of a straight list of ops and its enabling condition.
* `dropFlags`: the Mach state with the flag record forgotten (`flags`, `mulOverflow`, `xflags`
  all `none`). A group may realise `dropFlags ∘ effOps` instead of `effOps` (`cbz` / `tbz` drop the
  `CmpRI`'s flag write) only where `groupFlagsDead` holds: `flagsDeadFrom` on every path out of
  the group's prefix, the step's own tail included, so a flag reader the encoder fused (the `Jcc`
  of a `cbz`) must be in the prefix, and the run then covers the branch.
* `flagsDeadFrom ops k`: the all-paths search of `encode/native/flow.rs` (`flags_dead_from`, shared
  by the fusing passes and `verify_encoded`), with a rewrite set that contains `flow.rs`'s on either
  target and a larger budget, so that its answer "dead" implies this one (`FlagsDeadChecked`); every
  rewrite and exit counted here is one in the Mach semantics (`MState.setFlags`, the `MachEv` call
  and tail edges' `flags := none`). A jump follows every position of its label (`labelsAt`).
* Addresses: no lemma reads `Step.off` (a pre-layout position that outlining, branch islands and
  cold moves do not remap); a step's address is a parameter, bound to the validator's
  `step_addrs` output (plan r3, `ENCODE-WITNESS-BIND`).
* Outlined steps (`OUT_CALL_*` / `OUT_TAIL_*`: the bytes sit in a stub shared by several sites,
  the body has `call stub` / `jmp stub`) need no case of their own: the group run starts at the
  site's address and follows its branch into the stub, x86's pushed return address handled by
  the end relation (`rel'`), so a shared stub is one more run per site.
* `GroupRun` / `GroupRunTo`: from any state at the step's address related to `m`, the ISA reaches
  the exit (`tailPc`, where the group's control tail starts, possibly in an out-of-line stub; for a
  prefix ending in a `Jcc`, `groupExit`: the label's address when the condition holds after the
  prefix, else `tailPc`) related to `eff m`. The relation at the end is a parameter so x86 can
  compare after undoing a site call's push.
* `StepEncoded`: kind 0 → count 1 and the op meets `block` at the address; any other kind → a
  split point with no `EffectOp` in the tail (the tail is `MachEv`'s), a prefix of effect ops
  that may end in a `Jcc` (`prefixOk`), and a run of the prefix, dropping only what is dead on
  every path out of it (`dropOk`). The run predicate sees the tail, so an ISA may end a run with
  the link done only before a call.
-/
import BeamcProofs.Sim.MachToIsa.Effects
import BeamcProofs.Top.Obligations
import BeamcCore.Verify.Types

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.Spec.Mach BeamcProofs.Top

abbrev EncStep := BeamcCore.Verify.encode.verify.Step

/-- Function `i`'s steps in the encoder's witness (`EncodeWitness.steps`), empty past the end. -/
def fnSteps (steps : alloc.vec.Vec (alloc.vec.Vec EncStep)) (i : Nat) : List EncStep :=
  ((steps.val.map (·.val))[i]?).getD []

/-- Function `i`'s ops, empty past the end. -/
def fnOps (p : BeamcCore.Mach.mach.PhysMachProgram) (i : Nat) : List mach.MachOp :=
  ((p.functions.val.map (·.ops.val))[i]?).getD []

/-- The ops step `st` covers. -/
def stepOps (ops : List mach.MachOp) (st : EncStep) : List mach.MachOp :=
  (ops.drop st.first.val).take st.count.val

/-- The steps tile `ops` from index `k` on, in order, each covering at least one op. -/
def stepsCover (n : Nat) : List EncStep → Nat → Bool
  | [], k => k == n
  | st :: ss, k => st.first.val == k && 0 < st.count.val && stepsCover n ss (k + st.count.val)

/-- Composite effect of straight ops, left to right. -/
def effOps : List mach.MachOp → MState → MState
  | [], m => m
  | op :: ops, m => effOps ops (effOp op m)

/-- Each op's enabling condition holds at the state it runs in. -/
def PreOps : List mach.MachOp → MState → Prop
  | [], _ => True
  | op :: ops, m => EffPre op m ∧ PreOps ops (effOp op m)

/-- The Mach state with the flag record forgotten. -/
def MState.dropFlags (m : MState) : MState :=
  { m with flags := none, mulOverflow := none, xflags := none }

/-- Every position of `Label l` in `ops`: the Mach semantics (`LabelAt`) may jump to any of them,
so a search follows all (`flow.rs`'s `label_positions` keeps the last one; with the labels of a
function distinct, as Mach validity has them, the two agree). Empty: the label is unbound. -/
def labelsAt (ops : List mach.MachOp) (l : Std.U32) : List Nat :=
  (List.range ops.length).filter fun k => match ops[k]? with
    | some (.Label l') => l'.val == l.val
    | _ => false

/-- `some` of the label's positions when it is bound. -/
def labelPos (ops : List mach.MachOp) (l : Std.U32) : Option (List Nat) :=
  match labelsAt ops l with
  | [] => none
  | js => some js

/-- How op `op` touches the Mach flag record: `1` reads it (`Jcc`, `SetCC`), `2` rewrites it
(every op whose Mach step or `MachEv` edge sets it afresh: `MState.setFlags` in compares, ALU ops,
shifts, rotates, `DivRem`, `MulOvf`, `FloatCmp`; the call and runtime-call edges, which set
`flags := none`), `0` neither. A superset of `flow.rs`'s `flags_effect` writes on either target
(there x86-only ALU / shift writes, AArch64 `adds` / `subs`). -/
def flagsEffect : mach.MachOp → Nat
  | .Jcc .. | .SetCC .. => 1
  | .CmpRR .. | .CmpRI .. | .FloatCmp .. | .MulOvf .. | .AluRR .. | .AluRI .. | .Shift ..
  | .RorRI .. | .DivRem _ => 2
  | .CallFunc .. | .CallRt .. | .CallInd .. | .GrowStack _ => 2
  | _ => 0

/-- One op of the flags search at `k`: `none` live; `some (next, queued)`: continue at `next`
(`none`: the path ends dead) after queueing `queued`. Returns, traps and tail jumps leave the
function (`TailJmpInd`, a table dispatch included: its `MachEv` edges forget the flags). -/
def flagsVisit (ops : List mach.MachOp) (k : Nat) (op : mach.MachOp) :
    Option (Option Nat × List Nat) :=
  match flagsEffect op with
  | 1 => none
  | 2 => some (none, [])
  | _ => match op with
    | .Ret | .Trap | .TailJmpFunc _ | .TailJmpInd _ => some (none, [])
    | .Jmp l => (labelPos ops l).map fun js => (none, js)
    | .Jcc _ l => (labelPos ops l).map fun js => (some (k + 1), js)
    | _ => some (some (k + 1), [])

/-- Distinct ops a flags search visits before answering live (`flow.rs`: `BUDGET = 64`). -/
def flagsBudget : Nat := 256

/-- Iterations of the search loop (visits plus queue pops; each pop is of a queued position). -/
def flagsFuel : Nat := 2048

/-- The all-paths search of `flow.rs` (`search`): from position `k` (or, with `k = none`, the next
queued one), every path ends dead (a rewrite, or leaving the function) before a read; a path past
the last op, an unbound label, more than `flagsBudget` distinct ops or running out of fuel is live.
A position seen before ends its path (a loop with no read). -/
def flagsSearch (ops : List mach.MachOp) : Nat → List Nat → List Nat → Option Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, seen, queue, none => match queue with
    | [] => true
    | j :: q => flagsSearch ops fuel seen q (some j)
  | fuel + 1, seen, queue, some k =>
    if ops.length ≤ k then false
    else if k ∈ seen then flagsSearch ops fuel seen queue none
    else if flagsBudget ≤ seen.length then false
    else match ops[k]? with
      | none => false
      | some op => match flagsVisit ops k op with
        | none => false
        | some (next, q) => flagsSearch ops fuel (k :: seen) (queue ++ q) next

/-- The flags are dead from position `k` on every path (`flow.rs`'s `flags_dead_from`). -/
def flagsDeadFrom (ops : List mach.MachOp) (k : Nat) : Bool :=
  flagsSearch ops flagsFuel [] [] (some k)

/-- `p` holds at every exit of the prefix `(stepOps ops st).take split`: at op `first + split`
(the tail, then whatever follows the step: the scan runs through the tail's ops, so a flag
reader left in the tail counts) and at the target of every `Jcc` of the prefix. -/
def exitsOk (p : Nat → Bool) (ops : List mach.MachOp) (st : EncStep) (split : Nat) : Bool :=
  p (st.first.val + split) &&
    ((stepOps ops st).take split).all fun op => match op with
      | .Jcc _ l => match labelPos ops l with
        | some js => js.all p
        | none => false
      | _ => true

/-- The flags are dead on every path out of the prefix of step `st` that ends at `split`
(including the step's own tail: a `Jcc` left there reads them). -/
def groupFlagsDead (ops : List mach.MachOp) (st : EncStep) (split : Nat) : Bool :=
  exitsOk (flagsDeadFrom ops) ops st split

/-- Fuel of the register-liveness scan. -/
def regFuel : Nat := 16

/-- Registers op `op` may read (conservative: an op not listed reads every register). -/
def opReads (op : mach.MachOp) (r : Nat) : Bool :=
  match op with
  | .Label _ | .Jmp _ | .Jcc .. | .MovRI .. | .Trap => false
  | .MovRR _ s => s.val == r
  | .Load _ b _ | .Lea _ b _ => b.val == r
  | .Store v b _ => v.val == r || b.val == r
  | .AluRR _ d s | .CmpRR d s => d.val == r || s.val == r
  | .AluRI _ d _ | .CmpRI d _ => d.val == r
  | _ => true

/-- Registers op `op` certainly overwrites without reading them first. -/
def opKills (op : mach.MachOp) (r : Nat) : Bool :=
  match op with
  | .MovRI d _ => d.val == r
  | .MovRR d s | .Load d s _ | .Lea d s _ => d.val == r && s.val != r
  | _ => false

/-- Register `r` is dead from op `k` on, on every path, within `fuel` ops (else: live): it is
overwritten before any read, or control leaves the function (the call, return, tail-jump and
trap edges of `MachEv` do not preserve the encoder's scratch registers). -/
def regDeadAfter (ops : List mach.MachOp) (r : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    match ops[k]? with
    | none => false
    | some op =>
      if opReads op r then false
      else if opKills op r then true
      else match op with
        | .Ret | .Trap | .TailJmpFunc _ | .TailJmpInd _ => true
        | .Jmp l => match labelPos ops l with
          | some js => js.all fun j => regDeadAfter ops r fuel (j + 1)
          | none => false
        | .Jcc _ l => (match labelPos ops l with
            | some js => js.all fun j => regDeadAfter ops r fuel (j + 1)
            | none => false) && regDeadAfter ops r fuel (k + 1)
        | _ => regDeadAfter ops r fuel (k + 1)

/-- What a fused group may leave undone of its straight prefix's effect: the flag record
(`flags`: `cbz` / `tbz` drop the compare's write, `ands` / `subs` rewrite it) and the writes of
the listed scratch registers (`regs`: a `tbz` never materialises the shifted / masked value). -/
structure Drop where
  flags : Bool := false
  regs : List Nat := []
  deriving DecidableEq

/-- A `Drop` is allowed for the prefix of step `st` ending at `split` when what it leaves undone
is dead on every path out of the prefix, the step's own tail included. -/
def dropOk (ops : List mach.MachOp) (st : EncStep) (split : Nat) (d : Drop) : Bool :=
  (!d.flags || groupFlagsDead ops st split) &&
    d.regs.all fun r => exitsOk (regDeadAfter ops r regFuel) ops st split

/-- `EffectOp`, as a test. -/
def effectOpB : mach.MachOp → Bool
  | .MovRR .. | .MovRI .. | .Load .. | .Store .. | .Lea .. | .AluRR .. | .AluRI .. | .MulOvf ..
  | .Shift .. | .Bswap .. | .RorRI .. | .FloatBin .. | .FloatSqrt .. | .IntToFloat ..
  | .FloatToInt .. | .CmpRR .. | .CmpRI .. | .SetCC .. | .LoadIdx .. | .FloatCmp .. => true
  | _ => false

/-- The shape of a group's prefix: effect ops, the last of which may instead be a `Jcc` (a fused
compare-and-branch: the run then leaves through the branch, `groupExit`). -/
def prefixOk : List mach.MachOp → Bool
  | [] => true
  | [op] => effectOpB op || (match op with | .Jcc .. => true | _ => false)
  | op :: ops => effectOpB op && prefixOk ops

theorem prefixOk_of_all : ∀ {pre : List mach.MachOp}, pre.all effectOpB = true → prefixOk pre = true
  | [], _ => rfl
  | [op], h => by simp_all [prefixOk]
  | op :: o2 :: ops, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [prefixOk, h.1, Bool.true_and]
      exact prefixOk_of_all (by simp only [List.all_cons, Bool.and_eq_true]; exact h.2)

/-- Where a run of prefix `pre` leaves from state `m`: through `pre`'s trailing `Jcc c l` to the
label's address `lpc l` when the condition holds after the prefix, else at `tailPc`. -/
def groupExit (lpc : Nat → Nat) (pre : List mach.MachOp) (tailPc : Nat) (m : MState) : Nat :=
  match pre.getLast? with
  | some (.Jcc c l) => if (effOps pre m).condition c = some true then lpc l.val else tailPc
  | _ => tailPc

/-- From any state at `addr` related to `m` (and `pre m`), the ISA reaches `tailPc` with the end
state related (by `rel'`) to `eff m`. -/
def GroupRun (L : LTS) (pcOf : L.St → Nat) (rel rel' : MState → L.St → Prop) (addr : Nat)
    (eff : MState → MState) (pre : MState → Prop) (tailPc : Nat) : Prop :=
  ∀ s m, pcOf s = addr → rel m s → pre m →
    ∃ s', Star L s [] s' ∧ pcOf s' = tailPc ∧ rel' (eff m) s'

/-- `GroupRun` with an exit that depends on the Mach state (a group ending in a branch). -/
def GroupRunTo (L : LTS) (pcOf : L.St → Nat) (rel rel' : MState → L.St → Prop) (addr : Nat)
    (eff : MState → MState) (pre : MState → Prop) (exit : MState → Nat) : Prop :=
  ∀ s m, pcOf s = addr → rel m s → pre m →
    ∃ s', Star L s [] s' ∧ pcOf s' = exit m ∧ rel' (eff m) s'

/-- **`ENCODE` for one encoder step.** `ops` is the function's op list, `addr` the step's address,
`block pc op` the per-op block predicate and `run pc prefix tail drop` the group-run predicate of
the ISA.

The kind-0 case alone is vacuous when the step lies outside `ops` (`stepOps = []`): it is used
together with `stepsCover`, which places every step inside the function. -/
def StepEncoded (block : Nat → mach.MachOp → Prop)
    (run : Nat → List mach.MachOp → List mach.MachOp → Drop → Prop) (ops : List mach.MachOp)
    (addr : Nat) (st : EncStep) : Prop :=
  if st.kind.val = 0 then
    st.count.val = 1 ∧ ∀ op, stepOps ops st = [op] → EffectOp op → block addr op
  else
    ∃ split ≤ st.count.val,
      (∀ op ∈ (stepOps ops st).drop split, ¬ EffectOp op) ∧
      prefixOk ((stepOps ops st).take split) = true ∧
      ∃ d : Drop, dropOk ops st split d = true ∧
        run addr ((stepOps ops st).take split) ((stepOps ops st).drop split) d

/-- The group effect a run realises: `effOps`, keeping the old value of every dropped register
and forgetting the flags when they are dropped. -/
def groupEff (pre : List mach.MachOp) (d : Drop) : MState → MState := fun m =>
  let m1 := effOps pre m
  let m2 := { m1 with regs := fun r => if r ∈ d.regs then m.regs r else m1.regs r }
  if d.flags then m2.dropFlags else m2

/-- With only the flags dropped, the group effect is `effOps` with the flags forgotten. -/
theorem groupEff_flags (pre : List mach.MachOp) (m : MState) :
    groupEff pre { flags := true } m = (effOps pre m).dropFlags := by
  simp only [groupEff, List.not_mem_nil, ite_false, ite_true]

/-- With nothing dropped, the group effect is `effOps`. -/
theorem groupEff_none (pre : List mach.MachOp) (m : MState) :
    groupEff pre {} m = effOps pre m := by
  simp only [groupEff, List.not_mem_nil, ite_false, Bool.false_eq_true]

/-- Without a trailing `Jcc` the exit is `tailPc`. -/
theorem groupExit_const {lpc : Nat → Nat} {pre : List mach.MachOp} {tailPc : Nat}
    (h : ∀ c l, pre.getLast? ≠ some (.Jcc c l)) : groupExit lpc pre tailPc = fun _ => tailPc := by
  funext m
  unfold groupExit
  split
  · next c l hl => exact absurd hl (h c l)
  · rfl

/-- A prefix of effect ops ends in no `Jcc`. -/
theorem getLast_ne_jcc {pre : List mach.MachOp} (h : pre.all effectOpB = true) (c : mach.Cond)
    (l : Std.U32) : pre.getLast? ≠ some (.Jcc c l) := by
  intro hl
  have := List.all_eq_true.1 h _ (List.mem_of_getLast? hl)
  simp [effectOpB] at this

theorem groupRunTo_of_groupRun {L : LTS} {pcOf : L.St → Nat} {rel rel' : MState → L.St → Prop}
    {addr : Nat} {eff : MState → MState} {pre : MState → Prop} {tailPc : Nat}
    (h : GroupRun L pcOf rel rel' addr eff pre tailPc) :
    GroupRunTo L pcOf rel rel' addr eff pre (fun _ => tailPc) := h

theorem groupRunTo_mono {L : LTS} {pcOf : L.St → Nat} {rel r1 r2 : MState → L.St → Prop}
    {addr : Nat} {eff : MState → MState} {pre : MState → Prop} {exit : MState → Nat}
    (h : GroupRunTo L pcOf rel r1 addr eff pre exit) (hm : ∀ m s, r1 m s → r2 m s) :
    GroupRunTo L pcOf rel r2 addr eff pre exit := fun s m a b c =>
  let ⟨s', r, p, q⟩ := h s m a b c
  ⟨s', r, p, hm _ _ q⟩

theorem groupRun_mono {L : LTS} {pcOf : L.St → Nat} {rel r1 r2 : MState → L.St → Prop}
    {addr : Nat} {eff : MState → MState} {pre : MState → Prop} {tailPc : Nat}
    (h : GroupRun L pcOf rel r1 addr eff pre tailPc) (hm : ∀ m s, r1 m s → r2 m s) :
    GroupRun L pcOf rel r2 addr eff pre tailPc := fun s m a b c =>
  let ⟨s', r, p, q⟩ := h s m a b c
  ⟨s', r, p, hm _ _ q⟩

end BeamcProofs.Sim

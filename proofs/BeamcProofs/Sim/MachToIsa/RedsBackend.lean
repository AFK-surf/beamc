/- Reduction accounting for instruction streams. A check step groups the counter debit and
the branch that either continues locally or enters the scheduler's slow path. -/
import BeamcProofs.Sim.MachToIsa

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open BeamcProofs.Spec.Mach

def redsNat (word : BitVec 64) : Nat := word.toInt.toNat

theorem reds_sub (a b : BitVec 64) (c : Nat)
    (hb : b.toInt = c) (hquiet : b.toInt < a.toInt) :
    redsNat (a - b) + c = redsNat a := by
  have hlo := BitVec.le_two_mul_toInt (x := a)
  have hhi := BitVec.two_mul_toInt_lt (x := a)
  have hdiff : (a - b).toInt = a.toInt - b.toInt := by
    rw [BitVec.toInt_sub]
    apply Int.bmod_eq_of_le <;> norm_num at * <;> omega
  unfold redsNat
  rw [hdiff, hb]
  omega

structure RedsBackend (S : Type) where
  pc : S → Nat
  counter : S → BitVec 64
  ordinary : S → S → Prop
  check : S → Nat → Bool → S → Prop
  ordinary_preserves : ∀ s s', ordinary s s' → counter s' = counter s
  check_debits : ∀ s c s', check s c false s' → redsNat (counter s') + c = redsNat (counter s)

def redsEvent (taken : Bool) : Option Obs := if taken then some .yield else none

inductive RedsStep {S : Type} (b : RedsBackend S) (cost : Nat → Option Nat) :
    S → Option Obs → S → Prop where
  | ordinary {s s'} : cost (b.pc s) = none → b.ordinary s s' → RedsStep b cost s none s'
  | check {s s' c taken} : cost (b.pc s) = some c → b.check s c taken s' →
      RedsStep b cost s (redsEvent taken) s'

/-- CFG edges are the projection of the executable steps onto byte addresses. -/
def RedsBackend.machine {S : Type} (b : RedsBackend S) (cost : Nat → Option Nat) : RedsMachine where
  St := S
  step := RedsStep b cost
  pc := b.pc
  reds s := redsNat (b.counter s)
  edge p q := ∃ s e s', b.pc s = p ∧ b.pc s' = q ∧ RedsStep b cost s e s'
  isRedsNode p := (cost p).isSome

theorem RedsBackend.contract {S : Type} (b : RedsBackend S) (cost : Nat → Option Nat)
    (hcost : ∀ p c, cost p = some c → 1 ≤ c) :
    RedsContractCost (b.machine cost) (fun pc => (cost pc).getD 0) := by
  constructor
  · intro s e s' h
    exact ⟨s, e, s', rfl, rfl, h⟩
  · intro p h
    change (cost p).isSome = true at h
    cases hc : cost p with
    | none => simp [hc] at h
    | some c => simpa [hc] using hcost p c hc
  · intro s s' h hnode
    change RedsStep b cost s none s' at h
    change (cost (b.pc s)).isSome = true at hnode
    generalize he : (none : Option Obs) = e at h
    cases h with
    | ordinary hc _ => simp [hc] at hnode
    | @check _ c taken hc hs =>
      cases taken
      · change redsNat (b.counter s') + (cost (b.pc s)).getD 0 = redsNat (b.counter s)
        simpa only [hc, Option.getD_some] using b.check_debits s c s' hs
      · cases he
  · intro s s' h hnode
    change RedsStep b cost s none s' at h
    change ¬ (cost (b.pc s)).isSome = true at hnode
    generalize he : (none : Option Obs) = e at h
    cases h with
    | ordinary _ hs =>
      change redsNat (b.counter s') = redsNat (b.counter s)
      rw [b.ordinary_preserves s s' hs]
    | check hc _ => exact False.elim (hnode (by simp [hc]))

theorem RedsBackend.quiet_bound {S : Type} (b : RedsBackend S) (cost : Nat → Option Nat)
    (hcost : ∀ p c, cost p = some c → 1 ≤ c) (R : Nat)
    (cert : ReductionCertificate (b.machine cost) R) :
    ∀ n s s', QuietRun (b.machine cost) n s s' → n ≤ redsNat (b.counter s) * (R + 1) + R :=
  mach_bounded_preemption_cost _ R cert (b.contract cost hcost)

/-- Exactly n individual ISA instructions. Scheduler events are observed at reduction
check boundaries in `RedsStep`, while this relation follows the raw instructions. -/
inductive InstructionRun (L : LTS) : Nat → L.St → L.St → Prop where
  | zero (s : L.St) : InstructionRun L 0 s s
  | step {n s mid s'} : L.step s none mid → InstructionRun L n mid s' →
      InstructionRun L (n + 1) s s'

theorem RedsBackend.expand_quiet {L : LTS} (b : RedsBackend L.St) (cost : Nat → Option Nat)
    (ho : ∀ s s', b.ordinary s s' → L.step s none s')
    (hc : ∀ s c s', b.check s c false s' → ∃ mid, L.step s none mid ∧ L.step mid none s')
    {n s s'} (h : QuietRun (b.machine cost) n s s') :
    ∃ insns, insns ≤ 2 * n ∧ InstructionRun L insns s s' := by
  have expandStep (s s' : L.St) (hs : RedsStep b cost s none s') :
      L.step s none s' ∨ ∃ mid, L.step s none mid ∧ L.step mid none s' := by
    generalize he : (none : Option Obs) = e at hs
    cases hs with
    | ordinary _ hs => exact Or.inl (ho _ _ hs)
    | @check _ c taken _ hs =>
      cases taken
      · exact Or.inr (hc _ c _ hs)
      · cases he
  induction h with
  | zero s => exact ⟨0, by omega, .zero s⟩
  | succ hs _ ih =>
    obtain ⟨insns, hcount, htail⟩ := ih
    rcases expandStep _ _ hs with hstep | ⟨mid, hfirst, hsecond⟩
    · exact ⟨insns + 1, by omega, .step hstep htail⟩
    · exact ⟨insns + 1 + 1, by omega, .step hfirst (.step hsecond htail)⟩

end BeamcProofs.Sim

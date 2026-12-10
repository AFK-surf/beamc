import BeamcProofs.Sim.SsaToMach.LowerRtShape
import BeamcProofs.Sim.SsaToMach.LowerRtPlacement
import BeamcProofs.Sim.SsaToMach.CycleReductionsSound
import BeamcProofs.Sim.EndToEnd.Rank
import BeamcProofs.Sim.SsaToMach.ReachableQuiet
import BeamcProofs.Sim.MachToIsa.EventTrace
import BeamcProofs.Sim.MachToIsa.X86Reds
import BeamcProofs.Sim.MachToIsa.A64Reds
import BeamcProofs.Ssa.VerifyCert

namespace BeamcProofs.Sim.SsaToMach.CycleReductions

open Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec
open BeamcProofs.Ssa (edgeOf termTargets IsCharge pp ppEdge ppReds totalLen len_le_total pre_le rank_forward)
open Mach (RedsMachine ReductionCertificate RedsContract QuietRun)
open EndToEnd (PhaseProjection reachableQuietMachine reachable_quiet_bound)

/-- The function's program-point rank has one layer per block plus a
separate layer for points reached after the block's first positive check. -/
def functionRankBound (f : ssa.SsaFunction) : Nat :=
  (f.blocks.val.length + 2) * (totalLen f + 1) + totalLen f

private theorem check_isCharge {row : ssa.SsaInstr} (positive : positiveCheck row = true) :
    IsCharge row := by
  cases row <;> simp [positiveCheck] at positive
  exact ⟨_, rfl, positive⟩

/-- The accepted cycle check and a bound on block identifiers supply a
program-point rank for any machine that follows the checked edges. -/
theorem checked_reduction_certificate {f : ssa.SsaFunction}
    (vertices : f.blocks.val.length ≤ UScalar.max .U32 + 1)
    (accepted : lower_rt.verify_cycle_reductions f = ok (.Ok ()))
    (machine : RedsMachine)
    (projects : ∀ u v, machine.edge u v → ppEdge f u v)
    (charges : ∀ u, ppReds f u → machine.isRedsNode u) :
    Nonempty (ReductionCertificate machine (functionRankBound f)) := by
  classical
  obtain ⟨order, orderBound, forward⟩ :=
    verify_cycle_reductions_bounded_rank vertices accepted
  let P := f.blocks.val.length + 1
  let L := totalLen f
  let rank : Nat → Nat := fun u =>
    let (b, i) := u.unpair
    (if ∃ row, f.blocks.val[b]? = some row ∧ ChargedBefore row.instrs.val i
      then P + 1 else P - order b) * (L + 1) + (L - i)
  have rankAt (b i : Nat) (hb : b < f.blocks.val.length) :
      rank (pp b i) = (if ChargedBefore f.blocks.val[b].instrs.val i
        then P + 1 else P - order b) * (L + 1) + (L - i) := by
    simp [rank, pp, Nat.unpair_pair, List.getElem?_eq_getElem hb]
  refine ⟨⟨rank, ?_, ?_⟩⟩
  · intro u
    have bound : (if ∃ row, f.blocks.val[u.unpair.1]? = some row ∧
        ChargedBefore row.instrs.val u.unpair.2 then P + 1 else P - order u.unpair.1) ≤ P + 1 := by
      split <;> omega
    have product := Nat.mul_le_mul_right (L + 1) bound
    exact Nat.add_le_add product (Nat.sub_le _ _)
  · intro u v edge noCharge
    obtain ⟨b, i, hb, rfl, follows⟩ := projects u v edge
    have blockLength := len_le_total f b hb
    have jump (target : Nat) (targetValid : target < f.blocks.val.length)
        (within : i ≤ L) (exit : SourceExit f.blocks.val[b] i target) :
        rank (pp target 0) < rank (pp b i) := by
      have unchargedEntry : ¬ ChargedBefore f.blocks.val[target].instrs.val 0 := by
        rintro ⟨j, before, _⟩
        omega
      rw [rankAt _ _ targetValid, rankAt _ _ hb, ite_eq_right unchargedEntry, Nat.sub_zero]
      split
      · have targetSmall := pre_le P L (order target) 0
        rw [Nat.sub_zero] at targetSmall
        have space : P * (L + 1) + L < (P + 1) * (L + 1) :=
          (Nat.add_lt_add_left (Nat.lt_succ_self L) _).trans_eq (Nat.succ_mul P (L + 1)).symm
        exact targetSmall.trans_lt (space.trans_le (Nat.le_add_right _ _))
      · rename_i free
        apply rank_forward P L _ _ i (Nat.lt_succ_of_le (orderBound target)) _ within
        exact forward ⟨_, i, List.getElem?_eq_getElem hb, exit, free⟩
    rcases follows with ⟨inside, rfl⟩ | ⟨hi, target, atExit, targetValid, rfl⟩ | ⟨rfl, target, member, targetValid, rfl⟩
    · have indexBound : i < L := lt_of_lt_of_le inside blockLength
      have same : ChargedBefore f.blocks.val[b].instrs.val (i + 1) ↔
          ChargedBefore f.blocks.val[b].instrs.val i := by
        constructor
        · rintro ⟨j, before, row, found, positive⟩
          by_cases earlier : j < i
          · exact ⟨j, earlier, row, found, positive⟩
          · have eq : j = i := by omega
            subst j
            have rowEq : f.blocks.val[b].instrs.val[i] = row :=
              (List.getElem?_eq_some_iff.mp found).2
            exact (noCharge (charges _ ⟨b, i, hb, inside, rfl, rowEq ▸ check_isCharge positive⟩)).elim
        · rintro ⟨j, before, row, found, positive⟩
          exact ⟨j, by omega, row, found, positive⟩
      rw [rankAt _ _ hb, rankAt _ _ hb, same]
      omega
    · exact jump target.val targetValid (by omega)
        (.inl ⟨_, List.getElem?_eq_getElem hi, target, atExit, rfl⟩)
    · exact jump target.val targetValid blockLength (.inr ⟨rfl, target, member, rfl⟩)

/-- Lift the checked block ranking to instruction positions in a
structurally valid function. -/
theorem verify_cycle_reduction_certificate {f : ssa.SsaFunction}
    (shaped : lower_rt.verify_function_shape f = ok (.Ok ()))
    (accepted : lower_rt.verify_cycle_reductions f = ok (.Ok ()))
    (machine : RedsMachine)
    (projects : ∀ u v, machine.edge u v → ppEdge f u v)
    (charges : ∀ u, ppReds f u → machine.isRedsNode u) :
    Nonempty (ReductionCertificate machine (functionRankBound f)) :=
  checked_reduction_certificate (LowerRtShape.function_vertex_bound shaped) accepted machine projects charges

/-- Mirror the shape, placement and cycle checks in the production
lowering path. Placement preserves the block count and the cycle check
validates the new instruction positions. -/
theorem inserted_cycle_reduction_certificate {split withReds : ssa.SsaFunction}
    (shaped : lower_rt.verify_function_shape split = ok (.Ok ()))
    (inserted : lower_rt.insert_cycle_reductions split = ok withReds)
    (accepted : lower_rt.verify_cycle_reductions withReds = ok (.Ok ()))
    (machine : RedsMachine)
    (projects : ∀ u v, machine.edge u v → ppEdge withReds u v)
    (charges : ∀ u, ppReds withReds u → machine.isRedsNode u) :
    Nonempty (ReductionCertificate machine (functionRankBound withReds)) := by
  apply checked_reduction_certificate _ accepted machine projects charges
  rw [LowerRtPlacement.insert_cycle_reductions_block_count inserted]
  exact LowerRtShape.function_vertex_bound shaped

/-- An accepted function allows only finitely many steps between yields
in every machine that follows its local program points and honors the debit. -/
theorem verify_cycle_bounded_preemption {f : ssa.SsaFunction}
    (shaped : lower_rt.verify_function_shape f = ok (.Ok ()))
    (accepted : lower_rt.verify_cycle_reductions f = ok (.Ok ()))
    (machine : RedsMachine)
    (projects : ∀ u v, machine.edge u v → ppEdge f u v)
    (charges : ∀ u, ppReds f u → machine.isRedsNode u) (contract : RedsContract machine) :
    ∀ n s t, QuietRun machine n s t →
      n ≤ machine.reds s * (functionRankBound f + 1) + functionRankBound f := by
  obtain ⟨certificate⟩ := verify_cycle_reduction_certificate shaped accepted machine projects charges
  exact Mach.mach_bounded_preemption _ _ certificate contract

/-- Transfer the accepted function's certificate through a finite native
phase projection, which accounts for multi-instruction source steps. -/
theorem verify_cycle_emitted_rank {f : ssa.SsaFunction}
    (shaped : lower_rt.verify_function_shape f = ok (.Ok ()))
    (accepted : lower_rt.verify_cycle_reductions f = ok (.Ok ()))
    {source native : RedsMachine}
    (projects : ∀ u v, source.edge u v → ppEdge f u v)
    (charges : ∀ u, ppReds f u → source.isRedsNode u)
    (phase : PhaseProjection source native) :
    Nonempty (ReductionCertificate native (phase.bound (functionRankBound f))) := by
  obtain ⟨certificate⟩ := verify_cycle_reduction_certificate shaped accepted source projects charges
  exact ⟨phase.liftCertificate certificate⟩

/-- The checked interval starts at a valid instruction boundary and preserves
the instruction count on the same byte stream. -/
def ReachableBoundedPreemption (isa : Mach.LTS) (reds : RedsBackend isa.St)
    (costs : Nat → Option Nat) (inside : Nat → Prop) (rankBound : Nat) : Prop :=
  ∀ {n s tr t}, EventReductionRun reds costs n s tr t → inside (reds.pc s) → Event.evYield ∉ tr →
    n ≤ redsNat (reds.counter s) * (rankBound + 1) + rankBound ∧
    ∃ instructions, instructions ≤ 2 * n ∧ InstructionRun isa instructions s t

private theorem reachable_preemption {isa : Mach.LTS} {reds : RedsBackend isa.St}
    {costs : Nat → Option Nat} {inside : Nat → Prop} {rankBound : Nat}
    (closed : ∀ {s t}, inside (reds.pc s) → RedsStep reds costs s none t → inside (reds.pc t))
    (positive : ∀ pc cost, costs pc = some cost → 1 ≤ cost)
    (rank : ReductionCertificate (reachableQuietMachine (reds.machine costs) inside) rankBound)
    (ordinary : ∀ s t, reds.ordinary s t → isa.step s none t)
    (debit : ∀ s cost t, reds.check s cost false t → ∃ mid, isa.step s none mid ∧ isa.step mid none t) :
    ReachableBoundedPreemption isa reds costs inside rankBound :=
  fun run entry quiet =>
    ⟨reachable_quiet_bound (fun seen move => closed seen move)
      (reds.contract costs positive).toRedsContract rank (run.quiet quiet) entry,
      reds.expand_quiet costs ordinary debit (run.quiet quiet)⟩

theorem x86_reachable_preemption {code costs inside rankBound}
    (closed : ∀ {s t}, inside s.pc → RedsStep (x86RedsBackend code) costs s none t → inside t.pc)
    (positive : ∀ pc cost, costs pc = some cost → 1 ≤ cost)
    (rank : ReductionCertificate (reachableQuietMachine ((x86RedsBackend code).machine costs) inside) rankBound) :
    ReachableBoundedPreemption (x86LTS code) (x86RedsBackend code) costs inside rankBound := by
  apply reachable_preemption closed positive rank
  · intro s t ordinary
    change X86Ordinary code s t at ordinary
    obtain ⟨_, _, fetched, decoded, _, executed⟩ := ordinary
    exact x86_step fetched decoded executed
  · intro _ _ _ check
    exact x86_reduction_steps check

theorem a64_reachable_preemption {code costs inside rankBound}
    (closed : ∀ {s t}, inside s.pc → RedsStep (a64RedsBackend code) costs s none t → inside t.pc)
    (positive : ∀ pc cost, costs pc = some cost → 1 ≤ cost)
    (rank : ReductionCertificate (reachableQuietMachine ((a64RedsBackend code).machine costs) inside) rankBound) :
    ReachableBoundedPreemption (a64LTS code) (a64RedsBackend code) costs inside rankBound := by
  apply reachable_preemption closed positive rank
  · intro s t ordinary
    change A64Ordinary code s t at ordinary
    obtain ⟨_, _, fetched, decoded, _, executed⟩ := ordinary
    exact a64_step fetched decoded executed
  · intro _ _ _ check
    exact a64_reduction_steps check

/-- The x86-64 bound is restricted to reachable instruction boundaries. -/
theorem verify_cycle_x86_preemption {f : ssa.SsaFunction}
    (shaped : lower_rt.verify_function_shape f = ok (.Ok ()))
    (accepted : lower_rt.verify_cycle_reductions f = ok (.Ok ()))
    {source : RedsMachine} {code : List U8} {costs : Nat → Option Nat} {inside : Nat → Prop}
    (projects : ∀ u v, source.edge u v → ppEdge f u v)
    (charges : ∀ u, ppReds f u → source.isRedsNode u)
    (closed : ∀ {s t}, inside s.pc → RedsStep (x86RedsBackend code) costs s none t → inside t.pc)
    (phase : PhaseProjection source (reachableQuietMachine ((x86RedsBackend code).machine costs) inside))
    (positive : ∀ pc cost, costs pc = some cost → 1 ≤ cost) :
    ReachableBoundedPreemption (x86LTS code) (x86RedsBackend code) costs inside
      (phase.bound (functionRankBound f)) := by
  obtain ⟨rank⟩ := verify_cycle_emitted_rank shaped accepted projects charges phase
  exact x86_reachable_preemption closed positive rank

/-- The AArch64 bound is restricted to reachable instruction boundaries. -/
theorem verify_cycle_a64_preemption {f : ssa.SsaFunction}
    (shaped : lower_rt.verify_function_shape f = ok (.Ok ()))
    (accepted : lower_rt.verify_cycle_reductions f = ok (.Ok ()))
    {source : RedsMachine} {code : List U8} {costs : Nat → Option Nat} {inside : Nat → Prop}
    (projects : ∀ u v, source.edge u v → ppEdge f u v)
    (charges : ∀ u, ppReds f u → source.isRedsNode u)
    (closed : ∀ {s t}, inside s.pc → RedsStep (a64RedsBackend code) costs s none t → inside t.pc)
    (phase : PhaseProjection source (reachableQuietMachine ((a64RedsBackend code).machine costs) inside))
    (positive : ∀ pc cost, costs pc = some cost → 1 ≤ cost) :
    ReachableBoundedPreemption (a64LTS code) (a64RedsBackend code) costs inside
      (phase.bound (functionRankBound f)) := by
  obtain ⟨rank⟩ := verify_cycle_emitted_rank shaped accepted projects charges phase
  exact a64_reachable_preemption closed positive rank

end BeamcProofs.Sim.SsaToMach.CycleReductions

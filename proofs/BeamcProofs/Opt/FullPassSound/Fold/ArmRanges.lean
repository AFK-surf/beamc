import BeamcProofs.Opt.FullPassSound.Fold.BranchRanges

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

private theorem switch_key_range {key : ssa.SwitchKey} {fact : witness.ValFact}
    (read : opt.facts.key_fact key = ok fact) : FactWellFormed fact := by
  cases key with
  | Atom id => cases Result.ok_injective read; trivial
  | Small value =>
    simp only [opt.facts.key_fact, bind_eq_ok] at read
    obtain ⟨bounded, computed, read⟩ := read
    cases bounded with
    | none => cases Result.ok_injective read; trivial
    | some found => cases Result.ok_injective read; exact produced_small_well_formed computed

private theorem default_arm_range {kind : ssa.SwitchKind} {cases : alloc.vec.Vec ssa.SwitchCase}
    {first last : opt.facts.EdgeRefine} {old : witness.ValFact} {index : Usize}
    (safe : EdgeFactRanges first)
    (run : opt.facts.refine_arm_loop kind cases old first index = ok last) :
    EdgeFactRanges last := by
  unfold opt.facts.refine_arm_loop at run
  refine Extracted.loop_partial _ (fun (state : witness.ValFact × opt.facts.EdgeRefine × Usize) =>
    EdgeFactRanges state.2.1) EdgeFactRanges ?_ _ safe _ run
  rintro ⟨current, edge, cursor⟩ ranges
  constructor
  · intro result done
    change opt.facts.refine_arm_loop.body kind cases current edge cursor = ok (.done result) at done
    simp only [opt.facts.refine_arm_loop.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · cases Result.ok_injective done; exact ⟨ranges.slots⟩
  · rintro ⟨middle, nextEdge, nextIndex⟩ step
    change opt.facts.refine_arm_loop.body kind cases current edge cursor = ok (.cont (middle, nextEdge, nextIndex)) at step
    simp only [opt.facts.refine_arm_loop.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    simp only [bind_eq_ok] at step
    obtain ⟨⟨value, computed⟩, check, last⟩ := step
    change Std.bind (cursor + 1#usize) _ = _ at last
    rw [bind_eq_ok] at last
    obtain ⟨_, _, last⟩ := last
    cases Result.ok_injective last
    cases kind <;> dsimp only at check
    case Exact =>
      simp only [bind_eq_ok] at check
      obtain ⟨_, _, _, _, single, _, next, chosen, check⟩ := check
      cases Result.ok_injective check
      cases single
      · cases Result.ok_injective chosen; exact ⟨ranges.slots⟩
      · simp only [ite_true, bind_eq_ok] at chosen
        obtain ⟨_, _, chosen⟩ := chosen
        split at chosen <;> cases Result.ok_injective chosen <;> exact ⟨ranges.slots⟩
    case TupleArity =>
      simp only [bind_eq_ok] at check
      obtain ⟨selected, _, next, chosen, check⟩ := check
      cases Result.ok_injective check
      obtain ⟨key, target, args⟩ := selected
      cases current <;> try (cases Result.ok_injective chosen; exact ⟨ranges.slots⟩)
      case Tuple arity =>
        cases key with
        | Atom => cases Result.ok_injective chosen; exact ranges
        | Small number =>
          simp only [lift, bind_ok] at chosen
          change (if UScalar.hcast .I64 arity = number then
            ok { edge with feasible := false } else ok edge) = _ at chosen
          by_cases same : UScalar.hcast .I64 arity = number
          · rw [ite_eq_left same] at chosen
            cases Result.ok_injective chosen
            exact ⟨ranges.slots⟩
          · rw [ite_eq_right same] at chosen
            cases Result.ok_injective chosen
            exact ranges

theorem arm_refinement_ranges {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {vals : Slice witness.ValFact} {term : ssa.SsaTerm} {arm : U32} {result : opt.facts.EdgeRefine}
    (known : ∀ fact ∈ vals.val, FactWellFormed fact)
    (run : opt.facts.refine_arm f defs vals term arm = ok result) : EdgeFactRanges result := by
  cases term <;> try exact empty_edge_fact_ranges run
  case Branch => exact branch_refinement_ranges known run
  case Switch value kind cases default arguments =>
    simp only [opt.facts.refine_arm, bind_eq_ok] at run
    obtain ⟨fact, factAt, initial, built, run⟩ := run
    have safe := empty_edge_fact_ranges built
    split at run
    · exact default_arm_range safe run
    split at run
    swap
    · cases Result.ok_injective run; exact ⟨safe.slots⟩
    simp only [bind_eq_ok, lift, bind_ok] at run
    obtain ⟨offset, _, run⟩ := run
    split at run
    swap
    · cases Result.ok_injective run; exact ⟨safe.slots⟩
    rw [bind_eq_ok] at run
    obtain ⟨selected, _, run⟩ := run
    cases kind
    case Exact =>
      simp only [bind_eq_ok] at run
      obtain ⟨key, made, _, _, run⟩ := run
      split at run
      · cases Result.ok_injective run; exact ⟨safe.slots⟩
      rw [bind_eq_ok] at run
      obtain ⟨refined, narrowed, run⟩ := run
      have fit : FactWellFormed refined := meet_well_formed
        (get_fact_range known factAt) (switch_key_range made) narrowed
      exact add_edge_fact_ranges safe fit run
    case TupleArity =>
      obtain ⟨key, destination, passed⟩ := selected
      cases key
      case Atom => cases Result.ok_injective run; exact ⟨safe.slots⟩
      case Small number selectedRead =>
        rw [bind_eq_ok] at run
        obtain ⟨tested, gate, run⟩ := run
        have prior : EdgeFactRanges tested := by
          cases fact <;> try (cases Result.ok_injective gate; exact ⟨safe.slots⟩)
          case Tuple arity =>
            change (if (UScalar.hcast .I64 arity != number) = true then
              ok { initial with feasible := false } else ok initial) = _ at gate
            by_cases different : (UScalar.hcast .I64 arity != number) = true
            · rw [ite_eq_left different] at gate
              cases Result.ok_injective gate
              exact ⟨safe.slots⟩
            · rw [ite_eq_right different] at gate
              cases Result.ok_injective gate
              exact safe
        split at run
        swap
        · cases Result.ok_injective run; exact prior
        split at run
        swap
        · cases Result.ok_injective run; exact prior
        split at run
        · exact add_edge_fact_ranges prior (by trivial) run
        · cases Result.ok_injective run; exact prior

theorem fold_edge_fact_range {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {vals : Slice witness.ValFact} {pred arm : U32} {arg : ssa.ValId} {fact : witness.ValFact}
    (known : ∀ item ∈ vals.val, FactWellFormed item)
    (run : opt.fold.edge_fact f defs vals pred arm arg = ok (some fact)) : FactWellFormed fact := by
  simp only [opt.fold.edge_fact, lift, bind_ok, bind_eq_ok] at run
  obtain ⟨block, _, edge, checked, run⟩ := run
  split at run
  swap
  · cases Result.ok_injective run
  rw [bind_eq_ok] at run
  obtain ⟨learned, read, output⟩ := run
  cases Option.some.inj (Result.ok_injective output)
  exact edge_argument_fact_range known (arm_refinement_ranges known checked) read

end BeamcProofs.Opt.FullPassSound.Fold

import BeamcProofs.Opt.Extracted.SroaUses

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok)
open Specret (read_row open_row written_row Instructions Values Blocks Functions)
open MergeBlocks (clone_instr clone_vals)

/-- The result scan records the exact direct call and its only destination,
including the original argument vector and exception edge. -/
theorem direct_result_sound {instr : ssa.SsaInstr} {fi : Usize} {t : ssa.ValId}
    (run : opt.sroa.direct_result instr fi = ok (some t)) :
    ∃ dsts callee args failure, instr = .CallDirect dsts callee args failure ∧
      UScalar.cast .Usize callee = fi ∧ dsts.val = [t] := by
  cases instr <;> try solve | simp [opt.sroa.direct_result] at run
  rename_i dsts callee args failure
  simp only [opt.sroa.direct_result, lift, bind_ok] at run
  split at run
  · rename_i target
    split at run
    · rename_i one
      obtain ⟨actual, read, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      obtain ⟨id, row⟩ := List.length_eq_one_iff.mp (congrArg UScalar.val one)
      have result := read_row read
      change dsts.val[0]? = some t at result
      rw [row] at result
      exact ⟨dsts, callee, args, failure, rfl, target, row.trans (congrArg List.singleton (by simpa using result))⟩
    · simp at run
  · simp at run

private theorem is_result_sound {instr : ssa.SsaInstr} {fi : Usize} {t : ssa.ValId}
    (run : opt.sroa.is_result instr fi t = ok true) : opt.sroa.direct_result instr fi = ok (some t) := by
  simp only [opt.sroa.is_result] at run
  obtain ⟨found, result, run⟩ := (bind_eq_ok _ _ _).mp run
  cases found with
  | none => simp at run
  | some id =>
    have eq : id = t := by simpa [ssa.ValId.Insts.CoreCmpPartialEqValId.eq] using run
    simpa [eq] using result

/-- A successful location is checked in the function before the current
call edit, so earlier removal of projections cannot stale its indices. -/
def Location (blocks : Blocks) (fi : Usize) (t : ssa.ValId) (pos : Usize × Usize) : Prop :=
  ∃ row instr, blocks.val[pos.1.val]? = some row ∧ row.instrs.val[pos.2.val]? = some instr ∧
    opt.sroa.direct_result instr fi = ok (some t)

private def Located (blocks : Blocks) (fi : Usize) (t : ssa.ValId) (pos : Option (Usize × Usize)) : Prop :=
  ∀ loc, pos = some loc → Location blocks fi t loc

private theorem find_in_block {blocks : Blocks} {fi b i : Usize} {t : ssa.ValId}
    {candidate result : Option (Usize × Usize)} (known : Located blocks fi t candidate)
    (run : opt.sroa.find_site_loop0_loop0 blocks fi t candidate b i = ok result) :
    Located blocks fi t result := by
  unfold opt.sroa.find_site_loop0_loop0 at run
  refine loop_partial _ (fun (pos, _) => Located blocks fi t pos) (Located blocks fi t) ?_ _ known _ run
  rintro ⟨pos, i⟩ prior
  constructor
  · intro final stop
    simp only [opt.sroa.find_site_loop0_loop0.body] at stop
    obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact prior
  · rintro ⟨found, next⟩ advance
    simp only [opt.sroa.find_site_loop0_loop0.body] at advance
    obtain ⟨row, blockRead, advance⟩ := (bind_eq_ok _ _ _).mp advance
    split at advance
    · obtain ⟨new, tested, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      split at tested
      · obtain ⟨instr, line, tested⟩ := (bind_eq_ok _ _ _).mp tested
        obtain ⟨isResult, check, tested⟩ := (bind_eq_ok _ _ _).mp tested
        split at tested
        · rename_i accept
          cases Result.ok_injective tested
          intro loc eq
          cases eq
          exact ⟨row, instr, read_row blockRead, read_row line, is_result_sound (by simpa [accept] using check)⟩
        · cases Result.ok_injective tested
          exact prior
      · cases Result.ok_injective tested
        exact prior
    · cases Result.ok_injective advance

theorem find_site_sound {f : ssa.SsaFunction} {fi b i : Usize} {t : ssa.ValId}
    (run : opt.sroa.find_site f fi t = ok (some (b, i))) : Location f.blocks fi t (b, i) := by
  unfold opt.sroa.find_site opt.sroa.find_site_loop0 at run
  have proof := loop_partial _ (fun (pos, _) => Located f.blocks fi t pos) (Located f.blocks fi t)
    (by
      rintro ⟨pos, cursor⟩ prior
      constructor
      · intro final stop
        simp only [opt.sroa.find_site_loop0.body] at stop
        split at stop
        · simp [bind_eq_ok] at stop
        · cases Result.ok_injective stop
          exact prior
      · rintro ⟨found, next⟩ advance
        simp only [opt.sroa.find_site_loop0.body] at advance
        split at advance
        · obtain ⟨_, searched, advance⟩ := (bind_eq_ok _ _ _).mp advance
          obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
          cases Result.ok_injective advance
          exact find_in_block prior searched
        · cases Result.ok_injective advance)
    _ (by simp [Located]) _ run
  exact proof (b, i) rfl

abbrev Sites := alloc.vec.Vec (Usize × Usize × ssa.ValId)

/-- Any appended production discovery row satisfies the whole-function
projection-only use check at the point of discovery. -/
theorem record_site_sound {sites out : Sites} {g : ssa.SsaFunction} {b i fi : Usize} {arity : U32}
    (run : opt.sroa.record_site sites g b i fi arity = ok out) :
    out = sites ∨ ∃ t, out.val = sites.val ++ [(b, i, t)] ∧ Location g.blocks fi t (b, i) ∧
      ∀ row ∈ g.blocks.val, BlockTupleUses row t arity := by
  simp only [opt.sroa.record_site] at run
  obtain ⟨row, readBlock, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨instr, readInstr, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨result, call, run⟩ := (bind_eq_ok _ _ _).mp run
  cases result with
  | none => exact .inl (Result.ok_injective run).symm
  | some t =>
    obtain ⟨_, allowed, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · rename_i accepted
      refine .inr ⟨t, push_ok _ _ _ run, ⟨row, instr, read_row readBlock, read_row readInstr, call⟩, ?_⟩
      exact only_tuple_gets_sound (by simpa [accepted] using allowed)
    · exact .inl (Result.ok_injective run).symm

/-- At a matching `TupleGet`, the production scan removes that instruction
and assigns the corresponding worker result to its destination slot. -/
theorem forward_projection {t dst : ssa.ValId} {index : U32} {elements before after : Values}
    {old emitted result : Instructions} {i next : Usize}
    (within : i < old.len)
    (atRow : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) old i =
      ok (.TupleGet dst t index))
    (run : opt.sroa.rewrite_calls_loop1_loop1_loop0.body t elements old before emitted i =
      ok (.cont (after, result, next))) :
    ∃ selected, elements.val[index.val]? = some selected ∧
      after = before.set (UScalar.cast .Usize dst) selected ∧ result = emitted ∧ next.val = i.val + 1 := by
  simp only [opt.sroa.rewrite_calls_loop1_loop1_loop0.body, within, ite_true, atRow, bind_ok,
    ssa.ValId.Insts.CoreCmpPartialEqValId.eq, decide_true, lift] at run
  obtain ⟨⟨_, _⟩, projected, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, forwarded, projected⟩ := (bind_eq_ok _ _ _).mp projected
  obtain ⟨selected, read, forwarded⟩ := (bind_eq_ok _ _ _).mp forwarded
  obtain ⟨⟨_, _⟩, opened, forwarded⟩ := (bind_eq_ok _ _ _).mp forwarded
  obtain ⟨_, rfl⟩ := open_row opened
  cases Result.ok_injective forwarded
  cases Result.ok_injective projected
  change Std.bind (if true = true then ok emitted else _) _ = _ at run
  rw [ite_eq_left rfl, bind_ok] at run
  change Std.bind (i + 1#usize) _ = _ at run
  obtain ⟨_, added, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact ⟨selected, by simpa using read_row read, rfl, rfl, add1_ok _ _ added⟩

end BeamcProofs.Opt.Extracted.Sroa

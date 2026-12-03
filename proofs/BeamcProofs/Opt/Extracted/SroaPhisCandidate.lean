import BeamcProofs.Opt.Extracted.SroaPhisIncoming

namespace BeamcProofs.Opt.Extracted.SroaPhis

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize)
open Specret (read_row)

abbrev CandidateIndex := Usize × Usize × U32

structure Candidate (f : ssa.SsaFunction) (defs : DefinitionRows) (edges : PredecessorRows)
    (b k : Usize) (arity : U32) where
  block : ssa.SsaBlock
  readBlock : f.blocks.val[b.val]? = some block
  parameter : ssa.ValId
  readParam : block.params.val[k.val]? = some parameter
  term : f.val_types.val[parameter.val]? = some .Term
  width : Usize
  positive : 0#usize < width
  castWidth : UScalar.cast .U32 width = arity
  checkUses : opt.sroa.only_tuple_gets f parameter arity = ok true
  arguments : ∀ (i : Nat) edge, edges.val[i]? = some edge → Nonempty (IncomingTuple f defs k edge width)

theorem Candidate.uses {f : ssa.SsaFunction} {defs : DefinitionRows} {edges : PredecessorRows}
    {b k : Usize} {arity : U32} (candidate : Candidate f defs edges b k arity) :
    ∀ row ∈ f.blocks.val, Sroa.BlockTupleUses row candidate.parameter arity :=
  Sroa.only_tuple_gets_sound candidate.checkUses

private abbrev paramsBody (f : ssa.SsaFunction) (defs : DefinitionRows) (b : Usize) (edges : PredecessorRows) :=
  opt.sroa.sroa_phis_loop0_loop0_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
    f.ret_types f.blocks f.val_types defs b edges

private theorem selects_param {f : ssa.SsaFunction} {defs : DefinitionRows} {edges : PredecessorRows}
    {b i j : Usize} {picked : CandidateIndex}
    (run : paramsBody f defs b edges none i = ok (.cont (some picked, j))) :
    ∃ arity, picked = (b, i, arity) ∧ Nonempty (Candidate f defs edges b i arity) := by
  simp only [paramsBody, opt.sroa.sroa_phis_loop0_loop0_loop0.body] at run
  obtain ⟨row, loaded, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · simp only [core.option.Option.is_none, Option.isNone, ite_true] at run
    obtain ⟨empty, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases empty with
    | true => simp at run
    | false =>
      simp only [Bool.false_eq_true, ite_false, lift, bind_ok] at run
      obtain ⟨param, paramRead, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨type, typeRead, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨isTerm, tested, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨arity, accepted⟩, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨found, body, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      cases accepted with
      | false => simp at body
      | true =>
        simp only [ite_true] at body
        cases arity with
        | none => simp at body
        | some width =>
          change (if 0#usize < width then do
            let pass ← opt.sroa.only_tuple_gets f param (UScalar.cast .U32 width)
            if pass then ok (some (b, i, UScalar.cast .U32 width)) else ok none
          else ok none) = ok (some picked) at body
          by_cases positive : 0#usize < width
          · rw [ite_eq_left positive] at body
            obtain ⟨pass, checked, body⟩ := (bind_eq_ok _ _ _).mp body
            cases pass with
            | false => simp at body
            | true =>
              change ok (some (b, i, UScalar.cast .U32 width)) = ok (some picked) at body
              have pickedEq := (Result.ok_injective body).symm
              have ⟨term, args⟩ := all_incoming scanned
              subst isTerm
              have equal : type = .Term := by
                cases type <;> simp [ssa.ValType.Insts.CoreCmpPartialEqValType.eq, ssa.ValType.read_discriminant] at tested ⊢
              refine ⟨UScalar.cast .U32 width, Option.some.inj pickedEq, ⟨⟨row, read_row loaded, param, read_row paramRead,
                ?_, width, positive, rfl, checked, args⟩⟩⟩
              rw [← equal]
              simpa only [cast_usize] using read_row typeRead
          · simp [positive] at body
  · cases Result.ok_injective run

private def ParamFound (f : ssa.SsaFunction) (defs : DefinitionRows) (edges : PredecessorRows)
    (b : Usize) (found : Option CandidateIndex) : Prop :=
  ∀ c, found = some c →
    ∃ k arity, c = (b, k, arity) ∧ Nonempty (Candidate f defs edges b k arity)

theorem scans_params {f : ssa.SsaFunction} {defs : DefinitionRows} {edges : PredecessorRows}
    {b : Usize} {chosen : CandidateIndex}
    (run : opt.sroa.sroa_phis_loop0_loop0_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types defs none b edges 0#usize = ok (some chosen)) :
    ∃ k arity, chosen = (b, k, arity) ∧ Nonempty (Candidate f defs edges b k arity) := by
  unfold opt.sroa.sroa_phis_loop0_loop0_loop0 at run
  have found := loop_partial _ (fun (candidate, _) => ParamFound f defs edges b candidate)
    (ParamFound f defs edges b) ?_ _ (by simp [ParamFound]) _ run
  · exact found chosen rfl
  · rintro ⟨candidate, i⟩ prior
    constructor
    · intro result stop
      simp only [opt.sroa.sroa_phis_loop0_loop0_loop0.body] at stop
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      split at stop
      · split at stop
        · obtain ⟨empty, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
          cases empty with
          | true => simp only [ite_true] at stop; cases Result.ok_injective stop; exact prior
          | false => simp [bind_eq_ok] at stop
        · cases Result.ok_injective stop
          exact prior
      · cases Result.ok_injective stop
        exact prior
    · rintro ⟨result, j⟩ step picked equality
      subst result
      cases candidate with
      | none =>
        obtain ⟨arity, eq, accepted⟩ := selects_param step
        exact ⟨i, arity, eq, accepted⟩
      | some prior =>
        simp only [opt.sroa.sroa_phis_loop0_loop0_loop0.body] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step <;> simp [core.option.Option.is_none, Option.isNone] at step

private def BlockFound (f : ssa.SsaFunction) (defs : DefinitionRows) (all : alloc.vec.Vec PredecessorRows)
    (found : Option CandidateIndex) : Prop :=
  ∀ b k arity, found = some (b, k, arity) →
    0 < b.val ∧ ∃ edges, all.val[b.val]? = some edges ∧ Nonempty (Candidate f defs edges b k arity)

/-- The outer search starts after the entry and certifies the selected
block, parameter, and actual predecessor row. -/
theorem selects_candidate {f : ssa.SsaFunction} {defs : DefinitionRows} {all : alloc.vec.Vec PredecessorRows}
    {b k : Usize} {arity : U32}
    (run : opt.sroa.sroa_phis_loop0_loop0 f defs all none 1#usize = ok (some (b, k, arity))) :
    0 < b.val ∧ ∃ edges, all.val[b.val]? = some edges ∧ Nonempty (Candidate f defs edges b k arity) := by
  unfold opt.sroa.sroa_phis_loop0_loop0 at run
  have found := loop_partial _ (fun (candidate, i) => 0 < i.val ∧ BlockFound f defs all candidate)
    (BlockFound f defs all) ?_ _ ⟨by decide, by simp [BlockFound]⟩ _ run
  · exact found b k arity rfl
  · rintro ⟨candidate, i⟩ ⟨positive, prior⟩
    constructor
    · intro result stop
      simp only [opt.sroa.sroa_phis_loop0_loop0.body] at stop
      split at stop
      · split at stop
        · simp [bind_eq_ok] at stop
        · cases Result.ok_injective stop
          exact prior
      · cases Result.ok_injective stop
        exact prior
    · rintro ⟨result, j⟩ step
      simp only [opt.sroa.sroa_phis_loop0_loop0.body] at step
      split at step
      · split at step
        · rename_i empty
          have none : candidate = none := by cases candidate <;> simp_all [core.option.Option.is_none, Option.isNone]
          subst candidate
          obtain ⟨edges, read, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨found, scanned, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          have succ := add1_ok _ _ advanced
          refine ⟨by omega, ?_⟩
          intro block slot width chosen
          rw [chosen] at scanned
          obtain ⟨k, arity, eq, accepted⟩ := scans_params scanned
          cases eq
          exact ⟨positive, edges, read_row read, accepted⟩
        · cases Result.ok_injective step
      · cases Result.ok_injective step

end BeamcProofs.Opt.Extracted.SroaPhis

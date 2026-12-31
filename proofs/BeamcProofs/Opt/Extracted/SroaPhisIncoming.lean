import BeamcProofs.Opt.Extracted.SroaUses

namespace BeamcProofs.Opt.Extracted.SroaPhis

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok)
open Specret (read_row)

abbrev DefinitionRows := alloc.vec.Vec opt.cfg.DefSite
abbrev PredecessorRows := alloc.vec.Vec (U32 × U32)

/-- A successful edge check identifies the actual argument and the
ordered operands of its tuple-producing definition. -/
structure IncomingTuple (f : ssa.SsaFunction) (defs : DefinitionRows) (slot : Usize)
    (edge : U32 × U32) (arity : Usize) where
  argument : ssa.ValId
  read : opt.rewrite.edge_arg f edge.1 edge.2 slot = ok (some argument)
  fields : Specret.Values
  tuple : opt.sroa.tuple_elems f defs.deref argument = ok (some fields)
  width : fields.len = arity

theorem IncomingTuple.constructor_exists {f : ssa.SsaFunction} {defs : DefinitionRows} {slot : Usize}
    {edge : U32 × U32} {arity : Usize} (incoming : IncomingTuple f defs slot edge arity) :
    ∃ block index row dst stack, defs.val[incoming.argument.val]? = some (.Instr block index) ∧
      f.blocks.val[block.val]? = some row ∧
      row.instrs.val[index.val]? = some (.MakeTuple dst incoming.fields stack) := by
  simpa only [BeamcProofs.Ssa.deref_val] using Sroa.tuple_elems_sound incoming.tuple

abbrev scan (f : ssa.SsaFunction) (defs : DefinitionRows) (edges : PredecessorRows) (slot : Usize) :=
  opt.sroa.sroa_phis_loop0_loop0_loop0_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
    f.ret_types f.blocks f.val_types defs edges slot

private abbrev body (f : ssa.SsaFunction) (defs : DefinitionRows) (edges : PredecessorRows) (slot : Usize) :=
  opt.sroa.sroa_phis_loop0_loop0_loop0_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
    f.ret_types f.blocks f.val_types defs edges slot

private def Prefix (f : ssa.SsaFunction) (defs : DefinitionRows) (edges : PredecessorRows)
    (slot : Usize) (option : Option Usize) (i : Nat) : Prop :=
  ∀ j edge, j < i → edges.val[j]? = some edge →
    ∃ arity, option = some arity ∧ Nonempty (IncomingTuple f defs slot edge arity)

private theorem successful_edge {f : ssa.SsaFunction} {defs : DefinitionRows} {edges : PredecessorRows}
    {slot i j : Usize} {a next : Option Usize} {accepted : Bool}
    (run : body f defs edges slot a accepted i = ok (.cont (next, true, j))) :
    accepted = true ∧ j.val = i.val + 1 ∧
      ∃ edge width, edges.val[i.val]? = some edge ∧ next = some width ∧
        (a = none ∨ a = some width) ∧ Nonempty (IncomingTuple f defs slot edge width) := by
  cases accepted with
  | false => simp [body, opt.sroa.sroa_phis_loop0_loop0_loop0_loop0.body] at run
  | true =>
    simp only [body, opt.sroa.sroa_phis_loop0_loop0_loop0_loop0.body, ite_true] at run
    split at run
    · obtain ⟨edge, loaded, run⟩ := (bind_eq_ok _ _ _).mp run
      rcases edge with ⟨pred, arm⟩
      obtain ⟨arg, read, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨width, keep⟩, checked, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, advance, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      refine ⟨rfl, add1_ok _ _ advance, (pred, arm), ?_⟩
      cases arg with
      | none => cases Result.ok_injective checked
      | some value =>
        obtain ⟨elems, found, checked⟩ := (bind_eq_ok _ _ _).mp checked
        cases elems with
        | none => cases Result.ok_injective checked
        | some fields =>
          cases a with
          | none =>
            simp only [bind_ok] at checked
            have same := congrArg Prod.fst (Result.ok_injective checked)
            exact ⟨fields.len, read_row loaded, same.symm, .inl rfl, ⟨⟨value, read, fields, found, rfl⟩⟩⟩
          | some prior =>
            by_cases equal : prior = fields.len
            · subst prior
              simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, bind_ok] at checked
              have same := congrArg Prod.fst (Result.ok_injective checked)
              exact ⟨fields.len, read_row loaded, same.symm, .inr rfl, ⟨⟨value, read, fields, found, rfl⟩⟩⟩
            · simp [equal] at checked
    · cases Result.ok_injective run

/-- On success the scanner visits every predecessor and certifies one
common arity. A failed predecessor cannot be skipped by a later step. -/
theorem all_incoming {f : ssa.SsaFunction} {defs : DefinitionRows} {edges : PredecessorRows}
    {slot arity : Usize} {accepted : Bool}
    (run : scan f defs edges slot none accepted 0#usize = ok (some arity, true)) :
    accepted = true ∧ ∀ (i : Nat) edge, edges.val[i]? = some edge →
      Nonempty (IncomingTuple f defs slot edge arity) := by
  unfold scan opt.sroa.sroa_phis_loop0_loop0_loop0_loop0 at run
  let inv : Option Usize × Bool × Usize → Prop := fun (width, keep, i) =>
    keep = true → accepted = true ∧ Prefix f defs edges slot width i.val
  let post : Option Usize × Bool → Prop := fun (width, keep) =>
    keep = true → accepted = true ∧ Prefix f defs edges slot width edges.val.length
  have checked := loop_partial _ inv post ?_ _ (fun start => ⟨start, by simp [Prefix]⟩) _ run
  · obtain ⟨initialized, all⟩ := checked rfl
    refine ⟨initialized, ?_⟩
    intro i edge read
    obtain ⟨width, eq, proof⟩ := all i edge (List.getElem?_eq_some_iff.mp read).1 read
    cases Option.some.inj eq
    exact proof
  · rintro ⟨width, keep, i⟩ prior
    constructor
    · rintro ⟨output, passed⟩ stop good
      subst passed
      cases keep with
      | false =>
        simp [opt.sroa.sroa_phis_loop0_loop0_loop0_loop0.body] at stop
      | true =>
        simp only [opt.sroa.sroa_phis_loop0_loop0_loop0_loop0.body, ite_true] at stop
        split at stop
        · simp [bind_eq_ok] at stop
        · rename_i complete
          cases Result.ok_injective stop
          obtain ⟨start, old⟩ := prior rfl
          refine ⟨start, fun j edge within read => old j edge ?_ read⟩
          have extent : edges.val.length ≤ i.val := by simpa using complete
          omega
    · rintro ⟨output, passed, j⟩ step good
      subst passed
      obtain ⟨kept, succ, edge, arity, read, result, inherited, found⟩ := successful_edge step
      obtain ⟨start, old⟩ := prior kept
      refine ⟨start, ?_⟩
      intro index incoming before loaded
      by_cases same : index = i.val
      · subst index
        rw [read] at loaded
        cases Option.some.inj loaded
        exact ⟨arity, result, found⟩
      · obtain ⟨oldArity, eq, proof⟩ := old index incoming (by omega) loaded
        rcases inherited with empty | sameWidth
        · rw [empty] at eq
          cases eq
        · rw [sameWidth] at eq
          cases Option.some.inj eq
          exact ⟨arity, result, proof⟩

end BeamcProofs.Opt.Extracted.SroaPhis

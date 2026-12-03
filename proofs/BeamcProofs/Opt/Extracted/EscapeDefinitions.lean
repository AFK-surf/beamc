import BeamcProofs.Opt.Extracted.EscapeScans

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Specret (Instructions Values)

unseal Result in
theorem loop_transfer {A B X Y : Type}
    (left : A → Result (ControlFlow A X)) (right : B → Result (ControlFlow B Y))
    (same : A → B → Prop) (out : X → Y → Prop)
    (doneStep : ∀ a b x, same a b → left a = ok (.done x) →
      ∃ y, right b = ok (.done y) ∧ out x y)
    (contStep : ∀ a b next, same a b → left a = ok (.cont next) →
      ∃ next', right b = ok (.cont next') ∧ same next next') :
    ∀ a b x, same a b → loop left a = ok x → ∃ y, loop right b = ok y ∧ out x y := by
  open Lean.Order in
  refine loop.fixpoint_induct left
    (fun go => ∀ a b x, same a b → go a = ok x → ∃ y, loop right b = ok y ∧ out x y) ?_ ?_
  · apply Lean.Order.admissible_pi
    intro a
    apply Lean.Order.admissible_pi
    intro b
    apply Lean.Order.admissible_pi
    intro x
    apply Lean.Order.admissible_pi
    intro relation
    apply Lean.Order.admissible_apply (fun (_ : A) (r : Result X) =>
      r = ok x → ∃ y, loop right b = ok y ∧ out x y) a
    intro chain hchain hyp h
    exact hyp _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hchain h) rfl
  · intro go ih a b x relation run
    obtain ⟨step, produced, run⟩ := (bind_eq_ok _ _ _).mp run
    cases step with
    | cont next =>
      obtain ⟨next', rightStep, aligned⟩ := contStep a b next relation produced
      obtain ⟨y, success, covers⟩ := ih next next' x aligned run
      refine ⟨y, ?_, covers⟩
      rw [loop.eq_1, rightStep, bind_ok]
      exact success
    | done result =>
      have returned := Result.ok_injective run
      rw [returned] at produced
      obtain ⟨y, rightStep, covers⟩ := doneStep a b x relation produced
      refine ⟨y, ?_, covers⟩
      rw [loop.eq_1, rightStep, bind_ok]

theorem BlockRows.params_eq {r : ssa.SsaInstr → ssa.SsaInstr → Prop} {a b : ssa.SsaBlock}
    (rows : BlockRows r a b) : b.params = a.params := by
  have equal := congrArg ssa.SsaBlock.params rows.1
  exact equal

private theorem instr_defs_same {a b : ssa.SsaInstr} (related : SameOperands a b) (defs : Values) :
    opt.ir.instr_defs a defs = opt.ir.instr_defs b defs := by
  have invariant (i : ssa.SsaInstr) : opt.ir.instr_defs i defs = opt.ir.instr_defs (clear i) defs := by
    cases i <;> rfl
  exact (invariant a).trans ((congrArg (fun i => opt.ir.instr_defs i defs) related).trans (invariant b).symm)

private theorem parameter_sites_same {a b : ssa.SsaBlock} (rows : BlockRows SameOperands a b)
    {d out : alloc.vec.Vec opt.cfg.DefSite} {k : Usize} {instrs : Instructions}
    (run : opt.cfg.def_sites_loop0_loop0 d k a 0#usize = ok (out, instrs)) :
    instrs = a.instrs ∧ opt.cfg.def_sites_loop0_loop0 d k b 0#usize = ok (out, b.instrs) := by
  unfold opt.cfg.def_sites_loop0_loop0 at run ⊢
  let left (state : alloc.vec.Vec opt.cfg.DefSite × Usize) :=
    opt.cfg.def_sites_loop0_loop0.body k a state.1 state.2
  let right (state : alloc.vec.Vec opt.cfg.DefSite × Usize) :=
    opt.cfg.def_sites_loop0_loop0.body k b state.1 state.2
  have doneStep : ∀ x y value, x = y → left x = ok (.done value) →
      ∃ result, right y = ok (.done result) ∧
        value.1 = result.1 ∧ value.2 = a.instrs ∧ result.2 = b.instrs := by
    rintro ⟨defs, i⟩ _ ⟨_, _⟩ rfl step
    simp only [left, right, opt.cfg.def_sites_loop0_loop0.body] at step ⊢
    rw [rows.params_eq]
    split at step
    · simp [bind_eq_ok] at step
    · rename_i ended
      rw [ite_eq_right ended]
      cases Result.ok_injective step
      exact ⟨_, rfl, rfl, rfl, rfl⟩
  have contStep : ∀ x y next, x = y → left x = ok (.cont next) →
      ∃ next', right y = ok (.cont next') ∧ next = next' := by
    rintro ⟨defs, i⟩ _ next rfl step
    simp only [left, opt.cfg.def_sites_loop0_loop0.body] at step
    simp only [right, opt.cfg.def_sites_loop0_loop0.body, rows.params_eq]
    split at step
    · rename_i within
      rw [ite_eq_left within]
      exact ⟨next, step, rfl⟩
    · cases Result.ok_injective step
  obtain ⟨⟨_, _⟩, translated, rfl, before, rfl⟩ :=
    loop_transfer left right Eq (fun a' b' => a'.1 = b'.1 ∧ a'.2 = a.instrs ∧ b'.2 = b.instrs)
      doneStep contStep (d, 0#usize) (d, 0#usize) (out, instrs) rfl run
  exact ⟨before, translated⟩

private theorem instruction_sites_same {a b : Instructions} (rows : List.Forall₂ SameOperands a.val b.val)
    (d : alloc.vec.Vec opt.cfg.DefSite) (k : Usize) (defs : Values) :
    opt.cfg.def_sites_loop0_loop1 d k defs a 0#usize =
      opt.cfg.def_sites_loop0_loop1 d k defs b 0#usize := by
  unfold opt.cfg.def_sites_loop0_loop1
  apply congrArg (fun step => loop step (d, defs, 0#usize))
  funext state
  obtain ⟨site, buffer, i⟩ := state
  unfold opt.cfg.def_sites_loop0_loop1.body
  dsimp only
  rw [len_eq_of_rows rows]
  split
  · congr 1
    funext resized
    apply bind_rows rows
    intro left right same
    rw [instr_defs_same same]
  · rfl

theorem def_sites_preserved {f g : ssa.SsaFunction} (rows : FunctionRows SameOperands f g)
    {defs : alloc.vec.Vec opt.cfg.DefSite} (defined : opt.cfg.def_sites f = ok defs) :
    opt.cfg.def_sites g = ok defs := by
  have types := congrArg ssa.SsaFunction.val_types rows.1
  change g.val_types = f.val_types at types
  unfold opt.cfg.def_sites at defined ⊢
  dsimp only at defined ⊢
  rw [types]
  obtain ⟨initial, resized, defined⟩ := (bind_eq_ok _ _ _).mp defined
  rw [resized, bind_ok]
  unfold opt.cfg.def_sites_loop0 at defined ⊢
  let left (x : alloc.vec.Vec opt.cfg.DefSite × Usize × Values) :=
    opt.cfg.def_sites_loop0.body f.blocks x.1 x.2.1 x.2.2
  let right (x : alloc.vec.Vec opt.cfg.DefSite × Usize × Values) :=
    opt.cfg.def_sites_loop0.body g.blocks x.1 x.2.1 x.2.2
  have doneStep : ∀ x y value, x = y → left x = ok (.done value) →
      ∃ result, right y = ok (.done result) ∧ value = result := by
    rintro ⟨d, k, scratch⟩ _ _ rfl stop
    simp only [left, right, opt.cfg.def_sites_loop0.body] at stop ⊢
    rw [← len_eq_of_rows rows.2]
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      rw [ite_eq_right outside]
      cases Result.ok_injective stop
      exact ⟨_, rfl, rfl⟩
  have contStep : ∀ x y next, x = y → left x = ok (.cont next) →
      ∃ next', right y = ok (.cont next') ∧ next = next' := by
    rintro ⟨d, k, scratch⟩ _ ⟨_, _, _⟩ rfl step
    simp only [left, right, opt.cfg.def_sites_loop0.body] at step ⊢
    rw [← len_eq_of_rows rows.2]
    split at step
    · rename_i inside
      rw [ite_eq_left inside]
      obtain ⟨a, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, target, related⟩ := index_pair rows.2 k read
      rw [target, bind_ok]
      obtain ⟨⟨next, instrs⟩, parameters, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, parameters'⟩ := parameter_sites_same related parameters
      rw [parameters', bind_ok]
      refine ⟨_, ?_, rfl⟩
      change Std.bind (opt.cfg.def_sites_loop0_loop1 next k scratch b.instrs 0#usize) _ = _
      rw [← instruction_sites_same related.2]
      exact step
    · cases Result.ok_injective step
  obtain ⟨_, translated, rfl⟩ := loop_transfer left right Eq Eq doneStep contStep
    (initial, 0#usize, alloc.vec.Vec.new _) (initial, 0#usize, alloc.vec.Vec.new _) defs rfl defined
  exact translated

end BeamcProofs.Opt.Extracted.EscapeFlags

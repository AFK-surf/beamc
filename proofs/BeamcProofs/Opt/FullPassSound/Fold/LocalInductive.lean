import BeamcProofs.Opt.FullPassSound.Fold.RederiveInstructions
import BeamcProofs.Opt.FactsCheckSound

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open FactsCheckProofs (getP get_eq have_ok mloop)
open BeamcProofs.Ssa (bind_eq_ok cast_usize add1_ok sidx_ok)

private theorem successful_flag (flag : Bool) : (!flag) = false ↔ flag = true := by
  cases flag <;> decide

/-- The post-fixpoint check compares the exact transfer tuple with the
candidate facts stored at its destinations. -/
def LocalDefinitionFacts (f : ssa.SsaFunction) (lits : Slice ssa.LitNode)
    (values : Slice witness.ValFact) (returns : Slice (alloc.vec.Vec witness.ValFact))
    (instruction : ssa.SsaInstr) : Prop :=
  ∃ (out : TransferOutputs) (dsts : TransferDestinations),
    opt.facts.transfer f lits instruction values returns (alloc.vec.Vec.new witness.ValFact) = ok out ∧
    opt.ir.instr_defs instruction (alloc.vec.Vec.new ssa.ValId) = ok dsts ∧
    ∀ {index : Nat} {id : ssa.ValId}, dsts.val[index]? = some id →
      FactsProofs.leqP (out.val.getD index .Any) (getP values.val id) = true

/-- The installed witness check and the local checker certify the same
transfer results. Argument claims belong to call entry. -/
theorem LocalDefinitionFacts.of_instr_ok {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {facts : opt.facts.Facts} {fi : Usize} {table : alloc.vec.Vec witness.ValFact}
    {opcode : ssa.SsaInstr} (checked : FactsCheckProofs.InstrOK core fi.val opcode facts)
    (atFunction : core.functions.val[fi.val]? = some f)
    (tableAt : facts.vals.val[fi.val]? = some table)
    (accepted : InterfProofs.bmem facts.accepted fi.val = true) :
    LocalDefinitionFacts f core.literals.deref table.deref facts.rets.deref opcode := by
  obtain ⟨_, _, out, dsts, found, stored, transfer, defines, coverage, _⟩ := checked
  cases Option.some.inj (found.symm.trans atFunction)
  cases Option.some.inj (stored.symm.trans tableAt)
  refine ⟨out, dsts, transfer, defines, ?_⟩
  intro index id atDest
  obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp atDest
  simpa only [same, FactsCheckProofs.deref_val] using coverage accepted index inside

theorem LocalDefinitionFacts.covers_transfer {f : ssa.SsaFunction}
    {literals : Slice ssa.LitNode} {table : Slice witness.ValFact}
    {returns : Slice (alloc.vec.Vec witness.ValFact)} {opcode : ssa.SsaInstr}
    {outputs : TransferOutputs} {definitions : TransferDestinations}
    {index : Nat} {dst : ssa.ValId} {claim : witness.ValFact}
    (checked : LocalDefinitionFacts f literals table returns opcode)
    (atDestination : definitions.val[index]? = some dst)
    (transfer : opt.facts.transfer f literals opcode table returns
      (alloc.vec.Vec.new witness.ValFact) = ok outputs)
    (defines : opt.ir.instr_defs opcode (alloc.vec.Vec.new ssa.ValId) = ok definitions)
    (found : opt.facts.get table dst = ok claim) :
    FactsProofs.leqP (outputs.val.getD index .Any) claim = true := by
  obtain ⟨_, _, computed, defined, covers⟩ := checked
  cases Result.ok_injective (computed.symm.trans transfer)
  cases Result.ok_injective (defined.symm.trans defines)
  rw [get_eq] at found
  rw [← Result.ok_injective found]
  exact covers atDestination

private theorem local_inductive_writes {values : Slice witness.ValFact}
    {out : TransferOutputs} {dsts : TransferDestinations} {before : Bool}
    (run : opt.fold.local_inductive_loop1_loop0_loop0 values before out dsts 0#usize = ok true) :
    before = true ∧ ∀ {index : Nat} {id : ssa.ValId}, dsts.val[index]? = some id →
      FactsProofs.leqP (out.val.getD index .Any) (getP values.val id) = true := by
  unfold opt.fold.local_inductive_loop1_loop0_loop0 at run
  let good (index : Nat) : Prop := ∀ {id : ssa.ValId}, dsts.val[index]? = some id →
    FactsProofs.leqP (out.val.getD index .Any) (getP values.val id) = true
  have result := mloop
    (fun (state : Bool × Usize) =>
      opt.fold.local_inductive_loop1_loop0_loop0.body values out dsts state.1 state.2)
    (fun state => state.2.val) (fun state => !state.1) (fun ok => !ok) dsts.val.length good
    ?_ ?_ (before, 0#usize) true run rfl
  · refine ⟨(successful_flag _).mp result.1, ?_⟩
    intro index id located
    have atIndex : good index := result.2 index (Nat.zero_le _) (List.getElem?_eq_some_iff.mp located).1
    exact atIndex located
  · rintro ⟨valid, index⟩ target stopped
    simp only [opt.fold.local_inductive_loop1_loop0_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i atEnd
      cases Result.ok_injective stopped
      exact ⟨rfl, Nat.le_of_not_gt atEnd⟩
  · rintro ⟨valid, index⟩ ⟨validated, next⟩ advanced
    simp only [opt.fold.local_inductive_loop1_loop0_loop0.body] at advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    rename_i within
    rw [bind_eq_ok] at advanced
    obtain ⟨learned, outputAt, advanced⟩ := advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨dst, destinationAt, advanced⟩ := advanced
    simp only [lift, bind_ok] at advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨claimed, factAt, advanced⟩ := advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨accepts, comparison, advanced⟩ := advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨okNext, result, advanced⟩ := advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨nextIndex, increment, advanced⟩ := advanced
    cases Result.ok_injective advanced
    refine ⟨add1_ok _ _ increment, within, ?_⟩
    intro success
    split at result
    swap
    · cases Result.ok_injective result
      simp at success
    rename_i yes
    cases Result.ok_injective result
    refine ⟨success, ?_⟩
    intro id located
    cases Option.some.inj ((vector_index.mp destinationAt).symm.trans located)
    have wanted : values.val[dst.val]? = some claimed := by
      obtain ⟨inside, atIndex⟩ := sidx_ok _ _ _ factAt
      rw [← cast_usize dst, List.getElem?_eq_getElem inside, ← atIndex]
    have exactClaim : getP values.val dst = claimed := by
      simp only [getP, List.getD_eq_getElem?_getD, wanted, Option.getD_some]
    rw [have_ok out index learned outputAt, ← exactClaim, FactsProofs.leq_eq] at comparison
    exact (Result.ok_injective comparison).trans yes

/-- A successful block scan checks the candidate at every original
instruction regardless of the contents of its scratch buffers. -/
theorem local_inductive_block_definitions {f : ssa.SsaFunction} {block : ssa.SsaBlock}
    {lits : Slice ssa.LitNode} {values : Slice witness.ValFact}
    {returns : Slice (alloc.vec.Vec witness.ValFact)} {before : Bool}
    {scratch out : TransferOutputs} {scratchDsts dsts : TransferDestinations}
    {term : ssa.SsaTerm}
    (run : opt.fold.local_inductive_loop1_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types lits values returns before scratch scratchDsts block 0#usize =
      ok (true, out, dsts, term)) :
    before = true ∧ term = block.term ∧
      ∀ {column : Nat} {instruction : ssa.SsaInstr},
        block.instrs.val[column]? = some instruction →
        LocalDefinitionFacts f lits values returns instruction := by
  unfold opt.fold.local_inductive_loop1_loop0 at run
  have post : term = block.term := by
    exact Extracted.loop_partial _ (fun _ => True) (fun result => result.2.2.2 = block.term)
      (by
        rintro ⟨ok, out, dsts, index⟩ _
        constructor
        · intro result stopped
          simp only [opt.fold.local_inductive_loop1_loop0.body] at stopped
          split at stopped
          · simp [bind_eq_ok] at stopped
          · cases Result.ok_injective stopped
            rfl
        · exact fun _ _ => trivial) _ trivial _ run
  let good (column : Nat) : Prop := ∀ {instruction : ssa.SsaInstr},
    block.instrs.val[column]? = some instruction → LocalDefinitionFacts f lits values returns instruction
  have result := mloop
    (fun (state : Bool × TransferOutputs × TransferDestinations × Usize) =>
      opt.fold.local_inductive_loop1_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv
        f.param_types f.ret_types f.blocks f.val_types lits values returns block
        state.1 state.2.1 state.2.2.1 state.2.2.2)
    (fun state => state.2.2.2.val) (fun state => !state.1) (fun result => !result.1)
    block.instrs.val.length good ?_ ?_ (before, scratch, scratchDsts, 0#usize) (true, out, dsts, term) run rfl
  · refine ⟨(successful_flag _).mp result.1, post, ?_⟩
    intro column instruction located
    have atColumn : good column := result.2 column (Nat.zero_le _) (List.getElem?_eq_some_iff.mp located).1
    exact atColumn located
  · rintro ⟨valid, current, defs, index⟩ result stopped
    simp only [opt.fold.local_inductive_loop1_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i atEnd
      cases Result.ok_injective stopped
      exact ⟨rfl, Nat.le_of_not_gt atEnd⟩
  · rintro ⟨valid, priorOut, priorDefs, index⟩ ⟨checked, current, defs, next⟩ advanced
    simp only [opt.fold.local_inductive_loop1_loop0.body] at advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    rename_i within
    simp only [bind_eq_ok] at advanced
    obtain ⟨out0, resetOut, defs0, resetDefs, instruction, atInstruction, learned, transfer,
      destinations, defines, okNow, claims, indexNext, increment, finishes⟩ := advanced
    cases Result.ok_injective finishes
    refine ⟨add1_ok _ _ increment, within, ?_⟩
    intro accepted
    change (!checked) = false at accepted
    rw [(successful_flag _).mp accepted] at claims
    have properties := local_inductive_writes claims
    refine ⟨(successful_flag _).mpr properties.1, ?_⟩
    intro opcode located
    cases Option.some.inj ((vector_index.mp atInstruction).symm.trans located)
    have noOut := reset_vector _ _ rfl resetOut
    have noDefs := reset_vector _ _ rfl resetDefs
    subst out0 defs0
    have fields : ssa.SsaFunction.mk f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
        f.ret_types f.blocks f.val_types = f := by cases f; rfl
    rw [fields] at transfer
    exact ⟨current, defs, transfer, defines, properties.2⟩

/-- The local checker validates the actual refined argument at each
position contained in both the source argument and target parameter lists.
Successful reference lowering supplies equality of their lengths. -/
def LocalEdgeFacts (values : Slice witness.ValFact) (refined : opt.facts.EdgeRefine)
    (parameters arguments : alloc.vec.Vec ssa.ValId) : Prop :=
  ∀ {index : Nat} {arg param : ssa.ValId}, arguments.val[index]? = some arg →
    parameters.val[index]? = some param →
    ∃ fact, opt.facts.edge_arg_fact refined values arg = ok fact ∧
      FactsProofs.leqP fact (getP values.val param) = true

private theorem local_inductive_edge_arguments {values : Slice witness.ValFact}
    {refined : opt.facts.EdgeRefine} {parameters arguments : alloc.vec.Vec ssa.ValId} {before : Bool}
    (run : opt.fold.local_inductive_loop1_loop1_loop0 values before refined.feasible refined.n
      refined.vals refined.facts parameters arguments 0#usize = ok true) :
    before = true ∧ LocalEdgeFacts values refined parameters arguments := by
  unfold opt.fold.local_inductive_loop1_loop1_loop0 at run
  let good (index : Nat) : Prop := ∀ {arg param : ssa.ValId},
    arguments.val[index]? = some arg → parameters.val[index]? = some param →
    ∃ fact, opt.facts.edge_arg_fact refined values arg = ok fact ∧
      FactsProofs.leqP fact (getP values.val param) = true
  have result := mloop
    (fun (state : Bool × Usize) =>
      opt.fold.local_inductive_loop1_loop1_loop0.body values
        refined.feasible refined.n refined.vals refined.facts parameters arguments state.1 state.2)
    (fun state => state.2.val) (fun state => !state.1) (fun ok => !ok)
    (min arguments.val.length parameters.val.length) good
    ?_ ?_ (before, 0#usize) true run rfl
  · refine ⟨(successful_flag _).mp result.1, ?_⟩
    intro index arg param atArg atParam
    have valid := Nat.lt_min.mpr ⟨(List.getElem?_eq_some_iff.mp atArg).1,
      (List.getElem?_eq_some_iff.mp atParam).1⟩
    have atIndex : good index := result.2 index (Nat.zero_le _) valid
    exact atIndex atArg atParam
  · rintro ⟨valid, index⟩ target stopped
    simp only [opt.fold.local_inductive_loop1_loop1_loop0.body] at stopped
    split at stopped
    · split at stopped
      · simp [bind_eq_ok] at stopped
      · rename_i bounded
        cases Result.ok_injective stopped
        exact ⟨rfl, (Nat.min_le_right _ _).trans (Nat.le_of_not_gt bounded)⟩
    · rename_i bounded
      cases Result.ok_injective stopped
      exact ⟨rfl, (Nat.min_le_left _ _).trans (Nat.le_of_not_gt bounded)⟩
  · rintro ⟨valid, index⟩ ⟨validated, next⟩ advanced
    simp only [opt.fold.local_inductive_loop1_loop1_loop0.body] at advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    rename_i argBound
    split at advanced
    swap
    · cases Result.ok_injective advanced
    rename_i paramBound
    simp only [lift, bind_ok, bind_eq_ok] at advanced
    obtain ⟨arg, argumentAt, fact, refinedAt, param, parameterAt, claimed, factAt,
      accepts, comparison, okNext, check, indexNext, increment, finishes⟩ := advanced
    cases Result.ok_injective finishes
    refine ⟨add1_ok _ _ increment, Nat.lt_min.mpr ⟨argBound, paramBound⟩, ?_⟩
    intro success
    split at check
    swap
    · cases Result.ok_injective check
      simp at success
    rename_i yes
    cases Result.ok_injective check
    refine ⟨success, ?_⟩
    intro actualArg actualParam atArg atParam
    cases Option.some.inj ((vector_index.mp argumentAt).symm.trans atArg)
    cases Option.some.inj ((vector_index.mp parameterAt).symm.trans atParam)
    have exactClaim : getP values.val param = claimed := by
      obtain ⟨inside, atIndex⟩ := sidx_ok _ _ _ factAt
      have wanted : values.val[param.val]? = some claimed := by
        rw [← cast_usize param, List.getElem?_eq_getElem inside, ← atIndex]
      simp only [getP, List.getD_eq_getElem?_getD, wanted, Option.getD_some]
    rw [← exactClaim, FactsProofs.leq_eq] at comparison
    exact ⟨fact, refinedAt, (Result.ok_injective comparison).trans yes⟩

/-- On a feasible arm, the local checker validates the arguments against
the actual target row and parameter list. -/
def LocalArmFacts (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite)
    (values : Slice witness.ValFact) (term : ssa.SsaTerm) (arm : U32) (destination : ssa.BlockId) : Prop :=
  ∃ refined, opt.facts.refine_arm f defs values term arm = ok refined ∧
    (refined.feasible = true → ∀ {block arguments},
      f.blocks.val[destination.val]? = some block →
      opt.ir.arm_args term arm = ok (some arguments) →
      LocalEdgeFacts values refined block.params arguments)

theorem local_inductive_block_arms {f : ssa.SsaFunction} {term : ssa.SsaTerm}
    {defs : Slice opt.cfg.DefSite} {values : Slice witness.ValFact}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)} {before : Bool}
    (run : opt.fold.local_inductive_loop1_loop1 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types defs values before term arms 0#usize = ok true) :
    before = true ∧ ∀ {index : Nat} {arm : U32} {destination : ssa.BlockId},
      arms.val[index]? = some (arm, destination) → LocalArmFacts f defs values term arm destination := by
  unfold opt.fold.local_inductive_loop1_loop1 at run
  let good (index : Nat) : Prop := ∀ {arm : U32} {destination : ssa.BlockId},
    arms.val[index]? = some (arm, destination) → LocalArmFacts f defs values term arm destination
  have result := mloop
    (fun (state : Bool × Usize) =>
      opt.fold.local_inductive_loop1_loop1.body f.id f.mod_atom f.fun_atom f.arity f.conv
        f.param_types f.ret_types f.blocks f.val_types defs values term arms state.1 state.2)
    (fun state => state.2.val) (fun state => !state.1) (fun ok => !ok) arms.val.length good
    ?_ ?_ (before, 0#usize) true run rfl
  · refine ⟨(successful_flag _).mp result.1, ?_⟩
    intro index arm destination found
    have atIndex : good index := result.2 index (Nat.zero_le _) (List.getElem?_eq_some_iff.mp found).1
    exact atIndex found
  · rintro ⟨valid, index⟩ final stopped
    simp only [opt.fold.local_inductive_loop1_loop1.body] at stopped
    split at stopped
    · rw [bind_eq_ok] at stopped
      obtain ⟨⟨arm, destination⟩, _, stopped⟩ := stopped
      change Std.bind (opt.facts.refine_arm f defs values term arm) _ = _ at stopped
      rw [bind_eq_ok] at stopped
      obtain ⟨refined, _, stopped⟩ := stopped
      split at stopped
      · simp only [lift, bind_ok, bind_eq_ok] at stopped
        obtain ⟨block, _, arguments, _, stopped⟩ := stopped
        cases arguments <;> simp [bind_eq_ok] at stopped
      · simp [bind_eq_ok] at stopped
    · rename_i bounded
      cases Result.ok_injective stopped
      exact ⟨rfl, Nat.le_of_not_gt bounded⟩
  · rintro ⟨valid, index⟩ ⟨checked, next⟩ advanced
    simp only [opt.fold.local_inductive_loop1_loop1.body] at advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    rename_i within
    rw [bind_eq_ok] at advanced
    obtain ⟨⟨arm, destination⟩, atArm, advanced⟩ := advanced
    change Std.bind (opt.facts.refine_arm f defs values term arm) _ = _ at advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨refined, computed, advanced⟩ := advanced
    have finish (previous : Bool)
        (advance : (do let found ← index + 1#usize; ok (ControlFlow.cont (β := Bool) (previous, found))) =
          ok (ControlFlow.cont (β := Bool) (checked, next)))
        (checks : previous = true → valid = true ∧ LocalArmFacts f defs values term arm destination) :
        next.val = index.val + 1 ∧ index.val < arms.val.length ∧
          ((!checked) = false → (!valid) = false ∧ good index) := by
      rw [bind_eq_ok] at advance
      obtain ⟨_, increment, ended⟩ := advance
      cases Result.ok_injective ended
      refine ⟨add1_ok _ _ increment, within, ?_⟩
      intro accepted
      obtain ⟨previous, spec⟩ := checks ((successful_flag _).mp accepted)
      refine ⟨(successful_flag _).mpr previous, ?_⟩
      intro arm' destination' observed
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((vector_index.mp atArm).symm.trans observed))
      exact spec
    split at advanced
    · rename_i feasible
      simp only [lift, bind_ok, bind_eq_ok] at advanced
      obtain ⟨block, blockAt, args, argsAt, advanced⟩ := advanced
      cases args with
      | none =>
        exact finish valid advanced (fun already => ⟨already, refined, computed,
          fun _ _ _ _ hasArgs => by rw [argsAt] at hasArgs; cases Result.ok_injective hasArgs⟩)
      | some arguments =>
        rw [bind_eq_ok] at advanced
        obtain ⟨after, compared, advanced⟩ := advanced
        exact finish after advanced (fun success => by
          rw [success] at compared
          obtain ⟨prior, argumentFacts⟩ := local_inductive_edge_arguments compared
          refine ⟨prior, refined, computed, ?_⟩
          intro _ target args actual provided
          have targetAt : f.blocks.val[destination.val]? = some block := by
            simpa only [cast_usize] using vector_index.mp blockAt
          cases Option.some.inj (targetAt.symm.trans actual)
          rw [argsAt] at provided
          cases Option.some.inj (Result.ok_injective provided)
          exact fun {_ _ _} => argumentFacts)
    · rename_i infeasible
      exact finish valid advanced (fun already => ⟨already, refined, computed, fun bad => False.elim (infeasible bad)⟩)

/-- The local checker validates both the definitions and exact feasible
arms of every row marked by its executable walk. -/
structure LocalBlockFacts (f : ssa.SsaFunction) (lits : Slice ssa.LitNode)
    (defs : Slice opt.cfg.DefSite) (values : Slice witness.ValFact)
    (returns : Slice (alloc.vec.Vec witness.ValFact)) (block : ssa.SsaBlock) : Prop where
  instructions : ∀ {column : Nat} {instruction : ssa.SsaInstr},
    block.instrs.val[column]? = some instruction → LocalDefinitionFacts f lits values returns instruction
  arms : ∃ (arms : alloc.vec.Vec (U32 × ssa.BlockId)),
    opt.ir.term_arms block.term (alloc.vec.Vec.new _) = ok arms ∧
    ∀ {index : Nat} {arm : U32} {destination : ssa.BlockId},
      arms.val[index]? = some (arm, destination) →
      LocalArmFacts f defs values block.term arm destination

theorem local_inductive_rows {f : ssa.SsaFunction}
    {lits : Slice ssa.LitNode} {defs : Slice opt.cfg.DefSite} {values : Slice witness.ValFact}
    {returns : Slice (alloc.vec.Vec witness.ValFact)} {executable : opt.util.BitSet}
    (run : opt.fold.local_inductive_loop1 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types lits defs values returns f.blocks.len executable
      true (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = ok true) :
    ∀ {row : Nat} {block : ssa.SsaBlock}, f.blocks.val[row]? = some block →
      InterfProofs.bmem executable row = true → LocalBlockFacts f lits defs values returns block := by
  unfold opt.fold.local_inductive_loop1 at run
  let good (row : Nat) : Prop := ∀ {block : ssa.SsaBlock},
    f.blocks.val[row]? = some block → InterfProofs.bmem executable row = true →
    LocalBlockFacts f lits defs values returns block
  have result := mloop
    (fun (state : Bool × TransferOutputs × TransferDestinations × Usize) =>
      opt.fold.local_inductive_loop1.body f.id f.mod_atom f.fun_atom f.arity f.conv
        f.param_types f.ret_types f.blocks f.val_types lits defs values returns f.blocks.len executable
        state.1 state.2.1 state.2.2.1 state.2.2.2)
    (fun state => state.2.2.2.val) (fun state => !state.1) (fun ok => !ok) f.blocks.val.length
    good ?_ ?_ _ true run rfl
  · intro row block located marked
    have atRow : good row := result.2 row (Nat.zero_le _) (List.getElem?_eq_some_iff.mp located).1
    exact atRow located marked
  · rintro ⟨valid, out, written, index⟩ final stopped
    simp only [opt.fold.local_inductive_loop1.body] at stopped
    split at stopped
    · rw [bind_eq_ok] at stopped
      obtain ⟨marked, _, stopped⟩ := stopped
      split at stopped <;> simp [bind_eq_ok] at stopped
    · rename_i bounded
      cases Result.ok_injective stopped
      exact ⟨rfl, Nat.le_of_not_gt bounded⟩
  · rintro ⟨valid, out, written, index⟩ ⟨checked, after, nextDefs, next⟩ advanced
    simp only [opt.fold.local_inductive_loop1.body] at advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    rename_i inside
    rw [bind_eq_ok] at advanced
    obtain ⟨marked, check, advanced⟩ := advanced
    have eq : marked = InterfProofs.bmem executable index.val := by
      rw [InterfProofs.contains_eq] at check
      exact (Result.ok_injective check).symm
    split at advanced
    · simp only [bind_eq_ok] at advanced
      obtain ⟨block, loaded, ⟨pass, out', defs', term⟩, scanned, advanced⟩ := advanced
      change Std.bind (opt.ir.term_arms term (alloc.vec.Vec.new _)) _ = _ at advanced
      simp only [bind_eq_ok] at advanced
      obtain ⟨arms, enumerated, result, checkedArms, index', increment, doneAt⟩ := advanced
      cases Result.ok_injective doneAt
      refine ⟨add1_ok _ _ increment, inside, ?_⟩
      intro success
      change (!checked) = false at success
      rw [(successful_flag _).mp success] at checkedArms
      have armFacts := local_inductive_block_arms checkedArms
      rw [armFacts.1] at scanned
      obtain ⟨wasValid, rfl, definitions⟩ := local_inductive_block_definitions scanned
      refine ⟨(successful_flag _).mpr wasValid, ?_⟩
      intro original located _
      cases Option.some.inj ((vector_index.mp loaded).symm.trans located)
      exact ⟨definitions, arms, enumerated, armFacts.2⟩
    · rename_i notMarked
      rw [bind_eq_ok] at advanced
      obtain ⟨index', increment, doneAt⟩ := advanced
      cases Result.ok_injective doneAt
      refine ⟨add1_ok _ _ increment, inside, fun success => ⟨success, ?_⟩⟩
      intro block located yes
      exact (notMarked (eq.trans yes)).elim

end BeamcProofs.Opt.FullPassSound.Fold

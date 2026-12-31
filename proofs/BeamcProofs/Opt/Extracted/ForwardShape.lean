import BeamcProofs.Opt.Extracted.ForwardLive
import BeamcProofs.Opt.Extracted.ForwardRewrite
import BeamcProofs.Opt.Extracted.InEdgesShape
/-
  The rows and table of the production forwarding scan.

  `forward_single_pred_params` visits the blocks from 1. A block with
  parameters, one recorded incoming arm and no other incoming edge, entered
  from a different block, loses its parameters; the arm that enters it loses
  its arguments; and the table maps each parameter to its argument. The
  incoming tables are computed once, so the scan's choice depends only on the
  input. Its rows are the input rows with exactly these parameters and arm
  arguments dropped.
-/

namespace BeamcProofs.Opt.Extracted.ForwardAlias

open Aeneas Aeneas.Std Result BeamcCore.Opt

/-- Arms into a dropped block carry no arguments. -/
def dropArms (drop : Nat → Bool) : ssa.SsaTerm → ssa.SsaTerm
  | .Jump target args => .Jump target (if drop target.val then alloc.vec.Vec.new _ else args)
  | .Branch cond yes ys no ns =>
    .Branch cond yes (if drop yes.val then alloc.vec.Vec.new _ else ys)
      no (if drop no.val then alloc.vec.Vec.new _ else ns)
  | term => term

/-- A dropped block has no parameters. -/
def dropRow (drop : Nat → Bool) (c : Nat) (blk : ssa.SsaBlock) : ssa.SsaBlock :=
  { blk with
    params := if drop c then alloc.vec.Vec.new _ else blk.params
    term := dropArms drop blk.term }

def dropRows (drop : Nat → Bool) (blocks : alloc.vec.Vec ssa.SsaBlock) : alloc.vec.Vec ssa.SsaBlock :=
  alloc.vec.Vec.from (blocks.val.mapIdx (fun c blk => dropRow drop c blk))
    (by simpa only [List.length_mapIdx] using blocks.property)

/-- Lowering rejects `Switch`, so a lowered function has none. -/
def NoSwitch (f : ssa.SsaFunction) : Prop :=
  ∀ blk ∈ f.blocks.val, ∀ v kind cases dflt args, blk.term ≠ .Switch v kind cases dflt args

/-- Every arm passes one argument per parameter of its destination. -/
def ArmArity (f : ssa.SsaFunction) : Prop :=
  ∀ (o : Nat) (blkO : ssa.SsaBlock) (c : Nat) (blkC : ssa.SsaBlock) (args : alloc.vec.Vec ssa.ValId),
    f.blocks.val[o]? = some blkO → ArmTo blkO.term c args →
    f.blocks.val[c]? = some blkC → blkC.params.val.length = args.val.length

/-! ### One iteration of the scan -/

section Scan

open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok push_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private abbrev Edges := alloc.vec.Vec (alloc.vec.Vec (U32 × U32))

/-- The edit at `b`, with the guard's predecessor and arm. -/
private def Forwarded (edges : Edges) (blocks after : alloc.vec.Vec ssa.SsaBlock) (b : Usize)
    (subst substAfter : alloc.vec.Vec ssa.ValId) : Prop :=
  ∃ (block : ssa.SsaBlock) (pred arm : U32) (incoming : alloc.vec.Vec (U32 × U32))
    (previous : ssa.SsaBlock) (args : Option (alloc.vec.Vec ssa.ValId))
    (back : Option (alloc.vec.Vec ssa.ValId) → ssa.SsaTerm),
    blocks.val[b.val]? = some block ∧ edges.val[b.val]? = some incoming ∧ incoming.val = [(pred, arm)] ∧
    blocks.val[pred.val]? = some previous ∧ opt.ir.arm_args_mut previous.term arm = ok (args, back) ∧
    after = (blocks.set b { block with params := alloc.vec.Vec.new _ }).set (UScalar.cast .Usize pred)
      { previous with term := back (args.map fun _ => alloc.vec.Vec.new _) } ∧
    ForwardParams.Assignments subst substAfter block.params args

private def StepOut (edges : Edges) (preds : alloc.vec.Vec U32) (blocks : alloc.vec.Vec ssa.SsaBlock)
    (subst : alloc.vec.Vec ssa.ValId) (n : U32) (b : Usize) :
    ControlFlow (alloc.vec.Vec ssa.SsaBlock × alloc.vec.Vec ssa.ValId × U32 × Usize)
      (alloc.vec.Vec ssa.SsaBlock × alloc.vec.Vec ssa.ValId × U32) → Prop
  | .done r => blocks.val.length ≤ b.val ∧ r = (blocks, subst, n)
  | .cont (after, substAfter, _, next) => next.val = b.val + 1 ∧ b.val < blocks.val.length ∧
      ((¬ ForwardParams.Guard edges preds blocks b ∧ after = blocks ∧ substAfter = subst) ∨
       (ForwardParams.Guard edges preds blocks b ∧ Forwarded edges blocks after b subst substAfter))

private theorem step_cases {edges : Edges} {preds : alloc.vec.Vec U32}
    {blocks : alloc.vec.Vec ssa.SsaBlock} {subst : alloc.vec.Vec ssa.ValId}
    {n : U32} {b : Usize} {outcome}
    (step : opt.rewrite.forward_single_pred_params_loop0.body edges preds blocks subst n b = ok outcome) :
    StepOut edges preds blocks subst n b outcome := by
  have skip (inside : b.val < blocks.val.length) (notGuard : ¬ ForwardParams.Guard edges preds blocks b)
      (rest : Std.bind (b + 1#usize) (fun j => ok (ControlFlow.cont (blocks, subst, n, j))) = ok outcome) :
      StepOut edges preds blocks subst n b outcome := by
    obtain ⟨j, advance, rest⟩ := (bind_eq_ok _ _ _).mp rest
    rw [← Result.ok_injective rest]
    exact ⟨add1_ok _ _ advance, inside, .inl ⟨notGuard, rfl, rfl⟩⟩
  simp only [opt.rewrite.forward_single_pred_params_loop0.body] at step
  split at step
  · rename_i below
    have inside : b.val < blocks.val.length := by simpa using below
    rw [bind_eq_ok] at step
    obtain ⟨block, readBlock, step⟩ := step
    obtain ⟨bIn, blockAt⟩ := vidx_ok _ _ _ readBlock
    have atBlock : blocks.val[b.val]? = some block := by
      rw [List.getElem?_eq_getElem bIn, blockAt]
    simp only [alloc.vec.Vec.is_empty, bind_ok] at step
    split at step
    · rename_i empty
      refine skip inside ?_ step
      rintro ⟨block', _, _, _, at', nonempty, _⟩
      rw [atBlock] at at'
      cases Option.some.inj at'
      apply nonempty
      simpa using empty
    · rename_i nonempty
      rw [bind_eq_ok] at step
      obtain ⟨incoming, readEdges, step⟩ := step
      obtain ⟨eIn, edgesAtEq⟩ := vidx_ok _ _ _ readEdges
      have edgesAt : edges.val[b.val]? = some incoming := by
        rw [List.getElem?_eq_getElem eIn, edgesAtEq]
      split at step
      · rename_i singleArm
        rw [bind_eq_ok] at step
        obtain ⟨count, readPreds, step⟩ := step
        obtain ⟨pIn, predsAtEq⟩ := vidx_ok _ _ _ readPreds
        have predsAt : preds.val[b.val]? = some count := by
          rw [List.getElem?_eq_getElem pIn, predsAtEq]
        split at step
        · rename_i singlePred
          rw [bind_eq_ok] at step
          obtain ⟨⟨pred, arm⟩, readArm, step⟩ := step
          have pairs : incoming.val = [(pred, arm)] := by
            have one := congrArg UScalar.val singleArm
            have length : incoming.val.length = 1 := by simpa using one
            obtain ⟨pair, singleton⟩ := List.length_eq_one_iff.mp length
            obtain ⟨_, selected⟩ := vidx_ok _ _ _ readArm
            simpa [singleton] using congrArg (fun x => [x]) selected.symm
          simp only [lift, bind_ok] at step
          change (if (UScalar.cast .Usize pred != b) = true then _ else _) = _ at step
          split at step
          · rename_i different
            have distinct : pred.val ≠ b.val := by
              intro same
              have equal : UScalar.cast .Usize pred = b := UScalar.eq_of_val_eq (by simpa using same)
              simp [equal] at different
            have guarded : ForwardParams.Guard edges preds blocks b :=
              ⟨block, pred, arm, incoming, atBlock, by simpa using nonempty, edgesAt, pairs,
                by rw [predsAt, singlePred], distinct⟩
            rw [bind_eq_ok] at step
            obtain ⟨⟨target, writeTarget⟩, openTarget, step⟩ := step
            simp only [core.mem.replace] at step
            change Std.bind _ _ = _ at step
            rw [bind_eq_ok] at step
            obtain ⟨⟨previous, writePrevious⟩, openPrevious, step⟩ := step
            change Std.bind _ _ = _ at step
            rw [bind_eq_ok] at step
            obtain ⟨⟨args, writeArgs⟩, readArgs, step⟩ := step
            obtain ⟨_, atTarget, rfl⟩ := vidx_mut_ok _ _ _ _ openTarget
            obtain ⟨_, atPrevious, rfl⟩ := vidx_mut_ok _ _ _ _ openPrevious
            have sameTarget : target = block := by rw [atTarget, blockAt]
            subst sameTarget
            have previousAt : blocks.val[pred.val]? = some previous := by
              let cleared := blocks.set b { target with params := alloc.vec.Vec.new ssa.ValId }
              have read : cleared.val[(UScalar.cast .Usize pred).val]? = some previous := by
                unfold cleared
                simp [atPrevious]
              unfold cleared at read
              rwa [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by simpa using Ne.symm distinct),
                BeamcProofs.Ssa.cast_usize] at read
            cases args <;> change Std.bind _ _ = _ at step <;> simp only [bind_eq_ok] at step
            · obtain ⟨_, _, j, advance, result⟩ := step
              rw [← Result.ok_injective result]
              exact ⟨add1_ok _ _ advance, inside, .inr ⟨guarded, target, pred, arm, incoming, previous,
                none, writeArgs, atBlock, edgesAt, pairs, previousAt, readArgs, rfl, rfl⟩⟩
            · rename_i args
              obtain ⟨table, assigned, _, _, j, advance, result⟩ := step
              rw [← Result.ok_injective result]
              exact ⟨add1_ok _ _ advance, inside, .inr ⟨guarded, target, pred, arm, incoming, previous,
                some args, writeArgs, atBlock, edgesAt, pairs, previousAt, readArgs, rfl, assigned⟩⟩
          · rename_i same
            refine skip inside ?_ step
            rintro ⟨block', pred', arm', incoming', _, _, at', pairs', _, distinct⟩
            rw [edgesAt] at at'
            cases Option.some.inj at'
            rw [pairs] at pairs'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.cons.inj pairs').1
            apply distinct
            simpa using same
        · rename_i notOne
          refine skip inside ?_ step
          rintro ⟨_, _, _, _, _, _, _, _, one, _⟩
          rw [predsAt] at one
          exact notOne (Option.some.inj one)
      · rename_i notSingle
        refine skip inside ?_ step
        rintro ⟨_, pred, arm, incoming', _, _, at', pairs', _, _⟩
        rw [edgesAt] at at'
        cases Option.some.inj at'
        apply notSingle
        apply UScalar.eq_of_val_eq
        simp [pairs']
  · rename_i past
    rw [← Result.ok_injective step]
    exact ⟨by simpa using past, rfl⟩

/-! ### The table loop -/

private theorem table_loop {R : ssa.ValId → ssa.ValId → Prop} {t t' ps args : alloc.vec.Vec ssa.ValId}
    (rel : ∀ (k : Nat) p a, ps.val[k]? = some p → args.val[k]? = some a → R p a)
    (run : opt.rewrite.forward_single_pred_params_loop0_loop0 t ps args 0#usize = ok t') :
    t'.val.length = t.val.length ∧
    (∀ v w : ssa.ValId, t'.val[v.val]? = some w → t.val[v.val]? = some w ∨ R v w) ∧
    (∀ k p, k < args.val.length → ps.val[k]? = some p → ∃ w, t'.val[p.val]? = some w ∧ R p w) := by
  unfold opt.rewrite.forward_single_pred_params_loop0_loop0 at run
  refine loop_partial _ (fun (s : alloc.vec.Vec ssa.ValId × Usize) =>
      s.1.val.length = t.val.length ∧
      (∀ v w : ssa.ValId, s.1.val[v.val]? = some w → t.val[v.val]? = some w ∨ R v w) ∧
      (∀ k p, k < s.2.val → ps.val[k]? = some p → ∃ w, s.1.val[p.val]? = some w ∧ R p w))
    (fun out => out.val.length = t.val.length ∧
      (∀ v w : ssa.ValId, out.val[v.val]? = some w → t.val[v.val]? = some w ∨ R v w) ∧
      (∀ k p, k < args.val.length → ps.val[k]? = some p → ∃ w, out.val[p.val]? = some w ∧ R p w))
    ?_ (t, 0#usize) ⟨rfl, fun _ _ h => .inl h, fun k _ h => by simp at h⟩ t' run
  rintro ⟨cur, i⟩ ⟨length, moved, bound⟩
  dsimp only at length moved bound
  constructor
  · intro out stopped
    simp only [opt.rewrite.forward_single_pred_params_loop0_loop0.body] at stopped
    split at stopped
    · split at stopped
      · obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
        obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
        simp only [lift, bind_ok] at stopped
        obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
        obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
        cases Result.ok_injective stopped
      · rename_i pastArgs
        cases Result.ok_injective stopped
        refine ⟨length, moved, fun k p kArgs param => bound k p ?_ param⟩
        have : args.val.length ≤ i.val := by simpa using pastArgs
        omega
    · rename_i pastParams
      cases Result.ok_injective stopped
      refine ⟨length, moved, fun k p _ param => bound k p ?_ param⟩
      have : ps.val.length ≤ i.val := by simpa using pastParams
      have := (List.getElem?_eq_some_iff.mp param).1
      omega
  · rintro ⟨next, j⟩ step
    simp only [opt.rewrite.forward_single_pred_params_loop0_loop0.body] at step
    split at step
    · split at step
      · obtain ⟨a, readArg, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨q, readParam, step⟩ := (bind_eq_ok _ _ _).mp step
        simp only [lift, bind_ok] at step
        obtain ⟨⟨_, back⟩, opened, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j', advance, step⟩ := (bind_eq_ok _ _ _).mp step
        have eq := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        obtain ⟨aIn, aAt⟩ := vidx_ok _ _ _ readArg
        obtain ⟨qIn, qAt⟩ := vidx_ok _ _ _ readParam
        obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ _ _ opened
        have castVal : (UScalar.cast .Usize q).val = q.val := BeamcProofs.Ssa.cast_usize q
        have here : R q a := rel i.val q a (by rw [List.getElem?_eq_getElem qIn, qAt])
          (by rw [List.getElem?_eq_getElem aIn, aAt])
        have lookup (x : ssa.ValId) : (cur.set (UScalar.cast .Usize q) a).val[x.val]? =
            if q = x then some a else cur.val[x.val]? := by
          rw [alloc.vec.Vec.set_val_eq]
          by_cases same : q = x
          · subst same
            rw [ite_eq_left_of_eq_true _ _ (eq_self _), ← castVal, List.getElem?_set_self inside]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false same), List.getElem?_set_ne]
            intro h
            exact same (UScalar.eq_of_val_eq (castVal.symm.trans h))
        refine ⟨by simp [length], fun v w found => ?_, fun k p below param => ?_⟩
        · rw [lookup] at found
          split at found
          · rename_i same
            subst same
            cases Option.some.inj found
            exact .inr here
          · exact moved v w found
        · have jVal := add1_ok _ _ advance
          dsimp only at below
          rw [lookup]
          by_cases same : q = p
          · subst same
            exact ⟨a, by rw [ite_eq_left_of_eq_true _ _ (eq_self _)], here⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false same)]
            by_cases kIs : k = i.val
            · subst kIs
              rw [List.getElem?_eq_getElem qIn, ← qAt] at param
              exact (same (Option.some.inj param)).elim
            · exact bound k p (by omega) param
      · cases Result.ok_injective step
    · cases Result.ok_injective step

/-! ### The identity table -/

private theorem identity_table {count : Usize} {table : alloc.vec.Vec ssa.ValId}
    (created : opt.rewrite.identity_subst count = ok table) :
    table.val.length = count.val ∧
      ∀ (i : Nat) entry, table.val[i]? = some entry → entry.val = i % 2 ^ 32 := by
  unfold opt.rewrite.identity_subst opt.rewrite.identity_subst_loop at created
  refine loop_partial _
    (fun (s : alloc.vec.Vec ssa.ValId × Usize) => s.1.val.length = s.2.val ∧ s.2.val ≤ count.val ∧
      ∀ (i : Nat) entry, s.1.val[i]? = some entry → entry.val = i % 2 ^ 32)
    (fun values => values.val.length = count.val ∧
      ∀ (i : Nat) entry, values.val[i]? = some entry → entry.val = i % 2 ^ 32)
    ?_ _ ⟨by simp [alloc.vec.Vec.with_capacity], Nat.zero_le _,
      by simp [alloc.vec.Vec.with_capacity]⟩ _ created
  rintro ⟨values, index⟩ ⟨length, within, entries⟩
  dsimp only at length within entries
  constructor
  · intro result finished
    simp only [opt.rewrite.identity_subst_loop.body, lift, bind_ok] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · rename_i past
      cases ControlFlow.done.inj (Result.ok_injective finished)
      change ¬ index.val < count.val at past
      exact ⟨by omega, entries⟩
  · rintro ⟨next, later⟩ step
    simp only [opt.rewrite.identity_subst_loop.body, lift, bind_ok] at step
    split at step
    · rename_i continues
      obtain ⟨pushedValues, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨incremented, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      have eqs := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at eqs
      obtain ⟨rfl, rfl⟩ := eqs
      have incVal := add1_ok _ _ inc
      have lt : index.val < count.val := continues
      refine ⟨by rw [push_ok _ _ _ pushed]; simp [length, incVal], by dsimp only; omega, fun i entry found => ?_⟩
      rw [push_ok _ _ _ pushed, List.getElem?_append] at found
      split at found
      · exact entries i entry found
      · rw [List.getElem?_singleton] at found
        split at found
        · cases Option.some.inj found
          rw [UScalar.cast_val_eq]
          congr 1
          omega
        · cases found
    · cases Result.ok_injective step

/-! ### Dropped rows -/

private theorem dropArms_congr {D D' : Nat → Bool} {term : ssa.SsaTerm}
    (agree : ∀ c ∈ MergeBlocksPreds.armTargets term, D c = D' c) :
    dropArms D term = dropArms D' term := by
  cases term with
  | Jump t args =>
    rw [MergeBlocksPreds.armTargets_jump] at agree
    simp only [dropArms, agree t.val (by simp)]
  | Branch cond yes ys no ns =>
    rw [MergeBlocksPreds.armTargets_branch] at agree
    simp only [dropArms, agree yes.val (by simp), agree no.val (by simp)]
  | _ => rfl

private theorem dropRow_none {D : Nat → Bool} (none : ∀ c, D c = false) (i : Nat) (blk : ssa.SsaBlock) :
    dropRow D i blk = blk := by
  obtain ⟨id, params, instrs, term⟩ := blk
  have arms : dropArms D term = term := by
    cases term <;> simp [dropArms, none]
  simp [dropRow, none, arms]

private theorem armInto_armTo {term : ssa.SsaTerm} {arm : U32} {c : Nat}
    (into : InEdgesShape.ArmInto term arm c)
    (notSwitch : ∀ v kind cases dflt args, term ≠ .Switch v kind cases dflt args) :
    ∃ args, ArmTo term c args := by
  rcases into with ⟨t, a, rfl, -, rfl⟩ | ⟨cond, yes, ys, no, ns, rfl, -, rfl⟩ |
      ⟨cond, yes, ys, no, ns, rfl, -, rfl⟩ | ⟨v, kind, cases, dflt, a, rfl⟩
  · exact ⟨a, .jump⟩
  · exact ⟨ys, .yes⟩
  · exact ⟨ns, .no⟩
  · exact (notSwitch _ _ _ _ _ rfl).elim

/-- Opening the recorded arm of the (partially dropped) predecessor yields
the input arguments, and emptying them gives the next dropped terminator. -/
private theorem arm_edit {D D' : Nat → Bool} {term : ssa.SsaTerm} {arm : U32} {c : Nat}
    (into : InEdgesShape.ArmInto term arm c)
    (notSwitch : ∀ v kind cases dflt args, term ≠ .Switch v kind cases dflt args)
    (once : (MergeBlocksPreds.armTargets term).count c = 1)
    (before : D c = false) (after : D' c = true) (agree : ∀ x, x ≠ c → D x = D' x)
    {args : Option (alloc.vec.Vec ssa.ValId)} {back : Option (alloc.vec.Vec ssa.ValId) → ssa.SsaTerm}
    (opened : opt.ir.arm_args_mut (dropArms D term) arm = ok (args, back)) :
    ∃ argsArm, ArmTo term c argsArm ∧ args = some argsArm ∧
      back (some (alloc.vec.Vec.new _)) = dropArms D' term := by
  rcases into with ⟨t, a, rfl, rfl, tc⟩ | ⟨cond, yes, ys, no, ns, rfl, rfl, yc⟩ |
      ⟨cond, yes, ys, no, ns, rfl, rfl, nc⟩ | ⟨v, kind, cases, dflt, a, rfl⟩
  · subst tc
    simp only [dropArms, before, Bool.false_eq_true, ↓reduceIte, opt.ir.arm_args_mut] at opened
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective opened)
    exact ⟨a, .jump, rfl, by simp [dropArms, after]⟩
  · subst yc
    have noOther : no.val ≠ yes.val := by
      intro same
      rw [MergeBlocksPreds.armTargets_branch, same] at once
      simp at once
    simp only [dropArms, before, Bool.false_eq_true, ↓reduceIte, opt.ir.arm_args_mut] at opened
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective opened)
    exact ⟨ys, .yes, rfl, by simp [dropArms, after, agree _ noOther]⟩
  · subst nc
    have yesOther : yes.val ≠ no.val := by
      intro same
      rw [MergeBlocksPreds.armTargets_branch, same] at once
      simp at once
    have elseThen : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by
      unfold opt.ir.ARM_ELSE opt.ir.ARM_THEN ssa.TERM_ARM_ELSE ssa.TERM_ARM_THEN
      decide
    simp only [dropArms, before, Bool.false_eq_true, ↓reduceIte, opt.ir.arm_args_mut, elseThen] at opened
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective opened)
    exact ⟨ns, .no, rfl, by simp [dropArms, after, agree _ yesOther]⟩
  · exact (notSwitch _ _ _ _ _ rfl).elim

/-! ### The forwarding choice and the scan invariant -/

/-- The production guard, read on the input rows. -/
private def Chosen (edges : Edges) (preds : alloc.vec.Vec U32) (blocks : List ssa.SsaBlock) (c : Nat) : Prop :=
  1 ≤ c ∧ ∃ (block : ssa.SsaBlock) (pred arm : U32) (incoming : alloc.vec.Vec (U32 × U32)),
    blocks[c]? = some block ∧ block.params.val ≠ [] ∧ edges.val[c]? = some incoming ∧
    incoming.val = [(pred, arm)] ∧ preds.val[c]? = some 1#u32 ∧ pred.val ≠ c

private noncomputable def chosen (edges : Edges) (preds : alloc.vec.Vec U32) (blocks : List ssa.SsaBlock)
    (c : Nat) : Bool :=
  @decide (Chosen edges preds blocks c) (Classical.propDecidable _)

private theorem chosen_iff {edges : Edges} {preds : alloc.vec.Vec U32} {blocks : List ssa.SsaBlock} {c : Nat} :
    chosen edges preds blocks c = true ↔ Chosen edges preds blocks c := by
  unfold chosen
  exact ⟨@of_decide_eq_true _ (Classical.propDecidable _), @decide_eq_true _ (Classical.propDecidable _)⟩

private def below (drop : Nat → Bool) (pos c : Nat) : Bool := drop c && decide (c < pos)

private def RowsAt (input : ssa.SsaFunction) (D : Nat → Bool) (v : alloc.vec.Vec ssa.SsaBlock) : Prop :=
  ∀ i, v.val[i]? = (input.blocks.val[i]?).map (dropRow D i)

private theorem rows_val {input : ssa.SsaFunction} {D : Nat → Bool} {v : alloc.vec.Vec ssa.SsaBlock}
    (rows : RowsAt input D v) : v.val = input.blocks.val.mapIdx (fun c blk => dropRow D c blk) := by
  apply List.ext_getElem?
  intro i
  rw [rows i, List.getElem?_mapIdx]

private def TabInv (input : ssa.SsaFunction) (fwd : Nat → Prop) (t : alloc.vec.Vec ssa.ValId) : Prop :=
  t.val.length = input.val_types.val.length ∧
    ∀ v w : ssa.ValId, t.val[v.val]? = some w → w ≠ v → ArmBinding input fwd v w

private def BoundBelow (input : ssa.SsaFunction) (drop : Nat → Bool) (t : alloc.vec.Vec ssa.ValId)
    (pos : Nat) : Prop :=
  ∀ (b k : Nat) (blkB : ssa.SsaBlock) (p : ssa.ValId), drop b = true → b < pos →
    input.blocks.val[b]? = some blkB → blkB.params.val[k]? = some p →
    ∃ w, t.val[p.val]? = some w ∧ ArmBinding input (fun c => drop c = true) p w

private theorem scan_shape {input : ssa.SsaFunction} {edges : Edges} {preds : alloc.vec.Vec U32}
    (incoming : opt.rewrite.in_edges input = ok edges) (counts : opt.rewrite.pred_counts input = ok preds)
    (noSwitch : NoSwitch input) (arity : ArmArity input) (blocksFit : input.blocks.val.length < 2 ^ 32)
    {initial table : alloc.vec.Vec ssa.ValId} {rows : alloc.vec.Vec ssa.SsaBlock} {count : U32}
    (startTable : TabInv input (fun c => chosen edges preds input.blocks.val c = true) initial)
    (run : opt.rewrite.forward_single_pred_params_loop0 input.blocks edges preds initial 0#u32 1#usize =
      ok (rows, table, count)) :
    RowsAt input (chosen edges preds input.blocks.val) rows ∧
      TabInv input (fun c => chosen edges preds input.blocks.val c = true) table ∧
      BoundBelow input (chosen edges preds input.blocks.val) table input.blocks.val.length := by
  set drop := chosen edges preds input.blocks.val with hdrop
  have chosenInside : ∀ c, drop c = true → c < input.blocks.val.length := by
    intro c h
    obtain ⟨_, block, _, _, _, at_, _⟩ := chosen_iff.mp h
    exact (List.getElem?_eq_some_iff.mp at_).1
  have chosenZero : drop 0 = false := by
    cases h : drop 0
    · rfl
    · exact absurd (chosen_iff.mp h).1 (by omega)
  have initRows : RowsAt input (below drop 1) input.blocks := by
    intro i
    cases atI : input.blocks.val[i]? with
    | none => rfl
    | some blk =>
      rw [Option.map_some, dropRow_none]
      intro c
      by_cases hc : c < 1
      · have : c = 0 := by omega
        subst this
        simp [below, chosenZero]
      · simp [below, hc]
  have initBound : BoundBelow input drop initial 1 := by
    intro b k blkB p d lt
    have : b = 0 := by omega
    subst this
    rw [chosenZero] at d
    cases d
  unfold opt.rewrite.forward_single_pred_params_loop0 at run
  refine loop_partial _ (fun (s : alloc.vec.Vec ssa.SsaBlock × alloc.vec.Vec ssa.ValId × U32 × Usize) =>
      1 ≤ s.2.2.2.val ∧ RowsAt input (below drop s.2.2.2.val) s.1 ∧
      TabInv input (fun c => drop c = true) s.2.1 ∧ BoundBelow input drop s.2.1 s.2.2.2.val)
    (fun r => RowsAt input drop r.1 ∧ TabInv input (fun c => drop c = true) r.2.1 ∧
      BoundBelow input drop r.2.1 input.blocks.val.length)
    ?_ (input.blocks, initial, 0#u32, 1#usize) ⟨by simp, initRows, startTable, initBound⟩ _ run
  rintro ⟨v, t, cnt, pos⟩ ⟨one, rowsInv, tab, bound⟩
  dsimp only at one rowsInv tab bound
  have lenEq : v.val.length = input.blocks.val.length := by
    rw [rows_val rowsInv, List.length_mapIdx]
  constructor
  · rintro ⟨rows', table', count'⟩ step
    obtain ⟨past, result⟩ := step_cases step
    cases result
    have same : below drop pos.val = drop := by
      funext c
      unfold below
      by_cases h : c < pos.val
      · simp [h]
      · have : drop c = false := by
          cases hc : drop c
          · rfl
          · exact absurd (chosenInside c hc) (by omega)
        simp [h, this]
    rw [same] at rowsInv
    refine ⟨rowsInv, tab, fun b k blkB p d lt atB param => bound b k blkB p d ?_ atB param⟩
    omega
  · rintro ⟨v', t', cnt', pos'⟩ step
    obtain ⟨advance, inside, outcome⟩ := step_cases step
    dsimp only
    rw [advance]
    have insideIn : pos.val < input.blocks.val.length := lenEq ▸ inside
    obtain ⟨blk, atB⟩ : ∃ blk, input.blocks.val[pos.val]? = some blk :=
      ⟨_, List.getElem?_eq_getElem insideIn⟩
    have vAt : v.val[pos.val]? = some (dropRow (below drop pos.val) pos.val blk) := by
      rw [rowsInv, atB]
      rfl
    have selfOff : below drop pos.val pos.val = false := by simp [below]
    have selfOn : below drop (pos.val + 1) pos.val = drop pos.val := by simp [below]
    have agreeOff : ∀ x, x ≠ pos.val → below drop pos.val x = below drop (pos.val + 1) x := by
      intro x hx
      simp only [below]
      by_cases lt : x < pos.val
      · have : x < pos.val + 1 := by omega
        simp [lt, this]
      · have : ¬ x < pos.val + 1 := by omega
        simp [lt, this]
    have params : (dropRow (below drop pos.val) pos.val blk).params = blk.params := by
      simp [dropRow, selfOff]
    by_cases hd : drop pos.val = true
    · obtain ⟨_, block0, pred, arm, inc, at0, nonempty, eAt, pairs, pAt, distinct⟩ := chosen_iff.mp hd
      rw [atB] at at0
      cases Option.some.inj at0
      rcases outcome with ⟨notGuard, -, -⟩ |
          ⟨-, block, pred', arm', inc', previous, args, back, vAt', eAt', pairs', prevAt, opened, rowsEq, assigns⟩
      · exact (notGuard ⟨_, pred, arm, inc, vAt, by rw [params]; exact nonempty, eAt, pairs, pAt,
          distinct⟩).elim
      · rw [vAt] at vAt'
        cases Option.some.inj vAt'
        rw [eAt] at eAt'
        cases Option.some.inj eAt'
        rw [pairs] at pairs'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.cons.inj pairs').1
        obtain ⟨blkP, atP, into⟩ := InEdgesShape.in_edges_entries incoming blocksFit pos.val inc eAt
          (pred, arm) (by rw [pairs]; simp)
        dsimp only at atP into
        have predIn := (List.getElem?_eq_some_iff.mp atP).1
        have prevEq : previous = dropRow (below drop pos.val) pred.val blkP := by
          have := rowsInv pred.val
          rw [prevAt, atP] at this
          exact Option.some.inj this
        subst prevEq
        have hb : pos.val < preds.val.length := (List.getElem?_eq_some_iff.mp pAt).1
        have oneVal : (preds.val[pos.val]'hb).val = 1 := by
          have := (List.getElem?_eq_some_iff.mp pAt).2
          rw [this]
          rfl
        have notSwitch : ∀ v kind cases dflt a, blkP.term ≠ .Switch v kind cases dflt a :=
          noSwitch blkP (List.mem_of_getElem? atP)
        obtain ⟨_, armTo0⟩ := armInto_armTo into notSwitch
        obtain ⟨others, _, once⟩ := MergeBlocksPreds.single_incoming counts hb oneVal atP armTo0.member
        obtain ⟨argsArm, armTo, rfl, backEq⟩ :=
          arm_edit into notSwitch once selfOff (selfOn.trans hd) agreeOff opened
        have rowAgree : ∀ i blkI, input.blocks.val[i]? = some blkI → i ≠ pred.val →
            dropArms (below drop pos.val) blkI.term = dropArms (below drop (pos.val + 1)) blkI.term := by
          intro i blkI atI ne
          apply dropArms_congr
          intro x hx
          by_cases hxp : x = pos.val
          · subst hxp
            exact absurd (by unfold MergeBlocksPreds.blockTargets; exact List.mem_append_right _ hx)
              (others i blkI atI ne)
          · exact agreeOff x hxp
        have assigned : opt.rewrite.forward_single_pred_params_loop0_loop0 t blk.params argsArm 0#usize =
            ok t' := by
          change opt.rewrite.forward_single_pred_params_loop0_loop0 t
            (dropRow (below drop pos.val) pos.val blk).params argsArm 0#usize = ok t' at assigns
          rwa [params] at assigns
        have rel : ∀ (k : Nat) p a, blk.params.val[k]? = some p → argsArm.val[k]? = some a →
            ArmBinding input (fun c => drop c = true) p a :=
          fun k p a param arg => ⟨pos.val, pred.val, k, blkP, blk, argsArm, hd, insideIn, distinct, atP,
            armTo, atB, param, arg⟩
        obtain ⟨tLen, tMoved, tBound⟩ := table_loop rel assigned
        refine ⟨by omega, ?_, ⟨tLen.trans tab.1, fun v w found ne => ?_⟩,
          fun b k blkB p d lt atB' param => ?_⟩
        · intro i
          rw [rowsEq, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, BeamcProofs.Ssa.cast_usize]
          by_cases ip : i = pred.val
          · subst ip
            rw [List.getElem?_set_self (by simp [lenEq, predIn]), atP]
            simp only [Option.map_some, Option.some.injEq, backEq]
            simp [dropRow, agreeOff pred.val distinct]
          · rw [List.getElem?_set_ne (Ne.symm ip)]
            by_cases ib : i = pos.val
            · subst ib
              rw [List.getElem?_set_self (by simp [lenEq, insideIn]), atB]
              simp only [Option.map_some, Option.some.injEq]
              simp [dropRow, selfOn, hd, rowAgree _ blk atB ip]
            · rw [List.getElem?_set_ne (Ne.symm ib), rowsInv i]
              cases atI : input.blocks.val[i]? with
              | none => rfl
              | some blkI => simp [dropRow, agreeOff i ib, rowAgree i blkI atI ip]
        · rcases tMoved v w found with old | new
          · exact tab.2 v w old ne
          · exact new
        · by_cases bp : b = pos.val
          · subst bp
            rw [atB] at atB'
            cases Option.some.inj atB'
            have arityEq := arity pred.val blkP pos.val blk argsArm atP armTo atB
            exact tBound k p (by rw [← arityEq]; exact (List.getElem?_eq_some_iff.mp param).1) param
          · obtain ⟨w, found, binding⟩ := bound b k blkB p d (by omega) atB' param
            have pIn : p.val < t'.val.length := by
              rw [tLen]
              exact (List.getElem?_eq_some_iff.mp found).1
            obtain ⟨w', found'⟩ : ∃ w', t'.val[p.val]? = some w' := ⟨_, List.getElem?_eq_getElem pIn⟩
            rcases tMoved p w' found' with old | new
            · rw [found] at old
              cases Option.some.inj old
              exact ⟨w, found', binding⟩
            · exact ⟨w', found', new⟩
    · have hdf : drop pos.val = false := by simpa using hd
      have sameD : below drop (pos.val + 1) = below drop pos.val := by
        funext x
        by_cases hx : x = pos.val
        · subst hx
          rw [selfOn, selfOff, hdf]
        · exact (agreeOff x hx).symm
      rcases outcome with ⟨_, rfl, rfl⟩ | ⟨guard, -⟩
      · refine ⟨by omega, by rw [sameD]; exact rowsInv, tab,
          fun b k blkB p d lt atB' param => bound b k blkB p d ?_ atB' param⟩
        have : b ≠ pos.val := by
          intro h
          subst h
          rw [hdf] at d
          cases d
        omega
      · exfalso
        obtain ⟨block, pred, arm, inc, vAt', nonempty, eAt, pairs, pAt, distinct⟩ := guard
        rw [vAt] at vAt'
        cases Option.some.inj vAt'
        apply hd
        exact chosen_iff.mpr ⟨one, blk, pred, arm, inc, atB, by rw [← params]; exact nonempty, eAt,
          pairs, pAt, distinct⟩

end Scan

/-- **The forwarding scan.** The rows are the input rows with the chosen
blocks dropped, each chosen block has a single incoming edge, and the table
binds exactly the parameters of chosen blocks to their arm arguments. -/
theorem forwarding_shape {input output : ssa.SsaFunction} {count : U32}
    (forwarding : ForwardRewrite.Forwarding input output count)
    (noSwitch : NoSwitch input) (arity : ArmArity input) (blocksFit : input.blocks.val.length < 2 ^ 32) :
    ∃ drop : Nat → Bool,
      forwarding.rows = dropRows drop input.blocks ∧
      SingleEntry input forwarding.preds (fun c => drop c = true) ∧
      ArmTable input (fun c => drop c = true) forwarding.table ∧
      (∀ c, drop c = true → ∃ (o : Nat) (blkO : ssa.SsaBlock) (args : alloc.vec.Vec ssa.ValId), o ≠ c ∧ input.blocks.val[o]? = some blkO ∧ ArmTo blkO.term c args) := by
  have init := identity_table forwarding.identity
  have startTable : TabInv input (fun c => chosen forwarding.edges forwarding.preds input.blocks.val c = true)
      forwarding.initial := by
    refine ⟨by rw [init.1]; simp, fun v w found ne => (ne ?_).elim⟩
    apply UScalar.eq_of_val_eq
    rw [init.2 v.val w found]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  obtain ⟨rowsAt, tab, bound⟩ := scan_shape forwarding.incoming forwarding.counts noSwitch arity blocksFit
    startTable forwarding.scan
  refine ⟨chosen forwarding.edges forwarding.preds input.blocks.val, ?_, ?_, ⟨tab.1, tab.2, ?_⟩, ?_⟩
  · apply alloc.vec.Vec.ext
    rw [rows_val rowsAt]
    simp [dropRows, alloc.vec.Vec.from_val]
  · intro c hc _
    obtain ⟨one, _, _, _, _, _, _, _, _, pAt, _⟩ := chosen_iff.mp hc
    have hb := (List.getElem?_eq_some_iff.mp pAt).1
    refine ⟨by omega, hb, ?_⟩
    have := (List.getElem?_eq_some_iff.mp pAt).2
    rw [this]
    rfl
  · intro b k blkB p d inside atB param
    exact bound b k blkB p d inside atB param
  · intro c hc
    obtain ⟨_, blk, pred, arm, inc, _, _, eAt, pairs, _, distinct⟩ := chosen_iff.mp hc
    obtain ⟨blkP, atP, into⟩ := InEdgesShape.in_edges_entries forwarding.incoming blocksFit c inc eAt
      (pred, arm) (by rw [pairs]; simp)
    obtain ⟨args, armTo⟩ := armInto_armTo into (noSwitch blkP (List.mem_of_getElem? atP))
    exact ⟨pred.val, blkP, args, distinct, atP, armTo⟩

end BeamcProofs.Opt.Extracted.ForwardAlias

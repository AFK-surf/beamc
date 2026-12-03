import BeamcProofs.Opt.Extracted.EscapeSanitizeStep

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok)
open Specret (read_row)

def Checked (f : ssa.SsaFunction) (fi : Usize) (fx : opt.facts.Facts)
    (index : ClaimIndex) (live : Slice Bool) (defs : Definitions) (b : Usize) (i : Nat) : Prop :=
  ∀ row instr, f.blocks.val[b.val]? = some row → row.instrs.val[i]? = some instr →
    opt.escape.invalid_escape_flag f instr defs.deref fi fx index live = ok false

/-- The verifier recheck is stable if earlier clears leave its
successful decisions valid at the same rows of the current function.
The whole-program theorem below uses this transport fact separately from
the structural effect of the pass. -/
def CheckStable (fi : Usize) (fx : opt.facts.Facts)
    (index : ClaimIndex) (live : Slice Bool) (defs : Definitions) : Prop :=
  ∀ f g, FunctionRows Clears f g →
    ∀ b i, Checked f fi fx index live defs b i → Checked g fi fx index live defs b i

theorem invalid_unmarked {f : ssa.SsaFunction} {instr : ssa.SsaInstr}
    {defs : Slice opt.cfg.DefSite} {fi : Usize} {fx : opt.facts.Facts} {index : ClaimIndex} {live : Slice Bool}
    (plain : marked instr = false) :
    opt.escape.invalid_escape_flag f instr defs fi fx index live = ok false := by
  cases instr <;> try rfl
  case MakeTuple dst args flag =>
    cases plain
    rfl
  case Send dst pid msg flag =>
    cases plain
    rfl

private theorem cleared_here {f : ssa.SsaFunction} {fi : Usize} {fx : opt.facts.Facts}
    {index : ClaimIndex} {live : Slice Bool} {defs : Definitions} {b i : Usize} {count next : U32}
    {row : ssa.SsaBlock} {instr : ssa.SsaInstr} {out : Specret.Blocks}
    (action : SanitizeAction f fi fx index live defs b i row instr count out next)
    (atRow : f.blocks.val[b.val]? = some row) (atInstr : row.instrs.val[i.val]? = some instr) :
    Checked { f with blocks := out } fi fx index live defs b i.val := by
  cases action with
  | keep accepted =>
    intro current actual rowAt instrAt
    cases Option.some.inj (atRow.symm.trans rowAt)
    cases Option.some.inj (atInstr.symm.trans instrAt)
    exact accepted
  | clear bad counted =>
    intro current actual rowAt instrAt
    change (f.blocks.set b { row with instrs := row.instrs.set i (clear instr) }).val[b.val]? = some current at rowAt
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp atRow).1] at rowAt
    cases Option.some.inj rowAt
    simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp atInstr).1] at instrAt
    cases Option.some.inj instrAt
    exact invalid_unmarked (clear_drops_flag instr)

def CheckedBlock (f : ssa.SsaFunction) (fi : Usize) (fx : opt.facts.Facts)
    (index : ClaimIndex) (live : Slice Bool) (defs : Definitions) (b : Usize) : Prop :=
  ∀ i, Checked f fi fx index live defs b i

/-- All positions are visited in order. Passing the input stability
obligation also certifies every retained output flag in this block. -/
theorem sanitize_block {f : ssa.SsaFunction} {fi : Usize} {fx : opt.facts.Facts}
    {index : ClaimIndex} {live : Slice Bool} {defs : Definitions} {b : Usize} {count next : U32}
    {out : Specret.Blocks}
    (run : opt.escape.sanitize_function_flags_loop0_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types fi fx index live count defs b 0#usize = ok (out, next)) :
    FunctionRows Clears f { f with blocks := out } ∧
      (CheckStable fi fx index live defs → CheckedBlock { f with blocks := out } fi fx index live defs b) := by
  let checked (cur : ssa.SsaFunction) (n : Nat) :=
    ∀ k, k < n → Checked cur fi fx index live defs b k
  unfold opt.escape.sanitize_function_flags_loop0_loop0 at run
  refine loop_partial _ (fun (blocks, _, i) =>
      let cur := { f with blocks }
      FunctionRows Clears f cur ∧ (CheckStable fi fx index live defs → checked cur i.val))
    (fun (blocks, _) =>
      let cur := { f with blocks }
      FunctionRows Clears f cur ∧ (CheckStable fi fx index live defs → CheckedBlock cur fi fx index live defs b))
    ?_ _ ⟨FunctionRows.refl (fun _ => ⟨rfl, id⟩) f, fun _ => by simp [checked]⟩ _ run
  rintro ⟨blocks, soFar, i⟩ ⟨rel, prior⟩
  let cur := { f with blocks }
  constructor
  · rintro ⟨_, _⟩ stop
    simp only [opt.escape.sanitize_function_flags_loop0_loop0.body] at stop
    obtain ⟨row, read, stop⟩ := (bind_eq_ok _ _ _).mp stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      refine ⟨rel, fun stable k other instr atRow atInstr => ?_⟩
      cases Option.some.inj ((read_row read).symm.trans atRow)
      have inRange := (List.getElem?_eq_some_iff.mp atInstr).1
      have finish : row.instrs.val.length ≤ i.val := by simpa using outside
      exact prior stable k (by omega) row instr (read_row read) atInstr
  · rintro ⟨result, total, j⟩ step
    obtain ⟨inc, row, instr, atRow, atInstr, change⟩ := sanitize_instruction (f := cur) step
    have same := change.clears atRow atInstr
    refine ⟨rel.trans (fun ⦃a b c⦄ => @Clears.trans a b c) same, fun stable k before => ?_⟩
    by_cases early : k < i.val
    · exact stable _ _ same b k (prior stable k early)
    · have here : k = i.val := by omega
      subst k
      exact cleared_here (f := cur) change atRow atInstr

def CheckedFunction (f : ssa.SsaFunction) (fi : Usize) (fx : opt.facts.Facts)
    (index : ClaimIndex) (live : Slice Bool) (defs : Definitions) : Prop :=
  ∀ b, CheckedBlock f fi fx index live defs b

theorem sanitize_function_rows {f out : ssa.SsaFunction} {fi : Usize} {fx : opt.facts.Facts}
    {index : ClaimIndex} {live : Slice Bool} {count : U32}
    (run : opt.escape.sanitize_function_flags f fi fx index live = ok (count, out)) :
    ∃ defs, opt.cfg.def_sites f = ok defs ∧ FunctionRows Clears f out ∧
      (CheckStable fi fx index live defs → CheckedFunction out fi fx index live defs) := by
  unfold opt.escape.sanitize_function_flags at run
  obtain ⟨defs, defined, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  refine ⟨defs, defined, ?_⟩
  unfold opt.escape.sanitize_function_flags_loop0 at loopRun
  let checked (cur : ssa.SsaFunction) (n : Usize) :=
    ∀ b : Usize, b < n → CheckedBlock cur fi fx index live defs b
  refine loop_partial _ (fun (cur, _, b) => FunctionRows Clears f cur ∧
      (CheckStable fi fx index live defs → checked cur b))
    (fun (id, modAtom, funAtom, arity, conv, params, results, blocks, types, _) =>
      let cur : ssa.SsaFunction := ⟨id, modAtom, funAtom, arity, conv, params, results, blocks, types⟩
      FunctionRows Clears f cur ∧ (CheckStable fi fx index live defs → CheckedFunction cur fi fx index live defs))
    ?_ _ ⟨FunctionRows.refl (fun _ => ⟨rfl, id⟩) f, fun _ => by simp [checked]⟩ _ loopRun
  rintro ⟨cur, cleared, b⟩ ⟨rel, prior⟩
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _⟩ stop
    simp only [opt.escape.sanitize_function_flags_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i past
      cases Result.ok_injective stop
      refine ⟨rel, fun stable k i row instr atRow => ?_⟩
      have finish : cur.blocks.val.length ≤ b.val := by simpa using past
      have inside : k.val < cur.blocks.val.length := (List.getElem?_eq_some_iff.mp atRow).1
      exact prior stable k (by change k.val < b.val; omega) i row instr atRow
  · rintro ⟨_, _, j⟩ step
    simp only [opt.escape.sanitize_function_flags_loop0.body] at step
    split at step
    · obtain ⟨⟨revised, total⟩, block, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      obtain ⟨same, pass⟩ := sanitize_block block
      refine ⟨rel.trans (fun ⦃a b c⦄ => @Clears.trans a b c) same, fun stable k before => ?_⟩
      by_cases early : k < b
      · intro i
        exact stable _ _ same k i (prior stable k early i)
      · have bounds : ¬ k.val < b.val ∧ k.val < j.val := ⟨early, before⟩
        have atPoint : k = b := UScalar.eq_of_val_eq (by have := add1_ok _ _ inc; omega)
        exact atPoint ▸ pass stable
    · cases Result.ok_injective step

end BeamcProofs.Opt.Extracted.EscapeFlags

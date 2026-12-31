import BeamcProofs.Opt.Extracted.CanonCmpsScan
import BeamcProofs.Opt.Extracted.MergeBlocks

namespace BeamcProofs.Opt.Extracted.CanonCmps

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok)
open Specret (Blocks Functions Values open_row read_row)

def invertFact : witness.ValFact → witness.ValFact
  | .Atom id => if id = abi.ATOM_TRUE then .Atom abi.ATOM_FALSE
    else if id = abi.ATOM_FALSE then .Atom abi.ATOM_TRUE else .Any
  | .Boolean => .Boolean
  | _ => .Any

structure BranchEdit (fi b : Usize) (uses : alloc.vec.Vec U32)
    (before after : Blocks) (facts next : opt.facts.Facts) (n m : U32) where
  original : ssa.SsaBlock
  atOriginal : before.val[b.val]? = some original
  cond : ssa.ValId
  yes : ssa.BlockId
  no : ssa.BlockId
  yesArgs : Values
  noArgs : Values
  branch : original.term = .Branch cond yes yesArgs no noArgs
  uniqueUse : uses.val[cond.val]? = some 1#u32
  scanned : Blocks
  comparisons : Scan b cond before scanned true
  selected : ssa.SsaBlock
  atSelected : scanned.val[b.val]? = some selected
  swap : after = scanned.set b { selected with term := .Branch cond no noArgs yes yesArgs }
  fact : witness.ValFact
  originalFact : opt.facts.Facts.val facts fi cond = ok fact
  factRow : alloc.vec.Vec witness.ValFact
  atFactRow : facts.vals.val[fi.val]? = some factRow
  setFact : next = { facts with vals := facts.vals.set fi (factRow.set (UScalar.cast .Usize cond) (invertFact fact)) }
  increment : n + 1#u32 = ok m

inductive BlockEdit (fi b : Usize) (uses : alloc.vec.Vec U32) :
    Blocks → Blocks → opt.facts.Facts → opt.facts.Facts → U32 → U32 → Prop where
  | keep (rows facts n) : BlockEdit fi b uses rows rows facts facts n n
  | change {rows result facts next n m} :
      BranchEdit fi b uses rows result facts next n m → BlockEdit fi b uses rows result facts next n m

private theorem change_pair {row : ssa.SsaBlock} {put : ssa.SsaBlock → Blocks}
    {cond : ssa.ValId} {yes no : ssa.BlockId} {yesArgs noArgs : Values}
    {fact : witness.ValFact} {rows : Blocks} {known : witness.ValFact}
    (run : (match fact with
      | .Any => ok (put { row with term := .Branch cond no noArgs yes yesArgs }, witness.ValFact.Any)
      | .SmallInt _ _ => ok (put { row with term := .Branch cond no noArgs yes yesArgs }, witness.ValFact.Any)
      | .Atom id => if id = abi.ATOM_TRUE then
          ok (put { row with term := .Branch cond no noArgs yes yesArgs }, witness.ValFact.Atom abi.ATOM_FALSE)
        else if id = abi.ATOM_FALSE then
          ok (put { row with term := .Branch cond no noArgs yes yesArgs }, witness.ValFact.Atom abi.ATOM_TRUE)
        else ok (put { row with term := .Branch cond no noArgs yes yesArgs }, witness.ValFact.Any)
      | .Boolean => ok (put { row with term := .Branch cond no noArgs yes yesArgs }, witness.ValFact.Boolean)
      | .Nil => ok (put { row with term := .Branch cond no noArgs yes yesArgs }, witness.ValFact.Any)
      | .Tuple _ => ok (put { row with term := .Branch cond no noArgs yes yesArgs }, witness.ValFact.Any)
      | .Float => ok (put { row with term := .Branch cond no noArgs yes yesArgs }, witness.ValFact.Any)) =
      ok (rows, known)) :
    rows = put { row with term := .Branch cond no noArgs yes yesArgs } ∧ known = invertFact fact := by
  cases fact
  all_goals try solve | exact ⟨(Prod.mk.inj (Result.ok_injective run)).1.symm, (Prod.mk.inj (Result.ok_injective run)).2.symm⟩
  case Atom id =>
    by_cases t : id = abi.ATOM_TRUE
    · simp only [t, ite_true] at run
      have e := Prod.mk.inj (Result.ok_injective run)
      exact ⟨e.1.symm, by simp [invertFact, t, ← e.2]⟩
    · simp only [t, ite_false] at run
      simp only [invertFact, t, ite_false]
      by_cases f : id = abi.ATOM_FALSE <;> simp only [f, ite_true, ite_false] at run
      all_goals
        have e := Prod.mk.inj (Result.ok_injective run)
        exact ⟨e.1.symm, by rw [← e.2]; simp only [f, ite_true, ite_false]⟩

private theorem block_edit {fi b nb j : Usize} {uses : alloc.vec.Vec U32}
    {facts next : opt.facts.Facts} {rows result : Blocks} {n m : U32}
    (run : opt.fold.canon_cmps_loop0.body fi uses nb facts rows n b = ok (.cont (next, result, m, j))) :
    j.val = b.val + 1 ∧ BlockEdit fi b uses rows result facts next n m := by
  simp only [opt.fold.canon_cmps_loop0.body] at run
  split at run
  · obtain ⟨row, read, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [MergeBlocks.clone_term, bind_ok] at run
    generalize termEq : row.term = term at run
    cases term
    all_goals try solve |
      obtain ⟨_, advance, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      exact ⟨add1_ok _ _ advance, .keep _ _ _⟩
    case Branch cond yes ys no ns =>
      simp only [lift, bind_ok] at run
      split at run
      · obtain ⟨usesCount, readCount, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · rename_i one
          obtain ⟨⟨scanned, hit⟩, scannedBy, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨updated, changed, newCount⟩, commit, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, advance, run⟩ := (bind_eq_ok _ _ _).mp run
          cases Result.ok_injective run
          refine ⟨add1_ok _ _ advance, ?_⟩
          have comparisons := scan scannedBy
          cases hit with
          | false =>
            have same := comparisons.no_hit
            rw [same] at commit
            cases Result.ok_injective commit
            exact .keep _ _ _
          | true =>
            obtain ⟨⟨selected, put⟩, opened, commit⟩ := (bind_eq_ok _ _ _).mp commit
            obtain ⟨atRow, rfl⟩ := open_row opened
            obtain ⟨fact, known, commit⟩ := (bind_eq_ok _ _ _).mp commit
            obtain ⟨⟨swapped, nf⟩, flipped, commit⟩ := (bind_eq_ok _ _ _).mp commit
            obtain ⟨⟨values, putFacts⟩, factRow, commit⟩ := (bind_eq_ok _ _ _).mp commit
            obtain ⟨atFacts, rfl⟩ := open_row factRow
            obtain ⟨⟨_, putOne⟩, slot, commit⟩ := (bind_eq_ok _ _ _).mp commit
            obtain ⟨_, rfl⟩ := open_row slot
            obtain ⟨_, added, commit⟩ := (bind_eq_ok _ _ _).mp commit
            cases Result.ok_injective commit
            obtain ⟨swap, factsEq⟩ := change_pair flipped
            refine .change ⟨row, read_row read, cond, yes, no, ys, ns, termEq, ?_, scanned,
              comparisons, selected, atRow, swap, fact, known, values, atFacts, ?_, added⟩
            · simpa only [BeamcProofs.Ssa.cast_usize, one] using read_row readCount
            · rw [factsEq]
        · obtain ⟨_, advance, run⟩ := (bind_eq_ok _ _ _).mp run
          cases Result.ok_injective run
          exact ⟨add1_ok _ _ advance, .keep _ _ _⟩
      · obtain ⟨_, advance, run⟩ := (bind_eq_ok _ _ _).mp run
        cases Result.ok_injective run
        exact ⟨add1_ok _ _ advance, .keep _ _ _⟩
  · cases Result.ok_injective run

inductive History (fi : Usize) (uses : alloc.vec.Vec U32) (initial : Blocks)
    (facts : opt.facts.Facts) : Nat → Blocks → opt.facts.Facts → U32 → Prop where
  | start : History fi uses initial facts 0 initial facts 0#u32
  | append {i : Usize} {rows after : Blocks} {known next : opt.facts.Facts} {n m : U32} :
      History fi uses initial facts i.val rows known n →
      BlockEdit fi i uses rows after known next n m →
      History fi uses initial facts (i.val + 1) after next m

private theorem scan_blocks {fi : Usize} {uses : alloc.vec.Vec U32}
    {facts next : opt.facts.Facts} {rows after : Blocks} {count : U32}
    (run : opt.fold.canon_cmps_loop0 fi facts uses rows 0#u32 rows.len 0#usize = ok (next, after, count)) :
    History fi uses rows facts rows.val.length after next count := by
  unfold opt.fold.canon_cmps_loop0 at run
  refine loop_partial _ (fun (facts', current, n, i) => i.val ≤ rows.val.length ∧
      History fi uses rows facts i.val current facts' n)
    (fun (facts', current, n) => History fi uses rows facts rows.val.length current facts' n)
    ?_ _ ⟨Nat.zero_le _, .start⟩ _ run
  rintro ⟨known, current, n, i⟩ ⟨bounded, prior⟩
  constructor
  · rintro ⟨updated, final, m⟩ stop
    simp only [opt.fold.canon_cmps_loop0.body] at stop
    split at stop
    · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      simp only [MergeBlocks.clone_term, bind_ok] at stop
      split at stop
      all_goals try solve |
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        cases Result.ok_injective stop
      simp only [lift, bind_ok] at stop
      split at stop
      · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        split at stop
        · obtain ⟨⟨_, _⟩, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
          obtain ⟨⟨_, _, _⟩, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
          obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
          cases Result.ok_injective stop
        · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
          cases Result.ok_injective stop
      · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        cases Result.ok_injective stop
    · rename_i complete
      cases Result.ok_injective stop
      have index : i.val = rows.val.length := le_antisymm bounded (by simpa using complete)
      exact index ▸ prior
  · rintro ⟨updated, final, m, j⟩ step
    have inside : i.val < rows.val.length := by
      by_contra outside
      have notLt : ¬ i < rows.len := by simpa using outside
      simp [opt.fold.canon_cmps_loop0.body, notLt] at step
    obtain ⟨advanced, edited⟩ := block_edit step
    refine ⟨by omega, ?_⟩
    rw [advanced]
    exact .append prior edited

structure Rewrite (fi : Usize) (p q : ssa.SsaProgram) (facts next : opt.facts.Facts) (count : U32) where
  source : ssa.SsaFunction
  sourceAt : p.functions.val[fi.val]? = some source
  uses : alloc.vec.Vec U32
  counted : opt.cfg.use_counts source = ok uses
  blocks : Blocks
  history : History fi uses source.blocks facts source.blocks.val.length blocks next count
  install : q = { p with functions := p.functions.set fi { source with blocks } }

theorem production {fi : Usize} {p q : ssa.SsaProgram}
    {facts next : opt.facts.Facts} {count : U32}
    (run : opt.fold.canon_cmps p fi facts = ok (count, q, next)) :
    Nonempty (Rewrite fi p q facts next count) := by
  unfold opt.fold.canon_cmps at run
  obtain ⟨f, atF, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨uses, counted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨source, put⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨atSource, rfl⟩ := open_row opened
  have same := Option.some.inj ((read_row atF).symm.trans atSource)
  rw [same] at counted
  obtain ⟨⟨_, rows, _⟩, scan, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact ⟨⟨source, atSource, uses, counted, rows, scan_blocks scan, rfl⟩⟩

end BeamcProofs.Opt.Extracted.CanonCmps

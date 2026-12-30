import BeamcProofs.Opt.Extracted.SroaProjection

namespace BeamcProofs.Opt.Extracted.SroaPhis

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Specret (Functions Blocks Values read_row open_row)
open MergeBlocks (clone_vals)

abbrev Definitions := alloc.vec.Vec opt.cfg.DefSite
abbrev Incoming := alloc.vec.Vec (U32 × U32)
abbrev IncomingTable := alloc.vec.Vec Incoming

/-- The successful scan selects a parameter in the original function.
The subsequent round allocates scalar parameters, replaces the incoming
arguments, drops the old projections, and applies the resulting substitution. -/
structure Round (fi : Usize) (p q : ssa.SsaProgram) (facts next : opt.facts.Facts) where
  source : ssa.SsaFunction
  sourceAt : p.functions.val[fi.val]? = some source
  defs : Definitions
  allEdges : IncomingTable
  define : opt.cfg.def_sites source = ok defs
  incoming : opt.rewrite.in_edges source = ok allEdges
  block : Usize
  position : Usize
  arity : U32
  select : opt.sroa.sroa_phis_loop0_loop0 source defs allEdges none 1#usize = ok (some (block, position, arity))
  originalBlock : ssa.SsaBlock
  atBlock : source.blocks.val[block.val]? = some originalBlock
  tuple : ssa.ValId
  atParameter : originalBlock.params.val[position.val]? = some tuple
  grownFunctions : Functions
  fresh : Values
  allocate : opt.sroa.sroa_phis_loop0_loop1 p.functions fi facts arity
    (alloc.vec.Vec.with_capacity ssa.ValId (UScalar.cast .Usize arity)) 0#u32 =
      ok (grownFunctions, next, fresh)
  grown : ssa.SsaFunction
  grownAt : grownFunctions.val[fi.val]? = some grown
  grownDefs : Definitions
  defineGrown : opt.cfg.def_sites grown = ok grownDefs
  grownBlock : ssa.SsaBlock
  atGrownBlock : grown.blocks.val[block.val]? = some grownBlock
  capacity : Usize
  capacityChecked : grownBlock.params.len + UScalar.cast .Usize arity = ok capacity
  parameters : Values
  replaceParameters : opt.sroa.sroa_phis_loop0_loop2 position fresh grownBlock.params
    (alloc.vec.Vec.with_capacity ssa.ValId capacity)
      0#usize = ok parameters
  predecessors : Incoming
  selectPredecessors : opt.sroa.edges_into
    { grown with blocks := grown.blocks.set block { grownBlock with params := parameters } } block = ok predecessors
  edgesRewritten : ssa.SsaFunction
  spliceEdges : opt.sroa.sroa_phis_loop0_loop3 position
    { grown with blocks := grown.blocks.set block { grownBlock with params := parameters } } grownDefs predecessors
    0#usize = ok edgesRewritten
  identity : Values
  makeIdentity : opt.rewrite.identity_subst edgesRewritten.val_types.len = ok identity
  rows : Blocks
  substitutions : Values
  dropReads : opt.sroa.sroa_phis_loop0_loop4 tuple fresh edgesRewritten.blocks identity 0#usize =
    ok (rows, substitutions)
  result : ssa.SsaFunction
  resolved : Slice ssa.ValId
  substitute : opt.rewrite.apply_subst { edgesRewritten with blocks := rows } substitutions.deref_mut.1 =
    ok (result, resolved)
  install : q = { p with functions := grownFunctions.set fi result }

private theorem selected_round {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    {count nextCount : U32} {guard nextGuard : I32}
    (run : opt.sroa.sroa_phis_loop0.body fi p facts count guard true =
      ok (.cont (q, next, nextCount, nextGuard, true))) :
    Nonempty (Round fi p q facts next) ∧ count + 1#u32 = ok nextCount ∧ guard + 1#i32 = ok nextGuard := by
  unfold opt.sroa.sroa_phis_loop0.body at run
  simp only [ite_true] at run
  split at run
  next =>
    obtain ⟨g, advanceGuard, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨f, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨defs, defined, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨edges, incoming, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨found, select, run⟩ := (bind_eq_ok _ _ _).mp run
    cases found with
    | none => cases Result.ok_injective run
    | some candidate =>
      rcases candidate with ⟨b, k, arity⟩
      obtain ⟨sf, readAgain, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [read] at readAgain
      cases Result.ok_injective readAgain
      obtain ⟨old, oldAt, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨pv, paramAt, run⟩ := (bind_eq_ok _ _ _).mp run
      simp only [lift, bind_ok] at run
      obtain ⟨⟨v, fx, np⟩, allocate, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨f1, put⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨grownAt, rfl⟩ := open_row opened
      obtain ⟨defs1, defined1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨old1, oldAt1, run⟩ := (bind_eq_ok _ _ _).mp run
      simp only [clone_vals, bind_ok] at run
      obtain ⟨size, sized, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨ps, params, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨old2, putBlock⟩, openedBlock, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨position, rfl⟩ := open_row openedBlock
      rw [read_row oldAt1] at position
      cases Option.some.inj position
      obtain ⟨es, predecessors, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨f2, splice, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨identity, made, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨v2, subst⟩, drop, run⟩ := (bind_eq_ok _ _ _).mp run
      change (do
        let (f3, _) ← opt.rewrite.apply_subst { f2 with blocks := v2 } subst.deref_mut.1
        let n1 ← count + 1#u32
        ok (cont ({ p with functions := v.set fi f3 }, fx, n1, g, true))) = _ at run
      obtain ⟨⟨f3, resolved⟩, applied, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨n, increment, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      exact ⟨⟨⟨f, read_row read, defs, edges, defined, incoming, b, k, arity, select,
        old, read_row oldAt, pv, read_row paramAt, v, np, allocate, f1, grownAt, defs1, defined1,
        old1, read_row oldAt1, size, sized, ps, params, es, predecessors, f2, splice, identity, made, v2, subst,
        drop, f3, resolved, applied, rfl⟩⟩, increment, advanceGuard⟩
  next => cases Result.ok_injective run

/-- Successful changing iterations, in production order. The final scan can
terminate without adding an iteration. -/
inductive History (fi : Usize) (p : ssa.SsaProgram) (facts : opt.facts.Facts) :
    ssa.SsaProgram → opt.facts.Facts → U32 → Prop where
  | start : History fi p facts p facts 0#u32
  | append {q r f g n m} :
      History fi p facts q f n → Round fi q r f g → n + 1#u32 = ok m →
      History fi p facts r g m

theorem production {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.sroa.sroa_phis p fi facts = ok (count, q, next)) : History fi p facts q next count := by
  unfold opt.sroa.sroa_phis opt.sroa.sroa_phis_loop0 at run
  refine loop_partial _ (fun (current, known, n, _, _) => History fi p facts current known n)
    (fun (n, current, known) => History fi p facts current known n) ?_ _ (.start : History fi p facts p facts 0#u32) _ run
  rintro ⟨current, known, n, guard, progress⟩ prior
  constructor
  · rintro ⟨m, result, finalFacts⟩ stop
    change opt.sroa.sroa_phis_loop0.body fi current known n guard progress =
      ok (.done (m, result, finalFacts)) at stop
    unfold opt.sroa.sroa_phis_loop0.body at stop
    split at stop
    · split at stop
      · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨candidate, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        cases candidate with
        | none => cases Result.ok_injective stop
        | some row => rcases row with ⟨_, _, _⟩; simp [bind_eq_ok] at stop
      · cases Result.ok_injective stop
        exact prior
    · cases Result.ok_injective stop
      exact prior
  · rintro ⟨result, finalFacts, m, afterGuard, again⟩ advance
    change opt.sroa.sroa_phis_loop0.body fi current known n guard progress =
      ok (.cont (result, finalFacts, m, afterGuard, again)) at advance
    cases progress with
    | false => simp [opt.sroa.sroa_phis_loop0.body] at advance
    | true =>
      cases again with
      | true =>
        obtain ⟨⟨round⟩, increment, _⟩ := selected_round advance
        exact .append prior round increment
      | false =>
        unfold opt.sroa.sroa_phis_loop0.body at advance
        simp only [ite_true] at advance
        split at advance
        · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
          obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
          obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
          obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
          obtain ⟨candidate, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
          cases candidate with
          | none => cases Result.ok_injective advance; exact prior
          | some row => rcases row with ⟨_, _, _⟩; simp [bind_eq_ok] at advance
        · cases Result.ok_injective advance

end BeamcProofs.Opt.Extracted.SroaPhis

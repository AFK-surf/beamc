import BeamcProofs.Opt.Extracted.UnboxScalarSequence

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Specret (Functions Blocks Values read_row open_row written_row)

abbrev Definitions := alloc.vec.Vec opt.cfg.DefSite
abbrev Incoming := alloc.vec.Vec (alloc.vec.Vec (U32 × U32))
abbrev Kinds := alloc.vec.Vec opt.unbox.Kind

/-- The actual setup of the integer pass. The accepted set is the result of
the production pruning loop on the classified values and incoming edges. -/
structure IntAnalysis (p : ssa.SsaProgram) (fi : Usize) (facts : opt.facts.Facts) where
  original : ssa.SsaFunction
  originalAt : p.functions.val[fi.val]? = some original
  defs : Definitions
  edges : Incoming
  graph : opt.cfg.Cfg
  initialKinds : Kinds
  kinds : Kinds
  empty : opt.util.BitSet
  seeds : opt.util.BitSet
  pastSeeds : Usize
  live : opt.util.BitSet
  interesting : Bool
  definitionSites : opt.cfg.def_sites original = ok defs
  incomingEdges : opt.rewrite.in_edges original = ok edges
  buildGraph : opt.cfg.build original = ok graph
  allocateKinds : alloc.vec.Vec.resize opt.unbox.Kind.Insts.CoreCloneClone
    (alloc.vec.Vec.new opt.unbox.Kind) original.val_types.len .No = ok initialKinds
  classify : opt.unbox.unbox_ints_loop0 fi facts original.val_types.len defs edges graph
    initialKinds original 0#usize = ok kinds
  allocateLive : opt.util.BitSet.new original.val_types.len = ok empty
  seed : opt.unbox.unbox_ints_loop1 original.val_types.len kinds empty 0#usize = ok (seeds, pastSeeds)
  close : opt.unbox.unbox_ints_loop2 p.functions fi original.val_types.len defs edges kinds
    seeds pastSeeds true = ok live
  test : opt.unbox.unbox_ints_loop3 original.val_types.len kinds live 0#usize false = ok interesting

structure IntRewrite (p out : ssa.SsaProgram) (fi : Usize) (facts updated : opt.facts.Facts)
    (count : U32) where
  analysis : IntAnalysis p fi facts
  chosen : analysis.interesting = true
  initialShadow : Values
  shadow : Values
  functions : Functions
  grown : ssa.SsaFunction
  grownAt : functions.val[fi.val]? = some grown
  rewritten : Blocks
  initialMasks : Unbox.Masks
  masks : Unbox.Masks
  remapped : Blocks
  allocateShadow : alloc.vec.Vec.resize ssa.ValId.Insts.CoreCloneClone (alloc.vec.Vec.new ssa.ValId)
    analysis.original.val_types.len core.num.U32.MAX = ok initialShadow
  shadows : opt.unbox.unbox_ints_loop4 p.functions fi facts analysis.original.val_types.len
    analysis.kinds analysis.live 0#usize initialShadow = ok (functions, updated, shadow)
  rewrite : opt.unbox.unbox_ints_loop5 analysis.original.val_types.len analysis.kinds analysis.live
    shadow grown.blocks 0#u32 grown.blocks.len 0#usize = ok (rewritten, count)
  allocateMasks : opt.unbox.unbox_ints_loop6 analysis.edges grown.id grown.mod_atom grown.fun_atom
    grown.arity grown.conv grown.param_types grown.ret_types rewritten grown.val_types
    grown.blocks.len 0#usize (alloc.vec.Vec.with_capacity (alloc.vec.Vec Bool) grown.blocks.len) =
      ok initialMasks
  markMasks : opt.unbox.unbox_ints_loop7 analysis.original.val_types.len analysis.defs
    analysis.kinds analysis.live 0#usize initialMasks = ok masks
  remap : opt.unbox.unbox_ints_loop8 shadow rewritten grown.blocks.len 0#usize masks = ok remapped
  install : out = { p with functions := functions.set fi { grown with blocks := remapped } }

theorem integer_production {p out : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts}
    {count : U32} (run : opt.unbox.unbox_ints p fi facts = ok (count, out, updated)) :
    (count = 0#u32 ∧ out = p ∧ updated = facts) ∨ Nonempty (IntRewrite p out fi facts updated count) := by
  unfold opt.unbox.unbox_ints at run
  obtain ⟨original, originalRead, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨defs, defined, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨edges, incoming, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨graph, built, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨initialKinds, kindsAllocated, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨kinds, classified, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨empty, liveAllocated, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨seeds, pastSeeds⟩, seeded, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨live, closed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨interesting, tested, run⟩ := (bind_eq_ok _ _ _).mp run
  cases interesting
  · simp only [Bool.false_eq_true, ↓reduceIte] at run
    cases Result.ok_injective run
    exact .inl ⟨rfl, rfl, rfl⟩
  · simp only [↓reduceIte] at run
    obtain ⟨_, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨functions, _, _⟩, shadowed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨grown, _⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨blocks, _⟩, rewritten, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨masks, masksAllocated, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨marked, masksMarked, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨remapped, edgesRemapped, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    let analysis : IntAnalysis p fi facts :=
      ⟨original, read_row originalRead, defs, edges, graph, initialKinds, kinds, empty, seeds,
        pastSeeds, live, true, defined, incoming, built, kindsAllocated, classified, liveAllocated,
        seeded, closed, tested⟩
    refine .inr ⟨⟨analysis, rfl, _, _, functions, grown, (open_row opened).1, blocks, masks,
      marked, remapped, allocated, shadowed, rewritten, masksAllocated, masksMarked, edgesRemapped, ?_⟩⟩
    rw [(open_row opened).2]

end BeamcProofs.Opt.Extracted.UnboxScalar

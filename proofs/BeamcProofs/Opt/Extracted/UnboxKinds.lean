import BeamcProofs.Opt.Extracted.UnboxProduction
import BeamcProofs.Opt.Nothrow.Worklist

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize)
open Specret (Blocks read_row open_row written_row)
open BeamcCore.Opt.NothrowProofs (resize_ok resize_new_val)

theorem kind_param_eq (kind : opt.unbox.FKind) :
    opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq kind .Param = ok (match kind with
      | .Param => true
      | _ => false) := by
  cases kind <;> simp [opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq, opt.unbox.FKind.read_discriminant]

private theorem type_term_eq (type : ssa.ValType) :
    ssa.ValType.Insts.CoreCmpPartialEqValType.eq type .Term = ok (match type with
      | .Term => true
      | _ => false) := by
  cases type <;> simp [ssa.ValType.Insts.CoreCmpPartialEqValType.eq, ssa.ValType.read_discriminant]

inductive InstructionOrigin (lits : Slice ssa.LitNode) :
    ssa.SsaInstr → opt.unbox.FKind → Prop where
  | no (instruction) : InstructionOrigin lits instruction .No
  | box {dsts args raw} : dsts.len = 1#usize → args.len = 1#usize →
      args.val[0]? = some raw → InstructionOrigin lits (.Prim dsts .FloatBox args none) (.Box raw)
  | bits (dst : ssa.ValId) (bits : U64) : InstructionOrigin lits (.ConstFloatBits dst bits) (.Lit bits)
  | literal {dst literalId bits} :
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice ssa.LitNode) lits
        (UScalar.cast .Usize literalId) = ok (some (.FloatBits bits)) →
      InstructionOrigin lits (.ConstLiteral dst literalId) (.Lit bits)

inductive KindOrigin (blocks : Blocks) (types : alloc.vec.Vec ssa.ValType)
    (lits : Slice ssa.LitNode) (defs : alloc.vec.Vec opt.cfg.DefSite)
    (edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))) (graph : opt.cfg.Cfg)
    (value : Nat) : opt.unbox.FKind → Prop where
  | no : KindOrigin blocks types lits defs edges graph value .No
  | instruction {block position row instruction classified} :
      types.val[value]? = some .Term → defs.val[value]? = some (.Instr block position) →
      blocks.val[block.val]? = some row → row.instrs.val[position.val]? = some instruction →
      InstructionOrigin lits instruction classified → KindOrigin blocks types lits defs edges graph value classified
  | parameter {block position incoming} :
      types.val[value]? = some .Term → defs.val[value]? = some (.Param block position) →
      block ≠ 0#u32 → opt.cfg.Cfg.reachable graph (UScalar.cast .Usize block) = ok true →
      edges.val[block.val]? = some incoming → alloc.vec.Vec.is_empty incoming = ok false →
      KindOrigin blocks types lits defs edges graph value .Param

set_option maxHeartbeats 1400000 in
private theorem classification_step {blocks : Blocks} {types : alloc.vec.Vec ssa.ValType} {lits : Slice ssa.LitNode}
    {n i j : Usize} {defs : alloc.vec.Vec opt.cfg.DefSite} {edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))}
    {graph : opt.cfg.Cfg} {before after : Kinds}
    (run : opt.unbox.float_kinds_loop0.body blocks types lits n defs edges graph before i = ok (.cont (after, j))) :
    (∀ k kind, before.val[k]? = some kind → KindOrigin blocks types lits defs edges graph k kind) →
    ∀ k kind, after.val[k]? = some kind → KindOrigin blocks types lits defs edges graph k kind := by
  intro prior
  simp (config := { maxSteps := 80000 }) only [opt.unbox.float_kinds_loop0.body, lift, bind_ok] at run
  by_cases inside : i < n
  · rw [ite_eq_left inside] at run
    obtain ⟨type, typed, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [type_term_eq, bind_ok] at run
    obtain ⟨_, updated, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    cases type <;> simp only [Bool.false_eq_true, ↓reduceIte] at updated
    all_goals try solve | cases Result.ok_injective updated; exact prior
    have termType := read_row typed
    obtain ⟨definition, readDef, updated⟩ := (bind_eq_ok _ _ _).mp updated
    obtain ⟨classified, selected, updated⟩ := (bind_eq_ok _ _ _).mp updated
    obtain ⟨⟨_, _⟩, opened, updated⟩ := (bind_eq_ok _ _ _).mp updated
    cases Result.ok_injective updated
    have origin : KindOrigin blocks types lits defs edges graph i.val classified := by
      cases definition with
      | Undef | Multi => cases Result.ok_injective selected; exact .no
      | Param block position =>
        change (if (block != 0#u32) = true then _ else _) = _ at selected
        by_cases entry : block = 0#u32
        · simp [entry] at selected
          cases selected
          exact .no
        · rw [ite_eq_left (by simpa using entry : (block != 0#u32) = true)] at selected
          obtain ⟨reachable, reach, selected⟩ := (bind_eq_ok _ _ _).mp selected
          cases reachable <;> simp only [Bool.false_eq_true, ↓reduceIte] at selected
          · cases Result.ok_injective selected
            exact .no
          obtain ⟨incoming, read, selected⟩ := (bind_eq_ok _ _ _).mp selected
          obtain ⟨empty, checked, selected⟩ := (bind_eq_ok _ _ _).mp selected
          cases empty <;> simp only [Bool.false_eq_true, ↓reduceIte] at selected
          · cases Result.ok_injective selected
            exact .parameter termType (read_row readDef) entry reach (by simpa only [cast_usize] using read_row read) checked
          · cases Result.ok_injective selected
            exact .no
      | Instr block position =>
        obtain ⟨row, atBlock, selected⟩ := (bind_eq_ok _ _ _).mp selected
        obtain ⟨instruction, atInstr, selected⟩ := (bind_eq_ok _ _ _).mp selected
        apply KindOrigin.instruction termType (read_row readDef)
          (by simpa only [cast_usize] using read_row atBlock) (by simpa only [cast_usize] using read_row atInstr)
        cases instruction
        all_goals try solve | cases Result.ok_injective selected; exact .no _
        · cases Result.ok_injective selected
          exact .bits _ _
        · obtain ⟨literal, read, selected⟩ := (bind_eq_ok _ _ _).mp selected
          cases literal with
          | none => cases Result.ok_injective selected; exact .no _
          | some node =>
            cases node
            all_goals try solve | cases Result.ok_injective selected; exact .no _
            cases Result.ok_injective selected
            exact .literal read
        · rename_i dsts op args exit
          cases op
          all_goals try solve | cases Result.ok_injective selected; exact .no _
          cases exit with
          | some _ => cases Result.ok_injective selected; exact .no _
          | none =>
            change (if args.len = 1#usize then _ else _) = _ at selected
            by_cases unary : args.len = 1#usize
            · rw [ite_eq_left unary] at selected
              by_cases one : dsts.len = 1#usize
              · rw [ite_eq_left one] at selected
                obtain ⟨raw, read, selected⟩ := (bind_eq_ok _ _ _).mp selected
                cases Result.ok_injective selected
                exact .box one unary (read_row read)
              · rw [ite_eq_right one] at selected
                cases Result.ok_injective selected
                exact .no _
            · rw [ite_eq_right unary] at selected
              cases Result.ok_injective selected
              exact .no _
    intro k kind atKind
    by_cases here : k = i.val
    · subst k
      cases Option.some.inj ((written_row opened).symm.trans atKind)
      exact origin
    · obtain ⟨_, rfl⟩ := open_row opened
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm here)] at atKind
      exact prior _ _ atKind
  · rw [ite_eq_right inside] at run
    cases Result.ok_injective run

private theorem classify {blocks : Blocks} {types : alloc.vec.Vec ssa.ValType} {lits : Slice ssa.LitNode}
    {n : Usize} {defs : alloc.vec.Vec opt.cfg.DefSite} {edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))}
    {graph : opt.cfg.Cfg} {before kinds : Kinds}
    (initial : before.val = List.replicate n.val opt.unbox.FKind.No)
    (run : opt.unbox.float_kinds_loop0 blocks types lits n defs edges graph before 0#usize = ok kinds) :
    ∀ k kind, kinds.val[k]? = some kind → KindOrigin blocks types lits defs edges graph k kind := by
  let valid (table : Kinds) := ∀ k kind, table.val[k]? = some kind → KindOrigin blocks types lits defs edges graph k kind
  have base : valid before := by
    intro k kind atKind
    rw [initial, List.getElem?_replicate] at atKind
    split at atKind
    · cases Option.some.inj atKind
      exact .no
    · cases atKind
  unfold opt.unbox.float_kinds_loop0 at run
  refine loop_partial _ (fun (table, _) => valid table) valid ?_ _ base _ run
  rintro ⟨table, i⟩ prior
  constructor
  · intro out stop
    simp only [opt.unbox.float_kinds_loop0.body, lift, bind_ok] at stop
    by_cases inside : i < n
    · rw [ite_eq_left inside] at stop
      simp [bind_eq_ok] at stop
    · rw [ite_eq_right inside] at stop
      cases Result.ok_injective stop
      exact prior
  · rintro ⟨out, j⟩ step
    exact classification_step step prior

structure Classification (f : ssa.SsaFunction) (lits : Slice ssa.LitNode) (kinds : Kinds)
    (cf : opt.util.BitSet) where
  defs : alloc.vec.Vec opt.cfg.DefSite
  defined : opt.cfg.def_sites f = ok defs
  edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))
  incoming : opt.rewrite.in_edges f = ok edges
  graph : opt.cfg.Cfg
  built : opt.cfg.build f = ok graph
  origin : ∀ k kind, kinds.val[k]? = some kind → KindOrigin f.blocks f.val_types lits defs edges graph k kind
  blank : opt.util.BitSet
  blankSet : opt.util.BitSet.new f.val_types.len = ok blank
  seeded : opt.util.BitSet
  index : Usize
  seeding : opt.unbox.float_kinds_loop1 f.val_types.len kinds 0#usize blank = ok (index, seeded)
  pruning : opt.unbox.float_kinds_loop2 f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types f.blocks
    f.val_types f.val_types.len defs edges kinds index seeded true = ok cf

theorem production_kinds {f : ssa.SsaFunction} {lits : Slice ssa.LitNode} {kinds : Kinds} {cf : opt.util.BitSet}
    (run : opt.unbox.float_kinds f lits = ok (kinds, cf)) : Nonempty (Classification f lits kinds cf) := by
  simp only [opt.unbox.float_kinds] at run
  obtain ⟨defs, defined, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨edges, incoming, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨graph, built, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨initial, initialized, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, table, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨blank, blankSet, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨index, seeded⟩, seeding, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, pruning, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  obtain ⟨initial', initialized', contents⟩ := resize_ok opt.unbox.FKind.Insts.CoreCloneClone
    (alloc.vec.Vec.new opt.unbox.FKind) f.val_types.len .No rfl
  have same := Result.ok_injective (initialized.symm.trans initialized')
  subst initial'
  rw [resize_new_val] at contents
  exact ⟨⟨defs, defined, edges, incoming, graph, built, classify contents table, blank, blankSet, seeded,
    index, seeding, pruning⟩⟩

end BeamcProofs.Opt.Extracted.Unbox

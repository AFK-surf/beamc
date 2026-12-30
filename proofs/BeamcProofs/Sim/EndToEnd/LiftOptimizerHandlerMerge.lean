import Batteries.Tactic.OpenPrivate
import BeamcProofs.Opt.Extracted.MergeBlocksMotion
import BeamcProofs.Sim.EndToEnd.LiftOptimizerHandlerCompaction

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine
open BeamToSsa.LiftSsaExt
open BeamcProofs.Opt.Extracted
open MergeBlocksEntry MergeBlocksPreds
open BeamcProofs.Opt.FullPassSound.Gvn (RewrittenBlocks)
open BeamcProofs.Ssa (bind_eq_ok)

open BeamcProofs.Opt.Extracted.CoreToFullSsa (callEdge)
open private protected_call_exit linked_protected_call
  from BeamcProofs.Sim.EndToEnd.LiftOptimizerHandlerCompaction

private theorem substitute_protected_call {original ordinary rewritten : ssa.SsaInstr} {failure : ssa.BlockId}
    {aliases : Slice ssa.ValId} (protectedEdge : IsProtectedCall original ordinary failure)
    (substituted : opt.ir.instr_subst_uses original aliases = ok rewritten) :
    ∃ newOrdinary, IsProtectedCall rewritten newOrdinary failure ∧
      opt.ir.instr_subst_uses ordinary aliases = ok newOrdinary := by
  unfold IsProtectedCall at protectedEdge ⊢
  cases original <;> simp only [callEdge] at protectedEdge
  all_goals try contradiction
  case' Prim dst op args fail =>
    cases op <;> cases fail <;> simp only [Option.some.injEq, Prod.mk.injEq] at protectedEdge
    all_goals try contradiction
  all_goals
    first
    | obtain ⟨rfl, rfl⟩ := protectedEdge
    | rename_i fail
      cases fail <;> simp only [Option.some.injEq, Prod.mk.injEq] at protectedEdge
      all_goals try contradiction
      obtain ⟨rfl, rfl⟩ := protectedEdge
  all_goals
    simp only [opt.ir.instr_subst_uses, lift, bind_ok, alloc.vec.Vec.deref_mut, bind_eq_ok] at substituted ⊢
    repeat' first
      | obtain ⟨_, read, substituted⟩ := substituted
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at substituted
        rw [bind_eq_ok] at substituted
    cases Result.ok_injective substituted
    exact ⟨_, rfl, by simp [bind_ok, *]⟩

private theorem subst_reader (aliases : Slice ssa.ValId) (kind : HandlerKind) (writes : alloc.vec.Vec ssa.ValId) :
    substInstr aliases (exceptionReader kind writes) = exceptionReader kind writes := by
  let empty := alloc.vec.Vec.new ssa.ValId
  obtain ⟨out, done⟩ := RewriteSubst.r_all_total empty.slice aliases
  have emptyOut : out = empty.slice := by
    rw [Slice.eq_iff]
    have nothing : empty.slice.val = [] := rfl
    simpa only [nothing, List.map_nil] using RewriteSubst.operand_rows done
  rw [emptyOut] at done
  dsimp only [empty] at done
  have spec := substInstr_spec aliases (exceptionReader kind writes)
  have unchanged : opt.ir.instr_subst_uses (exceptionReader kind writes) aliases =
      ok (exceptionReader kind writes) := by
    cases kind <;> simp [exceptionReader, opt.ir.instr_subst_uses, lift, bind_ok, alloc.vec.Vec.deref_mut, done]
  exact Result.ok_injective (spec.symm.trans unchanged)

private theorem subst_header_reader (aliases : Slice ssa.ValId) (cost : Option U32)
    (kind : HandlerKind) (writes : alloc.vec.Vec ssa.ValId) (tail : List ssa.SsaInstr) :
    (reductionHeader cost ++ exceptionReader kind writes :: tail).map (substInstr aliases) =
      reductionHeader cost ++ exceptionReader kind writes :: tail.map (substInstr aliases) := by
  have headerFixed (reds : U32) : substInstr aliases (.RedsCheck reds) = .RedsCheck reds :=
    Result.ok_injective ((substInstr_spec aliases _).symm.trans rfl)
  cases cost <;> simp [reductionHeader, headerFixed, subst_reader]

/-- Splitting a spliced row at a source instruction gives the actual
substituted instruction at its new offset. -/
private theorem spliced_instruction {source rewritten target : ssa.SsaFunction}
    {preds : alloc.vec.Vec U32} {chains : Nat → List Nat} {aliases : Slice ssa.ValId}
    (rows : RewrittenBlocks aliases source.blocks rewritten.blocks)
    (spliced : Spliced rewritten preds target.blocks chains)
    {row index : Nat} {site : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (atSite : source.blocks.val[row]? = some site) (atInstr : site.instrs.val[index]? = some instruction) :
    ∃ (newRow offset : Nat) (output : ssa.SsaBlock),
      target.blocks.val[newRow]? = some output ∧
      output.instrs.val[offset]? = some (substInstr aliases instruction) := by
  obtain ⟨updated, atUpdated, changed⟩ := rows.2 row site atSite
  have inside := (List.getElem?_eq_some_iff.mp atUpdated).1
  obtain ⟨newRow, member⟩ := spliced.cover row inside
  obtain ⟨output, atOutput⟩ : ∃ out, target.blocks.val[newRow]? = some out :=
    ⟨_, List.getElem?_eq_getElem (spliced.length ▸ (spliced.inside newRow row member).1)⟩
  have operandAt : (sourceInstrs rewritten row)[index]? = some (substInstr aliases instruction) := by
    simp [sourceInstrs, atUpdated, RewrittenInstructions.map_eq changed.code, List.getElem?_map, atInstr]
  refine ⟨newRow, chainOffset (rowWidth rewritten) (chains newRow) row + index, output, atOutput, ?_⟩
  unfold rowWidth
  rw [spliced.instrs newRow output atOutput,
    flatMap_at_offset (sourceInstrs rewritten) _ _ _ member (List.getElem?_eq_some_iff.mp operandAt).1]
  exact operandAt

private theorem side_target_member {site : ssa.SsaBlock} {index : Nat} {original : ssa.SsaInstr}
    {failure : ssa.BlockId} (atInstr : site.instrs.val[index]? = some original)
    (edge : Ssa.edgeOf original = some failure) :
    failure.val ∈ exitTargets site := by
  apply List.mem_filterMap.mpr
  exact ⟨original, List.mem_of_getElem? atInstr, by simp [← edgeOf_sideExit, edge]⟩

private theorem kept_row_prefix {source rewritten target : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    {chains : Nat → List Nat} {aliases : Slice ssa.ValId}
    (after : Spliced rewritten preds target.blocks chains)
    (rewrite : RewrittenBlocks aliases source.blocks rewritten.blocks)
    {row : Nat} {site : ssa.SsaBlock} (atSite : source.blocks.val[row]? = some site)
    (kept : absorbed chains row = false) :
    ∃ updated rest,
      target.blocks.val[row]? = some updated ∧ chains row = row :: rest ∧ updated.params = site.params ∧
      updated.instrs.val = site.instrs.val.map (substInstr aliases) ++ rest.flatMap (sourceInstrs rewritten) := by
  have inside := (List.getElem?_eq_some_iff.mp atSite).1
  rw [← rewrite.1, ← after.length] at inside
  obtain ⟨updated, atUpdated⟩ : ∃ b, target.blocks.val[row]? = some b :=
    ⟨_, List.getElem?_eq_getElem inside⟩
  rcases after.shape row updated atUpdated with ⟨empty, _⟩ |
      ⟨rest, _, _, start, chain, _, _, _, atStart, params, _⟩
  · simp [absorbed, empty] at kept
  obtain ⟨rewrittenStart, atRewritten, same⟩ := rewrite.2 row site atSite
  cases Option.some.inj (atRewritten.symm.trans atStart)
  refine ⟨updated, rest, atUpdated, chain, params.trans same.params, ?_⟩
  rw [after.instrs row updated atUpdated, chain, List.flatMap_cons]
  simp [sourceInstrs, atRewritten, RewrittenInstructions.map_eq same.code]

/-- The source layouts recognized by the production handler decoder.
The TRY form has an empty jumping block. Its landing may have a reduction header. -/
inductive MergeHandlerLayout (f : ssa.SsaFunction) (failure : ssa.BlockId) (writes : alloc.vec.Vec ssa.ValId) :
    HandlerKind → Type where
  | directHandler {kind : HandlerKind} {block : ssa.SsaBlock} (cost : Option U32)
      (tail : List ssa.SsaInstr) (atBlock : f.blocks.val[failure.val]? = some block)
      (shape : block.instrs.val = reductionHeader cost ++ exceptionReader kind writes :: tail) :
      MergeHandlerLayout f failure writes kind
  | tryHandler {trampoline landing : ssa.SsaBlock} {next : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
      (cost : Option U32) (tail : List ssa.SsaInstr)
      (atTrampoline : f.blocks.val[failure.val]? = some trampoline)
      (empty : trampoline.instrs.val = [])
      (jump : trampoline.term = .Jump next args)
      (atLanding : f.blocks.val[next.val]? = some landing)
      (shape : landing.instrs.val = reductionHeader cost ++ exceptionReader .tryHandler writes :: tail) :
      MergeHandlerLayout f failure writes .tryHandler

/-- A successful handler lookup and the actual location of its reader. -/
structure HandlerReaderSite (f : ssa.SsaFunction) (failure : ssa.BlockId) (kind : HandlerKind)
    (writes : alloc.vec.Vec ssa.ValId) where
  row : ssa.BlockId
  block : ssa.SsaBlock
  header : Option U32
  tail : List ssa.SsaInstr
  atBlock : f.blocks.val[row.val]? = some block
  shape : block.instrs.val = reductionHeader header ++ exceptionReader kind writes :: tail
  ingress : row = failure ∨
    ∃ trampoline args, f.blocks.val[failure.val]? = some trampoline ∧
      trampoline.instrs.val = [] ∧ trampoline.term = .Jump row args
  decoded : ∀ base, exceptionTarget f base failure = some ⟨CoreToFullSsa.blockPc f base failure.val, kind⟩

private theorem direct_decoder {f : ssa.SsaFunction} {row : ssa.BlockId} {block : ssa.SsaBlock}
    {kind : HandlerKind} {writes : alloc.vec.Vec ssa.ValId} {cost : Option U32} {tail : List ssa.SsaInstr}
    (atBlock : f.blocks.val[row.val]? = some block)
    (shape : block.instrs.val = reductionHeader cost ++ exceptionReader kind writes :: tail) (base : Nat) :
    exceptionTarget f base row = some ⟨CoreToFullSsa.blockPc f base row.val, kind⟩ := by
  cases kind <;> cases cost <;>
    simp [exceptionTarget, handlerAt, atBlock, shape, reductionHeader, afterReductionHeader, List.dropWhile_cons, exceptionReader]

private theorem trampoline_decoder {f : ssa.SsaFunction} {failure next : ssa.BlockId}
    {trampoline landing : ssa.SsaBlock} {args writes : alloc.vec.Vec ssa.ValId}
    {cost : Option U32} {tail : List ssa.SsaInstr}
    (atTrampoline : f.blocks.val[failure.val]? = some trampoline) (empty : trampoline.instrs.val = [])
    (jump : trampoline.term = .Jump next args) (atLanding : f.blocks.val[next.val]? = some landing)
    (shape : landing.instrs.val = reductionHeader cost ++ exceptionReader .tryHandler writes :: tail)
    (base : Nat) : exceptionTarget f base failure = some ⟨CoreToFullSsa.blockPc f base failure.val, .tryHandler⟩ := by
  apply try_trampoline_target (dsts := writes) (rest := tail) atTrampoline _ jump atLanding
  · cases cost <;> simp [shape, reductionHeader, afterReductionHeader, List.dropWhile_cons, exceptionReader]
  · simp [empty, afterReductionHeader]

private def MergeHandlerLayout.reader {f : ssa.SsaFunction} {failure : ssa.BlockId} {kind : HandlerKind}
    {writes : alloc.vec.Vec ssa.ValId} (handler : MergeHandlerLayout f failure writes kind) :
    HandlerReaderSite f failure kind writes :=
  match handler with
  | .directHandler cost tail atBlock shape => ⟨failure, _, cost, tail, atBlock, shape, .inl rfl, direct_decoder atBlock shape⟩
  | .tryHandler cost tail atTrampoline empty jump atLanding shape =>
    ⟨_, _, cost, tail, atLanding, shape, .inr ⟨_, _, atTrampoline, empty, jump⟩,
      trampoline_decoder atTrampoline empty jump atLanding shape⟩

private theorem singleton_chain_term {f : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    {rows : alloc.vec.Vec ssa.SsaBlock} {chains : Nat → List Nat}
    {row : Nat} {src dst : ssa.SsaBlock} (spliced : Spliced f preds rows chains)
    (atSource : f.blocks.val[row]? = some src) (atTarget : rows.val[row]? = some dst)
    (singleton : chains row = [row]) :
    dst.term = src.term := by
  rcases spliced.shape row dst atTarget with ⟨empty, _⟩ |
    ⟨rest, last, tail, _, chain, lastOf, atLast, term, _⟩
  · rw [singleton] at empty
    contradiction
  have sameRest : rest = [] := (List.cons.inj (chain.symm.trans singleton)).2
  subst rest
  have sameLast : row = last := Option.some.inj lastOf
  subst last
  cases Option.some.inj (atLast.symm.trans atSource)
  exact term

private theorem jump_substitution {aliases : Slice ssa.ValId} {next : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} {out : ssa.SsaTerm}
    (run : opt.ir.term_subst_uses (.Jump next args) aliases = ok out) :
    ∃ args', out = .Jump next args' := by
  simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok] at run
  obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp run
  exact ⟨_, (Result.ok_injective done).symm⟩

private theorem merged_handler_reader {source rewritten target : ssa.SsaFunction}
    {preds : alloc.vec.Vec U32} {rows : alloc.vec.Vec ssa.SsaBlock}
    {chains : Nat → List Nat} {aliases : Slice ssa.ValId}
    {site : ssa.SsaBlock} {row : Nat} {failure : ssa.BlockId} {kind : HandlerKind}
    {writes : alloc.vec.Vec ssa.ValId}
    (original : Spliced source preds rows chains) (produced : Spliced rewritten preds target.blocks chains)
    (counted : opt.rewrite.pred_counts source = ok preds)
    (substRows : RewrittenBlocks aliases source.blocks rewritten.blocks)
    (atSite : source.blocks.val[row]? = some site) (side : failure.val ∈ exitTargets site)
    (handler : MergeHandlerLayout source failure writes kind) :
    Nonempty (HandlerReaderSite target failure kind writes) := by
  cases handler with
  | directHandler cost tail atBlock shape =>
    have stays := original.exit_kept counted atSite side (List.getElem?_eq_some_iff.mp atBlock).1
    obtain ⟨out, rest, atOut, _, _, code⟩ := kept_row_prefix produced substRows atBlock stays
    rw [shape, subst_header_reader, List.append_assoc, List.cons_append] at code
    exact ⟨⟨failure, out, cost, tail.map (substInstr aliases) ++ rest.flatMap (sourceInstrs rewritten),
      atOut, code, .inl rfl, direct_decoder atOut code⟩⟩
  | @tryHandler trampoline landing next args cost tail atTrampoline empty jump atLanding shape =>
    have stays := original.exit_kept counted atSite side (List.getElem?_eq_some_iff.mp atTrampoline).1
    obtain ⟨out, rest, atOut, chain, _, code⟩ := kept_row_prefix produced substRows atTrampoline stays
    have subTrampoline := substRows.2 _ _ atTrampoline
    obtain ⟨newTrampoline, atNewTrampoline, sameTrampoline⟩ := subTrampoline
    have nextInside := (List.getElem?_eq_some_iff.mp atLanding).1
    rw [empty, List.map_nil, List.nil_append] at code
    cases rest with
    | nil =>
      have stays' := original.last_jump_kept counted (r := failure.val) (by simp [chain]) atTrampoline jump nextInside
      have kept : absorbed chains next.val = false := by simpa [absorbed] using stays'
      obtain ⟨newLanding, later, atNewLanding, _, _, landingCode⟩ :=
        kept_row_prefix produced substRows atLanding kept
      rw [shape, subst_header_reader, List.append_assoc, List.cons_append] at landingCode
      have movedTerm := singleton_chain_term produced atNewTrampoline atOut chain
      have substJump := sameTrampoline.term
      rw [jump, ← movedTerm] at substJump
      obtain ⟨newArgs, newJump⟩ := jump_substitution substJump
      exact ⟨⟨next, newLanding, cost, _, atNewLanding, landingCode, .inr ⟨out, newArgs, atOut, code, newJump⟩,
        trampoline_decoder atOut code newJump atNewLanding landingCode⟩⟩
    | cons first later =>
      have chainLink := List.isChain_iff_forall_rel_of_append_cons_cons.mp (original.links failure.val)
        (show chains failure.val = [] ++ failure.val :: first :: later from chain)
      obtain ⟨head, _, _, atHead, jumpHead, named, _⟩ := chainLink
      cases Option.some.inj (atHead.symm.trans atTrampoline)
      rw [jump] at jumpHead
      cases jumpHead
      subst first
      obtain ⟨updated, atUpdated, same⟩ := substRows.2 _ _ atLanding
      simp only [List.flatMap_cons, sourceInstrs, atUpdated, Option.map_some, Option.getD_some] at code
      rw [RewrittenInstructions.map_eq same.code, shape, subst_header_reader, List.append_assoc,
        List.cons_append] at code
      exact ⟨⟨failure, out, cost, _, atOut, code, .inl rfl, direct_decoder atOut code⟩⟩

/-- The linked reader follows the optional reduction header. -/
def HandlerReaderSite.pc {f : ssa.SsaFunction} {failure : ssa.BlockId} {kind : HandlerKind}
    {writes : alloc.vec.Vec ssa.ValId} (reader : HandlerReaderSite f failure kind writes) (base : Nat) : Nat :=
  CoreToFullSsa.blockPc f base reader.row.val + (reductionHeader reader.header).length

private theorem HandlerReaderSite.linked {core : ssa.SsaProgram} {external : Exports}
    {p : Program} {f : ssa.SsaFunction} {base : Nat}
    {failure : ssa.BlockId} {kind : HandlerKind} {writes : alloc.vec.Vec ssa.ValId}
    {entry : ssa.SsaBlock}
    (reader : HandlerReaderSite f failure kind writes)
    (linked : program (funIndex := none) core external = some p)
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (head : f.blocks.val.head? = some entry) :
    p.fetch ⟨f.mod_atom.val, reader.pc base⟩ =
      some (.landing kind (writes.val.map (CoreToFullSsa.slot entry.params.val))) := by
  obtain ⟨_, _, actualHead, _, _, code⟩ := linked_rows_at linked member placed _ _ reader.atBlock
  obtain rfl := Option.some.inj (head.symm.trans actualHead)
  have present : reader.block.instrs.val[(reductionHeader reader.header).length]? =
      some (exceptionReader kind writes) := by simp [reader.shape]
  obtain ⟨_, lowered, fetched⟩ := code _ _ present
  rw [Program.lower_landing (kind := kind) lowered] at fetched
  exact fetched

/-- Actual block merging preserves the protected call edge and its
exception reader, including a TRY jump absorbed into its landing. -/
theorem merge_blocks_linked_protected_handler
    {beforeCore afterCore : ssa.SsaProgram} {external : Exports}
    {beforeTables afterTables : FullSsa.Program} {beforeRows afterRows : Nat → Array Block}
    {source target : ssa.SsaFunction} {count : U32} {base row index : Nat} {slot : Usize}
    {entry site : ssa.SsaBlock} {instruction ordinary : ssa.SsaInstr} {failure : ssa.BlockId}
    {kind : HandlerKind} {writes : alloc.vec.Vec ssa.ValId}
    (run : opt.rewrite.merge_blocks source = ok (count, target)) (merged : 0#u32 < count)
    (linkBefore : program (funIndex := none) beforeCore external = some (.extended beforeTables beforeRows))
    (linkAfter : program (funIndex := none) afterCore external = some (.extended afterTables afterRows))
    (selected : beforeCore.functions.val[slot.val]? = some source)
    (writeback : afterCore = { beforeCore with functions := beforeCore.functions.set slot target })
    (beforePlaced : CoreToFullSsa.ModuleFunctionAt beforeCore source base)
    (afterPlaced : CoreToFullSsa.ModuleFunctionAt afterCore target base)
    (originalEntry : source.blocks.val[0]? = some entry)
    (atSite : source.blocks.val[row]? = some site)
    (atInstr : site.instrs.val[index]? = some instruction)
    (callIsProtected : IsProtectedCall instruction ordinary failure)
    (handler : MergeHandlerLayout source failure writes kind) :
    ∃ (plan : MergeBlocks.Output source target count) (aliases : Slice ssa.ValId)
      (newRow offset : Nat) (mergedSite : ssa.SsaBlock) (newOrdinary : ssa.SsaInstr)
      (oldReader : HandlerReaderSite source failure kind writes)
      (newReader : HandlerReaderSite target failure kind writes) (oldCall newCall : FullSsa.Term),
      opt.rewrite.apply_subst { source with blocks := plan.rows } plan.table.slice = ok (target, aliases) ∧
      target.blocks.val[newRow]? = some mergedSite ∧
      mergedSite.instrs.val[offset]? = some (substInstr aliases instruction) ∧
      opt.ir.instr_subst_uses ordinary aliases = ok newOrdinary ∧
      target.mod_atom = source.mod_atom ∧
      CoreToFullSsa.instr source base entry.params.val ordinary (CoreToFullSsa.programLink (funIndex := none) beforeCore) =
        some (.control oldCall) ∧
      CoreToFullSsa.instr target base entry.params.val newOrdinary (CoreToFullSsa.programLink (funIndex := none) afterCore) =
        some (.control newCall) ∧
      (Program.extended beforeTables beforeRows).fetch
        ⟨source.mod_atom.val, CoreToFullSsa.blockPc source base row + index⟩ =
        some (.caughtCall oldCall ⟨CoreToFullSsa.blockPc source base failure.val, kind⟩) ∧
      (Program.extended afterTables afterRows).fetch
        ⟨target.mod_atom.val, CoreToFullSsa.blockPc target base newRow + offset⟩ =
        some (.caughtCall newCall ⟨CoreToFullSsa.blockPc target base failure.val, kind⟩) ∧
      (Program.extended beforeTables beforeRows).fetch ⟨source.mod_atom.val, oldReader.pc base⟩ =
        some (.landing kind (writes.val.map (CoreToFullSsa.slot entry.params.val))) ∧
      (Program.extended afterTables afterRows).fetch ⟨target.mod_atom.val, newReader.pc base⟩ =
        some (.landing kind (writes.val.map (CoreToFullSsa.slot entry.params.val))) := by
  obtain ⟨plan, chains, rewritten, aliases, applied, _, sourceChains, substRows, outputChains⟩ :=
    merge_blocks_substituted_source run merged
  have failureSide := side_target_member atInstr (protected_call_exit callIsProtected)
  obtain ⟨newReader⟩ := merged_handler_reader sourceChains outputChains plan.predCounts
    substRows atSite failureSide handler
  let oldReader := handler.reader
  obtain ⟨newRow, offset, mergedSite, atMergedSite, atMergedInstr⟩ :=
    spliced_instruction substRows outputChains atSite atInstr
  obtain ⟨newOrdinary, nowProtected, renamed⟩ :=
    substitute_protected_call callIsProtected (substInstr_spec aliases instruction)
  have stays := sourceChains.entry_kept plan.predCounts (List.getElem?_eq_some_iff.mp originalEntry).1
  obtain ⟨newEntry, _, newEntryAt, _, sameEntry, _⟩ :=
    kept_row_prefix outputChains substRows originalEntry stays
  have leftHead : source.blocks.val.head? = some entry := by rwa [List.head?_eq_getElem?]
  have rightHead : target.blocks.val.head? = some newEntry := by rwa [List.head?_eq_getElem?]
  have targetAt : afterCore.functions.val[slot.val]? = some target := by
    rw [writeback]
    exact alloc.vec.Vec.set_val_eq .. ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1
  have leftMember := List.mem_of_getElem? selected
  have rightMember := List.mem_of_getElem? targetAt
  have sameModule : target.mod_atom = source.mod_atom := by
    have header := (RewriteSubst.apply_subst_rows applied).2.1
    have projected := congrArg ssa.SsaFunction.mod_atom header
    exact projected
  obtain ⟨oldCall, oldLowered, oldFetched⟩ := linked_protected_call linkBefore leftMember beforePlaced leftHead
    atSite atInstr callIsProtected (oldReader.decoded base)
  obtain ⟨newCall, newLowered, newFetched⟩ := linked_protected_call linkAfter rightMember afterPlaced rightHead
    atMergedSite atMergedInstr nowProtected (newReader.decoded base)
  have oldLanding := oldReader.linked linkBefore leftMember beforePlaced leftHead
  have newLanding := newReader.linked linkAfter rightMember afterPlaced rightHead
  rw [sameEntry] at newLanding newLowered
  exact ⟨plan, aliases, newRow, offset, mergedSite, newOrdinary, oldReader, newReader, oldCall, newCall,
    applied, atMergedSite, atMergedInstr, renamed, sameModule, oldLowered, newLowered, oldFetched, newFetched, oldLanding, newLanding⟩

/-- Related linked readers consume the same pending exception and write
the same registers, even when the original TRY jump has disappeared. -/
theorem merge_handler_landing_step {World : Type} (runtime : Runtime World)
    {before after : Program} {state : State World}
    {moduleAtom oldPc newPc newTarget : Nat} {kind : HandlerKind} {writes : List Nat}
    {handler : Handler} {exception : Exception} {regs : RegFile}
    (left : before.fetch ⟨moduleAtom, oldPc⟩ = some (.landing kind writes))
    (right : after.fetch ⟨moduleAtom, newPc⟩ = some (.landing kind writes))
    (point : state.frame.point = ⟨moduleAtom, oldPc⟩)
    (pending : state.frame.caught = some (handler, exception)) (sameKind : handler.kind = kind)
    (bind : FullSsa.bindResults state.frame.regs writes (landingValues runtime kind exception) = some regs) :
    let relocated := state.atPc newPc
    let arrived := { relocated with frame := { relocated.frame with
      caught := some ({ handler with target := newTarget }, exception) } }
    step runtime after arrived =
      match step runtime before state with
      | .next trace next => .next trace (next.atPc (newPc + 1))
      | other => other := by
  dsimp only
  let relocated := state.atPc newPc
  let arrived := { relocated with frame := { relocated.frame with
    caught := some ({ handler with target := newTarget }, exception) } }
  change step runtime after arrived = _
  have leftAt : before.fetch state.frame.point = some (.landing kind writes) := point ▸ left
  have rightAt : after.fetch arrived.frame.point = some (.landing kind writes) := by
    simpa [arrived, relocated, State.atPc, point] using right
  rw [landing_step runtime before state leftAt pending sameKind bind,
    landing_step runtime after arrived rightAt rfl sameKind bind]
  rfl

end BeamcProofs.Sim.EndToEnd

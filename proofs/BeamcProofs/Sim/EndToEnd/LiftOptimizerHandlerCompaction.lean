import BeamcProofs.Opt.Extracted.RemoveUnreachable
import BeamcProofs.Sim.BeamToSsa.LiftCaughtCall

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std BeamcCore.Opt Result
open Spec FullMachine
open BeamToSsa.LiftSsaExt
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.CoreToFullSsa (callEdge)

variable {World : Type}

/-- An optional reduction check at the start of a production block. -/
def reductionHeader (cost : Option U32) : List ssa.SsaInstr :=
  cost.toList.map ssa.SsaInstr.RedsCheck

/-- The CoreSSA primitive that reads a pending exception. -/
def exceptionReader (kind : HandlerKind) (writes : alloc.vec.Vec ssa.ValId) : ssa.SsaInstr :=
  .Prim writes (match kind with | .tryHandler => .GetException | .catchHandler => .CatchValue)
    (alloc.vec.Vec.new _) none

private theorem fixed_prefix {ids : alloc.vec.Vec U32} {old new : alloc.vec.Vec ssa.SsaInstr}
    {front tail : List ssa.SsaInstr}
    (run : opt.rewrite.remove_unreachable_loop1_loop0 ids old 0#usize = ok new)
    (shape : old.val = front ++ tail)
    (fixed : ∀ i ∈ front, ssa.verify.set_instr_edge i ids.deref = ok i) :
    ∃ rest, new.val = front ++ rest ∧ rest.length = tail.length := by
  obtain ⟨width, rows⟩ := RemoveUnreachable.remapped_instruction_rows run
  have preserved : new.val.take front.length = front := by
    apply List.ext_getElem?
    intro i
    by_cases inside : i < front.length
    · have original : old.val[i]? = some front[i] := by
        simp [shape, List.getElem?_append, inside]
      obtain ⟨after, placed, related⟩ := rows i _ original
      rw [RemoveUnreachable.optimizer_remap_instruction, fixed _ (List.getElem_mem inside)] at related
      cases Result.ok_injective related
      simp [inside, placed]
    · simp [inside]
  refine ⟨new.val.drop front.length, ?_, ?_⟩
  · exact (List.take_append_drop front.length new.val).symm.trans
      (congrArg (fun start => start ++ new.val.drop front.length) preserved)
  · rw [List.length_drop, width, shape, List.length_append]
    omega

private theorem fixed_header {ids : alloc.vec.Vec U32} {before after : alloc.vec.Vec ssa.SsaInstr}
    {cost : Option U32} (run : opt.rewrite.remove_unreachable_loop1_loop0 ids before 0#usize = ok after)
    (shape : before.val = reductionHeader cost) : after.val = reductionHeader cost := by
  obtain ⟨remaining, shape', width⟩ := fixed_prefix (tail := []) run (by simpa using shape)
    (by
      intro i h
      cases cost with
      | none => simp [reductionHeader] at h
      | some cost =>
        simp [reductionHeader] at h
        subst i
        rfl)
  simp_all

private theorem fixed_landing {ids : alloc.vec.Vec U32} {before after : alloc.vec.Vec ssa.SsaInstr}
    {cost : Option U32} {kind : HandlerKind} {writes : alloc.vec.Vec ssa.ValId}
    {rest : List ssa.SsaInstr}
    (run : opt.rewrite.remove_unreachable_loop1_loop0 ids before 0#usize = ok after)
    (shape : before.val = reductionHeader cost ++ exceptionReader kind writes :: rest) :
    ∃ remaining, after.val = reductionHeader cost ++ exceptionReader kind writes :: remaining ∧
      remaining.length = rest.length := by
  obtain ⟨remaining, shape', width⟩ := fixed_prefix
    (front := reductionHeader cost ++ [exceptionReader kind writes]) (tail := rest)
    run (by simpa [List.append_assoc] using shape) (by
      intro i h
      cases cost <;> simp [reductionHeader] at h
      · subst i
        rfl
      · rcases h with rfl | rfl <;> rfl)
  exact ⟨remaining, by simpa [List.append_assoc] using shape', width⟩

/-- CATCH reads in its trampoline before jumping. TRY jumps to the
GetException block. Either block can start with a reduction check. -/
structure ProtectedHandlerPath (f : ssa.SsaFunction) (failure next : U32)
    (kind : HandlerKind) (writes args : alloc.vec.Vec ssa.ValId) where
  trampoline : ssa.SsaBlock
  destination : ssa.SsaBlock
  header : Option U32
  destinationHeader : Option U32
  trampolineAt : f.blocks.val[failure.val]? = some trampoline
  destinationAt : f.blocks.val[next.val]? = some destination
  jump : trampoline.term = .Jump next args
  arity : destination.params.val.length = args.val.length
  trampolineShape : trampoline.instrs.val =
    reductionHeader header ++ (match kind with
      | .tryHandler => []
      | .catchHandler => [exceptionReader .catchHandler writes])
  destinationShape : kind = .tryHandler → ∃ rest,
    destination.instrs.val = reductionHeader destinationHeader ++ exceptionReader .tryHandler writes :: rest

/-- The exception reader follows the optional reduction check. -/
def ProtectedHandlerPath.readerPc {f : ssa.SsaFunction} {failure next : U32}
    {kind : HandlerKind} {writes args : alloc.vec.Vec ssa.ValId}
    (path : ProtectedHandlerPath f failure next kind writes args) (base : Nat) : Nat :=
  match kind with
  | .catchHandler => CoreToFullSsa.blockPc f base failure.val + (reductionHeader path.header).length
  | .tryHandler => CoreToFullSsa.blockPc f base next.val + (reductionHeader path.destinationHeader).length

private theorem ProtectedHandlerPath.handlerTarget {f : ssa.SsaFunction} {failure next : U32}
    {kind : HandlerKind} {writes args : alloc.vec.Vec ssa.ValId}
    (path : ProtectedHandlerPath f failure next kind writes args) (base : Nat) :
    exceptionTarget f base failure = some ⟨CoreToFullSsa.blockPc f base failure.val, kind⟩ := by
  cases kind with
  | catchHandler =>
    apply catch_trampoline_target (dsts := writes) (rest := []) path.trampolineAt
    cases cost : path.header <;>
      simp [cost, path.trampolineShape, reductionHeader, afterReductionHeader, List.dropWhile_cons, exceptionReader]
  | tryHandler =>
    obtain ⟨rest, shape⟩ := path.destinationShape rfl
    apply try_trampoline_target (dsts := writes) (rest := rest) path.trampolineAt _ path.jump
      path.destinationAt
    · cases cost : path.destinationHeader <;>
        simp [cost, shape, reductionHeader, afterReductionHeader, List.dropWhile_cons, exceptionReader]
    · cases cost : path.header <;>
        simp [cost, path.trampolineShape, reductionHeader, afterReductionHeader, List.dropWhile_cons]

private theorem ProtectedHandlerPath.relocated {source target : ssa.SsaFunction} {failure next : U32}
    {kind : HandlerKind} {writes args : alloc.vec.Vec ssa.ValId}
    (path : ProtectedHandlerPath source failure next kind writes args)
    (layout : RemoveUnreachable.Layout source target) (live : Reaches layout.graph failure.val)
    (inRange : next < UScalar.cast .U32 source.blocks.len) :
    ∃ (failureId nextId : U32) (out : ProtectedHandlerPath target failureId nextId kind writes args),
      layout.ids.val[failure.val]? = some failureId ∧ layout.ids.val[next.val]? = some nextId ∧
      out.header = path.header ∧ out.destinationHeader = path.destinationHeader := by
  have nextLive := layout.edge_reachable path.trampolineAt live inRange
    (.inr (by simp [path.jump, Ssa.termTargets]))
  obtain ⟨failureId, trampoline, _, failureMapped, trampolineAt, _, _, body, transfer⟩ :=
    layout.retained path.trampolineAt live
  obtain ⟨nextId, destination, _, nextMapped, destinationAt, _, params, pad, _⟩ :=
    layout.retained path.destinationAt nextLive
  rw [path.jump] at transfer
  obtain ⟨jumpId, jumpMapped, jump⟩ := LiftEdges.remap_jump transfer
  cases Option.some.inj ((show layout.ids.val[next.val]? = some jumpId by simpa using jumpMapped).symm.trans nextMapped)
  refine ⟨failureId, nextId, ⟨trampoline, destination, path.header, path.destinationHeader,
    trampolineAt, destinationAt, jump, by rw [params]; exact path.arity, ?_, ?_⟩,
    failureMapped, nextMapped, rfl, rfl⟩
  · cases kind with
    | tryHandler =>
      simpa using fixed_header body (by simpa using path.trampolineShape)
    | catchHandler =>
      obtain ⟨rest, shape, width⟩ := fixed_landing (kind := .catchHandler) (rest := []) body path.trampolineShape
      have empty : rest = [] := List.length_eq_zero_iff.mp width
      simpa [empty] using shape
  · intro tryKind
    subst kind
    obtain ⟨rest, shape⟩ := path.destinationShape rfl
    obtain ⟨remapped, projected, _⟩ := fixed_landing pad shape
    exact ⟨remapped, projected⟩

private theorem remapped_protected_call {ids : Slice U32} {instruction ordinary updated : ssa.SsaInstr}
    {failure : U32} (edge : callEdge instruction = some (ordinary, failure))
    (rename : ssa.verify.set_instr_edge instruction ids = ok updated) :
    ∃ new, ids.val[failure.val]? = some new ∧ callEdge updated = some (ordinary, new) := by
  cases instruction <;> simp only [callEdge] at edge
  all_goals try contradiction
  case' Prim dst op args fail =>
    cases op <;> cases fail <;> simp only [Option.some.injEq, Prod.mk.injEq] at edge
    all_goals try contradiction
  all_goals
    first
    | obtain ⟨rfl, rfl⟩ := edge
    | rename_i fail
      cases fail <;> simp only [Option.some.injEq, Prod.mk.injEq] at edge
      all_goals try contradiction
      obtain ⟨rfl, rfl⟩ := edge
  all_goals
    simp only [ssa.verify.set_instr_edge, lift, bind_ok] at rename
    obtain ⟨new, lookup, result⟩ := (Ssa.bind_eq_ok _ _ _).mp rename
    obtain ⟨inside, rfl⟩ := Ssa.sidx_ok _ _ _ lookup
    rw [← Result.ok_injective result]
    exact ⟨_, by simpa only [Ssa.cast_usize] using List.getElem?_eq_getElem inside, rfl⟩

/-- The production extended linker separates a protected call from its handler ID. -/
def IsProtectedCall (instruction ordinary : ssa.SsaInstr) (failure : U32) : Prop :=
  callEdge instruction = some (ordinary, failure)

private theorem protected_call_exit {instruction ordinary : ssa.SsaInstr} {failure : U32}
    (edge : IsProtectedCall instruction ordinary failure) : Ssa.edgeOf instruction = some failure := by
  unfold IsProtectedCall at edge
  cases instruction <;> simp only [callEdge] at edge
  all_goals try contradiction
  case' Prim dst op args fail =>
    cases op <;> cases fail <;> simp only [Option.some.injEq, Prod.mk.injEq] at edge
    all_goals try contradiction
  all_goals
    first
    | obtain ⟨rfl, rfl⟩ := edge
    | rename_i fail
      cases fail <;> simp only [Option.some.injEq, Prod.mk.injEq] at edge
      all_goals try contradiction
      obtain ⟨rfl, rfl⟩ := edge
  all_goals rfl

private theorem linked_protected_call {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {rows : Nat → Array Block} {f : ssa.SsaFunction}
    {base row index : Nat} {entry source : ssa.SsaBlock}
    {instruction ordinary : ssa.SsaInstr} {failure : U32} {edge : ExceptionTarget}
    (linked : program (funIndex := none) core external = some (.extended tables rows))
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (head : f.blocks.val.head? = some entry) (rowAt : f.blocks.val[row]? = some source)
    (present : source.instrs.val[index]? = some instruction)
    (callIsProtected : IsProtectedCall instruction ordinary failure)
    (handler : exceptionTarget f base failure = some edge) :
    ∃ call, CoreToFullSsa.instr f base entry.params.val ordinary (CoreToFullSsa.programLink (funIndex := none) core) =
      some (.control call) ∧
      (Program.extended tables rows).fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + index⟩ =
        some (.caughtCall call edge) := by
  obtain ⟨_, _, actualHead, _, _, sites⟩ := linked_rows_at linked member placed _ _ rowAt
  obtain rfl := Option.some.inj (head.symm.trans actualHead)
  obtain ⟨actual, projected, fetched⟩ := sites _ _ present
  have edgeShape : callEdge instruction = some (ordinary, failure) := callIsProtected
  simp only [Program.lowerInstr, instr, edgeShape, handler] at projected
  cases lower : CoreToFullSsa.instr f base entry.params.val ordinary (CoreToFullSsa.programLink (funIndex := none) core) with
  | none => simp [lower] at projected
  | some body =>
    cases body with
    | ext _ => exact absurd lower CoreToFullSsa.instr_not_ext
    | prim _ => simp [lower] at projected
    | control call =>
      simp only [lower, handler] at projected
      cases projected
      exact ⟨call, rfl, fetched⟩

/-- The linked jump and exception reader for a single protected site. -/
structure LinkedProtectedHandler (p : Program) (moduleAtom jumpPc readPc : Nat)
    (edge : FullSsa.Edge) (kind : HandlerKind) (writes : List Nat) : Prop where
  leap : p.fetch ⟨moduleAtom, jumpPc⟩ =
    some (.reference (.control (.condBr (.constant (.bool true)) edge edge)))
  reader : p.fetch ⟨moduleAtom, readPc⟩ = some (.landing kind writes)

private theorem ProtectedHandlerPath.linked {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {rows : Nat → Array Block} {f : ssa.SsaFunction} {base : Nat}
    {failure next : U32} {kind : HandlerKind} {writes args : alloc.vec.Vec ssa.ValId}
    {entry : ssa.SsaBlock} {edge : FullSsa.Edge}
    (path : ProtectedHandlerPath f failure next kind writes args)
    (linked : program (funIndex := none) core external = some (.extended tables rows))
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (head : f.blocks.val.head? = some entry)
    (projection : CoreToFullSsa.edge f base entry.params.val next args.val = some edge) :
    LinkedProtectedHandler (.extended tables rows) f.mod_atom.val
      (CoreToFullSsa.blockPc f base failure.val + path.trampoline.instrs.val.length)
      (path.readerPc base) edge kind (writes.val.map (CoreToFullSsa.slot entry.params.val)) := by
  obtain ⟨_, _, actualHead, tail, jumpCode, sites⟩ :=
    linked_rows_at linked member placed _ _ path.trampolineAt
  obtain rfl := Option.some.inj (head.symm.trans actualHead)
  simp only [path.jump, termBlock, term, CoreToFullSsa.term, projection] at tail
  cases tail
  refine ⟨jumpCode, ?_⟩
  cases kind with
  | catchHandler =>
    have present : path.trampoline.instrs.val[(reductionHeader path.header).length]? =
        some (exceptionReader .catchHandler writes) := by
      simp [path.trampolineShape]
    obtain ⟨_, lowered, fetched⟩ := sites _ _ present
    rw [Program.lower_landing (kind := .catchHandler) lowered] at fetched
    exact fetched
  | tryHandler =>
    obtain ⟨rest, shape⟩ := path.destinationShape rfl
    have present : path.destination.instrs.val[(reductionHeader path.destinationHeader).length]? =
        some (exceptionReader .tryHandler writes) := by
      simp [shape]
    obtain ⟨_, _, padHead, _, _, atPad⟩ := linked_rows_at linked member placed _ _ path.destinationAt
    obtain rfl := Option.some.inj (actualHead.symm.trans padHead)
    obtain ⟨_, lowered, fetched⟩ := atPad _ _ present
    rw [Program.lower_landing (kind := .tryHandler) lowered] at fetched
    exact fetched

/-- A single production removal of dead blocks preserves the connection
from a linked protected call through its handler and jump to the reader.
Both calls use the same CoreSSA operation and operands with their own links. -/
theorem remove_unreachable_linked_protected_call
    {beforeCore afterCore : ssa.SsaProgram} {externalBefore externalAfter : Exports}
    {beforeTables afterTables : FullSsa.Program} {beforeRows afterRows : Nat → Array Block}
    {source target : ssa.SsaFunction} {base row index : Nat} {entry old : ssa.SsaBlock}
    {instruction ordinary : ssa.SsaInstr} {failure next : U32}
    {kind : HandlerKind} {writes args : alloc.vec.Vec ssa.ValId}
    (rewritten : opt.rewrite.remove_unreachable source = ok target) (changed : target ≠ source)
    (beforeLinked : program (funIndex := none) beforeCore externalBefore = some (.extended beforeTables beforeRows))
    (afterLinked : program (funIndex := none) afterCore externalAfter = some (.extended afterTables afterRows))
    (beforeMember : source ∈ beforeCore.functions.val) (afterMember : target ∈ afterCore.functions.val)
    (beforePlaced : CoreToFullSsa.ModuleFunctionAt beforeCore source base)
    (afterPlaced : CoreToFullSsa.ModuleFunctionAt afterCore target base)
    (entryAt : source.blocks.val.head? = some entry) (oldAt : source.blocks.val[row]? = some old)
    (reachable : ∀ graph, opt.cfg.all_succs source = ok graph → Reaches graph row)
    (callAt : old.instrs.val[index]? = some instruction) (callShape : IsProtectedCall instruction ordinary failure)
    (failureInRange : failure < UScalar.cast .U32 source.blocks.len)
    (nextInRange : next < UScalar.cast .U32 source.blocks.len)
    (path : ProtectedHandlerPath source failure next kind writes args) :
    ∃ (dense failureId nextId : U32) (out : ssa.SsaBlock) (updated : ssa.SsaInstr)
      (newPath : ProtectedHandlerPath target failureId nextId kind writes args)
      (beforeCall afterCall : FullSsa.Term) (beforeJump afterJump : FullSsa.Edge),
      target.blocks.val[dense.val]? = some out ∧ out.instrs.val[index]? = some updated ∧
      IsProtectedCall updated ordinary failureId ∧
      newPath.header = path.header ∧ newPath.destinationHeader = path.destinationHeader ∧
      CoreToFullSsa.instr source base entry.params.val ordinary (CoreToFullSsa.programLink (funIndex := none) beforeCore) =
        some (.control beforeCall) ∧
      CoreToFullSsa.instr target base entry.params.val ordinary (CoreToFullSsa.programLink (funIndex := none) afterCore) =
        some (.control afterCall) ∧
      let before := Program.extended beforeTables beforeRows
      let after := Program.extended afterTables afterRows
      let slots := writes.val.map (CoreToFullSsa.slot entry.params.val)
      let oldJumpPc := CoreToFullSsa.blockPc source base failure.val + path.trampoline.instrs.val.length
      let newJumpPc := CoreToFullSsa.blockPc target base failureId.val + newPath.trampoline.instrs.val.length
      before.fetch ⟨source.mod_atom.val, CoreToFullSsa.blockPc source base row + index⟩ =
        some (.caughtCall beforeCall ⟨CoreToFullSsa.blockPc source base failure.val, kind⟩) ∧
      after.fetch ⟨source.mod_atom.val, CoreToFullSsa.blockPc target base dense.val + index⟩ =
        some (.caughtCall afterCall ⟨CoreToFullSsa.blockPc target base failureId.val, kind⟩) ∧
      LinkedProtectedHandler before source.mod_atom.val oldJumpPc (path.readerPc base) beforeJump kind slots ∧
      LinkedProtectedHandler after source.mod_atom.val newJumpPc (newPath.readerPc base) afterJump kind slots ∧
      afterJump.target = CoreToFullSsa.blockPc target base nextId.val ∧
      afterJump.arguments = beforeJump.arguments ∧
      (afterJump.target ≤ newJumpPc ↔ beforeJump.target ≤ oldJumpPc) := by
  rcases RemoveUnreachable.production_layout rewritten with same | packed
  · exact (changed same).elim
  obtain ⟨layout⟩ := packed
  have live := reachable layout.graph layout.graphRun
  obtain ⟨dense, out, _, _, outAt, _, _, body, _⟩ := layout.retained oldAt live
  obtain ⟨_, instructions⟩ := RemoveUnreachable.remapped_instruction_rows body
  obtain ⟨updated, updatedAt, remapped⟩ := instructions _ _ callAt
  rw [RemoveUnreachable.optimizer_remap_instruction] at remapped
  have side : BeamcProofs.Opt.FullPassSound.Gvn.blockSideExit old failure :=
    ⟨instruction, List.mem_of_getElem? callAt, protected_call_exit callShape⟩
  have handlerLive := layout.edge_reachable oldAt live failureInRange (.inl side)
  obtain ⟨failureId, nextId, newPath, handlerId, nextMapped, header, readerHeader⟩ :=
    path.relocated layout handlerLive nextInRange
  obtain ⟨relocated, mapped, updatedProtected⟩ := remapped_protected_call callShape remapped
  cases Option.some.inj ((show layout.ids.val[failure.val]? = some relocated by simpa using mapped).symm.trans handlerId)
  obtain ⟨newEntry, newEntryAt, _, params⟩ := layout.entry (by rwa [List.head?_eq_getElem?] at entryAt)
  have newHead : target.blocks.val.head? = some newEntry := by rwa [List.head?_eq_getElem?]
  have ⟨beforeCall, beforeProjection, beforeCode⟩ := linked_protected_call
    beforeLinked beforeMember beforePlaced entryAt oldAt callAt callShape (path.handlerTarget base)
  have ⟨afterCall, afterProjection, afterCode⟩ := linked_protected_call
    afterLinked afterMember afterPlaced newHead outAt updatedAt updatedProtected (newPath.handlerTarget base)
  rw [params] at afterProjection
  have modAtom := congrArg ssa.SsaFunction.mod_atom layout.shape
  rw [modAtom] at afterCode
  obtain ⟨site, trampoline, siteMapped, siteAt, _, edges⟩ := layout.control_site base entry.params.val
    path.trampolineAt handlerLive
  cases Option.some.inj (siteMapped.symm.trans handlerId)
  cases Option.some.inj (siteAt.symm.trans newPath.trampolineAt)
  have nextLive := layout.edge_reachable path.trampolineAt handlerLive nextInRange
    (.inr (by simp [path.jump, Ssa.termTargets]))
  obtain ⟨newNext, beforeJump, afterJump, destMapped, left, right, bindings, pc, direction⟩ :=
    edges _ _ _ path.destinationAt nextLive path.arity
  cases Option.some.inj (destMapped.symm.trans nextMapped)
  have beforePath := path.linked beforeLinked beforeMember beforePlaced entryAt left
  have afterPath := newPath.linked afterLinked afterMember afterPlaced newHead (edge := afterJump)
    (by rwa [params])
  rw [modAtom, params] at afterPath
  exact ⟨dense, failureId, nextId, out, updated, newPath, beforeCall, afterCall, beforeJump, afterJump,
    outAt, updatedAt, updatedProtected, header, readerHeader, beforeProjection, afterProjection,
    beforeCode, afterCode, beforePath, afterPath, pc, bindings, direction⟩

/-- Both linked trampoline jumps preserve the same register writes and
schedule events when their edges keep their direction. -/
theorem LinkedProtectedHandler.compacted_jump (runtime : Runtime World) (state : State World)
    {before after : Program} {moduleAtom oldJump newJump oldReader newReader : Nat}
    {left right : FullSsa.Edge} {kind : HandlerKind} {writes : List Nat}
    (oldCode : LinkedProtectedHandler before moduleAtom oldJump oldReader left kind writes)
    (newCode : LinkedProtectedHandler after moduleAtom newJump newReader right kind writes)
    (point : state.frame.point = ⟨moduleAtom, oldJump⟩)
    (bindings : right.arguments = left.arguments)
    (direction : right.target ≤ newJump ↔ left.target ≤ oldJump) :
    step runtime after (state.atPc newJump) =
      match step runtime before state with
      | .next trace next => .next trace (next.atPc right.target)
      | other => other := by
  have leftAt : before.fetch state.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) left left))) := by
    rw [point]
    exact oldCode.leap
  have rightAt : after.fetch (state.atPc newJump).frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) right right))) := by
    simp only [State.atPc, point]
    exact newCode.leap
  rw [step_of_fetch runtime before state leftAt, step_of_fetch runtime after (state.atPc newJump) rightAt]
  simp only [exec, FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, ↓reduceIte]
  exact LiftEdges.exec_remapped_edge runtime state newJump left right bindings (by rw [point]; exact direction)

/-- Both linked readers produce the same destination registers and clear
the same pending exception even if the installed handler PC has moved. -/
theorem LinkedProtectedHandler.compacted_landing (runtime : Runtime World) (state : State World)
    {before after : Program} {moduleAtom oldJump newJump oldReader newReader : Nat}
    {left right : FullSsa.Edge} {kind : HandlerKind} {writes : List Nat}
    {oldHandler newHandler : Handler} {exc : Exception} {regs : RegFile}
    (oldCode : LinkedProtectedHandler before moduleAtom oldJump oldReader left kind writes)
    (newCode : LinkedProtectedHandler after moduleAtom newJump newReader right kind writes)
    (point : state.frame.point = ⟨moduleAtom, oldReader⟩)
    (pending : state.frame.caught = some (oldHandler, exc))
    (oldKind : oldHandler.kind = kind) (newKind : newHandler.kind = kind)
    (writesAt : FullSsa.bindResults state.frame.regs writes (landingValues runtime kind exc) = some regs) :
    let newState := state.atPc newReader
    let landed := { newState with frame := { newState.frame with caught := some (newHandler, exc) } }
    step runtime after landed =
      match step runtime before state with
      | .next trace next => .next trace (next.atPc (newReader + 1))
      | other => other := by
  dsimp only
  let newState := state.atPc newReader
  let landed := { newState with frame := { newState.frame with caught := some (newHandler, exc) } }
  change step runtime after landed = _
  have leftAt : before.fetch state.frame.point = some (.landing kind writes) := by rw [point]; exact oldCode.reader
  have rightAt : after.fetch landed.frame.point = some (.landing kind writes) := by
    simp only [landed, newState, State.atPc, point]
    exact newCode.reader
  rw [landing_step runtime before state leftAt pending oldKind writesAt,
    landing_step runtime after landed rightAt rfl newKind writesAt]
  rfl

end BeamcProofs.Sim.EndToEnd

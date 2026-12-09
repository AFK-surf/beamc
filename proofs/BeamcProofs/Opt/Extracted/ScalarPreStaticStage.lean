import BeamcProofs.Opt.Extracted.CanonCmpsRefinement
import BeamcProofs.Opt.Extracted.CleanupStaticStage
import BeamcProofs.Opt.Extracted.FinishRematConsts
import BeamcProofs.Opt.Extracted.FoldLiteralStage
import BeamcProofs.Opt.Extracted.SroaPhisProduction
import BeamcProofs.Opt.Extracted.SroaSimulation
import BeamcProofs.Opt.Extracted.SroaViewTerm
import BeamcProofs.Opt.Extracted.UnboxStaticReplay

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.StaticCfg

open BeamcProofs.Spec FullMachine FullSsa FullPassSound Gvn
open ViewLock (FrameRel Related LockStep)
open SroaLock (callMode callTarget edges)
open InstDceFull (readArguments writeArguments)

/-- The register relation at each original code position. Every transfer
below is a local obligation on operands and parallel register writes. -/
abbrev RegisterView := Point → RegFile → RegFile → Prop

private def relocated (layout : PcLayout) (p q : Point) : Prop :=
  q = layout.point p

private abbrev Pair (layout : PcLayout) (view : RegisterView) (s t : State World) :=
  Related (relocated layout) view (fun _ => False) (fun _ _ => False) (fun _ => False) s t

private abbrev Match (layout : PcLayout) (view : RegisterView) (s t : TracedStep (State World)) :=
  LockStep (relocated layout) view (fun _ => False) (fun _ _ => False) (fun _ => False) s t

/-- A retained row uses the ordinary FullSsa evaluator, with only
relocation and operand substitution. The view must hold on its successors. -/
structure Retained (layout : PcLayout) (view : RegisterView) (point : Point)
    (read : Operand → Operand) (row : Block) : Prop where
  reads : ∀ tr sr, view point tr sr → ∀ op ∈ ViewLock.blockOperands row, ∀ v,
    (read op).read tr = some v → op.read sr = some v
  writes : ∀ body, row = .prim body →
    layout point.modAtom (point.pc + 1) = layout point.modAtom point.pc + 1 ∧
    ∀ tr sr, view point tr sr → ∀ defs,
      view ⟨point.modAtom, point.pc + 1⟩
        (writeArguments tr (body.replacements.zip defs))
        (writeArguments sr (body.replacements.zip defs))
  exits : ∀ body dest, row = .prim body → body.failBlock = some dest →
    (layout point.modAtom dest ≤ layout point.modAtom point.pc ↔ dest ≤ point.pc) ∧
    ∀ tr sr, view point tr sr → view ⟨point.modAtom, dest⟩ tr sr
  calls : ∀ term dest, row = .control term → callTarget term = some dest →
    ∀ args : List FullVal, view ⟨point.modAtom, dest⟩ (fun i => args[i]?) (fun i => args[i]?)
  branches : ∀ term, row = .control term → ∀ edge ∈ edges term,
    (layout point.modAtom edge.target ≤ layout point.modAtom point.pc ↔ edge.target ≤ point.pc) ∧
    ∀ tr sr, view point tr sr → ∀ pairs : List (Nat × FullVal),
      pairs.map Prod.fst = edge.arguments.map Prod.fst →
      view ⟨point.modAtom, edge.target⟩ (writeArguments tr pairs) (writeArguments sr pairs)
  resumes : ∀ dsts : List Nat,
    ((∃ term mode, row = .control term ∧ callMode term = some mode ∧
        mode ≠ .tail ∧ ViewLock.modeDsts mode = dsts) ∨
      (∃ cost, row = .control (.checkReductions cost) ∧ dsts = [])) →
    layout point.modAtom (point.pc + 1) = layout point.modAtom point.pc + 1 ∧
    ∀ tr sr, view point tr sr → view ⟨point.modAtom, point.pc + 1⟩ tr sr ∧
      ∀ values tr', tr.writeMany dsts values = some tr' →
        ∃ sr', sr.writeMany dsts values = some sr' ∧ view ⟨point.modAtom, point.pc + 1⟩ tr' sr'

/-- A split edge keeps its destination and reduction charging, while
the ordered scalar arguments replace the tuple binding. -/
structure SplitEdge (layout : PcLayout) (view : RegisterView) (point : Point)
    (source target : Edge) : Prop where
  destination : target.target = layout point.modAtom source.target
  direction : target.target ≤ layout point.modAtom point.pc ↔ source.target ≤ point.pc
  bindings : ∀ tr sr, view point tr sr → ∀ tv, readArguments tr target.arguments = some tv →
    ∃ sv, readArguments sr source.arguments = some sv ∧
      view ⟨point.modAtom, source.target⟩ (writeArguments tr tv) (writeArguments sr sv)

/-- A literal inserted directly before a return. The fresh register's value
is available only after the inserted row actually runs. -/
structure ReturnCopy (layout : PcLayout) (view : RegisterView) (target : Program)
    (point : Point) (operands : List Operand) where
  dst : Nat
  value : FullVal
  result : List Operand
  literal : (target.blocks point.modAtom)[layout point.modAtom point.pc]? =
    some (.prim ⟨.move, [.constant value], [dst], none⟩)
  returned : (target.blocks point.modAtom)[layout point.modAtom point.pc + 1]? =
    some (.control (.retMany result))
  write : ∀ tr sr, view point tr sr → view point (tr.write dst value) sr
  read : ∀ tr sr, view point tr sr → tr dst = some value →
    ∀ values, result.mapM (Operand.read tr) = some values → operands.mapM (Operand.read sr) = some values

/-- Check against the real lowered code. Retained rows use the ordinary
evaluator with relocated PCs and substituted operands. -/
inductive Row (layout : PcLayout) (view : RegisterView) (target : Program) (point : Point) : Block → Prop
  | retained {row : Block} (read : Operand → Operand) (checks : Retained layout view point read row)
      (emitted : (target.blocks point.modAtom)[layout point.modAtom point.pc]? =
        some (rewriteBlock (layout point.modAtom) read row)) : Row layout view target point row
  | tuple {args : List Operand} {dst : Nat}
      (emitted : (target.blocks point.modAtom)[layout point.modAtom point.pc]? =
        some (.prim ⟨.makeTuple, args, [dst], none⟩))
      (fallthrough : layout point.modAtom (point.pc + 1) = layout point.modAtom point.pc + 1)
      (transfer : ∀ tr sr, view point tr sr → ∀ values, args.mapM (Operand.read tr) = some values →
        args.mapM (Operand.read sr) = some values ∧
        view ⟨point.modAtom, point.pc + 1⟩ (tr.write dst (.tuple values)) (sr.write dst (.tuple values))) :
      Row layout view target point (.prim ⟨.makeTuple, args, [dst], none⟩)
  | branch {cond : Operand} {yes no : Edge} (cond' : Operand) (yes' no' : Edge)
      (emitted : (target.blocks point.modAtom)[layout point.modAtom point.pc]? = some (.control (.condBr cond' yes' no')))
      (condition : ∀ tr sr, view point tr sr → ∀ b, cond'.read tr = some (.bool b) → cond.read sr = some (.bool b))
      (left : SplitEdge layout view point yes yes') (right : SplitEdge layout view point no no') :
      Row layout view target point (.control (.condBr cond yes no))
  | projection {input : Operand} {index dst : Nat}
      (samePc : layout point.modAtom (point.pc + 1) = layout point.modAtom point.pc)
      (read : ∀ tr sr, view point tr sr → ∃ values value,
        input.read sr = some (.tuple values) ∧ values[index]? = some value ∧
        view ⟨point.modAtom, point.pc + 1⟩ tr (sr.write dst value)) :
      Row layout view target point (.prim ⟨.tupleGet index, [input], [dst], none⟩)
  | literal {dst : Nat} {value : FullVal}
      (emitted : (target.blocks point.modAtom)[layout point.modAtom point.pc]? =
        some (.prim ⟨.move, [.constant value], [dst], none⟩))
      (fallthrough : layout point.modAtom (point.pc + 1) = layout point.modAtom point.pc + 1)
      (write : ∀ tr sr, view point tr sr →
        view ⟨point.modAtom, point.pc + 1⟩ (tr.write dst value) (sr.write dst value)) :
      Row layout view target point (.prim ⟨.move, [.constant value], [dst], none⟩)
  | returnCopy {operands : List Operand} (copy : ReturnCopy layout view target point operands) :
      Row layout view target point (.control (.retMany operands))

/-- A static CFG match for one recorded round. Entries are in the same
register view, and all checked transfers stay within that view. -/
structure Cfg (source target : Program) where
  layout : PcLayout
  view : RegisterView
  exports : target.exports = layout.exports source.exports
  funs : target.funs = layout.closures source.funs
  atoms : target.atomTable = source.atomTable
  exportEntry : ∀ m n arity pc, source.exports m n arity = .function pc →
    ∀ args : List FullVal, view ⟨m, pc⟩ (fun i => args[i]?) (fun i => args[i]?)
  closureEntry : ∀ m i entry, source.funs m i = some entry →
    ∀ args : List FullVal, view ⟨m, entry.pc⟩ (fun i => args[i]?) (fun i => args[i]?)
  rows : ∀ (point : Point) row, (source.blocks point.modAtom)[point.pc]? = some row → Row layout view target point row
  outside : ∀ point : Point, (source.blocks point.modAtom)[point.pc]? = none →
    (target.blocks point.modAtom)[layout point.modAtom point.pc]? = none

variable {source target : Program} {World : Type} (cfg : Cfg source target)

private theorem Cfg.exportsRel : ViewLock.ExportsRel (relocated cfg.layout) cfg.view source.exports target.exports := by
  intro m n arity
  rw [cfg.exports]
  cases found : source.exports m n arity <;> simp only [PcLayout.exports, found, reduceCtorEq]
  · exact ⟨fun _ same => by cases same; exact ⟨_, rfl, rfl, cfg.exportEntry _ _ _ _ found⟩,
      nofun, nofun⟩
  · simp
  · simp

private theorem Cfg.funsRel : ViewLock.FunsRel (relocated cfg.layout) cfg.view source.funs target.funs := by
  intro m i entry found
  rw [cfg.funs] at found
  simp only [PcLayout.closures, Option.map_eq_some_iff] at found
  obtain ⟨entry, saved, rfl⟩ := found
  exact ⟨entry, saved, rfl, rfl, cfg.closureEntry _ _ _ saved⟩

private theorem Pair.pc {layout : PcLayout} {view : RegisterView} {s t : State World}
    (paired : Pair layout view s t) : t.frame.point.pc = layout s.currentModule s.frame.point.pc :=
  congrArg Point.pc paired.frame.point

private theorem Cfg.targetRow {s t : State World} (paired : Pair cfg.layout cfg.view s t)
    {row : Option Block} (check : (target.blocks s.currentModule)[cfg.layout s.currentModule s.frame.point.pc]? = row) :
    CoreToFullSsa.codeAt target t = row := by
  simpa only [CoreToFullSsa.codeAt, paired.module, paired.pc] using check

private theorem Pair.plain {layout : PcLayout} {view : RegisterView} {s t : State World}
    (paired : Pair layout view s t) :
    ViewLock.Stack (relocated layout) view (fun _ => False) (fun _ _ => False) (fun _ => False)
      false s.stack t.stack := by
  obtain ⟨flag, related, h⟩ := paired.stack
  cases flag
  · exact related
  · exact (h rfl).elim

private theorem Retained.landing {layout : PcLayout} {view : RegisterView} {s t : State World}
    {read : Operand → Operand} {row : Block} (check : Retained layout view s.frame.point read row)
    (paired : Pair layout view s t) :
    ViewLock.BlockLanding (relocated layout) view (fun _ => False) (fun _ _ => False) (fun _ => False)
      s t (layout s.currentModule) (layout s.currentModule) (layout s.currentModule) read row := by
  have resumes (dsts : List Nat) (resume :
      (∃ term mode, row = .control term ∧ callMode term = some mode ∧
        mode ≠ .tail ∧ ViewLock.modeDsts mode = dsts) ∨
      (∃ cost, row = .control (.checkReductions cost) ∧ dsts = [])) :
      ViewLock.Resumes (relocated layout) view (fun _ => False) s t dsts := by
    obtain ⟨next, transfer⟩ := check.resumes dsts resume
    obtain ⟨regs, writes⟩ := transfer _ _ paired.frame.regs
    refine ⟨⟨?_, paired.frame.module, regs, paired.frame.handlers, paired.frame.targetHandlers⟩,
      writes, nofun⟩
    simp only [relocated, PcLayout.point, State.advance, State.atPc, paired.frame.module, paired.pc, State.currentModule, next]
  refine ⟨check.reads _ _ paired.frame.regs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro body found
    obtain ⟨next, writes⟩ := check.writes body found
    exact ⟨by simp only [relocated, PcLayout.point, paired.pc, State.currentModule, next], writes _ _ paired.frame.regs⟩
  · intro body pc found failure
    obtain ⟨direction, writes⟩ := check.exits body pc found failure
    exact ⟨rfl, writes _ _ paired.frame.regs, paired.pc ▸ direction⟩
  · intro term pc found calls
    exact ⟨rfl, check.calls term pc found calls⟩
  · intro term found edge member
    obtain ⟨direction, writes⟩ := check.branches term found edge member
    exact ⟨rfl, writes _ _ paired.frame.regs, paired.pc ▸ direction, nofun⟩
  · intro term mode found calls keeps
    exact resumes _ (.inl ⟨term, mode, found, calls, keeps, rfl⟩)
  · intro cost found
    exact resumes [] (.inr ⟨cost, found, rfl⟩)
  · exact fun _ _ _ => paired.plain
  · exact fun _ _ => nofun
  · exact fun _ _ _ => nofun

private theorem SplitEdge.matches {layout : PcLayout} {view : RegisterView} {s t : State World}
    {before after : Edge} (rule : SplitEdge layout view s.frame.point before after)
    (runtime : Runtime World) (paired : Pair layout view s t) :
    Match layout view (execEdge runtime s before) (execEdge runtime t after) := by
  change Match layout view
    (match readArguments s.frame.regs before.arguments with
     | none => .stuck
     | some args => jump runtime (s.withRegs (writeArguments s.frame.regs args)) before.target)
    (match readArguments t.frame.regs after.arguments with
     | none => .stuck
     | some args => jump runtime (t.withRegs (writeArguments t.frame.regs args)) after.target)
  cases actual : readArguments t.frame.regs after.arguments with
  | none => exact ViewLock.LockStep.stuck _
  | some tv =>
    obtain ⟨sv, original, regs⟩ := rule.bindings _ _ paired.frame.regs tv actual
    rw [original]
    exact paired.jump runtime (by simp only [relocated, PcLayout.point, rule.destination, State.currentModule])
      regs nofun (paired.pc ▸ rule.direction)

private def Cfg.PendingReturn (cfg : Cfg source target) (s t : State World) : Prop :=
  ∃ (operands : List Operand) (copy : ReturnCopy cfg.layout cfg.view target s.frame.point operands),
    CoreToFullSsa.codeAt source s = some (.control (.retMany operands)) ∧
    t.frame.point.pc = cfg.layout s.currentModule s.frame.point.pc + 1 ∧
    t.frame.regs copy.dst = some copy.value ∧
    Pair cfg.layout cfg.view s (t.atPc (cfg.layout s.currentModule s.frame.point.pc))

private def Cfg.TargetMove (cfg : Cfg source target) (runtime : Runtime World) (s t : State World) : Prop :=
  ∃ dst value, step runtime target t = .next [] (t.advance.withRegs (t.frame.regs.write dst value)) ∧
    cfg.PendingReturn s (t.advance.withRegs (t.frame.regs.write dst value)) ∧
    t.frame.point.pc < (target.blocks t.currentModule).size

private theorem Cfg.copy_move (runtime : Runtime World) {s t : State World}
    (paired : Pair cfg.layout cfg.view s t) {operands : List Operand}
    (atSource : CoreToFullSsa.codeAt source s = some (.control (.retMany operands)))
    (copy : ReturnCopy cfg.layout cfg.view target s.frame.point operands) :
    cfg.TargetMove runtime s t := by
  have atTarget := cfg.targetRow paired copy.literal
  refine ⟨copy.dst, copy.value, ?_, ⟨operands, copy, atSource, ?_, ?_, ?_⟩, ?_⟩
  · change (match CoreToFullSsa.codeAt target t with
      | none => TracedStep.stuck
      | some row => exec runtime target t row) = _
    rw [atTarget]
    rfl
  · simpa only [State.advance, State.withRegs, State.atPc] using congrArg (· + 1) paired.pc
  · simp [State.advance, State.withRegs, State.atPc, RegFile.write]
  · rw [← paired.pc]
    exact (paired.withRegs (copy.write _ _ paired.frame.regs) :
      Pair cfg.layout cfg.view s (t.withRegs (t.frame.regs.write copy.dst copy.value)))
  · exact (Array.getElem?_eq_some_iff.mp (show (target.blocks t.currentModule)[t.frame.point.pc]? = _ from atTarget)).1

private theorem Cfg.pending_match (runtime : Runtime World) {s t : State World}
    (pending : cfg.PendingReturn s t) :
    Match cfg.layout cfg.view (step runtime source s) (step runtime target t) := by
  obtain ⟨operands, copy, atSource, pc, written, paired⟩ := pending
  have atTarget : CoreToFullSsa.codeAt target t = some (.control (.retMany copy.result)) := by
    have sameModule : t.currentModule = s.currentModule := paired.module
    change (target.blocks t.currentModule)[t.frame.point.pc]? = _
    rw [sameModule, pc]
    exact copy.returned
  change Match cfg.layout cfg.view
    (match CoreToFullSsa.codeAt source s with | none => .stuck | some row => exec runtime source s row)
    (match CoreToFullSsa.codeAt target t with | none => .stuck | some row => exec runtime target t row)
  rw [atSource, atTarget]
  simp only [exec, execTerm]
  cases found : copy.result.mapM (Operand.read t.frame.regs) with
  | none => exact ViewLock.LockStep.stuck _
  | some results =>
    rw [copy.read _ _ paired.frame.regs written results found]
    exact paired.returnValues paired.plain results

private theorem Cfg.local_match {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    (lowered : CoreToFullSsa.program core external = some source) (runtime : Runtime World) {s t : State World}
    (paired : Pair cfg.layout cfg.view s t) :
    Match cfg.layout cfg.view (step runtime source s) (step runtime target t) ∨
    cfg.TargetMove runtime s t ∨
    ∃ value dst, step runtime source s = .next [] (s.advance.withRegs (s.frame.regs.write dst value)) ∧
      Pair cfg.layout cfg.view (s.advance.withRegs (s.frame.regs.write dst value)) t := by
  cases atSource : (source.blocks s.currentModule)[s.frame.point.pc]? with
  | none =>
    have atTarget := cfg.targetRow paired (cfg.outside s.frame.point atSource)
    left
    exact (show step runtime target t = .stuck from by
      unfold step
      rw [show (target.blocks t.currentModule)[t.frame.point.pc]? = none from atTarget]) ▸
        ViewLock.LockStep.stuck _
  | some row =>
    have checked := cfg.rows s.frame.point row atSource
    cases checked with
    | retained read checks emitted =>
      have atTarget := cfg.targetRow paired emitted
      left
      change Match cfg.layout cfg.view
        (match CoreToFullSsa.codeAt source s with | none => .stuck | some row => exec runtime source s row)
        (match CoreToFullSsa.codeAt target t with | none => .stuck | some row => exec runtime target t row)
      rw [show CoreToFullSsa.codeAt source s = some row from atSource, atTarget]
      exact paired.block runtime cfg.exportsRel cfg.funsRel
        (ViewLock.moved_rewrite _ _ (reference_code_shape lowered atSource))
        (checks.landing paired)
    | @tuple args dst emitted fallthrough transfer =>
      left
      have atTarget := cfg.targetRow paired emitted
      change Match cfg.layout cfg.view
        (match CoreToFullSsa.codeAt source s with | none => .stuck | some row => exec runtime source s row)
        (match CoreToFullSsa.codeAt target t with | none => .stuck | some row => exec runtime target t row)
      rw [show CoreToFullSsa.codeAt source s = _ from atSource, atTarget]
      simp only [exec, execPrim]
      cases reads : args.mapM (Operand.read t.frame.regs) with
      | none => exact ViewLock.LockStep.stuck _
      | some values =>
        obtain ⟨original, regs⟩ := transfer _ _ paired.frame.regs values reads
        simp only [original, Sroa.reconstruct_tuple]
        change [] = [] ∧ Pair cfg.layout cfg.view
          (s.advance.withRegs (s.frame.regs.write dst (.tuple values)))
          (t.advance.withRegs (t.frame.regs.write dst (.tuple values)))
        exact ⟨rfl, by
          simpa only [State.advance, State.withRegs, State.atPc] using
            paired.goto (pc := s.frame.point.pc + 1) (pc' := t.frame.point.pc + 1)
              (by simp only [relocated, PcLayout.point, paired.pc, State.currentModule, fallthrough]) regs nofun⟩
    | @branch cond yes no cond' yes' no' emitted condition left right =>
      left
      have atTarget := cfg.targetRow paired emitted
      change Match cfg.layout cfg.view
        (match CoreToFullSsa.codeAt source s with | none => .stuck | some row => exec runtime source s row)
        (match CoreToFullSsa.codeAt target t with | none => .stuck | some row => exec runtime target t row)
      rw [show CoreToFullSsa.codeAt source s = _ from atSource, atTarget]
      simp only [exec, execTerm]
      cases found : cond'.read t.frame.regs with
      | none => exact ViewLock.LockStep.stuck _
      | some value =>
        cases value <;> try exact ViewLock.LockStep.stuck _
        case bool choose =>
          rw [condition _ _ paired.frame.regs choose found]
          cases choose
          · exact right.matches runtime paired
          · exact left.matches runtime paired
    | @projection input index dst samePc read =>
      right
      right
      obtain ⟨values, value, original, element, regs⟩ := read _ _ paired.frame.regs
      refine ⟨value, dst, ?_, ⟨⟨?_, paired.frame.module, regs, paired.frame.handlers,
        paired.frame.targetHandlers⟩, paired.stack, paired.process, paired.saved, paired.savedTarget⟩⟩
      · unfold step
        rw [atSource]
        have reads : [input].mapM (Operand.read s.frame.regs) = some [.tuple values] := by simp [original]
        simp only [exec, execPrim, reads, Sroa.project_tuple runtime s.currentModule s.process element]
        rfl
      · simpa only [relocated, State.advance, State.withRegs, State.atPc, PcLayout.point, samePc] using paired.frame.point

    | @literal dst value emitted fallthrough write =>
      left
      have atTarget := cfg.targetRow paired emitted
      change Match cfg.layout cfg.view
        (match CoreToFullSsa.codeAt source s with | none => .stuck | some row => exec runtime source s row)
        (match CoreToFullSsa.codeAt target t with | none => .stuck | some row => exec runtime target t row)
      rw [show CoreToFullSsa.codeAt source s = _ from atSource, atTarget]
      change [] = [] ∧ Pair cfg.layout cfg.view
        (s.advance.withRegs (s.frame.regs.write dst value))
        (t.advance.withRegs (t.frame.regs.write dst value))
      exact ⟨rfl, by
        simpa only [State.advance, State.withRegs, State.atPc] using
          paired.goto (pc := s.frame.point.pc + 1) (pc' := t.frame.point.pc + 1)
            (by simp only [relocated, PcLayout.point, paired.pc, State.currentModule, fallthrough])
            (write _ _ paired.frame.regs) nofun⟩
    | returnCopy copy => exact .inr (.inl (cfg.copy_move runtime paired atSource copy))

private theorem Cfg.replay {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    (lowered : CoreToFullSsa.program core external = some source) (runtime : Runtime World)
    {s t : State World} (paired : Pair cfg.layout cfg.view s t ∨ cfg.PendingReturn s t) :
    ∃ n ready, Segment (step runtime source) s n [] ready ∧
      (Match cfg.layout cfg.view (step runtime source ready) (step runtime target t) ∨ cfg.TargetMove runtime ready t) := by
  have replay (fuel : Nat) : ∀ {s t : State World}, Pair cfg.layout cfg.view s t →
      (source.blocks s.currentModule).size - s.frame.point.pc ≤ fuel →
      ∃ n ready, Segment (step runtime source) s n [] ready ∧
        (Match cfg.layout cfg.view (step runtime source ready) (step runtime target t) ∨ cfg.TargetMove runtime ready t) := by
    induction fuel with
    | zero =>
      intro s t related bound
      have empty : (source.blocks s.currentModule)[s.frame.point.pc]? = none :=
        Array.getElem?_eq_none (by omega)
      have absent := cfg.targetRow related (cfg.outside s.frame.point empty)
      refine ⟨0, s, .nil _, .inl ?_⟩
      change Match cfg.layout cfg.view (step runtime source s)
        (match CoreToFullSsa.codeAt target t with | none => .stuck | some row => exec runtime target t row)
      rw [absent]
      exact ViewLock.LockStep.stuck _
    | succ fuel ih =>
      intro s t related bound
      rcases cfg.local_match lowered runtime related with lock | copy | ⟨_, _, quiet, next⟩
      · exact ⟨0, s, .nil _, .inl lock⟩
      · exact ⟨0, s, .nil _, .inr copy⟩
      · obtain ⟨n, ready, segment, lock⟩ := ih next (by
          change (source.blocks s.currentModule).size - (s.frame.point.pc + 1) ≤ fuel
          omega)
        exact ⟨n + 1, ready, .cons quiet segment, lock⟩
  rcases paired with entry | copied
  · exact replay _ entry (Nat.le_refl _)
  · exact ⟨0, s, .nil _, .inl (cfg.pending_match runtime copied)⟩

private def Cfg.simulation (cfg : Cfg source target) {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    (lowered : CoreToFullSsa.program core external = some source) (runtime : Runtime World) :
    StutteringSimulation (step runtime target) (step runtime source) where
  related := fun t s => Pair cfg.layout cfg.view s t ∨ cfg.PendingReturn s t
  rank := fun t _ => (target.blocks t.currentModule).size - t.frame.point.pc
  continuing := by
    intro t s paired output next ran
    obtain ⟨n, ready, silentPath, lock | ⟨dst, value, quiet, landed, inside⟩⟩ := cfg.replay lowered runtime paired
    · rw [ran] at lock
      generalize found : step runtime source ready = result at lock
      cases result <;> simp only [Match, LockStep] at lock
      case next trace state =>
        have kept : Segment (step runtime source) ready 1 trace state := by
          simpa only [List.append_nil] using Segment.cons found (.nil state)
        refine ⟨n + 1, trace, state, ?_, .inl lock.2, lock.1, by omega⟩
        simpa only [List.nil_append] using silentPath.append kept
    · rw [quiet] at ran
      cases ran
      exact ⟨n, [], ready, silentPath, .inr landed, rfl, fun _ => by
        change (target.blocks t.currentModule).size - (t.frame.point.pc + 1) <
          (target.blocks t.currentModule).size - t.frame.point.pc
        omega⟩
  finished := by
    intro t s paired output final ran
    obtain ⟨n, ready, silentPath, lock | ⟨_, _, quiet, _, _⟩⟩ := cfg.replay lowered runtime paired
    · rw [ran] at lock
      generalize found : step runtime source ready = result at lock
      cases result <;> simp only [Match, LockStep] at lock
      case done trace result =>
        exact ⟨n, [], trace, ready, silentPath, lock.2 ▸ found, lock.1⟩
    · rw [quiet] at ran
      cases ran
  suspended := by
    intro t s paired output next ran
    obtain ⟨n, ready, silentPath, lock | ⟨_, _, quiet, _, _⟩⟩ := cfg.replay lowered runtime paired
    · rw [ran] at lock
      generalize found : step runtime source ready = result at lock
      cases result <;> simp only [Match, LockStep] at lock
      case blocked trace state =>
        exact ⟨n, [], trace, ready, state, silentPath, found, .inl lock.2, lock.1⟩
    · rw [quiet] at ran
      cases ran

theorem Cfg.stage (cfg : Cfg source target) {contract : ProgramPassContract} {p q : BeamcCore.Opt.ssa.SsaProgram}
    {external : Exports} (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target) :
    ProductionOptStage contract source target := by
  refine ⟨fun runtime _ => Gvn.linkedProgramSoundUnder (external := external) cfg.layout after
    ⟨cfg.exports, cfg.funs, cfg.atoms⟩ (cfg.simulation before runtime) ?_⟩
  intro call process t s _ targetEntry sourceEntry
  have moved := cfg.layout.exportedCall_entry call cfg.exports
  rw [targetEntry, sourceEntry, Option.map_some] at moved
  cases Option.some.inj moved
  have entry : ∃ pc, source.exports call.modAtom call.funAtom call.args.length = .function pc ∧
      s = ⟨call.modAtom, pc⟩ := by
    unfold ExportedCall.entry at sourceEntry
    split at sourceEntry
    · split at sourceEntry
      · next pc found => exact ⟨pc, found, (Option.some.inj sourceEntry).symm⟩
      · cases sourceEntry
    · cases sourceEntry
  obtain ⟨pc, found, rfl⟩ := entry
  exact .inl ⟨⟨rfl, rfl, cfg.exportEntry _ _ _ _ found call.args, rfl, rfl⟩,
    ⟨false, .nil, nofun⟩, rfl, by simp [State.initial], by simp [State.initial]⟩

end BeamcProofs.Opt.Extracted.StaticCfg

namespace BeamcProofs.Opt.Extracted.SroaPhis

open BeamcProofs.Spec FullMachine FullSsa FullPassSound

variable {source target : Program}

open Aeneas Aeneas.Std Result BeamcCore.Opt

/-- A checked derivation follows the recorded production iterations in order.
Each step starts and ends at the actual lowered programs in that iteration. -/
inductive CheckedHistory {fi : Usize} {p : ssa.SsaProgram} {facts : opt.facts.Facts}
    (external : Exports) (source : Program) :
    {q : ssa.SsaProgram} → {next : opt.facts.Facts} → {count : U32} →
      History fi p facts q next count → Program → Prop where
  | start : CheckedHistory external source .start source
  | append {q r f g n m} {prior : History fi p facts q f n}
      {round : Round fi q r f g} {advance : n + 1#u32 = ok m} {mid target : Program}
      (earlier : CheckedHistory external source prior mid)
      (before : CoreToFullSsa.program q external = some mid)
      (after : CoreToFullSsa.program r external = some target)
      (check : StaticCfg.Cfg mid target) :
      CheckedHistory external source (.append prior round advance) target

theorem CheckedHistory.stage {contract : ProgramPassContract} {fi : Usize}
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {count : U32}
    {record : History fi p facts q next count} {external : Exports}
    (checks : CheckedHistory external source record target) :
    ProductionOptStage contract source target := by
  induction checks with
  | start => exact .ofIdentity contract rfl
  | append _ before after check ih =>
    exact ⟨fun runtime valid => (ih.sound runtime valid).trans ((check.stage before after).sound runtime valid)⟩

end BeamcProofs.Opt.Extracted.SroaPhis


namespace BeamcProofs.Opt.Extracted.ScalarPre

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa FullPassSound Gvn Fold UnboxScalar
open Pipeline (replaceFunction function_writeback)

structure Execution (p q : ssa.SsaProgram) (fi : Usize) (facts next : opt.facts.Facts) where
  compared : ssa.SsaProgram
  comparisonInput : opt.facts.Facts
  comparisonFacts : opt.facts.Facts
  comparisons : U32
  reset : opt.facts.Facts.reset_exec_one facts p fi = ok comparisonInput
  compare : opt.fold.canon_cmps p fi comparisonInput = ok (comparisons, compared, comparisonFacts)
  foldInput : opt.facts.Facts
  progress : Bool
  fixpoint : opt.fold.local_fixpoint compared fi comparisonFacts = ok (progress, foldInput)
  folded : ssa.SsaProgram
  foldFacts : opt.facts.Facts
  fold : opt.fold.fold_function compared fi foldInput false = ok (folded, foldFacts)
  firstOriginal : ssa.SsaFunction
  firstClean : ssa.SsaFunction
  firstSelected : folded.functions.val[fi.val]? = some firstOriginal
  cleanupFirst : opt.rewrite.cleanup firstOriginal = ok firstClean
  phiProgram : ssa.SsaProgram
  phiFacts : opt.facts.Facts
  phiCount : U32
  phis : opt.sroa.sroa_phis (replaceFunction folded fi firstClean) fi foldFacts =
    ok (phiCount, phiProgram, phiFacts)
  unboxed : ssa.SsaProgram
  unboxCount : U32
  unbox : opt.unbox.unbox phiProgram fi phiFacts = ok (unboxCount, unboxed, next)
  secondOriginal : ssa.SsaFunction
  secondClean : ssa.SsaFunction
  secondSelected : unboxed.functions.val[fi.val]? = some secondOriginal
  cleanupSecond : opt.rewrite.cleanup secondOriginal = ok secondClean
  install : q = replaceFunction unboxed fi secondClean

theorem execution {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {stats final : opt.OptStats} (ran : opt.scalar_pre p facts fi stats = ok (q, next, final)) :
    Nonempty (Execution p q fi facts next) := by
  unfold opt.scalar_pre at ran
  obtain ⟨_, reset, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _, _⟩, compare, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, fixed, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, folded, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, read, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨firstSelected, rfl⟩ := function_writeback read
  obtain ⟨_, firstClean, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _, _⟩, phis, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _, _⟩, unbox, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, read, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨secondSelected, rfl⟩ := function_writeback read
  obtain ⟨_, secondClean, saved⟩ := (bind_eq_ok _ _ _).mp ran
  cases ok_injective saved
  exact ⟨⟨_, _, _, _, reset, compare, _, _, fixed, _, _, folded, _, _, firstSelected, firstClean,
    _, _, _, phis, _, _, unbox, _, _, secondSelected, secondClean, rfl⟩⟩

private theorem no_phi_edit {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (ran : opt.sroa.sroa_phis p fi facts = ok (0#u32, q, next)) : q = p := by
  have history := SroaPhis.production ran
  cases history with
  | start => rfl
  | @append _ _ _ _ priorCount _ _ _ advanced =>
    have impossible := UScalar.add_equiv priorCount 1#u32
    rw [advanced] at impossible
    simp at impossible

structure FoldChecks (p q : ssa.SsaProgram) (fi : Usize) (facts : opt.facts.Facts) where
  original : ssa.SsaFunction
  selected : p.functions.val[fi.val]? = some original
  witnesses : Slice witness.FuncFactsWitness
  declarations : Dce.checkClosureDeclarations p q = true
  checked : opt.facts.check p witnesses = ok facts
  structural : opt.wf.check_program p = ok (.Ok ())
  bounds : FactReadScope.IndexBounds p
  shapes : FoldEntryShapes p
  static : StaticReplayProgram p
  ranges : FactsWellFormed facts
  literal : LiteralFoldInput original

structure UnboxChecks (p : ssa.SsaProgram) (fi : Usize) (facts : opt.facts.Facts)
    (external : Exports) where
  original : ssa.SsaFunction
  selected : p.functions.val[fi.val]? = some original
  mid : ssa.SsaProgram
  middle : ssa.SsaFunction
  middleSelected : mid.functions.val[fi.val]? = some middle
  midFacts : opt.facts.Facts
  middleCode : Program
  lowered : CoreToFullSsa.program mid external = some middleCode
  ints : U32
  conv : U32
  sqrt : U32
  trunc : U32
  integerRun : opt.unbox.unbox_ints p fi facts = ok (ints, mid, midFacts)
  conversion : opt.unbox.unbox_float_conv mid fi midFacts = ok (conv, mid, midFacts)
  squareRoot : opt.unbox.unbox_sqrt mid fi midFacts = ok (sqrt, mid, midFacts)
  truncation : opt.unbox.unbox_trunc mid fi midFacts = ok (trunc, mid, midFacts)
  initial : VerifiedLayout p fi original external
  intermediate : VerifiedLayout mid fi middle external
  verified : ssa.verify.verify_code middle = ok 0#u8
  indices : FunctionIds mid
  bounds : FactReadScope.IndexBounds p
  structural : opt.wf.check_program p = ok (.Ok ())
  witnesses : Slice witness.FuncFactsWitness
  checked : opt.facts.check p witnesses = ok facts
  static : StaticReplayProgram p
  noBitOrFix : NoBitOrFix original facts fi

inductive PhiChecks {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (phases : Execution p q fi facts next) (external : Exports) (source : Program) : Prop where
  | unchanged (zero : phases.phiCount = 0#u32)
  | split (positive : phases.phiCount ≠ 0#u32) (code : Program)
      (lowered : CoreToFullSsa.program phases.phiProgram external = some code)
      (checked : SroaPhis.CheckedHistory external source (SroaPhis.production phases.phis) code)

inductive CleanupChecks (p : ssa.SsaProgram) (fi : Usize)
    (f g : ssa.SsaFunction) (external : Exports) (source : Program) : Prop where
  | phases (checked : ∀ run : Cleanup.Execution f g, Cleanup.StaticInput p fi run external source)

/-- Static checks for each phase in the recorded pre-pass. The phi check
starts at the lowering produced by the first cleanup. -/
structure StaticInput {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (phases : Execution p q fi facts next) (external : Exports) where
  foldedCode : Program
  firstCleanCode : Program
  unboxedCode : Program
  foldedLowered : CoreToFullSsa.program phases.folded external = some foldedCode
  firstCleanLowered : CoreToFullSsa.program (replaceFunction phases.folded fi phases.firstClean)
    external = some firstCleanCode
  unboxedLowered : CoreToFullSsa.program phases.unboxed external = some unboxedCode
  fold : phases.compared ≠ phases.folded → FoldChecks phases.compared phases.folded fi phases.foldInput
  cleanupFirst : phases.firstOriginal ≠ phases.firstClean →
    CleanupChecks phases.folded fi phases.firstOriginal phases.firstClean external foldedCode
  phis : PhiChecks phases external firstCleanCode
  unbox : phases.phiProgram ≠ phases.unboxed → UnboxChecks phases.phiProgram fi phases.phiFacts external
  cleanupSecond : phases.secondOriginal ≠ phases.secondClean →
    CleanupChecks phases.unboxed fi phases.secondOriginal phases.secondClean external unboxedCode

private theorem clean_stage {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f g : ssa.SsaFunction} {external : Exports}
    {source target : Program} (selected : p.functions.val[fi.val]? = some f)
    (run : opt.rewrite.cleanup f = ok g)
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program (replaceFunction p fi g) external = some target)
    (outside : (∀ m n a pc, external m n a ≠ .function pc))
    (checks : f ≠ g → CleanupChecks p fi f g external source) :
    ProductionOptStage contract source target := by
  by_cases same : f = g
  · subst g
    rw [Cleanup.replace_self selected, before] at after
    exact .ofIdentity contract (Option.some.inj after)
  · cases checks same with
    | phases checked => exact .ofCleanupStatic run selected before after outside checked

theorem stage {contract : ProgramPassContract} {p q : ssa.SsaProgram} {fi : Usize}
    {external : Exports} {source target : Program} {facts next : opt.facts.Facts}
    (phases : Execution p q fi facts next) (checks : StaticInput phases external)
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target)
    (outside : (∀ m n a pc, external m n a ≠ .function pc)) :
    ProductionOptStage contract source target := by
  have compared := (CanonCmps.unchanged_on_projection phases.compare before).1
  have comparedLowered : CoreToFullSsa.program phases.compared external = some source :=
    compared.symm ▸ before
  have fold : ProductionOptStage contract source checks.foldedCode := by
    by_cases same : phases.compared = phases.folded
    · exact .ofIdentity contract (Option.some.inj ((same ▸ comparedLowered).symm.trans checks.foldedLowered))
    · let domain := checks.fold same
      exact .ofFoldLiteralInputs phases.fold domain.selected comparedLowered checks.foldedLowered
        outside domain.declarations domain.checked domain.structural domain.bounds domain.shapes
        domain.static domain.ranges domain.literal
  have first : ProductionOptStage contract checks.foldedCode checks.firstCleanCode :=
    clean_stage phases.firstSelected phases.cleanupFirst checks.foldedLowered checks.firstCleanLowered
      outside checks.cleanupFirst
  obtain ⟨phiCode, phiLowered, phis⟩ :
      ∃ code, CoreToFullSsa.program phases.phiProgram external = some code ∧
        ProductionOptStage contract checks.firstCleanCode code := by
    cases checks.phis with
    | unchanged zero =>
      have phiSame := no_phi_edit (zero ▸ phases.phis)
      exact ⟨checks.firstCleanCode, phiSame.symm ▸ checks.firstCleanLowered, .ofIdentity contract rfl⟩
    | split _ code lowered checked => exact ⟨code, lowered, checked.stage⟩
  have unbox : ProductionOptStage contract phiCode checks.unboxedCode := by
    by_cases same : phases.phiProgram = phases.unboxed
    · exact .ofIdentity contract (Option.some.inj ((same ▸ phiLowered).symm.trans checks.unboxedLowered))
    · let domain := checks.unbox same
      exact .ofUnboxStaticReplay phases.unbox domain.selected domain.integerRun domain.middleSelected
        domain.conversion domain.squareRoot domain.truncation phiLowered domain.lowered checks.unboxedLowered
        domain.initial domain.intermediate domain.verified domain.indices domain.bounds domain.structural
        domain.checked (fun m n a pc found => (outside m n a pc found).elim) domain.static domain.noBitOrFix
  have second : ProductionOptStage contract checks.unboxedCode target :=
    clean_stage phases.secondSelected phases.cleanupSecond checks.unboxedLowered (phases.install ▸ after)
      outside checks.cleanupSecond
  exact ⟨fun runtime valid => (fold.sound runtime valid).trans
    ((first.sound runtime valid).trans
      ((phis.sound runtime valid).trans ((unbox.sound runtime valid).trans (second.sound runtime valid))))⟩

inductive RecordedChecks {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (phases : Execution p q fi facts next) (external : Exports) : Prop where
  | full (checks : StaticInput phases external)

theorem RecordedChecks.stage {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {phases : Execution p q fi facts next} {external : Exports}
    (checked : RecordedChecks phases external) {source target : Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc) :
    ProductionOptStage contract source target := by
  cases checked with
  | full checks => exact ScalarPre.stage phases checks before after outside

end BeamcProofs.Opt.Extracted.ScalarPre

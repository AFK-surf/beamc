import BeamcProofs.Opt.Extracted.CanonCmpsRefinement
import BeamcProofs.Opt.Extracted.CleanupStaticStage
import BeamcProofs.Opt.Extracted.FoldLiteralStage
import BeamcProofs.Opt.Extracted.SroaPhisProduction
import BeamcProofs.Opt.Extracted.SroaSimulation
import BeamcProofs.Opt.Extracted.SroaViewTerm
import BeamcProofs.Opt.Extracted.UnboxStaticReplay
import BeamcProofs.Opt.Extracted.ValidatedSteps
import BeamcProofs.Opt.Extracted.ExportsKept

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

/-- A source edge inside an inlined callee and its renamed copy. -/
structure InnerEdge (place : Nat → Nat) (inside : Nat → Prop) (inner : Nat → RegFile → RegFile → Prop)
    (keep : RegFile → RegFile → Prop) (pc : Nat) (source target : Edge) : Prop where
  destination : target.target = place source.target
  landing : inside source.target
  bindings : ∀ tr sr, inner pc tr sr → ∀ tv, readArguments tr target.arguments = some tv →
    ∃ sv, readArguments sr source.arguments = some sv ∧
      inner source.target (writeArguments tr tv) (writeArguments sr sv)
  kept : ∀ tr cr tv, keep tr cr → readArguments tr target.arguments = some tv →
    keep (writeArguments tr tv) cr

/-- A callee row and its copy at `place pc` in the caller. The copy writes
renamed registers. `keep` relates the caller's registers to the frame saved
by the source call, and a return becomes a jump to the caller's resumption. -/
inductive InnerRow (target : Program) (m : Nat) (place : Nat → Nat) (inside : Nat → Prop)
    (inner : Nat → RegFile → RegFile → Prop) (keep : RegFile → RegFile → Prop)
    (resume : Nat) (resumeView : RegFile → RegFile → Prop) (dsts : List Nat) (pc : Nat) : Block → Prop
  | prim {body : PrimBlock} (args : List Operand) (outs : List Nat)
      (emitted : (target.blocks m)[place pc]? =
        some (.prim ⟨body.op, args, outs, body.failBlock.map place⟩))
      (reads : ∀ tr sr, inner pc tr sr → ∀ values, args.mapM (Operand.read tr) = some values →
        body.args.mapM (Operand.read sr) = some values)
      (lengths : outs.length = body.replacements.length)
      (fallthrough : place (pc + 1) = place pc + 1) (continues : inside (pc + 1))
      (writes : ∀ tr sr, inner pc tr sr → ∀ defs : List FullVal, defs.length = outs.length →
        inner (pc + 1) (writeArguments tr (outs.zip defs)) (writeArguments sr (body.replacements.zip defs)))
      (kept : ∀ tr cr (defs : List FullVal), keep tr cr → keep (writeArguments tr (outs.zip defs)) cr)
      (exit : ∀ fb, body.failBlock = some fb → inside fb ∧ ∀ tr sr, inner pc tr sr → inner fb tr sr) :
      InnerRow target m place inside inner keep resume resumeView dsts pc (.prim body)
  | branch {cond : Operand} {yes no : Edge} (cond' : Operand) (yes' no' : Edge)
      (emitted : (target.blocks m)[place pc]? = some (.control (.condBr cond' yes' no')))
      (condition : ∀ tr sr, inner pc tr sr → ∀ b, cond'.read tr = some (.bool b) → cond.read sr = some (.bool b))
      (left : InnerEdge place inside inner keep pc yes yes') (right : InnerEdge place inside inner keep pc no no') :
      InnerRow target m place inside inner keep resume resumeView dsts pc (.control (.condBr cond yes no))
  | check {cost : Nat}
      (emitted : (target.blocks m)[place pc]? = some (.control (.checkReductions cost)))
      (fallthrough : place (pc + 1) = place pc + 1) (continues : inside (pc + 1))
      (stay : ∀ tr sr, inner pc tr sr → inner (pc + 1) tr sr) :
      InnerRow target m place inside inner keep resume resumeView dsts pc (.control (.checkReductions cost))
  | exit {operands : List Operand} (edge : Edge)
      (emitted : (target.blocks m)[place pc]? = some (.control (.condBr (.constant (.bool true)) edge edge)))
      (destination : edge.target = resume)
      (returns : ∀ tr sr cr, inner pc tr sr → keep tr cr → ∀ pairs, readArguments tr edge.arguments = some pairs →
        ∃ values, operands.mapM (Operand.read sr) = some values ∧
          ∃ restored, cr.writeMany dsts values = some restored ∧ resumeView (writeArguments tr pairs) restored) :
      InnerRow target m place inside inner keep resume resumeView dsts pc (.control (.retMany operands))

/-- The callee rows reachable from one inline site, their copies in the
caller and the register relations between the two frames. -/
structure InlineRegion (source target : Program) (layout : PcLayout) (view : RegisterView)
    (m call : Nat) (dsts : List Nat) where
  place : Nat → Nat
  inside : Nat → Prop
  inner : Nat → RegFile → RegFile → Prop
  keep : RegFile → RegFile → Prop
  rows : ∀ pc, inside pc → ∃ row, (source.blocks m)[pc]? = some row ∧
    InnerRow target m place inside inner keep (layout m (call + 1)) (view ⟨m, call + 1⟩) dsts pc row

/-- Check against the real lowered code. Retained rows use the ordinary
evaluator with relocated PCs and substituted operands. -/
inductive Row (layout : PcLayout) (view : RegisterView) (source target : Program) (point : Point) : Block → Prop
  | retained {row : Block} (read : Operand → Operand) (checks : Retained layout view point read row)
      (emitted : (target.blocks point.modAtom)[layout point.modAtom point.pc]? =
        some (rewriteBlock (layout point.modAtom) read row)) : Row layout view source target point row
  | tuple {args : List Operand} {dst : Nat}
      (emitted : (target.blocks point.modAtom)[layout point.modAtom point.pc]? =
        some (.prim ⟨.makeTuple, args, [dst], none⟩))
      (fallthrough : layout point.modAtom (point.pc + 1) = layout point.modAtom point.pc + 1)
      (transfer : ∀ tr sr, view point tr sr → ∀ values, args.mapM (Operand.read tr) = some values →
        args.mapM (Operand.read sr) = some values ∧
        view ⟨point.modAtom, point.pc + 1⟩ (tr.write dst (.tuple values)) (sr.write dst (.tuple values))) :
      Row layout view source target point (.prim ⟨.makeTuple, args, [dst], none⟩)
  | branch {cond : Operand} {yes no : Edge} (cond' : Operand) (yes' no' : Edge)
      (emitted : (target.blocks point.modAtom)[layout point.modAtom point.pc]? = some (.control (.condBr cond' yes' no')))
      (condition : ∀ tr sr, view point tr sr → ∀ b, cond'.read tr = some (.bool b) → cond.read sr = some (.bool b))
      (left : SplitEdge layout view point yes yes') (right : SplitEdge layout view point no no') :
      Row layout view source target point (.control (.condBr cond yes no))
  | projection {input : Operand} {index dst : Nat}
      (samePc : layout point.modAtom (point.pc + 1) = layout point.modAtom point.pc)
      (read : ∀ tr sr, view point tr sr → ∃ values value,
        input.read sr = some (.tuple values) ∧ values[index]? = some value ∧
        view ⟨point.modAtom, point.pc + 1⟩ tr (sr.write dst value)) :
      Row layout view source target point (.prim ⟨.tupleGet index, [input], [dst], none⟩)
  | literal {dst : Nat} {value : FullVal}
      (emitted : (target.blocks point.modAtom)[layout point.modAtom point.pc]? =
        some (.prim ⟨.move, [.constant value], [dst], none⟩))
      (fallthrough : layout point.modAtom (point.pc + 1) = layout point.modAtom point.pc + 1)
      (write : ∀ tr sr, view point tr sr →
        view ⟨point.modAtom, point.pc + 1⟩ (tr.write dst value) (sr.write dst value)) :
      Row layout view source target point (.prim ⟨.move, [.constant value], [dst], none⟩)
  | returnCopy {operands : List Operand} (copy : ReturnCopy layout view target point operands) :
      Row layout view source target point (.control (.retMany operands))
  | inline {callee : Nat} {operands : List Operand} {dsts : List Nat}
      (region : InlineRegion source target layout view point.modAtom point.pc dsts) (edge : Edge) (start : Nat)
      (emitted : (target.blocks point.modAtom)[layout point.modAtom point.pc]? =
        some (.control (.condBr (.constant (.bool true)) edge edge)))
      (entry : start = callee ∨ ∃ cost, (source.blocks point.modAtom)[callee]? =
        some (.control (.checkReductions cost)) ∧ start = callee + 1)
      (lands : edge.target = region.place start) (landing : region.inside start)
      (enter : ∀ tr sr, view point tr sr → ∀ pairs, readArguments tr edge.arguments = some pairs →
        ∃ values, operands.mapM (Operand.read sr) = some values ∧
          region.inner start (writeArguments tr pairs) (fun i => values[i]?) ∧
          region.keep (writeArguments tr pairs) sr) :
      Row layout view source target point (.control (.callDirect callee operands (.keepMany dsts)))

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
  rows : ∀ (point : Point) row, (source.blocks point.modAtom)[point.pc]? = some row → Row layout view source target point row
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
  refine ⟨?_, by rw [cfg.funs]; exact PcLayout.closure_signatures _ _⟩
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

/-- The source runs an inlined callee above the saved caller. The target
runs the copied rows in the caller frame, and the frames below agree. -/
structure InnerAt {layout : PcLayout} {view : RegisterView} {source target : Program} {m call : Nat}
    {dsts : List Nat} (region : InlineRegion source target layout view m call dsts)
    (saved : Continuation) (rest : List Continuation) (s t : State World) : Prop where
  module : s.frame.point.modAtom = m
  inside : region.inside s.frame.point.pc
  point : t.frame.point = ⟨m, region.place s.frame.point.pc⟩
  regs : region.inner s.frame.point.pc t.frame.regs s.frame.regs
  handlers : s.frame.handlers = []
  targetHandlers : t.frame.handlers = []
  stack : s.stack = saved :: rest
  resume : saved.frame.point = ⟨m, call + 1⟩
  returns : saved.workerDsts = some dsts
  savedHandlers : saved.frame.handlers = []
  keep : region.keep t.frame.regs saved.frame.regs
  below : ViewLock.Stack (relocated layout) view (fun _ => False) (fun _ _ => False) (fun _ => False)
    false rest t.stack
  process : ProgramSimulation.SameProcess s.process t.process
  restHandlers : ∀ c ∈ rest, c.frame.handlers = [] ∧ c.callHandler = none
  targetSaved : ∀ c ∈ t.stack, c.frame.handlers = [] ∧ c.callHandler = none
  savedPlain : saved.callHandler = none

def Inner (layout : PcLayout) (view : RegisterView) (source target : Program) (s t : State World) : Prop :=
  ∃ (m call : Nat) (dsts : List Nat) (region : InlineRegion source target layout view m call dsts)
    (saved : Continuation) (rest : List Continuation), InnerAt region saved rest s t

/-- One step of each run for the inline relation. -/
def Lock (related : State World → State World → Prop) :
    TracedStep (State World) → TracedStep (State World) → Prop
  | .next a s', .next b t' => eraseInternalEvents a = eraseInternalEvents b ∧ related s' t'
  | .done a f, .done b g => eraseInternalEvents a = eraseInternalEvents b ∧ f = g
  | _, .stuck => True
  | _, _ => False

theorem Lock.stuck {related : State World → State World → Prop} (x : TracedStep (State World)) :
    Lock related x .stuck := by
  cases x <;> trivial

theorem Lock.prepend {related : State World → State World → Prop} {x y : TracedStep (State World)}
    (lock : Lock related x y) {a b : Trace} (same : eraseInternalEvents a = eraseInternalEvents b) :
    Lock related (x.prepend a) (y.prepend b) := by
  cases x <;> cases y <;> simp only [Lock, TracedStep.prepend] at lock ⊢
  all_goals first
    | exact lock
    | exact ⟨by rw [eraseInternalEvents_append, eraseInternalEvents_append, same, lock.1], lock.2⟩

private theorem jump_shape (runtime : Runtime World) (s : State World) (pc : Nat) :
    ∃ trace next, jump runtime s pc = .next trace next ∧ eraseInternalEvents trace = [] ∧
      next.frame = (s.atPc pc).frame ∧ next.stack = s.stack ∧
      ProgramSimulation.SameProcess next.process s.process := by
  rw [SinkLock.jump_eq]
  split
  · exact ⟨_, _, rfl, SinkLock.charge_erased runtime s 1, rfl, rfl,
      by simp [ProgramSimulation.SameProcess, State.charge, State.atPc]⟩
  · exact ⟨[], _, rfl, rfl, rfl, rfl, rfl⟩

private theorem same_trans {p q r : Process World} (first : ProgramSimulation.SameProcess p q)
    (second : ProgramSimulation.SameProcess q r) : ProgramSimulation.SameProcess p r :=
  Eq.trans first second

private theorem same_symm {p q : Process World} (same : ProgramSimulation.SameProcess p q) :
    ProgramSimulation.SameProcess q p :=
  Eq.symm same

private theorem same_reds (p : Process World) (r : Nat) :
    ProgramSimulation.SameProcess { p with reds := r } p := by
  simp [ProgramSimulation.SameProcess]

variable {layout : PcLayout} {view : RegisterView} {m call : Nat} {dsts : List Nat}
  {region : InlineRegion source target layout view m call dsts} {saved : Continuation}
  {rest : List Continuation}

theorem InnerAt.goto {s t s' t' : State World} (h : InnerAt region saved rest s t) {pc : Nat}
    {sr tr : RegFile} (spoint : s'.frame.point = ⟨m, pc⟩) (sregs : s'.frame.regs = sr)
    (shandlers : s'.frame.handlers = []) (sstack : s'.stack = s.stack)
    (tpoint : t'.frame.point = ⟨m, region.place pc⟩) (tregs : t'.frame.regs = tr)
    (thandlers : t'.frame.handlers = []) (tstack : t'.stack = t.stack)
    (process : ProgramSimulation.SameProcess s'.process t'.process)
    (inside : region.inside pc) (regs : region.inner pc tr sr) (keep : region.keep tr saved.frame.regs) :
    InnerAt region saved rest s' t' where
  module := by rw [spoint]
  inside := by rw [spoint]; exact inside
  point := by rw [spoint, tpoint]
  regs := by rw [spoint, sregs, tregs]; exact regs
  handlers := shandlers
  targetHandlers := thandlers
  stack := sstack.trans h.stack
  resume := h.resume
  returns := h.returns
  savedHandlers := h.savedHandlers
  keep := by rw [tregs]; exact keep
  below := tstack ▸ h.below
  process := process
  restHandlers := h.restHandlers
  targetSaved := by rw [tstack]; exact h.targetSaved
  savedPlain := h.savedPlain

private theorem InnerAt.source_row {s t : State World} (h : InnerAt region saved rest s t) :
    ∃ row, (source.blocks s.currentModule)[s.frame.point.pc]? = some row ∧
      InnerRow target m region.place region.inside region.inner region.keep (layout m (call + 1))
        (view ⟨m, call + 1⟩) dsts s.frame.point.pc row := by
  obtain ⟨row, found, checked⟩ := region.rows _ h.inside
  exact ⟨row, by simpa only [State.currentModule, h.module] using found, checked⟩

private theorem InnerAt.target_row {s t : State World} (h : InnerAt region saved rest s t) {row : Block}
    (found : (target.blocks m)[region.place s.frame.point.pc]? = some row) :
    (target.blocks t.currentModule)[t.frame.point.pc]? = some row := by
  simpa only [State.currentModule, h.point] using found

private theorem InnerAt.raise {s t : State World} (h : InnerAt region saved rest s t) (exc : Exception)
    {p q : Process World} :
    Lock (fun s t => Pair layout view s t ∨ Inner layout view source target s t)
      ({ s with process := p }.raise exc) ({ t with process := q }.raise exc) := by
  have sourceSaved : ∀ c ∈ s.stack, c.frame.handlers = [] ∧ c.callHandler = none := by
    rw [h.stack]
    intro c member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨h.savedHandlers, h.savedPlain⟩
    · exact h.restHandlers c later
  simp only [State.raise, SinkLock.unwind_handlerless _ _ _ _ h.handlers sourceSaved,
    SinkLock.unwind_handlerless _ _ _ _ h.targetHandlers h.targetSaved, Lock, and_self]

private theorem InnerAt.edge (runtime : Runtime World) {s t : State World} (h : InnerAt region saved rest s t)
    {e e' : Edge} (rule : InnerEdge region.place region.inside region.inner region.keep s.frame.point.pc e e') :
    Lock (fun s t => Pair layout view s t ∨ Inner layout view source target s t)
      (execEdge runtime s e) (execEdge runtime t e') := by
  change Lock _
    (match readArguments s.frame.regs e.arguments with
     | none => .stuck
     | some args => jump runtime (s.withRegs (writeArguments s.frame.regs args)) e.target)
    (match readArguments t.frame.regs e'.arguments with
     | none => .stuck
     | some args => jump runtime (t.withRegs (writeArguments t.frame.regs args)) e'.target)
  cases read : readArguments t.frame.regs e'.arguments with
  | none => exact Lock.stuck _
  | some tv =>
    obtain ⟨sv, original, regs⟩ := rule.bindings _ _ h.regs tv read
    rw [original]
    dsimp only
    obtain ⟨st, s', sourceJump, sourceHidden, sourceFrame, sourceStack, sourceProcess⟩ :=
      jump_shape runtime (s.withRegs (writeArguments s.frame.regs sv)) e.target
    obtain ⟨tt, t', targetJump, targetHidden, targetFrame, targetStack, targetProcess⟩ :=
      jump_shape runtime (t.withRegs (writeArguments t.frame.regs tv)) e'.target
    rw [sourceJump, targetJump]
    refine ⟨sourceHidden.trans targetHidden.symm, .inr ⟨m, call, dsts, region, saved, rest, ?_⟩⟩
    refine h.goto (pc := e.target) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rule.landing regs
      (rule.kept _ _ _ h.keep read)
    · simp [sourceFrame, State.atPc, State.withRegs, ← h.module]
    · simp [sourceFrame, State.atPc, State.withRegs]
    · simp [sourceFrame, State.atPc, State.withRegs, h.handlers]
    · simp [sourceStack, State.withRegs]
    · simp [targetFrame, State.atPc, State.withRegs, h.point, rule.destination]
    · simp [targetFrame, State.atPc, State.withRegs]
    · simp [targetFrame, State.atPc, State.withRegs, h.targetHandlers]
    · simp [targetStack, State.withRegs]
    · exact same_trans sourceProcess (same_trans h.process (same_symm targetProcess))

theorem InnerAt.lock (runtime : Runtime World) {s t : State World} (h : InnerAt region saved rest s t) :
    Lock (fun s t => Pair layout view s t ∨ Inner layout view source target s t)
      (step runtime source s) (step runtime target t) := by
  obtain ⟨row, sourceRow, checked⟩ := h.source_row
  cases checked with
  | @prim body args outs emitted reads lengths fallthrough continues writes kept exit =>
    have targetRow := h.target_row emitted
    unfold step
    rw [sourceRow, targetRow]
    simp only [exec, execPrim]
    cases readArgs : args.mapM (Operand.read t.frame.regs) with
    | none => exact Lock.stuck _
    | some values =>
      rw [reads _ _ h.regs values readArgs]
      dsimp only
      have sameModule : t.currentModule = s.currentModule := by
        simp only [State.currentModule, h.point, h.module]
      have budget := BeamcProofs.Opt.FullPassSound.Licm.primitive_budget runtime s.currentModule t.process
        s.process.reds body.op values
      rw [← SinkLock.same_process_reds h.process] at budget
      rw [budget, sameModule]
      cases evaluated : body.op.eval runtime s.currentModule t.process values with
      | malformed => exact Lock.stuck _
      | values defs process trace =>
        simp only [BeamcProofs.Opt.FullPassSound.Licm.outcomeBudget, bindResults]
        by_cases sized : body.replacements.length = defs.length
        · have sized' : outs.length = defs.length := lengths.trans sized
          simp only [sized, sized', ite_true]
          refine ⟨rfl, .inr ⟨m, call, dsts, region, saved, rest, ?_⟩⟩
          refine h.goto (pc := s.frame.point.pc + 1) ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ continues
            (writes _ _ h.regs defs sized'.symm) (kept _ _ defs h.keep)
          · simp [State.advance, State.atPc, State.withRegs, h.module]
          · simp [State.advance, State.atPc, State.withRegs, h.handlers]
          · simp [State.advance, State.atPc, State.withRegs, h.point, fallthrough]
          · simp [State.advance, State.atPc, State.withRegs, h.targetHandlers]
          · exact same_reds process s.process.reds
        · have sized' : ¬outs.length = defs.length := fun same => sized (lengths.symm.trans same)
          simp only [sized', ite_false]
          exact Lock.stuck _
      | failed exc process trace =>
        simp only [BeamcProofs.Opt.FullPassSound.Licm.outcomeBudget]
        apply Lock.prepend _ rfl
        cases failure : body.failBlock with
        | none => exact h.raise exc
        | some fb =>
          obtain ⟨landing, carried⟩ := exit fb failure
          simp only [Option.map_some]
          obtain ⟨st, s', sourceJump, sourceHidden, sourceFrame, sourceStack, sourceProcess⟩ :=
            jump_shape runtime { s with process := { process with reds := s.process.reds } } fb
          obtain ⟨tt, t', targetJump, targetHidden, targetFrame, targetStack, targetProcess⟩ :=
            jump_shape runtime { t with process } (region.place fb)
          rw [sourceJump, targetJump]
          refine ⟨sourceHidden.trans targetHidden.symm, .inr ⟨m, call, dsts, region, saved, rest, ?_⟩⟩
          refine h.goto (pc := fb) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ landing (carried _ _ h.regs) h.keep
          · simp [sourceFrame, State.atPc, ← h.module]
          · simp [sourceFrame, State.atPc]
          · simp [sourceFrame, State.atPc, h.handlers]
          · simp [sourceStack]
          · simp [targetFrame, State.atPc, h.point]
          · simp [targetFrame, State.atPc]
          · simp [targetFrame, State.atPc, h.targetHandlers]
          · simp [targetStack]
          · exact same_trans sourceProcess (same_trans (same_reds process s.process.reds)
              (same_symm targetProcess))
  | @branch cond yes no cond' yes' no' emitted condition left right =>
    have targetRow := h.target_row emitted
    unfold step
    rw [sourceRow, targetRow]
    simp only [exec, execTerm]
    cases found : cond'.read t.frame.regs with
    | none => exact Lock.stuck _
    | some value =>
      cases value <;> try exact Lock.stuck _
      case bool choose =>
        rw [condition _ _ h.regs choose found]
        cases choose
        · exact h.edge runtime right
        · exact h.edge runtime left
  | @check cost emitted fallthrough continues stay =>
    have targetRow := h.target_row emitted
    unfold step
    rw [sourceRow, targetRow]
    simp only [exec, execTerm]
    refine ⟨(SinkLock.charge_erased runtime s cost).trans (SinkLock.charge_erased runtime t cost).symm,
      .inr ⟨m, call, dsts, region, saved, rest, ?_⟩⟩
    refine h.goto (pc := s.frame.point.pc + 1) ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ continues
      (stay _ _ h.regs) h.keep
    · simp [State.charge, State.advance, State.atPc, h.module]
    · simp [State.charge, State.advance, State.atPc, h.handlers]
    · simp [State.charge, State.advance, State.atPc, h.point, fallthrough]
    · simp [State.charge, State.advance, State.atPc, h.targetHandlers]
    · exact same_trans (same_reds _ _) (same_trans h.process (same_symm (same_reds _ _)))
  | @exit operands edge emitted destination returns =>
    have targetRow := h.target_row emitted
    unfold step
    rw [sourceRow, targetRow]
    simp only [exec, execTerm, Operand.read]
    change Lock _ _ (match readArguments t.frame.regs edge.arguments with
      | none => .stuck
      | some args => jump runtime (t.withRegs (writeArguments t.frame.regs args)) edge.target)
    cases read : readArguments t.frame.regs edge.arguments with
    | none => exact Lock.stuck _
    | some pairs =>
      obtain ⟨values, sourceRead, restored, written, resumed⟩ := returns _ _ _ h.regs h.keep pairs read
      obtain ⟨tt, t', targetJump, targetHidden, targetFrame, targetStack, targetProcess⟩ :=
        jump_shape runtime (t.withRegs (writeArguments t.frame.regs pairs)) edge.target
      simp only [sourceRead, targetJump, returnValues, h.stack, h.returns, Option.getD_some, written]
      refine ⟨targetHidden.symm, .inl ⟨⟨?_, ?_, ?_, h.savedHandlers, ?_⟩, ⟨false, ?_, nofun⟩, ?_,
        h.restHandlers, ?_⟩⟩
      · simp [relocated, PcLayout.point, targetFrame, State.atPc, State.withRegs, h.resume, h.point,
          destination]
      · simp [targetFrame, State.atPc, State.withRegs, h.resume, h.point]
      · simpa [targetFrame, State.atPc, State.withRegs, h.resume] using resumed
      · simp [targetFrame, State.atPc, State.withRegs, h.targetHandlers]
      · simpa [targetStack, State.withRegs] using h.below
      · exact same_trans h.process (same_symm targetProcess)
      · simpa [targetStack, State.withRegs] using h.targetSaved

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

/-- After an inlined call row, the source enters the callee and the target
jumps into the copied rows. -/
def Enter (runtime : Runtime World) (source target : Program) (layout : PcLayout) (view : RegisterView)
    (s t : State World) : Prop :=
  step runtime target t = .stuck ∨ ∃ output t', step runtime target t = .next output t' ∧
    ∃ n trace s', Segment (step runtime source) s n trace s' ∧ Inner layout view source target s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents output ∧ n ≠ 0

private theorem Cfg.enter (runtime : Runtime World) {s t : State World} (paired : Pair cfg.layout cfg.view s t)
    {callee : Nat} {operands : List Operand} {dsts : List Nat}
    (atSource : (source.blocks s.currentModule)[s.frame.point.pc]? =
      some (.control (.callDirect callee operands (.keepMany dsts))))
    (region : InlineRegion source target cfg.layout cfg.view s.frame.point.modAtom s.frame.point.pc dsts)
    (edge : Edge) (start : Nat)
    (emitted : (target.blocks s.frame.point.modAtom)[cfg.layout s.frame.point.modAtom s.frame.point.pc]? =
      some (.control (.condBr (.constant (.bool true)) edge edge)))
    (entry : start = callee ∨ ∃ cost, (source.blocks s.frame.point.modAtom)[callee]? =
      some (.control (.checkReductions cost)) ∧ start = callee + 1)
    (lands : edge.target = region.place start) (landing : region.inside start)
    (enter : ∀ tr sr, cfg.view s.frame.point tr sr → ∀ pairs, readArguments tr edge.arguments = some pairs →
      ∃ values, operands.mapM (Operand.read sr) = some values ∧
        region.inner start (writeArguments tr pairs) (fun i => values[i]?) ∧
        region.keep (writeArguments tr pairs) sr) :
    Enter runtime source target cfg.layout cfg.view s t := by
  have atTarget := cfg.targetRow paired emitted
  have targetStep : step runtime target t =
      match readArguments t.frame.regs edge.arguments with
      | none => .stuck
      | some args => jump runtime (t.withRegs (writeArguments t.frame.regs args)) edge.target := by
    change (match CoreToFullSsa.codeAt target t with
      | none => TracedStep.stuck
      | some row => exec runtime target t row) = _
    rw [atTarget]
    rfl
  cases read : readArguments t.frame.regs edge.arguments with
  | none => exact .inl (by rw [targetStep, read])
  | some pairs =>
    obtain ⟨values, sourceRead, innerStart, keepStart⟩ := enter _ _ paired.frame.regs pairs read
    obtain ⟨tt, t', targetJump, targetHidden, targetFrame, targetStack, targetProcess⟩ :=
      jump_shape runtime (t.withRegs (writeArguments t.frame.regs pairs)) edge.target
    refine .inr ⟨tt, t', by rw [targetStep, read]; exact targetJump, ?_⟩
    let charged := s.charge runtime 1
    let saved : Continuation := ⟨charged.2.advance.frame, 0, some dsts, none⟩
    let entered : State World :=
      ⟨⟨⟨s.currentModule, callee⟩, fun reg => values[reg]?, [], none⟩, saved :: s.stack, charged.2.process⟩
    have call : step runtime source s = .next charged.1 entered := by
      unfold step
      rw [atSource]
      simp only [exec, execTerm, sourceRead, callLocal, enterCall, TracedStep.prepend, List.append_nil]
      rfl
    have module : t.frame.point.modAtom = s.frame.point.modAtom := paired.frame.module
    have inner (state : State World) (spoint : state.frame.point = ⟨s.frame.point.modAtom, start⟩)
        (sregs : state.frame.regs = fun reg => values[reg]?) (shandlers : state.frame.handlers = [])
        (sstack : state.stack = saved :: s.stack)
        (sprocess : ProgramSimulation.SameProcess state.process s.process) :
        Inner cfg.layout cfg.view source target state t' := by
      refine ⟨_, _, _, region, saved, s.stack, ?_⟩
      exact {
        module := by rw [spoint]
        inside := by rw [spoint]; exact landing
        point := by simp [targetFrame, State.atPc, State.withRegs, module, spoint, lands]
        regs := by
          rw [spoint, sregs]
          simpa [targetFrame, State.atPc, State.withRegs] using innerStart
        handlers := shandlers
        targetHandlers := by simp [targetFrame, State.atPc, State.withRegs, paired.frame.targetHandlers]
        stack := sstack
        resume := by simp [saved, charged, State.advance, State.atPc, State.charge]
        returns := rfl
        savedHandlers := by simp [saved, charged, State.advance, State.atPc, State.charge, paired.frame.handlers]
        keep := by
          simpa [targetFrame, State.atPc, State.withRegs, saved, charged, State.advance, State.charge]
            using keepStart
        below := by simpa [targetStack, State.withRegs] using paired.plain
        process := same_trans sprocess (same_trans paired.process (same_symm targetProcess))
        restHandlers := paired.saved
        targetSaved := by simpa [targetStack, State.withRegs] using paired.savedTarget
        savedPlain := rfl }
    have chargedSame : ProgramSimulation.SameProcess charged.2.process s.process := by
      simp [charged, State.charge, ProgramSimulation.SameProcess]
    rcases entry with rfl | ⟨cost, check, rfl⟩
    · refine ⟨1, charged.1 ++ [], entered, .cons call (.nil _), inner entered rfl rfl rfl rfl chargedSame, ?_,
        by omega⟩
      simp [charged, SinkLock.charge_erased, targetHidden]
    · have second : step runtime source entered =
          .next (entered.charge runtime cost).1 (entered.charge runtime cost).2.advance := by
        unfold step
        have found : (source.blocks entered.currentModule)[entered.frame.point.pc]? =
            some (.control (.checkReductions cost)) := by
          simpa [entered, State.currentModule] using check
        rw [found]
        rfl
      refine ⟨2, charged.1 ++ ((entered.charge runtime cost).1 ++ []), _,
        .cons call (.cons second (.nil _)), inner _ ?_ rfl rfl rfl ?_, ?_, by omega⟩
      · simp [entered, State.charge, State.advance, State.atPc, State.currentModule]
      · exact same_trans (same_reds entered.process _) chargedSame
      · simp [eraseInternalEvents_append, charged, SinkLock.charge_erased, targetHidden]

private theorem Cfg.local_match {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    (lowered : CoreToFullSsa.program (funIndex := none) core external = some source) (runtime : Runtime World) {s t : State World}
    (paired : Pair cfg.layout cfg.view s t) :
    Match cfg.layout cfg.view (step runtime source s) (step runtime target t) ∨
    cfg.TargetMove runtime s t ∨
    (∃ value dst, step runtime source s = .next [] (s.advance.withRegs (s.frame.regs.write dst value)) ∧
      Pair cfg.layout cfg.view (s.advance.withRegs (s.frame.regs.write dst value)) t) ∨
    Enter runtime source target cfg.layout cfg.view s t := by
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
      left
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
    | inline region edge start emitted entry lands landing enter =>
      exact .inr (.inr (.inr (cfg.enter runtime paired atSource region edge start emitted entry lands landing enter)))

private theorem Cfg.replay {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    (lowered : CoreToFullSsa.program (funIndex := none) core external = some source) (runtime : Runtime World)
    {s t : State World} (paired : Pair cfg.layout cfg.view s t ∨ cfg.PendingReturn s t) :
    ∃ n ready, Segment (step runtime source) s n [] ready ∧
      (Match cfg.layout cfg.view (step runtime source ready) (step runtime target t) ∨ cfg.TargetMove runtime ready t ∨
        Enter runtime source target cfg.layout cfg.view ready t) := by
  have replay (fuel : Nat) : ∀ {s t : State World}, Pair cfg.layout cfg.view s t →
      (source.blocks s.currentModule).size - s.frame.point.pc ≤ fuel →
      ∃ n ready, Segment (step runtime source) s n [] ready ∧
        (Match cfg.layout cfg.view (step runtime source ready) (step runtime target t) ∨ cfg.TargetMove runtime ready t ∨
          Enter runtime source target cfg.layout cfg.view ready t) := by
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
      rcases cfg.local_match lowered runtime related with lock | copy | ⟨_, _, quiet, next⟩ | enter
      · exact ⟨0, s, .nil _, .inl lock⟩
      · exact ⟨0, s, .nil _, .inr (.inl copy)⟩
      · obtain ⟨n, ready, segment, lock⟩ := ih next (by
          change (source.blocks s.currentModule).size - (s.frame.point.pc + 1) ≤ fuel
          omega)
        exact ⟨n + 1, ready, .cons quiet segment, lock⟩
      · exact ⟨0, s, .nil _, .inr (.inr enter)⟩
  rcases paired with entry | copied
  · exact replay _ entry (Nat.le_refl _)
  · exact ⟨0, s, .nil _, .inl (cfg.pending_match runtime copied)⟩

private def Cfg.simulation (cfg : Cfg source target) {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    (lowered : CoreToFullSsa.program (funIndex := none) core external = some source) (runtime : Runtime World) :
    StutteringSimulation (step runtime target) (step runtime source) where
  related := fun t s => Pair cfg.layout cfg.view s t ∨ cfg.PendingReturn s t ∨
    Inner cfg.layout cfg.view source target s t
  rank := fun t _ => (target.blocks t.currentModule).size - t.frame.point.pc
  continuing := by
    intro t s paired output next ran
    rcases paired with paired | paired | ⟨_, _, _, _, _, _, inner⟩
    rotate_left 2
    · have lock := inner.lock runtime
      rw [ran] at lock
      generalize found : step runtime source s = result at lock
      cases result <;> simp only [Lock] at lock
      case next trace state =>
        refine ⟨1, trace, state, by simpa only [List.append_nil] using Segment.cons found (.nil state), ?_,
          lock.1, by omega⟩
        rcases lock.2 with pair | inside
        · exact .inl pair
        · exact .inr (.inr inside)
    all_goals
      obtain ⟨n, ready, silentPath, lock | ⟨dst, value, quiet, landed, inside⟩ | enter⟩ :=
        cfg.replay lowered runtime (by first | exact .inl paired | exact .inr paired)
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
        exact ⟨n, [], ready, silentPath, .inr (.inl landed), rfl, fun _ => by
          change (target.blocks t.currentModule).size - (t.frame.point.pc + 1) <
            (target.blocks t.currentModule).size - t.frame.point.pc
          omega⟩
      · rcases enter with stuck | ⟨output', t', moved, m, trace, s', segment, inner, erased, positive⟩
        · rw [ran] at stuck
          cases stuck
        · rw [ran] at moved
          cases moved
          refine ⟨n + m, [] ++ trace, s', silentPath.append segment, .inr (.inr inner), by simpa using erased,
            by omega⟩
  finished := by
    intro t s paired output final ran
    rcases paired with paired | paired | ⟨_, _, _, _, _, _, inner⟩
    rotate_left 2
    · have lock := inner.lock runtime
      rw [ran] at lock
      generalize found : step runtime source s = result at lock
      cases result <;> simp only [Lock] at lock
      case done trace result =>
        exact ⟨0, [], trace, s, .nil _, lock.2 ▸ found, lock.1⟩
    all_goals
      obtain ⟨n, ready, silentPath, lock | ⟨_, _, quiet, _, _⟩ | enter⟩ :=
        cfg.replay lowered runtime (by first | exact .inl paired | exact .inr paired)
      · rw [ran] at lock
        generalize found : step runtime source ready = result at lock
        cases result <;> simp only [Match, LockStep] at lock
        case done trace result =>
          exact ⟨n, [], trace, ready, silentPath, lock.2 ▸ found, lock.1⟩
      · rw [quiet] at ran
        cases ran
      · rcases enter with stuck | ⟨_, _, moved, _⟩
        · rw [ran] at stuck
          cases stuck
        · rw [ran] at moved
          cases moved
  suspended := by
    intro t s paired output next ran
    rcases paired with paired | paired | ⟨_, _, _, _, _, _, inner⟩
    rotate_left 2
    · have lock := inner.lock runtime
      rw [ran] at lock
      generalize found : step runtime source s = result at lock
      cases result <;> simp only [Lock] at lock
    all_goals
      obtain ⟨n, ready, silentPath, lock | ⟨_, _, quiet, _, _⟩ | enter⟩ :=
        cfg.replay lowered runtime (by first | exact .inl paired | exact .inr paired)
      · rw [ran] at lock
        generalize found : step runtime source ready = result at lock
        cases result <;> simp only [Match, LockStep] at lock
        case blocked trace state =>
          exact ⟨n, [], trace, ready, state, silentPath, found, .inl lock.2, lock.1⟩
      · rw [quiet] at ran
        cases ran
      · rcases enter with stuck | ⟨_, _, moved, _⟩
        · rw [ran] at stuck
          cases stuck
        · rw [ran] at moved
          cases moved

theorem Cfg.stage (cfg : Cfg source target) {contract : ProgramPassContract} {p q : BeamcCore.Opt.ssa.SsaProgram}
    {external : Exports} (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target) :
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
      (before : CoreToFullSsa.program (funIndex := none) q external = some mid)
      (after : CoreToFullSsa.program (funIndex := none) r external = some target)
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
  cleanupFirst : BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo firstOriginal firstClean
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
  cleanupSecond : BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo secondOriginal secondClean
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
  obtain ⟨⟨_, _⟩, firstClean, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _, _⟩, phis, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _, _⟩, unbox, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, read, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨secondSelected, rfl⟩ := function_writeback read
  obtain ⟨⟨_, _⟩, secondClean, saved⟩ := (bind_eq_ok _ _ _).mp ran
  cases ok_injective saved
  exact ⟨⟨_, _, _, _, reset, compare, _, _, fixed, _, _, folded, _, _, firstSelected, ⟨_, _, firstClean⟩,
    _, _, _, phis, _, _, unbox, _, _, secondSelected, ⟨_, _, secondClean⟩, rfl⟩⟩

private theorem no_phi_edit {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (ran : opt.sroa.sroa_phis p fi facts = ok (0#u32, q, next)) : q = p := by
  have history := SroaPhis.production ran
  cases history with
  | start => rfl
  | @append _ _ _ _ priorCount _ _ _ advanced =>
    have impossible := UScalar.add_equiv priorCount 1#u32
    rw [advanced] at impossible
    simp at impossible

structure FoldChecks (contract : ProgramPassContract) (p q : ssa.SsaProgram) (fi : Usize)
    (facts : opt.facts.Facts) where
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

structure UnboxChecks (contract : ProgramPassContract) (p : ssa.SsaProgram) (fi : Usize)
    (facts : opt.facts.Facts) (external : Exports) where
  original : ssa.SsaFunction
  selected : p.functions.val[fi.val]? = some original
  mid : ssa.SsaProgram
  middle : ssa.SsaFunction
  middleSelected : mid.functions.val[fi.val]? = some middle
  midFacts : opt.facts.Facts
  middleCode : Program
  lowered : CoreToFullSsa.program (funIndex := none) mid external = some middleCode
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
  trivialPhis : ∀ {q : ssa.SsaProgram} {next : opt.facts.Facts} {count : U32}
    (stages : UnboxScalar.Sequence p q fi facts next count),
    stages.compared = mid → stages.comparisonFacts = midFacts →
    ∃ floatedCode : Program,
      CoreToFullSsa.program (funIndex := none) stages.floated external = some floatedCode ∧
      TrivialPhis.StaticSteps fi next stages.floated stages.floatedFn stages.finalFn

inductive PhiChecks {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (phases : Execution p q fi facts next) (external : Exports) (source : Program) : Prop where
  | unchanged (zero : phases.phiCount = 0#u32)
  | split (positive : phases.phiCount ≠ 0#u32) (code : Program)
      (lowered : CoreToFullSsa.program (funIndex := none) phases.phiProgram external = some code)
      (checked : SroaPhis.CheckedHistory external source (SroaPhis.production phases.phis) code)

inductive CleanupChecks (p : ssa.SsaProgram) (fi : Usize)
    (f g : ssa.SsaFunction) (external : Exports) (source : Program) : Prop where
  | phases (checked : ∀ run : Cleanup.ScheduledExecution f g, Cleanup.ScheduledInput p fi run external source)

/-- Static checks for each phase in the recorded pre-pass. The phi check
starts at the lowering produced by the first cleanup. -/
structure StaticInput (contract : ProgramPassContract) {p q : ssa.SsaProgram} {fi : Usize}
    {facts next : opt.facts.Facts} (phases : Execution p q fi facts next) (external : Exports) where
  foldedCode : Program
  firstCleanCode : Program
  unboxedCode : Program
  foldedLowered : CoreToFullSsa.program (funIndex := none) phases.folded external = some foldedCode
  firstCleanLowered : CoreToFullSsa.program (funIndex := none) (replaceFunction phases.folded fi phases.firstClean)
    external = some firstCleanCode
  unboxedLowered : CoreToFullSsa.program (funIndex := none) phases.unboxed external = some unboxedCode
  fold : phases.compared ≠ phases.folded → FoldChecks contract phases.compared phases.folded fi phases.foldInput
  cleanupFirst : phases.firstOriginal ≠ phases.firstClean →
    CleanupChecks phases.folded fi phases.firstOriginal phases.firstClean external foldedCode
  phis : PhiChecks phases external firstCleanCode
  unbox : phases.phiProgram ≠ phases.unboxed → UnboxChecks contract phases.phiProgram fi phases.phiFacts external
  cleanupSecond : phases.secondOriginal ≠ phases.secondClean →
    CleanupChecks phases.unboxed fi phases.secondOriginal phases.secondClean external unboxedCode

private theorem clean_stage {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f g : ssa.SsaFunction} {external : Exports}
    {source target : Program} (selected : p.functions.val[fi.val]? = some f)
    (run : BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo f g)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi g) external = some target)
    (outside : (∀ m n a pc, external m n a ≠ .function pc))
    (checks : f ≠ g → CleanupChecks p fi f g external source) :
    ProductionOptStage contract source target := by
  by_cases same : f = g
  · subst g
    rw [Cleanup.replace_self selected, before] at after
    exact .ofIdentity contract (Option.some.inj after)
  · cases checks same with
    | phases checked => exact .ofScheduledCleanupStatic run selected before after outside checked

theorem stage {contract : ProgramPassContract} {p q : ssa.SsaProgram} {fi : Usize}
    {external : Exports} {source target : Program} {facts next : opt.facts.Facts}
    (phases : Execution p q fi facts next) (checks : StaticInput contract phases external)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (outside : (∀ m n a pc, external m n a ≠ .function pc))
    (callees : BeamcProofs.Opt.FullPassSound.Fold.ExportsNotApplyUnder contract p) :
    ProductionOptStage contract source target := by
  have comparedKept := ExportsKept.canon_cmps phases.compare
  have phiKept : BeamcProofs.Opt.FullPassSound.Fold.ExportsWithin phases.phiProgram p :=
    (ExportsKept.sroa_phis phases.phis).trans ((ExportsKept.replace _ _ _).trans
      ((ExportsKept.fold_function phases.fold).trans comparedKept))
  have compared := (CanonCmps.unchanged_on_projection phases.compare before).1
  have comparedLowered : CoreToFullSsa.program (funIndex := none) phases.compared external = some source :=
    compared.symm ▸ before
  have fold : ProductionOptStage contract source checks.foldedCode := by
    by_cases same : phases.compared = phases.folded
    · exact .ofIdentity contract (Option.some.inj ((same ▸ comparedLowered).symm.trans checks.foldedLowered))
    · let domain := checks.fold same
      exact .ofFoldLiteralInputs phases.fold domain.selected comparedLowered checks.foldedLowered
        outside domain.declarations domain.checked domain.structural domain.bounds domain.shapes
        domain.static domain.ranges domain.literal
        (BeamcProofs.Opt.FullPassSound.Fold.ExportsNotApplyUnder.callees
          (BeamcProofs.Opt.FullPassSound.Fold.ExportsNotApplyUnder.within callees comparedKept))
  have first : ProductionOptStage contract checks.foldedCode checks.firstCleanCode :=
    clean_stage phases.firstSelected phases.cleanupFirst checks.foldedLowered checks.firstCleanLowered
      outside checks.cleanupFirst
  obtain ⟨phiCode, phiLowered, phis⟩ :
      ∃ code, CoreToFullSsa.program (funIndex := none) phases.phiProgram external = some code ∧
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
        (BeamcProofs.Opt.FullPassSound.Fold.ExportsNotApplyUnder.callees
          (BeamcProofs.Opt.FullPassSound.Fold.ExportsNotApplyUnder.within callees phiKept))
        outside domain.trivialPhis
  have second : ProductionOptStage contract checks.unboxedCode target :=
    clean_stage phases.secondSelected phases.cleanupSecond checks.unboxedLowered (phases.install ▸ after)
      outside checks.cleanupSecond
  exact ⟨fun runtime valid => (fold.sound runtime valid).trans
    ((first.sound runtime valid).trans
      ((phis.sound runtime valid).trans ((unbox.sound runtime valid).trans (second.sound runtime valid))))⟩

inductive RecordedChecks (contract : ProgramPassContract) {p q : ssa.SsaProgram} {fi : Usize}
    {facts next : opt.facts.Facts} (phases : Execution p q fi facts next) (external : Exports) : Prop where
  | full (checks : StaticInput contract phases external)

theorem RecordedChecks.stage {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {phases : Execution p q fi facts next} {external : Exports}
    (checked : RecordedChecks contract phases external) {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (callees : BeamcProofs.Opt.FullPassSound.Fold.ExportsNotApplyUnder contract p) :
    ProductionOptStage contract source target := by
  cases checked with
  | full checks => exact ScalarPre.stage phases checks before after outside callees

end BeamcProofs.Opt.Extracted.ScalarPre

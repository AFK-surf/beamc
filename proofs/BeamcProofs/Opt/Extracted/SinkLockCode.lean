import BeamcProofs.Opt.Extracted.SinkLock
import BeamcProofs.Opt.FullPassSound.Gvn.ReferencePreemption
/-
  Lockstep of the same code under a register mask: a terminator other than a
  conditional, a conditional whose edges land at related points, and a
  primitive whose continuations land at related points.
-/

namespace BeamcProofs.Opt.Extracted.SinkLock

open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Opt.Extracted.ProgramSimulation (SameProcess)
open BeamcProofs.Opt.FullPassSound (Gvn.ReferenceBlock)

section Code

variable {World : Type} {rel : Point → Point → Prop} {live : Point → Nat → Prop}

/-- An operand reads only registers live at a point. -/
def OperandLive (live : Point → Nat → Prop) (point : Point) (operand : Operand) : Prop :=
  ∀ n, operand = .param (n + 1) → live point n

theorem read_agree {point : Point} {rs rt : RegFile} (agree : ∀ x, live point x → rt x = rs x)
    {operand : Operand} (reads : OperandLive live point operand) : operand.read rt = operand.read rs := by
  cases operand with
  | constant => rfl
  | param k =>
    cases k with
    | zero => rfl
    | succ n => exact agree n (reads n rfl)

theorem reads_agree {point : Point} {rs rt : RegFile} (agree : ∀ x, live point x → rt x = rs x)
    {operands : List Operand} (reads : ∀ operand ∈ operands, OperandLive live point operand) :
    operands.mapM (Operand.read rt) = operands.mapM (Operand.read rs) := by
  induction operands with
  | nil => rfl
  | cons operand rest ih =>
    simp only [List.mapM_cons, read_agree agree (reads operand List.mem_cons_self),
      ih fun o member => reads o (List.mem_cons_of_mem _ member)]

/-- The operands a terminator reads. -/
def termReads : Term → List Operand
  | .callDirect _ args _ | .callWorker _ _ args _ | .callImport _ _ args _ => args
  | .callClosure funOperand args _ => funOperand :: args
  | .callApply modOperand funOperand args _ => modOperand :: funOperand :: args
  | .ret operand => [operand]
  | .retMany operands => operands
  | .condBr condition yes no => condition :: (yes.arguments.map Prod.snd ++ no.arguments.map Prod.snd)
  | _ => []

/-- A terminator continues at the next PC only through a non-tail call or a
reduction check. -/
def ResumesNext : Term → Prop
  | .checkReductions _ => True
  | .callDirect _ _ mode | .callWorker _ _ _ mode | .callImport _ _ _ mode | .callClosure _ _ mode
  | .callApply _ _ _ mode => mode ≠ .tail
  | _ => False

/-- The tables of two programs whose code moved: the same tables, whose
entries are related to themselves. -/
structure SameTables (rel : Point → Point → Prop) (source target : Program) : Prop where
  exports : target.exports = source.exports
  funs : target.funs = source.funs
  exportsFixed : ∀ m n arity pc, source.exports m n arity = .function pc → rel ⟨m, pc⟩ ⟨m, pc⟩
  funsFixed : ∀ m i entry, source.funs m i = some entry → rel ⟨m, entry.pc⟩ ⟨m, entry.pc⟩

/-- Local call targets are entries related to themselves. -/
def CallsFixed (rel : Point → Point → Prop) (m : Nat) : Term → Prop
  | .callDirect target .. | .callWorker target .. => rel ⟨m, target⟩ ⟨m, target⟩
  | _ => True

theorem Related.plainTerm (runtime : Runtime World) {source target : Program} (tables : SameTables rel source target)
    {s t : State World} (related : Related rel live s t) (term : Term)
    (shape : Gvn.ReferenceBlock (.control term)) (plain : ∀ c y n, term ≠ .condBr c y n) (calls : CallsFixed rel s.currentModule term)
    (reads : ∀ operand ∈ termReads term, OperandLive live t.frame.point operand)
    (advanced : ResumesNext term → AdvanceRel rel live s t) :
    LockStep rel live (execTerm runtime source s term) (execTerm runtime target t term) := by
  have agree := related.frame.regs
  have readAll {operands : List Operand} (sub : ∀ o ∈ operands, o ∈ termReads term) :
      operands.mapM (Operand.read t.frame.regs) = operands.mapM (Operand.read s.frame.regs) :=
    reads_agree agree fun o member => reads o (sub o member)
  have readOne {operand : Operand} (sub : operand ∈ termReads term) :
      operand.read t.frame.regs = operand.read s.frame.regs :=
    read_agree agree (reads operand sub)
  cases term <;> simp only [Gvn.ReferenceBlock] at shape
  case condBr c y n => exact (plain c y n rfl).elim
  case checkReductions cost =>
    simp only [FullSsa.execTerm]
    have charged := related.charge (runtime := runtime) cost
    have resumed := advanced trivial
    refine ⟨(charge_erased runtime s cost).trans (charge_erased runtime t cost).symm,
      ⟨resumed, charged.stack, charged.process, charged.handlers, charged.saved⟩⟩
  case ret value =>
    simp only [FullSsa.execTerm, readOne (operand := value) (by simp [termReads])]
    split
    · exact related.returnValues _
    · exact LockStep.stuck _
  case retMany values =>
    simp only [FullSsa.execTerm, readAll (fun o member => by simpa [termReads] using member)]
    split
    · exact related.returnValues _
    · exact LockStep.stuck _
  case callDirect pc args mode =>
    simp only [FullSsa.execTerm, readAll (fun o member => by simpa [termReads] using member)]
    split
    · exact related.callLocal runtime calls _ mode advanced
    · exact LockStep.stuck _
  case callWorker pc params args mode =>
    simp only [FullSsa.execTerm, readAll (fun o member => by simpa [termReads] using member)]
    split
    · split
      · exact related.callLocal runtime calls _ mode advanced
      · exact LockStep.stuck _
    · exact LockStep.stuck _
  case callImport m n args mode =>
    simp only [FullSsa.execTerm, readAll (fun o member => by simpa [termReads] using member), tables.exports,
      tables.funs]
    split
    · exact related.callExt runtime _ _ tables.exportsFixed tables.funsFixed advanced
    · exact LockStep.stuck _
  case callClosure funOperand args mode =>
    simp only [FullSsa.execTerm, readOne (operand := funOperand) (by simp [termReads]),
      readAll (operands := args) (fun o member => by simp [termReads, member]), tables.exports, tables.funs]
    split
    · exact related.callFun runtime _ _ _ tables.exportsFixed tables.funsFixed advanced
    · exact LockStep.stuck _
  case callApply modOperand funOperand args mode =>
    simp only [FullSsa.execTerm, readOne (show modOperand ∈ termReads _ by simp [termReads]),
      readOne (show funOperand ∈ termReads _ by simp [termReads]),
      readAll (operands := args) (fun o member => by simp [termReads, member]), tables.exports, tables.funs]
    split
    · exact related.apply runtime _ _ _ _ tables.exportsFixed tables.funsFixed advanced
    · exact LockStep.stuck _

theorem Related.withRegs {s t : State World} (related : Related rel live s t) {rs rt : RegFile}
    (agree : ∀ x, live t.frame.point x → rt x = rs x) :
    Related rel live (s.withRegs rs) (t.withRegs rt) :=
  ⟨⟨related.frame.point, related.frame.module, agree, related.frame.handlers, related.frame.caught⟩,
    related.stack, related.process, related.handlers, related.saved⟩

theorem foldl_write_agree (pairs : List (Nat × FullVal)) {rs rt : RegFile} {x : Nat}
    (covered : x ∈ pairs.map Prod.fst ∨ rt x = rs x) :
    (pairs.foldl (fun regs (dst, value) => regs.write dst value) rt) x =
      (pairs.foldl (fun regs (dst, value) => regs.write dst value) rs) x := by
  induction pairs generalizing rs rt with
  | nil =>
    rcases covered with member | same
    · simp at member
    · exact same
  | cons pair rest ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases here : pair.1 = x
    · right
      simp [RegFile.write, here]
    · by_cases later : x ∈ rest.map Prod.fst
      · exact .inl later
      · right
        rcases covered with member | same
        · simp only [List.map_cons, List.mem_cons] at member
          rcases member with first | rest'
          · exact (here first.symm).elim
          · exact (later rest').elim
        · simp [RegFile.write, here, same]

theorem mapM_congr' {α β : Type} {f g : α → Option β} {items : List α} (same : ∀ a ∈ items, f a = g a) :
    items.mapM f = items.mapM g := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mapM_cons, same a List.mem_cons_self, ih fun b member => same b (List.mem_cons_of_mem _ member)]

theorem edge_pairs_fst {regs : RegFile} {arguments : List (Nat × Operand)} {pairs : List (Nat × FullVal)}
    (read : arguments.mapM (fun (dst, operand) => (operand.read regs).map (dst, ·)) = some pairs) :
    pairs.map Prod.fst = arguments.map Prod.fst := by
  induction arguments generalizing pairs with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at read
    subst read
    rfl
  | cons argument rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at read
    obtain ⟨first, firstRead, others, othersRead, rfl⟩ := read
    obtain ⟨value, _, rfl⟩ := Option.map_eq_some_iff.mp firstRead
    simp [ih othersRead]

/-- A conditional whose edges carry the same arguments to related targets.
Every register live at a landing point is live now or written by its edge. -/
theorem Related.conditional (runtime : Runtime World) {source target : Program} {s t : State World}
    (related : Related rel live s t) (condition : Operand) {yes no yes' no' : Edge}
    (reads : ∀ operand ∈ termReads (.condBr condition yes no), OperandLive live t.frame.point operand)
    (yesMoved : yes'.arguments = yes.arguments ∧ rel ⟨s.currentModule, yes.target⟩ ⟨s.currentModule, yes'.target⟩ ∧
      ∀ x, live ⟨s.currentModule, yes'.target⟩ x → x ∈ yes.arguments.map Prod.fst ∨ live t.frame.point x)
    (noMoved : no'.arguments = no.arguments ∧ rel ⟨s.currentModule, no.target⟩ ⟨s.currentModule, no'.target⟩ ∧
      ∀ x, live ⟨s.currentModule, no'.target⟩ x → x ∈ no.arguments.map Prod.fst ∨ live t.frame.point x) :
    LockStep rel live (execTerm runtime source s (.condBr condition yes no))
      (execTerm runtime target t (.condBr condition yes' no')) := by
  have agree := related.frame.regs
  have conditionRead : condition.read t.frame.regs = condition.read s.frame.regs :=
    read_agree agree (reads condition (by simp [termReads]))
  simp only [FullSsa.execTerm, conditionRead]
  split
  · rename_i value _
    have edge (e e' : Edge) (sub : ∀ o ∈ e.arguments.map Prod.snd, o ∈ termReads (.condBr condition yes no))
        (relocated : e'.arguments = e.arguments ∧ rel ⟨s.currentModule, e.target⟩ ⟨s.currentModule, e'.target⟩ ∧
          ∀ x, live ⟨s.currentModule, e'.target⟩ x → x ∈ e.arguments.map Prod.fst ∨ live t.frame.point x) :
        LockStep rel live (execEdge runtime s e) (execEdge runtime t e') := by
      obtain ⟨sameArgs, landed, covered⟩ := relocated
      have mapped : e.arguments.mapM (fun (dst, operand) => (operand.read t.frame.regs).map (dst, ·)) =
          e.arguments.mapM (fun (dst, operand) => (operand.read s.frame.regs).map (dst, ·)) := by
        apply mapM_congr'
        rintro ⟨dst, operand⟩ member
        simp only
        rw [read_agree agree (reads _ (sub _ (List.mem_map_of_mem member)))]
      simp only [execEdge, sameArgs, mapped]
      split
      · exact LockStep.stuck _
      · rename_i pairs found
        have fsts := edge_pairs_fst found
        have rewritten := related.withRegs
          (rs := pairs.foldl (fun regs (dst, value) => regs.write dst value) s.frame.regs)
          (rt := pairs.foldl (fun regs (dst, value) => regs.write dst value) t.frame.regs)
          (fun x isLive => foldl_write_agree pairs (.inr (agree x isLive)))
        exact rewritten.jump runtime landed fun x isLive => by
          rcases covered x isLive with written | now
          · exact foldl_write_agree pairs (.inl (by rw [fsts]; exact written))
          · exact foldl_write_agree pairs (.inr (agree x now))
    cases value
    · exact edge no no' (fun o member => by simp [termReads, member]) noMoved
    · exact edge yes yes' (fun o member => by simp [termReads, member]) yesMoved
  · exact LockStep.stuck _

theorem same_process_reds {p q : Process World} (same : SameProcess p q) : p = { q with reds := p.reds } := by
  cases p; cases q
  simp only [SameProcess, Process.mk.injEq] at same
  obtain ⟨rfl, _, rfl, rfl, rfl⟩ := same
  rfl

theorem zip_fst {replacements : List Nat} {defs : List FullVal} (lengths : replacements.length = defs.length) :
    (replacements.zip defs).map Prod.fst = replacements := by
  induction replacements generalizing defs with
  | nil => rfl
  | cons r rest ih =>
    cases defs with
    | nil => simp at lengths
    | cons d ds => simp [ih (by simpa using lengths)]

/-- Where a primitive continues: its next PC, whose live registers are live
now or replaced, and its failure exit, whose live registers are live now. -/
structure PrimitiveExits (rel : Point → Point → Prop) (live : Point → Nat → Prop) (s t : State World)
    (body body' : PrimBlock) : Prop where
  next : rel ⟨s.currentModule, s.frame.point.pc + 1⟩ ⟨s.currentModule, t.frame.point.pc + 1⟩
  nextLive : ∀ x, live ⟨s.currentModule, t.frame.point.pc + 1⟩ x → x ∈ body.replacements ∨ live t.frame.point x
  failure : body.failBlock = none ∧ body'.failBlock = none ∨
    ∃ exit exit', body.failBlock = some exit ∧ body'.failBlock = some exit' ∧
      rel ⟨s.currentModule, exit⟩ ⟨s.currentModule, exit'⟩ ∧
      ∀ x, live ⟨s.currentModule, exit'⟩ x → live t.frame.point x

theorem Related.primitive (runtime : Runtime World) {s t : State World} (related : Related rel live s t)
    {body body' : PrimBlock} (sameOp : body'.op = body.op) (sameArgs : body'.args = body.args)
    (sameReplacements : body'.replacements = body.replacements)
    (reads : ∀ operand ∈ body.args, OperandLive live t.frame.point operand)
    (exits : PrimitiveExits rel live s t body body') :
    LockStep rel live (execPrim runtime s body) (execPrim runtime t body') := by
  have agree := related.frame.regs
  have budget := BeamcProofs.Opt.FullPassSound.Licm.primitive_budget runtime s.currentModule t.process
    s.process.reds body.op
  rw [← same_process_reds related.process] at budget
  have argsRead := reads_agree agree reads
  have sameModule := related.module
  simp only [execPrim, sameOp, sameArgs, sameReplacements, argsRead, sameModule]
  cases readArgs : body.args.mapM (Operand.read s.frame.regs) with
  | none => exact LockStep.stuck _
  | some args =>
    simp only [budget args]
    cases evaluated : body.op.eval runtime s.currentModule t.process args with
    | malformed => exact LockStep.stuck _
    | values defs process trace =>
      simp only [BeamcProofs.Opt.FullPassSound.Licm.outcomeBudget, bindResults]
      by_cases lengths : body.replacements.length = defs.length
      · simp only [lengths, ite_true]
        refine ⟨rfl, ?_⟩
        have moved := (related.withProcess (p := { process with reds := s.process.reds }) (q := process)
          (by simp [SameProcess])).goto (pc := s.frame.point.pc + 1) (pc' := t.frame.point.pc + 1)
          (rs := (body.replacements.zip defs).foldl (fun vector (slot, value) => vector.write slot value) s.frame.regs)
          (rt := (body.replacements.zip defs).foldl (fun vector (slot, value) => vector.write slot value) t.frame.regs)
          exits.next fun x isLive => by
            rcases exits.nextLive x isLive with written | now
            · exact foldl_write_agree _ (.inl (by rw [zip_fst lengths]; exact written))
            · exact foldl_write_agree _ (.inr (agree x now))
        exact moved
      · simp only [lengths, ite_false]
        exact True.intro
    | failed exc process trace =>
      simp only [BeamcProofs.Opt.FullPassSound.Licm.outcomeBudget]
      have next : Related rel live { s with process := { process with reds := s.process.reds } } { t with process } :=
        related.withProcess (by simp [SameProcess])
      apply LockStep.prepend _ rfl
      rcases exits.failure with ⟨none₁, none₂⟩ | ⟨exit, exit', some₁, some₂, landed, kept⟩
      · rw [none₁, none₂]
        exact next.raise exc
      · rw [some₁, some₂]
        exact next.jump runtime landed fun x isLive => agree x (kept x isLive)

/-- A pair of related states is matched in lockstep, after silent steps of
the first run over removed code, or by a silent step of the second run over
inserted code. -/
inductive SinkSite (rel : Point → Point → Prop) (live : Point → Nat → Prop) (rank : State World → Nat)
    (runtime : Runtime World) (source target : Program) : State World → State World → Prop
  | lock {s t : State World} :
      LockStep rel live (FullSsa.step runtime source s) (FullSsa.step runtime target t) →
        SinkSite rel live rank runtime source target s t
  | removed {s s' t : State World} : FullSsa.step runtime source s = .next [] s' →
      Related rel live s' t → SinkSite rel live rank runtime source target s' t →
        SinkSite rel live rank runtime source target s t
  | inserted {s t t' : State World} : FullSsa.step runtime target t = .next [] t' →
      Related rel live s t' → rank t' < rank t → SinkSite rel live rank runtime source target s t

/-- The pairs a sink simulation relates: related states whose first state
keeps an invariant of the first run. -/
def Paired (rel : Point → Point → Prop) (live : Point → Nat → Prop) (inv : State World → Prop)
    (s t : State World) : Prop :=
  Related rel live s t ∧ inv s

open ProgramSimulation (MatchStep Steps) in
theorem SinkSite.match {rank : State World → Nat} {runtime : Runtime World} {source target : Program}
    {inv : State World → Prop}
    (invNext : ∀ {s s' : State World} {trace : Trace}, inv s → FullSsa.step runtime source s = .next trace s' → inv s')
    (invBlocked : ∀ {s s' : State World} {trace : Trace}, inv s → FullSsa.step runtime source s = .blocked trace s' → inv s')
    {s t : State World} (site : SinkSite rel live rank runtime source target s t) (holds : inv s) :
    MatchStep (FullSsa.step runtime source) (Paired rel live inv) s (FullSsa.step runtime target t) := by
  induction site with
  | @lock s t lock =>
    generalize sourceStep : FullSsa.step runtime source s = left at lock
    generalize targetStep : FullSsa.step runtime target t = right at lock
    cases left <;> cases right <;> simp only [LockStep] at lock <;> simp only [MatchStep]
    case next.next a s' b t' =>
      exact ⟨a, s', by simpa using Steps.next sourceStep (.refl s'), lock.1, lock.2, invNext holds sourceStep⟩
    case done.done a f b g =>
      obtain ⟨events, rfl⟩ := lock
      exact ⟨[], a, s, .refl s, sourceStep, by simpa using events⟩
    case blocked.blocked a s' b t' =>
      exact ⟨[], a, s, s', .refl s, sourceStep, by simpa using lock.1, lock.2, invBlocked holds sourceStep⟩
  | @removed s s' t silent _ _ ih =>
    exact ProgramSimulation.MatchStep.prepend_silent (Steps.next silent (.refl _)) (ih (invNext holds silent))
  | @inserted s t t' silent related _ =>
    rw [silent]
    exact ⟨[], s, .refl s, rfl, related, holds⟩

end Code

end BeamcProofs.Opt.Extracted.SinkLock

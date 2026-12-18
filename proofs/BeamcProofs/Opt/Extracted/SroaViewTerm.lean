import BeamcProofs.Opt.Extracted.SroaViewLock
/-
  Lockstep of a rewritten block under a register view.

  A block is moved when its call targets move by one map, its edges by
  another, its failure exit by a third, and its operands are rewritten
  (`MovedBlock`). From related states, a block and its moved copy step in
  lockstep, given related tables, landing points, resumption, the reads of
  the rewritten operands and the views the writes land in
  (`Related.primitive`, `Related.edge`, `Related.term`, `Related.block`).
-/

namespace BeamcProofs.Opt.Extracted.ViewLock

open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.Extracted.ProgramSimulation (SameProcess)
open BeamcProofs.Opt.Extracted.SinkLock (charge_erased same_process_reds)
open BeamcProofs.Opt.Extracted.SroaLock (callMode callTarget edges)

section Lock

variable {World : Type} {rel : Point → Point → Prop} {view : Point → RegFile → RegFile → Prop}
  {wrapC : Continuation → Prop} {editC : Continuation → Continuation → Prop} {flagged : Point → Prop}

/-- The second registers read every rewritten operand of a list as the first
read the operand. -/
theorem reads_map {readOp : Operand → Operand} {rt rs : RegFile} {operands : List Operand}
    (reads : ∀ op ∈ operands, ∀ v, (readOp op).read rt = some v → op.read rs = some v) {values : List FullVal}
    (found : (operands.map readOp).mapM (Operand.read rt) = some values) :
    operands.mapM (Operand.read rs) = some values := by
  induction operands generalizing values with
  | nil => exact found
  | cons operand rest ih =>
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at found ⊢
    obtain ⟨first, firstRead, others, othersRead, rfl⟩ := found
    exact ⟨first, reads operand List.mem_cons_self first firstRead, others,
      ih (fun op member => reads op (List.mem_cons_of_mem _ member)) othersRead, rfl⟩

/-- **A primitive and its rewrite step in lockstep**, given the reads of its
rewritten arguments, the view its writes land in and its failure exit. -/
theorem Related.primitive (runtime : Runtime World) {s t : State World}
    (related : Related rel view wrapC editC flagged s t) (body : PrimBlock) (side : Nat → Nat) (readOp : Operand → Operand)
    (reads : ∀ op ∈ body.args, ∀ v, (readOp op).read t.frame.regs = some v → op.read s.frame.regs = some v)
    (next : rel ⟨s.currentModule, s.frame.point.pc + 1⟩ ⟨s.currentModule, t.frame.point.pc + 1⟩)
    (writes : ∀ defs : List FullVal, view ⟨s.currentModule, s.frame.point.pc + 1⟩
      ((body.replacements.zip defs).foldl (fun regs (slot, value) => regs.write slot value) t.frame.regs)
      ((body.replacements.zip defs).foldl (fun regs (slot, value) => regs.write slot value) s.frame.regs))
    (exit : ∀ fb, body.failBlock = some fb → rel ⟨s.currentModule, fb⟩ ⟨s.currentModule, side fb⟩ ∧
      view ⟨s.currentModule, fb⟩ t.frame.regs s.frame.regs ∧ (side fb ≤ t.frame.point.pc ↔ fb ≤ s.frame.point.pc))
    (stay : flagged s.frame.point → flagged ⟨s.currentModule, s.frame.point.pc + 1⟩ ∧
      ∀ fb, body.failBlock = some fb → flagged ⟨s.currentModule, fb⟩) :
    LockStep rel view wrapC editC flagged (execPrim runtime s body)
      (execPrim runtime t { body with args := body.args.map readOp, failBlock := body.failBlock.map side }) := by
  have budget := BeamcProofs.Opt.FullPassSound.Licm.primitive_budget runtime s.currentModule t.process
    s.process.reds body.op
  rw [← same_process_reds related.process] at budget
  have sameModule := related.module
  simp only [execPrim, sameModule]
  cases readArgs : (body.args.map readOp).mapM (Operand.read t.frame.regs) with
  | none => exact LockStep.stuck _
  | some args =>
    rw [reads_map reads readArgs]
    simp only [budget args]
    cases evaluated : body.op.eval runtime s.currentModule t.process args with
    | malformed => exact LockStep.stuck _
    | values defs process trace =>
      simp only [BeamcProofs.Opt.FullPassSound.Licm.outcomeBudget, bindResults]
      by_cases lengths : body.replacements.length = defs.length
      · simp only [lengths, ite_true]
        refine ⟨rfl, ?_⟩
        exact (related.withProcess (p := { process with reds := s.process.reds }) (q := process)
          (by simp [SameProcess])).goto (pc := s.frame.point.pc + 1) (pc' := t.frame.point.pc + 1) next
          (writes defs) (fun here => (stay here).1)
      · simp only [lengths, ite_false]
        exact True.intro
    | failed exc process trace =>
      simp only [BeamcProofs.Opt.FullPassSound.Licm.outcomeBudget]
      have nextRel : Related rel view wrapC editC flagged { s with process := { process with reds := s.process.reds } }
          { t with process } := related.withProcess (by simp [SameProcess])
      apply LockStep.prepend _ rfl
      cases failure : body.failBlock with
      | none => exact nextRel.raise exc
      | some fb =>
        obtain ⟨landed, regs, backward⟩ := exit fb failure
        simp only [Option.map_some]
        have jumped := nextRel.jump runtime (rs := s.frame.regs) (rt := t.frame.regs) landed regs
          (fun here => (stay here).2 fb failure) backward
        simpa [State.withRegs] using jumped

/-- **An edge and its rewrite** carry the same values to related targets. -/
theorem Related.edge (runtime : Runtime World) {s t : State World} (related : Related rel view wrapC editC flagged s t)
    (e : Edge) (target' : Nat) (readOp : Operand → Operand)
    (reads : ∀ arg ∈ e.arguments, ∀ v, (readOp arg.2).read t.frame.regs = some v → arg.2.read s.frame.regs = some v)
    (landed : rel ⟨s.currentModule, e.target⟩ ⟨s.currentModule, target'⟩)
    (writes : ∀ pairs : List (Nat × FullVal), pairs.map Prod.fst = e.arguments.map Prod.fst →
      view ⟨s.currentModule, e.target⟩ (pairs.foldl (fun regs (dst, value) => regs.write dst value) t.frame.regs)
        (pairs.foldl (fun regs (dst, value) => regs.write dst value) s.frame.regs))
    (stay : flagged s.frame.point → flagged ⟨s.currentModule, e.target⟩)
    (backward : target' ≤ t.frame.point.pc ↔ e.target ≤ s.frame.point.pc) :
    LockStep rel view wrapC editC flagged (execEdge runtime s e)
      (execEdge runtime t ⟨target', e.arguments.map fun (slot, value) => (slot, readOp value)⟩) := by
  simp only [execEdge]
  have general : ∀ (args : List (Nat × Operand)) (pairs : List (Nat × FullVal)),
      (∀ arg ∈ args, ∀ v, (readOp arg.2).read t.frame.regs = some v → arg.2.read s.frame.regs = some v) →
      (args.map fun (slot, value) => (slot, readOp value)).mapM
        (fun (dst, operand) => (operand.read t.frame.regs).map (dst, ·)) = some pairs →
      args.mapM (fun (dst, operand) => (operand.read s.frame.regs).map (dst, ·)) = some pairs ∧
        pairs.map Prod.fst = args.map Prod.fst := by
    intro args
    induction args with
    | nil => intro pairs _ found; simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at found;
             subst found; exact ⟨rfl, rfl⟩
    | cons arg rest ih =>
      intro pairs readsAll found
      simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at found ⊢
      obtain ⟨first, firstRead, others, othersRead, rfl⟩ := found
      obtain ⟨value, valueRead, rfl⟩ := Option.map_eq_some_iff.mp firstRead
      obtain ⟨restRead, restDsts⟩ := ih others (fun a member => readsAll a (List.mem_cons_of_mem _ member)) othersRead
      refine ⟨⟨_, by rw [readsAll arg List.mem_cons_self value valueRead]; rfl, others, restRead, rfl⟩, ?_⟩
      simp [restDsts]
  cases readT : (e.arguments.map fun (slot, value) => (slot, readOp value)).mapM
      (fun (dst, operand) => (operand.read t.frame.regs).map (dst, ·)) with
  | none => exact LockStep.stuck _
  | some pairs =>
    obtain ⟨readS, dsts⟩ := general _ _ reads readT
    rw [readS]
    exact related.jump runtime landed (writes pairs dsts) stay backward

/-- A control instruction whose call targets move by one map, whose edges
move by another, and whose operands are rewritten. -/
def MovedTerm (callPc edgePc : Nat → Nat) (readOp : Operand → Operand) : Term → Term → Prop
  | .callDirect pc args mode, term' => term' = .callDirect (callPc pc) (args.map readOp) mode
  | .callWorker pc params args mode, term' => term' = .callWorker (callPc pc) params (args.map readOp) mode
  | .callImport m n args mode, term' => term' = .callImport m n (args.map readOp) mode
  | .callClosure f args mode, term' => term' = .callClosure (readOp f) (args.map readOp) mode
  | .callApply m f args mode, term' => term' = .callApply (readOp m) (readOp f) (args.map readOp) mode
  | .checkReductions cost, term' => term' = .checkReductions cost
  | .ret operand, term' => term' = .ret (readOp operand)
  | .retMany operands, term' => term' = .retMany (operands.map readOp)
  | .condBr c yes no, term' =>
    term' = .condBr (readOp c) ⟨edgePc yes.target, yes.arguments.map fun (slot, value) => (slot, readOp value)⟩
      ⟨edgePc no.target, no.arguments.map fun (slot, value) => (slot, readOp value)⟩
  | _, _ => False

/-- The operands a control instruction reads. -/
def termOperands : Term → List Operand
  | .callDirect _ args _ | .callWorker _ _ args _ | .callImport _ _ args _ => args
  | .callClosure f args _ => f :: args
  | .callApply m f args _ => m :: f :: args
  | .ret operand => [operand]
  | .retMany operands => operands
  | .condBr c yes no => c :: (yes.arguments.map Prod.snd ++ no.arguments.map Prod.snd)
  | _ => []

/-- **A control instruction and its rewrite step in lockstep**, given
related tables, landing points, resumption, plain stacks below returns and
tail calls, and the reads of its rewritten operands. -/
theorem Related.term (runtime : Runtime World) {source target : Program}
    (tables : ExportsRel rel view source.exports target.exports)
    (closures : FunsRel rel view source.funs target.funs) {s t : State World}
    (related : Related rel view wrapC editC flagged s t) {callPc edgePc : Nat → Nat} {readOp : Operand → Operand}
    {term term' : Term} (moved : MovedTerm callPc edgePc readOp term term')
    (reads : ∀ op ∈ termOperands term, ∀ v, (readOp op).read t.frame.regs = some v → op.read s.frame.regs = some v)
    (entries : ∀ pc, callTarget term = some pc → rel ⟨s.currentModule, pc⟩ ⟨s.currentModule, callPc pc⟩ ∧
      ∀ args : List FullVal, view ⟨s.currentModule, pc⟩ (fun reg => args[reg]?) (fun reg => args[reg]?))
    (landing : ∀ e ∈ edges term, rel ⟨s.currentModule, e.target⟩ ⟨s.currentModule, edgePc e.target⟩ ∧
      (∀ pairs : List (Nat × FullVal), pairs.map Prod.fst = e.arguments.map Prod.fst →
        view ⟨s.currentModule, e.target⟩ (pairs.foldl (fun regs (dst, value) => regs.write dst value) t.frame.regs)
          (pairs.foldl (fun regs (dst, value) => regs.write dst value) s.frame.regs)) ∧
      (edgePc e.target ≤ t.frame.point.pc ↔ e.target ≤ s.frame.point.pc) ∧
      (flagged s.frame.point → flagged ⟨s.currentModule, e.target⟩))
    (resumes : ∀ mode, callMode term = some mode → mode ≠ .tail → Resumes rel view flagged s t (modeDsts mode))
    (checked : ∀ cost, term = .checkReductions cost → Resumes rel view flagged s t [])
    (tailFree : callMode term = some .tail → ¬ flagged s.frame.point)
    (plain : (∃ operand, term = .ret operand) ∨ (∃ operands, term = .retMany operands) ∨ callMode term = some .tail →
      Stack rel view wrapC editC flagged false s.stack t.stack) :
    LockStep rel view wrapC editC flagged (execTerm runtime source s term) (execTerm runtime target t term') := by
  cases term with
  | callDirect pc args mode =>
    subst moved
    obtain ⟨entry, entryView⟩ := entries pc rfl
    simp only [FullSsa.execTerm]
    cases found : (args.map readOp).mapM (Operand.read t.frame.regs) with
    | none => exact LockStep.stuck _
    | some values =>
      rw [reads_map (operands := args) reads found]
      exact related.callLocal runtime entry values (entryView values) mode (resumes mode rfl)
        (fun isTail => tailFree (by rw [isTail]; rfl))
  | callWorker pc params args mode =>
    subst moved
    obtain ⟨entry, entryView⟩ := entries pc rfl
    simp only [FullSsa.execTerm]
    cases found : (args.map readOp).mapM (Operand.read t.frame.regs) with
    | none => exact LockStep.stuck _
    | some values =>
      rw [reads_map (operands := args) reads found]
      simp only
      split
      · exact related.callLocal runtime entry values (entryView values) mode (resumes mode rfl)
          (fun isTail => tailFree (by rw [isTail]; rfl))
      · exact LockStep.stuck _
  | callImport m n args mode =>
    subst moved
    simp only [FullSsa.execTerm]
    cases found : (args.map readOp).mapM (Operand.read t.frame.regs) with
    | none => exact LockStep.stuck _
    | some values =>
      rw [reads_map (operands := args) reads found]
      exact related.callExt runtime tables closures (resumes mode rfl)
        (fun isTail => plain (.inr (.inr (by rw [isTail]; rfl)))) (fun isTail => tailFree (by rw [isTail]; rfl))
  | callClosure f args mode =>
    subst moved
    simp only [FullSsa.execTerm]
    cases foundF : (readOp f).read t.frame.regs with
    | none => exact LockStep.stuck _
    | some funVal =>
      cases found : (args.map readOp).mapM (Operand.read t.frame.regs) with
      | none => exact LockStep.stuck _
      | some values =>
        rw [reads f List.mem_cons_self funVal foundF,
          reads_map (fun op member => reads op (List.mem_cons_of_mem _ member)) found]
        exact related.callFun runtime tables closures funVal (resumes mode rfl)
          (fun isTail => plain (.inr (.inr (by rw [isTail]; rfl)))) (fun isTail => tailFree (by rw [isTail]; rfl))
  | callApply m f args mode =>
    subst moved
    simp only [FullSsa.execTerm]
    cases foundM : (readOp m).read t.frame.regs with
    | none => exact LockStep.stuck _
    | some modVal =>
      cases foundF : (readOp f).read t.frame.regs with
      | none => exact LockStep.stuck _
      | some funVal =>
        cases found : (args.map readOp).mapM (Operand.read t.frame.regs) with
        | none => exact LockStep.stuck _
        | some values =>
          rw [reads m List.mem_cons_self modVal foundM,
            reads f (List.mem_cons_of_mem _ List.mem_cons_self) funVal foundF,
            reads_map (fun op member => reads op (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))) found]
          exact related.apply runtime tables closures modVal funVal (resumes mode rfl)
            (fun isTail => plain (.inr (.inr (by rw [isTail]; rfl)))) (fun isTail => tailFree (by rw [isTail]; rfl))
  | checkReductions cost =>
    subst moved
    simp only [FullSsa.execTerm]
    have charged := related.charge (runtime := runtime) cost
    obtain ⟨frame, _, stay⟩ := checked cost rfl
    obtain ⟨b, stack, flag⟩ := related.stack
    exact ⟨(charge_erased runtime s cost).trans (charge_erased runtime t cost).symm,
      ⟨frame, ⟨b, stack, fun isB => stay (flag isB)⟩, charged.process, charged.saved, charged.savedTarget⟩⟩
  | ret operand =>
    subst moved
    simp only [FullSsa.execTerm]
    cases found : (readOp operand).read t.frame.regs with
    | none => exact LockStep.stuck _
    | some value =>
      rw [reads operand List.mem_cons_self value found]
      exact related.returnValues (plain (.inl ⟨operand, rfl⟩)) [value]
  | retMany operands =>
    subst moved
    simp only [FullSsa.execTerm]
    cases found : (operands.map readOp).mapM (Operand.read t.frame.regs) with
    | none => exact LockStep.stuck _
    | some values =>
      rw [reads_map (operands := operands) reads found]
      exact related.returnValues (plain (.inr (.inl ⟨operands, rfl⟩))) values
  | condBr c yes no =>
    subst moved
    simp only [FullSsa.execTerm]
    cases found : (readOp c).read t.frame.regs with
    | none => exact LockStep.stuck _
    | some value =>
      rw [reads c List.mem_cons_self value found]
      have argReads (e : Edge) (inside : e = yes ∨ e = no) :
          ∀ arg ∈ e.arguments, ∀ v, (readOp arg.2).read t.frame.regs = some v → arg.2.read s.frame.regs = some v := by
        intro arg member v read
        refine reads arg.2 (List.mem_cons_of_mem _ ?_) v read
        rcases inside with rfl | rfl
        · exact List.mem_append_left _ (List.mem_map_of_mem member)
        · exact List.mem_append_right _ (List.mem_map_of_mem member)
      cases value
      case bool choice =>
        simp only
        cases choice
        · obtain ⟨landed, writes, backward, stay⟩ := landing no (by simp [edges])
          exact related.edge runtime no _ readOp (argReads no (.inr rfl)) landed writes stay backward
        · obtain ⟨landed, writes, backward, stay⟩ := landing yes (by simp [edges])
          exact related.edge runtime yes _ readOp (argReads yes (.inl rfl)) landed writes stay backward
      all_goals exact LockStep.stuck _
  | _ => exact absurd moved (by simp [MovedTerm])

/-- A block whose call targets, edges and failure exit move by three maps
and whose operands are rewritten. -/
def MovedBlock (callPc edgePc side : Nat → Nat) (readOp : Operand → Operand) : Block → Block → Prop
  | .prim body, block' =>
    block' = .prim { body with args := body.args.map readOp, failBlock := body.failBlock.map side }
  | .control term, .control term' => MovedTerm callPc edgePc readOp term term'
  | .control _, .prim _ => False
  | _, _ => False

/-- The operands a block reads. -/
def blockOperands : Block → List Operand
  | .prim body => body.args
  | .control term => termOperands term
  | .ext body => body.operands

/-- What a moved block needs to step in lockstep: the reads of its
rewritten operands, its successors related with the views they land in, and
plain stacks below returns and tail calls. -/
structure BlockLanding (rel : Point → Point → Prop) (view : Point → RegFile → RegFile → Prop)
    (wrapC : Continuation → Prop) (editC : Continuation → Continuation → Prop) (flagged : Point → Prop)
    (s t : State World)
    (callPc edgePc side : Nat → Nat) (readOp : Operand → Operand) (block : Block) : Prop where
  reads : ∀ op ∈ blockOperands block, ∀ v, (readOp op).read t.frame.regs = some v → op.read s.frame.regs = some v
  next : ∀ body, block = .prim body →
    rel ⟨s.currentModule, s.frame.point.pc + 1⟩ ⟨s.currentModule, t.frame.point.pc + 1⟩ ∧
    ∀ defs : List FullVal, view ⟨s.currentModule, s.frame.point.pc + 1⟩
      ((body.replacements.zip defs).foldl (fun regs (slot, value) => regs.write slot value) t.frame.regs)
      ((body.replacements.zip defs).foldl (fun regs (slot, value) => regs.write slot value) s.frame.regs)
  exit : ∀ body fb, block = .prim body → body.failBlock = some fb →
    rel ⟨s.currentModule, fb⟩ ⟨s.currentModule, side fb⟩ ∧ view ⟨s.currentModule, fb⟩ t.frame.regs s.frame.regs ∧
      (side fb ≤ t.frame.point.pc ↔ fb ≤ s.frame.point.pc)
  entries : ∀ term pc, block = .control term → callTarget term = some pc →
    rel ⟨s.currentModule, pc⟩ ⟨s.currentModule, callPc pc⟩ ∧
      ∀ args : List FullVal, view ⟨s.currentModule, pc⟩ (fun reg => args[reg]?) (fun reg => args[reg]?)
  landing : ∀ term, block = .control term → ∀ e ∈ edges term,
    rel ⟨s.currentModule, e.target⟩ ⟨s.currentModule, edgePc e.target⟩ ∧
      (∀ pairs : List (Nat × FullVal), pairs.map Prod.fst = e.arguments.map Prod.fst →
        view ⟨s.currentModule, e.target⟩ (pairs.foldl (fun regs (dst, value) => regs.write dst value) t.frame.regs)
          (pairs.foldl (fun regs (dst, value) => regs.write dst value) s.frame.regs)) ∧
      (edgePc e.target ≤ t.frame.point.pc ↔ e.target ≤ s.frame.point.pc) ∧
      (flagged s.frame.point → flagged ⟨s.currentModule, e.target⟩)
  resumes : ∀ term mode, block = .control term → callMode term = some mode → mode ≠ .tail →
    Resumes rel view flagged s t (modeDsts mode)
  checked : ∀ cost, block = .control (.checkReductions cost) → Resumes rel view flagged s t []
  plain : ∀ term, block = .control term →
    (∃ operand, term = .ret operand) ∨ (∃ operands, term = .retMany operands) ∨ callMode term = some .tail →
      Stack rel view wrapC editC flagged false s.stack t.stack
  stay : ∀ body, block = .prim body → flagged s.frame.point →
    flagged ⟨s.currentModule, s.frame.point.pc + 1⟩ ∧ ∀ fb, body.failBlock = some fb → flagged ⟨s.currentModule, fb⟩
  tailFree : ∀ term, block = .control term → callMode term = some .tail → ¬ flagged s.frame.point

/-- **A block and its moved copy step in lockstep.** -/
theorem Related.block (runtime : Runtime World) {source target : Program}
    (tables : ExportsRel rel view source.exports target.exports)
    (closures : FunsRel rel view source.funs target.funs) {s t : State World}
    (related : Related rel view wrapC editC flagged s t) {callPc edgePc side : Nat → Nat} {readOp : Operand → Operand}
    {block block' : Block} (moved : MovedBlock callPc edgePc side readOp block block')
    (landing : BlockLanding rel view wrapC editC flagged s t callPc edgePc side readOp block) :
    LockStep rel view wrapC editC flagged (exec runtime source s block) (exec runtime target t block') := by
  cases block with
  | prim body =>
    subst moved
    obtain ⟨next, writes⟩ := landing.next body rfl
    exact related.primitive runtime body side readOp landing.reads next writes
      (fun fb failure => landing.exit body fb rfl failure) (landing.stay body rfl)
  | control term =>
    cases block' with
    | prim _ => exact absurd moved (by simp [MovedBlock])
    | control term' =>
      exact related.term runtime tables closures moved landing.reads
        (fun pc found => landing.entries term pc rfl found) (landing.landing term rfl)
        (fun mode found notTail => landing.resumes term mode rfl found notTail)
        (fun cost same => landing.checked cost (by rw [same])) (landing.tailFree term rfl)
        (landing.plain term rfl)
    | ext => exact absurd moved (by simp [MovedBlock])
  | ext body => exact absurd moved (by simp [MovedBlock])

open Lean Elab Tactic in
local elab "unfold_rewrite_control" : tactic => do
  let mod := `BeamcProofs.Opt.FullPassSound.Layout
  let ns := `BeamcProofs.Opt.FullPassSound
  let control := mkIdent (Lean.mkPrivateNameCore mod (ns.append `rewriteControl))
  let edge := mkIdent (Lean.mkPrivateNameCore mod (ns.append `rewriteEdge))
  evalTactic (← `(tactic| simp only [rewriteBlock, $control:ident, $edge:ident]))

/-- **Rewriting a reference block by one PC map and one operand map moves
it.** -/
theorem moved_rewrite (pc : Nat → Nat) (readOp : Operand → Operand) {block : Block}
    (shape : Gvn.ReferenceBlock block) : MovedBlock pc pc pc readOp block (rewriteBlock pc readOp block) := by
  cases block with
  | prim body => simp only [MovedBlock, rewriteBlock]
  | control term =>
    cases term <;> simp only [Gvn.ReferenceBlock] at shape
    all_goals unfold_rewrite_control
    all_goals simp [MovedBlock, MovedTerm]
  | ext body => exact absurd shape (by simp [Gvn.ReferenceBlock])

end Lock

end BeamcProofs.Opt.Extracted.ViewLock

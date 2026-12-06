import BeamcProofs.Opt.Extracted.BsmStaticLayout

/-!
# Front A-14: Constructive Reachable-State Invariants & Zero-Invariant End-to-End Assembly

This module constructively discharges `HoistReachableInvariants` by induction along
`Steps (step runtime source) s₀ left s` (extracted from `PairedReachable.reachable.1`),
eliminating ALL remaining `HoistReachableInvariants` external assumptions on top of
`BsmStaticLayout` (with **0 Rust / 0 `BeamcCore/**` / 0 `*Cbv` transitive dependencies**):

1. **Heap & Register Monotonicity (`step_heap_mono`, `reg_writeMany_defined`)**:
   - Proves `s.process.heap.size ≤ s'.process.heap.size` for every continuing `FullSsa.step`,
     and proves `Prim.eval` on `.bsStartMatch` only returns `.matchCtx addr` with
     `addr < proc'.heap.size`.
   - Proves register writes (`RegFile.write`, `foldl`, `writeMany`) preserve all previously
     defined slots and define all newly written slots.
2. **Function PC Decoder & Uniqueness (`decodePc_of_function`, `blockPc_row_inj`)**:
   - Decodes any PC inside `[baseBefore, baseBefore + arrS.size)` into a unique `(b, blk, row)`
     with `before.blocks.val[b]? = some blk` and `row ≤ blk.instrs.val.length`.
3. **Pure Static SSA Availability & Source Well-Formedness (`HoistSsaAvailability`, `HoistSourceStaticWf`)**:
   - Captures purely static SSA dominance/availability (`blkDef` / `rowDef`), unique definition
     of `SeedOrigin` values, entry parameter `Nodup`, and exact arity on calls entering `fi`
     (all dischargeable from `ssa.verify.verify_code` + `CoreToFullSsa.program` in Front A-15).
4. **Inductive Single-Sided Reachability Invariant (`SourceReachableInv`)**:
   - Simultaneously tracks `FrameContextInv` (every defined `IsContext edit.marks v` holds a live
     `.matchCtx addr` with `addr < s.process.heap.size`) and `FrameDefinedInv` (every `avail.rowDef`
     value is defined in `s.frame.regs`) across the current frame AND every saved continuation on
     `s.stack`, using `BsmContexts.context_phi_predecessors` + `BsmContexts.ctx_values_sound` on
     block-parameter edges.
5. **Constructive `hoistReachable_invariants` & End-to-End `hoistClosed_*` Assembly**:
   - Discharges `contextEdgeLive` via `hoistStatic_layout_plainPred_none` (Carbon #476 P2-1) +
     `SourceReachableInv.frameContext`, and `plainPredArgsReadable` via `SourceReachableInv.frameDefined`.
   - Exports `hoistClosed_wholeFunctionLink`, `hoistClosed_toLinked`, `hoistClosed_refines`, and
     `hoistClosed_semantic_refinement_ext` with ZERO `HoistFuncStaticLayout` and ZERO
     `HoistReachableInvariants` external assumptions!
-/

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Ssa (cast_usize)
open ProgramSimulation ForwardRewrite UnrollSimulation

local macro "bridge " field:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (`BeamcProofs.Opt.Extracted.CoreToFullSsa ++ field.getId)))

local macro "unfold_bridge_at " field:ident " at " loc:ident : tactic =>
  let actual := Lean.mkIdent (Lean.mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (`BeamcProofs.Opt.Extracted.CoreToFullSsa ++ field.getId))
  `(tactic| unfold $actual:ident at $loc:ident)

variable {World : Type}

/-! ### 1. `FullSsa` Heap Monotonicity & Register-Definedness Helpers -/

local elab "primHelper%" helper:ident : term => do
  let namespaceName := `BeamcProofs.Spec
  let moduleName := `BeamcProofs.Spec.FullPrim
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (namespaceName.append helper.getId))

local macro "unfoldPrim " helper:ident : tactic => do
  let namespaceName := `BeamcProofs.Spec
  let moduleName := `BeamcProofs.Spec.FullPrim
  let constant := Lean.mkPrivateNameCore moduleName (namespaceName.append helper.getId)
  `(tactic| unfold $(Lean.mkIdent constant))

local macro "unfoldPrimAt " helper:ident " at " loc:ident : tactic => do
  let namespaceName := `BeamcProofs.Spec
  let moduleName := `BeamcProofs.Spec.FullPrim
  let constant := Lean.mkPrivateNameCore moduleName (namespaceName.append helper.getId)
  `(tactic| unfold $(Lean.mkIdent constant) at $loc:ident)

local macro "unfoldMachAt " helper:ident " at " loc:ident : tactic => do
  let namespaceName := `BeamcProofs.Spec.FullMachine
  let moduleName := `BeamcProofs.Spec.FullMachine
  let constant := Lean.mkPrivateNameCore moduleName (namespaceName.append helper.getId)
  `(tactic| unfold $(Lean.mkIdent constant) at $loc:ident)

private abbrev evalIndependent := primHelper% evalIndependent

private def outcomeHeapMono (H : Nat) : PrimOutcome World → Prop
  | .values _ p _ => H ≤ p.heap.size
  | .failed _ p _ => H ≤ p.heap.size
  | .malformed => True

private theorem consume_heap_mono (proc : Process World) (ref : FullVal)
    (width : MatchCtx → Option Nat) (read : BitSlice → List FullVal) :
    outcomeHeapMono proc.heap.size ((primHelper% consume) proc ref width read) := by
  unfoldPrim consume
  split
  · split
    · simp [outcomeHeapMono]
    · simp [outcomeHeapMono]
  · simp [outcomeHeapMono]

private theorem arithmetic_heap_mono (f : Int → Int → Int) (proc : Process World) (args : List FullVal) :
    outcomeHeapMono proc.heap.size ((primHelper% arithmetic) f proc args) := by
  unfoldPrim arithmetic
  split <;> simp [outcomeHeapMono]

private theorem divRem_heap_mono (isRem raw : Bool) (proc : Process World) (args : List FullVal) :
    outcomeHeapMono proc.heap.size ((primHelper% divRem) isRem raw proc args) := by
  unfoldPrim divRem
  split <;> (try split) <;> (try split) <;> simp [outcomeHeapMono]

private theorem mapGetMany_heap_mono (extract : Bool) (proc : Process World) (args : List FullVal) :
    outcomeHeapMono proc.heap.size ((primHelper% mapGetMany) extract proc args) := by
  unfoldPrim mapGetMany
  cases args with
  | nil => simp [outcomeHeapMono]
  | cons v rest =>
    cases v <;> simp only [outcomeHeapMono]
    all_goals try exact Nat.le_refl _
    cases rest.mapM ((primHelper% mapGet) _) <;> simp

private theorem mapPutMany_heap_mono (exactOnly : Bool) (proc : Process World)
    (entries : List (FullVal × FullVal)) (args : List FullVal) :
    outcomeHeapMono proc.heap.size ((primHelper% mapPutMany) exactOnly proc entries args) := by
  match args with
  | [] => unfoldPrim mapPutMany; simp [outcomeHeapMono]
  | [_] => unfoldPrim mapPutMany; simp [outcomeHeapMono]
  | a :: b :: tail =>
    unfoldPrim mapPutMany
    split
    · simp [outcomeHeapMono]
    · exact mapPutMany_heap_mono exactOnly proc _ tail
  termination_by args.length

private theorem evalIndependent_heap_mono_outcome (runtime : Runtime World) (proc : Process World)
    (op : Prim) (args : List FullVal) :
    outcomeHeapMono proc.heap.size (evalIndependent runtime proc op args) := by
  unfold evalIndependent
  unfoldPrim evalIndependent
  split
  all_goals first
    | exact Nat.le_refl _
    | trivial
    | exact consume_heap_mono proc _ _ _
    | exact arithmetic_heap_mono _ proc _
    | exact divRem_heap_mono _ _ proc _
    | exact mapGetMany_heap_mono _ proc _
    | exact mapPutMany_heap_mono _ proc _ _
    | ((try dsimp only); (try split) <;> (try split) <;> (try split) <;> simp [outcomeHeapMono])

/-- Every `Prim.eval` outcome preserves or grows `process.heap.size`. -/
theorem primEval_heap_mono (runtime : Runtime World) (caller : Nat) (proc : Process World)
    (op : Prim) (args : List FullVal) :
    (∀ defs proc' tr, Prim.eval runtime caller proc op args = .values defs proc' tr →
      proc.heap.size ≤ proc'.heap.size) ∧
    (∀ exc proc' tr, Prim.eval runtime caller proc op args = .failed exc proc' tr →
      proc.heap.size ≤ proc'.heap.size) := by
  have hmono : outcomeHeapMono proc.heap.size (Prim.eval runtime caller proc op args) := by
    unfold Prim.eval
    split
    · repeat (first | exact Nat.le_refl _ | trivial | split)
    · repeat (first | exact Nat.le_refl _ | trivial | split)
    · unfold Runtime.callBif; dsimp only; split <;> exact Nat.le_refl _
    · unfold Runtime.callBif; dsimp only; split <;> exact Nat.le_refl _
    · exact evalIndependent_heap_mono_outcome runtime proc op args
  exact ⟨fun defs proc' tr h => by rw [h] at hmono; exact hmono,
    fun exc proc' tr h => by rw [h] at hmono; exact hmono⟩

/-- A successful `Prim.eval` of `.bsStartMatch` always yields a single live `.matchCtx addr`
with `addr < proc'.heap.size`. -/
theorem primEval_bsStartMatch_live (runtime : Runtime World) (caller : Nat) (proc : Process World)
    (args defs : List FullVal) (proc' : Process World) (tr : Trace)
    (h : Prim.eval runtime caller proc .bsStartMatch args = .values defs proc' tr) :
    ∃ addr, defs = [.matchCtx addr] ∧ addr < proc'.heap.size := by
  unfold Prim.eval at h
  unfoldPrimAt evalIndependent at h
  cases args with
  | nil => simp at h
  | cons v rest =>
    cases rest with
    | cons _ _ => simp at h
    | nil =>
      cases v with
      | bitstring slice =>
        simp at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨proc.heap.size, rfl, by simp⟩
      | matchCtx addr =>
        dsimp only at h
        unfoldPrimAt getCtx at h
        cases hget : proc.heap[addr]? with
        | none => simp [hget] at h
        | some ctx =>
          simp only [hget, Option.map_some, Option.isSome_some, ↓reduceIte, PrimOutcome.values.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨addr, rfl, (Array.getElem?_eq_some_iff.mp hget).1⟩
      | _ =>
        dsimp only at h
        unfoldPrimAt getCtx at h
        simp at h

private theorem prepend_next_eq {α : Type} {tr0 tr : Trace} {x : α} {st : TracedStep α}
    (h : st.prepend tr0 = .next tr x) :
    ∃ tr1, st = .next tr1 x := by
  cases st with
  | next tr1 y => cases h; exact ⟨tr1, rfl⟩
  | done _ _ => cases h
  | blocked _ _ => cases h
  | stuck => cases h

private theorem jump_next_heap (runtime : Runtime World) {s s' : State World} {pc : Nat} {tr : Trace}
    (h : jump runtime s pc = .next tr s') :
    s'.process.heap = s.process.heap ∧ s'.frame.point = ⟨s.frame.point.modAtom, pc⟩ ∧
    s'.frame.regs = s.frame.regs ∧ s'.frame.handlers = s.frame.handlers ∧ s'.stack = s.stack := by
  unfold jump at h
  split at h
  · simp only [State.charge, State.atPc] at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem unwind_empty_not_next {proc : Process World} {exc : Exception}
    {frame : Frame} {stack : List Continuation} {tr : Trace} {s' : State World}
    (hf : frame.handlers = []) (hs : ∀ c ∈ stack, c.frame.handlers = [])
    (h : unwind proc exc frame stack = .next tr s') : False := by
  rw [unwind_empty_handlers proc exc frame stack hf hs] at h
  cases h

private theorem raise_empty_not_next {s s' : State World} {exc : Exception} {tr : Trace}
    (hf : s.frame.handlers = []) (hs : ∀ c ∈ s.stack, c.frame.handlers = [])
    (h : s.raise exc = .next tr s') : False :=
  unwind_empty_not_next hf hs h

private theorem unwind_heap_eq {proc : Process World} {exc : Exception}
    {frame : Frame} {stack : List Continuation} {tr : Trace} {s' : State World}
    (h : unwind proc exc frame stack = .next tr s') : s'.process.heap = proc.heap := by
  induction stack generalizing frame with
  | nil =>
    unfold unwind at h
    cases hh : frame.handlers with
    | nil => simp [hh] at h
    | cons h1 hs => simp only [hh] at h; cases h; rfl
  | cons c rest ih =>
    unfold unwind at h
    cases hh : frame.handlers with
    | nil => simp only [hh] at h; exact ih h
    | cons h1 hs => simp only [hh] at h; cases h; rfl

private theorem raise_heap_eq {s s' : State World} {exc : Exception} {tr : Trace}
    (h : s.raise exc = .next tr s') : s'.process.heap = s.process.heap :=
  unwind_heap_eq h

private theorem returnValues_next_heap {s s' : State World} {vals : List FullVal} {tr : Trace}
    (h : returnValues s vals = .next tr s') :
    s'.process.heap = s.process.heap ∧
    ∃ c rest, s.stack = c :: rest ∧ s'.stack = rest ∧
      s'.frame.point = c.frame.point ∧ s'.frame.handlers = c.frame.handlers ∧
      c.frame.regs.writeMany (c.workerDsts.getD [c.dst]) vals = some s'.frame.regs := by
  unfold returnValues at h
  cases hst : s.stack with
  | nil =>
    rw [hst] at h
    cases vals with
    | nil => cases h
    | cons v vs => cases vs <;> cases h
  | cons c rest =>
    rw [hst] at h; dsimp only at h
    cases hwr : c.frame.regs.writeMany (c.workerDsts.getD [c.dst]) vals with
    | none => simp [hwr] at h
    | some regs' =>
      simp only [hwr] at h
      cases h
      exact ⟨rfl, c, rest, rfl, rfl, rfl, rfl, hwr⟩

private theorem invokeExport_heap_eq (runtime : Runtime World) (exports : Exports)
    {s s' : State World} {m n : Nat} {vals : List FullVal} {mode : CallMode} {tr : Trace}
    (h : invokeExport runtime exports s m n vals mode = .next tr s') :
    s'.process.heap = s.process.heap := by
  unfold invokeExport at h
  cases hexp : exports m n vals.length with
  | function pc =>
    simp only [hexp, enterCall] at h
    cases mode <;> simp only at h <;> cases h <;> rfl
  | builtin =>
    simp only [hexp, Runtime.callBif] at h
    obtain ⟨tr1, h1⟩ := prepend_next_eq h
    split at h1
    · unfoldMachAt returnCall at h1
      cases mode with
      | tail => unfold returnValue at h1; exact (returnValues_next_heap h1).1
      | keep _ => cases h1; rfl
      | keepMany ds =>
        cases ds with
        | nil => cases h1
        | cons d rest => cases rest <;> cases h1; rfl
    · simpa using raise_heap_eq h1
  | undefined =>
    simp only [hexp] at h
    exact raise_heap_eq h

/-- **Global `FullSsa.step` Heap Monotonicity (`step_heap_mono`):**
Every continuing `FullSsa.step` preserves or grows `process.heap.size`. -/
theorem step_heap_mono (runtime : Runtime World) (p : Program) {s s' : State World} {tr : Trace}
    (h : step runtime p s = .next tr s') :
    s.process.heap.size ≤ s'.process.heap.size := by
  unfold step at h
  cases hblk : (p.blocks s.currentModule)[s.frame.point.pc]? with
  | none => simp [hblk] at h
  | some blk =>
    simp only [hblk, exec] at h
    cases blk with
    | prim pb =>
      unfold execPrim at h
      cases hargs : pb.args.mapM (Operand.read s.frame.regs) with
      | none => simp [hargs] at h
      | some vals =>
        simp only [hargs] at h
        cases hev : pb.op.eval runtime s.currentModule s.process vals with
        | malformed => simp [hev] at h
        | values defs proc' tr0 =>
          simp only [hev] at h
          cases hbind : bindResults s.frame.regs pb.replacements defs with
          | none => simp [hbind] at h
          | some regs' =>
            simp only [hbind] at h
            cases h
            exact (primEval_heap_mono runtime s.currentModule s.process pb.op vals).1 defs proc' tr hev
        | failed exc proc' tr0 =>
          simp only [hev] at h
          obtain ⟨tr1, h1⟩ := prepend_next_eq h
          have hmono := (primEval_heap_mono runtime s.currentModule s.process pb.op vals).2 exc proc' tr0 hev
          cases hfb : pb.failBlock with
          | none =>
            simp only [hfb] at h1
            have heq := raise_heap_eq h1
            exact heq.symm ▸ hmono
          | some target =>
            simp only [hfb] at h1
            have heq := (jump_next_heap runtime h1).1
            exact heq.symm ▸ hmono
    | control term =>
      unfold execTerm at h
      cases term with
      | branch target => rw [(jump_next_heap runtime h).1]
      | condBr cond yes no =>
        cases hr : cond.read s.frame.regs with
        | none => simp [hr] at h
        | some v =>
          cases v <;> simp only [hr] at h
          all_goals try cases h
          rename_i bval
          unfold execEdge at h
          split at h
          · cases h
          · exact Nat.le_of_eq (by simpa [State.withRegs] using congrArg Array.size (jump_next_heap runtime h).1.symm)
      | installHandler _ _ _ => unfold pushHandler at h; cases h; exact Nat.le_refl _
      | removeTry _ =>
        unfold tryEnd at h; unfoldMachAt popHandler at h
        cases hh : s.frame.handlers with
        | nil => simp [hh] at h
        | cons hd tl =>
          simp only [hh] at h
          split at h <;> cases h; exact Nat.le_refl _
      | landingPad _ =>
        unfold tryCase at h
        cases hc : s.frame.caught with
        | none => simp [hc] at h
        | some p =>
          cases p with
          | mk hd exc =>
            simp only [hc] at h
            split at h <;> cases h; exact Nat.le_refl _
      | raiseTryClause op =>
        cases hr : op.read s.frame.regs <;> simp only [hr] at h
        · cases h
        · unfold tryCaseEnd at h; rw [raise_heap_eq h]
      | finishCatch _ =>
        unfold catchEnd at h
        cases hc : s.frame.caught with
        | none =>
          simp only [hc] at h
          unfoldMachAt popHandler at h
          cases hh : s.frame.handlers with
          | nil => simp [hh] at h
          | cons hd tl =>
            simp only [hh] at h
            split at h
            · cases h; exact Nat.le_refl _
            · cases h
        | some p =>
          cases p with
          | mk hd exc =>
            simp only [hc] at h
            split at h
            · cases h; exact Nat.le_refl _
            · cases h
      | throwException cls r st =>
        cases hr : r.read s.frame.regs <;> cases hs : st.read s.frame.regs <;> simp only [hr, hs] at h
        all_goals try cases h
        rw [raise_heap_eq h]
      | callDirect target args mode =>
        cases hargs : args.mapM (Operand.read s.frame.regs) <;> simp only [hargs] at h
        · cases h
        · unfold callLocal enterCall at h; obtain ⟨_, h1⟩ := prepend_next_eq h
          cases mode <;> simp only at h1 <;> cases h1 <;> exact Nat.le_refl _
      | reenterLocal target args =>
        cases hargs : args.mapM (Operand.read s.frame.regs) <;> simp only [hargs] at h
        · cases h
        · simp only [State.charge] at h; cases h; exact Nat.le_refl _
      | callWorker target params args mode =>
        cases hargs : args.mapM (Operand.read s.frame.regs) <;> simp only [hargs] at h
        · cases h
        · split at h
          · unfold callLocal enterCall at h; obtain ⟨_, h1⟩ := prepend_next_eq h
            cases mode <;> simp only at h1 <;> cases h1 <;> exact Nat.le_refl _
          · cases h
      | callImport m n args mode =>
        cases hargs : args.mapM (Operand.read s.frame.regs) <;> simp only [hargs] at h
        · cases h
        · unfold callExt at h; obtain ⟨_, h1⟩ := prepend_next_eq h
          have heq := invokeExport_heap_eq runtime p.exports h1
          exact Nat.le_of_eq (by simpa [State.charge] using congrArg Array.size heq.symm)
      | callClosure fv args mode =>
        cases hfv : fv.read s.frame.regs <;> cases hargs : args.mapM (Operand.read s.frame.regs) <;>
          simp only [hfv, hargs] at h
        all_goals try cases h
        rename_i funVal vals
        unfold callFun at h; obtain ⟨_, h1⟩ := prepend_next_eq h
        cases funVal with
        | fn targetFun captures =>
          dsimp only at h1
          obtain ⟨_, h2⟩ := prepend_next_eq h1
          cases targetFun with
          | «local» m i a =>
            dsimp only at h2
            split at h2
            · have heq := raise_heap_eq h2
              exact Nat.le_of_eq (by simpa [State.charge] using congrArg Array.size heq.symm)
            · cases hp : p.funs m i with
              | none => rw [hp] at h2; cases h2
              | some fe =>
                rw [hp] at h2; dsimp only at h2
                split at h2
                · unfold enterCall at h2; cases mode <;> simp only at h2 <;> cases h2 <;> exact Nat.le_refl _
                · cases h2
          | exported m n a =>
            dsimp only at h2
            split at h2
            · have heq := invokeExport_heap_eq runtime p.exports h2
              exact Nat.le_of_eq (by simpa [State.charge] using congrArg Array.size heq.symm)
            · have heq := raise_heap_eq h2
              exact Nat.le_of_eq (by simpa [State.charge] using congrArg Array.size heq.symm)
          | legacy _ => cases h2
        | _ =>
          dsimp only at h1
          have heq := raise_heap_eq h1
          exact Nat.le_of_eq (by simpa [State.charge] using congrArg Array.size heq.symm)
      | callApply mv fv args mode =>
        cases hmv : mv.read s.frame.regs <;> cases hfv : fv.read s.frame.regs <;>
          cases hargs : args.mapM (Operand.read s.frame.regs) <;> simp only [hmv, hfv, hargs] at h
        all_goals try cases h
        unfold apply at h; obtain ⟨_, h1⟩ := prepend_next_eq h
        split at h1
        · obtain ⟨_, h2⟩ := prepend_next_eq h1
          have heq := invokeExport_heap_eq runtime p.exports h2
          exact Nat.le_of_eq (by simpa [State.charge] using congrArg Array.size heq.symm)
        · have heq := raise_heap_eq h1
          exact Nat.le_of_eq (by simpa [State.charge] using congrArg Array.size heq.symm)
      | recvWait resume timeout =>
        cases ht : timeout.read s.frame.regs <;> simp only [ht] at h
        · cases h
        · unfold waitTimeout at h
          split at h
          · rw [raise_heap_eq h]
          · split at h
            · rw [(jump_next_heap runtime h).1]
            · split at h
              · cases h; exact Nat.le_refl _
              · split at h
                split at h
                · obtain ⟨_, h1⟩ := prepend_next_eq h
                  have heq := (jump_next_heap runtime h1).1
                  exact Nat.le_of_eq (by simpa using congrArg Array.size heq.symm)
                · split at h
                  · cases h; exact Nat.le_refl _
                  · cases h
                · cases h
      | checkReductions cost =>
        simp only [State.charge] at h; cases h; exact Nat.le_refl _
      | ret op =>
        cases hr : op.read s.frame.regs <;> simp only [hr] at h
        · cases h
        · unfold returnValue at h; rw [(returnValues_next_heap h).1]
      | retMany ops =>
        cases hr : ops.mapM (Operand.read s.frame.regs) <;> simp only [hr] at h
        · cases h
        · rw [(returnValues_next_heap h).1]

private theorem reg_write_eq (regs : RegFile) (k : Nat) (v : FullVal) :
    (regs.write k v) k = some v := by
  simp [RegFile.write]

private theorem reg_write_ne (regs : RegFile) {k j : Nat} (hne : j ≠ k) (v : FullVal) :
    (regs.write k v) j = regs j := by
  simp [RegFile.write, hne.symm]

private theorem reg_foldl_write_ne (regs : RegFile) (k : Nat) :
    ∀ (pairs : List (Nat × FullVal)),
      (∀ p ∈ pairs, p.1 ≠ k) →
      (pairs.foldl (fun r (d, v) => r.write d v) regs) k = regs k
  | [], _ => rfl
  | (d, v) :: rest, hne => by
    simp only [List.foldl_cons]
    rw [reg_foldl_write_ne (regs.write d v) k rest (fun p hp => hne p (List.mem_cons_of_mem _ hp))]
    exact reg_write_ne regs (hne (d, v) (List.mem_cons_self ..)).symm v

private theorem reg_foldl_write_defined (regs : RegFile) (k : Nat) :
    ∀ (pairs : List (Nat × FullVal)),
      (regs k).isSome = true ∨ (∃ v, (k, v) ∈ pairs) →
      ((pairs.foldl (fun r (d, v) => r.write d v) regs) k).isSome = true
  | [], h => by
    rcases h with hdef | ⟨v, hm⟩
    · exact hdef
    · cases hm
  | (d, v) :: rest, h => by
    simp only [List.foldl_cons]
    apply reg_foldl_write_defined (regs.write d v) k rest
    rcases h with hdef | ⟨v0, hm⟩
    · left
      by_cases hdk : k = d
      · subst hdk; simp [RegFile.write]
      · simpa [RegFile.write, Ne.symm hdk] using hdef
    · rcases List.mem_cons.mp hm with hEq | hrest
      · cases hEq; left; simp [RegFile.write]
      · right; exact ⟨v0, hrest⟩

private theorem reg_writeMany_eq_foldl (regs : RegFile) (dsts : List Nat) (vals : List FullVal) :
    regs.writeMany dsts vals =
      if dsts.length = vals.length then
        some ((dsts.zip vals).foldl (fun r (d, v) => r.write d v) regs)
      else none := by
  induction dsts generalizing regs vals with
  | nil => cases vals <;> rfl
  | cons d ds ih =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      simp only [RegFile.writeMany, List.length_cons, Nat.add_right_cancel_iff,
        List.zip_cons_cons, List.foldl_cons]
      exact ih (regs.write d v) vs

private theorem reg_writeMany_ne {regs regs' : RegFile} {dsts : List Nat} {vals : List FullVal}
    {k : Nat} (hwr : regs.writeMany dsts vals = some regs') (hnot : k ∉ dsts) :
    regs' k = regs k := by
  rw [reg_writeMany_eq_foldl] at hwr
  split at hwr
  · cases Option.some.inj hwr
    apply reg_foldl_write_ne
    intro p hp hpk
    have hm := List.of_mem_zip hp
    exact hnot (hpk ▸ hm.1)
  · cases hwr

private theorem reg_writeMany_defined {regs regs' : RegFile} {dsts : List Nat} {vals : List FullVal}
    {k : Nat} (hwr : regs.writeMany dsts vals = some regs')
    (h : (regs k).isSome = true ∨ k ∈ dsts) :
    (regs' k).isSome = true := by
  rw [reg_writeMany_eq_foldl] at hwr
  split at hwr
  · rename_i hlen
    cases Option.some.inj hwr
    apply reg_foldl_write_defined
    rcases h with hdef | hmem
    · exact Or.inl hdef
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
      have hiV : i < vals.length := hlen ▸ hi
      right
      refine ⟨vals[i]'hiV, ?_⟩
      have hzip : (dsts.zip vals)[i]? = some (dsts[i]'hi, vals[i]'hiV) := by
        simp [hi, hiV]
      exact List.mem_of_getElem? hzip
  · cases hwr

private theorem slot_inj_of_nodup {entry : List ssa.ValId} (_hnodup : entry.Nodup)
    {u v : ssa.ValId} (h : CoreToFullSsa.slot entry u = CoreToFullSsa.slot entry v) :
    u = v := by
  unfold CoreToFullSsa.slot at h
  cases hu : entry.idxOf? u with
  | none =>
    cases hv : entry.idxOf? v with
    | none =>
      simp only [hu, hv] at h
      exact UScalar.eq_of_val_eq (by omega)
    | some j =>
      simp only [hu, hv] at h
      have hj := (List.idxOf?_eq_some_iff.mp hv).1
      omega
  | some i =>
    have hi := List.idxOf?_eq_some_iff.mp hu
    have hiLt : i < entry.length := hi.1
    cases hv : entry.idxOf? v with
    | none =>
      simp only [hu, hv] at h
      omega
    | some j =>
      simp only [hu, hv] at h
      have hj := List.idxOf?_eq_some_iff.mp hv
      have hij : i = j := h
      subst hij
      have huAt : entry[i]? = some u := by rw [List.getElem?_eq_getElem hi.1]; exact congrArg some hi.2.1
      have hvAt : entry[i]? = some v := by rw [List.getElem?_eq_getElem hj.1]; exact congrArg some hj.2.1
      exact Option.some.inj (huAt.symm.trans hvAt)

private theorem operand_read_eq_regs (entry : List ssa.ValId) (regs : RegFile) (v : ssa.ValId) :
    (CoreToFullSsa.operand entry v).read regs = regs (CoreToFullSsa.slot entry v) := rfl

private theorem list_mapM_of_forall_isSome {α β : Type} (f : α → Option β) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).isSome = true) → ∃ ys, xs.mapM f = some ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, hall => by
    have hx := hall x (List.mem_cons_self ..)
    cases hfx : f x with
    | none => simp [hfx] at hx
    | some y =>
      obtain ⟨ys, hys⟩ := list_mapM_of_forall_isSome f xs (fun z hz => hall z (List.mem_cons_of_mem _ hz))
      exact ⟨y :: ys, by simp [List.mapM_cons, hfx, hys]⟩

/-! ### 2. `CoreToFullSsa.function` PC Decoder & Block/Row Uniqueness -/

private theorem blockPc_step (f : ssa.SsaFunction) (base b : Nat) {blk : ssa.SsaBlock}
    (hblk : f.blocks.val[b]? = some blk) :
    CoreToFullSsa.blockPc f base (b + 1) =
      CoreToFullSsa.blockPc f base b + (blk.instrs.val.length + 1) := by
  unfold CoreToFullSsa.blockPc
  rw [List.take_add_one, hblk, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
  omega

private theorem blockPc_le_of_le (f : ssa.SsaFunction) (base : Nat) :
    ∀ {b1 b2 : Nat}, b1 ≤ b2 → CoreToFullSsa.blockPc f base b1 ≤ CoreToFullSsa.blockPc f base b2 := by
  intro b1 b2 hle
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m hbm ih =>
    cases hblk : f.blocks.val[m]? with
    | none =>
      unfold CoreToFullSsa.blockPc
      rw [List.take_add_one, hblk, Option.toList_none, List.append_nil]
      exact ih
    | some blk =>
      rw [blockPc_step f base m hblk]
      omega

private theorem blockPc_lt_of_lt (f : ssa.SsaFunction) (base : Nat) {b1 b2 : Nat} {blk1 : ssa.SsaBlock}
    (hlt : b1 < b2) (hblk1 : f.blocks.val[b1]? = some blk1) :
    CoreToFullSsa.blockPc f base b1 + (blk1.instrs.val.length + 1) ≤ CoreToFullSsa.blockPc f base b2 := by
  rw [← blockPc_step f base b1 hblk1]
  exact blockPc_le_of_le f base hlt

/-- Every valid `(b, row)` inside `f` maps to a unique PC `blockPc f base b + row`. -/
theorem blockPc_row_inj {f : ssa.SsaFunction} {base b1 b2 r1 r2 : Nat} {blk1 blk2 : ssa.SsaBlock}
    (hb1 : f.blocks.val[b1]? = some blk1) (hr1 : r1 ≤ blk1.instrs.val.length)
    (hb2 : f.blocks.val[b2]? = some blk2) (hr2 : r2 ≤ blk2.instrs.val.length)
    (heq : CoreToFullSsa.blockPc f base b1 + r1 = CoreToFullSsa.blockPc f base b2 + r2) :
    b1 = b2 ∧ r1 = r2 := by
  rcases Nat.lt_trichotomy b1 b2 with hlt | rfl | hgt
  · have := blockPc_lt_of_lt f base hlt hb1; omega
  · exact ⟨rfl, by omega⟩
  · have := blockPc_lt_of_lt f base hgt hb2; omega

private theorem foldl_block_size_eq (bs : List ssa.SsaBlock) (init : Nat) :
    bs.foldl (fun acc b => acc + (b.instrs.val.length + 1)) init =
      init + bs.foldl (fun acc b => acc + (b.instrs.val.length + 1)) 0 := by
  induction bs generalizing init with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + (b.instrs.val.length + 1)), ih (b.instrs.val.length + 1)]
    omega

private theorem function_size_eq_blockPc {f : ssa.SsaFunction} {base : Nat}
    {loc : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link} {arr : Array Block}
    (hfunc : CoreToFullSsa.function f base loc link = some arr) :
    base + arr.size = CoreToFullSsa.blockPc f base f.blocks.val.length := by
  unfold CoreToFullSsa.function at hfunc
  cases hentry : f.blocks.val.head? with
  | none => simp [hentry] at hfunc
  | some entryBlk =>
    simp only [hentry, Option.bind_eq_bind, Option.bind_some] at hfunc
    cases hmap : f.blocks.val.mapM (fun b => CoreToFullSsa.block f base entryBlk.params.val loc b link) with
    | none => simp [hmap] at hfunc
    | some blks =>
      simp only [hmap, Option.bind_some, Option.pure_def, Option.some.injEq] at hfunc
      subst arr
      have hlen : ∀ (xs : List ssa.SsaBlock) (ys : List (List Block)),
          xs.mapM (fun b => CoreToFullSsa.block f base entryBlk.params.val loc b link) = some ys →
          ys.flatten.length = xs.foldl (fun acc b => acc + (b.instrs.val.length + 1)) 0 := by
        intro xs
        induction xs with
        | nil => intro ys hy; cases hy; rfl
        | cons x rest ih =>
          intro ys hy
          cases hx : CoreToFullSsa.block f base entryBlk.params.val loc x link with
          | none => simp [List.mapM_cons, hx] at hy
          | some bx =>
            cases hrest : rest.mapM (fun b => CoreToFullSsa.block f base entryBlk.params.val loc b link) with
            | none => simp [List.mapM_cons, hx, hrest] at hy
            | some bys =>
              simp only [List.mapM_cons, hx, hrest, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                Option.some.injEq] at hy
              subst ys
              have hbxLen : bx.length = x.instrs.val.length + 1 := by
                unfold CoreToFullSsa.block at hx
                cases hm : x.instrs.val.mapM (fun i => CoreToFullSsa.instr f base entryBlk.params.val i link) with
                | none => simp [hm] at hx
                | some body =>
                  simp only [hm, Option.bind_eq_bind, Option.bind_some] at hx
                  cases ht : CoreToFullSsa.term f base entryBlk.params.val loc x.term link with
                  | none => simp [ht] at hx
                  | some last =>
                    simp only [ht, Option.bind_some, Option.pure_def, Option.some.injEq] at hx
                    subst bx
                    have hbodyLen : body.length = x.instrs.val.length := by
                      have hlenM : ∀ {α β : Type} {f : α → Option β} {xs : List α} {ys : List β},
                          xs.mapM f = some ys → ys.length = xs.length := by
                        intro α β f xs
                        induction xs with
                        | nil => intro ys h; cases h; rfl
                        | cons a xs' iha =>
                          intro ys h
                          cases ha : f a with
                          | none => simp [List.mapM_cons, ha] at h
                          | some b =>
                            cases has : xs'.mapM f with
                            | none => simp [List.mapM_cons, ha, has] at h
                            | some bs =>
                              simp only [List.mapM_cons, ha, has, Option.bind_eq_bind, Option.bind_some,
                                Option.pure_def, Option.some.injEq] at h
                              subst h; simp [iha has]
                      exact hlenM hm
                    simp [hbodyLen]
              simp only [List.flatten_cons, List.length_append, hbxLen, List.foldl_cons, Nat.zero_add]
              rw [ih bys hrest, foldl_block_size_eq rest (x.instrs.val.length + 1)]
      have hfoldEq : ∀ (bs : List ssa.SsaBlock) (init : Nat),
          bs.foldl (fun acc b => acc + b.instrs.val.length + 1) init =
            bs.foldl (fun acc b => acc + (b.instrs.val.length + 1)) init := by
        intro bs init
        simp only [Nat.add_assoc]
      unfold CoreToFullSsa.blockPc
      rw [List.take_of_length_le (Nat.le_refl _), hfoldEq, foldl_block_size_eq f.blocks.val base,
        ← hlen f.blocks.val blks hmap]
      rfl

/-- Constructively decodes any PC in `[base, base + arr.size)` to a unique block and row of `f`. -/
theorem decodePc_of_function {f : ssa.SsaFunction} {base : Nat} {loc : ssa.FuncId → Option Nat}
    {link : CoreToFullSsa.Link} {arr : Array Block}
    (hfunc : CoreToFullSsa.function f base loc link = some arr)
    {pc : Nat} (hge : base ≤ pc) (hlt : pc < base + arr.size) :
    ∃ (b : Nat) (blk : ssa.SsaBlock) (row : Nat),
      f.blocks.val[b]? = some blk ∧
      row ≤ blk.instrs.val.length ∧
      pc = CoreToFullSsa.blockPc f base b + row := by
  have hltPc : pc < CoreToFullSsa.blockPc f base f.blocks.val.length := by
    rw [← function_size_eq_blockPc hfunc]; exact hlt
  have haux : ∀ n, n ≤ f.blocks.val.length →
      pc < CoreToFullSsa.blockPc f base n →
      ∃ b blk row, b < n ∧ f.blocks.val[b]? = some blk ∧
        row ≤ blk.instrs.val.length ∧ pc = CoreToFullSsa.blockPc f base b + row := by
    intro n
    induction n with
    | zero =>
      intro _ hlt0
      simp only [CoreToFullSsa.blockPc, List.take_zero, List.foldl_nil] at hlt0
      omega
    | succ k ih =>
      intro hle hltS
      have hkLt : k < f.blocks.val.length := hle
      let blkK := f.blocks.val[k]'hkLt
      have hblkK : f.blocks.val[k]? = some blkK := List.getElem?_eq_getElem hkLt
      by_cases hltK : pc < CoreToFullSsa.blockPc f base k
      · obtain ⟨b, blk, row, hb, hblk, hrow, hpc⟩ := ih (Nat.le_of_lt hkLt) hltK
        exact ⟨b, blk, row, Nat.lt_succ_of_lt hb, hblk, hrow, hpc⟩
      · rw [blockPc_step f base k hblkK] at hltS
        refine ⟨k, blkK, pc - CoreToFullSsa.blockPc f base k, Nat.lt_succ_self _, hblkK, by omega, by omega⟩
  obtain ⟨b, blk, row, _, hblk, hrow, hpc⟩ := haux f.blocks.val.length (Nat.le_refl _) hltPc
  exact ⟨b, blk, row, hblk, hrow, hpc⟩

private theorem blockPc_row_in_range {f : ssa.SsaFunction} {base : Nat} {loc : ssa.FuncId → Option Nat}
    {link : CoreToFullSsa.Link} {arr : Array Block}
    (hfunc : CoreToFullSsa.function f base loc link = some arr)
    {b row : Nat} {blk : ssa.SsaBlock}
    (hblk : f.blocks.val[b]? = some blk) (hrow : row ≤ blk.instrs.val.length) :
    base ≤ CoreToFullSsa.blockPc f base b + row ∧
    CoreToFullSsa.blockPc f base b + row < base + arr.size := by
  have hge : base ≤ CoreToFullSsa.blockPc f base b := by
    have := blockPc_le_of_le f base (Nat.zero_le b)
    simpa [CoreToFullSsa.blockPc] using this
  have hlt : CoreToFullSsa.blockPc f base b + (blk.instrs.val.length + 1) ≤
      CoreToFullSsa.blockPc f base f.blocks.val.length :=
    blockPc_lt_of_lt f base (List.getElem?_eq_some_iff.mp hblk).1 hblk
  rw [← function_size_eq_blockPc hfunc] at hlt
  omega

/-! ### 3. Pure-Static SSA Availability & Source Well-Formedness -/

/-- Exact SSA destination list defined by any `ssa.SsaInstr` projected by `CoreToFullSsa.instr`. -/
def allInstrDests : ssa.SsaInstr → List ssa.ValId
  | .ConstSmall dst _ | .ConstAtom dst _ | .ConstNil dst
  | .ConstLiteral dst _ | .ConstFloatBits dst _
  | .BoxI64 dst _ | .UnboxI64 dst _ _
  | .Add dst _ _ _ | .Sub dst _ _ _ | .Mul dst _ _ _ | .IntDiv dst _ _ _ | .IntRem dst _ _ _
  | .CmpEq dst _ _ | .CmpLt dst _ _
  | .CallBif dst _ _ _ _ | .CallApply dst _ _ _ _ | .CallFun dst _ _ _
  | .MakeFun dst _ _ | .MakeTuple dst _ _ | .TupleGet dst _ _
  | .ConsHead dst _ | .ConsTail dst _ | .Send dst _ _ _ => [dst]
  | .Prim dsts _ _ _ | .CallDirect dsts _ _ _ => dsts.val
  | _ => []

/-- Purely static SSA availability / dominance certificate for `before` (ZERO runtime state):
`blkDef b v` asserts that value `v` is guaranteed defined upon entering block `b`;
`rowDef b row v` extends `blkDef b v` with all instruction destinations strictly before `row`. -/
structure HoistSsaAvailability (before : ssa.SsaFunction) where
  blkDef : Nat → ssa.ValId → Prop
  entryDef : ∀ (entryBlk : ssa.SsaBlock) (v : ssa.ValId), before.blocks.val[0]? = some entryBlk →
    blkDef 0 v → v ∈ entryBlk.params.val
  edgeDef : ∀ (b : Nat) (blk : ssa.SsaBlock) (dst : ssa.BlockId) (args : List ssa.ValId)
      (dstBlk : ssa.SsaBlock) (v : ssa.ValId),
    before.blocks.val[b]? = some blk →
    TermJumpEdge blk.term dst args →
    before.blocks.val[dst.val]? = some dstBlk →
    blkDef dst.val v →
    v ∈ dstBlk.params.val ∨
      blkDef b v ∨
      ∃ k ins, k < blk.instrs.val.length ∧ blk.instrs.val[k]? = some ins ∧ v ∈ allInstrDests ins
  failEdgeDef : ∀ (b : Nat) (blk : ssa.SsaBlock) (row : Nat) (ins : ssa.SsaInstr)
      (fb : ssa.BlockId) (v : ssa.ValId),
    before.blocks.val[b]? = some blk →
    blk.instrs.val[row]? = some ins →
    InstrFailBlock ins fb →
    blkDef fb.val v →
    blkDef b v ∨
      ∃ k ins', k < row ∧ blk.instrs.val[k]? = some ins' ∧ v ∈ allInstrDests ins'
  jumpUseDef : ∀ (b : Nat) (blk : ssa.SsaBlock) (dst : ssa.BlockId) (args : Specret.Values),
    before.blocks.val[b]? = some blk →
    blk.term = .Jump dst args →
    ∀ u ∈ args.val,
      blkDef b u ∨
      ∃ k ins, k < blk.instrs.val.length ∧ blk.instrs.val[k]? = some ins ∧ u ∈ allInstrDests ins

def HoistSsaAvailability.rowDef {before : ssa.SsaFunction} (avail : HoistSsaAvailability before)
    (b row : Nat) (v : ssa.ValId) : Prop :=
  avail.blkDef b v ∨
    ∃ blk k ins, before.blocks.val[b]? = some blk ∧ k < row ∧
      blk.instrs.val[k]? = some ins ∧ v ∈ allInstrDests ins

/-- Predicate characterizing whether a `FullMachine.Point` lies inside the optimized function `fi`
in `source`. -/
def InFuncPc {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit) (pt : Point) : Prop :=
  pt.modAtom = lay.proj.modAtom ∧
  lay.proj.baseBefore ≤ pt.pc ∧
  pt.pc < lay.proj.baseBefore + lay.proj.arrS.size

/-- Purely static source-side well-formedness bundle needed for the single-sided reachability
induction on `source` (ALL provable from `ssa.verify.verify_code before = ok 0#u8` and
`CoreToFullSsa.program` in Front A-15):
1. `entryNodup`: entry block parameters are pairwise distinct (`Nodup`);
2. `uniqueDefEntry`: no `SeedOrigin` value (`.BsStartMatch` dest or non-entry block param)
   aliases an entry block parameter;
3. `uniqueDefNonStart`: no non-`.BsStartMatch` instruction defines a `SeedOrigin` value;
4. `avail`: static SSA availability certificate (`HoistSsaAvailability before`);
5. `externalEntry`: external steps outside `fi` only enter `fi` via a full-arity function call
   at `baseBefore` or by returning to a saved continuation on `s.stack`;
6. `selfCallArity`: calls inside `fi` that re-enter `fi` at `baseBefore` pass all
   `entryBlkS.params.val.length` arguments (and cannot jump into the middle of `fi`). -/
structure HoistSourceStaticWf (runtime : Runtime World) {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit) where
  entryNodup : lay.proj.entryBlkS.params.val.Nodup
  uniqueDefEntry : ∀ v : ssa.ValId, SeedOrigin before v.val → v ∉ lay.proj.entryBlkS.params.val
  uniqueDefNonStart : ∀ (b : Nat) (blk : ssa.SsaBlock) (row : Nat) (ins : ssa.SsaInstr),
    before.blocks.val[b]? = some blk →
    blk.instrs.val[row]? = some ins →
    (∀ dsts args fail, ins ≠ .Prim dsts .BsStartMatch args fail) →
    ∀ v ∈ allInstrDests ins, ¬ SeedOrigin before v.val
  avail : HoistSsaAvailability before
  externalEntry : ∀ s tr s',
    step runtime source s = .next tr s' →
    ¬ InFuncPc lay s.frame.point →
    InFuncPc lay s'.frame.point →
    s.frame.handlers = [] →
    (s'.frame.point.pc = lay.proj.baseBefore ∧
      (∃ args : List FullVal, args.length = lay.proj.entryBlkS.params.val.length ∧
        s'.frame.regs = fun i => args[i]?) ∧
      s'.frame.handlers = [] ∧
      (s'.stack = s.stack ∨ ∃ c, s'.stack = c :: s.stack ∧ ¬ InFuncPc lay c.frame.point ∧ c.frame.handlers = [])) ∨
    (∃ c rest vals, s.stack = c :: rest ∧ s'.stack = rest ∧
      s'.frame.point = c.frame.point ∧ s'.frame.handlers = c.frame.handlers ∧
      c.frame.regs.writeMany (c.workerDsts.getD [c.dst]) vals = some s'.frame.regs)
  externalStackPres : ∀ s tr s',
    step runtime source s = .next tr s' →
    ¬ InFuncPc lay s.frame.point →
    ¬ InFuncPc lay s'.frame.point →
    s.frame.handlers = [] →
    (∀ c ∈ s.stack, c.frame.handlers = []) →
    s'.frame.handlers = [] ∧
    (∀ c ∈ s'.stack, c.frame.handlers = []) ∧
    (∀ c ∈ s'.stack, c ∈ s.stack ∨ ¬ InFuncPc lay c.frame.point)
  selfExportsArity : ∀ (m n pc : Nat) (arity : Nat),
    source.exports m n arity = .function pc →
    InFuncPc lay ⟨m, pc⟩ →
    pc = lay.proj.baseBefore ∧ arity = lay.proj.entryBlkS.params.val.length
  selfFunsArity : ∀ (m i : Nat) fe,
    source.funs m i = some fe →
    InFuncPc lay ⟨m, fe.pc⟩ →
    fe.pc = lay.proj.baseBefore ∧ fe.signature.arity + fe.signature.captures = lay.proj.entryBlkS.params.val.length
  selfLocalTarget : ∀ (b : Nat) (blk : ssa.SsaBlock) (row : Nat) (ins : ssa.SsaInstr)
    (pc : Nat) (args : List Operand) (mode : CallMode),
    before.blocks.val[b]? = some blk →
    ((row < blk.instrs.val.length ∧ blk.instrs.val[row]? = some ins ∧
      (CoreToFullSsa.instr before lay.proj.baseBefore lay.proj.entryBlkS.params.val ins lay.proj.linkBefore =
        some (.control (.callDirect pc args mode)) ∨
       ∃ params, CoreToFullSsa.instr before lay.proj.baseBefore lay.proj.entryBlkS.params.val ins lay.proj.linkBefore =
        some (.control (.callWorker pc params args mode)))) ∨
     (CoreToFullSsa.term before lay.proj.baseBefore lay.proj.entryBlkS.params.val lay.proj.localBefore blk.term lay.proj.linkBefore =
        some (.callDirect pc args mode) ∨
      ∃ params, CoreToFullSsa.term before lay.proj.baseBefore lay.proj.entryBlkS.params.val lay.proj.localBefore blk.term lay.proj.linkBefore =
        some (.callWorker pc params args mode))) →
    InFuncPc lay ⟨lay.proj.modAtom, pc⟩ →
    pc = lay.proj.baseBefore ∧ args.length = lay.proj.entryBlkS.params.val.length

/-! ### 4. CoreToFullSsa Instruction / Terminator Projection Helpers -/

private theorem continuation_some_info {f : ssa.SsaFunction} {base : Nat}
    {fail : Option ssa.BlockId} {p : Nat}
    (h : (bridge continuation) f base fail = some (some p)) :
    ∃ fb blk, fail = some fb ∧ f.blocks.val[fb.val]? = some blk ∧
      p = CoreToFullSsa.blockPc f base fb.val := by
  cases fail with
  | none => unfold_bridge_at continuation at h; cases h
  | some fb =>
    unfold_bridge_at continuation at h
    dsimp only at h
    cases hblk : f.blocks.val[fb.val]? with
    | none => simp [hblk] at h
    | some blk =>
      cases hpar : blk.params.val with
      | cons _ _ => simp [hblk, hpar] at h
      | nil =>
        simp only [hblk, hpar, List.isEmpty_nil, ↓reduceIte, Bind.bind, Option.bind, Option.some.injEq] at h
        exact ⟨fb, blk, rfl, hblk, h.symm⟩

private theorem prim_eq_bsStartMatch {op : ssa.PrimOp} (h : CoreToFullSsa.prim op = some .bsStartMatch) :
    op = .BsStartMatch := by
  cases op with
  | BsStartMatch => rfl
  | TypeTest t => cases t <;> simp [CoreToFullSsa.prim] at h
  | _ => simp [CoreToFullSsa.prim] at h

private theorem instr_prim_info {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {ins : ssa.SsaInstr} {link : CoreToFullSsa.Link} {pb : PrimBlock}
    (h : CoreToFullSsa.instr f base entry ins link = some (.prim pb)) :
    pb.replacements = (allInstrDests ins).map (CoreToFullSsa.slot entry) ∧
    (pb.op = .bsStartMatch → ∃ dsts args fail, ins = .Prim dsts .BsStartMatch args fail) ∧
    (∀ p, pb.failBlock = some p →
      ∃ fb blk, InstrFailBlock ins fb ∧ f.blocks.val[fb.val]? = some blk ∧
        p = CoreToFullSsa.blockPc f base fb.val) := by
  cases ins with
  | ConstSmall dst n =>
    simp only [CoreToFullSsa.instr, Option.bind_eq_bind] at h
    cases hs : (bridge smallValue) f dst n.val <;> simp only [hs, Option.bind_none, Option.bind_some,
      Option.pure_def, Option.some.injEq] at h
    · cases h
    · unfold_bridge_at operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
  | ConstAtom dst atom =>
    simp only [CoreToFullSsa.instr, Option.some.injEq] at h
    unfold_bridge_at operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
  | ConstNil dst =>
    simp only [CoreToFullSsa.instr, Option.some.injEq] at h
    unfold_bridge_at operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
  | ConstLiteral dst id =>
    simp only [CoreToFullSsa.instr, Option.bind_eq_bind] at h
    cases hvt : (bridge valueType) f dst <;> simp only [hvt] at h
    · cases h
    · rename_i ty
      cases ty with
      | Term =>
        cases hlit : link.literal id.val <;> simp only [hlit, Option.bind_none, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        · cases h
        · unfold_bridge_at operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
      | _ => simp at h
  | ConstFloatBits dst bits =>
    simp only [CoreToFullSsa.instr] at h
    cases hvt : (bridge valueType) f dst <;> simp only [hvt] at h
    · cases h
    · rename_i ty
      cases ty with
      | Term => unfold_bridge_at operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
      | F64 => unfold_bridge_at operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
      | _ => simp at h
  | BoxI64 dst src =>
    simp only [CoreToFullSsa.instr, Option.some.injEq] at h
    unfold_bridge_at operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
  | UnboxI64 dst src fail =>
    simp only [CoreToFullSsa.instr, Option.bind_eq_bind] at h
    cases hc : (bridge continuation) f base (some fail) <;> simp only [hc, Option.bind_none, Option.bind_some,
      Option.pure_def, Option.some.injEq] at h
    · cases h
    · unfold_bridge_at operation at h; cases h
      refine ⟨rfl, fun hcc => (by cases hcc), fun p hp => ?_⟩
      dsimp only at hp
      obtain ⟨fb, blk, hfb, hblk, hpEq⟩ := continuation_some_info (hp ▸ hc)
      cases Option.some.inj hfb
      exact ⟨fail, blk, rfl, hblk, hpEq⟩
  | Add dst lhs rhs fail | Sub dst lhs rhs fail | Mul dst lhs rhs fail =>
    simp only [CoreToFullSsa.instr] at h
    unfold_bridge_at arith at h
    dsimp only [Bind.bind, Option.bind] at h
    cases hc : (bridge continuation) f base fail
    · rw [hc] at h; cases h
    · rw [hc] at h; dsimp only at h
      unfold_bridge_at operation at h; cases h
      refine ⟨rfl, fun hcc => ?_, fun p hp => ?_⟩
      · dsimp only at hcc; split at hcc <;> cases hcc
      · dsimp only at hp
        obtain ⟨fb, blk, hfb, hblk, hpEq⟩ := continuation_some_info (hp ▸ hc)
        subst hfb
        exact ⟨fb, blk, rfl, hblk, hpEq⟩
  | IntDiv dst lhs rhs fail | IntRem dst lhs rhs fail =>
    simp only [CoreToFullSsa.instr] at h
    unfold_bridge_at divide at h
    dsimp only [Bind.bind, Option.bind] at h
    split at h <;> try cases h
    all_goals
      cases hc : (bridge continuation) f base (some fail)
      · rw [hc] at h; cases h
      · rw [hc] at h; dsimp only at h
        unfold_bridge_at operation at h; cases h
        refine ⟨rfl, fun hcc => ?_, fun p hp => ?_⟩
        · dsimp only at hcc; split at hcc <;> cases hcc
        · dsimp only at hp
          obtain ⟨fb, blk, hfb, hblk, hpEq⟩ := continuation_some_info (hp ▸ hc)
          cases Option.some.inj hfb
          exact ⟨fail, blk, rfl, hblk, hpEq⟩
  | CmpEq dst lhs rhs | CmpLt dst lhs rhs =>
    simp only [CoreToFullSsa.instr] at h
    split at h
    · cases hi : CoreToFullSsa.intComparison _ ((bridge valueType) f dst)
      · rw [hi] at h; cases h
      · rw [hi] at h; simp only [Option.map_some, Option.some.injEq] at h
        unfold_bridge_at operation at h; cases h
        refine ⟨rfl, fun hcc => ?_, fun _ hc => (by cases hc)⟩
        dsimp only at hcc; subst hcc
        unfold CoreToFullSsa.intComparison at hi
        cases hvt : (bridge valueType) f dst with
        | none => rw [hvt] at hi; cases hi
        | some ty => rw [hvt] at hi; cases ty <;> simp at hi
    · cases h
  | Prim dsts op args fail =>
    simp only [CoreToFullSsa.instr] at h
    split at h
    · split at h <;> cases h
    · simp only [Bind.bind, Option.bind] at h
      cases hp : CoreToFullSsa.prim op
      · rw [hp] at h; cases h
      · rw [hp] at h; dsimp only at h
        cases hc : (bridge continuation) f base fail
        · rw [hc] at h; cases h
        · rw [hc] at h; dsimp only at h; cases h
          refine ⟨rfl, fun hst => ?_, fun p hfail => ?_⟩
          · dsimp only at hst; subst hst
            have hop := prim_eq_bsStartMatch hp
            subst hop
            exact ⟨dsts, args, fail, rfl⟩
          · dsimp only at hfail
            obtain ⟨fb, blk, hfb, hblk, hpEq⟩ := continuation_some_info (hfail ▸ hc)
            subst hfb
            exact ⟨fb, blk, rfl, hblk, hpEq⟩
  | CallDirect dsts id args fail =>
    cases fail <;> simp only [CoreToFullSsa.instr] at h
    · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, h⟩; cases h
    · cases h
  | CallBif _ _ _ _ fail | CallApply _ _ _ _ fail | CallFun _ _ _ fail =>
    cases fail <;> simp only [CoreToFullSsa.instr] at h <;> cases h
  | MakeFun dst id free =>
    simp only [CoreToFullSsa.instr, Option.bind_eq_bind] at h
    cases hc : link.callee id <;> simp only [hc, Option.bind_none, Option.bind_some] at h
    · cases h
    · rename_i p; cases p with
      | mk callee _ =>
        cases hf : link.funs callee.mod_atom.val id.val <;> simp only [hf, Option.bind_none, Option.bind_some] at h
        · cases h
        · split at h
          · unfold_bridge_at operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
          · cases h
  | MakeTuple dst args _ | TupleGet dst _ _ | ConsHead dst _ | ConsTail dst _ | Send dst _ _ _ =>
    simp only [CoreToFullSsa.instr, Option.some.injEq] at h
    unfold_bridge_at operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
  | RecvRemove | HeapCheck _ | Line _ =>
    simp only [CoreToFullSsa.instr, Option.some.injEq] at h
    cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
  | RedsCheck _ => simp only [CoreToFullSsa.instr] at h; cases h
  | _ => simp only [CoreToFullSsa.instr] at h; cases h

private theorem instr_control_info {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {ins : ssa.SsaInstr} {link : CoreToFullSsa.Link} {ct : Term}
    (h : CoreToFullSsa.instr f base entry ins link = some (.control ct)) :
    (∀ dsts args fail, ins ≠ .Prim dsts .BsStartMatch args fail) ∧
    ((∃ cost, ct = .checkReductions cost ∧ allInstrDests ins = []) ∨
     (∃ pc args, ct = .callDirect pc args (.keepMany ((allInstrDests ins).map (CoreToFullSsa.slot entry)))) ∨
     (∃ pc params args, ct = .callWorker pc params args (.keepMany ((allInstrDests ins).map (CoreToFullSsa.slot entry)))) ∨
     (∃ m n args, ct = .callImport m n args (.keepMany ((allInstrDests ins).map (CoreToFullSsa.slot entry)))) ∨
     (∃ m n args d, allInstrDests ins = [d] ∧ ct = .callImport m n args (.keep (CoreToFullSsa.slot entry d))) ∨
     (∃ fv args d, allInstrDests ins = [d] ∧ ct = .callClosure fv args (.keep (CoreToFullSsa.slot entry d))) ∨
     (∃ mv fv args d, allInstrDests ins = [d] ∧ ct = .callApply mv fv args (.keep (CoreToFullSsa.slot entry d)))) := by
  have hneStart : ∀ dsts args fail, ins ≠ .Prim dsts .BsStartMatch args fail := by
    intro dsts args fail hEq
    subst hEq
    simp only [CoreToFullSsa.instr, Option.bind_eq_bind] at h
    cases hp : CoreToFullSsa.prim .BsStartMatch <;> simp only [hp, Option.bind_none, Option.bind_some] at h
    · cases h
    · cases hc : (bridge continuation) f base fail <;> simp only [hc, Option.bind_none, Option.bind_some,
        Option.pure_def, Option.some.injEq] at h <;> cases h
  refine ⟨hneStart, ?_⟩
  cases ins with
  | RedsCheck cost =>
    simp only [CoreToFullSsa.instr, Option.some.injEq] at h
    cases h; exact Or.inl ⟨cost.val, rfl, rfl⟩
  | CallBif dst m n args fail =>
    cases fail <;> simp only [CoreToFullSsa.instr, Option.some.injEq] at h
    · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m.val, n.val, _, dst, rfl, rfl⟩))))
    · cases h
  | CallFun dst fv args fail =>
    cases fail <;> simp only [CoreToFullSsa.instr, Option.some.injEq] at h
    · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, dst, rfl, rfl⟩)))))
    · cases h
  | CallApply dst mv fv args fail =>
    cases fail <;> simp only [CoreToFullSsa.instr, Option.some.injEq] at h
    · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, dst, rfl, rfl⟩)))))
    · cases h
  | Prim dsts op args fail =>
    simp only [CoreToFullSsa.instr] at h
    split at h
    · rename_i idx m n
      cases hds : dsts.val with
      | nil => simp [hds] at h
      | cons d rest =>
        cases rest with
        | cons _ _ => simp [hds] at h
        | nil =>
          simp only [hds, Option.some.injEq] at h
          cases h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m.val, n.val, _, d, by simp [allInstrDests, hds], rfl⟩))))
    · simp only [Bind.bind, Option.bind] at h
      cases hp : CoreToFullSsa.prim op
      · rw [hp] at h; cases h
      · rw [hp] at h; dsimp only at h
        cases hc : (bridge continuation) f base fail
        · rw [hc] at h; cases h
        · rw [hc] at h; dsimp only at h; cases h
  | CallDirect dsts id args fail =>
    cases fail with
    | some _ => simp only [CoreToFullSsa.instr] at h; cases h
    | none =>
      simp only [CoreToFullSsa.instr, Option.map_eq_some_iff] at h
      obtain ⟨t', hd, hEq⟩ := h
      cases hEq
      unfold_bridge_at directCall at hd
      dsimp only [Bind.bind, Option.bind] at hd
      cases hc : link.callee id <;> simp only [hc] at hd
      · cases hd
      · rename_i p; cases p with
        | mk callee pc =>
          split at hd
          · cases hd
          · split at hd
            · cases hd
            · cases hconv : callee.conv with
              | Boxed =>
                simp only [hconv] at hd
                split at hd
                · cases hd; exact Or.inr (Or.inl ⟨pc, _, rfl⟩)
                · split at hd
                  · cases hd
                    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨callee.mod_atom.val, callee.fun_atom.val, _, rfl⟩)))
                  · cases hd
              | UnboxedWorker =>
                simp only [hconv] at hd
                split at hd
                · cases hd
                · cases hreps : callee.param_types.val.mapM (bridge callRep) <;> simp only [hreps] at hd
                  · cases hd
                  · cases hd; exact Or.inr (Or.inr (Or.inl ⟨pc, _, _, rfl⟩))
  | _ =>
    simp only [CoreToFullSsa.instr] at h
    repeat (first
      | cases h
      | split at h
      | (simp only [Bind.bind, Option.bind] at h; split at h)
      | (unfold_bridge_at arith at h; dsimp only [Bind.bind, Option.bind] at h; split at h)
      | (unfold_bridge_at divide at h; dsimp only [Bind.bind, Option.bind] at h; split at h)
      | (unfold_bridge_at operation at h; cases h)
      | (simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, h⟩; cases h))

/-! ### 5. Inductive Single-Sided Reachability Invariant (`SourceReachableInv`) -/

/-- Every defined `IsContext marks v` in `regs` holds a live `.matchCtx addr` with `addr < heapSize`. -/
def FrameContextInv (marks : Contexts) (entry : List ssa.ValId) (heapSize : Nat) (regs : RegFile) : Prop :=
  ∀ (v : ssa.ValId) (val : FullVal),
    IsContext marks v →
    (CoreToFullSsa.operand entry v).read regs = some val →
    ∃ addr, val = .matchCtx addr ∧ addr < heapSize

theorem FrameContextInv.mono {marks : Contexts} {entry : List ssa.ValId} {H1 H2 : Nat} {regs : RegFile}
    (h : FrameContextInv marks entry H1 regs) (hle : H1 ≤ H2) :
    FrameContextInv marks entry H2 regs := by
  intro v val hctx hread
  obtain ⟨addr, rfl, hlt⟩ := h v val hctx hread
  exact ⟨addr, rfl, Nat.lt_of_lt_of_le hlt hle⟩

/-- Every value in `avail.rowDef b row` is defined (`isSome = true`) in `regs`. -/
def FrameDefinedInv {before : ssa.SsaFunction} (entry : List ssa.ValId)
    (avail : HoistSsaAvailability before) (b row : Nat) (regs : RegFile) : Prop :=
  ∀ v : ssa.ValId, avail.rowDef b row v → ((CoreToFullSsa.operand entry v).read regs).isSome = true

/-- Saved continuation invariant for any `c ∈ s.stack`: if `c.frame.point` is inside `fi`,
its registers satisfy `FrameContextInv`, its return destinations are non-`IsContext`, and
writing those destinations restores `FrameDefinedInv`. -/
def ContReachableInv {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (avail : HoistSsaAvailability before) (heapSize : Nat) (c : Continuation) : Prop :=
  InFuncPc lay c.frame.point →
    c.frame.handlers = [] ∧
    ∀ b blk row,
      before.blocks.val[b]? = some blk →
      row ≤ blk.instrs.val.length →
      c.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b + row →
      FrameContextInv edit.marks lay.proj.entryBlkS.params.val heapSize c.frame.regs ∧
      ∃ dsts : List ssa.ValId,
        c.workerDsts.getD [c.dst] = dsts.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val) ∧
        (∀ d ∈ dsts, ¬ IsContext edit.marks d) ∧
        (∀ v : ssa.ValId, avail.rowDef b row v →
          v ∈ dsts ∨ ((CoreToFullSsa.operand lay.proj.entryBlkS.params.val v).read c.frame.regs).isSome = true)

theorem ContReachableInv.mono {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {lay : HoistExtProgramLayout source target edit}
    {avail : HoistSsaAvailability before} {H1 H2 : Nat} {c : Continuation}
    (hc : ContReachableInv lay avail H1 c) (hle : H1 ≤ H2) :
    ContReachableInv lay avail H2 c := by
  intro hin
  obtain ⟨hh, hall⟩ := hc hin
  refine ⟨hh, fun b blk row hblk hrow hpc => ?_⟩
  obtain ⟨hctx, hdsts⟩ := hall b blk row hblk hrow hpc
  exact ⟨hctx.mono hle, hdsts⟩

/-- Combined single-sided inductive state invariant on `source` states `s`. -/
structure SourceReachableInv {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (avail : HoistSsaAvailability before) (s : State World) : Prop where
  frameHandlers : s.frame.handlers = []
  stackHandlers : ∀ c ∈ s.stack, c.frame.handlers = []
  curFrame : InFuncPc lay s.frame.point →
    ∀ b blk row,
      before.blocks.val[b]? = some blk →
      row ≤ blk.instrs.val.length →
      s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b + row →
      FrameContextInv edit.marks lay.proj.entryBlkS.params.val s.process.heap.size s.frame.regs ∧
      FrameDefinedInv lay.proj.entryBlkS.params.val avail b row s.frame.regs
  stackInv : ∀ c ∈ s.stack, ContReachableInv lay avail s.process.heap.size c

/-- Base case (external entry): any state outside `fi` with empty handlers and empty stack
satisfies `SourceReachableInv`. -/
theorem sourceReachableInv_entry_external {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (avail : HoistSsaAvailability before) {s₀ : State World}
    (hext : ¬ InFuncPc lay s₀.frame.point) (hh : s₀.frame.handlers = []) (hstack : s₀.stack = []) :
    SourceReachableInv lay avail s₀ where
  frameHandlers := hh
  stackHandlers := fun _ hm => by rw [hstack] at hm; cases hm
  curFrame := fun hin => absurd hin hext
  stackInv := fun _ hm => by rw [hstack] at hm; cases hm

/-- Helper: entry registers `fun i => args[i]?` with `args.length = entry.length` satisfy both
`FrameContextInv` and `FrameDefinedInv` at `(0, 0)`. -/
private theorem entry_regs_inv {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (hswf : HoistSourceStaticWf runtime lay)
    {args : List FullVal} (hlen : args.length = lay.proj.entryBlkS.params.val.length)
    (H : Nat) :
    FrameContextInv edit.marks lay.proj.entryBlkS.params.val H (fun i => args[i]?) ∧
    FrameDefinedInv lay.proj.entryBlkS.params.val hswf.avail 0 0 (fun i => args[i]?) := by
  have htracks := (ctx_values_sound edit.classification).1
  have hblk0 : before.blocks.val[0]? = some lay.proj.entryBlkS := by
    simpa [List.head?_eq_getElem?] using lay.proj.entryS
  constructor
  · intro v val hctx hread
    exfalso
    have hnotIn : v ∉ lay.proj.entryBlkS.params.val := hswf.uniqueDefEntry v (htracks v.val hctx)
    have hidx : lay.proj.entryBlkS.params.val.idxOf? v = none := List.idxOf?_eq_none_iff.mpr hnotIn
    have hge : args.length ≤ CoreToFullSsa.slot lay.proj.entryBlkS.params.val v := by
      simp only [CoreToFullSsa.slot, hidx]; omega
    rw [operand_read_eq_regs, List.getElem?_eq_none hge] at hread
    cases hread
  · intro v hrow
    have hblkDef : hswf.avail.blkDef 0 v := by
      rcases hrow with h1 | ⟨_, k, _, _, hk, _, _⟩
      · exact h1
      · omega
    have hmem : v ∈ lay.proj.entryBlkS.params.val := hswf.avail.entryDef lay.proj.entryBlkS v hblk0 hblkDef
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr hmem)
    have hiLt : i < lay.proj.entryBlkS.params.val.length := (List.idxOf?_eq_some_iff.mp hi).1
    have hslot : CoreToFullSsa.slot lay.proj.entryBlkS.params.val v = i := by
      simp [CoreToFullSsa.slot, hi]
    rw [operand_read_eq_regs, hslot, List.getElem?_eq_getElem (hlen.symm ▸ hiLt)]
    rfl

/-- Base case (optimized function entry): starting directly at `fi` (`baseBefore`) with full arity
and empty stack satisfies `SourceReachableInv`. -/
theorem sourceReachableInv_entry_optimized {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (hswf : HoistSourceStaticWf runtime lay)
    {args : List FullVal} {proc : Process World}
    (hlen : args.length = lay.proj.entryBlkS.params.val.length) :
    SourceReachableInv lay hswf.avail
      ⟨⟨⟨lay.proj.modAtom, lay.proj.baseBefore⟩, fun i => args[i]?, [], none⟩, [], proc⟩ where
  frameHandlers := rfl
  stackHandlers := fun _ hm => by cases hm
  curFrame := fun _ b blk row hblk hrow hpc => by
    have hblk0 : before.blocks.val[0]? = some lay.proj.entryBlkS := by
      simpa [List.head?_eq_getElem?] using lay.proj.entryS
    have hpc0 : CoreToFullSsa.blockPc before lay.proj.baseBefore 0 + 0 = lay.proj.baseBefore := by
      simp [CoreToFullSsa.blockPc]
    obtain ⟨rfl, rfl⟩ := blockPc_row_inj hblk hrow hblk0 (Nat.zero_le _) (hpc.symm.trans hpc0.symm)
    exact entry_regs_inv lay hswf hlen proc.heap.size
  stackInv := fun _ hm => by cases hm

/-- Helper: returning to a continuation `c` that satisfies `ContReachableInv` preserves `SourceReachableInv`. -/
private theorem sourceReachableInv_of_return {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (hswf : HoistSourceStaticWf runtime lay)
    {s s' : State World} {c : Continuation} {rest : List Continuation} {vals : List FullVal}
    (hinv : SourceReachableInv lay hswf.avail s)
    (hheap : s.process.heap.size ≤ s'.process.heap.size)
    (hstS : s.stack = c :: rest) (hstS' : s'.stack = rest)
    (hpt : s'.frame.point = c.frame.point) (hh : s'.frame.handlers = c.frame.handlers)
    (hwr : c.frame.regs.writeMany (c.workerDsts.getD [c.dst]) vals = some s'.frame.regs) :
    SourceReachableInv lay hswf.avail s' where
  frameHandlers := hh.trans (hinv.stackHandlers c (by rw [hstS]; exact List.mem_cons_self ..))
  stackHandlers := fun c' hc' =>
    hinv.stackHandlers c' (by rw [hstS]; exact List.mem_cons_of_mem c (hstS' ▸ hc'))
  curFrame := fun hin b blk row hblk hrow hpc => by
    have hc := hinv.stackInv c (by rw [hstS]; exact List.mem_cons_self ..) (hpt ▸ hin)
    obtain ⟨_, chall⟩ := hc
    obtain ⟨hctx, dsts, hdstsEq, hdstsNonCtx, hdef⟩ := chall b blk row hblk hrow (hpt ▸ hpc)
    constructor
    · intro v val hctxV hreadV
      have hnotMem : CoreToFullSsa.slot lay.proj.entryBlkS.params.val v ∉ c.workerDsts.getD [c.dst] := by
        rw [hdstsEq]
        intro hmem
        obtain ⟨d, hd, hslotEq⟩ := List.mem_map.mp hmem
        have hdEq : d = v := slot_inj_of_nodup hswf.entryNodup hslotEq
        exact hdstsNonCtx d hd (hdEq ▸ hctxV)
      have hsame := reg_writeMany_ne hwr hnotMem
      rw [operand_read_eq_regs, hsame] at hreadV
      exact (hctx.mono hheap) v val hctxV hreadV
    · intro v hrowV
      rw [operand_read_eq_regs]
      apply reg_writeMany_defined hwr
      rcases hdef v hrowV with hmem | halready
      · right; rw [hdstsEq]; exact List.mem_map_of_mem hmem
      · left; exact halready
  stackInv := fun c' hc' =>
    (hinv.stackInv c' (by rw [hstS]; exact List.mem_cons_of_mem c (hstS' ▸ hc'))).mono hheap

/-- Helper: advancing an instruction row `(b, row)` to `(b, row + 1)` with destinations `dsts`
preserves `FrameContextInv` (when `dsts` are non-`IsContext`) and `FrameDefinedInv`. -/
private theorem advance_nonStart_inv {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (hswf : HoistSourceStaticWf runtime lay)
    {b row : Nat} {blk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    {regs regs' : RegFile} {vals : List FullVal} {H H' : Nat}
    (hblk : before.blocks.val[b]? = some blk)
    (hrow : row < blk.instrs.val.length)
    (hins : blk.instrs.val[row]? = some ins)
    (hneStart : ∀ dsts args fail, ins ≠ .Prim dsts .BsStartMatch args fail)
    (hwr : regs.writeMany ((allInstrDests ins).map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val)) vals = some regs')
    (hctx : FrameContextInv edit.marks lay.proj.entryBlkS.params.val H regs)
    (hdef : FrameDefinedInv lay.proj.entryBlkS.params.val hswf.avail b row regs)
    (hle : H ≤ H') :
    FrameContextInv edit.marks lay.proj.entryBlkS.params.val H' regs' ∧
    FrameDefinedInv lay.proj.entryBlkS.params.val hswf.avail b (row + 1) regs' := by
  have htracks := (ctx_values_sound edit.classification).1
  constructor
  · intro v val hctxV hreadV
    have hnotMem : CoreToFullSsa.slot lay.proj.entryBlkS.params.val v ∉
        (allInstrDests ins).map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val) := by
      intro hm
      obtain ⟨d, hd, hslotEq⟩ := List.mem_map.mp hm
      have hdEq : d = v := slot_inj_of_nodup hswf.entryNodup hslotEq
      exact hswf.uniqueDefNonStart b blk row ins hblk hins hneStart d hd (htracks d.val (hdEq ▸ hctxV))
    have hsame := reg_writeMany_ne hwr hnotMem
    rw [operand_read_eq_regs, hsame] at hreadV
    exact (hctx.mono hle) v val hctxV hreadV
  · intro v hrowV
    rw [operand_read_eq_regs]
    apply reg_writeMany_defined hwr
    rcases hrowV with hbd | ⟨blk', k, ins', hblk', hk, hins', hmem⟩
    · left; exact hdef v (Or.inl hbd)
    · have hblkEq : blk' = blk := Option.some.inj (hblk'.symm.trans hblk)
      subst blk'
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkLt | rfl
      · left; exact hdef v (Or.inr ⟨blk, k, ins', hblk, hkLt, hins', hmem⟩)
      · have hinsEq : ins' = ins := Option.some.inj (hins'.symm.trans hins)
        subst ins'
        right; exact List.mem_map_of_mem hmem

/-- Helper: building a `ContReachableInv` for a non-tail call at `(b, row)` returning to `(b, row + 1)`. -/
private theorem push_call_cont_inv {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (hswf : HoistSourceStaticWf runtime lay)
    {b row : Nat} {blk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    {s : State World} {dst : Nat} {wdsts : Option (List Nat)}
    (hblk : before.blocks.val[b]? = some blk)
    (hrow : row < blk.instrs.val.length)
    (hins : blk.instrs.val[row]? = some ins)
    (hneStart : ∀ dsts args fail, ins ≠ .Prim dsts .BsStartMatch args fail)
    (hh : s.frame.handlers = [])
    (hpc : s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b + row)
    (hctx : FrameContextInv edit.marks lay.proj.entryBlkS.params.val s.process.heap.size s.frame.regs)
    (hdef : FrameDefinedInv lay.proj.entryBlkS.params.val hswf.avail b row s.frame.regs)
    (hdsts : wdsts.getD [dst] = (allInstrDests ins).map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val)) :
    ContReachableInv lay hswf.avail s.process.heap.size ⟨s.advance.frame, dst, wdsts⟩ := by
  have htracks := (ctx_values_sound edit.classification).1
  intro _
  refine ⟨hh, fun b' blk' row' hblk' hrow' hpc' => ?_⟩
  have hpcAdv : s.advance.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b + (row + 1) := by
    simp only [State.advance, State.atPc, hpc, Nat.add_assoc]
  obtain ⟨rfl, rfl⟩ := blockPc_row_inj hblk' hrow' hblk (Nat.succ_le_of_lt hrow) (hpc'.symm.trans hpcAdv)
  refine ⟨hctx, allInstrDests ins, hdsts, ?_, ?_⟩
  · intro d hd hctxD
    exact hswf.uniqueDefNonStart b' blk row ins hblk hins hneStart d hd (htracks d.val hctxD)
  · intro v hrowV
    rcases hrowV with hbd | ⟨blk0, k, ins0, hblk0, hk, hins0, hmem⟩
    · right; exact hdef v (Or.inl hbd)
    · have hblkEq : blk0 = blk := Option.some.inj (hblk0.symm.trans hblk)
      subst blk0
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkLt | rfl
      · right; exact hdef v (Or.inr ⟨blk, k, ins0, hblk, hkLt, hins0, hmem⟩)
      · have hinsEq : ins0 = ins := Option.some.inj (hins0.symm.trans hins)
        subst ins0
        left; exact hmem

private theorem list_mapM_length {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs' ih =>
    cases ha : f a with
    | none => simp [List.mapM_cons, ha] at h
    | some b =>
      cases hxs : xs'.mapM f with
      | none => simp [List.mapM_cons, ha, hxs] at h
      | some bs =>
        simp only [List.mapM_cons, ha, hxs, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        subst h; simp [ih hxs]

private theorem SourceReachableInv.charge {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {lay : HoistExtProgramLayout source target edit}
    {avail : HoistSsaAvailability before} {s : State World}
    (runtime : Runtime World) (cost : Nat)
    (hinv : SourceReachableInv lay avail s) :
    SourceReachableInv lay avail (s.charge runtime cost).2 := by
  have h1 : (s.charge runtime cost).2.frame = s.frame := by simp [State.charge]
  have h2 : (s.charge runtime cost).2.stack = s.stack := by simp [State.charge]
  have h3 : (s.charge runtime cost).2.process.heap = s.process.heap := by simp [State.charge]
  refine ⟨by rw [h1]; exact hinv.frameHandlers, by rw [h2]; exact hinv.stackHandlers,
    fun hin b blk row hblk hrow hpc => ?_, fun c hc => ?_⟩
  · rw [h1] at hin hpc ⊢; rw [h3]; exact hinv.curFrame hin b blk row hblk hrow hpc
  · rw [h2] at hc; rw [h3]; exact hinv.stackInv c hc

/-- Helper: `enterCall` from an in-function call site (with valid call-target arity and valid
pushed continuation if non-tail) preserves `SourceReachableInv`. -/
private theorem sourceReachableInv_of_enterCall {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (hswf : HoistSourceStaticWf runtime lay)
    {s s' : State World} {pt : Point} {vals : List FullVal} {mode : CallMode} {tr : Trace}
    (hinv : SourceReachableInv lay hswf.avail s)
    (hcall : enterCall s pt vals mode = .next tr s')
    (hpush : ∀ c, mode ≠ .tail → c ∈ callStack s mode →
      ContReachableInv lay hswf.avail s.process.heap.size c ∧ c.frame.handlers = [])
    (htgt : InFuncPc lay pt →
      pt.pc = lay.proj.baseBefore ∧ vals.length = lay.proj.entryBlkS.params.val.length) :
    SourceReachableInv lay hswf.avail s' := by
  have hinfo : s'.frame = ⟨pt, fun i => vals[i]?, [], none⟩ ∧
      s'.stack = callStack s mode ∧ s'.process = s.process := by
    cases mode <;> simp only [enterCall, callStack] at hcall ⊢ <;> cases hcall <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hf, hst, hproc⟩ := hinfo
  refine ⟨by rw [hf], fun c hc => ?_, fun hin b blk row hblk hrow hpc => ?_, fun c hc => ?_⟩
  · rw [hst] at hc
    cases mode with
    | tail => exact hinv.stackHandlers c hc
    | keep _ => exact (hpush c (by intro h; cases h) hc).2
    | keepMany _ => exact (hpush c (by intro h; cases h) hc).2
  · rw [hf] at hin hpc ⊢
    obtain ⟨hpc0, hlen⟩ := htgt hin
    have hblk0 : before.blocks.val[0]? = some lay.proj.entryBlkS := by
      simpa [List.head?_eq_getElem?] using lay.proj.entryS
    have hpc0' : CoreToFullSsa.blockPc before lay.proj.baseBefore 0 + 0 = lay.proj.baseBefore := by
      simp [CoreToFullSsa.blockPc]
    obtain ⟨rfl, rfl⟩ := blockPc_row_inj hblk hrow hblk0 (Nat.zero_le _) (hpc.symm.trans (hpc0.trans hpc0'.symm))
    rw [hproc]
    exact entry_regs_inv lay hswf hlen s.process.heap.size
  · rw [hproc]
    rw [hst] at hc
    cases mode with
    | tail => exact hinv.stackInv c hc
    | keep _ => exact (hpush c (by intro h; cases h) hc).1
    | keepMany _ => exact (hpush c (by intro h; cases h) hc).1

/-- Helper: `invokeExport` from an in-function call site preserves `SourceReachableInv`. -/
private theorem sourceReachableInv_of_invokeExport {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (hswf : HoistSourceStaticWf runtime lay)
    {s s' : State World} {m n : Nat} {vals : List FullVal} {mode : CallMode} {tr : Trace}
    {b row : Nat} {blk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    (hinv : SourceReachableInv lay hswf.avail s)
    (hblk : before.blocks.val[b]? = some blk)
    (hpc : s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b + row)
    (hctx : FrameContextInv edit.marks lay.proj.entryBlkS.params.val s.process.heap.size s.frame.regs)
    (hdef : FrameDefinedInv lay.proj.entryBlkS.params.val hswf.avail b row s.frame.regs)
    (hnonTail : mode ≠ .tail →
      row < blk.instrs.val.length ∧ blk.instrs.val[row]? = some ins ∧
      (∀ dsts args fail, ins ≠ .Prim dsts .BsStartMatch args fail) ∧
      (∀ dst, mode = .keep dst →
        [dst] = (allInstrDests ins).map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val)) ∧
      (∀ dsts, mode = .keepMany dsts →
        dsts = (allInstrDests ins).map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val)))
    (hie : invokeExport runtime source.exports s m n vals mode = .next tr s') :
    SourceReachableInv lay hswf.avail s' := by
  have hpush : ∀ c, mode ≠ .tail → c ∈ callStack s mode →
      ContReachableInv lay hswf.avail s.process.heap.size c ∧ c.frame.handlers = [] := by
    intro c hnt hc
    obtain ⟨hrow, hins, hneStart, hkeep, hkeepMany⟩ := hnonTail hnt
    cases mode with
    | tail => exact absurd rfl hnt
    | keep dst =>
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact ⟨push_call_cont_inv lay hswf hblk hrow hins hneStart hinv.frameHandlers hpc hctx hdef
          (hkeep dst rfl), hinv.frameHandlers⟩
      · exact ⟨hinv.stackInv c hrest, hinv.stackHandlers c hrest⟩
    | keepMany dsts =>
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact ⟨push_call_cont_inv lay hswf hblk hrow hins hneStart hinv.frameHandlers hpc hctx hdef
          (hkeepMany dsts rfl), hinv.frameHandlers⟩
      · exact ⟨hinv.stackInv c hrest, hinv.stackHandlers c hrest⟩
  unfold invokeExport at hie
  cases hexp : source.exports m n vals.length with
  | function pc =>
    simp only [hexp] at hie
    exact sourceReachableInv_of_enterCall lay hswf hinv hie hpush
      (fun hin => hswf.selfExportsArity m n pc vals.length hexp hin)
  | builtin =>
    simp only [hexp, Runtime.callBif] at hie
    obtain ⟨_, h1⟩ := prepend_next_eq hie
    let w' := (runtime.invokeBif s.process.world (BifRequest.at runtime.atoms s.currentModule m n vals)).2
    split at h1
    · rename_i val _
      unfoldMachAt returnCall at h1
      cases mode with
      | tail =>
        unfold returnValue at h1
        obtain ⟨hheap, c, rest, hstS, hstS', hpt, hh, hwr⟩ := returnValues_next_heap h1
        exact sourceReachableInv_of_return lay hswf hinv (Nat.le_of_eq (congrArg Array.size hheap.symm))
          hstS hstS' hpt hh hwr
      | keep dst =>
        cases h1
        obtain ⟨hrow, hins, hneStart, hkeep, _⟩ := hnonTail (by intro h; cases h)
        have hwr : s.frame.regs.writeMany ((allInstrDests ins).map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val)) [val] =
            some (s.frame.regs.write dst val) := by
          rw [← hkeep dst rfl]; rfl
        have ⟨hctx', hdef'⟩ := advance_nonStart_inv lay hswf hblk hrow hins hneStart hwr hctx hdef (Nat.le_refl _)
        refine ⟨hinv.frameHandlers, hinv.stackHandlers, fun _ b' blk' row' hblk' hrow' hpc' => ?_,
          fun c hc => hinv.stackInv c hc⟩
        have hpcAdv : ({ s with process := { s.process with world := w' } }.advance.withRegs (s.frame.regs.write dst val)).frame.point.pc =
            CoreToFullSsa.blockPc before lay.proj.baseBefore b + (row + 1) := by
          simp only [State.withRegs, State.advance, State.atPc, hpc, Nat.add_assoc]
        obtain ⟨rfl, rfl⟩ := blockPc_row_inj hblk' hrow' hblk (Nat.succ_le_of_lt hrow) (hpc'.symm.trans hpcAdv)
        exact ⟨hctx', hdef'⟩
      | keepMany dsts =>
        cases dsts with
        | nil => cases h1
        | cons dst drest =>
          cases drest with
          | cons _ _ => cases h1
          | nil =>
            cases h1
            obtain ⟨hrow, hins, hneStart, _, hkeepMany⟩ := hnonTail (by intro h; cases h)
            have hwr : s.frame.regs.writeMany ((allInstrDests ins).map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val)) [val] =
                some (s.frame.regs.write dst val) := by
              rw [← hkeepMany [dst] rfl]; rfl
            have ⟨hctx', hdef'⟩ := advance_nonStart_inv lay hswf hblk hrow hins hneStart hwr hctx hdef (Nat.le_refl _)
            refine ⟨hinv.frameHandlers, hinv.stackHandlers, fun _ b' blk' row' hblk' hrow' hpc' => ?_,
              fun c hc => hinv.stackInv c hc⟩
            have hpcAdv : ({ s with process := { s.process with world := w' } }.advance.withRegs (s.frame.regs.write dst val)).frame.point.pc =
                CoreToFullSsa.blockPc before lay.proj.baseBefore b + (row + 1) := by
              simp only [State.withRegs, State.advance, State.atPc, hpc, Nat.add_assoc]
            obtain ⟨rfl, rfl⟩ := blockPc_row_inj hblk' hrow' hblk (Nat.succ_le_of_lt hrow) (hpc'.symm.trans hpcAdv)
            exact ⟨hctx', hdef'⟩
    · exact False.elim (raise_empty_not_next (s := { s with process := { s.process with world := w' } })
        hinv.frameHandlers hinv.stackHandlers h1)
  | undefined =>
    simp only [hexp] at hie
    exact False.elim (raise_empty_not_next hinv.frameHandlers hinv.stackHandlers hie)

/-- Helper: `execEdge` on a `Jump` or `Branch` edge from block `b` to `dst` preserves
`SourceReachableInv` (using `BsmContexts.context_phi_predecessors` for `FrameContextInv`
and `HoistSsaAvailability.edgeDef` for `FrameDefinedInv`)! -/
private theorem sourceReachableInv_of_edge {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (hwf : HoistBeforeSsaWf edit)
    (hswf : HoistSourceStaticWf runtime lay)
    {s s' : State World} {b : Nat} {blk : ssa.SsaBlock} {dst : ssa.BlockId} {args : List ssa.ValId}
    {arm : U32} {edge : Edge} {tr : Trace}
    (hinv : SourceReachableInv lay hswf.avail s)
    (hblk : before.blocks.val[b]? = some blk)
    (hjump : TermJumpEdge blk.term dst args)
    (harm : Dce.ListsArm blk.term arm dst)
    (harmArgs : ∀ margs, opt.ir.arm_args blk.term arm = ok margs →
      ∃ vec : Specret.Values, margs = some vec ∧ vec.val = args)
    (hedge : CoreToFullSsa.edge before lay.proj.baseBefore lay.proj.entryBlkS.params.val dst args = some edge)
    (hctx : FrameContextInv edit.marks lay.proj.entryBlkS.params.val s.process.heap.size s.frame.regs)
    (hdef : FrameDefinedInv lay.proj.entryBlkS.params.val hswf.avail b blk.instrs.val.length s.frame.regs)
    (hexec : execEdge runtime s edge = .next tr s') :
    SourceReachableInv lay hswf.avail s' := by
  unfold CoreToFullSsa.edge at hedge
  dsimp only [Bind.bind, Option.bind] at hedge
  cases hdstBlk : before.blocks.val[dst.val]? with
  | none => simp [hdstBlk] at hedge
  | some dstBlk =>
    simp only [hdstBlk] at hedge
    split at hedge
    · rename_i hlenEq
      cases hedge
      unfold execEdge at hexec
      dsimp only at hexec
      cases hmap : ((dstBlk.params.val.zip args).map
          (fun (p, a) => (CoreToFullSsa.slot lay.proj.entryBlkS.params.val p,
            CoreToFullSsa.operand lay.proj.entryBlkS.params.val a))).mapM
          (fun (d, op) => (op.read s.frame.regs).map (d, ·)) with
      | none => simp [hmap] at hexec
      | some pairs =>
        simp only [hmap] at hexec
        obtain ⟨hheap, hpt, hregs', hh', hst'⟩ := jump_next_heap runtime hexec
        have hlenArgs : dstBlk.params.val.length = args.length := hlenEq
        -- Extract exact `(slot p, val)` structure of `pairs`
        obtain ⟨hpairsLen, hpairsAt⟩ : ∃ hlenP : pairs.length = dstBlk.params.val.length,
            ∀ i (hi : i < dstBlk.params.val.length),
              let hiA : i < args.length := hlenArgs ▸ hi
              (pairs[i]'(hlenP.symm ▸ hi)).1 = CoreToFullSsa.slot lay.proj.entryBlkS.params.val (dstBlk.params.val[i]'hi) ∧
              (CoreToFullSsa.operand lay.proj.entryBlkS.params.val (args[i]'hiA)).read s.frame.regs =
                some (pairs[i]'(hlenP.symm ▸ hi)).2 := by
          have hgen : ∀ (ps argVs : List ssa.ValId) (out : List (Nat × FullVal)),
              (hlen : ps.length = argVs.length) →
              ((ps.zip argVs).map (fun (p, a) => (CoreToFullSsa.slot lay.proj.entryBlkS.params.val p,
                CoreToFullSsa.operand lay.proj.entryBlkS.params.val a))).mapM
                (fun (d, op) => (op.read s.frame.regs).map (d, ·)) = some out →
              ∃ hlenO : out.length = ps.length,
              ∀ i (hi : i < ps.length),
                (out[i]'(hlenO.symm ▸ hi)).1 = CoreToFullSsa.slot lay.proj.entryBlkS.params.val (ps[i]'hi) ∧
                (CoreToFullSsa.operand lay.proj.entryBlkS.params.val (argVs[i]'(hlen ▸ hi))).read s.frame.regs =
                  some (out[i]'(hlenO.symm ▸ hi)).2 := by
            intro ps
            induction ps with
            | nil =>
              intro argVs out hlen hm
              cases argVs with
              | nil => cases hm; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
              | cons _ _ => simp at hlen
            | cons p ps ih =>
              intro argVs out hlen hm
              cases argVs with
              | nil => simp at hlen
              | cons a argRest =>
                simp only [List.zip_cons_cons, List.map_cons, List.mapM_cons] at hm
                cases hr : (CoreToFullSsa.operand lay.proj.entryBlkS.params.val a).read s.frame.regs with
                | none => simp [hr] at hm
                | some val =>
                  cases hrest : ((ps.zip argRest).map (fun (p, a) => (CoreToFullSsa.slot lay.proj.entryBlkS.params.val p,
                      CoreToFullSsa.operand lay.proj.entryBlkS.params.val a))).mapM
                      (fun (d, op) => (op.read s.frame.regs).map (d, ·)) with
                  | none => simp [hr, hrest] at hm
                  | some outRest =>
                    simp only [hr, hrest, Option.map_some, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
                      Option.some.injEq] at hm
                    subst out
                    obtain ⟨hlenR, hallR⟩ := ih argRest outRest (Nat.succ.inj hlen) hrest
                    refine ⟨by simp [hlenR], fun i hi => ?_⟩
                    cases i with
                    | zero => exact ⟨rfl, hr⟩
                    | succ j => exact hallR j (Nat.lt_of_succ_lt_succ hi)
          exact hgen dstBlk.params.val args pairs hlenArgs hmap
        have htracks := (ctx_values_sound edit.classification).1
        have hnoSwitch : ∀ b0 ∈ before.blocks.val, Dce.noSwitch b0.term := by
          intro b0 hb0
          obtain ⟨t0, ht0⟩ := (core_block_projections lay.proj.funcS lay.proj.entryS hb0).2
          cases htm : b0.term <;> simp [Dce.noSwitch]
          rw [htm] at ht0; simp [CoreToFullSsa.term] at ht0
        refine ⟨hh'.trans hinv.frameHandlers, by rw [hst']; exact hinv.stackHandlers,
          fun _ b' blk' row' hblk' hrow' hpc' => ?_,
          fun c hc => by rw [hheap]; rw [hst'] at hc; exact hinv.stackInv c hc⟩
        have hpcDst : s'.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore dst.val + 0 := by
          rw [hpt]; simp
        obtain ⟨rfl, rfl⟩ := blockPc_row_inj hblk' hrow' hdstBlk (Nat.zero_le _) (hpc'.symm.trans hpcDst)
        rw [hheap, hregs']
        constructor
        · -- `FrameContextInv`: every `IsContext edit.marks v` either wasn't written or got a context arg!
          intro v val hctxV hreadV
          by_cases hvMem : v ∈ dstBlk.params.val
          · -- Written by `pairs`: find the LAST write to `slot entry v` in `pairs` (every occurrence has `IsContext` arg!)
            have hlast : ∀ (ps : List (Nat × FullVal)) (r0 : RegFile),
                (∀ q ∈ ps, q.1 = CoreToFullSsa.slot lay.proj.entryBlkS.params.val v →
                  ∃ addr, q.2 = .matchCtx addr ∧ addr < s.process.heap.size) →
                (∀ val0, r0 (CoreToFullSsa.slot lay.proj.entryBlkS.params.val v) = some val0 →
                  ∃ addr, val0 = .matchCtx addr ∧ addr < s.process.heap.size) →
                ∀ val1, (ps.foldl (fun r (d, x) => r.write d x) r0)
                  (CoreToFullSsa.slot lay.proj.entryBlkS.params.val v) = some val1 →
                ∃ addr, val1 = .matchCtx addr ∧ addr < s.process.heap.size := by
              intro ps
              induction ps with
              | nil => intro r0 _ hr0 val1 h1; exact hr0 val1 h1
              | cons q qs ih =>
                intro r0 hqs hr0 val1 h1
                simp only [List.foldl_cons] at h1
                refine ih (r0.write q.1 q.2) (fun x hx => hqs x (List.mem_cons_of_mem _ hx)) ?_ val1 h1
                intro val2 h2
                by_cases hqk : CoreToFullSsa.slot lay.proj.entryBlkS.params.val v = q.1
                · rw [hqk, reg_write_eq] at h2
                  cases Option.some.inj h2
                  exact hqs q (List.mem_cons_self ..) hqk.symm
                · rw [reg_write_ne r0 hqk] at h2
                  exact hr0 val2 h2
            refine hlast pairs s.frame.regs ?_ (fun val0 h0 => hctx v val0 hctxV h0) val hreadV
            intro q hq hqSlot
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
            have hiP : i < dstBlk.params.val.length := hpairsLen ▸ hi
            obtain ⟨hslotI, hreadI⟩ := hpairsAt i hiP
            have hvEq : dstBlk.params.val[i]'hiP = v :=
              slot_inj_of_nodup hswf.entryNodup (hslotI.symm.trans hqSlot)
            have hdstPos : 0 < dst.val := by
              by_contra h0
              have hd0 : dst.val = 0 := by omega
              have hblk0 : before.blocks.val[0]? = some lay.proj.entryBlkS := by
                simpa [List.head?_eq_getElem?] using lay.proj.entryS
              have hEqB : dstBlk = lay.proj.entryBlkS := Option.some.inj ((hd0 ▸ hdstBlk).symm.trans hblk0)
              have hvIn0 : v ∈ lay.proj.entryBlkS.params.val := hEqB ▸ hvMem
              exact hswf.uniqueDefEntry v (htracks v.val hctxV) hvIn0
            have hbLt : b < before.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
            have hbU32 : b < 2 ^ 32 := Nat.lt_trans hbLt hwf.blocksBound
            let bU32 : U32 := UScalar.ofNatCore b hbU32
            let dstU : Usize := UScalar.cast .Usize dst
            have hdstU : dstU.val = dst.val := cast_usize dst
            let iU : Usize := UScalar.ofNatCore i (Nat.lt_trans hiP dstBlk.params.len.hBounds)
            have hinc : Dce.IncomingOrigin before.blocks.val before.blocks.val.length dstU.val (bU32, arm) :=
              ⟨hdstU.symm ▸ (List.getElem?_eq_some_iff.mp hdstBlk).1, by simpa [bU32] using hbLt,
                blk, dst, by simpa [bU32] using hblk, hdstU.symm, harm⟩
            obtain ⟨argV, heaArg, hctxArg⟩ := context_phi_predecessors edit.classification
              (Nat.le_of_lt hwf.blocksBound) hnoSwitch (hdstU.symm ▸ hdstPos) (hdstU.symm ▸ hdstBlk)
              (by show dstBlk.params.val[iU.val]? = some v; rw [show iU.val = i from rfl, List.getElem?_eq_getElem hiP, hvEq])
              hctxV bU32 arm hinc
            -- Extract `argV = args[i]` from `opt.rewrite.edge_arg before bU32 arm iU = ok (some argV)`
            have hargEq : args[i]'(hlenArgs ▸ hiP) = argV := by
              simp only [opt.rewrite.edge_arg, lift, bind_ok] at heaArg
              obtain ⟨blkE, hblkE, heaArg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heaArg
              have hblkEAt : before.blocks.val[b]? = some blkE := by
                simpa [bU32, cast_usize] using Specret.read_row hblkE
              have hblkEq : blkE = blk := Option.some.inj (hblkEAt.symm.trans hblk)
              subst blkE
              obtain ⟨margs, hma, heaArg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heaArg
              obtain ⟨vec, rfl, hvecEq⟩ := harmArgs margs hma
              simp only at heaArg
              split at heaArg
              · obtain ⟨r, hidx, heaArg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heaArg
                cases Option.some.inj (Result.ok_injective heaArg)
                obtain ⟨inside, hval⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
                have hget : vec.val[iU.val]? = some argV := by
                  rw [List.getElem?_eq_getElem inside, hval]
                have hiEq : iU.val = i := rfl
                rw [hiEq, hvecEq, List.getElem?_eq_getElem (hlenArgs ▸ hiP)] at hget
                exact Option.some.inj hget
              · cases Result.ok_injective heaArg
            rw [hargEq] at hreadI
            exact hctx argV (pairs[i]'hi).2 hctxArg hreadI
          · -- Not in `dstBlk.params.val`: slot unchanged!
            have hnotSlot : ∀ q ∈ pairs, q.1 ≠ CoreToFullSsa.slot lay.proj.entryBlkS.params.val v := by
              intro q hq hqSlot
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
              have hiP : i < dstBlk.params.val.length := hpairsLen ▸ hi
              obtain ⟨hslotI, _⟩ := hpairsAt i hiP
              have hvEq : dstBlk.params.val[i]'hiP = v :=
                slot_inj_of_nodup hswf.entryNodup (hslotI.symm.trans hqSlot)
              exact hvMem (hvEq ▸ List.getElem_mem hiP)
            simp only [State.withRegs, operand_read_eq_regs] at hreadV
            rw [reg_foldl_write_ne s.frame.regs _ pairs hnotSlot] at hreadV
            exact hctx v val hctxV hreadV
        · -- `FrameDefinedInv` at `(dst, 0)` from `hswf.avail.edgeDef`
          intro v hrowV
          have hblkDef : hswf.avail.blkDef dst.val v := by
            rcases hrowV with h1 | ⟨_, k, _, _, hk, _, _⟩
            · exact h1
            · omega
          simp only [State.withRegs, operand_read_eq_regs]
          apply reg_foldl_write_defined
          rcases hswf.avail.edgeDef b blk dst args dstBlk v hblk hjump hdstBlk hblkDef with hmemP | hbdB | ⟨k, ins0, hk, hins0, hmemD⟩
          · right
            obtain ⟨i, hiP, rfl⟩ := List.mem_iff_getElem.mp hmemP
            have hi : i < pairs.length := hpairsLen.symm ▸ hiP
            refine ⟨(pairs[i]'hi).2, ?_⟩
            have hpairEq : (CoreToFullSsa.slot lay.proj.entryBlkS.params.val (dstBlk.params.val[i]'hiP), (pairs[i]'hi).2) =
                pairs[i]'hi := by
              ext
              · exact (hpairsAt i hiP).1.symm
              · rfl
            rw [hpairEq]
            exact List.getElem_mem hi
          · left; exact hdef v (Or.inl hbdB)
          · left; exact hdef v (Or.inr ⟨blk, k, ins0, hblk, hk, hins0, hmemD⟩)
    · simp at hedge


/-- **Single-Step Preservation of `SourceReachableInv` (`sourceReachableInv_step`):**
Every continuing `FullSsa.step runtime source s = .next tr s'` preserves `SourceReachableInv`
(covering external steps, in-function `.prim` instructions including `.BsStartMatch` and fail-block
side exits, in-function `.control` instructions including non-tail calls and `RedsCheck`, and
in-function terminators including `Jump`/`Branch`/`Return`/`TailCall*`). -/
theorem sourceReachableInv_step {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (hwf : HoistBeforeSsaWf edit)
    (hswf : HoistSourceStaticWf runtime lay)
    {s s' : State World} {tr : Trace}
    (hinv : SourceReachableInv lay hswf.avail s)
    (hstep : step runtime source s = .next tr s') :
    SourceReachableInv lay hswf.avail s' := by
  have hheapMono := step_heap_mono runtime source hstep
  by_cases hinS : InFuncPc lay s.frame.point
  · -- In-function step: decode `(b, blk, row)` from `s.frame.point`
    obtain ⟨hmodS, hgeS, hltS⟩ := hinS
    obtain ⟨b, blk, row, hblk, hrowLe, hpc⟩ := decodePc_of_function lay.proj.funcS hgeS hltS
    have ⟨hctx, hdef⟩ := hinv.curFrame ⟨hmodS, hgeS, hltS⟩ b blk row hblk hrowLe hpc
    have hplacedS : ∀ off (hoff : off < lay.proj.arrS.size),
        (source.blocks s.currentModule)[lay.proj.baseBefore + off]? = some (lay.proj.arrS[off]'hoff) := by
      rw [show s.currentModule = lay.proj.modAtom from hmodS]
      exact lay.proj.placedS
    by_cases hrowLt : row < blk.instrs.val.length
    · -- Instruction row `row < blk.instrs.val.length`
      let ins := blk.instrs.val[row]'hrowLt
      have hinsAt : blk.instrs.val[row]? = some ins := List.getElem?_eq_getElem hrowLt
      have hcode := codeAt_instr_of_function lay.proj.funcS hplacedS lay.proj.entryS hblk hrowLt hpc
      cases hproj : CoreToFullSsa.instr before lay.proj.baseBefore lay.proj.entryBlkS.params.val ins lay.proj.linkBefore with
      | none =>
        rw [hproj] at hcode
        unfold step at hstep
        simp only [CoreToFullSsa.codeAt] at hcode
        rw [hcode] at hstep; cases hstep
      | some fblk =>
        rw [hproj] at hcode
        have hstep' : exec runtime source s fblk = .next tr s' := by
          unfold step at hstep
          have hcode' : (source.blocks s.currentModule)[s.frame.point.pc]? = some fblk := by
            simpa [CoreToFullSsa.codeAt, hmodS] using hcode
          simpa [hcode'] using hstep
        cases fblk with
        | prim pb =>
          obtain ⟨hrepl, hbsStart, hfailInfo⟩ := instr_prim_info hproj
          simp only [exec, execPrim] at hstep'
          cases hargs : pb.args.mapM (Operand.read s.frame.regs) with
          | none => simp [hargs] at hstep'
          | some vals =>
            simp only [hargs] at hstep'
            cases hev : pb.op.eval runtime s.currentModule s.process vals with
            | malformed => simp [hev] at hstep'
            | values defs proc' tr0 =>
              simp only [hev] at hstep'
              cases hbind : bindResults s.frame.regs pb.replacements defs with
              | none => simp [hbind] at hstep'
              | some regs' =>
                simp only [hbind] at hstep'
                have hheap' : s.process.heap.size ≤ proc'.heap.size :=
                  (primEval_heap_mono runtime s.currentModule s.process pb.op vals).1 defs proc' tr0 hev
                have hstartLive : pb.op = .bsStartMatch → ∃ addr, defs = [.matchCtx addr] ∧ addr < proc'.heap.size :=
                  fun hopStart => primEval_bsStartMatch_live runtime s.currentModule s.process vals defs proc' tr0 (hopStart ▸ hev)
                cases hstep'
                have hwr : s.frame.regs.writeMany ((allInstrDests ins).map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val)) defs =
                    some regs' := by
                  rw [← hrepl, reg_writeMany_eq_foldl]
                  unfold bindResults at hbind
                  exact hbind
                refine ⟨hinv.frameHandlers, hinv.stackHandlers, fun _ b' blk' row' hblk' hrow' hpc' => ?_,
                  fun c hc => (hinv.stackInv c hc).mono hheap'⟩
                have hpcAdv : ({ s with process := proc' }.advance.withRegs regs').frame.point.pc =
                    CoreToFullSsa.blockPc before lay.proj.baseBefore b + (row + 1) := by
                  simp only [State.withRegs, State.advance, State.atPc, hpc, Nat.add_assoc]
                obtain ⟨rfl, rfl⟩ := blockPc_row_inj hblk' hrow' hblk (Nat.succ_le_of_lt hrowLt) (hpc'.symm.trans hpcAdv)
                by_cases hopStart : pb.op = .bsStartMatch
                · -- `.BsStartMatch` success: writes `.matchCtx addr` with `addr < proc'.heap.size`!
                  obtain ⟨addr, hdefsEq, haddrLt⟩ := hstartLive hopStart
                  subst defs
                  constructor
                  · intro v val hctxV hreadV
                    by_cases hvMem : v ∈ allInstrDests ins
                    · -- `v` is the unique destination of `.BsStartMatch`
                      rw [reg_writeMany_eq_foldl] at hwr
                      split at hwr
                      · rename_i hlen1
                        cases Option.some.inj hwr
                        cases hds : allInstrDests ins with
                        | nil => simp [hds] at hlen1
                        | cons d0 drest =>
                          cases drest with
                          | cons _ _ => simp [hds] at hlen1
                          | nil =>
                            have hvEq : v = d0 := by simpa [hds] using hvMem
                            subst hvEq
                            simp only [hds, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
                              List.foldl_cons, List.foldl_nil, State.withRegs, operand_read_eq_regs, reg_write_eq] at hreadV
                            cases Option.some.inj hreadV
                            exact ⟨addr, rfl, haddrLt⟩
                      · cases hwr
                    · have hnotSlot : CoreToFullSsa.slot lay.proj.entryBlkS.params.val v ∉
                          (allInstrDests ins).map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val) := by
                        intro hm
                        obtain ⟨d, hd, hslotEq⟩ := List.mem_map.mp hm
                        exact hvMem (slot_inj_of_nodup hswf.entryNodup hslotEq ▸ hd)
                      have hsame := reg_writeMany_ne hwr hnotSlot
                      simp only [State.withRegs, operand_read_eq_regs] at hreadV
                      rw [hsame] at hreadV
                      exact (hctx.mono hheap') v val hctxV hreadV
                  · intro v hrowV
                    simp only [State.withRegs, operand_read_eq_regs]
                    apply reg_writeMany_defined hwr
                    rcases hrowV with hbd | ⟨blk0, k, ins0, hblk0, hk, hins0, hmem⟩
                    · left; exact hdef v (Or.inl hbd)
                    · have hblkEq : blk0 = blk := Option.some.inj (hblk0.symm.trans hblk)
                      subst blk0
                      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkLt | rfl
                      · left; exact hdef v (Or.inr ⟨blk, k, ins0, hblk, hkLt, hins0, hmem⟩)
                      · have hinsEq : ins0 = ins := Option.some.inj (hins0.symm.trans hinsAt)
                        subst ins0
                        right; exact List.mem_map_of_mem hmem
                · -- Non-`.BsStartMatch` prim: `advance_nonStart_inv`!
                  have hneStart : ∀ dsts args fail, ins ≠ .Prim dsts .BsStartMatch args fail := by
                    intro dsts args fail hEq
                    rw [hEq] at hproj
                    simp only [CoreToFullSsa.instr, Option.bind_eq_bind] at hproj
                    cases hp : CoreToFullSsa.prim .BsStartMatch <;> simp only [hp, Option.bind_none, Option.bind_some] at hproj
                    · cases hproj
                    · cases hc : (bridge continuation) before lay.proj.baseBefore fail <;>
                        simp only [hc, Option.bind_none, Option.bind_some, Option.pure_def, Option.some.injEq] at hproj
                      · cases hproj
                      · cases hproj; unfold CoreToFullSsa.prim at hp; cases hp; exact hopStart rfl
                  exact advance_nonStart_inv lay hswf hblk hrowLt hinsAt hneStart hwr hctx hdef hheap'
            | failed exc proc' tr0 =>
              simp only [hev] at hstep'
              obtain ⟨_, h1⟩ := prepend_next_eq hstep'
              have hheap' : s.process.heap.size ≤ proc'.heap.size :=
                (primEval_heap_mono runtime s.currentModule s.process pb.op vals).2 exc proc' tr0 hev
              cases hfb : pb.failBlock with
              | none =>
                simp only [hfb] at h1
                exact False.elim (raise_empty_not_next (s := { s with process := proc' })
                  hinv.frameHandlers hinv.stackHandlers h1)
              | some p =>
                simp only [hfb] at h1
                obtain ⟨fb, fbBlk, hfailPred, hfbBlk, rfl⟩ := hfailInfo p hfb
                obtain ⟨hheapJ, hptJ, hregsJ, hhJ, hstJ⟩ := jump_next_heap runtime h1
                have hheapEq : s'.process.heap.size = proc'.heap.size := congrArg Array.size hheapJ
                refine ⟨hhJ.trans hinv.frameHandlers, by rw [hstJ]; exact hinv.stackHandlers,
                  fun _ b' blk' row' hblk' hrow' hpc' => ?_,
                  fun c hc => by rw [hheapEq]; rw [hstJ] at hc; exact (hinv.stackInv c hc).mono hheap'⟩
                have hpcFb : s'.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore fb.val + 0 := by
                  rw [hptJ]; simp
                obtain ⟨rfl, rfl⟩ := blockPc_row_inj hblk' hrow' hfbBlk (Nat.zero_le _) (hpc'.symm.trans hpcFb)
                rw [hheapEq, hregsJ]
                refine ⟨hctx.mono hheap', fun v hrowV => ?_⟩
                have hblkDef : hswf.avail.blkDef fb.val v := by
                  rcases hrowV with h1 | ⟨_, k, _, _, hk, _, _⟩
                  · exact h1
                  · omega
                rcases hswf.avail.failEdgeDef b blk row ins fb v hblk hinsAt hfailPred hblkDef with
                  hbdB | ⟨k, ins', hk, hins', hmem⟩
                · exact hdef v (Or.inl hbdB)
                · exact hdef v (Or.inr ⟨blk, k, ins', hblk, hk, hins', hmem⟩)
        | control ct =>
          obtain ⟨hneStart, hctCases⟩ := instr_control_info hproj
          simp only [exec, execTerm] at hstep'
          rcases hctCases with ⟨cost, rfl, hnoDests⟩ | ⟨pc, args, rfl⟩ | ⟨pc, params, args, rfl⟩ |
            ⟨m, n, args, rfl⟩ | ⟨m, n, args, d, hdEq, rfl⟩ | ⟨fv, args, d, hdEq, rfl⟩ | ⟨mv, fv, args, d, hdEq, rfl⟩
          · -- `checkReductions`
            simp only [State.charge] at hstep'
            cases hstep'
            have hwr : s.frame.regs.writeMany ((allInstrDests ins).map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val)) [] =
                some s.frame.regs := by rw [hnoDests]; rfl
            have ⟨hctx', hdef'⟩ := advance_nonStart_inv lay hswf hblk hrowLt hinsAt hneStart hwr hctx hdef (Nat.le_refl _)
            refine ⟨hinv.frameHandlers, hinv.stackHandlers, fun _ b' blk' row' hblk' hrow' hpc' => ?_,
              fun c hc => hinv.stackInv c hc⟩
            have hpcAdv : (s.charge runtime cost).2.advance.frame.point.pc =
                CoreToFullSsa.blockPc before lay.proj.baseBefore b + (row + 1) := by
              simp only [State.charge, State.advance, State.atPc, hpc, Nat.add_assoc]
            obtain ⟨rfl, rfl⟩ := blockPc_row_inj hblk' hrow' hblk (Nat.succ_le_of_lt hrowLt) (hpc'.symm.trans hpcAdv)
            exact ⟨hctx', hdef'⟩
          · -- `callDirect pc args (.keepMany ...)`
            cases hargs : args.mapM (Operand.read s.frame.regs) with
            | none => simp [hargs] at hstep'
            | some vals =>
              simp only [hargs, callLocal] at hstep'
              obtain ⟨_, h1⟩ := prepend_next_eq hstep'
              have hinvCh : SourceReachableInv lay hswf.avail (s.charge runtime 1).2 := hinv.charge runtime 1
              refine sourceReachableInv_of_enterCall lay hswf hinvCh h1 ?_ ?_
              · intro c _ hc
                rcases List.mem_cons.mp hc with rfl | hrest
                · exact ⟨push_call_cont_inv lay hswf hblk hrowLt hinsAt hneStart hinv.frameHandlers hpc hctx hdef rfl,
                    hinv.frameHandlers⟩
                · exact ⟨hinv.stackInv c hrest, hinv.stackHandlers c hrest⟩
              · intro hin
                have hlenVals : vals.length = args.length := list_mapM_length hargs
                have hin' : InFuncPc lay ⟨lay.proj.modAtom, pc⟩ := by
                  simpa [InFuncPc, State.charge, State.currentModule, hmodS] using hin
                obtain ⟨hpc0, hlenArgs⟩ := hswf.selfLocalTarget b blk row ins pc args _ hblk
                  (Or.inl ⟨hrowLt, hinsAt, Or.inl hproj⟩) hin'
                exact ⟨hpc0, hlenVals.trans hlenArgs⟩
          · -- `callWorker pc params args (.keepMany ...)`
            cases hargs : args.mapM (Operand.read s.frame.regs) with
            | none => simp [hargs] at hstep'
            | some vals =>
              simp only [hargs] at hstep'
              split at hstep'
              · unfold callLocal at hstep'
                obtain ⟨_, h1⟩ := prepend_next_eq hstep'
                have hinvCh : SourceReachableInv lay hswf.avail (s.charge runtime 1).2 := hinv.charge runtime 1
                refine sourceReachableInv_of_enterCall lay hswf hinvCh h1 ?_ ?_
                · intro c _ hc
                  rcases List.mem_cons.mp hc with rfl | hrest
                  · exact ⟨push_call_cont_inv lay hswf hblk hrowLt hinsAt hneStart hinv.frameHandlers hpc hctx hdef rfl,
                      hinv.frameHandlers⟩
                  · exact ⟨hinv.stackInv c hrest, hinv.stackHandlers c hrest⟩
                · intro hin
                  have hlenVals : vals.length = args.length := list_mapM_length hargs
                  have hin' : InFuncPc lay ⟨lay.proj.modAtom, pc⟩ := by
                    simpa [InFuncPc, State.charge, State.currentModule, hmodS] using hin
                  obtain ⟨hpc0, hlenArgs⟩ := hswf.selfLocalTarget b blk row ins pc args _ hblk
                    (Or.inl ⟨hrowLt, hinsAt, Or.inr ⟨params, hproj⟩⟩) hin'
                  exact ⟨hpc0, hlenVals.trans hlenArgs⟩
              · cases hstep'
          · -- `callImport m n args (.keepMany ...)`
            cases hargs : args.mapM (Operand.read s.frame.regs) with
            | none => simp [hargs] at hstep'
            | some vals =>
              simp only [hargs, callExt] at hstep'
              obtain ⟨_, h1⟩ := prepend_next_eq hstep'
              have hinvCh : SourceReachableInv lay hswf.avail (s.charge runtime 1).2 := hinv.charge runtime 1
              exact sourceReachableInv_of_invokeExport lay hswf hinvCh hblk hpc hctx hdef
                (fun _ => ⟨hrowLt, hinsAt, hneStart, fun _ hc => (by cases hc), fun _ hEq => (by cases hEq; rfl)⟩) h1
          · -- `callImport m n args (.keep (slot entry d))`
            cases hargs : args.mapM (Operand.read s.frame.regs) with
            | none => simp [hargs] at hstep'
            | some vals =>
              simp only [hargs, callExt] at hstep'
              obtain ⟨_, h1⟩ := prepend_next_eq hstep'
              have hinvCh : SourceReachableInv lay hswf.avail (s.charge runtime 1).2 := hinv.charge runtime 1
              exact sourceReachableInv_of_invokeExport lay hswf hinvCh hblk hpc hctx hdef
                (fun _ => ⟨hrowLt, hinsAt, hneStart, fun _ hEq => (by cases hEq; simp [hdEq]), fun _ hc => (by cases hc)⟩) h1
          · -- `callClosure fv args (.keep (slot entry d))`
            cases hfv : fv.read s.frame.regs <;> cases hargs : args.mapM (Operand.read s.frame.regs) <;>
              simp only [hfv, hargs] at hstep'
            all_goals try cases hstep'
            rename_i funVal vals
            unfold callFun at hstep'
            obtain ⟨_, h1⟩ := prepend_next_eq hstep'
            have hinvCh : SourceReachableInv lay hswf.avail (s.charge runtime 1).2 := hinv.charge runtime 1
            cases funVal with
            | fn targetFun captures =>
              dsimp only at h1
              obtain ⟨_, h2⟩ := prepend_next_eq h1
              cases targetFun with
              | «local» m i a =>
                dsimp only at h2
                split at h2
                · exact False.elim (raise_empty_not_next hinvCh.frameHandlers hinvCh.stackHandlers h2)
                · rename_i hneArity
                  have harity : vals.length = a := by omega
                  cases hfn : source.funs m i with
                  | none => rw [hfn] at h2; cases h2
                  | some fe =>
                    rw [hfn] at h2; dsimp only at h2
                    split at h2
                    · rename_i hsig
                      refine sourceReachableInv_of_enterCall lay hswf hinvCh h2 ?_ ?_
                      · intro c _ hc
                        rcases List.mem_cons.mp hc with rfl | hrest
                        · exact ⟨push_call_cont_inv lay hswf hblk hrowLt hinsAt hneStart hinv.frameHandlers hpc hctx hdef
                            (by simp [hdEq]), hinv.frameHandlers⟩
                        · exact ⟨hinv.stackInv c hrest, hinv.stackHandlers c hrest⟩
                      · intro hin
                        obtain ⟨hpc0, hlenFe⟩ := hswf.selfFunsArity m i fe hfn hin
                        have haEq : fe.signature.arity = a := congrArg FunSignature.arity hsig
                        have hcEq : fe.signature.captures = captures.length := congrArg FunSignature.captures hsig
                        exact ⟨hpc0, by rw [List.length_append, harity, ← haEq, ← hcEq]; exact hlenFe⟩
                    · cases h2
              | exported m n a =>
                dsimp only at h2
                split at h2
                · exact sourceReachableInv_of_invokeExport lay hswf hinvCh hblk hpc hctx hdef
                    (fun _ => ⟨hrowLt, hinsAt, hneStart, fun _ hEq => (by cases hEq; simp [hdEq]), fun _ hc => (by cases hc)⟩) h2
                · exact False.elim (raise_empty_not_next hinvCh.frameHandlers hinvCh.stackHandlers h2)
              | legacy _ => cases h2
            | _ =>
              dsimp only at h1
              exact False.elim (raise_empty_not_next hinvCh.frameHandlers hinvCh.stackHandlers h1)
          · -- `callApply mv fv args (.keep (slot entry d))`
            cases hmv : mv.read s.frame.regs <;> cases hfv : fv.read s.frame.regs <;>
              cases hargs : args.mapM (Operand.read s.frame.regs) <;> simp only [hmv, hfv, hargs] at hstep'
            all_goals try cases hstep'
            unfold apply at hstep'
            obtain ⟨_, h1⟩ := prepend_next_eq hstep'
            have hinvCh : SourceReachableInv lay hswf.avail (s.charge runtime 1).2 := hinv.charge runtime 1
            split at h1
            · obtain ⟨_, h2⟩ := prepend_next_eq h1
              exact sourceReachableInv_of_invokeExport lay hswf hinvCh hblk hpc hctx hdef
                (fun _ => ⟨hrowLt, hinsAt, hneStart, fun _ hEq => (by cases hEq; simp [hdEq]), fun _ hc => (by cases hc)⟩) h2
            · exact False.elim (raise_empty_not_next hinvCh.frameHandlers hinvCh.stackHandlers h1)
    · -- Terminator row `row = blk.instrs.val.length`
      have hrowEq : row = blk.instrs.val.length := Nat.le_antisymm hrowLe (Nat.not_lt.mp hrowLt)
      subst hrowEq
      have hcode := codeAt_term_of_function lay.proj.funcS hplacedS lay.proj.entryS hblk hpc
      cases hproj : CoreToFullSsa.term before lay.proj.baseBefore lay.proj.entryBlkS.params.val lay.proj.localBefore blk.term lay.proj.linkBefore with
      | none =>
        rw [hproj] at hcode
        unfold step at hstep
        simp only [CoreToFullSsa.codeAt] at hcode
        rw [hcode] at hstep; cases hstep
      | some ft =>
        rw [hproj] at hcode
        have hstep' : execTerm runtime source s ft = .next tr s' := by
          unfold step at hstep
          have hcode' : (source.blocks s.currentModule)[s.frame.point.pc]? = some (.control ft) := by
            simpa [CoreToFullSsa.codeAt, State.currentModule, hmodS] using hcode
          simpa [hcode', exec] using hstep
        cases htm : blk.term with
        | Return values =>
          rw [htm] at hproj; simp only [CoreToFullSsa.term, Option.some.injEq] at hproj; subst ft
          simp only [execTerm] at hstep'
          cases hvs : (values.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)).mapM (Operand.read s.frame.regs) with
          | none => simp [hvs] at hstep'
          | some vals =>
            simp only [hvs] at hstep'
            obtain ⟨hheap, c, rest, hstS, hstS', hpt, hh, hwr⟩ := returnValues_next_heap hstep'
            exact sourceReachableInv_of_return lay hswf hinv (Nat.le_of_eq (congrArg Array.size hheap.symm))
              hstS hstS' hpt hh hwr
        | Jump dst args =>
          rw [htm] at hproj
          simp only [CoreToFullSsa.term, Option.bind_eq_bind] at hproj
          cases hedge : CoreToFullSsa.edge before lay.proj.baseBefore lay.proj.entryBlkS.params.val dst args.val with
          | none => simp [hedge] at hproj
          | some e =>
            simp only [hedge, Option.bind_some, Option.pure_def, Option.some.injEq] at hproj
            subst ft
            simp only [execTerm, Operand.read, ↓reduceIte] at hstep'
            exact sourceReachableInv_of_edge (arm := opt.ir.ARM_JUMP) lay hwf hswf hinv hblk
              (htm ▸ TermJumpEdge.jump)
              ((Dce.lists_reference_arm (by simp [htm, Dce.noSwitch])).mpr
                ⟨args, by simp [htm, Dce.referenceArms]⟩)
              (fun margs hma => by
                rw [htm] at hma; unfold opt.ir.arm_args at hma; simp only [opt.ir.ARM_JUMP, ↓reduceIte] at hma
                cases Result.ok_injective hma; exact ⟨args, rfl, rfl⟩)
              hedge hctx hdef hstep'
        | Branch cond tDst tArgs fDst fArgs =>
          rw [htm] at hproj
          simp only [CoreToFullSsa.term, Option.bind_eq_bind] at hproj
          cases hte : CoreToFullSsa.edge before lay.proj.baseBefore lay.proj.entryBlkS.params.val tDst tArgs.val with
          | none => simp [hte] at hproj
          | some te =>
            cases hfe : CoreToFullSsa.edge before lay.proj.baseBefore lay.proj.entryBlkS.params.val fDst fArgs.val with
            | none => simp [hte, hfe] at hproj
            | some fe =>
              simp only [hte, hfe, Option.bind_some, Option.pure_def, Option.some.injEq] at hproj
              subst ft
              simp only [execTerm] at hstep'
              cases hc : (CoreToFullSsa.operand lay.proj.entryBlkS.params.val cond).read s.frame.regs with
              | none => simp [hc] at hstep'
              | some v =>
                cases v <;> simp only [hc] at hstep'
                all_goals try cases hstep'
                rename_i bval
                cases bval
                · exact sourceReachableInv_of_edge (arm := opt.ir.ARM_ELSE) lay hwf hswf hinv hblk
                    (htm ▸ TermJumpEdge.branchNo)
                    ((Dce.lists_reference_arm (by simp [htm, Dce.noSwitch])).mpr
                      ⟨fArgs, by simp [htm, Dce.referenceArms]⟩)
                    (fun margs hma => by
                      rw [htm] at hma; unfold opt.ir.arm_args at hma
                      have hne : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by simp [opt.ir.ARM_ELSE, opt.ir.ARM_THEN]
                      simp only [hne, ↓reduceIte] at hma
                      cases Result.ok_injective hma; exact ⟨fArgs, rfl, rfl⟩)
                    hfe hctx hdef hstep'
                · exact sourceReachableInv_of_edge (arm := opt.ir.ARM_THEN) lay hwf hswf hinv hblk
                    (htm ▸ TermJumpEdge.branchYes)
                    ((Dce.lists_reference_arm (by simp [htm, Dce.noSwitch])).mpr
                      ⟨tArgs, by simp [htm, Dce.referenceArms]⟩)
                    (fun margs hma => by
                      rw [htm] at hma; unfold opt.ir.arm_args at hma; simp only [opt.ir.ARM_THEN, ↓reduceIte] at hma
                      cases Result.ok_injective hma; exact ⟨tArgs, rfl, rfl⟩)
                    hte hctx hdef hstep'
        | TailCallDirect callee args =>
          have hprojOrig := hproj
          rw [htm] at hproj
          simp only [CoreToFullSsa.term] at hproj
          cases hlc : lay.proj.linkBefore.callee callee with
          | none =>
            simp only [hlc, Option.map_eq_some_iff] at hproj
            obtain ⟨pc, _, rfl⟩ := hproj
            simp only [execTerm] at hstep'
            cases hvs : (args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)).mapM (Operand.read s.frame.regs) with
            | none => simp [hvs] at hstep'
            | some vals =>
              simp only [hvs, callLocal] at hstep'
              obtain ⟨_, h1⟩ := prepend_next_eq hstep'
              have hinvCh : SourceReachableInv lay hswf.avail (s.charge runtime 1).2 := hinv.charge runtime 1
              refine sourceReachableInv_of_enterCall lay hswf hinvCh h1 (fun _ hc => absurd rfl hc) ?_
              intro hin
              have hlenVals : vals.length = (args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)).length :=
                list_mapM_length hvs
              have hin' : InFuncPc lay ⟨lay.proj.modAtom, pc⟩ := by
                simpa [InFuncPc, State.charge, State.currentModule, hmodS] using hin
              obtain ⟨hpc0, hlenArgs⟩ := hswf.selfLocalTarget b blk blk.instrs.val.length (.Line 0#u32) pc _ .tail hblk
                (Or.inr (Or.inl hprojOrig)) hin'
              exact ⟨hpc0, hlenVals.trans hlenArgs⟩
          | some p =>
            cases p with
            | mk fCallee pc =>
              simp only [hlc] at hproj
              unfold_bridge_at directCall at hproj
              simp only [hlc, Bind.bind, Option.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hproj
              split at hproj
              · cases hproj
              · cases hconv : fCallee.conv with
                | Boxed =>
                  simp only [hconv] at hproj
                  split at hproj
                  · cases hproj
                    simp only [execTerm] at hstep'
                    cases hvs : (args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)).mapM (Operand.read s.frame.regs) with
                    | none => simp [hvs] at hstep'
                    | some vals =>
                      simp only [hvs, callLocal] at hstep'
                      obtain ⟨_, h1⟩ := prepend_next_eq hstep'
                      have hinvCh : SourceReachableInv lay hswf.avail (s.charge runtime 1).2 := hinv.charge runtime 1
                      refine sourceReachableInv_of_enterCall lay hswf hinvCh h1 (fun _ hc => absurd rfl hc) ?_
                      intro hin
                      have hlenVals : vals.length = (args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)).length :=
                        list_mapM_length hvs
                      have hin' : InFuncPc lay ⟨lay.proj.modAtom, pc⟩ := by
                        simpa [InFuncPc, State.charge, State.currentModule, hmodS] using hin
                      obtain ⟨hpc0, hlenArgs⟩ := hswf.selfLocalTarget b blk blk.instrs.val.length (.Line 0#u32) pc _ .tail hblk
                        (Or.inr (Or.inl hprojOrig)) hin'
                      exact ⟨hpc0, hlenVals.trans hlenArgs⟩
                  · split at hproj
                    · cases hproj
                      simp only [execTerm] at hstep'
                      cases hvs : (args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)).mapM (Operand.read s.frame.regs) with
                      | none => simp [hvs] at hstep'
                      | some vals =>
                        simp only [hvs, callExt] at hstep'
                        obtain ⟨_, h1⟩ := prepend_next_eq hstep'
                        have hinvCh : SourceReachableInv lay hswf.avail (s.charge runtime 1).2 := hinv.charge runtime 1
                        exact sourceReachableInv_of_invokeExport lay hswf hinvCh hblk hpc hctx hdef
                          (ins := .Line 0#u32) (fun hc => absurd rfl hc) h1
                    · cases hproj
                | UnboxedWorker =>
                  simp only [hconv] at hproj
                  split at hproj
                  · cases hproj
                  · cases hreps : fCallee.param_types.val.mapM (bridge callRep) <;> simp only [hreps] at hproj
                    · cases hproj
                    · rename_i params
                      cases hproj
                      simp only [execTerm] at hstep'
                      cases hvs : (args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)).mapM (Operand.read s.frame.regs) with
                      | none => simp [hvs] at hstep'
                      | some vals =>
                        simp only [hvs] at hstep'
                        split at hstep'
                        · unfold callLocal at hstep'
                          obtain ⟨_, h1⟩ := prepend_next_eq hstep'
                          have hinvCh : SourceReachableInv lay hswf.avail (s.charge runtime 1).2 := hinv.charge runtime 1
                          refine sourceReachableInv_of_enterCall lay hswf hinvCh h1 (fun _ hc => absurd rfl hc) ?_
                          intro hin
                          have hlenVals : vals.length = (args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)).length :=
                            list_mapM_length hvs
                          have hin' : InFuncPc lay ⟨lay.proj.modAtom, pc⟩ := by
                            simpa [InFuncPc, State.charge, State.currentModule, hmodS] using hin
                          obtain ⟨hpc0, hlenArgs⟩ := hswf.selfLocalTarget b blk blk.instrs.val.length (.Line 0#u32) pc _ .tail hblk
                            (Or.inr (Or.inr ⟨params, hprojOrig⟩)) hin'
                          exact ⟨hpc0, hlenVals.trans hlenArgs⟩
                        · cases hstep'
        | TailCallBif m n args =>
          rw [htm] at hproj; simp only [CoreToFullSsa.term, Option.some.injEq] at hproj; subst ft
          simp only [execTerm] at hstep'
          cases hvs : (args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)).mapM (Operand.read s.frame.regs) with
          | none => simp [hvs] at hstep'
          | some vals =>
            simp only [hvs, callExt] at hstep'
            obtain ⟨_, h1⟩ := prepend_next_eq hstep'
            have hinvCh : SourceReachableInv lay hswf.avail (s.charge runtime 1).2 := hinv.charge runtime 1
            exact sourceReachableInv_of_invokeExport lay hswf hinvCh hblk hpc hctx hdef
              (ins := .Line 0#u32) (fun hc => absurd rfl hc) h1
        | TailCallFun id args =>
          rw [htm] at hproj; simp only [CoreToFullSsa.term, Option.some.injEq] at hproj; subst ft
          simp only [execTerm] at hstep'
          cases hfv : (CoreToFullSsa.operand lay.proj.entryBlkS.params.val id).read s.frame.regs <;>
            cases hvs : (args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)).mapM (Operand.read s.frame.regs) <;>
            simp only [hfv, hvs] at hstep'
          all_goals try cases hstep'
          rename_i funVal vals
          unfold callFun at hstep'
          obtain ⟨_, h1⟩ := prepend_next_eq hstep'
          have hinvCh : SourceReachableInv lay hswf.avail (s.charge runtime 1).2 := hinv.charge runtime 1
          cases funVal with
          | fn targetFun captures =>
            dsimp only at h1
            obtain ⟨_, h2⟩ := prepend_next_eq h1
            cases targetFun with
            | «local» m i a =>
              dsimp only at h2
              split at h2
              · exact False.elim (raise_empty_not_next hinvCh.frameHandlers hinvCh.stackHandlers h2)
              · rename_i hneArity
                have harity : vals.length = a := by omega
                cases hfn : source.funs m i with
                | none => rw [hfn] at h2; cases h2
                | some fe =>
                  rw [hfn] at h2; dsimp only at h2
                  split at h2
                  · rename_i hsig
                    refine sourceReachableInv_of_enterCall lay hswf hinvCh h2 (fun _ hc => absurd rfl hc) ?_
                    intro hin
                    obtain ⟨hpc0, hlenFe⟩ := hswf.selfFunsArity m i fe hfn hin
                    have haEq : fe.signature.arity = a := congrArg FunSignature.arity hsig
                    have hcEq : fe.signature.captures = captures.length := congrArg FunSignature.captures hsig
                    exact ⟨hpc0, by rw [List.length_append, harity, ← haEq, ← hcEq]; exact hlenFe⟩
                  · cases h2
            | exported m n a =>
              dsimp only at h2
              split at h2
              · exact sourceReachableInv_of_invokeExport lay hswf hinvCh hblk hpc hctx hdef
                  (ins := .Line 0#u32) (fun hc => absurd rfl hc) h2
              · exact False.elim (raise_empty_not_next hinvCh.frameHandlers hinvCh.stackHandlers h2)
            | legacy _ => cases h2
          | _ =>
            dsimp only at h1
            exact False.elim (raise_empty_not_next hinvCh.frameHandlers hinvCh.stackHandlers h1)
        | TailCallApply modId funId args =>
          rw [htm] at hproj; simp only [CoreToFullSsa.term, Option.some.injEq] at hproj; subst ft
          simp only [execTerm] at hstep'
          cases hmv : (CoreToFullSsa.operand lay.proj.entryBlkS.params.val modId).read s.frame.regs <;>
            cases hfv : (CoreToFullSsa.operand lay.proj.entryBlkS.params.val funId).read s.frame.regs <;>
            cases hvs : (args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)).mapM (Operand.read s.frame.regs) <;>
            simp only [hmv, hfv, hvs] at hstep'
          all_goals try cases hstep'
          unfold apply at hstep'
          obtain ⟨_, h1⟩ := prepend_next_eq hstep'
          have hinvCh : SourceReachableInv lay hswf.avail (s.charge runtime 1).2 := hinv.charge runtime 1
          split at h1
          · obtain ⟨_, h2⟩ := prepend_next_eq h1
            exact sourceReachableInv_of_invokeExport lay hswf hinvCh hblk hpc hctx hdef
              (ins := .Line 0#u32) (fun hc => absurd rfl hc) h2
          · exact False.elim (raise_empty_not_next hinvCh.frameHandlers hinvCh.stackHandlers h1)
        | Unreachable =>
          rw [htm] at hproj; simp only [CoreToFullSsa.term, Option.some.injEq] at hproj; subst ft
          simp [execTerm, Operand.read] at hstep'
        | _ => rw [htm] at hproj; simp [CoreToFullSsa.term] at hproj
  · -- External step (`¬ InFuncPc lay s.frame.point`)
    by_cases hinS' : InFuncPc lay s'.frame.point
    · rcases hswf.externalEntry s tr s' hstep hinS hinS' hinv.frameHandlers with
        ⟨hpc0, ⟨args, hlen, hregs'⟩, hh', hstCase⟩ | ⟨c, rest, vals, hstS, hstS', hpt, hh', hwr⟩
      · refine ⟨hh', fun c hc => ?_, fun _ b blk row hblk hrow hpc => ?_, fun c hc => ?_⟩
        · rcases hstCase with hstEq | ⟨c0, hstEq, _, hc0h⟩
          · rw [hstEq] at hc; exact hinv.stackHandlers c hc
          · rw [hstEq] at hc
            rcases List.mem_cons.mp hc with rfl | hrest
            · exact hc0h
            · exact hinv.stackHandlers c hrest
        · have hblk0 : before.blocks.val[0]? = some lay.proj.entryBlkS := by
            simpa [List.head?_eq_getElem?] using lay.proj.entryS
          have hpc0' : CoreToFullSsa.blockPc before lay.proj.baseBefore 0 + 0 = lay.proj.baseBefore := by
            simp [CoreToFullSsa.blockPc]
          obtain ⟨rfl, rfl⟩ := blockPc_row_inj hblk hrow hblk0 (Nat.zero_le _) (hpc.symm.trans (hpc0.trans hpc0'.symm))
          rw [hregs']
          exact entry_regs_inv lay hswf hlen s'.process.heap.size
        · rcases hstCase with hstEq | ⟨c0, hstEq, hc0Ext, _⟩
          · rw [hstEq] at hc; exact (hinv.stackInv c hc).mono hheapMono
          · rw [hstEq] at hc
            rcases List.mem_cons.mp hc with rfl | hrest
            · intro hinC; exact absurd hinC hc0Ext
            · exact (hinv.stackInv c hrest).mono hheapMono
      · exact sourceReachableInv_of_return lay hswf hinv hheapMono hstS hstS' hpt hh' hwr
    · obtain ⟨hh', hsh', hstPres⟩ := hswf.externalStackPres s tr s' hstep hinS hinS'
        hinv.frameHandlers hinv.stackHandlers
      refine ⟨hh', hsh', fun hin => absurd hin hinS', fun c hc => ?_⟩
      rcases hstPres c hc with hmem | hext
      · exact (hinv.stackInv c hmem).mono hheapMono
      · intro hinC; exact absurd hinC hext

/-- **Multi-Step Inductive Preservation (`sourceReachableInv_steps`):**
Any state `s` reachable via `Steps (step runtime source) s₀ trace s` preserves `SourceReachableInv`. -/
theorem sourceReachableInv_steps {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (hwf : HoistBeforeSsaWf edit)
    (hswf : HoistSourceStaticWf runtime lay)
    {s₀ s : State World} {trace : Trace}
    (hinit : SourceReachableInv lay hswf.avail s₀)
    (hsteps : Steps (step runtime source) s₀ trace s) :
    SourceReachableInv lay hswf.avail s := by
  induction hsteps with
  | refl => exact hinit
  | next hfirst _ ih => exact ih (sourceReachableInv_step lay hwf hswf hinit hfirst)

/-! ### 6. Constructive `HoistReachableInvariants` & Zero-Invariant End-to-End Assembly (`hoistClosed_*`) -/

/-- **Constructive `HoistReachableInvariants` (`hoistReachable_invariants`):**
Constructively proves BOTH `contextEdgeLive` (via Carbon #476 P2-1's `hoistStatic_layout_plainPred_none` +
`Dce.production_incoming_edges` + `SourceReachableInv.curFrame`) and `plainPredArgsReadable`
(via `SourceReachableInv.curFrame` + `HoistSsaAvailability.jumpUseDef`) along `PairedReachable`! -/
theorem hoistReachable_invariants {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (hlink : HoistLinkCompat lay)
    (hwf : HoistBeforeSsaWf edit)
    (hswf : HoistSourceStaticWf runtime lay)
    (hinit : SourceReachableInv lay hswf.avail s₀) :
    HoistReachableInvariants runtime s₀ t₀ lay (hoistStatic_layout hsole lay hlink hwf) where
  contextEdgeLive := fun b hb s t dst args vals hreached hmodS hpcS hnone hedge hdstH hreadS hlen => by
    obtain ⟨⟨left, hsteps⟩, _⟩ := hreached.reachable
    have hinv := sourceReachableInv_steps lay hwf hswf hinit hsteps
    let blkInfo := (hoistStatic_layout hsole lay hlink hwf).blocks b hb
    have hblkS : before.blocks.val[b]? = some blkInfo.blkS := blkInfo.blkSAt
    have hrange := blockPc_row_in_range lay.proj.funcS hblkS (Nat.le_refl _)
    have hinS : InFuncPc lay s.frame.point := ⟨hmodS, hpcS ▸ hrange.1, hpcS ▸ hrange.2⟩
    have hctx := (hinv.curFrame hinS b blkInfo.blkS blkInfo.blkS.instrs.val.length hblkS (Nat.le_refl _) hpcS).1
    -- By `hoistStatic_layout_plainPred_none` + `Dce.production_incoming_edges`, `args[edit.position]` is `IsContext`!
    have hnoSwitch : ∀ b0 ∈ before.blocks.val, Dce.noSwitch b0.term := by
      intro b0 hb0
      obtain ⟨t0, ht0⟩ := (core_block_projections lay.proj.funcS lay.proj.entryS hb0).2
      cases htm : b0.term <;> simp [Dce.noSwitch]
      rw [htm] at ht0; simp [CoreToFullSsa.term] at ht0
    obtain ⟨_, _, hexactEdges⟩ := Dce.production_incoming_edges (Nat.le_of_lt hwf.blocksBound) hnoSwitch edit.predecessorScan
    have hbU32 : b < 2 ^ 32 := Nat.lt_trans hb hwf.blocksBound
    let bU32 : U32 := UScalar.ofNatCore b hbU32
    have harmEx : ∃ arm, Dce.ListsArm blkInfo.blkS.term arm dst ∧
        (∀ margs, opt.ir.arm_args blkInfo.blkS.term arm = ok margs →
          ∃ vec : Specret.Values, margs = some vec ∧ vec.val = args) := by
      have htermNoSw : Dce.noSwitch blkInfo.blkS.term := hnoSwitch blkInfo.blkS (List.mem_of_getElem? hblkS)
      generalize htmEq : blkInfo.blkS.term = tm at hedge htermNoSw ⊢
      cases hedge with
      | @jump _ a =>
        refine ⟨opt.ir.ARM_JUMP, (Dce.lists_reference_arm htermNoSw).mpr ⟨a, by simp [Dce.referenceArms]⟩,
          fun margs hma => ?_⟩
        unfold opt.ir.arm_args at hma; simp only [opt.ir.ARM_JUMP, ↓reduceIte] at hma
        cases Result.ok_injective hma; exact ⟨a, rfl, rfl⟩
      | @branchYes c _ a e f =>
        refine ⟨opt.ir.ARM_THEN, (Dce.lists_reference_arm htermNoSw).mpr ⟨a, by simp [Dce.referenceArms]⟩,
          fun margs hma => ?_⟩
        unfold opt.ir.arm_args at hma; simp only [opt.ir.ARM_THEN, ↓reduceIte] at hma
        cases Result.ok_injective hma; exact ⟨a, rfl, rfl⟩
      | @branchNo c d a _ f =>
        refine ⟨opt.ir.ARM_ELSE, (Dce.lists_reference_arm htermNoSw).mpr ⟨f, by simp [Dce.referenceArms]⟩,
          fun margs hma => ?_⟩
        unfold opt.ir.arm_args at hma
        have hne : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by simp [opt.ir.ARM_ELSE, opt.ir.ARM_THEN]
        simp only [hne, ↓reduceIte] at hma
        cases Result.ok_injective hma; exact ⟨f, rfl, rfl⟩
    obtain ⟨arm, harm, harmArgs⟩ := harmEx
    have hincOrig : Dce.IncomingOrigin before.blocks.val before.blocks.val.length h.val (bU32, arm) :=
      ⟨(List.getElem?_eq_some_iff.mp edit.atHeader).1, by simpa [bU32] using hb,
        blkInfo.blkS, dst, by simpa [bU32] using hblkS, hdstH, harm⟩
    have hmemInc : (bU32, arm) ∈ edit.incoming.val := by
      have hlisted := (hexactEdges h.val (bU32, arm)).mpr hincOrig
      simpa only [Dce.incomingAt, edit.atIncoming, Option.map_some, Option.getD_some] using hlisted
    obtain ⟨j, hjAt⟩ := List.mem_iff_getElem?.mp hmemInc
    obtain ⟨_, hctxAll⟩ := hoistStatic_layout_plainPred_none hsole lay hlink hwf hblkS hnone
    obtain ⟨v, heaV, hctxV⟩ := hctxAll j bU32 arm hjAt rfl
    -- Extract `args[edit.position.val]? = some v`
    have hargV : args[edit.position.val]? = some v := by
      simp only [opt.rewrite.edge_arg, lift, bind_ok] at heaV
      obtain ⟨blkE, hblkE, heaV⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heaV
      have hblkEAt : before.blocks.val[b]? = some blkE := by
        simpa [bU32, cast_usize] using Specret.read_row hblkE
      have hblkEq : blkE = blkInfo.blkS := Option.some.inj (hblkEAt.symm.trans hblkS)
      subst blkE
      obtain ⟨margs, hma, heaV⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heaV
      obtain ⟨vec, rfl, hvecEq⟩ := harmArgs margs hma
      simp only at heaV
      split at heaV
      · obtain ⟨r, hidx, heaV⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heaV
        cases Option.some.inj (Result.ok_injective heaV)
        obtain ⟨inside, hval⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        rw [← hvecEq, List.getElem?_eq_getElem inside, hval]
      · cases Result.ok_injective heaV
    obtain ⟨hposAt, _⟩ := last_parameter_shape edit.sourceSlot edit.slotPresent
    simp only [BeamcProofs.Ssa.deref_val] at hposAt
    have hpidx : edit.position.val < edit.block.params.val.length := (List.getElem?_eq_some_iff.mp hposAt).1
    have hreadAt : (CoreToFullSsa.operand lay.proj.entryBlkS.params.val v).read s.frame.regs =
        some (vals[edit.position.val]'(hlen.symm ▸ hpidx)) := by
      have hgen : ∀ (xs : List ssa.ValId) (ys : List FullVal) (k : Nat) (hk : k < ys.length),
          (xs.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)).mapM (Operand.read s.frame.regs) = some ys →
          ∀ x, xs[k]? = some x →
          (CoreToFullSsa.operand lay.proj.entryBlkS.params.val x).read s.frame.regs = some (ys[k]'hk) := by
        intro xs
        induction xs with
        | nil => intro ys k _ _ x hx; simp at hx
        | cons a rest ih =>
          intro ys k hk hm x hx
          simp only [List.map_cons, List.mapM_cons] at hm
          cases hr : (CoreToFullSsa.operand lay.proj.entryBlkS.params.val a).read s.frame.regs with
          | none => simp [hr] at hm
          | some vy =>
            cases hrest : (rest.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)).mapM (Operand.read s.frame.regs) with
            | none => simp [hr, hrest] at hm
            | some vys =>
              simp only [hr, hrest, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hm
              subst ys
              cases k with
              | zero => simp at hx; subst x; exact hr
              | succ j => exact ih vys j (Nat.lt_of_succ_lt_succ hk) hrest x hx
      exact hgen args vals edit.position.val (hlen.symm ▸ hpidx) hreadS v hargV
    obtain ⟨addr, hvalEq, haddrLt⟩ := hctx v (vals[edit.position.val]'(hlen.symm ▸ hpidx)) hctxV hreadAt
    exact ⟨addr, hpidx, by simp [Array.getElem?_eq_getElem haddrLt], hvalEq⟩
  plainPredArgsReadable := fun pred pp origVal s t hreached hmodS hpp hpcS _ _ => by
    obtain ⟨⟨left, hsteps⟩, _⟩ := hreached.reachable
    have hinv := sourceReachableInv_steps lay hwf hswf hinit hsteps
    have hrange := blockPc_row_in_range lay.proj.funcS pp.blkSAt (Nat.le_refl _)
    have hinS : InFuncPc lay s.frame.point := ⟨hmodS, hpcS ▸ hrange.1, hpcS ▸ hrange.2⟩
    have hdef := (hinv.curFrame hinS pred pp.blkS pp.blkS.instrs.val.length pp.blkSAt (Nat.le_refl _) hpcS).2
    apply list_mapM_of_forall_isSome
    intro op hop
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hop
    rcases hswf.avail.jumpUseDef pred pp.blkS (UScalar.cast .U32 h) pp.args pp.blkSAt pp.termS u hu with
      hbd | ⟨k, ins0, hk, hins0, hmemD⟩
    · exact hdef u (Or.inl hbd)
    · exact hdef u (Or.inr ⟨pp.blkS, k, ins0, pp.blkSAt, hk, hins0, hmemD⟩)

/-- **Zero-Static-Layout, Zero-Reachable-Invariants `WholeFunctionLink` (`hoistClosed_wholeFunctionLink`):**
Derives `WholeFunctionLink` directly from `edit`, `SoleUseAtStart`, `HoistExtProgramLayout`,
`HoistLinkCompat`, `HoistBeforeSsaWf`, `HoistSourceStaticWf`, `SourceReachableInv s₀`, and `hentry`! -/
noncomputable def hoistClosed_wholeFunctionLink {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (hlink : HoistLinkCompat lay)
    (hwf : HoistBeforeSsaWf edit)
    (hswf : HoistSourceStaticWf runtime lay)
    (hinit : SourceReachableInv lay hswf.avail s₀)
    (hentry : HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s₀ t₀) :
    WholeFunctionLink runtime source target s₀ t₀ edit hsole :=
  hoistStatic_wholeFunctionLink hsole lay hlink hwf
    (hoistReachable_invariants hsole lay hlink hwf hswf hinit) hentry

/-- **Zero-Static-Layout, Zero-Reachable-Invariants `Linked` Certificate (`hoistClosed_toLinked`).** -/
noncomputable def hoistClosed_toLinked {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (hlink : HoistLinkCompat lay)
    (hwf : HoistBeforeSsaWf edit)
    (hswf : HoistSourceStaticWf runtime lay)
    (hinit : SourceReachableInv lay hswf.avail s₀)
    (hentry : HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s₀ t₀) :
    Linked runtime source target s₀ t₀ edit :=
  (hoistClosed_wholeFunctionLink hsole lay hlink hwf hswf hinit hentry).toLinked

/-- **Zero-Static-Layout, Zero-Reachable-Invariants Single-Edit `Refines` (`hoistClosed_refines`).** -/
theorem hoistClosed_refines {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (hlink : HoistLinkCompat lay)
    (hwf : HoistBeforeSsaWf edit)
    (hswf : HoistSourceStaticWf runtime lay)
    (hinit : SourceReachableInv lay hswf.avail s₀)
    (hentry : HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s₀ t₀) :
    Refines runtime source target s₀ t₀ :=
  (hoistClosed_wholeFunctionLink hsole lay hlink hwf hswf hinit hentry).refines

/-- **Zero-Static-Layout, Zero-Reachable-Invariants Multi-Edit `semantic_refinement_ext`
(`hoistClosed_semantic_refinement_ext`):**
Composes `hoistClosed_wholeFunctionLink` across the entire `BsmExt.opt.bsm.hoist_starts` loop
with ZERO `HoistFuncStaticLayout`, ZERO `HoistReachableInvariants`, and ZERO per-step callbacks! -/
theorem hoistClosed_semantic_refinement_ext (runtime : Runtime World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    (run : BsmExt.opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (program : ssa.SsaFunction → Program) (entry : ssa.SsaFunction → State World)
    (evidence : ∀ {f g fx gx h} (edit : Hoist f g fx gx fi h),
      SoleUseAtStart f h edit.index edit.parameter →
      HasContextEdge f edit.position edit.marks edit.incoming →
      ∃ (lay : HoistExtProgramLayout (program f) (program g) edit)
        (_ : HoistLinkCompat lay)
        (_ : HoistBeforeSsaWf edit)
        (hswf : HoistSourceStaticWf runtime lay),
        SourceReachableInv lay hswf.avail (entry f) ∧
        HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
          lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout
          (entry f) (entry g)) :
    Refines runtime (program before) (program after) (entry before) (entry after) :=
  hoistStatic_semantic_refinement_ext runtime run program entry fun edit hsole hctx => by
    obtain ⟨lay, hlink, hwf, hswf, hinit, hentry⟩ := evidence edit hsole hctx
    exact ⟨lay, hlink, hwf, hoistReachable_invariants hsole lay hlink hwf hswf hinit, hentry⟩

end BeamcProofs.Opt.Extracted.Bsm

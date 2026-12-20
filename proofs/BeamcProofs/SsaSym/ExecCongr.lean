import BeamcProofs.SsaSym.MachCongr
import BeamcProofs.Opt.FullPassSound.Layout

/-!
# Group 4: congruence of every FullSsa row

`exec_congr_rw`: two states related by `StateRelS R Rs` (same process, point, handler stacks,
caught exception and continuation shapes; the active frame's registers related by `R`, each
saved caller's by its own relation in `Rs`) run the same row, its control addresses moved by
the same `pc` and its operands rewritten by `rd₁` and `rd₂` (`rewriteBlock`). When the
rewritten operands read equal values, the results are related as `After R Rs` says. This
covers ordinary rows, every control row and every `ext` row (C1a).

`exec_congr` is the case of one relation in every frame and no rewriting; Route B's
relocated form (`ExecCongrReloc.lean`) instantiates the general one with per-frame masks.
-/

namespace BeamcProofs.SsaSym

open Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound (rewriteBlock rewriteBlock_id_id)

/-- The operands a FullSsa terminator reads. -/
def termReads : Term → List Operand
  | .condBr c yes no => c :: yes.arguments.map (·.2) ++ no.arguments.map (·.2)
  | .raiseTryClause o | .recvWait _ o | .ret o => [o]
  | .throwException _ reason trace => [reason, trace]
  | .callDirect _ args _ | .reenterLocal _ args | .callWorker _ _ args _
  | .callImport _ _ args _ | .retMany args => args
  | .callClosure fn args _ => fn :: args
  | .callApply m fn args _ => m :: fn :: args
  | _ => []

/-- The operands a FullSsa row reads, a protected call's operands included. -/
def blockReads : Block → List Operand
  | .prim body => body.args
  | .control t => termReads t
  | .ext e =>
    e.operands ++ match e with
      | .caughtCall t _ => termReads t
      | _ => []

/-- `rewriteBlock` on a terminator (`rewriteControl` of `Opt/FullPassSound/Layout.lean`,
which is private there). -/
def rewriteTerm (pc : Nat → Nat) (rd : Operand → Operand) : Term → Term
  | .branch target => .branch (pc target)
  | .condBr condition yes no => .condBr (rd condition) (yes.relocate pc rd) (no.relocate pc rd)
  | .installHandler slot target kind => .installHandler slot (pc target) kind
  | .raiseTryClause value => .raiseTryClause (rd value)
  | .throwException cls reason trace => .throwException cls (rd reason) (rd trace)
  | .callDirect target args mode => .callDirect (pc target) (args.map rd) mode
  | .reenterLocal target args => .reenterLocal (pc target) (args.map rd)
  | .callWorker target params args mode => .callWorker (pc target) params (args.map rd) mode
  | .callImport m f args mode => .callImport m f (args.map rd) mode
  | .callClosure closure args mode => .callClosure (rd closure) (args.map rd) mode
  | .callApply m f args mode => .callApply (rd m) (rd f) (args.map rd) mode
  | .recvWait resume timeout => .recvWait (pc resume) (rd timeout)
  | .recvWaitForever resume => .recvWaitForever (pc resume)
  | .ret value => .ret (rd value)
  | .retMany values => .retMany (values.map rd)
  | term@(.removeTry ..) | term@(.landingPad ..) | term@(.finishCatch ..) |
    term@(.checkReductions ..) => term

theorem rewriteBlock_control (pc : Nat → Nat) (rd : Operand → Operand) (t : Term) :
    rewriteBlock pc rd (.control t) = .control (rewriteTerm pc rd t) := by
  cases t <;> rfl

theorem rewriteBlock_ext (pc : Nat → Nat) (rd : Operand → Operand) (e : ExtBlock) :
    rewriteBlock pc rd (.ext e) = .ext (e.relocate pc rd (rewriteTerm pc rd)) := by
  cases e with
  | caughtCall t handler => cases t <;> rfl
  | _ => rfl

theorem rewriteTerm_protectable (pc : Nat → Nat) (rd : Operand → Operand) (t : Term) :
    (rewriteTerm pc rd t).protectable = t.protectable := by
  cases t <;> rfl

theorem mapM_read_congr {r₁ r₂ : RegFile} {rd₁ rd₂ : Operand → Operand} :
    ∀ {os : List Operand}, (∀ o ∈ os, (rd₁ o).read r₁ = (rd₂ o).read r₂) →
      (os.map rd₁).mapM (Operand.read r₁) = (os.map rd₂).mapM (Operand.read r₂)
  | [], _ => rfl
  | o :: os, h => by
    simp only [List.map_cons, List.mapM_cons, h o List.mem_cons_self,
      mapM_read_congr (fun o' m => h o' (List.mem_cons_of_mem _ m))]

theorem mapM_pair_congr {r₁ r₂ : RegFile} {rd₁ rd₂ : Operand → Operand} :
    ∀ {xs : List (Nat × Operand)}, (∀ o ∈ xs.map (·.2), (rd₁ o).read r₁ = (rd₂ o).read r₂) →
      (xs.map fun (slot, value) => (slot, rd₁ value)).mapM
          (fun (dst, operand) => (operand.read r₁).map (dst, ·)) =
        (xs.map fun (slot, value) => (slot, rd₂ value)).mapM
          (fun (dst, operand) => (operand.read r₂).map (dst, ·))
  | [], _ => rfl
  | (d, o) :: xs, h => by
    simp only [List.map_cons, List.mapM_cons, h o (by simp),
      mapM_pair_congr (fun o' m => h o' (List.mem_cons_of_mem _ m))]

theorem foldl_write_congr {R : Regs} (rel : RegRel R) :
    ∀ (ws : List (Nat × FullVal)) {r₁ r₂ : RegFile}, R r₁ r₂ →
      R (ws.foldl (fun regs (d, v) => regs.write d v) r₁)
        (ws.foldl (fun regs (d, v) => regs.write d v) r₂)
  | [], _, _, h => h
  | (d, v) :: ws, _, _, h => foldl_write_congr rel ws (rel.write d v h)

theorem bindResults_congr {R : Regs} (rel : RegRel R)
    {r₁ r₂ : RegFile} (ws : List Nat) (defs : List FullVal) (h : R r₁ r₂) :
    Option.Rel R (bindResults r₁ ws defs) (bindResults r₂ ws defs) := by
  unfold bindResults
  split
  · exact .some (foldl_write_congr rel _ h)
  · exact .none

theorem execEdge_congr {R : Regs} {Rs : List Regs} (rel : RegRel R)
    (runtime : Runtime World) {s₁ s₂ : State World} (pc : Nat → Nat)
    (rd₁ rd₂ : Operand → Operand) (edge : Edge) (h : StateRelS R Rs s₁ s₂)
    (reads : ∀ o ∈ edge.arguments.map (·.2),
      (rd₁ o).read s₁.frame.regs = (rd₂ o).read s₂.frame.regs) :
    StepRel (StateRelS R Rs) (execEdge runtime s₁ (edge.relocate pc rd₁))
      (execEdge runtime s₂ (edge.relocate pc rd₂)) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  unfold execEdge
  simp only [Edge.relocate] at reads ⊢
  rw [mapM_pair_congr reads]
  cases (edge.arguments.map fun (slot, value) => (slot, rd₂ value)).mapM
      (fun (dst, operand) => (operand.read r₂).map (dst, ·)) with
  | none => trivial
  | some args =>
    exact jump_congr runtime (pc edge.target)
      (stateRelS_mk (pt := pt) (h := hs) (c := c) (pr := pr) (foldl_write_congr rel args hr) hst)

theorem execPrim_congr {R : Regs} {Rs : List Regs} (rel : RegRel R)
    (runtime : Runtime World) {s₁ s₂ : State World} (pc : Nat → Nat)
    (rd₁ rd₂ : Operand → Operand) (body : PrimBlock) (h : StateRelS R Rs s₁ s₂)
    (reads : ∀ o ∈ body.args, (rd₁ o).read s₁.frame.regs = (rd₂ o).read s₂.frame.regs) :
    After R Rs
      (execPrim runtime s₁ { body with args := body.args.map rd₁, failBlock := body.failBlock.map pc })
      (execPrim runtime s₂ { body with args := body.args.map rd₂, failBlock := body.failBlock.map pc }) := by
  have same := mapM_read_congr reads
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  unfold execPrim
  simp only [State.currentModule] at same ⊢
  rw [same]
  cases (body.args.map rd₂).mapM (Operand.read r₂) with
  | none => exact .same trivial
  | some args =>
    simp only
    cases body.op.eval runtime pt.modAtom pr args with
    | malformed => exact .same trivial
    | values defs process tr =>
      simp only
      have hb := bindResults_congr rel body.replacements defs hr
      revert hb
      generalize bindResults r₁ body.replacements defs = b₁
      generalize bindResults r₂ body.replacements defs = b₂
      intro hb
      cases hb with
      | none => exact .same trivial
      | some hrr => exact .same ⟨rfl, stateRelS_mk hrr hst⟩
    | failed exc process tr =>
      apply After.prepend
      split
      · exact .same (jump_congr runtime _ (stateRelS_mk hr hst))
      · exact raise_congr _ (stateRelS_mk hr hst)

theorem execTerm_congr' {R : Regs} {Rs : List Regs} (rel : RegRel R)
    (runtime : Runtime World) (p : Program) {s₁ s₂ : State World} (pc : Nat → Nat)
    (rd₁ rd₂ : Operand → Operand) (t : Term) (h : StateRelS R Rs s₁ s₂)
    (reads : ∀ o ∈ termReads t, (rd₁ o).read s₁.frame.regs = (rd₂ o).read s₂.frame.regs) :
    After R Rs (execTerm runtime p s₁ (rewriteTerm pc rd₁ t))
      (execTerm runtime p s₂ (rewriteTerm pc rd₂ t)) := by
  have mem : ∀ {os : List Operand}, (∀ o ∈ os, o ∈ termReads t) →
      (os.map rd₁).mapM (Operand.read s₁.frame.regs) =
        (os.map rd₂).mapM (Operand.read s₂.frame.regs) :=
    fun sub => mapM_read_congr fun o m => reads o (sub o m)
  cases t with
  | branch target => exact .same (jump_congr runtime _ h)
  | condBr cnd yes no =>
    simp only [rewriteTerm, execTerm]
    rw [reads cnd (by simp [termReads])]
    refine .same ?_
    split
    · split
      · exact execEdge_congr rel runtime pc rd₁ rd₂ yes h
          fun o m => reads o (by simp [termReads, m])
      · exact execEdge_congr rel runtime pc rd₁ rd₂ no h
          fun o m => reads o (by simp [termReads, m])
    · trivial
  | installHandler slot target kind => exact .same (pushHandler_congr slot _ kind h)
  | removeTry slot => exact .same (tryEnd_congr slot h)
  | landingPad slot => exact .same (tryCase_congr rel slot h)
  | raiseTryClause o =>
    simp only [rewriteTerm, execTerm]
    rw [reads o (by simp [termReads])]
    split
    · exact raise_congr _ h
    · exact .same trivial
  | finishCatch slot => exact .same (catchEnd_congr rel runtime slot h)
  | throwException cls reason trace =>
    simp only [rewriteTerm, execTerm]
    rw [reads reason (by simp [termReads]), reads trace (by simp [termReads])]
    split
    · exact raise_congr _ h
    · exact .same trivial
  | callDirect target args mode =>
    simp only [rewriteTerm, execTerm]
    rw [mem (fun o m => by simp [termReads, m])]
    split
    · exact callLocal_congr rel runtime _ _ mode h
    · exact .same trivial
  | reenterLocal target args =>
    simp only [rewriteTerm, execTerm]
    rw [mem (fun o m => by simp [termReads, m])]
    split
    · exact .same trivial
    · obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
      exact .tail fun R' rel' => ⟨rfl, rfl, ⟨rel'.refl _, rfl⟩, hst⟩
  | callWorker target params args mode =>
    simp only [rewriteTerm, execTerm]
    rw [mem (fun o m => by simp [termReads, m])]
    split
    · split
      · exact callLocal_congr rel runtime _ _ mode h
      · exact .same trivial
    · exact .same trivial
  | callImport m f args mode =>
    simp only [rewriteTerm, execTerm]
    rw [mem (fun o m => by simp [termReads, m])]
    split
    · exact callExt_congr rel runtime _ _ m f _ mode h
    · exact .same trivial
  | callClosure fn args mode =>
    simp only [rewriteTerm, execTerm]
    rw [reads fn (by simp [termReads]), mem (fun o m => by simp [termReads, m])]
    split
    · exact callFun_congr rel runtime _ _ _ _ mode h
    · exact .same trivial
  | callApply m fn args mode =>
    simp only [rewriteTerm, execTerm]
    rw [reads m (by simp [termReads]), reads fn (by simp [termReads]),
      mem (fun o m => by simp [termReads, m])]
    split
    · exact apply_congr rel runtime _ _ _ _ _ mode h
    · exact .same trivial
  | recvWait resume timeout =>
    simp only [rewriteTerm, execTerm]
    rw [reads timeout (by simp [termReads])]
    split
    · exact waitTimeout_congr runtime _ _ h
    · exact .same trivial
  | recvWaitForever resume =>
    simp only [rewriteTerm, execTerm]
    exact waitTimeout_congr runtime _ _ h
  | checkReductions cost =>
    obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
    exact .same ⟨rfl, stateRelS_mk hr hst⟩
  | ret o =>
    simp only [rewriteTerm, execTerm]
    rw [reads o (by simp [termReads])]
    split
    · exact returnValues_congr _ h
    · exact .same trivial
  | retMany os =>
    simp only [rewriteTerm, execTerm]
    rw [mem (fun o m => by simp [termReads, m])]
    split
    · exact returnValues_congr _ h
    · exact .same trivial

theorem execExtPrimitive_congr {R : Regs} {Rs : List Regs} (rel : RegRel R)
    (runtime : Runtime World) {s₁ s₂ : State World} (op : ExtPrim) (args : List Operand)
    (rd₁ rd₂ : Operand → Operand) (writes : List Nat)
    (fail : State World → Exception → TracedStep (State World))
    (failCongr : ∀ t₁ t₂ e, StateRelS R Rs t₁ t₂ → After R Rs (fail t₁ e) (fail t₂ e))
    (h : StateRelS R Rs s₁ s₂)
    (reads : ∀ o ∈ args, (rd₁ o).read s₁.frame.regs = (rd₂ o).read s₂.frame.regs) :
    After R Rs (execExtPrimitive runtime s₁ op (args.map rd₁) writes fail)
      (execExtPrimitive runtime s₂ op (args.map rd₂) writes fail) := by
  have same := mapM_read_congr reads
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  unfold execExtPrimitive
  simp only [State.currentModule] at same ⊢
  rw [same]
  cases (args.map rd₂).mapM (Operand.read r₂) with
  | none => exact .same trivial
  | some values =>
    simp only
    cases op.eval runtime pt.modAtom pr values with
    | malformed => exact .same trivial
    | values defs process tr =>
      simp only
      have hb := bindResults_congr rel writes defs hr
      revert hb
      generalize bindResults r₁ writes defs = b₁
      generalize bindResults r₂ writes defs = b₂
      intro hb
      cases hb with
      | none => exact .same trivial
      | some hrr => exact .same ⟨rfl, stateRelS_mk hrr hst⟩
    | failed exc process tr =>
      exact (failCongr _ _ _ (stateRelS_mk hr hst)).prepend _

/-- The continuation `finishCaughtCall` saves for a callee entered under a handler. -/
def markCont (handler : Handler) (saved : Continuation) : Continuation :=
  { saved with frame := { saved.frame with handlers := [] }, callHandler := some handler }

theorem stackRel_append :
    ∀ {Qs : List Regs} {a b : List Continuation} {Rs : List Regs} {c d : List Continuation},
      StackRel Qs a b → StackRel Rs c d → StackRel (Qs ++ Rs) (a ++ c) (b ++ d)
  | [], [], [], _, _, _, .nil, h => h
  | _ :: _, _ :: _, _ :: _, _, _, _, .cons hrel hc rest, h => .cons hrel hc (stackRel_append rest h)

theorem stackRel_mark (handler : Handler) :
    ∀ {Qs : List Regs} {a b : List Continuation}, StackRel Qs a b →
      StackRel Qs (a.map (markCont handler)) (b.map (markCont handler))
  | [], [], [], .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons hrel hc rest => by
    obtain ⟨hcf, hd, hw, _⟩ := contRel_iff.mp hc
    obtain ⟨hr', hpt', _, hc'⟩ := frameRel_iff.mp hcf
    exact .cons hrel (contRel_iff.mpr ⟨frameRel_iff.mpr ⟨hr', hpt', rfl, hc'⟩, hd, hw, rfl⟩)
      (stackRel_mark handler rest)

/-- The protected callee runs on an empty stack; `finishCaughtCall` puts the caller's stack
back under whatever the callee pushed, so its relations come back too. -/
theorem finishCaughtCall_congr {R : Regs} {Rs : List Regs} {s₁ s₂ : State World}
    (handler : Handler) (h : StateRelS R Rs s₁ s₂) {x₁ x₂ : TracedStep (State World)}
    (hx : After R [] x₁ x₂) :
    After R Rs (finishCaughtCall s₁ handler x₁) (finishCaughtCall s₂ handler x₂) := by
  obtain ⟨_, _, hst⟩ := h
  have lift : ∀ {Q : Regs} {Qs : List Regs} {y₁ y₂ : TracedStep (State World)},
      StepRel (StateRelS Q Qs) y₁ y₂ →
        StepRel (StateRelS Q (Qs ++ Rs)) (finishCaughtCall s₁ handler y₁)
          (finishCaughtCall s₂ handler y₂) := by
    intro Q Qs y₁ y₂ hy
    cases y₁ <;> cases y₂ <;> simp only [StepRel] at hy
    case next.next tr₁ n₁ tr₂ n₂ =>
      obtain ⟨htr, hp, hf, hs⟩ := hy
      obtain ⟨hr', hpt', _, hc'⟩ := frameRel_iff.mp hf
      exact ⟨htr, hp, frameRel_iff.mpr ⟨hr', hpt', rfl, hc'⟩,
        stackRel_append (stackRel_mark handler hs) hst⟩
    case done.done => exact hy
    case blocked.blocked tr₁ n₁ tr₂ n₂ =>
      obtain ⟨htr, hp, hf, hs⟩ := hy
      exact ⟨htr, hp, hf, stackRel_append hs hst⟩
    case stuck.stuck => trivial
  cases hx with
  | same hx => exact .same (lift hx)
  | call hx => exact .call fun R' rel' => lift (hx R' rel')
  | tail hx => exact .tail fun R' rel' => lift (hx R' rel')
  | pop k drop _ => simp at drop

theorem atPc_congr {R : Regs} {Rs : List Regs} {s₁ s₂ : State World} (pc : Nat)
    (h : StateRelS R Rs s₁ s₂) : StateRelS R Rs (s₁.atPc pc) (s₂.atPc pc) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  exact stateRelS_mk hr hst

/-- A wait that does not raise keeps the registers of the waiting frame. -/
theorem waitTimeout_regs (runtime : Runtime World) (s : State World) (resume : Nat)
    (v : FullVal) (hv : (timeoutValue runtime v).isSome) :
    ∀ tr n, waitTimeout runtime s resume v = .next tr n → n.frame.regs = s.frame.regs := by
  intro tr n hw
  unfold waitTimeout at hw
  cases ht : timeoutValue runtime v with
  | none => simp [ht] at hv
  | some d =>
    simp only [ht] at hw
    revert hw
    repeat' split
    all_goals (try unfold jump)
    all_goals (try split_ifs)
    all_goals intro hw
    all_goals (try simp only [TracedStep.prepend] at hw)
    all_goals first | (cases hw; rfl) | cases hw

/-- A wait that does not raise stays in the waiting frame with the same stack. -/
theorem waitTimeout_same {R : Regs} {Rs : List Regs} (runtime : Runtime World)
    {s₁ s₂ : State World} (resume : Nat) (v : FullVal) (h : StateRelS R Rs s₁ s₂)
    (hv : (timeoutValue runtime v).isSome) :
    ∀ tr₁ n₁ tr₂ n₂, waitTimeout runtime s₁ resume v = .next tr₁ n₁ →
      waitTimeout runtime s₂ resume v = .next tr₂ n₂ → tr₁ = tr₂ ∧ StateRelS R Rs n₁ n₂ := by
  intro tr₁ n₁ tr₂ n₂ e₁ e₂
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  unfold waitTimeout at e₁ e₂
  cases ht : timeoutValue runtime v with
  | none => simp [ht] at hv
  | some d =>
    simp only [ht] at e₁ e₂
    revert e₁ e₂
    repeat' split
    all_goals (try unfold jump)
    all_goals (try split_ifs)
    all_goals intro e₁ e₂
    all_goals (try simp only [TracedStep.prepend] at e₁ e₂)
    all_goals first
      | (cases e₁; cases e₂; exact ⟨rfl, stateRelS_mk hr hst⟩)
      | cases e₁

theorem execWait_congr {R : Regs} {Rs : List Regs} (rel : RegRel R)
    (runtime : Runtime World) {s₁ s₂ : State World} (pc : Nat → Nat)
    (rd₁ rd₂ : Operand → Operand) (v : FullVal) (timedOut : Option Nat)
    (resume : Edge) (h : StateRelS R Rs s₁ s₂)
    (reads : ∀ o ∈ resume.arguments.map (·.2),
      (rd₁ o).read s₁.frame.regs = (rd₂ o).read s₂.frame.regs) :
    After R Rs (execWait runtime s₁ v timedOut (resume.relocate pc rd₁))
      (execWait runtime s₂ v timedOut (resume.relocate pc rd₂)) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  have hw := waitTimeout_congr runtime (pt.pc + 1) v h
  have regs₁ := waitTimeout_regs runtime (⟨⟨pt, r₁, hs, c⟩, st₁, pr⟩ : State World) (pt.pc + 1) v
  have regs₂ := waitTimeout_regs runtime (⟨⟨pt, r₂, hs, c⟩, st₂, pr⟩ : State World) (pt.pc + 1) v
  have same := waitTimeout_same runtime (pt.pc + 1) v h
  unfold execWait
  simp only [State.advance, State.atPc]
  rw [show waitExpires runtime ⟨⟨pt, r₂, hs, c⟩, st₂, pr⟩ v =
    waitExpires runtime ⟨⟨pt, r₁, hs, c⟩, st₁, pr⟩ v from rfl]
  by_cases hsome : (timeoutValue runtime v).isSome
  · have hn : (timeoutValue runtime v).isNone = false := by
      cases h' : timeoutValue runtime v <;> simp_all
    revert hw regs₁ regs₂ same
    generalize waitTimeout runtime ⟨⟨pt, r₁, hs, c⟩, st₁, pr⟩ (pt.pc + 1) v = x₁
    generalize waitTimeout runtime ⟨⟨pt, r₂, hs, c⟩, st₂, pr⟩ (pt.pc + 1) v = x₂
    intro hw regs₁ regs₂ same
    cases x₁ <;> cases x₂
    case next.next tr₁ n₁ tr₂ n₂ =>
      obtain ⟨htr, hn'⟩ := same hsome _ _ _ _ rfl rfl
      cases htr
      simp only [hn]
      have e₁ := regs₁ hsome _ _ rfl
      have e₂ := regs₂ hsome _ _ rfl
      by_cases hx : waitExpires runtime ⟨⟨pt, r₁, hs, c⟩, st₁, pr⟩ v = true
      · simp only [hx, ite_true]
        obtain ⟨pt', a₁, a₂, hs', c', t₁, t₂, pr', rfl, rfl, ha, ht⟩ := stateRelS_cases hn'
        exact .same ⟨rfl, stateRelS_mk ha ht⟩
      · simp only [hx]
        refine .same (prepend_congr _ (execEdge_congr rel runtime pc rd₁ rd₂ resume hn' fun o m => ?_))
        rw [e₁, e₂]
        exact reads o m
    all_goals first
      | (dsimp only; exact hw)
      | (exfalso
         cases hw with
         | same h => simp only [StepRel] at h
         | call h => simpa only [StepRel] using h R rel
         | tail h => simpa only [StepRel] using h R rel
         | pop k _ h => simp only [StepRel] at h)
  · have hn : (timeoutValue runtime v).isNone = true := by
      cases h' : timeoutValue runtime v <;> simp_all
    revert hw
    generalize waitTimeout runtime ⟨⟨pt, r₁, hs, c⟩, st₁, pr⟩ (pt.pc + 1) v = x₁
    generalize waitTimeout runtime ⟨⟨pt, r₂, hs, c⟩, st₂, pr⟩ (pt.pc + 1) v = x₂
    intro hw
    cases x₁ <;> cases x₂ <;>
      simp only [hn, ite_true] <;> exact hw

theorem selectDestination_mem {α : Type} (kind : SelectKind) (v : FullVal)
    (cases : List (FullVal × α)) (fallback : α) :
    selectDestination kind v cases fallback ∈ fallback :: cases.map Prod.snd := by
  unfold selectDestination
  cases hf : cases.find? (fun (key, _) => kind.matches v key) with
  | none => simp
  | some kv =>
    have := List.mem_of_find?_eq_some hf
    simp only [Option.map_some, Option.getD_some, List.mem_cons, List.mem_map]
    exact Or.inr ⟨kv, this, rfl⟩

theorem selectDestination_relocate (kind : SelectKind) (v : FullVal) (pc : Nat → Nat)
    (rd : Operand → Operand) (cases : List (FullVal × Edge)) (fallback : Edge) :
    selectDestination kind v (cases.map fun (key, edge) => (key, edge.relocate pc rd))
        (fallback.relocate pc rd) =
      (selectDestination kind v cases fallback).relocate pc rd :=
  Spec.FullSsa.selectDestination_map (fun edge => edge.relocate pc rd) kind v cases fallback

theorem exceptionEdge_congr {R : Regs} {Rs : List Regs} {s₁ s₂ : State World} (t : Nat)
    (handler : Handler) (e : Exception) (h : StateRelS R Rs s₁ s₂) :
    StepRel (StateRelS R Rs) (exceptionEdge s₁ t handler e) (exceptionEdge s₂ t handler e) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  exact ⟨rfl, stateRelS_mk hr hst⟩

theorem execExt_congr' {R : Regs} {Rs : List Regs} (rel : RegRel R)
    (runtime : Runtime World) (p : Program) {s₁ s₂ : State World} (pc : Nat → Nat)
    (rd₁ rd₂ : Operand → Operand) (e : ExtBlock) (h : StateRelS R Rs s₁ s₂)
    (reads : ∀ o ∈ blockReads (.ext e),
      (rd₁ o).read s₁.frame.regs = (rd₂ o).read s₂.frame.regs) :
    After R Rs (execExt runtime p s₁ (e.relocate pc rd₁ (rewriteTerm pc rd₁)))
      (execExt runtime p s₂ (e.relocate pc rd₂ (rewriteTerm pc rd₂))) := by
  cases e with
  | primitive op args writes failure =>
    simp only [ExtBlock.relocate, execExt]
    refine execExtPrimitive_congr rel runtime op args rd₁ rd₂ writes _ ?_ h
      fun o m => reads o (by simp [blockReads, ExtBlock.operands, m])
    intro t₁ t₂ exc ht
    cases failure with
    | some target => exact .same (jump_congr runtime _ ht)
    | none => exact raise_congr exc ht
  | caughtPrimitive op args writes handler =>
    simp only [ExtBlock.relocate, execExt]
    refine execExtPrimitive_congr rel runtime op args rd₁ rd₂ writes _ ?_ h
      fun o m => reads o (by simp [blockReads, ExtBlock.operands, m])
    intro t₁ t₂ exc ht
    exact .same (exceptionEdge_congr _ _ exc ht)
  | caughtCall call handler =>
    obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
    simp only [ExtBlock.relocate, execExt, rewriteTerm_protectable]
    split
    · exact .same trivial
    · refine finishCaughtCall_congr _ (stateRelS_mk hr hst) ?_
      exact execTerm_congr' rel runtime p pc rd₁ rd₂ call (stateRelS_mk hr .nil)
        fun o m => reads o (by simp [blockReads, ExtBlock.operands, m])
  | select kind operand cases fallback =>
    simp only [ExtBlock.relocate, execExt]
    rw [reads operand (by simp [blockReads, ExtBlock.operands])]
    cases (rd₂ operand).read s₂.frame.regs with
    | none => exact .same trivial
    | some value =>
      simp only
      rw [selectDestination_relocate, selectDestination_relocate]
      have hm := selectDestination_mem kind value cases fallback
      refine .same (execEdge_congr rel runtime pc rd₁ rd₂ _ h fun o m => reads o ?_)
      simp only [blockReads, ExtBlock.operands, List.append_nil, List.mem_cons,
        List.mem_flatMap]
      exact Or.inr ⟨_, List.mem_cons.mp hm, by simpa using m⟩
  | recvPeek message flag =>
    obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
    exact .same ⟨rfl, stateRelS_mk (rel.write _ _ (rel.update _ _ message _ hr)) hst⟩
  | recvWait duration timedOut resume =>
    simp only [ExtBlock.relocate, execExt]
    rw [reads duration (by simp [blockReads, ExtBlock.operands])]
    split
    · exact execWait_congr rel runtime pc rd₁ rd₂ _ _ resume h
        fun o m => reads o (by simp [blockReads, ExtBlock.operands, m])
    · exact .same trivial
  | recvWaitForever resume =>
    simp only [ExtBlock.relocate, execExt]
    exact execWait_congr rel runtime pc rd₁ rd₂ _ _ resume h
      fun o m => reads o (by simp [blockReads, ExtBlock.operands, m])
  | nifStart modOp funOp arityOp args writes boxed =>
    have margs : (args.map rd₁).mapM (Operand.read s₁.frame.regs) =
        (args.map rd₂).mapM (Operand.read s₂.frame.regs) :=
      mapM_read_congr fun o m => reads o (by simp [blockReads, ExtBlock.operands, m])
    simp only [ExtBlock.relocate, execExt, execNifStart]
    rw [reads modOp (by simp [blockReads, ExtBlock.operands]),
      reads funOp (by simp [blockReads, ExtBlock.operands]),
      reads arityOp (by simp [blockReads, ExtBlock.operands]), margs]
    obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
    dsimp only
    cases (rd₂ modOp).read r₂ <;> cases (rd₂ funOp).read r₂ <;> cases (rd₂ arityOp).read r₂
    all_goals try exact .same trivial
    rename_i modVal funVal arityVal
    by_cases loaded : nifLoadedAt runtime pr.world modVal funVal arityVal = true <;>
      by_cases empty : hs.isEmpty = true <;>
      simp only [loaded, empty, Bool.false_eq_true, ↓reduceIte]
    all_goals first
      | exact .same trivial
      | (cases nifTarget modVal funVal with
          | none => exact .same trivial
          | some target =>
            obtain ⟨m, f⟩ := target
            cases (args.map rd₂).mapM (Operand.read r₂) with
            | none => exact .same trivial
            | some values =>
              exact apply_congr rel runtime nifExports nifFuns _ _ values .tail (stateRelS_mk hr hst))
      | (have hb := bindResults_congr rel writes (writes.map fun _ => nifFalse boxed) hr
         revert hb
         generalize bindResults r₁ writes (writes.map fun _ => nifFalse boxed) = b₁
         generalize bindResults r₂ writes (writes.map fun _ => nifFalse boxed) = b₂
         intro hb
         cases hb with
         | none => exact .same trivial
         | some hrr => exact .same ⟨rfl, stateRelS_mk hrr hst⟩)
  | landing kind writes =>
    obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
    simp only [ExtBlock.relocate, execExt]
    cases c with
    | none => exact .same trivial
    | some he =>
      obtain ⟨handler, exc⟩ := he
      simp only
      split
      · have hb := bindResults_congr rel writes (landingValues runtime kind exc) hr
        revert hb
        generalize bindResults r₁ writes (landingValues runtime kind exc) = b₁
        generalize bindResults r₂ writes (landingValues runtime kind exc) = b₂
        intro hb
        cases hb with
        | none => exact .same trivial
        | some hrr => exact .same ⟨rfl, stateRelS_mk hrr hst⟩
      · exact .same trivial

/-- **Group 4.** Congruence of every FullSsa row. Two states related by `StateRelS R Rs`
(same process, point, handler stacks, caught exception and continuation shapes; registers
related by `R` in the active frame and by `Rs` in the saved callers) run one row whose control
addresses are moved by the same `pc` and whose operands are rewritten by `rd₁` and `rd₂`. If
the rewritten operands read equal values, both runs take the same constructor with the same
trace and states related as `After R Rs` says. Each relation is closed under equal updates
(`RegRel`). -/
theorem exec_congr_rw {R : Regs} {Rs : List Regs} (rel : RegRel R)
    (runtime : Runtime World) (p : Program) (pc : Nat → Nat) (rd₁ rd₂ : Operand → Operand)
    (b : Block) {s₁ s₂ : State World} (states : StateRelS R Rs s₁ s₂)
    (reads : ∀ o ∈ blockReads b, (rd₁ o).read s₁.frame.regs = (rd₂ o).read s₂.frame.regs) :
    After R Rs (exec runtime p s₁ (rewriteBlock pc rd₁ b))
      (exec runtime p s₂ (rewriteBlock pc rd₂ b)) := by
  cases b with
  | prim body => exact execPrim_congr rel runtime pc rd₁ rd₂ body states reads
  | control t =>
    rw [rewriteBlock_control, rewriteBlock_control]
    exact execTerm_congr' rel runtime p pc rd₁ rd₂ t states reads
  | ext e =>
    rw [rewriteBlock_ext, rewriteBlock_ext]
    exact execExt_congr' rel runtime p pc rd₁ rd₂ e states reads

/-- The case of one relation in every frame and no rewriting. -/
theorem exec_congr {R : Regs} (rel : RegRel R)
    (runtime : Runtime World) (p : Program) (b : Block) {s₁ s₂ : State World}
    (states : StateRel R s₁ s₂)
    (reads : ∀ o ∈ blockReads b, o.read s₁.frame.regs = o.read s₂.frame.regs) :
    StepRel (StateRel R) (exec runtime p s₁ b) (exec runtime p s₂ b) := by
  have h := exec_congr_rw rel runtime p id id id b (stateRelS_of_stateRel rel states) reads
  rw [rewriteBlock_id_id] at h
  exact h.uniform rel

end BeamcProofs.SsaSym

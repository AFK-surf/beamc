import BeamcProofs.SsaSym.MachCongr

/-!
# Group 4: congruence of every FullSsa row

`exec_congr`: two states related by `StateRel R` (same process, point, handler stacks,
caught exception and continuation shapes; registers related by `R` in every frame) whose
row operands read equal values step to related results. This covers ordinary rows, every
control row and every `ext` row (C1a). The register relation is a parameter: Route B
instantiates it with equality on the dominating values, V2 with equality.
-/

namespace BeamcProofs.SsaSym

open Spec FullMachine FullSsa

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

theorem mapM_read_congr {r₁ r₂ : RegFile} :
    ∀ {os : List Operand}, (∀ o ∈ os, o.read r₁ = o.read r₂) →
      os.mapM (Operand.read r₁) = os.mapM (Operand.read r₂)
  | [], _ => rfl
  | o :: os, h => by
    simp only [List.mapM_cons, h o List.mem_cons_self,
      mapM_read_congr (fun o' m => h o' (List.mem_cons_of_mem _ m))]

theorem mapM_pair_congr {r₁ r₂ : RegFile} :
    ∀ {xs : List (Nat × Operand)}, (∀ o ∈ xs.map (·.2), o.read r₁ = o.read r₂) →
      xs.mapM (fun (dst, operand) => (operand.read r₁).map (dst, ·)) =
        xs.mapM (fun (dst, operand) => (operand.read r₂).map (dst, ·))
  | [], _ => rfl
  | (d, o) :: xs, h => by
    simp only [List.mapM_cons, h o (by simp),
      mapM_pair_congr (fun o' m => h o' (List.mem_cons_of_mem _ m))]

theorem foldl_write_congr {R : RegFile → RegFile → Prop} (rel : RegRel R) :
    ∀ (ws : List (Nat × FullVal)) {r₁ r₂ : RegFile}, R r₁ r₂ →
      R (ws.foldl (fun regs (d, v) => regs.write d v) r₁)
        (ws.foldl (fun regs (d, v) => regs.write d v) r₂)
  | [], _, _, h => h
  | (d, v) :: ws, _, _, h => foldl_write_congr rel ws (rel.write d v h)

theorem bindResults_congr {R : RegFile → RegFile → Prop} (rel : RegRel R)
    {r₁ r₂ : RegFile} (ws : List Nat) (defs : List FullVal) (h : R r₁ r₂) :
    Option.Rel R (bindResults r₁ ws defs) (bindResults r₂ ws defs) := by
  unfold bindResults
  split
  · exact .some (foldl_write_congr rel _ h)
  · exact .none

theorem execEdge_congr {R : RegFile → RegFile → Prop} (rel : RegRel R)
    (runtime : Runtime World) {s₁ s₂ : State World} (edge : Edge) (h : StateRel R s₁ s₂)
    (reads : ∀ o ∈ edge.arguments.map (·.2), o.read s₁.frame.regs = o.read s₂.frame.regs) :
    StepRel (StateRel R) (execEdge runtime s₁ edge) (execEdge runtime s₂ edge) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  unfold execEdge
  dsimp only at reads ⊢
  have same : edge.arguments.mapM (fun (dst, operand) => (operand.read r₁).map (dst, ·)) =
      edge.arguments.mapM (fun (dst, operand) => (operand.read r₂).map (dst, ·)) :=
    mapM_pair_congr reads
  rw [same]
  cases edge.arguments.mapM (fun (dst, operand) => (operand.read r₂).map (dst, ·)) with
  | none => trivial
  | some args =>
    exact jump_congr runtime edge.target
      (stateRel_mk (pt := pt) (h := hs) (c := c) (pr := pr) (foldl_write_congr rel args hr) hst)

theorem execPrim_congr {R : RegFile → RegFile → Prop} (rel : RegRel R)
    (runtime : Runtime World) {s₁ s₂ : State World} (body : PrimBlock) (h : StateRel R s₁ s₂)
    (reads : ∀ o ∈ body.args, o.read s₁.frame.regs = o.read s₂.frame.regs) :
    StepRel (StateRel R) (execPrim runtime s₁ body) (execPrim runtime s₂ body) := by
  have same := mapM_read_congr reads
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  unfold execPrim
  simp only [State.currentModule] at same ⊢
  rw [same]
  cases body.args.mapM (Operand.read r₂) with
  | none => trivial
  | some args =>
    try simp only
    cases body.op.eval runtime pt.modAtom pr args with
    | malformed => trivial
    | values defs process tr =>
      try simp only
      have hb := bindResults_congr rel body.replacements defs hr
      revert hb
      generalize bindResults r₁ body.replacements defs = b₁
      generalize bindResults r₂ body.replacements defs = b₂
      intro hb
      cases hb with
      | none => trivial
      | some hrr => exact ⟨rfl, stateRel_mk hrr hst⟩
    | failed exc process tr =>
      apply prepend_congr
      try simp only
      split
      · exact jump_congr runtime _ (stateRel_mk hr hst)
      · exact raise_congr _ (stateRel_mk hr hst)

theorem returnValue_congr {R : RegFile → RegFile → Prop} (rel : RegRel R)
    {s₁ s₂ : State World} (v : FullVal) (h : StateRel R s₁ s₂) :
    StepRel (StateRel R) (returnValue s₁ v) (returnValue s₂ v) :=
  returnValues_congr rel [v] h

theorem tryCaseEnd_congr {R : RegFile → RegFile → Prop} (runtime : Runtime World)
    {s₁ s₂ : State World} (v : FullVal) (h : StateRel R s₁ s₂) :
    StepRel (StateRel R) (tryCaseEnd runtime s₁ v) (tryCaseEnd runtime s₂ v) :=
  raise_congr _ h

theorem execTerm_congr' {R : RegFile → RegFile → Prop} (rel : RegRel R)
    (runtime : Runtime World) (p : Program) {s₁ s₂ : State World} (t : Term)
    (h : StateRel R s₁ s₂)
    (reads : ∀ o ∈ termReads t, o.read s₁.frame.regs = o.read s₂.frame.regs) :
    StepRel (StateRel R) (execTerm runtime p s₁ t) (execTerm runtime p s₂ t) := by
  have mem : ∀ {os : List Operand}, (∀ o ∈ os, o ∈ termReads t) →
      os.mapM (Operand.read s₁.frame.regs) = os.mapM (Operand.read s₂.frame.regs) :=
    fun sub => mapM_read_congr fun o m => reads o (sub o m)
  cases t with
  | branch target => exact jump_congr runtime target h
  | condBr cnd yes no =>
    simp only [execTerm]
    rw [reads cnd (by simp [termReads])]
    split
    · split
      · exact execEdge_congr rel runtime yes h fun o m => reads o (by simp [termReads, m])
      · exact execEdge_congr rel runtime no h fun o m => reads o (by simp [termReads, m])
    · trivial
  | installHandler slot target kind => exact pushHandler_congr slot target kind h
  | removeTry slot => exact tryEnd_congr slot h
  | landingPad slot => exact tryCase_congr rel slot h
  | raiseTryClause o =>
    simp only [execTerm]
    rw [reads o (by simp [termReads])]
    split
    · exact tryCaseEnd_congr runtime _ h
    · trivial
  | finishCatch slot => exact catchEnd_congr rel runtime slot h
  | throwException cls reason trace =>
    simp only [execTerm]
    rw [reads reason (by simp [termReads]), reads trace (by simp [termReads])]
    split
    · exact raise_congr _ h
    · trivial
  | callDirect target args mode =>
    simp only [execTerm]
    rw [mem (fun o m => by simp [termReads, m])]
    split
    · exact callLocal_congr rel runtime target _ mode h
    · trivial
  | reenterLocal target args =>
    simp only [execTerm]
    rw [mem (fun o m => by simp [termReads, m])]
    split
    · trivial
    · obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
      exact ⟨rfl, rfl, ⟨rel.refl _, rfl⟩, hst⟩
  | callWorker target params args mode =>
    simp only [execTerm]
    rw [mem (fun o m => by simp [termReads, m])]
    split
    · split
      · exact callLocal_congr rel runtime target _ mode h
      · trivial
    · trivial
  | callImport m f args mode =>
    simp only [execTerm]
    rw [mem (fun o m => by simp [termReads, m])]
    split
    · exact callExt_congr rel runtime _ m f _ mode h
    · trivial
  | callClosure fn args mode =>
    simp only [execTerm]
    rw [reads fn (by simp [termReads]), mem (fun o m => by simp [termReads, m])]
    split
    · exact callFun_congr rel runtime _ _ _ _ mode h
    · trivial
  | callApply m fn args mode =>
    simp only [execTerm]
    rw [reads m (by simp [termReads]), reads fn (by simp [termReads]),
      mem (fun o m => by simp [termReads, m])]
    split
    · exact apply_congr rel runtime _ _ _ _ mode h
    · trivial
  | recvWait resume timeout =>
    simp only [execTerm]
    rw [reads timeout (by simp [termReads])]
    split
    · exact waitTimeout_congr runtime resume _ h
    · trivial
  | checkReductions cost =>
    obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
    exact ⟨rfl, stateRel_mk hr hst⟩
  | ret o =>
    simp only [execTerm]
    rw [reads o (by simp [termReads])]
    split
    · exact returnValue_congr rel _ h
    · trivial
  | retMany os =>
    simp only [execTerm]
    rw [mem (fun o m => by simp [termReads, m])]
    split
    · exact returnValues_congr rel _ h
    · trivial

theorem execExtPrimitive_congr {R : RegFile → RegFile → Prop} (rel : RegRel R)
    (runtime : Runtime World) {s₁ s₂ : State World} (op : ExtPrim) (args : List Operand)
    (writes : List Nat) (fail : State World → Exception → TracedStep (State World))
    (failCongr : ∀ t₁ t₂ e, StateRel R t₁ t₂ → StepRel (StateRel R) (fail t₁ e) (fail t₂ e))
    (h : StateRel R s₁ s₂)
    (reads : ∀ o ∈ args, o.read s₁.frame.regs = o.read s₂.frame.regs) :
    StepRel (StateRel R) (execExtPrimitive runtime s₁ op args writes fail)
      (execExtPrimitive runtime s₂ op args writes fail) := by
  have same := mapM_read_congr reads
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  unfold execExtPrimitive
  simp only [State.currentModule] at same ⊢
  rw [same]
  cases args.mapM (Operand.read r₂) with
  | none => trivial
  | some values =>
    try simp only
    cases op.eval runtime pt.modAtom pr values with
    | malformed => trivial
    | values defs process tr =>
      try simp only
      have hb := bindResults_congr rel writes defs hr
      revert hb
      generalize bindResults r₁ writes defs = b₁
      generalize bindResults r₂ writes defs = b₂
      intro hb
      cases hb with
      | none => trivial
      | some hrr => exact ⟨rfl, stateRel_mk hrr hst⟩
    | failed exc process tr =>
      exact prepend_congr _ (failCongr _ _ _ (stateRel_mk hr hst))

/-- The continuation `finishCaughtCall` saves for a callee entered under a handler. -/
def markCont (handler : Handler) (saved : Continuation) : Continuation :=
  { saved with frame := { saved.frame with handlers := [] }, callHandler := some handler }

theorem map_markCont {R : RegFile → RegFile → Prop} (handler : Handler) :
    ∀ {l₁ l₂ : List Continuation}, List.Forall₂ (ContRel R) l₁ l₂ →
      List.Forall₂ (ContRel R) (l₁.map (markCont handler)) (l₂.map (markCont handler))
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hc rest => by
    obtain ⟨hcf, hd, hw, _⟩ := contRel_iff.mp hc
    obtain ⟨hr', hpt', _, hc'⟩ := frameRel_iff.mp hcf
    exact .cons (contRel_iff.mpr ⟨frameRel_iff.mpr ⟨hr', hpt', rfl, hc'⟩, hd, hw, rfl⟩)
      (map_markCont handler rest)

theorem forall₂_append' {α β : Type} {P : α → β → Prop} :
    ∀ {a : List α} {b : List β} {c : List α} {d : List β}, List.Forall₂ P a b →
      List.Forall₂ P c d → List.Forall₂ P (a ++ c) (b ++ d)
  | [], [], _, _, .nil, h => h
  | _ :: _, _ :: _, _, _, .cons hx rest, h => .cons hx (forall₂_append' rest h)

theorem finishCaughtCall_congr {R : RegFile → RegFile → Prop} {s₁ s₂ : State World}
    (handler : Handler) (h : StateRel R s₁ s₂) {x₁ x₂ : TracedStep (State World)}
    (hx : StepRel (StateRel R) x₁ x₂) :
    StepRel (StateRel R) (finishCaughtCall s₁ handler x₁) (finishCaughtCall s₂ handler x₂) := by
  obtain ⟨_, _, hst⟩ := h
  cases x₁ <;> cases x₂ <;> simp only [StepRel] at hx
  case next.next tr₁ n₁ tr₂ n₂ =>
    obtain ⟨htr, hp, hf, hs⟩ := hx
    obtain ⟨hr', hpt', _, hc'⟩ := frameRel_iff.mp hf
    exact ⟨htr, hp, frameRel_iff.mpr ⟨hr', hpt', rfl, hc'⟩, forall₂_append' (map_markCont handler hs) hst⟩
  case done.done => exact hx
  case blocked.blocked tr₁ n₁ tr₂ n₂ =>
    obtain ⟨htr, hp, hf, hs⟩ := hx
    exact ⟨htr, hp, hf, forall₂_append' hs hst⟩
  case stuck.stuck => trivial

theorem atPc_congr {R : RegFile → RegFile → Prop} {s₁ s₂ : State World} (pc : Nat)
    (h : StateRel R s₁ s₂) : StateRel R (s₁.atPc pc) (s₂.atPc pc) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  exact stateRel_mk hr hst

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

theorem execWait_congr {R : RegFile → RegFile → Prop} (rel : RegRel R)
    (runtime : Runtime World) {s₁ s₂ : State World} (v : FullVal) (timedOut : Option Nat)
    (resume : Edge) (h : StateRel R s₁ s₂)
    (reads : ∀ o ∈ resume.arguments.map (·.2), o.read s₁.frame.regs = o.read s₂.frame.regs) :
    StepRel (StateRel R) (execWait runtime s₁ v timedOut resume)
      (execWait runtime s₂ v timedOut resume) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  have hw := waitTimeout_congr runtime (pt.pc + 1) v h
  have regs₁ := waitTimeout_regs runtime (⟨⟨pt, r₁, hs, c⟩, st₁, pr⟩ : State World) (pt.pc + 1) v
  have regs₂ := waitTimeout_regs runtime (⟨⟨pt, r₂, hs, c⟩, st₂, pr⟩ : State World) (pt.pc + 1) v
  unfold execWait
  simp only [State.advance, State.atPc]
  revert hw regs₁ regs₂
  generalize waitTimeout runtime ⟨⟨pt, r₁, hs, c⟩, st₁, pr⟩ (pt.pc + 1) v = x₁
  generalize waitTimeout runtime ⟨⟨pt, r₂, hs, c⟩, st₂, pr⟩ (pt.pc + 1) v = x₂
  intro hw regs₁ regs₂
  rw [show waitExpires runtime ⟨⟨pt, r₂, hs, c⟩, st₂, pr⟩ v =
    waitExpires runtime ⟨⟨pt, r₁, hs, c⟩, st₁, pr⟩ v from rfl]
  cases x₁ <;> cases x₂ <;> simp only [StepRel] at hw <;> try exact hw
  case next.next tr₁ n₁ tr₂ n₂ =>
    obtain ⟨htr, hn⟩ := hw
    subst htr
    simp only
    split
    · exact ⟨rfl, hn⟩
    · rename_i hnone
      have hsome : (timeoutValue runtime v).isSome := by
        cases h' : timeoutValue runtime v <;> simp_all
      have e₁ := regs₁ hsome _ _ rfl
      have e₂ := regs₂ hsome _ _ rfl
      split
      · obtain ⟨pt', a₁, a₂, hs', c', t₁, t₂, pr', rfl, rfl, ha, ht⟩ := stateRel_cases hn
        exact ⟨rfl, stateRel_mk ha ht⟩
      · apply prepend_congr
        refine execEdge_congr rel runtime resume hn fun o m => ?_
        rw [e₁, e₂]
        exact reads o m
  all_goals trivial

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

theorem exceptionEdge_congr {R : RegFile → RegFile → Prop} {s₁ s₂ : State World} (t : Nat)
    (handler : Handler) (e : Exception) (h : StateRel R s₁ s₂) :
    StepRel (StateRel R) (exceptionEdge s₁ t handler e) (exceptionEdge s₂ t handler e) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  exact ⟨rfl, stateRel_mk hr hst⟩

theorem execExt_congr' {R : RegFile → RegFile → Prop} (rel : RegRel R)
    (runtime : Runtime World) (p : Program) {s₁ s₂ : State World} (e : ExtBlock)
    (h : StateRel R s₁ s₂)
    (reads : ∀ o ∈ blockReads (.ext e), o.read s₁.frame.regs = o.read s₂.frame.regs) :
    StepRel (StateRel R) (execExt runtime p s₁ e) (execExt runtime p s₂ e) := by
  cases e with
  | primitive op args writes failure =>
    simp only [execExt]
    refine execExtPrimitive_congr rel runtime op args writes _ ?_ h
      fun o m => reads o (by simp [blockReads, ExtBlock.operands, m])
    intro t₁ t₂ exc ht
    cases failure with
    | some target => exact jump_congr runtime target ht
    | none => exact raise_congr exc ht
  | caughtPrimitive op args writes handler =>
    simp only [execExt]
    refine execExtPrimitive_congr rel runtime op args writes _ ?_ h
      fun o m => reads o (by simp [blockReads, ExtBlock.operands, m])
    intro t₁ t₂ exc ht
    exact exceptionEdge_congr _ _ exc ht
  | caughtCall call handler =>
    obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
    simp only [execExt]
    split
    · trivial
    · refine finishCaughtCall_congr _ (stateRel_mk hr hst) ?_
      exact execTerm_congr' rel runtime p call (stateRel_mk hr .nil)
        fun o m => reads o (by simp [blockReads, ExtBlock.operands, m])
  | select kind operand cases fallback =>
    simp only [execExt]
    rw [reads operand (by simp [blockReads, ExtBlock.operands])]
    cases operand.read s₂.frame.regs with
    | none => trivial
    | some value =>
      simp only
      have hm := selectDestination_mem kind value cases fallback
      refine execEdge_congr rel runtime _ h fun o m => reads o ?_
      simp only [blockReads, ExtBlock.operands, List.append_nil, List.mem_cons,
        List.mem_flatMap]
      exact Or.inr ⟨_, List.mem_cons.mp hm, by simpa using m⟩
  | recvPeek message flag =>
    obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
    exact ⟨rfl, stateRel_mk (rel.write _ _ (rel.update _ _ message _ hr)) hst⟩
  | recvWait duration timedOut resume =>
    simp only [execExt]
    rw [reads duration (by simp [blockReads, ExtBlock.operands])]
    split
    · exact execWait_congr rel runtime _ _ resume h
        fun o m => reads o (by simp [blockReads, ExtBlock.operands, m])
    · trivial
  | recvWaitForever resume =>
    exact execWait_congr rel runtime _ _ resume h
      fun o m => reads o (by simp [blockReads, ExtBlock.operands, m])
  | landing kind writes =>
    obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
    simp only [execExt]
    cases c with
    | none => trivial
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
        | none => trivial
        | some hrr => exact ⟨rfl, stateRel_mk hrr hst⟩
      · trivial

/-- **Group 4.** Congruence of every FullSsa row: two states related by `StateRel R` (same
process, point, handler stacks, caught exception and continuation shapes; registers related
by `R` in every frame) whose row operands read equal values step to related results: the
same constructor, the same trace, and related states. `R` is any register relation closed
under equal updates (`RegRel`). -/
theorem exec_congr {R : RegFile → RegFile → Prop} (rel : RegRel R)
    (runtime : Runtime World) (p : Program) (b : Block) {s₁ s₂ : State World}
    (states : StateRel R s₁ s₂)
    (reads : ∀ o ∈ blockReads b, o.read s₁.frame.regs = o.read s₂.frame.regs) :
    StepRel (StateRel R) (exec runtime p s₁ b) (exec runtime p s₂ b) := by
  cases b with
  | prim body => exact execPrim_congr rel runtime body states reads
  | control t => exact execTerm_congr' rel runtime p t states reads
  | ext e => exact execExt_congr' rel runtime p e states reads

end BeamcProofs.SsaSym

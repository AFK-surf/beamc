/-
L1 Ext port: the slots a `programExt` row writes and the local calls it makes.

Every slot a translated row writes (results, protected-call return slots, edge parameters, receive
slots) is the slot of a destination of its instruction or of a parameter of one of the function's
blocks (`functionExt_writes`). Every local call (`callDirect` / `callWorker`, also inside a
protected call) enters a placed function of the same module with exactly that function's parameter
count (`functionExt_calls`).
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideReads
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideBlockOkOf

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.WritesExt

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics (edge_spec)
open BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Rows (selectDestination_mem)
open BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.BlockOkOf

/-- Every slot of `ws` is the slot of one of `vs`. -/
def WritesIn (entry vs : List ssa.ValId) (ws : List Nat) : Prop :=
  ∀ k ∈ ws, ∃ v ∈ vs, k = slot entry v

/-- Every local call enters a function of module `m` at its entry with its parameter count. -/
def CallsOk (link : Link) (m : Nat) (cs : List (Nat × Nat)) : Prop :=
  ∀ e ∈ cs, ∃ id callee, link.callee id = some (callee, e.1) ∧ callee.mod_atom.val = m ∧
    e.2 = callee.param_types.val.length

theorem writesIn_mono {entry vs ws : List ssa.ValId} {xs : List Nat}
    (sub : ∀ v ∈ vs, v ∈ ws) (h : WritesIn entry vs xs) : WritesIn entry ws xs := by
  intro k hk
  obtain ⟨v, hv, rfl⟩ := h k hk
  exact ⟨v, sub v hv, rfl⟩

theorem writesIn_map (entry vs : List ssa.ValId) : WritesIn entry vs (vs.map (slot entry)) := by
  intro k hk
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk
  exact ⟨v, hv, rfl⟩

theorem callsOk_nil (link : Link) (m : Nat) : CallsOk link m [] := by
  intro e he; cases he

/-- Edge parameters: the slots of the target block's parameters. -/
def allParams (f : ssa.SsaFunction) : List ssa.ValId := f.blocks.val.flatMap fun b => b.params.val

theorem edge_writes {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {t : ssa.BlockId}
    {args : List ssa.ValId} {e : Edge} (h : edge f base entry t args = some e) :
    WritesIn entry (allParams f) (e.arguments.map Prod.fst) := by
  obtain ⟨-, ⟨blk, hblk, hargs⟩, -⟩ := edge_spec h
  intro k hk
  rw [hargs] at hk
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk
  exact ⟨v, List.mem_flatMap.mpr ⟨blk, List.mem_of_getElem? hblk, hv⟩, rfl⟩

/-! ### Instructions -/

theorem primitiveBlock_facts {f : ssa.SsaFunction} {base : Nat} {op : ExtPrim}
    {args : List Operand} {writes : List Nat} {raw : Option ssa.BlockId} {lowered : Option Nat} :
    (∀ k ∈ allWrites (primitiveBlock f base op args writes raw lowered), k ∈ writes) ∧
      blockCalls (primitiveBlock f base op args writes raw lowered) = [] := by
  unfold primitiveBlock
  split
  · exact ⟨fun k hk => by simpa [allWrites] using hk, rfl⟩
  · unfold lowerPrimitive
    split
    all_goals exact ⟨fun k hk => by simp_all [allWrites, termAllWrites], rfl⟩

theorem callEdge_dests {i ordinary : ssa.SsaInstr} {e : ssa.BlockId}
    (h : callEdge i = some (ordinary, e)) : instrDests ordinary = instrDests i := by
  unfold callEdge at h
  split at h <;> first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl)
    | cases h

theorem instr_control_facts {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {ins : ssa.SsaInstr} {link : Link} {ct : Term}
    (h : instr f base entry ins link = some (.control ct)) :
    WritesIn entry (instrDests ins) (termAllWrites ct) ∧ CallsOk link f.mod_atom.val (termCalls ct) := by
  have shape := (BeamcProofs.Opt.Extracted.CoreToFullSsa.instr_control_info h).2
  refine ⟨?_, ?_⟩
  · intro k hk
    rcases shape with ⟨c, rfl, -⟩ | ⟨pc, args, rfl⟩ | ⟨pc, ps, args, rfl⟩ | ⟨m, n, args, rfl⟩ |
      ⟨m, n, args, d, hd, rfl⟩ | ⟨fv, args, d, hd, rfl⟩ | ⟨mv, fv, args, d, hd, rfl⟩
    · simp [termAllWrites] at hk
    all_goals simp only [termAllWrites, CallMode.writes, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hk
    · obtain ⟨v, hv, rfl⟩ := hk; exact ⟨v, hv, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := hk; exact ⟨v, hv, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := hk; exact ⟨v, hv, rfl⟩
    all_goals exact ⟨d, by simp [hd], hk⟩
  · intro e he
    rcases shape with ⟨c, rfl, -⟩ | ⟨pc, args, rfl⟩ | ⟨pc, ps, args, rfl⟩ | ⟨m, n, args, rfl⟩ |
      ⟨m, n, args, d, hd, rfl⟩ | ⟨fv, args, d, hd, rfl⟩ | ⟨mv, fv, args, d, hd, rfl⟩
    all_goals simp only [termCalls, List.mem_cons, List.not_mem_nil, or_false] at he
    · subst he
      obtain ⟨id, callee, h1, h2, h3⟩ := instr_callLocal_callee (.inl h)
      exact ⟨id, callee, h1, h2, h3⟩
    · subst he
      obtain ⟨id, callee, h1, h2, h3⟩ := instr_callLocal_callee (.inr ⟨ps, h⟩)
      exact ⟨id, callee, h1, h2, h3⟩

theorem bifFailure_facts {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {ordinary : ssa.SsaInstr} {e : ssa.BlockId} {blk : Block}
    (h : bifFailure f base entry ordinary e = some blk) :
    WritesIn entry (instrDests ordinary) (allWrites blk) ∧ blockCalls blk = [] := by
  unfold bifFailure at h
  split at h
  · simp only [Option.bind_eq_bind] at h
    obtain ⟨failure, -, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    refine ⟨fun k hk => ?_, rfl⟩
    simp only [allWrites, List.mem_singleton] at hk
    exact ⟨_, by simp [instrDests], hk⟩
  · split at h
    · simp only [Option.bind_eq_bind] at h
      obtain ⟨failure, -, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      refine ⟨fun k hk => ?_, rfl⟩
      simp only [allWrites, List.mem_singleton] at hk
      exact ⟨_, by simp_all [instrDests], hk⟩
    · cases h
  · cases h

/-- **Every slot an `instrExt` row writes is the slot of a destination of its instruction**, or of
a parameter written by the resume edge it carries; its local calls are linked calls. -/
theorem instrExt_facts {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {i : ssa.SsaInstr} {blk : Block}
    {rs : List ssa.ValId}
    (resumeDsts : ∀ r, resume = some r → WritesIn entry rs (r.arguments.map Prod.fst))
    (h : instrExt names f base entry i link resume = some blk) :
    WritesIn entry (instrDests i ++ rs) (allWrites blk) ∧ CallsOk link f.mod_atom.val (blockCalls blk) := by
  have left : ∀ v ∈ instrDests i, v ∈ instrDests i ++ rs := fun v hv => List.mem_append_left _ hv
  have right : ∀ v ∈ rs, v ∈ instrDests i ++ rs := fun v hv => List.mem_append_right _ hv
  have noCalls : ∀ b : Block, blockCalls b = [] → CallsOk link f.mod_atom.val (blockCalls b) :=
    fun b hb => by rw [hb]; exact callsOk_nil _ _
  unfold instrExt at h
  cases hce : callEdge i with
  | some pair =>
    obtain ⟨ordinary, e⟩ := pair
    simp only [hce] at h
    split at h
    · simp only [Option.bind_eq_bind] at h
      obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
      cases row with
      | control call =>
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        obtain ⟨w, c⟩ := instr_control_facts hrow
        rw [callEdge_dests hce] at w
        exact ⟨writesIn_mono left w, c⟩
      | prim _ => cases h
      | ext _ => cases h
    · obtain ⟨w, c⟩ := bifFailure_facts h
      rw [callEdge_dests hce] at w
      exact ⟨writesIn_mono left w, noCalls _ c⟩
  | none =>
    simp only [hce] at h
    cases hin : instr f base entry i link with
    | some row =>
      simp only [hin] at h
      cases row with
      | prim body =>
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨wr, c⟩ := primitiveBlock_facts (f := f) (base := base) (op := .reference body.op)
          (args := body.args) (writes := body.replacements) (raw := rawFailure i)
          (lowered := body.failBlock)
        have rep := (BeamcProofs.Opt.Extracted.CoreToFullSsa.instr_prim_info hin).1
        refine ⟨fun k hk => ?_, noCalls _ c⟩
        have hk' := wr k hk
        rw [rep] at hk'
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk'
        exact ⟨v, left v hv, rfl⟩
      | control t =>
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨w, c⟩ := instr_control_facts hin
        exact ⟨writesIn_mono left w, c⟩
      | ext b => exact absurd hin instr_not_ext
    | none =>
      simp only [hin] at h
      cases i
      case Prim dsts op args fail =>
        simp only [Option.bind_eq_bind] at h
        have dIn : ∀ k ∈ dsts.val.map (slot entry),
            ∃ v ∈ instrDests (.Prim dsts op args fail) ++ rs, k = slot entry v := by
          intro k hk
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk
          exact ⟨v, List.mem_append_left _ (by simpa [instrDests] using hv), rfl⟩
        split at h
        · simp only [Option.some.injEq] at h; subst h
          exact ⟨fun k hk => dIn k (by simpa [allWrites] using hk), noCalls _ rfl⟩
        · simp only [Option.some.injEq] at h; subst h
          exact ⟨fun k hk => dIn k (by simpa [allWrites] using hk), noCalls _ rfl⟩
        · split at h
          · simp only [Option.some.injEq] at h; subst h
            exact ⟨fun k hk => by simp [allWrites] at hk, noCalls _ rfl⟩
          · cases h
        all_goals
          repeat (rw [Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h)
          simp only [Option.pure_def, Option.some.injEq] at h
          subst h
          first
            | exact ⟨fun k hk => dIn k (primitiveBlock_facts.1 k hk), noCalls _ primitiveBlock_facts.2⟩
            | exact ⟨fun k hk => dIn k (by simpa [allWrites] using hk), noCalls _ rfl⟩
      case MakeCons dst headV tailV =>
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨fun k hk => ?_, noCalls _ rfl⟩
        simp only [allWrites, List.mem_singleton] at hk
        exact ⟨dst, left _ (by simp [instrDests]), hk⟩
      case RecvPeek msg flag =>
        dsimp only at h
        split at h
        · simp only [Option.some.injEq] at h; subst h
          refine ⟨fun k hk => ?_, noCalls _ rfl⟩
          simp only [allWrites, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl
          · exact ⟨msg, left _ (by simp [instrDests]), rfl⟩
          · exact ⟨flag, left _ (by simp [instrDests]), rfl⟩
        · cases h
      case RecvWait timeout timedOut =>
        cases timeout with
        | some duration =>
          cases timedOut with
          | some expiredAt =>
            simp only [Option.bind_eq_bind] at h
            obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
            simp only [Option.pure_def, Option.some.injEq] at h
            subst h
            exact ⟨writesIn_mono right (resumeDsts r hr), noCalls _ rfl⟩
          | none => simp at h
        | none =>
          cases timedOut with
          | none =>
            obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.mp h
            subst h
            exact ⟨writesIn_mono right (resumeDsts r hr), noCalls _ rfl⟩
          | some _ => simp at h
      all_goals simp at h

/-! ### Terminators -/

theorem term_facts {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {t : ssa.SsaTerm} {tt : Term} (h : term f base entry (fun _ => none) t link = some tt) :
    WritesIn entry (allParams f) (termAllWrites tt) ∧ CallsOk link f.mod_atom.val (termCalls tt) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    cases t with
    | Jump dst args =>
      simp only [term, Bind.bind, Option.bind] at h
      cases he : edge f base entry dst args.val with
      | none => rw [he] at h; cases h
      | some e =>
        rw [he] at h
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        simp only [termAllWrites, List.map_append, List.mem_append, or_self] at hk
        exact edge_writes he k hk
    | Branch cond yes ys no ns =>
      simp only [term, Bind.bind, Option.bind] at h
      cases hy : edge f base entry yes ys.val with
      | none => rw [hy] at h; cases h
      | some ey =>
        rw [hy] at h
        cases hn : edge f base entry no ns.val with
        | none => rw [hn] at h; cases h
        | some en =>
          rw [hn] at h
          simp only [Option.pure_def, Option.some.injEq] at h
          subst h
          simp only [termAllWrites, List.map_append, List.mem_append] at hk
          rcases hk with hk | hk
          · exact edge_writes hy k hk
          · exact edge_writes hn k hk
    | TailCallDirect callee args =>
      simp only [term] at h
      split at h
      · rcases BeamcProofs.Opt.Extracted.CoreToFullSsa.directCall_relocate_entry_info
          (Rel := fun _ _ _ _ => True) h h
          (fun _ fS pcS h => ⟨fS, pcS, h, rfl, rfl, rfl, rfl, rfl, fun _ => trivial⟩)
          (fun _ _ _ => rfl) with ⟨_, _, reps, e, _, _⟩ | ⟨_, _, e, _⟩
        · subst e; cases reps <;> simp [termAllWrites, CallMode.writes] at hk
        · subst e; simp [termAllWrites, CallMode.writes] at hk
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, _, rfl⟩ := h
        simp [termAllWrites, CallMode.writes] at hk
    | Return _ | TailCallBif _ _ _ | TailCallFun _ _ | TailCallApply _ _ _ | Unreachable =>
      simp only [term, Option.some.injEq] at h
      subst h
      simp [termAllWrites, CallMode.writes] at hk
    | Raise _ _ | Switch _ _ _ _ _ => simp [term] at h
  · intro e he
    rcases term_shape_of_some h with ⟨vs, rfl⟩ | ⟨v, rfl⟩ | ⟨c, y, n, rfl, -, -⟩ | ⟨pc, args, rfl⟩ |
      ⟨pc, ps, args, rfl⟩ | ⟨m, n, args, rfl⟩ | ⟨fn, args, rfl⟩ | ⟨m, fn, args, rfl⟩
    all_goals simp only [termCalls, List.mem_cons, List.not_mem_nil, or_false] at he
    · subst he
      obtain ⟨id, callee, h1, h2, h3, -⟩ := term_callLocal_callee (.inl h)
      exact ⟨id, callee, h1, h2, h3⟩
    · subst he
      obtain ⟨id, callee, h1, h2, h3, -⟩ := term_callLocal_callee (.inr ⟨ps, h⟩)
      exact ⟨id, callee, h1, h2, h3⟩

theorem lowerSelect_facts {kind : SelectKind} {value : Operand} {cases : List (FullVal × Edge)}
    {fallback : Edge} {pc : Nat} :
    (∀ k ∈ allWrites (lowerSelect kind value cases fallback pc),
      ∃ e, (e = fallback ∨ ∃ key, (key, e) ∈ cases) ∧ k ∈ e.arguments.map Prod.fst) ∧
      blockCalls (lowerSelect kind value cases fallback pc) = [] := by
  unfold lowerSelect
  split
  · refine ⟨fun k hk => ?_, rfl⟩
    simp only [allWrites, termAllWrites, List.map_append, List.mem_append, or_self] at hk
    exact ⟨_, selectDestination_mem _ _ _ _, hk⟩
  · split
    · split
      · exact ⟨fun k hk => by simp [allWrites] at hk, rfl⟩
      · split
        · exact ⟨fun k hk => by simp [allWrites] at hk, rfl⟩
        · refine ⟨fun k hk => ?_, rfl⟩
          simp only [allWrites, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.mem_append] at hk
          rcases hk with hk | hk
          · exact ⟨_, .inl rfl, hk⟩
          · exact ⟨_, .inr ⟨_, List.mem_singleton_self _⟩, hk⟩
    · refine ⟨fun k hk => ?_, rfl⟩
      simp only [allWrites, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append] at hk
      rcases hk with hk | hk
      · exact ⟨_, .inl rfl, hk⟩
      · exact ⟨_, .inr ⟨_, List.mem_singleton_self _⟩, hk⟩
  · refine ⟨fun k hk => ?_, rfl⟩
    simp only [allWrites, List.flatMap_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hk
    rcases hk with hk | ⟨e, ⟨⟨key, e'⟩, hm, rfl⟩, hk⟩
    · exact ⟨_, .inl rfl, List.mem_map.mpr hk⟩
    · exact ⟨_, .inr ⟨key, hm⟩, List.mem_map.mpr hk⟩

theorem termBlockExt_facts {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {control : ssa.SsaTerm} {pc : Nat} {blk : Block}
    (h : termBlockExt f base entry control link pc = some blk) :
    WritesIn entry (allParams f) (allWrites blk) ∧ CallsOk link f.mod_atom.val (blockCalls blk) := by
  cases control with
  | Switch value kind cases target args =>
    simp only [termBlockExt, Option.bind_eq_bind] at h
    obtain ⟨lowered, arms, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fallback, otherwise, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨wr, c⟩ := lowerSelect_facts (kind := selectKind kind) (value := operand entry value)
      (cases := lowered) (fallback := fallback) (pc := pc)
    refine ⟨fun k hk => ?_, by rw [c]; exact callsOk_nil _ _⟩
    obtain ⟨e, he, hke⟩ := wr k hk
    rcases he with rfl | ⟨key, member⟩
    · exact edge_writes otherwise k hke
    · obtain ⟨c, -, hce⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.mem_of_mapM_some arms _ member
      obtain ⟨e', he', heq⟩ := Option.map_eq_some_iff.mp hce
      cases heq
      exact edge_writes he' k hke
  | Raise tag reason =>
    simp only [termBlockExt, termExt, Option.bind_eq_bind, Option.map_eq_some_iff] at h
    obtain ⟨_, h, rfl⟩ := h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨fun k hk => by simp [allWrites, termAllWrites] at hk, callsOk_nil _ _⟩
  | _ =>
    simp only [termBlockExt, termExt, Option.map_eq_some_iff] at h
    obtain ⟨tt, h, rfl⟩ := h
    exact term_facts h

/-! ### A whole function -/

/-- The values a function's rows may write: block parameters and instruction destinations. -/
def functionDefs (f : ssa.SsaFunction) : List ssa.ValId :=
  allParams f ++ f.blocks.val.flatMap fun b => b.instrs.val.flatMap instrDests

theorem functionExt_facts {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {link : Link} {compiled : Array Block} {entry : ssa.SsaBlock} {offset : Nat} {blk : Block}
    (head : f.blocks.val.head? = some entry)
    (run : functionExt names f base link = some compiled)
    (atOffset : compiled[offset]? = some blk) :
    WritesIn entry.params.val (functionDefs f) (allWrites blk) ∧
      CallsOk link f.mod_atom.val (blockCalls blk) := by
  obtain ⟨row, block, index, hrow, -, rowCase⟩ := functionExt_position head run atOffset
  have blockIn : block ∈ f.blocks.val := List.mem_of_getElem? hrow
  have paramsIn : ∀ v ∈ allParams f, v ∈ functionDefs f := fun v hv => List.mem_append_left _ hv
  rcases rowCase with ⟨i, hi, hrun⟩ | ⟨-, hrun⟩
  · have resumeDsts : ∀ r, resumeAt f base entry.params.val block index = some r →
        WritesIn entry.params.val (allParams f) (r.arguments.map Prod.fst) := by
      intro r hr
      unfold resumeAt at hr
      split at hr
      · cases hterm : block.term <;> rw [hterm] at hr <;> simp only [resumeEdge, reduceCtorEq] at hr
        exact edge_writes hr
      · cases hr
    obtain ⟨w, c⟩ := instrExt_facts resumeDsts hrun
    refine ⟨writesIn_mono (fun v hv => ?_) w, c⟩
    rcases List.mem_append.mp hv with hv | hv
    · exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨block, blockIn, List.mem_flatMap.mpr ⟨i, List.mem_of_getElem? hi, hv⟩⟩)
    · exact paramsIn v hv
  · obtain ⟨w, c⟩ := termBlockExt_facts hrun
    exact ⟨writesIn_mono paramsIn w, c⟩

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.WritesExt

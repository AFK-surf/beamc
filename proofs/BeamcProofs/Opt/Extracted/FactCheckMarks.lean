import BeamcProofs.Opt.Extracted.FactRun

namespace BeamcProofs.Opt.Extracted.FactCheckMarks

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open BeamcCore.Opt.FactsCheckProofs
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize vidx_ok)
open FactMarks (Valid mark_records)
open FactDependencies (DirectCallee)

/-- A scan can add marks and never loses marks accumulated by an earlier scan. -/
private structure Flow (before after : opt.facts.Marks) : Prop where
  valid : Valid after
  keep : ∀ id ∈ before.list.val, id ∈ after.list.val

private theorem Flow.same {m : opt.facts.Marks} (valid : Valid m) : Flow m m :=
  ⟨valid, fun _ present => present⟩

private theorem Flow.trans {a b c : opt.facts.Marks} (first : Flow a b) (second : Flow b c) :
    Flow a c :=
  ⟨second.valid, fun id present => second.keep id (first.keep id present)⟩

private abbrev Fits (fi : Usize) := (UScalar.cast .U32 fi).val = fi.val

private theorem cast_roundtrip (callee : U32) : UScalar.cast .U32 (UScalar.cast .Usize callee) = callee := by
  apply UScalar.eq_of_val_eq
  simp

private theorem record {a b : opt.facts.Marks} {target : Usize} (valid : Valid a)
    (fits : Fits target) (ran : opt.facts.Marks.mark a target = ok b) :
    Flow a b ∧ UScalar.cast .U32 target ∈ b.list.val := by
  obtain ⟨next, recorded, keep⟩ := mark_records valid fits ran
  exact ⟨⟨next, keep⟩, recorded⟩

private def Reports (who : U32) (start : Bool) (marks : opt.facts.Marks) (flag : Bool) : Prop :=
  flag = true → start = true ∨ who ∈ marks.list.val

private theorem Reports.keep {who : U32} {start flag : Bool}
    {a b : opt.facts.Marks} (reported : Reports who start a flag) (flow : Flow a b) :
    Reports who start b flag := fun active =>
  (reported active).imp_right (flow.keep who)

private theorem mark_when_false {allowed flag flagNext : Bool} {fi : Usize}
    {before after : opt.facts.Marks} (valid : Valid before) (fits : Fits fi)
    (ran : (if allowed then ok (before, flag) else do
      let after ← opt.facts.Marks.mark before fi
      ok (after, true)) = ok (after, flagNext)) :
    Flow before after ∧ Reports (UScalar.cast .U32 fi) flag after flagNext := by
  split at ran
  · cases Result.ok_injective ran
    exact ⟨Flow.same valid, fun set => .inl set⟩
  · obtain ⟨_, written, ran⟩ := (bind_eq_ok _ _ _).mp ran
    cases Result.ok_injective ran
    obtain ⟨flow, reported⟩ := record valid fits written
    exact ⟨flow, fun _ => .inr reported⟩

private theorem reports_loop {fi : Usize} {before : opt.facts.Marks} {start : Bool}
    {T : Type} (outMarks : T → opt.facts.Marks) (outFlag : T → Bool)
    (body : (opt.facts.Marks × Bool × Usize) →
      Result (ControlFlow (opt.facts.Marks × Bool × Usize) T))
    {cursor : Usize} {result : T}
    (valid : Valid before)
    (step : ∀ m flag i n nextFlag next,
      Valid m → body (m, flag, i) = ok (cont (n, nextFlag, next)) →
        Flow m n ∧ Reports (UScalar.cast .U32 fi) flag n nextFlag)
    (stop : ∀ m flag i output, body (m, flag, i) = ok (done output) →
      outMarks output = m ∧ outFlag output = flag)
    (ran : loop body (before, start, cursor) = ok result) :
    Flow before (outMarks result) ∧ Reports (UScalar.cast .U32 fi) start (outMarks result) (outFlag result) := by
  exact loop_partial _
    (fun state => Flow before state.1 ∧ Reports (UScalar.cast .U32 fi) start state.1 state.2.1)
    (fun output => Flow before (outMarks output) ∧
      Reports (UScalar.cast .U32 fi) start (outMarks output) (outFlag output))
    (by
      rintro ⟨marks, active, cursor⟩ ⟨flow, reported⟩
      constructor
      · intro output ended
        obtain ⟨sameMarks, sameFlag⟩ := stop marks active cursor output ended
        exact ⟨sameMarks ▸ flow, sameMarks ▸ sameFlag ▸ reported⟩
      · rintro ⟨checked, activeNext, next⟩ advanced
        obtain ⟨grew, now⟩ := step marks active cursor checked activeNext next flow.valid advanced
        exact ⟨flow.trans grew, fun flagged => (now flagged).elim (reported.keep grew) Or.inr⟩)
    _ ⟨Flow.same valid, fun flagged => .inl flagged⟩ _ ran

private theorem ret_marks {fi : Usize} {vs : alloc.vec.Vec ssa.ValId}
    {rets : alloc.vec.Vec (alloc.vec.Vec witness.ValFact)} {vals : alloc.vec.Vec witness.ValFact}
    {before after : opt.facts.Marks} {flag : Bool} (valid : Valid before) (fits : Fits fi)
    (ran : opt.facts.check_term_facts_loop0 fi vs rets before vals false 0#usize = ok (flag, after)) :
    Flow before after ∧ Reports (UScalar.cast .U32 fi) false after flag := by
  unfold opt.facts.check_term_facts_loop0 at ran
  refine reports_loop (fi := fi) Prod.snd Prod.fst _ valid ?_ ?_ ran
  · intro m active i n activeNext next valid advanced
    simp only [opt.facts.check_term_facts_loop0.body] at advanced
    split at advanced
    · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, checked, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      split at checked
      · obtain ⟨_, _, checked⟩ := (bind_eq_ok _ _ _).mp checked
        obtain ⟨_, _, checked⟩ := (bind_eq_ok _ _ _).mp checked
        obtain ⟨_, _, checked⟩ := (bind_eq_ok _ _ _).mp checked
        obtain ⟨_, _, checked⟩ := (bind_eq_ok _ _ _).mp checked
        exact mark_when_false valid fits checked
      · cases Result.ok_injective checked
        exact ⟨Flow.same valid, fun set => .inl set⟩
    · cases Result.ok_injective advanced
  · intro m active i output stopped
    simp only [opt.facts.check_term_facts_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ⟨rfl, rfl⟩

private theorem tail_marks {fi callee : Usize}
    {rets : alloc.vec.Vec (alloc.vec.Vec witness.ValFact)}
    {before after : opt.facts.Marks} {start flag : Bool} (valid : Valid before) (fits : Fits fi)
    (ran : opt.facts.check_term_facts_loop1 fi rets before start callee 0#usize = ok (flag, after)) :
    Flow before after ∧ Reports (UScalar.cast .U32 fi) start after flag := by
  unfold opt.facts.check_term_facts_loop1 at ran
  refine reports_loop (fi := fi) Prod.snd Prod.fst _ valid ?_ ?_ ran
  · intro m active i n activeNext next valid advanced
    simp only [opt.facts.check_term_facts_loop1.body] at advanced
    obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
    split at advanced
    · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, checked, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      exact mark_when_false valid fits checked
    · cases Result.ok_injective advanced
  · intro m active i output stopped
    simp only [opt.facts.check_term_facts_loop1.body] at stopped
    obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ⟨rfl, rfl⟩

private theorem edge_marks {fi : Usize} {f : ssa.SsaFunction} {t : ssa.SsaTerm}
    {defs : Slice opt.cfg.DefSite} {vals : Slice witness.ValFact}
    {before after : opt.facts.Marks} {flag : Bool} (valid : Valid before) (fits : Fits fi)
    (ran : opt.facts.check_edges f fi t defs vals before = ok (flag, after)) :
    Flow before after ∧ Reports (UScalar.cast .U32 fi) false after flag := by
  unfold opt.facts.check_edges at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  unfold opt.facts.check_edges_loop at ran
  refine reports_loop (fi := fi) Prod.snd Prod.fst _ valid ?_ ?_ ran
  · intro m active i n activeNext next valid advanced
    simp only [opt.facts.check_edges_loop.body] at advanced
    split at advanced
    · obtain ⟨⟨_, _⟩, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, checked, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      split at checked
      · simp only [lift, bind_ok] at checked
        obtain ⟨_, _, checked⟩ := (bind_eq_ok _ _ _).mp checked
        exact mark_when_false valid fits checked
      · cases Result.ok_injective checked
        exact ⟨Flow.same valid, fun set => .inl set⟩
    · cases Result.ok_injective advanced
  · intro m active i output stopped
    simp only [opt.facts.check_edges_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ⟨rfl, rfl⟩

private theorem instr_def_marks {fi : Usize} {accepted : opt.util.BitSet}
    {vals out : alloc.vec.Vec witness.ValFact} {ds : alloc.vec.Vec ssa.ValId}
    {before after : opt.facts.Marks} {flag : Bool} (valid : Valid before) (fits : Fits fi)
    (ran : opt.facts.check_instr_facts_loop fi accepted before vals false out ds 0#usize =
      ok (after, flag)) :
    Flow before after ∧ Reports (UScalar.cast .U32 fi) false after flag := by
  unfold opt.facts.check_instr_facts_loop at ran
  refine reports_loop (fi := fi) Prod.fst Prod.snd _ valid ?_ ?_ ran
  · intro m active i n activeNext next valid advanced
    simp only [opt.facts.check_instr_facts_loop.body] at advanced
    split at advanced
    · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, checked, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      split at checked
      · cases Result.ok_injective checked
        exact ⟨Flow.same valid, fun set => .inl set⟩
      · obtain ⟨_, _, checked⟩ := (bind_eq_ok _ _ _).mp checked
        split at checked
        · obtain ⟨_, recorded, checked⟩ := (bind_eq_ok _ _ _).mp checked
          cases Result.ok_injective checked
          obtain ⟨grew, present⟩ := record valid fits recorded
          exact ⟨grew, fun _ => .inr present⟩
        · cases Result.ok_injective checked
          exact ⟨Flow.same valid, fun set => .inl set⟩
    · cases Result.ok_injective advanced
  · intro m active i output stopped
    simp only [opt.facts.check_instr_facts_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ⟨rfl, rfl⟩

private def ActiveMark (p : ssa.SsaProgram) (facts : opt.facts.Facts) (marks : opt.facts.Marks)
    (related : U32 → Prop) : Prop :=
  ∃ id ∈ marks.list.val, id.val < p.functions.val.length ∧
    bmem facts.accepted id.val = true ∧ related id

private theorem ActiveMark.keep {p facts a b related nextRelated}
    (marked : ActiveMark p facts a related) (flow : Flow a b)
    (relate : ∀ id, related id → nextRelated id) : ActiveMark p facts b nextRelated := by
  obtain ⟨id, found, inside, accepted, link⟩ := marked
  exact ⟨id, flow.keep id found, inside, accepted, relate id link⟩

private def Flags (p : ssa.SsaProgram) (facts : opt.facts.Facts) (fi : Usize)
    (marks : opt.facts.Marks) (related : U32 → Prop) (flag : Bool) : Prop :=
  flag = true → UScalar.cast .U32 fi ∈ marks.list.val ∨ ActiveMark p facts marks related

private theorem Flags.keep {p facts fi a b related nextRelated flag}
    (flagged : Flags p facts fi a related flag) (flow : Flow a b)
    (relate : ∀ id, related id → nextRelated id) : Flags p facts fi b nextRelated flag := by
  intro set
  exact (flagged set).imp (flow.keep _) (fun marked => marked.keep flow relate)

private def InstrCalls (ins : ssa.SsaInstr) (id : U32) : Prop :=
  ∃ dsts args exc, ins = .CallDirect dsts id args exc

private def TailCalls (t : ssa.SsaTerm) (id : U32) : Prop :=
  ∃ args, t = .TailCallDirect id args

private def SafeArgs (p : ssa.SsaProgram) (facts : opt.facts.Facts)
    (vals : List witness.ValFact) (callee : U32) (args : alloc.vec.Vec ssa.ValId) : Prop :=
  callee.val < p.functions.val.length → bmem facts.accepted callee.val = true →
    ParamsOK p callee.val args.val vals facts

private theorem arg_passes {p facts vals args} {callee : U32}
    (ran : opt.facts.params_ok p (UScalar.cast .Usize callee) (alloc.vec.Vec.deref args)
      (alloc.vec.Vec.deref vals) facts = ok true) :
    ParamsOK p callee.val args.val vals.val facts := by
  simpa only [cast_usize, FactsCheckProofs.deref_val] using params_ok_true _ _ _ _ _ ran

private theorem arg_marked {m n callee}
    (valid : Valid m) (ran : opt.facts.Marks.mark m (UScalar.cast .Usize callee) = ok n) :
    Flow m n ∧ callee ∈ n.list.val := by
  have fits : Fits (UScalar.cast .Usize callee) := by
    change (UScalar.cast .U32 (UScalar.cast .Usize callee)).val = _
    rw [cast_roundtrip, cast_usize]
  simpa only [cast_roundtrip] using record valid fits ran

private theorem instr_marks {p : ssa.SsaProgram} {fi : Usize} {ins : ssa.SsaInstr}
    {facts : opt.facts.Facts} {before after : opt.facts.Marks} {flag : Bool}
    (valid : Valid before) (fits : Fits fi)
    (ran : opt.facts.check_instr_facts p fi ins facts before = ok (flag, after)) :
    Flow before after ∧ Flags p facts fi after (InstrCalls ins) flag ∧
      (ActiveMark p facts after (InstrCalls ins) ∨
        ∀ dsts id args exc, ins = .CallDirect dsts id args exc →
          SafeArgs p facts (valsOf facts fi.val) id args) := by
  unfold opt.facts.check_instr_facts at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨vals, read, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨marks, flagged⟩, scanned, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨kept, report⟩ := instr_def_marks valid fits scanned
  have valsRead : vals.val = valsOf facts fi.val := by
    have ⟨inside, atIndex⟩ := vidx_ok _ _ _ read
    simp [valsOf, List.getElem?_eq_getElem inside, atIndex]
  cases ins <;> dsimp at ran
  all_goals try solve
    | cases Result.ok_injective ran
      exact ⟨kept, fun set => .inl ((report set).resolve_left (by decide)),
        .inr (by intro _ _ _ _ impossible; cases impossible)⟩
  case CallDirect =>
    simp only [lift, bind_ok, contains_eq] at ran
    split at ran
    · rename_i inProgram
      split at ran
      · rename_i accepted
        obtain ⟨_, params, ran⟩ := (bind_eq_ok _ _ _).mp ran
        split at ran
        · rename_i passes
          cases Result.ok_injective ran
          refine ⟨kept, fun set => .inl ((report set).resolve_left (by decide)), .inr ?_⟩
          intro _ _ _ _ call _ _
          cases call
          rw [← valsRead]
          exact arg_passes (passes ▸ params)
        · obtain ⟨_, setMark, ran⟩ := (bind_eq_ok _ _ _).mp ran
          cases Result.ok_injective ran
          obtain ⟨grew, present⟩ := arg_marked kept.valid setMark
          refine ⟨kept.trans grew, fun _ => .inr ?_, .inl ?_⟩ <;>
            exact ⟨_, present, by simpa using inProgram, by simpa using accepted, _, _, _, rfl⟩
      · rename_i rejected
        cases Result.ok_injective ran
        refine ⟨kept, fun set => .inl ((report set).resolve_left (by decide)), .inr ?_⟩
        intro _ _ _ _ call _ claims
        cases call
        exact False.elim (rejected (by simpa using claims))
    · rename_i outside
      cases Result.ok_injective ran
      refine ⟨kept, fun set => .inl ((report set).resolve_left (by decide)), .inr ?_⟩
      intro _ _ _ _ call inside _
      cases call
      exact False.elim (outside (by simpa using inside))

private theorem term_marks {p : ssa.SsaProgram} {fi : Usize} {term : ssa.SsaTerm}
    {facts : opt.facts.Facts} {before after : opt.facts.Marks} {flag : Bool}
    (valid : Valid before) (fits : Fits fi)
    (ran : opt.facts.check_term_facts p fi term facts before = ok (flag, after)) :
    Flow before after ∧ Flags p facts fi after (TailCalls term) flag ∧
      (ActiveMark p facts after (TailCalls term) ∨
        ∀ id args, term = .TailCallDirect id args →
          SafeArgs p facts (valsOf facts fi.val) id args) := by
  unfold opt.facts.check_term_facts at ran
  obtain ⟨vals, read, ran⟩ := (bind_eq_ok _ _ _).mp ran
  have valsRead : vals.val = valsOf facts fi.val := by
    have ⟨inside, atIndex⟩ := vidx_ok _ _ _ read
    simp [valsOf, List.getElem?_eq_getElem inside, atIndex]
  cases term <;> dsimp at ran
  all_goals try solve
    | cases Result.ok_injective ran
      exact ⟨Flow.same valid, (fun yes => Bool.noConfusion yes), .inr (by intro _ _ impossible; cases impossible)⟩
  case Return vs =>
    obtain ⟨flow, report⟩ := ret_marks valid fits ran
    exact ⟨flow, fun set => .inl ((report set).resolve_left (by decide)),
      .inr (by intro _ _ impossible; cases impossible)⟩
  case TailCallDirect =>
    rename_i callee args _beforeProjection
    simp only [lift, bind_ok, contains_eq] at ran
    split at ran
    · rename_i inProgram
      obtain ⟨⟨marks, flagged⟩, checked, ran⟩ := (bind_eq_ok _ _ _).mp ran
      have ⟨kept, state⟩ :
          Flow before marks ∧ ((flagged = true ∧ ActiveMark p facts marks (TailCalls (.TailCallDirect callee args))) ∨
            (flagged = false ∧ SafeArgs p facts (valsOf facts fi.val) callee args)) := by
        split at checked
        · rename_i accepted
          obtain ⟨_, params, checked⟩ := (bind_eq_ok _ _ _).mp checked
          split at checked
          · rename_i passes
            cases Result.ok_injective checked
            refine ⟨Flow.same valid, .inr ⟨rfl, fun _ _ => ?_⟩⟩
            rw [← valsRead]
            exact arg_passes (passes ▸ params)
          · obtain ⟨_, setMark, checked⟩ := (bind_eq_ok _ _ _).mp checked
            cases Result.ok_injective checked
            obtain ⟨grew, present⟩ := arg_marked valid setMark
            exact ⟨grew, .inl ⟨rfl, callee, present, by simpa using inProgram,
              by simpa using accepted, args, rfl⟩⟩
        · rename_i rejected
          cases Result.ok_injective checked
          exact ⟨Flow.same valid, .inr ⟨rfl, fun _ accepted =>
            False.elim (rejected (by simpa using accepted))⟩⟩
      obtain ⟨last, report⟩ := tail_marks kept.valid fits ran
      refine ⟨kept.trans last, ?_, ?_⟩
      · intro flaggedNow
        rcases report flaggedNow with first | self
        · exact .inr ((state.resolve_right (fun no => Bool.noConfusion (first.symm.trans no.1))).2.keep last
            (fun _ call => call))
        · exact .inl self
      · rcases state with ⟨_, marked⟩ | ⟨_, passes⟩
        · exact .inl (marked.keep last (fun _ call => call))
        · refine .inr (fun _ _ call => ?_)
          cases call
          exact passes
    · rename_i outside
      cases Result.ok_injective ran
      refine ⟨Flow.same valid, (fun yes => Bool.noConfusion yes), .inr (fun _ _ call inside _ => ?_)⟩
      cases call
      exact False.elim (outside (by simpa using inside))
  all_goals
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    split at ran
    · cases Result.ok_injective ran
      exact ⟨Flow.same valid, (fun yes => Bool.noConfusion yes), .inr (by intro _ _ impossible; cases impossible)⟩
    · obtain ⟨_, setMark, ran⟩ := (bind_eq_ok _ _ _).mp ran
      cases Result.ok_injective ran
      obtain ⟨flow, reported⟩ := record valid fits setMark
      exact ⟨flow, fun _ => .inl reported, .inr (by intro _ _ impossible; cases impossible)⟩


private def SafeInstructions (p : ssa.SsaProgram) (facts : opt.facts.Facts) (fi : Usize)
    (blk : ssa.SsaBlock) (cursor : Nat) : Prop :=
  ∀ i (inside : i < blk.instrs.val.length), i < cursor →
    ∀ dsts id args exc, blk.instrs.val[i] = .CallDirect dsts id args exc →
      SafeArgs p facts (valsOf facts fi.val) id args

private theorem direct_instruction {blk : ssa.SsaBlock} {id : U32} {i : Nat}
    (inside : i < blk.instrs.val.length) (call : InstrCalls blk.instrs.val[i] id) :
    DirectCallee blk id := by
  obtain ⟨dsts, args, exc, site⟩ := call
  exact .inl ⟨i, inside, dsts, args, exc, site⟩

private theorem scan_instructions {p : ssa.SsaProgram} {fi : Usize} {blk : ssa.SsaBlock}
    {facts : opt.facts.Facts} {before after : opt.facts.Marks} {flag : Bool} {term : ssa.SsaTerm}
    (valid : Valid before) (fits : Fits fi)
    (ran : opt.facts.check_block_facts_loop p.atom_table p.functions p.exports p.literals p.on_load
      p.records fi blk facts.vals facts.rets facts.exec facts.accepted before false 0#usize =
        ok (term, after, flag)) :
    term = blk.term ∧ Flow before after ∧ Flags p facts fi after (DirectCallee blk) flag ∧
      (ActiveMark p facts after (DirectCallee blk) ∨
        SafeInstructions p facts fi blk blk.instrs.val.length) := by
  unfold opt.facts.check_block_facts_loop at ran
  refine loop_partial _
    (fun state : opt.facts.Marks × Bool × Usize =>
      Flow before state.1 ∧ Flags p facts fi state.1 (DirectCallee blk) state.2.1 ∧
        (ActiveMark p facts state.1 (DirectCallee blk) ∨ SafeInstructions p facts fi blk state.2.2.val))
    (fun result => result.1 = blk.term ∧ Flow before result.2.1 ∧
      Flags p facts fi result.2.1 (DirectCallee blk) result.2.2 ∧
        (ActiveMark p facts result.2.1 (DirectCallee blk) ∨
          SafeInstructions p facts fi blk blk.instrs.val.length))
    ?_ _ ⟨Flow.same valid, fun no => Bool.noConfusion no, .inr (by
      intro i inside visited
      simp at visited)⟩ _ ran
  rintro ⟨m, marked, cursor⟩ ⟨chain, reports, qualified⟩
  change ActiveMark p facts m (DirectCallee blk) ∨ SafeInstructions p facts fi blk cursor.val at qualified
  constructor
  · intro output stopped
    simp only [opt.facts.check_block_facts_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i outside
      cases Result.ok_injective stopped
      have done : blk.instrs.val.length ≤ cursor.val := by simpa using outside
      refine ⟨rfl, chain, reports, qualified.imp_right (fun prior i inside _ => ?_)⟩
      exact prior i inside (by omega)
  · rintro ⟨n, markedNext, next⟩ advanced
    simp only [opt.facts.check_block_facts_loop.body] at advanced
    split at advanced
    · obtain ⟨ins, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨flag, marks⟩, ranInstr, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨reported, flagRun, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ read
      obtain ⟨flow, saw, now⟩ := instr_marks chain.valid fits ranInstr
      have relates : ∀ id, InstrCalls ins id → DirectCallee blk id := fun _ call =>
        direct_instruction inside (atIndex ▸ call)
      have newCursor := add1_ok _ _ moved
      refine ⟨chain.trans flow, ?_, ?_⟩
      · change Flags p facts fi n (DirectCallee blk) markedNext
        intro active
        cases flag
        · cases Result.ok_injective flagRun
          exact reports.keep flow (fun _ call => call) active
        · exact (saw.keep (Flow.same flow.valid) relates) rfl
      · rcases now with fault | safe
        · exact .inl (fault.keep (Flow.same flow.valid) relates)
        · refine qualified.imp (fun fault => fault.keep flow (fun _ call => call)) (fun prior => ?_)
          intro i inBlock visited d id args exc call
          change i < next.val at visited
          by_cases here : i = cursor.val
          · subst i
            exact safe d id args exc (atIndex.trans call)
          · exact prior i inBlock (by omega) d id args exc call
    · cases Result.ok_injective advanced

private theorem block_marks {p : ssa.SsaProgram} {fi : Usize} {blk : ssa.SsaBlock}
    {defs : Slice opt.cfg.DefSite} {facts : opt.facts.Facts}
    {before after : opt.facts.Marks} {flag : Bool} (valid : Valid before) (fits : Fits fi)
    (ran : opt.facts.check_block_facts p fi blk defs facts before = ok (flag, after)) :
    Flow before after ∧ Flags p facts fi after (DirectCallee blk) flag ∧
      (ActiveMark p facts after (DirectCallee blk) ∨ CallsOK p fi.val blk facts) := by
  unfold opt.facts.check_block_facts at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, instructionMarks, _⟩, scanned, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨rfl, instructions, report, calls⟩ := scan_instructions valid fits scanned
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨nextMarks, marked⟩, edges, ran⟩ := (bind_eq_ok _ _ _).mp ran
  have ⟨edgeFlow, edgeReport⟩ : Flow instructionMarks nextMarks ∧ Flags p facts fi nextMarks (DirectCallee blk) marked := by
    split at edges
    · obtain ⟨⟨_, _⟩, scanned, edges⟩ := (bind_eq_ok _ _ _).mp edges
      obtain ⟨_, done, edges⟩ := (bind_eq_ok _ _ _).mp edges
      cases Result.ok_injective edges
      obtain ⟨kept, edgeFlags⟩ := edge_marks instructions.valid fits scanned
      refine ⟨kept, fun set => ?_⟩
      split at done
      · rename_i flagged
        exact .inl ((edgeFlags flagged).resolve_left (by decide))
      · cases Result.ok_injective done
        exact report.keep kept (fun _ call => call) set
    · cases Result.ok_injective edges
      exact ⟨Flow.same instructions.valid, report⟩
  obtain ⟨⟨termFlag, finalMarks⟩, tailChecked, ran⟩ := (bind_eq_ok _ _ _).mp ran
  have resultMarks : finalMarks = after := by
    cases termFlag <;> exact congrArg Prod.snd (Result.ok_injective ran)
  obtain ⟨tailFlow, tailReport, tailCalls⟩ := term_marks edgeFlow.valid fits tailChecked
  subst after
  have whole := edgeFlow.trans tailFlow
  refine ⟨instructions.trans whole, ?_, ?_⟩
  · intro set
    cases termFlag
    · have same := congrArg Prod.fst (Result.ok_injective ran)
      exact edgeReport.keep tailFlow (fun _ call => call) (same.trans set)
    · exact tailReport.keep (Flow.same tailFlow.valid) (fun _ call => .inr call) rfl
  · rcases calls with instrMark | instrSafe
    · exact .inl (instrMark.keep whole (fun _ call => call))
    · rcases tailCalls with tailMark | tailSafe
      · exact .inl (tailMark.keep (Flow.same tailFlow.valid) (fun _ call => .inr call))
      · exact .inr ⟨fun i inside => instrSafe i inside inside, tailSafe⟩


private def FunctionCallee (f : ssa.SsaFunction) (id : U32) : Prop :=
  ∃ b, ∃ inside : b < f.blocks.val.length, DirectCallee f.blocks.val[b] id

private def SafeBlocks (p : ssa.SsaProgram) (facts : opt.facts.Facts) (fi : Usize)
    (f : ssa.SsaFunction) (cursor : Nat) : Prop :=
  ∀ b (inside : b < f.blocks.val.length), b < cursor →
    Exec facts fi.val b → CallsOK p fi.val f.blocks.val[b] facts

private theorem block_at_marks {p : ssa.SsaProgram} {fi i : Usize}
    {f : ssa.SsaFunction} {inside : i.val < f.blocks.val.length}
    {defs : Slice opt.cfg.DefSite} {facts : opt.facts.Facts}
    {before after : opt.facts.Marks} {flag : Bool} (valid : Valid before) (fits : Fits fi)
    (selected : p.functions.val[fi.val]? = some f)
    (ran : opt.facts.check_block_at p fi i defs facts before = ok (flag, after)) :
    Flow before after ∧ Flags p facts fi after (FunctionCallee f) flag ∧
      (ActiveMark p facts after (FunctionCallee f) ∨
        (Exec facts fi.val i.val → CallsOK p fi.val f.blocks.val[i.val] facts)) := by
  unfold opt.facts.check_block_at at ran
  obtain ⟨bits, readBits, ran⟩ := (bind_eq_ok _ _ _).mp ran
  simp only [contains_eq, bind_ok] at ran
  split at ran
  · obtain ⟨fn, readFn, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨inProgram, fnAt⟩ := vidx_ok _ _ _ readFn
    rw [List.getElem?_eq_getElem inProgram, ← fnAt] at selected
    cases Option.some.inj selected
    obtain ⟨block, readBlock, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, blockAt⟩ := vidx_ok _ _ _ readBlock
    obtain ⟨flow, flagged, checked⟩ := block_marks valid fits ran
    have relate : ∀ c, DirectCallee block c → FunctionCallee f c :=
      fun _ call => ⟨i.val, inside, blockAt ▸ call⟩
    exact ⟨flow, flagged.keep (Flow.same flow.valid) relate,
      checked.imp (fun mark => mark.keep (Flow.same flow.valid) relate) (fun ok _ => blockAt ▸ ok)⟩
  · rename_i dead
    cases Result.ok_injective ran
    refine ⟨Flow.same valid, fun no => Bool.noConfusion no, .inr ?_⟩
    intro exec
    obtain ⟨actual, actualAt, active⟩ := exec
    obtain ⟨row, atRow⟩ := vidx_ok _ _ _ readBits
    rw [List.getElem?_eq_getElem row, ← atRow] at actualAt
    cases Option.some.inj actualAt
    exact False.elim (dead active)

private theorem scan_blocks {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    {defs : Slice opt.cfg.DefSite} {facts : opt.facts.Facts}
    {before after : opt.facts.Marks} {flag : Bool} (valid : Valid before) (fits : Fits fi)
    (found : p.functions.val[fi.val]? = some f)
    (ran : opt.facts.check_function_loop p.atom_table p.functions p.exports p.literals p.on_load p.records
      fi defs facts.vals facts.rets facts.exec facts.accepted before (alloc.vec.Vec.len f.blocks)
      false 0#usize = ok (flag, after)) :
    Flow before after ∧ Flags p facts fi after (FunctionCallee f) flag ∧
      (ActiveMark p facts after (FunctionCallee f) ∨ SafeBlocks p facts fi f f.blocks.val.length) := by
  unfold opt.facts.check_function_loop at ran
  refine loop_partial _
    (fun state : opt.facts.Marks × Bool × Usize =>
      Flow before state.1 ∧ Flags p facts fi state.1 (FunctionCallee f) state.2.1 ∧
        (ActiveMark p facts state.1 (FunctionCallee f) ∨ SafeBlocks p facts fi f state.2.2.val))
    (fun result : Bool × opt.facts.Marks =>
      Flow before result.2 ∧ Flags p facts fi result.2 (FunctionCallee f) result.1 ∧
        (ActiveMark p facts result.2 (FunctionCallee f) ∨ SafeBlocks p facts fi f f.blocks.val.length))
    ?_ _ ⟨Flow.same valid, fun no => Bool.noConfusion no, .inr (by
      intro b inside visited
      simp at visited)⟩ _ ran
  rintro ⟨m, marked, cursor⟩ ⟨chain, reports, qualified⟩
  change ActiveMark p facts m (FunctionCallee f) ∨ SafeBlocks p facts fi f cursor.val at qualified
  constructor
  · intro output stopped
    simp only [opt.facts.check_function_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i outside
      cases Result.ok_injective stopped
      have done : f.blocks.val.length ≤ cursor.val := by simpa using outside
      refine ⟨chain, reports, qualified.imp_right (fun prior b inside _ => ?_)⟩
      exact prior b inside (by omega)
  · rintro ⟨n, markedNext, next⟩ advanced
    simp only [opt.facts.check_function_loop.body] at advanced
    split at advanced
    · rename_i inFunction
      obtain ⟨⟨flag, _⟩, ranBlock, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, flagRun, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      have inside : cursor.val < f.blocks.val.length := by simpa using inFunction
      obtain ⟨flow, saw, now⟩ := block_at_marks (inside := inside) chain.valid fits found ranBlock
      have newCursor := add1_ok _ _ moved
      refine ⟨chain.trans flow, ?_, ?_⟩
      · change Flags p facts fi n (FunctionCallee f) markedNext
        intro active
        cases flag
        · cases Result.ok_injective flagRun
          exact reports.keep flow (fun _ call => call) active
        · exact saw rfl
      · rcases now with fault | safe
        · exact .inl fault
        · refine qualified.imp (fun fault => fault.keep flow (fun _ call => call)) (fun prior => ?_)
          intro b inBlock visited exec
          change b < next.val at visited
          by_cases here : b = cursor.val
          · subst b
            exact safe exec
          · exact prior b inBlock (by omega) exec
    · cases Result.ok_injective advanced

private theorem lift_callee_mark {p : ssa.SsaProgram} {id : U32} {f : ssa.SsaFunction}
    {facts : opt.facts.Facts} {info : opt.facts.CallInfo} {m : opt.facts.Marks}
    (covers : FactRun.Covers p info) (found : p.functions.val[id.val]? = some f)
    (marked : ActiveMark p facts m (FunctionCallee f)) :
    ∃ target ∈ m.list.val, bmem facts.accepted target.val = true ∧ FactFreshness.Affects info.callers target id := by
  obtain ⟨target, listed, bounded, active, b, inside, call⟩ := marked
  exact ⟨target, listed, active, .inr (covers found bounded inside call)⟩

/-- A real local check either certifies every executable block or produces a
mark on an accepted witness that invalidates the current check. Self marks on
a rejected function do not invalidate its independent call argument checks. -/
theorem certificates {p : ssa.SsaProgram} {info : opt.facts.CallInfo}
    (covers : FactRun.Covers p info) : FactRun.Certificates p info := by
  intro facts id defs before after flag valid ran
  let fi := UScalar.cast .Usize id
  change opt.facts.check_function p fi defs facts before = ok (flag, after) at ran
  have actual := ran
  have fits : Fits fi := by
    change (UScalar.cast .U32 (UScalar.cast .Usize id)).val = _
    rw [cast_roundtrip, cast_usize]
  unfold opt.facts.check_function at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  split at ran
  · obtain ⟨f, functionRead, scanned⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨inside, value⟩ := vidx_ok _ _ _ functionRead
    have found : p.functions.val[fi.val]? = some f := List.getElem?_eq_some_iff.mpr ⟨inside, value.symm⟩
    have foundId : p.functions.val[id.val]? = some f := by simpa only [fi, cast_usize] using found
    obtain ⟨flow, reported, checks⟩ := scan_blocks valid fits found scanned
    refine ⟨flow.valid, ?_⟩
    rcases checks with marked | safe
    · exact .inr (lift_callee_mark covers foundId marked)
    · by_cases accepted : bmem facts.accepted id.val = true
      · cases flag
        · exact .inl (FactValidation.unmarked_sound actual)
        · rcases reported rfl with self | call
          · exact .inr ⟨id, by simpa only [fi, cast_roundtrip] using self, accepted, .inl rfl⟩
          · exact .inr (lift_callee_mark covers foundId call)
      · refine .inl ⟨f, found, fun b inside exec => ⟨safe b inside inside exec, fun active => ?_⟩⟩
        exact False.elim (accepted (by simpa only [fi, cast_usize] using active))
  · cases Result.ok_injective ran
    exact ⟨valid, .inl (FactValidation.unmarked_sound actual)⟩

end BeamcProofs.Opt.Extracted.FactCheckMarks

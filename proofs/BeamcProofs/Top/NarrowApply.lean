/-
`F0NoApply` (E1, C3 ruling 12-12): a lifted program the narrow certified build keeps
(`Narrow.KeptProgram`: no `CallApply`, no `TailCallApply`) translates to a linked program
(`LiftSsaExt.program`) with no `callApply` row, plain or caught (`LiftMixed.ApplyFetch`).

The translation is inverted level by level: a `callApply` row is the translation of a
`CallApply` instruction (`CoreToFullSsa.instr`, or `LiftSsaExt.instr` with an exception edge,
`caughtCall`) or of a `TailCallApply` terminator (`CoreToFullSsa.term`), of a block of a function
of the program.
-/
import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.Narrow
import BeamcProofs.Sim.BeamToSsa.LiftMixed
import BeamcProofs.Opt.Extracted.CoreToFullSsaModuleLayout

namespace BeamcProofs.Top.Narrow

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open private directCall operation arith divide smallValue valueType from BeamcProofs.Opt.Extracted.CoreToFullSsa
open private primitiveBlock block moduleCode extendedProgram from BeamcProofs.Sim.BeamToSsa.LiftSsaExt

/-! ### Instructions and terminators -/

-- Case analysis over every `SsaInstr` constructor; times out at the default 200000
-- heartbeats (measured on g4dev, NarrowApply.lean:48), so the bound stays.
set_option maxHeartbeats 3000000 in
/-- A `callApply` control row translates a `CallApply` instruction. -/
theorem instr_callApply {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat}
    {entry : List BeamcCore.Opt.ssa.ValId} {i : BeamcCore.Opt.ssa.SsaInstr}
    {link : CoreToFullSsa.Link} {mo fo : FullSsa.Operand} {args : List FullSsa.Operand}
    {mode : CallMode}
    (h : CoreToFullSsa.instr f base entry i link = some (.control (.callApply mo fo args mode))) :
    ∃ d m n a e, i = .CallApply d m n a e := by
  cases i
  case CallApply d m n a e => exact ⟨d, m, n, a, e, rfl⟩
  all_goals exfalso
  all_goals
    first
      | (simp [CoreToFullSsa.instr, directCall, operation, arith, divide, smallValue, Option.bind_eq_some_iff] at h; done)
      | (unfold CoreToFullSsa.instr at h
         repeat' (split at h)
         all_goals
           try simp only [directCall, operation, arith, divide, smallValue,
             Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
             Option.pure_def, Option.some.injEq] at h
           repeat' (first | (obtain ⟨_, _, h⟩ := h) | (obtain ⟨_, h⟩ := h))
           repeat' (split at h)
           all_goals (try simp_all [operation, Option.bind_eq_some_iff])
         all_goals
           first
             | (simp [Option.bind_eq_some_iff] at h; done)
             | (simp_all [Option.bind_eq_some_iff]; done)
             | contradiction
             | (rename_i hh
                obtain ⟨_, _, _, _, _, hm⟩ := hh
                repeat' (split at hm)
                all_goals simp_all [Option.bind_eq_some_iff])
             | skip)

/-- A `callApply` terminator translates a `TailCallApply`. -/
theorem term_callApply {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat}
    {entry : List BeamcCore.Opt.ssa.ValId} {local' : BeamcCore.Opt.ssa.FuncId → Option Nat}
    {t : BeamcCore.Opt.ssa.SsaTerm} {link : CoreToFullSsa.Link} {mo fo : FullSsa.Operand}
    {args : List FullSsa.Operand} {mode : CallMode}
    (h : CoreToFullSsa.term f base entry local' t link = some (.callApply mo fo args mode)) :
    ∃ m n a, t = .TailCallApply m n a := by
  cases t
  case TailCallApply m n a => exact ⟨m, n, a, rfl⟩
  all_goals
    exfalso
    unfold CoreToFullSsa.term at h
    repeat (first
      | (split at h <;> try simp_all)
      | simp_all [directCall, Option.bind_eq_some_iff, Option.map_eq_some_iff])


/-! ### Blocks, functions, modules -/

private theorem mapM_mem {α β : Type} {g : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM g = some ys) : ∀ y ∈ ys, ∃ x ∈ xs, g x = some y := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | cons x xs ih =>
    simp only [List.mapM_cons] at h
    cases hx : g x with
    | none => simp [hx] at h
    | some y0 =>
      cases hxs : List.mapM g xs with
      | none => simp [hx, hxs] at h
      | some ys' =>
        simp only [hx, hxs, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
          Option.some.injEq] at h
        subst h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨x, List.mem_cons_self, hx⟩
        · obtain ⟨x', hx', hg⟩ := ih hxs y hy
          exact ⟨x', List.mem_cons_of_mem _ hx', hg⟩

private theorem lookup_mem {β : Type} {l : List (Nat × β)} {m : Nat} {v : β}
    (h : l.lookup m = some v) : (m, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    obtain ⟨k, w⟩ := hd
    by_cases e : m = k
    · subst e
      simp [List.lookup] at h
      subst h
      simp
    · have ne : (m == k) = false := by simpa using e
      simp only [List.lookup, ne] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem foldl_append_mem {α : Type} {x : α} :
    ∀ (l : List (Array α)) (acc : Array α), x ∈ l.foldl (· ++ ·) acc →
      x ∈ acc ∨ ∃ r ∈ l, x ∈ r
  | [], acc, h => .inl (by simpa using h)
  | r :: rest, acc, h => by
    rcases foldl_append_mem rest (acc ++ r) (by simpa using h) with inAcc | ⟨r', mem, inR⟩
    · rcases Array.mem_append.mp inAcc with a | b
      · exact .inl a
      · exact .inr ⟨r, List.mem_cons_self, b⟩
    · exact .inr ⟨r', List.mem_cons_of_mem _ mem, inR⟩

private theorem layout_member {p : BeamcCore.Opt.ssa.SsaProgram} {m : Nat}
    {g : BeamcCore.Opt.ssa.SsaFunction} {b : Nat}
    (located : (g, b) ∈ CoreToFullSsa.Internal.moduleLayout p m) : g ∈ p.functions.val := by
  change (g, b) ∈ CoreToFullSsa.Internal.placeFunctions
    (p.functions.val.filter (fun f => f.mod_atom.val == m)) 0 at located
  exact (List.mem_filter.mp (CoreToFullSsa.placeFunctions_fst_mem located)).1

/-- A row of the reference translation comes from an instruction or the terminator of a block
of a function of the program. -/
theorem reference_row {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    {code : FullSsa.Program} (built : CoreToFullSsa.program core external = some code)
    {m pc : Nat} {row : FullSsa.Block} (h : (code.blocks m)[pc]? = some row) :
    ∃ f ∈ core.functions.val, ∃ base link, ∃ b ∈ f.blocks.val, ∃ entry,
      (∃ i ∈ b.instrs.val, CoreToFullSsa.instr f base entry i link = some row) ∨
      (∃ t, CoreToFullSsa.term f base entry (fun _ => none) b.term link = some t ∧
        row = .control t) := by
  unfold CoreToFullSsa.program at built
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at built
  obtain ⟨rows, hrows, rfl⟩ := built
  simp only at h
  have inArr : row ∈ ((rows.lookup m).getD #[]) := Array.mem_of_getElem? h
  cases hl : rows.lookup m with
  | none => rw [hl] at inArr; simp at inArr
  | some arr =>
    rw [hl] at inArr
    obtain ⟨x, _, hx⟩ := mapM_mem hrows _ (lookup_mem hl)
    unfold CoreToFullSsa.Internal.moduleCode at hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨members, hmembers, -, rfl⟩ := hx
    rcases foldl_append_mem members #[] inArr with empty | ⟨fun_rows, memRows, inRows⟩
    · simp at empty
    obtain ⟨⟨f, base⟩, located, hf⟩ := mapM_mem hmembers _ memRows
    refine ⟨f, layout_member located, base, CoreToFullSsa.programLink core, ?_⟩
    unfold CoreToFullSsa.function at hf
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hf
    obtain ⟨entry, -, blocks, hblocks, rfl⟩ := hf
    have : row ∈ blocks.flatten := by simpa using inRows
    obtain ⟨bl, blMem, inBl⟩ := List.mem_flatten.mp this
    obtain ⟨b, bMem, hb⟩ := mapM_mem hblocks _ blMem
    refine ⟨b, bMem, entry.params.val, ?_⟩
    unfold CoreToFullSsa.block at hb
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hb
    obtain ⟨body, hbody, last, hlast, rfl⟩ := hb
    rcases List.mem_append.mp inBl with inBody | inTail
    · obtain ⟨i, iMem, hi⟩ := mapM_mem hbody _ inBody
      exact .inl ⟨i, iMem, hi⟩
    · simp only [List.mem_singleton] at inTail
      exact .inr ⟨last, hlast, inTail⟩

/-- **No `callApply` row in the reference translation of a kept program.** -/
theorem reference_no_apply {core : BeamcCore.Opt.ssa.SsaProgram} (kept : KeptProgram core)
    {external : Exports} {code : FullSsa.Program}
    (built : CoreToFullSsa.program core external = some code) {m pc : Nat}
    {mo fo : FullSsa.Operand} {args : List FullSsa.Operand} {mode : CallMode} :
    (code.blocks m)[pc]? ≠ some (.control (.callApply mo fo args mode)) := by
  intro h
  obtain ⟨f, fMem, base, link, b, bMem, entry, origin⟩ := reference_row built h
  have kb := kept f fMem b bMem
  rcases origin with ⟨i, iMem, hi⟩ | ⟨t, ht, e⟩
  · obtain ⟨d, mm, n, a, ex, rfl⟩ := instr_callApply hi
    exact kept_not_apply (kb.2.1 _ iMem) d mm n a ex rfl
  · cases e
    obtain ⟨mm, n, a, et⟩ := term_callApply ht
    exact kb.1 mm n a et


/-! ### The extended translation -/

private theorem callEdge_apply {i o : BeamcCore.Opt.ssa.SsaInstr} {edge : BeamcCore.Opt.ssa.BlockId}
    (h : CoreToFullSsa.callEdge i = some (o, edge)) (ho : ∃ d m n a e, o = .CallApply d m n a e) :
    ∃ d m n a e, i = .CallApply d m n a e := by
  obtain ⟨d, m, n, a, e, rfl⟩ := ho
  cases i <;> simp [CoreToFullSsa.callEdge] at h
  all_goals first
    | exact ⟨_, _, _, _, _, rfl⟩
    | (split at h <;> simp_all)

private theorem primitiveBlock_not_ref {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat}
    {op : LiftSsaExt.Primitive} {args : List FullSsa.Operand} {writes : List Nat}
    {raw : Option BeamcCore.Opt.ssa.BlockId} {lowered : Option Nat} {c : FullSsa.Term} :
    primitiveBlock f base op args writes raw lowered ≠ .reference (.control c) := by
  unfold primitiveBlock
  split <;> (try split) <;> simp

private theorem primitiveBlock_not_caught {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat}
    {op : LiftSsaExt.Primitive} {args : List FullSsa.Operand} {writes : List Nat}
    {raw : Option BeamcCore.Opt.ssa.BlockId} {lowered : Option Nat} {c : FullSsa.Term}
    {e : LiftSsaExt.ExceptionTarget} :
    primitiveBlock f base op args writes raw lowered ≠ .caughtCall c e := by
  unfold primitiveBlock
  split <;> (try split) <;> simp

-- Case analysis over every `SsaInstr` constructor; times out at the default 200000
-- heartbeats (measured on g4dev, NarrowApply.lean:48), so the bound stays.
set_option maxHeartbeats 3000000 in
/-- A `callApply` row of the extended translation of an instruction translates a `CallApply`. -/
theorem ext_instr_apply {names : CoreToFullSsa.ExtCtx} {f : BeamcCore.Opt.ssa.SsaFunction}
    {base : Nat} {entry : List BeamcCore.Opt.ssa.ValId} {i : BeamcCore.Opt.ssa.SsaInstr}
    {link : CoreToFullSsa.Link} {blk : LiftSsaExt.Block}
    (h : LiftSsaExt.instr names f base entry i link = some blk)
    {mo fo : FullSsa.Operand} {args : List FullSsa.Operand} {mode : CallMode}
    (apply : blk = .reference (.control (.callApply mo fo args mode)) ∨
      ∃ e, blk = .caughtCall (.callApply mo fo args mode) e) :
    ∃ d m n a e, i = .CallApply d m n a e := by
  by_cases isApply : ∃ d m n a e, i = .CallApply d m n a e
  · exact isApply
  exfalso
  have notApply : ∀ d m n a e, i ≠ .CallApply d m n a e := fun d m n a e eq =>
    isApply ⟨d, m, n, a, e, eq⟩
  unfold LiftSsaExt.instr at h
  split at h
  · rename_i o edge hce
    have oNot : ∀ d m n a e, o ≠ .CallApply d m n a e := by
      intro d m n a e eq
      exact isApply (callEdge_apply hce ⟨d, m, n, a, e, eq⟩)
    split at h
    · obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
      cases c
      case control call =>
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        rcases apply with r | ⟨e, r⟩
        · cases r
        · cases r
          obtain ⟨d, m, n, a, e, eq⟩ := instr_callApply hc
          exact oNot d m n a e eq
      all_goals simp at h
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases apply with ap | ⟨e, ap⟩ <;> cases ap
      unfold CoreToFullSsa.bifFailure at hr
      split at hr <;> (try split at hr) <;> simp_all [Option.bind_eq_some_iff]
  · rename_i noEdge
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      rcases apply with ap | ⟨e, ap⟩
      · exact primitiveBlock_not_ref ap
      · exact primitiveBlock_not_caught ap
    · rename_i old hold
      simp only [Option.some.injEq] at h
      subst h
      rcases apply with ap | ⟨e, ap⟩
      · cases ap
        obtain ⟨d, m, n, a, e, eq⟩ := instr_callApply hold
        exact notApply d m n a e eq
      · cases ap
    · simp only [Option.some.injEq] at h
      subst h
      rcases apply with ap | ⟨e, ap⟩ <;> cases ap
    · rcases apply with ap | ⟨e, ap⟩ <;> subst ap
      all_goals
        revert h
        split
        all_goals
          first
            | (intro h; simp at h; done)
            | (intro h; simp only [Option.some.injEq] at h; cases h; done)
            | (intro h
               simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
                 Option.some.injEq, Option.map_eq_some_iff] at h
               repeat' (first | (obtain ⟨_, _, h⟩ := h) | (obtain ⟨_, h⟩ := h))
               first
                 | exact primitiveBlock_not_ref h
                 | exact primitiveBlock_not_caught h
                 | cases h
                 | (split at h <;> (first | cases h | exact primitiveBlock_not_ref h | exact primitiveBlock_not_caught h | simp at h)))
            | (repeat' split
               all_goals
                 intro h
                 try simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
                   Option.some.injEq, Option.map_eq_some_iff] at h
                 try (repeat' (first | (obtain ⟨_, _, h⟩ := h) | (obtain ⟨_, h⟩ := h)))
               all_goals
                 first
                   | exact primitiveBlock_not_ref h
                   | exact primitiveBlock_not_caught h
                   | cases h
                   | simp at h)

/-- A `callApply` row of the extended translation of a terminator translates a `TailCallApply`. -/
theorem ext_term_apply {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat}
    {entry : List BeamcCore.Opt.ssa.ValId} {t : BeamcCore.Opt.ssa.SsaTerm}
    {link : CoreToFullSsa.Link} {blk : LiftSsaExt.Block}
    (h : LiftSsaExt.termBlock f base entry t link = some blk)
    {mo fo : FullSsa.Operand} {args : List FullSsa.Operand} {mode : CallMode}
    (apply : blk = .reference (.control (.callApply mo fo args mode)) ∨
      ∃ e, blk = .caughtCall (.callApply mo fo args mode) e) :
    ∃ m n a, t = .TailCallApply m n a := by
  unfold LiftSsaExt.termBlock at h
  split at h
  · exfalso
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    rcases apply with ap | ⟨e, ap⟩ <;> cases ap
  · obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases apply with ap | ⟨e, ap⟩
    · cases ap
      unfold LiftSsaExt.term at ht
      split at ht
      · obtain ⟨_, _, ht⟩ := Option.bind_eq_some_iff.mp ht
        simp at ht
      · exact term_callApply ht
    · cases ap

/-- A row of the extended translation comes from an instruction or the terminator of a block of
a function of the program. -/
theorem extended_row {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {rows : Nat → Array LiftSsaExt.Block}
    (built : extendedProgram core external = some (.extended tables rows))
    {m pc : Nat} {row : LiftSsaExt.Block} (h : (rows m)[pc]? = some row) :
    ∃ f ∈ core.functions.val, ∃ names base link, ∃ b ∈ f.blocks.val, ∃ entry,
      (∃ i ∈ b.instrs.val, LiftSsaExt.instr names f base entry i link = some row) ∨
      LiftSsaExt.termBlock f base entry b.term link = some row := by
  unfold extendedProgram at built
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at built
  obtain ⟨codeL, hcode, he⟩ := built
  cases he
  have inArr : row ∈ ((codeL.lookup m).getD #[]) := Array.mem_of_getElem? h
  cases hl : codeL.lookup m with
  | none => rw [hl] at inArr; simp at inArr
  | some arr =>
    rw [hl] at inArr
    obtain ⟨x, _, hx⟩ := mapM_mem hcode _ (lookup_mem hl)
    unfold moduleCode at hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨members, hmembers, -, rfl⟩ := hx
    rcases foldl_append_mem members #[] inArr with empty | ⟨fun_rows, memRows, inRows⟩
    · simp at empty
    obtain ⟨⟨f, base⟩, located, hf⟩ := mapM_mem hmembers _ memRows
    refine ⟨f, layout_member located, .ofProgram core, base, CoreToFullSsa.programLink core, ?_⟩
    unfold LiftSsaExt.function at hf
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hf
    obtain ⟨entry, -, blocks, hblocks, rfl⟩ := hf
    have : row ∈ blocks.flatten := by simpa using inRows
    obtain ⟨bl, blMem, inBl⟩ := List.mem_flatten.mp this
    obtain ⟨b, bMem, hb⟩ := mapM_mem hblocks _ blMem
    refine ⟨b, bMem, entry.params.val, ?_⟩
    unfold block at hb
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hb
    obtain ⟨body, hbody, last, hlast, rfl⟩ := hb
    rcases List.mem_append.mp inBl with inBody | inTail
    · obtain ⟨i, iMem, hi⟩ := mapM_mem hbody _ inBody
      exact .inl ⟨i, iMem, hi⟩
    · simp only [List.mem_singleton] at inTail
      subst inTail
      exact .inr hlast

/-- **`F0NoApply` (E1)**: the linked program of a kept lifted program has no fallback
`apply` row, plain or caught. -/
theorem no_applyFetch {core : BeamcCore.Opt.ssa.SsaProgram} (kept : KeptProgram core)
    {external : Exports} {lifted : LiftSsaExt.Program}
    (built : LiftSsaExt.program core external = some lifted) :
    ∀ point modOp funOp operands mode,
      ¬ LiftMixed.ApplyFetch lifted point modOp funOp operands mode := by
  intro point mo fo args mode fetch
  unfold LiftMixed.ApplyFetch at fetch
  unfold LiftSsaExt.program at built
  split at built
  · rename_i old hold
    cases built
    simp only [LiftSsaExt.Program.fetch, Option.map_eq_some_iff] at fetch
    rcases fetch with ⟨row, hrow, e⟩ | ⟨edge, row, hrow, e⟩
    · cases e
      exact reference_no_apply kept hold hrow
    · cases e
  · rename_i hnone
    -- the extended program
    have hext := built
    unfold extendedProgram at hext
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hext
    obtain ⟨codeL, -, rfl⟩ := hext
    simp only [LiftSsaExt.Program.fetch] at fetch
    rcases fetch with hrow | ⟨edge, hrow⟩
    all_goals
      obtain ⟨f, fMem, names, base, link, b, bMem, entry, origin⟩ := extended_row built hrow
      have kbl := kept f fMem b bMem
      rcases origin with ⟨i, iMem, hi⟩ | ht
      · obtain ⟨d, mm, n, a, ex, rfl⟩ := ext_instr_apply hi (by first | exact .inl rfl | exact .inr ⟨_, rfl⟩)
        exact kept_not_apply (kbl.2.1 _ iMem) d mm n a ex rfl
      · obtain ⟨mm, n, a, et⟩ := ext_term_apply ht (by first | exact .inl rfl | exact .inr ⟨_, rfl⟩)
        exact kbl.1 mm n a et


/-- **`F0NoApply` for a certified run**: the linked program of the certified build's lifted
program has no fallback `apply` row (`LiftHopGeneric.F0NoApply real` for a `real` whose `core`
is `st.core`). -/
theorem CompileSpec.f0NoApply {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st) :
    ∀ external lifted, LiftSsaExt.program st.core external = some lifted →
      ∀ point modOp funOp operands mode,
        ¬ LiftMixed.ApplyFetch lifted point modOp funOp operands mode :=
  fun _ _ built => no_applyFetch (CompileSpec.noApply compiled) built

end BeamcProofs.Top.Narrow

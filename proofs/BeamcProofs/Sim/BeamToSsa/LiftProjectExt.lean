import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftVertical
import BeamcProofs.Sim.BeamToSsa.LiftF0Compact
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtCode
import BeamcProofs.Opt.Extracted.CoreToFullSsaModuleLayout
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtAgree
import BeamcProofs.Opt.Extracted.CoreToFullSsaF0
import BeamcProofs.Opt.Extracted.CoreToFullSsaTable
import BeamcProofs.Ssa.VerifyWF

/-! # The lift's extended rows project to `programExt`

`LiftVertical.lowerBlock` lowers a lift row with the row functions `programExt` uses
(`CoreToFullSsa.lowerPrimitive`, `CoreToFullSsa.lowerSelect`). So wherever a lift row lowers, it
lowers to the row `programExt` emits for the same source instruction or terminator. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open Spec FullMachine
open Aeneas.Std BeamcCore.Opt BeamcProofs.Opt.Extracted

open private primitiveBlock function_width mapM_at moduleCode extendedProgram continuation_none block from
  BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (moduleLayout placeFunctions)
open BeamcProofs.Opt.FullPassSound.Gvn (instructionCount)

variable {funIndex : Option CoreToFullSsa.FunIndexTable}

private theorem boxedFor_of_bool {f : ssa.SsaFunction} {d : List ssa.ValId}
    (h : CoreToFullSsa.boolRep f d = some false) : CoreToFullSsa.boxedFor f d = false := by
  rcases d with _ | ⟨dst, _ | ⟨d2, rest⟩⟩
  · simp [CoreToFullSsa.boolRep] at h
  · simp only [CoreToFullSsa.boolRep, CoreToFullSsa.boxedFor] at h ⊢
    split at h <;> simp_all
  · simp [CoreToFullSsa.boolRep] at h

private theorem rawFailure_f0 {direct made : ssa.FuncId → Nat → Prop} {i : ssa.SsaInstr}
    (shape : LiftF0Compact.F0Emit direct made i) : CoreToFullSsa.rawFailure i = none := by
  cases i
  all_goals first
    | (simp_all [LiftF0Compact.F0Emit, CoreToFullSsa.rawFailure]; done)
    | (rename_i e; cases e <;> simp_all [LiftF0Compact.F0Emit, CoreToFullSsa.rawFailure])

private theorem callEdge_f0 {direct made : ssa.FuncId → Nat → Prop} {i : ssa.SsaInstr}
    (shape : LiftF0Compact.F0Emit direct made i) : CoreToFullSsa.callEdge i = none := by
  cases i
  all_goals first
    | (simp_all [LiftF0Compact.F0Emit, CoreToFullSsa.callEdge]; done)
    | (rename_i e; cases e <;> simp_all [LiftF0Compact.F0Emit, CoreToFullSsa.callEdge])
    | (rename_i op _ e; cases e <;> cases op <;> simp_all [LiftF0Compact.F0Emit, CoreToFullSsa.callEdge])

/-- **Row agreement** on the rows of the narrow fragment (`LiftF0Compact.F0Emit`): a lift row that
lowers, and it lowers to the row `instrExt` emits. A guard primitive's destination is a raw Boolean. -/
theorem instr_lower_f0 {direct made : ssa.FuncId → Nat → Prop} {names : CoreToFullSsa.ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {i : ssa.SsaInstr} {row : LiftSsaExt.Block} (pc : Nat) (resume : Option FullSsa.Edge)
    (shape : LiftF0Compact.F0Emit direct made i)
    (typed : ∀ dsts op args, i = .Prim dsts op args none → CoreToFullSsa.boolRep f dsts.val = some false)
    (lifted : LiftSsaExt.instr names f base entry i link = some row) :
    CoreToFullSsa.instrExt names f base entry i link resume = lowerBlock row pc ∧
      (lowerBlock row pc).isSome := by
  unfold LiftSsaExt.instr at lifted
  unfold CoreToFullSsa.instrExt
  rcases hc : CoreToFullSsa.callEdge i with _ | ⟨ordinary, edge⟩
  · simp only [hc] at lifted ⊢
    rcases hi : CoreToFullSsa.instr f base entry i link with _ | body
    · simp only [hi] at lifted ⊢
      cases i
      all_goals try (simp only [LiftF0Compact.F0Emit] at shape; done)
      all_goals try (simp at lifted; done)
      case Prim dsts op args fail =>
        cases fail with
        | some _ => simp only [LiftF0Compact.F0Emit] at shape
        | none =>
          have bool := typed dsts op args rfl
          have guard := shape.2
          cases op <;> simp only [LiftF0Compact.GuardPrim] at guard
          all_goals try (cases ‹ssa.TypeTest›)
          all_goals dsimp only at lifted ⊢
          all_goals first
            | (obtain ⟨test, ht, lifted⟩ := Option.bind_eq_some_iff.mp lifted
               obtain ⟨boxed, hb, lifted⟩ := Option.bind_eq_some_iff.mp lifted
               obtain ⟨failure, hf, lifted⟩ := Option.bind_eq_some_iff.mp lifted
               obtain rfl := Option.some.inj lifted
               refine ⟨?_, rfl⟩
               simp only [ht, hb, hf, Option.bind_eq_bind, Option.bind_some]
               rfl)
            | (rw [CoreToFullSsa.liftPrimitiveWithOperands_eq] at lifted
               obtain ⟨x, hx, lifted⟩ := Option.bind_eq_some_iff.mp lifted
               obtain ⟨⟨p, ops⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
               obtain ⟨failure, hf, lifted⟩ := Option.bind_eq_some_iff.mp lifted
               obtain rfl := Option.some.inj lifted
               simp only [hp, hf, Option.bind_eq_bind, Option.bind_some]
               simp only [CoreToFullSsa.primitiveWithOperands, CoreToFullSsa.primExt, CoreToFullSsa.prim,
                 Option.some.injEq, Prod.mk.injEq] at hp
               obtain ⟨rfl, rfl⟩ := hp
               refine ⟨?_, rfl⟩
               simp [primitiveBlock, CoreToFullSsa.primitiveBlock, lowerBlock, CoreToFullSsa.ofExt,
                 CoreToFullSsa.toExt, CoreToFullSsa.boxResult, boxedFor_of_bool bool, CoreToFullSsa.extCmp_cmpOfExt]
               done)
            | (exact absurd hi (Option.isSome_iff_ne_none.mp rfl))
    · cases body with
      | prim body =>
        simp only [hi] at lifted ⊢
        obtain rfl := Option.some.inj lifted
        unfold primitiveBlock
        unfold CoreToFullSsa.primitiveBlock
        simp only [rawFailure_f0 shape, Option.bind_none]
        exact ⟨rfl, rfl⟩
      | control term =>
        simp only [hi] at lifted ⊢
        obtain rfl := Option.some.inj lifted
        exact ⟨rfl, rfl⟩
      | ext body =>
        simp only [hi] at lifted ⊢
        obtain rfl := Option.some.inj lifted
        exact ⟨rfl, rfl⟩
  · exact absurd hc (by rw [callEdge_f0 shape]; simp)

/-- **Terminator agreement.** Every lift terminator row lowers, to the row `termBlockExt` emits at
the same program point: a `Switch` through `lowerSelect` on both sides, any other terminator as its
reference row. -/
theorem term_lower {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {t : ssa.SsaTerm} {row : LiftSsaExt.Block} (pc : Nat)
    (lifted : LiftSsaExt.termBlock f base entry t link = some row) :
    CoreToFullSsa.termBlockExt f base entry t link pc = lowerBlock row pc ∧ (lowerBlock row pc).isSome := by
  cases t
  case Switch value kind cases target args =>
    simp only [LiftSsaExt.termBlock] at lifted
    simp only [CoreToFullSsa.termBlockExt]
    obtain ⟨lowered, hl, lifted⟩ := Option.bind_eq_some_iff.mp lifted
    obtain ⟨fallback, hf, lifted⟩ := Option.bind_eq_some_iff.mp lifted
    obtain rfl := Option.some.inj lifted
    simp only [hl, hf, Option.bind_eq_bind, Option.bind_some]
    exact ⟨rfl, rfl⟩
  all_goals
    simp only [LiftSsaExt.termBlock, CoreToFullSsa.termBlockExt, CoreToFullSsa.liftTerm_eq] at lifted ⊢
    obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp lifted
    simp only [ht, Option.map_some]
    exact ⟨rfl, rfl⟩

private theorem blockPc_all (f : ssa.SsaFunction) (base : Nat) :
    CoreToFullSsa.blockPc f base f.blocks.val.length =
      base + (instructionCount f.blocks.val + f.blocks.val.length) := by
  unfold CoreToFullSsa.blockPc
  rw [List.take_length]
  generalize f.blocks.val = bs
  induction bs generalizing base with
  | nil => rfl
  | cons block rest ih =>
    simp only [List.foldl_cons, ih, instructionCount, List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem base_le_blockPc (f : ssa.SsaFunction) (base n : Nat) :
    base ≤ CoreToFullSsa.blockPc f base n := by
  unfold CoreToFullSsa.blockPc
  generalize f.blocks.val.take n = bs
  induction bs generalizing base with
  | nil => exact le_refl _
  | cons block rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (by omega) (ih _)

/-- The row of a lift array at offset `k` lowers, at program point `start + k`, to the row of the
`FullSsa` array at `k`. -/
def Lowered (rows : Array LiftSsaExt.Block) (code : Array FullSsa.Block) (start : Nat) : Prop :=
  rows.size = code.size ∧ ∀ k (inside : k < rows.size) (inside' : k < code.size),
    lowerBlock rows[k] (start + k) = some code[k]

/-- The narrow facts a function needs for its rows to agree: F0 rows, and a raw Boolean
destination for each guard primitive. -/
def NarrowRows (direct made : ssa.FuncId → Nat → Prop) (f : ssa.SsaFunction) : Prop :=
  ∀ b ∈ f.blocks.val, (∀ i ∈ b.instrs.val, LiftF0Compact.F0Emit direct made i) ∧
    ∀ dsts op args, ssa.SsaInstr.Prim dsts op args none ∈ b.instrs.val →
      CoreToFullSsa.boolRep f dsts.val = some false

/-- **Function agreement.** A narrow function the lift compiles, `functionExt` compiles to its
lowered rows. -/
theorem function_lower {direct made : ssa.FuncId → Nat → Prop} {names : CoreToFullSsa.ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {link : CoreToFullSsa.Link} {rows : Array LiftSsaExt.Block}
    (narrow : NarrowRows direct made f)
    (lifted : LiftSsaExt.function names f base link = some rows) :
    ∃ code, CoreToFullSsa.functionExt names f base link = some code ∧ Lowered rows code base := by
  obtain ⟨entry, head, _⟩ := Option.bind_eq_some_iff.mp lifted
  have width := function_width lifted
  rw [blockPc_all] at width
  -- every row translates
  have translated : ∃ code, CoreToFullSsa.functionExt names f base link = some code := by
    refine CoreToFullSsa.functionExt_of_rows head ?_ ?_
    · intro row b index i atRow atIndex
      obtain ⟨entry', body, tail, head', bodyRun, _, _⟩ := LiftSsaExt.function_block lifted atRow
      obtain rfl : entry = entry' := Option.some.inj (head.symm.trans head')
      obtain ⟨r, _, run⟩ := mapM_at bodyRun atIndex
      have member := List.mem_of_getElem? atRow
      have agree := instr_lower_f0 (direct := direct) 0 (CoreToFullSsa.resumeAt f base entry.params.val b index)
        ((narrow b member).1 i (List.mem_of_getElem? atIndex))
        (fun dsts op args h => (narrow b member).2 dsts op args (h ▸ List.mem_of_getElem? atIndex)) run
      exact Option.isSome_iff_exists.mp (by rw [agree.1]; exact agree.2)
    · intro row b atRow
      obtain ⟨entry', body, tail, head', _, termRun, _⟩ := LiftSsaExt.function_block lifted atRow
      obtain rfl : entry = entry' := Option.some.inj (head.symm.trans head')
      have agree := term_lower (CoreToFullSsa.blockPc f base row + b.instrs.val.length) termRun
      exact Option.isSome_iff_exists.mp (by rw [agree.1]; exact agree.2)
  obtain ⟨code, run⟩ := translated
  have size := CoreToFullSsa.functionExt_size head run
  refine ⟨code, run, by omega, fun k inside inside' => ?_⟩
  obtain ⟨row, b, index, atRow, pcEq, origin⟩ :=
    CoreToFullSsa.functionExt_position head run (Array.getElem?_eq_getElem inside')
  obtain ⟨entry', body, tail, head', bodyRun, termRun, placed⟩ := LiftSsaExt.function_block lifted atRow
  obtain rfl : entry = entry' := Option.some.inj (head.symm.trans head')
  have member := List.mem_of_getElem? atRow
  have bodyLength := (List.mapM_eq_some_iff_forall₂.mp bodyRun).length_eq
  have ge := base_le_blockPc f base row
  have offset : CoreToFullSsa.blockPc f base row - base + index = k := by omega
  rcases origin with ⟨i, atIndex, ext⟩ | ⟨atEnd, ext⟩
  · have indexInside : index < body.length := by
      rw [← bodyLength]; exact (List.getElem?_eq_some_iff.mp atIndex).1
    obtain ⟨r, atR, run⟩ := mapM_at bodyRun atIndex
    have read := placed index indexInside.le
    rw [offset, List.getElem?_append_left indexInside, atR, Array.getElem?_eq_getElem inside] at read
    obtain rfl := Option.some.inj read
    have agree := instr_lower_f0 (direct := direct) (base + k)
      (CoreToFullSsa.resumeAt f base entry.params.val b index)
      ((narrow b member).1 i (List.mem_of_getElem? atIndex))
      (fun dsts op args h => (narrow b member).2 dsts op args (h ▸ List.mem_of_getElem? atIndex)) run
    rw [← agree.1, ext]
  · have read := placed index (by omega)
    rw [offset, atEnd, bodyLength, List.getElem?_append_right (le_refl _), Nat.sub_self,
      Array.getElem?_eq_getElem inside] at read
    obtain rfl := Option.some.inj read
    have agree := term_lower (base + k) termRun
    rw [← agree.1, ext]

theorem Lowered.append {A B : Array LiftSsaExt.Block} {A' B' : Array FullSsa.Block} {s : Nat}
    (left : Lowered A A' s) (right : Lowered B B' (s + A.size)) : Lowered (A ++ B) (A' ++ B') s := by
  obtain ⟨sa, la⟩ := left
  obtain ⟨sb, lb⟩ := right
  refine ⟨by simp [Array.size_append, sa, sb], fun k h h' => ?_⟩
  simp only [Array.getElem_append]
  by_cases lt : k < A.size
  · have lt' : k < A'.size := sa ▸ lt
    simp only [lt, lt', dite_true]
    exact la k lt lt'
  · have lt' : ¬ k < A'.size := sa ▸ lt
    simp only [lt, lt', dite_false]
    simp only [Array.size_append] at h h'
    have step := lb (k - A.size) (by omega) (by omega)
    rw [show s + A.size + (k - A.size) = s + k by omega] at step
    simpa only [sa] using step

/-- The lowered rows of a whole module code, read the way `project` reads them. -/
theorem Lowered.project {rows : Array LiftSsaExt.Block} {code : Array FullSsa.Block}
    (low : Lowered rows code 0) :
    rows.mapIdx (fun pc b => (lowerBlock b pc).getD (.control (.ret (.param 0)))) = code := by
  apply Array.ext
  · simp [low.1]
  · intro i h h'
    simp only [Array.getElem_mapIdx]
    have := low.2 i (by simpa using h) h'
    rw [Nat.zero_add] at this
    rw [this, Option.getD_some]

private theorem fold_lower {direct made : ssa.FuncId → Nat → Prop} {core : ssa.SsaProgram}
    {link : CoreToFullSsa.Link} :
    ∀ (fs : List ssa.SsaFunction) (pc : Nat) (ms : List (Array LiftSsaExt.Block))
      (accA : Array LiftSsaExt.Block) (accB : Array FullSsa.Block),
      (∀ f ∈ fs, NarrowRows direct made f) → accA.size = pc → Lowered accA accB 0 →
      (placeFunctions fs pc).mapM (fun (fb : ssa.SsaFunction × Nat) =>
        LiftSsaExt.function (.ofProgram core) fb.1 fb.2 link) = some ms →
      ∃ ms', (placeFunctions fs pc).mapM (fun (fb : ssa.SsaFunction × Nat) =>
          CoreToFullSsa.functionExt (.ofProgram core) fb.1 fb.2 link) = some ms' ∧
        Lowered (ms.foldl (· ++ ·) accA) (ms'.foldl (· ++ ·) accB) 0
  | [], pc, ms, accA, accB, _, _, low, run => by
    simp only [placeFunctions, List.mapM_nil, Option.pure_def, Option.some.injEq] at run
    subst run
    exact ⟨[], rfl, low⟩
  | f :: rest, pc, ms, accA, accB, narrow, size, low, run => by
    simp only [placeFunctions, List.mapM_cons, Option.bind_eq_bind] at run
    obtain ⟨rows, rowsRun, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨tail, tailRun, run⟩ := Option.bind_eq_some_iff.mp run
    simp only [Option.pure_def, Option.some.injEq] at run
    subst run
    obtain ⟨code, codeRun, lowered⟩ := function_lower (narrow f (List.mem_cons_self ..)) rowsRun
    have width := function_width rowsRun
    obtain ⟨codes, codesRun, folded⟩ := fold_lower rest _ tail (accA ++ rows) (accB ++ code)
      (fun g member => narrow g (List.mem_cons_of_mem _ member))
      (by rw [Array.size_append, size]; exact width)
      (Lowered.append low (by rw [Nat.zero_add, size]; exact lowered)) tailRun
    refine ⟨code :: codes, ?_, by simpa only [List.foldl_cons] using folded⟩
    simp only [placeFunctions, List.mapM_cons, codeRun, codesRun, Option.bind_some, Option.pure_def,
      Option.bind_eq_bind]

private theorem module_lower {direct made : ssa.FuncId → Nat → Prop} {core : ssa.SsaProgram}
    (narrow : ∀ f ∈ core.functions.val, NarrowRows direct made f) {m : Nat} {out : Nat × Array LiftSsaExt.Block}
    (lifted : moduleCode core m funIndex = some out) :
    ∃ code, CoreToFullSsa.moduleCodeExt core (CoreToFullSsa.programLink core funIndex) m = some (out.1, code) ∧
      Lowered out.2 code 0 := by
  unfold moduleCode at lifted
  obtain ⟨ms, run, h⟩ := Option.bind_eq_some_iff.mp lifted
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  change (placeFunctions (core.functions.val.filter (fun f => f.mod_atom.val == m)) 0).mapM
    (fun (fb : ssa.SsaFunction × Nat) =>
      LiftSsaExt.function (.ofProgram core) fb.1 fb.2 (CoreToFullSsa.programLink core funIndex)) = some ms at run
  obtain ⟨ms', run', low⟩ := fold_lower (core := core) (link := CoreToFullSsa.programLink core funIndex) _ 0 ms #[] #[]
    (fun f member => narrow f (List.mem_filter.mp member).1) rfl ⟨rfl, fun k h => by simp at h⟩ run
  refine ⟨ms'.foldl (· ++ ·) #[], ?_, low⟩
  unfold CoreToFullSsa.moduleCodeExt
  change (do
    let members ← (placeFunctions (core.functions.val.filter (fun f => f.mod_atom.val == m)) 0).mapM
      (fun (fb : ssa.SsaFunction × Nat) =>
        CoreToFullSsa.functionExt (.ofProgram core) fb.1 fb.2 (CoreToFullSsa.programLink core funIndex))
    pure (m, members.foldl (· ++ ·) #[])) = _
  rw [run']
  rfl

private theorem modules_lower {direct made : ssa.FuncId → Nat → Prop} {core : ssa.SsaProgram}
    (narrow : ∀ f ∈ core.functions.val, NarrowRows direct made f) :
    ∀ (modules : List Nat) (rows : List (Nat × Array LiftSsaExt.Block)),
      modules.mapM (fun m => moduleCode core m funIndex) = some rows →
      ∃ codes, modules.mapM (CoreToFullSsa.moduleCodeExt core (CoreToFullSsa.programLink core funIndex)) = some codes ∧
        List.Forall₂ (fun (a : Nat × Array LiftSsaExt.Block) (b : Nat × Array FullSsa.Block) =>
          a.1 = b.1 ∧ Lowered a.2 b.2 0) rows codes
  | [], rows, run => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at run
    subst run
    exact ⟨[], rfl, .nil⟩
  | m :: rest, rows, run => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at run
    obtain ⟨out, outRun, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨tail, tailRun, run⟩ := Option.bind_eq_some_iff.mp run
    simp only [Option.pure_def, Option.some.injEq] at run
    subst run
    obtain ⟨code, codeRun, low⟩ := module_lower narrow outRun
    obtain ⟨codes, codesRun, related⟩ := modules_lower narrow rest tail tailRun
    refine ⟨(out.1, code) :: codes, ?_, .cons ⟨rfl, low⟩ related⟩
    simp only [List.mapM_cons, codeRun, codesRun, Option.bind_some, Option.pure_def, Option.bind_eq_bind]

private theorem lookup_lowered {rows : List (Nat × Array LiftSsaExt.Block)}
    {codes : List (Nat × Array FullSsa.Block)}
    (related : List.Forall₂ (fun (a : Nat × Array LiftSsaExt.Block) (b : Nat × Array FullSsa.Block) =>
      a.1 = b.1 ∧ Lowered a.2 b.2 0) rows codes) (m : Nat) :
    Lowered ((rows.lookup m).getD #[]) ((codes.lookup m).getD #[]) 0 := by
  induction related with
  | nil => exact ⟨rfl, fun k h => by simp at h⟩
  | @cons a b _ _ head _ ih =>
    obtain ⟨k, v⟩ := a
    obtain ⟨k', v'⟩ := b
    obtain ⟨key, low⟩ := head
    simp only at key
    subst key
    simp only [List.lookup]
    split
    · exact low
    · exact ih

/-- **`LIFT-PROJECT` and representability on narrow programs.** Wherever the lift links a program
whose functions have narrow rows, `programExt` translates it, the lift's rows project onto
`programExt`'s, and every linked row lowers. -/
theorem program_lower {direct made : ssa.FuncId → Nat → Prop} {core : ssa.SsaProgram} {external : Exports}
    {lifted : LiftSsaExt.Program}
    (narrow : ∀ f ∈ core.functions.val, NarrowRows direct made f)
    (linked : LiftSsaExt.program core external funIndex = some lifted) :
    ∃ input, CoreToFullSsa.programExt core external funIndex = some input ∧ project lifted = input ∧
      Representable lifted := by
  cases accepted : CoreToFullSsa.program core external funIndex with
  | some old =>
    rw [LiftSsaExt.program_reference accepted] at linked
    obtain rfl := Option.some.inj linked
    exact ⟨old, CoreToFullSsa.programExt_of_program_with accepted, rfl, reference_representable old⟩
  | none =>
    have viaExt : LiftSsaExt.program core external funIndex = extendedProgram core external funIndex := by
      simp only [LiftSsaExt.program, accepted]
    rw [viaExt] at linked
    unfold extendedProgram at linked
    obtain ⟨rows, rowsRun, linked⟩ := Option.bind_eq_some_iff.mp linked
    simp only [Option.pure_def, Option.some.injEq] at linked
    subst linked
    obtain ⟨codes, codesRun, related⟩ := modules_lower narrow _ rows rowsRun
    cases hin : CoreToFullSsa.programExt core external funIndex with
    | none =>
      unfold CoreToFullSsa.programExt at hin
      simp [codesRun] at hin
    | some input =>
      refine ⟨input, rfl, ?_, ?_⟩
      · unfold CoreToFullSsa.programExt at hin
        simp only [codesRun, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at hin
        subst hin
        simp only [project]
        congr 1
        funext m
        exact (lookup_lowered related m).project
      · rintro ⟨m, pc⟩ row fetched
        change ((rows.lookup m).getD #[])[pc]? = some row at fetched
        obtain ⟨inside, rowEq⟩ := Array.getElem?_eq_some_iff.mp fetched
        have low := lookup_lowered related m
        have := low.2 pc inside (low.1 ▸ inside)
        rw [Nat.zero_add, rowEq] at this
        rw [this]
        rfl

/-! ## The lift links a narrow program -/

/-- An instruction of the narrow fragment has a lift row: a reference row where the reference
translation takes it (`RefInstr`), and a guard primitive's test or comparison row otherwise. -/
theorem instr_some_f0 {direct made : ssa.FuncId → Nat → Prop} {names : CoreToFullSsa.ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {i : ssa.SsaInstr} (shape : LiftF0Compact.F0Emit direct made i)
    (ref : (∀ dsts op args, i ≠ .Prim dsts op args none) → CoreToFullSsa.RefInstr link f i)
    (typed : ∀ dsts op args, i = .Prim dsts op args none → CoreToFullSsa.boolRep f dsts.val = some false) :
    ∃ row, LiftSsaExt.instr names f base entry i link = some row := by
  unfold LiftSsaExt.instr
  rw [callEdge_f0 shape]
  simp only
  cases hi : CoreToFullSsa.instr f base entry i link with
  | some b => cases b <;> exact ⟨_, rfl⟩
  | none =>
    simp only
    cases i
    all_goals try (simp only [LiftF0Compact.F0Emit] at shape; done)
    case Prim dsts op args fail =>
      cases fail with
      | some _ => simp only [LiftF0Compact.F0Emit] at shape
      | none =>
        have bool := typed dsts op args rfl
        have guard := shape.2
        cases op <;> simp only [LiftF0Compact.GuardPrim] at guard
        all_goals try (cases ‹ssa.TypeTest›)
        all_goals first
          | (exact absurd hi (Option.isSome_iff_ne_none.mp rfl))
          | (simp only [CoreToFullSsa.testPrim, bool, continuation_none, LiftSsaExt.primitiveWithOperands,
              LiftSsaExt.prim, CoreToFullSsa.prim, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
             exact ⟨_, rfl⟩)
    all_goals try (exact absurd hi (Option.isSome_iff_ne_none.mp
      (CoreToFullSsa.instr_isSome (ref (by intro d o a h; cases h)))))

private theorem edge_some {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {t : ssa.BlockId}
    {args : List ssa.ValId} (ok : BeamcProofs.Ssa.EdgeOK f t args) :
    ∃ e, CoreToFullSsa.edge f base entry t args = some e := by
  obtain ⟨inside, arity, _⟩ := ok
  simp [CoreToFullSsa.edge, List.getElem?_eq_getElem inside, arity]

private theorem termBlock_of_term {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {t : ssa.SsaTerm}
    (notSwitch : ∀ v k cs d a, t ≠ .Switch v k cs d a) (h : (LiftSsaExt.term f base entry t link).isSome) :
    ∃ row, LiftSsaExt.termBlock f base entry t link = some row := by
  obtain ⟨tail, ht⟩ := Option.isSome_iff_exists.mp h
  cases t
  case Switch => exact absurd rfl (notSwitch _ _ _ _ _)
  all_goals exact ⟨_, by simp only [LiftSsaExt.termBlock, ht, Option.map_some] <;> rfl⟩

private theorem term_of_reference {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {t : ssa.SsaTerm} (ok : CoreToFullSsa.RefTerm link f t) :
    (LiftSsaExt.term f base entry t link).isSome := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
    (CoreToFullSsa.term_isSome (base := base) (entry := entry) (localEntry := fun _ => none) ok)
  rw [LiftSsaExt.term_reference hx]
  rfl

/-- A terminator of the narrow fragment that passes the verifier's edge checks (`TermOK`) has a lift
row; a direct tail call needs a callee the translation links (`DirectTailOk`). -/
theorem term_some_f0 {direct : ssa.FuncId → Nat → Prop} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {t : ssa.SsaTerm}
    (out : LiftF0Compact.F0TermOut direct t) (edges : BeamcProofs.Ssa.TermOK f t)
    (tails : ∀ c args, t = .TailCallDirect c args → CoreToFullSsa.DirectTailOk link f c args.val) :
    ∃ row, LiftSsaExt.termBlock f base entry t link = some row := by
  cases t
  case Switch value kind cases target args =>
    obtain ⟨arms, fallback⟩ := edges
    obtain ⟨e, he⟩ := edge_some (base := base) (entry := entry) fallback
    obtain ⟨lowered, hl⟩ := CoreToFullSsa.mapM_isSome (xs := cases.val)
      (g := fun c => (CoreToFullSsa.edge f base entry c.target c.args.val).map (LiftSsaExt.switchKey c.key, ·))
      (fun c member => by
        obtain ⟨e', he'⟩ := edge_some (base := base) (entry := entry) (arms c member)
        simp [he'])
    exact ⟨_, by simp only [LiftSsaExt.termBlock, hl, he, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def] <;> rfl⟩
  all_goals apply termBlock_of_term (by intro _ _ _ _ _ h; cases h)
  case Raise cls reason =>
    simp only [LiftF0Compact.F0TermOut] at out
    simp [LiftSsaExt.term, CoreToFullSsa.exceptionClass, out]
  case Jump target args =>
    obtain ⟨inside, arity, _⟩ := edges
    exact term_of_reference ⟨_, List.getElem?_eq_getElem inside, arity⟩
  case Branch cond yes ys no ns =>
    obtain ⟨_, yesOk, noOk⟩ := edges
    obtain ⟨e1, h1⟩ := edge_some (base := base) (entry := entry) yesOk
    obtain ⟨e2, h2⟩ := edge_some (base := base) (entry := entry) noOk
    simp [LiftSsaExt.term, CoreToFullSsa.term, h1, h2]
  case TailCallDirect c args => exact term_of_reference (tails c args rfl)
  all_goals exact term_of_reference trivial

/-- The facts a function of the narrow fragment carries for the lift to link it and for its rows to
project: blocks, narrow rows, reference instructions where no guard is, F0 terminators that pass the
verifier's edge checks, and direct tail calls the translation links. -/
structure LinksNarrow (direct made : ssa.FuncId → Nat → Prop) (link : CoreToFullSsa.Link)
    (f : ssa.SsaFunction) : Prop where
  nonempty : f.blocks.val ≠ []
  rows : NarrowRows direct made f
  ref : ∀ b ∈ f.blocks.val, ∀ i ∈ b.instrs.val, (∀ dsts op args, i ≠ .Prim dsts op args none) →
    CoreToFullSsa.RefInstr link f i
  terms : ∀ b ∈ f.blocks.val, LiftF0Compact.F0TermOut direct b.term ∧ BeamcProofs.Ssa.TermOK f b.term
  tails : ∀ b ∈ f.blocks.val, ∀ c args, b.term = .TailCallDirect c args →
    CoreToFullSsa.DirectTailOk link f c args.val

theorem function_some_f0 {direct made : ssa.FuncId → Nat → Prop} {names : CoreToFullSsa.ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {link : CoreToFullSsa.Link} (links : LinksNarrow direct made link f) :
    ∃ rows, LiftSsaExt.function names f base link = some rows := by
  obtain ⟨entry, head⟩ : ∃ entry, f.blocks.val.head? = some entry := by
    cases h : f.blocks.val with
    | nil => exact absurd h links.nonempty
    | cons b _ => exact ⟨b, rfl⟩
  obtain ⟨blocks, run⟩ := CoreToFullSsa.mapM_isSome (xs := f.blocks.val)
    (g := block names f base entry.params.val link) (fun b member => by
      obtain ⟨body, bodyRun⟩ := CoreToFullSsa.mapM_isSome (xs := b.instrs.val)
        (g := fun i => LiftSsaExt.instr names f base entry.params.val i link) (fun i inside => by
          obtain ⟨row, h⟩ := instr_some_f0 (names := names) (base := base) (entry := entry.params.val)
            ((links.rows b member).1 i inside) (links.ref b member i inside)
            (fun dsts op args h => (links.rows b member).2 dsts op args (h ▸ inside))
          simp [h])
      obtain ⟨tail, tailRun⟩ := term_some_f0 (base := base) (entry := entry.params.val)
        (links.terms b member).1 (links.terms b member).2 (links.tails b member)
      unfold block
      simp [bodyRun, tailRun])
  exact ⟨_, by simp only [LiftSsaExt.function, head, run, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def] <;> rfl⟩

/-- **`LIFT-LINK` on narrow programs**: the lift links a program whose functions carry the narrow
facts. -/
theorem program_some_f0 {direct made : ssa.FuncId → Nat → Prop} {core : ssa.SsaProgram} {external : Exports}
    (links : ∀ f ∈ core.functions.val, LinksNarrow direct made (CoreToFullSsa.programLink core funIndex) f) :
    ∃ lifted, LiftSsaExt.program core external funIndex = some lifted := by
  unfold LiftSsaExt.program
  split
  · exact ⟨_, rfl⟩
  · unfold extendedProgram
    obtain ⟨rows, run⟩ := CoreToFullSsa.mapM_isSome
      (xs := (core.functions.val.map (·.mod_atom.val)).eraseDups) (g := fun m => moduleCode core m funIndex) (fun m _ => by
        unfold moduleCode
        obtain ⟨code, codeRun⟩ := CoreToFullSsa.mapM_isSome (xs := moduleLayout core m)
          (g := fun (fb : ssa.SsaFunction × Nat) =>
            LiftSsaExt.function (.ofProgram core) fb.1 fb.2 (CoreToFullSsa.programLink core funIndex))
          (fun fb member => by
            have inCore := (List.mem_filter.mp (CoreToFullSsa.placeFunctions_fst_mem member)).1
            obtain ⟨r, h⟩ := function_some_f0 (names := .ofProgram core) (base := fb.2) (links fb.1 inCore)
            simp [h])
        change (Option.bind ((moduleLayout core m).mapM fun (fb : ssa.SsaFunction × Nat) =>
          LiftSsaExt.function (.ofProgram core) fb.1 fb.2 (CoreToFullSsa.programLink core funIndex)) _).isSome
        rw [codeRun]
        rfl)
    exact ⟨_, by simp only [run, Option.bind_eq_bind, Option.bind_some, Option.pure_def] <;> rfl⟩

/-- **The narrow lift hop's linked program.** For a program whose functions carry the narrow facts,
the lift links it, `programExt` translates it, the lift's rows project onto `programExt`'s, and every
linked row lowers. -/
theorem linked_f0 {direct made : ssa.FuncId → Nat → Prop} {core : ssa.SsaProgram} {external : Exports}
    (links : ∀ f ∈ core.functions.val, LinksNarrow direct made (CoreToFullSsa.programLink core funIndex) f) :
    ∃ lifted input, LiftSsaExt.program core external funIndex = some lifted ∧
      CoreToFullSsa.programExt core external funIndex = some input ∧ project lifted = input ∧
      Representable lifted := by
  obtain ⟨lifted, linked⟩ := program_some_f0 (external := external) links
  obtain ⟨input, full, projected, coverage⟩ :=
    program_lower (fun f member => (links f member).rows) linked
  exact ⟨lifted, input, linked, full, projected, coverage⟩

end BeamcProofs.Sim.BeamToSsa.LiftVertical

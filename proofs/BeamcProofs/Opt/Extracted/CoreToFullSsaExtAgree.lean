import BeamcProofs.Opt.Extracted.CoreToFullSsaExt

/-!
# `programExt` extends `program`

Wherever `CoreToFullSsa.program` is defined, `programExt` gives the same
program (`programExt_of_program`). Per instruction, `instrExt` matches
`instr` when the function has no handler block (`instrExt_of_instr`). A
function that `function` translates has no handler block
(`function_noHandler`). Every handler block starts with `GetException` or
`CatchValue`, and `instr` rejects both.
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open CoreToFullSsa.Internal (continuation placeFunctions moduleLayout findEntry moduleCode)

/-! ## Generic `mapM` facts -/

private theorem mapM_cons_some {α β : Type} {g : α → Option β} {x : α} {xs : List α}
    {ys : List β} (h : (x :: xs).mapM g = some ys) :
    ∃ y ys', g x = some y ∧ xs.mapM g = some ys' ∧ ys = y :: ys' := by
  simp only [List.mapM_cons] at h
  cases hx : g x with
  | none => simp [hx] at h
  | some y =>
    cases hxs : xs.mapM g with
    | none => simp [hx, hxs] at h
    | some ys' =>
      simp only [hx, hxs, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.some.injEq] at h
      exact ⟨y, ys', rfl, rfl, h.symm⟩

theorem mapM_some_of_mem {α β : Type} {g : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys → ∀ x ∈ xs, ∃ y, g x = some y
  | [], _, _, x, member => by simp at member
  | first :: rest, _, h, x, member => by
    obtain ⟨y, ys', hy, hrest, _⟩ := mapM_cons_some h
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨y, hy⟩
    · exact mapM_some_of_mem hrest x later

theorem mem_of_mapM_some {α β : Type} {g : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys → ∀ y ∈ ys, ∃ x ∈ xs, g x = some y
  | [], _, e, y, member => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at e
    subst e
    simp at member
  | first :: rest, _, h, y, member => by
    obtain ⟨z, zs, hz, hrest, rfl⟩ := mapM_cons_some h
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨first, List.mem_cons_self .., hz⟩
    · obtain ⟨x, hx, hg⟩ := mem_of_mapM_some hrest y later
      exact ⟨x, List.mem_cons_of_mem _ hx, hg⟩

theorem mapM_mono {α β : Type} {g h : α → Option β}
    (agree : ∀ x y, g x = some y → h x = some y) :
    ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys → xs.mapM h = some ys
  | [], _, e => e
  | x :: xs, _, e => by
    obtain ⟨y, ys', hy, hrest, rfl⟩ := mapM_cons_some e
    simp [List.mapM_cons, agree x y hy, mapM_mono agree hrest]

theorem zipIdx_mapM_of_mapM {α β : Type} {g : α → Option β} {h : α × Nat → Option β}
    (agree : ∀ x i y, g x = some y → h (x, i) = some y) :
    ∀ {xs : List α} {n : Nat} {ys : List β}, xs.mapM g = some ys → (xs.zipIdx n).mapM h = some ys
  | [], _, _, e => by simpa using e
  | x :: xs, n, _, e => by
    obtain ⟨y, ys', hy, hrest, rfl⟩ := mapM_cons_some e
    simp [List.zipIdx_cons, List.mapM_cons, agree x n y hy, zipIdx_mapM_of_mapM agree hrest]

/-! ## Handler blocks -/

theorem mem_of_afterReductionHeader {x : ssa.SsaInstr} {l : List ssa.SsaInstr}
    (h : x ∈ afterReductionHeader l) : x ∈ l := by
  unfold afterReductionHeader at h
  induction l with
  | nil => exact h
  | cons y ys ih =>
    rw [List.dropWhile_cons] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · exact h

/-- A handler block, or the block its trampoline jumps to, contains a landing
instruction. -/
theorem handlerAt_landing {f : ssa.SsaFunction} {e : ssa.BlockId} {k : HandlerKind}
    (h : handlerAt f e = some k) :
    ∃ row ∈ f.blocks.val, ∃ d a, ssa.SsaInstr.Prim d .GetException a none ∈ row.instrs.val ∨
      ssa.SsaInstr.Prim d .CatchValue a none ∈ row.instrs.val := by
  unfold handlerAt at h
  cases hrow : f.blocks.val[e.val]? with
  | none => simp [hrow] at h
  | some row =>
    have rowMem : row ∈ f.blocks.val := List.mem_of_getElem? hrow
    simp only [hrow, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i d a rest header
      exact ⟨row, rowMem, d, a, Or.inr
        (mem_of_afterReductionHeader (header ▸ List.mem_cons_self ..))⟩
    · rename_i d a rest header
      exact ⟨row, rowMem, d, a, Or.inl
        (mem_of_afterReductionHeader (header ▸ List.mem_cons_self ..))⟩
    · split at h
      · rename_i dst _ _
        cases hpad : f.blocks.val[dst.val]? with
        | none => simp [hpad] at h
        | some pad =>
          have padMem : pad ∈ f.blocks.val := List.mem_of_getElem? hpad
          simp only [hpad, Option.bind_some] at h
          split at h
          · rename_i d a rest header
            exact ⟨pad, padMem, d, a, Or.inl
              (mem_of_afterReductionHeader (header ▸ List.mem_cons_self ..))⟩
          · cases h
      · cases h
    · cases h

theorem instr_getException {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {d a : alloc.vec.Vec ssa.ValId} :
    instr f base entry (.Prim d .GetException a none) link = none := rfl

theorem instr_catchValue {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {d a : alloc.vec.Vec ssa.ValId} :
    instr f base entry (.Prim d .CatchValue a none) link = none := rfl

/-- Every instruction of a translated block is translated. -/
theorem block_instr_some {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {b : ssa.SsaBlock} {link : Link} {rows : List Block}
    (lowered : block f base entry localEntry b link = some rows) :
    ∀ i ∈ b.instrs.val, ∃ row, instr f base entry i link = some row := by
  unfold block at lowered
  cases hbody : List.mapM (fun i => instr f base entry i link) b.instrs.val with
  | none => simp [hbody] at lowered
  | some body => exact mapM_some_of_mem hbody

/-- A function that `function` translates has no handler block. -/
theorem function_noHandler {f : ssa.SsaFunction} {base : Nat}
    {localEntry : ssa.FuncId → Option Nat} {link : Link} {compiled : Array Block}
    (lowered : function f base localEntry link = some compiled) :
    ∀ e, handlerAt f e = none := by
  intro e
  cases hk : handlerAt f e with
  | none => rfl
  | some k =>
    exfalso
    obtain ⟨row, rowMem, d, a, landing⟩ := handlerAt_landing hk
    unfold function at lowered
    cases hentry : f.blocks.val.head? with
    | none => simp [hentry] at lowered
    | some entry =>
      cases hblocks : List.mapM (fun b => block f base entry.params.val localEntry b link)
          f.blocks.val with
      | none => simp [hentry, hblocks] at lowered
      | some blocks =>
        obtain ⟨rows, translated⟩ := mapM_some_of_mem hblocks row rowMem
        have each := block_instr_some translated
        rcases landing with member | member
        · obtain ⟨_, h⟩ := each _ member
          simp [instr_getException] at h
        · obtain ⟨_, h⟩ := each _ member
          simp [instr_catchValue] at h

theorem exceptionTarget_none {f : ssa.SsaFunction} {base : Nat}
    (noHandler : ∀ e, handlerAt f e = none) (e : ssa.BlockId) :
    exceptionTarget f base e = none := by
  simp [exceptionTarget, noHandler e]

/-! ## Instructions, blocks, functions, programs -/

/-- `instr` rejects every call with an exception edge. -/
theorem callEdge_none_of_instr {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {i : ssa.SsaInstr} {b : Block} (h : instr f base entry i link = some b) :
    callEdge i = none := by
  cases i with
  | CallDirect d id a e => cases e with
    | none => rfl
    | some e => simp [instr] at h
  | CallBif d m n a e => cases e with
    | none => rfl
    | some e => simp [instr] at h
  | CallApply d m n a e => cases e with
    | none => rfl
    | some e => simp [instr] at h
  | CallFun d fn a e => cases e with
    | none => rfl
    | some e => simp [instr] at h
  | Prim d op a e => cases e with
    | none => cases op <;> rfl
    | some e => cases op <;> first | rfl | simp [instr, prim] at h
  | _ => rfl

/-- Without handler blocks, `instrExt` matches `instr` wherever `instr` is defined. -/
theorem instrExt_of_instr {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {i : ssa.SsaInstr} {b : Block}
    (noHandler : ∀ e, handlerAt f e = none) (h : instr f base entry i link = some b) :
    instrExt names f base entry i link resume = some b := by
  have hce := callEdge_none_of_instr h
  have uncaught : (rawFailure i).bind (exceptionTarget f base) = none := by
    cases rawFailure i with
    | none => rfl
    | some e => exact exceptionTarget_none noHandler e
  unfold instrExt
  rw [hce]
  simp only [h]
  cases b with
  | prim body =>
    simp only [primitiveBlock, uncaught, lowerPrimitive]
  | control => rfl
  | ext => rfl

theorem bodyExt_of_mapM {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge}
    (noHandler : ∀ e, handlerAt f e = none) :
    ∀ {is : List ssa.SsaInstr} {rows : List Block},
      is.mapM (fun i => instr f base entry i link) = some rows →
      bodyExt names f base entry link resume is = some rows
  | [], _, e => by simpa [bodyExt] using e
  | i :: rest, _, e => by
    obtain ⟨row, rows, hrow, hrest, rfl⟩ := mapM_cons_some e
    simp [bodyExt, instrExt_of_instr noHandler hrow, bodyExt_of_mapM noHandler hrest]

theorem termExt_of_term {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {control : ssa.SsaTerm} {t : Term}
    (h : term f base entry (fun _ => none) control link = some t) :
    termExt f base entry control link = some t := by
  cases control <;> first | exact h | cases h

theorem termBlockExt_of_term {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {control : ssa.SsaTerm} {t : Term} {pc : Nat}
    (h : term f base entry (fun _ => none) control link = some t) :
    termBlockExt f base entry control link pc = some (.control t) := by
  have ext := termExt_of_term h
  cases control <;> first
    | (simp only [termBlockExt, ext, Option.map_some]; done)
    | cases h

theorem blockExt_of_block {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {b : ssa.SsaBlock} {index : Nat} {rows : List Block}
    (noHandler : ∀ e, handlerAt f e = none)
    (h : block f base entry (fun _ => none) b link = some rows) :
    blockExt names f base entry link b index = some rows := by
  unfold block at h
  cases hbody : List.mapM (fun i => instr f base entry i link) b.instrs.val with
  | none => simp [hbody] at h
  | some body =>
    cases hlast : term f base entry (fun _ => none) b.term link with
    | none => simp [hbody, hlast] at h
    | some last =>
      simp only [hbody, hlast, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.some.injEq] at h
      subst h
      simp [blockExt, bodyExt_of_mapM noHandler hbody, termBlockExt_of_term hlast]

/-- `functionExt` matches `function` wherever `function` is defined. -/
theorem functionExt_of_function {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {link : Link} {compiled : Array Block}
    (h : function f base (fun _ => none) link = some compiled) :
    functionExt names f base link = some compiled := by
  have noHandler := function_noHandler h
  unfold function at h
  cases hentry : f.blocks.val.head? with
  | none => simp [hentry] at h
  | some entry =>
    cases hblocks : List.mapM (fun b => block f base entry.params.val (fun _ => none) b link)
        f.blocks.val with
    | none => simp [hentry, hblocks] at h
    | some blocks =>
      simp only [hentry, hblocks, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.some.injEq] at h
      subst h
      have ext := zipIdx_mapM_of_mapM (n := 0)
        (h := fun (b, index) => blockExt names f base entry.params.val link b index)
        (fun b index rows translated => blockExt_of_block noHandler translated) hblocks
      simp [functionExt, hentry, ext]

theorem moduleCodeExt_of_moduleCode {p : ssa.SsaProgram} {link : Link} {m : Nat}
    {code : Nat × Array Block} (h : moduleCode p link m = some code) :
    moduleCodeExt p link m = some code := by
  unfold moduleCode at h
  cases hmembers : (moduleLayout p m).mapM
      (fun (fb : ssa.SsaFunction × Nat) => function fb.1 fb.2 (fun _ => none) link) with
  | none => simp [hmembers] at h
  | some members =>
    simp only [hmembers, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq] at h
    subst h
    have ext := mapM_mono
      (h := fun (fb : ssa.SsaFunction × Nat) => functionExt (.ofProgram p) fb.1 fb.2 link)
      (fun fb c translated => functionExt_of_function translated) hmembers
    simp [moduleCodeExt, ext]

/-- Wherever `program` is defined, `programExt` gives the same program. -/
theorem programExt_of_program {p : ssa.SsaProgram} {external : Exports} {code : Program}
    (h : program (funIndex := none) p external = some code) : programExt (funIndex := none) p external = some code := by
  unfold program at h
  cases hcode : ((p.functions.val.map (·.mod_atom.val)).eraseDups).mapM
      (moduleCode p (programLink (funIndex := none) p)) with
  | none => simp [hcode] at h
  | some rows =>
    simp only [hcode, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq] at h
    subst h
    have ext := mapM_mono (h := moduleCodeExt p (programLink (funIndex := none) p))
      (fun m c translated => moduleCodeExt_of_moduleCode translated) hcode
    simp only [programExt, ext, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq]
    congr 1

end BeamcProofs.Opt.Extracted.CoreToFullSsa

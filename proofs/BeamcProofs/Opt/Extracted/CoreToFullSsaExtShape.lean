import BeamcProofs.Opt.Extracted.CoreToFullSsaExtCode
import BeamcProofs.Opt.Extracted.FunctionShape

/-!
# The full-form translation succeeds by shape, up to runtime checks

`SameShape.function_some` says the reference translation of a function succeeds
whenever that of a function of the same shape does. This is the same fact for
`functionExt`, where two functions may also differ by runtime checks
(`RowsUpToChecks`): every row of `g` that is not a reduction or heap check is a
row of the same block of `f`, and a wait row of `g` ends its block, as it does in
any `f` that translates (`functionExt_waits`). Checks always translate
(`instrExt_check`). A row that names an exception edge also needs `handlerAt` to
agree, which `handlerAt_strip` gives for the reduction checks and
`handlerAt_strip_heap` for the heap checks.

`SameShape.functionExt_some` is the domain fact for inserting or removing
checks: if `functionExt f base link` is defined, so is `functionExt g base' next`
for any `next` that covers `link` (`LinkCovers`, as in `function_covers`).
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Internal

/-- A receive wait, which needs the resume edge of its block. -/
def isWait : ssa.SsaInstr → Bool
  | .RecvWait _ _ => true
  | _ => false

/-- `g` has the rows of `f` up to runtime checks. Each block of `g` has the
terminator of the same block of `f`, and its rows other than checks are rows of
that block; the entry blocks have the same parameters; and no wait row of `g` is
followed by another row. -/
structure RowsUpToChecks (f g : ssa.SsaFunction) : Prop where
  rows : ∀ (j : Nat) (rg : ssa.SsaBlock), g.blocks.val[j]? = some rg →
    ∃ rf, f.blocks.val[j]? = some rf ∧ rg.term = rf.term ∧
      ∀ i ∈ rg.instrs.val, isRuntimeCheck i = false → i ∈ rf.instrs.val
  entry : ∀ rf, f.blocks.val.head? = some rf → ∃ rg, g.blocks.val.head? = some rg ∧ rg.params = rf.params
  waitsLast : ∀ (j : Nat) (rg : ssa.SsaBlock), g.blocks.val[j]? = some rg →
    ∀ i ∈ rg.instrs.val.dropLast, isWait i = false

variable {f g : ssa.SsaFunction}

/-! ## Pieces -/

theorem SameShape.type_some (same : SameShape f g) {id : Nat} {ty : ssa.ValType}
    (found : f.val_types.val[id]? = some ty) : g.val_types.val[id]? = some ty := by
  rcases same.types id with eq | ⟨none_, _⟩
  · rw [eq, found]
  · rw [none_] at found; cases found

theorem SameShape.boolRep_some (same : SameShape f g) {dsts : List ssa.ValId} {r : Bool}
    (found : boolRep f dsts = some r) : boolRep g dsts = some r := by
  match dsts, found with
  | [], found => simp [boolRep] at found
  | [dst], found =>
    simp only [boolRep] at found ⊢
    cases ty : f.val_types.val[dst.val]? with
    | none => simp [ty] at found
    | some t => rw [same.type_some ty]; rw [ty] at found; exact found
  | _ :: _ :: _, found => simp [boolRep] at found

theorem exceptionTarget_some_of_handlers (handlers : ∀ e, handlerAt g e = handlerAt f e)
    {base base' : Nat} {e : ssa.BlockId} {t : ExceptionTarget}
    (found : exceptionTarget f base e = some t) : ∃ t', exceptionTarget g base' e = some t' := by
  unfold exceptionTarget at found ⊢
  rw [handlers]
  cases h : handlerAt f e with
  | none => simp [h] at found
  | some k => exact ⟨_, rfl⟩

theorem exceptionTarget_none_of_handlers (handlers : ∀ e, handlerAt g e = handlerAt f e)
    {base base' : Nat} {e : ssa.BlockId}
    (missing : exceptionTarget f base e = none) : exceptionTarget g base' e = none := by
  unfold exceptionTarget at missing ⊢
  rw [handlers]
  cases h : handlerAt f e with
  | none => rfl
  | some k => simp [h] at missing

/-- The fail-label BIF row translates by shape: it reads only the failure block's parameters. -/
theorem SameShape.bifFailure_some (same : SameShape f g) {base base' : Nat} {entry : List ssa.ValId}
    {ordinary : ssa.SsaInstr} {e : ssa.BlockId} {b : Block}
    (found : bifFailure f base entry ordinary e = some b) :
    ∃ b', bifFailure g base' entry ordinary e = some b' := by
  unfold bifFailure at found ⊢
  cases ordinary
  case CallBif dst m n args fail =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨failure, hc, -⟩ := found
    obtain ⟨y, hy⟩ := same.exit_some (base' := base') hc
    simp [hy]
  case Prim dsts op args fail =>
    cases op
    case Bif kind m n =>
      dsimp only at found ⊢
      cases hd : dsts.val with
      | nil => simp [hd] at found
      | cons dst rest =>
        cases rest with
        | cons _ _ => simp [hd] at found
        | nil =>
          simp only [hd, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
          obtain ⟨failure, hc, -⟩ := found
          obtain ⟨y, hy⟩ := same.exit_some (base' := base') hc
          simp [hd, hy]
    all_goals simp at found
  all_goals simp at found

/-- The call without its exception edge does not read the function, only its module. -/
theorem SameShape.instr_call (same : SameShape f g) {i ordinary : ssa.SsaInstr} {e : ssa.BlockId}
    (call : callEdge i = some (ordinary, e)) (base base' : Nat) (entry : List ssa.ValId) (link : Link) :
    instr g base' entry ordinary link = instr f base entry ordinary link := by
  unfold callEdge at call
  split at call <;> cases call <;> simp only [instr, same.modAtom]

theorem LinkCovers.refl (link : Link) : LinkCovers link link :=
  ⟨fun _ x found => ⟨x, found, by unfold SameCallee; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, rfl, rfl, rfl, rfl⟩

/-- The call without its exception edge still translates to a call under a covering link. -/
theorem SameShape.instr_call_covers (same : SameShape f g) {link next : Link} (cover : LinkCovers link next)
    {i ordinary : ssa.SsaInstr} {e : ssa.BlockId} (call : callEdge i = some (ordinary, e))
    {base base' : Nat} {entry : List ssa.ValId} {c : Term}
    (lowered : instr f base entry ordinary link = some (.control c)) :
    ∃ c', instr g base' entry ordinary next = some (.control c') := by
  rw [same.instr_call call base base' entry next]
  unfold callEdge at call
  split at call <;> cases call
  all_goals first
    | exact ⟨c, lowered⟩
    | (simp only [instr, Option.map_eq_some_iff] at lowered ⊢
       obtain ⟨t, ht, -⟩ := lowered
       obtain ⟨t', ht'⟩ := directCall_covers cover ht
       exact ⟨t', t', ht', rfl⟩)

theorem SameShape.resumeEdge_some (same : SameShape f g) {base base' : Nat} {entry : List ssa.ValId}
    {t : ssa.SsaTerm} {e : Edge} (found : resumeEdge f base entry t = some e) :
    ∃ e', resumeEdge g base' entry t = some e' := by
  cases t
  case Jump dst args =>
    show ∃ e', edge g base' entry dst args.val = some e'
    exact same.edge_some found
  all_goals simp [resumeEdge] at found

/-- A runtime check always translates. -/
theorem instrExt_check {names : ExtCtx} {base : Nat} {entry : List ssa.ValId}
    {i : ssa.SsaInstr} {link : Link} {r : Option Edge} (check : isRuntimeCheck i = true) :
    ∃ b, instrExt names f base entry i link r = some b := by
  cases i <;> simp [isRuntimeCheck] at check <;> exact ⟨_, rfl⟩

/-- A runtime check translates to a reduction check row or a heap safepoint row. -/
theorem instrExt_check_row {names : ExtCtx} {base : Nat} {entry : List ssa.ValId}
    {i : ssa.SsaInstr} {link : Link} {r : Option Edge} {b : Block} (check : isRuntimeCheck i = true)
    (lowered : instrExt names f base entry i link r = some b) :
    (∃ c, b = .control (.checkReductions c)) ∨ (∃ w, b = .prim ⟨.gcSafepoint w, [], [], none⟩) := by
  cases i <;> simp [isRuntimeCheck] at check
  · exact .inl ⟨_, (Option.some.inj lowered).symm⟩
  · exact .inr ⟨_, (Option.some.inj lowered).symm⟩

/-- A wait without a resume edge does not translate. -/
theorem instrExt_wait_none {names : ExtCtx} {base : Nat} {entry : List ssa.ValId}
    {i : ssa.SsaInstr} {link : Link} (wait : isWait i = true) :
    instrExt names f base entry i link none = none := by
  cases run : instrExt names f base entry i link none with
  | none => rfl
  | some row =>
    exfalso
    cases i <;> simp [isWait] at wait
    rename_i d t
    cases d <;> cases t <;> simp [instrExt, callEdge, instr] at run

/-! ## Rows -/

/-- **Rows translate by shape.** A row that translates in `f` translates in `g`,
given the resume edge whenever it is a wait that had one. -/
theorem SameShape.instrExt_some (same : SameShape f g) (handlers : ∀ e, handlerAt g e = handlerAt f e)
    {link next : Link} (cover : LinkCovers link next)
    {names : ExtCtx} {base base' : Nat} {entry : List ssa.ValId} {i : ssa.SsaInstr}
    {r r' : Option Edge} {b : Block}
    (lowered : instrExt names f base entry i link r = some b)
    (resumes : isWait i = true → r.isSome = true → r'.isSome = true) :
    ∃ b', instrExt names g base' entry i next r' = some b' := by
  unfold instrExt at lowered ⊢
  cases call : callEdge i with
  | some pair =>
    obtain ⟨ordinary, e⟩ := pair
    rw [call] at lowered
    try dsimp only at lowered ⊢
    cases ht : exceptionTarget f base e with
    | none =>
      rw [ht] at lowered
      rw [exceptionTarget_none_of_handlers handlers (base' := base') ht]
      exact same.bifFailure_some lowered
    | some t =>
      rw [ht] at lowered
      obtain ⟨t', ht'⟩ := exceptionTarget_some_of_handlers handlers (base' := base') ht
      rw [ht']
      try dsimp only at lowered ⊢
      cases hi : instr f base entry ordinary link with
      | none => rw [hi] at lowered; simp at lowered
      | some x =>
        rw [hi] at lowered
        cases x with
        | control c =>
          obtain ⟨c', hc'⟩ := same.instr_call_covers (base' := base') cover call hi
          rw [hc']
          exact ⟨_, rfl⟩
        | prim _ => simp at lowered
        | ext _ => simp at lowered
  | none =>
    rw [call] at lowered
    try dsimp only at lowered ⊢
    cases hg : instr g base' entry i next with
    | some x => cases x <;> exact ⟨_, rfl⟩
    | none =>
      cases hf : instr f base entry i link with
      | some x =>
        obtain ⟨_, covered⟩ := instr_covers cover hf
        obtain ⟨_, h⟩ := same.instr_some (base' := base') covered
        rw [hg] at h; cases h
      | none =>
        rw [hf] at lowered
        try dsimp only at lowered ⊢
        cases i
        case Prim dsts op args fail =>
          try dsimp only at lowered ⊢
          revert lowered
          generalize args.val = xs
          intro lowered
          split at lowered
          all_goals first
            | exact ⟨_, rfl⟩
            | exact ⟨_, lowered⟩
            | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at lowered
               obtain ⟨test, h1, boxed, h2, failure, h3, -⟩ := lowered
               obtain ⟨failure', h3'⟩ := same.exit_some (base' := base') h3
               simp [h1, same.boolRep_some h2, h3']; done)
            | (cases hp : primitiveWithOperands names op (xs.map (operand entry)) with
               | none => simp [hp] at lowered
               | some pair =>
                 obtain ⟨tr, ops⟩ := pair
                 cases hc : continuation f base fail with
                 | none => simp [hp, hc] at lowered
                 | some x =>
                   obtain ⟨y, hy⟩ := same.exit_some (base' := base') hc
                   simp [hp, hy]; done)
            | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at lowered
               obtain ⟨boxed, h2, -⟩ := lowered
               simp [same.boolRep_some h2]; done)
            | (exfalso; simp_all; done)
            | (split <;> first
                | exact ⟨_, rfl⟩
                | exact ⟨_, lowered⟩
                | (exfalso; simp_all; done)
                | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at lowered
                   obtain ⟨test, h1, boxed, h2, failure, h3, -⟩ := lowered
                   obtain ⟨failure', h3'⟩ := same.exit_some (base' := base') h3
                   simp [h1, same.boolRep_some h2, h3']; done)
                | (cases hp : primitiveWithOperands names op (xs.map (operand entry)) with
                   | none => simp [hp] at lowered
                   | some pair =>
                     obtain ⟨tr, ops⟩ := pair
                     cases hc : continuation f base fail with
                     | none => simp [hp, hc] at lowered
                     | some x =>
                       obtain ⟨y, hy⟩ := same.exit_some (base' := base') hc
                       simp [hp, hy]; done))
        case MakeCons => exact ⟨_, rfl⟩
        case RecvPeek msg flag =>
          try dsimp only at lowered ⊢
          revert lowered
          cases hm : f.val_types.val[msg.val]? <;> cases hfl : f.val_types.val[flag.val]? <;>
            intro lowered
          all_goals first
            | (simp at lowered; done)
            | (rw [same.type_some hm, same.type_some hfl]; exact ⟨_, lowered⟩)
        case RecvWait d t =>
          try dsimp only at lowered ⊢
          have wait : isWait (.RecvWait d t) = true := rfl
          cases d <;> cases t
          all_goals first
            | (simp at lowered; done)
            | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at lowered
               obtain ⟨ex, he, nx, hr, -⟩ := lowered
               obtain ⟨ex', he'⟩ := same.edge_some (base' := base') he
               obtain ⟨nx', hr'⟩ := Option.isSome_iff_exists.mp (resumes wait (by simp [hr]))
               simp [he', hr']; done)
            | (obtain ⟨nx', hr'⟩ := Option.isSome_iff_exists.mp (resumes wait (by
                 cases hr : r with
                 | none => simp [hr] at lowered
                 | some _ => rfl))
               simp [hr']; done)
        all_goals simp at lowered

/-- **Terminator rows translate by shape**, at any program point. -/
theorem SameShape.termBlockExt_some (same : SameShape f g) {link next : Link} (cover : LinkCovers link next)
    {base base' : Nat} {entry : List ssa.ValId}
    {control : ssa.SsaTerm} {pc pc' : Nat} {b : Block}
    (lowered : termBlockExt f base entry control link pc = some b) :
    ∃ b', termBlockExt g base' entry control next pc' = some b' := by
  cases control
  case Switch value kind cases target args =>
    simp only [termBlockExt, Option.bind_eq_bind, Option.bind_eq_some_iff] at lowered
    obtain ⟨lw, hl, fb, hf, -⟩ := lowered
    obtain ⟨fb', hf'⟩ := same.edge_some (base' := base') hf
    obtain ⟨lw', hl'⟩ := mapM_some_of_forall
      (f := fun (c : ssa.SwitchCase) => (edge g base' entry c.target c.args.val).map (switchKey c.key, ·))
      (xs := cases.val) (by
        intro c member
        obtain ⟨x, hx⟩ := mapM_mem_some hl member
        simp only [Option.map_eq_some_iff] at hx
        obtain ⟨e, he, -⟩ := hx
        obtain ⟨e', he'⟩ := same.edge_some (base' := base') he
        exact ⟨_, by rw [he']; rfl⟩)
    simp [termBlockExt, hl', hf']
  case Raise tag reason =>
    exact ⟨b, lowered⟩
  all_goals
    simp only [termBlockExt, termExt, Option.map_eq_some_iff] at lowered ⊢
    obtain ⟨t, ht, -⟩ := lowered
    obtain ⟨t1, ht1⟩ := term_covers cover ht
    obtain ⟨t', ht'⟩ := same.term_some (base' := base') ht1
    exact ⟨_, t', ht', rfl⟩

/-! ## Functions -/

private theorem forall₂_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y, R x y
  | _, _, .nil, _, member => by cases member
  | _, _, .cons head rest, x, member => by
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨_, head⟩
    · exact forall₂_left rest x member

/-- Each block of a translated function translates. -/
theorem functionExt_block {names : ExtCtx} {base : Nat} {link : Link} {code : Array Block}
    {entry : ssa.SsaBlock} (head : f.blocks.val.head? = some entry)
    (lowered : functionExt names f base link = some code) {j : Nat} {b : ssa.SsaBlock}
    (found : f.blocks.val[j]? = some b) :
    ∃ rows, blockExt names f base entry.params.val link b j = some rows := by
  obtain ⟨output, blocks, -⟩ := functionExt_run head lowered
  exact forall₂_left blocks (b, j) (List.mem_zipIdx_iff_getElem?.mpr found)

/-- In a function that translates, a wait row ends its block. -/
theorem functionExt_waits {names : ExtCtx} {base : Nat} {link : Link} {code : Array Block}
    (lowered : functionExt names f base link = some code) :
    ∀ (j : Nat) (b : ssa.SsaBlock), f.blocks.val[j]? = some b →
      ∀ i ∈ b.instrs.val.dropLast, isWait i = false := by
  intro j b found i member
  cases head : f.blocks.val.head? with
  | none => simp [functionExt, head] at lowered
  | some entry =>
    obtain ⟨rows, built⟩ := functionExt_block head lowered found
    obtain ⟨k, atK⟩ := List.getElem?_of_mem member
    rw [List.getElem?_dropLast] at atK
    split at atK
    · rename_i inside
      obtain ⟨row, -, translated⟩ := (blockExt_rows built).2.1 k i atK
      cases wait : isWait i
      · rfl
      · exfalso
        have none_ : resumeAt f base entry.params.val b k = none := by
          unfold resumeAt
          rw [if_neg (by omega)]
        rw [none_, instrExt_wait_none wait] at translated
        cases translated
    · cases atK

/-- A function that translates has its own rows up to checks. -/
theorem RowsUpToChecks.refl_of_lowered {names : ExtCtx} {base : Nat} {link : Link}
    {code : Array Block} (lowered : functionExt names f base link = some code) : RowsUpToChecks f f where
  rows _ rg found := ⟨rg, found, rfl, fun _ member _ => member⟩
  entry rf head := ⟨rf, head, rfl⟩
  waitsLast := functionExt_waits lowered

/-- **Functions translate by shape, up to runtime checks.** If `f` translates,
so does a function `g` of the same shape whose rows are those of `f` up to
runtime checks and whose handler landings are those of `f`, at any base and
under any link that covers the original one. The `handlers` premise has an
instance for the reduction strip policy (`handlerAt_strip_reductions`) and for
the heap policy (`handlerAt_strip_heap`). -/
theorem SameShape.functionExt_some (same : SameShape f g) (rows : RowsUpToChecks f g)
    (handlers : ∀ e, handlerAt g e = handlerAt f e) {link next : Link} (cover : LinkCovers link next)
    {names : ExtCtx} {base base' : Nat}
    {code : Array Block} (lowered : functionExt names f base link = some code) :
    ∃ code', functionExt names g base' next = some code' := by
  cases hf : f.blocks.val.head? with
  | none => simp [functionExt, hf] at lowered
  | some ef =>
    obtain ⟨eg, hg, params⟩ := rows.entry ef hf
    apply functionExt_of_rows hg
    · intro row rg k i atRow atK
      obtain ⟨rf, atF, term, kept⟩ := rows.rows row rg atRow
      obtain ⟨rowsF, builtF⟩ := functionExt_block hf lowered atF
      rw [params]
      cases check : isRuntimeCheck i
      · have member : i ∈ rf.instrs.val := kept i (List.mem_of_getElem? atK) check
        obtain ⟨k', atK'⟩ := List.getElem?_of_mem member
        obtain ⟨rowF, -, translated⟩ := (blockExt_rows builtF).2.1 k' i atK'
        refine same.instrExt_some handlers cover translated fun wait found => ?_
        have last : k + 1 = rg.instrs.val.length := by
          have inside := (List.getElem?_eq_some_iff.mp atK).1
          by_contra notLast
          have early : rg.instrs.val.dropLast[k]? = some i := by
            rw [List.getElem?_dropLast, if_pos (by omega)]
            exact atK
          have := rows.waitsLast row rg atRow i (List.mem_of_getElem? early)
          rw [wait] at this
          cases this
        unfold resumeAt at found ⊢
        rw [if_pos last, term]
        split at found
        · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp found
          obtain ⟨e', he'⟩ := same.resumeEdge_some (base' := base') he
          rw [he']
          rfl
        · simp at found
      · exact instrExt_check check
    · intro row rg atRow
      obtain ⟨rf, atF, term, -⟩ := rows.rows row rg atRow
      obtain ⟨rowsF, builtF⟩ := functionExt_block hf lowered atF
      simp only [blockExt, Option.bind_eq_bind, Option.bind_eq_some_iff] at builtF
      obtain ⟨body, -, last, hl, -⟩ := builtF
      rw [params, term]
      exact same.termBlockExt_some cover hl

end BeamcProofs.Opt.Extracted.CoreToFullSsa

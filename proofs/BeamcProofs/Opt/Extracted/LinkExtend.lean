import BeamcProofs.Opt.Extracted.CoreToFullSsaModuleLayout
/-
  Reference lowering under an extended link.

  A link that resolves every callee the old link resolves, to the same
  function and entry, and agrees on export ids, closures and literals,
  lowers every instruction, terminator, block and function that the old
  link lowers, to the same code (`function_extend`). Appending a function
  to the production arena extends the link this way.
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Internal

/-- `next` resolves every callee `link` resolves, and agrees on the rest. -/
structure LinkExtends (link next : Link) : Prop where
  callee : ∀ id x, link.callee id = some x → next.callee id = some x
  exportId : next.exportId = link.exportId
  funs : next.funs = link.funs
  literal : next.literal = link.literal
  funIndex : next.funIndex = link.funIndex := by rfl

theorem mapM_extend {α β : Type} {f g : α → Option β} {xs : List α} {ys : List β}
    (extends_ : ∀ x ∈ xs, ∀ y, f x = some y → g x = some y) (run : xs.mapM f = some ys) :
    xs.mapM g = some ys := by
  induction xs generalizing ys with
  | nil => simpa using run
  | cons x rest ih =>
    simp only [List.mapM_cons] at run ⊢
    cases hx : f x with
    | none => simp [hx] at run
    | some y =>
      cases hrest : rest.mapM f with
      | none => simp [hx, hrest] at run
      | some ys' =>
        simp only [hx, hrest, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at run
        subst run
        rw [extends_ x (List.mem_cons_self ..) y hx,
          ih (fun z member => extends_ z (List.mem_cons_of_mem _ member)) hrest]
        rfl

local elab "coreHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

open Lean Elab Tactic in
local elab "unfold_direct_call" : tactic => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let decl := mkIdent (Lean.mkPrivateNameCore moduleName (moduleName.append `directCall))
  evalTactic (← `(tactic| unfold $decl:ident at *))

theorem mapM_some_of_forall {α β : Type} {f : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, f x = some y) → ∃ ys, xs.mapM f = some ys
  | [], _ => ⟨[], rfl⟩
  | x :: rest, all => by
    obtain ⟨y, hy⟩ := all x (List.mem_cons_self ..)
    obtain ⟨ys, hys⟩ := mapM_some_of_forall (fun z member => all z (List.mem_cons_of_mem _ member))
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

theorem mapM_mem_some {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (run : xs.mapM f = some ys) {x : α} (member : x ∈ xs) : ∃ y, f x = some y := by
  induction xs generalizing ys with
  | nil => cases member
  | cons z rest ih =>
    simp only [List.mapM_cons] at run
    cases hz : f z with
    | none => simp [hz] at run
    | some y =>
      cases hrest : rest.mapM f with
      | none => simp [hz, hrest] at run
      | some ys' =>
        rcases List.mem_cons.mp member with rfl | later
        · exact ⟨y, hz⟩
        · exact ih hrest later

variable {link next : Link}

theorem directCall_extend (ext : LinkExtends link next) {caller : Nat} {entry : List ssa.ValId}
    {id : ssa.FuncId} {args : List ssa.ValId} {mode : CallMode} {t : Term}
    (lowered : (coreHelper% directCall) caller entry link id args mode = some t) :
    (coreHelper% directCall) caller entry next id args mode = some t := by
  unfold_direct_call
  cases hc : link.callee id with
  | none => simp [hc] at lowered
  | some x =>
    rw [ext.callee id x hc, ext.exportId]
    simpa [hc] using lowered

theorem instr_extend (ext : LinkExtends link next) {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {ins : ssa.SsaInstr} {b : Block}
    (lowered : instr f base entry ins link = some b) : instr f base entry ins next = some b := by
  cases ins
  case ConstLiteral dst id =>
    simp only [instr, ext.literal] at lowered ⊢
    exact lowered
  case CallDirect dsts id args fail =>
    cases fail with
    | none =>
      simp only [instr] at lowered ⊢
      cases hd : (coreHelper% directCall) f.mod_atom.val entry link id args.val
          (.keepMany (dsts.val.map (slot entry))) with
      | none => simp [hd] at lowered
      | some t => rw [directCall_extend ext hd]; simpa [hd] using lowered
    | some _ => simp [instr] at lowered
  case MakeFun dst id free =>
    simp only [instr] at lowered ⊢
    cases hc : link.callee id with
    | none => simp [hc] at lowered
    | some x =>
      have hck : next.closureKey = link.closureKey := by
        funext m i; simp only [Link.closureKey, ext.funIndex]
      rw [ext.callee id x hc, ext.funs, hck]
      simpa [hc] using lowered
  case CallBif _ _ _ _ fail => cases fail <;> exact lowered
  case CallApply _ _ _ _ fail => cases fail <;> exact lowered
  case CallFun _ _ _ fail => cases fail <;> exact lowered
  all_goals exact lowered

theorem term_extend (ext : LinkExtends link next) {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {term_ : ssa.SsaTerm} {t : Term}
    (lowered : term f base entry (fun _ => none) term_ link = some t) :
    term f base entry (fun _ => none) term_ next = some t := by
  cases term_
  case TailCallDirect callee args =>
    simp only [term] at lowered ⊢
    cases hc : link.callee callee with
    | none => simp [hc] at lowered
    | some x =>
      rw [ext.callee callee x hc]
      rw [hc] at lowered
      exact directCall_extend ext lowered
  all_goals exact lowered

theorem block_extend (ext : LinkExtends link next) {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {b : ssa.SsaBlock} {code : List Block}
    (lowered : block f base entry (fun _ => none) b link = some code) :
    block f base entry (fun _ => none) b next = some code := by
  unfold block at lowered ⊢
  cases hbody : b.instrs.val.mapM (fun i => instr f base entry i link) with
  | none => simp [hbody] at lowered
  | some body =>
    cases hlast : term f base entry (fun _ => none) b.term link with
    | none => simp [hbody, hlast] at lowered
    | some last =>
      rw [mapM_extend (fun i _ y h => instr_extend ext h) hbody, term_extend ext hlast]
      simpa [hbody, hlast] using lowered

/-- **Lowering under an extended link.** -/
theorem function_extend (ext : LinkExtends link next) {f : ssa.SsaFunction} {base : Nat}
    {code : Array Block} (lowered : function f base (fun _ => none) link = some code) :
    function f base (fun _ => none) next = some code := by
  unfold function at lowered ⊢
  cases hentry : f.blocks.val.head? with
  | none => simp [hentry] at lowered
  | some entry =>
    simp only [hentry, Option.bind_eq_bind, Option.bind_some] at lowered ⊢
    cases hblocks : f.blocks.val.mapM (fun b => block f base entry.params.val (fun _ => none) b link) with
    | none => simp [hblocks] at lowered
    | some blocks =>
      rw [mapM_extend (fun b _ y h => block_extend ext h) hblocks]
      simpa [hblocks] using lowered


/-- A callee resolved to a function with the same call header. -/
def SameCallee (x y : ssa.SsaFunction × Nat) : Prop :=
  y.1.mod_atom = x.1.mod_atom ∧ y.1.fun_atom = x.1.fun_atom ∧ y.1.conv = x.1.conv ∧
    y.1.param_types = x.1.param_types ∧ y.1.ret_types = x.1.ret_types

/-- `next` resolves every callee `link` resolves, to a function with the
same call header at any entry, and agrees on export ids, closure
signatures and literals. -/
structure LinkCovers (link next : Link) : Prop where
  callee : ∀ id x, link.callee id = some x → ∃ y, next.callee id = some y ∧ SameCallee x y
  exportId : next.exportId = link.exportId
  funs : funSignatures next.funs = funSignatures link.funs
  literal : next.literal = link.literal
  funIndex : next.funIndex = link.funIndex := by rfl

theorem directCall_covers (cover : LinkCovers link next) {caller : Nat} {entry : List ssa.ValId}
    {id : ssa.FuncId} {args : List ssa.ValId} {mode : CallMode} {t : Term}
    (lowered : (coreHelper% directCall) caller entry link id args mode = some t) :
    ∃ t', (coreHelper% directCall) caller entry next id args mode = some t' := by
  unfold_direct_call
  cases hc : link.callee id with
  | none => simp [hc] at lowered
  | some x =>
    obtain ⟨y, hy, modAtom, funAtom, conv, params, results⟩ := cover.callee id x hc
    obtain ⟨c, pc⟩ := x
    obtain ⟨c', pc'⟩ := y
    simp only at modAtom funAtom conv params results
    simp only [hc, Option.bind_eq_bind, Option.bind_some] at lowered
    simp only [hy, Option.bind_eq_bind, Option.bind_some, modAtom, funAtom, conv, params, results, cover.exportId]
    cases mode <;> cases hconv : c.conv <;> by_cases hm : c.mod_atom.val = caller <;> simp_all
    all_goals
      cases hp : List.mapM (coreHelper% callRep) c.param_types.val <;> simp_all

theorem instr_covers (cover : LinkCovers link next) {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {ins : ssa.SsaInstr} {b : Block}
    (lowered : instr f base entry ins link = some b) : ∃ b', instr f base entry ins next = some b' := by
  cases ins
  case ConstLiteral dst id =>
    simp only [instr, cover.literal] at lowered ⊢
    exact ⟨b, lowered⟩
  case CallDirect dsts id args fail =>
    cases fail with
    | none =>
      simp only [instr] at lowered ⊢
      cases hd : (coreHelper% directCall) f.mod_atom.val entry link id args.val
          (.keepMany (dsts.val.map (slot entry))) with
      | none => simp [hd] at lowered
      | some t =>
        obtain ⟨t', ht'⟩ := directCall_covers cover hd
        simp [ht']
    | some _ => simp [instr] at lowered
  case MakeFun dst id free =>
    simp only [instr, Option.bind_eq_bind] at lowered ⊢
    cases hc : link.callee id with
    | none => simp [hc] at lowered
    | some x =>
      obtain ⟨y, hy, modAtom, _⟩ := cover.callee id x hc
      obtain ⟨c, pc⟩ := x
      obtain ⟨c', pc'⟩ := y
      simp only at modAtom
      simp only [hc, Option.bind_some] at lowered
      simp only [hy, Option.bind_some, modAtom]
      have hck : next.closureKey = link.closureKey := by
        funext m i; simp only [Link.closureKey, cover.funIndex]
      rw [hck]
      cases hf : link.funs c.mod_atom.val (link.closureKey c.mod_atom.val id.val) with
      | none => simp [hf] at lowered
      | some e =>
        have signature := congrFun (congrFun cover.funs c.mod_atom.val) (link.closureKey c.mod_atom.val id.val)
        simp only [funSignatures, hf, Option.map_some] at signature
        cases hf' : next.funs c.mod_atom.val (link.closureKey c.mod_atom.val id.val) with
        | none => rw [hf'] at signature; cases signature
        | some e' =>
          rw [hf'] at signature
          have same : e'.signature = e.signature := Option.some.inj signature
          simp only [hf, Option.bind_some] at lowered
          simp only [Option.bind_some, same]
          split at lowered
          · simp_all
          · cases lowered
  case CallBif _ _ _ _ fail => cases fail <;> exact ⟨b, lowered⟩
  case CallApply _ _ _ _ fail => cases fail <;> exact ⟨b, lowered⟩
  case CallFun _ _ _ fail => cases fail <;> exact ⟨b, lowered⟩
  all_goals exact ⟨b, lowered⟩

theorem term_covers (cover : LinkCovers link next) {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {term_ : ssa.SsaTerm} {t : Term}
    (lowered : term f base entry (fun _ => none) term_ link = some t) :
    ∃ t', term f base entry (fun _ => none) term_ next = some t' := by
  cases term_
  case TailCallDirect callee args =>
    simp only [term] at lowered ⊢
    cases hc : link.callee callee with
    | none => simp [hc] at lowered
    | some x =>
      obtain ⟨y, hy, _⟩ := cover.callee callee x hc
      rw [hy]
      rw [hc] at lowered
      exact directCall_covers cover lowered
  all_goals exact ⟨t, lowered⟩

/-- **Lowering under a covering link.** -/
theorem function_covers (cover : LinkCovers link next) {f : ssa.SsaFunction} {base : Nat}
    {code : Array Block} (lowered : function f base (fun _ => none) link = some code) :
    ∃ code', function f base (fun _ => none) next = some code' := by
  unfold function at lowered ⊢
  cases hentry : f.blocks.val.head? with
  | none => simp [hentry] at lowered
  | some entry =>
    simp only [hentry, Option.bind_eq_bind, Option.bind_some] at lowered ⊢
    cases hblocks : f.blocks.val.mapM (fun b => block f base entry.params.val (fun _ => none) b link) with
    | none => simp [hblocks] at lowered
    | some blocks =>
      obtain ⟨blocks', run⟩ := mapM_some_of_forall
        (f := fun b => block f base entry.params.val (fun _ => none) b next)
        (xs := f.blocks.val) (by
          intro b member
          obtain ⟨code, built⟩ := mapM_mem_some hblocks member
          unfold block at built ⊢
          cases hbody : b.instrs.val.mapM (fun i => instr f base entry.params.val i link) with
          | none => simp [hbody] at built
          | some body =>
            cases hlast : term f base entry.params.val (fun _ => none) b.term link with
            | none => simp [hbody, hlast] at built
            | some last =>
              obtain ⟨body', run'⟩ := mapM_some_of_forall (f := fun i => instr f base entry.params.val i next)
                (xs := b.instrs.val) (fun i member => by
                  obtain ⟨c, hc⟩ := mapM_mem_some hbody member
                  exact instr_covers cover hc)
              obtain ⟨last', hlast'⟩ := term_covers cover hlast
              exact ⟨body' ++ [Block.control last'], by simp [run', hlast']⟩)
      simp [run]

end BeamcProofs.Opt.Extracted.CoreToFullSsa

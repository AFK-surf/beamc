import Batteries.Tactic.OpenPrivate
import BeamcProofs.Opt.Extracted.CoreToFullSsa

/-!
**The reference translation on F0 rows** (C3, `REFERENCE-F0`). A program whose functions are
nonempty and whose rows are the ones the lifter emits for the F0 fragment after compaction
(constants typed `Term`, a module literal's constant of a literal the link resolves, `line`,
reduction checks, a `send`, a builtin call or `+`, `-`, `*` with no failure edge; `Return`, an arity-correct `Jump`, a builtin
or `apply` tail call, a direct tail call to a linked boxed callee, `Unreachable`), and the closure
rows of the funs/apply package (`MakeFun`, a non-raising `CallFun` / `CallApply`, `TailCallFun`), is
in the domain of `CoreToFullSsa.program`, for any `external`. Three rows read the program link:
`MakeFun` (its callee's entry and capture count, the `RefInstr` condition), a direct tail call,
which lowers through `directCall … .tail` and needs the callee in `link.callee`, boxed, with the
call's arity, and in the caller's module or exported under its own id (`DirectTailOk`), and a
non-tail direct call with one result (`DirectCallOk`: the same callee, returning one value).
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa
open private smallValue valueType placeFunctions moduleLayout moduleCode directCall arith continuation
  from BeamcProofs.Opt.Extracted.CoreToFullSsa

/-- A direct tail call of `f` the reference translation accepts under `link`: exactly when
`directCall f.mod_atom.val _ link c args .tail` answers (a boxed linked callee of the call's arity,
in the caller's module, or exported under its own id). -/
def DirectTailOk (link : Link) (f : ssa.SsaFunction) (c : ssa.FuncId) (args : List ssa.ValId) : Prop :=
  ∃ g pc, link.callee c = some (g, pc) ∧ g.conv = .Boxed ∧ g.param_types.val.length = args.length ∧
    (g.mod_atom.val = f.mod_atom.val ∨ link.exportId g.mod_atom.val g.fun_atom.val args.length = some c)

/-- A non-tail direct call of `f` with one result the reference translation accepts under `link`:
a callee `DirectTailOk` accepts, returning one value (`directCall … (.keepMany [dst])`). -/
def DirectCallOk (link : Link) (f : ssa.SsaFunction) (c : ssa.FuncId) (args : List ssa.ValId) : Prop :=
  DirectTailOk link f c args ∧ ∀ g pc, link.callee c = some (g, pc) → g.ret_types.val.length = 1

/-- An instruction the reference translation accepts under the link `link`. A closure creation
names a function of the link whose closure entry captures exactly the free values given; a
non-tail direct call names a callee `DirectCallOk` accepts. -/
def RefInstr (link : Link) (f : ssa.SsaFunction) : ssa.SsaInstr → Prop
  | .ConstSmall dst _ => f.val_types.val[dst.val]? = some .Term
  | .ConstLiteral dst id => f.val_types.val[dst.val]? = some .Term ∧ (link.literal id.val).isSome
  | .ConstAtom _ _ | .ConstNil _ | .Line _ | .RedsCheck _ | .HeapCheck _ | .ConsHead _ _ => True
  | .ConsTail _ _ | .MakeTuple _ _ _ | .TupleGet _ _ _ => True
  | .Send _ _ _ _ => True
  | .CallFun _ _ _ none | .CallApply _ _ _ _ none => True
  | .CallBif _ _ _ _ none | .Add _ _ _ none | .Sub _ _ _ none | .Mul _ _ _ none => True
  | .MakeFun _ id free => ∃ callee pc fnEntry, link.callee id = some (callee, pc) ∧
      link.funs callee.mod_atom.val (link.closureKey callee.mod_atom.val id.val) = some fnEntry ∧
      fnEntry.signature.captures = free.val.length
  | .CallDirect dsts c args none => dsts.val.length = 1 ∧ DirectCallOk link f c args.val
  | _ => False

/-- A terminator the reference translation accepts under `link`. -/
def RefTerm (link : Link) (f : ssa.SsaFunction) : ssa.SsaTerm → Prop
  | .Return _ | .TailCallBif _ _ _ | .TailCallApply _ _ _ | .TailCallFun _ _ | .Unreachable => True
  | .Jump t args => ∃ b, f.blocks.val[t.val]? = some b ∧ b.params.val.length = args.val.length
  | .Branch _ yes ys no ns =>
    (∃ b, f.blocks.val[yes.val]? = some b ∧ b.params.val.length = ys.val.length) ∧
      ∃ b, f.blocks.val[no.val]? = some b ∧ b.params.val.length = ns.val.length
  | .TailCallDirect c args => DirectTailOk link f c args.val
  | _ => False

/-- A block of an F0 function the reference translation accepts. -/
def RefBlock (link : Link) (f : ssa.SsaFunction) (b : ssa.SsaBlock) : Prop :=
  (∀ ins ∈ b.instrs.val, RefInstr link f ins) ∧ RefTerm link f b.term

/-- A function the reference translation accepts. -/
def RefFunction (link : Link) (f : ssa.SsaFunction) : Prop :=
  f.blocks.val ≠ [] ∧ ∀ b ∈ f.blocks.val, RefBlock link f b

theorem mapM_isSome {α β : Type} {g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, (g x).isSome) → ∃ ys, xs.mapM g = some ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, all => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (all x List.mem_cons_self)
    obtain ⟨ys, hys⟩ := mapM_isSome (xs := xs) (fun z hz => all z (List.mem_cons_of_mem _ hz))
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

theorem instr_isSome {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {ins : ssa.SsaInstr} (ok : RefInstr link f ins) : (instr f base entry ins link).isSome := by
  cases ins <;> try simp only [RefInstr] at ok
  case ConstSmall dst n =>
    simp [instr, smallValue, valueType, ok]
  case ConstLiteral dst id =>
    obtain ⟨typed, linked⟩ := ok
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp linked
    simp [instr, valueType, typed, hv]
  case CallFun dst fn args fail =>
    cases fail with
    | none => simp [instr]
    | some _ => simp [RefInstr] at ok
  case CallApply dst m fn args fail =>
    cases fail with
    | none => simp [instr]
    | some _ => simp [RefInstr] at ok
  case CallBif dst m n args fail =>
    cases fail with
    | none => simp [instr]
    | some _ => simp [RefInstr] at ok
  case Add dst lhs rhs fail =>
    cases fail with
    | none => simp [instr, arith, continuation]
    | some _ => simp [RefInstr] at ok
  case Sub dst lhs rhs fail =>
    cases fail with
    | none => simp [instr, arith, continuation]
    | some _ => simp [RefInstr] at ok
  case Mul dst lhs rhs fail =>
    cases fail with
    | none => simp [instr, arith, continuation]
    | some _ => simp [RefInstr] at ok
  case MakeFun dst id free =>
    obtain ⟨callee, pc, fnEntry, calleeAt, funsAt, captures⟩ := ok
    simp [instr, calleeAt, funsAt, captures]
  case CallDirect dsts c args exc =>
    cases exc
    · simp only [RefInstr] at ok
      obtain ⟨one, ⟨g, pc, resolved, conv, arity, home⟩, returns⟩ := ok
      have ret := returns g pc resolved
      have ret' : g.ret_types.val.length = (dsts.val.map (slot entry)).length := by
        rw [List.length_map, one, ret]
      rcases home with same | exported
      · simp [instr, directCall, resolved, conv, arity, same, ret']
      · by_cases same : g.mod_atom.val = f.mod_atom.val
        · simp [instr, directCall, resolved, conv, arity, same, ret']
        · simp [instr, directCall, resolved, conv, arity, same, exported, ret']
    · simp only [RefInstr] at ok
  all_goals simp [instr]

theorem term_isSome {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {link : Link} {t : ssa.SsaTerm} (ok : RefTerm link f t) :
    (term f base entry localEntry t link).isSome := by
  cases t <;> simp only [RefTerm] at ok
  case Jump target args =>
    obtain ⟨b, at', arity⟩ := ok
    simp [term, edge, at', arity]
  case Branch cond yes ys no ns =>
    obtain ⟨⟨b, at', arity⟩, ⟨b', at'', arity'⟩⟩ := ok
    simp [term, edge, at', arity, at'', arity']
  case TailCallDirect c args =>
    obtain ⟨g, pc, resolved, conv, arity, home⟩ := ok
    rcases home with same | exported
    · simp [term, directCall, resolved, conv, arity, same]
    · by_cases same : g.mod_atom.val = f.mod_atom.val
      · simp [term, directCall, resolved, conv, arity, same]
      · simp [term, directCall, resolved, conv, arity, same, exported]
  all_goals simp [term]

theorem block_isSome {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {link : Link} {b : ssa.SsaBlock} (ok : RefBlock link f b) :
    (block f base entry localEntry b link).isSome := by
  obtain ⟨body, bodyRun⟩ := mapM_isSome (g := fun i => instr f base entry i link)
    (fun i member => instr_isSome (ok.1 i member))
  obtain ⟨last, lastRun⟩ := Option.isSome_iff_exists.mp
    (term_isSome (base := base) (entry := entry) (localEntry := localEntry) (link := link) ok.2)
  simp [block, bodyRun, lastRun]

theorem function_isSome {f : ssa.SsaFunction} {base : Nat} {localEntry : ssa.FuncId → Option Nat}
    {link : Link} (ok : RefFunction link f) : (function f base localEntry link).isSome := by
  obtain ⟨nonempty, rows⟩ := ok
  cases hentry : f.blocks.val with
  | nil => exact absurd hentry nonempty
  | cons entry rest =>
    obtain ⟨blocks, run⟩ := mapM_isSome (xs := f.blocks.val)
      (g := fun b => block f base entry.params.val localEntry b link)
      (fun b member => block_isSome (rows b member))
    rw [hentry] at run
    unfold function
    rw [hentry]
    simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some]
    rw [run]
    rfl

theorem placeFunctions_mem {fs : List ssa.SsaFunction} :
    ∀ {pc : Nat} {g : ssa.SsaFunction} {b : Nat}, (g, b) ∈ placeFunctions fs pc → g ∈ fs := by
  induction fs with
  | nil => intro _ _ _ h; simp [placeFunctions] at h
  | cons f rest ih =>
    intro pc g b h
    simp only [placeFunctions, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- **`REFERENCE-F0`, the translation part.** A program all of whose functions the reference
translation accepts row by row under the program's own link is in the domain of
`CoreToFullSsa.program`, whatever `external`. -/
theorem program_isSome {p : ssa.SsaProgram} (external : Exports)
    (ok : ∀ f ∈ p.functions.val, RefFunction (programLink (funIndex := none) p) f) : (program (funIndex := none) p external).isSome := by
  have modules : ∀ m ∈ (p.functions.val.map (·.mod_atom.val)).eraseDups,
      (moduleCode p (programLink (funIndex := none) p) m).isSome := by
    intro m _
    obtain ⟨members, run⟩ := mapM_isSome (xs := moduleLayout p m)
      (g := fun fb => function fb.1 fb.2 (fun _ => none) (programLink (funIndex := none) p))
      (fun fb member => by
        obtain ⟨g, b⟩ := fb
        have inFiltered := placeFunctions_mem (fs := p.functions.val.filter
          (fun f => f.mod_atom.val == m)) (pc := 0) member
        exact function_isSome (ok g (List.mem_filter.mp inFiltered).1))
    simp [moduleCode, run]
  obtain ⟨code, run⟩ := mapM_isSome modules
  simp [program, run]

theorem program_some {p : ssa.SsaProgram} (external : Exports)
    (ok : ∀ f ∈ p.functions.val, RefFunction (programLink (funIndex := none) p) f) : ∃ std, program (funIndex := none) p external = some std :=
  Option.isSome_iff_exists.mp (program_isSome external ok)

end BeamcProofs.Opt.Extracted.CoreToFullSsa

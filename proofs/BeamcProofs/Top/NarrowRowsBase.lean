import BeamcProofs.Top.NarrowEmittedRows
import BeamcProofs.Sim.BeamToSsa.LiftEmissionEffectsBase

/-!
# Automation for `NInstrLoose` / `NTerm` preservation across `FnLift`

Defines `NInstrLoose` (matching `NarrowEmit` + `NoArithExc`, while leaving `Prim` open so
`exc_edge` needs no `hstack` / `Certified` / `fits` premise; `NarrowFacts.primRowsNarrow_of_narrow`
refines every surviving `Prim` to `NarrowPrim` after compaction).

Provides `HoldsN`, `narrow_effects`, and core `WorkerN` / `FinishN` lemmas mirroring
`LiftNarrowRowsBase`.
-/

namespace BeamcProofs.Top.NarrowRowsBase

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftNarrowCompact (NarrowEmit NarrowTermOut)
open BeamcProofs.Top.NarrowRowsLift (NoArithExc)

/-- Instruction invariant preserved unconditionally by `FnLift`. Every surviving `Prim` is
upgraded to `NarrowPrim` by `NarrowFacts.primRowsNarrow_of_narrow` after compaction. -/
def NInstrLoose : ssa.SsaInstr → Prop
  | .ConstSmall _ _ | .ConstAtom _ _ | .ConstNil _ | .ConstLiteral _ _ | .Line _ | .RedsCheck _
  | .HeapCheck _ | .ConsHead _ _ | .ConsTail _ _ | .MakeCons _ _ _ | .MakeTuple _ _ _
  | .TupleGet _ _ _ => True
  | .Prim _ _ _ _ => True
  | .CallDirect dsts _ _ _ => dsts.val.length = 1
  | .MakeFun _ _ _ => True
  | .CallFun _ _ _ _ | .CallApply _ _ _ _ _ | .CallBif _ _ _ _ _ => True
  | .Send _ _ _ _ => True
  | .Add _ _ _ none | .Sub _ _ _ none | .Mul _ _ _ none => True
  | _ => False

/-- Terminator invariant matching `NarrowTermOut (fun _ _ => True)`. -/
abbrev NTermLoose : ssa.SsaTerm → Prop :=
  NarrowTermOut (fun _ _ => True)

/-- Every `NInstrLoose` satisfies `NoArithExc`. -/
theorem noArithExc_of_loose {ins : ssa.SsaInstr} (h : NInstrLoose ins) : NoArithExc ins := by
  cases ins <;> try (simp_all [NInstrLoose, NoArithExc])
  case Add _ _ _ exc => cases exc <;> simp_all [NInstrLoose, NoArithExc]
  case Sub _ _ _ exc => cases exc <;> simp_all [NInstrLoose, NoArithExc]
  case Mul _ _ _ exc => cases exc <;> simp_all [NInstrLoose, NoArithExc]

/-- Every `NInstrLoose` whose `Prim`s satisfy `NarrowPrim` satisfies `NarrowEmit`. -/
theorem narrowEmit_of_loose {ins : ssa.SsaInstr} (h : NInstrLoose ins)
    (prim : ∀ d op args exc, ins = .Prim d op args exc → LiftNarrowCompact.NarrowPrim op) :
    NarrowEmit (fun _ _ => True) (fun _ _ => True) ins := by
  cases ins <;> simp_all [NInstrLoose, NarrowEmit]

/-- Block-list invariant for `NInstrLoose` / `NTermLoose`. -/
def NRowsLoose (blocks : List ssa.SsaBlock) : Prop :=
  ∀ (k : Nat) (blk : ssa.SsaBlock), blocks[k]? = some blk →
    (∀ ins ∈ blk.instrs.val, NInstrLoose ins) ∧ NTermLoose blk.term

/-- State-level invariant on `FnLift`. -/
def NGoodLoose (s : FnLift) : Prop :=
  NRowsLoose s.blocks.val

theorem nRowsLoose_set_instrs {l : List ssa.SsaBlock} {i : Nat} {row next : ssa.SsaBlock}
    (rows : NRowsLoose l) (found : l[i]? = some row)
    (instrs : ∀ ins ∈ next.instrs.val, NInstrLoose ins)
    (term : next.term = row.term) : NRowsLoose (l.set i next) := by
  intro k blk atK
  by_cases same : k = i
  · subst same
    have inside := (List.getElem?_eq_some_iff.mp found).1
    rw [List.getElem?_set_self inside] at atK
    obtain rfl := Option.some.inj atK
    exact ⟨instrs, term ▸ (rows k row found).2⟩
  · rw [List.getElem?_set_ne (Ne.symm same)] at atK
    exact rows k blk atK

theorem nRowsLoose_set_term {l : List ssa.SsaBlock} {i : Nat} {row : ssa.SsaBlock} {t : ssa.SsaTerm}
    (rows : NRowsLoose l) (found : l[i]? = some row) (allowed : NTermLoose t) :
    NRowsLoose (l.set i { row with term := t }) := by
  intro k blk atK
  by_cases same : k = i
  · subst same
    have inside := (List.getElem?_eq_some_iff.mp found).1
    rw [List.getElem?_set_self inside] at atK
    obtain rfl := Option.some.inj atK
    exact ⟨(rows k row found).1, allowed⟩
  · rw [List.getElem?_set_ne (Ne.symm same)] at atK
    exact rows k blk atK

theorem nRowsLoose_append {l : List ssa.SsaBlock} {row : ssa.SsaBlock}
    (rows : NRowsLoose l)
    (instrs : ∀ ins ∈ row.instrs.val, NInstrLoose ins)
    (term : NTermLoose row.term) : NRowsLoose (l ++ [row]) := by
  intro k blk atK
  by_cases lt : k < l.length
  · rw [List.getElem?_append_left lt] at atK
    exact rows k blk atK
  · rw [List.getElem?_append_right (by omega)] at atK
    have heq : k - l.length = 0 := by
      have := (List.getElem?_eq_some_iff.mp atK).1
      simp at this; omega
    rw [heq] at atK
    obtain rfl := Option.some.inj atK
    exact ⟨instrs, term⟩

/-- Remapping an instruction's edge preserves `NInstrLoose`. -/
theorem set_instr_edge_loose {ins ins' : ssa.SsaInstr} {map : Slice U32}
    (hok : NInstrLoose ins) (run : ssa.verify.set_instr_edge ins map = ok ins') :
    NInstrLoose ins' := by
  cases ins <;>
    try (simp only [ssa.verify.set_instr_edge] at run; obtain rfl := Result.ok_injective run; exact hok)
  case CallDirect dsts c args exc =>
    simp only [ssa.verify.set_instr_edge] at run
    cases exc with
    | none => obtain rfl := Result.ok_injective run; exact hok
    | some _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      exact hok
  case Add dst l r exc =>
    cases exc with
    | none => simp only [ssa.verify.set_instr_edge] at run; obtain rfl := Result.ok_injective run; trivial
    | some _ => exact False.elim hok
  case Sub dst l r exc =>
    cases exc with
    | none => simp only [ssa.verify.set_instr_edge] at run; obtain rfl := Result.ok_injective run; trivial
    | some _ => exact False.elim hok
  case Mul dst l r exc =>
    cases exc with
    | none => simp only [ssa.verify.set_instr_edge] at run; obtain rfl := Result.ok_injective run; trivial
    | some _ => exact False.elim hok
  case UnboxI64 | IntDiv | IntRem | RecvWait => simp [NInstrLoose] at hok
  all_goals
    rename_i exc
    cases exc with
    | none =>
      simp only [ssa.verify.set_instr_edge] at run
      obtain rfl := Result.ok_injective run
      exact hok
    | some _ =>
      simp only [ssa.verify.set_instr_edge] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      exact hok

private theorem remap_instrs_loose {map : alloc.vec.Vec U32}
    {instrs result : alloc.vec.Vec ssa.SsaInstr}
    (rows : ∀ ins ∈ instrs.val, NInstrLoose ins)
    (run : ssa.verify.compact_and_mark_loops_core_loop1_loop0 map instrs 0#usize = ok result) :
    ∀ ins ∈ result.val, NInstrLoose ins := by
  unfold ssa.verify.compact_and_mark_loops_core_loop1_loop0 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun state : alloc.vec.Vec ssa.SsaInstr × Usize =>
      ∀ ins ∈ state.1.val, NInstrLoose ins)
    (fun result => ∀ ins ∈ result.val, NInstrLoose ins)
    ?_ ?_ _ _ rows run
  · rintro ⟨cur, j⟩ next kept step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨si, back⟩, siAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ siAt
      obtain ⟨si', edgeRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have siOk : NInstrLoose si' :=
        set_instr_edge_loose (kept _ (List.getElem_mem inside)) edgeRun
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      intro ins mem
      change ins ∈ (cur.set j si').val at mem
      rw [alloc.vec.Vec.set_val_eq] at mem
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact kept ins old
      · exact siOk
    · cases Result.ok_injective step
  · rintro ⟨cur, j⟩ final kept step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact kept

theorem header_loose {flag : Bool} {instrs : List ssa.SsaInstr}
    (rows : ∀ ins ∈ instrs, NInstrLoose ins) :
    ∀ ins ∈ BeamcProofs.Opt.Extracted.LiftCompaction.headerInstructions flag instrs, NInstrLoose ins := by
  unfold BeamcProofs.Opt.Extracted.LiftCompaction.headerInstructions
  split
  · split
    · exact rows
    · intro ins member
      rcases List.mem_cons.mp member with rfl | rest
      · trivial
      · exact rows ins rest
  · exact rows

/-- Compaction preserves `NInstrLoose` and `NTermLoose`. -/
theorem compacted_loose {source output : alloc.vec.Vec ssa.SsaBlock}
    (fits : source.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok output))
    (rows : NRowsLoose source.val) :
    ∀ final ∈ output.val,
      (∀ ins ∈ final.instrs.val, NInstrLoose ins) ∧ NTermLoose final.term := by
  obtain ⟨_, ids, _, beforeHeaders, _, size, _, _, number, layout, _, marks⟩ :=
    BeamcProofs.Opt.Extracted.LiftLayout.compact_and_mark_loop_layout fits run
  intro final member
  obtain ⟨r, atR⟩ := List.getElem?_of_mem member
  have rInside := (List.getElem?_eq_some_iff.mp atR).1
  obtain ⟨idsLength, _, _⟩ := BeamcProofs.Opt.Extracted.LiftNumbering.compact_ids_rank number
  rw [BeamcProofs.Ssa.deref_val] at idsLength
  have beforeInside : r < beforeHeaders.val.length := by rw [← marks.1]; exact rInside
  have rankBound : r < BeamcProofs.Opt.Extracted.LiftNumbering.reachableRank ids.val ids.val.length := by
    rw [idsLength, size, ← layout.1]; exact beforeInside
  obtain ⟨k, _, kInside, present, rank⟩ :=
    BeamcProofs.Opt.Extracted.LiftNumbering.rank_origin ids.val ids.val.length (le_refl _) r rankBound
  cases idAt : ids.val[k]? with
  | none => simp [idAt] at present
  | some id =>
    have idPresent : id ≠ ssa.verify.NONE := by simpa [idAt] using present
    have kSource : k < source.val.length := by rw [← size, ← idsLength]; exact kInside
    obtain ⟨moved, atMoved, remapped⟩ :=
      layout.2 k (by rw [← size, ← idsLength]; exact kInside) id source.val[k] idAt idPresent
        (List.getElem?_eq_getElem kSource)
    rw [rank] at atMoved
    obtain ⟨result, flag, atResult, _, shape, instructions⟩ := marks.2 _ _ atMoved
    obtain rfl : result = final := Option.some.inj (atResult.symm.trans atR)
    obtain ⟨instrsOk, termOk⟩ := rows k source.val[k] (List.getElem?_eq_getElem kSource)
    obtain ⟨_, _, instrsRun, termRun⟩ := remapped
    refine ⟨?_, ?_⟩
    · rw [instructions]
      exact header_loose (remap_instrs_loose instrsOk instrsRun)
    · rw [shape]
      exact LiftNarrowCompact.remap_term_narrow termRun termOk

/-- `NRowsLoose` predicate lifted to `Result` values. -/
def HoldsN {α : Type} (action : Result α) (good : α → Prop) (pre : Prop) : Prop :=
  pre → ∀ value, action = ok value → good value

theorem holdsN_bind {α β : Type} {first : Result α} {next : α → Result β}
    {good : β → Prop} {pre : Prop}
    (rest : pre → ∀ value, first = ok value → HoldsN (next value) good pre) :
    HoldsN (Std.bind first next) good pre := by
  intro hp out run
  obtain ⟨value, step, run⟩ := (bind_eq_ok _ _ _).mp run
  exact rest hp value step hp out run

theorem holdsN_bind_mid {α β : Type} {first : Result α} {next : α → Result β}
    {mid : α → Prop} {good : β → Prop} {pre : Prop}
    (h1 : HoldsN first mid pre)
    (h2 : ∀ value, first = ok value → HoldsN (next value) good (mid value)) :
    HoldsN (Std.bind first next) good pre := by
  intro hp out run
  obtain ⟨value, step, run⟩ := (bind_eq_ok _ _ _).mp run
  exact h2 value step (h1 hp value step) out run

theorem holdsN_ok {α : Type} {value : α} {good : α → Prop} {pre : Prop}
    (same : pre → good value) : HoldsN (ok value) good pre := by
  intro hp out run
  obtain rfl := Result.ok_injective run
  exact same hp

theorem holdsN_fail {α : Type} {error : Error} {good : α → Prop} {pre : Prop} :
    HoldsN (fail error) good pre := by
  intro _ _ run
  exact (fail_not_ok run).elim

theorem holdsN_ite {α : Type} {condition : Prop} [Decidable condition]
    {yes no : Result α} {good : α → Prop} {pre : Prop}
    (whenTrue : condition → HoldsN yes good pre)
    (whenFalse : ¬condition → HoldsN no good pre) :
    HoldsN (if condition then yes else no) good pre := by
  by_cases h : condition
  · simpa only [ite_eq_left h] using whenTrue h
  · simpa only [ite_eq_right h] using whenFalse h

theorem holdsN_dite {α : Type} {condition : Prop} [Decidable condition]
    {yes : condition → Result α} {no : ¬condition → Result α} {good : α → Prop} {pre : Prop}
    (whenTrue : ∀ h, HoldsN (yes h) good pre)
    (whenFalse : ∀ h, HoldsN (no h) good pre) :
    HoldsN (dite condition yes no) good pre := by
  by_cases h : condition
  · simpa only [dite_eq_left h] using whenTrue h
  · simpa only [dite_eq_right h] using whenFalse h

theorem holdsN_transport {α ι : Type} {i j : ι} {cast : j = i} {action : Result α}
    {good : α → Prop} {pre : Prop} (h : HoldsN action good pre) :
    HoldsN (Eq.ndrec_symm (motive := fun _ => Result α) action cast) good pre := by
  cases cast
  exact h

theorem holdsN_lift {α β : Type} {value : α} {next : α → Result β}
    {good : β → Prop} {pre : Prop} (rest : HoldsN (next value) good pre) :
    HoldsN (Std.bind (lift value) next) good pre := by
  simpa only [lift, bind_ok] using rest

theorem holdsN_mono {α : Type} {action : Result α} {good : α → Prop} {pre pre' : Prop}
    (h : HoldsN action good pre') (imp : pre → pre') :
    HoldsN action good pre :=
  fun hp => h (imp hp)

def flowGoodN {α β : Type} (cursor : α → Prop) (done : β → Prop) : ControlFlow α β → Prop
  | .cont next => cursor next
  | .done out => done out

theorem holdsN_loop {α β : Type} {body : α → Result (ControlFlow α β)}
    {cursor : α → Prop} {done : β → Prop} {start : α}
    (step : ∀ a, HoldsN (body a) (flowGoodN cursor done) (cursor a)) :
    HoldsN (loop body start) done (cursor start) := by
  intro hp out run
  exact BeamcProofs.Opt.Escape.loop_success body cursor done
    (fun a b inv edge => step a inv (.cont b) edge)
    (fun a b inv edge => step a inv (.done b) edge)
    start out hp run

def stackLoopGoodN
    (out : (alloc.vec.Vec ssa.LitNode) × U32 × ssa.program.FuncInfo ×
      U32 × U32 × U32 × (alloc.vec.Vec Usize) × (alloc.vec.Vec Usize) × (alloc.vec.Vec U32) ×
      (alloc.vec.Vec ssa.lift.Eff) × (alloc.vec.Vec (Option (alloc.vec.Vec (U32 × U32 × Bool)))) ×
      (alloc.vec.Vec U64) × (alloc.vec.Vec ssa.SsaBlock) × (alloc.vec.Vec ssa.ValType) ×
      (alloc.vec.Vec U32) × (alloc.vec.Vec (alloc.vec.Vec U32)) ×
      (alloc.vec.Vec (Option ssa.ValId)) × (Option U32) × (alloc.vec.Vec (U32 × U32 × Bool))) : Prop :=
  match out with
  | (_, _, _, _, _, _, _, _, _, _, _, _, blocks, _, _, _, _, _, _) =>
    NRowsLoose blocks.val

/-! ## Constructors of `NInstrLoose` -/

namespace MadeN

theorem constant_instr {dst : ssa.ValId} {c : ssa.lift.TermConstant} {ins : ssa.SsaInstr}
    (h : ssa.lift.constant_instr dst c = ok ins) : NInstrLoose ins := by
  unfold ssa.lift.constant_instr at h
  cases c <;> (obtain rfl := Result.ok_injective h; trivial)

theorem comparison_instr {dst lhs rhs : ssa.ValId} {op : ssa.CmpOp} {ins : ssa.SsaInstr}
    (h : ssa.lift.comparison_instr dst op lhs rhs = ok ins) : NInstrLoose ins := by
  unfold ssa.lift.comparison_instr at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h
  trivial

theorem make_tuple_instr {dst : ssa.ValId} {elems : alloc.vec.Vec ssa.ValId} {ins : ssa.SsaInstr}
    (h : ssa.lift.make_tuple_instr dst elems = ok ins) : NInstrLoose ins := by
  obtain rfl := Result.ok_injective h; trivial

theorem tuple_element_instr {dst tuple : ssa.ValId} {idx : U32} {ins : ssa.SsaInstr}
    (h : ssa.lift.tuple_element_instr dst tuple idx = ok ins) : NInstrLoose ins := by
  obtain rfl := Result.ok_injective h; trivial

theorem cons_element_instr {dst list : ssa.ValId} {head : Bool} {ins : ssa.SsaInstr}
    (h : ssa.lift.cons_element_instr dst list head = ok ins) : NInstrLoose ins := by
  unfold ssa.lift.cons_element_instr at h
  split at h <;> (obtain rfl := Result.ok_injective h; trivial)

theorem effect_primitive {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {fail1 : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (h : ssa.lift.effect_primitive op args fail1 = ok ins) : NInstrLoose ins := by
  obtain rfl := Result.ok_injective h; trivial

theorem call_closure_instr {dst callee : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {exc : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (h : ssa.lift.call_instr dst (.Closure callee) args exc = ok ins) : NInstrLoose ins := by
  unfold ssa.lift.call_instr at h; dsimp only at h; obtain rfl := Result.ok_injective h; trivial

theorem call_import_instr {dst m f : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {exc : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (h : ssa.lift.call_instr dst (.Import m f) args exc = ok ins) : NInstrLoose ins := by
  unfold ssa.lift.call_instr at h; dsimp only at h; obtain rfl := Result.ok_injective h; trivial

theorem call_apply_instr {dst m f : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {exc : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (h : ssa.lift.call_instr dst (.Apply m f) args exc = ok ins) : NInstrLoose ins := by
  unfold ssa.lift.call_instr at h; dsimp only at h; obtain rfl := Result.ok_injective h; trivial

theorem map_put_instr {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {fail1 : Option ssa.BlockId} {exact : Bool} {ins : ssa.SsaInstr}
    (h : ssa.lift.map_put_instr dst args fail1 exact = ok ins) : NInstrLoose ins := by
  unfold ssa.lift.map_put_instr ssa.lift.result_primitive at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h; trivial

theorem bitstring_create_instr {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {unit : U32} {fail1 : Option ssa.BlockId} {segs : alloc.vec.Vec ssa.BsSegment} {ins : ssa.SsaInstr}
    (h : ssa.lift.bitstring_create_instr dst args fail1 unit segs = ok ins) : NInstrLoose ins := by
  unfold ssa.lift.bitstring_create_instr ssa.lift.result_primitive at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h; trivial

theorem bif_instr {dst m f : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {fail1 : Option ssa.BlockId} {arith : Option ssa.lift.ArithmeticOp} {ins : ssa.SsaInstr}
    (h : ssa.lift.bif_instr dst m f args fail1 arith = ok ins) : NInstrLoose ins := by
  unfold ssa.lift.bif_instr at h
  cases arith with
  | none =>
    dsimp only at h; obtain rfl := Result.ok_injective h; trivial
  | some op =>
    cases op <;> (
      dsimp only at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain rfl := Result.ok_injective h; trivial)

theorem get_exception_instr {«class» reason stack : ssa.ValId} {ins : ssa.SsaInstr}
    (h : ssa.lift.get_exception_instr «class» reason stack = ok ins) : NInstrLoose ins := by
  unfold ssa.lift.get_exception_instr at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h; trivial

theorem call_target_not_direct {s s' : FnLift} {c : ssa.program.Callee} {t : ssa.lift.CallTarget}
    (notDirect : ∀ f, c ≠ .Direct f) (run : FnLift.call_target s c = ok (t, s')) : ∀ f, t ≠ .Direct f := by
  intro f eq
  unfold FnLift.call_target at run
  cases c with
  | Direct g => exact absurd rfl (notDirect g)
  | Bif _ _ => obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective run); cases eq
  | Apply _ _ =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective run); cases eq

end MadeN

/-! ## Finishers -/

namespace FinishN

theorem terminate_block (blocks : Slice ssa.SsaBlock) (current : Option U32) (term : ssa.SsaTerm)
    (plain : NTermLoose term) :
    HoldsN (ssa.lift.terminate_block blocks current term)
      (fun out => NRowsLoose out.1.val) (NRowsLoose blocks.val) := by
  intro okBlocks ⟨actual, o⟩ run
  cases current with
  | none =>
    simp only [ssa.lift.terminate_block] at run
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
    exact okBlocks
  | some c =>
    by_cases inside : c.val < blocks.val.length
    · obtain ⟨actual', done, rows⟩ :=
        BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec blocks c term inside
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans run))
      rw [rows]
      exact nRowsLoose_set_term okBlocks (List.getElem?_eq_getElem inside) plain
    · exfalso
      simp only [ssa.lift.terminate_block, lift, bind_ok] at run
      obtain ⟨⟨_, _⟩, read, _⟩ := (bind_eq_ok _ _ _).mp run
      unfold Slice.index_mut_usize at read
      obtain ⟨_, atIndex, _⟩ := (bind_eq_ok _ _ _).mp read
      obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atIndex
      rw [BeamcProofs.Ssa.cast_usize] at bound
      exact inside bound

theorem finish_tail_call_nondirect (blocks : Slice ssa.SsaBlock) (current : Option U32)
    (target : ssa.lift.CallTarget) (args : alloc.vec.Vec ssa.ValId)
    (notDirect : ∀ f, target ≠ .Direct f) :
    HoldsN (ssa.lift.finish_tail_call blocks current target args)
      (fun out => NRowsLoose out.1.val) (NRowsLoose blocks.val) := by
  intro okBlocks out run
  unfold ssa.lift.finish_tail_call at run
  obtain ⟨term, termRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have plain : NTermLoose term := by
    cases target with
    | Direct f => exact absurd rfl (notDirect f)
    | Import _ _ => obtain rfl := Result.ok_injective termRun; trivial
    | Apply _ _ => obtain rfl := Result.ok_injective termRun; trivial
    | Closure _ => obtain rfl := Result.ok_injective termRun; trivial
  exact terminate_block blocks current term plain okBlocks out run

theorem finish_return (blocks : Slice ssa.SsaBlock) (current : Option U32) (value : ssa.ValId) :
    HoldsN (ssa.lift.finish_return blocks current value)
      (fun out => NRowsLoose out.1.val) (NRowsLoose blocks.val) :=
  holdsN_bind fun _ _ _ => terminate_block blocks current _ trivial

theorem finish_raise (blocks : Slice ssa.SsaBlock) (current : Option U32) (cls : U64) (reason : ssa.ValId)
    (clsOk : cls = 1#u64 ∨ cls = 2#u64 ∨ cls = 3#u64) :
    HoldsN (ssa.lift.finish_raise blocks current cls reason)
      (fun out => NRowsLoose out.1.val) (NRowsLoose blocks.val) :=
  terminate_block blocks current _ clsOk

theorem finish_jump (blocks : Slice ssa.SsaBlock) (current : Option U32) (target : ssa.BlockId)
    (args : alloc.vec.Vec ssa.ValId) :
    HoldsN (ssa.lift.finish_jump blocks current target args)
      (fun out => NRowsLoose out.1.val) (NRowsLoose blocks.val) :=
  terminate_block blocks current _ trivial

theorem finish_branch (blocks : Slice ssa.SsaBlock) (current : Option U32) (cond : ssa.ValId)
    (next failure : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId) :
    HoldsN (ssa.lift.finish_branch blocks current cond next failure args)
      (fun out => NRowsLoose out.1.val) (NRowsLoose blocks.val) := by
  intro hp out run
  unfold ssa.lift.finish_branch at run
  obtain ⟨⟨b1, o1⟩, tRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have eq : b1 = out.1 := (Prod.mk.inj (Result.ok_injective run)).1
  rw [← eq]
  exact terminate_block blocks current _ (by simp [NTermLoose, NarrowTermOut]) hp (b1, o1) tRun

theorem finish_switch (blocks : Slice ssa.SsaBlock) (current : Option U32) (value : ssa.ValId)
    (kind : ssa.SwitchKind) (cases : alloc.vec.Vec ssa.SwitchCase) (target : ssa.BlockId)
    (args : alloc.vec.Vec ssa.ValId) :
    HoldsN (ssa.lift.finish_switch blocks current value kind cases target args)
      (fun out => NRowsLoose out.1.val) (NRowsLoose blocks.val) :=
  terminate_block blocks current _ trivial

end FinishN

/-! ## Core workers -/

namespace WorkerN

theorem emit (self : FnLift) (ins : ssa.SsaInstr) (plain : NInstrLoose ins) :
    HoldsN (FnLift.emit self ins) NGoodLoose (NGoodLoose self) := by
  intro hok out run
  unfold FnLift.emit at run
  split at run
  · obtain rfl := Result.ok_injective run; exact hok
  · simp only [lift, bind_ok] at run
    obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ idxRun
    obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    change NRowsLoose (self.blocks.set _ _).val
    rw [alloc.vec.Vec.set_val_eq]
    refine nRowsLoose_set_instrs hok (List.getElem?_eq_getElem inside) ?_ rfl
    intro x mem
    change x ∈ v.val at mem
    rw [BeamcProofs.Ssa.push_ok _ _ _ pushed] at mem
    rcases List.mem_append.mp mem with old | new
    · exact (hok _ _ (List.getElem?_eq_getElem inside)).1 x old
    · obtain rfl := List.mem_singleton.mp new; exact plain

theorem emit_in (self : FnLift) (b : U32) (ins : ssa.SsaInstr) (plain : NInstrLoose ins) :
    HoldsN (FnLift.emit_in self b ins) NGoodLoose (NGoodLoose self) := by
  intro okS out run
  unfold FnLift.emit_in at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨row, put⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨body, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨found, stored⟩ := LiftEmissionGrowth.index_mut_post _ _ _ opened
  dsimp only at found stored; subst stored
  obtain rfl := Result.ok_injective run
  change NRowsLoose (self.blocks.set _ _).val
  rw [alloc.vec.Vec.set_val_eq]
  refine nRowsLoose_set_instrs okS found ?_ rfl
  intro x mem
  change x ∈ body.val at mem
  rw [BeamcProofs.Ssa.push_ok _ _ _ push] at mem
  rcases List.mem_append.mp mem with old | new
  · exact (okS _ _ found).1 x old
  · obtain rfl := List.mem_singleton.mp new; exact plain

theorem new_val (self : FnLift) (t : ssa.ValType) :
    HoldsN (FnLift.new_val self t) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  rintro okS ⟨id, after⟩ run
  have shape := LiftF0Rows.new_val_shape self t (id, after) run
  dsimp only at shape
  change NRowsLoose after.blocks.val
  rw [shape]; exact okS

theorem emit_constant (self : FnLift) (c : ssa.lift.TermConstant) :
    HoldsN (FnLift.emit_constant self c) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  rintro okS ⟨d, after⟩ run
  unfold FnLift.emit_constant at run
  obtain ⟨⟨d', s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have ok1 := new_val self _ okS _ valRun
  obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨s2, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact emit s1 si (MadeN.constant_instr siRun) ok1 _ emitRun

theorem const_atom_g (self : FnLift) (g : U32) :
    HoldsN (FnLift.const_atom_g self g) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  intro okS out run; unfold FnLift.const_atom_g at run; exact emit_constant self _ okS out run

theorem new_block (self : FnLift) :
    HoldsN (FnLift.new_block self) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  intro okS out run
  unfold FnLift.new_block at run
  simp only [lift, bind_ok] at run
  obtain ⟨blocks, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  show NRowsLoose blocks.val
  rw [BeamcProofs.Ssa.push_ok _ _ _ push]
  exact nRowsLoose_append okS (fun _ h => nomatch h) trivial

theorem terminate (self : FnLift) (t : ssa.SsaTerm) (plain : NTermLoose t) :
    HoldsN (FnLift.terminate self t) NGoodLoose (NGoodLoose self) := by
  intro okS out run
  unfold FnLift.terminate at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨s1, o⟩, termRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  exact FinishN.terminate_block self.blocks.slice self.cur t plain okS (s1, o) termRun

theorem push_lit (self : FnLift) (n : ssa.LitNode) :
    HoldsN (FnLift.push_lit self n) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  rintro okS ⟨id, after⟩ run
  unfold FnLift.push_lit at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact okS

theorem const_small (self : FnLift) (v : I64) :
    HoldsN (FnLift.const_small self v) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  rintro okS ⟨d, after⟩ run
  unfold FnLift.const_small at run
  obtain ⟨b, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, s1⟩, litRun, run⟩ := (bind_eq_ok _ _ _).mp run
    exact emit_constant s1 _ (push_lit self _ okS _ litRun) _ run
  · simp only [↓reduceIte] at run
    exact emit_constant self _ okS _ run

theorem read (self : FnLift) (input : LiftInput) (a : beam.BeamArg) («at» : Usize) :
    HoldsN (FnLift.read self input a «at») (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  rintro okS ⟨res, after⟩ run
  unfold FnLift.read at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | some _ =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact okS
  | none =>
    cases a
    case LiteralInt _ =>
      obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_small self _ okS _ valRun
    case Char _ =>
      simp only [lift, bind_ok] at run
      obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_small self _ okS _ valRun
    case Unsigned _ =>
      simp only [lift, bind_ok] at run
      split at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact okS
      · obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact const_small self _ okS _ valRun
    case Atom _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_atom_g self _ okS _ valRun
    case Nil =>
      obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant self _ okS _ valRun
    case LiteralRef _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant self _ okS _ valRun
    case BigInt _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s1⟩, litRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant s1 _ (push_lit self _ okS _ litRun) _ valRun
    case FloatBits _ =>
      obtain ⟨⟨_, s1⟩, litRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant s1 _ (push_lit self _ okS _ litRun) _ valRun
    all_goals
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact okS

theorem read_list (self : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) («at» : Usize) :
    HoldsN (FnLift.read_list self input l «at») (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  rintro okS ⟨res, after⟩ run
  unfold FnLift.read_list FnLift.read_list_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun state : FnLift × alloc.vec.Vec ssa.ValId × Usize => NGoodLoose state.1)
    (fun out => NGoodLoose out.2) ?_ ?_ _ _ okS run
  · rintro ⟨cur, vs, j⟩ next kept step
    simp only [FnLift.read_list_loop.body] at step
    split at step
    · obtain ⟨a, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s1⟩, readRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have ok1 := read cur input a «at» kept _ readRun
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        exact ok1
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨cur, vs, j⟩ final kept step
    simp only [FnLift.read_list_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s1⟩, readRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have ok1 := read cur input _ «at» kept _ readRun
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, eq⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective step))
        rw [← eq]; exact ok1
    · obtain ⟨_, eq⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective step))
      rw [← eq]; exact kept

theorem write (self : FnLift) (input : LiftInput) (a : beam.BeamArg) (v : ssa.ValId) («at» : Usize) :
    HoldsN (FnLift.write self input a v «at») (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  rintro okS ⟨res, after⟩ run
  unfold FnLift.write at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | none =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact okS
  | some _ =>
    simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact okS

/-! ## `narrow_effects` tactic -/

open Lean Meta Elab Tactic in
partial def splitProducts (goal : MVarId) (value : FVarId) : MetaM MVarId := goal.withContext do
  let type ← whnf (← inferType (mkFVar value))
  unless type.isAppOf ``Prod do return goal
  let #[subgoal] ← goal.cases value | throwError "expected a single product case"
  let goal ← splitProducts subgoal.mvarId subgoal.fields[0]!.fvarId!
  splitProducts goal subgoal.fields[1]!.fvarId!

/-- Side conditions of the narrow-row workers. -/
scoped syntax "narrow_side" : tactic

open Lean Meta Elab Tactic in
def narrowWorkerProof (action : Expr) : TacticM (Option Expr) := do
  let some operation := action.getAppFn.constName? | return none
  let proofName := if (``FnLift).isPrefixOf operation then
      Name.str `BeamcProofs.Top.NarrowRowsBase.WorkerN operation.getString!
    else Name.str `BeamcProofs.Top.NarrowRowsBase.FinishN operation.getString!
  unless (← getEnv).contains proofName do return none
  let proof := mkAppN (mkConst proofName) action.getAppArgs
  let mut res := proof
  repeat
    let type ← whnfR (← inferType res)
    let .forallE _ premise _ _ := type | break
    unless ← isProp premise do break
    let goal ← mkFreshExprMVar premise
    let saved ← getGoals
    setGoals [goal.mvarId!]
    let ok ← try
        evalTactic (← `(tactic| narrow_side))
        pure (← getGoals).isEmpty
      catch _ => pure false
    setGoals saved
    unless ok do return none
    res := mkApp res (← instantiateMVars goal)
  return some res

open Lean Meta Elab Tactic in
scoped elab "narrow_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  unless target.isAppOf ``HoldsN do throwError "expected a HoldsN goal, got {target}"
  let #[_, action, _, pre] := target.getAppArgs | throwError "bad HoldsN arity"
  let written := action.consumeMData.headBeta
  let action ← if written.isAppOf ``Eq.ndrec_symm then pure written else whnfCore written
  if action.isAppOf ``Aeneas.Std.uncurry && action.getAppArgs.back!.isAppOf ``alloc.vec.Vec.deref_mut then
    let args := action.getAppArgs
    let pair ← unfoldDefinition args.back!
    let opened ← whnfCore (← unfoldDefinition (mkAppN action.getAppFn (args.set! (args.size - 1) pair)))
    replaceMainGoal [← goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 1 opened))]
    return
  if action.isAppOf ``Aeneas.Std.uncurry && action.getAppArgs.back!.isFVar then
    let changed ← splitProducts goal action.getAppArgs.back!.fvarId!
    if changed == goal then throwError "expected a product"
    replaceMainGoal [changed]
    return
  if let some matcher := action.getAppFn.constName? then
    if (``FnLift.lift_instr).isPrefixOf matcher && (← getMatcherInfo? matcher).isSome then
      let info ← getConstInfo matcher
      let some value := info.value? | throwError "missing opcode matcher"
      let expanded := mkAppN
        (value.instantiateLevelParams info.levelParams action.getAppFn.constLevels!) action.getAppArgs
      let normalized ← goal.replaceTargetDefEq
        (mkAppN target.getAppFn (target.getAppArgs.set! 1 (← whnfCore expanded)))
      replaceMainGoal [normalized]
      return
  if action.isAppOf ``dite then
    let branches ← goal.apply (← mkConstWithFreshMVarLevels ``holdsN_dite)
    let mut kept := #[]
    for b in branches do
      let (_, b) ← b.intro `branchCond
      kept := kept.push b
    replaceMainGoal kept.toList
    return
  if action.isAppOf ``Eq.ndrec_symm then
    replaceMainGoal (← goal.apply (← mkConstWithFreshMVarLevels ``holdsN_transport))
    evalTactic (← `(tactic| all_goals try assumption))
    return
  if action.isAppOf ``ite then
    let branches ← goal.apply (← mkConstWithFreshMVarLevels ``holdsN_ite)
    let mut kept := #[]
    for b in branches do
      let (_, b) ← b.intro `branchCond
      kept := kept.push b
    replaceMainGoal kept.toList
    return
  if action.isAppOf ``Result.ok then
    let [sub] ← goal.apply (← mkConstWithFreshMVarLevels ``holdsN_ok) | throwError "expected ok subgoal"
    replaceMainGoal [sub]
    evalTactic (← `(tactic| (
      intro _hp
      first
      | assumption
      | trivial
      | (dsimp only [NGoodLoose, NRowsLoose, stackLoopGoodN, flowGoodN] at *; assumption)
      | (refine nRowsLoose_set_term (by assumption) ?_ (by narrow_side))
      | (exact nRowsLoose_set_term (by assumption) (by assumption) (by narrow_side)))))
    return
  if action.isAppOf ``Aeneas.Std.bind || action.isAppOf ``Bind.bind then
    let first := action.getAppArgs[action.getAppNumArgs - 2]!.consumeMData.headBeta
    if first.isAppOf ``Aeneas.Std.lift && first.appArg!.isAppOf ``alloc.vec.Vec.deref_mut then
      let normalized ← goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 1 action))
      replaceMainGoal (← normalized.apply (← mkConstWithFreshMVarLevels ``holdsN_lift))
      return
    if let some proof ← narrowWorkerProof first then
      let proofTy ← whnfR (← inferType proof)
      if proofTy.isAppOf ``HoldsN then
        let args := proofTy.getAppArgs
        if args.size != 4 then throwError "bad worker HoldsN arity {args.size}: {proofTy}"
        let pPre := args[3]!
        let mono ← mkFreshExprSyntheticOpaqueMVar (← mkArrow pre pPre)
        let saved ← getGoals
        setGoals [mono.mvarId!]
        let monoOk ← try
            evalTactic (← `(tactic| first
              | exact id
              | assumption
              | (intro h; exact h)
              | (intro _; assumption)
              | (intro _; dsimp only [NGoodLoose, NRowsLoose] at *; assumption)
              | (intro _; change NRowsLoose _; dsimp only [NGoodLoose] at *; assumption)))
            pure (← getGoals).isEmpty
          catch _ => pure false
        setGoals saved
        if monoOk then
          let pMono ← mkAppM ``holdsN_mono #[proof, ← instantiateMVars mono]
          let gs ← goal.apply (← mkConstWithFreshMVarLevels ``holdsN_bind_mid)
          let (h1, sub) ← match gs with
            | [h1, sub] => pure (h1, sub)
            | [h1, sub, _] => pure (h1, sub)
            | _ => throwError "expected bind_mid subgoals, got {gs.length}"
          let okAssign ← isDefEq (← h1.getType) (← inferType pMono)
          unless okAssign do throwError "bind_mid h1 type mismatch"
          h1.assign pMono
          let (value, sub) ← sub.intro1
          let (_, sub) ← sub.intro1
          replaceMainGoal [← splitProducts sub value]
          return
    let [sub] ← goal.apply (← mkConstWithFreshMVarLevels ``holdsN_bind)
      | throwError "expected bind continuation"
    let (_, sub) ← sub.intro1
    let (value, sub) ← sub.intro1
    let (_, sub) ← sub.intro1
    replaceMainGoal [← splitProducts sub value]
    return
  if let some proof ← narrowWorkerProof action then
    let proofTy ← whnfR (← inferType proof)
    if proofTy.isAppOf ``HoldsN then
      let #[_, _, _, pPre] := proofTy.getAppArgs | throwError "bad worker HoldsN"
      let mono ← mkFreshExprSyntheticOpaqueMVar (← mkArrow pre pPre)
      let saved ← getGoals
      setGoals [mono.mvarId!]
      evalTactic (← `(tactic| first | exact id | assumption | (intro h; exact h)))
      setGoals saved
      let pMono ← mkAppM ``holdsN_mono #[proof, ← instantiateMVars mono]
      goal.assign pMono
      replaceMainGoal []
      return
  let normalized ← goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 1 action))
  replaceMainGoal [normalized]
  evalTactic (← `(tactic| first
    | exact holdsN_fail
    | split
    | simp only [uncurry_apply_pair, alloc.vec.Vec.deref_mut, lift, bind_ok]
    | simp only [core.result.Result.Insts.CoreOpsTry.branch]
    | simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | (exfalso; apply (fun (n : Aeneas.Std.Never) => nomatch n); assumption)))

scoped macro "narrow_effects" : tactic =>
  `(tactic| repeat' narrow_step)

macro_rules
  | `(tactic| narrow_side) => `(tactic| first
    | assumption
    | trivial
    | rfl
    | (exact Or.inl rfl)
    | (exact Or.inr (Or.inl rfl))
    | (exact Or.inr (Or.inr rfl))
    | (exact MadeN.call_target_not_direct (by assumption))
    | (exact MadeN.constant_instr (by assumption))
    | (exact MadeN.comparison_instr (by assumption))
    | (exact MadeN.make_tuple_instr (by assumption))
    | (exact MadeN.tuple_element_instr (by assumption))
    | (exact MadeN.cons_element_instr (by assumption))
    | (exact MadeN.effect_primitive (by assumption))
    | (exact MadeN.call_closure_instr (by assumption))
    | (exact MadeN.call_import_instr (by assumption))
    | (exact MadeN.call_apply_instr (by assumption))
    | (exact MadeN.map_put_instr (by assumption))
    | (exact MadeN.bitstring_create_instr (by assumption))
    | (exact MadeN.bif_instr (by assumption))
    | (exact MadeN.get_exception_instr (by assumption))
    | (simp [beamc_core.abi.EXC_THROW, beamc_core.abi.EXC_ERROR, beamc_core.abi.EXC_EXIT]))

theorem trampoline (self : FnLift) (input : LiftInput) (lab : U32) («at» : Usize) :
    HoldsN (FnLift.trampoline self input lab «at») (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  intro okS ⟨res, after⟩ run
  unfold FnLift.trampoline at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact okS
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨t, s1⟩, blkRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have ok1 := new_block self okS _ blkRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨found, stored⟩ := LiftEmissionGrowth.index_mut_post _ _ _ idxRun
    dsimp only at found stored; subst stored
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    change NRowsLoose (s1.blocks.set _ _).val
    rw [alloc.vec.Vec.set_val_eq]
    exact nRowsLoose_set_term ok1 found trivial

theorem exc_edge (self : FnLift) (input : LiftInput) («at» : Usize) :
    HoldsN (FnLift.exc_edge self input «at») (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  intro okS ⟨res, after⟩ run
  cases he : self.hstack.val with
  | nil =>
    have h := BeamcProofs.Sim.BeamToSsa.LiftF0Rows.exc_edge_empty self input «at» he
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (h.symm.trans run))
    exact okS
  | cons _ _ =>
    unfold FnLift.exc_edge at run
    simp only [alloc.vec.Vec.is_empty, bind_ok] at run
    have hne : decide (self.hstack.length = 0) = false := by simp [alloc.vec.Vec.length, he]
    rw [hne] at run
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, lab, is_catch⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [uncurry_apply_pair] at run
    cases is_catch
    · simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨⟨made', s1⟩, trRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have ok1 := trampoline self input lab «at» okS _ trRun
      obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
      cases made' with
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact ok1
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact ok1
    · simp only [↓reduceIte] at run
      obtain ⟨resolution, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
      cases resolution with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact okS
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact okS
        · obtain ⟨⟨t, s1⟩, blkRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have ok1 := new_block self okS _ blkRun
          obtain ⟨⟨v, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have ok2 := new_val s1 _ ok1 _ valRun
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨s3, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have ok3 := emit_in s2 t _ (by trivial) ok2 _ emitRun
          obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
          cases r1 with
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
            obtain rfl := Result.ok_injective cf1Run
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨found, stored⟩ := LiftEmissionGrowth.index_mut_post _ _ _ idxRun
            dsimp only at found stored; subst stored
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            change NRowsLoose (s3.blocks.set _ _).val
            rw [alloc.vec.Vec.set_val_eq]
            exact nRowsLoose_set_term ok3 found trivial
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
            obtain rfl := Result.ok_injective cf1Run
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok] at run
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact ok3

theorem clobber_x_loop.body (self : FnLift) (r : U32) :
    HoldsN (FnLift.clobber_x_loop.body self r)
      (flowGoodN (fun cursor => NGoodLoose cursor.1) stackLoopGoodN) (NGoodLoose self) := by
  unfold FnLift.clobber_x_loop.body; narrow_effects

theorem clobber_x_loop (self : FnLift) (r : U32) :
    HoldsN (FnLift.clobber_x_loop self r) stackLoopGoodN (NGoodLoose self) := by
  unfold FnLift.clobber_x_loop
  refine holdsN_loop (cursor := fun (cursor : FnLift × U32) => NGoodLoose cursor.1) ?_
  rintro ⟨x0, x1⟩; exact clobber_x_loop.body x0 x1

theorem clobber_x (self : FnLift) :
    HoldsN (FnLift.clobber_x self) NGoodLoose (NGoodLoose self) := by
  unfold FnLift.clobber_x
  refine holdsN_bind_mid (clobber_x_loop self 0#u32) fun out _ => ?_
  rcases out with ⟨v, i, fi, i1, i2, i3, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, o, v12⟩
  exact holdsN_ok id

theorem fail_edge (self : FnLift) (input : LiftInput) (a : beam.BeamArg) («at» : Usize) :
    HoldsN (FnLift.fail_edge self input a «at») (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  intro okS ⟨res, after⟩ run
  unfold FnLift.fail_edge at run
  cases a with
  | Label l =>
    dsimp only at run
    split at run
    · exact exc_edge self input «at» okS _ run
    · obtain ⟨⟨r, s1⟩, trRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have ok1 := trampoline self input l «at» okS _ trRun
      obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r with
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact ok1
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact ok1
  | _ => exact exc_edge self input «at» okS _ run

theorem prim0 (self : FnLift) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId) (fail1 : Option ssa.BlockId) :
    HoldsN (FnLift.prim0 self op args fail1) NGoodLoose (NGoodLoose self) := by
  unfold FnLift.prim0
  refine holdsN_bind fun _ si hsi => emit self si (MadeN.effect_primitive hsi)

theorem prim1 (self : FnLift) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId) (t : ssa.ValType)
    (fail1 : Option ssa.BlockId) :
    HoldsN (FnLift.prim1 self op args t fail1) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.prim1
  refine holdsN_bind_mid (new_val self t) fun ⟨d, s1⟩ _ => holdsN_bind fun _ si hsi => ?_
  unfold ssa.lift.result_primitive at hsi
  obtain ⟨_, _, hsi⟩ := (bind_eq_ok _ _ _).mp hsi
  obtain rfl := Result.ok_injective hsi
  exact holdsN_bind_mid (emit s1 _ (by trivial)) fun s2 _ => holdsN_ok id

theorem branch_on (self : FnLift) (input : LiftInput) (cond : ssa.ValId) (fail_lab : U32) («at» : Usize) :
    HoldsN (FnLift.branch_on self input cond fail_lab «at») (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  intro okS ⟨res, after⟩ run
  unfold FnLift.branch_on at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact okS
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨cont1, s1⟩, blkRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have ok1 := new_block self okS _ blkRun
    simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at run
    obtain ⟨⟨s2, o⟩, brRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have ok2 := FinishN.finish_branch s1.blocks.slice s1.cur cond cont1 _ _
      (show NRowsLoose s1.blocks.slice.val by exact ok1) (s2, o) brRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact ok2

theorem test (self : FnLift) (input : LiftInput) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId)
    (fail_lab : U32) («at» : Usize) :
    HoldsN (FnLift.test self input op args fail_lab «at») (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.test; narrow_effects

theorem call_target (self : FnLift) (callee : ssa.program.Callee) :
    HoldsN (FnLift.call_target self callee) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.call_target; narrow_effects

end WorkerN

end BeamcProofs.Top.NarrowRowsBase

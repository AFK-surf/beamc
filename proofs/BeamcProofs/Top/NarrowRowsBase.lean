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
  | .ConstSmall _ _ | .ConstAtom _ _ | .ConstNil _ | .ConstLiteral _ _ | .ConstFloatBits _ _
  | .Line _ | .RedsCheck _
  | .HeapCheck _ | .ConsHead _ _ | .ConsTail _ _ | .MakeCons _ _ _ | .MakeTuple _ _ _
  | .TupleGet _ _ _ => True
  | .Prim _ _ _ _ => True
  | .CallDirect dsts _ _ _ => dsts.val.length = 1
  | .MakeFun _ _ _ => True
  | .CallFun _ _ _ _ | .CallApply _ _ _ _ _ | .CallBif _ _ _ _ _ => True
  | .Send _ _ _ _ => True
  | .RecvRemove | .RecvPeek _ _ | .RecvWait _ _ => True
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

/-- `RecvWait` appears only as the last instruction of a block body. -/
def WaitOnlyAtEnd : List ssa.SsaInstr → Prop
  | [] => True
  | [_] => True
  | i :: r :: rs => (∀ tm tb, i ≠ .RecvWait tm tb) ∧ WaitOnlyAtEnd (r :: rs)

theorem waitOnlyAtEnd_append_notWait {xs : List ssa.SsaInstr} {x : ssa.SsaInstr}
    (hxs : WaitOnlyAtEnd xs) (hnone : ∀ i ∈ xs, ∀ tm tb, i ≠ .RecvWait tm tb) :
    WaitOnlyAtEnd (xs ++ [x]) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨hnone a List.mem_cons_self, trivial⟩
    | cons b bs =>
      exact ⟨hnone a List.mem_cons_self,
        ih hxs.2 (fun z hz => hnone z (List.mem_cons_of_mem _ hz))⟩

theorem waitOnlyAtEnd_cons_notWait {a : ssa.SsaInstr} {xs : List ssa.SsaInstr}
    (ha : ∀ tm tb, a ≠ .RecvWait tm tb) (hxs : WaitOnlyAtEnd xs) :
    WaitOnlyAtEnd (a :: xs) := by
  cases xs with
  | nil => trivial
  | cons b bs => exact ⟨ha, hxs⟩

/-- Receive-specific well-formedness on one block against `val_types`. -/
def RecvBlockOk (vt : List ssa.ValType) (blk : ssa.SsaBlock) : Prop :=
  WaitOnlyAtEnd blk.instrs.val ∧
  (∀ msg flag, ssa.SsaInstr.RecvPeek msg flag ∈ blk.instrs.val →
    vt[msg.val]? = some .Term ∧ vt[flag.val]? = some .Bool) ∧
  (∀ tm tb, ssa.SsaInstr.RecvWait tm tb ∈ blk.instrs.val →
    ((tm = none ∧ tb = none) ∨ ∃ d t, tm = some d ∧ tb = some t) ∧
    ∃ dst args, blk.term = .Jump dst args) ∧
  (∀ d bits, ssa.SsaInstr.ConstFloatBits d bits ∈ blk.instrs.val →
    vt[d.val]? = some .F64)

/-- State-level receive invariant on `FnLift`.
    Guarded by `s.blocks.val.length < 2 ^ 32` so `new_block` never wraps its `U32` block id;
    since `blocks.val.length` is non-decreasing across lifting, every worker preserves it
    without threading a separate length bound through callers. -/
def RecvInv (s : FnLift) : Prop :=
  s.blocks.val.length < 2 ^ 32 →
  (∀ (k : Nat) (blk : ssa.SsaBlock), s.blocks.val[k]? = some blk → RecvBlockOk s.val_types.val blk) ∧
  (∀ (c : U32), s.cur = some c →
    c.val < s.blocks.val.length ∧
    ∀ (blk : ssa.SsaBlock), s.blocks.val[c.val]? = some blk →
      ∀ i ∈ blk.instrs.val, ∀ tm tb, i ≠ .RecvWait tm tb)

theorem recvInv_of_blocks_vt {s s' : FnLift} (h : RecvInv s)
    (hb : s'.blocks = s.blocks) (hc : s'.cur = s.cur) (hv : s'.val_types = s.val_types) :
    RecvInv s' := by
  intro hfit
  have h' := h (by rwa [← hb])
  exact ⟨by simpa [hb, hv] using h'.1, by simpa [hb, hc] using h'.2⟩

/-- Block-list invariant for `NInstrLoose` / `NTermLoose`. -/
def NRowsLoose (blocks : List ssa.SsaBlock) : Prop :=
  ∀ (k : Nat) (blk : ssa.SsaBlock), blocks[k]? = some blk →
    (∀ ins ∈ blk.instrs.val, NInstrLoose ins) ∧ NTermLoose blk.term

/-- State-level invariant on `FnLift`. -/
def NGoodLoose (s : FnLift) : Prop :=
  NRowsLoose s.blocks.val ∧ RecvInv s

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
  case UnboxI64 | IntDiv | IntRem => simp [NInstrLoose] at hok
  case RecvWait d t =>
    simp only [ssa.verify.set_instr_edge] at run
    cases t with
    | none => obtain rfl := Result.ok_injective run; trivial
    | some _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      trivial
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

private theorem set_instr_edge_notWait {ins ins' : ssa.SsaInstr} {map : Slice U32}
    (h : ∀ tm tb, ins ≠ .RecvWait tm tb)
    (run : ssa.verify.set_instr_edge ins map = ok ins') :
    ∀ tm tb, ins' ≠ .RecvWait tm tb := by
  cases ins <;>
    try (simp only [ssa.verify.set_instr_edge] at run; obtain rfl := Result.ok_injective run; exact h)
  case RecvWait d t => exact absurd rfl (h d t)
  case UnboxI64 | IntDiv | IntRem =>
    simp only [ssa.verify.set_instr_edge] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    intro _ _ heq; cases heq
  case Add | Sub | Mul | CallDirect | CallBif | CallApply | CallFun | Prim =>
    rename_i exc
    cases exc with
    | none =>
      simp only [ssa.verify.set_instr_edge] at run
      obtain rfl := Result.ok_injective run
      intro _ _ heq; cases heq
    | some _ =>
      simp only [ssa.verify.set_instr_edge] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      intro _ _ heq; cases heq

private theorem set_instr_edge_recv_preserve {vt : List ssa.ValType} {ins ins' : ssa.SsaInstr}
    {map : Slice U32}
    (hpeek : ∀ msg flag, ins = .RecvPeek msg flag → vt[msg.val]? = some .Term ∧ vt[flag.val]? = some .Bool)
    (hwait : ∀ tm tb, ins = .RecvWait tm tb → (tm = none ∧ tb = none) ∨ ∃ d t, tm = some d ∧ tb = some t)
    (hfc : ∀ d bits, ins = .ConstFloatBits d bits → vt[d.val]? = some .F64)
    (run : ssa.verify.set_instr_edge ins map = ok ins') :
    (∀ msg flag, ins' = .RecvPeek msg flag → vt[msg.val]? = some .Term ∧ vt[flag.val]? = some .Bool) ∧
    (∀ tm tb, ins' = .RecvWait tm tb → (tm = none ∧ tb = none) ∨ ∃ d t, tm = some d ∧ tb = some t) ∧
    (∀ d bits, ins' = .ConstFloatBits d bits → vt[d.val]? = some .F64) := by
  cases ins <;>
    try (simp only [ssa.verify.set_instr_edge] at run; obtain rfl := Result.ok_injective run; exact ⟨hpeek, hwait, hfc⟩)
  case RecvWait d t =>
    simp only [ssa.verify.set_instr_edge] at run
    cases t with
    | none =>
      obtain rfl := Result.ok_injective run
      exact ⟨hpeek, hwait, hfc⟩
    | some b =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      have hd := hwait d (some b) rfl
      rcases hd with ⟨_, h⟩ | ⟨d', _, rfl, _⟩
      · cases h
      · exact ⟨fun _ _ heq => (by cases heq),
          fun tm tb heq => (by cases heq; exact .inr ⟨d', _, rfl, rfl⟩),
          fun _ _ heq => (by cases heq)⟩
  case UnboxI64 | IntDiv | IntRem =>
    simp only [ssa.verify.set_instr_edge] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    exact ⟨fun _ _ heq => (by cases heq), fun _ _ heq => (by cases heq), fun _ _ heq => (by cases heq)⟩
  case Add | Sub | Mul | CallDirect | CallBif | CallApply | CallFun | Prim =>
    rename_i exc
    cases exc with
    | none =>
      simp only [ssa.verify.set_instr_edge] at run
      obtain rfl := Result.ok_injective run
      exact ⟨fun _ _ heq => (by cases heq), fun _ _ heq => (by cases heq), fun _ _ heq => (by cases heq)⟩
    | some _ =>
      simp only [ssa.verify.set_instr_edge] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      exact ⟨fun _ _ heq => (by cases heq), fun _ _ heq => (by cases heq), fun _ _ heq => (by cases heq)⟩

private theorem remap_instrs_recv {vt : List ssa.ValType} {map : alloc.vec.Vec U32}
    {instrs result : alloc.vec.Vec ssa.SsaInstr}
    (hwe : WaitOnlyAtEnd instrs.val)
    (hpeek : ∀ msg flag, ssa.SsaInstr.RecvPeek msg flag ∈ instrs.val →
      vt[msg.val]? = some .Term ∧ vt[flag.val]? = some .Bool)
    (hwait : ∀ tm tb, ssa.SsaInstr.RecvWait tm tb ∈ instrs.val →
      (tm = none ∧ tb = none) ∨ ∃ d t, tm = some d ∧ tb = some t)
    (hfc : ∀ d bits, ssa.SsaInstr.ConstFloatBits d bits ∈ instrs.val → vt[d.val]? = some .F64)
    (run : ssa.verify.compact_and_mark_loops_core_loop1_loop0 map instrs 0#usize = ok result) :
    WaitOnlyAtEnd result.val ∧
    (∀ msg flag, ssa.SsaInstr.RecvPeek msg flag ∈ result.val →
      vt[msg.val]? = some .Term ∧ vt[flag.val]? = some .Bool) ∧
    (∀ tm tb, ssa.SsaInstr.RecvWait tm tb ∈ result.val →
      (tm = none ∧ tb = none) ∨ ∃ d t, tm = some d ∧ tb = some t) ∧
    (∀ d bits, ssa.SsaInstr.ConstFloatBits d bits ∈ result.val → vt[d.val]? = some .F64) := by
  have setWe : ∀ (l : List ssa.SsaInstr) (k : Nat) (x : ssa.SsaInstr),
      WaitOnlyAtEnd l →
      (∀ (hk : k < l.length), (∀ tm tb, l[k] ≠ .RecvWait tm tb) → ∀ tm tb, x ≠ .RecvWait tm tb) →
      WaitOnlyAtEnd (l.set k x) := by
    intro l
    induction l with
    | nil => intro _ _ _ _; simp [WaitOnlyAtEnd]
    | cons a rest ih =>
      intro k x hl hx
      cases k with
      | zero =>
        simp only [List.set_cons_zero]
        cases rest with
        | nil => trivial
        | cons b bs =>
          exact ⟨hx (by simp) hl.1, hl.2⟩
      | succ k' =>
        simp only [List.set_cons_succ]
        cases rest with
        | nil => trivial
        | cons b bs =>
          exact waitOnlyAtEnd_cons_notWait hl.1 (ih k' x hl.2 (fun hk hnb => hx (Nat.succ_lt_succ hk) (by simpa using hnb)))
  unfold ssa.verify.compact_and_mark_loops_core_loop1_loop0 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun state : alloc.vec.Vec ssa.SsaInstr × Usize =>
      WaitOnlyAtEnd state.1.val ∧
      (∀ msg flag, ssa.SsaInstr.RecvPeek msg flag ∈ state.1.val →
        vt[msg.val]? = some .Term ∧ vt[flag.val]? = some .Bool) ∧
      (∀ tm tb, ssa.SsaInstr.RecvWait tm tb ∈ state.1.val →
        (tm = none ∧ tb = none) ∨ ∃ d t, tm = some d ∧ tb = some t) ∧
      (∀ d bits, ssa.SsaInstr.ConstFloatBits d bits ∈ state.1.val → vt[d.val]? = some .F64))
    (fun r =>
      WaitOnlyAtEnd r.val ∧
      (∀ msg flag, ssa.SsaInstr.RecvPeek msg flag ∈ r.val →
        vt[msg.val]? = some .Term ∧ vt[flag.val]? = some .Bool) ∧
      (∀ tm tb, ssa.SsaInstr.RecvWait tm tb ∈ r.val →
        (tm = none ∧ tb = none) ∨ ∃ d t, tm = some d ∧ tb = some t) ∧
      (∀ d bits, ssa.SsaInstr.ConstFloatBits d bits ∈ r.val → vt[d.val]? = some .F64))
    ?_ ?_ _ _ ⟨hwe, hpeek, hwait, hfc⟩ run
  · rintro ⟨cur, j⟩ next ⟨cwe, cpk, cwt, cfc⟩ step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨si, back⟩, siAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ siAt
      obtain ⟨si', edgeRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have hpr := set_instr_edge_recv_preserve
        (fun m f eq => cpk m f (eq ▸ List.getElem_mem inside))
        (fun tm tb eq => cwt tm tb (eq ▸ List.getElem_mem inside))
        (fun d bits eq => cfc d bits (eq ▸ List.getElem_mem inside))
        edgeRun
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      refine ⟨?_, ?_, ?_, ?_⟩
      · change WaitOnlyAtEnd (cur.set j si').val
        rw [alloc.vec.Vec.set_val_eq]
        exact setWe cur.val j.val si' cwe (fun _ hn => set_instr_edge_notWait hn edgeRun)
      · intro msg flag mem
        change ssa.SsaInstr.RecvPeek msg flag ∈ (cur.set j si').val at mem
        rw [alloc.vec.Vec.set_val_eq] at mem
        rcases List.mem_or_eq_of_mem_set mem with old | eq
        · exact cpk msg flag old
        · exact hpr.1 msg flag eq.symm
      · intro tm tb mem
        change ssa.SsaInstr.RecvWait tm tb ∈ (cur.set j si').val at mem
        rw [alloc.vec.Vec.set_val_eq] at mem
        rcases List.mem_or_eq_of_mem_set mem with old | eq
        · exact cwt tm tb old
        · exact hpr.2.1 tm tb eq.symm
      · intro d bits mem
        change ssa.SsaInstr.ConstFloatBits d bits ∈ (cur.set j si').val at mem
        rw [alloc.vec.Vec.set_val_eq] at mem
        rcases List.mem_or_eq_of_mem_set mem with old | eq
        · exact cfc d bits old
        · exact hpr.2.2 d bits eq.symm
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

theorem header_recv {vt : List ssa.ValType} {flag : Bool} {instrs : List ssa.SsaInstr}
    (hwe : WaitOnlyAtEnd instrs)
    (hpk : ∀ msg fl, ssa.SsaInstr.RecvPeek msg fl ∈ instrs →
      vt[msg.val]? = some .Term ∧ vt[fl.val]? = some .Bool)
    (hwt : ∀ tm tb, ssa.SsaInstr.RecvWait tm tb ∈ instrs →
      (tm = none ∧ tb = none) ∨ ∃ d t, tm = some d ∧ tb = some t)
    (hfc : ∀ d bits, ssa.SsaInstr.ConstFloatBits d bits ∈ instrs → vt[d.val]? = some .F64) :
    WaitOnlyAtEnd (BeamcProofs.Opt.Extracted.LiftCompaction.headerInstructions flag instrs) ∧
    (∀ msg fl, ssa.SsaInstr.RecvPeek msg fl ∈ BeamcProofs.Opt.Extracted.LiftCompaction.headerInstructions flag instrs →
      vt[msg.val]? = some .Term ∧ vt[fl.val]? = some .Bool) ∧
    (∀ tm tb, ssa.SsaInstr.RecvWait tm tb ∈ BeamcProofs.Opt.Extracted.LiftCompaction.headerInstructions flag instrs →
      (tm = none ∧ tb = none) ∨ ∃ d t, tm = some d ∧ tb = some t) ∧
    (∀ d bits, ssa.SsaInstr.ConstFloatBits d bits ∈ BeamcProofs.Opt.Extracted.LiftCompaction.headerInstructions flag instrs →
      vt[d.val]? = some .F64) := by
  unfold BeamcProofs.Opt.Extracted.LiftCompaction.headerInstructions
  split
  · split
    · exact ⟨hwe, hpk, hwt, hfc⟩
    · refine ⟨waitOnlyAtEnd_cons_notWait (by intro _ _ h; cases h) hwe, ?_, ?_, ?_⟩
      · intro msg fl mem
        rcases List.mem_cons.mp mem with h | rest
        · cases h
        · exact hpk msg fl rest
      · intro tm tb mem
        rcases List.mem_cons.mp mem with h | rest
        · cases h
        · exact hwt tm tb rest
      · intro d bits mem
        rcases List.mem_cons.mp mem with h | rest
        · cases h
        · exact hfc d bits rest
  · exact ⟨hwe, hpk, hwt, hfc⟩

private theorem header_mem_recvWait {flag : Bool} {instrs : List ssa.SsaInstr} {tm tb}
    (hm : ssa.SsaInstr.RecvWait tm tb ∈ BeamcProofs.Opt.Extracted.LiftCompaction.headerInstructions flag instrs) :
    ssa.SsaInstr.RecvWait tm tb ∈ instrs := by
  unfold BeamcProofs.Opt.Extracted.LiftCompaction.headerInstructions at hm
  split at hm
  · split at hm
    · exact hm
    · rcases List.mem_cons.mp hm with h | rest
      · cases h
      · exact rest
  · exact hm

/-- Compaction preserves `RecvBlockOk`. -/
theorem compacted_recv {vt : List ssa.ValType} {source output : alloc.vec.Vec ssa.SsaBlock}
    (fits : source.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok output))
    (rows : ∀ (k : Nat) (blk : ssa.SsaBlock), source.val[k]? = some blk → RecvBlockOk vt blk) :
    ∀ final ∈ output.val, RecvBlockOk vt final := by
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
      layout.2 k (by rw [← size, ← idsLength]; exact kInside) id source.val[k] idAt idPresent (List.getElem?_eq_getElem kSource)
    rw [rank] at atMoved
    obtain ⟨result, flag, atResult, _, shape, instructions⟩ := marks.2 _ _ atMoved
    obtain rfl : result = final := Option.some.inj (atResult.symm.trans atR)
    have hsrc := rows k source.val[k] (List.getElem?_eq_getElem kSource)
    obtain ⟨_, _, instrsRun, termRun⟩ := remapped
    obtain ⟨hwe, hpk, hwt, hfc⟩ := remap_instrs_recv hsrc.1
      (fun m f hm => hsrc.2.1 m f hm)
      (fun tm tb hm => (hsrc.2.2.1 tm tb hm).1)
      (fun d bits hm => hsrc.2.2.2 d bits hm)
      instrsRun
    obtain ⟨hwe', hpk', hwt', hfc'⟩ := header_recv hwe hpk hwt hfc
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [instructions]; exact hwe'
    · intro msg fl hm; rw [instructions] at hm; exact hpk' msg fl hm
    · intro tm tb hm
      rw [instructions] at hm
      refine ⟨hwt' tm tb hm, ?_⟩
      have hmOrig : ∃ tm0 tb0, ssa.SsaInstr.RecvWait tm0 tb0 ∈ source.val[k].instrs.val := by
        unfold ssa.verify.compact_and_mark_loops_core_loop1_loop0 at instrsRun
        have hex : ∀ (l : List ssa.SsaInstr),
            (∃ tm0 tb0, ssa.SsaInstr.RecvWait tm0 tb0 ∈ l) →
            (∀ tm0 tb0, ssa.SsaInstr.RecvWait tm0 tb0 ∈ l → False) → False := by
          intro _ ⟨a, b, hab⟩ hn; exact hn a b hab
        by_contra hno
        have hno' : ∀ tm0 tb0, ssa.SsaInstr.RecvWait tm0 tb0 ∉ source.val[k].instrs.val :=
          fun a b h => hno ⟨a, b, h⟩
        have hall := BeamcProofs.Opt.Escape.loop_success _
          (fun st : alloc.vec.Vec ssa.SsaInstr × Usize =>
            ∀ a b, ssa.SsaInstr.RecvWait a b ∉ st.1.val)
          (fun res => ∀ a b, ssa.SsaInstr.RecvWait a b ∉ res.val)
          (by
            rintro ⟨cur, j⟩ next kept step
            simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
            split at step
            · obtain ⟨⟨si, back⟩, siAt, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨inside, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ siAt
              obtain ⟨si', edgeRun, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
              intro a b mem
              change ssa.SsaInstr.RecvWait a b ∈ (cur.set j si').val at mem
              rw [alloc.vec.Vec.set_val_eq] at mem
              rcases List.mem_or_eq_of_mem_set mem with old | eq
              · exact kept a b old
              · exact set_instr_edge_notWait (fun tm tb h => kept tm tb (h ▸ List.getElem_mem inside))
                  edgeRun a b eq.symm
            · cases Result.ok_injective step)
          (by
            rintro ⟨cur, j⟩ final' kept step
            simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
            split at step
            · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              cases Result.ok_injective step
            · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
              exact kept)
          _ _ hno' instrsRun
        exact hall tm tb (header_mem_recvWait hm)
      obtain ⟨tm0, tb0, hm0⟩ := hmOrig
      obtain ⟨dst, args, hjump⟩ := (hsrc.2.2.1 tm0 tb0 hm0).2
      rw [hjump] at termRun
      unfold ssa.verify.remap_term at termRun
      obtain ⟨_, _, termRun⟩ := (bind_eq_ok _ _ _).mp termRun
      obtain ⟨dst', _, termRun⟩ := (bind_eq_ok _ _ _).mp termRun
      obtain hterm := Result.ok_injective termRun
      exact ⟨dst', args, by rw [shape, ← hterm]⟩
    · intro d bits hm; rw [instructions] at hm; exact hfc' d bits hm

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
      layout.2 k (by rw [← size, ← idsLength]; exact kInside) id source.val[k] idAt idPresent (List.getElem?_eq_getElem kSource)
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

theorem holdsN_bind_mid_keep {α β : Type} {first : Result α} {next : α → Result β}
    {mid : α → Prop} {good : β → Prop} {pre : Prop}
    (h1 : HoldsN first mid pre)
    (h2 : ∀ value, first = ok value → HoldsN (next value) good (pre ∧ mid value)) :
    HoldsN (Std.bind first next) good pre := by
  intro hp out run
  obtain ⟨value, step, run⟩ := (bind_eq_ok _ _ _).mp run
  exact h2 value step ⟨hp, h1 hp value step⟩ out run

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

theorem make_tuple_instr_notRecv {dst : ssa.ValId} {elems : alloc.vec.Vec ssa.ValId} {ins : ssa.SsaInstr}
    (h : ssa.lift.make_tuple_instr dst elems = ok ins) :
    (∀ msg flag, ins ≠ .RecvPeek msg flag) ∧ (∀ tm tb, ins ≠ .RecvWait tm tb) := by
  obtain rfl := Result.ok_injective h
  exact And.intro (fun _ _ heq => by cases heq) (fun _ _ heq => by cases heq)

theorem make_tuple_instr_notFloat {dst : ssa.ValId} {elems : alloc.vec.Vec ssa.ValId} {ins : ssa.SsaInstr}
    (h : ssa.lift.make_tuple_instr dst elems = ok ins) :
    ∀ d bits, ins ≠ .ConstFloatBits d bits := by
  obtain rfl := Result.ok_injective h; intro _ _ heq; cases heq

theorem tuple_element_instr {dst tuple : ssa.ValId} {idx : U32} {ins : ssa.SsaInstr}
    (h : ssa.lift.tuple_element_instr dst tuple idx = ok ins) : NInstrLoose ins := by
  obtain rfl := Result.ok_injective h; trivial

theorem tuple_element_instr_notRecv {dst tuple : ssa.ValId} {idx : U32} {ins : ssa.SsaInstr}
    (h : ssa.lift.tuple_element_instr dst tuple idx = ok ins) :
    (∀ msg flag, ins ≠ .RecvPeek msg flag) ∧ (∀ tm tb, ins ≠ .RecvWait tm tb) := by
  obtain rfl := Result.ok_injective h
  exact And.intro (fun _ _ heq => by cases heq) (fun _ _ heq => by cases heq)

theorem tuple_element_instr_notFloat {dst tuple : ssa.ValId} {idx : U32} {ins : ssa.SsaInstr}
    (h : ssa.lift.tuple_element_instr dst tuple idx = ok ins) :
    ∀ d bits, ins ≠ .ConstFloatBits d bits := by
  obtain rfl := Result.ok_injective h; intro _ _ heq; cases heq

theorem cons_element_instr {dst list : ssa.ValId} {head : Bool} {ins : ssa.SsaInstr}
    (h : ssa.lift.cons_element_instr dst list head = ok ins) : NInstrLoose ins := by
  unfold ssa.lift.cons_element_instr at h
  split at h <;> (obtain rfl := Result.ok_injective h; trivial)

theorem cons_element_instr_notRecv {dst list : ssa.ValId} {head : Bool} {ins : ssa.SsaInstr}
    (h : ssa.lift.cons_element_instr dst list head = ok ins) :
    (∀ msg flag, ins ≠ .RecvPeek msg flag) ∧ (∀ tm tb, ins ≠ .RecvWait tm tb) := by
  unfold ssa.lift.cons_element_instr at h
  split at h <;> (obtain rfl := Result.ok_injective h; exact And.intro (fun _ _ heq => by cases heq) (fun _ _ heq => by cases heq))

theorem cons_element_instr_notFloat {dst list : ssa.ValId} {head : Bool} {ins : ssa.SsaInstr}
    (h : ssa.lift.cons_element_instr dst list head = ok ins) :
    ∀ d bits, ins ≠ .ConstFloatBits d bits := by
  unfold ssa.lift.cons_element_instr at h
  split at h <;> (obtain rfl := Result.ok_injective h; intro _ _ heq; cases heq)

theorem bitstring_create_instr_notRecv {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {unit : U32} {fail1 : Option ssa.BlockId} {segs : alloc.vec.Vec ssa.BsSegment} {ins : ssa.SsaInstr}
    (h : ssa.lift.bitstring_create_instr dst args fail1 unit segs = ok ins) :
    (∀ msg flag, ins ≠ .RecvPeek msg flag) ∧ (∀ tm tb, ins ≠ .RecvWait tm tb) := by
  unfold ssa.lift.bitstring_create_instr ssa.lift.result_primitive at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h
  exact And.intro (fun _ _ heq => by cases heq) (fun _ _ heq => by cases heq)

theorem bitstring_create_instr_notFloat {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {unit : U32} {fail1 : Option ssa.BlockId} {segs : alloc.vec.Vec ssa.BsSegment} {ins : ssa.SsaInstr}
    (h : ssa.lift.bitstring_create_instr dst args fail1 unit segs = ok ins) :
    ∀ d bits, ins ≠ .ConstFloatBits d bits := by
  unfold ssa.lift.bitstring_create_instr ssa.lift.result_primitive at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h; intro _ _ heq; cases heq

theorem map_put_instr_notRecv {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {fail1 : Option ssa.BlockId} {exact : Bool} {ins : ssa.SsaInstr}
    (h : ssa.lift.map_put_instr dst args fail1 exact = ok ins) :
    (∀ msg flag, ins ≠ .RecvPeek msg flag) ∧ (∀ tm tb, ins ≠ .RecvWait tm tb) := by
  unfold ssa.lift.map_put_instr ssa.lift.result_primitive at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h
  exact And.intro (fun _ _ heq => by cases heq) (fun _ _ heq => by cases heq)

theorem map_put_instr_notFloat {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {fail1 : Option ssa.BlockId} {exact : Bool} {ins : ssa.SsaInstr}
    (h : ssa.lift.map_put_instr dst args fail1 exact = ok ins) :
    ∀ d bits, ins ≠ .ConstFloatBits d bits := by
  unfold ssa.lift.map_put_instr ssa.lift.result_primitive at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h; intro _ _ heq; cases heq

theorem comparison_instr_notRecv {dst : ssa.ValId} {op : ssa.CmpOp} {lhs rhs : ssa.ValId}
    {ins : ssa.SsaInstr}
    (h : ssa.lift.comparison_instr dst op lhs rhs = ok ins) :
    (∀ msg flag, ins ≠ .RecvPeek msg flag) ∧ (∀ tm tb, ins ≠ .RecvWait tm tb) := by
  unfold ssa.lift.comparison_instr at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h
  exact And.intro (fun _ _ heq => by cases heq) (fun _ _ heq => by cases heq)

theorem comparison_instr_notFloat {dst : ssa.ValId} {op : ssa.CmpOp} {lhs rhs : ssa.ValId}
    {ins : ssa.SsaInstr}
    (h : ssa.lift.comparison_instr dst op lhs rhs = ok ins) :
    ∀ d bits, ins ≠ .ConstFloatBits d bits := by
  unfold ssa.lift.comparison_instr at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h; intro _ _ heq; cases heq

theorem effect_primitive_notRecv {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {fail1 : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (h : ssa.lift.effect_primitive op args fail1 = ok ins) :
    (∀ msg flag, ins ≠ .RecvPeek msg flag) ∧ (∀ tm tb, ins ≠ .RecvWait tm tb) := by
  obtain rfl := Result.ok_injective h
  exact And.intro (fun _ _ heq => by cases heq) (fun _ _ heq => by cases heq)

theorem effect_primitive_notFloat {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {fail1 : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (h : ssa.lift.effect_primitive op args fail1 = ok ins) :
    ∀ d bits, ins ≠ .ConstFloatBits d bits := by
  obtain rfl := Result.ok_injective h; intro _ _ heq; cases heq

theorem get_exception_instr_notRecv {«class» reason stack : ssa.ValId} {ins : ssa.SsaInstr}
    (h : ssa.lift.get_exception_instr «class» reason stack = ok ins) :
    (∀ msg flag, ins ≠ .RecvPeek msg flag) ∧ (∀ tm tb, ins ≠ .RecvWait tm tb) := by
  unfold ssa.lift.get_exception_instr at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h
  exact And.intro (fun _ _ heq => by cases heq) (fun _ _ heq => by cases heq)

theorem get_exception_instr_notFloat {«class» reason stack : ssa.ValId} {ins : ssa.SsaInstr}
    (h : ssa.lift.get_exception_instr «class» reason stack = ok ins) :
    ∀ d bits, ins ≠ .ConstFloatBits d bits := by
  unfold ssa.lift.get_exception_instr at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h; intro _ _ heq; cases heq

theorem constant_instr_notRecv {dst : ssa.ValId} {c : ssa.lift.TermConstant} {ins : ssa.SsaInstr}
    (h : ssa.lift.constant_instr dst c = ok ins) :
    (∀ msg flag, ins ≠ .RecvPeek msg flag) ∧ (∀ tm tb, ins ≠ .RecvWait tm tb) := by
  cases c <;> simp [ssa.lift.constant_instr] at h <;> subst h <;>
    exact And.intro (fun _ _ heq => by cases heq) (fun _ _ heq => by cases heq)

theorem constant_instr_notFloat {dst : ssa.ValId} {c : ssa.lift.TermConstant} {ins : ssa.SsaInstr}
    (h : ssa.lift.constant_instr dst c = ok ins) :
    ∀ d bits, ins ≠ .ConstFloatBits d bits := by
  cases c <;> simp [ssa.lift.constant_instr] at h <;> subst h <;> intro _ _ heq <;> cases heq

theorem call_instr_notRecv {dst : ssa.ValId} {callee : ssa.lift.CallTarget}
    {args : alloc.vec.Vec ssa.ValId} {exc : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (h : ssa.lift.call_instr dst callee args exc = ok ins) :
    (∀ msg flag, ins ≠ .RecvPeek msg flag) ∧ (∀ tm tb, ins ≠ .RecvWait tm tb) := by
  cases callee with
  | Direct _ =>
    unfold ssa.lift.call_instr at h; dsimp only at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain rfl := Result.ok_injective h
    exact And.intro (fun _ _ heq => by cases heq) (fun _ _ heq => by cases heq)
  | Closure _ | Import _ _ | Apply _ _ =>
    unfold ssa.lift.call_instr at h; dsimp only at h
    obtain rfl := Result.ok_injective h
    exact And.intro (fun _ _ heq => by cases heq) (fun _ _ heq => by cases heq)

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

theorem call_instr_notFloat {dst : ssa.ValId} {callee : ssa.lift.CallTarget}
    {args : alloc.vec.Vec ssa.ValId} {exc : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (h : ssa.lift.call_instr dst callee args exc = ok ins) :
    ∀ d bits, ins ≠ .ConstFloatBits d bits := by
  cases callee with
  | Direct _ =>
    unfold ssa.lift.call_instr at h; dsimp only at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain rfl := Result.ok_injective h; intro _ _ heq; cases heq
  | Closure _ | Import _ _ | Apply _ _ =>
    unfold ssa.lift.call_instr at h; dsimp only at h
    obtain rfl := Result.ok_injective h; intro _ _ heq; cases heq

theorem bif_instr_notRecv {dst m f : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {fail1 : Option ssa.BlockId} {arith : Option ssa.lift.ArithmeticOp} {ins : ssa.SsaInstr}
    (h : ssa.lift.bif_instr dst m f args fail1 arith = ok ins) :
    (∀ msg flag, ins ≠ .RecvPeek msg flag) ∧ (∀ tm tb, ins ≠ .RecvWait tm tb) := by
  unfold ssa.lift.bif_instr at h
  cases arith with
  | none =>
    dsimp only at h; obtain rfl := Result.ok_injective h
    exact And.intro (fun _ _ heq => by cases heq) (fun _ _ heq => by cases heq)
  | some op =>
    cases op <;> (
      dsimp only at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain rfl := Result.ok_injective h
      exact And.intro (fun _ _ heq => by cases heq) (fun _ _ heq => by cases heq))

theorem bif_instr_notFloat {dst m f : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {fail1 : Option ssa.BlockId} {arith : Option ssa.lift.ArithmeticOp} {ins : ssa.SsaInstr}
    (h : ssa.lift.bif_instr dst m f args fail1 arith = ok ins) :
    ∀ d bits, ins ≠ .ConstFloatBits d bits := by
  unfold ssa.lift.bif_instr at h
  cases arith with
  | none => dsimp only at h; obtain rfl := Result.ok_injective h; intro _ _ heq; cases heq
  | some op =>
    cases op <;> (
      dsimp only at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain rfl := Result.ok_injective h; intro _ _ heq; cases heq)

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

theorem terminate_block_recv (self : FnLift) (t : ssa.SsaTerm)
    {b1 : Slice ssa.SsaBlock} {c1 : Option U32}
    (hrecv : RecvInv self)
    (run : ssa.lift.terminate_block self.blocks.slice self.cur t = ok (b1, c1)) :
    RecvInv { self with blocks := { slice := b1 }, cur := c1 } := by
  intro hfit
  cases hcur : self.cur with
  | none =>
    rw [hcur] at run; simp only [ssa.lift.terminate_block] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨(hrecv hfit).1, fun _ hc => by cases hc⟩
  | some c =>
    rw [hcur] at run
    by_cases inside : c.val < self.blocks.val.length
    · obtain ⟨actual', done, rows⟩ :=
        BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec self.blocks.slice c t inside
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans run))
      have hfit0 : self.blocks.val.length < 2 ^ 32 := by
        change actual'.val.length < 2 ^ 32 at hfit; rwa [rows, List.length_set] at hfit
      have hrecv' := hrecv hfit0
      refine ⟨?_, fun _ hc => by cases hc⟩
      intro k blk atK
      change actual'.val[k]? = some blk at atK; rw [rows] at atK
      by_cases hkc : k = c.val
      · subst hkc
        have atK' : (self.blocks.val.set c.val _)[c.val]? = some blk := atK
        rw [List.getElem?_set_self inside] at atK'
        obtain rfl := Option.some.inj atK'
        have hrb := hrecv'.1 c.val self.blocks.val[c.val] (List.getElem?_eq_getElem inside)
        have hnoW := (hrecv'.2 c hcur).2 self.blocks.val[c.val] (List.getElem?_eq_getElem inside)
        exact ⟨hrb.1, hrb.2.1, fun tm tb hm => absurd rfl (hnoW _ hm tm tb), hrb.2.2.2⟩
      · rw [List.getElem?_set_ne (Ne.symm hkc)] at atK
        exact hrecv'.1 k blk atK
    · exfalso
      simp only [ssa.lift.terminate_block, lift, bind_ok] at run
      obtain ⟨⟨_, _⟩, read, _⟩ := (bind_eq_ok _ _ _).mp run
      unfold Slice.index_mut_usize at read
      obtain ⟨_, atIndex, _⟩ := (bind_eq_ok _ _ _).mp read
      obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atIndex
      rw [BeamcProofs.Ssa.cast_usize] at bound; exact inside bound

theorem finish_return_recv (self : FnLift) (value : ssa.ValId)
    {b1 : Slice ssa.SsaBlock} {c1 : Option U32}
    (hrecv : RecvInv self)
    (run : ssa.lift.finish_return self.blocks.slice self.cur value = ok (b1, c1)) :
    RecvInv { self with blocks := { slice := b1 }, cur := c1 } := by
  unfold ssa.lift.finish_return at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact terminate_block_recv self _ hrecv run

theorem finish_raise_recv (self : FnLift) (cls : U64) (reason : ssa.ValId)
    {b1 : Slice ssa.SsaBlock} {c1 : Option U32}
    (hrecv : RecvInv self)
    (run : ssa.lift.finish_raise self.blocks.slice self.cur cls reason = ok (b1, c1)) :
    RecvInv { self with blocks := { slice := b1 }, cur := c1 } :=
  terminate_block_recv self _ hrecv run

theorem finish_jump_recv (self : FnLift) (target : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId)
    {b1 : Slice ssa.SsaBlock} {c1 : Option U32}
    (hrecv : RecvInv self)
    (run : ssa.lift.finish_jump self.blocks.slice self.cur target args = ok (b1, c1)) :
    RecvInv { self with blocks := { slice := b1 }, cur := c1 } :=
  terminate_block_recv self _ hrecv run

theorem finish_switch_recv (self : FnLift) (value : ssa.ValId) (kind : ssa.SwitchKind)
    (cases : alloc.vec.Vec ssa.SwitchCase) (target : ssa.BlockId)
    (args : alloc.vec.Vec ssa.ValId)
    {b1 : Slice ssa.SsaBlock} {c1 : Option U32}
    (hrecv : RecvInv self)
    (run : ssa.lift.finish_switch self.blocks.slice self.cur value kind cases target args = ok (b1, c1)) :
    RecvInv { self with blocks := { slice := b1 }, cur := c1 } :=
  terminate_block_recv self _ hrecv run

theorem finish_tail_call_recv (self : FnLift) (target : ssa.lift.CallTarget) (args : alloc.vec.Vec ssa.ValId)
    {b1 : Slice ssa.SsaBlock} {c1 : Option U32}
    (hrecv : RecvInv self)
    (run : ssa.lift.finish_tail_call self.blocks.slice self.cur target args = ok (b1, c1)) :
    RecvInv { self with blocks := { slice := b1 }, cur := c1 } := by
  unfold ssa.lift.finish_tail_call at run
  obtain ⟨term, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact terminate_block_recv self term hrecv run

end FinishN

/-! ## Core workers -/

namespace WorkerN

theorem emit (self : FnLift) (ins : ssa.SsaInstr) (plain : NInstrLoose ins)
    (notPeek : ∀ msg flag, ins ≠ .RecvPeek msg flag := by intro _ _ h; cases h)
    (notWait : ∀ tm tb, ins ≠ .RecvWait tm tb := by intro _ _ h; cases h)
    (notFloat : ∀ d bits, ins ≠ .ConstFloatBits d bits := by intro _ _ h; cases h) :
    HoldsN (FnLift.emit self ins) NGoodLoose (NGoodLoose self) := by
  intro ⟨hok, hrecv⟩ out run
  unfold FnLift.emit at run
  cases hc : self.cur with
  | none =>
    simp only [hc] at run
    obtain rfl := Result.ok_injective run; exact ⟨hok, hrecv⟩
  | some c =>
    simp only [hc, lift, bind_ok] at run
    obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, hsbEq, rfl⟩ := vidx_mut_ok _ _ _ _ idxRun
    obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    have hcast : (UScalar.cast .Usize c : Usize).val = c.val := BeamcProofs.Ssa.cast_usize c
    have hsbAt : self.blocks.val[c.val]? = some sb := by
      have := List.getElem?_eq_getElem inside; rw [← hsbEq, hcast] at this; exact this
    have hv : v.val = sb.instrs.val ++ [ins] := BeamcProofs.Ssa.push_ok _ _ _ pushed
    have hblocks : (self.blocks.set (UScalar.cast .Usize c) { sb with instrs := v }).val =
        self.blocks.val.set c.val { sb with instrs := v } := by
      rw [alloc.vec.Vec.set_val_eq, hcast]
    refine ⟨?_, ?_⟩
    · change NRowsLoose (self.blocks.set _ _).val
      rw [hblocks]
      refine nRowsLoose_set_instrs hok hsbAt ?_ rfl
      intro x mem
      change x ∈ v.val at mem; rw [hv] at mem
      rcases List.mem_append.mp mem with old | new
      · exact (hok _ _ hsbAt).1 x old
      · obtain rfl := List.mem_singleton.mp new; exact plain
    · intro hfit
      have hfit0 : self.blocks.val.length < 2 ^ 32 := by
        change (self.blocks.set _ _).val.length < 2 ^ 32 at hfit
        rwa [hblocks, List.length_set] at hfit
      have hrecv' := hrecv hfit0
      refine ⟨?_, ?_⟩
      · intro k blk atK
        change (self.blocks.set _ _).val[k]? = some blk at atK
        rw [hblocks] at atK
        by_cases hkc : k = c.val
        · subst hkc
          have hlt : c.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp hsbAt).1
          rw [List.getElem?_set_self hlt] at atK
          obtain rfl := Option.some.inj atK
          have hrb := hrecv'.1 c.val sb hsbAt
          have hnoW := (hrecv'.2 c (by rwa [← hc])).2 sb hsbAt
          refine ⟨?_, ?_, ?_, ?_⟩
          · change WaitOnlyAtEnd v.val; rw [hv]
            exact waitOnlyAtEnd_append_notWait hrb.1 hnoW
          · intro msg flag mem
            change ssa.SsaInstr.RecvPeek msg flag ∈ v.val at mem; rw [hv] at mem
            rcases List.mem_append.mp mem with old | new
            · exact hrb.2.1 msg flag old
            · exact absurd (List.mem_singleton.mp new).symm (notPeek msg flag)
          · intro tm tb mem
            change ssa.SsaInstr.RecvWait tm tb ∈ v.val at mem; rw [hv] at mem
            rcases List.mem_append.mp mem with old | new
            · exact hrb.2.2.1 tm tb old
            · exact absurd (List.mem_singleton.mp new).symm (notWait tm tb)
          · intro d bits mem
            change ssa.SsaInstr.ConstFloatBits d bits ∈ v.val at mem; rw [hv] at mem
            rcases List.mem_append.mp mem with old | new
            · exact hrb.2.2.2 d bits old
            · exact absurd (List.mem_singleton.mp new).symm (notFloat d bits)
        · rw [List.getElem?_set_ne (Ne.symm hkc)] at atK
          exact hrecv'.1 k blk atK
      · intro c' hc'
        have hcc' : c' = c := Option.some.inj hc'.symm
        rw [hcc']
        have hlt : c.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp hsbAt).1
        refine ⟨by change c.val < (self.blocks.set _ _).val.length; rw [hblocks, List.length_set]; exact hlt, ?_⟩
        intro blk' atK'
        change (self.blocks.set _ _).val[c.val]? = some blk' at atK'
        rw [hblocks, List.getElem?_set_self hlt] at atK'
        obtain rfl := Option.some.inj atK'
        intro i hi tm tb
        change i ∈ v.val at hi; rw [hv] at hi
        rcases List.mem_append.mp hi with old | new
        · exact (hrecv'.2 c hc).2 sb hsbAt i old tm tb
        · obtain rfl := List.mem_singleton.mp new; exact notWait tm tb

theorem emit_in (self : FnLift) (b : U32) (ins : ssa.SsaInstr) (plain : NInstrLoose ins)
    (noWaitBefore : ∀ r, self.blocks.val[b.val]? = some r → ∀ i ∈ r.instrs.val, ∀ tm tb, i ≠ .RecvWait tm tb)
    (notPeek : ∀ msg flag, ins ≠ .RecvPeek msg flag := by intro _ _ h; cases h)
    (notWait : ∀ tm tb, ins ≠ .RecvWait tm tb := by intro _ _ h; cases h)
    (notFloat : ∀ d bits, ins ≠ .ConstFloatBits d bits := by intro _ _ h; cases h) :
    HoldsN (FnLift.emit_in self b ins) NGoodLoose (NGoodLoose self) := by
  intro ⟨okS, hrecv⟩ out run
  unfold FnLift.emit_in at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨row, put⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨body, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨found, stored⟩ := LiftEmissionGrowth.index_mut_post _ _ _ opened
  dsimp only at found stored; subst stored
  have found' := found
  rw [BeamcProofs.Ssa.cast_usize] at found
  obtain rfl := Result.ok_injective run
  have hbody : body.val = row.instrs.val ++ [ins] := BeamcProofs.Ssa.push_ok _ _ _ push
  have hblocks : (self.blocks.set (UScalar.cast .Usize b) { row with instrs := body }).val =
      self.blocks.val.set b.val { row with instrs := body } := by
    rw [alloc.vec.Vec.set_val_eq, BeamcProofs.Ssa.cast_usize]
  refine ⟨?_, ?_⟩
  · change NRowsLoose (self.blocks.set _ _).val
    rw [alloc.vec.Vec.set_val_eq]
    refine nRowsLoose_set_instrs okS found' ?_ rfl
    intro x mem
    change x ∈ body.val at mem; rw [hbody] at mem
    rcases List.mem_append.mp mem with old | new
    · exact (okS _ _ found).1 x old
    · obtain rfl := List.mem_singleton.mp new; exact plain
  · intro hfit
    have hfit0 : self.blocks.val.length < 2 ^ 32 := by
      change (self.blocks.set _ _).val.length < 2 ^ 32 at hfit
      rwa [hblocks, List.length_set] at hfit
    have hrecv' := hrecv hfit0
    refine ⟨?_, ?_⟩
    · intro k blk atK
      change (self.blocks.set _ _).val[k]? = some blk at atK
      rw [hblocks] at atK
      by_cases hkb : k = b.val
      · subst hkb
        have hlt : b.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp found).1
        rw [List.getElem?_set_self hlt] at atK
        obtain rfl := Option.some.inj atK
        have hrb := hrecv'.1 b.val row found
        have hnoW := noWaitBefore row found
        refine ⟨?_, ?_, ?_, ?_⟩
        · change WaitOnlyAtEnd body.val; rw [hbody]
          exact waitOnlyAtEnd_append_notWait hrb.1 hnoW
        · intro msg flag mem
          change ssa.SsaInstr.RecvPeek msg flag ∈ body.val at mem; rw [hbody] at mem
          rcases List.mem_append.mp mem with old | new
          · exact hrb.2.1 msg flag old
          · exact absurd (List.mem_singleton.mp new).symm (notPeek msg flag)
        · intro tm tb mem
          change ssa.SsaInstr.RecvWait tm tb ∈ body.val at mem; rw [hbody] at mem
          rcases List.mem_append.mp mem with old | new
          · exact hrb.2.2.1 tm tb old
          · exact absurd (List.mem_singleton.mp new).symm (notWait tm tb)
        · intro d bits mem
          change ssa.SsaInstr.ConstFloatBits d bits ∈ body.val at mem; rw [hbody] at mem
          rcases List.mem_append.mp mem with old | new
          · exact hrb.2.2.2 d bits old
          · exact absurd (List.mem_singleton.mp new).symm (notFloat d bits)
      · rw [List.getElem?_set_ne (Ne.symm hkb)] at atK
        exact hrecv'.1 k blk atK
    · intro c hc
      have hlt := (hrecv'.2 c hc).1
      refine ⟨by change c.val < (self.blocks.set _ _).val.length; rw [hblocks, List.length_set]; exact hlt, ?_⟩
      intro blk' atK'
      change (self.blocks.set _ _).val[c.val]? = some blk' at atK'
      rw [hblocks] at atK'
      by_cases hcb : c.val = b.val
      · have hlt' : b.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp found).1
        rw [hcb, List.getElem?_set_self hlt'] at atK'
        obtain rfl := Option.some.inj atK'
        intro i hi tm tb
        change i ∈ body.val at hi; rw [hbody] at hi
        rcases List.mem_append.mp hi with old | new
        · have hce : c = b := UScalar.eq_of_val_eq hcb
          subst hce; exact (hrecv'.2 c hc).2 row found i old tm tb
        · obtain rfl := List.mem_singleton.mp new; exact notWait tm tb
      · rw [List.getElem?_set_ne (Ne.symm hcb)] at atK'
        exact (hrecv'.2 c hc).2 blk' atK'

theorem new_val (self : FnLift) (t : ssa.ValType) :
    HoldsN (FnLift.new_val self t) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  rintro ⟨okS, hrecv⟩ ⟨id, after⟩ run
  unfold FnLift.new_val at run
  obtain ⟨vts, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have hvts : vts.val = self.val_types.val ++ [t] := BeamcProofs.Ssa.push_ok _ _ _ pushed
  refine ⟨okS, fun hfit => ?_⟩
  have hrecv' := hrecv hfit
  refine ⟨?_, hrecv'.2⟩
  intro k blk atK
  have hrb := hrecv'.1 k blk atK
  refine ⟨hrb.1, ?_, hrb.2.2.1, ?_⟩
  · intro msg flag mem
    obtain ⟨hm, hf⟩ := hrb.2.1 msg flag mem
    have hmlt : msg.val < self.val_types.val.length := (List.getElem?_eq_some_iff.mp hm).1
    have hflt : flag.val < self.val_types.val.length := (List.getElem?_eq_some_iff.mp hf).1
    exact ⟨by change vts.val[msg.val]? = some .Term; rw [hvts, List.getElem?_append_left hmlt]; exact hm,
           by change vts.val[flag.val]? = some .Bool; rw [hvts, List.getElem?_append_left hflt]; exact hf⟩
  · intro d bits mem
    have hd := hrb.2.2.2 d bits mem
    have hdlt : d.val < self.val_types.val.length := (List.getElem?_eq_some_iff.mp hd).1
    change vts.val[d.val]? = some .F64; rw [hvts, List.getElem?_append_left hdlt]; exact hd

theorem emit_constant (self : FnLift) (c : ssa.lift.TermConstant) :
    HoldsN (FnLift.emit_constant self c) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  rintro okS ⟨d, after⟩ run
  unfold FnLift.emit_constant at run
  obtain ⟨⟨d', s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have ok1 := new_val self _ okS _ valRun
  obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨s2, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have hnotPeek : ∀ msg flag, si ≠ .RecvPeek msg flag := by
    cases c <;> simp [ssa.lift.constant_instr] at siRun <;> subst siRun <;> intro _ _ h <;> cases h
  have hnotWait : ∀ tm tb, si ≠ .RecvWait tm tb := by
    cases c <;> simp [ssa.lift.constant_instr] at siRun <;> subst siRun <;> intro _ _ h <;> cases h
  have hnotFloat : ∀ d bits, si ≠ .ConstFloatBits d bits := by
    cases c <;> simp [ssa.lift.constant_instr] at siRun <;> subst siRun <;> intro _ _ h <;> cases h
  exact emit s1 si (MadeN.constant_instr siRun) hnotPeek hnotWait hnotFloat ok1 _ emitRun

theorem const_atom_g (self : FnLift) (g : U32) :
    HoldsN (FnLift.const_atom_g self g) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  intro okS out run; unfold FnLift.const_atom_g at run; exact emit_constant self _ okS out run

theorem new_block (self : FnLift) :
    HoldsN (FnLift.new_block self) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  rintro ⟨okS, hrecv⟩ ⟨_, after⟩ run
  unfold FnLift.new_block at run
  simp only [lift, bind_ok] at run
  obtain ⟨blocks, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have hpush : blocks.val = self.blocks.val ++ [⟨_, alloc.vec.Vec.new _, alloc.vec.Vec.new _, .Unreachable⟩] :=
    BeamcProofs.Ssa.push_ok _ _ _ push
  refine ⟨?_, ?_⟩
  · show NRowsLoose blocks.val
    rw [hpush]
    exact nRowsLoose_append okS (fun _ h => nomatch h) trivial
  · intro hfit
    have hfit0 : self.blocks.val.length < 2 ^ 32 := by
      change blocks.val.length < 2 ^ 32 at hfit
      rw [hpush, List.length_append, List.length_singleton] at hfit; omega
    have hrecv' := hrecv hfit0
    refine ⟨?_, ?_⟩
    · intro k blk atK
      change blocks.val[k]? = some blk at atK
      rw [hpush] at atK
      by_cases hlt : k < self.blocks.val.length
      · rw [List.getElem?_append_left hlt] at atK
        exact hrecv'.1 k blk atK
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at atK
        cases hkn : k - self.blocks.val.length with
        | zero =>
          rw [hkn, List.getElem?_cons_zero] at atK
          obtain rfl := Option.some.inj atK
          exact ⟨trivial, by intro _ _ h; simp [alloc.vec.Vec.new] at h,
            by intro _ _ h; simp [alloc.vec.Vec.new] at h, by intro _ _ h; simp [alloc.vec.Vec.new] at h⟩
        | succ _ => simp [hkn] at atK
    · intro c hc
      have hlt := (hrecv'.2 c hc).1
      refine ⟨by change c.val < blocks.val.length; rw [hpush, List.length_append, List.length_singleton]; omega, ?_⟩
      intro blk atK
      change blocks.val[c.val]? = some blk at atK
      rw [hpush, List.getElem?_append_left hlt] at atK
      exact (hrecv'.2 c hc).2 blk atK

theorem terminate (self : FnLift) (t : ssa.SsaTerm) (plain : NTermLoose t) :
    HoldsN (FnLift.terminate self t) NGoodLoose (NGoodLoose self) := by
  intro ⟨okS, hrecv⟩ out run
  unfold FnLift.terminate at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨s1, o⟩, termRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  refine ⟨FinishN.terminate_block self.blocks.slice self.cur t plain okS (s1, o) termRun, fun hfit => ?_⟩
  refine ⟨?_, ?_⟩
  · cases hcur : self.cur with
    | none =>
      rw [hcur] at termRun
      simp only [ssa.lift.terminate_block] at termRun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective termRun)
      exact (hrecv hfit).1
    | some c =>
      rw [hcur] at termRun
      by_cases inside : c.val < self.blocks.val.length
      · obtain ⟨actual', done, rows⟩ :=
          BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec self.blocks.slice c t inside
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans termRun))
        have hfit0 : self.blocks.val.length < 2 ^ 32 := by
          change actual'.val.length < 2 ^ 32 at hfit
          rwa [rows, List.length_set] at hfit
        have hrecv' := hrecv hfit0
        intro k blk atK
        change actual'.val[k]? = some blk at atK
        rw [rows] at atK
        by_cases hkc : k = c.val
        · subst hkc
          have atK' : (self.blocks.val.set c.val _)[c.val]? = some blk := atK
          rw [List.getElem?_set_self inside] at atK'
          obtain rfl := Option.some.inj atK'
          have hrb := hrecv'.1 c.val self.blocks.val[c.val] (List.getElem?_eq_getElem inside)
          have hnoW := (hrecv'.2 c hcur).2 self.blocks.val[c.val] (List.getElem?_eq_getElem inside)
          exact ⟨hrb.1, hrb.2.1, fun tm tb hm => absurd rfl (hnoW _ hm tm tb), hrb.2.2.2⟩
        · rw [List.getElem?_set_ne (Ne.symm hkc)] at atK
          exact hrecv'.1 k blk atK
      · exfalso
        simp only [ssa.lift.terminate_block, lift, bind_ok] at termRun
        obtain ⟨⟨_, _⟩, read, _⟩ := (bind_eq_ok _ _ _).mp termRun
        unfold Slice.index_mut_usize at read
        obtain ⟨_, atIndex, _⟩ := (bind_eq_ok _ _ _).mp read
        obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atIndex
        rw [BeamcProofs.Ssa.cast_usize] at bound
        exact inside bound
  · intro c hc
    cases hcur : self.cur with
    | none =>
      rw [hcur] at termRun
      simp only [ssa.lift.terminate_block] at termRun
      obtain ⟨_, ho⟩ := Prod.mk.inj (Result.ok_injective termRun)
      rw [← ho] at hc; cases hc
    | some c0 =>
      rw [hcur] at termRun
      by_cases inside : c0.val < self.blocks.val.length
      · obtain ⟨_, done, _⟩ :=
          BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec self.blocks.slice c0 t inside
        obtain ⟨_, ho⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans termRun))
        rw [← ho] at hc; cases hc
      · exfalso
        simp only [ssa.lift.terminate_block, lift, bind_ok] at termRun
        obtain ⟨⟨_, _⟩, read, _⟩ := (bind_eq_ok _ _ _).mp termRun
        unfold Slice.index_mut_usize at read
        obtain ⟨_, atIndex, _⟩ := (bind_eq_ok _ _ _).mp read
        obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atIndex
        rw [BeamcProofs.Ssa.cast_usize] at bound
        exact inside bound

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
    let premise ← whnfR premise
    let goal ← mkFreshExprMVar premise
    let saved ← getGoals
    setGoals [goal.mvarId!]
    let ok ← try
        evalTactic (← `(tactic| narrow_side))
        pure (← getGoals).isEmpty
      catch _ => pure false
    let ok ← if ok then pure true else do
      let saved2 ← getGoals
      setGoals [goal.mvarId!]
      let mut hit := false
      let notRecvLemmas : Array Name := #[
        ``MadeN.bif_instr_notRecv,
        ``MadeN.make_tuple_instr_notRecv,
        ``MadeN.tuple_element_instr_notRecv,
        ``MadeN.cons_element_instr_notRecv,
        ``MadeN.bitstring_create_instr_notRecv,
        ``MadeN.map_put_instr_notRecv,
        ``MadeN.comparison_instr_notRecv,
        ``MadeN.effect_primitive_notRecv,
        ``MadeN.get_exception_instr_notRecv,
        ``MadeN.constant_instr_notRecv,
        ``MadeN.call_instr_notRecv
      ]
      for ldecl in (← getLCtx) do
        if hit || ldecl.isImplementationDetail then continue
        let lty ← instantiateMVars ldecl.type
        unless lty.isAppOfArity ``Eq 3 do continue
        for lem in notRecvLemmas do
          if hit then continue
          let pair? ← try some <$> mkAppM lem #[ldecl.toExpr] catch _ => pure none
          if let some pair := pair? then
            for proj in [``And.left, ``And.right] do
              if hit then continue
              let cand? ← try some <$> mkAppM proj #[pair] catch _ => pure none
              if let some cand := cand? then
                if ← isDefEq (← inferType cand) premise then
                  goal.mvarId!.assign cand
                  hit := true
      if !hit then
        let notFloatLemmas : Array Name := #[
          ``MadeN.bif_instr_notFloat,
          ``MadeN.make_tuple_instr_notFloat,
          ``MadeN.tuple_element_instr_notFloat,
          ``MadeN.cons_element_instr_notFloat,
          ``MadeN.bitstring_create_instr_notFloat,
          ``MadeN.map_put_instr_notFloat,
          ``MadeN.comparison_instr_notFloat,
          ``MadeN.effect_primitive_notFloat,
          ``MadeN.get_exception_instr_notFloat,
          ``MadeN.constant_instr_notFloat,
          ``MadeN.call_instr_notFloat
        ]
        for ldecl in (← getLCtx) do
          if hit || ldecl.isImplementationDetail then continue
          let lty ← instantiateMVars ldecl.type
          unless lty.isAppOfArity ``Eq 3 do continue
          for lem in notFloatLemmas do
            if hit then continue
            let cand? ← try some <$> mkAppM lem #[ldecl.toExpr] catch _ => pure none
            if let some cand := cand? then
              if ← isDefEq (← inferType cand) premise then
                goal.mvarId!.assign cand
                hit := true
      setGoals saved2
      pure hit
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
      | (exact And.intro (And.left (by assumption)) (recvInv_of_blocks_vt (And.right (by assumption)) rfl rfl rfl))
      | (exact And.left (by assumption))
      | (exact And.intro (And.right (by assumption)) (FinishN.finish_raise_recv _ _ _ (And.right (And.left (by assumption))) (by assumption)))
      | (exact And.intro (And.right (by assumption)) (FinishN.finish_return_recv _ _ (And.right (And.left (by assumption))) (by assumption)))
      | (exact And.intro (And.right (by assumption)) (FinishN.finish_jump_recv _ _ _ (And.right (And.left (by assumption))) (by assumption)))
      | (exact And.intro (And.right (by assumption)) (FinishN.finish_switch_recv _ _ _ _ _ _ (And.right (And.left (by assumption))) (by assumption)))
      | (exact And.intro (And.right (by assumption)) (FinishN.finish_tail_call_recv _ _ _ (And.right (And.left (by assumption))) (by assumption)))
      | (exact And.intro (And.left (And.left (by assumption))) (recvInv_of_blocks_vt (And.right (And.left (by assumption))) rfl rfl rfl))
      | (refine And.intro ?_ (FinishN.finish_raise_recv _ _ _ (And.right (by assumption)) (by assumption)); exact FinishN.finish_raise _ _ _ _ (by narrow_side) (And.left (by assumption)) _ (by assumption))
      | (refine And.intro ?_ (FinishN.finish_return_recv _ _ (And.right (by assumption)) (by assumption)); exact FinishN.finish_return _ _ _ (And.left (by assumption)) _ (by assumption))
      | (refine And.intro ?_ (FinishN.finish_jump_recv _ _ _ (And.right (by assumption)) (by assumption)); exact FinishN.finish_jump _ _ _ _ (And.left (by assumption)) _ (by assumption))
      | (refine And.intro ?_ (FinishN.finish_switch_recv _ _ _ _ _ _ (And.right (by assumption)) (by assumption)); exact FinishN.finish_switch _ _ _ _ _ _ _ (And.left (by assumption)) _ (by assumption))
      | (have hrc := FinishN.finish_tail_call_recv _ _ _ (And.right (by assumption)) (by assumption); exact And.intro (FinishN.finish_tail_call_nondirect _ _ _ _ (by intro _ h; cases h) (And.left (by assumption)) _ (by assumption)) hrc)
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
              | (intro h; exact h.1)
              | (intro _; assumption)
              | (intro _; dsimp only [NGoodLoose, NRowsLoose] at *; assumption)
              | (intro _; change NRowsLoose _; dsimp only [NGoodLoose] at *; assumption)))
            pure (← getGoals).isEmpty
          catch _ => pure false
        setGoals saved
        if monoOk then
          let pMono ← mkAppM ``holdsN_mono #[proof, ← instantiateMVars mono]
          let keepFinish := (first.getAppFn.constName?.map (fun n => n.getString!.startsWith "finish_")).getD false
          let bindLemma := if keepFinish then ``holdsN_bind_mid_keep else ``holdsN_bind_mid
          let gs ← goal.apply (← mkConstWithFreshMVarLevels bindLemma)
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
    | (simp [beamc_core.abi.EXC_THROW, beamc_core.abi.EXC_ERROR, beamc_core.abi.EXC_EXIT])
    | (exact And.left (MadeN.bif_instr_notRecv (by assumption)))
    | (exact And.right (MadeN.bif_instr_notRecv (by assumption)))
    | (exact And.left (MadeN.make_tuple_instr_notRecv (by assumption)))
    | (exact And.right (MadeN.make_tuple_instr_notRecv (by assumption)))
    | (exact And.left (MadeN.tuple_element_instr_notRecv (by assumption)))
    | (exact And.right (MadeN.tuple_element_instr_notRecv (by assumption)))
    | (exact And.left (MadeN.cons_element_instr_notRecv (by assumption)))
    | (exact And.right (MadeN.cons_element_instr_notRecv (by assumption)))
    | (exact And.left (MadeN.bitstring_create_instr_notRecv (by assumption)))
    | (exact And.right (MadeN.bitstring_create_instr_notRecv (by assumption)))
    | (exact And.left (MadeN.map_put_instr_notRecv (by assumption)))
    | (exact And.right (MadeN.map_put_instr_notRecv (by assumption)))
    | (exact And.left (MadeN.comparison_instr_notRecv (by assumption)))
    | (exact And.right (MadeN.comparison_instr_notRecv (by assumption)))
    | (exact MadeN.bif_instr_notFloat (by assumption))
    | (exact MadeN.make_tuple_instr_notFloat (by assumption))
    | (exact MadeN.tuple_element_instr_notFloat (by assumption))
    | (exact MadeN.cons_element_instr_notFloat (by assumption))
    | (exact MadeN.bitstring_create_instr_notFloat (by assumption))
    | (exact MadeN.map_put_instr_notFloat (by assumption))
    | (exact MadeN.comparison_instr_notFloat (by assumption))
    | (exact MadeN.get_exception_instr_notFloat (by assumption))
    | (exact MadeN.constant_instr_notFloat (by assumption))
    | (exact MadeN.call_instr_notFloat (by assumption))
    | (exact MadeN.effect_primitive_notFloat (by assumption))
    | (intro _ _ h; cases h))

private theorem new_block_spec {self after : FnLift} {t : ssa.BlockId}
    (fits : self.blocks.val.length < 2 ^ 32)
    (run : FnLift.new_block self = ok (t, after)) :
    t.val = self.blocks.val.length ∧
    after.cur = self.cur ∧
    after.val_types = self.val_types ∧
    after.blocks.val.length = self.blocks.val.length + 1 ∧
    (∀ i, i < self.blocks.val.length → after.blocks.val[i]? = self.blocks.val[i]?) ∧
    ∃ blk, after.blocks.val[t.val]? = some blk ∧ blk.instrs.val = [] := by
  unfold FnLift.new_block at run
  simp only [lift, bind_ok] at run
  obtain ⟨bs, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have hpush := BeamcProofs.Ssa.push_ok _ _ _ pushed
  have htval : (UScalar.cast UScalarTy.U32 self.blocks.len).val = self.blocks.val.length := by
    have h1 : (UScalar.cast UScalarTy.U32 self.blocks.len).val = self.blocks.len.val % 2 ^ 32 := by
      simp [UScalar.cast_val_eq]
    rw [h1]
    exact Nat.mod_eq_of_lt fits
  refine ⟨htval, rfl, rfl, by rw [hpush, List.length_append, List.length_singleton],
    fun i hi => by rw [hpush, List.getElem?_append_left hi],
    _, by rw [htval, hpush, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero], rfl⟩

private theorem new_block_len_succ {self after : FnLift} {t : ssa.BlockId}
    (run : FnLift.new_block self = ok (t, after)) :
    after.blocks.val.length = self.blocks.val.length + 1 := by
  unfold FnLift.new_block at run
  simp only [lift, bind_ok] at run
  obtain ⟨bs, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rw [BeamcProofs.Ssa.push_ok _ _ _ pushed, List.length_append, List.length_singleton]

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
    have ⟨ok1, hrecv1⟩ := new_block self okS _ blkRun
    simp only [lift, bind_ok] at run
    obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨found, stored⟩ := LiftEmissionGrowth.index_mut_post _ _ _ idxRun
    dsimp only at found stored; subst stored
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    have hblocks : ∀ (x : ssa.SsaBlock),
        (s1.blocks.set (UScalar.cast .Usize t) x).val = s1.blocks.val.set t.val x := by
      intro x; rw [alloc.vec.Vec.set_val_eq, BeamcProofs.Ssa.cast_usize]
    refine ⟨?_, ?_⟩
    · change NRowsLoose (s1.blocks.set _ _).val
      rw [alloc.vec.Vec.set_val_eq]
      exact nRowsLoose_set_term ok1 found trivial
    · intro hfit
      have hfit1 : s1.blocks.val.length < 2 ^ 32 := by
        change (s1.blocks.set _ _).val.length < 2 ^ 32 at hfit
        rwa [hblocks _, List.length_set] at hfit
      have hfit0 : self.blocks.val.length < 2 ^ 32 := by
        have := new_block_len_succ blkRun; omega
      obtain ⟨_, _, _, _, _, blk0, hblk0, hempty0⟩ := new_block_spec hfit0 blkRun
      rw [BeamcProofs.Ssa.cast_usize] at found
      have hsbEq : sb = blk0 := Option.some.inj (found.symm.trans hblk0)
      subst hsbEq
      have hnoW : ∀ i ∈ sb.instrs.val, ∀ tm tb, i ≠ ssa.SsaInstr.RecvWait tm tb := by
        intro i hi; rw [hempty0] at hi; cases hi
      have hrecv1' := hrecv1 hfit1
      refine ⟨?_, ?_⟩
      · intro k blk atK
        change (s1.blocks.set _ _).val[k]? = some blk at atK
        rw [hblocks _] at atK
        by_cases hkt : k = t.val
        · subst hkt
          have hlt : t.val < s1.blocks.val.length := (List.getElem?_eq_some_iff.mp found).1
          rw [List.getElem?_set_self hlt] at atK
          obtain rfl := Option.some.inj atK
          have hrb := hrecv1'.1 t.val sb found
          exact ⟨hrb.1, hrb.2.1, fun tm tb hm => absurd rfl (hnoW _ hm tm tb), hrb.2.2.2⟩
        · rw [List.getElem?_set_ne (Ne.symm hkt)] at atK
          exact hrecv1'.1 k blk atK
      · intro c hc
        have hlt := (hrecv1'.2 c hc).1
        refine ⟨by change c.val < (s1.blocks.set _ _).val.length; rw [hblocks _, List.length_set]; exact hlt, ?_⟩
        intro blk atK
        change (s1.blocks.set _ _).val[c.val]? = some blk at atK
        rw [hblocks _] at atK
        by_cases hct : c.val = t.val
        · have hlt' : t.val < s1.blocks.val.length := (List.getElem?_eq_some_iff.mp found).1
          rw [hct, List.getElem?_set_self hlt'] at atK
          obtain rfl := Option.some.inj atK
          exact hnoW
        · rw [List.getElem?_set_ne (Ne.symm hct)] at atK
          exact (hrecv1'.2 c hc).2 blk atK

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
          have hs2b : s2.blocks = s1.blocks := by
            unfold FnLift.new_val at valRun
            obtain ⟨_, _, valRun⟩ := (bind_eq_ok _ _ _).mp valRun
            obtain ⟨_, _, valRun⟩ := (bind_eq_ok _ _ _).mp valRun
            simp only [lift, bind_ok] at valRun
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective valRun); rfl
          have hs3len : s3.blocks.val.length = s2.blocks.val.length := by
            unfold FnLift.emit_in at emitRun
            simp only [lift, bind_ok] at emitRun
            obtain ⟨⟨_, _⟩, opened, emitRun⟩ := (bind_eq_ok _ _ _).mp emitRun
            obtain ⟨_, _, emitRun⟩ := (bind_eq_ok _ _ _).mp emitRun
            obtain ⟨_, stored⟩ := LiftEmissionGrowth.index_mut_post _ _ _ opened
            dsimp only at stored; subst stored
            obtain rfl := Result.ok_injective emitRun
            change (s2.blocks.set _ _).val.length = s2.blocks.val.length
            rw [alloc.vec.Vec.set_val_eq, List.length_set]
          have ok3 : NRowsLoose s3.blocks.val ∧ (s3.blocks.val.length < 2 ^ 32 → RecvInv s3) := by
            refine ⟨?_, fun hfit3 => ?_⟩
            · unfold FnLift.emit_in at emitRun
              simp only [lift, bind_ok] at emitRun
              obtain ⟨⟨row, put⟩, opened, emitRun⟩ := (bind_eq_ok _ _ _).mp emitRun
              obtain ⟨body, push, emitRun⟩ := (bind_eq_ok _ _ _).mp emitRun
              obtain ⟨found, stored⟩ := LiftEmissionGrowth.index_mut_post _ _ _ opened
              dsimp only at found stored; subst stored
              obtain rfl := Result.ok_injective emitRun
              rw [alloc.vec.Vec.set_val_eq]
              refine nRowsLoose_set_instrs ok2.1 found ?_ rfl
              intro x mem
              change x ∈ body.val at mem; rw [BeamcProofs.Ssa.push_ok _ _ _ push] at mem
              rcases List.mem_append.mp mem with old | new
              · exact (ok2.1 _ _ found).1 x old
              · obtain rfl := List.mem_singleton.mp new; trivial
            · have hfit0 : self.blocks.val.length < 2 ^ 32 := by
                have := new_block_len_succ blkRun; rw [hs3len, hs2b] at hfit3; omega
              obtain ⟨_, _, _, _, _, blk0, hblk0, hempty0⟩ := new_block_spec hfit0 blkRun
              have hnoWait2 : ∀ r, s2.blocks.val[t.val]? = some r → ∀ i ∈ r.instrs.val, ∀ tm tb, i ≠ .RecvWait tm tb := by
                intro r hr i hi
                rw [hs2b] at hr
                obtain rfl := Option.some.inj (hr.symm.trans hblk0)
                rw [hempty0] at hi; cases hi
              exact fun _ => (emit_in s2 t _ (by trivial) hnoWait2 (by intro _ _ h; cases h) (by intro _ _ h; cases h)
                (by intro _ _ h; cases h) ok2 _ emitRun).2 hfit3
          obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
          cases r1 with
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
            obtain rfl := Result.ok_injective cf1Run
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            simp only [lift, bind_ok] at run
            obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨found, stored⟩ := LiftEmissionGrowth.index_mut_post _ _ _ idxRun
            dsimp only at found stored; subst stored
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            have hblocks : ∀ (x : ssa.SsaBlock),
                (s3.blocks.set (UScalar.cast .Usize t) x).val = s3.blocks.val.set t.val x := by
              intro x; rw [alloc.vec.Vec.set_val_eq, BeamcProofs.Ssa.cast_usize]
            refine ⟨?_, ?_⟩
            · change NRowsLoose (s3.blocks.set _ _).val
              rw [alloc.vec.Vec.set_val_eq]
              exact nRowsLoose_set_term ok3.1 found trivial
            · intro hfit
              have hfit3 : s3.blocks.val.length < 2 ^ 32 := by
                change (s3.blocks.set _ _).val.length < 2 ^ 32 at hfit
                rwa [hblocks _, List.length_set] at hfit
              have hrecv3 := ok3.2 hfit3 hfit3
              rw [BeamcProofs.Ssa.cast_usize] at found
              refine ⟨?_, ?_⟩
              · intro k blk atK
                change (s3.blocks.set _ _).val[k]? = some blk at atK
                rw [hblocks _] at atK
                by_cases hkt : k = t.val
                · subst hkt
                  have hlt : t.val < s3.blocks.val.length := (List.getElem?_eq_some_iff.mp found).1
                  rw [List.getElem?_set_self hlt] at atK
                  obtain rfl := Option.some.inj atK
                  have hrb := hrecv3.1 t.val sb found
                  refine ⟨hrb.1, hrb.2.1, fun tm tb hm => ?_, hrb.2.2.2⟩
                  exact ⟨(hrb.2.2.1 tm tb hm).1, _, _, rfl⟩
                · rw [List.getElem?_set_ne (Ne.symm hkt)] at atK
                  exact hrecv3.1 k blk atK
              · intro c hc
                have hlt := (hrecv3.2 c hc).1
                refine ⟨by change c.val < (s3.blocks.set _ _).val.length; rw [hblocks _, List.length_set]; exact hlt, ?_⟩
                intro blk atK
                change (s3.blocks.set _ _).val[c.val]? = some blk at atK
                rw [hblocks _] at atK
                by_cases hct : c.val = t.val
                · have hlt' : t.val < s3.blocks.val.length := (List.getElem?_eq_some_iff.mp found).1
                  rw [hct, List.getElem?_set_self hlt'] at atK
                  obtain rfl := Option.some.inj atK
                  have hce : c = t := UScalar.eq_of_val_eq hct
                  subst hce; exact (hrecv3.2 c hc).2 sb found
                · rw [List.getElem?_set_ne (Ne.symm hct)] at atK
                  exact (hrecv3.2 c hc).2 blk atK
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
            obtain rfl := Result.ok_injective cf1Run
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok] at run
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            exact ⟨ok3.1, fun hfit => ok3.2 hfit hfit⟩

theorem clobber_x_loop.body (self : FnLift) (r : U32) :
    HoldsN (FnLift.clobber_x_loop.body self r)
      (flowGoodN (fun cursor => NGoodLoose cursor.1) stackLoopGoodN) (NGoodLoose self) := by
  intro okS out run
  unfold FnLift.clobber_x_loop.body at run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    exact ⟨okS.1, recvInv_of_blocks_vt okS.2 rfl rfl rfl⟩
  · obtain rfl := Result.ok_injective run
    exact okS.1

theorem clobber_x_loop (self : FnLift) (r : U32) :
    HoldsN (FnLift.clobber_x_loop self r) stackLoopGoodN (NGoodLoose self) := by
  unfold FnLift.clobber_x_loop
  refine holdsN_loop (cursor := fun (cursor : FnLift × U32) => NGoodLoose cursor.1) ?_
  rintro ⟨x0, x1⟩; exact clobber_x_loop.body x0 x1

theorem clobber_x (self : FnLift) :
    HoldsN (FnLift.clobber_x self) NGoodLoose (NGoodLoose self) := by
  intro okS out run
  unfold FnLift.clobber_x at run
  obtain ⟨_, hloop, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  unfold FnLift.clobber_x_loop at hloop
  exact BeamcProofs.Opt.Escape.loop_success _
    (fun (cursor : FnLift × U32) => cursor.1.blocks = self.blocks ∧ cursor.1.cur = self.cur ∧ cursor.1.val_types = self.val_types)
    (fun r => r.2.2.2.2.2.2.2.2.2.2.2.2.1 = self.blocks ∧ r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = self.cur ∧ r.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = self.val_types)
    (by
      rintro ⟨cur, j⟩ next kept step
      unfold FnLift.clobber_x_loop.body at step
      dsimp only at step
      split at step
      · simp only [lift, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := ControlFlow.cont.inj (Result.ok_injective step)
        exact kept
      · cases Result.ok_injective step)
    (by
      rintro ⟨cur, j⟩ res kept step
      unfold FnLift.clobber_x_loop.body at step
      dsimp only at step
      split at step
      · simp only [lift, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
        exact kept)
    _ _ ⟨rfl, rfl, rfl⟩ hloop |> fun ⟨hb, hc, hv⟩ =>
    ⟨by change NRowsLoose _; rw [hb]; exact okS.1, recvInv_of_blocks_vt okS.2 hb hc hv⟩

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
  refine holdsN_bind fun _ si hsi => ?_
  unfold ssa.lift.effect_primitive at hsi
  obtain rfl := Result.ok_injective hsi
  exact emit self _ (by trivial) (by intro _ _ h; cases h) (by intro _ _ h; cases h)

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
    have ⟨ok1, hrecv1⟩ := new_block self okS _ blkRun
    simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at run
    obtain ⟨⟨s2, o⟩, brRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have ok2 := FinishN.finish_branch s1.blocks.slice s1.cur cond cont1 _ _
      (show NRowsLoose s1.blocks.slice.val by exact ok1) (s2, o) brRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    unfold ssa.lift.finish_branch at brRun
    obtain ⟨⟨b1, o1⟩, tRun, brRun⟩ := (bind_eq_ok _ _ _).mp brRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective brRun)
    refine ⟨ok2, fun hfit => ?_⟩
    refine ⟨?_, ?_⟩
    · cases hcur : s1.cur with
      | none =>
        rw [hcur] at tRun; simp only [ssa.lift.terminate_block] at tRun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tRun)
        exact (hrecv1 hfit).1
      | some c =>
        rw [hcur] at tRun
        by_cases inside : c.val < s1.blocks.val.length
        · obtain ⟨actual', done, rows⟩ :=
            BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec s1.blocks.slice c _ inside
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans tRun))
          have hfit1 : s1.blocks.val.length < 2 ^ 32 := by
            change actual'.val.length < 2 ^ 32 at hfit
            rwa [rows, List.length_set] at hfit
          have hrecv1' := hrecv1 hfit1
          intro k blk atK
          change actual'.val[k]? = some blk at atK; rw [rows] at atK
          by_cases hkc : k = c.val
          · subst hkc
            have atK' : (s1.blocks.val.set c.val _)[c.val]? = some blk := atK
            rw [List.getElem?_set_self inside] at atK'
            obtain rfl := Option.some.inj atK'
            have hrb := hrecv1'.1 c.val s1.blocks.val[c.val] (List.getElem?_eq_getElem inside)
            have hnoW := (hrecv1'.2 c hcur).2 s1.blocks.val[c.val] (List.getElem?_eq_getElem inside)
            exact ⟨hrb.1, hrb.2.1, fun tm tb hm => absurd rfl (hnoW _ hm tm tb), hrb.2.2.2⟩
          · rw [List.getElem?_set_ne (Ne.symm hkc)] at atK
            exact hrecv1'.1 k blk atK
        · exfalso
          simp only [ssa.lift.terminate_block, lift, bind_ok] at tRun
          obtain ⟨⟨_, _⟩, read, _⟩ := (bind_eq_ok _ _ _).mp tRun
          unfold Slice.index_mut_usize at read
          obtain ⟨_, atIndex, _⟩ := (bind_eq_ok _ _ _).mp read
          obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atIndex
          rw [BeamcProofs.Ssa.cast_usize] at bound; exact inside bound
    · intro c hc
      have hfit1 : s1.blocks.val.length < 2 ^ 32 := by
        cases hcur : s1.cur with
        | none =>
          rw [hcur] at tRun; simp only [ssa.lift.terminate_block] at tRun
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective tRun); exact hfit
        | some c0 =>
          rw [hcur] at tRun
          by_cases inside : c0.val < s1.blocks.val.length
          · obtain ⟨actual', done, rows⟩ :=
              BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec s1.blocks.slice c0 _ inside
            obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans tRun))
            change actual'.val.length < 2 ^ 32 at hfit
            rwa [rows, List.length_set] at hfit
          · exfalso
            simp only [ssa.lift.terminate_block, lift, bind_ok] at tRun
            obtain ⟨⟨_, _⟩, read, _⟩ := (bind_eq_ok _ _ _).mp tRun
            unfold Slice.index_mut_usize at read
            obtain ⟨_, atIndex, _⟩ := (bind_eq_ok _ _ _).mp read
            obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atIndex
            rw [BeamcProofs.Ssa.cast_usize] at bound; exact inside bound
      have hfit0 : self.blocks.val.length < 2 ^ 32 := by
        have := new_block_len_succ blkRun; omega
      obtain ⟨htval, hs1cur, _, hs1len, _, blk0, hblk0, hempty0⟩ := new_block_spec hfit0 blkRun
      have hce : c = cont1 := Option.some.inj hc.symm
      rw [hce]
      have hltAfter : cont1.val < ({ s1 with blocks := { slice := b1 }, cur := some cont1 } : FnLift).blocks.val.length := by
        cases hcur : s1.cur with
        | none =>
          rw [hcur] at tRun; simp only [ssa.lift.terminate_block] at tRun
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective tRun)
          change cont1.val < s1.blocks.val.length; omega
        | some c0 =>
          rw [hcur] at tRun
          by_cases inside : c0.val < s1.blocks.val.length
          · obtain ⟨actual', done, rows⟩ :=
              BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec s1.blocks.slice c0 _ inside
            obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans tRun))
            change cont1.val < actual'.val.length; rw [rows, List.length_set]
            change cont1.val < s1.blocks.val.length; rw [hs1len, htval]; omega
          · exfalso
            simp only [ssa.lift.terminate_block, lift, bind_ok] at tRun
            obtain ⟨⟨_, _⟩, read, _⟩ := (bind_eq_ok _ _ _).mp tRun
            unfold Slice.index_mut_usize at read
            obtain ⟨_, atIndex, _⟩ := (bind_eq_ok _ _ _).mp read
            obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atIndex
            rw [BeamcProofs.Ssa.cast_usize] at bound; exact inside bound
      refine ⟨hltAfter, ?_⟩
      intro blk atK
      have hblkAfter : ({ s1 with blocks := { slice := b1 }, cur := some cont1 } : FnLift).blocks.val[cont1.val]? = some blk0 := by
        cases hcur : s1.cur with
        | none =>
          rw [hcur] at tRun; simp only [ssa.lift.terminate_block] at tRun
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective tRun)
          exact hblk0
        | some c0 =>
          rw [hcur] at tRun
          by_cases inside : c0.val < s1.blocks.val.length
          · obtain ⟨actual', done, rows⟩ :=
              BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec s1.blocks.slice c0 _ inside
            obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans tRun))
            have hlt0 : c0.val < self.blocks.val.length := ((okS.2 hfit0).2 c0 (by rwa [← hs1cur])).1
            change actual'.val[cont1.val]? = some blk0
            rw [rows, List.getElem?_set_ne (by omega : c0.val ≠ cont1.val)]
            exact hblk0
          · exfalso
            simp only [ssa.lift.terminate_block, lift, bind_ok] at tRun
            obtain ⟨⟨_, _⟩, read, _⟩ := (bind_eq_ok _ _ _).mp tRun
            unfold Slice.index_mut_usize at read
            obtain ⟨_, atIndex, _⟩ := (bind_eq_ok _ _ _).mp read
            obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atIndex
            rw [BeamcProofs.Ssa.cast_usize] at bound; exact inside bound
      have hbeq : blk = blk0 := Option.some.inj (atK.symm.trans hblkAfter)
      subst hbeq
      intro i hi; rw [hempty0] at hi; cases hi

theorem test (self : FnLift) (input : LiftInput) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId)
    (fail_lab : U32) («at» : Usize) :
    HoldsN (FnLift.test self input op args fail_lab «at») (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.test; narrow_effects

theorem call_target (self : FnLift) (callee : ssa.program.Callee) :
    HoldsN (FnLift.call_target self callee) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.call_target; narrow_effects

end WorkerN

end BeamcProofs.Top.NarrowRowsBase

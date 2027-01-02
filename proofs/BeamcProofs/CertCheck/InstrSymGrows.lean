import BeamcProofs.CertCheck.SegprodGrows

/-!
# `instr_sym` only grows the arena (LV)

The leaf half of START-GROWS (`StartGrows.startGrows`), on its own so that the source walk (`SrcFrame`) and the
start's alive nodes (`AliveStart`) read it without the target's preamble.
-/


open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.StartGrows

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.CertCheck.SegprodTrace

theorem val_grows {ar ar' : XA} {v id : U32} (h : ssa_sym.sym.Arena.val ar v = ok (id, ar')) :
    Grows ar ar' := by
  unfold ssa_sym.sym.Arena.val at h
  exact intern_grows' h

/-! ## `instr_sym` -/

/-- `list` (the cons spine of a tuple's elements) only grows the arena. -/
theorem list_grows {ar ar' : XA} {xs : Slice U32} {r : U32}
    (h : ssa_sym.ssa.list ar xs = ok (r, ar')) : Grows ar ar' := by
  unfold ssa_sym.ssa.list ssa_sym.ssa.list_loop at h
  refine loop_success
    (fun (x : XA × U32 × Usize) => ssa_sym.ssa.list_loop.body xs x.1 x.2.1 x.2.2)
    (fun x => Grows ar x.1) (fun y => Grows ar y.2) ?_ ?_ (ar, ssa_sym.sym.NONE, Slice.len xs) (r, ar')
    (Grows.refl _) h
  · rintro ⟨a, acc, j⟩ x' g step
    unfold ssa_sym.ssa.list_loop.body at step
    dsimp only at step g
    split at step
    · obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨acc1, a1⟩, hi, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at e
      subst e
      exact g.trans (intern_grows' hi)
    · cases Result.ok_injective step
  · rintro ⟨a, acc, j⟩ y g step
    unfold ssa_sym.ssa.list_loop.body at step
    dsimp only at step g
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact g

theorem boxBoolIf_grows {ar ar' : XA} {t r : U32} {b : Bool}
    (h : ssa_sym.ssa.box_bool_if ar t b = ok (r, ar')) : Grows ar ar' := by
  unfold ssa_sym.ssa.box_bool_if at h
  split at h
  · exact intern_grows' h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact Grows.refl _

syntax "gstepL" : tactic
syntax "gtailL" : tactic
syntax "grows_autoL" : tactic

set_option hygiene false in
macro_rules | `(tactic| gtailL) => `(tactic| (
  first
    | exact intern_grows' h
    | exact list_grows h
    | exact boxBoolIf_grows h))

set_option hygiene false in
macro_rules | `(tactic| gstepL) => `(tactic| (
  first
    | refine (intern_grows' hx).trans ?_
    | refine (list_grows hx).trans ?_
    | refine (boxBoolIf_grows hx).trans ?_
    | skip))

set_option hygiene false in
macro_rules | `(tactic| grows_autoL) => `(tactic| (
  repeat' (first
    | g_leaf
    | gtailL
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h2⟩ := h
       try simp only [uncurry_eq] at h2
       gstepL
       have h := h2
       clear h2)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

/-! The case split by class keeps each lemma within the heartbeat cap. -/

/-- The primitives of `instr_sym`, by the size of their case. -/
def primClass : BeamcCore.Opt.ssa.PrimOp → Nat
  | .TypeTest _ => 0
  | .TestArity _ => 1
  | .IsTaggedTuple _ _ => 2
  | .Cmp _ => 3
  | .IsFunctionArity | .IsNativeRecord _ | .IsRecordAccessible _ | .HasMapFields |
    .TupleSetElement _ | .UpdateRecord _ _ _ | .MapGetElements | .MapPutAssoc | .MapPutExact |
    .PutRecord _ _ _ | .GetRecordElements _ | .GetRecordField _ _ | .GetException | .CatchValue |
    .BuildStacktrace | .RawRaise => 4
  | .ReRaise | .Raise _ | .FloatFromTerm | .FloatUnbox | .FloatBox | .FloatArith _ |
    .FloatArithUnchecked _ | .FloatCmp _ | .FloatTrunc _ _ | .IntBitOp _ | .Bif _ _ _ |
    .CheckTimeout | .RecvNext | .RecvTimeout | .RecvMarkerReserve | .RecvMarkerBind => 5
  | _ => 6

/-- The instructions of `instr_sym`, by the size of their case. -/
def insClass : BeamcCore.Opt.ssa.SsaInstr → Nat
  | .Add .. => 0
  | .Sub .. => 1
  | .Mul .. => 2
  | .ConstSmall .. | .UnboxI64 .. | .CmpEq .. | .CmpLt .. => 3
  | .MakeTuple .. | .TupleGet .. | .MakeCons .. | .ConsHead .. | .ConsTail .. | .BoxI64 .. => 4
  | .Prim .. => 6
  | _ => 5

set_option maxHeartbeats 3000000 in
theorem ssaInstrSym_grows_prim0 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {op : BeamcCore.Opt.ssa.PrimOp}
    {dsts pargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail1 : Option BeamcCore.Opt.ssa.BlockId}
    {args : Slice U32} {r} (hk : primClass op = 0)
    (h : ssa_sym.ssa.instr_sym ar f (.Prim dsts op pargs fail1) args = ok (r, ar')) : Grows ar ar' := by
  cases op <;> first
    | (simp [primClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym at h
       simp only at h
       grows_autoL)

set_option maxHeartbeats 3000000 in
theorem ssaInstrSym_grows_prim1 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {op : BeamcCore.Opt.ssa.PrimOp}
    {dsts pargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail1 : Option BeamcCore.Opt.ssa.BlockId}
    {args : Slice U32} {r} (hk : primClass op = 1)
    (h : ssa_sym.ssa.instr_sym ar f (.Prim dsts op pargs fail1) args = ok (r, ar')) : Grows ar ar' := by
  cases op <;> first
    | (simp [primClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym at h
       simp only at h
       grows_autoL)

set_option maxHeartbeats 3000000 in
theorem ssaInstrSym_grows_prim2 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {op : BeamcCore.Opt.ssa.PrimOp}
    {dsts pargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail1 : Option BeamcCore.Opt.ssa.BlockId}
    {args : Slice U32} {r} (hk : primClass op = 2)
    (h : ssa_sym.ssa.instr_sym ar f (.Prim dsts op pargs fail1) args = ok (r, ar')) : Grows ar ar' := by
  cases op <;> first
    | (simp [primClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym at h
       simp only at h
       grows_autoL)

set_option maxHeartbeats 3000000 in
theorem ssaInstrSym_grows_prim3 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {op : BeamcCore.Opt.ssa.PrimOp}
    {dsts pargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail1 : Option BeamcCore.Opt.ssa.BlockId}
    {args : Slice U32} {r} (hk : primClass op = 3)
    (h : ssa_sym.ssa.instr_sym ar f (.Prim dsts op pargs fail1) args = ok (r, ar')) : Grows ar ar' := by
  cases op <;> first
    | (simp [primClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym at h
       simp only at h
       grows_autoL)

set_option maxHeartbeats 3000000 in
theorem ssaInstrSym_grows_prim4 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {op : BeamcCore.Opt.ssa.PrimOp}
    {dsts pargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail1 : Option BeamcCore.Opt.ssa.BlockId}
    {args : Slice U32} {r} (hk : primClass op = 4)
    (h : ssa_sym.ssa.instr_sym ar f (.Prim dsts op pargs fail1) args = ok (r, ar')) : Grows ar ar' := by
  cases op <;> first
    | (simp [primClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym at h
       simp only at h
       grows_autoL)

set_option maxHeartbeats 3000000 in
theorem ssaInstrSym_grows_prim5 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {op : BeamcCore.Opt.ssa.PrimOp}
    {dsts pargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail1 : Option BeamcCore.Opt.ssa.BlockId}
    {args : Slice U32} {r} (hk : primClass op = 5)
    (h : ssa_sym.ssa.instr_sym ar f (.Prim dsts op pargs fail1) args = ok (r, ar')) : Grows ar ar' := by
  cases op <;> first
    | (simp [primClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym at h
       simp only at h
       grows_autoL)

set_option maxHeartbeats 3000000 in
theorem ssaInstrSym_grows_prim6 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {op : BeamcCore.Opt.ssa.PrimOp}
    {dsts pargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail1 : Option BeamcCore.Opt.ssa.BlockId}
    {args : Slice U32} {r} (hk : primClass op = 6)
    (h : ssa_sym.ssa.instr_sym ar f (.Prim dsts op pargs fail1) args = ok (r, ar')) : Grows ar ar' := by
  cases op <;> first
    | (simp [primClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym at h
       simp only at h
       grows_autoL)

set_option maxHeartbeats 3000000 in
theorem ssaInstrSym_grows_ins0 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {args : Slice U32} {r} (hk : insClass ins = 0)
    (h : ssa_sym.ssa.instr_sym ar f ins args = ok (r, ar')) : Grows ar ar' := by
  cases ins <;> first
    | (simp [insClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym at h
       simp only at h
       grows_autoL)

set_option maxHeartbeats 3000000 in
theorem ssaInstrSym_grows_ins1 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {args : Slice U32} {r} (hk : insClass ins = 1)
    (h : ssa_sym.ssa.instr_sym ar f ins args = ok (r, ar')) : Grows ar ar' := by
  cases ins <;> first
    | (simp [insClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym at h
       simp only at h
       grows_autoL)

set_option maxHeartbeats 3000000 in
theorem ssaInstrSym_grows_ins2 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {args : Slice U32} {r} (hk : insClass ins = 2)
    (h : ssa_sym.ssa.instr_sym ar f ins args = ok (r, ar')) : Grows ar ar' := by
  cases ins <;> first
    | (simp [insClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym at h
       simp only at h
       grows_autoL)

set_option maxHeartbeats 3000000 in
theorem ssaInstrSym_grows_ins3 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {args : Slice U32} {r} (hk : insClass ins = 3)
    (h : ssa_sym.ssa.instr_sym ar f ins args = ok (r, ar')) : Grows ar ar' := by
  cases ins <;> first
    | (simp [insClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym at h
       simp only at h
       grows_autoL)

set_option maxHeartbeats 3000000 in
theorem ssaInstrSym_grows_ins4 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {args : Slice U32} {r} (hk : insClass ins = 4)
    (h : ssa_sym.ssa.instr_sym ar f ins args = ok (r, ar')) : Grows ar ar' := by
  cases ins <;> first
    | (simp [insClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym at h
       simp only at h
       grows_autoL)

set_option maxHeartbeats 3000000 in
theorem ssaInstrSym_grows_ins5 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {args : Slice U32} {r} (hk : insClass ins = 5)
    (h : ssa_sym.ssa.instr_sym ar f ins args = ok (r, ar')) : Grows ar ar' := by
  cases ins <;> first
    | (simp [insClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym at h
       simp only at h
       grows_autoL)

/-- **`ssa_sym.ssa.instr_sym` only grows the arena.** -/
theorem ssaInstrSym_grows {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {args : Slice U32} {r}
    (h : ssa_sym.ssa.instr_sym ar f ins args = ok (r, ar')) : Grows ar ar' := by
  cases ins with
  | Prim dsts op pargs fail1 =>
    cases op
    all_goals first
      | (refine ssaInstrSym_grows_prim0 ?_ h; simp [primClass]; done)
      | (refine ssaInstrSym_grows_prim1 ?_ h; simp [primClass]; done)
      | (refine ssaInstrSym_grows_prim2 ?_ h; simp [primClass]; done)
      | (refine ssaInstrSym_grows_prim3 ?_ h; simp [primClass]; done)
      | (refine ssaInstrSym_grows_prim4 ?_ h; simp [primClass]; done)
      | (refine ssaInstrSym_grows_prim5 ?_ h; simp [primClass]; done)
      | (refine ssaInstrSym_grows_prim6 ?_ h; simp [primClass]; done)
  | _ =>
    first
      | (refine ssaInstrSym_grows_ins0 ?_ h; simp [insClass]; done)
      | (refine ssaInstrSym_grows_ins1 ?_ h; simp [insClass]; done)
      | (refine ssaInstrSym_grows_ins2 ?_ h; simp [insClass]; done)
      | (refine ssaInstrSym_grows_ins3 ?_ h; simp [insClass]; done)
      | (refine ssaInstrSym_grows_ins4 ?_ h; simp [insClass]; done)
      | (refine ssaInstrSym_grows_ins5 ?_ h; simp [insClass]; done)

syntax "gstepS" : tactic
syntax "gtailS" : tactic
syntax "grows_autoS" : tactic

set_option hygiene false in
macro_rules | `(tactic| gtailS) => `(tactic| (
  first
    | exact intern_grows' h
    | exact list_grows h
    | exact boxBoolIf_grows h
    | exact ssaInstrSym_grows h))

set_option hygiene false in
macro_rules | `(tactic| gstepS) => `(tactic| (
  first
    | refine (intern_grows' hx).trans ?_
    | refine (list_grows hx).trans ?_
    | refine (boxBoolIf_grows hx).trans ?_
    | refine (ssaInstrSym_grows hx).trans ?_
    | skip))

set_option hygiene false in
macro_rules | `(tactic| grows_autoS) => `(tactic| (
  repeat' (first
    | g_leaf
    | gtailS
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h2⟩ := h
       try simp only [uncurry_eq] at h2
       gstepS
       have h := h2
       clear h2)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option maxHeartbeats 3000000 in
theorem instrSymExt_grows_prim0 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {op : BeamcCore.Opt.ssa.PrimOp}
    {dsts pargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail1 : Option BeamcCore.Opt.ssa.BlockId}
    {args : Slice U32} {r} (hk : primClass op = 0)
    (h : ssa_sym.ssa.instr_sym_ext ar f (.Prim dsts op pargs fail1) args = ok (r, ar')) : Grows ar ar' := by
  cases op <;> first
    | (simp [primClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym_ext at h
       simp only at h
       grows_autoS)

set_option maxHeartbeats 3000000 in
theorem instrSymExt_grows_prim1 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {op : BeamcCore.Opt.ssa.PrimOp}
    {dsts pargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail1 : Option BeamcCore.Opt.ssa.BlockId}
    {args : Slice U32} {r} (hk : primClass op = 1)
    (h : ssa_sym.ssa.instr_sym_ext ar f (.Prim dsts op pargs fail1) args = ok (r, ar')) : Grows ar ar' := by
  cases op <;> first
    | (simp [primClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym_ext at h
       simp only at h
       grows_autoS)

set_option maxHeartbeats 3000000 in
theorem instrSymExt_grows_prim2 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {op : BeamcCore.Opt.ssa.PrimOp}
    {dsts pargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail1 : Option BeamcCore.Opt.ssa.BlockId}
    {args : Slice U32} {r} (hk : primClass op = 2)
    (h : ssa_sym.ssa.instr_sym_ext ar f (.Prim dsts op pargs fail1) args = ok (r, ar')) : Grows ar ar' := by
  cases op <;> first
    | (simp [primClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym_ext at h
       simp only at h
       grows_autoS)

set_option maxHeartbeats 3000000 in
theorem instrSymExt_grows_prim3 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {op : BeamcCore.Opt.ssa.PrimOp}
    {dsts pargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail1 : Option BeamcCore.Opt.ssa.BlockId}
    {args : Slice U32} {r} (hk : primClass op = 3)
    (h : ssa_sym.ssa.instr_sym_ext ar f (.Prim dsts op pargs fail1) args = ok (r, ar')) : Grows ar ar' := by
  cases op <;> first
    | (simp [primClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym_ext at h
       simp only at h
       grows_autoS)

set_option maxHeartbeats 3000000 in
theorem instrSymExt_grows_prim4 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {op : BeamcCore.Opt.ssa.PrimOp}
    {dsts pargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail1 : Option BeamcCore.Opt.ssa.BlockId}
    {args : Slice U32} {r} (hk : primClass op = 4)
    (h : ssa_sym.ssa.instr_sym_ext ar f (.Prim dsts op pargs fail1) args = ok (r, ar')) : Grows ar ar' := by
  cases op <;> first
    | (simp [primClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym_ext at h
       simp only at h
       grows_autoS)

set_option maxHeartbeats 3000000 in
theorem instrSymExt_grows_prim5 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {op : BeamcCore.Opt.ssa.PrimOp}
    {dsts pargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail1 : Option BeamcCore.Opt.ssa.BlockId}
    {args : Slice U32} {r} (hk : primClass op = 5)
    (h : ssa_sym.ssa.instr_sym_ext ar f (.Prim dsts op pargs fail1) args = ok (r, ar')) : Grows ar ar' := by
  cases op <;> first
    | (simp [primClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym_ext at h
       simp only at h
       grows_autoS)

set_option maxHeartbeats 3000000 in
theorem instrSymExt_grows_prim6 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {op : BeamcCore.Opt.ssa.PrimOp}
    {dsts pargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail1 : Option BeamcCore.Opt.ssa.BlockId}
    {args : Slice U32} {r} (hk : primClass op = 6)
    (h : ssa_sym.ssa.instr_sym_ext ar f (.Prim dsts op pargs fail1) args = ok (r, ar')) : Grows ar ar' := by
  cases op <;> first
    | (simp [primClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym_ext at h
       simp only at h
       grows_autoS)

set_option maxHeartbeats 3000000 in
theorem instrSymExt_grows_ins0 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {args : Slice U32} {r} (hk : insClass ins = 0)
    (h : ssa_sym.ssa.instr_sym_ext ar f ins args = ok (r, ar')) : Grows ar ar' := by
  cases ins <;> first
    | (simp [insClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym_ext at h
       simp only at h
       grows_autoS)

set_option maxHeartbeats 3000000 in
theorem instrSymExt_grows_ins1 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {args : Slice U32} {r} (hk : insClass ins = 1)
    (h : ssa_sym.ssa.instr_sym_ext ar f ins args = ok (r, ar')) : Grows ar ar' := by
  cases ins <;> first
    | (simp [insClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym_ext at h
       simp only at h
       grows_autoS)

set_option maxHeartbeats 3000000 in
theorem instrSymExt_grows_ins2 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {args : Slice U32} {r} (hk : insClass ins = 2)
    (h : ssa_sym.ssa.instr_sym_ext ar f ins args = ok (r, ar')) : Grows ar ar' := by
  cases ins <;> first
    | (simp [insClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym_ext at h
       simp only at h
       grows_autoS)

set_option maxHeartbeats 3000000 in
theorem instrSymExt_grows_ins3 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {args : Slice U32} {r} (hk : insClass ins = 3)
    (h : ssa_sym.ssa.instr_sym_ext ar f ins args = ok (r, ar')) : Grows ar ar' := by
  cases ins <;> first
    | (simp [insClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym_ext at h
       simp only at h
       grows_autoS)

set_option maxHeartbeats 3000000 in
theorem instrSymExt_grows_ins4 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {args : Slice U32} {r} (hk : insClass ins = 4)
    (h : ssa_sym.ssa.instr_sym_ext ar f ins args = ok (r, ar')) : Grows ar ar' := by
  cases ins <;> first
    | (simp [insClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym_ext at h
       simp only at h
       grows_autoS)

set_option maxHeartbeats 3000000 in
theorem instrSymExt_grows_ins5 {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {args : Slice U32} {r} (hk : insClass ins = 5)
    (h : ssa_sym.ssa.instr_sym_ext ar f ins args = ok (r, ar')) : Grows ar ar' := by
  cases ins <;> first
    | (simp [insClass] at hk; done)
    | (unfold ssa_sym.ssa.instr_sym_ext at h
       simp only at h
       grows_autoS)

theorem instrSymExt_grows {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {args : Slice U32} {r}
    (h : ssa_sym.ssa.instr_sym_ext ar f ins args = ok (r, ar')) : Grows ar ar' := by
  cases ins with
  | Prim dsts op pargs fail1 =>
    cases op
    all_goals first
      | (refine instrSymExt_grows_prim0 ?_ h; simp [primClass]; done)
      | (refine instrSymExt_grows_prim1 ?_ h; simp [primClass]; done)
      | (refine instrSymExt_grows_prim2 ?_ h; simp [primClass]; done)
      | (refine instrSymExt_grows_prim3 ?_ h; simp [primClass]; done)
      | (refine instrSymExt_grows_prim4 ?_ h; simp [primClass]; done)
      | (refine instrSymExt_grows_prim5 ?_ h; simp [primClass]; done)
      | (refine instrSymExt_grows_prim6 ?_ h; simp [primClass]; done)
  | _ =>
    first
      | (refine instrSymExt_grows_ins0 ?_ h; simp [insClass]; done)
      | (refine instrSymExt_grows_ins1 ?_ h; simp [insClass]; done)
      | (refine instrSymExt_grows_ins2 ?_ h; simp [insClass]; done)
      | (refine instrSymExt_grows_ins3 ?_ h; simp [insClass]; done)
      | (refine instrSymExt_grows_ins4 ?_ h; simp [insClass]; done)
      | (refine instrSymExt_grows_ins5 ?_ h; simp [insClass]; done)

set_option maxHeartbeats 2000000 in
/-- **`path_check.instr_sym` only grows the arena.** -/
theorem instrSym_grows {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {args : Slice U32} {r}
    (h : certcheck_mach.path_check.instr_sym ar f ins args = ok (r, ar')) : Grows ar ar' := by
  unfold certcheck_mach.path_check.instr_sym at h
  obtain ⟨⟨ins1, dst⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases dst with
  | none =>
    obtain ⟨x, hx⟩ : ∃ x, x = ins1 := ⟨_, rfl⟩
    cases ins1 with
    | CallBif d m fn xs o =>
      cases o with
      | none => exact instrSymExt_grows (f := f) (ins := x) (args := args) (by rw [hx]; exact h)
      | some e =>
        -- U1: a call with an exception edge defines its result with no node
        obtain ⟨defs, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl⟩ := e
        exact Grows.refl _
    | CallDirect ds fn xs exc =>
      cases exc with
      | none => exact instrSymExt_grows (f := f) (ins := x) (args := args) (by rw [hx]; exact h)
      | some e =>
        change (if alloc.vec.Vec.len ds = 1#usize then _ else _) = ok (r, ar') at h
        by_cases hlen : alloc.vec.Vec.len ds = 1#usize
        · rw [if_pos hlen] at h
          obtain ⟨defs, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl⟩ := e
          exact Grows.refl _
        · rw [if_neg hlen] at h
          exact instrSymExt_grows (f := f) (ins := x) (args := args) (by rw [hx]; exact h)
    | CallApply d m fn xs o =>
      cases o with
      | none => exact instrSymExt_grows (f := f) (ins := x) (args := args) (by rw [hx]; exact h)
      | some e =>
        obtain ⟨defs, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl⟩ := e
        exact Grows.refl _
    | Prim ds op pa fl =>
      -- an admitted primitive names its results with no node
      obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact instrSymExt_grows (f := f) (ins := x) (args := args) (by rw [hx]; exact h)
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact instrSymExt_grows (f := f) (ins := x) (args := args) (by rw [hx]; exact h)
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl⟩ := e
          exact Grows.refl _
    | _ => exact instrSymExt_grows (f := f) (ins := x) (args := args) (by rw [hx]; exact h)
  | some d =>
    obtain ⟨defs, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact Grows.refl _

end BeamcProofs.CertCheck.StartGrows

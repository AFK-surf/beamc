import BeamcProofs.SsaSym.Extracted
import BeamcProofs.SsaSym.Term
import BeamcProofs.SsaSym.Typed
import BeamcProofs.Opt.FullPassSound.Gvn.VerifierReads

/-!
# EXC-RAW: the raw stack trace, on the src side

`GetException`'s third result is a tuple in memory (`{mark, class, addresses…}`) and
`.rawStacktrace cls .nil` in the source model. The checker lets it reach only `ReRaise`
(`raw_flow_ok`). The proof's environment gives a marked value the tuple; the register holds the
model's value; `RawView` ties the two, with one class.
-/

namespace BeamcProofs.SsaSym.Ext

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa

variable {World : Type}

/-- `a` (memory) and `b` (register) are one raw stack trace, of one class; `rest` is its addresses, and a failing BIF's
frame (`MachEv.RawTrace`). -/
def RawView (mark : Nat) (a b : Option FullVal) : Prop :=
  ∃ cls rest, a = some (.tuple (.atom mark :: .atom (Beam.classAtom cls) :: rest)) ∧
    b = some (.rawStacktrace cls .nil) ∧ (rest.length = 1 ∨ rest.length = 2)

/-- What the environment says of a register: the same value, or for a marked id a `RawView`. -/
def RegIs (E : Env) (raw : Prop) (a b : Option FullVal) : Prop :=
  (¬ raw → a = b) ∧ (raw → RawView E.rawMark a b)

theorem RegIs.of_eq {E : Env} {raw : Prop} {a b : Option FullVal} (n : ¬ raw) (h : a = b) :
    RegIs E raw a b := ⟨fun _ => h, fun r => absurd r n⟩

theorem RegIs.congr {E : Env} {p q : Prop} {a b : Option FullVal} (h : RegIs E p a b) (e : p ↔ q) :
    RegIs E q a b := ⟨fun n => h.1 (fun r => n (e.mp r)), fun r => h.2 (e.mpr r)⟩

/-- A register that holds a value has one in the environment. -/
theorem RegIs.some {E : Env} {raw : Prop} {a b : Option FullVal} {x : FullVal} (h : RegIs E raw a b)
    (hb : b = Option.some x) : ∃ y, a = Option.some y := by
  by_cases r : raw
  · obtain ⟨cls, rest, ha, -⟩ := h.2 r
    exact ⟨_, ha⟩
  · exact ⟨x, (h.1 r).trans hb⟩

/-- `us` are the arguments of an edge of `t` to `tb`. -/
def EdgeArgs : ssa.SsaTerm → ssa.BlockId → List ssa.ValId → Prop
  | .Jump d a, tb, us => d = tb ∧ us = a.val
  | .Branch _ t1 a1 t2 a2, tb, us => (t1 = tb ∧ us = a1.val) ∨ (t2 = tb ∧ us = a2.val)
  | .Switch _ _ cases d a, tb, us =>
    (d = tb ∧ us = a.val) ∨ ∃ c ∈ cases.val, c.target = tb ∧ us = c.args.val
  | _, _, _ => False

/-- What a terminator reads itself, its edges' arguments aside. -/
def termReads : ssa.SsaTerm → List ssa.ValId
  | .Return vs => vs.val
  | .Jump _ _ => []
  | .Branch c _ _ _ _ => [c]
  | .TailCallDirect _ a => a.val
  | .Raise _ r => [r]
  | .Unreachable => []
  | .Switch v _ _ _ _ => [v]
  | .TailCallApply m g a => m :: g :: a.val
  | .TailCallFun g a => g :: a.val
  | .TailCallBif _ _ a => a.val

/-- The marked ids (`raw_vals`): `GetException`'s third result, and every parameter it reaches. -/
inductive RawId (f : ssa.SsaFunction) : ssa.ValId → Prop
  | get {blk : ssa.SsaBlock} {ds ar : alloc.vec.Vec ssa.ValId} {x : Option ssa.BlockId} {v : ssa.ValId}
      (hb : blk ∈ f.blocks.val) (hi : .Prim ds .GetException ar x ∈ blk.instrs.val)
      (hv : ds.val[2]? = some v) : RawId f v
  | param {blk tblk : ssa.SsaBlock} {tb : ssa.BlockId} {us : List ssa.ValId} {q : Nat} {u p : ssa.ValId}
      (hb : blk ∈ f.blocks.val) (he : EdgeArgs blk.term tb us) (ht : f.blocks.val[tb.val]? = some tblk)
      (hu : us[q]? = some u) (hp : tblk.params.val[q]? = some p) (r : RawId f u) : RawId f p

/-- Expected operand count for a `BsCreateBin` segment list (`0` for `.String`, `2` otherwise). -/
def bsCreateBinSsaArity : List ssa.BsSegment → Nat
  | [] => 0
  | s :: tl =>
    (match s.kind with | .String => 0 | _ => 2) + bsCreateBinSsaArity tl

/-- **What `raw_flow_ok` gives**: a marked id is read by `ReRaise` alone, written by `GetException`
alone, and an edge binds marked parameters to marked arguments exactly. -/
structure RawFlow (f : ssa.SsaFunction) : Prop where
  row : ∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val, (∀ d a x, ins ≠ .Prim d .ReRaise a x) →
    ∀ u ∈ symOperands ins, ¬ RawId f u
  dst : ∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val, (∀ d a x, ins ≠ .Prim d .GetException a x) →
    ∀ v ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins, ¬ RawId f v
  term : ∀ blk ∈ f.blocks.val, ∀ u ∈ termReads blk.term, ¬ RawId f u
  edge : ∀ blk ∈ f.blocks.val, ∀ (tb : ssa.BlockId) us tblk, EdgeArgs blk.term tb us →
    f.blocks.val[tb.val]? = some tblk → ∀ (q : Nat) u p, us[q]? = some u → tblk.params.val[q]? = some p →
    (RawId f u ↔ RawId f p)
  /-- A parameter of the function is none: a call passes none. -/
  entry : ∀ blk0, f.blocks.val[0]? = some blk0 → ∀ p ∈ blk0.params.val, ¬ RawId f p
  /-- `ReRaise` reads a raw stack trace, then a reason that is none; both are terms. -/
  reraise : ∀ blk ∈ f.blocks.val, ∀ d a x, .Prim d .ReRaise a x ∈ blk.instrs.val →
    ∃ t r, a.val = [t, r] ∧ RawId f t ∧ ¬ RawId f r ∧ TyIs f t .Term ∧ TyIs f r .Term
  /-- `UpdateRecord` reads `1 + idxs.length` terms, with every index `< sz`. -/
  updateRecord : ∀ blk ∈ f.blocks.val, ∀ d sz idxs ip a x,
    .Prim d (.UpdateRecord sz idxs ip) a x ∈ blk.instrs.val →
    a.val.length = 1 + idxs.val.length ∧ (∀ i ∈ idxs.val, i.val < sz.val) ∧ AllTy f a.val .Term
  /-- `BsCreateBin` reads 2 terms per non-string segment. -/
  bsCreateBin : ∀ blk ∈ f.blocks.val, ∀ d u segs a x,
    .Prim d (.BsCreateBin u segs) a x ∈ blk.instrs.val →
    a.val.length = bsCreateBinSsaArity segs.val ∧ AllTy f a.val .Term
  /-- `Raise` reads one term reason that is not a raw stack trace. -/
  raise : ∀ blk ∈ f.blocks.val, ∀ d cls a x, .Prim d (.Raise cls) a x ∈ blk.instrs.val →
    ∃ r, a.val = [r] ∧ ¬ RawId f r ∧ TyIs f r .Term

/-- The two exception primitives are effects, or have no recipe: their rows are barriers of their own. -/
theorem recipe_raw_prim {f : ssa.SsaFunction} {d a : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp}
    {x : Option ssa.BlockId} {args : List Nat} (h : op = .ReRaise ∨ op = .GetException) :
    recipe f (.Prim d op a x) args = .unsupported ∨ recipe f (.Prim d op a x) args = .effect d.val := by
  rcases h with rfl | rfl <;> simp only [recipe] <;> split <;> first | exact .inl rfl | exact .inr rfl

/-- A supported row that is no effect is neither of the two. -/
theorem row_plain {ar ar' : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat} {r : InstrSym}
    (rel : InstrSymR ar f ins args ar' r) (hk : r.kind ≠ .unsupported)
    (he : r.kind ≠ .effect) :
    (∀ d a x, ins ≠ .Prim d .ReRaise a x) ∧
    (∀ d a x, ins ≠ .Prim d .GetException a x) ∧
    (∀ d u segs a x, ins ≠ .Prim d (.BsCreateBin u segs) a x) := by
  have RR := rel.2.resolve_left hk
  refine ⟨?_, ?_, ?_⟩
  · rintro d a x rfl
    rcases recipe_raw_prim (f := f) (d := d) (a := a) (x := x) (args := args) (.inl rfl) with e | e <;> rw [e] at RR
    · exact hk RR.2
    · exact he (congrArg InstrSym.kind RR.2)
  · rintro d a x rfl
    rcases recipe_raw_prim (f := f) (d := d) (a := a) (x := x) (args := args) (.inr rfl) with e | e <;> rw [e] at RR
    · exact hk RR.2
    · exact he (congrArg InstrSym.kind RR.2)
  · rintro d u segs a x rfl
    simp only [recipe] at RR
    split at RR
    · exact he (congrArg InstrSym.kind RR.2)
    · exact hk RR.2

/-- A function without `GetException` has no marked id. -/
theorem rawId_none {f : ssa.SsaFunction}
    (h : ∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val, ∀ d a x, ins ≠ .Prim d .GetException a x) (v : ssa.ValId) :
    ¬ RawId f v := by
  intro r
  induction r with
  | get hb hi _ => exact h _ hb _ hi _ _ _ rfl
  | param _ _ _ _ _ _ ih => exact ih

/-- **`RawFlow` of a function without `GetException`, `ReRaise`, `UpdateRecord`, `BsCreateBin` and `Raise`.** -/
theorem rawFlow_none {f : ssa.SsaFunction}
    (h : ∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val, ∀ d a x, ins ≠ .Prim d .GetException a x)
    (h2 : ∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val, ∀ d a x, ins ≠ .Prim d .ReRaise a x)
    (h3 : ∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val, ∀ d sz idxs ip a x,
      ins ≠ .Prim d (.UpdateRecord sz idxs ip) a x)
    (h4 : ∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val, ∀ d u segs a x,
      ins ≠ .Prim d (.BsCreateBin u segs) a x)
    (h5 : ∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val, ∀ d cls a x,
      ins ≠ .Prim d (.Raise cls) a x) : RawFlow f :=
  ⟨fun _ _ _ _ _ u _ => rawId_none h u, fun _ _ _ _ _ v _ => rawId_none h v, fun _ _ u _ => rawId_none h u,
    fun _ _ _ _ _ _ _ _ u p _ _ => iff_of_false (rawId_none h u) (rawId_none h p),
    fun _ _ p _ => rawId_none h p, fun _ hb _ _ _ hi => absurd rfl (h2 _ hb _ hi _ _ _),
    fun _ hb _ sz idxs ip _ _ hi => absurd rfl (h3 _ hb _ hi _ sz idxs ip _ _),
    fun _ hb _ u segs _ _ hi => absurd rfl (h4 _ hb _ hi _ u segs _ _),
    fun _ hb _ cls _ _ hi => absurd rfl (h5 _ hb _ hi _ cls _ _)⟩

/-- The row is neither `GetException`, `ReRaise`, `UpdateRecord` nor `BsCreateBin`: what a concrete function is checked for. -/
def noGet : ssa.SsaInstr → Bool
  | .Prim _ .GetException _ _ => false
  | .Prim _ .ReRaise _ _ => false
  | .Prim _ (.UpdateRecord _ _ _) _ _ => false
  | .Prim _ (.BsCreateBin _ _) _ _ => false
  | .Prim _ (.Raise _) _ _ => false
  | _ => true

theorem rawFlow_noGet {f : ssa.SsaFunction} (h : ∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val, noGet ins = true) :
    RawFlow f :=
  rawFlow_none
    (fun blk hb ins hi d a x e => by
      have := h blk hb ins hi
      rw [e] at this
      simp [noGet] at this)
    (fun blk hb ins hi d a x e => by
      have := h blk hb ins hi
      rw [e] at this
      simp [noGet] at this)
    (fun blk hb ins hi d sz idxs ip a x e => by
      have := h blk hb ins hi
      rw [e] at this
      simp [noGet] at this)
    (fun blk hb ins hi d u segs a x e => by
      have := h blk hb ins hi
      rw [e] at this
      simp [noGet] at this)
    (fun blk hb ins hi d cls a x e => by
      have := h blk hb ins hi
      rw [e] at this
      simp [noGet] at this)

/-! ## A lowered edge, read from the registers -/

theorem mapM_edge_regs {entry : List ssa.ValId} {regs : RegFile} (params : List ssa.ValId) {args : List ssa.ValId}
    (hlen : params.length = args.length) :
    ((params.zip args).map (fun (dst, arg) => (slot entry dst, operand entry arg))).mapM
        (fun (dst, o) => (o.read regs).map (dst, ·)) =
      (args.mapM (fun u => regs (slot entry u))).map (fun vals => (params.map (slot entry)).zip vals) := by
  induction params generalizing args with
  | nil =>
    cases args with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons d ds ih =>
    cases args with
    | nil => simp at hlen
    | cons a rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have rest := ih hlen
      simp only [List.zip_cons_cons, List.map_cons, List.mapM_cons] at rest ⊢
      rw [rest]
      simp only [operand, Operand.read]
      cases regs (slot entry a) <;> cases List.mapM (fun u => regs (slot entry u)) _ <;> rfl

/-- `execEdge_edge` with no symbols: the values are the argument registers'. -/
theorem execEdge_regs (runtime : Runtime World) (s : State World) {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {target : ssa.BlockId} {args : List ssa.ValId} {e : Edge}
    (lowered : edge f base entry target args = some e) :
    execEdge runtime s e =
      match args.mapM (fun u => s.frame.regs (slot entry u)), f.blocks.val[target.val]? with
      | some vals, some b =>
        jump runtime
          (s.withRegs (((b.params.val.map (slot entry)).zip vals).foldl
            (fun regs (d, v) => regs.write d v) s.frame.regs))
          (blockPc f base target.val)
      | _, _ => .stuck := by
  unfold edge at lowered
  cases hb : f.blocks.val[target.val]? with
  | none => simp [hb] at lowered
  | some b =>
    by_cases hlen : b.params.val.length = args.length
    · simp only [hb, hlen, Option.bind_eq_bind, Option.bind_some, if_true, Option.pure_def,
        Option.some.injEq] at lowered
      subst lowered
      unfold execEdge
      dsimp only
      rw [mapM_edge_regs b.params.val hlen]
      cases args.mapM (fun u => s.frame.regs (slot entry u)) <;> rfl
    · simp [hb, hlen] at lowered

theorem exec_jump (runtime : Runtime World) (code : Program) (s : State World) {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : Link} {d : ssa.BlockId} {a : alloc.vec.Vec ssa.ValId} {lt : Term}
    (lowered : term f base entry (fun _ => none) (.Jump d a) link = some lt) :
    ∃ e, edge f base entry d a.val = some e ∧ execTerm runtime code s lt = execEdge runtime s e := by
  simp only [term, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at lowered
  obtain ⟨e, he, rfl⟩ := lowered
  exact ⟨e, he, rfl⟩

theorem exec_branch (runtime : Runtime World) (code : Program) (s : State World) {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : Link} {c : ssa.ValId} {t1 t2 : ssa.BlockId}
    {a1 a2 : alloc.vec.Vec ssa.ValId} {lt : Term}
    (lowered : term f base entry (fun _ => none) (.Branch c t1 a1 t2 a2) link = some lt) :
    ∃ e1 e2, edge f base entry t1 a1.val = some e1 ∧ edge f base entry t2 a2.val = some e2 ∧
      execTerm runtime code s lt = match s.frame.regs (slot entry c) with
        | some (.bool v) => execEdge runtime s (if v then e1 else e2)
        | _ => .stuck := by
  simp only [term, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at lowered
  obtain ⟨e1, h1, e2, h2, rfl⟩ := lowered
  exact ⟨e1, e2, h1, h2, rfl⟩

/-- A branch's operands, split into the condition and the two edges' arguments. -/
theorem branch_operands {R : ssa.ValId → Nat → Prop} {c : ssa.ValId} {a1 a2 : List ssa.ValId} {O : List Nat}
    (h : List.Forall₂ R (c :: (a1 ++ a2)) O) :
    R c (arg O 0) ∧ arg O 0 ∈ O ∧ List.Forall₂ R a1 (take O 1 a1.length) ∧
      List.Forall₂ R a2 (take O (1 + a1.length) a2.length) := by
  cases h with
  | cons head tail =>
    rename_i sc rest
    have hl : rest.length = a1.length + a2.length := by simpa using tail.length_eq.symm
    have d1 := List.forall₂_take a1.length tail
    have d2 := List.forall₂_drop a1.length tail
    have t1 : take (sc :: rest) 1 a1.length = rest.take a1.length := by
      rw [take_eq_drop_take (by simp; omega)]
      rfl
    have t2 : take (sc :: rest) (1 + a1.length) a2.length = rest.drop a1.length := by
      rw [take_eq_drop_take (by simp; omega)]
      simp only [Nat.add_comm 1, List.drop_succ_cons]
      exact List.take_of_length_le (by simp; omega)
    refine ⟨by simpa [arg] using head, by simp [arg], ?_, ?_⟩
    · rw [t1]; simpa using d1
    · rw [t2]; simpa using d2

end BeamcProofs.SsaSym.Ext

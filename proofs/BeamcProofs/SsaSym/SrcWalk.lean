import BeamcProofs.SsaSym.Extracted
import BeamcProofs.SsaSym.SrcLanes
import BeamcProofs.SsaSym.SrcDecided
import BeamcProofs.SsaSym.NoCaught
import BeamcProofs.SsaSym.SrcRowKind
import BeamcProofs.SsaSym.RawFlow
import BeamcProofs.SsaSym.Term
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Opt.Extracted.VerifyDefinitionTable
import BeamcProofs.Opt.FullPassSound.Dce.OperandFacts
import BeamcProofs.Opt.FullPassSound.Gvn.VerifierReads
import BeamcProofs.Refine.Resumable
import BeamcProofs.Opt.Extracted.SroaPosScope

/-!
# CUT-SWITCH rule 8: the src walk (`path_check::src_block` / `src_row` / `src_term`)

Interface agreed with LV (12-14 21:07, consumed by `RouteB/Checker/CutWalk.lean` for
`Obligations.step`, `Sim.lean:96-104`). The src state is the resumed `FullSsa` state; a sync point
is a row `k` of a walked block `b` at program point `blockPc f base b + k`.

* `EnvDenote`: the walk's value environment (`P.env`) denotes the registers. LV's `Inv` carries it
  (and `EnvTyped`) from segment to segment.
* `src_rows_sound`: the rows from a sync point up to (not including) the next barrier / terminator
  / taken failure row (`RowOut.Next` each) are `ResSteps` whose trace erases to `[]` (markers emit
  only `evYield` / `evGcSafepoint`).
* `src_edge_sound`: the terminator's edge (`src_term = Edge t a`, `bind_params`): one step, erased
  trace `[]`, to row 0 of block `t` with the parameters bound.
* `src_exit_rows`: the terminator row of an `Exit` / `Raise` is `TermSound` (rule 10 finishes).

Statements first (12-15 02:00); proofs with the Draft (12-16 18:00).
-/

namespace BeamcProofs.SsaSym.Ext

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

variable {World : Type}

/-- Zero or more resumed `FullSsa` steps (`Sem.SrcSteps` of `machSem`, events concatenated). -/
inductive ResSteps (runtime : Runtime World) (code : Program) :
    State World → Trace → State World → Prop
  | refl (s : State World) : ResSteps runtime code s [] s
  | step {s s' s'' : State World} {e es : Trace} :
      BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next e s' →
      ResSteps runtime code s' es s'' → ResSteps runtime code s (e ++ es) s''

/-- The walk environment of `ps`, as numbers. -/
def envOf (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) : List Nat := ps.env.val.map (·.val)

/-- **`DefDominates`**: a definition of `v` dominates position `pos` (row, index; the row length
is its terminator), Sroa's `PDefBefore` (`SroaPosScope.lean`). A verified function reads only such
values (`Sroa.verified_pos_scoped`: `PScoped`). -/
abbrev DefDominates (f : ssa.SsaFunction) (v : ssa.ValId) (pos : Nat × Nat) : Prop :=
  BeamcProofs.Opt.Extracted.Sroa.PDefBefore f v pos

/-- **`ConstRegs`** at position `pos`: a value defined by a constant row (`const_node`'s rows: the
recipe is a leaf) whose definition dominates `pos` holds that constant in its register (LV, 12-14
21:13: relative to the position; SSA writes each slot once). -/
def ConstRegs (f : ssa.SsaFunction) (E : Env) (entry : List ssa.ValId) (regs : RegFile)
    (pos : Nat × Nat) : Prop :=
  ∀ blk ins (v : ssa.ValId) (n : Node), blk ∈ f.blocks.val → ins ∈ blk.instrs.val →
    baseRecipe f ins [] = .pure v (.leaf n) → DefDominates f v pos →
    regs (slot entry v) = denote [n] E 0

/-- **`EnvDenote`**: `src_val`'s three sources denote the registers: a value the walk has bound
(`P.env[v] ≠ NONE`) by its symbol, a value readable from the start contract by `Val(v)`, any
other value by its constant row (`ConstRegs`). A marked id's register holds the model's raw stack trace and the
environment the tuple it is in memory (`RegIs`, EXC-RAW). A bound value's register holds a value (last clause): the
walk binds it at the row or the edge that wrote it. -/
def EnvDenote (ar : Arena) (E : Env) (f : ssa.SsaFunction) (entry : List ssa.ValId)
    (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (regs : RegFile) (pos : Nat × Nat) :
    Prop :=
  (∀ (v : ssa.ValId) (i : Nat), (envOf ps)[v.val]? = some i → i ≠ NONE →
    i < ar.length ∧ RegIs E (RawId f v) (denote ar E i) (regs (slot entry v))) ∧
  (∀ (v : ssa.ValId), (envOf ps)[v.val]? = some NONE → ps.readable.val[v.val]? = some true →
    RegIs E (RawId f v) (E.val v.val) (regs (slot entry v))) ∧
  ConstRegs f E entry regs pos ∧
  (∀ (v : ssa.ValId) (i : Nat), (envOf ps)[v.val]? = some i → i ≠ NONE →
    (laneOf f ar i).map valTypeCode = (valType f v).map valTypeCode) ∧
  (∀ (v : ssa.ValId) (i : Nat), (envOf ps)[v.val]? = some i → i ≠ NONE →
    ∃ x, regs (slot entry v) = some x)

/-- Block `b` of `f` is lowered (`blockExt`) at `blockPc f base b` in module `m` of `code`. -/
def RowsAt (names : ExtCtx) (code : Program) (m : Nat) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (link : Link) (b : Nat) : Prop :=
  ∃ blk rows, f.blocks.val[b]? = some blk ∧ blockExt names f base entry link blk b = some rows ∧
    ∀ j row, rows[j]? = some row → (code.blocks m)[blockPc f base b + j]? = some row

/-- Rows `k … m-1` of block `b` each give `RowOut.Next` (not taken) from the extracted `src_row`
without consuming a barrier pair (no barrier row: those are rule 6's step); between rows the walk
only advances its step counter (the environment is kept). -/
inductive RowsNext (f : ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt) (b : Usize) :
    Nat → ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 → Nat →
      ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 → Prop
  | refl (k : Nat) (st) : RowsNext f px b k st k st
  | step {k m : Nat} {ar ar' : ssa_sym.sym.Arena} {ps ps' ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
      {w w' : U64} {st} (kk : Usize) (hk : kk.val = k)
      (row : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b kk false w =
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar', ps', w'))
      (keep : ps''.env = ps'.env ∧ ps''.readable = ps'.readable ∧ ps''.lits = ps'.lits ∧
        (ps''.decided, ps''.gc_epochs, ps''.lit_at, ps''.lits_ep, ps''.bars, ps''.next_bar, ps''.alive, ps''.lit_tuples) = (ps'.decided, ps'.gc_epochs, ps'.lit_at, ps'.lits_ep, ps'.bars, ps'.next_bar, ps'.alive, ps'.lit_tuples))
      (noPair : ps'.next_pair = ps.next_pair)
      (rest : RowsNext f px b (k + 1) (ar', ps'', w') m st) :
      RowsNext f px b k (ar, ps, w) m st

/-- **The decision rule's conclusion** (`justifies`, not rule 8): an accepted decision on a `Fails`
node (or a `Bool` value node) says whether it holds, under the run invariant `Ok` (B3: path values,
epoch, `ValSem`, true and live literals). Named here; the decision rule supplies it. -/
def JustifiesFails (E : Env) (Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop) : Prop :=
  ∀ (ar : ssa_sym.sym.Arena) ps px d (node : U32) (holds : Bool) w ar' w',
    BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
    ar'.overflow = false → (absArena ar').length < NONE →
    absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false ∧
    (Ok ar' ps → ((denoteFails (absArena ar') E node.val).isSome ∨
        (denote (absArena ar') E node.val).isSome) →
      denoteFails (absArena ar') E node.val = some holds ∨
      denote (absArena ar') E node.val = some (.bool holds))


/-! ## `src_val` / `syms` -/

local macro "bindv " h:ident " as " x:rcasesPat " with " hx:ident : tactic =>
  `(tactic| obtain ⟨$x, $hx:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident)

theorem cast_usize_val {u : U32} {i : Usize} (h : lift (UScalar.cast .Usize u) = ok i) :
    i.val = u.val := by
  have e := Result.ok_injective h
  rw [← e, UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by have := u.hBounds; scalar_tac)

/-! ### `const_node` -/

theorem defines_const_true {ins : ssa.SsaInstr} {u : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.defines_const ins u = ok true) :
    IsConstInstr ins := by
  cases ins <;> simp [BeamcCore.CertCheck.certcheck_mach.path_check.defines_const] at h <;>
    trivial

theorem defines_const_dst {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {u : U32} {d : ssa.ValId}
    {t : STree} (h : BeamcCore.CertCheck.certcheck_mach.path_check.defines_const ins u = ok true)
    (hr : baseRecipe f ins [] = .pure d t) : d = u := by
  cases ins <;> simp [BeamcCore.CertCheck.certcheck_mach.path_check.defines_const] at h <;>
    simp only [baseRecipe] at hr <;> (repeat' split at hr) <;> simp_all

theorem baseRecipe_leaf {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {d : ssa.ValId} {n : Node}
    (hr : baseRecipe f ins [] = .pure d (.leaf n)) : IsLeafNode n := by
  cases ins <;> simp only [baseRecipe, boxT] at hr <;> (repeat' split at hr) <;>
    simp_all [IsLeafNode] <;> (try (obtain ⟨-, rfl⟩ := hr; trivial))

/-- Interning a leaf keeps the arena well-formed. -/
theorem wf_intern {ar ar' : Arena} {n : Node} {i : Nat} (ir : InternR ar n ar' i) (leaf : IsLeafNode n)
    (wf : ar.WF) : ar'.WF := by
  rcases ir.shape with rfl | rfl
  · exact wf
  · intro j o a b hj
    by_cases hlt : j < ar.length
    · rw [List.getElem?_append_left hlt] at hj
      exact wf j o a b hj
    · exfalso
      rw [List.getElem?_append_right (by omega)] at hj
      cases h : j - ar.length with
      | zero =>
        simp only [h, List.getElem?_cons_zero, Option.some.injEq] at hj
        rcases hj with rfl | rfl <;> exact leaf
      | succ m => simp [h] at hj

/-- What `const_node`'s loops keep: the arena grows, and a found symbol is the leaf of a constant
row defining `u`. -/
def CGood (f : ssa.SsaFunction) (u : U32) (ar0 ar1 : ssa_sym.sym.Arena) (out : U32) : Prop :=
  (ar0.overflow = true → ar1.overflow = true) ∧ (ar1.overflow = false → (absArena ar1).length < NONE →
    absArena ar0 <+: absArena ar1 ∧ (out.val ≠ NONE → out.val < (absArena ar1).length ∧
      ∃ blk ins nd, blk ∈ f.blocks.val ∧ ins ∈ blk.instrs.val ∧
        baseRecipe f ins [] = .pure u (.leaf (absNode nd)) ∧ (absArena ar1)[out.val]? = some (absNode nd))) ∧
  ((absArena ar0).WF → ar1.overflow = false → (absArena ar1).length < NONE → (absArena ar1).WF) ∧
  (ar1.overflow = false → (absArena ar1).length < NONE → NewSrc (absArena ar0) (absArena ar1) ∧
    ((absArena ar0).WF → TypedOps f (absArena ar0) → TypedOps f (absArena ar1)))

/-- A constant row's leaf is a src node (a value constant, never a word or `Fresh`). -/
theorem baseRecipe_leaf_src {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {d : ssa.ValId} {n : Node}
    (hr : baseRecipe f ins [] = .pure d (.leaf n)) : SrcNode n := by
  cases ins <;> simp only [baseRecipe, boxT] at hr <;> (repeat' split at hr) <;>
    simp_all [SrcNode] <;> (try (obtain ⟨-, rfl⟩ := hr; trivial))

theorem cgood_init (f : ssa.SsaFunction) (u : U32) (ar : ssa_sym.sym.Arena) :
    CGood f u ar ar BeamcCore.CertCheck.ssa_sym.sym.NONE :=
  ⟨id, fun _ _ => ⟨List.prefix_refl _, fun ne => absurd none_val ne⟩, fun w _ _ => w,
    fun _ _ => ⟨NewSrc.refl _, fun _ t => t⟩⟩

theorem cgood_step {f : ssa.SsaFunction} {u : U32} {ar0 ar1 ar2 : ssa_sym.sym.Arena} {out out2 : U32}
    {blk : ssa.SsaBlock} {ins : ssa.SsaInstr} {s : Slice U32} {s1 : ssa_sym.ssa.InstrSym}
    (good : CGood f u ar0 ar1 out) (hout : out = BeamcCore.CertCheck.ssa_sym.sym.NONE)
    (hdef : BeamcCore.CertCheck.certcheck_mach.path_check.defines_const ins u = ok true)
    (mb : blk ∈ f.blocks.val) (mi : ins ∈ blk.instrs.val)
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins s = ok (s1, ar2))
    (pick : (∀ d x, s1.defs.val = [(d, x)] → out2 = x) ∧ (s1.defs.val = [] → out2 = out)) :
    CGood f u ar0 ar2 out2 := by
  rcases const_sym_pc (defines_const_true hdef) h with ⟨rfl, hd⟩ | ⟨d, nd, n, hi, hd, hr⟩
  · rw [pick.2 hd]
    exact good
  · refine ⟨fun o => intern_ov hi (good.1 o), fun nov bound => ?_, fun w nov bound => ?_,
      fun nov bound => ?_⟩
    rotate_left
    · obtain ⟨nov1, ir⟩ := intern_full hi nov bound
      have l1 := ir.pre.length_le
      exact wf_intern ir (baseRecipe_leaf hr) (good.2.2.1 w nov1 (by omega))
    · obtain ⟨nov1, ir⟩ := intern_full hi nov bound
      have l1 := ir.pre.length_le
      obtain ⟨ns, ty⟩ := good.2.2.2 nov1 (by omega)
      obtain ⟨pre, -⟩ := good.2.1 nov1 (by omega)
      refine ⟨NewSrc.trans ir.pre ns (ir.newSrc (baseRecipe_leaf_src hr)), fun w0 t0 => ?_⟩
      exact ir.typed_leaf (baseRecipe_leaf hr) (ty w0 t0) (good.2.2.1 w0 nov1 (by omega)) (by omega)
    obtain ⟨nov1, ir⟩ := intern_full hi nov bound
    have l1 := ir.pre.length_le
    obtain ⟨pre, -⟩ := good.2.1 nov1 (by omega)
    rw [pick.1 d n hd]
    refine ⟨pre.trans ir.pre, fun _ => ⟨(List.getElem?_eq_some_iff.mp ir.get).1, blk, ins, nd, mb, mi,
      ?_, ir.get⟩⟩
    rw [hr, defines_const_dst hdef hr]

theorem const_inner {f : ssa.SsaFunction} {u : U32} {ar0 : ssa_sym.sym.Arena} {b : Usize} :
    ∀ (ar : ssa_sym.sym.Arena) (out : U32) (k : Usize) (ar' : ssa_sym.sym.Arena) (out' : U32),
      CGood f u ar0 ar out →
      BeamcCore.CertCheck.certcheck_mach.path_check.const_node_loop0_loop0 ar f.id f.mod_atom
        f.fun_atom f.arity f.conv f.param_types f.ret_types f.blocks f.val_types u out b k =
          ok (ar', out') →
      CGood f u ar0 ar' out' := by
  intro ar out k ar' out' g h
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.const_node_loop0_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : ssa_sym.sym.Arena × U32 × Usize) => CGood f u ar0 st.1 st.2.1)
    (fun (r : ssa_sym.sym.Arena × U32) => CGood f u ar0 r.1 r.2) ?_ ?_ _ _ g h
  · rintro ⟨ar1, out1, k1⟩ x' g1 step
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.const_node_loop0_loop0.body at step
    dsimp only at step
    bindv step as sb with hsb
    obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
    split at step
    · split at step
      · rename_i hk hout
        bindv step as ins with hins
        obtain ⟨lti, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hins
        bindv step as b1 with hb1
        bindv step as ⟨ar2, out2⟩ with hblk
        bindv step as k2 with hk2
        have st := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at st
        subst st
        show CGood f u ar0 ar2 out2
        cases b1
        · simp only [Bool.false_eq_true, if_false] at hblk
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hblk)
          exact g1
        · simp only [if_true] at hblk
          bindv hblk as sl with hsl
          bindv hblk as ⟨s1, ar3⟩ with hi
          bindv hblk as i5 with hi5
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hblk)
          refine cgood_step g1 hout hb1 (List.getElem_mem lt) (List.getElem_mem lti) hi ⟨?_, ?_⟩
          · intro d x hd
            have l1 : s1.defs.len = 1#usize := by
              apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, hd]
            rw [if_pos l1] at hi5
            bindv hi5 as ⟨p1, p2⟩ with hpr
            obtain ⟨lt0, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hpr
            have hp : (p1, p2) = (d, x) := by rw [he]; simp [hd]
            cases hp
            exact (Result.ok_injective hi5).symm
          · intro hd
            have l1 : ¬ s1.defs.len = 1#usize := by
              intro e; have := congrArg (·.val) e; simp [alloc.vec.Vec.len, hd] at this
            rw [if_neg l1] at hi5
            exact (Result.ok_injective hi5).symm
      · simp at step
    · simp at step
  · rintro ⟨ar1, out1, k1⟩ ⟨ar2, out2⟩ g1 step
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.const_node_loop0_loop0.body at step
    dsimp only at step
    bindv step as sb with hsb
    split at step
    · split at step
      · bindv step as ins with hins
        bindv step as b1 with hb1
        bindv step as ⟨ar3, out3⟩ with hblk
        bindv step as k2 with hk2
        simp at step
      · have st := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at st
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj st
        exact g1
    · have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj st
      exact g1

theorem const_outer {f : ssa.SsaFunction} {u : U32} {ar0 : ssa_sym.sym.Arena} :
    ∀ (ar : ssa_sym.sym.Arena) (out : U32) (b : Usize) (ar' : ssa_sym.sym.Arena) (out' : U32),
      CGood f u ar0 ar out →
      BeamcCore.CertCheck.certcheck_mach.path_check.const_node_loop0 ar f u out b = ok (out', ar') →
      CGood f u ar0 ar' out' := by
  intro ar out b ar' out' g h
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.const_node_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : ssa_sym.sym.Arena × U32 × Usize) => CGood f u ar0 st.1 st.2.1)
    (fun (r : U32 × ssa_sym.sym.Arena) => CGood f u ar0 r.2 r.1) ?_ ?_ _ _ g h
  · rintro ⟨ar1, out1, b1⟩ x' g1 step
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.const_node_loop0.body at step
    dsimp only at step
    split at step
    · split at step
      · bindv step as ⟨ar2, out2⟩ with hin
        bindv step as b2 with hb2
        have st := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at st
        subst st
        exact const_inner _ _ _ _ _ g1 hin
      · simp at step
    · simp at step
  · rintro ⟨ar1, out1, b1⟩ ⟨out2, ar2⟩ g1 step
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.const_node_loop0.body at step
    dsimp only at step
    split at step
    · split at step
      · bindv step as ⟨ar3, out3⟩ with hin
        bindv step as b2 with hb2
        simp at step
      · have st := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at st
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj st
        exact g1
    · have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj st
      exact g1

/-- `const_node`: the constant row defining `u`, interned. -/
theorem const_node_sound {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {u i : U32} {E : Env}
    {entry : List ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.const_node ar f u = ok (i, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (consts : ConstRegs f E entry regs pos) (dom : DefDominates f u pos) (ne : i.val ≠ NONE) :
    absArena ar <+: absArena ar' ∧ i.val < (absArena ar').length ∧
      denote (absArena ar') E i.val = regs (slot entry u) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.const_node at h
  obtain ⟨pre, found⟩ := (const_outer _ _ _ _ _ (cgood_init f u ar) h).2.1 nov bound
  obtain ⟨lt, blk, ins, nd, mb, mi, hr, get⟩ := found ne
  refine ⟨pre, lt, ?_⟩
  rw [denote_leaf E (baseRecipe_leaf hr) get]
  exact (consts blk ins u (absNode nd) mb mi hr dom).symm

theorem const_node_ov {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {u i : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.const_node ar f u = ok (i, ar'))
    (ov : ar.overflow = true) : ar'.overflow = true := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.const_node at h
  exact (const_outer _ _ _ _ _ (cgood_init f u ar) h).1 ov

/-- `src_val` keeps an overflowed arena overflowed. -/
theorem src_val_ov {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {u i : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_val ar f ps u = ok (i, ar'))
    (ov : ar.overflow = true) : ar'.overflow = true := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_val at h
  bindv h as iu with hiu
  dsimp only at h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; exact ov
  · bindv h as i2 with hi2
    bindv h as i3 with hi3
    split at h
    · bindv h as i4 with hi4
      bindv h as i5 with hi5
      cases (Prod.mk.inj (Result.ok_injective h)).2; exact ov
    · bindv h as i4 with hi4
      bindv h as rb with hrb
      split at h
      · exact intern_ov h ov
      · exact const_node_ov h ov

/-- A constant row defines the value its recipe names. -/
theorem recipe_leaf_dst {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat} {d : ssa.ValId}
    {t : STree} (h : baseRecipe f ins args = .pure d t) :
    d ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins := by
  cases ins <;> simp only [baseRecipe] at h <;> (repeat' split at h) <;>
    simp_all [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations]

/-- `src_val`: a non-`NONE` result is what the environment says of the value's register. -/
theorem src_val_regis {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {u i : U32} {E : Env}
    {entry : List ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_val ar f ps u = ok (i, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (env : EnvDenote (absArena ar) E f entry ps regs pos) (dom : DefDominates f u pos)
    (ne : i.val ≠ NONE) (rf : RawFlow f) :
    absArena ar <+: absArena ar' ∧ i.val < (absArena ar').length ∧
      RegIs E (RawId f u) (denote (absArena ar') E i.val) (regs (slot entry u)) := by
  obtain ⟨hbound, hread, consts, -⟩ := env
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_val at h
  bindv h as iu with hiu
  have iuv := cast_usize_val hiu
  dsimp only at h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).1
    exact absurd none_val ne
  · rename_i inside
    bindv h as i2 with hi2
    have i2v := cast_usize_val hi2
    bindv h as i3 with hi3
    obtain ⟨lt3, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi3
    have get : (envOf ps)[u.val]? = some (ps.env.val[i2.val]'lt3).val := by
      simp [envOf, ← i2v, List.getElem?_eq_getElem lt3]
    split at h
    · rename_i hne
      bindv h as i4 with hi4
      bindv h as i5 with hi5
      obtain ⟨lt5, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi5
      have i4v := cast_usize_val hi4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have same : (ps.env.val[i4.val]'lt5) = (ps.env.val[i2.val]'lt3) := by
        simp only [i4v, i2v]
      rw [same] at ne ⊢
      obtain ⟨lt, d⟩ := hbound u _ get ne
      exact ⟨List.prefix_refl _, lt, d⟩
    · rename_i heq
      have isNone : (ps.env.val[i2.val]'lt3).val = NONE := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
        rw [heq]; exact none_val
      bindv h as i4 with hi4
      have i4v := cast_usize_val hi4
      bindv h as rb with hrb
      obtain ⟨ltb, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hrb
      split at h
      · rename_i readable
        have r := intern_spec (show BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar
          (BeamcCore.Opt.ssa_sym.sym.Node.Val u) = ok (i, ar') from h) nov bound
        refine ⟨r.pre, ?_, ?_⟩
        · exact (List.getElem?_eq_some_iff.mp r.get).1
        · rw [denote.eq_def, r.get]
          simp only [absNode]
          apply hread u (by rw [get, isNone]) 
          rw [← i4v] at *
          simp [List.getElem?_eq_getElem ltb, readable]
      · obtain ⟨p, lt, d⟩ := const_node_sound h nov bound consts dom ne
        refine ⟨p, lt, RegIs.of_eq ?_ d⟩
        unfold BeamcCore.CertCheck.certcheck_mach.path_check.const_node at h
        obtain ⟨-, found⟩ := (const_outer _ _ _ _ _ (cgood_init f u ar) h).2.1 nov bound
        obtain ⟨-, blk, ins, nd, mb, mi, hr, -⟩ := found ne
        refine rf.dst blk mb ins mi ?_ u (recipe_leaf_dst hr)
        rintro d' a' x' rfl
        simp only [baseRecipe] at hr
        (repeat' split at hr) <;> simp_all

/-- `src_val` of an unmarked value: a non-`NONE` result denotes its register. -/
theorem src_val_sound {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {u i : U32} {E : Env}
    {entry : List ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_val ar f ps u = ok (i, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (env : EnvDenote (absArena ar) E f entry ps regs pos) (dom : DefDominates f u pos)
    (ne : i.val ≠ NONE) (rf : RawFlow f) (nr : ¬ RawId f u) :
    absArena ar <+: absArena ar' ∧ i.val < (absArena ar').length ∧
      denote (absArena ar') E i.val = regs (slot entry u) := by
  obtain ⟨p, lt, d⟩ := src_val_regis h nov bound env dom ne rf
  exact ⟨p, lt, d.1 nr⟩

/-- `src_val`: a non-`NONE` result has the lane of the value's declared type. -/
theorem src_val_lane {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {u i : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_val ar f ps u = ok (i, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (inA : ∀ (v : ssa.ValId) (j : Nat), (envOf ps)[v.val]? = some j → j ≠ NONE → j < (absArena ar).length)
    (lanes : ∀ (v : ssa.ValId) (j : Nat), (envOf ps)[v.val]? = some j → j ≠ NONE →
      (laneOf f (absArena ar) j).map valTypeCode = (valType f v).map valTypeCode)
    (dchk : ∀ ins (d : ssa.ValId) n, baseRecipe f ins [] = .pure d (.leaf n) → DstChecked f ins)
    (ne : i.val ≠ NONE) :
    i.val < (absArena ar').length ∧
      (laneOf f (absArena ar') i.val).map valTypeCode = (valType f u).map valTypeCode := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_val at h
  bindv h as iu with hiu
  have iuv := cast_usize_val hiu
  dsimp only at h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).1
    exact absurd none_val ne
  · rename_i inside
    bindv h as i2 with hi2
    have i2v := cast_usize_val hi2
    bindv h as i3 with hi3
    obtain ⟨lt3, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi3
    have get : (envOf ps)[u.val]? = some (ps.env.val[i2.val]'lt3).val := by
      simp [envOf, ← i2v, List.getElem?_eq_getElem lt3]
    split at h
    · bindv h as i4 with hi4
      bindv h as i5 with hi5
      obtain ⟨lt5, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi5
      have i4v := cast_usize_val hi4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have same : (ps.env.val[i4.val]'lt5) = (ps.env.val[i2.val]'lt3) := by
        simp only [i4v, i2v]
      rw [same] at ne ⊢
      exact ⟨inA u _ get ne, lanes u _ get ne⟩
    · bindv h as i4 with hi4
      bindv h as rb with hrb
      split at h
      · have r := intern_spec (show BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar
          (BeamcCore.Opt.ssa_sym.sym.Node.Val u) = ok (i, ar') from h) nov bound
        refine ⟨(List.getElem?_eq_some_iff.mp r.get).1, ?_⟩
        rw [laneOf_get r.get]
        simp [absNode, laneOf_single, valType]
      · unfold BeamcCore.CertCheck.certcheck_mach.path_check.const_node at h
        obtain ⟨-, found⟩ := (const_outer _ _ _ _ _ (cgood_init f u ar) h).2.1 nov bound
        obtain ⟨lt, blk, ins, nd, -, -, hr, get⟩ := found ne
        refine ⟨lt, ?_⟩
        rw [laneOf_get get]
        exact const_lane hr (dchk _ _ _ hr)

/-- `src_val` only appends. -/
theorem src_val_prefix {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {u i : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_val ar f ps u = ok (i, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE) :
    absArena ar <+: absArena ar' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_val at h
  bindv h as iu with hiu
  dsimp only at h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; exact List.prefix_refl _
  · bindv h as i2 with hi2
    bindv h as i3 with hi3
    split at h
    · bindv h as i4 with hi4
      bindv h as i5 with hi5
      cases (Prod.mk.inj (Result.ok_injective h)).2; exact List.prefix_refl _
    · bindv h as i4 with hi4
      bindv h as rb with hrb
      split at h
      · exact (intern_spec h nov bound).pre
      · unfold BeamcCore.CertCheck.certcheck_mach.path_check.const_node at h
        exact ((const_outer _ _ _ _ _ (cgood_init f u ar) h).2.1 nov bound).1

theorem const_node_wf {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {u i : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.const_node ar f u = ok (i, ar'))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE) :
    (absArena ar').WF := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.const_node at h
  exact (const_outer _ _ _ _ _ (cgood_init f u ar) h).2.2.1 wf nov bound

/-- `src_val` interns only leaves: it keeps the arena well-formed. -/
theorem src_val_wf {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {u i : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_val ar f ps u = ok (i, ar'))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE) :
    (absArena ar').WF := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_val at h
  bindv h as iu with hiu
  dsimp only at h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; exact wf
  · bindv h as i2 with hi2
    bindv h as i3 with hi3
    split at h
    · bindv h as i4 with hi4
      bindv h as i5 with hi5
      cases (Prod.mk.inj (Result.ok_injective h)).2; exact wf
    · bindv h as i4 with hi4
      bindv h as rb with hrb
      split at h
      · exact wf_intern (intern_spec h nov bound) (by simp [absNode, IsLeafNode]) wf
      · exact const_node_wf h wf nov bound

/-- `syms` keeps the arena well-formed. -/
theorem syms_loop_wf {f : ssa.SsaFunction} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {vs : Slice ssa.ValId} (ar0 : ssa_sym.sym.Arena) (wf0 : (absArena ar0).WF) :
    ∀ (ar : ssa_sym.sym.Arena) (out : alloc.vec.Vec U32) (i : Usize) (out' : alloc.vec.Vec U32)
      (ar' : ssa_sym.sym.Arena),
      (ar.overflow = false → (absArena ar).length < NONE → (absArena ar).WF) →
      BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop ar f ps vs out i = ok (out', ar') →
      ar'.overflow = false → (absArena ar').length < NONE → (absArena ar').WF := by
  intro ar out i out' ar' inv h
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : ssa_sym.sym.Arena × alloc.vec.Vec U32 × Usize) =>
      st.1.overflow = false → (absArena st.1).length < NONE → (absArena st.1).WF)
    (fun (r : alloc.vec.Vec U32 × ssa_sym.sym.Arena) =>
      r.2.overflow = false → (absArena r.2).length < NONE → (absArena r.2).WF)
    ?_ ?_ _ _ inv h
  · rintro ⟨ar1, out1, i1⟩ x' inv1 step
    simp only at inv1 ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop.body at step
    dsimp only at step
    split at step
    · bindv step as vi with hvi
      bindv step as ⟨i2, ar2⟩ with hsv
      bindv step as out2 with hpush
      bindv step as i3 with hi3
      have st := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at st
      subst st
      intro nov2 bound2
      have nov1 : ar1.overflow = false := by
        cases e : ar1.overflow
        · rfl
        · have := src_val_ov hsv e; rw [nov2] at this; cases this
      have pre12 := src_val_prefix hsv nov2 bound2
      exact src_val_wf hsv (inv1 nov1 (Nat.lt_of_le_of_lt pre12.length_le bound2)) nov2 bound2
    · simp at step
  · rintro ⟨ar1, out1, i1⟩ ⟨out2, ar2⟩ inv1 step
    simp only at inv1 ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop.body at step
    dsimp only at step
    split at step
    · bindv step as vi with hvi
      bindv step as ⟨i2, ar3⟩ with hsv
      bindv step as out3 with hpush
      bindv step as i3 with hi3
      simp at step
    · have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj st
      exact inv1

/-- How the src side grows the arena (for `OkStep`): a prefix, src nodes only, well-formedness and
lanes kept. -/
def SGrow (f : ssa.SsaFunction) (ar0 ar : ssa_sym.sym.Arena) : Prop :=
  ar.overflow = false → (absArena ar).length < NONE →
    absArena ar0 <+: absArena ar ∧ NewSrc (absArena ar0) (absArena ar) ∧
    ((absArena ar0).WF → (absArena ar).WF ∧ (TypedOps f (absArena ar0) → TypedOps f (absArena ar)))

theorem SGrow.refl (f : ssa.SsaFunction) (ar : ssa_sym.sym.Arena) : SGrow f ar ar :=
  fun _ _ => ⟨List.prefix_refl _, NewSrc.refl _, fun w => ⟨w, id⟩⟩

theorem SGrow.trans {f : ssa.SsaFunction} {ar0 ar1 ar2 : ssa_sym.sym.Arena}
    (g1 : SGrow f ar0 ar1) (g2 : SGrow f ar1 ar2)
    (nov : ar2.overflow = false → ar1.overflow = false)
    (len : ar2.overflow = false → (absArena ar2).length < NONE → (absArena ar1).length < NONE) :
    SGrow f ar0 ar2 := by
  intro n2 b2
  obtain ⟨p12, ns12, w12⟩ := g2 n2 b2
  obtain ⟨p01, ns01, w01⟩ := g1 (nov n2) (len n2 b2)
  refine ⟨p01.trans p12, NewSrc.trans p12 ns01 ns12, fun w0 => ?_⟩
  obtain ⟨w1, t1⟩ := w01 w0
  obtain ⟨w2, t2⟩ := w12 w1
  exact ⟨w2, fun t => t2 (t1 t)⟩

theorem src_val_grow {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {u i : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_val ar f ps u = ok (i, ar')) :
    SGrow f ar ar' := by
  intro nov bound
  have pre := src_val_prefix h nov bound
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_val at h
  bindv h as iu with hiu
  dsimp only at h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; exact SGrow.refl f ar nov bound
  · bindv h as i2 with hi2
    bindv h as i3 with hi3
    split at h
    · bindv h as i4 with hi4
      bindv h as i5 with hi5
      cases (Prod.mk.inj (Result.ok_injective h)).2; exact SGrow.refl f ar nov bound
    · bindv h as i4 with hi4
      bindv h as rb with hrb
      split at h
      · have r := intern_spec h nov bound
        exact ⟨r.pre, r.newSrc trivial, fun w => ⟨wf_intern r (by simp [absNode, IsLeafNode]) w,
          fun t => r.typed_leaf (by simp [absNode, IsLeafNode]) t w (by omega)⟩⟩
      · unfold BeamcCore.CertCheck.certcheck_mach.path_check.const_node at h
        have g := const_outer _ _ _ _ _ (cgood_init f u ar) h
        obtain ⟨ns, ty⟩ := g.2.2.2 nov bound
        exact ⟨pre, ns, fun w => ⟨g.2.2.1 w nov bound, ty w⟩⟩

theorem syms_loop_grow {f : ssa.SsaFunction} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {vs : Slice ssa.ValId} (ar0 : ssa_sym.sym.Arena) :
    ∀ (ar : ssa_sym.sym.Arena) (out : alloc.vec.Vec U32) (i : Usize) (out' : alloc.vec.Vec U32)
      (ar' : ssa_sym.sym.Arena), SGrow f ar0 ar →
      BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop ar f ps vs out i = ok (out', ar') →
      SGrow f ar0 ar' := by
  intro ar out i out' ar' inv h
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : ssa_sym.sym.Arena × alloc.vec.Vec U32 × Usize) => SGrow f ar0 st.1)
    (fun (r : alloc.vec.Vec U32 × ssa_sym.sym.Arena) => SGrow f ar0 r.2)
    ?_ ?_ _ _ inv h
  · rintro ⟨ar1, out1, i1⟩ x' inv1 step
    simp only at inv1 ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop.body at step
    dsimp only at step
    split at step
    · bindv step as vi with hvi
      bindv step as ⟨i2, ar2⟩ with hsv
      bindv step as out2 with hpush
      bindv step as i3 with hi3
      have st := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at st
      subst st
      refine SGrow.trans inv1 (src_val_grow hsv) (fun n2 => ?_) (fun n2 b2 => ?_)
      · cases e : ar1.overflow
        · rfl
        · have := src_val_ov hsv e; rw [n2] at this; cases this
      · exact Nat.lt_of_le_of_lt (src_val_prefix hsv n2 b2).length_le b2
    · simp at step
  · rintro ⟨ar1, out1, i1⟩ ⟨out2, ar2⟩ inv1 step
    simp only at inv1 ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop.body at step
    dsimp only at step
    split at step
    · bindv step as vi with hvi
      bindv step as ⟨i2, ar3⟩ with hsv
      bindv step as out3 with hpush
      bindv step as i3 with hi3
      simp at step
    · have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj st
      exact inv1

theorem envDenote_prefix {ar ar' : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote ar E f entry ps regs pos) (pre : ar <+: ar') :
    EnvDenote ar' E f entry ps regs pos := by
  refine ⟨fun v i hv ne => ?_, env.2.1, env.2.2.1, fun v i hv ne => ?_, env.2.2.2.2⟩
  · obtain ⟨lt, d⟩ := env.1 v i hv ne
    exact ⟨Nat.lt_of_lt_of_le lt pre.length_le, by rw [denote_prefix E pre i lt]; exact d⟩
  · rw [laneOf_prefix pre (env.1 v i hv ne).1]; exact env.2.2.2.1 v i hv ne

/-- What `syms`'s loop keeps. -/
def SymsInv (f : ssa.SsaFunction) (ar0 : ssa_sym.sym.Arena) (vs : List ssa.ValId) (E : Env)
    (entry : List ssa.ValId) (regs : RegFile) (ar1 : ssa_sym.sym.Arena) (out : List U32) : Prop :=
  (ar0.overflow = true → ar1.overflow = true) ∧
  (ar1.overflow = false → (absArena ar1).length < NONE →
    absArena ar0 <+: absArena ar1 ∧ out.length ≤ vs.length ∧
    ∀ j (hj : j < out.length) (hv : j < vs.length), (out[j]'hj).val ≠ NONE →
      (out[j]'hj).val < (absArena ar1).length ∧
      RegIs E (RawId f (vs[j]'hv)) (denote (absArena ar1) E (out[j]'hj).val) (regs (slot entry (vs[j]'hv))))

theorem syms_loop_sound {f : ssa.SsaFunction} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {vs : Slice ssa.ValId} {E : Env} {entry : List ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    {ar0 : ssa_sym.sym.Arena}
    (env : EnvDenote (absArena ar0) E f entry ps regs pos)
    (dom : ∀ u ∈ vs.val, DefDominates f u pos) (rf : RawFlow f) :
    ∀ (ar : ssa_sym.sym.Arena) (out : alloc.vec.Vec U32) (i : Usize) (out' : alloc.vec.Vec U32)
      (ar' : ssa_sym.sym.Arena),
      i.val = out.val.length → i.val ≤ vs.val.length → SymsInv f ar0 vs.val E entry regs ar out.val →
      BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop ar f ps vs out i = ok (out', ar') →
      SymsInv f ar0 vs.val E entry regs ar' out'.val ∧ out'.val.length = vs.val.length := by
  intro ar out i out' ar' hi hle0 inv h
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : ssa_sym.sym.Arena × alloc.vec.Vec U32 × Usize) =>
      st.2.2.val = st.2.1.val.length ∧ st.2.2.val ≤ vs.val.length ∧
        SymsInv f ar0 vs.val E entry regs st.1 st.2.1.val)
    (fun (r : alloc.vec.Vec U32 × ssa_sym.sym.Arena) =>
      SymsInv f ar0 vs.val E entry regs r.2 r.1.val ∧ r.1.val.length = vs.val.length)
    ?_ ?_ _ _ ⟨hi, hle0, inv⟩ h
  · rintro ⟨ar1, out1, i1⟩ x' ⟨hi1, hle, inv1⟩ step
    simp only at hi1 hle inv1 ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      bindv step as vi with hvi
      bindv step as ⟨i2, ar2⟩ with hsv
      bindv step as out2 with hpush
      bindv step as i3 with hi3
      have st := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at st
      subst st
      have hvi' := (BeamcProofs.Ssa.sidx_ok _ _ _ hvi).2
      have o2 := BeamcProofs.Ssa.push_ok _ _ _ hpush
      have i3v : i3.val = i1.val + 1 := by
        have := UScalar.add_equiv i1 1#usize; rw [hi3] at this; simp at this; omega
      have ltv : i1.val < vs.val.length := by simpa using hlt
      dsimp only
      refine ⟨by simp [i3v, o2, hi1], by omega, fun o => src_val_ov hsv (inv1.1 o), fun nov2 bound2 => ?_⟩
      have nov1 : ar1.overflow = false := by
        cases e : ar1.overflow
        · rfl
        · have := src_val_ov hsv e; rw [nov2] at this; cases this
      have pre12 := src_val_prefix hsv nov2 bound2
      obtain ⟨pre01, lenle, olds⟩ := inv1.2 nov1 (Nat.lt_of_le_of_lt pre12.length_le bound2)
      refine ⟨pre01.trans pre12, by simp [o2]; omega, ?_⟩
      intro j hj hv ne
      simp only [o2, List.length_append, List.length_singleton] at hj
      by_cases hjl : j < out1.val.length
      · have e : (out2.val[j]'(by simp [o2]; omega)) = out1.val[j]'hjl := by
          simp only [o2]; exact List.getElem_append_left hjl
        simp only [e] at ne ⊢
        obtain ⟨lt, d⟩ := olds j hjl hv ne
        exact ⟨Nat.lt_of_lt_of_le lt pre12.length_le, by rw [denote_prefix E pre12 _ lt]; exact d⟩
      · have hj' : j = out1.val.length := by omega
        subst hj'
        have e : (out2.val[out1.val.length]'(by simp [o2])) = i2 := by
          simp only [o2]; simp
        simp only [e] at ne ⊢
        have hu : vi = vs.val[out1.val.length]'hv := by rw [hvi']; simp [hi1]
        rw [hu] at hsv
        exact (src_val_regis hsv nov2 bound2 (envDenote_prefix env pre01)
          (dom _ (List.getElem_mem _)) ne rf).2
    · simp at step
  · rintro ⟨ar1, out1, i1⟩ ⟨out2, ar2⟩ ⟨hi1, hle, inv1⟩ step
    simp only at hi1 hle inv1 ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop.body at step
    dsimp only at step
    split at step
    · bindv step as vi with hvi
      bindv step as ⟨i2, ar3⟩ with hsv
      bindv step as out3 with hpush
      bindv step as i3 with hi3
      simp at step
    · rename_i hge
      have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj st
      refine ⟨inv1, ?_⟩
      have : vs.val.length ≤ i1.val := by simpa using hge
      omega

/-! ## Defining a value: `EnvDenote` one row on -/

open BeamcProofs.Opt.Extracted.Sroa in
/-- A dominator of `(b, k+1)` other than itself dominates `(b, k)`, its only predecessor. -/
theorem pdom_back {f : ssa.SsaFunction} {a : Nat × Nat} {b k : Nat} {blk : ssa.SsaBlock}
    (hb : f.blocks.val[b]? = some blk) (hk : k < blk.instrs.val.length)
    (dom : PDom f a (b, k + 1)) (ne : a ≠ (b, k + 1)) : PDom f a (b, k) := by
  rcases dom with root | blocked
  · exact .inl root
  · refine .inr fun avoids => blocked (avoids.tail ⟨⟨blk, hb, Or.inl ⟨hk, rfl⟩⟩, fun e => ne e.symm⟩)

open BeamcProofs.Opt.Extracted.Sroa in
/-- One row on: a value defined before `(b, k+1)` is defined by row `k`, or before `(b, k)`. -/
theorem defDominates_back {f : ssa.SsaFunction} {v : ssa.ValId} {b k : Nat} {blk : ssa.SsaBlock}
    {ins : ssa.SsaInstr} (hb : f.blocks.val[b]? = some blk) (hk : blk.instrs.val[k]? = some ins)
    (dom : DefDominates f v (b, k + 1)) :
    v ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins ∨ DefDominates f v (b, k) := by
  obtain ⟨b', p, defs, pd⟩ := dom
  have klt : k < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hk).1
  by_cases same : (b', site p) = (b, k + 1)
  · simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, hs⟩ := same
    cases p with
    | none => simp [site] at hs
    | some k' =>
      simp only [site, Nat.add_right_cancel_iff] at hs
      subst hs
      obtain ⟨blk', x, hb', hx, mem⟩ := defs
      rw [hb] at hb'; cases hb'
      rw [hk] at hx; cases hx
      exact .inl mem
  · exact .inr ⟨b', p, defs, pdom_back hb klt pd same⟩

theorem recipe_dst_mem {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat} {d : ssa.ValId}
    {t : STree} (h : baseRecipe f ins args = .pure d t) :
    d ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins := by
  cases ins <;> simp only [baseRecipe] at h <;> (repeat' split at h) <;>
    simp_all [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations]

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs Defines) in
/-- **Defining one value** (a pure / not-taken fallible row `k` of block `b` writing `dst`): the
walk binds `dst` to symbol `i`, the register file gets `dst`'s value, and `EnvDenote` moves from
`(b, k)` to `(b, k+1)`. -/
theorem envDenote_define {ar ar' : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {regs : RegFile} {b k : Nat}
    {blk : ssa.SsaBlock} {ins : ssa.SsaInstr} {dst : ssa.ValId} {i : Nat} {v : FullVal}
    (env : EnvDenote ar E f entry ps regs (b, k)) (pre : ar <+: ar')
    (hb : f.blocks.val[b]? = some blk) (hk : blk.instrs.val[k]? = some ins)
    (dests : BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins = [dst])
    (uniq : UniqueDefs f)
    (hi : i < ar'.length) (hd : denote ar' E i = some v) (ne : i ≠ NONE)
    (envUpd : envOf ps' = (envOf ps).set dst.val i) (read : ps'.readable = ps.readable)
    (constOk : ∀ n, baseRecipe f ins [] = .pure dst (.leaf n) → denote [n] E 0 = some v)
    (hlane : (laneOf f ar' i).map valTypeCode = (valType f dst).map valTypeCode)
    (nraw : ¬ RawId f dst) :
    EnvDenote ar' E f entry ps' (regs.write (slot entry dst) v) (b, k + 1) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := env
  have wr : ∀ (w : ssa.ValId), w ≠ dst → (regs.write (slot entry dst) v) (slot entry w) = regs (slot entry w) := by
    intro w hw
    simp only [RegFile.write]
    rw [if_neg (fun e => hw (slot_injective entry e).symm)]
  have wd : (regs.write (slot entry dst) v) (slot entry dst) = some v := by simp [RegFile.write]
  have get : ∀ (w : ssa.ValId), w ≠ dst → (envOf ps')[w.val]? = (envOf ps)[w.val]? := by
    intro w hw
    rw [envUpd, List.getElem?_set_ne]
    intro e; exact hw (UScalar.eq_of_val_eq e).symm
  refine ⟨fun w j hw nj => ?_, fun w hw r => ?_, ?_, fun w j hw nj => ?_, fun w j hw nj => ?_⟩
  rotate_left 4
  · by_cases hwd : w = dst
    · subst hwd
      exact ⟨v, wd⟩
    · rw [get w hwd] at hw
      rw [wr w hwd]
      exact e5 w j hw nj
  rotate_left 3
  · by_cases hwd : w = dst
    · subst hwd
      rw [envUpd] at hw
      by_cases hl : w.val < (envOf ps).length
      · simp [List.getElem?_set, hl] at hw
        subst hw; exact hlane
      · simp [List.getElem?_set, hl] at hw
    · rw [get w hwd] at hw
      rw [laneOf_prefix pre (e1 w j hw nj).1]
      exact e4 w j hw nj
  · by_cases hwd : w = dst
    · subst hwd
      rw [envUpd] at hw
      by_cases hl : w.val < (envOf ps).length
      · simp [List.getElem?_set, hl] at hw
        subst hw; exact ⟨hi, RegIs.of_eq nraw (by rw [hd, wd])⟩
      · simp [List.getElem?_set, hl] at hw
    · rw [get w hwd] at hw
      obtain ⟨lt, d⟩ := e1 w j hw nj
      exact ⟨Nat.lt_of_lt_of_le lt pre.length_le, by rw [denote_prefix E pre j lt, wr w hwd]; exact d⟩
  · have hwd : w ≠ dst := by
      rintro rfl
      rw [envUpd] at hw
      by_cases hl : w.val < (envOf ps).length
      · simp [List.getElem?_set, hl] at hw
        exact ne hw
      · simp [List.getElem?_set, hl] at hw
    rw [get w hwd] at hw
    rw [wr w hwd]
    exact e2 w hw (by rw [read] at r; exact r)
  · intro blk' ins' w n mb mi hr dom
    by_cases hwd : w = dst
    · subst hwd
      obtain ⟨bi, hbi, ebi⟩ := List.getElem_of_mem mb
      obtain ⟨ki, hki, eki⟩ := List.getElem_of_mem mi
      have d1 : Defines f w b (some k) := ⟨blk, ins, hb, hk, by rw [dests]; simp⟩
      have d2 : Defines f w bi (some ki) :=
        ⟨blk', ins', by rw [List.getElem?_eq_getElem hbi, ebi], by rw [List.getElem?_eq_getElem hki, eki],
          recipe_dst_mem hr⟩
      obtain ⟨rfl, hkk⟩ := BeamcProofs.Opt.Extracted.SinkLayout.Defines.unique uniq d1 d2
      cases hkk
      have e1' : blk' = blk := by
        rw [← ebi]; rw [List.getElem?_eq_getElem hbi] at hb; exact Option.some.inj hb
      subst e1'
      have e2' : ins' = ins := by
        rw [← eki]; rw [List.getElem?_eq_getElem hki] at hk; exact Option.some.inj hk
      subst e2'
      rw [wd, constOk n hr]
    · rcases defDominates_back hb hk dom with mem | back
      · rw [dests] at mem; simp at mem; exact absurd mem hwd
      · rw [wr w hwd]; exact e3 blk' ins' w n mb mi hr back

/-- **A row defining nothing** (a marker): `EnvDenote` moves from `(b, k)` to `(b, k+1)`. -/
theorem envDenote_skip {ar ar' : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {regs : RegFile} {b k : Nat}
    {blk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    (env : EnvDenote ar E f entry ps regs (b, k)) (pre : ar <+: ar')
    (hb : f.blocks.val[b]? = some blk) (hk : blk.instrs.val[k]? = some ins)
    (dests : BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins = [])
    (keep : envOf ps' = envOf ps) (read : ps'.readable = ps.readable) :
    EnvDenote ar' E f entry ps' regs (b, k + 1) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := envDenote_prefix env pre
  refine ⟨fun w j hw nj => e1 w j (keep ▸ hw) nj, fun w hw r => e2 w (keep ▸ hw) (read ▸ r), ?_,
    fun w j hw nj => e4 w j (keep ▸ hw) nj, fun w j hw nj => e5 w j (keep ▸ hw) nj⟩
  intro blk' ins' w n mb mi hr dom
  rcases defDominates_back hb hk dom with mem | back
  · rw [dests] at mem; simp at mem
  · exact e3 blk' ins' w n mb mi hr back

/-! ## Marker rows: one step, erased trace `[]` -/

/-- `s'` has the outside world, mailbox, pid and stack of `s` (CUT-WORLD-AHEAD): no signal was taken, no
builtin called and no function entered or left in between, except by a tail call of the function to itself.
A frame without handlers stays without, and one that holds an exception after held it before (`GetException` and a
self tail call leave none). Reductions and the heap are not said. -/
structure ProcKeep (s s' : State World) : Prop where
  world : s'.process.world = s.process.world
  mailbox : s'.process.mailbox = s.process.mailbox
  pid : s'.process.pid = s.process.pid
  stack : s'.stack = s.stack
  handlers : s.frame.handlers = [] → s'.frame.handlers = []
  caught : ∀ x, s'.frame.caught = some x → s.frame.caught = some x

theorem ProcKeep.refl (s : State World) : ProcKeep s s := ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩

theorem ProcKeep.trans {s s1 s2 : State World} (h : ProcKeep s s1) (h' : ProcKeep s1 s2) :
    ProcKeep s s2 :=
  ⟨h'.world.trans h.world, h'.mailbox.trans h.mailbox, h'.pid.trans h.pid, h'.stack.trans h.stack,
    fun e => h'.handlers (h.handlers e), fun x e => h.caught x (h'.caught x e)⟩

/-- What a marker row does: one step to the next row, registers and module kept, trace erasing
to `[]` (LV 12-14 21:07: only `evYield` / `evGcSafepoint`). -/
def MarkerStep (runtime : Runtime World) (p : Program) (s : State World) (row : Block) : Prop :=
  ∃ tr s', exec runtime p s row = .next tr s' ∧ eraseInternalEvents tr = [] ∧
    s'.frame.regs = s.frame.regs ∧ s'.frame.point.pc = s.frame.point.pc + 1 ∧
    s'.currentModule = s.currentModule ∧ ProcKeep s s'

theorem charge_erase (runtime : Runtime World) (s : State World) (c : Nat) :
    eraseInternalEvents (s.charge runtime c).1 = [] := by
  unfold State.charge Spec.charge
  dsimp only
  split <;> rfl

theorem marker_line (runtime : Runtime World) (p : Program) (s : State World) :
    MarkerStep runtime p s (.prim ⟨.discard, [.constant .nil], [], none⟩) :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩⟩

theorem marker_heap (runtime : Runtime World) (p : Program) (s : State World) (w : Nat) :
    MarkerStep runtime p s (.prim ⟨.gcSafepoint w, [], [], none⟩) :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩⟩

theorem marker_reds (runtime : Runtime World) (p : Program) (s : State World) (c : Nat) :
    MarkerStep runtime p s (.control (.checkReductions c)) :=
  ⟨_, _, rfl, charge_erase runtime s c, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩⟩

/-- The marker instructions' rows (`instrExt`). -/
theorem marker_rows (runtime : Runtime World) (p : Program) (s : State World) {names : ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link} {resume : Option Edge}
    {ins : ssa.SsaInstr} {row : Block}
    (hm : (∃ l, ins = .Line l) ∨ (∃ w, ins = .HeapCheck w) ∨ (∃ c, ins = .RedsCheck c))
    (lowered : instrExt names f base entry ins link resume = some row) :
    MarkerStep runtime p s row := by
  rcases hm with ⟨l, rfl⟩ | ⟨w, rfl⟩ | ⟨c, rfl⟩
  · have e : instrExt names f base entry (.Line l) link resume =
        some (.prim ⟨.discard, [.constant .nil], [], none⟩) := rfl
    rw [e, Option.some.injEq] at lowered; subst lowered; exact marker_line runtime p s
  · have e : instrExt names f base entry (.HeapCheck w) link resume =
        some (.prim ⟨.gcSafepoint w.val, [], [], none⟩) := rfl
    rw [e, Option.some.injEq] at lowered; subst lowered; exact marker_heap runtime p s _
  · have e : instrExt names f base entry (.RedsCheck c) link resume =
        some (.control (.checkReductions c.val)) := rfl
    rw [e, Option.some.injEq] at lowered; subst lowered; exact marker_reds runtime p s _

/-! ## Defining rows: one step -/

theorem pure_step (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar : Arena} {E : Env}
    {syms : List Nat} {dst : ssa.ValId} {i : Nat} {v : FullVal} {row : Block}
    (sound : InstrSound runtime p s f base entry ar E syms ⟨.pure, [(dst, i)], NONE, none⟩ row)
    (hd : denote ar E i = some v) :
    exec runtime p s row = .next [] (s.advance.withRegs (s.frame.regs.write (slot entry dst) v)) := by
  unfold InstrSound at sound
  simpa [hd] using sound

theorem fallible_step (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar : Arena} {E : Env}
    {syms : List Nat} {dst : ssa.ValId} {i j : Nat} {e : Option ssa.BlockId} {v : FullVal} {row : Block}
    (sound : InstrSound runtime p s f base entry ar E syms ⟨.fallible, [(dst, i)], j, e⟩ row)
    (hf : denoteFails ar E j = some false) (hd : denote ar E i = some v) :
    exec runtime p s row = .next [] (s.advance.withRegs (s.frame.regs.write (slot entry dst) v)) := by
  unfold InstrSound at sound
  obtain ⟨_, _, h⟩ := sound
  simpa [hf, hd] using h

theorem step_at {runtime : Runtime World} {code : Program} {s : State World} {row : Block}
    (h : (code.blocks s.currentModule)[s.frame.point.pc]? = some row) :
    FullSsa.step runtime code s = exec runtime code s row := by
  simp [FullSsa.step, h]

theorem advance_withRegs_pc (s : State World) (regs : RegFile) :
    (s.advance.withRegs regs).frame.point.pc = s.frame.point.pc + 1 ∧
      (s.advance.withRegs regs).currentModule = s.currentModule ∧
      (s.advance.withRegs regs).frame.regs = regs := ⟨rfl, rfl, rfl⟩

/-! ## Along an edge: `EnvDenote` from a terminator to the target's row 0 -/

open BeamcProofs.Opt.Extracted.Sroa in
/-- A dominator of a block entry other than itself dominates each predecessor terminator. -/
theorem pdom_edge {f : ssa.SsaFunction} {a u : Nat × Nat} {t : Nat}
    (edge : PosEdge f u (t, 0)) (dom : PDom f a (t, 0)) (ne : a ≠ (t, 0)) : PDom f a u := by
  rcases dom with root | blocked
  · exact .inl root
  · exact .inr fun avoids => blocked (avoids.tail ⟨edge, fun e => ne e.symm⟩)

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs Defines) in
open BeamcProofs.Opt.Extracted.Sroa in
/-- **Binding the target's parameters**: `EnvDenote` at the terminator `(b, len)` gives it at
`(t, 0)` once each parameter of `t` is bound to a symbol denoting its new register, and nothing
else changes. -/
theorem envDenote_edge {ar ar' : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {regs regs' : RegFile}
    {u : Nat × Nat} {t : Nat} {tblk : ssa.SsaBlock}
    (env : EnvDenote ar E f entry ps regs u) (pre : ar <+: ar')
    (edge : PosEdge f u (t, 0)) (ht : f.blocks.val[t]? = some tblk) (uniq : UniqueDefs f)
    (params : ∀ w ∈ tblk.params.val, ∃ i, (envOf ps')[w.val]? = some i ∧ i ≠ NONE ∧
      i < ar'.length ∧ RegIs E (RawId f w) (denote ar' E i) (regs' (slot entry w)) ∧
      (laneOf f ar' i).map valTypeCode = (valType f w).map valTypeCode)
    (others : ∀ w, w ∉ tblk.params.val →
      (envOf ps')[w.val]? = (envOf ps)[w.val]? ∧ regs' (slot entry w) = regs (slot entry w))
    (read : ps'.readable = ps.readable)
    (defined : ∀ w ∈ tblk.params.val, ∃ x, regs' (slot entry w) = some x) :
    EnvDenote ar' E f entry ps' regs' (t, 0) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := envDenote_prefix env pre
  refine ⟨fun w j hw nj => ?_, fun w hw r => ?_, ?_, fun w j hw nj => ?_, fun w j hw nj => ?_⟩
  rotate_left 4
  · by_cases hp : w ∈ tblk.params.val
    · exact defined w hp
    · obtain ⟨g, rg⟩ := others w hp
      rw [g] at hw; rw [rg]; exact e5 w j hw nj
  rotate_left 3
  · by_cases hp : w ∈ tblk.params.val
    · obtain ⟨i, hi, -, -, -, l⟩ := params w hp
      rw [hi] at hw; cases hw; exact l
    · obtain ⟨g, -⟩ := others w hp
      rw [g] at hw; exact e4 w j hw nj
  · by_cases hp : w ∈ tblk.params.val
    · obtain ⟨i, hi, -, lt, d, -⟩ := params w hp
      rw [hi] at hw; cases hw; exact ⟨lt, d⟩
    · obtain ⟨g, rg⟩ := others w hp
      rw [g] at hw; rw [rg]; exact e1 w j hw nj
  · by_cases hp : w ∈ tblk.params.val
    · obtain ⟨i, hi, ne, -, -, -⟩ := params w hp
      rw [hi] at hw; cases hw; exact absurd rfl ne
    · obtain ⟨g, rg⟩ := others w hp
      rw [g] at hw; rw [rg]; exact e2 w hw (read ▸ r)
  · intro blk' ins' w n mb mi hr dom
    obtain ⟨bi, hbi, ebi⟩ := List.getElem_of_mem mb
    obtain ⟨ki, hki, eki⟩ := List.getElem_of_mem mi
    have dc : Defines f w bi (some ki) :=
      ⟨blk', ins', by rw [List.getElem?_eq_getElem hbi, ebi], by rw [List.getElem?_eq_getElem hki, eki],
        recipe_dst_mem hr⟩
    have notParam : w ∉ tblk.params.val := by
      intro hp
      have dp : Defines f w t none := ⟨tblk, ht, hp⟩
      have := (BeamcProofs.Opt.Extracted.SinkLayout.Defines.unique uniq dp dc).2
      cases this
    obtain ⟨b', p, defs, pd⟩ := dom
    have back : DefDominates f w u := by
      by_cases same : (b', site p) = (t, 0)
      · simp only [Prod.mk.injEq] at same
        obtain ⟨rfl, hs⟩ := same
        cases p with
        | none =>
            exfalso
            obtain ⟨tb, htb, hp⟩ := defs
            rw [ht] at htb; cases htb; exact notParam hp
        | some k' => simp [site] at hs
      · exact ⟨b', p, defs, pdom_edge edge pd same⟩
    rw [(others w notParam).2]
    exact e3 blk' ins' w n mb mi hr back

/-- A jump: one step to `target`, registers and module kept, trace erasing to `[]` (a backward
jump charges a reduction: `evYield` at most). -/
theorem jump_ok (runtime : Runtime World) (s : State World) (target : Nat) :
    ∃ tr s', jump runtime s target = .next tr s' ∧ eraseInternalEvents tr = [] ∧
      s'.frame.point.pc = target ∧ s'.frame.regs = s.frame.regs ∧ s'.currentModule = s.currentModule ∧
      ProcKeep s s' := by
  unfold jump
  split
  · exact ⟨_, _, rfl, charge_erase runtime s 1, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩⟩
  · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩⟩

/-! ## `src_row`: a `Next` row without a barrier pair -/

/-! Helpers that see through `let (a, b) := (a, b)` (they match by unification, up to `whnf`). -/

abbrev RowRes := Result (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut × ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64)

theorem iteB_f {α : Type} {c : Bool} {a b : Result α} {y : α} (hc : c = false)
    (h : (if c = true then a else b) = ok y) : b = ok y := by subst hc; exact h
theorem iteB_t {α : Type} {c : Bool} {a b : Result α} {y : α} (hc : c = true)
    (h : (if c = true then a else b) = ok y) : a = ok y := by subst hc; exact h
theorem iteP_f {α : Type} {p : Prop} [Decidable p] {a b : Result α} {y : α} (hp : ¬p)
    (h : (if p then a else b) = ok y) : b = ok y := by rwa [if_neg hp] at h
theorem iteP_t {α : Type} {p : Prop} [Decidable p] {a b : Result α} {y : α} (hp : p)
    (h : (if p then a else b) = ok y) : a = ok y := by rwa [if_pos hp] at h
theorem bad_ne {c : U8} {a a' : ssa_sym.sym.Arena} {q q' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {d d' : U64} :
    (ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad c, a, q, d) : RowRes) ≠ ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, a', q', d') := by
  intro e; have e' := Result.ok_injective e; simp at e'
theorem ok_next {a a' : ssa_sym.sym.Arena} {q q' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {d d' : U64}
    (e : (ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, a, q, d) : RowRes) = ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, a', q', d')) :
    a = a' ∧ q = q' ∧ d = d' := by
  have e' := Result.ok_injective e
  simp only [Prod.mk.injEq] at e'
  exact ⟨e'.2.1, e'.2.2.1, e'.2.2.2⟩

/-- `h : if c then Bad else rest = ok Next` with `c` Boolean: continue with `rest`. -/
local macro "bad_if " c:term " as " hc:ident " in " h:ident : tactic =>
  `(tactic| (cases $hc:ident : $c
             case true => exact absurd (iteB_t $hc:ident $h:ident) (fun e => by have e' := Result.ok_injective e; simp at e')
             replace $h:ident := iteB_f $hc:ident $h:ident))

/-- The same for a decidable proposition. -/
local macro "bad_ifp " c:term " as " hc:ident " in " h:ident : tactic =>
  `(tactic| (by_cases $hc:ident : $c
             · exact absurd (iteP_t $hc:ident $h:ident) (fun e => by have e' := Result.ok_injective e; simp at e')
             replace $h:ident := iteP_f $hc:ident $h:ident))

theorem envOf_index_mut {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {vi : ssa.ValId} {i2 : Usize} {x : U32}
    {back : U32 → alloc.vec.Vec U32} (i1 : U32)
    (hi2 : lift (UScalar.cast .Usize vi) = ok i2)
    (hm : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i2 = ok (x, back)) :
    envOf { ps with env := back i1 } = (envOf ps).set vi.val i1.val := by
  have e2 := cast_usize_val hi2
  rw [alloc.vec.Vec.index_mut_slice_index] at hm
  unfold alloc.vec.Vec.index_mut_usize at hm
  obtain ⟨y, -, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hm)
  simp [envOf, alloc.vec.Vec.set_val_eq, List.map_set, e2]

theorem next_dec_keeps {ps ps1 : BeamcCore.CertCheck.certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {o : Option BeamcCore.Opt.certfmt.Decision} (h : BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = ok (o, ps1)) :
    ps1.env = ps.env ∧ ps1.readable = ps.readable ∧ ps1.next_pair = ps.next_pair := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.next_dec at h
  by_cases c : ps.next_dec < alloc.vec.Vec.len px.decisions
  · replace h := iteP_t c h
    bindv h as d with hd
    bindv h as i1 with hi1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, rfl⟩
  · replace h := iteP_f c h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, rfl⟩

theorem next_dec_shape {ps ps1 : BeamcCore.CertCheck.certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {o : Option BeamcCore.Opt.certfmt.Decision} (h : BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = ok (o, ps1)) :
    ∃ n, ps1 = { ps with next_dec := n } := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.next_dec at h
  by_cases c : ps.next_dec < alloc.vec.Vec.len px.decisions
  · replace h := iteP_t c h
    bindv h as d with hd
    bindv h as i1 with hi1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨_, rfl⟩
  · replace h := iteP_f c h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨ps.next_dec, rfl⟩

/-- A paired barrier advances `next_pair`. -/
theorem pair_barrier_next {ar ar1 : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps1 : BeamcCore.CertCheck.certcheck_mach.path_check.P} {key} {w w1 : U64}
    {r : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar f px ps key w = ok (some r, ar1, ps1, w1)) :
    ps1.next_pair.val = ps.next_pair.val + 1 := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier at h
  bad_ifp ps.next_pair >= alloc.vec.Vec.len px.pairs as c1 in h
  bad_ifp ps.next_bar >= alloc.vec.Vec.len ps.bars as c2 in h
  bindv h as ⟨ts, ss⟩ with h1
  bindv h as bar with h2
  bad_if (ts != bar.step) as c3 in h
  bad_if (ss != ps.step) as c4 in h
  rcases key with ⟨i2, v, v1⟩
  bad_if (bar.op != i2) as c5 in h
  bindv h as b with hb
  bad_if b as c6 in h
  bindv h as sa with hsa
  bindv h as al with hal
  bad_if (alloc.vec.Vec.len bar.args != al) as c7 in h
  bindv h as ⟨b1, ar1', w1'⟩ with hbo
  cases c8 : b1
  · exact absurd (iteB_f c8 h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t c8 h
  bindv h as res with hres
  bindv h as i5 with hi5
  bindv h as i6 with hi6
  obtain ⟨-, -, rfl, -⟩ : some res = some r ∧ ar1' = ar1 ∧ _ = ps1 ∧ w1' = w1 := by
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2⟩
  have := UScalar.add_equiv ps.next_pair 1#usize
  rw [hi6] at this
  simp at this
  simp only
  omega

/-- A loop whose body changes only `env` keeps `next_pair`. -/
theorem loop_keeps_pair {β : Type} (body : BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize → Result (ControlFlow (BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize) BeamcCore.CertCheck.certcheck_mach.path_check.P))
    (hb : ∀ st r, body st = ok r → match r with
      | .cont st' => st'.1.next_pair = st.1.next_pair
      | .done p => p.next_pair = st.1.next_pair)
    (st : BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize) (p : BeamcCore.CertCheck.certcheck_mach.path_check.P) (h : loop body st = ok p) : p.next_pair = st.1.next_pair := by
  have := BeamcProofs.Opt.Escape.loop_success body (fun x => x.1.next_pair = st.1.next_pair)
    (fun y => y.next_pair = st.1.next_pair)
    (fun x x' hx hs => by have := hb x _ hs; simp only at this; rw [this, hx])
    (fun x y hx hs => by have := hb x _ hs; simp only at this; rw [this, hx]) st p rfl h
  exact this

/-- U1's `exc_decide` only advances the decision cursor (`next_dec`). -/
theorem exc_decide_shape {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {res : Slice U32} {handler : U32} {takes : Bool} {w w' : U64} {ex : U8}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar ps px res handler takes w =
      ok (ex, ar', ps', w')) :
    ∃ n, ps' = { ps with next_dec := n } := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide at h
  by_cases c0 : handler = BeamcCore.CertCheck.ssa_sym.sym.NONE
  · replace h := iteP_t c0 h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; obtain ⟨-, -, rfl, -⟩ := e
    exact ⟨ps.next_dec, rfl⟩
  replace h := iteP_f c0 h
  cases c1 : (Slice.len res != 1#usize)
  · replace h := iteB_f c1 h
    bindv h as ⟨nv, ar1⟩ with hnv
    bindv h as i1 with hi1
    bindv h as i2 with hi2
    bindv h as ⟨raised, ar2⟩ with hr
    cases c2 : ar2.overflow
    · replace h := iteB_f c2 h
      bindv h as ⟨o, ps1⟩ with hnd
      obtain ⟨n, rfl⟩ := next_dec_shape hnd
      rcases o with _ | x
      · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; obtain ⟨-, -, rfl, -⟩ := e
        exact ⟨n, rfl⟩
      have fin : ∀ {a : U8} {b : ssa_sym.sym.Arena} {c : U64},
          (ok (a, b, { ps with next_dec := n }, c) : Result _) = ok (ex, ar', ps', w') →
          ∃ n', ps' = { ps with next_dec := n' } := fun e => by
        have e := Result.ok_injective e; simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, rfl, -⟩ := e; exact ⟨n, rfl⟩
      bindv h as bft with hbft
      cases cb : bft
      · exact fin (iteB_f cb h)
      replace h := iteB_t cb h
      bindv h as ⟨j, ar3, w1⟩ with hj
      cases c3 : ar3.overflow
      · replace h := iteB_f c3 h
        cases cj : j
        · exact fin (iteB_f cj h)
        · replace h := iteB_t cj h
          cases ct : takes
          · exact fin (iteB_f ct h)
          · exact fin (iteB_t ct h)
      · exact fin (iteB_t c3 h)
    · replace h := iteB_t c2 h
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; obtain ⟨-, -, rfl, -⟩ := e
      exact ⟨ps.next_dec, rfl⟩
  · replace h := iteB_t c1 h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; obtain ⟨-, -, rfl, -⟩ := e
    exact ⟨ps.next_dec, rfl⟩

theorem exc_decide_pair {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {res : Slice U32} {handler : U32} {takes : Bool} {w w' : U64} {ex : U8}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar ps px res handler takes w =
      ok (ex, ar', ps', w')) :
    ps'.next_pair = ps.next_pair := by
  obtain ⟨n, rfl⟩ := exc_decide_shape h
  rfl

/-- **What `exc_decide`'s answer says**: `EXC_RAISED` is only for a taken row, `VALID` for a taken row only
without an exception edge, and a `VALID` one leaves an arena that did not overflow. -/
theorem exc_decide_facts {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {res : Slice U32} {handler : U32} {takes : Bool} {w w' : U64} {ex : U8}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar ps px res handler takes w =
      ok (ex, ar', ps', w')) :
    (ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED → takes = true) ∧
    (ex = BeamcCore.CertCheck.opt_verify.VALID → takes = true → handler = BeamcCore.CertCheck.ssa_sym.sym.NONE) ∧
    (ex = BeamcCore.CertCheck.opt_verify.VALID → ar.overflow = false → ar'.overflow = false) := by
  have v0 : BeamcCore.CertCheck.opt_verify.VALID ≠ BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED := by
    unfold BeamcCore.CertCheck.opt_verify.VALID BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED; decide
  have bad : ∀ {a : U8} {b : ssa_sym.sym.Arena} {p : BeamcCore.CertCheck.certcheck_mach.path_check.P} {c : U64},
      a ≠ BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED → a ≠ BeamcCore.CertCheck.opt_verify.VALID →
      (ok (a, b, p, c) : Result _) = ok (ex, ar', ps', w') →
      (ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED → takes = true) ∧
      (ex = BeamcCore.CertCheck.opt_verify.VALID → takes = true → handler = BeamcCore.CertCheck.ssa_sym.sym.NONE) ∧
      (ex = BeamcCore.CertCheck.opt_verify.VALID → ar.overflow = false → ar'.overflow = false) := by
    intro a b p c h1 h2 e
    have e := Result.ok_injective e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, -, -, -⟩ := e
    exact ⟨fun h => absurd h h1, fun h => absurd h h2, fun h => absurd h h2⟩
  have y1 : BeamcCore.CertCheck.certcheck.CC_SYNC ≠ BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED := by
    unfold BeamcCore.CertCheck.certcheck.CC_SYNC BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED; decide
  have y2 : BeamcCore.CertCheck.certcheck.CC_SYNC ≠ BeamcCore.CertCheck.opt_verify.VALID := by
    unfold BeamcCore.CertCheck.certcheck.CC_SYNC BeamcCore.CertCheck.opt_verify.VALID; decide
  have d1 : BeamcCore.CertCheck.certcheck.CC_DECIDE ≠ BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED := by
    unfold BeamcCore.CertCheck.certcheck.CC_DECIDE BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED; decide
  have d2 : BeamcCore.CertCheck.certcheck.CC_DECIDE ≠ BeamcCore.CertCheck.opt_verify.VALID := by
    unfold BeamcCore.CertCheck.certcheck.CC_DECIDE BeamcCore.CertCheck.opt_verify.VALID; decide
  have s1 : BeamcCore.CertCheck.opt_verify.REJECT_SIZE ≠ BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED := by
    unfold BeamcCore.CertCheck.opt_verify.REJECT_SIZE BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED; decide
  have s2 : BeamcCore.CertCheck.opt_verify.REJECT_SIZE ≠ BeamcCore.CertCheck.opt_verify.VALID := by
    unfold BeamcCore.CertCheck.opt_verify.REJECT_SIZE BeamcCore.CertCheck.opt_verify.VALID; decide
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide at h
  by_cases c0 : handler = BeamcCore.CertCheck.ssa_sym.sym.NONE
  · replace h := iteP_t c0 h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, -, -⟩ := e
    exact ⟨fun h => absurd h v0, fun _ _ => c0, fun _ h => h⟩
  replace h := iteP_f c0 h
  cases c1 : (Slice.len res != 1#usize)
  case true => exact bad y1 y2 (iteB_t c1 h)
  replace h := iteB_f c1 h
  bindv h as ⟨nv, ar1⟩ with hnv
  bindv h as i1 with hi1
  bindv h as i2 with hi2
  bindv h as ⟨raised, ar2⟩ with hr
  cases c2 : ar2.overflow
  case true => exact bad s1 s2 (iteB_t c2 h)
  replace h := iteB_f c2 h
  bindv h as ⟨o, ps1⟩ with hnd
  rcases o with _ | x
  · exact bad d1 d2 h
  bindv h as bft with hbft
  cases cb : bft
  case false => exact bad d1 d2 (iteB_f cb h)
  replace h := iteB_t cb h
  bindv h as ⟨j, ar3, w1⟩ with hj
  cases c3 : ar3.overflow
  case true => exact bad s1 s2 (iteB_t c3 h)
  replace h := iteB_f c3 h
  cases cj : j
  case false => exact bad d1 d2 (iteB_f cj h)
  replace h := iteB_t cj h
  cases ct : takes
  · have e := Result.ok_injective (iteB_f ct h)
    simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, -, -⟩ := e
    exact ⟨fun h => absurd h v0, fun _ h => by simp at h, fun _ _ => c3⟩
  · have e := Result.ok_injective (iteB_t ct h)
    simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, -, -⟩ := e
    exact ⟨fun _ => rfl, fun h => absurd h.symm v0, fun _ _ => c3⟩

/-- What `fun_arity_types_ok` checks on `ins`: `dst : Bool`, `args : [Term, Term]`. -/
def FunArityTypesOk (f : ssa.SsaFunction) (ins : ssa.SsaInstr) : Prop :=
  ∃ dsts args d u0 u1, ins = .Prim dsts .IsFunctionArity args none ∧
    dsts.val = [d] ∧ args.val = [u0, u1] ∧
    f.val_types.val[d.val]? = some .Bool ∧
    f.val_types.val[u0.val]? = some .Term ∧
    f.val_types.val[u1.val]? = some .Term

theorem val_ty_is_true {f : ssa.SsaFunction} {v : ssa.ValId} {ty : ssa.ValType}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.val_ty_is f v ty = ok true) :
    f.val_types.val[v.val]? = some ty := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.val_ty_is at h
  dsimp only at h
  bindv h as i with hi
  have hiv : i.val = v.val := cast_usize_val hi
  split at h
  · rename_i hlt
    bindv h as vt with hvt
    have hget : f.val_types.val[v.val]? = some vt := by
      rw [← hiv]
      obtain ⟨hlt', rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvt
      exact List.getElem?_eq_getElem hlt'
    have hveq : vt = ty := by
      unfold BeamcCore.CertCheck.ssa.ValType.Insts.CoreCmpPartialEqValType.eq at h
      have e := of_decide_eq_true (Result.ok_injective h)
      cases vt <;> cases ty
      all_goals first
        | rfl
        | (exfalso
           have e' := congrArg IScalar.val e
           simp [read_discriminant, BeamcCore.Opt.ssa.ValType.read_discriminant] at e')
    rw [hget, hveq]
  · simp at h

theorem fun_arity_types_ok_true {f : ssa.SsaFunction} {ins : ssa.SsaInstr}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.fun_arity_types_ok f ins = ok true) :
    FunArityTypesOk f ins := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.fun_arity_types_ok at h
  cases ins with
  | Prim dsts op args fl =>
    cases op with
    | IsFunctionArity =>
      cases fl with
      | none =>
        dsimp only at h
        split at h
        · rename_i hdlen
          have hd1 : dsts.val.length = 1 := by
            have : dsts.length = 1 := by simpa [alloc.vec.Vec.len] using congrArg UScalar.val hdlen
            simpa using this
          obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp hd1
          split at h
          · rename_i halen
            have ha2 : args.val.length = 2 := by
              have : args.length = 2 := by simpa [alloc.vec.Vec.len] using congrArg UScalar.val halen
              simpa using this
            obtain ⟨u0, u1, ha⟩ := List.length_eq_two.mp ha2
            bindv h as vi with hvi
            have rvi : vi = d := by
              obtain ⟨hlt', rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
              have e : dsts.val[(0#usize : Usize).val]? = some d := by simp [hd]
              rw [List.getElem?_eq_getElem hlt'] at e
              exact Option.some.inj e
            subst vi
            bindv h as b with hb
            cases b
            · simp at h
            · replace h := iteB_t rfl h
              bindv h as vi1 with hvi1
              have rvi1 : vi1 = u0 := by
                obtain ⟨hlt', rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi1
                have e : args.val[(0#usize : Usize).val]? = some u0 := by simp [ha]
                rw [List.getElem?_eq_getElem hlt'] at e
                exact Option.some.inj e
              subst vi1
              bindv h as b1 with hb1
              cases b1
              · simp at h
              · replace h := iteB_t rfl h
                bindv h as vi2 with hvi2
                have rvi2 : vi2 = u1 := by
                  obtain ⟨hlt', rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi2
                  have e : args.val[(1#usize : Usize).val]? = some u1 := by simp [ha]
                  rw [List.getElem?_eq_getElem hlt'] at e
                  exact Option.some.inj e
                subst vi2
                exact ⟨dsts, args, d, u0, u1, rfl, hd, ha, val_ty_is_true hb, val_ty_is_true hb1, val_ty_is_true h⟩
          · simp at h
        · simp at h
      | some _ => simp at h
    | _ => simp at h
  | _ => simp at h

/-- What a `Next` row of `srcTail` did, of its result as it is read (no barrier: rule 6's pairs are not consumed). -/

def TailNextK (f : ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt) (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w : U64)
    (ins : ssa.SsaInstr) (args : alloc.vec.Vec U32) (s3 : ssa_sym.ssa.InstrSym) (ar2 ar' : ssa_sym.sym.Arena)
    (ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w' : U64) : Prop :=
  (s3.kind = .Marker ∧ ar' = ar2 ∧ ps' = ps ∧ w' = w) ∨
  (s3.kind = .Pure ∧ funArityPrim ins = false ∧ ar' = ar2 ∧ w' = w ∧ ∃ vi i1, s3.defs.val = [(vi, i1)] ∧ i1.val ≠ NONE ∧
    envOf ps' = (envOf ps).set vi.val i1.val ∧ ps'.readable = ps.readable ∧
    (ps'.lits = ps.lits ∧ (ps'.decided, ps'.gc_epochs, ps'.lit_at, ps'.lits_ep, ps'.bars, ps'.next_bar, ps'.alive, ps'.lit_tuples) = (ps.decided, ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples))) ∨
  (s3.kind = .Pure ∧ funArityPrim ins = true ∧ w' = w ∧
    ∃ vi i0 i2 i3 i4, s3.defs.val = [(vi, i0)] ∧ args.val = [i2, i3] ∧ i2.val ≠ NONE ∧ i3.val ≠ NONE ∧
      BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar2 (.Op BeamcCore.CertCheck.certcheck_mach.OP_IS_FUN_ARITY i2 i3) = ok (i4, ar') ∧
      envOf ps' = (envOf ps).set vi.val i4.val ∧ ps'.readable = ps.readable ∧
      (ps'.lits = ps.lits ∧ (ps'.decided, ps'.gc_epochs, ps'.lit_at, ps'.lits_ep, ps'.bars, ps'.next_bar, ps'.alive, ps'.lit_tuples) = (ps.decided, ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples)) ∧
      FunArityTypesOk f ins) ∨
  (s3.kind = .Fallible ∧ ∃ vi i1 d ps1, s3.defs.val = [(vi, i1)] ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = ok (some d, ps1) ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar2 ps1 px d s3.fails false w = ok (true, ar', w') ∧ ar'.overflow = false ∧
    envOf ps' = (envOf ps).set vi.val i1.val ∧ ps'.readable = ps.readable ∧
    (ps'.lits = ps.lits ∧ (ps'.gc_epochs, ps'.lit_at, ps'.lits_ep, ps'.bars, ps'.next_bar, ps'.alive, ps'.lit_tuples) = (ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples)) ∧
    ps'.decided.val = ps.decided.val ++ [(s3.fails, false)])

/-- What a `Next` row of `srcTail` did (no barrier: rule 6's pairs are not
consumed): a raising `Add` / `Sub` that pairs none did what a fallible row does; an unpaired
`IsFunctionArity` primitive interns `OP_IS_FUN_ARITY`. -/
def TailNext (f : ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt) (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w : U64)
    (ins : ssa.SsaInstr) (args : alloc.vec.Vec U32) (s3 : ssa_sym.ssa.InstrSym) (ar2 ar' : ssa_sym.sym.Arena)
    (ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w' : U64) : Prop :=
  (s3.kind = .Marker ∧ ar' = ar2 ∧ ps' = ps ∧ w' = w) ∨
  (s3.kind = .Pure ∧ funArityPrim ins = false ∧ ar' = ar2 ∧ w' = w ∧ ∃ vi i1, s3.defs.val = [(vi, i1)] ∧ i1.val ≠ NONE ∧
    envOf ps' = (envOf ps).set vi.val i1.val ∧ ps'.readable = ps.readable ∧
    (ps'.lits = ps.lits ∧ (ps'.decided, ps'.gc_epochs, ps'.lit_at, ps'.lits_ep, ps'.bars, ps'.next_bar, ps'.alive, ps'.lit_tuples) = (ps.decided, ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples))) ∨
  ((s3.kind = .Pure ∨ s3.kind = .Effect) ∧ funArityPrim ins = true ∧ w' = w ∧
    ∃ vi i0 i2 i3 i4, s3.defs.val = [(vi, i0)] ∧ args.val = [i2, i3] ∧ i2.val ≠ NONE ∧ i3.val ≠ NONE ∧
      BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar2 (.Op BeamcCore.CertCheck.certcheck_mach.OP_IS_FUN_ARITY i2 i3) = ok (i4, ar') ∧
      envOf ps' = (envOf ps).set vi.val i4.val ∧ ps'.readable = ps.readable ∧
      (ps'.lits = ps.lits ∧ (ps'.decided, ps'.gc_epochs, ps'.lit_at, ps'.lits_ep, ps'.bars, ps'.next_bar, ps'.alive, ps'.lit_tuples) = (ps.decided, ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples)) ∧
      FunArityTypesOk f ins) ∨
  ((s3.kind = .Fallible ∨ (s3.kind = .Raising ∧ addSub ins = true)) ∧ ∃ vi i1 d ps1, s3.defs.val = [(vi, i1)] ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = ok (some d, ps1) ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar2 ps1 px d s3.fails false w = ok (true, ar', w') ∧ ar'.overflow = false ∧
    envOf ps' = (envOf ps).set vi.val i1.val ∧ ps'.readable = ps.readable ∧
    (ps'.lits = ps.lits ∧ (ps'.gc_epochs, ps'.lit_at, ps'.lits_ep, ps'.bars, ps'.next_bar, ps'.alive, ps'.lit_tuples) = (ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples)) ∧
    ps'.decided.val = ps.decided.val ++ [(s3.fails, false)])

theorem tailNext_of {f : ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {w w' : U64} {ins : ssa.SsaInstr} {args : alloc.vec.Vec U32} {s0 s3 : ssa_sym.ssa.InstrSym} {ar2 ar' : ssa_sym.sym.Arena}
    (es : ReadAs ins s0 s3) (h : TailNextK f px ps w ins args s3 ar2 ar' ps' w') : TailNext f px ps w ins args s0 ar2 ar' ps' w' := by
  obtain ⟨k0, d0, f0, x0⟩ := s0
  obtain ⟨k3, d3, f3, x3⟩ := s3
  rcases h with ⟨hk, h⟩ | ⟨hk, hfa, h⟩ | ⟨hk, hfa, h⟩ | ⟨hk, h⟩
  · exact .inl ⟨es.same hk (by simp) (by simp) (by simp), h⟩
  · have hk' : k0 = .Pure := by
      rcases es.2.2.2 with e | ⟨-, -, e | e⟩ | ⟨-, hfa', -⟩
      · dsimp only at e hk; exact e.symm.trans hk
      · exact absurd (hk.symm.trans e) (by simp)
      · exact absurd (hk.symm.trans e) (by simp)
      · exact absurd (hfa.symm.trans hfa') (by decide)
    obtain ⟨rfl, rfl, rfl⟩ : d3 = d0 ∧ f3 = f0 ∧ x3 = x0 := ⟨es.1, es.2.1, es.2.2.1⟩
    exact .inr (.inl ⟨hk', hfa, h⟩)
  · have hk' : k0 = .Pure ∨ k0 = .Effect := by
      rcases es.2.2.2 with e | ⟨-, -, e | e⟩ | ⟨heff, -, -⟩
      · dsimp only at e hk; exact .inl (e.symm.trans hk)
      · exact absurd (hk.symm.trans e) (by simp)
      · exact absurd (hk.symm.trans e) (by simp)
      · exact .inr heff
    obtain ⟨rfl, rfl, rfl⟩ : d3 = d0 ∧ f3 = f0 ∧ x3 = x0 := ⟨es.1, es.2.1, es.2.2.1⟩
    exact .inr (.inr (.inl ⟨hk', hfa, h⟩))
  · have hk' := es.fallible hk
    obtain ⟨rfl, rfl, rfl⟩ : d3 = d0 ∧ f3 = f0 ∧ x3 = x0 := ⟨es.1, es.2.1, es.2.2.1⟩
    exact .inr (.inr (.inr ⟨hk', h⟩))

theorem len_one {α} {v : alloc.vec.Vec α} (h : ¬ (alloc.vec.Vec.len v != 1#usize) = true) :
    ∃ x, v.val = [x] := by
  have : v.val.length = 1 := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h
    have := congrArg (·.val) h
    simpa [alloc.vec.Vec.len] using this
  match hv : v.val, this with
  | [x], _ => exact ⟨x, rfl⟩

theorem len_two {α} {v : alloc.vec.Vec α} (h : ¬ (alloc.vec.Vec.len v != 2#usize) = true) :
    ∃ x y, v.val = [x, y] := by
  have : v.val.length = 2 := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h
    have := congrArg (·.val) h
    simpa [alloc.vec.Vec.len] using this
  match hv : v.val, this with
  | [x, y], _ => exact ⟨x, y, rfl⟩

theorem idx0 {α} {v : alloc.vec.Vec α} {x y : α} (hv : v.val = [x])
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v 0#usize = ok y) : y = x := by
  obtain ⟨hi, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h
  have e : v.val[(0#usize : Usize).val]? = some x := by simp [hv]
  rw [List.getElem?_eq_getElem hi] at e
  exact Option.some.inj e

/-- `bs_start_bo_row` never returns `RowOut.Left` when `takes = false`. -/
theorem bs_start_bo_row_not_left {ar ar' : ssa_sym.sym.Arena}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (ssa.ValId × U32)} {res : Slice U32} {handler t : U32} {a : alloc.vec.Vec U32}
    {work w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.bs_start_bo_row ar ps px defs res handler false work =
      ok (.Left t a, ar', ps', w')) : False := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.bs_start_bo_row at h
  dsimp only at h
  by_cases hlen : (res.len != 1#usize) = true
  · rw [if_pos hlen] at h
    exact absurd (Result.ok_injective h) (by simp)
  · rw [if_neg hlen] at h
    obtain ⟨i1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨atom_true, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨failed, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if ar2.overflow = true then _ else _) = _ at h
    split at h
    · exact absurd (Result.ok_injective h) (by simp)
    · obtain ⟨⟨o, ps1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases o with
      | none => exact absurd (Result.ok_injective h) (by simp)
      | some x =>
        obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨⟨j, ar3, w1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if ar3.overflow = true then _ else _) = _ at h
          split at h
          · exact absurd (Result.ok_injective h) (by simp)
          · split at h
            · simp only [Bool.false_eq_true, ↓reduceIte] at h
              exact absurd (Result.ok_injective h) (by simp)
            · exact absurd (Result.ok_injective h) (by simp)
        · exact absurd (Result.ok_injective h) (by simp)

/-- `bs_start_bo_row` leaves `next_pair` unchanged. -/
theorem bs_start_bo_row_next_pair {ar ar' : ssa_sym.sym.Arena}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (ssa.ValId × U32)} {res : Slice U32} {handler : U32} {takes : Bool}
    {out : BeamcCore.CertCheck.certcheck_mach.path_check.RowOut} {work w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.bs_start_bo_row ar ps px defs res handler takes work =
      ok (out, ar', ps', w')) : ps'.next_pair = ps.next_pair := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.bs_start_bo_row at h
  dsimp only at h
  by_cases hlen : (res.len != 1#usize) = true
  · rw [if_pos hlen] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [e.2.2.1]
  · rw [if_neg hlen] at h
    obtain ⟨i1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨atom_true, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨failed, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if ar2.overflow = true then _ else _) = _ at h
    split at h
    · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [e.2.2.1]
    · obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨n1, hp1⟩ := next_dec_shape hnd
      have e1 : ps1.next_pair = ps.next_pair := by rw [hp1]
      cases o with
      | none => have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1, e1]
      | some x =>
        obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨⟨j, ar3, w1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if ar3.overflow = true then _ else _) = _ at h
          split at h
          · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1, e1]
          · split at h
            · split at h
              · obtain ⟨ps2, hcl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
                have h2 : ps2.next_pair = ps1.next_pair := by
                  unfold BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs
                    BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop at hcl
                  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => x.1.next_pair = ps1.next_pair)
                    (fun y => y.next_pair = ps1.next_pair) (fun x x' hx hs => ?_) (fun x y hx hs => ?_) _ _ rfl hcl
                  · rcases x with ⟨p1, d1⟩
                    change BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop.body defs p1 d1 = ok _ at hs
                    unfold BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop.body at hs
                    by_cases hlt : d1 < defs.len
                    · replace hs := iteP_t hlt hs
                      obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                      obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                      obtain ⟨⟨_, _⟩, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                      obtain ⟨⟨_, _⟩, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                      obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                      cases Result.ok_injective hs; exact hx
                    · replace hs := iteP_f hlt hs; cases Result.ok_injective hs
                  · rcases x with ⟨p1, d1⟩
                    change BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop.body defs p1 d1 = ok _ at hs
                    unfold BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop.body at hs
                    by_cases hlt : d1 < defs.len
                    · replace hs := iteP_t hlt hs
                      obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                      obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                      obtain ⟨⟨_, _⟩, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                      obtain ⟨⟨_, _⟩, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                      obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                      cases Result.ok_injective hs
                    · replace hs := iteP_f hlt hs; cases Result.ok_injective hs; exact hx
                rw [← e.2.2.1, h2, e1]
              · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1, e1]
            · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1, e1]
        · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1, e1]

/-- `prim_bo_row` never returns `RowOut.Left` when `takes = false`. -/
theorem prim_bo_row_not_left {ar ar' : ssa_sym.sym.Arena}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (ssa.ValId × U32)} {res : Slice U32} {handler t : U32} {a : alloc.vec.Vec U32}
    {work w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row ar ps px defs res handler false work =
      ok (.Left t a, ar', ps', w')) : False := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row at h
  obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · exact absurd (Result.ok_injective h) (by simp)
  · obtain ⟨⟨zero, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨raised, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if ar2.overflow = true then _ else _) = _ at h
    split at h
    · exact absurd (Result.ok_injective h) (by simp)
    · obtain ⟨⟨o, ps1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases o with
      | none => exact absurd (Result.ok_injective h) (by simp)
      | some x =>
        obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨⟨j, ar3, w1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if ar3.overflow = true then _ else _) = _ at h
          split at h
          · exact absurd (Result.ok_injective h) (by simp)
          · split at h
            · simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨ps2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              exact absurd (Result.ok_injective h) (by simp)
            · exact absurd (Result.ok_injective h) (by simp)
        · exact absurd (Result.ok_injective h) (by simp)

/-- `prim_bo_row` leaves `next_pair` unchanged. -/
theorem prim_bo_row_next_pair {ar ar' : ssa_sym.sym.Arena}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (ssa.ValId × U32)} {res : Slice U32} {handler : U32} {takes : Bool}
    {out : BeamcCore.CertCheck.certcheck_mach.path_check.RowOut} {work w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row ar ps px defs res handler takes work =
      ok (out, ar', ps', w')) : ps'.next_pair = ps.next_pair := by
  have hloop : ∀ (p0 p1 : BeamcCore.CertCheck.certcheck_mach.path_check.P) (d0 : Usize),
      BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row_loop p0 defs res d0 = ok p1 →
      p1.next_pair = p0.next_pair := by
    intro p0 p1 d0 hl
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x : BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize => x.1.next_pair = p0.next_pair)
      (fun y : BeamcCore.CertCheck.certcheck_mach.path_check.P => y.next_pair = p0.next_pair)
      ?_ ?_ (p0, d0) p1 rfl hl
    · rintro ⟨p, d⟩ x' inv step
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row_loop.body at step
      dsimp only at step inv
      split at step
      · obtain ⟨i1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨vi, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i3, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, back⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        rw [← e]
        exact inv
      · cases Result.ok_injective step
    · rintro ⟨p, d⟩ y inv step
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row_loop.body at step
      dsimp only at step inv
      split at step
      · obtain ⟨i1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨vi, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i3, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, back⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · cases ControlFlow.done.inj (Result.ok_injective step)
        exact inv
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row at h
  obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [e.2.2.1]
  · obtain ⟨⟨zero, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨raised, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if ar2.overflow = true then _ else _) = _ at h
    split at h
    · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [e.2.2.1]
    · obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨n1, hp1⟩ := next_dec_shape hnd
      have e1 : ps1.next_pair = ps.next_pair := by rw [hp1]
      cases o with
      | none => have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1, e1]
      | some x =>
        obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨⟨j, ar3, w1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if ar3.overflow = true then _ else _) = _ at h
          split at h
          · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1, e1]
          · split at h
            · split at h
              · obtain ⟨s, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                split at h
                · obtain ⟨ps2, hcl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                  have hclr : ps2.next_pair = ps1.next_pair := by
                    unfold BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs
                      BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop at hcl
                    refine BeamcProofs.Opt.Escape.loop_success _
                      (fun x : BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize => x.1.next_pair = ps1.next_pair)
                      (fun y : BeamcCore.CertCheck.certcheck_mach.path_check.P => y.next_pair = ps1.next_pair)
                      ?_ ?_ (ps1, 0#usize) ps2 rfl hcl
                    · rintro ⟨p, d⟩ x' inv step
                      unfold BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop.body at step
                      dsimp only at step inv
                      split at step
                      · obtain ⟨⟨vi, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                        obtain ⟨u, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                        obtain ⟨⟨_, back⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                        obtain ⟨⟨v, v1⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                        obtain ⟨d1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                        cases ControlFlow.cont.inj (Result.ok_injective step)
                        exact inv
                      · cases Result.ok_injective step
                    · rintro ⟨p, d⟩ y inv step
                      unfold BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop.body at step
                      dsimp only at step inv
                      split at step
                      · obtain ⟨⟨vi, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                        obtain ⟨u, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                        obtain ⟨⟨_, back⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                        obtain ⟨⟨v, v1⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                        obtain ⟨d1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                        cases Result.ok_injective step
                      · cases ControlFlow.done.inj (Result.ok_injective step)
                        exact inv
                  have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
                  rw [← e.2.2.1, hclr, e1]
                · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
                  rw [← e.2.2.1, e1]
              · obtain ⟨ps2, hlp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
                rw [← e.2.2.1, hloop ps1 ps2 0#usize hlp, e1]
            · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1, e1]
        · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1, e1]

theorem idx0_of_pair {α} {v : alloc.vec.Vec α} {x0 x1 y : α} (hv : v.val = [x0, x1])
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v 0#usize = ok y) : y = x0 := by
  obtain ⟨hi, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h
  have e : v.val[(0#usize : Usize).val]? = some x0 := by simp [hv]
  rw [List.getElem?_eq_getElem hi] at e
  exact Option.some.inj e

theorem idx1_of_pair {α} {v : alloc.vec.Vec α} {x0 x1 y : α} (hv : v.val = [x0, x1])
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v 1#usize = ok y) : y = x1 := by
  obtain ⟨hi, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h
  have e : v.val[(1#usize : Usize).val]? = some x1 := by simp [hv]
  rw [List.getElem?_eq_getElem hi] at e
  exact Option.some.inj e

theorem srcTail_next {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args false w = ok (.Next, ar', ps', w'))
    (noPair : ps'.next_pair = ps.next_pair) :
    BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated f ins = ok false ∧ ∃ s3 ar2,
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧ ar2.overflow = false ∧
      TailNext f px ps w ins args s3 ar2 ar' ps' w' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTail at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s0, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  kindv h as s0, s3 with es
  refine ⟨by rw [hb2, hb2f], s0, ar2, hq, hov, tailNext_of es ?_⟩
  split at h
  · -- Pure
    rename_i hk
    replace h := iteB_f (c := false) rfl h
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    obtain ⟨⟨vi0, i0⟩, hv⟩ := len_one (v := s3.defs) (by rw [hlen]; decide)
    bindv h as b3 with hb3
    rw [is_fun_arity_prim_eq] at hb3
    have hb3' : b3 = funArityPrim ins := (Result.ok_injective hb3).symm
    subst hb3'
    cases hfa : funArityPrim ins
    · replace h := iteB_f hfa h
      bindv h as ⟨vi, i1⟩ with hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (idx0 hv hx)
      bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
      bindv h as i2 with hi2
      bindv h as ⟨z, back⟩ with hm
      obtain ⟨rfl, rfl, rfl⟩ := ok_next h
      exact Or.inr (Or.inl ⟨hk, hfa, rfl, rfl, _, _, hv, fun e => hne (by
        apply UScalar.eq_of_val_eq; rw [e, none_val]),
        envOf_index_mut _ hi2 hm, rfl, rfl, rfl⟩)
    · replace h := iteB_t hfa h
      bindv h as b4 with hft
      cases b4
      · exact absurd (iteB_f rfl h) bad_ne
      replace h := iteB_t rfl h
      bad_if (alloc.vec.Vec.len args != 2#usize) as hal in h
      obtain ⟨a0, a1, ha⟩ := len_two (v := args) (by rw [hal]; decide)
      bindv h as i2 with hi2a
      have r2 : i2 = a0 := idx0_of_pair ha hi2a
      subst i2
      bad_ifp a0 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hn0 in h
      bindv h as i3 with hi3a
      have r3 : i3 = a1 := idx1_of_pair ha hi3a
      subst i3
      bad_ifp a1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hn1 in h
      bindv h as ⟨i4, ar3⟩ with hin
      bindv h as ⟨vi, j0⟩ with hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (idx0 hv hx)
      bindv h as i5 with hi5
      bindv h as ⟨z, back⟩ with hm
      obtain ⟨rfl, rfl, rfl⟩ := ok_next h
      exact Or.inr (Or.inr (Or.inl ⟨hk, hfa, rfl, vi, _, a0, a1, i4, hv, ha,
        fun e => hn0 (UScalar.eq_of_val_eq (by rw [e, none_val])),
        fun e => hn1 (UScalar.eq_of_val_eq (by rw [e, none_val])),
        hin, envOf_index_mut _ hi5 hm, rfl, ⟨rfl, rfl⟩, fun_arity_types_ok_true hft⟩))
  · -- Fallible
    rename_i hk
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    obtain ⟨⟨vi0, i0⟩, hv⟩ := len_one (v := s3.defs) (by rw [hlen]; decide)
    bad_ifp s3.fails = BeamcCore.CertCheck.ssa_sym.sym.NONE as hfn in h
    bindv h as ⟨o, ps1⟩ with hnd
    rcases o with _ | d
    · exact absurd h bad_ne
    bindv h as ⟨just, ar3, w1⟩ with hj
    bad_if ar3.overflow as hov3 in h
    cases just
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as dv with hdv
    replace h := iteB_f (c := false) rfl h
    bindv h as ⟨vi, i1⟩ with hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (idx0 hv hx)
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    obtain ⟨rfl, rfl, rfl⟩ := ok_next h
    obtain ⟨e1, e2, -⟩ := next_dec_keeps hnd
    refine Or.inr (Or.inr (Or.inr ⟨hk, _, _, d, ps1, hv, hnd, hj, hov3, ?_, e2, ?_⟩))
    · change envOf { ps1 with env := back i1 } = _
      rw [envOf_index_mut _ hi2 hm]
      simp [envOf, e1]
    · obtain ⟨n, rfl⟩ := next_dec_shape hnd
      exact ⟨⟨rfl, rfl⟩, BeamcProofs.Ssa.push_ok _ _ _ hdv⟩
  · -- Raising
    bindv h as bt0 with hbt0
    cases bt0
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as handler with hh
    bindv h as b3 with hb3
    bad_if b3 as hb3f in h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h bad_ne
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h bad_ne
    bindv h as b4bo with hb4bo
    cases b4bo
    case true =>
      replace h := iteB_t rfl h
      have h1 := pair_barrier_next hp
      have h2 := congrArg (·.val) (prim_bo_row_next_pair h)
      have h3 := congrArg (·.val) noPair
      omega
    replace h := iteB_f rfl h
    bindv h as b5bo with hb5bo
    cases b5bo
    case true =>
      replace h := iteB_t rfl h
      have h1 := pair_barrier_next hp
      have h2 := congrArg (·.val) (bs_start_bo_row_next_pair h)
      have h3 := congrArg (·.val) noPair
      omega
    replace h := iteB_f rfl h
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as ⟨ex, ar4, ps2', w2⟩ with hex
    by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
    · replace h := iteP_t hraised h
      bindv h as ps3c with hcl
      exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteP_f hraised h
    bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in h
    bindv h as ps2 with hl
    obtain ⟨-, rfl, -⟩ := ok_next h
    have h3v := congrArg (·.val) (exc_decide_pair hex)
    try simp only at h3v
    have h2 := loop_keeps_pair (β := BeamcCore.CertCheck.certcheck_mach.path_check.P) _ (fun st rr hs => by
      rcases st with ⟨p1, d1⟩
      change BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop0.body s3.defs r p1 d1 = ok rr at hs
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop0.body at hs
      by_cases hlt : d1 < alloc.vec.Vec.len s3.defs
      · replace hs := iteP_t hlt hs
        bindv hs as a with ha
        bindv hs as ⟨b, c⟩ with hbb
        bindv hs as i2 with hi2
        bindv hs as ⟨z, back⟩ with hm
        bindv hs as d1 with hd1
        cases Result.ok_injective hs
        rfl
      · replace hs := iteP_f hlt hs
        cases Result.ok_injective hs
        rfl) _ _ hl
    have h2v := congrArg (·.val) h2
    try simp only at h2v
    have h1 := pair_barrier_next hp
    have := congrArg (·.val) noPair
    try simp only at this
    omega
  · -- Effect
    bindv h as bt0 with hbt0
    cases bt0
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as handler with hh
    bindv h as b3 with hb3
    bad_if b3 as hb3f in h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h bad_ne
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h bad_ne
    bindv h as b4bo with hb4bo
    cases b4bo
    case true =>
      replace h := iteB_t rfl h
      have h1 := pair_barrier_next hp
      have h2 := congrArg (·.val) (prim_bo_row_next_pair h)
      have h3 := congrArg (·.val) noPair
      omega
    replace h := iteB_f rfl h
    bindv h as b5bo with hb5bo
    cases b5bo
    case true =>
      replace h := iteB_t rfl h
      have h1 := pair_barrier_next hp
      have h2 := congrArg (·.val) (bs_start_bo_row_next_pair h)
      have h3 := congrArg (·.val) noPair
      omega
    replace h := iteB_f rfl h
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as ⟨ex, ar4, ps2', w2⟩ with hex
    by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
    · replace h := iteP_t hraised h
      bindv h as ps3c with hcl
      exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteP_f hraised h
    bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in h
    bindv h as ps2 with hl
    obtain ⟨-, rfl, -⟩ := ok_next h
    have h3v := congrArg (·.val) (exc_decide_pair hex)
    try simp only at h3v
    have h2 := loop_keeps_pair (β := BeamcCore.CertCheck.certcheck_mach.path_check.P) _ (fun st rr hs => by
      rcases st with ⟨p1, d1⟩
      change BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop1.body s3.defs r p1 d1 = ok rr at hs
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop1.body at hs
      by_cases hlt : d1 < alloc.vec.Vec.len s3.defs
      · replace hs := iteP_t hlt hs
        bindv hs as a with ha
        bindv hs as ⟨b, c⟩ with hbb
        bindv hs as i2 with hi2
        bindv hs as ⟨z, back⟩ with hm
        bindv hs as d1 with hd1
        cases Result.ok_injective hs
        rfl
      · replace hs := iteP_f hlt hs
        cases Result.ok_injective hs
        rfl) _ _ hl
    have h2v := congrArg (·.val) h2
    try simp only at h2v
    have h1 := pair_barrier_next hp
    have := congrArg (·.val) noPair
    try simp only at this
    omega
  · -- Marker
    rename_i hk
    replace h := iteB_f (c := false) rfl h
    obtain ⟨rfl, rfl, rfl⟩ := ok_next h
    exact Or.inl ⟨hk, rfl, rfl, rfl⟩
  · exact absurd h bad_ne

/-- What a taken failure row did, of its result as it is read: a fallible row whose decision says it fails, leaving to its
failure block `t`. -/
def TakenOutK (px : BeamcCore.Opt.certfmt.PathExt) (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w : U64)
    (s3 : ssa_sym.ssa.InstrSym) (ar2 ar' : ssa_sym.sym.Arena) (ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w' : U64) (t : U32) : Prop :=
  s3.kind = .Fallible ∧ ∃ vi i1 d ps1, s3.defs.val = [(vi, i1)] ∧ BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = ok (some d, ps1) ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar2 ps1 px d s3.fails true w = ok (true, ar', w') ∧ ar'.overflow = false ∧
    s3.exit = some t ∧ ∃ dv, alloc.vec.Vec.push ps1.decided (s3.fails, true) = ok dv ∧
      ps' = { ps1 with decided := dv }

/-- What a taken failure row did: a fallible row whose decision says it fails, leaving to its
failure block `t`. -/
def TakenOut (px : BeamcCore.Opt.certfmt.PathExt) (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w : U64)
    (ins : ssa.SsaInstr) (s3 : ssa_sym.ssa.InstrSym) (ar2 ar' : ssa_sym.sym.Arena) (ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w' : U64) (t : U32) : Prop :=
  (s3.kind = .Fallible ∨ (s3.kind = .Raising ∧ addSub ins = true)) ∧ ∃ vi i1 d ps1, s3.defs.val = [(vi, i1)] ∧ BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = ok (some d, ps1) ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar2 ps1 px d s3.fails true w = ok (true, ar', w') ∧ ar'.overflow = false ∧
    s3.exit = some t ∧ ∃ dv, alloc.vec.Vec.push ps1.decided (s3.fails, true) = ok dv ∧
      ps' = { ps1 with decided := dv }

theorem srcw_index_mut_ok {α} {v : alloc.vec.Vec α} {i : Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p) :
    i.val < v.val.length ∧ ∀ y, (p.2 y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x, hx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hx' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
    rw [alloc.vec.Vec.index_slice_index]; exact hx
  obtain ⟨hi, _⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx'
  refine ⟨hi, fun y => ?_⟩
  rw [← Result.ok_injective h]
  simp

/-- U1's raised path clears the call's defs (`src_row`'s clearing loop): the walk state differs
only in `env` / `readable`, a lane keeps its symbol or loses it (`NONE`), and a lane still
readable kept both its symbol and its readability. -/
def Cleared (ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  (∃ env rd, ps' = { ps with env := env, readable := rd }) ∧
  (∀ (w i : Nat), (envOf ps')[w]? = some i → i ≠ NONE → (envOf ps)[w]? = some i) ∧
  (∀ (w : Nat), ps'.readable.val[w]? = some true →
    ps.readable.val[w]? = some true ∧ (envOf ps')[w]? = (envOf ps)[w]?)

theorem Cleared.refl (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Cleared ps ps :=
  ⟨⟨ps.env, ps.readable, rfl⟩, fun _ _ h _ => h, fun _ h => ⟨h, rfl⟩⟩

theorem Cleared.trans {a b c : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    (h1 : Cleared a b) (h2 : Cleared b c) : Cleared a c := by
  obtain ⟨⟨e1, r1, rfl⟩, h1i, h1r⟩ := h1
  obtain ⟨⟨e2, r2, rfl⟩, h2i, h2r⟩ := h2
  refine ⟨⟨e2, r2, rfl⟩, fun w i h hi => h1i w i (h2i w i h hi) hi, fun w h => ?_⟩
  obtain ⟨hb, he⟩ := h2r w h
  obtain ⟨ha, he'⟩ := h1r w hb
  exact ⟨ha, he.trans he'⟩

theorem envDenote_cleared {ar : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote ar E f entry ps regs pos) (c : Cleared ps ps') :
    EnvDenote ar E f entry ps' regs pos := by
  obtain ⟨a, b, c', d, e⟩ := env
  obtain ⟨-, ci, cr⟩ := c
  refine ⟨fun v i h hi => a v i (ci v.val i h hi) hi, fun v h r => ?_, c',
    fun v i h hi => d v i (ci v.val i h hi) hi, fun v i h hi => e v i (ci v.val i h hi) hi⟩
  obtain ⟨r0, he⟩ := cr v.val r
  exact b v (he.symm.trans h) r0

/-- One step of the clearing loop: lane `u` loses its symbol, and its readability when it has one. -/
theorem cleared_set {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {u : Nat}
    {env' : alloc.vec.Vec U32} {rd : alloc.vec.Vec Bool}
    (he : env'.val = ps.env.val.set u BeamcCore.CertCheck.ssa_sym.sym.NONE)
    (hr : rd.val = ps.readable.val.set u false ∨ (rd = ps.readable ∧ ps.readable.val.length ≤ u)) :
    Cleared ps { ps with env := env', readable := rd } := by
  refine ⟨⟨env', rd, rfl⟩, fun w i hw hi => ?_, fun w hw => ?_⟩
  · simp only [envOf] at hw ⊢
    rw [he] at hw
    by_cases hwu : u = w
    · subst hwu
      simp only [List.getElem?_map, List.getElem?_set] at hw
      split_ifs at hw <;> simp_all [none_val]
    · simpa [List.getElem?_map, List.getElem?_set, hwu] using hw
  · have hne : u ≠ w := by
      rintro rfl
      rcases hr with hr | ⟨rfl, hl⟩
      · simp only at hw
        rw [hr, List.getElem?_set] at hw
        split_ifs at hw <;> simp_all
      · simp only at hw
        rw [List.getElem?_eq_none hl] at hw
        cases hw
    have hrw : rd.val[w]? = ps.readable.val[w]? := by
      rcases hr with hr | ⟨rfl, -⟩
      · rw [hr, List.getElem?_set_ne hne]
      · rfl
    refine ⟨by simp only at hw; rw [← hrw]; exact hw, ?_⟩
    simp only [envOf, List.getElem?_map]
    rw [he, List.getElem?_set_ne hne]

theorem clear_body {v : Slice (ssa.ValId × U32)} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {d : Usize} {r : ControlFlow (BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize)
      BeamcCore.CertCheck.certcheck_mach.path_check.P}
    (hs : BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop.body v ps d = ok r) :
    (∀ st, r = .cont st → Cleared ps st.1) ∧ (∀ p, r = .done p → p = ps) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop.body at hs
  by_cases hlt : d < Slice.len v
  · replace hs := iteP_t hlt hs
    bindv hs as ⟨vi, x⟩ with hvi
    bindv hs as u with hu
    bindv hs as ⟨z, back⟩ with hm
    bindv hs as ⟨v1, v2⟩ with hif
    bindv hs as d1 with hd1
    cases Result.ok_injective hs
    refine ⟨fun st e => ?_, fun p e => by cases e⟩
    cases e
    obtain ⟨-, hset⟩ := srcw_index_mut_ok hm
    by_cases hr : u < alloc.vec.Vec.len ps.readable
    · replace hif := iteP_t hr hif
      bindv hif as ⟨z1, back1⟩ with hm1
      obtain ⟨-, hset1⟩ := srcw_index_mut_ok hm1
      have e1 := Result.ok_injective hif
      simp only [Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      exact cleared_set (hset _) (Or.inl (hset1 false))
    · replace hif := iteP_f hr hif
      have e1 := Result.ok_injective hif
      simp only [Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      refine cleared_set (hset _) (Or.inr ⟨rfl, ?_⟩)
      have : ¬ u.val < ps.readable.val.length := by simpa [alloc.vec.Vec.len] using hr
      omega
  · replace hs := iteP_f hlt hs
    cases Result.ok_injective hs
    exact ⟨fun st e => (by cases e), fun p e => by cases e; rfl⟩

/-- U1's raised path: `clear_defs` only forgets lanes. -/
theorem clear_defs_ok {v : Slice (ssa.ValId × U32)} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs ps v = ok ps') :
    Cleared ps ps' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs
    BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => Cleared ps x.1) (fun y => Cleared ps y)
    (fun x x' hx hs => ?_) (fun x y hx hs => ?_) _ _ (Cleared.refl ps) h
  · rcases x with ⟨p1, d1⟩
    change BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop.body v p1 d1 = ok _ at hs
    exact hx.trans ((clear_body hs).1 x' rfl)
  · rcases x with ⟨p1, d1⟩
    change BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop.body v p1 d1 = ok _ at hs
    rw [(clear_body hs).2 y rfl]
    exact hx

/-- U1: a BIF call with an exception edge `t` whose exception check decided it raised: the
row paired its barrier (rule 6), its result is a fresh word (`results_named`),
and `exc_decide` justified `SetCC(Eq, result, THE_NON_VALUE)`
true, leaving to `t` with no arguments. -/
def TakenExc (f : ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt)
    (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w : U64) (ins : ssa.SsaInstr)
    (s3 : ssa_sym.ssa.InstrSym) (ar2 ar' : ssa_sym.sym.Arena) (ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P)
    (w' : U64) (t : U32) : Prop :=
  (s3.kind = .Raising ∨ s3.kind = .Effect) ∧ s3.exit = some t ∧ ∃ key r ar3 ps1 w1 ps2,
    BeamcCore.CertCheck.certcheck_mach.path_check.barrier_key ins = ok (some key) ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1) ∧
    ar3.overflow = false ∧ alloc.vec.Vec.len s3.defs = alloc.vec.Vec.len r ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar3 s3.defs.deref r.deref true = ok true ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar3 ps1 px r.deref t true w1 =
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED, ar', ps2, w') ∧ Cleared ps2 ps'

/-- A raised `CallBif` consumes one barrier pair. -/
theorem takenExc_next {f : ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64} {ins : ssa.SsaInstr}
    {s3 : ssa_sym.ssa.InstrSym} {ar2 ar' : ssa_sym.sym.Arena} {t : U32}
    (h : TakenExc f px ps w ins s3 ar2 ar' ps' w' t) : ps'.next_pair.val = ps.next_pair.val + 1 := by
  obtain ⟨-, -, key, r, ar3, ps1, w1, ps2, -, hp, -, -, -, hex, ⟨⟨env, rd, rfl⟩, -⟩⟩ := h
  have h1 := pair_barrier_next hp
  have h2 := congrArg (·.val) (exc_decide_pair hex)
  simp only at h2 ⊢
  omega

theorem takenExc_pairs {f : ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64} {ins : ssa.SsaInstr}
    {s3 : ssa_sym.ssa.InstrSym} {ar2 ar' : ssa_sym.sym.Arena} {t : U32}
    (h : TakenExc f px ps w ins s3 ar2 ar' ps' w' t) (e : ps'.next_pair = ps.next_pair) : False := by
  have h1 := takenExc_next h
  rw [e] at h1
  omega

/-- `prim_bo_row` returning `RowOut.Left t a` implies `t = handler`, `a = Vec.new`, and `ar'.overflow = false`. -/
theorem prim_bo_row_left {ar ar' : ssa_sym.sym.Arena}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (ssa.ValId × U32)} {res : Slice U32} {handler t : U32} {a : alloc.vec.Vec U32}
    {work w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row ar ps px defs res handler true work =
      ok (.Left t a, ar', ps', w')) :
    t = handler ∧ a = alloc.vec.Vec.new Std.U32 ∧ ar'.overflow = false := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row at h
  obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · exact absurd (Result.ok_injective h) (by simp)
  · obtain ⟨⟨zero, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨raised, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if ar2.overflow = true then _ else _) = _ at h
    split at h
    · exact absurd (Result.ok_injective h) (by simp)
    · obtain ⟨⟨o, ps1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases o with
      | none => exact absurd (Result.ok_injective h) (by simp)
      | some x =>
        obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨⟨j, ar3, w1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if ar3.overflow = true then _ else _) = _ at h
          split at h
          · exact absurd (Result.ok_injective h) (by simp)
          · rename_i hov3
            split at h
            · simp only [↓reduceIte] at h
              obtain ⟨s, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              split at h
              · obtain ⟨ps2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                have e := Result.ok_injective h
                simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Left.injEq] at e
                obtain ⟨⟨rfl, rfl⟩, rfl, -, -⟩ := e
                exact ⟨rfl, rfl, by simpa using hov3⟩
              · exact absurd (Result.ok_injective h) (by simp)
            · exact absurd (Result.ok_injective h) (by simp)
        · exact absurd (Result.ok_injective h) (by simp)

/-- `is_prim_branch_only key.1 handler = ok true` implies `handler ≠ NONE`. -/
theorem is_prim_branch_only_ne_none {k handler : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.is_prim_branch_only k handler = ok true) :
    handler ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.is_prim_branch_only at h
  split at h
  · have := Result.ok_injective h; simpa using this
  · cases Result.ok_injective h

/-- `exit_block` returning a non-`NONE` handler implies `exit = some handler`. -/
theorem exit_block_eq_some {e : Option U32} {handler : U32}
    (hh : BeamcCore.CertCheck.certcheck_mach.path_check.exit_block e = ok handler)
    (hne : handler ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE) : e = some handler := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.exit_block at hh
  cases e with
  | none => exact absurd (Result.ok_injective hh).symm hne
  | some x => rw [Result.ok_injective hh]

/-- `bs_start_bo_row` returning `RowOut.Left t a` implies `t = handler`, `a = Vec.new`, and `ar'.overflow = false`. -/
theorem bs_start_bo_row_left {ar ar' : ssa_sym.sym.Arena}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (ssa.ValId × U32)} {res : Slice U32} {handler t : U32} {a : alloc.vec.Vec U32}
    {work w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.bs_start_bo_row ar ps px defs res handler true work =
      ok (.Left t a, ar', ps', w')) :
    t = handler ∧ a = alloc.vec.Vec.new Std.U32 ∧ ar'.overflow = false := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.bs_start_bo_row at h
  dsimp only at h
  by_cases hlen : (res.len != 1#usize) = true
  · rw [if_pos hlen] at h
    exact absurd (Result.ok_injective h) (by simp)
  · rw [if_neg hlen] at h
    obtain ⟨i1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨atom_true, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨failed, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if ar2.overflow = true then _ else _) = _ at h
    split at h
    · exact absurd (Result.ok_injective h) (by simp)
    · obtain ⟨⟨o, ps1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases o with
      | none => exact absurd (Result.ok_injective h) (by simp)
      | some x =>
        obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨⟨j, ar3, w1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if ar3.overflow = true then _ else _) = _ at h
          split at h
          · exact absurd (Result.ok_injective h) (by simp)
          · rename_i hov3
            split at h
            · simp only [↓reduceIte] at h
              obtain ⟨ps2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              have e := Result.ok_injective h
              simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Left.injEq] at e
              obtain ⟨⟨rfl, rfl⟩, rfl, -, -⟩ := e
              exact ⟨rfl, rfl, by simpa using hov3⟩
            · exact absurd (Result.ok_injective h) (by simp)
        · exact absurd (Result.ok_injective h) (by simp)

/-- `is_bs_start_branch_only key.1 handler = ok true` implies `handler ≠ NONE`. -/
theorem is_bs_start_branch_only_ne_none {k handler : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.is_bs_start_branch_only k handler = ok true) :
    handler ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.is_bs_start_branch_only at h
  split at h
  · have := Result.ok_injective h; simpa using this
  · cases Result.ok_injective h

/-- A taken failure row's branch-only outcome (`MapGetElements` miss or `BsStartMatch` false). -/
def TakenPrimBo (f : ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt)
    (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w : U64) (ins : ssa.SsaInstr)
    (s3 : ssa_sym.ssa.InstrSym) (ar2 ar' : ssa_sym.sym.Arena) (ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P)
    (w' : U64) (t : U32) : Prop :=
  (s3.kind = .Raising ∨ s3.kind = .Effect) ∧ s3.exit = some t ∧ ∃ key r ar3 ps1 w1,
    BeamcCore.CertCheck.certcheck_mach.path_check.barrier_key ins = ok (some key) ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1) ∧
    ar3.overflow = false ∧
    ((BeamcCore.CertCheck.certcheck_mach.path_check.is_prim_branch_only key.1 t = ok true ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row ar3 ps1 px s3.defs.deref r.deref t true w1 =
        ok (.Left t (alloc.vec.Vec.new Std.U32), ar', ps', w')) ∨
     (BeamcCore.CertCheck.certcheck_mach.path_check.is_bs_start_branch_only key.1 t = ok true ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.bs_start_bo_row ar3 ps1 px s3.defs.deref r.deref t true w1 =
        ok (.Left t (alloc.vec.Vec.new Std.U32), ar', ps', w')))

theorem takenRow_of {f : ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64} {ins : ssa.SsaInstr}
    {s0 s3 : ssa_sym.ssa.InstrSym} {ar2 ar' : ssa_sym.sym.Arena} {t : U32} {R : Prop} (es : ReadAs ins s0 s3)
    (h : (TakenOutK px ps w s3 ar2 ar' ps' w' t ∨ TakenExc f px ps w ins s3 ar2 ar' ps' w' t ∨
          TakenPrimBo f px ps w ins s3 ar2 ar' ps' w' t) ∧ R) :
    (TakenOut px ps w ins s0 ar2 ar' ps' w' t ∨ TakenExc f px ps w ins s0 ar2 ar' ps' w' t ∨
     TakenPrimBo f px ps w ins s0 ar2 ar' ps' w' t) ∧ R := by
  obtain ⟨k0, d0, f0, x0⟩ := s0
  obtain ⟨k3, d3, f3, x3⟩ := s3
  obtain ⟨⟨hk, h⟩ | ⟨hk, h⟩ | ⟨hk, h⟩, hR⟩ := h
  · have hk' := es.fallible hk
    obtain ⟨rfl, rfl, rfl⟩ : d3 = d0 ∧ f3 = f0 ∧ x3 = x0 := ⟨es.1, es.2.1, es.2.2.1⟩
    exact ⟨.inl ⟨hk', h⟩, hR⟩
  · have hk' := es.effect hk
    obtain ⟨rfl, rfl, rfl⟩ : d3 = d0 ∧ f3 = f0 ∧ x3 = x0 := ⟨es.1, es.2.1, es.2.2.1⟩
    exact ⟨.inr (.inl ⟨hk', h⟩), hR⟩
  · have hk' := es.effect hk
    obtain ⟨rfl, rfl, rfl⟩ : d3 = d0 ∧ f3 = f0 ∧ x3 = x0 := ⟨es.1, es.2.1, es.2.2.1⟩
    exact ⟨.inr (.inr ⟨hk', h⟩), hR⟩

theorem srcTail_taken {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64} {t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args true w = ok (.Left t a, ar', ps', w')) :
    BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated f ins = ok false ∧ ∃ s3 ar2,
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧ ar2.overflow = false ∧
      (TakenOut px ps w ins s3 ar2 ar' ps' w' t ∨ TakenExc f px ps w ins s3 ar2 ar' ps' w' t ∨
       TakenPrimBo f px ps w ins s3 ar2 ar' ps' w' t) ∧ a.val = [] := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTail at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s0, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  kindv h as s0, s3 with es
  refine ⟨by rw [hb2, hb2f], s0, ar2, hq, hov, takenRow_of es ?_⟩
  split at h
  · exact absurd (iteB_t (c := true) rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
  · rename_i hk
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    obtain ⟨⟨vi0, i0⟩, hv⟩ := len_one (v := s3.defs) (by rw [hlen]; decide)
    bad_ifp s3.fails = BeamcCore.CertCheck.ssa_sym.sym.NONE as hfn in h
    bindv h as ⟨o, ps1⟩ with hnd
    rcases o with _ | d
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as ⟨just, ar3, w1⟩ with hj
    bad_if ar3.overflow as hov3 in h
    cases just
    · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t rfl h
    bindv h as dv with hdv
    replace h := iteB_t (c := true) rfl h
    cases hx : s3.exit with
    | none => rw [hx] at h; exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    | some tt =>
      rw [hx] at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Left.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := e
      exact ⟨Or.inl ⟨hk, _, _, d, ps1, hv, hnd, hj, hov3, hx, _, hdv, rfl⟩, rfl⟩
  · rename_i hk
    bindv h as bt0 with hbt0
    cases bt0
    · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t rfl h
    bindv h as handler with hh
    bindv h as b3 with hb3
    bad_if b3 as hb3f in h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as b4bo with hb4bo
    cases b4bo
    case true =>
      replace h := iteB_t rfl h
      obtain ⟨rfl, rfl, -⟩ := prim_bo_row_left h
      have hx := exit_block_eq_some hh (is_prim_branch_only_ne_none hb4bo)
      exact ⟨.inr (.inr ⟨Or.inl hk, hx, key, r, ar3, ps1, w1, ho, hp, hov3, Or.inl ⟨hb4bo, h⟩⟩), rfl⟩
    replace h := iteB_f rfl h
    bindv h as b5bo with hb5bo
    cases b5bo
    case true =>
      replace h := iteB_t rfl h
      obtain ⟨rfl, rfl, -⟩ := bs_start_bo_row_left h
      have hx := exit_block_eq_some hh (is_bs_start_branch_only_ne_none hb5bo)
      exact ⟨.inr (.inr ⟨Or.inl hk, hx, key, r, ar3, ps1, w1, ho, hp, hov3, Or.inr ⟨hb5bo, h⟩⟩), rfl⟩
    replace h := iteB_f rfl h
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as b4 with hres
    cases b4
    · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t rfl h
    bindv h as ⟨ex, ar4, ps2, w2⟩ with hex
    by_cases hr : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
    · replace h := iteP_t hr h
      bindv h as ps3c with hcl
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Left.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := e
      subst hr
      have hx : s3.exit = some handler := by
        unfold BeamcCore.CertCheck.certcheck_mach.path_check.exit_block at hh
        cases hs : s3.exit with
        | none =>
          rw [hs] at hh
          cases Result.ok_injective hh
          unfold BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide at hex
          simp at hex
          all_goals
            have h0 := hex.1
            unfold BeamcCore.CertCheck.opt_verify.VALID
              BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED at h0
            revert h0; decide
        | some e => rw [hs] at hh; cases Result.ok_injective hh; rfl
      refine ⟨Or.inr (Or.inl ⟨Or.inl hk, hx, key, r, ar3, ps1, w1, ps2, ho, hp, hov3, ?_, hres, hex, clear_defs_ok hcl⟩), rfl⟩
      simpa using hlr
    · replace h := iteP_f hr h
      bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in h
      bindv h as ps3 with hl
      exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · rename_i hk
    bindv h as bt0 with hbt0
    cases bt0
    · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t rfl h
    bindv h as handler with hh
    bindv h as b3 with hb3
    bad_if b3 as hb3f in h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as b4bo with hb4bo
    cases b4bo
    case true =>
      replace h := iteB_t rfl h
      obtain ⟨rfl, rfl, -⟩ := prim_bo_row_left h
      have hx := exit_block_eq_some hh (is_prim_branch_only_ne_none hb4bo)
      exact ⟨.inr (.inr ⟨Or.inr hk, hx, key, r, ar3, ps1, w1, ho, hp, hov3, Or.inl ⟨hb4bo, h⟩⟩), rfl⟩
    replace h := iteB_f rfl h
    bindv h as b5bo with hb5bo
    cases b5bo
    case true =>
      replace h := iteB_t rfl h
      obtain ⟨rfl, rfl, -⟩ := bs_start_bo_row_left h
      have hx := exit_block_eq_some hh (is_bs_start_branch_only_ne_none hb5bo)
      exact ⟨.inr (.inr ⟨Or.inr hk, hx, key, r, ar3, ps1, w1, ho, hp, hov3, Or.inr ⟨hb5bo, h⟩⟩), rfl⟩
    replace h := iteB_f rfl h
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as b4 with hres
    cases b4
    · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t rfl h
    bindv h as ⟨ex, ar4, ps2, w2⟩ with hex
    by_cases hr : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
    · replace h := iteP_t hr h
      bindv h as ps3c with hcl
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Left.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := e
      subst hr
      have hx : s3.exit = some handler := by
        unfold BeamcCore.CertCheck.certcheck_mach.path_check.exit_block at hh
        cases hs : s3.exit with
        | none =>
          rw [hs] at hh
          cases Result.ok_injective hh
          unfold BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide at hex
          simp at hex
          all_goals
            have h0 := hex.1
            unfold BeamcCore.CertCheck.opt_verify.VALID
              BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED at h0
            revert h0; decide
        | some e => rw [hs] at hh; cases Result.ok_injective hh; rfl
      refine ⟨Or.inr (Or.inl ⟨Or.inr hk, hx, key, r, ar3, ps1, w1, ps2, ho, hp, hov3, ?_, hres, hex, clear_defs_ok hcl⟩), rfl⟩
      simpa using hlr
    · replace h := iteP_f hr h
      bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in h
      bindv h as ps3 with hl
      exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd (iteB_t (c := true) rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')

/-- What an accepted BRANCH-JOIN row did (`join_row … = ok (true, …)`): `syms` / `instr_sym` as a
source row, a pure row with one definition `vi ↦ i1`, bound in `env` (and unreadable); the literals
untouched; the old binding saved. -/
theorem join_row_true {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr} {saved saved' : alloc.vec.Vec (Usize × U32)}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_row ar f ps ins saved = ok (true, ar', ps', saved')) :
    ∃ uses args ar1 s3,
      BeamcCore.CertCheck.ssa.verify.instr_uses ins (alloc.vec.Vec.new _) = ok uses ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (args, ar1) ∧ ar1.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.has_none args.deref = ok false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar') ∧ ar'.overflow = false ∧
      ((s3.kind = .Marker ∧ ps' = ps ∧ saved' = saved) ∨
       (s3.kind = .Pure ∧ ∃ vi i1, s3.defs.val = [(vi, i1)] ∧ i1.val ≠ NONE ∧
        envOf ps' = (envOf ps).set vi.val i1.val ∧ ps'.lits = ps.lits ∧ (ps'.decided, ps'.gc_epochs, ps'.lit_at, ps'.lits_ep, ps'.bars, ps'.next_bar, ps'.alive, ps'.lit_tuples) = (ps.decided, ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples) ∧
        (∀ v : Nat, ps'.readable.val[v]? = some true → ps.readable.val[v]? = some true) ∧
        ps'.readable.val = ps.readable.val.set vi.val false ∧ vi.val < (envOf ps).length ∧
        ∃ (u : Usize) (old : U32), u.val = vi.val ∧ saved'.val = saved.val ++ [(u, old)])) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_row at h
  bindv h as uses with hu
  bindv h as ⟨args, ar1⟩ with hs
  bad_if ar1.overflow as hov1 in h
  bindv h as b1 with hb1
  bad_if b1 as hb1f in h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s3, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  split at h
  · rename_i hk
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    obtain ⟨⟨vi0, i0⟩, hv⟩ := len_one (v := s3.defs) (by rw [hlen]; decide)
    bindv h as ⟨vi, i1⟩ with hx
    obtain ⟨e1, e2⟩ := Prod.mk.inj (idx0 hv hx)
    subst e1 e2
    bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
    bindv h as u with hu2
    bad_ifp u >= alloc.vec.Vec.len ps.env as hue in h
    bad_ifp u >= alloc.vec.Vec.len ps.readable as hur in h
    bindv h as i4 with hi4
    bindv h as saved1 with hsv
    bindv h as ⟨z, back⟩ with hm
    bindv h as ⟨z1, back1⟩ with hm1
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, rfl⟩ := e
    have uv := cast_usize_val hu2
    have hrd : (back1 false).val = ps.readable.val.set vi.val false := by
      rw [alloc.vec.Vec.index_mut_slice_index] at hm1
      unfold alloc.vec.Vec.index_mut_usize at hm1
      obtain ⟨y, -, hm1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm1
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hm1)
      simp only [alloc.vec.Vec.set_val_eq, uv]
    refine ⟨uses, args, ar1, s3, hu, hs, hov1, by rw [hb1, hb1f], hq, hov, .inr ⟨hk, _, _, hv,
      fun e => hne (by apply UScalar.eq_of_val_eq; rw [e, none_val]), ?_, rfl, rfl, ?_, hrd, ?_,
      u, i4, uv, BeamcProofs.Ssa.push_ok _ _ _ hsv⟩⟩
    · have := envOf_index_mut (ps := ps) i1 hu2 hm
      simpa [envOf] using this
    · intro v hv'
      change (back1 false).val[v]? = some true at hv'
      rw [hrd] at hv'
      rw [← uv] at hv'
      by_cases e : u.val = v
      · subst e
        rw [List.getElem?_set_self'] at hv'
        cases hx : ps.readable.val[u.val]? <;> simp [hx] at hv'
      · rwa [List.getElem?_set_ne e] at hv'
    · have : ¬ (u ≥ alloc.vec.Vec.len ps.env) := hue
      simp [alloc.vec.Vec.len] at this
      have := uv
      simp [envOf]; omega
  case h_5 hk =>
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, rfl⟩ := e
    exact ⟨uses, args, ar1, s3, hu, hs, hov1, by rw [hb1, hb1f], hq, hov, .inl ⟨hk, rfl, rfl⟩⟩
  all_goals exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')

/-- A row `join_row` accepts passed `edge_into_handler`. -/
theorem join_row_edge {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr} {saved saved' : alloc.vec.Vec (Usize × U32)}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_row ar f ps ins saved = ok (true, ar', ps', saved')) :
    BeamcCore.CertCheck.certcheck_mach.path_check.edge_into_handler f ins = ok false := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_row at h
  bindv h as uses with hu
  bindv h as ⟨args, ar1⟩ with hs
  bad_if ar1.overflow as hov1 in h
  bindv h as b1 with hb1
  bad_if b1 as hb1f in h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  rw [hb2, hb2f]

/-! ## BRANCH-JOIN: `join_cond` (#1820) -/

/-- `join_cond`'s second loop (unbinding the join rows' values) leaves the literals. -/
theorem join_loop1_lits {saved : alloc.vec.Vec (Usize × U32)} :
    ∀ {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {j : Usize}, BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1 ps saved j = ok ps' →
      ps'.lits = ps.lits ∧ (ps'.decided, ps'.gc_epochs, ps'.lit_at, ps'.lits_ep, ps'.bars, ps'.next_bar, ps'.alive, ps'.lit_tuples) = (ps.decided, ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples) := by
  intro ps ps' j h
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize) => st.1.lits = ps.lits ∧ (st.1.decided, st.1.gc_epochs, st.1.lit_at, st.1.lits_ep, st.1.bars, st.1.next_bar, st.1.alive, st.1.lit_tuples) = (ps.decided, ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples))
    (fun (r : BeamcCore.CertCheck.certcheck_mach.path_check.P) => r.lits = ps.lits ∧ (r.decided, r.gc_epochs, r.lit_at, r.lits_ep, r.bars, r.next_bar, r.alive, r.lit_tuples) = (ps.decided, ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples)) ?_ ?_ _ _ ⟨rfl, rfl⟩ h
  · rintro ⟨p1, j1⟩ x' inv step
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1.body at step
    dsimp only at step
    split at step
    · bindv step as ⟨i1, z⟩ with hi1
      bindv step as ⟨z1, back⟩ with hm
      bindv step as j2 with hj2
      have st := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at st
      subst st
      exact inv
    · simp at step
  · rintro ⟨p1, j1⟩ r inv step
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1.body at step
    dsimp only at step
    split at step
    · bindv step as ⟨i1, z⟩ with hi1
      bindv step as ⟨z1, back⟩ with hm
      bindv step as j2 with hj2
      simp at step
    · have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      subst st
      exact inv

/-- One step of `join_cond`'s first loop: a join row, run only while every earlier row was
accepted. -/
theorem join_loop0_body {f : ssa.SsaFunction} {t : Usize} {ar : ssa_sym.sym.Arena} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {saved : alloc.vec.Vec (Usize × U32)} {ok1 : Bool} {k : Usize}
    {x : ControlFlow (ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × alloc.vec.Vec (Usize × U32) × Bool × Usize)
      (ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × alloc.vec.Vec (Usize × U32) × Bool)}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types t ar ps saved ok1 k = ok x) :
    (∃ ar2 ps2 saved2 ok2 k2, x = .cont (ar2, ps2, saved2, ok2, k2) ∧ ok1 = true ∧
      k2.val = k.val + 1 ∧ ∃ sb si, f.blocks.val[t.val]? = some sb ∧ sb.instrs.val[k.val]? = some si ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.join_row ar f ps si saved = ok (ok2, ar2, ps2, saved2)) ∨
    (x = .done (ar, ps, saved, ok1) ∧
      (ok1 = false ∨ ∃ sb, f.blocks.val[t.val]? = some sb ∧ sb.instrs.val.length ≤ k.val)) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop0.body at h
  bindv h as sb with hsb
  obtain ⟨ltb, esb⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have hsb' : f.blocks.val[t.val]? = some sb := by rw [esb]; exact List.getElem?_eq_getElem ltb
  dsimp only at h
  split at h
  · rename_i hlt
    cases hok : ok1
    · rw [hok] at h; exact .inr ⟨by simp at h; rw [← h], .inl rfl⟩
    · rw [hok] at h
      simp only [↓reduceIte] at h
      bindv h as si with hsi
      bindv h as ⟨ok2, ar2, ps2, saved2⟩ with hj
      bindv h as k1 with hk1
      obtain ⟨lti, esi⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsi
      refine .inl ⟨ar2, ps2, saved2, ok2, k1, (Result.ok_injective h).symm, rfl, ?_, sb, si, hsb',
        by rw [esi]; exact List.getElem?_eq_getElem lti, hj⟩
      have := UScalar.add_equiv k 1#usize
      rw [hk1] at this
      simp at this
      omega
  · rename_i hlt
    refine .inr ⟨(Result.ok_injective h).symm, .inr ⟨sb, hsb', ?_⟩⟩
    have : ¬ (k < alloc.vec.Vec.len sb.instrs) := hlt
    simp [alloc.vec.Vec.len] at this
    omega

/-- **`join_cond` returned a condition** (`c2 ≠ NONE`): every row of the true successor was a
join row (`join_cond_loop0 … = (ar1, ps1, saved, true)`), its terminator's operands were interned
(`syms`), and the second loop unbound the rows' values. -/
theorem join_cond_some {ar arJ : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ps psJ : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize}
    {edges : Slice (ssa.BlockId × alloc.vec.Vec U32)} {c2 : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_cond ar f ps b edges = ok (c2, arJ, psJ)) (hc : c2 ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE) :
    ∃ t ar1 ps1 saved uses ops,
      BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop0 ar f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
        f.blocks f.val_types ps t (alloc.vec.Vec.new (Usize × U32)) true 0#usize = ok (ar1, ps1, saved, true) ∧
      ar1.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar1 f ps1 uses = ok (ops, arJ) ∧ arJ.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1 ps1 saved 0#usize = ok psJ := by
  have bad : ∀ (z : ssa_sym.sym.Arena) (q : BeamcCore.CertCheck.certcheck_mach.path_check.P),
      (ok (BeamcCore.CertCheck.ssa_sym.sym.NONE, z, q) : Result (U32 × ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P)) =
        ok (c2, arJ, psJ) → False := by
    intro z q e
    simp only [Result.ok.injEq, Prod.mk.injEq] at e
    exact hc e.1.symm
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond at h
  bindv h as ⟨bi, v⟩ with h0
  bindv h as t with ht
  by_cases c1 : t >= alloc.vec.Vec.len f.blocks
  · exact (bad _ _ (iteP_t c1 h)).elim
  replace h := iteP_f c1 h
  by_cases c2' : t = b
  · exact (bad _ _ (iteP_t c2' h)).elim
  replace h := iteP_f c2' h
  bindv h as ⟨bi1, z⟩ with h1
  bindv h as i1 with hi1
  by_cases c3 : t = i1
  · exact (bad _ _ (iteP_t c3 h)).elim
  replace h := iteP_f c3 h
  bindv h as b1 with hb1
  cases hb1v : b1
  · exact (bad _ _ (iteB_f hb1v h)).elim
  replace h := iteB_t hb1v h
  bindv h as sb with hsb
  bindv h as b2 with hb2
  cases hb2v : b2
  · exact (bad _ _ (iteB_f hb2v h)).elim
  replace h := iteB_t hb2v h
  bindv h as b3 with hb3
  cases hb3v : b3
  · exact (bad _ _ (iteB_f hb3v h)).elim
  replace h := iteB_t hb3v h
  bindv h as b4 with hb4
  cases hb4v : b4
  swap; · exact (bad _ _ (iteB_t hb4v h)).elim
  replace h := iteB_f hb4v h
  bindv h as ⟨ar1, ps1, saved, ok1⟩ with hl0
  bindv h as ⟨ar2, c⟩ with hc2
  bindv h as ps2 with hl1
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨ec, ea, ep⟩ := e
  subst ea ep
  cases hok : ok1
  · have e2 := Result.ok_injective (iteB_f hok hc2)
    simp only [Prod.mk.injEq] at e2
    exact absurd (ec.symm.trans e2.2.symm) hc
  replace hc2 := iteB_t hok hc2
  rw [hok] at hl0
  bindv hc2 as ⟨n1, n2, n3, n4, i3⟩ with hin
  have e2 := Result.ok_injective hc2
  simp only [Prod.mk.injEq] at e2
  obtain ⟨ea2, ec2⟩ := e2
  cases hov1 : ar1.overflow
  · replace hin := iteB_f hov1 hin
    bindv hin as sb1 with hsb1
    bindv hin as uses with hu
    bindv hin as ⟨ops, ar3⟩ with hs
    bindv hin as i4 with hi4
    have e3 := Result.ok_injective hin
    simp only [Prod.mk.injEq] at e3
    obtain ⟨r1, r2, r3, r4, r5⟩ := e3
    subst r1 r2 r3 r4 r5
    cases hov3 : ar3.overflow
    · refine ⟨t, ar1, ps1, saved, uses.deref, ops, hl0, hov1, ?_, ?_, hl1⟩
      · rw [← ea2]; exact hs
      · rw [← ea2]; exact hov3
    · have := Result.ok_injective (iteB_t hov3 hi4)
      exact absurd (ec.symm.trans (ec2.symm.trans this.symm)) hc
  · have e3 := Result.ok_injective (iteB_t hov1 hin)
    simp only [Prod.mk.injEq] at e3
    exact absurd (ec.symm.trans (ec2.symm.trans e3.2.2.2.2.symm)) hc

/-- **`join_cond` returned a condition**, with the true successor's facts: edge 0 goes to block
`t ≠ b` with no arguments, `t` has no parameters and ends in a `Branch`, its rows are join rows,
its terminator's operands interned, and `branch_join` of its terminator against edge 1 gave `c2`. -/
theorem join_cond_T {ar arJ : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ps psJ : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize}
    {edges : Slice (ssa.BlockId × alloc.vec.Vec U32)} {c2 : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_cond ar f ps b edges = ok (c2, arJ, psJ)) (hc : c2 ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE) :
    ∃ (t : Usize) (e0 e1 : ssa.BlockId × alloc.vec.Vec U32) (sb : ssa.SsaBlock) (ar1 : ssa_sym.sym.Arena)
      (ps1 : BeamcCore.CertCheck.certcheck_mach.path_check.P) (saved : alloc.vec.Vec (Usize × U32)) (uses : alloc.vec.Vec ssa.ValId)
      (ops : alloc.vec.Vec U32) (ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym),
      edges.val[0]? = some e0 ∧ edges.val[1]? = some e1 ∧ t.val = e0.1.val ∧ e0.2.val = [] ∧
      t.val ≠ b.val ∧ f.blocks.val[t.val]? = some sb ∧ sb.params.val = [] ∧
      (∃ c t1 a1 t2 a2, sb.term = .Branch c t1 a1 t2 a2) ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop0 ar f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
        f.blocks f.val_types ps t (alloc.vec.Vec.new (Usize × U32)) true 0#usize = ok (ar1, ps1, saved, true) ∧
      ar1.overflow = false ∧
      BeamcCore.CertCheck.ssa.verify.term_uses sb.term (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar1 f ps1 uses.deref = ok (ops, arJ) ∧ arJ.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.has_none ops.deref = ok false ∧
      BeamcCore.CertCheck.ssa_sym.ssa.term_sym sb.term ops.deref = ok ts ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.branch_join ts e1 = ok c2 ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1 ps1 saved 0#usize = ok psJ := by
  have bad : ∀ (z : ssa_sym.sym.Arena) (q : BeamcCore.CertCheck.certcheck_mach.path_check.P),
      (ok (BeamcCore.CertCheck.ssa_sym.sym.NONE, z, q) : Result (U32 × ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P)) =
        ok (c2, arJ, psJ) → False := by
    intro z q e
    simp only [Result.ok.injEq, Prod.mk.injEq] at e
    exact hc e.1.symm
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond at h
  bindv h as ⟨bi, v⟩ with h0
  bindv h as t with ht
  by_cases c1 : t >= alloc.vec.Vec.len f.blocks
  · exact (bad _ _ (iteP_t c1 h)).elim
  replace h := iteP_f c1 h
  by_cases c2' : t = b
  · exact (bad _ _ (iteP_t c2' h)).elim
  replace h := iteP_f c2' h
  bindv h as ⟨bi1, z⟩ with h1
  bindv h as i1 with hi1
  by_cases c3 : t = i1
  · exact (bad _ _ (iteP_t c3 h)).elim
  replace h := iteP_f c3 h
  bindv h as b1 with hb1
  cases hb1v : b1
  · exact (bad _ _ (iteB_f hb1v h)).elim
  replace h := iteB_t hb1v h
  bindv h as sb with hsb
  bindv h as b2 with hb2
  cases hb2v : b2
  · exact (bad _ _ (iteB_f hb2v h)).elim
  replace h := iteB_t hb2v h
  bindv h as b3 with hb3
  cases hb3v : b3
  · exact (bad _ _ (iteB_f hb3v h)).elim
  replace h := iteB_t hb3v h
  bindv h as b4 with hb4
  cases hb4v : b4
  swap; · exact (bad _ _ (iteB_t hb4v h)).elim
  replace h := iteB_f hb4v h
  bindv h as ⟨ar1, ps1, saved, ok1⟩ with hl0
  bindv h as ⟨ar2, c⟩ with hc2
  bindv h as ps2 with hl1
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨ec, ea, ep⟩ := e
  subst ea ep
  cases hok : ok1
  · have e2 := Result.ok_injective (iteB_f hok hc2)
    simp only [Prod.mk.injEq] at e2
    exact absurd (ec.symm.trans e2.2.symm) hc
  replace hc2 := iteB_t hok hc2
  rw [hok] at hl0
  bindv hc2 as ⟨n1, n2, n3, n4, i3⟩ with hin
  have e2 := Result.ok_injective hc2
  simp only [Prod.mk.injEq] at e2
  obtain ⟨ea2, ec2⟩ := e2
  cases hov1 : ar1.overflow
  swap
  · have e3 := Result.ok_injective (iteB_t hov1 hin)
    simp only [Prod.mk.injEq] at e3
    exact absurd (ec.symm.trans (ec2.symm.trans e3.2.2.2.2.symm)) hc
  replace hin := iteB_f hov1 hin
  bindv hin as sb1 with hsb1
  bindv hin as uses with hu
  bindv hin as ⟨ops, ar3⟩ with hs
  bindv hin as i4 with hi4
  have e3 := Result.ok_injective hin
  simp only [Prod.mk.injEq] at e3
  obtain ⟨r1, r2, r3, r4, r5⟩ := e3
  subst r1 r2 r3 r4
  have toC : ∀ x, i4 = x → c2 = x := fun x hx => ec.symm.trans (ec2.symm.trans (r5.symm.trans hx))
  cases hov3 : ar3.overflow
  swap
  · have := Result.ok_injective (iteB_t hov3 hi4)
    exact absurd (toC _ this.symm) hc
  replace hi4 := iteB_f hov3 hi4
  bindv hi4 as b6 with hb6
  cases hb6v : b6
  swap
  · have := Result.ok_injective (iteB_t hb6v hi4)
    exact absurd (toC _ this.symm) hc
  replace hi4 := iteB_f hb6v hi4
  bindv hi4 as ts with hts
  bindv hi4 as p with hp
  -- the facts
  obtain ⟨lt0, ee0⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ h0
  obtain ⟨lt1, ee1⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ h1
  obtain ⟨ltp, eep⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hp
  obtain ⟨ltb, esb⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  obtain ⟨ltb1, esb1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb1
  have tv := cast_usize_val ht
  have sbeq : sb1 = sb := by rw [esb1, esb]
  subst sbeq
  refine ⟨t, (bi, v), p, sb1, ar1, ps1, saved, uses, ops, ts,
    by rw [ee0]; exact List.getElem?_eq_getElem lt0, by rw [eep]; exact List.getElem?_eq_getElem ltp,
    tv, ?_, fun e => c2' (UScalar.eq_of_val_eq e), by rw [esb1]; exact List.getElem?_eq_getElem ltb1,
    ?_, ?_, hl0, hov1, hu, ?_, ?_, by rw [hb6, hb6v], hts, ?_, hl1⟩
  · simp [alloc.vec.Vec.is_empty, hb1v] at hb1
    simpa using hb1
  · simp [alloc.vec.Vec.is_empty, hb2v] at hb2
    simpa using hb2
  · unfold BeamcCore.CertCheck.certcheck_mach.path_check.ends_in_branch at hb3
    rw [hb3v] at hb3
    split at hb3 <;> simp at hb3
    exact ⟨_, _, _, _, _, by assumption⟩
  · rw [← ea2]; exact hs
  · rw [← ea2]; exact hov3
  · rw [toC i4 rfl]; exact hi4

theorem same_syms_true {a b : Slice U32} (h : BeamcCore.CertCheck.certcheck_mach.path_check.same_syms a b = ok true) : a.val = b.val := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.same_syms at h
  cases hl : (Slice.len a != Slice.len b)
  swap
  · have := Result.ok_injective (iteB_t hl h); simp at this
  replace h := iteB_f hl h
  have len : a.val.length = b.val.length := by
    have : ¬ (Slice.len a != Slice.len b) = true := by rw [hl]; decide
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this
    have := congrArg (·.val) this
    simpa [Slice.len] using this
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.same_syms_loop at h
  have key := BeamcProofs.Opt.Escape.loop_success _
    (fun st : Bool × Usize => st.1 = true → ∀ k (h1 : k < a.val.length) (h2 : k < b.val.length),
      k < st.2.val → a.val[k] = b.val[k])
    (fun r : Bool => r = true → ∀ k (h1 : k < a.val.length) (h2 : k < b.val.length), a.val[k] = b.val[k])
    ?_ ?_ _ _ (fun _ k _ _ hk => absurd hk (by simp)) h rfl
  · exact List.ext_getElem len key
  · rintro ⟨eq, i⟩ x' I1 step
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.same_syms_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · rename_i hlt heq
        bindv step as x with hx
        bindv step as y with hy
        bindv step as i4 with hi4
        have st := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at st
        subst st
        intro hxy k h1 h2 hk
        have iv : i4.val = i.val + 1 := by
          have := UScalar.add_equiv i 1#usize; rw [hi4] at this; simp at this; omega
        simp only at hk hxy
        rw [iv] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl' | he
        · exact I1 heq k h1 h2 hl'
        · obtain ⟨lx, ex⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
          obtain ⟨ly, ey⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hy
          subst he
          rw [← ex, ← ey]; simpa using hxy
      · simp at step
    · simp at step
  · rintro ⟨eq, i⟩ r I1 step
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.same_syms_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · bindv step as x with hx
        bindv step as y with hy
        bindv step as i4 with hi4
        simp at step
      · rename_i hlt hne
        have st := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at st
        subst st
        intro h; exact absurd h hne
    · rename_i hge
      have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      subst st
      intro hr k h1 h2
      have : ¬ (i < Slice.len a) := hge
      simp [Slice.len] at this
      exact I1 hr k h1 h2 (show k < i.val by omega)

/-- `branch_join` returned a condition: the terminator is a branch on it, whose false edge is the
given edge's block with the same argument symbols. -/
theorem branch_join_some {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym}
    {fe : ssa.BlockId × alloc.vec.Vec U32} {c2 : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.branch_join ts fe = ok c2) (hc : c2 ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE) :
    ∃ edges e1, ts = .Goto c2 edges ∧ edges.val.length = 2 ∧ edges.val[1]? = some e1 ∧
      e1.1 = fe.1 ∧ e1.2.val = fe.2.val := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.branch_join at h
  split at h
  · rename_i cond edges
    by_cases hcn : (cond != BeamcCore.CertCheck.ssa_sym.sym.NONE) = true
    · replace h := iteB_t hcn h
      by_cases hl : alloc.vec.Vec.len edges = 2#usize
      · replace h := iteP_t hl h
        bindv h as ⟨bi, v⟩ with hx
        obtain ⟨lt, ex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
        obtain ⟨bi1, v1⟩ := fe
        dsimp only at h
        bindv h as beq with hbeq
        cases hbv : beq
        · have := Result.ok_injective (iteB_f hbv h); exact absurd this.symm hc
        replace h := iteB_t hbv h
        bindv h as same with hsame
        cases hsv : same
        · have := Result.ok_injective (iteB_f hsv h); exact absurd this.symm hc
        replace h := iteB_t hsv h
        cases Result.ok_injective h
        have l2 : edges.val.length = 2 := by
          have := congrArg (·.val) hl; simpa [alloc.vec.Vec.len] using this
        refine ⟨edges, (bi, v), rfl, l2, by rw [ex]; exact List.getElem?_eq_getElem lt, ?_, ?_⟩
        · simp [BeamcCore.CertCheck.ssa.BlockId.Insts.CoreCmpPartialEqBlockId.eq] at hbeq
          rw [hbv] at hbeq; simpa using hbeq.symm
        · rw [hsv] at hsame
          simpa [BeamcProofs.Ssa.deref_val] using same_syms_true hsame
      · have := Result.ok_injective (iteP_f hl h); exact absurd this.symm hc
    · simp only [Bool.not_eq_true] at hcn
      have := Result.ok_injective (iteB_f hcn h); exact absurd this.symm hc
  all_goals exact absurd (Result.ok_injective h).symm hc

/-- **`branch_join_step` joined** (not after a justified decision): the true successor gave the
join condition `c2` (`join_cond`), and the decision justified `c2 = false`. -/
theorem branch_join_step_join {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {d : BeamcCore.Opt.certfmt.Decision}
    {b : Usize} {edges : Slice (ssa.BlockId × alloc.vec.Vec U32)} {arm : U32} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.branch_join_step ar f px ps d b edges arm false w = ok (true, ar', ps', w')) :
    arm = 1#u32 ∧ ∃ c2 arJ, BeamcCore.CertCheck.certcheck_mach.path_check.join_cond ar f ps b edges = ok (c2, arJ, ps') ∧ c2 ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.justifies arJ ps' px d c2 false w = ok (true, ar', w') := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.branch_join_step at h
  replace h := iteB_f (c := false) rfl h
  cases ha : (arm != 1#u32)
  · replace h := iteB_f ha h
    cases hl : (Slice.len edges != 2#usize)
    · replace h := iteB_f hl h
      bindv h as ⟨c2, ar1, ps1⟩ with hjc
      by_cases hc : c2 = BeamcCore.CertCheck.ssa_sym.sym.NONE
      · have e := Result.ok_injective (iteP_t hc h); simp at e
      replace h := iteP_f hc h
      bindv h as ⟨b1, ar2, w1⟩ with hj
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ⟨by simpa using ha, c2, ar1, hjc, hc, hj⟩
    · have e := Result.ok_injective (iteB_t hl h); simp at e
  · have e := Result.ok_injective (iteB_t ha h); simp at e

set_option maxHeartbeats 800000 in
/-- `call_bif_apply_row` returning `Next` advances `next_pair` by 1. -/
private theorem call_bif_apply_row_next_pair {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {dst : BeamcCore.Opt.ssa.ValId} {m fn : U32} {bargs : Slice BeamcCore.Opt.ssa.ValId}
    {args : Slice U32} {ins : ssa.SsaInstr} {takes : Bool} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row
      ar f px ps dst m fn bargs args ins takes w =
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar', ps', w')) :
    ps'.next_pair ≠ ps.next_pair := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row at h
  by_cases hnp : ps.next_pair ≥ px.pairs.len
  · rw [if_pos hnp] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hnp] at h
  by_cases hnb : ps.next_bar ≥ ps.bars.len
  · rw [if_pos hnb] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hnb] at h
  obtain ⟨⟨ts, ss⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨imm_empty, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hts : (ts != b.step) = true
  · rw [if_pos hts] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hts] at h
  by_cases hss : (ss != ps.step) = true
  · rw [if_pos hss] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hss] at h
  by_cases hop : (b.op != BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_APPLY) = true
  · rw [if_pos hop] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hop] at h
  by_cases himm : imm_empty = true
  swap
  · rw [if_neg himm] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_pos himm] at h
  obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hlen : (b.args.len != i3) = true
  · rw [if_pos hlen] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hlen] at h
  obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨m_want, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i5, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨f_want, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have h : (if ar2.overflow = true then
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE, ar2, ps, w)
    else do
      let m_got ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) b.args 0#usize
      let f_got ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) b.args 1#usize
      if (m_got != m_want) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC, ar2, ps, w)
      else if (f_got != f_want) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC, ar2, ps, w)
      else do
        let (ar3, work1, ok1) ← BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row_loop
          ar2 f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
          ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
          ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples
          ps.src_projs ps.src_proj_words bargs w b.epoch true 0#usize
        if ok1 = true then do
          let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.CertCheck.certcheck_mach.path_check.Bar) ps.bars ps.next_bar
          let res ← alloc.vec.CloneVec.clone core.clone.CloneU32 b1.results
          let i6 ← ps.next_bar + 1#usize
          let i7 ← ps.next_pair + 1#usize
          let (s, ar4) ← BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar3 f ins args
          if ar4.overflow = true then
            ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
              ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
          else if (s.defs.len != res.len) = true then
            ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
              ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
          else do
            let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
            if b2 = true then do
              let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
              let i11 ← lift (UScalar.cast .Usize dst)
              let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
              ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
                { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
            else
              ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
                ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
        else
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
            ar3, ps, work1)) = _ := h
  by_cases hov2 : ar2.overflow = true
  · rw [if_pos hov2] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hov2] at h
  obtain ⟨m_got, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨f_got, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hm : (m_got != m_want) = true
  · rw [if_pos hm] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hm] at h
  by_cases hf : (f_got != f_want) = true
  · rw [if_pos hf] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hf] at h
  obtain ⟨⟨ar3, work1, ok1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have h : (if ok1 = true then do
      let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.CertCheck.certcheck_mach.path_check.Bar) ps.bars ps.next_bar
      let res ← alloc.vec.CloneVec.clone core.clone.CloneU32 b1.results
      let i6 ← ps.next_bar + 1#usize
      let i7 ← ps.next_pair + 1#usize
      let (s, ar4) ← BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar3 f ins args
      if ar4.overflow = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else if (s.defs.len != res.len) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else do
        let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
        if b2 = true then do
          let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
          let i11 ← lift (UScalar.cast .Usize dst)
          let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
            { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
        else
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
            ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
    else
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
        ar3, ps, work1)) = _ := h
  by_cases hok1 : ok1 = true
  swap
  · rw [if_neg hok1] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_pos hok1] at h
  obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨res, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i6, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i7, hi7, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨s, ar4⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have h : (if ar4.overflow = true then
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
        ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
    else if (s.defs.len != res.len) = true then
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
        ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
    else do
      let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
      if b2 = true then do
        let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
        let i11 ← lift (UScalar.cast .Usize dst)
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
          { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
      else
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)) = _ := h
  by_cases hov4 : ar4.overflow
  · rw [if_pos hov4] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hov4] at h
  by_cases hdl : (s.defs.len != res.len) = true
  · rw [if_pos hdl] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hdl] at h
  obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hb2 : b2 = true
  swap
  · rw [if_neg hb2] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_pos hb2] at h
  obtain ⟨i10, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i11, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, back⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, -, rfl, -⟩ := e
  intro heq
  have hv : i7.val = ps.next_pair.val := congrArg UScalar.val heq
  have hs := UScalar.add_equiv ps.next_pair 1#usize
  rw [hi7] at hs
  simp at hs
  omega

set_option maxHeartbeats 800000 in
/-- `call_bif_apply_row` never returns `Left`. -/
private theorem call_bif_apply_row_not_left {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {dst : BeamcCore.Opt.ssa.ValId} {m fn : U32} {bargs : Slice BeamcCore.Opt.ssa.ValId}
    {args : Slice U32} {ins : ssa.SsaInstr} {takes : Bool} {w w' : U64}
    {t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row
      ar f px ps dst m fn bargs args ins takes w =
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Left t a, ar', ps', w')) : False := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row at h
  by_cases hnp : ps.next_pair ≥ px.pairs.len
  · rw [if_pos hnp] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hnp] at h
  by_cases hnb : ps.next_bar ≥ ps.bars.len
  · rw [if_pos hnb] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hnb] at h
  obtain ⟨⟨ts, ss⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨imm_empty, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hts : (ts != b.step) = true
  · rw [if_pos hts] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hts] at h
  by_cases hss : (ss != ps.step) = true
  · rw [if_pos hss] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hss] at h
  by_cases hop : (b.op != BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_APPLY) = true
  · rw [if_pos hop] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hop] at h
  by_cases himm : imm_empty = true
  swap
  · rw [if_neg himm] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_pos himm] at h
  obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hlen : (b.args.len != i3) = true
  · rw [if_pos hlen] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hlen] at h
  obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨m_want, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i5, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨f_want, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have h : (if ar2.overflow = true then
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE, ar2, ps, w)
    else do
      let m_got ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) b.args 0#usize
      let f_got ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) b.args 1#usize
      if (m_got != m_want) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC, ar2, ps, w)
      else if (f_got != f_want) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC, ar2, ps, w)
      else do
        let (ar3, work1, ok1) ← BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row_loop
          ar2 f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
          ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
          ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples
          ps.src_projs ps.src_proj_words bargs w b.epoch true 0#usize
        if ok1 = true then do
          let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.CertCheck.certcheck_mach.path_check.Bar) ps.bars ps.next_bar
          let res ← alloc.vec.CloneVec.clone core.clone.CloneU32 b1.results
          let i6 ← ps.next_bar + 1#usize
          let i7 ← ps.next_pair + 1#usize
          let (s, ar4) ← BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar3 f ins args
          if ar4.overflow = true then
            ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
              ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
          else if (s.defs.len != res.len) = true then
            ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
              ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
          else do
            let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
            if b2 = true then do
              let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
              let i11 ← lift (UScalar.cast .Usize dst)
              let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
              ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
                { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
            else
              ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
                ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
        else
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
            ar3, ps, work1)) = _ := h
  by_cases hov2 : ar2.overflow = true
  · rw [if_pos hov2] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hov2] at h
  obtain ⟨m_got, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨f_got, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hm : (m_got != m_want) = true
  · rw [if_pos hm] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hm] at h
  by_cases hf : (f_got != f_want) = true
  · rw [if_pos hf] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hf] at h
  obtain ⟨⟨ar3, work1, ok1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have h : (if ok1 = true then do
      let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.CertCheck.certcheck_mach.path_check.Bar) ps.bars ps.next_bar
      let res ← alloc.vec.CloneVec.clone core.clone.CloneU32 b1.results
      let i6 ← ps.next_bar + 1#usize
      let i7 ← ps.next_pair + 1#usize
      let (s, ar4) ← BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar3 f ins args
      if ar4.overflow = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else if (s.defs.len != res.len) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else do
        let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
        if b2 = true then do
          let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
          let i11 ← lift (UScalar.cast .Usize dst)
          let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
            { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
        else
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
            ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
    else
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
        ar3, ps, work1)) = _ := h
  by_cases hok1 : ok1 = true
  swap
  · rw [if_neg hok1] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_pos hok1] at h
  obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨res, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i6, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i7, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨s, ar4⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have h : (if ar4.overflow = true then
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
        ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
    else if (s.defs.len != res.len) = true then
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
        ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
    else do
      let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
      if b2 = true then do
        let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
        let i11 ← lift (UScalar.cast .Usize dst)
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
          { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
      else
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)) = _ := h
  by_cases hov4 : ar4.overflow
  · rw [if_pos hov4] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hov4] at h
  by_cases hdl : (s.defs.len != res.len) = true
  · rw [if_pos hdl] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hdl] at h
  obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hb2 : b2 = true
  swap
  · rw [if_neg hb2] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_pos hb2] at h
  obtain ⟨i10, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i11, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, back⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])

set_option maxHeartbeats 800000 in
/-- **`src_row` without a taken failure**, decomposed: a `Next` row that consumed no barrier pair
read its block row, interned its operands and its `instr_sym`, and did what `TailNext` says. -/
theorem src_row_next {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k false w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar', ps', w'))
    (noPair : ps'.next_pair = ps.next_pair) :
    ∃ blk ins uses args ar1,
      f.blocks.val[b.val]? = some blk ∧ blk.instrs.val[k.val]? = some ins ∧
      BeamcCore.CertCheck.ssa.verify.instr_uses ins (alloc.vec.Vec.new _) = ok uses ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (args, ar1) ∧ ar1.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.has_none args.deref = ok false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated f ins = ok false ∧ ∃ s3 ar2,
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧ ar2.overflow = false ∧
      TailNext f px ps w ins args s3 ar2 ar' ps' w' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row at h
  obtain ⟨blk, hb, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ins, hi, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨uses, hu, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  obtain ⟨⟨args, ar1⟩, hs, h4⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h3
  cases hov1 : ar1.overflow
  case true => exact absurd (iteB_t hov1 h4) bad_ne
  have h5 := iteB_f hov1 h4
  obtain ⟨b1, hb1, h6⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h5
  cases hb1f : b1
  case true => exact absurd (iteB_t hb1f h6) bad_ne
  have h7 := iteB_f hb1f h6
  obtain ⟨lt1, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
  obtain ⟨lt2, hins⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi
  refine ⟨_, ins, uses, args, ar1, List.getElem?_eq_getElem lt1,
    by rw [hins]; exact List.getElem?_eq_getElem lt2, hu, hs, hov1, by rw [hb1, hb1f], ?_⟩
  clear h h1 h2 h3 h4 h5 h6 hi hins hu hs hb1
  cases ins <;> dsimp only at h7
  case ConstSmall x0 x1 => exact srcTail_next (ins := (.ConstSmall x0 x1)) h7 noPair
  case ConstAtom x0 x1 => exact srcTail_next (ins := (.ConstAtom x0 x1)) h7 noPair
  case ConstNil x0 => exact srcTail_next (ins := (.ConstNil x0)) h7 noPair
  case ConstFloatBits x0 x1 => exact srcTail_next (ins := (.ConstFloatBits x0 x1)) h7 noPair
  case BoxI64 x0 x1 => exact srcTail_next (ins := (.BoxI64 x0 x1)) h7 noPair
  case UnboxI64 x0 x1 x2 => exact srcTail_next (ins := (.UnboxI64 x0 x1 x2)) h7 noPair
  case Add x0 x1 x2 x3 => exact srcTail_next (ins := (.Add x0 x1 x2 x3)) h7 noPair
  case Sub x0 x1 x2 x3 => exact srcTail_next (ins := (.Sub x0 x1 x2 x3)) h7 noPair
  case Mul x0 x1 x2 x3 => exact srcTail_next (ins := (.Mul x0 x1 x2 x3)) h7 noPair
  case IntDiv x0 x1 x2 x3 => exact srcTail_next (ins := (.IntDiv x0 x1 x2 x3)) h7 noPair
  case IntRem x0 x1 x2 x3 => exact srcTail_next (ins := (.IntRem x0 x1 x2 x3)) h7 noPair
  case CmpEq x0 x1 x2 => exact srcTail_next (ins := (.CmpEq x0 x1 x2)) h7 noPair
  case CmpLt x0 x1 x2 => exact srcTail_next (ins := (.CmpLt x0 x1 x2)) h7 noPair
  case MakeTuple x0 x1 x2 => exact srcTail_next (ins := (.MakeTuple x0 x1 x2)) h7 noPair
  case TupleGet x0 x1 x2 => exact srcTail_next (ins := (.TupleGet x0 x1 x2)) h7 noPair
  case MakeCons x0 x1 x2 => exact srcTail_next (ins := (.MakeCons x0 x1 x2)) h7 noPair
  case ConsHead x0 x1 => exact srcTail_next (ins := (.ConsHead x0 x1)) h7 noPair
  case ConsTail x0 x1 => exact srcTail_next (ins := (.ConsTail x0 x1)) h7 noPair
  case CallDirect x0 x1 x2 x3 => exact srcTail_next (ins := (.CallDirect x0 x1 x2 x3)) h7 noPair
  case CallBif x0 x1 x2 x3 x4 =>
    rw [if_neg (by decide)] at h7
    by_cases hbar : ps.next_bar < ps.bars.len
    · rw [if_pos hbar] at h7
      obtain ⟨b2, -, h7⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
      by_cases hop : b2.op = BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_APPLY
      · rw [if_pos hop] at h7
        obtain ⟨i1, -, h7⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
        by_cases hne : i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE
        · rw [if_pos hne] at h7
          exact absurd noPair (call_bif_apply_row_next_pair h7)
        · rw [if_neg hne] at h7
          obtain ⟨hk, -, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
          cases hkb : hk
          · exact absurd (iteB_f hkb h8) bad_ne
          · exact srcTail_next (ins := .CallBif x0 x1 x2 x3 x4) (iteB_t hkb h8) noPair
      · rw [if_neg hop] at h7
        obtain ⟨hk, -, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
        cases hkb : hk
        · exact absurd (iteB_f hkb h8) bad_ne
        · exact srcTail_next (ins := .CallBif x0 x1 x2 x3 x4) (iteB_t hkb h8) noPair
    · rw [if_neg hbar] at h7
      obtain ⟨hk, -, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
      cases hkb : hk
      · exact absurd (iteB_f hkb h8) bad_ne
      · exact srcTail_next (ins := .CallBif x0 x1 x2 x3 x4) (iteB_t hkb h8) noPair
  case CallApply x0 x1 x2 x3 x4 => exact srcTail_next (ins := (.CallApply x0 x1 x2 x3 x4)) h7 noPair
  case Send x0 x1 x2 x3 =>
    exact srcTail_next (ins := (.Send x0 x1 x2 x3)) h7 noPair
  case RecvPeek x0 x1 =>
    exact srcTail_next (ins := (.RecvPeek x0 x1)) h7 noPair
  case RecvWait x0 x1 =>
    exact srcTail_next (ins := (.RecvWait x0 x1)) h7 noPair
  case RecvRemove =>
    exact srcTail_next (ins := .RecvRemove) h7 noPair
  case RedsCheck x0 =>
    exact srcTail_next (ins := (.RedsCheck x0)) h7 noPair
  case HeapCheck x0 =>
    exact srcTail_next (ins := (.HeapCheck x0)) h7 noPair
  case Line x0 =>
    exact srcTail_next (ins := (.Line x0)) h7 noPair
  case ConstLiteral x0 x1 =>
    exact srcTail_next (ins := (.ConstLiteral x0 x1)) h7 noPair
  case MakeFun x0 x1 x2 =>
    exact srcTail_next (ins := (.MakeFun x0 x1 x2)) h7 noPair
  case CallFun x0 x1 x2 x3 =>
    exact srcTail_next (ins := (.CallFun x0 x1 x2 x3)) h7 noPair
  case Prim x0 x1 x2 x3 =>
    exact srcTail_next (ins := (.Prim x0 x1 x2 x3)) h7 noPair

set_option maxHeartbeats 800000 in
/-- **`src_row` with a taken failure**, decomposed. -/
theorem src_row_taken {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize} {w w' : U64}
    {t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k true w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Left t a, ar', ps', w')) :
    ∃ blk ins uses args ar1,
      f.blocks.val[b.val]? = some blk ∧ blk.instrs.val[k.val]? = some ins ∧
      BeamcCore.CertCheck.ssa.verify.instr_uses ins (alloc.vec.Vec.new _) = ok uses ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (args, ar1) ∧ ar1.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.has_none args.deref = ok false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated f ins = ok false ∧ ∃ s3 ar2,
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧ ar2.overflow = false ∧
      (TakenOut px ps w ins s3 ar2 ar' ps' w' t ∨ TakenExc f px ps w ins s3 ar2 ar' ps' w' t ∨
       TakenPrimBo f px ps w ins s3 ar2 ar' ps' w' t) ∧ a.val = [] := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row at h
  obtain ⟨blk, hb, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ins, hi, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨uses, hu, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  obtain ⟨⟨args, ar1⟩, hs, h4⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h3
  cases hov1 : ar1.overflow
  case true => exact absurd (iteB_t hov1 h4) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h5 := iteB_f hov1 h4
  obtain ⟨b1, hb1, h6⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h5
  cases hb1f : b1
  case true => exact absurd (iteB_t hb1f h6) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h7 := iteB_f hb1f h6
  obtain ⟨lt1, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
  obtain ⟨lt2, hins⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi
  refine ⟨_, ins, uses, args, ar1, List.getElem?_eq_getElem lt1,
    by rw [hins]; exact List.getElem?_eq_getElem lt2, hu, hs, hov1, by rw [hb1, hb1f], ?_⟩
  clear h h1 h2 h3 h4 h5 h6 hi hins hu hs hb1
  cases ins <;> dsimp only at h7
  case ConstSmall x0 x1 => exact srcTail_taken (ins := (.ConstSmall x0 x1)) h7
  case ConstAtom x0 x1 => exact srcTail_taken (ins := (.ConstAtom x0 x1)) h7
  case ConstNil x0 => exact srcTail_taken (ins := (.ConstNil x0)) h7
  case ConstFloatBits x0 x1 => exact srcTail_taken (ins := (.ConstFloatBits x0 x1)) h7
  case BoxI64 x0 x1 => exact srcTail_taken (ins := (.BoxI64 x0 x1)) h7
  case UnboxI64 x0 x1 x2 => exact srcTail_taken (ins := (.UnboxI64 x0 x1 x2)) h7
  case Add x0 x1 x2 x3 => exact srcTail_taken (ins := (.Add x0 x1 x2 x3)) h7
  case Sub x0 x1 x2 x3 => exact srcTail_taken (ins := (.Sub x0 x1 x2 x3)) h7
  case Mul x0 x1 x2 x3 => exact srcTail_taken (ins := (.Mul x0 x1 x2 x3)) h7
  case IntDiv x0 x1 x2 x3 => exact srcTail_taken (ins := (.IntDiv x0 x1 x2 x3)) h7
  case IntRem x0 x1 x2 x3 => exact srcTail_taken (ins := (.IntRem x0 x1 x2 x3)) h7
  case CmpEq x0 x1 x2 => exact srcTail_taken (ins := (.CmpEq x0 x1 x2)) h7
  case CmpLt x0 x1 x2 => exact srcTail_taken (ins := (.CmpLt x0 x1 x2)) h7
  case MakeTuple x0 x1 x2 => exact srcTail_taken (ins := (.MakeTuple x0 x1 x2)) h7
  case TupleGet x0 x1 x2 => exact srcTail_taken (ins := (.TupleGet x0 x1 x2)) h7
  case MakeCons x0 x1 x2 => exact srcTail_taken (ins := (.MakeCons x0 x1 x2)) h7
  case ConsHead x0 x1 => exact srcTail_taken (ins := (.ConsHead x0 x1)) h7
  case ConsTail x0 x1 => exact srcTail_taken (ins := (.ConsTail x0 x1)) h7
  case CallDirect x0 x1 x2 x3 => exact srcTail_taken (ins := (.CallDirect x0 x1 x2 x3)) h7
  case CallBif x0 x1 x2 x3 x4 =>
    rw [if_pos rfl] at h7
    obtain ⟨hk, -, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
    cases hkb : hk
    · exact absurd (iteB_f hkb h8) (fun e => by have e' := Result.ok_injective e; simp at e')
    · exact srcTail_taken (ins := .CallBif x0 x1 x2 x3 x4) (iteB_t hkb h8)
  case CallApply x0 x1 x2 x3 x4 => exact srcTail_taken (ins := (.CallApply x0 x1 x2 x3 x4)) h7
  case Send x0 x1 x2 x3 =>
    exact srcTail_taken (ins := (.Send x0 x1 x2 x3)) h7
  case RecvPeek x0 x1 =>
    exact srcTail_taken (ins := (.RecvPeek x0 x1)) h7
  case RecvWait x0 x1 =>
    exact srcTail_taken (ins := (.RecvWait x0 x1)) h7
  case RecvRemove =>
    exact srcTail_taken (ins := .RecvRemove) h7
  case RedsCheck x0 =>
    exact srcTail_taken (ins := (.RedsCheck x0)) h7
  case HeapCheck x0 =>
    exact srcTail_taken (ins := (.HeapCheck x0)) h7
  case Line x0 =>
    exact srcTail_taken (ins := (.Line x0)) h7
  case ConstLiteral x0 x1 =>
    exact srcTail_taken (ins := (.ConstLiteral x0 x1)) h7
  case MakeFun x0 x1 x2 =>
    exact srcTail_taken (ins := (.MakeFun x0 x1 x2)) h7
  case CallFun x0 x1 x2 x3 =>
    exact srcTail_taken (ins := (.CallFun x0 x1 x2 x3)) h7
  case Prim x0 x1 x2 x3 =>
    exact srcTail_taken (ins := (.Prim x0 x1 x2 x3)) h7

open BeamcProofs.Ssa (push_ok) in
/-- `verify::instr_uses` lists `symOperands`. -/
theorem cc_uses_eq {ins : ssa.SsaInstr} {uses : alloc.vec.Vec ssa.ValId}
    (h : BeamcCore.CertCheck.ssa.verify.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    uses.val = symOperands ins := by
  change BeamcCore.Opt.ssa.verify.instr_uses ins _ = _ at h
  cases ins <;> simp only [BeamcCore.Opt.ssa.verify.instr_uses, symOperands,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands] at h ⊢
  case' RecvWait t _ => cases t
  all_goals
    repeat' first
      | change Std.bind _ _ = _ at h
        rw [BeamcProofs.Ssa.bind_eq_ok] at h
        obtain ⟨_, more, h⟩ := h
        first
        | replace more := push_ok _ _ _ more
        | replace more := BeamcProofs.Opt.Extracted.VerifyBounds.extend_val _ _ more
  all_goals
    first
    | replace h := push_ok _ _ _ h
    | replace h := BeamcProofs.Opt.Extracted.VerifyBounds.extend_val _ _ h
    | cases Result.ok_injective h
  all_goals
    simp_all (config := {failIfUnchanged := false}) only [alloc.vec.Vec.new, alloc.vec.Vec.val,
      alloc.vec.Vec.from, Slice.from_val, List.nil_append, List.cons_append, Option.toList,
      alloc.vec.Vec.deref, List.singleton_append]

/-! ## One `Next` row: helpers -/

/-- `has_none` is `false` only when no symbol is `NONE`. -/
theorem has_none_false {xs : Slice U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.has_none xs = ok false) : ∀ x ∈ xs.val, x.val ≠ NONE := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.has_none BeamcCore.CertCheck.certcheck_mach.path_check.has_none_loop at h
  have key := BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Usize × Bool) => st.1.val ≤ xs.val.length ∧
      (st.2 = false → ∀ j (hj : j < xs.val.length), j < st.1.val → (xs.val[j]'hj).val ≠ NONE))
    (fun (r : Bool) => r = false → ∀ j (hj : j < xs.val.length), (xs.val[j]'hj).val ≠ NONE)
    ?_ ?_ (0#usize, false) false ⟨by simp, fun _ j _ hj0 => absurd hj0 (by simp)⟩ h
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact key rfl j hj
  · rintro ⟨i, b⟩ ⟨i', b'⟩ ⟨hle, inv⟩ step
    dsimp only at hle inv ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.has_none_loop.body at step
    by_cases hlt : i < Slice.len xs
    · replace step := iteP_t hlt step
      obtain ⟨x, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨hil, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
      obtain ⟨b1, hb1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨i3, hi3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e3 := BeamcProofs.Ssa.add1_ok _ _ hi3
      have st := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at st
      obtain ⟨rfl, rfl⟩ := st
      refine ⟨by omega, fun hb j hj hji => ?_⟩
      by_cases hn : xs.val[i.val] = BeamcCore.CertCheck.ssa_sym.sym.NONE
      · rw [if_pos hn] at hb1; cases Result.ok_injective hb1; cases hb
      · rw [if_neg hn] at hb1; cases Result.ok_injective hb1
        by_cases hji' : j < i.val
        · exact inv hb j hj hji'
        · have : j = i.val := by omega
          subst this
          intro e; apply hn; apply UScalar.eq_of_val_eq; rw [e, none_val]
    · replace step := iteP_f hlt step
      cases Result.ok_injective step
  · rintro ⟨i, b⟩ r ⟨hle, inv⟩ step
    dsimp only at hle inv ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.has_none_loop.body at step
    by_cases hlt : i < Slice.len xs
    · replace step := iteP_t hlt step
      obtain ⟨x, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨b1, hb1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨i3, hi3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · replace step := iteP_f hlt step
      cases Result.ok_injective step
      intro hb j hj
      have : xs.val.length ≤ i.val := by simpa using hlt
      exact inv hb j hj (by omega)

theorem forall2_of_get {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, l1.length = l2.length →
      (∀ j (h1 : j < l1.length) (h2 : j < l2.length), R (l1[j]'h1) (l2[j]'h2)) → List.Forall₂ R l1 l2
  | [], [], _, _ => .nil
  | a :: l1, b :: l2, hl, h =>
    .cons (h 0 (by simp) (by simp)) (forall2_of_get (by simpa using hl)
      (fun j h1 h2 => h (j + 1) (by simpa using h1) (by simpa using h2)))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- The operands of a row whose `syms` returned no `NONE`, in the grown arena: what the environment says of each. -/
theorem syms_regis {ar ar1 : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {vs : Slice ssa.ValId} {args : alloc.vec.Vec U32} {E : Env} {entry : List ssa.ValId}
    {regs : RegFile} {pos : Nat × Nat}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps vs = ok (args, ar1)) (nov : ar1.overflow = false)
    (bound : (absArena ar1).length < NONE) (hn : BeamcCore.CertCheck.certcheck_mach.path_check.has_none args.deref = ok false)
    (env : EnvDenote (absArena ar) E f entry ps regs pos)
    (dom : ∀ u ∈ vs.val, DefDominates f u pos) (wf : (absArena ar).WF) (rf : RawFlow f) :
    absArena ar <+: absArena ar1 ∧ (absArena ar1).WF ∧ (∀ a ∈ args.val, a.val < (absArena ar1).length) ∧
      List.Forall₂ (fun u a => RegIs E (RawId f u) (denote (absArena ar1) E a) (regs (slot entry u)))
        vs.val (args.val.map (·.val)) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at h
  have init : SymsInv f ar vs.val E entry regs ar [] :=
    ⟨id, fun _ _ => ⟨List.prefix_refl _, by simp, fun j hj => absurd hj (by simp)⟩⟩
  obtain ⟨inv, hlen⟩ := syms_loop_sound env dom rf ar (alloc.vec.Vec.new U32) 0#usize args ar1
    (by simp [alloc.vec.Vec.new]) (by simp) (by simpa [alloc.vec.Vec.new] using init) h
  obtain ⟨pre, -, get⟩ := inv.2 nov bound
  have wf1 := syms_loop_wf (vs := vs) (ps := ps) (f := f) ar wf ar (alloc.vec.Vec.new U32) 0#usize args ar1
    (fun _ _ => wf) h nov bound
  have nn := has_none_false hn
  refine ⟨pre, wf1, fun a ha => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact (get j hj (by omega) (nn _ (by simpa using List.getElem_mem hj))).1
  · refine forall2_of_get (by simp [hlen]) (fun j h1 h2 => ?_)
    have hj : j < args.val.length := by simpa using h2
    simp only [List.getElem_map]
    exact (get j hj h1 (nn _ (by simpa using List.getElem_mem hj))).2

/-- The operands of a row that reads no marked value: `ArgsDenote` in the grown arena. -/
theorem syms_args {ar ar1 : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {vs : Slice ssa.ValId} {args : alloc.vec.Vec U32} {E : Env} {entry : List ssa.ValId}
    {regs : RegFile} {pos : Nat × Nat}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps vs = ok (args, ar1)) (nov : ar1.overflow = false)
    (bound : (absArena ar1).length < NONE) (hn : BeamcCore.CertCheck.certcheck_mach.path_check.has_none args.deref = ok false)
    (env : EnvDenote (absArena ar) E f entry ps regs pos)
    (dom : ∀ u ∈ vs.val, DefDominates f u pos) (wf : (absArena ar).WF) (rf : RawFlow f)
    (nr : ∀ u ∈ vs.val, ¬ RawId f u) :
    absArena ar <+: absArena ar1 ∧ (absArena ar1).WF ∧ (∀ a ∈ args.val, a.val < (absArena ar1).length) ∧
      ArgsDenote (absArena ar1) E entry regs vs.val (args.val.map (·.val)) := by
  obtain ⟨p, w, l, ops⟩ := syms_regis h nov bound hn env dom wf rf
  have hl := ops.length_eq
  refine ⟨p, w, l, forall2_of_get hl fun j h1 h2 => ?_⟩
  have hj := (List.forall₂_iff_get.mp ops).2 j h1 h2
  exact hj.1 (nr _ (List.getElem_mem h1))

/-- What `syms`'s loop keeps of the lanes. -/
def SymsLanes (f : ssa.SsaFunction) (ar0 : ssa_sym.sym.Arena) (vs : List ssa.ValId)
    (ar1 : ssa_sym.sym.Arena) (out : List U32) : Prop :=
  (ar0.overflow = true → ar1.overflow = true) ∧
  (ar1.overflow = false → (absArena ar1).length < NONE →
    absArena ar0 <+: absArena ar1 ∧
    ∀ j (hj : j < out.length) (hv : j < vs.length), (out[j]'hj).val ≠ NONE →
      (out[j]'hj).val < (absArena ar1).length ∧
      (laneOf f (absArena ar1) (out[j]'hj).val).map valTypeCode = (valType f (vs[j]'hv)).map valTypeCode)

theorem syms_loop_lanes {f : ssa.SsaFunction} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {vs : Slice ssa.ValId} {ar0 : ssa_sym.sym.Arena}
    (inA0 : ∀ (v : ssa.ValId) (j : Nat), (envOf ps)[v.val]? = some j → j ≠ NONE → j < (absArena ar0).length)
    (lanes0 : ∀ (v : ssa.ValId) (j : Nat), (envOf ps)[v.val]? = some j → j ≠ NONE →
      (laneOf f (absArena ar0) j).map valTypeCode = (valType f v).map valTypeCode)
    (dchk : ∀ ins (d : ssa.ValId) n, baseRecipe f ins [] = .pure d (.leaf n) → DstChecked f ins) :
    ∀ (ar : ssa_sym.sym.Arena) (out : alloc.vec.Vec U32) (i : Usize) (out' : alloc.vec.Vec U32)
      (ar' : ssa_sym.sym.Arena),
      i.val = out.val.length → i.val ≤ vs.val.length → SymsLanes f ar0 vs.val ar out.val →
      BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop ar f ps vs out i = ok (out', ar') →
      SymsLanes f ar0 vs.val ar' out'.val ∧ out'.val.length = vs.val.length := by
  intro ar out i out' ar' hi hle0 inv h
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : ssa_sym.sym.Arena × alloc.vec.Vec U32 × Usize) =>
      st.2.2.val = st.2.1.val.length ∧ st.2.2.val ≤ vs.val.length ∧
        SymsLanes f ar0 vs.val st.1 st.2.1.val)
    (fun (r : alloc.vec.Vec U32 × ssa_sym.sym.Arena) =>
      SymsLanes f ar0 vs.val r.2 r.1.val ∧ r.1.val.length = vs.val.length)
    ?_ ?_ _ _ ⟨hi, hle0, inv⟩ h
  · rintro ⟨ar1, out1, i1⟩ x' ⟨hi1, hle, inv1⟩ step
    simp only at hi1 hle inv1 ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      bindv step as vi with hvi
      bindv step as ⟨i2, ar2⟩ with hsv
      bindv step as out2 with hpush
      bindv step as i3 with hi3
      have st := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at st
      subst st
      have hvi' := (BeamcProofs.Ssa.sidx_ok _ _ _ hvi).2
      have o2 := BeamcProofs.Ssa.push_ok _ _ _ hpush
      have i3v : i3.val = i1.val + 1 := by
        have := UScalar.add_equiv i1 1#usize; rw [hi3] at this; simp at this; omega
      have ltv : i1.val < vs.val.length := by simpa using hlt
      dsimp only
      refine ⟨by simp [i3v, o2, hi1], by omega, fun o => src_val_ov hsv (inv1.1 o), fun nov2 bound2 => ?_⟩
      have nov1 : ar1.overflow = false := by
        cases e : ar1.overflow
        · rfl
        · have := src_val_ov hsv e; rw [nov2] at this; cases this
      have pre12 := src_val_prefix hsv nov2 bound2
      obtain ⟨pre01, olds⟩ := inv1.2 nov1 (Nat.lt_of_le_of_lt pre12.length_le bound2)
      refine ⟨pre01.trans pre12, ?_⟩
      intro j hj hv ne
      simp only [o2, List.length_append, List.length_singleton] at hj
      by_cases hjl : j < out1.val.length
      · have e : (out2.val[j]'(by simp [o2]; omega)) = out1.val[j]'hjl := by
          simp only [o2]; exact List.getElem_append_left hjl
        simp only [e] at ne ⊢
        obtain ⟨lt, d⟩ := olds j hjl hv ne
        exact ⟨Nat.lt_of_lt_of_le lt pre12.length_le, by rw [laneOf_prefix pre12 lt]; exact d⟩
      · have hj' : j = out1.val.length := by omega
        subst hj'
        have e : (out2.val[out1.val.length]'(by simp [o2])) = i2 := by
          simp only [o2]; simp
        simp only [e] at ne ⊢
        have hu : vi = vs.val[out1.val.length]'hv := by rw [hvi']; simp [hi1]
        rw [hu] at hsv
        exact src_val_lane hsv nov2 bound2
          (fun v j hv ne => Nat.lt_of_lt_of_le (inA0 v j hv ne) pre01.length_le)
          (fun v j hv ne => by rw [laneOf_prefix pre01 (inA0 v j hv ne)]; exact lanes0 v j hv ne) dchk ne
    · simp at step
  · rintro ⟨ar1, out1, i1⟩ ⟨out2, ar2⟩ ⟨hi1, hle, inv1⟩ step
    simp only at hi1 hle inv1 ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop.body at step
    dsimp only at step
    split at step
    · bindv step as vi with hvi
      bindv step as ⟨i2, ar3⟩ with hsv
      bindv step as out3 with hpush
      bindv step as i3 with hi3
      simp at step
    · rename_i hge
      have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj st
      refine ⟨inv1, ?_⟩
      have : vs.val.length ≤ i1.val := by simpa using hge
      omega

/-- The symbols `syms` returns have the lanes of the operands' declared types. -/
theorem syms_lanes {ar ar1 : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {vs : Slice ssa.ValId} {args : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps vs = ok (args, ar1)) (nov : ar1.overflow = false)
    (bound : (absArena ar1).length < NONE) (hn : BeamcCore.CertCheck.certcheck_mach.path_check.has_none args.deref = ok false)
    (inA0 : ∀ (v : ssa.ValId) (j : Nat), (envOf ps)[v.val]? = some j → j ≠ NONE → j < (absArena ar).length)
    (lanes0 : ∀ (v : ssa.ValId) (j : Nat), (envOf ps)[v.val]? = some j → j ≠ NONE →
      (laneOf f (absArena ar) j).map valTypeCode = (valType f v).map valTypeCode)
    (dchk : ∀ ins (d : ssa.ValId) n, baseRecipe f ins [] = .pure d (.leaf n) → DstChecked f ins) :
    (∀ a ∈ args.val, a.val < (absArena ar1).length) ∧ args.val.length = vs.val.length ∧
      ArgLanes f (absArena ar1) vs.val (args.val.map (·.val)) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at h
  have init : SymsLanes f ar vs.val ar [] :=
    ⟨id, fun _ _ => ⟨List.prefix_refl _, fun j hj => absurd hj (by simp)⟩⟩
  obtain ⟨inv, hlen⟩ := syms_loop_lanes inA0 lanes0 dchk ar (alloc.vec.Vec.new U32) 0#usize args ar1
    (by simp [alloc.vec.Vec.new]) (by simp) (by simpa [alloc.vec.Vec.new] using init) h
  obtain ⟨-, get⟩ := inv.2 nov bound
  have nn := has_none_false hn
  refine ⟨fun a ha => ?_, hlen, fun j v hv => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact (get j hj (by omega) (nn _ (by simpa using List.getElem_mem hj))).1
  have hjv : j < vs.val.length := (List.getElem?_eq_some_iff.mp hv).1
  have hj : j < args.val.length := by omega
  have ev : vs.val[j] = v := (List.getElem?_eq_some_iff.mp hv).2
  have ha : arg (args.val.map (·.val)) j = (args.val[j]'hj).val := by
    simp [arg, List.getElem?_eq_getElem hj]
  rw [ha, ← ev]
  exact (get j hj hjv (nn _ (by simpa using List.getElem_mem hj))).2

/-- Safety carries along a resumed step. -/
theorem safeFrom_next {runtime : Runtime World} {code : Program} {s s' : State World} {tr : Trace}
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s)
    (h : BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s') :
    BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s' := by
  intro n trace t seg
  exact safe (n + 1) (tr ++ trace) t (.cons h seg)

theorem safeFrom_now {runtime : Runtime World} {code : Program} {s : State World}
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) :
    FullSsa.step runtime code s ≠ .stuck :=
  safe 0 [] s (.nil s)

theorem denote_lt {ar : Arena} {E : Env} {i : Nat} {v : FullVal} (h : denote ar E i = some v) :
    i < ar.length := by
  by_contra hn
  have e : ar[i]? = none := List.getElem?_eq_none (by omega)
  rw [denote.eq_def, e] at h
  simp at h

set_option maxHeartbeats 800000 in
theorem recipe_marker {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat}
    (h : recipe f ins args = .marker) :
    (∃ l, ins = .Line l) ∨ (∃ w, ins = .HeapCheck w) ∨ (∃ c, ins = .RedsCheck c) := by
  cases ins
  case Prim ds op pa fl =>
    cases op <;> cases fl <;> simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;> simp_all
  all_goals
    simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;> simp_all

set_option maxHeartbeats 800000 in
theorem recipe_pure_dests {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat}
    {d : ssa.ValId} {t : STree} (h : recipe f ins args = .pure d t) :
    BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins = [d] := by
  cases ins
  case Prim ds op pa fl =>
    cases op <;> cases fl <;> simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
      simp_all [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations]
  all_goals
    simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
      simp_all [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations]

set_option maxHeartbeats 800000 in
theorem recipe_fallible_shape {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat}
    {d : ssa.ValId} {t u : STree} {e : ssa.BlockId} (h : recipe f ins args = .fallible d t u e) :
    BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins = [d] ∧ ∃ o a b, u = .fails o a b := by
  refine ⟨?_, ?_⟩
  · cases ins
    case Prim ds op pa fl =>
      cases op <;> cases fl <;> simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
        simp_all [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations]
    all_goals
      simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
        (try simp only [Recipe.fallible.injEq, reduceCtorEq] at h) <;>
        (first | exact h.elim | simp_all [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations])
  · cases ins
    case Prim ds op pa fl =>
      cases op <;> cases fl <;> simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
        (try simp only [Recipe.fallible.injEq, reduceCtorEq] at h) <;>
        (first | exact h.elim | (obtain ⟨-, -, rfl, -⟩ := h; exact ⟨_, _, _, rfl⟩))
    all_goals
      simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
        (try simp only [Recipe.fallible.injEq, reduceCtorEq] at h) <;>
        (first | exact h.elim | (obtain ⟨-, -, rfl, -⟩ := h; exact ⟨_, _, _, rfl⟩))

/-- A constant row's recipe does not read its operands. -/
theorem const_recipe {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {d : ssa.ValId} {n : Node}
    (hr : baseRecipe f ins [] = .pure d (.leaf n)) (args : List Nat) :
    recipe f ins args = .pure d (.leaf n) := by
  cases ins <;> simp only [baseRecipe, boxT] at hr <;> (repeat' split at hr) <;>
    simp_all [recipe, extRecipe, baseRecipe]

theorem realized_fails_lt {ar ar' : Arena} {o : Nat} {a b : STree} {j : Nat}
    (h : Realized ar (.fails o a b) ar' j) : j < ar'.length := by
  cases h with
  | fails _ _ ir => exact (List.getElem?_eq_some_iff.mp ir.get).1

theorem denote_fails_node {ar : Arena} {E : Env} {j o a b : Nat}
    (h : ar[j]? = some (.fails o a b)) : denote ar E j = none := by
  rw [denote.eq_def, h]

theorem realized_fails_get {ar ar' : Arena} {o : Nat} {a b : STree} {j : Nat}
    (h : Realized ar (.fails o a b) ar' j) : ∃ o' a' b', ar'[j]? = some (.fails o' a' b') := by
  cases h with
  | fails _ _ ir => exact ⟨_, _, _, ir.get⟩

theorem rel_pure {ar ar' : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {syms : List Nat}
    {s3 : ssa_sym.ssa.InstrSym} {vi : ssa.ValId} {i1 : U32}
    (rel : InstrSymR ar f ins syms ar' (absInstrSym s3)) (hk : s3.kind = .Pure)
    (hd : s3.defs.val = [(vi, i1)]) :
    ∃ t, recipe f ins syms = .pure vi t ∧ Realized ar t ar' i1.val := by
  have RR := rel.2.resolve_left (by simp [absInstrSym, absKind, hk])
  cases hrc : recipe f ins syms <;> rw [hrc] at RR <;> simp only [RecipeR] at RR
  case pure d t =>
    obtain ⟨i, R, e⟩ := RR
    have e2 := congrArg InstrSym.defs e
    simp [absInstrSym, hd] at e2
    obtain ⟨rfl, rfl⟩ := e2
    exact ⟨t, rfl, R⟩
  all_goals (exfalso; simp_all [absInstrSym, absKind, InstrSym.other])

theorem rel_fallible {ar ar' : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {syms : List Nat}
    {s3 : ssa_sym.ssa.InstrSym} {vi : ssa.ValId} {i1 : U32}
    (rel : InstrSymR ar f ins syms ar' (absInstrSym s3)) (hk : s3.kind = .Fallible)
    (hd : s3.defs.val = [(vi, i1)]) :
    ∃ t u e mid, recipe f ins syms = .fallible vi t u e ∧ Realized ar t mid i1.val ∧
      Realized mid u ar' s3.fails.val := by
  have RR := rel.2.resolve_left (by simp [absInstrSym, absKind, hk])
  cases hrc : recipe f ins syms <;> rw [hrc] at RR <;> simp only [RecipeR] at RR
  case fallible d t u e =>
    obtain ⟨mid, i, j, R1, R2, eq⟩ := RR
    have e2 := congrArg InstrSym.defs eq
    have e3 := congrArg InstrSym.fails eq
    simp [absInstrSym, hd] at e2 e3
    obtain ⟨rfl, rfl⟩ := e2
    subst e3
    exact ⟨t, u, e, mid, rfl, R1, R2⟩
  all_goals (exfalso; simp_all [absInstrSym, absKind, InstrSym.other])

/-- A row's recipe has the value `t` and the failure check `u`: it is fallible, or a raising `Add` / `Sub` / `Mul`. -/
def Checks (rc : Recipe) (d : ssa.ValId) (t u : STree) : Prop :=
  (∃ e, rc = .fallible d t u e) ∨ rc = .raising d t u

theorem rel_checks {ar ar' : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {syms : List Nat}
    {s3 : ssa_sym.ssa.InstrSym} {vi : ssa.ValId} {i1 : U32}
    (rel : InstrSymR ar f ins syms ar' (absInstrSym s3)) (hk : s3.kind = .Fallible ∨ s3.kind = .Raising)
    (hd : s3.defs.val = [(vi, i1)]) :
    ∃ t u mid, Checks (recipe f ins syms) vi t u ∧ Realized ar t mid i1.val ∧
      Realized mid u ar' s3.fails.val := by
  rcases hk with hk | hk
  · obtain ⟨t, u, e, mid, h, R1, R2⟩ := rel_fallible rel hk hd
    exact ⟨t, u, mid, .inl ⟨e, h⟩, R1, R2⟩
  have RR := rel.2.resolve_left (by simp [absInstrSym, absKind, hk])
  cases hrc : recipe f ins syms <;> rw [hrc] at RR <;> simp only [RecipeR] at RR
  case raising d t u =>
    obtain ⟨mid, i, j, R1, R2, eq⟩ := RR
    have e2 := congrArg InstrSym.defs eq
    have e3 := congrArg InstrSym.fails eq
    simp [absInstrSym, hd] at e2 e3
    obtain ⟨rfl, rfl⟩ := e2
    subst e3
    exact ⟨t, u, mid, .inr rfl, R1, R2⟩
  all_goals (exfalso; simp_all [absInstrSym, absKind, InstrSym.other])

/-- Only a fallible row has a failure block: a raising one raises to the caller. -/
theorem fallible_of_exit {ar ar' : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {syms : List Nat}
    {s3 : ssa_sym.ssa.InstrSym} {t : ssa.BlockId} {A : Prop}
    (rel : InstrSymR ar f ins syms ar' (absInstrSym s3)) (hk : s3.kind = .Fallible ∨ (s3.kind = .Raising ∧ A))
    (hx : s3.exit = some t) : s3.kind = .Fallible := by
  rcases hk with hk | ⟨hk, -⟩
  · exact hk
  exfalso
  have RR := rel.2.resolve_left (by simp [absInstrSym, absKind, hk])
  cases hrc : recipe f ins syms <;> rw [hrc] at RR <;> simp only [RecipeR] at RR
  case raising d t u =>
    obtain ⟨mid, i, j, -, -, eq⟩ := RR
    have e := congrArg InstrSym.exit eq
    simp [absInstrSym, hx] at e
  all_goals simp_all [absInstrSym, absKind, InstrSym.other]

set_option maxHeartbeats 800000 in
/-- A raising recipe is a tagged `Add` / `Sub` / `Mul` of terms, without an overflow exit. -/
theorem recipe_raising_arith {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat} {d : ssa.ValId}
    {t u : STree} (h : recipe f ins args = .raising d t u) :
    ∃ lhs rhs, (ins = .Add d lhs rhs none ∨ ins = .Sub d lhs rhs none ∨ ins = .Mul d lhs rhs none) ∧
      hasType f d .Term = true ∧ hasType f lhs .Term = true ∧ hasType f rhs .Term = true ∧
      ∃ o, (o = OP_ADD_TERM ∨ o = OP_SUB_TERM ∨ o = OP_MUL_TERM) ∧
        t = .op o (.sym (arg args 0)) (.sym (arg args 1)) ∧ u = .fails o (.sym (arg args 0)) (.sym (arg args 1)) := by
  cases ins
  case Add dst lhs rhs ov =>
    cases ov <;> simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
      first
        | (exfalso; simp_all; done)
        | (simp only [Recipe.raising.injEq] at h
           obtain ⟨rfl, rfl, rfl⟩ := h
           exact ⟨lhs, rhs, by simp, by simp_all, by simp_all, by simp_all, _, by simp, rfl, rfl⟩)
  case Sub dst lhs rhs ov =>
    cases ov <;> simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
      first
        | (exfalso; simp_all; done)
        | (simp only [Recipe.raising.injEq] at h
           obtain ⟨rfl, rfl, rfl⟩ := h
           exact ⟨lhs, rhs, by simp, by simp_all, by simp_all, by simp_all, _, by simp, rfl, rfl⟩)
  case Mul dst lhs rhs ov =>
    cases ov <;> simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
      first
        | (exfalso; simp_all; done)
        | (simp only [Recipe.raising.injEq] at h
           obtain ⟨rfl, rfl, rfl⟩ := h
           exact ⟨lhs, rhs, by simp, by simp_all, by simp_all, by simp_all, _, by simp, rfl, rfl⟩)
  case Prim ds op pa fl =>
    exfalso
    cases op <;> cases fl <;> simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;> simp_all
  all_goals
    (exfalso
     simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;> simp_all)

theorem Checks.shape {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat} {d : ssa.ValId} {t u : STree}
    (h : Checks (recipe f ins args) d t u) :
    BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins = [d] ∧ ∃ o a b, u = .fails o a b := by
  rcases h with ⟨e, h⟩ | h
  · exact recipe_fallible_shape h
  · obtain ⟨lhs, rhs, hi, -, -, -, o, -, -, rfl⟩ := recipe_raising_arith h
    refine ⟨?_, _, _, _, rfl⟩
    rcases hi with rfl | rfl | rfl <;> rfl

theorem rel_marker {ar ar' : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {syms : List Nat}
    {s3 : ssa_sym.ssa.InstrSym} (rel : InstrSymR ar f ins syms ar' (absInstrSym s3))
    (hk : s3.kind = .Marker) : recipe f ins syms = .marker := by
  have RR := rel.2.resolve_left (by simp [absInstrSym, absKind, hk])
  cases hrc : recipe f ins syms <;> rw [hrc] at RR <;> simp only [RecipeR] at RR
  all_goals first | rfl | (exfalso; simp_all [absInstrSym, absKind, InstrSym.other])

theorem envDenote_keep {ar : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {regs : RegFile} {pos : Nat × Nat} (env : EnvDenote ar E f entry ps regs pos)
    (e1 : envOf ps' = envOf ps) (e2 : ps'.readable = ps.readable) :
    EnvDenote ar E f entry ps' regs pos := by
  obtain ⟨a, b, c, d, e⟩ := env
  exact ⟨fun v i h => a v i (e1 ▸ h), fun v h r => b v (e1 ▸ h) (e2 ▸ r), c, fun v i h => d v i (e1 ▸ h),
    fun v i h => e v i (e1 ▸ h)⟩

/-- `EnvDenote` for a walk state with fewer readable values (BRANCH-JOIN: a join row's value is
bound and unreadable). -/
theorem envDenote_unread {ar : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote ar E f entry ps regs pos) (e1 : envOf ps' = envOf ps)
    (e2 : ∀ v : Nat, ps'.readable.val[v]? = some true → ps.readable.val[v]? = some true) :
    EnvDenote ar E f entry ps' regs pos := by
  obtain ⟨a, b, c, d, e⟩ := env
  exact ⟨fun v i h => a v i (e1 ▸ h), fun v h r => b v (e1 ▸ h) (e2 _ r), c, fun v i h => d v i (e1 ▸ h),
    fun v i h => e v i (e1 ▸ h)⟩

theorem arg_lt {args : List Nat} {k : Nat} (hin : ∀ a ∈ args, a < k) {j : Nat}
    (hj : j < args.length) : arg args j < k := by
  simp only [arg, List.getElem?_eq_getElem hj, Option.getD_some]
  exact hin _ (List.getElem_mem hj)

@[simp] theorem boxT_Ok {k : Nat} {bx : Bool} {t : STree} :
    (boxT bx t).Ok k ↔ t.Ok k ∧ (bx = true → t.isAbsent = false) := by
  cases bx <;> cases t <;> simp [boxT, STree.Ok, STree.isAbsent]

set_option maxHeartbeats 800000 in
/-- Every tree of a pure / fallible recipe reads only symbols below `k` (its operands'). -/
theorem recipe_ok {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat} {k : Nat}
    (hl : (symOperands ins).length = args.length) (hin : ∀ a ∈ args, a < k) :
    (∀ d t, recipe f ins args = .pure d t → t.Ok k) ∧
    (∀ d t u e, recipe f ins args = .fallible d t u e → t.Ok k ∧ u.Ok k) := by
  have A : ∀ j, j < args.length → arg args j < k := fun j hj => arg_lt hin hj
  have L := listTree_ok (k := k) hin
  suffices h :
      (∀ d t, extRecipe f ins args = .pure d t → t.Ok k) ∧
      (∀ d t u e, extRecipe f ins args = .fallible d t u e → t.Ok k ∧ u.Ok k) by
    cases ins with
    | CallDirect _ _ _ exc =>
      exact ⟨fun _ _ hp => by cases exc <;> (simp only [recipe, extRecipe, baseRecipe] at hp; split at hp <;> cases hp),
             fun _ _ _ _ hf => by cases exc <;> (simp only [recipe, extRecipe, baseRecipe] at hf; split at hf <;> cases hf)⟩
    | Prim dsts op pargs fl =>
      cases op with
      | IsFunctionArity | HasMapFields | UpdateRecord | MapGetElements | MapPutAssoc | MapPutExact | GetException | ReRaise | NifStart =>
        exact ⟨fun _ _ hp => by simp only [recipe] at hp; (split at hp <;> (try cases fl) <;> cases hp),
               fun _ _ _ _ hf => by simp only [recipe] at hf; (split at hf <;> (try cases fl) <;> cases hf)⟩
      | _ => exact h
    | CallBif _ _ _ _ exc =>
      cases exc <;> exact ⟨fun _ _ hp => by simp [recipe] at hp, fun _ _ _ _ hf => by simp [recipe] at hf⟩
    | CallApply _ _ _ _ exc | CallFun _ _ _ exc =>
      cases exc with
      | none => exact ⟨fun _ _ hp => by simp [recipe] at hp, fun _ _ _ _ hf => by simp [recipe] at hf⟩
      | some _ => exact h
    | Send _ _ _ _ | MakeFun _ _ _ =>
      exact ⟨fun _ _ hp => by simp [recipe] at hp, fun _ _ _ _ hf => by simp [recipe] at hf⟩
    | _ => exact h
  cases ins <;> simp only [symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands] at hl <;>
    refine ⟨fun d t h => ?_, fun d t u e h => ?_⟩ <;>
    simp only [extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
    simp_all [STree.Ok, STree.isAbsent, IsLeafNode]
  all_goals (try (obtain ⟨-, rfl⟩ := h)) <;> (try (obtain ⟨-, rfl, rfl, -⟩ := h)) <;>
    simp_all [STree.Ok, STree.isAbsent, IsLeafNode] <;> (try omega)

theorem Checks.ok {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat} {d : ssa.ValId} {t u : STree} {k : Nat}
    (h : Checks (recipe f ins args) d t u) (hl : (symOperands ins).length = args.length) (hin : ∀ a ∈ args, a < k) :
    t.Ok k ∧ u.Ok k := by
  rcases h with ⟨e, h⟩ | h
  · exact (recipe_ok hl hin).2 d t u e h
  · obtain ⟨lhs, rhs, hi, -, -, -, o, -, rfl, rfl⟩ := recipe_raising_arith h
    have h2 : args.length = 2 := by rw [← hl]; rcases hi with rfl | rfl | rfl <;> rfl
    have a0 : arg args 0 < k := arg_lt hin (by omega)
    have a1 : arg args 1 < k := arg_lt hin (by omega)
    exact ⟨⟨rfl, a0, a1⟩, rfl, a0, a1⟩

theorem Checks.leavesSrc {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat} {d : ssa.ValId} {t u : STree}
    (h : Checks (recipe f ins args) d t u) : t.LeavesSrc ∧ u.LeavesSrc := by
  rcases h with ⟨e, h⟩ | h
  · exact recipe_leavesSrc.2 d t u e h
  · obtain ⟨lhs, rhs, -, -, -, -, o, -, rfl, rfl⟩ := recipe_raising_arith h
    exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩

theorem Checks.typed {f : ssa.SsaFunction} {A : Arena} {ins : ssa.SsaInstr} {args : List Nat} {d : ssa.ValId}
    {t u : STree} (h : Checks (recipe f ins args) d t u) (lanes : ArgLanes f A (symOperands ins) args)
    (dsafe : DstSafe f) (hl : (symOperands ins).length = args.length) :
    TreeTyped f A t ∧ TreeTyped f A u ∧ LaneIs f A t d := by
  rcases h with ⟨e, h⟩ | h
  · exact (recipe_typed lanes (dsafe ins args d t (.inr ⟨u, e, h⟩)) hl).2 d t u e h
  · obtain ⟨lhs, rhs, hi, td, tl, tr, o, ho, rfl, rfl⟩ := recipe_raising_arith h
    have hs : symOperands ins = [lhs, rhs] := by rcases hi with rfl | rfl | rfl <;> rfl
    have L0 := lanes 0 lhs (by rw [hs]; rfl)
    have L1 := lanes 1 rhs (by rw [hs]; rfl)
    rw [hasType_code tl] at L0
    rw [hasType_code tr] at L1
    have td := hasType_code td
    have sig : opSig o = some ([some .Term, some .Term], .Term) := by rcases ho with rfl | rfl | rfl <;> rfl
    have fit : OpFits o (laneT f A (.sym (arg args 0))) (laneT f A (.sym (arg args 1)))
        ((STree.sym (arg args 1)).isAbsent = true) := ⟨_, _, sig, L0, .inr L1⟩
    refine ⟨⟨trivial, trivial, fit⟩, ⟨trivial, trivial, fit⟩, ?_⟩
    unfold LaneIs
    rw [td, show laneT f A (.op o (.sym (arg args 0)) (.sym (arg args 1))) = some .Term by simp [laneT, sig]]
    rfl

/-- The arena after a supported `instr_sym` is well-formed. -/
theorem realized_wf_of {ar ar' : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {syms : List Nat}
    {r : InstrSym} (rel : InstrSymR ar f ins syms ar' r) (wf : ar.WF)
    (hl : (symOperands ins).length = syms.length) (hin : ∀ a ∈ syms, a < ar.length)
    (hk : r.kind ≠ .unsupported) : ar'.WF := by
  have RR := rel.2.resolve_left hk
  have ok := recipe_ok (f := f) hl hin
  cases hrc : recipe f ins syms <;> rw [hrc] at RR <;> simp only [RecipeR] at RR
  case pure d t =>
    obtain ⟨i, R, -⟩ := RR
    exact (realized_basic R wf (ok.1 d t hrc)).2.1
  case fallible d t u e =>
    obtain ⟨mid, i, j, R1, R2, -⟩ := RR
    have o := ok.2 d t u e hrc
    have b1 := realized_basic R1 wf o.1
    exact (realized_basic R2 b1.2.1 (o.2.mono b1.1.length_le)).2.1
  case raising d t u =>
    obtain ⟨mid, i, j, R1, R2, -⟩ := RR
    have o := Checks.ok (.inr hrc) hl hin
    have b1 := realized_basic R1 wf o.1
    exact (realized_basic R2 b1.2.1 (o.2.mono b1.1.length_le)).2.1
  case effect ds => rw [RR.1]; exact wf
  case marker => rw [RR.1]; exact wf
  case effectExit d e => rw [RR.1]; exact wf
  case effectExits ds e => rw [RR.1]; exact wf
  case unsupported => exact absurd RR.2 hk

theorem push_ex (v : alloc.vec.Vec ssa.ValId) (x : ssa.ValId) (h : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] :=
  (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1 (alloc.vec.Vec.push_spec v x h)

theorem push_all_ex (s : Slice ssa.ValId) (out : alloc.vec.Vec ssa.ValId)
    (fits : out.val.length + s.val.length ≤ Usize.max) :
    ∃ r, opt.ir.push_all out s = ok r ∧ r.val = out.val ++ s.val := by
  obtain ⟨r, run, val⟩ := BeamcProofs.Opt.FullPassSound.Dce.push_all_suffix s out 0#usize (by simpa using fits)
  exact ⟨r, by unfold opt.ir.push_all; exact run, by simpa using val⟩

/-- The optimizer's use scan (`opt::ir::instr_uses`, what `Sroa.PScoped` quantifies over) succeeds
wherever the verifier's does, with the same list. -/
theorem opt_uses_of_verify {ins : ssa.SsaInstr} {uses : alloc.vec.Vec ssa.ValId}
    (h : BeamcCore.Opt.ssa.verify.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    ∃ us, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us ∧ us.val = uses.val := by
  have hv := BeamcProofs.Opt.FullPassSound.Gvn.verifierInstructionUses_eq h
  have hmax := uses.property
  rw [hv] at hmax
  cases ins <;> simp only [BeamcProofs.Opt.FullPassSound.Gvn.verifierInstructionUses] at hv hmax <;>
    unfold opt.ir.instr_uses
  case ConstSmall x0 x1 => exact ⟨_, rfl, by simp_all [alloc.vec.Vec.new]⟩
  case ConstAtom x0 x1 => exact ⟨_, rfl, by simp_all [alloc.vec.Vec.new]⟩
  case ConstNil x0 => exact ⟨_, rfl, by simp_all [alloc.vec.Vec.new]⟩
  case ConstFloatBits x0 x1 => exact ⟨_, rfl, by simp_all [alloc.vec.Vec.new]⟩
  case RecvPeek x0 x1 => exact ⟨_, rfl, by simp_all [alloc.vec.Vec.new]⟩
  case RecvRemove => exact ⟨_, rfl, by simp_all [alloc.vec.Vec.new]⟩
  case RedsCheck x0 => exact ⟨_, rfl, by simp_all [alloc.vec.Vec.new]⟩
  case HeapCheck x0 => exact ⟨_, rfl, by simp_all [alloc.vec.Vec.new]⟩
  case Line x0 => exact ⟨_, rfl, by simp_all [alloc.vec.Vec.new]⟩
  case ConstLiteral x0 x1 => exact ⟨_, rfl, by simp_all [alloc.vec.Vec.new]⟩
  case BoxI64 x0 x1 =>
    obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) x1 (by simp [alloc.vec.Vec.new]; scalar_tac)
    exact ⟨v1, e1, by simp [h1, hv, alloc.vec.Vec.new]⟩
  case UnboxI64 x0 x1 x2 =>
    obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) x1 (by simp [alloc.vec.Vec.new]; scalar_tac)
    exact ⟨v1, e1, by simp [h1, hv, alloc.vec.Vec.new]⟩
  case TupleGet x0 x1 x2 =>
    obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) x1 (by simp [alloc.vec.Vec.new]; scalar_tac)
    exact ⟨v1, e1, by simp [h1, hv, alloc.vec.Vec.new]⟩
  case ConsHead x0 x1 =>
    obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) x1 (by simp [alloc.vec.Vec.new]; scalar_tac)
    exact ⟨v1, e1, by simp [h1, hv, alloc.vec.Vec.new]⟩
  case ConsTail x0 x1 =>
    obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) x1 (by simp [alloc.vec.Vec.new]; scalar_tac)
    exact ⟨v1, e1, by simp [h1, hv, alloc.vec.Vec.new]⟩
  case RecvWait t x1 =>
    cases t with
    | none => exact ⟨_, rfl, by simp_all [alloc.vec.Vec.new]⟩
    | some t =>
      obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) t (by simp [alloc.vec.Vec.new]; scalar_tac)
      exact ⟨v1, e1, by simp_all [alloc.vec.Vec.new]⟩
  case Add x0 x1 x2 x3 =>
    obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) x1 (by simp [alloc.vec.Vec.new]; scalar_tac)
    obtain ⟨v2, e2, h2⟩ := push_ex v1 x2 (by simp [h1, alloc.vec.Vec.new]; scalar_tac)
    exact ⟨v2, (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨v1, e1, e2⟩, by simp [h2, h1, hv, alloc.vec.Vec.new]⟩
  case Sub x0 x1 x2 x3 =>
    obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) x1 (by simp [alloc.vec.Vec.new]; scalar_tac)
    obtain ⟨v2, e2, h2⟩ := push_ex v1 x2 (by simp [h1, alloc.vec.Vec.new]; scalar_tac)
    exact ⟨v2, (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨v1, e1, e2⟩, by simp [h2, h1, hv, alloc.vec.Vec.new]⟩
  case Mul x0 x1 x2 x3 =>
    obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) x1 (by simp [alloc.vec.Vec.new]; scalar_tac)
    obtain ⟨v2, e2, h2⟩ := push_ex v1 x2 (by simp [h1, alloc.vec.Vec.new]; scalar_tac)
    exact ⟨v2, (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨v1, e1, e2⟩, by simp [h2, h1, hv, alloc.vec.Vec.new]⟩
  case IntDiv x0 x1 x2 x3 =>
    obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) x1 (by simp [alloc.vec.Vec.new]; scalar_tac)
    obtain ⟨v2, e2, h2⟩ := push_ex v1 x2 (by simp [h1, alloc.vec.Vec.new]; scalar_tac)
    exact ⟨v2, (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨v1, e1, e2⟩, by simp [h2, h1, hv, alloc.vec.Vec.new]⟩
  case IntRem x0 x1 x2 x3 =>
    obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) x1 (by simp [alloc.vec.Vec.new]; scalar_tac)
    obtain ⟨v2, e2, h2⟩ := push_ex v1 x2 (by simp [h1, alloc.vec.Vec.new]; scalar_tac)
    exact ⟨v2, (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨v1, e1, e2⟩, by simp [h2, h1, hv, alloc.vec.Vec.new]⟩
  case CmpEq x0 x1 x2 =>
    obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) x1 (by simp [alloc.vec.Vec.new]; scalar_tac)
    obtain ⟨v2, e2, h2⟩ := push_ex v1 x2 (by simp [h1, alloc.vec.Vec.new]; scalar_tac)
    exact ⟨v2, (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨v1, e1, e2⟩, by simp [h2, h1, hv, alloc.vec.Vec.new]⟩
  case CmpLt x0 x1 x2 =>
    obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) x1 (by simp [alloc.vec.Vec.new]; scalar_tac)
    obtain ⟨v2, e2, h2⟩ := push_ex v1 x2 (by simp [h1, alloc.vec.Vec.new]; scalar_tac)
    exact ⟨v2, (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨v1, e1, e2⟩, by simp [h2, h1, hv, alloc.vec.Vec.new]⟩
  case MakeCons x0 x1 x2 =>
    obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) x1 (by simp [alloc.vec.Vec.new]; scalar_tac)
    obtain ⟨v2, e2, h2⟩ := push_ex v1 x2 (by simp [h1, alloc.vec.Vec.new]; scalar_tac)
    exact ⟨v2, (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨v1, e1, e2⟩, by simp [h2, h1, hv, alloc.vec.Vec.new]⟩
  case Send x0 x1 x2 x3 =>
    obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) x1 (by simp [alloc.vec.Vec.new]; scalar_tac)
    obtain ⟨v2, e2, h2⟩ := push_ex v1 x2 (by simp [h1, alloc.vec.Vec.new]; scalar_tac)
    exact ⟨v2, (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨v1, e1, e2⟩, by simp [h2, h1, hv, alloc.vec.Vec.new]⟩
  case MakeTuple x0 x1 x2 =>
    obtain ⟨r, er, hr⟩ := push_all_ex (alloc.vec.Vec.deref x1) (alloc.vec.Vec.new ssa.ValId)
      (by simp [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val] <;> omega)
    exact ⟨r, er, by simp [hr, hv, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val]⟩
  case CallDirect x0 x1 x2 x3 =>
    obtain ⟨r, er, hr⟩ := push_all_ex (alloc.vec.Vec.deref x2) (alloc.vec.Vec.new ssa.ValId)
      (by simp [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val] <;> omega)
    exact ⟨r, er, by simp [hr, hv, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val]⟩
  case CallBif x0 x1 x2 x3 x4 =>
    obtain ⟨r, er, hr⟩ := push_all_ex (alloc.vec.Vec.deref x3) (alloc.vec.Vec.new ssa.ValId)
      (by simp [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val] <;> omega)
    exact ⟨r, er, by simp [hr, hv, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val]⟩
  case MakeFun x0 x1 x2 =>
    obtain ⟨r, er, hr⟩ := push_all_ex (alloc.vec.Vec.deref x2) (alloc.vec.Vec.new ssa.ValId)
      (by simp [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val] <;> omega)
    exact ⟨r, er, by simp [hr, hv, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val]⟩
  case Prim x0 x1 x2 x3 =>
    obtain ⟨r, er, hr⟩ := push_all_ex (alloc.vec.Vec.deref x2) (alloc.vec.Vec.new ssa.ValId)
      (by simp [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val] <;> omega)
    exact ⟨r, er, by simp [hr, hv, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val]⟩
  case CallFun x0 x1 x2 x3 =>
    simp only [List.length_cons] at hmax
    obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) x1 (by simp [alloc.vec.Vec.new]; scalar_tac)
    obtain ⟨r, er, hr⟩ := push_all_ex (alloc.vec.Vec.deref x2) v1
      (by simp [h1, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val] <;> omega)
    exact ⟨r, (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨v1, e1, er⟩, by simp [hr, h1, hv, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val]⟩
  case CallApply x0 x1 x2 x3 x4 =>
    simp only [List.length_cons] at hmax
    obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) x1 (by simp [alloc.vec.Vec.new]; scalar_tac)
    obtain ⟨v2, e2, h2⟩ := push_ex v1 x2 (by simp [h1, alloc.vec.Vec.new]; scalar_tac)
    obtain ⟨r, er, hr⟩ := push_all_ex (alloc.vec.Vec.deref x3) v2
      (by simp [h2, h1, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val] <;> omega)
    exact ⟨r, (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨v1, e1, (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨v2, e2, er⟩⟩,
      by simp [hr, h2, h1, hv, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val]⟩

/-- One row on stays reached (`PosEdge`'s row step). Rule 6's barrier rows and the row after a
return use it too. -/
theorem preach_row {f : ssa.SsaFunction} {b k : Nat} {blk : ssa.SsaBlock}
    (hb : f.blocks.val[b]? = some blk) (hk : k < blk.instrs.val.length)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b, k)) : BeamcProofs.Opt.Extracted.Sroa.PReach f (b, k + 1) :=
  Relation.ReflTransGen.tail reach ⟨blk, hb, Or.inl ⟨hk, rfl⟩⟩

/-- A reached row of a scoped function reads values whose definitions dominate it. -/
theorem row_scoped {f : ssa.SsaFunction} {b k : Nat} {blk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    {uses : alloc.vec.Vec ssa.ValId} (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f) (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b, k))
    (hb : f.blocks.val[b]? = some blk) (hk : blk.instrs.val[k]? = some ins)
    (hu : BeamcCore.CertCheck.ssa.verify.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    ∀ u ∈ symOperands ins, DefDominates f u (b, k) := by
  have hv1 := cc_uses_eq hu
  obtain ⟨us, hus, eq⟩ := opt_uses_of_verify (show BeamcCore.Opt.ssa.verify.instr_uses ins _ = ok uses from hu)
  intro u hu'
  rw [← hv1, ← eq] at hu'
  exact pscope b blk hb k ins us hk reach hus u hu'

/-- **`instr_sym`'s growth** on a supported row: the arena grows by src nodes, stays
well-formed and typed. -/
theorem instr_grow {A A' : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {syms : List Nat}
    {r : InstrSym} (rel : InstrSymR A f ins syms A' r) (hk : r.kind ≠ .unsupported)
    (hl : (symOperands ins).length = syms.length)
    (hin : ∀ a ∈ syms, a < A.length) (lanes : ArgLanes f A (symOperands ins) syms)
    (dsafe : DstSafe f) (bd : A'.length < NONE) :
    A <+: A' ∧ NewSrc A A' ∧ (A.WF → A'.WF ∧ (TypedOps f A → TypedOps f A')) := by
  have RR := rel.2.resolve_left hk
  have ok := recipe_ok (f := f) hl hin
  have ls := recipe_leavesSrc (f := f) (ins := ins) (args := syms)
  cases hrc : recipe f ins syms <;> rw [hrc] at RR <;> simp only [RecipeR] at RR
  case pure d t =>
    obtain ⟨i, R, -⟩ := RR
    have tok := ok.1 d t hrc
    refine ⟨realized_prefix R, realized_newSrc R (ls.1 d t hrc), fun wf => ?_⟩
    have tt := ((recipe_typed lanes (dsafe ins syms d t (.inl hrc)) hl).1 d t hrc).1
    exact ⟨(realized_basic R wf tok).2.1, fun ty => (realized_typed R wf tok tt ty bd).1⟩
  case fallible d t u e =>
    obtain ⟨mid, i, j, R1, R2, -⟩ := RR
    have o := ok.2 d t u e hrc
    have p1 := realized_prefix R1
    have p2 := realized_prefix R2
    refine ⟨p1.trans p2, NewSrc.trans p2 (realized_newSrc R1 (ls.2 d t u e hrc).1)
      (realized_newSrc R2 (ls.2 d t u e hrc).2), fun wf => ?_⟩
    have ty3 := (recipe_typed lanes (dsafe ins syms d t (.inr ⟨u, e, hrc⟩)) hl).2 d t u e hrc
    have b1 := realized_basic R1 wf o.1
    have b2 := realized_basic R2 b1.2.1 (o.2.mono p1.length_le)
    have bd1 : mid.length < NONE := Nat.lt_of_le_of_lt p2.length_le bd
    refine ⟨b2.2.1, fun ty => ?_⟩
    have t1 := (realized_typed R1 wf o.1 ty3.1 ty bd1).1
    exact (realized_typed R2 b1.2.1 (o.2.mono p1.length_le) (treeTyped_prefix p1 o.2 ty3.2.1) t1 bd).1
  case raising d t u =>
    obtain ⟨mid, i, j, R1, R2, -⟩ := RR
    have hc : Checks (recipe f ins syms) d t u := .inr hrc
    have o := hc.ok hl hin
    have p1 := realized_prefix R1
    have p2 := realized_prefix R2
    refine ⟨p1.trans p2, NewSrc.trans p2 (realized_newSrc R1 hc.leavesSrc.1)
      (realized_newSrc R2 hc.leavesSrc.2), fun wf => ?_⟩
    have ty3 := hc.typed lanes dsafe hl
    have b1 := realized_basic R1 wf o.1
    have b2 := realized_basic R2 b1.2.1 (o.2.mono p1.length_le)
    have bd1 : mid.length < NONE := Nat.lt_of_le_of_lt p2.length_le bd
    refine ⟨b2.2.1, fun ty => ?_⟩
    have t1 := (realized_typed R1 wf o.1 ty3.1 ty bd1).1
    exact (realized_typed R2 b1.2.1 (o.2.mono p1.length_le) (treeTyped_prefix p1 o.2 ty3.2.1) t1 bd).1
  case effect ds =>
    obtain ⟨rfl, -⟩ := RR
    exact ⟨List.prefix_refl _, NewSrc.refl _, fun w => ⟨w, id⟩⟩
  case marker =>
    obtain ⟨rfl, -⟩ := RR
    exact ⟨List.prefix_refl _, NewSrc.refl _, fun w => ⟨w, id⟩⟩
  case effectExit d e =>
    obtain ⟨rfl, -⟩ := RR
    exact ⟨List.prefix_refl _, NewSrc.refl _, fun w => ⟨w, id⟩⟩
  case effectExits ds e =>
    obtain ⟨rfl, -⟩ := RR
    exact ⟨List.prefix_refl _, NewSrc.refl _, fun w => ⟨w, id⟩⟩
  case unsupported =>
    exact absurd RR.2 hk

/-- A pure row's definition (`instr_sym`'s one def `(vi, i1)`, `i1 ≠ NONE`) is an arena node with
`vi`'s lane (BRANCH-JOIN: the env binding of a join row keeps the walk's lanes). -/
theorem pure_def_lane {A A' : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {syms : List Nat}
    {r : InstrSym} (rel : InstrSymR A f ins syms A' r) (hk : r.kind = .pure)
    {vi : ssa.ValId} {i1 : Nat} (hd : r.defs = [(vi, i1)]) (hne : i1 ≠ NONE)
    (hl : (symOperands ins).length = syms.length) (hin : ∀ a ∈ syms, a < A.length)
    (lanes : ArgLanes f A (symOperands ins) syms) (dsafe : DstSafe f) (bd : A'.length ≤ NONE) :
    i1 < A'.length ∧ (laneOf f A' i1).map valTypeCode = (valType f vi).map valTypeCode := by
  have RR := rel.2.resolve_left (by rw [hk]; decide)
  have ok := recipe_ok (f := f) hl hin
  cases hrc : recipe f ins syms <;> rw [hrc] at RR <;> simp only [RecipeR] at RR
  case pure d t =>
    obtain ⟨i, R, rfl⟩ := RR
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hd
    obtain ⟨rfl, rfl⟩ := hd
    have tt := ((recipe_typed lanes (dsafe ins syms d t (.inl hrc)) hl).1 d t hrc).2
    refine ⟨(realized_lt_or_none R (ok.1 d t hrc)).resolve_right hne, ?_⟩
    rw [realized_lane R bd]
    exact tt
  case fallible d t u e => obtain ⟨_, _, _, _, _, rfl⟩ := RR; simp at hk
  case raising d t u => obtain ⟨_, _, _, _, _, rfl⟩ := RR; simp at hk
  case effect ds => obtain ⟨_, rfl⟩ := RR; simp [InstrSym.other] at hk
  case marker => obtain ⟨_, rfl⟩ := RR; simp [InstrSym.other] at hk
  all_goals simp_all

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in

/-- **One `Next` row** (not taken, no barrier pair): one resumed src step with an erased trace,
`EnvDenote` one row on, the arena still well-formed; the decision it records is true. -/
theorem src_row_step (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.Opt.certfmt.PathExt} {b k : Usize}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64} {E : Env} {s : State World}
    (rows : RowsAt names code m f base entry link b.val)
    (row : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k false w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar', ps', w'))
    (noPair : ps'.next_pair = ps.next_pair)
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + k.val)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, k.val))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (uniq : UniqueDefs f)
    (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f) (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k.val))
    {Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop} (just : JustifiesFails E Ok)
    (okIns : ∀ a q n, Ok a q → Ok a { q with next_dec := n }) (okRow : Ok ar' ps)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) (dsafe : DstSafe f) (rf : RawFlow f) :
    NewDec (absArena ar') E ps ps' ∧ ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      eraseInternalEvents tr = [] ∧ s'.currentModule = m ∧
      s'.frame.point.pc = blockPc f base b.val + (k.val + 1) ∧
      EnvDenote (absArena ar') E f entry ps' s'.frame.regs (b.val, k.val + 1) ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k.val + 1) ∧ ProcKeep s s' := by
  obtain ⟨blk, ins, uses, args, ar1, hb, hk, hu, hs, nov1, hn, hec, s3, ar2, hq, nov2, tn⟩ :=
    src_row_next row noPair
  have reach' := preach_row hb (List.getElem?_eq_some_iff.mp hk).1 reach
  have huses : uses.val = symOperands ins := cc_uses_eq hu
  -- the arena chain ar ⊑ ar1 ⊑ ar2 ⊑ ar'
  obtain ⟨pre2, wfup, fails⟩ : absArena ar2 <+: absArena ar' ∧
      ((absArena ar2).WF → (absArena ar').WF) ∧
      (s3.kind = .Fallible ∨ s3.kind = .Raising → (denoteFails (absArena ar') E s3.fails.val).isSome →
        denoteFails (absArena ar') E s3.fails.val = some false) := by
    rcases tn with ⟨hk', rfl, -, -⟩ | ⟨hk', -, rfl, -, -⟩ | ⟨hk', hfa, -, vi, i0, i2, i3, i4, -, ha, hn2, hn3, hin, -, -⟩ | ⟨hk', vi, i1, d, ps1, hdv, hnd0, hj, -, -, -, -⟩
    · exact ⟨List.prefix_refl _, id, fun e => by rw [hk'] at e; rcases e with e | e <;> cases e⟩
    · exact ⟨List.prefix_refl _, id, fun e => by rw [hk'] at e; rcases e with e | e <;> cases e⟩
    · have hIR := intern_spec hin nov (by omega)
      have p := hIR.pre
      have bound2' : (absArena ar2).length < NONE := by have := p.length_le; omega
      have rel0 := instr_sym_realizes hq nov2 bound2'
      have l1' := rel0.1.length_le
      have huses0 : uses.val = symOperands ins := cc_uses_eq hu
      have pl0 : (∀ d a x, ins ≠ .Prim d .ReRaise a x) ∧ ∀ d a x, ins ≠ .Prim d .GetException a x :=
        ⟨by rintro d a x rfl; simp [funArityPrim] at hfa, by rintro d a x rfl; simp [funArityPrim] at hfa⟩
      obtain ⟨-, -, inA0, -⟩ := syms_args hs nov1 (by omega) hn env (by
        intro u hu'; rw [BeamcProofs.Ssa.deref_val, huses0] at hu'; exact row_scoped pscope reach hb hk hu u hu') wf rf (by
        intro u hu'; rw [BeamcProofs.Ssa.deref_val, huses0] at hu'
        exact rf.row blk (List.mem_of_getElem? hb) ins (List.mem_of_getElem? hk) pl0.1 u hu')
      have h2lt : i2.val < (absArena ar2).length := Nat.lt_of_lt_of_le (inA0 i2 (by simp [ha])) l1'
      have h3lt : i3.val < (absArena ar2).length := Nat.lt_of_lt_of_le (inA0 i3 (by simp [ha])) l1'
      refine ⟨p, fun wf2 => ?_, fun e => by rcases hk' with h | h <;> rw [h] at e <;> rcases e with e | e <;> cases e⟩
      rcases hIR.shape with heq | heq
      · rw [heq]; exact wf2
      · rw [heq]
        intro j o a b node
        by_cases inside : j < (absArena ar2).length
        · rw [List.getElem?_append_left inside] at node
          exact wf2 j o a b node
        · have hj : j = (absArena ar2).length := by
            rcases node with node | node <;>
            · have := (List.getElem?_eq_some_iff.mp node).1; simp at this; omega
          subst hj
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.some.injEq, absNode, BeamcCore.CertCheck.certcheck_mach.OP_IS_FUN_ARITY] at node
          rcases node with node | node
          · have ⟨_, h1, h2⟩ : o = 28673 ∧ i2.val = a ∧ i3.val = b := by
              simpa using node
            rw [← h1, ← h2]; exact ⟨h2lt, .inr h3lt⟩
          · have e : Node.fails o a b = Node.op 28673 i2.val i3.val := by
              simp at node
            cases e
    · obtain ⟨p, w2, -, d'⟩ := just _ _ _ _ _ _ _ _ _ hj nov (by omega)
      obtain ⟨n, rfl⟩ := next_dec_shape hnd0
      replace d' := d' (okIns _ _ n okRow)
      exact ⟨p, w2, fun _ hdf => (d' (.inl hdf)).resolve_right (fun e => by
        obtain ⟨t, u, mid, hrc, R1, R2⟩ := rel_checks
          (instr_sym_realizes hq nov2 (Nat.lt_of_le_of_lt p.length_le (by omega))) (hk'.imp id (·.1)) hdv
        obtain ⟨-, o, a', b', rfl⟩ := hrc.shape
        obtain ⟨o', a'', b'', hg⟩ := realized_fails_get R2
        rw [denote_fails_node ((getElem?_of_prefix p (realized_fails_lt R2)).trans hg)] at e
        cases e)⟩
  have l2 := pre2.length_le
  have bound2 : (absArena ar2).length < NONE := by omega
  have rel := instr_sym_realizes hq nov2 bound2
  have l1 := rel.1.length_le
  have bound1 : (absArena ar1).length < NONE := by omega
  have dom : ∀ u ∈ uses.deref.val, DefDominates f u (b.val, k.val) := by
    intro u hu'
    rw [BeamcProofs.Ssa.deref_val, huses] at hu'
    exact row_scoped pscope reach hb hk hu u hu'
  have plain : (∀ d a x, ins ≠ .Prim d .ReRaise a x) ∧ ∀ d a x, ins ≠ .Prim d .GetException a x := by
    rcases tn with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hfa, -⟩ | ⟨h | ⟨h, -⟩, -⟩
    · exact row_plain rel (by simp [absInstrSym, absKind, h]) (by simp [absInstrSym, absKind, h])
    · exact row_plain rel (by simp [absInstrSym, absKind, h]) (by simp [absInstrSym, absKind, h])
    · exact ⟨by rintro d a x rfl; simp [funArityPrim] at hfa, by rintro d a x rfl; simp [funArityPrim] at hfa⟩
    · exact row_plain rel (by simp [absInstrSym, absKind, h]) (by simp [absInstrSym, absKind, h])
    · exact row_plain rel (by simp [absInstrSym, absKind, h]) (by simp [absInstrSym, absKind, h])
  have nr : ∀ u ∈ uses.deref.val, ¬ RawId f u := by
    intro u hu'
    rw [BeamcProofs.Ssa.deref_val, huses] at hu'
    exact rf.row blk (List.mem_of_getElem? hb) ins (List.mem_of_getElem? hk) plain.1 u hu'
  obtain ⟨pre01, wf1, inA, ops⟩ := syms_args hs nov1 bound1 hn env dom wf rf nr
  have dchk : ∀ ins (d : ssa.ValId) n, baseRecipe f ins [] = .pure d (.leaf n) → DstChecked f ins :=
    fun ins d n hr => dsafe ins [] d _ (.inl (const_recipe hr []))
  have alanes := (syms_lanes hs nov1 bound1 hn (fun v j hv ne => (env.1 v j hv ne).1)
    env.2.2.2.1 dchk).2.2
  rw [BeamcProofs.Ssa.deref_val, huses] at ops alanes
  rw [BeamcProofs.Ssa.deref_val] at rel
  have hlen : (symOperands ins).length = (args.val.map (·.val)).length := List.Forall₂.length_eq ops
  -- the lowered row and the step
  obtain ⟨blk', rws, hb', hbe, hcode⟩ := rows
  rw [hb] at hb'
  cases hb'
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k.val ins hk
  have hat := hcode k.val rw' hrw
  have hstep : FullSsa.step runtime code s = exec runtime code s rw' :=
    step_at (by rw [at_.1, at_.2]; exact hat)
  have nc : NoCaughtEdge f base ins := (noCaught_of_unrelated hec).resolve_right (by
    rintro (⟨d0, m0, fn0, xs0, e0, rfl⟩ | ⟨d0, fn0, xs0, e0, rfl⟩)
    · rcases tn with ⟨hk', -⟩ | ⟨hk', -, -, -, vi, i1, hdefs, -⟩ | ⟨-, hfa, -⟩ | ⟨hk', vi, i1, d', ps1, hdefs, -⟩
      · have h := rel_marker rel hk'
        simp [recipe] at h
      · obtain ⟨t, h, -⟩ := rel_pure rel hk' hdefs
        simp [recipe] at h
      · simp [funArityPrim] at hfa
      · obtain ⟨t, u, mid, h, -⟩ := rel_checks rel (hk'.imp id (·.1)) hdefs
        rcases h with ⟨_, h⟩ | h <;> simp [recipe] at h
    · rcases tn with ⟨hk', -⟩ | ⟨hk', -, -, -, vi, i1, hdefs, -⟩ | ⟨-, hfa, -⟩ | ⟨hk', vi, i1, d', ps1, hdefs, -⟩
      · have h := rel_marker rel hk'
        simp only [recipe] at h; split at h <;> cases h
      · obtain ⟨t, h, -⟩ := rel_pure rel hk' hdefs
        simp only [recipe] at h; split at h <;> cases h
      · simp [funArityPrim] at hfa
      · obtain ⟨t, u, mid, h, -⟩ := rel_checks rel (hk'.imp id (·.1)) hdefs
        rcases h with ⟨_, h⟩ | h <;> (simp only [recipe] at h; split at h <;> cases h))
  have inS : ∀ a ∈ args.val.map (·.val), a < (absArena ar1).length :=
    fun a ha => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact inA x hx
  have sound := instrSymR_sound runtime code s wf1 bound2 (by omega) inS
    nc plain lowered ops literals hnames rel
  have nostuck := safeFrom_now safe
  rw [hstep] at nostuck
  have preA : absArena ar <+: absArena ar' := pre01.trans (rel.1.trans pre2)
  rcases tn with ⟨hk', rfl, rfl, rfl⟩ | ⟨hk', -, rfl, rfl, vi, i1, hdefs, hne, henv, hread, -, hkeep⟩ |
      ⟨hk', hfa, rfl, vi, i0, i2, i3, i4, hdefs, ha, hn2, hn3, hin, henv, hread, ⟨-, hkeep⟩, hft⟩ |
      ⟨hk', vi, i1, d, ps1, hdefs, hnd, hj, nov', henv, hread, -, hpush⟩
  · -- a marker row
    have hm := recipe_marker (rel_marker rel hk')
    obtain ⟨tr, s', ex, er, regs, pc, md, pk⟩ := marker_rows runtime code s hm lowered
    refine ⟨.of_eq rfl, s', tr, by rw [BeamcProofs.Top.resumeStep_next (by rw [hstep]; exact ex)], er,
      by rw [md, at_.1], by rw [pc, at_.2]; omega, ?_, realized_wf_of rel wf1 (List.Forall₂.length_eq ops) inS (by simp [absInstrSym, absKind, hk']), reach', pk⟩
    rw [regs]
    refine envDenote_skip env preA hb hk ?_ rfl rfl
    rcases hm with ⟨l, rfl⟩ | ⟨w, rfl⟩ | ⟨c, rfl⟩ <;> rfl
  · -- a pure row
    obtain ⟨t, hrc, R⟩ := rel_pure rel hk' hdefs
    have ex := sound
    unfold InstrSound at ex
    simp only [absInstrSym, absKind, hk', hdefs, List.map_cons, List.map_nil] at ex
    cases hv : denote (absArena ar') E i1.val with
    | none => rw [ex, hv] at nostuck; exact absurd rfl nostuck
    | some v =>
      rw [hv] at ex
      obtain ⟨epc, emd, eregs⟩ := advance_withRegs_pc s (s.frame.regs.write (slot entry vi) v)
      refine ⟨.of_eq (Prod.mk.inj hkeep).1, s.advance.withRegs (s.frame.regs.write (slot entry vi) v), [], by rw [BeamcProofs.Top.resumeStep_next (by rw [hstep]; exact ex)], rfl,
        by rw [emd, at_.1], by rw [epc, at_.2]; omega, ?_, realized_wf_of rel wf1 (List.Forall₂.length_eq ops) inS (by simp [absInstrSym, absKind, hk']), reach', ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩⟩
      rw [eregs]
      refine envDenote_define env preA hb hk (recipe_pure_dests hrc) uniq (denote_lt hv) hv
        hne henv hread ?_ ?_ ?_
      · intro n hr
        rw [const_recipe hr] at hrc
        cases hrc
        have := realized_denote_after E R (List.prefix_refl _) wf1 (baseRecipe_leaf hr) rfl bound2
        rw [hv] at this
        exact this.symm
      · rw [realized_lane R (by omega)]
        exact ((recipe_typed alanes (dsafe ins _ vi t (.inl hrc)) hlen).1 vi t hrc).2
      · exact rf.dst blk (List.mem_of_getElem? hb) ins (List.mem_of_getElem? hk) plain.2 vi (by rw [recipe_pure_dests hrc]; simp)
  · -- an unpaired `IsFunctionArity` primitive row
    obtain ⟨dsts, pargs, d, u0, u1, rfl, hd, hpa, hdt, hu0t, hu1t⟩ := hft
    have hIR := intern_spec hin nov (by omega)
    have hget4 : (absArena ar')[i4.val]? = some (.op 28673 i2.val i3.val) := by
      simpa [absNode, BeamcCore.CertCheck.certcheck_mach.OP_IS_FUN_ARITY] using hIR.get
    have hi4_lt : i4.val < (absArena ar').length := (List.getElem?_eq_some_iff.mp hget4).1
    have hvi_eq : vi = d := by
      have RR := rel.2.resolve_left (by rcases hk' with h | h <;> simp [absInstrSym, absKind, h])
      simp only [recipe, hd, List.length_cons, List.length_nil, Option.isNone_none, Bool.and_self,
        decide_true, ↓reduceIte, RecipeR] at RR
      obtain ⟨_, heq⟩ := RR
      have hdv : s3.defs.val.map (fun p => (p.1, p.2.val)) = [(d, NONE)] := by
        simpa [absInstrSym, hd] using congrArg InstrSym.defs heq
      rw [hdefs] at hdv
      exact (Prod.mk.inj (List.cons.inj hdv).1).1
    subst vi
    have hl : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt names f base entry
        (.Prim dsts .IsFunctionArity pargs none) link
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeAt f base entry blk k.val) =
        some (.ext (.primitive (.test (.typeTest .functionArity) false)
          [operand entry u0, operand entry u1] [slot entry d] none)) := by
      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.testPrim,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.boolRep,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation, hd, hpa, hdt]
    rw [hl, Option.some.injEq] at lowered
    subst lowered
    have hsyms : symOperands (.Prim dsts .IsFunctionArity pargs none) = [u0, u1] := by
      simp [symOperands, instrOperands, hpa]
    rw [hsyms, ha] at ops
    simp only [List.map_cons, List.map_nil] at ops
    cases ops with | cons hop0 ops1 =>
    cases ops1 with | cons hop1 _ =>
    have h2lt : i2.val < (absArena ar2).length := Nat.lt_of_lt_of_le (inA i2 (by simp [ha])) l1
    have h3lt : i3.val < (absArena ar2).length := Nat.lt_of_lt_of_le (inA i3 (by simp [ha])) l1
    have wf2 : (absArena ar2).WF :=
      realized_wf_of rel wf1 hlen inS
        (by rcases hk' with h | h <;> simp [absInstrSym, absKind, h])
    have wf' : (absArena ar').WF := by
      rcases hIR.shape with heq | heq
      · rw [heq]; exact wf2
      · intro j o a' b' hj
        by_cases hlt : j < (absArena ar2).length
        · rw [heq] at hj
          rcases hj with hj | hj
          · rw [List.getElem?_append_left hlt] at hj; exact wf2 j o a' b' (.inl hj)
          · rw [List.getElem?_append_left hlt] at hj; exact wf2 j o a' b' (.inr hj)
        · rw [heq] at hj
          have hj' : ∀ x, [absNode (ssa_sym.sym.Node.Op BeamcCore.CertCheck.certcheck_mach.OP_IS_FUN_ARITY i2 i3)][j - (absArena ar2).length]? = some x → x = .op 28673 i2.val i3.val := by
            intro x hx
            have h0 : j - (absArena ar2).length = 0 := by
              have := (List.getElem?_eq_some_iff.mp hx).1; simp at this; omega
            rw [h0] at hx
            simpa [absNode, BeamcCore.CertCheck.certcheck_mach.OP_IS_FUN_ARITY] using (Option.some.inj hx).symm
          rcases hj with hj | hj
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hj
            have e := hj' _ hj; cases e
            have h0 : j - (absArena ar2).length = 0 := by
              have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
            exact ⟨by omega, .inr (by omega)⟩
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hj
            have e := hj' _ hj; cases e
    have hd2' : denote (absArena ar') E i2.val = s.frame.regs (slot entry u0) := by
      rw [denote_prefix E (rel.1.trans pre2) i2.val (inA i2 (by simp [ha]))]
      exact hop0
    have hd3' : denote (absArena ar') E i3.val = s.frame.regs (slot entry u1) := by
      rw [denote_prefix E (rel.1.trans pre2) i3.val (inA i3 (by simp [ha]))]
      exact hop1
    cases hv2 : s.frame.regs (slot entry u0) with
    | none =>
      exfalso; apply nostuck
      simp [exec, FullSsa.execExt, FullSsa.execExtPrimitive, operand, Operand.read, hv2]
    | some v2 =>
      cases hv3 : s.frame.regs (slot entry u1) with
      | none =>
        exfalso; apply nostuck
        simp [exec, FullSsa.execExt, FullSsa.execExtPrimitive, operand, Operand.read, hv2, hv3]
      | some v3 =>
        rw [hv2] at hd2'; rw [hv3] at hd3'
        cases hchk : TypeTest.check .functionArity [v2, v3] with
        | none =>
          exfalso; apply nostuck
          simp [exec, FullSsa.execExt, FullSsa.execExtPrimitive, operand, Operand.read, hv2, hv3,
            ExtPrim.eval, Prim.eval, hchk]
        | some bv =>
          have ex : exec runtime code s
              (.ext (.primitive (.test (.typeTest .functionArity) false)
                [operand entry u0, operand entry u1] [slot entry d] none)) =
              .next [] (s.advance.withRegs (s.frame.regs.write (slot entry d) (.bool bv))) := by
            simp [exec, FullSsa.execExt, FullSsa.execExtPrimitive, operand, Operand.read, hv2, hv3,
              ExtPrim.eval, Prim.eval, hchk, FullSsa.bindResults]
            cases bv <;> rfl
          have hwf4 := wf' i4.val 28673 i2.val i3.val (.inl hget4)
          have hden4 : denote (absArena ar') E i4.val = some (.bool bv) := by
            rw [denote.eq_def, hget4]
            simp only [hd2', hd3', hwf4.1, hn3, ite_false,
              hwf4.2.resolve_left hn3, ite_true, opRow, evalOpX, extEval, hchk]
            norm_num
          obtain ⟨epc, emd, eregs⟩ := advance_withRegs_pc s (s.frame.regs.write (slot entry d) (.bool bv))
          refine ⟨.of_eq (Prod.mk.inj hkeep).1,
            s.advance.withRegs (s.frame.regs.write (slot entry d) (.bool bv)), [],
            by rw [BeamcProofs.Top.resumeStep_next (by rw [hstep]; exact ex)], rfl,
            by rw [emd, at_.1], by rw [epc, at_.2]; omega, ?_, wf', reach',
            ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩⟩
          rw [eregs]
          refine envDenote_define env preA hb hk
            (by simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations, hd]) uniq hi4_lt hden4
            (by omega) henv hread ?_ ?_ ?_
          · intro n hr
            simp only [baseRecipe, hd, hpa] at hr
            split at hr <;> cases hr
          · simp only [laneOf, hget4, opSig]; norm_num; simp [valType, hdt]
          · exact rf.dst blk (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hk) plain.2 d
              (by simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations, hd])
  · -- a fallible row, or a raising `Add` / `Sub` on its fast path, not taken
    replace hk' := hk'.imp id (·.1)
    obtain ⟨t, u, mid, hrc, R1, R2⟩ := rel_checks rel hk' hdefs
    obtain ⟨dests, o, a', b', rfl⟩ := hrc.shape
    have jlt := realized_fails_lt R2
    have ex : (denoteFails (absArena ar2) E s3.fails.val = none → exec runtime code s rw' = .stuck) ∧
        (denoteFails (absArena ar2) E s3.fails.val = some false → exec runtime code s rw' =
          match denote (absArena ar2) E i1.val with
          | some v => .next [] (s.advance.withRegs (s.frame.regs.write (slot entry vi) v))
          | none => .stuck) := by
      have ex := sound
      unfold InstrSound at ex
      rcases hk' with hk' | hk'
      · simp only [absInstrSym, absKind, hk', hdefs, List.map_cons, List.map_nil] at ex
        obtain ⟨target, -, ex⟩ := ex
        refine ⟨fun e => by rw [e] at ex; exact ex, fun e => ?_⟩
        rw [e] at ex
        rw [ex]
        cases denote (absArena ar2) E i1.val <;> rfl
      · simp only [absInstrSym, absKind, hk', hdefs, List.map_cons, List.map_nil] at ex
        refine ⟨fun e => by rw [e] at ex; exact ex, fun e => ?_⟩
        rw [e] at ex
        rw [ex]
        cases denote (absArena ar2) E i1.val <;> rfl
    have hdf : (denoteFails (absArena ar2) E s3.fails.val).isSome := by
      cases hd0 : denoteFails (absArena ar2) E s3.fails.val
      · exact absurd (ex.1 hd0) nostuck
      · rfl
    have hf : denoteFails (absArena ar2) E s3.fails.val = some false := by
      rw [← denoteFails_prefix E pre2 jlt]
      exact fails hk' (by rw [denoteFails_prefix E pre2 jlt]; exact hdf)
    replace ex := ex.2 hf
    cases hv : denote (absArena ar2) E i1.val with
    | none => rw [ex, hv] at nostuck; exact absurd rfl nostuck
    | some v =>
      rw [hv] at ex
      have ilt := denote_lt hv
      have hv' : denote (absArena ar') E i1.val = some v := by rw [denote_prefix E pre2 _ ilt]; exact hv
      obtain ⟨epc, emd, eregs⟩ := advance_withRegs_pc s (s.frame.regs.write (slot entry vi) v)
      refine ⟨.of_push hpush (.fails (by rw [denoteFails_prefix E pre2 jlt]; exact hf)),
        s.advance.withRegs (s.frame.regs.write (slot entry vi) v), [], by rw [BeamcProofs.Top.resumeStep_next (by rw [hstep]; exact ex)], rfl,
        by rw [emd, at_.1], by rw [epc, at_.2]; omega, ?_, wfup (realized_wf_of rel wf1 (List.Forall₂.length_eq ops) inS (by rcases hk' with h | h <;> simp [absInstrSym, absKind, h])), reach', ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩⟩
      rw [eregs]
      refine envDenote_define env preA hb hk dests uniq (Nat.lt_of_lt_of_le ilt l2) hv'
        (fun e => by have := Nat.lt_of_lt_of_le ilt l2; omega) henv hread ?_ ?_ ?_
      · intro n hr
        rw [const_recipe hr] at hrc
        rcases hrc with ⟨_, h⟩ | h <;> cases h
      · have tok := (hrc.ok hlen inS).1
        have pmid := realized_prefix R2
        have imid : i1.val < mid.length := by
          rcases realized_lt_or_none R1 tok with h1 | h1
          · exact h1
          · exfalso; rw [h1] at ilt; omega
        rw [laneOf_prefix (pmid.trans pre2) imid, realized_lane R1 (by have := pmid.length_le; omega)]
        exact (hrc.typed alanes dsafe hlen).2.2
      · exact rf.dst blk (List.mem_of_getElem? hb) ins (List.mem_of_getElem? hk) plain.2 vi (by rw [dests]; simp)


open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **One BRANCH-JOIN row** (`join_row … = ok (true, …)`, a `Line` marker or a pure one-def row):
one resumed src step with an erased trace, `EnvDenote` one row on (the row's value bound and
unreadable), the arena still well-formed. As `src_row_step`'s marker and pure cases. -/
theorem join_row_step (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link} {t k : Nat}
    {blk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {saved saved' : alloc.vec.Vec (Usize × U32)}
    {E : Env} {s : State World}
    (rows : RowsAt names code m f base entry link t)
    (hb : f.blocks.val[t]? = some blk) (hk : blk.instrs.val[k]? = some ins)
    (row : BeamcCore.CertCheck.certcheck_mach.path_check.join_row ar f ps ins saved = ok (true, ar', ps', saved'))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base t + k)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (t, k))
    (wf : (absArena ar).WF) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (uniq : UniqueDefs f)
    (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f) (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (t, k))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) (dsafe : DstSafe f) (rf : RawFlow f) :
    ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      eraseInternalEvents tr = [] ∧ s'.currentModule = m ∧
      s'.frame.point.pc = blockPc f base t + (k + 1) ∧
      EnvDenote (absArena ar') E f entry ps' s'.frame.regs (t, k + 1) ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (t, k + 1) ∧ ProcKeep s s' := by
  obtain ⟨uses, args, ar1, s3, hu, hs, nov1, hn, hq, nov2, tk⟩ := join_row_true row
  have reach' := preach_row hb (List.getElem?_eq_some_iff.mp hk).1 reach
  have huses : uses.val = symOperands ins := cc_uses_eq hu
  have rel := instr_sym_realizes hq nov2 (by omega)
  have l1 := rel.1.length_le
  have bound1 : (absArena ar1).length < NONE := by omega
  have dom : ∀ u ∈ uses.deref.val, DefDominates f u (t, k) := by
    intro u hu'
    rw [BeamcProofs.Ssa.deref_val, huses] at hu'
    exact row_scoped pscope reach hb hk hu u hu'
  have plain := row_plain rel (by
    rcases tk with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [absInstrSym, absKind, h])
    (by rcases tk with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [absInstrSym, absKind, h])
  have nr : ∀ u ∈ uses.deref.val, ¬ RawId f u := by
    intro u hu'
    rw [BeamcProofs.Ssa.deref_val, huses] at hu'
    exact rf.row blk (List.mem_of_getElem? hb) ins (List.mem_of_getElem? hk) plain.1 u hu'
  obtain ⟨pre01, wf1, inA, ops⟩ := syms_args hs nov1 bound1 hn env dom wf rf nr
  have dchk : ∀ ins (d : ssa.ValId) n, baseRecipe f ins [] = .pure d (.leaf n) → DstChecked f ins :=
    fun ins d n hr => dsafe ins [] d _ (.inl (const_recipe hr []))
  have alanes := (syms_lanes hs nov1 bound1 hn (fun v j hv ne => (env.1 v j hv ne).1)
    env.2.2.2.1 dchk).2.2
  rw [BeamcProofs.Ssa.deref_val, huses] at ops alanes
  rw [BeamcProofs.Ssa.deref_val] at rel
  have hlen : (symOperands ins).length = (args.val.map (·.val)).length := List.Forall₂.length_eq ops
  obtain ⟨blk', rws, hb', hbe, hcode⟩ := rows
  rw [hb] at hb'
  cases hb'
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k ins hk
  have hat := hcode k rw' hrw
  have hstep : FullSsa.step runtime code s = exec runtime code s rw' :=
    step_at (by rw [at_.1, at_.2]; exact hat)
  have nc : NoCaughtEdge f base ins := noCaught_of_edge (join_row_edge row)
  have inS : ∀ a ∈ args.val.map (·.val), a < (absArena ar1).length :=
    fun a ha => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact inA x hx
  have sound := instrSymR_sound runtime code s wf1 (by omega) (by omega) inS
    nc plain lowered ops literals hnames rel
  have nostuck := safeFrom_now safe
  rw [hstep] at nostuck
  have preA : absArena ar <+: absArena ar' := pre01.trans rel.1
  rcases tk with ⟨hk', rfl, -⟩ | ⟨hk', vi, i1, hdefs, hne, henv, -, -, hread, -⟩
  · -- a marker row
    have hm := recipe_marker (rel_marker rel hk')
    obtain ⟨tr, s', ex, er, regs, pc, md, pk⟩ := marker_rows runtime code s hm lowered
    refine ⟨s', tr, by rw [BeamcProofs.Top.resumeStep_next (by rw [hstep]; exact ex)], er,
      by rw [md, at_.1], by rw [pc, at_.2]; omega, ?_, realized_wf_of rel wf1 (List.Forall₂.length_eq ops) inS (by simp [absInstrSym, absKind, hk']), reach', pk⟩
    rw [regs]
    refine envDenote_skip env preA hb hk ?_ rfl rfl
    rcases hm with ⟨l, rfl⟩ | ⟨w, rfl⟩ | ⟨c, rfl⟩ <;> rfl
  · -- a pure row: the value bound, unreadable
    obtain ⟨t', hrc, R⟩ := rel_pure rel hk' hdefs
    have ex := sound
    unfold InstrSound at ex
    simp only [absInstrSym, absKind, hk', hdefs, List.map_cons, List.map_nil] at ex
    cases hv : denote (absArena ar') E i1.val with
    | none => rw [ex, hv] at nostuck; exact absurd rfl nostuck
    | some v =>
      rw [hv] at ex
      obtain ⟨epc, emd, eregs⟩ := advance_withRegs_pc s (s.frame.regs.write (slot entry vi) v)
      refine ⟨s.advance.withRegs (s.frame.regs.write (slot entry vi) v), [], by rw [BeamcProofs.Top.resumeStep_next (by rw [hstep]; exact ex)], rfl,
        by rw [emd, at_.1], by rw [epc, at_.2]; omega, ?_, realized_wf_of rel wf1 (List.Forall₂.length_eq ops) inS (by simp [absInstrSym, absKind, hk']), reach', ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩⟩
      rw [eregs]
      refine envDenote_unread (ps := { ps' with readable := ps.readable })
        (envDenote_define env preA hb hk (recipe_pure_dests hrc) uniq (denote_lt hv) hv
          hne henv rfl ?_ ?_ ?_) rfl hread
      · intro n hr
        rw [const_recipe hr] at hrc
        cases hrc
        have := realized_denote_after E R (List.prefix_refl _) wf1 (baseRecipe_leaf hr) rfl (by omega)
        rw [hv] at this
        exact this.symm
      · rw [realized_lane R (by omega)]
        exact ((recipe_typed alanes (dsafe ins _ vi t' (.inl hrc)) hlen).1 vi t' hrc).2
      · exact rf.dst blk (List.mem_of_getElem? hb) ins (List.mem_of_getElem? hk) plain.2 vi (by rw [recipe_pure_dests hrc]; simp)

/-- `syms` only grows the arena. -/
theorem syms_loop_prefix {f : ssa.SsaFunction} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {vs : Slice ssa.ValId}
    (ar0 : ssa_sym.sym.Arena) :
    ∀ (ar : ssa_sym.sym.Arena) (out : alloc.vec.Vec U32) (i : Usize) (out' : alloc.vec.Vec U32)
      (ar' : ssa_sym.sym.Arena),
      (ar.overflow = false → (absArena ar).length < NONE → absArena ar0 <+: absArena ar) →
      BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop ar f ps vs out i = ok (out', ar') →
      ar'.overflow = false → (absArena ar').length < NONE → absArena ar0 <+: absArena ar' := by
  intro ar out i out' ar' inv h
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : ssa_sym.sym.Arena × alloc.vec.Vec U32 × Usize) =>
      st.1.overflow = false → (absArena st.1).length < NONE → absArena ar0 <+: absArena st.1)
    (fun (r : alloc.vec.Vec U32 × ssa_sym.sym.Arena) =>
      r.2.overflow = false → (absArena r.2).length < NONE → absArena ar0 <+: absArena r.2)
    ?_ ?_ _ _ inv h
  · rintro ⟨ar1, out1, i1⟩ x' inv1 step
    simp only at inv1 ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop.body at step
    dsimp only at step
    split at step
    · bindv step as vi with hvi
      bindv step as ⟨i2, ar2⟩ with hsv
      bindv step as out2 with hpush
      bindv step as i3 with hi3
      have st := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at st
      subst st
      intro nov2 bound2
      have nov1 : ar1.overflow = false := by
        cases e : ar1.overflow
        · rfl
        · have := src_val_ov hsv e; rw [nov2] at this; cases this
      have pre12 := src_val_prefix hsv nov2 bound2
      exact (inv1 nov1 (Nat.lt_of_le_of_lt pre12.length_le bound2)).trans pre12
    · simp at step
  · rintro ⟨ar1, out1, i1⟩ ⟨out2, ar2⟩ inv1 step
    simp only at inv1 ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop.body at step
    dsimp only at step
    split at step
    · bindv step as vi with hvi
      bindv step as ⟨i2, ar3⟩ with hsv
      bindv step as out3 with hpush
      bindv step as i3 with hi3
      simp at step
    · have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj st
      exact inv1

/-- `syms` preserves `overflow = false` backwards. -/
theorem syms_loop_overflow {f : ssa.SsaFunction} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {vs : Slice ssa.ValId}
    (ar0 : ssa_sym.sym.Arena) :
    ∀ (ar : ssa_sym.sym.Arena) (out : alloc.vec.Vec U32) (i : Usize) (out' : alloc.vec.Vec U32)
      (ar' : ssa_sym.sym.Arena),
      (ar.overflow = false → ar0.overflow = false) →
      BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop ar f ps vs out i = ok (out', ar') →
      ar'.overflow = false → ar0.overflow = false := by
  intro ar out i out' ar' inv h
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : ssa_sym.sym.Arena × alloc.vec.Vec U32 × Usize) =>
      st.1.overflow = false → ar0.overflow = false)
    (fun (r : alloc.vec.Vec U32 × ssa_sym.sym.Arena) =>
      r.2.overflow = false → ar0.overflow = false)
    ?_ ?_ _ _ inv h
  · rintro ⟨ar1, out1, i1⟩ x' inv1 step
    simp only at inv1 ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop.body at step
    dsimp only at step
    split at step
    · bindv step as vi with hvi
      bindv step as ⟨i2, ar2⟩ with hsv
      bindv step as out2 with hpush
      bindv step as i3 with hi3
      have st := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at st
      subst st
      intro nov2
      have nov1 : ar1.overflow = false := by
        cases e : ar1.overflow
        · rfl
        · have := src_val_ov hsv e; rw [nov2] at this; cases this
      exact inv1 nov1
    · simp at step
  · rintro ⟨ar1, out1, i1⟩ ⟨out2, ar2⟩ inv1 step
    simp only at inv1 ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms_loop.body at step
    dsimp only at step
    split at step
    · bindv step as vi with hvi
      bindv step as ⟨i2, ar3⟩ with hsv
      bindv step as out3 with hpush
      bindv step as i3 with hi3
      simp at step
    · have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj st
      exact inv1


/-- An accepted join row only extends the arena. -/
theorem join_row_prefix_raw {f : ssa.SsaFunction} {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {ins : ssa.SsaInstr} {saved saved' : alloc.vec.Vec (Usize × U32)}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_row ar f ps ins saved = ok (true, ar', ps', saved'))
    (bound : (absArena ar').length < NONE) : absArena ar <+: absArena ar' ∧ ar'.overflow = false := by
  obtain ⟨uses, args, ar1, s3, hu, hs, nov1, hn, hq, nov, -⟩ := join_row_true h
  have pre12 := (instr_sym_realizes hq nov bound).1
  have bound1 : (absArena ar1).length < NONE := Nat.lt_of_le_of_lt pre12.length_le bound
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hs
  exact ⟨(syms_loop_prefix ar ar _ _ _ _ (fun _ _ => List.prefix_refl _) hs nov1 bound1).trans pre12, nov⟩

/-- The walk's lanes over the env of `ps` and arena `a`. -/
def EnvLanes (f : BeamcCore.Opt.ssa.SsaFunction) (a : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat), (envOf ps)[v.val]? = some i → i ≠ NONE →
    i < (absArena a).length ∧ (laneOf f (absArena a) i).map valTypeCode = (valType f v).map valTypeCode

theorem EnvLanes.grow {f : BeamcCore.Opt.ssa.SsaFunction} {a a' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} (pre : absArena a <+: absArena a') (h : EnvLanes f a ps) :
    EnvLanes f a' ps := by
  intro v i hv ne
  obtain ⟨lt, ln⟩ := h v i hv ne
  exact ⟨Nat.lt_of_lt_of_le lt pre.length_le, by rw [laneOf_prefix pre lt]; exact ln⟩

/-- A BRANCH-JOIN row (a `Line` marker or a pure one-def row) keeps the arena well formed and the
env's lanes, and leaves the literals (`join_row_ok` without the walk invariant). -/
theorem join_row_wf {f : ssa.SsaFunction}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {ins : ssa.SsaInstr} {saved saved' : alloc.vec.Vec (Usize × U32)}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_row ar f ps ins saved = ok (true, ar', ps', saved'))
    (dsafe : DstSafe f)
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (lanes : EnvLanes f ar ps) :
    (absArena ar').WF ∧ absArena ar <+: absArena ar' ∧ EnvLanes f ar' ps' ∧
      ps'.lits = ps.lits ∧ (ps'.decided, ps'.gc_epochs, ps'.lit_at, ps'.lits_ep, ps'.bars, ps'.next_bar, ps'.alive, ps'.lit_tuples) = (ps.decided, ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples) := by
  obtain ⟨uses, args, ar1, s3, hu, hs, nov1, hn, hq, -, tk⟩ := join_row_true h
  have huses : uses.val = symOperands ins := cc_uses_eq hu
  have rel := instr_sym_realizes hq nov bound
  have bound1 : (absArena ar1).length < NONE := by have := rel.1.length_le; omega
  have g01 : SGrow f ar ar1 := by
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hs
    exact syms_loop_grow ar _ _ _ _ _ (SGrow.refl f ar) hs
  obtain ⟨p01, ns01, w01⟩ := g01 nov1 bound1
  obtain ⟨inS, slen, alanes⟩ := syms_lanes hs nov1 bound1 hn (fun v i hv ne => (lanes v i hv ne).1)
    (fun v i hv ne => (lanes v i hv ne).2)
    (fun ins d n hr => dsafe ins [] d _ (.inl (const_recipe hr [])))
  rw [BeamcProofs.Ssa.deref_val, huses] at alanes
  rw [BeamcProofs.Ssa.deref_val] at rel
  have hlen : (symOperands ins).length = (args.val.map (·.val)).length := by
    rw [BeamcProofs.Ssa.deref_val, huses] at slen; simpa using slen.symm
  have inS' : ∀ x ∈ args.val.map (·.val), x < (absArena ar1).length :=
    fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact inS y hy
  have hkind : (absInstrSym s3).kind ≠ .unsupported := by
    rcases tk with ⟨hk', -⟩ | ⟨hk', -⟩ <;> simp [absInstrSym, absKind, hk']
  obtain ⟨p12, ns12, w12⟩ := instr_grow rel hkind hlen inS' alanes dsafe bound
  have wf2 : (absArena ar').WF := (w12 (w01 wf).1).1
  refine ⟨wf2, p01.trans p12, ?_⟩
  rcases tk with ⟨-, rfl, -⟩ | ⟨hk, vi, i1, hv, hne, henv, hl1, hl2, -⟩
  · exact ⟨EnvLanes.grow (p01.trans p12) lanes, rfl, rfl⟩
  refine ⟨fun v i hv' ne => ?_, hl1, hl2⟩
  rw [henv] at hv'
  by_cases e : vi.val = v.val
  · rw [← e] at hv'
    have hi : i = i1.val := by
      have h2 : ((envOf ps).set vi.val i1.val)[vi.val]? = some i := hv'
      rw [List.getElem?_set_self'] at h2
      cases hx : (envOf ps)[vi.val]? <;> simp_all
    subst hi
    have hd : (absInstrSym s3).defs = [(vi, i1.val)] := by simp [absInstrSym, hv]
    have hk' : (absInstrSym s3).kind = .pure := by simp [absInstrSym, absKind, hk]
    obtain ⟨lt, ln⟩ := pure_def_lane rel hk' hd hne hlen inS' alanes dsafe (Nat.le_of_lt bound)
    have ev : v = vi := UScalar.eq_of_val_eq e.symm
    subst ev
    exact ⟨lt, ln⟩
  · rw [List.getElem?_set_ne e] at hv'
    obtain ⟨lt, ln⟩ := lanes v i hv' ne
    exact ⟨Nat.lt_of_lt_of_le lt (p01.trans p12).length_le, by rw [laneOf_prefix (p01.trans p12) lt]; exact ln⟩


theorem ResSteps.snoc {runtime : Runtime World} {code : Program} {s s1 s2 : State World} {tr e : Trace}
    (h : ResSteps runtime code s tr s1)
    (hs : BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s1 = .next e s2) :
    ResSteps runtime code s (tr ++ e) s2 := by
  induction h with
  | refl s => simpa using ResSteps.step hs (ResSteps.refl _)
  | step h1 _ ih => rw [List.append_assoc]; exact ResSteps.step h1 (ih hs)

theorem safeFrom_resSteps {runtime : Runtime World} {code : Program} {s s' : State World} {tr : Trace}
    (h : ResSteps runtime code s tr s') :
    BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s →
      BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s' := by
  induction h with
  | refl => exact id
  | step h1 _ ih => exact fun safe => ih (safeFrom_next safe h1)

/-! ## Quiet states: what a silent src run leaves -/

/-- `ResSteps` whose every left state (each but the last) satisfies `P`. -/
inductive ResVia (P : State World → Prop) (runtime : Runtime World) (code : Program) :
    State World → Trace → State World → Prop
  | refl (s : State World) : ResVia P runtime code s [] s
  | step {s s' s'' : State World} {e es : Trace} : P s →
      BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next e s' →
      ResVia P runtime code s' es s'' → ResVia P runtime code s (e ++ es) s''

theorem ResVia.steps {P : State World → Prop} {runtime : Runtime World} {code : Program}
    {s s' : State World} {tr : Trace} (h : ResVia P runtime code s tr s') :
    ResSteps runtime code s tr s' := by
  induction h with
  | refl s => exact .refl s
  | step _ h1 _ ih => exact .step h1 ih

theorem ResVia.trans {P : State World → Prop} {runtime : Runtime World} {code : Program}
    {s s1 s2 : State World} {tr tr' : Trace} (h : ResVia P runtime code s tr s1)
    (h' : ResVia P runtime code s1 tr' s2) : ResVia P runtime code s (tr ++ tr') s2 := by
  induction h with
  | refl s => simpa using h'
  | step q h1 _ ih => rw [List.append_assoc]; exact .step q h1 (ih h')

theorem ResVia.one {P : State World → Prop} {runtime : Runtime World} {code : Program}
    {s s' : State World} {e : Trace} (q : P s)
    (h : BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next e s') :
    ResVia P runtime code s e s' := by
  simpa using ResVia.step q h (.refl s')

/-- **Two runs from one state that both stop at the first state outside `P` are the same run**
(`resumeStep` is a function). -/
theorem ResVia.det {P : State World → Prop} {runtime : Runtime World} {code : Program}
    {s s1 s2 : State World} {tr1 tr2 : Trace} (h1 : ResVia P runtime code s tr1 s1)
    (h2 : ResVia P runtime code s tr2 s2) (e1 : ¬ P s1) (e2 : ¬ P s2) : s1 = s2 ∧ tr1 = tr2 := by
  induction h1 generalizing tr2 with
  | refl s =>
    cases h2 with
    | refl => exact ⟨rfl, rfl⟩
    | step q _ _ => exact absurd q e1
  | step q hs _ ih =>
    cases h2 with
    | refl => exact absurd q e2
    | step _ hs' r =>
      rw [hs] at hs'
      cases hs'
      obtain ⟨rfl, rfl⟩ := ih r e1
      exact ⟨rfl, rfl⟩

/-- **The terminator leaves the function by a paired barrier**: a tail BIF, a dynamic tail apply, or a tail fun call.
The source waits at its row while the target makes the call and leaves its frame. -/
def LeftTerm (t : ssa.SsaTerm) : Prop :=
  (∃ m fn a, t = .TailCallBif m fn a) ∨ (∃ m fn a, t = .TailCallApply m fn a) ∨ ∃ fn a, t = .TailCallFun fn a

/-- The two rows that take a pending exception out of the frame (`ExtBlock.landing`). -/
def LandRow (ins : ssa.SsaInstr) : Prop :=
  ∃ ds op xs fl, ins = .Prim ds op xs fl ∧ (op = .GetException ∨ op = .CatchValue)

/-- A row the walk passes in silence: it has no barrier key, or is an `Add` / `Sub`; and it is no landing. -/
def QuietRow (ins : ssa.SsaInstr) : Prop :=
  (BeamcCore.CertCheck.certcheck_mach.path_check.barrier_key ins = ok none ∨ addSub ins = true ∨ funArityPrim ins = true) ∧ ¬ LandRow ins

/-- **`Quiet s`**: `s` is in module `m` at a row of `f` that pairs no barrier and is no landing (`QuietRow`: `barrier_key`
answers `none`), at an `Add` / `Sub` (which pairs one only on its slow path: a path that does is outside this
composition, `CutCtx.LinkOk.noArith`), or at the terminator of a block, not a `LeftTerm`. -/
def Quiet (f : ssa.SsaFunction) (base m : Nat) (s : State World) : Prop :=
  s.currentModule = m ∧ ∃ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk ∧
    ((∃ (k : Nat) (ins : ssa.SsaInstr), blk.instrs.val[k]? = some ins ∧
        s.frame.point.pc = blockPc f base b + k ∧
        QuietRow ins) ∨
      (s.frame.point.pc = blockPc f base b + blk.instrs.val.length ∧
        ¬ LeftTerm blk.term))

/-- `s` is where a silent run stops: at a row with a barrier key that is no `Add` / `Sub`, or at a `LeftTerm`. -/
def AtBarrier (f : ssa.SsaFunction) (base : Nat) (s : State World) : Prop :=
  ∃ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk ∧
    ((∃ (k : Nat) (ins : ssa.SsaInstr) (key : _), blk.instrs.val[k]? = some ins ∧
        s.frame.point.pc = blockPc f base b + k ∧
        BeamcCore.CertCheck.certcheck_mach.path_check.barrier_key ins = ok (some key) ∧ addSub ins = false ∧ funArityPrim ins = false) ∨
      (s.frame.point.pc = blockPc f base b + blk.instrs.val.length ∧
        LeftTerm blk.term))

/-- A PC names one position of `f`, so a barrier position is not a quiet one. -/
theorem AtBarrier.not_quiet {f : ssa.SsaFunction} {base m : Nat} {s : State World}
    (h : AtBarrier f base s) : ¬ Quiet f base m s := by
  have uniq : ∀ {b b' k k' : Nat} {blk blk' : ssa.SsaBlock}, f.blocks.val[b]? = some blk →
      f.blocks.val[b']? = some blk' → k ≤ blk.instrs.val.length → k' ≤ blk'.instrs.val.length →
      blockPc f base b + k = blockPc f base b' + k' → blk = blk' ∧ k = k' := by
    intro b b' k k' blk blk' hb hb' hk hk' e
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    obtain ⟨lt', rfl⟩ := List.getElem?_eq_some_iff.mp hb'
    obtain ⟨rfl, rfl⟩ :=
      BeamcProofs.Opt.FullPassSound.Gvn.position_eq f base lt lt' hk hk' e
    exact ⟨rfl, rfl⟩
  rintro ⟨-, b', blk', hb', q⟩
  obtain ⟨b, blk, hb, a⟩ := h
  rcases a with ⟨k, ins, key, hk, pc, hkey, hna, hnf⟩ | ⟨pc, ht⟩ <;>
    rcases q with ⟨k', ins', hk', pc', hnone, -⟩ | ⟨pc', hnt⟩
  · obtain ⟨rfl, rfl⟩ := uniq hb hb' (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hk).1)
      (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hk').1) (pc.symm.trans pc')
    rw [hk] at hk'
    cases hk'
    rcases hnone with hnone | hnone | hnone
    · rw [hkey] at hnone
      have e := Result.ok_injective hnone
      cases e
    · rw [hna] at hnone
      cases hnone
    · rw [hnf] at hnone
      cases hnone
  · have lt := (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨rfl, rfl⟩ := uniq hb hb' (Nat.le_of_lt lt) (Nat.le_refl _) (pc.symm.trans pc')
    omega
  · have lt := (List.getElem?_eq_some_iff.mp hk').1
    obtain ⟨rfl, e⟩ := uniq hb hb' (Nat.le_refl _) (Nat.le_of_lt lt) (pc.symm.trans pc')
    omega
  · obtain ⟨rfl, -⟩ := uniq hb hb' (Nat.le_refl _) (Nat.le_refl _) (pc.symm.trans pc')
    exact hnt ht

/-- **A row that pairs no barrier has no barrier key, or is an `Add` / `Sub`**: any other keyed row is an effect. And it
is no landing. -/
theorem sym_nokey {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr}
    {args : Slice U32} {s3 : ssa_sym.ssa.InstrSym}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar f ins args = ok (s3, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (hk : s3.kind = .Marker ∨ s3.kind = .Pure ∨ s3.kind = .Fallible ∨ (s3.kind = .Raising ∧ addSub ins = true)) :
    QuietRow ins := by
  have RR := (instr_sym_realizes h nov bound).2.resolve_left
    (by rcases hk with hk | hk | hk | ⟨hk, -⟩ <;> simp [absInstrSym, absKind, hk])
  have ne : ∀ ds, recipe f ins (args.val.map (·.val)) ≠ .effect ds := by
    intro ds e
    rw [e] at RR
    have e2 := congrArg InstrSym.kind RR.2
    rcases hk with hk | hk | hk | ⟨hk, -⟩ <;> simp [absInstrSym, absKind, hk] at e2
  have nx : ∀ d x, recipe f ins (args.val.map (·.val)) ≠ .effectExit d x := by
    intro d x e
    rw [e] at RR
    have e2 := congrArg InstrSym.kind RR.2
    rcases hk with hk | hk | hk | ⟨hk, -⟩ <;> simp [absInstrSym, absKind, hk] at e2
  have nxs : ∀ ds x, recipe f ins (args.val.map (·.val)) ≠ .effectExits ds x := by
    intro ds x e
    rw [e] at RR
    have e2 := congrArg InstrSym.kind RR.2
    rcases hk with hk | hk | hk | ⟨hk, -⟩ <;> simp [absInstrSym, absKind, hk] at e2
  have nu : recipe f ins (args.val.map (·.val)) ≠ .unsupported := by
    intro e
    rw [e] at RR
    have e2 : (absInstrSym s3).kind = .unsupported := RR.2
    rcases hk with hk | hk | hk | ⟨hk, -⟩ <;> simp [absInstrSym, absKind, hk] at e2
  refine ⟨?_, ?_⟩
  swap
  · -- a landing is no row the walk passes: it has no recipe but an effect's
    rintro ⟨ds, op, xs, fl, rfl, hop⟩
    rcases hop with rfl | rfl
    · rcases recipe_raw_prim (f := f) (d := ds) (a := xs) (x := fl) (args := args.val.map (·.val)) (.inr rfl) with e | e
      · exact nu e
      · exact ne _ e
    · refine nu ?_
      simp only [recipe, extRecipe, baseRecipe]
      repeat' split
      all_goals first | rfl | simp_all
  cases ins
  case Prim dsts op pa fl =>
    cases fl with
    | some e =>
      left
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym at h
      simp only [Std.bind_ok] at h
      obtain ⟨b, hb, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b with
      | true =>
        exfalso
        obtain ⟨hbo, cases_⟩ := prim_defs_ok_spec hb
        have hop : op = .MapGetElements := hbo rfl
        subst hop
        rcases cases_ with h' | h' | h' | ⟨-, hge, hl⟩ | h' | h' | h' | h'
        · simp_all
        · simp_all
        · simp_all
        · rw [BeamcProofs.Ssa.deref_val] at hge hl
          exact nxs dsts.val e (by simp [recipe, hge, hl])
        all_goals simp_all
      | false =>
        cases op <;> try (unfold BeamcCore.CertCheck.certcheck_mach.path_check.barrier_key; dsimp only; rw [hb]; simp; done)
        · exfalso
          simp only [recipe, extRecipe, baseRecipe] at ne nu
          cases hd : dsts.val with
          | nil => exact nu (by simp [hd])
          | cons d ds =>
            cases ds with
            | nil => exact ne [d] (by simp [hd])
            | cons d2 ds2 => exact nu (by simp [hd])
    | none =>
      left
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym at h
      simp only [Std.bind_ok] at h
      obtain ⟨b, hb, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b with
      | false =>
        cases op <;> try (unfold BeamcCore.CertCheck.certcheck_mach.path_check.barrier_key; dsimp only; rw [hb]; simp; done)
        · exfalso
          simp only [recipe, extRecipe, baseRecipe] at ne nu
          cases hd : dsts.val with
          | nil => exact nu (by simp [hd])
          | cons d ds =>
            cases ds with
            | nil => exact ne [d] (by simp [hd])
            | cons d2 ds2 => exact nu (by simp [hd])
      | true =>
        exfalso
        rcases (prim_defs_ok_spec hb).2 with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨⟨_, _, _, rfl⟩, hl⟩ | ⟨rfl, hge, hl⟩ |
            ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩
        · rw [BeamcProofs.Ssa.deref_val] at hl; exact ne dsts.val (by simp [recipe, hl])
        · rw [BeamcProofs.Ssa.deref_val] at hl; exact ne dsts.val (by simp [recipe, hl])
        · rw [BeamcProofs.Ssa.deref_val] at hl; exact ne dsts.val (by simp [recipe, hl])
        · rw [BeamcProofs.Ssa.deref_val] at hge hl; exact ne dsts.val (by simp [recipe, hge, hl])
        · rw [BeamcProofs.Ssa.deref_val] at hl; exact ne dsts.val (by simp [recipe, hl])
        · rw [BeamcProofs.Ssa.deref_val] at hl; exact ne dsts.val (by simp [recipe, hl])
        · rw [BeamcProofs.Ssa.deref_val] at hl; exact ne dsts.val (by simp [recipe, hl])
        · rw [BeamcProofs.Ssa.deref_val] at hl; exact ne dsts.val (by simp [recipe, hl])
        · rw [BeamcProofs.Ssa.deref_val] at hl; exact ne dsts.val (by simp [recipe, hl])
  case CallDirect dsts callee xs exc =>
    cases exc with
    | none =>
      exfalso
      by_cases hgt : dsts.val.length > 1
      · exact nu (by simp [recipe, extRecipe, baseRecipe, hgt])
      · exact ne dsts.val (by simp [recipe, extRecipe, baseRecipe, hgt])
    | some e =>
      cases hd : dsts.val with
      | nil => exfalso; simp [recipe, hd] at nu
      | cons d ds =>
        cases ds with
        | nil => exact (nx d e (by simp [recipe, hd])).elim
        | cons d2 ds2 => exfalso; simp [recipe, hd] at nu
  case CallBif dst md fn xs exc =>
    cases exc with
    | none => exact absurd rfl (ne [dst])
    | some e => exact absurd rfl (nx dst e)
  case CallApply dst md fn xs exc =>
    cases exc with
    | none => exact absurd rfl (ne [dst])
    | some e => exact absurd rfl nu
  case CallFun dst fn xs exc =>
    cases exc with
    | none => exact absurd rfl (ne [dst])
    | some e => exact absurd rfl nu
  case Send dst dest msg reds => exact absurd rfl (ne [dst])
  case MakeFun dst callee free => exact absurd rfl (ne [dst])
  all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact absurd rfl nu

/-- A `Next` row that pairs no barrier has no barrier key, or is an `Add` / `Sub`. -/
theorem src_row_quiet {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize} {w w' : U64} {E : Env}
    (row : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k false w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar', ps', w'))
    (noPair : ps'.next_pair = ps.next_pair) {Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (just : JustifiesFails E Ok) (bound : (absArena ar').length < NONE) :
    ∃ blk ins, f.blocks.val[b.val]? = some blk ∧ blk.instrs.val[k.val]? = some ins ∧
      QuietRow ins := by
  obtain ⟨blk, ins, uses, args, ar1, hb, hk, -, -, -, -, -, s3, ar2, hq, nov2, tn⟩ :=
    src_row_next row noPair
  refine ⟨blk, ins, hb, hk, ?_⟩
  rcases tn with ⟨k3, rfl, -, -⟩ | ⟨k3, -, rfl, -, -⟩ | ⟨-, hfa, -⟩ | ⟨k3, vi, i1, d, ps1, -, -, hj, nov', -, -⟩
  · exact sym_nokey hq nov2 bound (.inl k3)
  · exact sym_nokey hq nov2 bound (.inr (.inl k3))
  · refine ⟨.inr (.inr hfa), ?_⟩
    rintro ⟨ds, op, xs, fl, rfl, hop⟩
    rcases hop with rfl | rfl <;> simp [funArityPrim] at hfa
  · exact sym_nokey hq nov2
      (Nat.lt_of_le_of_lt (just _ _ _ _ _ _ _ _ _ hj nov' bound).1.length_le bound) (.inr (.inr k3))

/-- A taken failure row that pairs no barrier has no barrier key, or is an `Add` / `Sub`. -/
theorem src_taken_quiet {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize} {w w' : U64} {E : Env}
    {t : U32} {a : alloc.vec.Vec U32}
    (row : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k true w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Left t a, ar', ps', w'))
    (noPair : ps'.next_pair = ps.next_pair)
    {Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (just : JustifiesFails E Ok) (bound : (absArena ar').length < NONE) :
    ∃ blk ins, f.blocks.val[b.val]? = some blk ∧ blk.instrs.val[k.val]? = some ins ∧
      QuietRow ins := by
  obtain ⟨blk, ins, uses, args, ar1, hb, hk, -, -, -, -, -, s3, ar2, hq, nov2, tk, -⟩ :=
    src_row_taken row
  replace tk := tk.resolve_right (by
    rintro (e | ⟨-, -, _, _, _, ps1, _, -, hp, -, hbo⟩)
    · exact takenExc_pairs e noPair
    · have h1 := pair_barrier_next hp
      have h2 : ps'.next_pair = ps1.next_pair := by
        rcases hbo with ⟨-, hbo⟩ | ⟨-, hbo⟩
        · exact prim_bo_row_next_pair hbo
        · exact bs_start_bo_row_next_pair hbo
      have h2v := congrArg (·.val) h2
      have h3 := congrArg (·.val) noPair
      omega)
  obtain ⟨k3, vi, i1, d, ps1, -, -, hj, nov', -⟩ := tk
  exact ⟨blk, ins, hb, hk, sym_nokey hq nov2
    (Nat.lt_of_le_of_lt (just _ _ _ _ _ _ _ _ _ hj nov' bound).1.length_le bound) (.inr (.inr k3))⟩

/-- At the terminator of a block whose edges stay in the function, a state is quiet. -/
theorem quiet_term {f : ssa.SsaFunction} {base m b : Nat} {blk : ssa.SsaBlock} {s : State World}
    (hb : f.blocks.val[b]? = some blk)
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b + blk.instrs.val.length)
    (hj : ¬ LeftTerm blk.term) : Quiet f base m s :=
  ⟨at_.1, b, blk, hb, .inr ⟨at_.2, hj⟩⟩

/-- A `Jump` / `Branch` is no `LeftTerm`. -/
theorem goto_not_bif {t : ssa.SsaTerm}
    (hj : (∃ d a, t = .Jump d a) ∨ ∃ c t1 a1 t2 a2, t = .Branch c t1 a1 t2 a2) :
    ¬ LeftTerm t := by
  rcases hj with ⟨d, a, rfl⟩ | ⟨c, t1, a1, t2, a2, rfl⟩ <;>
    rintro (⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩) <;> cases e

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **BRANCH-JOIN, the true successor's rows** (`join_cond`'s first loop, every row a join row):
resumed src steps with an erased trace from row `k` to the terminator of block `t`, `EnvDenote`
carried along. -/
theorem join_rows_walk (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link} {t : Usize}
    {blk : ssa.SsaBlock} {E : Env}
    (rows : RowsAt names code m f base entry link t.val) (hb : f.blocks.val[t.val]? = some blk)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (uniq : UniqueDefs f) (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f) (dsafe : DstSafe f)
    {s0 : State World} {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {saved saved' : alloc.vec.Vec (Usize × U32)} {k : Usize}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop0 ar f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types ps t saved true k = ok (ar', ps', saved', true))
    (start : s0.currentModule = m ∧ s0.frame.point.pc = blockPc f base t.val + k.val ∧
      EnvDenote (absArena ar) E f entry ps s0.frame.regs (t.val, k.val) ∧ (absArena ar).WF ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s0 ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, k.val) ∧ k.val ≤ blk.instrs.val.length)
    (bound : (absArena ar').length + 4 < NONE) (rf : RawFlow f) :
    ∃ s' tr, ResVia (Quiet f base m) runtime code s0 tr s' ∧ eraseInternalEvents tr = [] ∧ s'.currentModule = m ∧
      s'.frame.point.pc = blockPc f base t.val + blk.instrs.val.length ∧
      EnvDenote (absArena ar') E f entry ps' s'.frame.regs (t.val, blk.instrs.val.length) ∧
      (absArena ar').WF ∧ BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, blk.instrs.val.length) ∧
      ProcKeep s0 s' := by
  let Here : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Nat → Prop := fun a q kk =>
    (absArena a).length + 4 < NONE →
      ∃ s tr, ResVia (Quiet f base m) runtime code s0 tr s ∧ eraseInternalEvents tr = [] ∧ s.currentModule = m ∧
        s.frame.point.pc = blockPc f base t.val + kk ∧
        EnvDenote (absArena a) E f entry q s.frame.regs (t.val, kk) ∧ (absArena a).WF ∧
        BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s ∧
        BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, kk) ∧ ProcKeep s0 s ∧ kk ≤ blk.instrs.val.length
  suffices H : (true = true → Here ar' ps' blk.instrs.val.length) by
    obtain ⟨s', tr, R, er, md, pc, env, wf, -, reach, pk, -⟩ := H rfl bound
    exact ⟨s', tr, R, er, md, pc, env, wf, reach, pk⟩
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × alloc.vec.Vec (Usize × U32) × Bool × Usize) =>
      st.2.2.2.1 = true → Here st.1 st.2.1 st.2.2.2.2.val)
    (fun (r : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × alloc.vec.Vec (Usize × U32) × Bool) =>
      r.2.2.2 = true → Here r.1 r.2.1 blk.instrs.val.length) ?_ ?_ _ _
    (fun _ _ => ⟨s0, [], .refl _, rfl, start.1, start.2.1, start.2.2.1, start.2.2.2.1, start.2.2.2.2.1,
      start.2.2.2.2.2.1, .refl _, start.2.2.2.2.2.2⟩) h
  · rintro ⟨ar1, ps1, sv1, ok1, k1⟩ x' I1 step
    dsimp only at step
    rcases join_loop0_body step with ⟨ar2, ps2, sv2, ok2, k2, ex, hok1, hk2, sb, si, hsb, hsi, hj⟩ | ⟨e, -⟩
    · cases ex
      intro hok2 bound2'
      have bound2 : (absArena ar2).length + 4 < NONE := bound2'
      have hok2' : ok2 = true := hok2
      subst hok2'
      rw [hb] at hsb
      cases hsb
      obtain ⟨pre12, -⟩ := join_row_prefix_raw hj (by omega)
      obtain ⟨s, tr, R, er, md, pc, env, wf, safe, reach, pk, -⟩ :=
        I1 hok1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right pre12.length_le 4) bound2)
      obtain ⟨s', tr', hs, er', md', pc', env', wf', reach', pk'⟩ :=
        join_row_step runtime code names rows hb hsi hj ⟨md, pc⟩ env wf bound2 literals hnames
          uniq pscope reach safe dsafe rf
      have klt := (List.getElem?_eq_some_iff.mp hsi).1
      have qs : Quiet f base m s := by
        obtain ⟨_, _, _, _, -, -, -, -, hq, nov2, tk⟩ := join_row_true hj
        exact ⟨md, _, blk, hb, .inl ⟨k1.val, si, hsi, pc, sym_nokey hq nov2 (by omega)
          (by rcases tk with ⟨h, -⟩ | ⟨h, -⟩
              · exact .inl h
              · exact .inr (.inl h))⟩⟩
      refine ⟨s', tr ++ tr', R.trans (.one qs hs), by rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, er, er']; rfl,
        md', by rw [pc', hk2], by rw [hk2]; exact env', wf', safeFrom_next safe hs,
        by rw [hk2]; exact reach', pk.trans pk', by rw [hk2]; omega⟩
    · cases e
  · rintro ⟨ar1, ps1, sv1, ok1, k1⟩ r I1 step
    dsimp only at step
    rcases join_loop0_body step with ⟨ar2, ps2, sv2, ok2, k2, e, -⟩ | ⟨e, hend⟩
    · cases e
    · cases e
      intro hok bound1
      have hok' : ok1 = true := hok
      obtain ⟨s, tr, R, er, md, pc, env, wf, safe, reach, pk, kle'⟩ := I1 hok' bound1
      have kle : k1.val ≤ blk.instrs.val.length := kle'
      rcases hend with hf | ⟨sb, hsb, hle⟩
      · rw [hok'] at hf; cases hf
      rw [hb] at hsb
      cases hsb
      have e : k1.val = blk.instrs.val.length := by omega
      rw [e] at pc env reach
      exact ⟨s, tr, R, er, md, pc, env, wf, safe, reach, pk, le_refl _⟩


/-! ## BRANCH-JOIN: what the join leaves of the walk state -/

/-- `join_cond`'s first loop from `ps0`: readable only shrinks; every saved index is bound,
unreadable and in range; every other value keeps its binding. -/
def L0Shape (ps0 ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (saved : alloc.vec.Vec (Usize × U32)) : Prop :=
  (∀ v : Nat, ps.readable.val[v]? = some true → ps0.readable.val[v]? = some true) ∧
  (∀ x ∈ saved.val, ps.readable.val[x.1.val]? ≠ some true ∧ x.1.val < (envOf ps).length) ∧
  (∀ v : Nat, (∀ x ∈ saved.val, x.1.val ≠ v) → (envOf ps)[v]? = (envOf ps0)[v]?) ∧
  (envOf ps).length = (envOf ps0).length ∧ ps.lits = ps0.lits ∧ (ps.decided, ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples) = (ps0.decided, ps0.gc_epochs, ps0.lit_at, ps0.lits_ep, ps0.bars, ps0.next_bar, ps0.alive, ps0.lit_tuples)

/-- After the join, from `ps0`: readable only shrinks, and every value keeps its binding or is
unbound and unreadable. -/
def JoinShape (ps0 ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  (∀ v : Nat, ps.readable.val[v]? = some true → ps0.readable.val[v]? = some true) ∧
  ∀ v : Nat, (envOf ps)[v]? = (envOf ps0)[v]? ∨
    ((envOf ps)[v]? = some NONE ∧ ps.readable.val[v]? ≠ some true)

theorem L0Shape.start (ps0 : BeamcCore.CertCheck.certcheck_mach.path_check.P) : L0Shape ps0 ps0 (alloc.vec.Vec.new _) :=
  ⟨fun _ h => h, by simp [alloc.vec.Vec.new], fun _ _ => rfl, rfl, rfl, rfl⟩

theorem join_row_shape {f : ssa.SsaFunction} {ar ar' : ssa_sym.sym.Arena} {ps0 ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {ins : ssa.SsaInstr} {saved saved' : alloc.vec.Vec (Usize × U32)}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_row ar f ps ins saved = ok (true, ar', ps', saved')) (sh : L0Shape ps0 ps saved) :
    L0Shape ps0 ps' saved' := by
  obtain ⟨_, _, _, _, -, -, -, -, -, -, tk⟩ := join_row_true h
  rcases tk with ⟨-, rfl, rfl⟩ | ⟨-, vi, i1, -, -, henv, hl1, hl2, hread, hrd, vlt, u, old, uv, hsv⟩
  · exact sh
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sh
  have len' : (envOf ps').length = (envOf ps).length := by rw [henv, List.length_set]
  refine ⟨fun v hv => s1 v (hread v hv), fun x hx => ?_, fun v hv => ?_, by rw [len', s4],
    hl1.trans s5, hl2.trans s6⟩
  · rw [hsv] at hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨r1, r2⟩ := s2 x hx
      refine ⟨?_, by rw [len']; exact r2⟩
      rw [hrd]
      by_cases e : vi.val = x.1.val
      · rw [← e, List.getElem?_set_self']; cases hx' : ps.readable.val[vi.val]? <;> simp
      · rw [List.getElem?_set_ne e]; exact r1
    · simp only [List.mem_singleton] at hx
      subst hx
      refine ⟨?_, by rw [len', uv]; exact vlt⟩
      rw [hrd, uv, List.getElem?_set_self']
      cases hx' : ps.readable.val[vi.val]? <;> simp
  · have hne : vi.val ≠ v := fun e => hv (u, old) (by rw [hsv]; simp) (by rw [uv, e])
    rw [henv, List.getElem?_set_ne hne]
    exact s3 v (fun x hx => hv x (by rw [hsv]; exact List.mem_append_left _ hx))

theorem join_loop0_shape {f : ssa.SsaFunction} {t : Usize} {ps0 : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {saved saved' : alloc.vec.Vec (Usize × U32)} {k : Usize}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop0 ar f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types ps t saved true k = ok (ar', ps', saved', true))
    (sh : L0Shape ps0 ps saved) : L0Shape ps0 ps' saved' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × alloc.vec.Vec (Usize × U32) × Bool × Usize) =>
      st.2.2.2.1 = true → L0Shape ps0 st.2.1 st.2.2.1)
    (fun (r : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × alloc.vec.Vec (Usize × U32) × Bool) =>
      r.2.2.2 = true → L0Shape ps0 r.2.1 r.2.2.1) ?_ ?_ _ _ (fun _ => sh) h rfl
  · rintro ⟨ar1, ps1, sv1, ok1, k1⟩ x' I1 step
    dsimp only at step
    rcases join_loop0_body step with ⟨ar2, ps2, sv2, ok2, k2, ex, hok1, -, sb, si, -, -, hj⟩ | ⟨e, -⟩
    · cases ex
      intro hok2
      have hok2' : ok2 = true := hok2
      subst hok2'
      exact join_row_shape hj (I1 hok1)
    · cases e
  · rintro ⟨ar1, ps1, sv1, ok1, k1⟩ r I1 step
    dsimp only at step
    rcases join_loop0_body step with ⟨ar2, ps2, sv2, ok2, k2, e, -⟩ | ⟨e, -⟩
    · cases e
    · cases e
      exact I1

theorem env_set_none {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {i : Usize} {z : U32} {back : U32 → alloc.vec.Vec U32}
    (hm : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i = ok (z, back)) :
    envOf { ps with env := back BeamcCore.CertCheck.ssa_sym.sym.NONE } = (envOf ps).set i.val NONE := by
  rw [alloc.vec.Vec.index_mut_slice_index] at hm
  unfold alloc.vec.Vec.index_mut_usize at hm
  obtain ⟨y, -, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hm)
  simp [envOf, alloc.vec.Vec.set_val_eq, List.map_set, none_val]

theorem join_loop1_shape {ps0 psL ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {saved : alloc.vec.Vec (Usize × U32)}
    (sh : L0Shape ps0 psL saved) (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1 psL saved 0#usize = ok ps') :
    JoinShape ps0 ps' ∧ JoinShape psL ps' := by
  -- the loop's invariant
  let I : BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize → Prop := fun st =>
    st.1.readable = psL.readable ∧ (envOf st.1).length = (envOf psL).length ∧
    (∀ v : Nat, (envOf st.1)[v]? = (envOf psL)[v]? ∨
      ((envOf st.1)[v]? = some NONE ∧ ∃ x ∈ saved.val, x.1.val = v)) ∧
    ∀ idx < st.2.val, ∀ x, saved.val[idx]? = some x → (envOf st.1)[x.1.val]? = some NONE
  suffices H : ps'.readable = psL.readable ∧ (∀ v : Nat, (envOf ps')[v]? = (envOf psL)[v]? ∨
      ((envOf ps')[v]? = some NONE ∧ ∃ x ∈ saved.val, x.1.val = v)) ∧
      ∀ x ∈ saved.val, (envOf ps')[x.1.val]? = some NONE by
    obtain ⟨er, ev, en⟩ := H
    obtain ⟨s1, s2, s3, -, -, -⟩ := sh
    have rd : ∀ v : Nat, ps'.readable.val[v]? = some true → psL.readable.val[v]? = some true :=
      fun v hv => by rw [er] at hv; exact hv
    refine ⟨⟨fun v hv => s1 v (rd v hv), fun v => ?_⟩, ⟨rd, fun v => ?_⟩⟩
    · by_cases hs : ∃ x ∈ saved.val, x.1.val = v
      · obtain ⟨x, hx, rfl⟩ := hs
        exact .inr ⟨en x hx, by rw [er]; exact (s2 x hx).1⟩
      · rcases ev v with e | ⟨-, hx⟩
        · exact .inl (e.trans (s3 v (fun x hx e' => hs ⟨x, hx, e'⟩)))
        · exact absurd hx hs
    · by_cases hs : ∃ x ∈ saved.val, x.1.val = v
      · obtain ⟨x, hx, rfl⟩ := hs
        exact .inr ⟨en x hx, by rw [er]; exact (s2 x hx).1⟩
      · rcases ev v with e | ⟨-, hx⟩
        · exact .inl e
        · exact absurd hx hs
  have slen := sh.2.1
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _ I
    (fun r : BeamcCore.CertCheck.certcheck_mach.path_check.P => r.readable = psL.readable ∧ (∀ v : Nat, (envOf r)[v]? = (envOf psL)[v]? ∨
      ((envOf r)[v]? = some NONE ∧ ∃ x ∈ saved.val, x.1.val = v)) ∧
      ∀ x ∈ saved.val, (envOf r)[x.1.val]? = some NONE) ?_ ?_ _ _
    ⟨rfl, rfl, fun v => .inl rfl, fun idx hidx => by simp at hidx⟩ h
  · rintro ⟨p, j⟩ x' ⟨i1, i2, i3, i4⟩ step
    try dsimp only at i1 i2 i3 i4
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      bindv step as ⟨u, z⟩ with hu
      bindv step as ⟨z1, back⟩ with hm
      bindv step as j2 with hj2
      have st := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at st
      subst st
      have es := env_set_none hm
      obtain ⟨ltu, eu⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hu
      have ulen : u.val < (envOf p).length := by
        have := (slen _ (List.getElem_mem ltu)).2
        rw [i2]; rw [← eu] at this; exact this
      have jv : j2.val = j.val + 1 := by
        have := UScalar.add_equiv j 1#usize; rw [hj2] at this; simp at this; omega
      refine ⟨i1, by simp only at i2 ⊢; rw [es, List.length_set]; exact i2, fun v => ?_, fun idx hidx x hx => ?_⟩
      · simp only
        rw [es]
        by_cases e : u.val = v
        · subst e
          refine .inr ⟨by rw [List.getElem?_set_self']; simp [List.getElem?_eq_getElem ulen], ?_⟩
          have hx : (saved.val[j.val]'ltu) ∈ saved.val := List.getElem_mem _
          exact ⟨_, hx, by rw [← eu]⟩
        · rw [List.getElem?_set_ne e]; exact i3 v
      · simp only at hidx ⊢
        rw [es]
        by_cases e : u.val = x.1.val
        · rw [← e, List.getElem?_set_self']; simp [List.getElem?_eq_getElem ulen]
        · rw [List.getElem?_set_ne e]
          rw [jv] at hidx
          rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hl | he
          · exact i4 idx hl x hx
          · exfalso; apply e
            rw [he, List.getElem?_eq_getElem ltu] at hx
            rw [← Option.some.inj hx, ← eu]
    · simp at step
  · rintro ⟨p, j⟩ r ⟨i1, i2, i3, i4⟩ step
    try dsimp only at i1 i2 i3 i4
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1.body at step
    dsimp only at step
    split at step
    · bindv step as ⟨u, z⟩ with hu
      bindv step as ⟨z1, back⟩ with hm
      bindv step as j2 with hj2
      simp at step
    · rename_i hge
      have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      subst st
      refine ⟨i1, i3, fun x hx => ?_⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
      have : ¬ (j < alloc.vec.Vec.len saved) := hge
      simp [alloc.vec.Vec.len] at this
      exact i4 idx (by omega) _ (List.getElem?_eq_getElem hidx)

theorem envDenote_shape {ar : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {ps0 ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote ar E f entry ps0 regs pos) (sh : JoinShape ps0 ps) :
    EnvDenote ar E f entry ps regs pos := by
  obtain ⟨a, b, c, d, e⟩ := env
  have e5 := e
  clear e
  obtain ⟨r, e⟩ := sh
  refine ⟨fun v i hv ne => ?_, fun v hv rv => ?_, c, fun v i hv ne => ?_, fun v i hv ne => ?_⟩
  · rcases e v.val with e | ⟨e, -⟩
    · exact a v i (e ▸ hv) ne
    · rw [e] at hv; cases hv; exact absurd rfl ne
  · rcases e v.val with e | ⟨-, nr⟩
    · exact b v (e ▸ hv) (r _ rv)
    · exact absurd rv nr
  · rcases e v.val with e | ⟨e, -⟩
    · exact d v i (e ▸ hv) ne
    · rw [e] at hv; cases hv; exact absurd rfl ne
  · rcases e v.val with e | ⟨e, -⟩
    · exact e5 v i (e ▸ hv) ne
    · rw [e] at hv; cases hv; exact absurd rfl ne


/-- `join_cond`'s first loop, accepted, only extends the arena. -/
theorem join_loop0_prefix {f : ssa.SsaFunction} {t : Usize}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {saved saved' : alloc.vec.Vec (Usize × U32)} {k : Usize}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop0 ar f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types ps t saved true k = ok (ar', ps', saved', true))
    (bound : (absArena ar').length < NONE) : absArena ar <+: absArena ar' := by
  suffices H : (true = true → (absArena ar').length < NONE → absArena ar <+: absArena ar') from H rfl bound
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × alloc.vec.Vec (Usize × U32) × Bool × Usize) =>
      st.2.2.2.1 = true → (absArena st.1).length < NONE → absArena ar <+: absArena st.1)
    (fun (r : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × alloc.vec.Vec (Usize × U32) × Bool) =>
      r.2.2.2 = true → (absArena r.1).length < NONE → absArena ar <+: absArena r.1) ?_ ?_ _ _
    (fun _ _ => List.prefix_refl _) h
  · rintro ⟨ar1, ps1, sv1, ok1, k1⟩ x' I1 step
    dsimp only at step
    rcases join_loop0_body step with ⟨ar2, ps2, sv2, ok2, k2, ex, hok1, -, sb, si, -, -, hj⟩ | ⟨e, -⟩
    · cases ex
      intro hok2 bound2'
      have hok2' : ok2 = true := hok2
      subst hok2'
      have bound2 : (absArena ar2).length < NONE := bound2'
      obtain ⟨pre12, -⟩ := join_row_prefix_raw hj bound2
      exact (I1 hok1 (Nat.lt_of_le_of_lt pre12.length_le bound2)).trans pre12
    · cases e
  · rintro ⟨ar1, ps1, sv1, ok1, k1⟩ r I1 step
    dsimp only at step
    rcases join_loop0_body step with ⟨ar2, ps2, sv2, ok2, k2, e, -⟩ | ⟨e, -⟩
    · cases e
    · cases e
      exact I1

/-- `join_cond`'s first loop, accepted: the arena grows, well-formed, the env's lanes kept. -/
theorem join_loop0_wf {f : ssa.SsaFunction} {t : Usize} (dsafe : DstSafe f)
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {saved saved' : alloc.vec.Vec (Usize × U32)} {k : Usize}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop0 ar f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types ps t saved true k = ok (ar', ps', saved', true))
    (wf : (absArena ar).WF) (lanes : EnvLanes f ar ps) (bound : (absArena ar').length < NONE) :
    absArena ar <+: absArena ar' ∧ (absArena ar').WF ∧ EnvLanes f ar' ps' := by
  suffices H : (true = true → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ (absArena ar').WF ∧ EnvLanes f ar' ps') from H rfl bound
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × alloc.vec.Vec (Usize × U32) × Bool × Usize) =>
      st.2.2.2.1 = true → (absArena st.1).length < NONE →
        absArena ar <+: absArena st.1 ∧ (absArena st.1).WF ∧ EnvLanes f st.1 st.2.1)
    (fun (r : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × alloc.vec.Vec (Usize × U32) × Bool) =>
      r.2.2.2 = true → (absArena r.1).length < NONE →
        absArena ar <+: absArena r.1 ∧ (absArena r.1).WF ∧ EnvLanes f r.1 r.2.1) ?_ ?_ _ _
    (fun _ _ => ⟨List.prefix_refl _, wf, lanes⟩) h
  · rintro ⟨ar1, ps1, sv1, ok1, k1⟩ x' I1 step
    dsimp only at step
    rcases join_loop0_body step with ⟨ar2, ps2, sv2, ok2, k2, ex, hok1, -, sb, si, -, -, hj⟩ | ⟨e, -⟩
    · cases ex
      intro hok2 bound2'
      have hok2' : ok2 = true := hok2
      subst hok2'
      have bound2 : (absArena ar2).length < NONE := bound2'
      obtain ⟨pre12, nov2⟩ := join_row_prefix_raw hj bound2
      obtain ⟨p01, wf1, ln1⟩ := I1 hok1 (Nat.lt_of_le_of_lt pre12.length_le bound2)
      obtain ⟨wf2, -, ln2, -, -⟩ := join_row_wf hj dsafe wf1 nov2 bound2 ln1
      exact ⟨p01.trans pre12, wf2, ln2⟩
    · cases e
  · rintro ⟨ar1, ps1, sv1, ok1, k1⟩ r I1 step
    dsimp only at step
    rcases join_loop0_body step with ⟨ar2, ps2, sv2, ok2, k2, e, -⟩ | ⟨e, -⟩
    · cases e
    · cases e
      exact I1


/-- A `Next` row only grows the arena, and leaves it not overflowed if its end is not. -/
theorem src_row_prefix {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize} {w w' : U64} {E : Env}
    (row : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k false w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar', ps', w'))
    (noPair : ps'.next_pair = ps.next_pair) {Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (just : JustifiesFails E Ok)
    (nov : ar'.overflow = false)
    (bound : (absArena ar').length < NONE) :
    absArena ar <+: absArena ar' ∧ ar.overflow = false := by
  obtain ⟨blk, ins, uses, args, ar1, hb, hk, hu, hs, nov1, hn, -, s3, ar2, hq, nov2, tn⟩ :=
    src_row_next row noPair
  have pre2 : absArena ar2 <+: absArena ar' := by
    rcases tn with ⟨-, rfl, -, -⟩ | ⟨-, -, rfl, -, -⟩ | ⟨-, -, -, vi, i0, i2, i3, i4, -, -, -, -, hin, -, -⟩ | ⟨-, vi, i1, d, ps1, -, -, hj, nov', -, -⟩
    · exact List.prefix_refl _
    · exact List.prefix_refl _
    · exact (intern_spec hin nov bound).pre
    · exact (just _ _ _ _ _ _ _ _ _ hj nov' bound).1
  have bound2 : (absArena ar2).length < NONE := Nat.lt_of_le_of_lt pre2.length_le bound
  have pre12 := (instr_sym_realizes hq nov2 bound2).1
  have bound1 : (absArena ar1).length < NONE := Nat.lt_of_le_of_lt pre12.length_le bound2
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hs
  have pre01 := syms_loop_prefix ar ar _ _ _ _ (fun _ _ => List.prefix_refl _) hs nov1 bound1
  have nov0 := syms_loop_overflow ar ar _ _ _ _ id hs nov1
  exact ⟨pre01.trans (pre12.trans pre2), nov0⟩

theorem rowsNext_prefix {f : ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt} {b : Usize}
    {E : Env} {Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop} (just : JustifiesFails E Ok) :
    ∀ {k st k' st'}, RowsNext f px b k st k' st' →
      st'.1.overflow = false → (absArena st'.1).length < NONE →
      absArena st.1 <+: absArena st'.1 ∧ st.1.overflow = false := by
  intro k st k' st' run
  induction run with
  | refl => intro nov _; exact ⟨List.prefix_refl _, nov⟩
  | step kk hk row keep noPair rest ih =>
    intro nov bound
    obtain ⟨pmid, novmid⟩ := ih nov bound
    obtain ⟨p01, nov0⟩ := src_row_prefix row noPair just novmid (Nat.lt_of_le_of_lt pmid.length_le bound)
    exact ⟨p01.trans pmid, nov0⟩

/-- **The run invariant along a row** (the owner of `Ok`, B3 / V2): a `Next` row keeps `Ok`,
for the row's input `ps` (where `justifies` runs) and, once the decision it records is true
(`NewDec`, from the row's run: `src_row_step`), for its output, given `Fin` of the arena after the row. `Fin` is what holds of every prefix of the segment's final arena (`src_rows_sound`'s
`finPre`): for B3's `Ok`, `KidsIn ∧ ArenaWF ∧ LitsIn`, which `justifies` does not keep step by step
(`Arena::intern` does not check that a child is earlier; DECIDE, 12-19). -/
def OkStep (E : Env) (Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop)
    (Fin : ssa_sym.sym.Arena → Prop) (f : ssa.SsaFunction)
    (px : BeamcCore.Opt.certfmt.PathExt) (b : Usize) : Prop :=
  ∀ a1 q1 kk w1 a2 q2 w2, BeamcCore.CertCheck.certcheck_mach.path_check.src_row a1 f px q1 b kk false w1 = ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, a2, q2, w2) →
    q2.next_pair = q1.next_pair → (absArena a1).WF →
    (∀ (v : ssa.ValId) (i : Nat), (envOf q1)[v.val]? = some i → i ≠ NONE →
      i < (absArena a1).length ∧ (laneOf f (absArena a1) i).map valTypeCode = (valType f v).map valTypeCode) →
    a2.overflow = false → (absArena a2).length + 4 < NONE → Fin a2 →
    Ok a1 q1 → Ok a2 q1 ∧ (NewDec (absArena a2) E q1 q2 → Ok a2 q2)

/-- `Ok` reads only the walk's literals (`lits`, `lit_at`, `lits_ep`), which of them precede the next unpaired
barrier (`bars`, `next_bar`), the alive leaves, the src decisions recorded (`decided`) and the epochs opened by a
collection (`gc_epochs`). -/
def OkLits (Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop) : Prop :=
  ∀ a q q', q'.lits = q.lits → (q'.decided, q'.gc_epochs, q'.lit_at, q'.lits_ep, q'.bars, q'.next_bar, q'.alive, q'.lit_tuples) = (q.decided, q.gc_epochs, q.lit_at, q.lits_ep, q.bars, q.next_bar, q.alive, q.lit_tuples) → Ok a q → Ok a q'

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **Rule 8, pure segments.** Every state the run leaves is `Quiet`, and `Ok` holds at the end. -/
theorem src_rows_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Usize} {k k' : Nat}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {E : Env} {s : State World}
    (rows : RowsAt names code m f base entry link b.val)
    (run : RowsNext f px b k (ar, ps, w) k' (ar', ps', w'))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + k)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, k))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (uniq : UniqueDefs f) (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f) (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k))
    {Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop} (just : JustifiesFails E Ok)
    {Fin : ssa_sym.sym.Arena → Prop} (finPre : ∀ a : ssa_sym.sym.Arena, a.nodes.val <+: ar'.nodes.val → Fin a)
    (okLits : OkLits Ok) (okStep : OkStep E Ok Fin f px b) (ok0 : Ok ar ps)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) (dsafe : DstSafe f) (rf : RawFlow f) :
    Ok ar' ps' ∧ ∃ s' tr, ResVia (Quiet f base m) runtime code s tr s' ∧ eraseInternalEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base b.val + k' ∧
      EnvDenote (absArena ar') E f entry ps' s'.frame.regs (b.val, k') ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k') ∧ ProcKeep s s' := by
  suffices H : ∀ {k st k' st'}, RowsNext f px b k st k' st' → ∀ s : State World,
      s.currentModule = m → s.frame.point.pc = blockPc f base b.val + k →
      EnvDenote (absArena st.1) E f entry st.2.1 s.frame.regs (b.val, k) → (absArena st.1).WF →
      BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s →
      Ok st.1 st.2.1 → BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k) →
      st'.1.overflow = false → (absArena st'.1).length + 4 < NONE →
      (∀ a : ssa_sym.sym.Arena, a.nodes.val <+: st'.1.nodes.val → Fin a) →
      Ok st'.1 st'.2.1 ∧ ∃ s' tr, ResVia (Quiet f base m) runtime code s tr s' ∧ eraseInternalEvents tr = [] ∧
        s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base b.val + k' ∧
        EnvDenote (absArena st'.1) E f entry st'.2.1 s'.frame.regs (b.val, k') ∧ (absArena st'.1).WF ∧
        BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k') ∧ ProcKeep s s' from
    H run s at_.1 at_.2 env wf safe ok0 reach nov bound finPre
  intro k st k' st' run
  induction run with
  | refl k st =>
    intro s md pc env wf _ oks rc _ _ _
    exact ⟨oks, s, [], .refl s, rfl, md, pc, env, wf, rc, .refl s⟩
  | @step k k2 ar1 ar2 ps1 ps2 ps3 w1 w2 st kk hk row keep noPair rest ih =>
    intro s md pc env wf safe oks rc nov bound fin
    obtain ⟨pmid, novmid⟩ := rowsNext_prefix just rest nov (by omega)
    have bmid : (absArena ar2).length + 4 < NONE := by
      have := pmid.length_le; simp only at this; omega
    subst hk
    have okS := okStep _ _ _ _ _ _ _ row noPair wf
      (fun v i hv ne => ⟨(env.1 v i hv ne).1, env.2.2.2.1 v i hv ne⟩) novmid bmid
      (fin _ (BeamcProofs.SsaSym.Ext.ext_prefix pmid)) oks
    obtain ⟨hnew, s1, tr1, hstep, er1, md1, pc1, env1, wf1, rc1, pk1⟩ :=
      src_row_step runtime code names rows row noPair ⟨md, pc⟩ env wf novmid bmid literals hnames
        uniq pscope rc just
        (fun a q n h => okLits a q _ rfl rfl h) okS.1 safe dsafe rf
    have env1' := envDenote_keep env1 (by simp [envOf, keep.1]) keep.2.1
    have ok1 := okLits _ _ _ keep.2.2.1 keep.2.2.2 (okS.2 hnew)
    obtain ⟨okE, s2, tr2, steps, er2, md2, pc2, env2, wf2, rc2, pk2⟩ :=
      ih s1 md1 (by rw [pc1]) env1' wf1 (safeFrom_next safe hstep) ok1 rc1 nov bound fin
    obtain ⟨blk, ins, hb, hi, nk⟩ := src_row_quiet row noPair just (by omega)
    exact ⟨okE, s2, tr1 ++ tr2, .step ⟨md, _, blk, hb, .inl ⟨_, ins, hi, pc, nk⟩⟩ hstep steps, by
      rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, er1, er2]; rfl, md2, pc2, env2, wf2, rc2, pk1.trans pk2⟩

/-! ## Terminators: the edge out of a block -/

theorem clone_u32 (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨s, copied, same⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun x _ => rfl))
  subst s
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone core.clone.CloneU32.clone v.slice) _ = _
  rw [copied, Std.bind_ok]

/-- What a `Goto` arm that left along an edge did: an unconditional edge; a branch whose taken
edge the decision justifies; or (BRANCH-JOIN, #1820) the false edge of a branch whose `cond = false`
is not justified, taken because `branch_join_step` justified the true successor's `c2 = false` on
the same false edge (`ps'` is `branch_join_step`'s, nothing pushed to `decided`). -/
def GotoOut (ar1 : ssa_sym.sym.Arena) (f : ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt)
    (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (b : Usize)
    (cond : U32) (edges : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)) (arm : U32) (w : U64)
    (tb : ssa.BlockId) (v : alloc.vec.Vec U32) (ar' : ssa_sym.sym.Arena) (ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w' : U64) : Prop :=
  ∃ e, edges.val[arm.val]? = some e ∧ e.1 = tb ∧ v = e.2 ∧
    ((cond = BeamcCore.CertCheck.ssa_sym.sym.NONE ∧ ar' = ar1 ∧ ps' = ps ∧ w' = w) ∨
     (cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE ∧ edges.val.length = 2 ∧ ∃ d ps1,
        BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = ok (some d, ps1) ∧
        (BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar1 ps1 px d cond (decide (arm = 0#u32)) w = ok (true, ar', w') ∨
         ∃ ar2 w1,
           BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar1 ps1 px d cond (decide (arm = 0#u32)) w = ok (false, ar2, w1) ∧
           ar2.overflow = false ∧
           BeamcCore.CertCheck.certcheck_mach.path_check.bool_val_justified ar2 f ps1 d cond (decide (arm = 0#u32)) w1 = ok (true, ar', w')) ∧
        ar'.overflow = false ∧ ∃ dv, alloc.vec.Vec.push ps1.decided (cond, decide (arm = 0#u32)) = ok dv ∧
          ps' = { ps1 with decided := dv }) ∨
     (cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE ∧ edges.val.length = 2 ∧ ∃ d ps1 ar2 w1 ar3 w2,
        BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = ok (some d, ps1) ∧
        BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar1 ps1 px d cond (decide (arm = 0#u32)) w = ok (false, ar2, w1) ∧
        ar2.overflow = false ∧
        BeamcCore.CertCheck.certcheck_mach.path_check.bool_val_justified ar2 f ps1 d cond (decide (arm = 0#u32)) w1 = ok (false, ar3, w2) ∧
        ar3.overflow = false ∧
        BeamcCore.CertCheck.certcheck_mach.path_check.branch_join_step ar3 f px ps1 d b edges.deref arm false w2 = ok (true, ar', ps', w') ∧
        ar'.overflow = false))

/-- `branch_join_step` after a justified decision (`done`): nothing. -/
theorem branch_join_step_done {ar : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {d : BeamcCore.Opt.certfmt.Decision}
    {b : Usize} {edges : Slice (ssa.BlockId × alloc.vec.Vec U32)} {arm : U32} {w : U64}
    {r : Bool × ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.branch_join_step ar f px ps d b edges arm true w = ok r) : r = (false, ar, ps, w) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.branch_join_step at h
  simp only [↓reduceIte] at h
  exact (Result.ok_injective h).symm

theorem srcGoto_edge {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {cond : U32} {edges : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)}
    {arm : U32} {w w' : U64} {tb : ssa.BlockId} {v : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcGoto ar1 f px ps b cond edges arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge tb v, ar', ps', w')) :
    GotoOut ar1 f px ps b cond edges arm w tb v ar' ps' w' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcGoto at h
  bindv h as i with hi
  have iv := cast_usize_val hi
  bad_ifp i >= alloc.vec.Vec.len edges as c1 in h
  have pick : ∀ {i3 : Usize} {x : ssa.BlockId × alloc.vec.Vec U32},
      lift (UScalar.cast .Usize arm) = ok i3 →
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (ssa.BlockId × alloc.vec.Vec U32)) edges i3 = ok x →
      edges.val[arm.val]? = some x := by
    intro i3 x hi3 hx
    obtain ⟨lt, ex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
    rw [ex, ← cast_usize_val hi3]
    exact List.getElem?_eq_getElem lt
  have len2 : ¬ (alloc.vec.Vec.len edges != 2#usize) = true → edges.val.length = 2 := by
    intro hl
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hl
    have := congrArg (·.val) hl
    simpa [alloc.vec.Vec.len] using this
  cases hcn : (cond != BeamcCore.CertCheck.ssa_sym.sym.NONE)
  · replace h := iteB_f hcn h
    bindv h as i2 with hi2
    bindv h as ⟨tb', a⟩ with hx
    bindv h as v' with hv
    rw [clone_u32] at hv
    cases Result.ok_injective hv
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := e
    exact ⟨(tb', a), pick hi2 hx, rfl, rfl, .inl ⟨by simpa using hcn, rfl, rfl, rfl⟩⟩
  · replace h := iteB_t hcn h
    have cne : cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE := by simpa using hcn
    bad_if (alloc.vec.Vec.len edges != 2#usize) as hl2 in h
    have l2 := len2 (by rw [hl2]; decide)
    bindv h as ⟨o, ps1⟩ with hnd
    rcases o with _ | d
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as ⟨just0, ar2, w1⟩ with hj0
    bad_if ar2.overflow as hov2 in h
    bindv h as ⟨ar3, w2, just⟩ with hbv
    bad_if ar3.overflow as hov3 in h
    dsimp only at h
    obtain ⟨⟨joined, ar4, ps2, w3⟩, hbj, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    clear h
    bad_if ar4.overflow as hov4 in h2
    cases hjt : just
    · -- not justified: BRANCH-JOIN
      rw [hjt] at hbj
      cases hj0t : just0
      · rw [hj0t] at hj0 hbv
        replace hbv := iteB_f rfl hbv
        bindv hbv as ⟨just1, arB, wB⟩ with hbvj
        have ebv := Result.ok_injective hbv
        simp only [Prod.mk.injEq] at ebv
        obtain ⟨rfl, rfl, rfl⟩ := ebv
        rw [hjt] at hbvj h2
        replace h2 := iteB_f rfl h2
        cases hjo : joined
        · exact absurd (iteB_f hjo h2) (fun e => by have e' := Result.ok_injective e; simp at e')
        rw [hjo] at hbj
        replace h2 := iteB_t hjo h2
        bindv h2 as ps3 with hps3
        simp only [hjt, Bool.false_eq_true, ↓reduceIte] at hps3
        cases Result.ok_injective hps3
        bindv h2 as i3 with hi3
        bindv h2 as ⟨tb', a⟩ with hx
        bindv h2 as v' with hv
        rw [clone_u32] at hv
        cases Result.ok_injective hv
        have e := Result.ok_injective h2
        simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge.injEq] at e
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := e
        exact ⟨(tb', a), pick hi3 hx, rfl, rfl, .inr (.inr ⟨cne, l2, d, ps1, ar2, w1, arB, wB, hnd, hj0, hov2, hbvj, hov3, hbj, hov4⟩)⟩
      · rw [hj0t] at hbv
        have ebv := Result.ok_injective (iteB_t rfl hbv)
        simp only [Prod.mk.injEq] at ebv
        simp [hjt] at ebv
    · -- justified: `branch_join_step` does nothing
      rw [hjt] at hbj
      have e0 := branch_join_step_done hbj
      replace h2 := iteB_t hjt h2
      bindv h2 as ps3 with hps3
      simp only [hjt, ↓reduceIte] at hps3
      bindv hps3 as dv with hdv
      cases Result.ok_injective hps3
      bindv h2 as i3 with hi3
      bindv h2 as ⟨tb', a⟩ with hx
      bindv h2 as v' with hv
      rw [clone_u32] at hv
      cases Result.ok_injective hv
      have e := Result.ok_injective h2
      simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := e
      simp only [Prod.mk.injEq] at e0
      obtain ⟨-, rfl, rfl, rfl⟩ := e0
      cases hj0t : just0
      · rw [hj0t] at hj0 hbv
        replace hbv := iteB_f rfl hbv
        bindv hbv as ⟨just1, arB, wB⟩ with hbvj
        have ebv := Result.ok_injective hbv
        simp only [Prod.mk.injEq] at ebv
        obtain ⟨rfl, rfl, rfl⟩ := ebv
        rw [hjt] at hbvj
        exact ⟨(tb', a), pick hi3 hx, rfl, rfl, .inr (.inl ⟨cne, l2, d, _, hnd, .inr ⟨ar2, w1, hj0, hov2, hbvj⟩, hov3, _, hdv, rfl⟩)⟩
      · rw [hj0t] at hj0 hbv
        have ebv := Result.ok_injective (iteB_t rfl hbv)
        simp only [Prod.mk.injEq] at ebv
        obtain ⟨rfl, rfl, -⟩ := ebv
        exact ⟨(tb', a), pick hi3 hx, rfl, rfl, .inr (.inl ⟨cne, l2, d, _, hnd, .inl hj0, hov2, _, hdv, rfl⟩)⟩

/-- `verify::term_uses` on a `Jump` / `Branch`: `termOperands`. -/
theorem term_uses_jb {t : ssa.SsaTerm} {uses : alloc.vec.Vec ssa.ValId}
    (hj : (∃ d a, t = .Jump d a) ∨ ∃ c t1 a1 t2 a2, t = .Branch c t1 a1 t2 a2)
    (h : BeamcCore.CertCheck.ssa.verify.term_uses t (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    uses.val = termOperands t := by
  change BeamcCore.Opt.ssa.verify.term_uses t _ = _ at h
  rcases hj with ⟨d, a, rfl⟩ | ⟨c, t1, a1, t2, a2, rfl⟩
  · unfold BeamcCore.Opt.ssa.verify.term_uses at h
    have := BeamcProofs.Opt.Extracted.VerifyBounds.extend_val _ _ h
    simp [this, termOperands, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val]
  · unfold BeamcCore.Opt.ssa.verify.term_uses at h
    obtain ⟨o1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨o2, h2, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e1 := BeamcProofs.Ssa.push_ok _ _ _ h1
    have e2 := BeamcProofs.Opt.Extracted.VerifyBounds.extend_val _ _ h2
    have e3 := BeamcProofs.Opt.Extracted.VerifyBounds.extend_val _ _ h3
    simp [e3, e2, e1, termOperands, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val]

/-- `opt::ir::term_uses` (what `PTermScoped` reads) runs on a `Jump` / `Branch` and lists
`termOperands`. -/
theorem opt_term_uses_jb {t : ssa.SsaTerm} {uses : alloc.vec.Vec ssa.ValId}
    (hj : (∃ d a, t = .Jump d a) ∨ ∃ c t1 a1 t2 a2, t = .Branch c t1 a1 t2 a2)
    (h : BeamcCore.CertCheck.ssa.verify.term_uses t (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    ∃ us, opt.ir.term_uses t (alloc.vec.Vec.new ssa.ValId) = ok us ∧ us.val = termOperands t := by
  have hv := term_uses_jb hj h
  have hmax := uses.property
  rw [hv] at hmax
  rcases hj with ⟨d, a, rfl⟩ | ⟨c, t1, a1, t2, a2, rfl⟩
  · simp only [termOperands] at hmax
    obtain ⟨r, er, hr⟩ := push_all_ex (alloc.vec.Vec.deref a) (alloc.vec.Vec.new ssa.ValId)
      (by simp [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val] <;> omega)
    exact ⟨r, er, by simp [hr, termOperands, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val]⟩
  · simp only [termOperands, List.length_cons, List.length_append] at hmax
    obtain ⟨v1, e1, h1⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) c (by simp [alloc.vec.Vec.new]; scalar_tac)
    obtain ⟨r1, er1, hr1⟩ := push_all_ex (alloc.vec.Vec.deref a1) v1
      (by simp [h1, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val] <;> omega)
    obtain ⟨r2, er2, hr2⟩ := push_all_ex (alloc.vec.Vec.deref a2) r1
      (by simp [hr1, h1, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val] <;> omega)
    exact ⟨r2, (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨v1, e1, (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr
      ⟨r1, er1, er2⟩⟩, by simp [hr2, hr1, h1, termOperands, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val]⟩

/-- A reached `Jump` / `Branch` reads values whose definitions dominate it. -/
theorem term_scoped {f : ssa.SsaFunction} {b : Nat} {blk : ssa.SsaBlock} {uses : alloc.vec.Vec ssa.ValId}
    (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f) (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b, blk.instrs.val.length))
    (hb : f.blocks.val[b]? = some blk)
    (hj : (∃ d a, blk.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2)
    (hu : BeamcCore.CertCheck.ssa.verify.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    ∀ u ∈ uses.val, DefDominates f u (b, blk.instrs.val.length) := by
  obtain ⟨us, hus, eq⟩ := opt_term_uses_jb hj hu
  intro u hu'
  rw [term_uses_jb hj hu, ← eq] at hu'
  exact pterm b blk hb reach us hus u hu'

theorem mapM_get {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {vs : List β}, l.mapM g = some vs →
      vs.length = l.length ∧ ∀ q (h : q < l.length) (h' : q < vs.length), g (l[q]'h) = some (vs[q]'h')
  | [], vs, h => by simp at h; subst h; simp
  | x :: l, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    obtain ⟨hl, hg⟩ := mapM_get hys
    refine ⟨by simp [hl], fun q h h' => ?_⟩
    cases q with
    | zero => simpa using hy
    | succ q => simpa using hg q (by simpa using h) (by simpa using h')

theorem foldl_write (regs : RegFile) :
    ∀ {ds : List Nat} {vs : List FullVal}, ds.length = vs.length → ds.Nodup →
      (∀ q (h1 : q < ds.length) (h2 : q < vs.length),
        ((ds.zip vs).foldl (fun r (dv : Nat × FullVal) => match dv with | (d, v) => r.write d v) regs) (ds[q]'h1) =
          some (vs[q]'h2)) ∧
      (∀ x, x ∉ ds → ((ds.zip vs).foldl (fun r (dv : Nat × FullVal) => match dv with | (d, v) => r.write d v) regs) x = regs x)
  | [], [], _, _ => ⟨fun q h => absurd h (by simp), fun _ _ => rfl⟩
  | d :: ds, v :: vs, hl, nd => by
    obtain ⟨dn, nd'⟩ := List.nodup_cons.mp nd
    have ih := foldl_write (regs.write d v) (ds := ds) (vs := vs) (by simpa using hl) nd'
    simp only [List.zip_cons_cons, List.foldl_cons]
    refine ⟨fun q h1 h2 => ?_, fun x hx => ?_⟩
    all_goals try dsimp only
    · cases q with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [ih.2 d dn]
        simp [RegFile.write]
      | succ q => simpa using ih.1 q (by simpa using h1) (by simpa using h2)
    · have hne : x ≠ d := fun e => hx (e ▸ List.mem_cons_self ..)
      rw [ih.2 x (fun m => hx (List.mem_cons_of_mem _ m))]
      simp [RegFile.write, Ne.symm hne]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- `bind_params`: the target block's parameters take the edge's symbols, nothing else moves. -/
theorem bind_params_spec {f : ssa.SsaFunction} {ps ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {t : U32} {a : Slice U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f ps t a = ok (true, ps'')) :
    ∃ tblk, f.blocks.val[t.val]? = some tblk ∧ tblk.params.val.length = a.val.length ∧
      ps''.readable = ps.readable ∧ ps''.lits = ps.lits ∧ (ps''.decided, ps''.gc_epochs, ps''.lit_at, ps''.lits_ep, ps''.bars, ps''.next_bar, ps''.alive, ps''.lit_tuples) = (ps.decided, ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples) ∧
      (envOf ps'').length = (envOf ps).length ∧
      (∀ w : ssa.ValId, w ∉ tblk.params.val → (envOf ps'')[w.val]? = (envOf ps)[w.val]?) ∧
      (tblk.params.val.Nodup → ∀ q (h1 : q < tblk.params.val.length) (h2 : q < a.val.length),
        (envOf ps'')[(tblk.params.val[q]'h1).val]? = some (a.val[q]'h2).val) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.bind_params at h
  obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have iv := cast_usize_val hi
  obtain ⟨sb, hsb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  cases hl : (alloc.vec.Vec.len (f.blocks.val[i.val]'lt).params != Slice.len a)
  case true => exact absurd (iteB_t hl h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_f hl h
  obtain ⟨ps1, hl1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  set prm := (f.blocks.val[i.val]'lt).params with hprm
  have hlen : prm.val.length = a.val.length := by
    have : ¬ (alloc.vec.Vec.len prm != Slice.len a) = true := by rw [hl]; decide
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this
    have := congrArg (·.val) this
    simpa [alloc.vec.Vec.len, Slice.len] using this
  refine ⟨f.blocks.val[i.val]'lt, by rw [← iv]; exact List.getElem?_eq_getElem lt, hlen, ?_⟩
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.bind_params_loop at hl1
  have key := BeamcProofs.Opt.Escape.loop_success _
    (fun (st : BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize) => st.2.val ≤ prm.val.length ∧
      st.1.readable = ps.readable ∧ st.1.lits = ps.lits ∧ (st.1.decided, st.1.gc_epochs, st.1.lit_at, st.1.lits_ep, st.1.bars, st.1.next_bar, st.1.alive, st.1.lit_tuples) = (ps.decided, ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples) ∧
      (envOf st.1).length = (envOf ps).length ∧
      (∀ w : ssa.ValId, w ∉ prm.val.take st.2.val → (envOf st.1)[w.val]? = (envOf ps)[w.val]?) ∧
      (prm.val.Nodup → ∀ q (h1 : q < prm.val.length) (h2 : q < a.val.length), q < st.2.val →
        (envOf st.1)[(prm.val[q]'h1).val]? = some (a.val[q]'h2).val))
    (fun (r : BeamcCore.CertCheck.certcheck_mach.path_check.P) => r.readable = ps.readable ∧ r.lits = ps.lits ∧ (r.decided, r.gc_epochs, r.lit_at, r.lits_ep, r.bars, r.next_bar, r.alive, r.lit_tuples) = (ps.decided, ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples) ∧
      (envOf r).length = (envOf ps).length ∧
      (∀ w : ssa.ValId, w ∉ prm.val → (envOf r)[w.val]? = (envOf ps)[w.val]?) ∧
      (prm.val.Nodup → ∀ q (h1 : q < prm.val.length) (h2 : q < a.val.length),
        (envOf r)[(prm.val[q]'h1).val]? = some (a.val[q]'h2).val))
    ?_ ?_ (ps, 0#usize) ps1
    ⟨by simp, rfl, rfl, rfl, rfl, fun w _ => rfl, fun _ q _ _ hq => absurd hq (by simp)⟩ hl1
  · exact key
  · rintro ⟨p1, q1⟩ ⟨p2, q2⟩ ⟨hle, r1, r2, r3, r4, r5, r6⟩ step
    dsimp only at hle r1 r2 r3 r4 r5 r6 ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.bind_params_loop.body at step
    by_cases hq : q1 < alloc.vec.Vec.len prm
    · replace step := iteP_t hq step
      obtain ⟨x, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨hxl, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
      obtain ⟨vi, hvi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨hvl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
      obtain ⟨i2, hi2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨z, back⟩, hm, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨q3, hq3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e3 := BeamcProofs.Ssa.add1_ok _ _ hq3
      have st := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at st
      obtain ⟨rfl, rfl⟩ := st
      have eu := envOf_index_mut (a.val[q1.val]'hxl) hi2 hm
      have i2v := cast_usize_val hi2
      have mlt : i2.val < (envOf p1).length := by
        rw [alloc.vec.Vec.index_mut_slice_index] at hm
        unfold alloc.vec.Vec.index_mut_usize at hm
        obtain ⟨y, hy, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
        obtain ⟨hlt, -⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ (by rw [alloc.vec.Vec.index_slice_index]; exact hy)
        simpa [envOf] using hlt
      refine ⟨by omega, r1, r2, r3, by rw [eu]; simp [r4], fun w hw => ?_, fun nd q h1 h2 hq' => ?_⟩
      · rw [eu]
        have hw' : w ∉ prm.val.take q1.val := fun m => hw (by
          rw [e3, List.take_add_one]; exact List.mem_append_left _ m)
        have hne : prm.val[q1.val]'hvl ≠ w := fun e => hw (by
          rw [e3, List.take_add_one]; simp [List.getElem?_eq_getElem hvl, e])
        rw [List.getElem?_set_ne (fun e => hne (UScalar.eq_of_val_eq e))]
        exact r5 w hw'
      · rw [eu]
        by_cases hqq : q = q1.val
        · subst hqq
          have bl : (prm.val[q1.val]'hvl).val < (envOf p1).length := by rw [← i2v]; exact mlt
          rw [List.getElem?_set]
          simp [bl]
        · have qlt : q < q1.val := by omega
          have hne : (prm.val[q]'h1).val ≠ (prm.val[q1.val]'hvl).val := fun e =>
            hqq ((List.Nodup.getElem_inj_iff nd).mp (UScalar.eq_of_val_eq e))
          rw [List.getElem?_set_ne (fun e => hne e.symm)]
          exact r6 nd q h1 h2 qlt
    · replace step := iteP_f hq step
      cases Result.ok_injective step
  · rintro ⟨p1, q1⟩ r ⟨hle, r1, r2, r3, r4, r5, r6⟩ step
    dsimp only at hle r1 r2 r3 r4 r5 r6 ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.bind_params_loop.body at step
    by_cases hq : q1 < alloc.vec.Vec.len prm
    · replace step := iteP_t hq step
      obtain ⟨x, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨vi, hvi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨i2, hi2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨z, back⟩, hm, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨q3, hq3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · replace step := iteP_f hq step
      cases Result.ok_injective step
      have hge : prm.val.length ≤ q1.val := by simpa [alloc.vec.Vec.len] using hq
      have tk : prm.val.take q1.val = prm.val := List.take_of_length_le hge
      exact ⟨r1, r2, r3, r4, fun w hw => r5 w (by rw [tk]; exact hw),
        fun nd q h1 h2 => r6 nd q h1 h2 (by omega)⟩

/-- **`src_term` along an edge** out of a `Jump` / `Branch` block, decomposed. -/
theorem src_term_goto {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
    {tb : ssa.BlockId} {v : alloc.vec.Vec U32} {blk : ssa.SsaBlock}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge tb v, ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk)
    (hj : (∃ t a, blk.term = .Jump t a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2) :
    ∃ uses ops ar1 cond edges,
      BeamcCore.CertCheck.ssa.verify.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (ops, ar1) ∧ ar1.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.has_none ops.deref = ok false ∧
      BeamcCore.CertCheck.ssa_sym.ssa.term_sym blk.term ops.deref =
        ok (BeamcCore.CertCheck.ssa_sym.ssa.TermSym.Goto cond edges) ∧
      GotoOut ar1 f px ps b cond edges arm w tb v ar' ps' w' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_term at h
  obtain ⟨sb, hsb, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have eb : f.blocks.val[b.val] = blk := by
    rw [List.getElem?_eq_getElem lt] at hb; exact Option.some.inj hb
  obtain ⟨uses, hu, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨⟨ops, ar1⟩, hs, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  cases hov : ar1.overflow
  case true => exact absurd (iteB_t hov h3) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h4 := iteB_f hov h3
  obtain ⟨b1, hb1, h5⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h4
  cases hb1f : b1
  case true => exact absurd (iteB_t hb1f h5) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h6 := iteB_f hb1f h5
  rw [eb] at h6 hu
  rcases hj with ⟨t, a, ht⟩ | ⟨c, t1, a1, t2, a2, ht⟩
  all_goals
    rw [ht] at h6
    obtain ⟨ts, hts, h7⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h6
    cases ts with
    | Goto cond edges =>
      exact ⟨uses, ops, ar1, cond, edges, hu, hs, hov, by rw [hb1, hb1f], by rw [ht]; exact hts,
        srcGoto_edge h7⟩
    | _ =>
      exfalso
      have := term_sym_eq hts
      simp [absTermSym, termSym] at this

theorem denote_none_of_fails {ar : Arena} {E : Env} {i : Nat} {x : Bool}
    (h : denoteFails ar E i = some x) : denote ar E i = none := by
  unfold denoteFails at h
  cases hg : ar[i]? with
  | none => rw [hg] at h; cases h
  | some n =>
    rw [hg] at h
    cases n <;> simp at h
    exact denote_fails_node hg

theorem pick_one {cv : Nat} {x : ssa.BlockId × List Nat} {c : Bool} :
    TermSym.pick (.goto cv [x]) c = some x := rfl

theorem pick_two {cv : Nat} {x0 x1 : ssa.BlockId × List Nat} {k : Nat} (hk : k < 2) :
    TermSym.pick (.goto cv [x0, x1]) (decide (k = 0)) = [x0, x1][k]? := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **The edge out of a block, given its decision** (`src_edge_sound`'s core): a `Jump` / `Branch`
terminator whose operands are interned (`syms` into `ar1`), whose condition (if any) has the
taken edge's value in `ar'` (`condv`), taken along edge `arm` to `t` with arguments `a`, the walk
state `ps'` after it agreeing with the registers (`envP`): one step to row 0 of `t`. Shared by
the justified edge and by BRANCH-JOIN's two paths (#1820). The condition, if any, has a value: the run read it. -/
theorem edge_core (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {b : Usize} {arm : U32}
    {ar ar1 ar' : ssa_sym.sym.Arena} {ps ps' ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {t : U32} {a : alloc.vec.Vec U32} {E : Env} {s : State World} {blk : ssa.SsaBlock}
    {uses : alloc.vec.Vec ssa.ValId} {ops : alloc.vec.Vec U32} {cond : U32}
    {edges : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)} {e : ssa.BlockId × alloc.vec.Vec U32}
    (rows : RowsAt names code m f base entry link b.val)
    (hb : f.blocks.val[b.val]? = some blk)
    (hj : (∃ d a, blk.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2)
    (hu : BeamcCore.CertCheck.ssa.verify.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses)
    (hs : BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (ops, ar1)) (nov1 : ar1.overflow = false)
    (hn : BeamcCore.CertCheck.certcheck_mach.path_check.has_none ops.deref = ok false)
    (hts : BeamcCore.CertCheck.ssa_sym.ssa.term_sym blk.term ops.deref =
      ok (BeamcCore.CertCheck.ssa_sym.ssa.TermSym.Goto cond edges))
    (he : edges.val[arm.val]? = some e) (het : e.1 = t) (hav : a = e.2)
    (bind : ∃ tblk, f.blocks.val[t.val]? = some tblk ∧ tblk.params.val.length = a.deref.val.length ∧
      ps''.readable = ps'.readable ∧ ps''.lits = ps'.lits ∧ (ps''.decided, ps''.gc_epochs, ps''.lit_at, ps''.lits_ep, ps''.bars, ps''.next_bar, ps''.alive, ps''.lit_tuples) = (ps'.decided, ps'.gc_epochs, ps'.lit_at, ps'.lits_ep, ps'.bars, ps'.next_bar, ps'.alive, ps'.lit_tuples) ∧
      (envOf ps'').length = (envOf ps').length ∧
      (∀ w : ssa.ValId, w ∉ tblk.params.val → (envOf ps'')[w.val]? = (envOf ps')[w.val]?) ∧
      (tblk.params.val.Nodup → ∀ q (h1 : q < tblk.params.val.length) (h2 : q < a.deref.val.length),
        (envOf ps'')[(tblk.params.val[q]'h1).val]? = some (a.deref.val[q]'h2).val))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + blk.instrs.val.length)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, blk.instrs.val.length))
    (envP : EnvDenote (absArena ar) E f entry ps' s.frame.regs (b.val, blk.instrs.val.length))
    (wf : (absArena ar).WF) (bound : (absArena ar').length + 4 < NONE)
    (pre1 : absArena ar1 <+: absArena ar') (wfu : (absArena ar1).WF → (absArena ar').WF)
    (condv : cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE → ∀ cb : Bool,
        denote (absArena ar') E cond.val = some (.bool cb) → cb = decide (arm = 0#u32))
    (uniq : UniqueDefs f) (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, blk.instrs.val.length))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s)
    (struct : BeamcProofs.Ssa.StructOK f) (dsafe : DstSafe f) (rf : RawFlow f) :
    (cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE →
      ∃ cb : Bool, denote (absArena ar1) E cond.val = some (.bool cb)) ∧ ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      eraseInternalEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E f entry ps'' s'.frame.regs (t.val, 0) ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, 0) ∧ ProcKeep s s' := by
  have l1 := pre1.length_le
  have bound1 : (absArena ar1).length < NONE := by omega
  have dom := term_scoped pterm reach hb hj hu
  obtain ⟨pre01, wf1, inA, ops'⟩ := syms_regis hs nov1 bound1 hn env
    (fun u hu' => dom u (by simpa using hu')) wf rf
  rw [BeamcProofs.Ssa.deref_val, term_uses_jb hj hu] at ops'
  have alanes := (syms_lanes hs nov1 bound1 hn (fun v j hv ne => (env.1 v j hv ne).1) env.2.2.2.1
    (fun ins d n hr => dsafe ins [] d _ (.inl (const_recipe hr [])))).2.2
  rw [BeamcProofs.Ssa.deref_val, term_uses_jb hj hu] at alanes
  have inS : ∀ x ∈ ops.val.map (·.val), x < (absArena ar1).length :=
    fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact inA y hy
  -- the lowered terminator row
  obtain ⟨blk', rws, hb', hbe, hcode⟩ := rows
  rw [hb] at hb'
  cases hb'
  obtain ⟨hrl, -, back⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨row, hrow⟩ : ∃ row, rws[blk.instrs.val.length]? = some row :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have htb : termBlockExt f base entry blk.term link
      (blockPc f base b.val + blk.instrs.val.length) = some row := by
    rcases back _ row hrow with ⟨i, hi, -⟩ | ⟨-, htb⟩
    · simp at hi
    · exact htb
  obtain ⟨lt, hlt, rfl⟩ : ∃ lt, BeamcProofs.Opt.Extracted.CoreToFullSsa.term f base entry (fun _ => none) blk.term link = some lt ∧
      row = .control lt := by
    rcases hj with ⟨d, a0, hjt⟩ | ⟨c, t1, a1, t2, a2, hjt⟩ <;> rw [hjt] at htb ⊢ <;>
      simp only [termBlockExt, termExt, Option.map_eq_some_iff] at htb <;>
      exact (let ⟨lt, h1, h2⟩ := htb; ⟨lt, h1, h2.symm⟩)
  have hat := hcode _ _ hrow
  have hstep : FullSsa.step runtime code s = execTerm runtime code s lt := by
    rw [step_at (by rw [at_.1, at_.2]; exact hat)]; rfl
  have teq := term_sym_eq hts
  rw [BeamcProofs.Ssa.deref_val] at teq
  have nost := safeFrom_now safe
  rw [hstep] at nost
  -- the edge the source takes is `e`, with arguments `us`
  set L := edges.val.map fun e => (e.1, e.2.val.map (·.val)) with hL
  have hLe : L[arm.val]? = some (e.1, e.2.val.map (·.val)) := by simp [hL, he]
  obtain ⟨cb, hcb, harm, us, eg, hargs, hedge, hex, hrel⟩ : ∃ cb : Bool,
      (if cond.val = NONE then some (FullVal.bool true) else denote (absArena ar1) E cond.val) =
        some (.bool cb) ∧ e.1.val ∈ BeamcProofs.Opt.Extracted.MergeBlocksPreds.armTargets blk.term ∧
      ∃ us eg, EdgeArgs blk.term e.1 us ∧
        BeamcProofs.Opt.Extracted.CoreToFullSsa.edge f base entry e.1 us = some eg ∧
        execTerm runtime code s lt = execEdge runtime s eg ∧
        List.Forall₂ (fun u a => RegIs E (RawId f u) (denote (absArena ar1) E a) (s.frame.regs (slot entry u)))
          us (e.2.val.map (·.val)) := by
    rcases hj with ⟨d, a0, hjt⟩ | ⟨c, t1, a1, t2, a2, hjt⟩
    · rw [hjt] at teq hlt ops'
      simp only [absTermSym, termSym, TermSym.goto.injEq] at teq
      obtain ⟨hcv, hLs⟩ := teq
      rw [← hL] at hLs
      rw [hLs] at hLe
      have : arm.val = 0 := by
        rcases h : arm.val with _ | k
        · rfl
        · rw [h] at hLe; simp at hLe
      rw [this] at hLe
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hLe
      obtain ⟨eg, heg, hx⟩ := exec_jump runtime code s hlt
      simp only [termOperands] at ops'
      have hl := ops'.length_eq
      rw [take_all hl.symm] at hLe
      refine ⟨true, by simp [hcv], ?_, a0.val, eg, ?_, by rw [← hLe.1]; exact heg, hx,
        by rw [← hLe.2]; exact ops'⟩
      · rw [hjt, BeamcProofs.Opt.Extracted.MergeBlocksPreds.armTargets_jump, ← hLe.1]
        simp
      · rw [hjt]; exact ⟨hLe.1, rfl⟩
    · rw [hjt] at teq hlt ops'
      simp only [absTermSym, termSym, TermSym.goto.injEq] at teq
      obtain ⟨hcv, hLs⟩ := teq
      rw [← hL] at hLs
      rw [hLs] at hLe
      obtain ⟨e1, e2, h1, h2, hx⟩ := exec_branch runtime code s hlt
      simp only [termOperands, List.cons_append] at ops'
      obtain ⟨hc0, hmem, hy, hz⟩ := branch_operands ops'
      have cnr : ¬ RawId f c := rf.term blk (List.mem_of_getElem? hb) c (by rw [hjt]; simp [termReads])
      have hcd : denote (absArena ar1) E cond.val = s.frame.regs (slot entry c) := by
        rw [hcv]; exact hc0.1 cnr
      have cin : cond.val < (absArena ar1).length := by rw [hcv]; exact inS _ hmem
      have cne : cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE := fun h => by
        rw [h, none_val] at cin; omega
      have cnv : cond.val ≠ NONE := fun h => cne (UScalar.eq_of_val_eq (by rw [h, none_val]))
      have dpre := denote_prefix E pre1 _ cin
      rw [hx] at nost
      obtain ⟨cb, hd⟩ : ∃ cb : Bool, s.frame.regs (slot entry c) = some (.bool cb) := by
        cases hd0 : s.frame.regs (slot entry c) with
        | none => rw [hd0] at nost; exact absurd rfl nost
        | some v =>
          cases v
          case bool cb => exact ⟨cb, rfl⟩
          all_goals (rw [hd0] at nost; exact absurd rfl nost)
      have hcbv := condv cne cb (by rw [dpre, hcd]; exact hd)
      rw [hd] at hx
      have hcond : (if cond.val = NONE then some (FullVal.bool true) else denote (absArena ar1) E cond.val) =
          some (.bool cb) := by rw [if_neg cnv, hcd, hd]
      rcases h0 : arm.val with _ | _ | k
      · rw [h0] at hLe
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hLe
        have e0 : arm = 0#u32 := UScalar.eq_of_val_eq (by rw [h0]; rfl)
        have ct : cb = true := by rw [hcbv]; exact decide_eq_true e0
        rw [ct] at hx
        refine ⟨cb, hcond, ?_, a1.val, e1, ?_, by rw [← hLe.1]; exact h1, hx, by rw [← hLe.2]; exact hy⟩
        · rw [hjt, BeamcProofs.Opt.Extracted.MergeBlocksPreds.armTargets_branch, ← hLe.1]
          simp
        · rw [hjt]; exact .inl ⟨hLe.1, rfl⟩
      · rw [h0] at hLe
        simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hLe
        have e0 : arm ≠ 0#u32 := fun h => by rw [h] at h0; simp at h0
        have cf : cb = false := by rw [hcbv]; exact decide_eq_false e0
        rw [cf] at hx
        refine ⟨cb, hcond, ?_, a2.val, e2, ?_, by rw [← hLe.1]; exact h2, hx, by rw [← hLe.2]; exact hz⟩
        · rw [hjt, BeamcProofs.Opt.Extracted.MergeBlocksPreds.armTargets_branch, ← hLe.1]
          simp
        · rw [hjt]; exact .inr ⟨hLe.1, rfl⟩
      · rw [h0] at hLe; simp at hLe
  rw [hex, execEdge_regs runtime s hedge] at nost hstep
  cases hvals : us.mapM (fun u => s.frame.regs (slot entry u)) with
  | none => rw [hvals] at nost; exact absurd rfl nost
  | some vals =>
  cases htb : f.blocks.val[e.1.val]? with
  | none => rw [hvals, htb] at nost; exact absurd rfl nost
  | some tb =>
  rw [hvals, htb] at hstep
  obtain ⟨tr, s', hj', er, pc', regs', md', pk⟩ := jump_ok runtime
    (s.withRegs (((tb.params.val.map (slot entry)).zip vals).foldl
      (fun regs (dv : Nat × FullVal) => match dv with | (d, v) => regs.write d v) s.frame.regs))
    (blockPc f base e.1.val)
  have hres : BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' :=
    BeamcProofs.Top.resumeStep_next (by rw [hstep]; exact hj')
  obtain ⟨tblk, ht, hpl, br, -, -, -, bothers, bparams⟩ := bind
  subst hav
  rw [het] at htb harm
  obtain rfl : tblk = tb := Option.some.inj (ht.symm.trans htb)
  -- parameters of the target block are distinct
  have tmem : tblk ∈ f.blocks.val := List.mem_of_getElem? ht
  have nd : tblk.params.val.Nodup := by
    have sub : List.Sublist (BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions tblk)
        (f.blocks.val.flatMap BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions) := by
      unfold List.flatMap
      exact List.sublist_flatten_of_mem (List.mem_map_of_mem tmem)
    have := uniq.sublist sub
    unfold BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions at this
    exact (List.nodup_append.mp this).1
  obtain ⟨vl, vget⟩ := mapM_get hvals
  have ul : us.length = e.2.val.length := by simpa using hrel.length_eq
  have ndS : (tblk.params.val.map (slot entry)).Nodup :=
    nd.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot_injective entry)
  have hlenS : (tblk.params.val.map (slot entry)).length = vals.length := by
    simp [vl, ul, hpl, BeamcProofs.Ssa.deref_val]
  obtain ⟨fw1, fw2⟩ := foldl_write s.frame.regs hlenS ndS
  refine ⟨fun hne => ⟨cb, by
    rw [if_neg (fun h => hne (UScalar.eq_of_val_eq (by rw [h, none_val])))] at hcb; exact hcb⟩, s', tr, hres, er, by rw [md']; exact at_.1, by rw [pc', het], ?_, wfu wf1, ?_,
    ⟨pk.world, pk.mailbox, pk.pid, pk.stack, pk.handlers, pk.caught⟩⟩
  · rw [regs']
    refine envDenote_edge (envP) (pre01.trans pre1)
      ⟨blk, hb, Or.inr (Or.inr ⟨rfl, harm, rfl, (List.getElem?_eq_some_iff.mp ht).1⟩)⟩
      ht uniq ?_ ?_ br ?_
    · intro wv hw
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hw
      have hq2 : q < e.2.val.length := by
        have := hpl; simp only [BeamcProofs.Ssa.deref_val] at this; omega
      have hq3 : q < vals.length := by rw [vl, ul]; exact hq2
      have hqu : q < us.length := by rw [ul]; exact hq2
      have rq := vget q hqu hq3
      have dr := (List.forall₂_iff_get.mp hrel).2 q hqu (by simpa using hq2)
      simp only [List.get_eq_getElem, List.getElem_map] at dr
      obtain ⟨_, dq⟩ := dr.some rq
      have ilt := denote_lt dq
      have rawq : RawId f us[q] ↔ RawId f tblk.params.val[q] :=
        rf.edge blk (List.mem_of_getElem? hb) e.1 us tblk hargs (by rw [het]; exact ht) q _ _
          (List.getElem?_eq_getElem hqu) (List.getElem?_eq_getElem hq)
      have l1' := pre1.length_le
      refine ⟨(e.2.val[q]'hq2).val, ?_, fun h => by omega, by omega, ?_, ?_⟩
      rotate_left 2
      · have hbl : b.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
        have tok : BeamcProofs.Ssa.TermOK f blk.term := by
          have eb : f.blocks.val[b.val] = blk := by
            rw [List.getElem?_eq_getElem hbl] at hb; exact Option.some.inj hb
          have := (struct.2 b.val hbl).1
          rwa [eb] at this
        have teq' : termSym blk.term (ops.val.map (·.val)) = .goto cond.val L := by
          rw [← teq]; simp only [absTermSym, hL]
        have gl := goto_edge_lanes teq' hLe alanes tok (by rw [het]; exact ht) q (by simpa using hq2) _
          (List.getElem?_eq_getElem hq)
        simp only [List.getElem_map] at gl
        rw [laneOf_prefix pre1 ilt]
        exact gl
      · have := bparams nd q hq (by simpa [BeamcProofs.Ssa.deref_val] using hq2)
        simpa [BeamcProofs.Ssa.deref_val] using this
      · rw [denote_prefix E pre1 _ ilt]
        have := fw1 q (by simpa using hq) hq3
        simp only [List.getElem_map] at this
        have dr' := dr.congr rawq
        rw [rq, ← this] at dr'
        exact dr'
    · intro wv hw
      refine ⟨by rw [bothers wv hw], ?_⟩
      apply fw2
      intro m
      obtain ⟨x, hx, hxs⟩ := List.mem_map.mp m
      exact hw (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot_injective entry hxs ▸ hx)
    · intro wv hw
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hw
      have hq3 : q < vals.length := by rw [← hlenS]; simpa using hq
      have := fw1 q (by simpa using hq) hq3
      simp only [List.getElem_map] at this
      exact ⟨_, this⟩
  · exact Relation.ReflTransGen.tail reach
      ⟨blk, hb, Or.inr (Or.inr ⟨rfl, harm, rfl, (List.getElem?_eq_some_iff.mp ht).1⟩)⟩

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **Rule 8, the edge out of a block** (`src_term = Edge t a` on a `Jump` / `Branch`, then
`bind_params`): one step to row 0 of block `t` (through a join block: more steps), the
parameters bound to the edge's symbols. The first step is explicit: the run is not empty. The decision the edge
records (none through a join block) is true. -/
theorem src_edge_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Usize} {arm : U32}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {t : U32} {a : alloc.vec.Vec U32} {E : Env} {s : State World} {blk : ssa.SsaBlock}
    (rows : RowsAt names code m f base entry link b.val)
    (hb : f.blocks.val[b.val]? = some blk)
    (hj : (∃ d a, blk.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2)
    (hterm : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge t a, ar', ps', w'))
    (bind : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f ps' t a.deref = ok (true, ps''))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + blk.instrs.val.length)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, blk.instrs.val.length))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (uniq : UniqueDefs f) (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, blk.instrs.val.length))
    {Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop} (just : JustifiesFails E Ok) (okLits : OkLits Ok)
    (okT : Ok ar' ps)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s)
    (struct : BeamcProofs.Ssa.StructOK f) (dsafe : DstSafe f)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f)
    (rowsAll : ∀ b', b' < f.blocks.val.length → RowsAt names code m f base entry link b')
    (jframeAny : ∀ (ar : ssa_sym.sym.Arena) ps px d (node : U32) (holds b : Bool) w ar' w',
      BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar ps px d node holds w = ok (b, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF))
    (bvj : ∀ (ar : ssa_sym.sym.Arena) ps d (node : U32) (holds : Bool) w ar' w',
      BeamcCore.CertCheck.certcheck_mach.path_check.bool_val_justified ar f ps d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false ∧
      (Ok ar' ps → ((denoteFails (absArena ar') E node.val).isSome ∨ (denote (absArena ar') E node.val).isSome) →
        denoteFails (absArena ar') E node.val = some holds ∨ denote (absArena ar') E node.val = some (.bool holds)))
    (bvjFrameAny : ∀ (ar : ssa_sym.sym.Arena) ps d (node : U32) (holds b : Bool) w ar' w',
      BeamcCore.CertCheck.certcheck_mach.path_check.bool_val_justified ar f ps d node holds w = ok (b, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF)) (rf : RawFlow f) :
    NewDec (absArena ar') E ps ps'' ∧ ∃ s' e s1 es, Quiet f base m s ∧ BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next e s1 ∧
      ResVia (Quiet f base m) runtime code s1 es s' ∧ eraseInternalEvents (e ++ es) = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E f entry ps'' s'.frame.regs (t.val, 0) ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, 0) ∧ ProcKeep s s' := by
  obtain ⟨uses, ops, ar1, cond, edges, hu, hs, nov1, hn, hts, e, he, het, hav, hcase⟩ :=
    src_term_goto hterm hb hj
  have qs : Quiet f base m s := quiet_term hb at_ (goto_not_bif hj)
  have hdb : ps''.decided = ps'.decided := by
    obtain ⟨_, -, -, -, -, h, -⟩ := bind_params_spec bind
    exact (Prod.mk.inj h).1
  rcases hcase with ⟨hc, rfl, rfl, -⟩ | ⟨hc, -, d, ps1, hnd, hjs, nov', dv, hdv, rfl⟩ |
      ⟨hc, -, d, ps1, ar2, w1, ar3, w2, hnd, hjs, nov2, hbvj, nov3, hbj, nov'⟩
  · obtain ⟨-, s', tr, h1, er, rest⟩ := edge_core runtime code names rows hb hj hu hs nov1 hn hts he het hav
      (bind_params_spec bind) at_ env env wf bound
      (List.prefix_refl _) id (fun h => absurd hc h) uniq pterm reach safe struct dsafe rf
    exact ⟨.of_eq hdb, s', tr, _, [], qs, h1, .refl _, by rw [List.append_nil]; exact er, rest⟩
  · obtain ⟨p, wk, -, dn⟩ :
        absArena ar1 <+: absArena ar' ∧ ((absArena ar1).WF → (absArena ar').WF) ∧ ar1.overflow = false ∧
        (Ok ar' ps1 → ((denoteFails (absArena ar') E cond.val).isSome ∨ (denote (absArena ar') E cond.val).isSome) →
          denoteFails (absArena ar') E cond.val = some (decide (arm = 0#u32)) ∨
          denote (absArena ar') E cond.val = some (.bool (decide (arm = 0#u32)))) := by
      rcases hjs with hj0 | ⟨ar2, w1, hj0, nov2, hbv⟩
      · exact just _ _ _ _ _ _ _ _ _ hj0 nov' (by omega)
      · obtain ⟨p2, wf2, -, dn⟩ := bvj _ _ _ _ _ _ _ _ hbv nov' (by omega)
        have bound2 : (absArena ar2).length < NONE := by have := p2.length_le; omega
        obtain ⟨p12, wf12⟩ := jframeAny _ _ _ _ _ _ _ _ _ _ hj0 nov2 bound2
        exact ⟨p12.trans p2, fun hw => wf2 (wf12 hw), nov1, dn⟩
    obtain ⟨n, rfl⟩ := next_dec_shape hnd
    obtain ⟨hcv, s', tr, h1, er, rest⟩ := edge_core runtime code names rows hb hj hu hs nov1 hn hts he het hav
      (bind_params_spec bind) at_ env
      (envDenote_keep env rfl rfl) wf bound p wk (fun _ cb h => by
        rcases dn (okLits _ ps _ rfl rfl okT) (.inr (by rw [h]; rfl)) with hf | hd
        · rw [denote_none_of_fails hf] at h; cases h
        · rw [h] at hd; simpa using hd)
      uniq pterm reach safe struct dsafe rf
    obtain ⟨cb, hcb⟩ := hcv hc
    have hcb' : denote (absArena ar') E cond.val = some (.bool cb) := by
      rw [denote_prefix E p _ (denote_lt hcb)]; exact hcb
    have hnew : Decides (absArena ar') E (cond, decide (arm = 0#u32)) :=
      dn (okLits _ ps _ rfl rfl okT) (.inr (by rw [hcb']; rfl))
    exact ⟨.of_push (by rw [hdb]; exact BeamcProofs.Ssa.push_ok _ _ _ hdv) hnew, s', tr, _, [], qs, h1, .refl _,
      by rw [List.append_nil]; exact er, rest⟩
  · -- BRANCH-JOIN (#1820): `cond` false goes straight to `t`; `cond` true goes through the true
    -- successor `tT` (join rows only), whose branch on `c2` (justified false) goes to `t` with the
    -- same argument symbols.
    obtain ⟨harm, c2, arJ, hjc, hc2, hj2⟩ := branch_join_step_join hbj
    subst harm
    obtain ⟨n, rfl⟩ := next_dec_shape hnd
    obtain ⟨tT, e0, e1, sb, arL, psL, saved, usesT, opsT, ts, he0, he1, htT, he0a, -, htb, hsbp,
      hsbBr, hl0, -, huT, hsT, novJ, hnT, htsT, hbjT, hl1⟩ := join_cond_T hjc hc2
    obtain ⟨edgesT, eT, hts2, -, heT, heT1, heT2⟩ := branch_join_some hbjT hc2
    rw [BeamcProofs.Ssa.deref_val] at he0 he1
    have ee1 : e1 = e := by
      have he' : edges.val[1]? = some e := he
      rw [he'] at he1; exact (Option.some.inj he1).symm
    subst ee1
    -- the arena chain ar ⊑ ar1 ⊑ ar2 ⊑ ar3 ⊑ arL ⊑ arJ ⊑ ar', and well-formedness along it
    obtain ⟨preJ, wfJ, -, dn⟩ := just _ _ _ _ _ _ _ _ _ hj2 nov' (by omega)
    have boundJ : (absArena arJ).length < NONE := by have := preJ.length_le; omega
    have gLJ : SGrow f arL arJ := by
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hsT
      exact syms_loop_grow arL _ _ _ _ _ (SGrow.refl f arL) hsT
    obtain ⟨pLJ, -, wLJ⟩ := gLJ novJ boundJ
    have boundL : (absArena arL).length < NONE := Nat.lt_of_le_of_lt pLJ.length_le boundJ
    have p2L := join_loop0_prefix hl0 boundL
    have bound3 : (absArena ar3).length < NONE := Nat.lt_of_le_of_lt p2L.length_le boundL
    obtain ⟨p23, wf23⟩ := bvjFrameAny _ _ _ _ _ _ _ _ _ hbvj nov3 bound3
    have bound2 : (absArena ar2).length < NONE := Nat.lt_of_le_of_lt p23.length_le bound3
    obtain ⟨p12', wf12'⟩ := jframeAny _ _ _ _ _ _ _ _ _ _ hjs nov2 bound2
    have p12 := p12'.trans p23
    have wf12 := fun hw => wf23 (wf12' hw)
    have bound1 : (absArena ar1).length < NONE := Nat.lt_of_le_of_lt p12'.length_le bound2
    have g01 : SGrow f ar ar1 := by
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hs
      exact syms_loop_grow ar _ _ _ _ _ (SGrow.refl f ar) hs
    obtain ⟨p01, -, w01⟩ := g01 nov1 bound1
    have wf1 := (w01 wf).1
    have wf2 := wf12 wf1
    have lanes0 : EnvLanes f ar ps := fun v i hv ne => ⟨(env.1 v i hv ne).1, env.2.2.2.1 v i hv ne⟩
    obtain ⟨-, wfL, -⟩ := join_loop0_wf dsafe hl0 wf2 (EnvLanes.grow (p01.trans p12) lanes0) boundL
    have wfA := wfJ (wLJ wfL).1
    have pre1' : absArena ar1 <+: absArena ar' := p12.trans (p2L.trans (pLJ.trans preJ))
    -- the walk state after the join
    have sh0 := join_loop0_shape hl0 (L0Shape.start { ps with next_dec := n })
    obtain ⟨shA, shB⟩ := join_loop1_shape sh0 hl1
    have litsP : ps'.lits = ps.lits ∧ (ps'.decided, ps'.gc_epochs, ps'.lit_at, ps'.lits_ep, ps'.bars, ps'.next_bar, ps'.alive, ps'.lit_tuples) = (ps.decided, ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples) := by
      obtain ⟨m1, m2⟩ := join_loop1_lits hl1
      exact ⟨m1.trans sh0.2.2.2.2.1, m2.trans sh0.2.2.2.2.2⟩
    have hdj : ps''.decided = ps.decided := hdb.trans (Prod.mk.inj litsP.2).1
    have okP : Ok ar' ps' := okLits _ ps ps' litsP.1 litsP.2 okT
    have envK : EnvDenote (absArena ar) E f entry { ps with next_dec := n } s.frame.regs
        (b.val, blk.instrs.val.length) := envDenote_keep env rfl rfl
    by_cases hct : denote (absArena ar') E cond.val = some (.bool true)
    · -- `cond` true: into `tT` (edge 0, no arguments, no parameters)
      have htb' : f.blocks.val[e0.1.val]? = some sb := by rw [← htT]; exact htb
      obtain ⟨-, s1, tr1, h1, er1, md1, pc1, env1, -, rch1, pk1⟩ :=
        edge_core runtime code names rows hb hj hu hs nov1 hn hts (arm := 0#u32) (t := e0.1) (a := e0.2)
          (ar' := ar1) (ps' := { ps with next_dec := n }) (ps'' := { ps with next_dec := n })
          he0 rfl rfl
          ⟨sb, htb', by simp [hsbp, BeamcProofs.Ssa.deref_val, he0a], rfl, rfl, rfl, rfl,
            fun _ _ => rfl, fun _ q h1 => absurd h1 (by rw [hsbp]; simp)⟩
          at_ env envK wf (by have := pre1'.length_le; omega) (List.prefix_refl _) id
          (fun _ cb h => by
            have e2 := denote_prefix E pre1' _ (denote_lt h)
            rw [e2, h] at hct
            simp at hct
            simp [hct])
          uniq pterm reach safe struct dsafe rf
      have safe1 := safeFrom_next safe h1
      rw [← htT] at pc1 env1 rch1
      -- the join rows of `tT`
      obtain ⟨s2, trR, R, erR, md2, pc2, env2, wfL', rch2, pk2⟩ :=
        join_rows_walk runtime code names (rowsAll tT.val (List.getElem?_eq_some_iff.mp htb).1) htb
          literals hnames uniq pscope dsafe
          (s0 := s1) hl0
          ⟨md1, by rw [pc1]; simp, envDenote_prefix env1 p12, wf2, safe1, rch1, Nat.zero_le _⟩
          (by have := (pLJ.trans preJ).length_le; omega) rf
      have safe2 := safeFrom_resSteps R.steps safe1
      -- `tT`'s branch on `c2`, false: its false edge is `t` with `a`'s symbols
      have hcv : ∀ cb : Bool, denote (absArena ar') E c2.val = some (.bool cb) → cb = false := by
        intro cb h
        rcases dn okP (.inr (by rw [h]; rfl)) with hf | hd
        · rw [denote_none_of_fails hf] at h; cases h
        · rw [h] at hd; simpa using hd
      obtain ⟨-, s3, tr3, h3, er3, md3, pc3, env3, wf3, rch3, pk3⟩ :=
        edge_core runtime code names (rowsAll tT.val (List.getElem?_eq_some_iff.mp htb).1) htb
          (Or.inr hsbBr) huT hsT novJ hnT (hts2 ▸ htsT) (arm := 1#u32) heT (heT1.trans het)
          (hav.trans (alloc.vec.Vec.ext _ _ heT2.symm)) (bind_params_spec bind) ⟨md2, pc2⟩ env2
          (envDenote_shape env2 shB) wfL' bound preJ (fun _ => wfA)
          (fun _ cb h => by rw [hcv cb h]; first | rfl | decide | simp)
          uniq pterm rch2 safe2 struct dsafe rf
      refine ⟨.of_eq hdj, s3, tr1, _, trR ++ tr3, qs, h1, R.trans (.one
        (quiet_term htb ⟨md2, pc2⟩ (goto_not_bif (.inr hsbBr))) h3), ?_, md3, pc3, env3, wf3, rch3,
        pk1.trans (pk2.trans pk3)⟩
      rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append,
        BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, er1, erR, er3]; rfl
    · -- `cond` false: the false edge itself
      obtain ⟨-, s', tr, h1, er, md, pc, envD, wfD, rch, pk⟩ :=
        edge_core runtime code names rows hb hj hu hs nov1 hn hts he het hav (bind_params_spec bind) at_
          env (envDenote_shape envK shA) wf bound pre1' (fun _ => wfA)
          (fun _ cb h => by
            have : cb ≠ true := fun e => hct (by rw [h, e])
            simpa using this)
          uniq pterm reach safe struct dsafe rf
      exact ⟨.of_eq hdj, s', tr, _, [], qs, h1, .refl _, by rw [List.append_nil]; exact er, md, pc, envD, wfD, rch, pk⟩

set_option maxHeartbeats 800000 in
theorem recipe_fallible_exit {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat}
    {d : ssa.ValId} {t u : STree} {e : ssa.BlockId} (h : recipe f ins args = .fallible d t u e) :
    BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit ins = some e := by
  cases ins
  case Prim ds op pa fl =>
    cases op <;> cases fl <;> simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
      simp_all [BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit]
  all_goals
    simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
    simp_all [BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit]

/-- A paired barrier only advances the walk's barrier and pair cursors. -/
theorem pair_barrier_shape {ar ar1 : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps1 : BeamcCore.CertCheck.certcheck_mach.path_check.P} {key}
    {w w1 : U64}
    {r : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar f px ps key w = ok (some r, ar1, ps1, w1)) :
    ∃ nb np, ps1 = { ps with next_bar := nb, next_pair := np } := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier at h
  bad_ifp ps.next_pair >= alloc.vec.Vec.len px.pairs as c1 in h
  bad_ifp ps.next_bar >= alloc.vec.Vec.len ps.bars as c2 in h
  bindv h as ⟨ts, ss⟩ with h1
  bindv h as bar with h2
  bad_if (ts != bar.step) as c3 in h
  bad_if (ss != ps.step) as c4 in h
  rcases key with ⟨i2, v, v1⟩
  bad_if (bar.op != i2) as c5 in h
  bindv h as b with hb
  bad_if b as c6 in h
  bindv h as sa with hsa
  bindv h as al with hal
  bad_if (alloc.vec.Vec.len bar.args != al) as c7 in h
  bindv h as ⟨b1, ar1', w1'⟩ with hbo
  cases c8 : b1
  · exact absurd (iteB_f c8 h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t c8 h
  bindv h as res with hres
  bindv h as i5 with hi5
  bindv h as i6 with hi6
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, -, rfl, -⟩ := e
  exact ⟨_, _, rfl⟩

set_option maxHeartbeats 800000 in
/-- `recipe` names an exception-edge effect only for a `CallBif` or single-result `CallDirect` with that edge. -/
theorem recipe_effectExit {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {A : List Nat}
    {d : ssa.ValId} {e : ssa.BlockId} (h : recipe f ins A = .effectExit d e) :
    (∃ m fn xs, ins = .CallBif d m fn xs (some e)) ∨
      ∃ ds fn xs, ins = .CallDirect ds fn xs (some e) ∧ ds.val = [d] := by
  cases ins
  case CallBif d' m fn xs o =>
    cases o with
    | none => simp [recipe] at h
    | some e' =>
      simp only [recipe, Recipe.effectExit.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨m, fn, xs, rfl⟩
  case CallDirect ds fn xs o =>
    cases o with
    | none =>
      simp only [recipe, extRecipe, baseRecipe] at h
      split at h <;> cases h
    | some e' =>
      simp only [recipe] at h
      cases hd : ds.val with
      | nil => simp [hd] at h
      | cons d0 ds' =>
        cases ds' with
        | nil =>
          simp only [hd, Recipe.effectExit.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .inr ⟨ds, fn, xs, rfl, hd⟩
        | cons d1 ds1 => simp [hd] at h
  case CallApply d' m fn xs o => cases o <;> simp [recipe, extRecipe, baseRecipe] at h
  case Prim ds op pa fl =>
    cases op <;> cases fl <;> simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;> simp_all
  all_goals first
    | (simp [recipe] at h; done)
    | (simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;> simp_all)

set_option maxHeartbeats 800000 in
/-- `recipe` names a multi-dest exception-edge effect only for `MapGetElements` with that edge. -/
theorem recipe_effectExits {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {A : List Nat}
    {ds : List ssa.ValId} {e : ssa.BlockId} (h : recipe f ins A = .effectExits ds e) :
    ∃ dvec avec, ins = .Prim dvec .MapGetElements avec (some e) := by
  cases ins
  case Prim dvec op avec o =>
    cases op <;> cases o <;> simp only [recipe, extRecipe, baseRecipe] at h
    case MapGetElements.some =>
      split at h
      · cases h; exact ⟨dvec, avec, rfl⟩
      · cases h
    all_goals first
      | (cases h; done)
      | ((repeat' split at h) <;> first | (cases h; done) | (exact ⟨dvec, avec, rfl⟩))
  all_goals first
    | (simp [recipe] at h; done)
    | (simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;> simp_all)

/-- An effect or raising row with an exit edge realizes only `effectExit`. -/
theorem recipeR_exit {ar ar' : Arena} {rc : Recipe} {r : InstrSym} {e : ssa.BlockId}
    (rr : RecipeR ar rc ar' r) (hx : r.exit = some e) (hk : r.kind = .effect ∨ r.kind = .raising) :
    (∃ d, rc = .effectExit d e ∧ ar' = ar ∧ r = ⟨.effect, [(d, NONE)], NONE, some e⟩) ∨
    (∃ ds, rc = .effectExits ds e ∧ ar' = ar ∧ r = ⟨.effect, ds.map (·, NONE), NONE, some e⟩) := by
  cases rc with
  | pure d t => obtain ⟨_, _, rfl⟩ := rr; simp at hk
  | fallible d t u e' => obtain ⟨_, _, _, _, _, rfl⟩ := rr; simp at hk
  | raising d t u => obtain ⟨_, _, _, _, _, rfl⟩ := rr; simp at hx
  | effect ds => obtain ⟨-, rfl⟩ := rr; simp at hx
  | effectExit d e' =>
    obtain ⟨rfl, rfl⟩ := rr
    simp only [Option.some.injEq] at hx
    subst hx
    exact .inl ⟨d, rfl, rfl, rfl⟩
  | effectExits ds e' =>
    obtain ⟨rfl, rfl⟩ := rr
    simp only [Option.some.injEq] at hx
    subst hx
    exact .inr ⟨ds, rfl, rfl, rfl⟩
  | marker => obtain ⟨-, rfl⟩ := rr; simp [InstrSym.other] at hk
  | unsupported => obtain ⟨-, k⟩ := rr; rw [k] at hk; simp at hk

/-! ### A builtin's call with an exception edge -/

/-- **A protected call of a builtin that came back with `v`** lands at the next row with `v` in the destination. -/
theorem caught_bif_returns (runtime : Runtime World) (code : Program) (s : State World) {ma fa dst : Nat}
    {ops : List Operand} {vs : List FullVal} {v : FullVal} {pr : Process World} {tb : Trace}
    (edge : ExceptionTarget) (clear : s.frame.handlers = [])
    (reads : ops.mapM (Operand.read s.frame.regs) = some vs)
    (notApply : runtime.isApply ma fa vs.length = false) (builtin : code.exports ma fa vs.length = .builtin)
    (hcb : runtime.callBif s.process s.currentModule ma fa vs = (.returned v, pr, tb)) :
    ∃ tr s', execExt runtime code s (.caughtCall (.callImport ma fa ops (.keep dst)) edge) = .next tr s' ∧
      eraseInternalEvents tr = eraseInternalEvents tb ∧ s'.frame.point.pc = s.frame.point.pc + 1 ∧
      s'.frame.regs = s.frame.regs.write dst v ∧ s'.currentModule = s.currentModule ∧
      s'.process.world = pr.world ∧ s'.process.mailbox = s.process.mailbox ∧ s'.process.pid = s.process.pid ∧
      s'.stack = s.stack ∧ s'.frame.caught = s.frame.caught := by
  have hw : runtime.bifCall s.process s.frame.point.modAtom ma fa vs = (.returned v, pr.world, tb) := by
    unfold Runtime.callBif at hcb
    rcases h : runtime.bifCall s.process s.currentModule ma fa vs with ⟨o, w, t⟩
    rw [h] at hcb
    simp only [Prod.mk.injEq] at hcb
    obtain ⟨rfl, rfl, rfl⟩ := hcb
    exact h
  have hce := charge_erase runtime s 1
  simp only [execExt, clear, List.isEmpty_nil, Bool.not_true, Term.protectable, Bool.not_false,
    Bool.or_self, Bool.false_eq_true, ite_false, execTerm, reads, callExt]
  cases charged : Spec.charge runtime.sliceReds s.process.reds 1 with
  | mk tr reds =>
    have hcb' : runtime.callBif { s.process with reds := reds } s.frame.point.modAtom ma fa vs =
        (.returned v, { s.process with reds := reds, world := pr.world }, tb) :=
      Runtime.callBif_of_bifStep
        ((Runtime.bifCall_with_reds runtime s.process reds s.frame.point.modAtom ma fa vs).trans hw)
    simp only [State.charge, charged] at hce
    simp only [State.charge, charged, invokeExport, notApply, Bool.false_eq_true, ite_false,
      invokeResolved, State.currentModule, builtin, hcb', returnCall, TracedStep.prepend, finishCaughtCall]
    refine ⟨_, _, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, hce]

/-- **A protected call of a builtin that raised** lands at the exception edge's row with the registers as they were. -/
theorem caught_bif_raises (runtime : Runtime World) (code : Program) (s : State World) {ma fa dst : Nat}
    {ops : List Operand} {vs : List FullVal} {exc : Exception} {pr : Process World} {tb : Trace}
    (edge : ExceptionTarget) (clear : s.frame.handlers = [])
    (reads : ops.mapM (Operand.read s.frame.regs) = some vs)
    (notApply : runtime.isApply ma fa vs.length = false) (builtin : code.exports ma fa vs.length = .builtin)
    (hcb : runtime.callBif s.process s.currentModule ma fa vs = (.raised exc, pr, tb)) :
    ∃ tr s', execExt runtime code s (.caughtCall (.callImport ma fa ops (.keep dst)) edge) = .next tr s' ∧
      eraseInternalEvents tr = eraseInternalEvents tb ∧ s'.frame.point.pc = edge.pc ∧
      s'.frame.regs = s.frame.regs ∧ s'.currentModule = s.currentModule ∧
      s'.process.world = pr.world ∧ s'.process.mailbox = s.process.mailbox ∧ s'.process.pid = s.process.pid ∧
      s'.stack = s.stack ∧ s'.frame.caught = some (edge.handler, exc) := by
  have hw : runtime.bifCall s.process s.frame.point.modAtom ma fa vs = (.raised exc, pr.world, tb) := by
    unfold Runtime.callBif at hcb
    rcases h : runtime.bifCall s.process s.currentModule ma fa vs with ⟨o, w, t⟩
    rw [h] at hcb
    simp only [Prod.mk.injEq] at hcb
    obtain ⟨rfl, rfl, rfl⟩ := hcb
    exact h
  have hce := charge_erase runtime s 1
  simp only [execExt, clear, List.isEmpty_nil, Bool.not_true, Term.protectable, Bool.not_false,
    Bool.or_self, Bool.false_eq_true, ite_false, execTerm, reads, callExt]
  cases charged : Spec.charge runtime.sliceReds s.process.reds 1 with
  | mk tr reds =>
    have hcb' : runtime.callBif { s.process with reds := reds } s.frame.point.modAtom ma fa vs =
        (.raised exc, { s.process with reds := reds, world := pr.world }, tb) :=
      Runtime.callBif_of_bifStep
        ((Runtime.bifCall_with_reds runtime s.process reds s.frame.point.modAtom ma fa vs).trans hw)
    simp only [State.charge, charged] at hce
    simp only [State.charge, charged, invokeExport, notApply, Bool.false_eq_true, ite_false,
      invokeResolved, State.currentModule, builtin, hcb', State.raise, FullMachine.unwind, TracedStep.prepend,
      finishCaughtCall, List.map_nil, List.nil_append]
    refine ⟨_, _, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, hce]

section
variable {names : ExtCtx} {code : Program} {m : Nat} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
  {link : Link} {b k : Nat} {blk tblk : ssa.SsaBlock} {d : ssa.ValId} {ma fa : U32} {xs : alloc.vec.Vec ssa.ValId}
  {t : ssa.BlockId}

/-- **The source's code at a `CallBif` with an exception edge `t`**: the BIF call primitive failing to `t`, or, when
`t` is a handler landing, the protected call. -/
theorem callBif_edge_row (runtime : Runtime World) {s : State World}
    (rows : RowsAt names code m f base entry link b) (hb : f.blocks.val[b]? = some blk)
    (hk : blk.instrs.val[k]? = some (.CallBif d ma fa xs (some t))) (ht : f.blocks.val[t.val]? = some tblk)
    (nop : tblk.params.val = [])
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b + k) :
    FullSsa.step runtime code s = exec runtime code s (.prim ⟨.callBif ma.val fa.val, xs.val.map (operand entry),
        [slot entry d], some (blockPc f base t.val)⟩) ∨
      ∃ edge : ExceptionTarget, (exceptionTarget f base t = some edge ∧ edge.pc = blockPc f base t.val) ∧
        FullSsa.step runtime code s = execExt runtime code s
          (.caughtCall (.callImport ma.val fa.val (xs.val.map (operand entry)) (.keep (slot entry d))) edge) := by
  obtain ⟨blk', rws, hb', hbe, hcode⟩ := rows
  rw [hb] at hb'
  cases hb'
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  have hat := hcode k rw' hrw
  have hstep : FullSsa.step runtime code s = exec runtime code s rw' :=
    step_at (by rw [at_.1, at_.2]; exact hat)
  unfold instrExt at lowered
  cases hT : exceptionTarget f base t with
  | none =>
    refine .inl ?_
    rw [hstep]
    simp only [callEdge, hT] at lowered
    unfold bifFailure at lowered
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at lowered
    obtain ⟨failure, hfail, rfl⟩ := lowered
    unfold Internal.continuation at hfail
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hfail
    obtain ⟨tb, htb, hfail⟩ := hfail
    rw [ht] at htb
    cases htb
    simp only [nop, List.isEmpty_nil, if_true, Option.some.injEq] at hfail
    rw [← hfail]
  | some edge =>
    refine .inr ⟨edge, ⟨rfl, ?_⟩, ?_⟩
    · unfold exceptionTarget at hT
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hT
      obtain ⟨kind, -, rfl⟩ := hT
      rfl
    · have e : rw' = .ext (.caughtCall (.callImport ma.val fa.val (xs.val.map (operand entry))
          (.keep (slot entry d))) edge) := by
        simp [callEdge, hT, instr] at lowered
        exact lowered.symm
      rw [hstep, e]
      rfl

/-- A safe source at a protected call has no handler installed: the row is stuck otherwise. -/
theorem handlers_nil_of_safe (runtime : Runtime World) {s : State World}
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) {call : Term} {edge : ExceptionTarget}
    (h : FullSsa.step runtime code s = execExt runtime code s (.caughtCall call edge)) :
    s.frame.handlers = [] := by
  cases hh : s.frame.handlers with
  | nil => rfl
  | cons a l =>
    exfalso
    have nostuck := safeFrom_now safe
    rw [h] at nostuck
    exact nostuck (by simp [execExt, hh])

/-- **A `CallBif` with an exception edge whose builtin came back with `v`** lands at the next row. -/
theorem callBif_edge_returns (runtime : Runtime World) {s : State World}
    (rows : RowsAt names code m f base entry link b) (hb : f.blocks.val[b]? = some blk)
    (hk : blk.instrs.val[k]? = some (.CallBif d ma fa xs (some t))) (ht : f.blocks.val[t.val]? = some tblk)
    (nop : tblk.params.val = [])
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b + k)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) {vs : List FullVal} {v : FullVal}
    {pr : Process World} {tb : Trace}
    (reads : (xs.val.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs)
    (notApply : runtime.isApply ma.val fa.val vs.length = false)
    (builtin : code.exports ma.val fa.val vs.length = .builtin)
    (hcb : runtime.callBif s.process s.currentModule ma.val fa.val vs = (.returned v, pr, tb)) :
    ∃ tr s', FullSsa.step runtime code s = .next tr s' ∧ eraseInternalEvents tr = eraseInternalEvents tb ∧
      s'.frame.point.pc = s.frame.point.pc + 1 ∧ s'.frame.regs = s.frame.regs.write (slot entry d) v ∧
      s'.currentModule = s.currentModule ∧ s'.process.world = pr.world ∧
      s'.process.mailbox = s.process.mailbox ∧ s'.process.pid = s.process.pid ∧ s'.stack = s.stack ∧
      s'.frame.caught = s.frame.caught := by
  rcases callBif_edge_row runtime rows hb hk ht nop at_ with h | ⟨edge, -, h⟩
  · obtain ⟨hp1, hp2⟩ : pr.mailbox = s.process.mailbox ∧ pr.pid = s.process.pid := by
      unfold Runtime.callBif at hcb
      simp only [Prod.mk.injEq] at hcb
      obtain ⟨-, rfl, -⟩ := hcb
      exact ⟨rfl, rfl⟩
    refine ⟨tb, { s with process := pr }.advance.withRegs (s.frame.regs.write (slot entry d) v), ?_, rfl, rfl, rfl,
      rfl, rfl, hp1, hp2, rfl, rfl⟩
    rw [h]
    simp [FullSsa.exec, FullSsa.execPrim, reads, Prim.eval, hcb, FullSsa.bindResults]
  · rw [h]
    exact caught_bif_returns runtime code s edge (handlers_nil_of_safe runtime safe h) reads notApply builtin hcb

/-- **A `CallBif` with an exception edge whose builtin raised** lands at row 0 of the edge's block, the registers as
they were. -/
theorem callBif_edge_raises (runtime : Runtime World) {s : State World}
    (rows : RowsAt names code m f base entry link b) (hb : f.blocks.val[b]? = some blk)
    (hk : blk.instrs.val[k]? = some (.CallBif d ma fa xs (some t))) (ht : f.blocks.val[t.val]? = some tblk)
    (nop : tblk.params.val = [])
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b + k)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) {vs : List FullVal} {exc : Exception}
    {pr : Process World} {tb : Trace}
    (reads : (xs.val.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs)
    (notApply : runtime.isApply ma.val fa.val vs.length = false)
    (builtin : code.exports ma.val fa.val vs.length = .builtin)
    (hcb : runtime.callBif s.process s.currentModule ma.val fa.val vs = (.raised exc, pr, tb)) :
    ∃ tr s', FullSsa.step runtime code s = .next tr s' ∧ eraseInternalEvents tr = eraseInternalEvents tb ∧
      s'.frame.point.pc = blockPc f base t.val ∧ s'.frame.regs = s.frame.regs ∧
      s'.currentModule = s.currentModule ∧ s'.process.world = pr.world ∧
      s'.process.mailbox = s.process.mailbox ∧ s'.process.pid = s.process.pid ∧ s'.stack = s.stack ∧
      (∀ x, s'.frame.caught = some x → s.frame.caught = some x ∨
        ∃ edge, exceptionTarget f base t = some edge ∧ edge.pc = blockPc f base t.val ∧ x = (edge.handler, exc)) := by
  rcases callBif_edge_row runtime rows hb hk ht nop at_ with h | ⟨edge, ⟨hT, he⟩, h⟩
  · obtain ⟨hp1, hp2⟩ : pr.mailbox = s.process.mailbox ∧ pr.pid = s.process.pid := by
      unfold Runtime.callBif at hcb
      simp only [Prod.mk.injEq] at hcb
      obtain ⟨-, rfl, -⟩ := hcb
      exact ⟨rfl, rfl⟩
    have ex : exec runtime code s (.prim ⟨.callBif ma.val fa.val, xs.val.map (operand entry),
        [slot entry d], some (blockPc f base t.val)⟩) =
        (jump runtime { s with process := pr } (blockPc f base t.val)).prepend tb := by
      simp [FullSsa.exec, FullSsa.execPrim, reads, Prim.eval, hcb]
    obtain ⟨tr, s', hj', er, pc', regs', md', pk⟩ :=
      jump_ok runtime { s with process := pr } (blockPc f base t.val)
    exact ⟨tb ++ tr, s', by rw [h, ex, hj']; rfl,
      by rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, er, List.append_nil], pc', regs', md',
      pk.world, pk.mailbox.trans hp1, pk.pid.trans hp2, pk.stack,
      fun x hx => .inl (pk.caught x hx)⟩
  · obtain ⟨tr, s', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      caught_bif_raises runtime code s edge (handlers_nil_of_safe runtime safe h) reads notApply builtin hcb
    exact ⟨tr, s', h.trans h1, h2, h3.trans he, h4, h5, h6, h7, h8, h9,
      fun x hx => .inr ⟨edge, hT, he, Option.some.inj (hx.symm.trans h10)⟩⟩

end

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **Rule 8, U1: a BIF call whose exception check decided it raised** (`TakenExc`). The
row lowers to the BIF call primitive with the failure block `t` (`bifFailure`), or, where `t` is a handler
landing, to the protected call; rule 6 (`raised`: the paired barrier and the justified check
`SetCC(Eq, result, THE_NON_VALUE)` mean the call raised) makes the call raise, and the row lands
at row 0 of the parameterless block `t` (`callBif_edge_raises`). `frame` is the arena growth of the barrier pairing and
the check (rule 6's `pair_barrier_ok`, rule 9's `justifies` frame). -/
theorem src_taken_exc_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.Opt.certfmt.PathExt} {b k : Usize}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {t : U32} {a : alloc.vec.Vec U32} {E : Env} {s : State World}
    {blk : ssa.SsaBlock} {ins : ssa.SsaInstr} {uses : alloc.vec.Vec ssa.ValId} {args : alloc.vec.Vec U32}
    {ar1 ar2 : ssa_sym.sym.Arena} {s3 : ssa_sym.ssa.InstrSym}
    (rows : RowsAt names code m f base entry link b.val)
    (hb : f.blocks.val[b.val]? = some blk) (hk : blk.instrs.val[k.val]? = some ins)
    (hu : BeamcCore.CertCheck.ssa.verify.instr_uses ins (alloc.vec.Vec.new _) = ok uses)
    (hs : BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (args, ar1))
    (nov1 : ar1.overflow = false) (hn : BeamcCore.CertCheck.certcheck_mach.path_check.has_none args.deref = ok false)
    (hq : BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2))
    (nov2 : ar2.overflow = false) (tk : TakenExc f px ps w ins s3 ar2 ar' ps' w' t) (ha : a.val = [])
    (bind : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f ps' t a.deref = ok (true, ps''))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + k.val)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, k.val))
    (wf : (absArena ar).WF) (bound : (absArena ar').length + 4 < NONE)
    (uniq : UniqueDefs f) (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k.val))
    (frame : ∀ key r ar3 ps1 w1 ps2,
      BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1) →
      BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar3 ps1 px r.deref t true w1 =
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED, ar', ps2, w') →
      (absArena ar').length + 4 < NONE → absArena ar2 <+: absArena ar')
    (wfEnd : (absArena ar').WF)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s)
    (raised : ∀ dst ma fa (xs : alloc.vec.Vec ssa.ValId) key r ar3 ps1 w1 ps2,
      ins = .CallBif dst ma fa xs (some t) →
      BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1) →
      BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar3 ps1 px r.deref t true w1 =
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED, ar', ps2, w') →
      ∃ vs exc process trace, (xs.val.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs ∧
        runtime.callBif s.process s.currentModule ma.val fa.val vs = (.raised exc, process, trace) ∧
        runtime.isApply ma.val fa.val vs.length = false ∧ code.exports ma.val fa.val vs.length = .builtin)
    (rf : RawFlow f) (notMap : ∀ ds pa, ins ≠ .Prim ds .MapGetElements pa (some t) := by intro _ _ h; cases h)
    (nbd : ∀ ds fn xs e, ins ≠ .CallDirect ds fn xs (some e) := by intro _ _ _ _ h; cases h) :
    ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      (∃ dst ma fa, ∃ xs : alloc.vec.Vec ssa.ValId, ∃ vs exc process trace, ins = .CallBif dst ma fa xs (some t) ∧
        (xs.val.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs ∧
        runtime.callBif s.process s.currentModule ma.val fa.val vs = (.raised exc, process, trace) ∧
        eraseInternalEvents tr = eraseInternalEvents trace) ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E f entry ps'' s'.frame.regs (t.val, 0) ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, 0) := by
  obtain ⟨hkind, hx, key, r, ar3, ps1, w1, ps2, hkey, hp, hov3, hlen, -, hex, hcl⟩ := tk
  have pre2 := frame key r ar3 ps1 w1 ps2 hp hex bound
  have bound2 : (absArena ar2).length < NONE := by have := pre2.length_le; omega
  have rel := instr_sym_realizes hq nov2 bound2
  have bound1 : (absArena ar1).length < NONE := by have := rel.1.length_le; omega
  have huses : uses.val = symOperands ins := cc_uses_eq hu
  have dom : ∀ u ∈ uses.deref.val, DefDominates f u (b.val, k.val) := by
    intro u hu'
    rw [BeamcProofs.Ssa.deref_val, huses] at hu'
    exact row_scoped pscope reach hb hk hu u hu'
  obtain ⟨pre01, -, -, -⟩ := syms_regis hs nov1 bound1 hn env dom wf rf
  -- the row is a `CallBif` with the edge `t`
  have hkA : (absInstrSym s3).kind = .effect ∨ (absInstrSym s3).kind = .raising := by
    rcases hkind with h | h <;> simp [absInstrSym, absKind, h]
  have hxA : (absInstrSym s3).exit = some t := by simp [absInstrSym, hx]
  obtain ⟨dd, hrc, harr, -⟩ := (recipeR_exit
    (rel.2.resolve_left (by rcases hkA with h | h <;> rw [h] <;> simp)) hxA hkA).resolve_right
    (fun ⟨ds, hrc, _, _⟩ =>
      let ⟨dvec, avec, hi⟩ := recipe_effectExits hrc
      notMap dvec avec hi)
  obtain ⟨ma, fa, xs, rfl⟩ := (recipe_effectExit hrc).resolve_right
    (by rintro ⟨ds, fn, xs, h, -⟩; exact nbd ds fn xs _ h)
  obtain ⟨tblk, ht, hpl, br, -, -, -, bothers, -⟩ := bind_params_spec bind
  have nop : tblk.params.val = [] := by
    have : a.val.length = 0 := by rw [ha]; rfl
    rw [← List.length_eq_zero_iff]; simpa [BeamcProofs.Ssa.deref_val, this] using hpl
  obtain ⟨vs, exc, process, trace, hrd, hcb, notApply, builtin⟩ := raised dd ma fa xs key r ar3 ps1 w1 ps2 rfl hp hex
  obtain ⟨tr, s', hs', er, pc', regs', md', -⟩ :=
    callBif_edge_raises runtime rows hb hk ht nop at_ safe hrd notApply builtin hcb
  have hres : BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' :=
    BeamcProofs.Top.resumeStep_next hs'
  have edge : BeamcProofs.Opt.Extracted.Sroa.PosEdge f (b.val, k.val) (t.val, 0) :=
    ⟨blk, hb, Or.inr (Or.inl ⟨_, t, hk, rfl, rfl, (List.getElem?_eq_some_iff.mp ht).1⟩)⟩
  -- the walk state: the pairing and the check move only cursors; the clearing loop only forgets
  have envc : EnvDenote (absArena ar) E f entry ps' s.frame.regs (b.val, k.val) := by
    refine envDenote_cleared ?_ hcl
    obtain ⟨nb, np, rfl⟩ := pair_barrier_shape hp
    obtain ⟨nd, rfl⟩ := exc_decide_shape hex
    exact envDenote_keep env rfl rfl
  obtain ⟨nb, np, rfl⟩ := pair_barrier_shape hp
  obtain ⟨nd, rfl⟩ := exc_decide_shape hex
  refine ⟨s', tr, hres, ⟨dd, ma, fa, xs, vs, exc, process, trace, rfl, hrd, hcb, er⟩,
    by rw [md']; exact at_.1, pc', ?_, wfEnd, Relation.ReflTransGen.tail reach edge⟩
  rw [regs']
  have pre02 : absArena ar <+: absArena ar' := by
    rw [harr] at pre2
    exact pre01.trans pre2
  refine envDenote_edge envc pre02 edge ht uniq
    (fun w hw => by rw [nop] at hw; cases hw) (fun w hw => ⟨by rw [bothers w hw], rfl⟩) br
    (fun w hw => by rw [nop] at hw; cases hw)

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **Rule 8, a taken failure row** (`src_row … takes = Left t []`, then `bind_params` with no
arguments) that consumes no barrier pair: one step to row 0 of the parameterless failure block `t`, and the decision it
records is true. The row that consumes one (a `CallBif` whose exception check decided it raised) is
`src_taken_exc_sound`. -/
theorem src_taken_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.Opt.certfmt.PathExt} {b k : Usize}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {t : U32} {a : alloc.vec.Vec U32} {E : Env} {s : State World}
    (rows : RowsAt names code m f base entry link b.val)
    (row : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k true w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Left t a, ar', ps', w'))
    (noPair : ps'.next_pair = ps.next_pair)
    (bind : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f ps' t a.deref = ok (true, ps''))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + k.val)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, k.val))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (uniq : UniqueDefs f) (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k.val))
    {Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop} (just : JustifiesFails E Ok) (okLits : OkLits Ok)
    (okT : Ok ar' ps)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) (rf : RawFlow f) :
    NewDec (absArena ar') E ps ps'' ∧ ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      eraseInternalEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E f entry ps'' s'.frame.regs (t.val, 0) ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, 0) ∧ ProcKeep s s' := by
  obtain ⟨blk, ins, uses, args, ar1, hb, hk, hu, hs, nov1, hn, hec, s3, ar2, hq, nov2, tk, ha⟩ :=
    src_row_taken row
  replace tk := tk.resolve_right (by
    rintro (e | ⟨-, -, _, _, _, ps1, _, -, hp, -, hbo⟩)
    · exact takenExc_pairs e noPair
    · have h1 := pair_barrier_next hp
      have h2 : ps'.next_pair = ps1.next_pair := by
        rcases hbo with ⟨-, hbo⟩ | ⟨-, hbo⟩
        · exact prim_bo_row_next_pair hbo
        · exact bs_start_bo_row_next_pair hbo
      have h2v := congrArg (·.val) h2
      have h3 := congrArg (·.val) noPair
      omega)
  obtain ⟨hkr, vi, i1, d, ps1, hdefs, hnd, hj, nov', hx, dv, hdv, rfl⟩ := tk
  have huses : uses.val = symOperands ins := cc_uses_eq hu
  obtain ⟨n, rfl⟩ := next_dec_shape hnd
  obtain ⟨pre2, wfup, -, dn⟩ := just _ _ _ _ _ _ _ _ _ hj nov' (by omega)
  replace dn := dn (okLits _ ps _ rfl rfl okT)
  have l2 := pre2.length_le
  have bound2 : (absArena ar2).length < NONE := by omega
  have rel := instr_sym_realizes hq nov2 bound2
  have l1 := rel.1.length_le
  have bound1 : (absArena ar1).length < NONE := by omega
  have dom : ∀ u ∈ uses.deref.val, DefDominates f u (b.val, k.val) := by
    intro u hu'
    rw [BeamcProofs.Ssa.deref_val, huses] at hu'
    exact row_scoped pscope reach hb hk hu u hu'
  have plain := row_plain rel (by
    have hk0 := fallible_of_exit rel hkr hx
    simp [absInstrSym, absKind, hk0]) (by
    have hk0 := fallible_of_exit rel hkr hx
    simp [absInstrSym, absKind, hk0])
  have nr : ∀ u ∈ uses.deref.val, ¬ RawId f u := by
    intro u hu'
    rw [BeamcProofs.Ssa.deref_val, huses] at hu'
    exact rf.row blk (List.mem_of_getElem? hb) ins (List.mem_of_getElem? hk) plain.1 u hu'
  obtain ⟨pre01, wf1, inA, ops⟩ := syms_args hs nov1 bound1 hn env dom wf rf nr
  rw [BeamcProofs.Ssa.deref_val, huses] at ops
  rw [BeamcProofs.Ssa.deref_val] at rel
  have hk' := fallible_of_exit rel hkr hx
  obtain ⟨blk', rws, hb', hbe, hcode⟩ := rows
  rw [hb] at hb'
  cases hb'
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k.val ins hk
  have hat := hcode k.val rw' hrw
  have hstep : FullSsa.step runtime code s = exec runtime code s rw' :=
    step_at (by rw [at_.1, at_.2]; exact hat)
  have nc : NoCaughtEdge f base ins := (noCaught_of_unrelated hec).resolve_right (by
    rintro (⟨d0, m0, fn0, xs0, e0, rfl⟩ | ⟨d0, fn0, xs0, e0, rfl⟩)
    · obtain ⟨t0, u0, e', mid, h, -⟩ := rel_fallible rel hk' hdefs
      simp [recipe] at h
    · obtain ⟨t0, u0, e', mid, h, -⟩ := rel_fallible rel hk' hdefs
      simp only [recipe] at h; split at h <;> cases h)
  have inS : ∀ x ∈ args.val.map (·.val), x < (absArena ar1).length :=
    fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact inA y hy
  have sound := instrSymR_sound runtime code s wf1 bound2 (by omega) inS nc plain lowered ops literals hnames rel
  obtain ⟨tt, uu, ee, mid, hrc, R1, R2⟩ := rel_fallible rel hk' hdefs
  obtain ⟨-, o, a', b', rfl⟩ := recipe_fallible_shape hrc
  have jlt := realized_fails_lt R2
  obtain ⟨o', a'', b'', hg⟩ := realized_fails_get R2
  have hdf : (denoteFails (absArena ar2) E s3.fails.val).isSome := by
    have ex0 := sound
    unfold InstrSound at ex0
    simp only [absInstrSym, absKind, hk', hdefs, List.map_cons, List.map_nil] at ex0
    obtain ⟨_, -, ex0⟩ := ex0
    have nost := safeFrom_now safe
    rw [hstep] at nost
    cases hd0 : denoteFails (absArena ar2) E s3.fails.val
    · rw [hd0] at ex0; rw [ex0] at nost; exact absurd rfl nost
    · rfl
  have hf : denoteFails (absArena ar2) E s3.fails.val = some true := by
    rw [← denoteFails_prefix E pre2 jlt]
    refine (dn (.inl (by rw [denoteFails_prefix E pre2 jlt]; exact hdf))).resolve_right (fun e => ?_)
    rw [denote_fails_node ((getElem?_of_prefix pre2 jlt).trans hg)] at e
    cases e
  -- the exit of the recipe is the row's exit
  have hexit : (absInstrSym s3).exit = some ee := by
    have RR := rel.2.resolve_left (by simp [absInstrSym, absKind, hk'])
    rw [hrc] at RR
    obtain ⟨_, _, _, _, _, req⟩ := RR
    rw [req]
  simp only [absInstrSym] at hexit
  rw [hx] at hexit
  cases hexit
  have ex := sound
  unfold InstrSound at ex
  simp only [absInstrSym, absKind, hk', hdefs, List.map_cons, List.map_nil] at ex
  obtain ⟨target, htg, ex⟩ := ex
  rw [hx] at htg
  cases htg
  rw [hf] at ex
  obtain ⟨tr, s', hj', er, pc', regs', md', pk⟩ := jump_ok runtime s (blockPc f base t.val)
  have hres : BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' :=
    BeamcProofs.Top.resumeStep_next (by rw [hstep, ex]; exact hj')
  obtain ⟨tblk, ht, hpl, br, -, bq, -, bothers, -⟩ := bind_params_spec bind
  have hside := recipe_fallible_exit hrc
  have edge : BeamcProofs.Opt.Extracted.Sroa.PosEdge f (b.val, k.val) (t.val, 0) :=
    ⟨blk, hb, Or.inr (Or.inl ⟨ins, t, hk, hside, rfl, (List.getElem?_eq_some_iff.mp ht).1⟩)⟩
  refine ⟨.of_push (by rw [(Prod.mk.inj bq).1]; exact BeamcProofs.Ssa.push_ok _ _ _ hdv)
    (.fails (by rw [denoteFails_prefix E pre2 jlt]; exact hf)), s', tr, hres, er, by rw [md']; exact at_.1, pc', ?_, wfup (realized_wf_of rel wf1
    (List.Forall₂.length_eq ops) inS (by simp [absInstrSym, absKind, hk'])), Relation.ReflTransGen.tail reach edge, pk⟩
  rw [regs']
  have nop : tblk.params.val = [] := by
    have : a.val.length = 0 := by rw [ha]; rfl
    rw [← List.length_eq_zero_iff]; simpa [BeamcProofs.Ssa.deref_val, this] using hpl
  refine envDenote_edge (envDenote_keep env rfl rfl) (pre01.trans (rel.1.trans pre2)) edge ht uniq
    (fun w hw => by rw [nop] at hw; cases hw) (fun w hw => ⟨by rw [bothers w hw]; rfl, rfl⟩) br
    (fun w hw => by rw [nop] at hw; cases hw)

theorem src_switch_not_exit {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {val : ssa.ValId}
    {kind : ssa.SwitchKind} {cases : Slice ssa.SwitchCase} {dflt : ssa.BlockId}
    {dargs : Slice ssa.ValId} {arm : U32} {w w' : U64} {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_switch ar f px ps val kind cases dflt dargs arm w =
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit ts, ar', ps', w')) : False := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_switch at h
  bindv h as ta with hta
  bindv h as vi0 with hvi0
  bad_ifp vi0 >= alloc.vec.Vec.len f.val_types as cv in h
  bindv h as vt0 with hvt0
  bindv h as b10 with hb10
  bad_if b10 as cb in h
  bindv h as i with hi
  bad_ifp i > Slice.len cases as c2 in h
  bindv h as ⟨v, ar1⟩ with hv
  bad_if ar1.overflow as c3 in h
  bad_ifp v = BeamcCore.CertCheck.ssa_sym.sym.NONE as c4 in h
  bindv h as ⟨t, art, pst, wt⟩ with ht
  bad_if art.overflow as c4b in h
  by_cases hnt : t = 2#u8
  · replace h := iteP_t hnt h
    by_cases hne : i != Slice.len cases
    · have e' := Result.ok_injective (iteP_t hne h); simp at e'
    replace h := iteP_f hne h
    bindv h as ⟨ea, ar2⟩ with hea
    bad_if ar2.overflow as c7 in h
    bindv h as b3 with hb3
    bad_if b3 as c8 in h
    have e' := Result.ok_injective h
    simp at e'
  replace h := iteP_f hnt h
  bindv h as last with hl
  bindv h as ⟨v1, v2, i3, b1, ps1, w1, ok1⟩ with hlp
  bad_if b1 as c5 in h
  cases c6 : ok1
  · exact absurd (iteB_f c6 h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t c6 h
  bindv h as ⟨tb, targs⟩ with htg
  bindv h as ⟨ea, ar2⟩ with hea
  bad_if ar2.overflow as c7 in h
  bindv h as b3 with hb3
  bad_if b3 as c8 in h
  have e' := Result.ok_injective h
  simp at e'

theorem srcGoto_not_exit {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {b : Usize} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {cond : U32} {edges : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)}
    {arm : U32} {w w' : U64} {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcGoto ar1 f px ps b cond edges arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit ts, ar', ps', w')) : False := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcGoto at h
  bindv h as i with hi
  bad_ifp i >= alloc.vec.Vec.len edges as c1 in h
  cases hcn : (cond != BeamcCore.CertCheck.ssa_sym.sym.NONE)
  · replace h := iteB_f hcn h
    bindv h as i2 with hi2
    bindv h as ⟨tb', a⟩ with hx
    bindv h as v' with hv
    have e' := Result.ok_injective h
    simp at e'
  · replace h := iteB_t hcn h
    bad_if (alloc.vec.Vec.len edges != 2#usize) as c2 in h
    bindv h as ⟨o, ps1⟩ with hnd
    cases o with
    | none => have e' := Result.ok_injective h; simp at e'
    | some d =>
      bindv h as ⟨jj0, ar2, w1⟩ with hjs
      bad_if ar2.overflow as c3 in h
      bindv h as ⟨ar3, w2, jj⟩ with hbv
      bad_if ar3.overflow as c3b in h
      dsimp only at h
      obtain ⟨⟨joined, ar4, ps2, w3⟩, hbj, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      bad_if ar4.overflow as c5 in h
      cases c4 : jj
      · replace h := iteB_f c4 h
        cases c6 : joined
        · have e' := Result.ok_injective (iteB_f c6 h); simp at e'
        replace h := iteB_t c6 h
        bindv h as ps3 with hps3
        bindv h as i3 with hi3
        bindv h as ⟨tb', a⟩ with hx
        bindv h as v' with hv
        have e' := Result.ok_injective h
        simp at e'
      replace h := iteB_t c4 h
      bindv h as ps3 with hps3
      bindv h as i3 with hi3
      bindv h as ⟨tb', a⟩ with hx
      bindv h as v' with hv
      have e' := Result.ok_injective h
      simp at e'

/-- SELF-TAIL-ENTRY (`self_tail_entry`): the src walk's verdict on a `Return` / `TailCall`
terminator is that terminator's exit, or the edge to block 0 (a direct self tail call whose
arguments match block 0's parameters). It is never a raise or a bad verdict. -/
theorem self_tail_entry_out {f : ssa.SsaFunction} {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym}
    {so : BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.self_tail_entry f ts = ok so) :
    so = BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit ts ∨ ∃ vs, so = BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge 0#u32 vs := by
  cases ts
  case TailCall callee vs =>
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.self_tail_entry at h
    dsimp only at h
    split at h
    · obtain ⟨bb, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h1
      · exact Or.inl (Result.ok_injective h1).symm
      · obtain ⟨sb, -, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
        split at h2
        · exact Or.inr ⟨_, (Result.ok_injective h2).symm⟩
        · exact Or.inl (Result.ok_injective h2).symm
    · exact Or.inl (Result.ok_injective h).symm
  all_goals
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.self_tail_entry at h
    exact Or.inl (Result.ok_injective h).symm

/-- `src_term` ending in `Exit ts`: the terminator's operands symbolised by `syms`, and `ts` is
`term_sym` of them, a `Return` or a `TailCall`. -/
theorem src_term_exit {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
    {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym} {blk : ssa.SsaBlock}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit ts, ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk) (nbif : ¬ LeftTerm blk.term) :
    ∃ uses ops,
      BeamcCore.CertCheck.ssa.verify.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (ops, ar') ∧ ar'.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.has_none ops.deref = ok false ∧
      BeamcCore.CertCheck.ssa_sym.ssa.term_sym blk.term ops.deref = ok ts ∧ ps' = ps ∧
      ((∃ x, ts = .Return x) ∨ (∃ c x, ts = .TailCall c x) ∨ ts = .Unreachable) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_term at h
  obtain ⟨sb, hsb, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have eb : f.blocks.val[b.val] = blk := by
    rw [List.getElem?_eq_getElem lt] at hb; exact Option.some.inj hb
  obtain ⟨uses, hu, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨⟨ops, ar1⟩, hs, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  cases hov : ar1.overflow
  case true => exact absurd (iteB_t hov h3) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h4 := iteB_f hov h3
  obtain ⟨b1, hb1, h5⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h4
  cases hb1f : b1
  case true => exact absurd (iteB_t hb1f h5) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h6 := iteB_f hb1f h5
  rw [eb] at h6 hu
  generalize blk.term = tm at h6 hu nbif ⊢
  cases tm
  case Switch => exact (src_switch_not_exit h6).elim
  case TailCallBif => exact (nbif (.inl ⟨_, _, _, rfl⟩)).elim
  case TailCallApply => exact (nbif (.inr (.inl ⟨_, _, _, rfl⟩))).elim
  case TailCallFun => exact (nbif (.inr (.inr ⟨_, _, rfl⟩))).elim
  all_goals
    obtain ⟨ts0, hts, h7⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h6
    cases ts0
    case Goto cond edges => exact (srcGoto_not_exit h7).elim
    all_goals first
      | (cases ha : (arm != 0#u32)
         · replace h7 := iteB_f ha h7
           obtain ⟨so, hso, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
           have e := Result.ok_injective h8
           simp only [Prod.mk.injEq] at e
           obtain ⟨rfl, rfl, rfl, -⟩ := e
           rcases self_tail_entry_out hso with e1 | ⟨vs, e1⟩
           · simp only [BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit.injEq] at e1
             subst e1
             exact ⟨uses, ops, hu, hs, hov, by rw [hb1, hb1f], hts, rfl, by simp⟩
           · simp at e1
         · have e := Result.ok_injective (iteB_t ha h7); simp at e)
      | (cases ha : (arm != 0#u32)
         · have e := Result.ok_injective (iteB_f ha h7)
           simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit.injEq] at e
           obtain ⟨rfl, rfl, rfl, -⟩ := e
           exact ⟨uses, ops, hu, hs, hov, by rw [hb1, hb1f], hts, rfl, by simp⟩
         · have e := Result.ok_injective (iteB_t ha h7); simp at e)
      | (have e := Result.ok_injective h7; simp at e; done)
      | (have e := Result.ok_injective h7
         simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit.injEq] at e
         obtain ⟨e1, rfl, rfl, -⟩ := e
         subst e1
         first
         | exact ⟨uses, ops, hu, hs, hov, by rw [hb1, hb1f], hts, rfl, by simp⟩
         | (exfalso; have := term_sym_eq hts; simp [absTermSym, termSym] at this))
      | (cases ha : (arm != 0#u32)
         · replace h7 := iteB_f ha h7
           cases hl : (alloc.vec.Vec.len ops != 1#usize)
           · replace h7 := iteB_f hl h7
             obtain ⟨_, _, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
             have e := Result.ok_injective h8; simp at e
           · have e := Result.ok_injective (iteB_t hl h7); simp at e
         · have e := Result.ok_injective (iteB_t ha h7); simp at e)

theorem src_switch_not_raise {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {val : ssa.ValId}
    {kind : ssa.SwitchKind} {cases : Slice ssa.SwitchCase} {dflt : ssa.BlockId}
    {dargs : Slice ssa.ValId} {arm : U32} {w w' : U64} {cl : U64} {ri : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_switch ar f px ps val kind cases dflt dargs arm w =
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Raise cl ri, ar', ps', w')) : False := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_switch at h
  bindv h as ta with hta
  bindv h as vi0 with hvi0
  bad_ifp vi0 >= alloc.vec.Vec.len f.val_types as cv in h
  bindv h as vt0 with hvt0
  bindv h as b10 with hb10
  bad_if b10 as cb in h
  bindv h as i with hi
  bad_ifp i > Slice.len cases as c2 in h
  bindv h as ⟨v, ar1⟩ with hv
  bad_if ar1.overflow as c3 in h
  bad_ifp v = BeamcCore.CertCheck.ssa_sym.sym.NONE as c4 in h
  bindv h as ⟨t, art, pst, wt⟩ with ht
  bad_if art.overflow as c4b in h
  by_cases hnt : t = 2#u8
  · replace h := iteP_t hnt h
    by_cases hne : i != Slice.len cases
    · have e' := Result.ok_injective (iteP_t hne h); simp at e'
    replace h := iteP_f hne h
    bindv h as ⟨ea, ar2⟩ with hea
    bad_if ar2.overflow as c7 in h
    bindv h as b3 with hb3
    bad_if b3 as c8 in h
    have e' := Result.ok_injective h
    simp at e'
  replace h := iteP_f hnt h
  bindv h as last with hl
  bindv h as ⟨v1, v2, i3, b1, ps1, w1, ok1⟩ with hlp
  bad_if b1 as c5 in h
  cases c6 : ok1
  · exact absurd (iteB_f c6 h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t c6 h
  bindv h as ⟨tb, targs⟩ with htg
  bindv h as ⟨ea, ar2⟩ with hea
  bad_if ar2.overflow as c7 in h
  bindv h as b3 with hb3
  bad_if b3 as c8 in h
  have e' := Result.ok_injective h
  simp at e'

theorem srcGoto_not_raise {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {b : Usize} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {cond : U32} {edges : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)}
    {arm : U32} {w w' : U64} {cl : U64} {ri : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcGoto ar1 f px ps b cond edges arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Raise cl ri, ar', ps', w')) : False := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcGoto at h
  bindv h as i with hi
  bad_ifp i >= alloc.vec.Vec.len edges as c1 in h
  cases hcn : (cond != BeamcCore.CertCheck.ssa_sym.sym.NONE)
  · replace h := iteB_f hcn h
    bindv h as i2 with hi2
    bindv h as ⟨tb', a⟩ with hx
    bindv h as v' with hv
    have e' := Result.ok_injective h
    simp at e'
  · replace h := iteB_t hcn h
    bad_if (alloc.vec.Vec.len edges != 2#usize) as c2 in h
    bindv h as ⟨o, ps1⟩ with hnd
    cases o with
    | none => have e' := Result.ok_injective h; simp at e'
    | some d =>
      bindv h as ⟨jj0, ar2, w1⟩ with hjs
      bad_if ar2.overflow as c3 in h
      bindv h as ⟨ar3, w2, jj⟩ with hbv
      bad_if ar3.overflow as c3b in h
      dsimp only at h
      obtain ⟨⟨joined, ar4, ps2, w3⟩, hbj, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      bad_if ar4.overflow as c5 in h
      cases c4 : jj
      · replace h := iteB_f c4 h
        cases c6 : joined
        · have e' := Result.ok_injective (iteB_f c6 h); simp at e'
        replace h := iteB_t c6 h
        bindv h as ps3 with hps3
        bindv h as i3 with hi3
        bindv h as ⟨tb', a⟩ with hx
        bindv h as v' with hv
        have e' := Result.ok_injective h
        simp at e'
      replace h := iteB_t c4 h
      bindv h as ps3 with hps3
      bindv h as i3 with hi3
      bindv h as ⟨tb', a⟩ with hx
      bindv h as v' with hv
      have e' := Result.ok_injective h
      simp at e'

/-- **What `src_tail_apply` answers**: it fails, or, at its one arm, the barrier `(op, [], operands)`
is paired with one result symbol `r`, and the exit returns it. -/
theorem src_tail_apply_out {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {arm : U32}
    {w w' : U64}
    {o : BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut} {op : U32} {us : alloc.vec.Vec ssa.ValId}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_tail_apply ar f px ps op us arm w = ok (o, ar', ps',
    w')) :
    (∃ e, o = .Bad e) ∨ (arm = 0#u32 ∧ ∃ (ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym)
      (res : alloc.vec.Vec U32) (r : U32), o = .Exit ts ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar f px ps
        (op, alloc.vec.Vec.new U64, us) w =
        ok (some res, ar', ps', w') ∧ res.val = [r] ∧ absTermSym ts = .ret [r.val]) := by
  have bad : ∀ {c : U8} {a : ssa_sym.sym.Arena} {q : BeamcCore.CertCheck.certcheck_mach.path_check.P} {d : U64},
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Bad c, a, q, d) = ok (o, ar', ps', w') → ∃ e, o = .Bad e
        := fun e => by
    have e' := Result.ok_injective e
    simp only [Prod.mk.injEq] at e'
    exact ⟨_, e'.1.symm⟩
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_tail_apply at h
  cases c1 : (arm != 0#u32)
  case true => exact .inl (bad (iteB_t c1 h))
  replace h := iteB_f c1 h
  bindv h as ⟨paired, ar2, ps1, w1⟩ with hpb
  cases c3 : ar2.overflow
  case true => exact .inl (bad (iteB_t c3 h))
  replace h := iteB_f c3 h
  cases paired with
  | none => exact .inl (bad h)
  | some res =>
    by_cases c4 : alloc.vec.Vec.len res = 1#usize
    · replace h := iteP_t c4 h
      bindv h as i4 with hi4
      bindv h as vs with hvs
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      obtain ⟨lt0, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi4
      have hlen : res.val.length = 1 := by
        have := congrArg (fun x : Usize => x.val) c4
        simpa [alloc.vec.Vec.len] using this
      refine .inr ⟨by simpa using c1, _, res, res.val[0], rfl, hpb, ?_, ?_⟩
      · apply List.ext_getElem (by simp [hlen])
        intro n h1 h2
        have : n = 0 := by simp at h2; omega
        subst this
        simp
      · have := BeamcProofs.Ssa.push_ok _ _ _ hvs
        simp [absTermSym, this, alloc.vec.Vec.new]
    · exact .inl (bad (iteP_f c4 h))

/-- `src_term` ending in `Raise cl i`: a `Raise cl reason` terminator, `i` the symbol of `reason`. -/
theorem src_term_raise {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
    {cl : U64} {i : U32} {blk : ssa.SsaBlock}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Raise cl i, ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk) :
    ∃ reason uses ops, blk.term = .Raise cl reason ∧
      BeamcCore.CertCheck.ssa.verify.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (ops, ar') ∧ ar'.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.has_none ops.deref = ok false ∧ ops.val = [i] ∧ ps' = ps := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_term at h
  obtain ⟨sb, hsb, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have eb : f.blocks.val[b.val] = blk := by
    rw [List.getElem?_eq_getElem lt] at hb; exact Option.some.inj hb
  obtain ⟨uses, hu, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨⟨ops, ar1⟩, hs, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  cases hov : ar1.overflow
  case true => exact absurd (iteB_t hov h3) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h4 := iteB_f hov h3
  obtain ⟨b1, hb1, h5⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h4
  cases hb1f : b1
  case true => exact absurd (iteB_t hb1f h5) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h6 := iteB_f hb1f h5
  rw [eb] at h6 hu
  generalize blk.term = tm at h6 hu ⊢
  cases tm
  case Switch => exact (src_switch_not_raise h6).elim
  case TailCallBif m fn args =>
    exfalso
    bad_if (arm != 0#u32) as c1 in h6
    bindv h6 as b2 with hb2
    bindv h6 as ⟨op1, imm1, v1⟩ with hpair
    bindv h6 as ⟨paired, ar2, ps1, w1⟩ with hpb
    bad_if ar2.overflow as c3 in h6
    cases paired with
    | none => have e := Result.ok_injective h6; simp at e
    | some res =>
      by_cases c4 : alloc.vec.Vec.len res = 1#usize
      · replace h6 := iteP_t c4 h6
        bindv h6 as i4 with hi4
        bindv h6 as vs with hvs
        have e := Result.ok_injective h6; simp at e
      · have e := Result.ok_injective (iteP_f c4 h6); simp at e
  case TailCallApply m fn args =>
    exfalso
    bindv h6 as v with hv
    rcases src_tail_apply_out h6 with ⟨e, he⟩ | ⟨-, ts, _, _, he, -⟩ <;> cases he
  case TailCallFun fn args =>
    exfalso
    bindv h6 as v with hv
    rcases src_tail_apply_out h6 with ⟨e, he⟩ | ⟨-, ts, _, _, he, -⟩ <;> cases he
  all_goals
    obtain ⟨ts0, hts, h7⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h6
    cases ts0
    case Goto cond edges => exact (srcGoto_not_raise h7).elim
    all_goals first
      | (cases ha : (arm != 0#u32)
         · replace h7 := iteB_f ha h7
           obtain ⟨so, hso, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
           have e := Result.ok_injective h8
           simp only [Prod.mk.injEq] at e
           obtain ⟨rfl, -⟩ := e
           rcases self_tail_entry_out hso with e1 | ⟨vs, e1⟩ <;> simp at e1
         · have e := Result.ok_injective (iteB_t ha h7); simp at e)
      | (have e := Result.ok_injective h7; simp at e; done)
      | (cases ha : (arm != 0#u32)
         · replace h7 := iteB_f ha h7
           cases hl : (alloc.vec.Vec.len ops != 1#usize)
           · replace h7 := iteB_f hl h7
             obtain ⟨i1, hi1, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
             have e := Result.ok_injective h8
             simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Raise.injEq] at e
             obtain ⟨⟨rfl, rfl⟩, rfl, rfl, -⟩ := e
             obtain ⟨lt0, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi1
             have hlen : ops.val.length = 1 := by
               have hl' : alloc.vec.Vec.len ops = 1#usize := by revert hl; simp
               have := congrArg (fun x : Usize => x.val) hl'
               simpa [alloc.vec.Vec.len] using this
             refine ⟨_, uses, ops, rfl, hu, hs, hov, by rw [hb1, hb1f], ?_, rfl⟩
             apply List.ext_getElem (by simp [hlen])
             intro n h1 h2
             have : n = 0 := by simp at h2; omega
             subst this
             simp
           · have e := Result.ok_injective (iteB_t hl h7); simp at e
         · have e := Result.ok_injective (iteB_t ha h7); simp at e)
      | (cases ha : (arm != 0#u32)
         · have e := Result.ok_injective (iteB_f ha h7); simp at e
         · have e := Result.ok_injective (iteB_t ha h7); simp at e)

/-- **Rule 8, the raise row** (rule 10's `Raise`): the terminator is `Raise cl reason`, lowered to
`throwException`, and the symbol `i` of `src_term` denotes the register `reason` reads. -/
theorem src_raise_sound {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Usize} {arm : U32}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {cl : U64} {i : U32} {E : Env} {regs : RegFile} {blk : ssa.SsaBlock} {t : Term}
    (hb : f.blocks.val[b.val]? = some blk)
    (lowered : termExt f base entry blk.term link = some t)
    (term : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Raise cl i, ar', ps', w'))
    (env : EnvDenote (absArena ar) E f entry ps regs (b.val, blk.instrs.val.length))
    (wf : (absArena ar).WF) (bound : (absArena ar').length < NONE)
    (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f) (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, blk.instrs.val.length))
    (rf : RawFlow f) :
    ps' = ps ∧ ∃ reason cls, blk.term = .Raise cl reason ∧ exceptionClass cl = some cls ∧
      t = .throwException cls (operand entry reason) (.constant .nil) ∧
      denote (absArena ar') E i.val = regs (slot entry reason) ∧
      absArena ar <+: absArena ar' ∧ (absArena ar').WF := by
  obtain ⟨reason, uses, ops, hjt, hu, hs, nov1, hn, hops, rfl⟩ := src_term_raise term hb
  have huv : uses.val = [reason] := by
    have h := hu
    rw [hjt] at h
    change BeamcCore.Opt.ssa.verify.term_uses _ _ = _ at h
    unfold BeamcCore.Opt.ssa.verify.term_uses at h
    simpa [alloc.vec.Vec.new] using BeamcProofs.Ssa.push_ok _ _ _ h
  have dom : ∀ u ∈ uses.deref.val, DefDominates f u (b.val, blk.instrs.val.length) := by
    intro u hu'
    rw [BeamcProofs.Ssa.deref_val, huv] at hu'
    obtain ⟨us, eus, hus⟩ := push_ex (alloc.vec.Vec.new ssa.ValId) reason
      (by simp [alloc.vec.Vec.new]; scalar_tac)
    exact pterm b.val blk hb reach us (by rw [hjt]; unfold opt.ir.term_uses; exact eus) u
      (by simp [hus, alloc.vec.Vec.new] at hu' ⊢; exact hu')
  obtain ⟨pre, wf1, -, ops'⟩ := syms_args hs nov1 bound hn env dom wf rf (by
    intro u hu'
    rw [BeamcProofs.Ssa.deref_val, huv] at hu'
    exact rf.term blk (List.mem_of_getElem? hb) u (by rw [hjt]; exact hu'))
  rw [BeamcProofs.Ssa.deref_val, huv, hops] at ops'
  refine ⟨rfl, ?_⟩
  rw [hjt] at lowered
  cases hc : exceptionClass cl with
  | none => simp [termExt, hc] at lowered
  | some cls =>
    simp only [termExt, hc] at lowered
    refine ⟨reason, cls, hjt, rfl, ?_, ?_, pre, wf1⟩
    · simpa using lowered.symm
    · simpa [ArgsDenote] using ops'

theorem clone_valid (v : alloc.vec.Vec ssa.ValId) :
    alloc.vec.CloneVec.clone BeamcCore.CertCheck.ssa.ValId.Insts.CoreCloneClone v = ok v := by
  obtain ⟨s, copied, same⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := BeamcCore.CertCheck.ssa.ValId.Insts.CoreCloneClone.clone) (fun x _ => rfl))
  subst s
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone BeamcCore.CertCheck.ssa.ValId.Insts.CoreCloneClone.clone v.slice) _ = _
  rw [copied, Std.bind_ok]

/-- `src_term` on a `TailCallBif` ending in `Exit ts`: the paired barrier of the call returned one
result symbol `r` and `ts` returns it; it is either `B_CALL_BIF` (a key of `ps.bifs`) or a static
`B_TAIL_APPLY` with `imm = [ma, fa]` (not a key of `ps.bifs`). -/
theorem src_term_bif {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
    {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym} {blk : ssa.SsaBlock}
    {ma fa : U32} {args : alloc.vec.Vec ssa.ValId}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit ts, ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk) (hbif : blk.term = .TailCallBif ma fa args) :
    ∃ ar1 op imm, ∃ (res : alloc.vec.Vec U32) (r : U32), BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar1 f px ps (op, imm, args) w =
        ok (some res, ar', ps', w') ∧ res.val = [r] ∧ absTermSym ts = .ret [r.val] ∧
      ((op = BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_BIF ∧
          BeamcCore.CertCheck.certcheck_mach.path_check.has_key (alloc.vec.Vec.deref ps.bifs)
            (ma, fa, alloc.vec.Vec.len args) = ok true) ∨
       (op = BeamcCore.CertCheck.certcheck_mach.path_check.B_TAIL_APPLY ∧
          imm.val = [UScalar.cast .U64 ma, UScalar.cast .U64 fa] ∧
          BeamcCore.CertCheck.certcheck_mach.path_check.has_key (alloc.vec.Vec.deref ps.bifs)
            (ma, fa, alloc.vec.Vec.len args) = ok false)) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_term at h
  obtain ⟨sb, hsb, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have eb : f.blocks.val[b.val] = blk := by
    rw [List.getElem?_eq_getElem lt] at hb; exact Option.some.inj hb
  obtain ⟨uses, hu, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨⟨ops, ar1⟩, hs, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  cases hov : ar1.overflow
  case true => exact absurd (iteB_t hov h3) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h4 := iteB_f hov h3
  obtain ⟨b1, hb1, h5⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h4
  cases hb1f : b1
  case true => exact absurd (iteB_t hb1f h5) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h6 := iteB_f hb1f h5
  rw [eb, hbif] at h6
  bad_if (arm != 0#u32) as c1 in h6
  bindv h6 as b2 with hb2
  bindv h6 as ⟨op1, imm1, v1⟩ with hpair
  bindv h6 as ⟨paired, ar2, ps1, w1⟩ with hpb
  bad_if ar2.overflow as c3 in h6
  cases paired with
  | none => exact absurd h6 (fun e => by have e' := Result.ok_injective e; simp at e')
  | some res =>
    by_cases c4 : alloc.vec.Vec.len res = 1#usize
    · replace h6 := iteP_t c4 h6
      bindv h6 as i4 with hi4
      bindv h6 as vs with hvs
      have e := Result.ok_injective h6
      simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      obtain ⟨lt0, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi4
      have hlen : res.val.length = 1 := by
        have := congrArg (fun x : Usize => x.val) c4
        simpa [alloc.vec.Vec.len] using this
      have htail : v1 = args ∧
          ((op1 = BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_BIF ∧
              BeamcCore.CertCheck.certcheck_mach.path_check.has_key (alloc.vec.Vec.deref ps.bifs)
                (ma, fa, alloc.vec.Vec.len args) = ok true) ∨
           (op1 = BeamcCore.CertCheck.certcheck_mach.path_check.B_TAIL_APPLY ∧
              imm1.val = [UScalar.cast .U64 ma, UScalar.cast .U64 fa] ∧
              BeamcCore.CertCheck.certcheck_mach.path_check.has_key (alloc.vec.Vec.deref ps.bifs)
                (ma, fa, alloc.vec.Vec.len args) = ok false)) := by
        cases c2 : b2
        · replace hpair := iteB_f c2 hpair
          bindv hpair as i2 with hi2
          bindv hpair as imm with himm
          bindv hpair as i3 with hi3
          bindv hpair as imm' with himm'
          bindv hpair as v2 with hv2
          rw [clone_valid] at hv2
          cases Result.ok_injective hv2
          have ep := Result.ok_injective hpair
          simp only [Prod.mk.injEq] at ep
          obtain ⟨rfl, rfl, rfl⟩ := ep
          have hmi : i2 = UScalar.cast .U64 ma := by simpa [lift] using (Result.ok_injective hi2).symm
          have hfi : i3 = UScalar.cast .U64 fa := by simpa [lift] using (Result.ok_injective hi3).symm
          refine ⟨rfl, .inr ⟨rfl, ?_, by rw [← c2]; exact hb2⟩⟩
          rw [BeamcProofs.Ssa.push_ok _ _ _ himm', BeamcProofs.Ssa.push_ok _ _ _ himm, hmi, hfi]
          simp [alloc.vec.Vec.new]
        · replace hpair := iteB_t c2 hpair
          bindv hpair as imm with himm
          bindv hpair as v2 with hv2
          rw [clone_valid] at hv2
          cases Result.ok_injective hv2
          have ep := Result.ok_injective hpair
          simp only [Prod.mk.injEq] at ep
          obtain ⟨rfl, rfl, rfl⟩ := ep
          exact ⟨rfl, .inl ⟨rfl, by rw [← c2]; exact hb2⟩⟩
      obtain ⟨rfl, hkind⟩ := htail
      refine ⟨ar1, op1, imm1, res, res.val[0], hpb, ?_, ?_, hkind⟩
      · apply List.ext_getElem (by simp [hlen])
        intro n h1 h2
        have : n = 0 := by simp at h2; omega
        subst this
        simp
      · have := BeamcProofs.Ssa.push_ok _ _ _ hvs
        simp [absTermSym, this, alloc.vec.Vec.new]
    · exact absurd (iteP_f c4 h6) (fun e => by have e' := Result.ok_injective e; simp at e')

/-- `src_term` on a `TailCallApply` that did not fail: its one arm, the operands' symbols, and the paired barrier of
the call, whose one result symbol the exit returns. -/
theorem src_term_apply {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
    {o : BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut} {blk : ssa.SsaBlock} {m fn : ssa.ValId}
    {args : alloc.vec.Vec ssa.ValId}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (o, ar', ps', w'))
    (nb : ∀ e, o ≠ .Bad e)
    (hb : f.blocks.val[b.val]? = some blk) (happ : blk.term = .TailCallApply m fn args) :
    arm = 0#u32 ∧ ∃ (uses : alloc.vec.Vec ssa.ValId) (ops : alloc.vec.Vec U32) (ar1 : ssa_sym.sym.Arena)
      (ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym) (us : alloc.vec.Vec ssa.ValId) (res : alloc.vec.Vec U32) (r : U32),
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (ops, ar1) ∧ o = .Exit ts ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.apply_operands m fn args.deref = ok us ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar1 f px ps
        (BeamcCore.CertCheck.certcheck_mach.path_check.B_TAIL_APPLY, alloc.vec.Vec.new U64, us) w =
        ok (some res, ar', ps', w') ∧ res.val = [r] ∧ absTermSym ts = .ret [r.val] := by
  have bad : ∀ {c : U8} {a : ssa_sym.sym.Arena} {q : BeamcCore.CertCheck.certcheck_mach.path_check.P} {d : U64},
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Bad c, a, q, d) ≠ ok (o, ar', ps', w') := fun e => by
    have e' := Result.ok_injective e
    simp only [Prod.mk.injEq] at e'
    exact nb _ e'.1.symm
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_term at h
  bindv h as sb with hsb
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have eb : f.blocks.val[b.val] = blk := by
    rw [List.getElem?_eq_getElem lt] at hb; exact Option.some.inj hb
  bindv h as uses with hu
  bindv h as ⟨ops, ar1⟩ with hs
  cases hov : ar1.overflow
  case true => exact absurd (iteB_t hov h) bad
  replace h := iteB_f hov h
  bindv h as b1 with hb1
  cases hb1f : b1
  case true => exact absurd (iteB_t hb1f h) bad
  replace h := iteB_f hb1f h
  rw [eb, happ] at h
  bindv h as us with h2
  rcases src_tail_apply_out h with ⟨e, he⟩ | ⟨h0, ts, res, r, h1, h3, h4, h5⟩
  · exact absurd he (nb e)
  · exact ⟨h0, uses, ops, ar1, ts, us, res, r, hs, h1, h2, h3, h4, h5⟩

/-- `src_term` on a `TailCallFun` that did not fail: its one arm, the operands' symbols, and the paired barrier of
the call, whose one result symbol the exit returns. -/
theorem src_term_fun {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
    {o : BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut} {blk : ssa.SsaBlock} {fn : ssa.ValId}
    {args : alloc.vec.Vec ssa.ValId}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (o, ar', ps', w'))
    (nb : ∀ e, o ≠ .Bad e)
    (hb : f.blocks.val[b.val]? = some blk) (hfun : blk.term = .TailCallFun fn args) :
    arm = 0#u32 ∧ ∃ (uses : alloc.vec.Vec ssa.ValId) (ops : alloc.vec.Vec U32) (ar1 : ssa_sym.sym.Arena)
      (ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym) (us : alloc.vec.Vec ssa.ValId) (res : alloc.vec.Vec U32) (r : U32),
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (ops, ar1) ∧ o = .Exit ts ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.fun_operands fn args.deref = ok us ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar1 f px ps
        (BeamcCore.CertCheck.certcheck_mach.path_check.B_TAIL_FUN, alloc.vec.Vec.new U64, us) w =
        ok (some res, ar', ps', w') ∧ res.val = [r] ∧ absTermSym ts = .ret [r.val] := by
  have bad : ∀ {c : U8} {a : ssa_sym.sym.Arena} {q : BeamcCore.CertCheck.certcheck_mach.path_check.P} {d : U64},
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Bad c, a, q, d) ≠ ok (o, ar', ps', w') := fun e => by
    have e' := Result.ok_injective e
    simp only [Prod.mk.injEq] at e'
    exact nb _ e'.1.symm
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_term at h
  bindv h as sb with hsb
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have eb : f.blocks.val[b.val] = blk := by
    rw [List.getElem?_eq_getElem lt] at hb; exact Option.some.inj hb
  bindv h as uses with hu
  bindv h as ⟨ops, ar1⟩ with hs
  cases hov : ar1.overflow
  case true => exact absurd (iteB_t hov h) bad
  replace h := iteB_f hov h
  bindv h as b1 with hb1
  cases hb1f : b1
  case true => exact absurd (iteB_t hb1f h) bad
  replace h := iteB_f hb1f h
  rw [eb, hfun] at h
  bindv h as us with h2
  rcases src_tail_apply_out h with ⟨e, he⟩ | ⟨h0, ts, res, r, h1, h3, h4, h5⟩
  · exact absurd he (nb e)
  · exact ⟨h0, uses, ops, ar1, ts, us, res, r, hs, h1, h2, h3, h4, h5⟩

/-- **`src_term` at a terminator that leaves** (`LeftTerm`) ending in `Exit ts`: one paired barrier gave one result
symbol `r`, and `ts` returns it. -/
theorem src_term_left {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
    {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym} {blk : ssa.SsaBlock}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (.Exit ts, ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk) (hl : LeftTerm blk.term) :
    ∃ ar1 op imm args, ∃ (res : alloc.vec.Vec U32) (r : U32),
      BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar1 f px ps (op, imm, args) w = ok
        (some res, ar', ps', w') ∧
      res.val = [r] ∧ absTermSym ts = .ret [r.val] ∧
      (op = BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_BIF ∨
        op = BeamcCore.CertCheck.certcheck_mach.path_check.B_TAIL_APPLY ∨
        op = BeamcCore.CertCheck.certcheck_mach.path_check.B_TAIL_FUN) := by
  rcases hl with ⟨m, fn, a, hl⟩ | ⟨m, fn, a, hl⟩ | ⟨fn, a, hl⟩
  · obtain ⟨ar1, op, imm, res, r, h1, h2, h3, hk⟩ := src_term_bif h hb hl
    exact ⟨ar1, op, imm, a, res, r, h1, h2, h3, hk.elim (fun x => .inl x.1) (fun x => .inr (.inl x.1))⟩
  · obtain ⟨-, _, _, ar1, ts', us, res, r, -, h0, -, h1, h2, h3⟩ := src_term_apply h (fun e he => by cases he) hb hl
    cases h0
    exact ⟨ar1, _, _, us, res, r, h1, h2, h3, .inr (.inl rfl)⟩
  · obtain ⟨-, _, _, ar1, ts', us, res, r, -, h0, -, h1, h2, h3⟩ := src_term_fun h (fun e he => by cases he) hb hl
    cases h0
    exact ⟨ar1, _, _, us, res, r, h1, h2, h3, .inr (.inr rfl)⟩

/-- The operands of a `TailCallBif` are read where the source is not stuck. -/
theorem tail_bif_reads (runtime : Runtime World) (code : Program)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link} {s : State World}
    {t : Term} {ma fa : U32} {args : alloc.vec.Vec ssa.ValId}
    (lowered : termExt f base entry (.TailCallBif ma fa args) link = some t)
    (nostuck : execTerm runtime code s t ≠ .stuck) :
    ∃ vs, (args.val.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs ∧
      vs.length = (alloc.vec.Vec.len args).val := by
  simp only [termExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.term, Option.some.injEq] at lowered
  subst lowered
  cases hrd : (args.val.map (operand entry)).mapM (Operand.read s.frame.regs) with
  | none => exact absurd (by simp only [execTerm, hrd]) nostuck
  | some vs => exact ⟨vs, rfl, by simpa [alloc.vec.Vec.len] using (mapM_get hrd).1⟩

/-- **The step of a `TailCallBif`, whatever the BIF answers**: one reduction is charged, the BIF
runs, and the source returns its value or raises its exception from the process it left. A BIF has
no third outcome (`BifOutcome`). The name is a builtin of the export table and not
`erlang:apply/2,3`, which the source unwraps (`invokeExport`); the checker accepts no tail
`erlang:apply` (`CertCheck/TailBifKey.lean`). -/
theorem tail_bif_exec (runtime : Runtime World) (code : Program)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link} {s : State World}
    {t : Term} {ma fa : U32} {args : alloc.vec.Vec ssa.ValId} {vs : List FullVal}
    {outcome : BifOutcome} {process : Process World} {trace : Trace}
    (lowered : termExt f base entry (.TailCallBif ma fa args) link = some t)
    (hrd : (args.val.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs)
    (hexp : code.exports ma.val fa.val vs.length = .builtin)
    (notApply : runtime.isApply ma.val fa.val vs.length = false)
    (hcb : runtime.callBif (s.charge runtime 1).2.process s.currentModule ma.val fa.val vs =
      (outcome, process, trace)) :
    execTerm runtime code s t =
      ((match outcome with
        | .returned v => returnValue { (s.charge runtime 1).2 with process } v
        | .raised exc => State.raise { (s.charge runtime 1).2 with process } exc).prepend
          trace).prepend (s.charge runtime 1).1 := by
  simp only [termExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.term, Option.some.injEq] at lowered
  subst lowered
  simp only [execTerm, hrd, callExt, invokeExport, notApply, Bool.false_eq_true,
    ↓reduceIte, invokeResolved, hexp]
  rw [show s.charge runtime 1 = ((s.charge runtime 1).1, (s.charge runtime 1).2) from rfl]
  simp only [show (s.charge runtime 1).2.currentModule = s.currentModule from rfl, hcb]
  cases outcome <;> rfl

/-- **Rule 8, the tail BIF exit, a returned value** (`tail_bif_exec`): the walk's exit returns the
paired result symbol `r`, the source the BIF's value. What `r` stands for is the pairing's: it is
not a value of `f`, so the src environment says nothing of it. -/
theorem src_exit_bif (runtime : Runtime World) (code : Program)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Usize} {arm : U32}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym} {s : State World}
    {blk : ssa.SsaBlock} {t : Term} {ma fa : U32} {args : alloc.vec.Vec ssa.ValId} {vs : List FullVal}
    {v : FullVal} {process : Process World} {trace : Trace}
    (hb : f.blocks.val[b.val]? = some blk) (hbif : blk.term = .TailCallBif ma fa args)
    (lowered : termExt f base entry blk.term link = some t)
    (term : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit ts, ar', ps', w'))
    (hrd : (args.val.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs)
    (hexp : code.exports ma.val fa.val vs.length = .builtin)
    (notApply : runtime.isApply ma.val fa.val vs.length = false)
    (hcb : runtime.callBif (s.charge runtime 1).2.process s.currentModule ma.val fa.val vs =
      (.returned v, process, trace)) :
    (∃ r : U32, absTermSym ts = .ret [r.val]) ∧
      execTerm runtime code s t =
        ((returnValue { (s.charge runtime 1).2 with process } v).prepend trace).prepend
          (s.charge runtime 1).1 := by
  rw [hbif] at lowered
  obtain ⟨-, -, -, -, r, -, -, hts, -⟩ := src_term_bif term hb hbif
  exact ⟨⟨r, hts⟩, tail_bif_exec runtime code lowered hrd hexp notApply hcb⟩

/-- **Rule 8, the tail BIF exit, a raise** (TAIL-BIF-RAISE): the source raises the BIF's exception
in the function's own frame, after the BIF's events. The walk's exit symbol (`Return [r]`) describes the
returned case only, so nothing is said of it here. -/
theorem src_exit_bif_raise (runtime : Runtime World) (code : Program)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link} {s : State World}
    {t : Term} {ma fa : U32} {args : alloc.vec.Vec ssa.ValId} {vs : List FullVal}
    {exc : Exception} {process : Process World} {trace : Trace}
    (lowered : termExt f base entry (.TailCallBif ma fa args) link = some t)
    (hrd : (args.val.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs)
    (hexp : code.exports ma.val fa.val vs.length = .builtin)
    (notApply : runtime.isApply ma.val fa.val vs.length = false)
    (hcb : runtime.callBif (s.charge runtime 1).2.process s.currentModule ma.val fa.val vs =
      (.raised exc, process, trace)) :
    execTerm runtime code s t =
      ((State.raise { (s.charge runtime 1).2 with process } exc).prepend trace).prepend
        (s.charge runtime 1).1 :=
  tail_bif_exec runtime code lowered hrd hexp notApply hcb

theorem exit_shape {t : ssa.SsaTerm} {ops : Slice U32} {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym}
    (h : BeamcCore.CertCheck.ssa_sym.ssa.term_sym t ops = ok ts)
    (hs : ((∃ x, ts = .Return x) ∨ (∃ c x, ts = .TailCall c x) ∨ ts = .Unreachable)) :
    ((∃ vs, t = .Return vs) ∨ (∃ c a, t = .TailCallDirect c a) ∨ t = .Unreachable) := by
  have e := term_sym_eq h
  rcases hs with ⟨x, rfl⟩ | ⟨c, x, rfl⟩ | rfl <;> cases t <;> simp_all [absTermSym, termSym]

theorem term_uses_rt {t : ssa.SsaTerm} {uses : alloc.vec.Vec ssa.ValId}
    (hj : ((∃ vs, t = .Return vs) ∨ (∃ c a, t = .TailCallDirect c a) ∨ t = .Unreachable))
    (h : BeamcCore.CertCheck.ssa.verify.term_uses t (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    uses.val = termOperands t := by
  change BeamcCore.Opt.ssa.verify.term_uses t _ = _ at h
  rcases hj with ⟨vs, rfl⟩ | ⟨c, a, rfl⟩ | rfl <;> unfold BeamcCore.Opt.ssa.verify.term_uses at h
  · have := BeamcProofs.Opt.Extracted.VerifyBounds.extend_val _ _ h
    simp [this, termOperands, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val]
  · have := BeamcProofs.Opt.Extracted.VerifyBounds.extend_val _ _ h
    simp [this, termOperands, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val]
  · rw [← Result.ok_injective h]; simp [termOperands, alloc.vec.Vec.new]

theorem term_scoped_rt {f : ssa.SsaFunction} {b : Nat} {blk : ssa.SsaBlock}
    {uses : alloc.vec.Vec ssa.ValId}
    (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f) (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b, blk.instrs.val.length))
    (hb : f.blocks.val[b]? = some blk)
    (hj : ((∃ vs, blk.term = .Return vs) ∨ (∃ c a, blk.term = .TailCallDirect c a) ∨ blk.term = .Unreachable))
    (hu : BeamcCore.CertCheck.ssa.verify.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    ∀ u ∈ uses.val, DefDominates f u (b, blk.instrs.val.length) := by
  have hv := term_uses_rt hj hu
  have hmax := uses.property
  rw [hv] at hmax
  obtain ⟨us, hus, eq⟩ : ∃ us, opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us ∧
      us.val = termOperands blk.term := by
    rcases hj with ⟨vs, hjt⟩ | ⟨c, a, hjt⟩ | hjt <;> rw [hjt] at hmax ⊢ <;> simp only [termOperands] at hmax
    · obtain ⟨r, er, hr⟩ := push_all_ex (alloc.vec.Vec.deref vs) (alloc.vec.Vec.new ssa.ValId)
        (by simp [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val] <;> omega)
      exact ⟨r, er, by simp [hr, termOperands, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val]⟩
    · obtain ⟨r, er, hr⟩ := push_all_ex (alloc.vec.Vec.deref a) (alloc.vec.Vec.new ssa.ValId)
        (by simp [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val] <;> omega)
      exact ⟨r, er, by simp [hr, termOperands, alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val]⟩
    · exact ⟨alloc.vec.Vec.new ssa.ValId, by unfold opt.ir.term_uses; rfl,
        by simp [termOperands, alloc.vec.Vec.new]⟩
  intro u hu'
  rw [hv, ← eq] at hu'
  exact pterm b blk hb reach us hus u hu'

/-- **Rule 8, the exit row**: a `Return` / `TailCallDirect` terminator (`src_term = Exit ts`) is
`TermSound` against its lowered row; rule 10 (`ends`) turns it into the final step. A
`TailCallBif` terminator also ends in `Exit` (the paired barrier's result returned), and is the
barrier-row lemma's case, not this one. -/
theorem src_exit_rows (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Usize} {arm : U32}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym} {E : Env} {s : State World} {blk : ssa.SsaBlock} {t : Term}
    (rows : RowsAt names code m f base entry link b.val)
    (hb : f.blocks.val[b.val]? = some blk)
    (lowered : termExt f base entry blk.term link = some t)
    (term : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit ts, ar', ps', w'))
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, blk.instrs.val.length))
    (wf : (absArena ar).WF) (bound : (absArena ar').length < NONE)
    (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f) (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, blk.instrs.val.length))
    (nbif : ¬ LeftTerm blk.term) (rf : RawFlow f) :
    TermSound runtime code s f base entry (absArena ar') E (absTermSym ts) t := by
  obtain ⟨uses, ops, hu, hs, nov1, hn, hts, -, hsh⟩ := src_term_exit term hb nbif
  have hrt := exit_shape hts hsh
  have dom := term_scoped_rt pterm reach hb hrt hu
  obtain ⟨-, -, inA, ops'⟩ := syms_args hs nov1 bound hn env
    (fun u hu' => dom u (by simpa using hu')) wf rf (by
      intro u hu'
      rw [BeamcProofs.Ssa.deref_val, term_uses_rt hrt hu] at hu'
      refine rf.term blk (List.mem_of_getElem? hb) u ?_
      rcases hrt with ⟨vs, h⟩ | ⟨c, a, h⟩ | h <;> rw [h] at hu' ⊢ <;> exact hu')
  rw [BeamcProofs.Ssa.deref_val, term_uses_rt hrt hu] at ops'
  have inS : ∀ x ∈ ops.val.map (·.val), x < (absArena ar').length :=
    fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact inA y hy
  have hlt : BeamcProofs.Opt.Extracted.CoreToFullSsa.term f base entry (fun _ => none) blk.term link
      = some t := by
    rcases hrt with ⟨vs, h⟩ | ⟨c, a, h⟩ | h <;> (rw [h] at lowered; rw [h]; exact lowered)
  have sound := termSym_sound runtime code s (localEntry := fun _ => none) bound inS hlt ops'
  have teq := term_sym_eq hts
  rw [BeamcProofs.Ssa.deref_val] at teq
  rw [teq]
  exact sound

end BeamcProofs.SsaSym.Ext

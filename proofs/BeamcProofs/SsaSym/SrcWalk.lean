import BeamcProofs.SsaSym.Extracted
import BeamcProofs.SsaSym.SrcLanes
import BeamcProofs.SsaSym.SrcRowTail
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
other value by its constant row (`ConstRegs`). -/
def EnvDenote (ar : Arena) (E : Env) (f : ssa.SsaFunction) (entry : List ssa.ValId)
    (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (regs : RegFile) (pos : Nat × Nat) :
    Prop :=
  (∀ (v : ssa.ValId) (i : Nat), (envOf ps)[v.val]? = some i → i ≠ NONE →
    i < ar.length ∧ denote ar E i = regs (slot entry v)) ∧
  (∀ (v : ssa.ValId), (envOf ps)[v.val]? = some NONE → ps.readable.val[v.val]? = some true →
    E.val v.val = regs (slot entry v)) ∧
  ConstRegs f E entry regs pos ∧
  (∀ (v : ssa.ValId) (i : Nat), (envOf ps)[v.val]? = some i → i ≠ NONE →
    (laneOf f ar i).map valTypeCode = (valType f v).map valTypeCode)

/-- Block `b` of `f` is lowered (`blockExt`) at `blockPc f base b` in module `m` of `code`. -/
def RowsAt (names : ExtCtx) (code : Program) (m : Nat) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (link : Link) (b : Nat) : Prop :=
  ∃ blk rows, f.blocks.val[b]? = some blk ∧ blockExt names f base entry link blk b = some rows ∧
    ∀ j row, rows[j]? = some row → (code.blocks m)[blockPc f base b + j]? = some row

/-- Rows `k … m-1` of block `b` each give `RowOut.Next` (not taken) from the extracted `src_row`
without consuming a barrier pair (no barrier row: those are rule 6's step); between rows the walk
only advances its step counter (the environment is kept). -/
inductive RowsNext (f : ssa.SsaFunction) (px : BeamcCore.CertCheck.certfmt.PathExt) (b : Usize) :
    Nat → ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 → Nat →
      ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 → Prop
  | refl (k : Nat) (st) : RowsNext f px b k st k st
  | step {k m : Nat} {ar ar' : ssa_sym.sym.Arena} {ps ps' ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
      {w w' : U64} {st} (kk : Usize) (hk : kk.val = k)
      (row : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b kk false w =
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar', ps', w'))
      (keep : ps''.env = ps'.env ∧ ps''.readable = ps'.readable ∧ ps''.lits = ps'.lits ∧
        ps''.lit_at = ps'.lit_at ∧ ps''.alive = ps'.alive ∧ ps''.decided = ps'.decided)
      (noPair : ps'.next_pair = ps.next_pair)
      (rest : RowsNext f px b (k + 1) (ar', ps'', w') m st) :
      RowsNext f px b k (ar, ps, w) m st

/-- **`DecidedTrue E ar ps`** (B3, lead 12-17 00:41, Fable 00:49 P1-1; row `JUSTIFIESFAILS-DECIDED`):
every entry `(c, b)` of the walk's `decided` on a value-layer node says what `c` denotes in `E`
(unguarded: the checker's rows read an entry whether or not it denotes, and `⊥` accepts anything).
Entries on a machine-word node are left to rule 9's word layer (`JustifiesWord`'s `CondTrue`). The
walk has it at each push (the source has just evaluated the condition there): an edge or a
switch key whose arm `justifies` accepted, a Fallible row, and ASSUME-STEP's `(c1, true)` on the
`c1`-true run. -/
def DecidedTrue (E : Env) (ar : Arena) (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  ∀ p ∈ ps.decided.val, (¬ ∃ w, ar[p.1.val]? = some (Node.word w)) →
    denoteFails ar E p.1.val = some p.2 ∨ denote ar E p.1.val = some (.bool p.2)

theorem DecidedTrue.of_decided {E : Env} {ar : Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    (h : DecidedTrue E ar ps) (e : ps'.decided = ps.decided) : DecidedTrue E ar ps' := by
  intro p hp; rw [e] at hp; exact h p hp

/-- **The decision rule's conclusion** (`justifies`, not rule 8): an accepted decision on a `Fails`
node (or a `Bool` value node) says whether it holds, under the run invariant `Ok` (B3: path values,
epoch, `ValSem`, true and live literals) and the walk's decided entries being true (`DecidedTrue`:
`justifies` reads `decided`, through `derive_run`'s Γ.vals and the word rules' source-3 premises;
without it a false entry justifies a false conclusion, lead 12-17 00:41). Named here; the decision
rule supplies it. -/
def JustifiesFails (E : Env) (Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop) : Prop :=
  ∀ (ar : ssa_sym.sym.Arena) ps px d (node : U32) (holds : Bool) w ar' w',
    BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
    ar'.overflow = false → (absArena ar').length < NONE →
    absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false ∧
    (Ok ar' ps → DecidedTrue E (absArena ar') ps → ((denoteFails (absArena ar') E node.val).isSome ∨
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

/-- `src_val`: a non-`NONE` result denotes the value's register. -/
theorem src_val_sound {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {u i : U32} {E : Env}
    {entry : List ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_val ar f ps u = ok (i, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (env : EnvDenote (absArena ar) E f entry ps regs pos) (dom : DefDominates f u pos)
    (ne : i.val ≠ NONE) :
    absArena ar <+: absArena ar' ∧ i.val < (absArena ar').length ∧
      denote (absArena ar') E i.val = regs (slot entry u) := by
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
      · exact const_node_sound h nov bound consts dom ne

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
  refine ⟨fun v i hv ne => ?_, env.2.1, env.2.2.1, fun v i hv ne => ?_⟩
  · obtain ⟨lt, d⟩ := env.1 v i hv ne
    exact ⟨Nat.lt_of_lt_of_le lt pre.length_le, by rw [denote_prefix E pre i lt]; exact d⟩
  · rw [laneOf_prefix pre (env.1 v i hv ne).1]; exact env.2.2.2 v i hv ne

/-- What `syms`'s loop keeps. -/
def SymsInv (f : ssa.SsaFunction) (ar0 : ssa_sym.sym.Arena) (vs : List ssa.ValId) (E : Env)
    (entry : List ssa.ValId) (regs : RegFile) (ar1 : ssa_sym.sym.Arena) (out : List U32) : Prop :=
  (ar0.overflow = true → ar1.overflow = true) ∧
  (ar1.overflow = false → (absArena ar1).length < NONE →
    absArena ar0 <+: absArena ar1 ∧ out.length ≤ vs.length ∧
    ∀ j (hj : j < out.length) (hv : j < vs.length), (out[j]'hj).val ≠ NONE →
      (out[j]'hj).val < (absArena ar1).length ∧
      denote (absArena ar1) E (out[j]'hj).val = regs (slot entry (vs[j]'hv)))

theorem syms_loop_sound {f : ssa.SsaFunction} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {vs : Slice ssa.ValId} {E : Env} {entry : List ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    {ar0 : ssa_sym.sym.Arena}
    (env : EnvDenote (absArena ar0) E f entry ps regs pos)
    (dom : ∀ u ∈ vs.val, DefDominates f u pos) :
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
        exact (src_val_sound hsv nov2 bound2 (envDenote_prefix env pre01)
          (dom _ (List.getElem_mem _)) ne).2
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
    (hlane : (laneOf f ar' i).map valTypeCode = (valType f dst).map valTypeCode) :
    EnvDenote ar' E f entry ps' (regs.write (slot entry dst) v) (b, k + 1) := by
  obtain ⟨e1, e2, e3, e4⟩ := env
  have wr : ∀ (w : ssa.ValId), w ≠ dst → (regs.write (slot entry dst) v) (slot entry w) = regs (slot entry w) := by
    intro w hw
    simp only [RegFile.write]
    rw [if_neg (fun e => hw (slot_injective entry e).symm)]
  have wd : (regs.write (slot entry dst) v) (slot entry dst) = some v := by simp [RegFile.write]
  have get : ∀ (w : ssa.ValId), w ≠ dst → (envOf ps')[w.val]? = (envOf ps)[w.val]? := by
    intro w hw
    rw [envUpd, List.getElem?_set_ne]
    intro e; exact hw (UScalar.eq_of_val_eq e).symm
  refine ⟨fun w j hw nj => ?_, fun w hw r => ?_, ?_, fun w j hw nj => ?_⟩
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
        subst hw; exact ⟨hi, by rw [hd, wd]⟩
      · simp [List.getElem?_set, hl] at hw
    · rw [get w hwd] at hw
      obtain ⟨lt, d⟩ := e1 w j hw nj
      exact ⟨Nat.lt_of_lt_of_le lt pre.length_le, by rw [denote_prefix E pre j lt, d, wr w hwd]⟩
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
  obtain ⟨e1, e2, e3, e4⟩ := envDenote_prefix env pre
  refine ⟨fun w j hw nj => e1 w j (keep ▸ hw) nj, fun w hw r => e2 w (keep ▸ hw) (read ▸ r), ?_,
    fun w j hw nj => e4 w j (keep ▸ hw) nj⟩
  intro blk' ins' w n mb mi hr dom
  rcases defDominates_back hb hk dom with mem | back
  · rw [dests] at mem; simp at mem
  · exact e3 blk' ins' w n mb mi hr back

/-! ## Marker rows: one step, erased trace `[]` -/

/-- What a marker row does: one step to the next row, registers and module kept, trace erasing
to `[]` (LV 12-14 21:07: only `evYield` / `evGcSafepoint`). -/
def MarkerStep (runtime : Runtime World) (p : Program) (s : State World) (row : Block) : Prop :=
  ∃ tr s', exec runtime p s row = .next tr s' ∧ eraseInternalEvents tr = [] ∧
    s'.frame.regs = s.frame.regs ∧ s'.frame.point.pc = s.frame.point.pc + 1 ∧
    s'.currentModule = s.currentModule

theorem charge_erase (runtime : Runtime World) (s : State World) (c : Nat) :
    eraseInternalEvents (s.charge runtime c).1 = [] := by
  unfold State.charge Spec.charge
  dsimp only
  split <;> rfl

theorem marker_line (runtime : Runtime World) (p : Program) (s : State World) :
    MarkerStep runtime p s (.prim ⟨.discard, [.constant .nil], [], none⟩) :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

theorem marker_heap (runtime : Runtime World) (p : Program) (s : State World) (w : Nat) :
    MarkerStep runtime p s (.prim ⟨.gcSafepoint w, [], [], none⟩) :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

theorem marker_reds (runtime : Runtime World) (p : Program) (s : State World) (c : Nat) :
    MarkerStep runtime p s (.control (.checkReductions c)) :=
  ⟨_, _, rfl, charge_erase runtime s c, rfl, rfl, rfl⟩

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
      i < ar'.length ∧ denote ar' E i = regs' (slot entry w) ∧
      (laneOf f ar' i).map valTypeCode = (valType f w).map valTypeCode)
    (others : ∀ w, w ∉ tblk.params.val →
      (envOf ps')[w.val]? = (envOf ps)[w.val]? ∧ regs' (slot entry w) = regs (slot entry w))
    (read : ps'.readable = ps.readable) :
    EnvDenote ar' E f entry ps' regs' (t, 0) := by
  obtain ⟨e1, e2, e3, e4⟩ := envDenote_prefix env pre
  refine ⟨fun w j hw nj => ?_, fun w hw r => ?_, ?_, fun w j hw nj => ?_⟩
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
      s'.frame.point.pc = target ∧ s'.frame.regs = s.frame.regs ∧ s'.currentModule = s.currentModule := by
  unfold jump
  split
  · exact ⟨_, _, rfl, charge_erase runtime s 1, rfl, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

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

theorem next_dec_keeps {ps ps1 : BeamcCore.CertCheck.certcheck_mach.path_check.P} {px : BeamcCore.CertCheck.certfmt.PathExt}
    {o : Option BeamcCore.CertCheck.certfmt.Decision} (h : BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = ok (o, ps1)) :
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

theorem next_dec_shape {ps ps1 : BeamcCore.CertCheck.certcheck_mach.path_check.P} {px : BeamcCore.CertCheck.certfmt.PathExt}
    {o : Option BeamcCore.CertCheck.certfmt.Decision} (h : BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = ok (o, ps1)) :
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
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps1 : BeamcCore.CertCheck.certcheck_mach.path_check.P} {key} {w w1 : U64}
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
  bad_if (alloc.vec.Vec.len bar.args != alloc.vec.Vec.len v1) as c7 in h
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
    {px : BeamcCore.CertCheck.certfmt.PathExt} {res : Slice U32} {handler : U32} {takes : Bool} {w w' : U64} {ex : U8}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar ps px res handler takes w = ok (ex, ar', ps', w')) :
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
    {px : BeamcCore.CertCheck.certfmt.PathExt} {res : Slice U32} {handler : U32} {takes : Bool} {w w' : U64} {ex : U8}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar ps px res handler takes w = ok (ex, ar', ps', w')) :
    ps'.next_pair = ps.next_pair := by
  obtain ⟨n, rfl⟩ := exc_decide_shape h
  rfl

/-- What a `Next` row of `srcTail` did (no barrier: rule 6's pairs are not consumed). -/
def TailNext (px : BeamcCore.CertCheck.certfmt.PathExt) (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w : U64)
    (s3 : ssa_sym.ssa.InstrSym) (ar2 ar' : ssa_sym.sym.Arena) (ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w' : U64) : Prop :=
  (s3.kind = .Marker ∧ ar' = ar2 ∧ ps' = ps ∧ w' = w) ∨
  (s3.kind = .Pure ∧ ar' = ar2 ∧ w' = w ∧ ∃ vi i1, s3.defs.val = [(vi, i1)] ∧ i1.val ≠ NONE ∧
    envOf ps' = (envOf ps).set vi.val i1.val ∧ ps'.readable = ps.readable ∧
    (ps'.lits = ps.lits ∧ ps'.lit_at = ps.lit_at ∧ ps'.alive = ps.alive ∧ ps'.decided = ps.decided)) ∨
  (s3.kind = .Fallible ∧ ∃ vi i1 d ps1, s3.defs.val = [(vi, i1)] ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = ok (some d, ps1) ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar2 ps1 px d s3.fails false w = ok (true, ar', w') ∧ ar'.overflow = false ∧
    envOf ps' = (envOf ps).set vi.val i1.val ∧ ps'.readable = ps.readable ∧
    (ps'.lits = ps.lits ∧ ps'.lit_at = ps.lit_at ∧ ps'.alive = ps.alive ∧
      ∃ dv, alloc.vec.Vec.push ps1.decided (s3.fails, false) = ok dv ∧ ps'.decided = dv))

theorem len_one {α} {v : alloc.vec.Vec α} (h : ¬ (alloc.vec.Vec.len v != 1#usize) = true) :
    ∃ x, v.val = [x] := by
  have : v.val.length = 1 := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h
    have := congrArg (·.val) h
    simpa [alloc.vec.Vec.len] using this
  match hv : v.val, this with
  | [x], _ => exact ⟨x, rfl⟩

theorem idx0 {α} {v : alloc.vec.Vec α} {x y : α} (hv : v.val = [x])
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v 0#usize = ok y) : y = x := by
  obtain ⟨hi, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h
  have e : v.val[(0#usize : Usize).val]? = some x := by simp [hv]
  rw [List.getElem?_eq_getElem hi] at e
  exact Option.some.inj e

theorem srcTail_next {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args false w = ok (.Next, ar', ps', w'))
    (noPair : ps'.next_pair = ps.next_pair) :
    BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated f ins = ok false ∧ ∃ s3 ar2,
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧ ar2.overflow = false ∧
      TailNext px ps w s3 ar2 ar' ps' w' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTail at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s3, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  refine ⟨by rw [hb2, hb2f], s3, ar2, hq, hov, ?_⟩
  split at h
  · -- Pure
    rename_i hk
    replace h := iteB_f (c := false) rfl h
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    obtain ⟨⟨vi0, i0⟩, hv⟩ := len_one (v := s3.defs) (by rw [hlen]; decide)
    bindv h as ⟨vi, i1⟩ with hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (idx0 hv hx)
    bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    obtain ⟨rfl, rfl, rfl⟩ := ok_next h
    exact Or.inr (Or.inl ⟨hk, rfl, rfl, _, _, hv, fun e => hne (by
      apply UScalar.eq_of_val_eq; rw [e, none_val]),
      envOf_index_mut _ hi2 hm, rfl, rfl, rfl, rfl, rfl⟩)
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
    refine Or.inr (Or.inr ⟨hk, _, _, d, ps1, hv, hnd, hj, hov3, ?_, e2, ?_⟩)
    · change envOf { ps1 with env := back i1 } = _
      rw [envOf_index_mut _ hi2 hm]
      simp [envOf, e1]
    · obtain ⟨n, rfl⟩ := next_dec_shape hnd
      exact ⟨rfl, rfl, rfl, dv, hdv, rfl⟩
  · -- Raising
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
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as ⟨ex, ar4, ps2', w2⟩ with hex
    bad_ifp ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED as hraised in h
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
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as ⟨ex, ar4, ps2', w2⟩ with hex
    bad_ifp ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED as hraised in h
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

theorem srcTailSend_next {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64} {dst msg : ssa.ValId}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend ar1 f px ps ins dst msg args false w = ok (.Next, ar', ps', w'))
    (noPair : ps'.next_pair = ps.next_pair) :
    BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated f ins = ok false ∧ ∃ s3 ar2,
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧ ar2.overflow = false ∧
      TailNext px ps w s3 ar2 ar' ps' w' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s3, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  refine ⟨by rw [hb2, hb2f], s3, ar2, hq, hov, ?_⟩
  split at h
  · -- Pure
    rename_i hk
    replace h := iteB_f (c := false) rfl h
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    obtain ⟨⟨vi0, i0⟩, hv⟩ := len_one (v := s3.defs) (by rw [hlen]; decide)
    bindv h as ⟨vi, i1⟩ with hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (idx0 hv hx)
    bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    obtain ⟨rfl, rfl, rfl⟩ := ok_next h
    exact Or.inr (Or.inl ⟨hk, rfl, rfl, _, _, hv, fun e => hne (by
      apply UScalar.eq_of_val_eq; rw [e, none_val]),
      envOf_index_mut _ hi2 hm, rfl, rfl, rfl, rfl, rfl⟩)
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
    refine Or.inr (Or.inr ⟨hk, _, _, d, ps1, hv, hnd, hj, hov3, ?_, e2, ?_⟩)
    · change envOf { ps1 with env := back i1 } = _
      rw [envOf_index_mut _ hi2 hm]
      simp [envOf, e1]
    · obtain ⟨n, rfl⟩ := next_dec_shape hnd
      exact ⟨rfl, rfl, rfl, dv, hdv, rfl⟩
  · -- Raising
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
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as ⟨v, ar4⟩ with hv
    bad_if ar4.overflow as hov4 in h
    bad_ifp v = BeamcCore.CertCheck.ssa_sym.sym.NONE as hvn in h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    obtain ⟨-, rfl, -⟩ := ok_next h
    have h1 := pair_barrier_next hp
    have := congrArg (·.val) noPair
    try simp only at this
    omega
  · -- Effect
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
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as ⟨v, ar4⟩ with hv
    bad_if ar4.overflow as hov4 in h
    bad_ifp v = BeamcCore.CertCheck.ssa_sym.sym.NONE as hvn in h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    obtain ⟨-, rfl, -⟩ := ok_next h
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

/-- What a taken failure row did: a fallible row whose decision says it fails, leaving to its
failure block `t`. -/
def TakenOut (px : BeamcCore.CertCheck.certfmt.PathExt) (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w : U64)
    (s3 : ssa_sym.ssa.InstrSym) (ar2 ar' : ssa_sym.sym.Arena) (ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w' : U64) (t : U32) : Prop :=
  s3.kind = .Fallible ∧ ∃ vi i1 d ps1, s3.defs.val = [(vi, i1)] ∧ BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = ok (some d, ps1) ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar2 ps1 px d s3.fails true w = ok (true, ar', w') ∧ ar'.overflow = false ∧
    s3.exit = some t ∧ ∃ v, ps' = { ps1 with decided := v }

/-- U1: a BIF call with an exception edge `t` whose exception check decided it raised: the
row paired its barrier (rule 6) and `exc_decide` justified `SetCC(Eq, result, THE_NON_VALUE)`
true, leaving to `t` with no arguments. -/
def TakenExc (f : ssa.SsaFunction) (px : BeamcCore.CertCheck.certfmt.PathExt)
    (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w : U64) (ins : ssa.SsaInstr)
    (s3 : ssa_sym.ssa.InstrSym) (ar2 ar' : ssa_sym.sym.Arena) (ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P)
    (w' : U64) (t : U32) : Prop :=
  (s3.kind = .Raising ∨ s3.kind = .Effect) ∧ s3.exit = some t ∧ ∃ key r ar3 ps1 w1,
    BeamcCore.CertCheck.certcheck_mach.path_check.barrier_key ins = ok (some key) ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1) ∧
    ar3.overflow = false ∧ alloc.vec.Vec.len s3.defs = alloc.vec.Vec.len r ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar3 ps1 px r.deref t true w1 =
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED, ar', ps', w')

theorem srcTail_taken {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64} {t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args true w = ok (.Left t a, ar', ps', w')) :
    BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated f ins = ok false ∧ ∃ s3 ar2,
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧ ar2.overflow = false ∧
      (TakenOut px ps w s3 ar2 ar' ps' w' t ∨ TakenExc f px ps w ins s3 ar2 ar' ps' w' t) ∧ a.val = [] := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTail at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s3, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  refine ⟨by rw [hb2, hb2f], s3, ar2, hq, hov, ?_⟩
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
      exact ⟨Or.inl ⟨hk, _, _, d, ps1, hv, hnd, hj, hov3, hx, dv, rfl⟩, rfl⟩
  · rename_i hk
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
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as ⟨ex, ar4, ps2, w2⟩ with hex
    by_cases hr : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
    · replace h := iteP_t hr h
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
      refine ⟨Or.inr ⟨Or.inl hk, hx, key, r, ar3, ps1, w1, ho, hp, hov3, ?_, hex⟩, rfl⟩
      simpa using hlr
    · replace h := iteP_f hr h
      bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in h
      bindv h as ps3 with hl
      exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · rename_i hk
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
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as ⟨ex, ar4, ps2, w2⟩ with hex
    by_cases hr : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
    · replace h := iteP_t hr h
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
      refine ⟨Or.inr ⟨Or.inr hk, hx, key, r, ar3, ps1, w1, ho, hp, hov3, ?_, hex⟩, rfl⟩
      simpa using hlr
    · replace h := iteP_f hr h
      bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in h
      bindv h as ps3 with hl
      exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd (iteB_t (c := true) rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')

theorem srcTailSend_taken {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64} {t : U32} {a : alloc.vec.Vec U32} {dst msg : ssa.ValId}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend ar1 f px ps ins dst msg args true w = ok (.Left t a, ar', ps', w')) :
    BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated f ins = ok false ∧ ∃ s3 ar2,
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧ ar2.overflow = false ∧
      (TakenOut px ps w s3 ar2 ar' ps' w' t ∨ TakenExc f px ps w ins s3 ar2 ar' ps' w' t) ∧ a.val = [] := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s3, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  refine ⟨by rw [hb2, hb2f], s3, ar2, hq, hov, ?_⟩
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
      exact ⟨Or.inl ⟨hk, _, _, d, ps1, hv, hnd, hj, hov3, hx, dv, rfl⟩, rfl⟩
  · rename_i hk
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
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as ⟨v, ar4⟩ with hv
    bad_if ar4.overflow as hov4 in h
    bad_ifp v = BeamcCore.CertCheck.ssa_sym.sym.NONE as hvn in h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · rename_i hk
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
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as ⟨v, ar4⟩ with hv
    bad_if ar4.overflow as hov4 in h
    bad_ifp v = BeamcCore.CertCheck.ssa_sym.sym.NONE as hvn in h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd (iteB_t (c := true) rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')

/-- **`src_row` without a taken failure**, decomposed: a `Next` row that consumed no barrier pair
read its block row, interned its operands and its `instr_sym`, and did what `TailNext` says. -/
theorem src_row_next {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k false w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar', ps', w'))
    (noPair : ps'.next_pair = ps.next_pair) :
    ∃ blk ins uses args ar1,
      f.blocks.val[b.val]? = some blk ∧ blk.instrs.val[k.val]? = some ins ∧
      BeamcCore.CertCheck.ssa.verify.instr_uses ins (alloc.vec.Vec.new _) = ok uses ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (args, ar1) ∧ ar1.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.has_none args.deref = ok false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated f ins = ok false ∧ ∃ s3 ar2,
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧ ar2.overflow = false ∧
      TailNext px ps w s3 ar2 ar' ps' w' := by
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
  cases ins
  case ConstSmall x0 x1 =>
    exact srcTail_next (ins := (.ConstSmall x0 x1)) h7 noPair
  case ConstAtom x0 x1 =>
    exact srcTail_next (ins := (.ConstAtom x0 x1)) h7 noPair
  case ConstNil x0 =>
    exact srcTail_next (ins := (.ConstNil x0)) h7 noPair
  case ConstFloatBits x0 x1 =>
    exact srcTail_next (ins := (.ConstFloatBits x0 x1)) h7 noPair
  case BoxI64 x0 x1 =>
    exact srcTail_next (ins := (.BoxI64 x0 x1)) h7 noPair
  case UnboxI64 x0 x1 x2 =>
    exact srcTail_next (ins := (.UnboxI64 x0 x1 x2)) h7 noPair
  case Add x0 x1 x2 x3 =>
    exact srcTail_next (ins := (.Add x0 x1 x2 x3)) h7 noPair
  case Sub x0 x1 x2 x3 =>
    exact srcTail_next (ins := (.Sub x0 x1 x2 x3)) h7 noPair
  case Mul x0 x1 x2 x3 =>
    exact srcTail_next (ins := (.Mul x0 x1 x2 x3)) h7 noPair
  case IntDiv x0 x1 x2 x3 =>
    exact srcTail_next (ins := (.IntDiv x0 x1 x2 x3)) h7 noPair
  case IntRem x0 x1 x2 x3 =>
    exact srcTail_next (ins := (.IntRem x0 x1 x2 x3)) h7 noPair
  case CmpEq x0 x1 x2 =>
    exact srcTail_next (ins := (.CmpEq x0 x1 x2)) h7 noPair
  case CmpLt x0 x1 x2 =>
    exact srcTail_next (ins := (.CmpLt x0 x1 x2)) h7 noPair
  case MakeTuple x0 x1 x2 =>
    exact srcTail_next (ins := (.MakeTuple x0 x1 x2)) h7 noPair
  case TupleGet x0 x1 x2 =>
    exact srcTail_next (ins := (.TupleGet x0 x1 x2)) h7 noPair
  case MakeCons x0 x1 x2 =>
    exact srcTail_next (ins := (.MakeCons x0 x1 x2)) h7 noPair
  case ConsHead x0 x1 =>
    exact srcTail_next (ins := (.ConsHead x0 x1)) h7 noPair
  case ConsTail x0 x1 =>
    exact srcTail_next (ins := (.ConsTail x0 x1)) h7 noPair
  case CallDirect x0 x1 x2 x3 =>
    exact srcTail_next (ins := (.CallDirect x0 x1 x2 x3)) h7 noPair
  case CallBif x0 x1 x2 x3 x4 =>
    obtain ⟨hk, hhk, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
    cases hkb : hk
    · exact absurd (iteB_f hkb h8) bad_ne
    · exact srcTail_next (ins := .CallBif x0 x1 x2 x3 x4) (iteB_t hkb h8) noPair
  case CallApply x0 x1 x2 x3 x4 =>
    exact srcTail_next (ins := (.CallApply x0 x1 x2 x3 x4)) h7 noPair
  case Send x0 x1 x2 x3 =>
    exact srcTailSend_next (ins := .Send x0 x1 x2 x3) (dst := x0) (msg := x2) h7 noPair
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

/-- **`src_row` with a taken failure**, decomposed. -/
theorem src_row_taken {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize} {w w' : U64}
    {t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k true w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Left t a, ar', ps', w')) :
    ∃ blk ins uses args ar1,
      f.blocks.val[b.val]? = some blk ∧ blk.instrs.val[k.val]? = some ins ∧
      BeamcCore.CertCheck.ssa.verify.instr_uses ins (alloc.vec.Vec.new _) = ok uses ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (args, ar1) ∧ ar1.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.has_none args.deref = ok false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated f ins = ok false ∧ ∃ s3 ar2,
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧ ar2.overflow = false ∧
      (TakenOut px ps w s3 ar2 ar' ps' w' t ∨ TakenExc f px ps w ins s3 ar2 ar' ps' w' t) ∧ a.val = [] := by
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
  cases ins
  case ConstSmall x0 x1 =>
    exact srcTail_taken (ins := (.ConstSmall x0 x1)) h7
  case ConstAtom x0 x1 =>
    exact srcTail_taken (ins := (.ConstAtom x0 x1)) h7
  case ConstNil x0 =>
    exact srcTail_taken (ins := (.ConstNil x0)) h7
  case ConstFloatBits x0 x1 =>
    exact srcTail_taken (ins := (.ConstFloatBits x0 x1)) h7
  case BoxI64 x0 x1 =>
    exact srcTail_taken (ins := (.BoxI64 x0 x1)) h7
  case UnboxI64 x0 x1 x2 =>
    exact srcTail_taken (ins := (.UnboxI64 x0 x1 x2)) h7
  case Add x0 x1 x2 x3 =>
    exact srcTail_taken (ins := (.Add x0 x1 x2 x3)) h7
  case Sub x0 x1 x2 x3 =>
    exact srcTail_taken (ins := (.Sub x0 x1 x2 x3)) h7
  case Mul x0 x1 x2 x3 =>
    exact srcTail_taken (ins := (.Mul x0 x1 x2 x3)) h7
  case IntDiv x0 x1 x2 x3 =>
    exact srcTail_taken (ins := (.IntDiv x0 x1 x2 x3)) h7
  case IntRem x0 x1 x2 x3 =>
    exact srcTail_taken (ins := (.IntRem x0 x1 x2 x3)) h7
  case CmpEq x0 x1 x2 =>
    exact srcTail_taken (ins := (.CmpEq x0 x1 x2)) h7
  case CmpLt x0 x1 x2 =>
    exact srcTail_taken (ins := (.CmpLt x0 x1 x2)) h7
  case MakeTuple x0 x1 x2 =>
    exact srcTail_taken (ins := (.MakeTuple x0 x1 x2)) h7
  case TupleGet x0 x1 x2 =>
    exact srcTail_taken (ins := (.TupleGet x0 x1 x2)) h7
  case MakeCons x0 x1 x2 =>
    exact srcTail_taken (ins := (.MakeCons x0 x1 x2)) h7
  case ConsHead x0 x1 =>
    exact srcTail_taken (ins := (.ConsHead x0 x1)) h7
  case ConsTail x0 x1 =>
    exact srcTail_taken (ins := (.ConsTail x0 x1)) h7
  case CallDirect x0 x1 x2 x3 =>
    exact srcTail_taken (ins := (.CallDirect x0 x1 x2 x3)) h7
  case CallBif x0 x1 x2 x3 x4 =>
    obtain ⟨hk, hhk, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
    cases hkb : hk
    · exact absurd (iteB_f hkb h8) (fun e => by have e' := Result.ok_injective e; simp at e')
    · exact srcTail_taken (ins := .CallBif x0 x1 x2 x3 x4) (iteB_t hkb h8)
  case CallApply x0 x1 x2 x3 x4 =>
    exact srcTail_taken (ins := (.CallApply x0 x1 x2 x3 x4)) h7
  case Send x0 x1 x2 x3 =>
    exact srcTailSend_taken (ins := .Send x0 x1 x2 x3) (dst := x0) (msg := x2) h7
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

/-- The operands of a row whose `syms` returned no `NONE`: `ArgsDenote` in the grown arena. -/
theorem syms_args {ar ar1 : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {vs : Slice ssa.ValId} {args : alloc.vec.Vec U32} {E : Env} {entry : List ssa.ValId}
    {regs : RegFile} {pos : Nat × Nat}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps vs = ok (args, ar1)) (nov : ar1.overflow = false)
    (bound : (absArena ar1).length < NONE) (hn : BeamcCore.CertCheck.certcheck_mach.path_check.has_none args.deref = ok false)
    (env : EnvDenote (absArena ar) E f entry ps regs pos)
    (dom : ∀ u ∈ vs.val, DefDominates f u pos) (wf : (absArena ar).WF) :
    absArena ar <+: absArena ar1 ∧ (absArena ar1).WF ∧ (∀ a ∈ args.val, a.val < (absArena ar1).length) ∧
      ArgsDenote (absArena ar1) E entry regs vs.val (args.val.map (·.val)) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at h
  have init : SymsInv f ar vs.val E entry regs ar [] :=
    ⟨id, fun _ _ => ⟨List.prefix_refl _, by simp, fun j hj => absurd hj (by simp)⟩⟩
  obtain ⟨inv, hlen⟩ := syms_loop_sound env dom ar (alloc.vec.Vec.new U32) 0#usize args ar1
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
    exact ((get j hj h1 (nn _ (by simpa using List.getElem_mem hj))).2).symm ▸ rfl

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

theorem DecidedTrue.mono {E : Env} {ar ar' : Arena} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    (pre : ar <+: ar') (h : DecidedTrue E ar ps) : DecidedTrue E ar' ps := by
  intro p hp hnw
  by_cases hw : ∃ w, ar[p.1.val]? = some (Node.word w)
  · obtain ⟨w, hw⟩ := hw
    exact absurd ⟨w, by obtain ⟨t, rfl⟩ := pre; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hw).1]; exact hw⟩ hnw
  rcases h p hp hw with hf | hd
  · have lt : p.1.val < ar.length := by
      by_contra hge
      rw [show denoteFails ar E p.1.val = none by
        unfold denoteFails; rw [List.getElem?_eq_none (by omega)]] at hf
      cases hf
    exact .inl (by rw [denoteFails_prefix E pre lt]; exact hf)
  · exact .inr (by rw [denote_prefix E pre _ (denote_lt hd)]; exact hd)

theorem recipe_marker {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat}
    (h : recipe f ins args = .marker) :
    (∃ l, ins = .Line l) ∨ (∃ w, ins = .HeapCheck w) ∨ (∃ c, ins = .RedsCheck c) := by
  cases ins <;> simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;> simp_all

theorem recipe_pure_dests {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat}
    {d : ssa.ValId} {t : STree} (h : recipe f ins args = .pure d t) :
    BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins = [d] := by
  cases ins <;> simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
    simp_all [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations]

theorem recipe_fallible_shape {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat}
    {d : ssa.ValId} {t u : STree} {e : ssa.BlockId} (h : recipe f ins args = .fallible d t u e) :
    BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins = [d] ∧ ∃ o a b, u = .fails o a b := by
  refine ⟨?_, ?_⟩
  · cases ins <;> simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
      simp_all [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations]
  · cases ins <;> simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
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
  obtain ⟨a, b, c, d⟩ := env
  exact ⟨fun v i h => a v i (e1 ▸ h), fun v h r => b v (e1 ▸ h) (e2 ▸ r), c, fun v i h => d v i (e1 ▸ h)⟩

/-- `q` claims no more than `p`: every value `q` binds, `p` binds to the same node; every value `q`
leaves unbound and readable, `p` leaves unbound and readable too (ASSUME-STEP's unbinding). -/
def Forgets (p q : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  (∀ (v : ssa.ValId) (i : Nat), (envOf q)[v.val]? = some i → i ≠ NONE → (envOf p)[v.val]? = some i) ∧
  (∀ (v : ssa.ValId), (envOf q)[v.val]? = some NONE → q.readable.val[v.val]? = some true →
    (envOf p)[v.val]? = some NONE ∧ p.readable.val[v.val]? = some true)

theorem Forgets.of_eq {p q : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    (e1 : envOf q = envOf p) (e2 : q.readable = p.readable) : Forgets p q :=
  ⟨fun v i h _ => e1 ▸ h, fun v h r => ⟨e1 ▸ h, e2 ▸ r⟩⟩

/-- Forgetting bindings only weakens `EnvDenote`. -/
theorem Forgets.envDenote {ar : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote ar E f entry ps regs pos) (h : Forgets ps ps') :
    EnvDenote ar E f entry ps' regs pos := by
  obtain ⟨e1, e2, e3, e4⟩ := env
  refine ⟨fun v i hv ni => e1 v i (h.1 v i hv ni) ni, fun v hv r => ?_, e3,
    fun v i hv ni => e4 v i (h.1 v i hv ni) ni⟩
  obtain ⟨h1, h2⟩ := h.2 v hv r
  exact e2 v h1 h2

theorem arg_lt {args : List Nat} {k : Nat} (hin : ∀ a ∈ args, a < k) {j : Nat}
    (hj : j < args.length) : arg args j < k := by
  simp only [arg, List.getElem?_eq_getElem hj, Option.getD_some]
  exact hin _ (List.getElem_mem hj)

@[simp] theorem boxT_Ok {k : Nat} {bx : Bool} {t : STree} :
    (boxT bx t).Ok k ↔ t.Ok k ∧ (bx = true → t.isAbsent = false) := by
  cases bx <;> cases t <;> simp [boxT, STree.Ok, STree.isAbsent]

/-- Every tree of a pure / fallible recipe reads only symbols below `k` (its operands'). -/
theorem recipe_ok {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat} {k : Nat}
    (hl : (symOperands ins).length = args.length) (hin : ∀ a ∈ args, a < k) :
    (∀ d t, recipe f ins args = .pure d t → t.Ok k) ∧
    (∀ d t u e, recipe f ins args = .fallible d t u e → t.Ok k ∧ u.Ok k) := by
  have A : ∀ j, j < args.length → arg args j < k := fun j hj => arg_lt hin hj
  have L := listTree_ok (k := k) hin
  cases ins <;> simp only [symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands] at hl <;>
    refine ⟨fun d t h => ?_, fun d t u e h => ?_⟩ <;>
    simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
    simp_all [STree.Ok, STree.isAbsent, IsLeafNode]
  all_goals (try (obtain ⟨-, rfl⟩ := h)) <;> (try (obtain ⟨-, rfl, rfl, -⟩ := h)) <;>
    simp_all [STree.Ok, STree.isAbsent, IsLeafNode] <;> (try omega)

/-- The arena after a supported, non-raising `instr_sym` is well-formed. -/
theorem realized_wf_of {ar ar' : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {syms : List Nat}
    {r : InstrSym} (rel : InstrSymR ar f ins syms ar' r) (wf : ar.WF)
    (hl : (symOperands ins).length = syms.length) (hin : ∀ a ∈ syms, a < ar.length)
    (hk : r.kind ≠ .unsupported) (hr : r.kind ≠ .raising) : ar'.WF := by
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
    obtain ⟨mid, i, j, R1, R2, rfl⟩ := RR
    exact absurd rfl hr
  case effect ds => rw [RR.1]; exact wf
  case marker => rw [RR.1]; exact wf
  case effectExit d e => rw [RR.1]; exact wf
  case unsupported => exact absurd RR.2 hk

theorem push_ex (v : alloc.vec.Vec ssa.ValId) (x : ssa.ValId) (h : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] :=
  (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1 (alloc.vec.Vec.push_spec v x h)

theorem push_all_ex (s : Slice ssa.ValId) (out : alloc.vec.Vec ssa.ValId)
    (fits : out.val.length + s.val.length ≤ Usize.max) :
    ∃ r, opt.ir.push_all s out = ok r ∧ r.val = out.val ++ s.val := by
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

/-- **`instr_sym`'s growth** on a supported, non-raising row: the arena grows by src nodes, stays
well-formed and typed. -/
theorem instr_grow {A A' : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {syms : List Nat}
    {r : InstrSym} (rel : InstrSymR A f ins syms A' r) (hk : r.kind ≠ .unsupported)
    (hr : r.kind ≠ .raising) (hl : (symOperands ins).length = syms.length)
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
    exfalso
    have RR' := rel.2.resolve_left hk
    rw [hrc] at RR'
    simp only [RecipeR] at RR'
    rcases RR' with ⟨_, _, _, _, _, hrr⟩
    rw [hrr] at hr
    exact hr rfl
  case effect ds =>
    obtain ⟨rfl, -⟩ := RR
    exact ⟨List.prefix_refl _, NewSrc.refl _, fun w => ⟨w, id⟩⟩
  case marker =>
    obtain ⟨rfl, -⟩ := RR
    exact ⟨List.prefix_refl _, NewSrc.refl _, fun w => ⟨w, id⟩⟩
  case effectExit d e =>
    obtain ⟨rfl, -⟩ := RR
    exact ⟨List.prefix_refl _, NewSrc.refl _, fun w => ⟨w, id⟩⟩
  case unsupported =>
    exact absurd RR.2 hk

/-- What the walk did with a row whose `instr_sym` is `s3` (arena `ar2` after it): a marker
kept the environment; a pure row bound its one destination; a fallible row bound it too, after a
decision whose arena growth says the row does not fail. -/
def RowEff (E : Env) (s3 : ssa_sym.ssa.InstrSym) (ar2 ar' : ssa_sym.sym.Arena)
    (ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  (s3.kind = .Marker ∧ ar' = ar2 ∧ envOf ps' = envOf ps ∧ ps'.readable = ps.readable) ∨
  (s3.kind = .Pure ∧ ar' = ar2 ∧ ∃ vi i1, s3.defs.val = [(vi, i1)] ∧ i1.val ≠ NONE ∧
    envOf ps' = (envOf ps).set vi.val i1.val ∧ ps'.readable = ps.readable) ∨
  (s3.kind = .Fallible ∧ absArena ar2 <+: absArena ar' ∧ ((absArena ar2).WF → (absArena ar').WF) ∧
    ((denoteFails (absArena ar') E s3.fails.val).isSome →
      denoteFails (absArena ar') E s3.fails.val = some false) ∧
    ∃ vi i1, s3.defs.val = [(vi, i1)] ∧ envOf ps' = (envOf ps).set vi.val i1.val ∧
      ps'.readable = ps.readable)

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **One walked row, from its pieces** (`src_row`'s `Next` row, or a fork arm's row): the
row's operands interned, its `instr_sym`, and what the walk did with it (`RowEff`). -/
theorem row_step_core (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {b k : Usize}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {E : Env} {s : State World}
    (rows : RowsAt names code m f base entry link b.val)
    {blk : ssa.SsaBlock} {ins : ssa.SsaInstr} {uses : alloc.vec.Vec ssa.ValId} {args : alloc.vec.Vec U32}
    {ar1 ar2 : ssa_sym.sym.Arena} {s3 : ssa_sym.ssa.InstrSym}
    (hb : f.blocks.val[b.val]? = some blk) (hk : blk.instrs.val[k.val]? = some ins)
    (hu : BeamcCore.CertCheck.ssa.verify.instr_uses ins (alloc.vec.Vec.new _) = ok uses)
    (hs : BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (args, ar1))
    (nov1 : ar1.overflow = false)
    (hn : BeamcCore.CertCheck.certcheck_mach.path_check.has_none args.deref = ok false)
    (hq : BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2))
    (nov2 : ar2.overflow = false) (eff : RowEff E s3 ar2 ar' ps ps')
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + k.val)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, k.val))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (noCaught : ∀ blk ins, f.blocks.val[b.val]? = some blk → ins ∈ blk.instrs.val →
      NoCaughtEdge f base ins)
    (uniq : UniqueDefs f)
    (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f) (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k.val))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) (dsafe : DstSafe f) :
    ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      eraseInternalEvents tr = [] ∧ s'.currentModule = m ∧
      s'.frame.point.pc = blockPc f base b.val + (k.val + 1) ∧
      EnvDenote (absArena ar') E f entry ps' s'.frame.regs (b.val, k.val + 1) ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k.val + 1) ∧
      -- the not-taken failure check is false (the source went on): `JUSTIFIESFAILS-DECIDED`'s push
      (s3.kind = .Fallible → denoteFails (absArena ar') E s3.fails.val = some false) := by
  have reach' := preach_row hb (List.getElem?_eq_some_iff.mp hk).1 reach
  have huses : uses.val = symOperands ins := cc_uses_eq hu
  obtain ⟨pre2, wfup, fails⟩ : absArena ar2 <+: absArena ar' ∧
      ((absArena ar2).WF → (absArena ar').WF) ∧
      (s3.kind = .Fallible → (denoteFails (absArena ar') E s3.fails.val).isSome →
        denoteFails (absArena ar') E s3.fails.val = some false) := by
    rcases eff with ⟨hk', rfl, -⟩ | ⟨hk', rfl, -⟩ | ⟨hk', p, w2, d', -⟩
    · exact ⟨List.prefix_refl _, id, fun e => by rw [hk'] at e; cases e⟩
    · exact ⟨List.prefix_refl _, id, fun e => by rw [hk'] at e; cases e⟩
    · exact ⟨p, w2, fun _ => d'⟩
  have l2 := pre2.length_le
  have bound2 : (absArena ar2).length < NONE := by omega
  have rel := instr_sym_realizes hq nov2 bound2
  have l1 := rel.1.length_le
  have bound1 : (absArena ar1).length < NONE := by omega
  have dom : ∀ u ∈ uses.deref.val, DefDominates f u (b.val, k.val) := by
    intro u hu'
    rw [BeamcProofs.Ssa.deref_val, huses] at hu'
    exact row_scoped pscope reach hb hk hu u hu'
  obtain ⟨pre01, wf1, inA, ops⟩ := syms_args hs nov1 bound1 hn env dom wf
  have dchk : ∀ ins (d : ssa.ValId) n, baseRecipe f ins [] = .pure d (.leaf n) → DstChecked f ins :=
    fun ins d n hr => dsafe ins [] d _ (.inl (const_recipe hr []))
  have alanes := (syms_lanes hs nov1 bound1 hn (fun v j hv ne => (env.1 v j hv ne).1)
    env.2.2.2 dchk).2.2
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
  have nc := noCaught blk ins hb (List.mem_of_getElem? hk)
  have inS : ∀ a ∈ args.val.map (·.val), a < (absArena ar1).length :=
    fun a ha => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact inA x hx
  have sound := instrSymR_sound runtime code s wf1 bound2 (by omega) inS
    nc lowered ops literals hnames rel
  have nostuck := safeFrom_now safe
  rw [hstep] at nostuck
  have preA : absArena ar <+: absArena ar' := pre01.trans (rel.1.trans pre2)
  rcases eff with ⟨hk', rfl, hkeep, hkeepr⟩ | ⟨hk', rfl, vi, i1, hdefs, hne, henv, hread⟩ |
      ⟨hk', -, -, -, vi, i1, hdefs, henv, hread⟩
  · -- a marker row
    have hm := recipe_marker (rel_marker rel hk')
    obtain ⟨tr, s', ex, er, regs, pc, md⟩ := marker_rows runtime code s hm lowered
    refine ⟨s', tr, by rw [BeamcProofs.Top.resumeStep_next (by rw [hstep]; exact ex)], er,
      by rw [md, at_.1], by rw [pc, at_.2]; omega, ?_, realized_wf_of rel wf1 (List.Forall₂.length_eq ops) inS (by simp [absInstrSym, absKind, hk']) (by simp [absInstrSym, absKind, hk']), reach',
      fun h => by rw [hk'] at h; cases h⟩
    rw [regs]
    refine envDenote_skip env preA hb hk ?_ hkeep hkeepr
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
      refine ⟨_, [], by rw [BeamcProofs.Top.resumeStep_next (by rw [hstep]; exact ex)], rfl,
        by rw [emd, at_.1], by rw [epc, at_.2]; omega, ?_, realized_wf_of rel wf1 (List.Forall₂.length_eq ops) inS (by simp [absInstrSym, absKind, hk']) (by simp [absInstrSym, absKind, hk']), reach',
      fun h => by rw [hk'] at h; cases h⟩
      rw [eregs]
      refine envDenote_define env preA hb hk (recipe_pure_dests hrc) uniq (denote_lt hv) hv
        hne henv hread ?_ ?_
      · intro n hr
        rw [const_recipe hr] at hrc
        cases hrc
        have := realized_denote_after E R (List.prefix_refl _) wf1 (baseRecipe_leaf hr) rfl bound2
        rw [hv] at this
        exact this.symm
      · rw [realized_lane R (by omega)]
        exact ((recipe_typed alanes (dsafe ins _ vi t (.inl hrc)) hlen).1 vi t hrc).2
  · -- a fallible row, not taken
    obtain ⟨t, u, e, mid, hrc, R1, R2⟩ := rel_fallible rel hk' hdefs
    obtain ⟨dests, o, a', b', rfl⟩ := recipe_fallible_shape hrc
    have jlt := realized_fails_lt R2
    have ex := sound
    unfold InstrSound at ex
    simp only [absInstrSym, absKind, hk', hdefs, List.map_cons, List.map_nil] at ex
    obtain ⟨target, -, ex⟩ := ex
    have hdf : (denoteFails (absArena ar2) E s3.fails.val).isSome := by
      cases hd0 : denoteFails (absArena ar2) E s3.fails.val
      · rw [hd0] at ex; rw [ex] at nostuck; exact absurd rfl nostuck
      · rfl
    have hf : denoteFails (absArena ar2) E s3.fails.val = some false := by
      rw [← denoteFails_prefix E pre2 jlt]
      exact fails hk' (by rw [denoteFails_prefix E pre2 jlt]; exact hdf)
    rw [hf] at ex
    cases hv : denote (absArena ar2) E i1.val with
    | none => rw [ex, hv] at nostuck; exact absurd rfl nostuck
    | some v =>
      rw [hv] at ex
      have ilt := denote_lt hv
      have hv' : denote (absArena ar') E i1.val = some v := by rw [denote_prefix E pre2 _ ilt]; exact hv
      obtain ⟨epc, emd, eregs⟩ := advance_withRegs_pc s (s.frame.regs.write (slot entry vi) v)
      refine ⟨_, [], by rw [BeamcProofs.Top.resumeStep_next (by rw [hstep]; exact ex)], rfl,
        by rw [emd, at_.1], by rw [epc, at_.2]; omega, ?_, wfup (realized_wf_of rel wf1 (List.Forall₂.length_eq ops) inS (by simp [absInstrSym, absKind, hk']) (by simp [absInstrSym, absKind, hk'])), reach',
        fun _ => by rw [denoteFails_prefix E pre2 jlt]; exact hf⟩
      rw [eregs]
      refine envDenote_define env preA hb hk dests uniq (Nat.lt_of_lt_of_le ilt l2) hv'
        (fun e => by have := Nat.lt_of_lt_of_le ilt l2; omega) henv hread ?_ ?_
      · intro n hr
        rw [const_recipe hr] at hrc
        cases hrc
      · have tok := ((recipe_ok (f := f) hlen inS).2 vi t _ e hrc).1
        have pmid := realized_prefix R2
        have imid : i1.val < mid.length := by
          rcases realized_lt_or_none R1 tok with h1 | h1
          · exact h1
          · exfalso; rw [h1] at ilt; omega
        rw [laneOf_prefix (pmid.trans pre2) imid, realized_lane R1 (by have := pmid.length_le; omega)]
        exact ((recipe_typed alanes (dsafe ins _ vi t (.inr ⟨_, e, hrc⟩)) hlen).2 vi t _ e hrc).2.2

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **One `Next` row** (not taken, no barrier pair): one resumed src step with an erased trace,
`EnvDenote` one row on, the arena still well-formed. -/
theorem src_row_step (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b k : Usize}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64} {E : Env} {s : State World}
    (rows : RowsAt names code m f base entry link b.val)
    (row : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k false w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar', ps', w'))
    (noPair : ps'.next_pair = ps.next_pair)
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + k.val)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, k.val))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (noCaught : ∀ blk ins, f.blocks.val[b.val]? = some blk → ins ∈ blk.instrs.val →
      NoCaughtEdge f base ins)
    (uniq : UniqueDefs f)
    (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f) (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k.val))
    {Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop} (just : JustifiesFails E Ok)
    (okIns : ∀ a q n, Ok a q → Ok a { q with next_dec := n }) (okRow : Ok ar' ps)
    -- `JUSTIFIESFAILS-DECIDED`: the decided entries are true (P2 carries it as the walk invariant)
    (dtrue : DecidedTrue E (absArena ar') ps)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) (dsafe : DstSafe f) :
    ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      eraseInternalEvents tr = [] ∧ s'.currentModule = m ∧
      s'.frame.point.pc = blockPc f base b.val + (k.val + 1) ∧
      EnvDenote (absArena ar') E f entry ps' s'.frame.regs (b.val, k.val + 1) ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k.val + 1) ∧ DecidedTrue E (absArena ar') ps' := by
  obtain ⟨blk, ins, uses, args, ar1, hb, hk, hu, hs, nov1, hn, -, s3, ar2, hq, nov2, tn⟩ :=
    src_row_next row noPair
  have eff : RowEff E s3 ar2 ar' ps ps' := by
    rcases tn with ⟨hk', rfl, rfl, -⟩ | ⟨hk', rfl, -, vi, i1, hdefs, hne, henv, hread, -⟩ |
        ⟨hk', vi, i1, d, ps1, hdefs, hnd0, hj, -, henv, hread, -⟩
    · exact .inl ⟨hk', rfl, rfl, rfl⟩
    · exact .inr (.inl ⟨hk', rfl, vi, i1, hdefs, hne, henv, hread⟩)
    · obtain ⟨p, w2, -, d'⟩ := just _ _ _ _ _ _ _ _ _ hj nov (by omega)
      obtain ⟨n, rfl⟩ := next_dec_shape hnd0
      replace d' := d' (okIns _ _ n okRow) (dtrue.of_decided rfl)
      refine .inr (.inr ⟨hk', p, w2, fun hdf => (d' (.inl hdf)).resolve_right (fun e => ?_),
        vi, i1, hdefs, henv, hread⟩)
      have l2 := p.length_le
      obtain ⟨t, u, e', mid, hrc, R1, R2⟩ := rel_fallible
        (instr_sym_realizes hq nov2 (Nat.lt_of_le_of_lt l2 (by omega))) hk' hdefs
      obtain ⟨-, o, a', b', rfl⟩ := recipe_fallible_shape hrc
      obtain ⟨o', a'', b'', hg⟩ := realized_fails_get R2
      rw [denote_fails_node ((getElem?_of_prefix p (realized_fails_lt R2)).trans hg)] at e
      cases e
  obtain ⟨s', tr, h1, h2, h3, h4, h5, h6, h7, hfl⟩ := row_step_core runtime code names rows hb hk hu hs
    nov1 hn hq nov2 eff at_ env wf nov bound literals hnames noCaught uniq pscope reach safe dsafe
  refine ⟨s', tr, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  -- `JUSTIFIESFAILS-DECIDED`: a not-taken Fallible row pushes `(fails, false)`, true (`hfl`)
  rcases tn with ⟨hk', -, rfl, -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, hdec⟩ |
      ⟨hk', vi, i1, d, ps1, hdefs, hnd0, hj, -, -, -, -, -, -, dv, hdv, hdec⟩
  · exact dtrue
  · exact dtrue.of_decided hdec
  · obtain ⟨n, rfl⟩ := next_dec_shape hnd0
    intro p hp hnw
    rw [hdec, BeamcProofs.Ssa.push_ok _ _ _ hdv] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact dtrue p hp hnw
    simp only [List.mem_singleton] at hp
    subst hp
    exact .inl (hfl hk')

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

/-- A `Next` row only grows the arena, and leaves it not overflowed. -/
theorem src_row_prefix {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize} {w w' : U64} {E : Env}
    (row : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k false w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar', ps', w'))
    (noPair : ps'.next_pair = ps.next_pair) {Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (just : JustifiesFails E Ok)
    (bound : (absArena ar').length < NONE) :
    absArena ar <+: absArena ar' ∧ ar'.overflow = false := by
  obtain ⟨blk, ins, uses, args, ar1, hb, hk, hu, hs, nov1, hn, -, s3, ar2, hq, nov2, tn⟩ :=
    src_row_next row noPair
  obtain ⟨pre2, nov⟩ : absArena ar2 <+: absArena ar' ∧ ar'.overflow = false := by
    rcases tn with ⟨-, rfl, -, -⟩ | ⟨-, rfl, -, -⟩ | ⟨-, vi, i1, d, ps1, -, -, hj, nov', -, -⟩
    · exact ⟨List.prefix_refl _, nov2⟩
    · exact ⟨List.prefix_refl _, nov2⟩
    · exact ⟨(just _ _ _ _ _ _ _ _ _ hj nov' bound).1, nov'⟩
  have bound2 : (absArena ar2).length < NONE := Nat.lt_of_le_of_lt pre2.length_le bound
  have pre12 := (instr_sym_realizes hq nov2 bound2).1
  have bound1 : (absArena ar1).length < NONE := Nat.lt_of_le_of_lt pre12.length_le bound2
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hs
  have pre01 := syms_loop_prefix ar ar _ _ _ _ (fun _ _ => List.prefix_refl _) hs nov1 bound1
  exact ⟨pre01.trans (pre12.trans pre2), nov⟩

theorem rowsNext_prefix {f : ssa.SsaFunction} {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize}
    {E : Env} {Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop} (just : JustifiesFails E Ok) :
    ∀ {k st k' st'}, RowsNext f px b k st k' st' →
      st'.1.overflow = false → (absArena st'.1).length < NONE → absArena st.1 <+: absArena st'.1 := by
  intro k st k' st' run
  induction run with
  | refl => intro _ _; exact List.prefix_refl _
  | step kk hk row keep noPair rest ih =>
    intro nov bound
    have pmid := ih nov bound
    exact (src_row_prefix row noPair just (Nat.lt_of_le_of_lt pmid.length_le bound)).1.trans pmid

/-- **The run invariant along a row** (the owner of `Ok`, B3 / V2): a `Next` row keeps `Ok`,
for the row's input `ps` (where `justifies` runs) and its output. -/
def OkStep (Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop) (f : ssa.SsaFunction)
    (px : BeamcCore.CertCheck.certfmt.PathExt) (b : Usize) : Prop :=
  ∀ a1 q1 kk w1 a2 q2 w2, BeamcCore.CertCheck.certcheck_mach.path_check.src_row a1 f px q1 b kk false w1 = ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, a2, q2, w2) →
    q2.next_pair = q1.next_pair → (absArena a1).WF →
    (∀ (v : ssa.ValId) (i : Nat), (envOf q1)[v.val]? = some i → i ≠ NONE →
      i < (absArena a1).length ∧ (laneOf f (absArena a1) i).map valTypeCode = (valType f v).map valTypeCode) →
    a2.overflow = false → (absArena a2).length + 4 < NONE →
    Ok a1 q1 → Ok a2 q1 ∧ Ok a2 q2

/-- `Ok` reads only the walk's literals (`lits`, `lit_at`), its alive sets (`alive`, Fable 00:49 P1-2) and
its decided entries (`decided`): rule 8's generic `Ok` may carry `DecidedTrue`; `RunOk`'s `Ok` reads only the
first three, so it meets this a fortiori (Fable 01:54 P2-3). -/
def OkLits (Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop) : Prop :=
  ∀ a q q', q'.lits = q.lits → q'.lit_at = q.lit_at → q'.alive = q.alive → q'.decided = q.decided →
    Ok a q → Ok a q'

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **Rule 8, pure segments.** -/
theorem src_rows_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize} {k k' : Nat}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {E : Env} {s : State World}
    (rows : RowsAt names code m f base entry link b.val)
    (run : RowsNext f px b k (ar, ps, w) k' (ar', ps', w'))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + k)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, k))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (noCaught : ∀ blk ins, f.blocks.val[b.val]? = some blk → ins ∈ blk.instrs.val →
      NoCaughtEdge f base ins)
    (uniq : UniqueDefs f) (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f) (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k))
    {Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop} (just : JustifiesFails E Ok)
    (okLits : OkLits Ok) (okStep : OkStep Ok f px b) (ok0 : Ok ar ps)
    -- `JUSTIFIESFAILS-DECIDED`: the decided entries are true (carried along the rows)
    (dtrue : DecidedTrue E (absArena ar) ps)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) (dsafe : DstSafe f) :
    ∃ s' tr, ResSteps runtime code s tr s' ∧ eraseInternalEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base b.val + k' ∧
      EnvDenote (absArena ar') E f entry ps' s'.frame.regs (b.val, k') ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k') ∧ DecidedTrue E (absArena ar') ps' := by
  suffices H : ∀ {k st k' st'}, RowsNext f px b k st k' st' → ∀ s : State World,
      s.currentModule = m → s.frame.point.pc = blockPc f base b.val + k →
      EnvDenote (absArena st.1) E f entry st.2.1 s.frame.regs (b.val, k) → (absArena st.1).WF →
      BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s →
      Ok st.1 st.2.1 → BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k) →
      DecidedTrue E (absArena st.1) st.2.1 →
      st'.1.overflow = false → (absArena st'.1).length + 4 < NONE →
      ∃ s' tr, ResSteps runtime code s tr s' ∧ eraseInternalEvents tr = [] ∧
        s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base b.val + k' ∧
        EnvDenote (absArena st'.1) E f entry st'.2.1 s'.frame.regs (b.val, k') ∧ (absArena st'.1).WF ∧
        BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k') ∧ DecidedTrue E (absArena st'.1) st'.2.1 from
    H run s at_.1 at_.2 env wf safe ok0 reach dtrue nov bound
  intro k st k' st' run
  induction run with
  | refl k st =>
    intro s md pc env wf _ _ rc dt _ _
    exact ⟨s, [], .refl s, rfl, md, pc, env, wf, rc, dt⟩
  | @step k k2 ar1 ar2 ps1 ps2 ps3 w1 w2 st kk hk row keep noPair rest ih =>
    intro s md pc env wf safe oks rc dt nov bound
    have pmid := rowsNext_prefix just rest nov (by omega)
    have bmid : (absArena ar2).length + 4 < NONE := by
      have := pmid.length_le; simp only at this; omega
    have novmid := (src_row_prefix row noPair just (by omega)).2
    subst hk
    have okS := okStep _ _ _ _ _ _ _ row noPair wf
      (fun v i hv ne => ⟨(env.1 v i hv ne).1, env.2.2.2 v i hv ne⟩) novmid bmid oks
    have prow := (src_row_prefix row noPair just (by omega)).1
    obtain ⟨s1, tr1, hstep, er1, md1, pc1, env1, wf1, rc1, dt1⟩ :=
      src_row_step runtime code names rows row noPair ⟨md, pc⟩ env wf novmid bmid literals hnames
        noCaught uniq pscope rc just
        (fun a q n h => okLits a q _ rfl rfl rfl rfl h) okS.1 (dt.mono prow) safe dsafe
    have env1' := envDenote_keep env1 (by simp [envOf, keep.1]) keep.2.1
    have ok1 := okLits _ _ _ keep.2.2.1 keep.2.2.2.1 keep.2.2.2.2.1 keep.2.2.2.2.2 okS.2
    obtain ⟨s2, tr2, steps, er2, md2, pc2, env2, wf2, rc2, dt2⟩ :=
      ih s1 md1 (by rw [pc1]) env1' wf1 (safeFrom_next safe hstep) ok1 rc1
        (dt1.of_decided keep.2.2.2.2.2) nov bound
    exact ⟨s2, tr1 ++ tr2, .step hstep steps, by
      rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, er1, er2]; rfl, md2, pc2, env2, wf2, rc2, dt2⟩

/-! ## Terminators: the edge out of a block -/

theorem clone_u32 (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨s, copied, same⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun x _ => rfl))
  subst s
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone core.clone.CloneU32.clone v.slice) _ = _
  rw [copied, Std.bind_ok]

/-- **ASSUME-STEP** (R3 #1820): the decision does not justify the arm, but `assume_step` joins the two
arms of the Branch at the false edge's block: it justifies the false edge of a pure block's second
Branch under `(cond, true)`; nothing is pushed to `decided`. -/
def AssumeOut (ar1 : ssa_sym.sym.Arena) (f : ssa.SsaFunction) (px : BeamcCore.CertCheck.certfmt.PathExt)
    (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P)
    (cond : U32) (edges : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)) (arm : U32) (w : U64)
    (ar' : ssa_sym.sym.Arena) (ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w' : U64) : Prop :=
  cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE ∧ edges.val.length = 2 ∧ ∃ d ps1 ar2 w1,
    BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = ok (some d, ps1) ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar1 ps1 px d cond (decide (arm = 0#u32)) w = ok (false, ar2, w1) ∧
    ar2.overflow = false ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.assume_step ar2 f px ps1 d cond edges.deref arm false w1 = ok (true, ar', ps', w') ∧
    ar'.overflow = false

/-- What a `Goto` arm that left along an edge did. -/
def GotoOut (ar1 : ssa_sym.sym.Arena) (f : ssa.SsaFunction) (px : BeamcCore.CertCheck.certfmt.PathExt) (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P)
    (cond : U32) (edges : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)) (arm : U32) (w : U64)
    (tb : ssa.BlockId) (v : alloc.vec.Vec U32) (ar' : ssa_sym.sym.Arena) (ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w' : U64) : Prop :=
  ∃ e, edges.val[arm.val]? = some e ∧ e.1 = tb ∧ v = e.2 ∧
    ((cond = BeamcCore.CertCheck.ssa_sym.sym.NONE ∧ ar' = ar1 ∧ ps' = ps ∧ w' = w) ∨
     (cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE ∧ edges.val.length = 2 ∧ ∃ d ps1,
        BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = ok (some d, ps1) ∧
        BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar1 ps1 px d cond (decide (arm = 0#u32)) w = ok (true, ar', w') ∧
        ar'.overflow = false ∧ ∃ dv,
          alloc.vec.Vec.push ps1.decided (cond, decide (arm = 0#u32)) = ok dv ∧
          ps' = { ps1 with decided := dv }) ∨
     AssumeOut ar1 f px ps cond edges arm w ar' ps' w')

theorem srcGoto_edge {ar1 ar' : ssa_sym.sym.Arena} {px : BeamcCore.CertCheck.certfmt.PathExt}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {cond : U32} {edges : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)}
    {arm : U32} {w w' : U64} {tb : ssa.BlockId} {v : alloc.vec.Vec U32}
    {f : ssa.SsaFunction}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcGoto ar1 f px ps cond edges arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge tb v, ar', ps', w')) :
    GotoOut ar1 f px ps cond edges arm w tb v ar' ps' w' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcGoto at h
  bindv h as i with hi
  have iv := cast_usize_val hi
  bad_ifp i >= alloc.vec.Vec.len edges as c1 in h
  have ilt : arm.val < edges.val.length := by
    have c1' : ¬ (alloc.vec.Vec.len edges ≤ i) := c1
    rw [← iv]
    scalar_tac
  cases hcn : (cond != BeamcCore.CertCheck.ssa_sym.sym.NONE)
  · replace h := iteB_f hcn h
    bindv h as i2 with hi2
    bindv h as ⟨tb', a⟩ with hx
    bindv h as v' with hv
    rw [clone_u32] at hv
    cases Result.ok_injective hv
    obtain ⟨lt, ex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := e
    refine ⟨(tb', a), ?_, rfl, rfl, .inl ⟨by simpa using hcn, rfl, rfl, rfl⟩⟩
    rw [ex, ← cast_usize_val hi2] at *
    exact List.getElem?_eq_getElem lt
  · replace h := iteB_t hcn h
    bad_if (alloc.vec.Vec.len edges != 2#usize) as hl2 in h
    bindv h as ⟨o, ps1⟩ with hnd
    rcases o with _ | d
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as ⟨just, ar2, w1⟩ with hj
    bad_if ar2.overflow as hov in h
    bindv h as ⟨assumed, ar3, ps2, w2⟩ with has
    bad_if ar3.overflow as hov3 in h
    have len2 : edges.val.length = 2 := by
      have : ¬ (alloc.vec.Vec.len edges != 2#usize) = true := by rw [hl2]; decide
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this
      have := congrArg (·.val) this
      simpa [alloc.vec.Vec.len] using this
    cases just
    · replace h := iteB_f rfl h
      cases assumed
      · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
      replace h := iteB_t rfl h
      bindv h as ps3 with hps3
      have eps3 : ps3 = ps2 := by simpa using (Result.ok_injective hps3).symm
      bindv h as i3 with hi3
      bindv h as ⟨tb', a⟩ with hx
      bindv h as v' with hv
      rw [clone_u32] at hv
      cases Result.ok_injective hv
      obtain ⟨lt, ex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := e
      refine ⟨(tb', a), ?_, rfl, rfl, .inr (.inr ⟨by simpa using hcn, len2, d, ps1, ar2, w1, hnd, hj, hov,
        by rw [eps3]; exact has, hov3⟩)⟩
      have := cast_usize_val hi3
      rw [ex]
      simp only [this]
      exact List.getElem?_eq_getElem _
    · -- justified: `assume_step` is not tried (`done`)
      have hdone : ar3 = ar2 ∧ ps2 = ps1 ∧ w2 = w1 := by
        unfold BeamcCore.CertCheck.certcheck_mach.path_check.assume_step at has
        have e := Result.ok_injective has
        simp only [↓reduceIte, Prod.mk.injEq] at e
        exact ⟨e.2.1.symm, e.2.2.1.symm, e.2.2.2.symm⟩
      obtain ⟨e1, e2, e3⟩ := hdone
      replace h := iteB_t rfl h
      bindv h as ps3 with hps3
      replace hps3 := iteB_t rfl hps3
      bindv hps3 as dv with hdv
      have eps3 := (Result.ok_injective hps3).symm
      bindv h as i3 with hi3
      bindv h as ⟨tb', a⟩ with hx
      bindv h as v' with hv
      rw [clone_u32] at hv
      cases Result.ok_injective hv
      obtain ⟨lt, ex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := e
      refine ⟨(tb', a), ?_, rfl, rfl, .inr (.inl ⟨by simpa using hcn, len2, d, ps1, hnd,
        by rw [e1, e3]; exact hj, by rw [e1]; exact hov, dv, by rw [← e2]; exact hdv, by rw [eps3, e2]⟩)⟩
      have := cast_usize_val hi3
      rw [ex]
      simp only [this]
      exact List.getElem?_eq_getElem _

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

/-- `bind_params` only writes `env`. -/
theorem bind_params_keeps {f : ssa.SsaFunction} {ps ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {t : U32}
    {a : Slice U32} {b : Bool}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f ps t a = ok (b, ps'')) :
    ps''.decided = ps.decided ∧ ps''.alive = ps.alive := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.bind_params at h
  obtain ⟨i, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨sb, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, rfl⟩
  obtain ⟨ps1, hl1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.bind_params_loop at hl1
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize) =>
      st.1.decided = ps.decided ∧ st.1.alive = ps.alive)
    (fun (r : BeamcCore.CertCheck.certcheck_mach.path_check.P) => r.decided = ps.decided ∧ r.alive = ps.alive)
    ?_ ?_ (ps, 0#usize) ps1 ⟨rfl, rfl⟩ hl1
  · rintro ⟨p1, q1⟩ ⟨p2, q2⟩ inv step
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.bind_params_loop.body at step
    dsimp only at step inv ⊢
    split at step
    · obtain ⟨x, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨vi, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨i2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨z, back⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨q3, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have st := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at st
      obtain ⟨rfl, rfl⟩ := st
      exact inv
    · simp at step
  · rintro ⟨p1, q1⟩ r inv step
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.bind_params_loop.body at step
    dsimp only at step inv ⊢
    split at step
    · obtain ⟨x, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨vi, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨i2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨z, back⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨q3, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      simp at step
    · cases Result.ok_injective step; exact inv

/-- `bind_params`: the target block's parameters take the edge's symbols, nothing else moves. -/
theorem bind_params_spec {f : ssa.SsaFunction} {ps ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {t : U32} {a : Slice U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f ps t a = ok (true, ps'')) :
    ∃ tblk, f.blocks.val[t.val]? = some tblk ∧ tblk.params.val.length = a.val.length ∧
      ps''.readable = ps.readable ∧ ps''.lits = ps.lits ∧ ps''.lit_at = ps.lit_at ∧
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
      st.1.readable = ps.readable ∧ st.1.lits = ps.lits ∧ st.1.lit_at = ps.lit_at ∧
      (envOf st.1).length = (envOf ps).length ∧
      (∀ w : ssa.ValId, w ∉ prm.val.take st.2.val → (envOf st.1)[w.val]? = (envOf ps)[w.val]?) ∧
      (prm.val.Nodup → ∀ q (h1 : q < prm.val.length) (h2 : q < a.val.length), q < st.2.val →
        (envOf st.1)[(prm.val[q]'h1).val]? = some (a.val[q]'h2).val))
    (fun (r : BeamcCore.CertCheck.certcheck_mach.path_check.P) => r.readable = ps.readable ∧ r.lits = ps.lits ∧ r.lit_at = ps.lit_at ∧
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
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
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
      GotoOut ar1 f px ps cond edges arm w tb v ar' ps' w' := by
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
/-- **An edge out of a block, from its pieces** (`src_term`'s edge then `bind_params`, or a fork
arm's terminator then its binding): the terminator's operands, its `Goto`, the edge `arm` taken,
what the decision says of the condition, and what the binding did. -/
theorem edge_step_core (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {b : Usize} {arm : U32}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {t : U32} {a : alloc.vec.Vec U32} {E : Env} {s : State World} {blk : ssa.SsaBlock}
    (rows : RowsAt names code m f base entry link b.val)
    (hb : f.blocks.val[b.val]? = some blk)
    (hj : (∃ d a, blk.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2)
    {uses : alloc.vec.Vec ssa.ValId} {ops : alloc.vec.Vec U32} {ar1 : ssa_sym.sym.Arena} {cond : U32}
    {edges : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)} {e : ssa.BlockId × alloc.vec.Vec U32}
    (hu : BeamcCore.CertCheck.ssa.verify.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses)
    (hs : BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (ops, ar1))
    (nov1 : ar1.overflow = false)
    (hn : BeamcCore.CertCheck.certcheck_mach.path_check.has_none ops.deref = ok false)
    (hts : BeamcCore.CertCheck.ssa_sym.ssa.term_sym blk.term ops.deref =
      ok (BeamcCore.CertCheck.ssa_sym.ssa.TermSym.Goto cond edges))
    (he : edges.val[arm.val]? = some e) (het : e.1 = t) (hav : a = e.2)
    (eff : absArena ar1 <+: absArena ar' ∧
      ((absArena ar1).WF → (absArena ar').WF) ∧ Forgets ps ps' ∧
      (cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE →
        ((denoteFails (absArena ar') E cond.val).isSome ∨ (denote (absArena ar') E cond.val).isSome) →
        denoteFails (absArena ar') E cond.val = some (decide (arm = 0#u32)) ∨
        denote (absArena ar') E cond.val = some (.bool (decide (arm = 0#u32)))))
    (bspec : ∃ tblk, f.blocks.val[t.val]? = some tblk ∧ tblk.params.val.length = a.deref.val.length ∧
      ps''.readable = ps'.readable ∧
      (∀ w : ssa.ValId, w ∉ tblk.params.val → (envOf ps'')[w.val]? = (envOf ps')[w.val]?) ∧
      (tblk.params.val.Nodup → ∀ q (h1 : q < tblk.params.val.length) (h2 : q < a.deref.val.length),
        (envOf ps'')[(tblk.params.val[q]'h1).val]? = some (a.deref.val[q]'h2).val))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + blk.instrs.val.length)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, blk.instrs.val.length))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (uniq : UniqueDefs f) (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, blk.instrs.val.length))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s)
    (struct : BeamcProofs.Ssa.StructOK f) (dsafe : DstSafe f) :
    ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      eraseInternalEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E f entry ps'' s'.frame.regs (t.val, 0) ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, 0) := by
  obtain ⟨pre1, wfu, fgt, condv⟩ := eff
  have l1 := pre1.length_le
  have bound1 : (absArena ar1).length < NONE := by omega
  have dom := term_scoped pterm reach hb hj hu
  obtain ⟨pre01, wf1, inA, ops'⟩ := syms_args hs nov1 bound1 hn env
    (fun u hu' => dom u (by simpa using hu')) wf
  rw [BeamcProofs.Ssa.deref_val, term_uses_jb hj hu] at ops'
  have alanes := (syms_lanes hs nov1 bound1 hn (fun v j hv ne => (env.1 v j hv ne).1) env.2.2.2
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
  have ts := termSym_sound runtime code s (localEntry := fun _ => none) bound1 inS hlt ops'
  have teq := term_sym_eq hts
  rw [BeamcProofs.Ssa.deref_val] at teq
  rw [← teq] at ts
  unfold TermSound at ts
  simp only [absTermSym] at ts
  have nost := safeFrom_now safe
  rw [hstep, ts] at nost
  -- the edge the source takes is `e`
  set L := edges.val.map fun e => (e.1, e.2.val.map (·.val)) with hL
  have hLe : L[arm.val]? = some (e.1, e.2.val.map (·.val)) := by simp [hL, he]
  obtain ⟨cb, hcb, hpick, harm⟩ : ∃ cb : Bool,
      (if cond.val = NONE then some (FullVal.bool true) else denote (absArena ar1) E cond.val) =
        some (.bool cb) ∧ TermSym.pick (.goto cond.val L) cb = some (e.1, e.2.val.map (·.val)) ∧
      e.1.val ∈ BeamcProofs.Opt.Extracted.MergeBlocksPreds.armTargets blk.term := by
    rcases hj with ⟨d, a0, hjt⟩ | ⟨c, t1, a1, t2, a2, hjt⟩
    · rw [hjt] at teq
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
      refine ⟨true, by simp [hcv], by rw [hLs, ← hLe.1, ← hLe.2]; rfl, ?_⟩
      rw [hjt, BeamcProofs.Opt.Extracted.MergeBlocksPreds.armTargets_jump, ← hLe.1]
      simp
    · rw [hjt] at teq
      simp only [absTermSym, termSym, TermSym.goto.injEq] at teq
      obtain ⟨hcv, hLs⟩ := teq
      rw [← hL] at hLs
      have cin : cond.val < (absArena ar1).length := by
        rw [hcv]; unfold arg
        cases h : (ops.val.map (·.val))[0]? with
        | none =>
          exfalso
          have hl := List.Forall₂.length_eq ops'
          rw [hjt] at hl
          simp at h
          simp [h, termOperands] at hl
        | some x => simpa [h] using inS x (List.mem_of_getElem? h)
      have cne : cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE := fun h => by
        rw [h, none_val] at cin; omega
      have cnv : cond.val ≠ NONE := fun h => cne (UScalar.eq_of_val_eq (by rw [h, none_val]))
      have dpre := denote_prefix E pre1 _ cin
      have hdef : (denote (absArena ar') E cond.val).isSome := by
        rw [dpre]
        cases hd0 : denote (absArena ar1) E cond.val
        · simp [cnv, hd0] at nost
        · rfl
      rcases condv cne (.inr hdef) with hf | hd
      · exfalso
        have := denote_none_of_fails hf
        rw [dpre] at this
        simp [cnv, this] at nost
      · rw [dpre] at hd
        refine ⟨decide (arm = 0#u32), by simp [cnv, hd], ?_⟩
        rw [hLs] at hLe ⊢
        have alt : arm.val < 2 := by
          have := (List.getElem?_eq_some_iff.mp hLe).1; simpa using this
        have : decide (arm = 0#u32) = decide (arm.val = 0) := by
          simp only [decide_eq_decide]; constructor
          · rintro rfl; rfl
          · intro h; exact UScalar.eq_of_val_eq h
        refine ⟨by rw [this, pick_two alt]; exact hLe, ?_⟩
        rw [hjt, BeamcProofs.Opt.Extracted.MergeBlocksPreds.armTargets_branch]
        have hm := List.mem_of_getElem? hLe
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp [h1]
  rw [hcb] at nost ts
  simp only [hpick] at nost ts
  cases hvals : denoteAll (absArena ar1) E (e.2.val.map (·.val)) with
  | none => simp [hvals] at nost
  | some vals =>
  cases htb : f.blocks.val[e.1.val]? with
  | none => simp [hvals, htb] at nost
  | some tb =>
  simp only [hvals, htb] at ts
  obtain ⟨tr, s', hj', er, pc', regs', md'⟩ := jump_ok runtime
    (s.withRegs (((tb.params.val.map (slot entry)).zip vals).foldl
      (fun regs (dv : Nat × FullVal) => match dv with | (d, v) => regs.write d v) s.frame.regs))
    (blockPc f base e.1.val)
  have hres : BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' :=
    BeamcProofs.Top.resumeStep_next (by rw [hstep, ts]; exact hj')
  obtain ⟨tblk, ht, hpl, br, bothers, bparams⟩ := bspec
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
  have ndS : (tblk.params.val.map (slot entry)).Nodup :=
    nd.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot_injective entry)
  have hlenS : (tblk.params.val.map (slot entry)).length = vals.length := by
    simp [vl, hpl, BeamcProofs.Ssa.deref_val]
  obtain ⟨fw1, fw2⟩ := foldl_write s.frame.regs hlenS ndS
  refine ⟨s', tr, hres, er, by rw [md']; exact at_.1, by rw [pc', het], ?_, wfu wf1, ?_⟩
  · rw [regs']
    refine envDenote_edge (fgt.envDenote env) (pre01.trans pre1)
      ⟨blk, hb, Or.inr (Or.inr ⟨rfl, harm, rfl, (List.getElem?_eq_some_iff.mp ht).1⟩)⟩
      ht uniq ?_ ?_ br
    · intro wv hw
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hw
      have hq2 : q < e.2.val.length := by
        have := hpl; simp only [BeamcProofs.Ssa.deref_val] at this; omega
      have hq3 : q < vals.length := by rw [vl]; simpa using hq2
      have dq := vget q (by simpa using hq2) hq3
      simp only [List.getElem_map] at dq
      have ilt := denote_lt dq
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
      · rw [denote_prefix E pre1 _ ilt, dq]
        have := fw1 q (by simpa using hq) hq3
        simp only [List.getElem_map] at this
        exact this.symm
    · intro wv hw
      refine ⟨bothers wv hw, ?_⟩
      apply fw2
      intro m
      obtain ⟨x, hx, hxs⟩ := List.mem_map.mp m
      exact hw (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot_injective entry hxs ▸ hx)
  · exact Relation.ReflTransGen.tail reach
      ⟨blk, hb, Or.inr (Or.inr ⟨rfl, harm, rfl, (List.getElem?_eq_some_iff.mp ht).1⟩)⟩


open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- A `Branch` the source runs from a walked state reads a Boolean condition (the source is safe). -/
theorem branch_cond_bool (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {b : Usize} {ar : ssa_sym.sym.Arena} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {E : Env} {s : State World} {blk : ssa.SsaBlock}
    (rows : RowsAt names code m f base entry link b.val)
    (hb : f.blocks.val[b.val]? = some blk)
    {c t1 a1 t2 a2} (hjt : blk.term = .Branch c t1 a1 t2 a2)
    {uses : alloc.vec.Vec ssa.ValId} {ops : alloc.vec.Vec U32} {ar1 : ssa_sym.sym.Arena} {cond : U32}
    {edges : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)}
    (hu : BeamcCore.CertCheck.ssa.verify.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses)
    (hs : BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (ops, ar1))
    (nov1 : ar1.overflow = false)
    (hn : BeamcCore.CertCheck.certcheck_mach.path_check.has_none ops.deref = ok false)
    (hts : BeamcCore.CertCheck.ssa_sym.ssa.term_sym blk.term ops.deref =
      ok (BeamcCore.CertCheck.ssa_sym.ssa.TermSym.Goto cond edges))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + blk.instrs.val.length)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, blk.instrs.val.length))
    (wf : (absArena ar).WF) (bound1 : (absArena ar1).length < NONE)
    (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, blk.instrs.val.length))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) (dsafe : DstSafe f) :
    cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE ∧ ∃ cb : Bool, denote (absArena ar1) E cond.val = some (.bool cb) := by
  have hj : (∃ d a, blk.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2 :=
    .inr ⟨c, t1, a1, t2, a2, hjt⟩
  have dom := term_scoped pterm reach hb hj hu
  obtain ⟨pre01, wf1, inA, ops'⟩ := syms_args hs nov1 bound1 hn env
    (fun u hu' => dom u (by simpa using hu')) wf
  rw [BeamcProofs.Ssa.deref_val, term_uses_jb hj hu] at ops'
  have alanes := (syms_lanes hs nov1 bound1 hn (fun v j hv ne => (env.1 v j hv ne).1) env.2.2.2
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
  have ts := termSym_sound runtime code s (localEntry := fun _ => none) bound1 inS hlt ops'
  have teq := term_sym_eq hts
  rw [BeamcProofs.Ssa.deref_val] at teq
  rw [← teq] at ts
  unfold TermSound at ts
  simp only [absTermSym] at ts
  have nost := safeFrom_now safe
  rw [hstep, ts] at nost
  rw [hjt] at teq
  simp only [absTermSym, termSym, TermSym.goto.injEq] at teq
  obtain ⟨hcv, hLs⟩ := teq
  have cin : cond.val < (absArena ar1).length := by
    rw [hcv]; unfold arg
    cases h : (ops.val.map (·.val))[0]? with
    | none =>
      exfalso
      have hl := List.Forall₂.length_eq ops'
      rw [hjt] at hl
      simp at h
      simp [h, termOperands] at hl
    | some x => simpa [h] using inS x (List.mem_of_getElem? h)
  have cne : cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE := fun h => by
    rw [h, none_val] at cin; omega
  have cnv : cond.val ≠ NONE := fun h => cne (UScalar.eq_of_val_eq (by rw [h, none_val]))
  refine ⟨cne, ?_⟩
  cases hd0 : denote (absArena ar1) E cond.val with
  | none => simp [cnv, hd0] at nost
  | some v =>
    cases v with
    | bool cb => exact ⟨cb, rfl⟩
    | _ => simp [cnv, hd0] at nost

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **Rule 8, the edge out of a block** (`src_term = Edge t a` on a `Jump` / `Branch`, then
`bind_params`): one step to row 0 of block `t`, the parameters bound to the edge's symbols. -/
theorem src_edge_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize} {arm : U32}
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
    -- `JUSTIFIESFAILS-DECIDED` (P2 carries it): the decided entries are true
    (dtrue : DecidedTrue E (absArena ar') ps)
    -- the joined step (ASSUME-STEP) is `src_assume_sound`'s: several src steps, not one
    (nassume : ∀ uses ops ar1 cond edges,
      BeamcCore.CertCheck.ssa.verify.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses →
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (ops, ar1) →
      BeamcCore.CertCheck.ssa_sym.ssa.term_sym blk.term ops.deref =
        ok (BeamcCore.CertCheck.ssa_sym.ssa.TermSym.Goto cond edges) →
      ¬ AssumeOut ar1 f px ps cond edges arm w ar' ps' w') :
    ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      eraseInternalEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E f entry ps'' s'.frame.regs (t.val, 0) ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, 0) ∧
      DecidedTrue E (absArena ar') ps'' := by
  obtain ⟨uses, ops, ar1, cond, edges, hu, hs, nov1, hn, hts, e, he, het, hav, hcase⟩ :=
    src_term_goto hterm hb hj
  have eff : absArena ar1 <+: absArena ar' ∧
      ((absArena ar1).WF → (absArena ar').WF) ∧ Forgets ps ps' ∧
      (cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE →
        ((denoteFails (absArena ar') E cond.val).isSome ∨ (denote (absArena ar') E cond.val).isSome) →
        denoteFails (absArena ar') E cond.val = some (decide (arm = 0#u32)) ∨
        denote (absArena ar') E cond.val = some (.bool (decide (arm = 0#u32)))) := by
    replace hcase := hcase.imp_right (fun h => h.resolve_right (nassume _ _ _ _ _ hu hs hts))
    rcases hcase with ⟨hc, rfl, rfl, -⟩ | ⟨hc, -, d, ps1, hnd, hjs, nov', _, -, rfl⟩
    · exact ⟨List.prefix_refl _, id, Forgets.of_eq rfl rfl, fun h _ => absurd hc h⟩
    · obtain ⟨p, wk, -, dn⟩ := just _ _ _ _ _ _ _ _ _ hjs nov' (by omega)
      obtain ⟨n, rfl⟩ := next_dec_shape hnd
      exact ⟨p, wk, Forgets.of_eq rfl rfl, fun _ => dn (okLits _ ps _ rfl rfl rfl rfl okT) (dtrue.of_decided rfl)⟩
  -- the decided entries after the edge (`JUSTIFIESFAILS-DECIDED`): the pushed `(cond, arm = 0)` is
  -- true because the source evaluates `cond` to a Boolean here (`branch_cond_bool`)
  have DT : DecidedTrue E (absArena ar') ps' := by
    replace hcase := hcase.imp_right (fun h => h.resolve_right (nassume _ _ _ _ _ hu hs hts))
    rcases hcase with ⟨hc, -, rfl, -⟩ | ⟨hc, -, d, ps1, hnd, hjs, nov', dv, hdv, rfl⟩
    · exact dtrue
    obtain ⟨n, rfl⟩ := next_dec_shape hnd
    intro p hp hnw
    rw [BeamcProofs.Ssa.push_ok _ _ _ hdv] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact dtrue p hp hnw
    simp only [List.mem_singleton] at hp
    subst hp
    have bound1 : (absArena ar1).length < NONE := by have := eff.1.length_le; omega
    refine eff.2.2.2 hc ?_
    rcases hj with ⟨d0, a0, hjt⟩ | ⟨c, t1, a1, t2, a2, hjt⟩
    · exfalso
      have teq := term_sym_eq hts
      rw [hjt] at teq
      simp only [absTermSym, termSym, TermSym.goto.injEq] at teq
      exact hc (UScalar.eq_of_val_eq (by rw [teq.1, none_val]))
    · obtain ⟨-, cb, hcb⟩ := branch_cond_bool runtime code names rows hb hjt hu hs nov1 hn hts at_ env wf
        bound1 pterm reach safe dsafe
      exact .inr (by rw [denote_prefix E eff.1 _ (denote_lt hcb), hcb]; rfl)
  obtain ⟨tblk, ht, hpl, br, -, -, -, bothers, bparams⟩ := bind_params_spec bind
  obtain ⟨s', tr, h1, h2, h3, h4, h5, h6, h7⟩ := edge_step_core runtime code names rows hb hj hu hs nov1 hn hts
    he het hav eff ⟨tblk, ht, hpl, br, bothers, bparams⟩ at_ env wf nov bound uniq pterm reach safe struct dsafe
  exact ⟨s', tr, h1, h2, h3, h4, h5, h6, h7, DT.of_decided (bind_params_keeps bind).1⟩

theorem recipe_fallible_exit {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat}
    {d : ssa.ValId} {t u : STree} {e : ssa.BlockId} (h : recipe f ins args = .fallible d t u e) :
    BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit ins = some e := by
  cases ins <;> simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
    simp_all [BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit]

/-- A paired barrier only advances the walk's barrier and pair cursors. -/
theorem pair_barrier_shape {ar ar1 : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps1 : BeamcCore.CertCheck.certcheck_mach.path_check.P} {key} {w w1 : U64}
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
  bad_if (alloc.vec.Vec.len bar.args != alloc.vec.Vec.len v1) as c7 in h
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

/-- `recipe` names an exception-edge effect only for a `CallBif` with that edge. -/
theorem recipe_effectExit {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {A : List Nat}
    {d : ssa.ValId} {e : ssa.BlockId} (h : recipe f ins A = .effectExit d e) :
    ∃ m fn xs, ins = .CallBif d m fn xs (some e) := by
  cases ins
  case CallBif d' m fn xs o =>
    cases o with
    | none => simp [recipe] at h
    | some e' =>
      simp only [recipe, Recipe.effectExit.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨m, fn, xs, rfl⟩
  all_goals first
    | (simp [recipe] at h; done)
    | (simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;> simp_all)

/-- An effect or raising row with an exit edge realizes only `effectExit`. -/
theorem recipeR_exit {ar ar' : Arena} {rc : Recipe} {r : InstrSym} {e : ssa.BlockId}
    (rr : RecipeR ar rc ar' r) (hx : r.exit = some e) (hk : r.kind = .effect ∨ r.kind = .raising) :
    ∃ d, rc = .effectExit d e ∧ ar' = ar ∧ r = ⟨.effect, [(d, NONE)], NONE, some e⟩ := by
  cases rc with
  | pure d t => obtain ⟨_, _, rfl⟩ := rr; simp at hk
  | fallible d t u e' => obtain ⟨_, _, _, _, _, rfl⟩ := rr; simp at hk
  | raising d t u => obtain ⟨_, _, _, _, _, rfl⟩ := rr; simp at hx
  | effect ds => obtain ⟨-, rfl⟩ := rr; simp at hx
  | effectExit d e' =>
    obtain ⟨rfl, rfl⟩ := rr
    simp only [Option.some.injEq] at hx
    subst hx
    exact ⟨d, rfl, rfl, rfl⟩
  | marker => obtain ⟨-, rfl⟩ := rr; simp [InstrSym.other] at hk
  | unsupported => obtain ⟨-, k⟩ := rr; rw [k] at hk; simp at hk

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **Rule 8, U1: a BIF call whose exception check decided it raised** (`TakenExc`). With no
handler landing on the edge (`NoCaughtEdge`), the row lowers to the BIF call primitive with the
failure block `t` (`bifFailure`); rule 6 (`raised`: the paired barrier and the justified check
`SetCC(Eq, result, THE_NON_VALUE)` mean the call raised) makes the call raise, and the row jumps
to row 0 of the parameterless block `t`. `frame` is the arena growth of the barrier pairing and
the check (rule 6's `pair_barrier_ok`, rule 9's `justifies` frame). -/
theorem src_taken_exc_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b k : Usize}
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
    (noCaught : ∀ blk ins, f.blocks.val[b.val]? = some blk → ins ∈ blk.instrs.val →
      NoCaughtEdge f base ins)
    (uniq : UniqueDefs f) (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f) (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k.val))
    (frame : ∀ key r ar3 ps1 w1,
      BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1) →
      BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar3 ps1 px r.deref t true w1 =
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED, ar', ps', w') →
      (absArena ar').length + 4 < NONE → absArena ar2 <+: absArena ar')
    (wfEnd : (absArena ar').WF)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s)
    (raised : ∀ dst ma fa (xs : alloc.vec.Vec ssa.ValId) key r ar3 ps1 w1 vs,
      ins = .CallBif dst ma fa xs (some t) →
      BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1) →
      BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar3 ps1 px r.deref t true w1 =
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED, ar', ps', w') →
      (xs.val.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs →
      ∃ exc process trace,
        runtime.callBif s.process s.currentModule ma.val fa.val vs = (.raised exc, process, trace)) :
    ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      (∃ dst ma fa, ∃ xs : alloc.vec.Vec ssa.ValId, ∃ vs exc process trace, ins = .CallBif dst ma fa xs (some t) ∧
        (xs.val.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs ∧
        runtime.callBif s.process s.currentModule ma.val fa.val vs = (.raised exc, process, trace) ∧
        eraseInternalEvents tr = eraseInternalEvents trace) ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E f entry ps'' s'.frame.regs (t.val, 0) ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, 0) := by
  obtain ⟨hkind, hx, key, r, ar3, ps1, w1, hkey, hp, hov3, hlen, hex⟩ := tk
  have pre2 := frame key r ar3 ps1 w1 hp hex bound
  have bound2 : (absArena ar2).length < NONE := by have := pre2.length_le; omega
  have rel := instr_sym_realizes hq nov2 bound2
  have bound1 : (absArena ar1).length < NONE := by have := rel.1.length_le; omega
  have huses : uses.val = symOperands ins := cc_uses_eq hu
  have dom : ∀ u ∈ uses.deref.val, DefDominates f u (b.val, k.val) := by
    intro u hu'
    rw [BeamcProofs.Ssa.deref_val, huses] at hu'
    exact row_scoped pscope reach hb hk hu u hu'
  obtain ⟨pre01, -, -, -⟩ := syms_args hs nov1 bound1 hn env dom wf
  -- the row is a `CallBif` with the edge `t`
  have hkA : (absInstrSym s3).kind = .effect ∨ (absInstrSym s3).kind = .raising := by
    rcases hkind with h | h <;> simp [absInstrSym, absKind, h]
  have hxA : (absInstrSym s3).exit = some t := by simp [absInstrSym, hx]
  obtain ⟨dd, hrc, harr, -⟩ := recipeR_exit
    (rel.2.resolve_left (by rcases hkA with h | h <;> rw [h] <;> simp)) hxA hkA
  obtain ⟨ma, fa, xs, rfl⟩ := recipe_effectExit hrc
  -- the lowered row: the BIF call primitive failing to `t`
  obtain ⟨blk', rws, hb', hbe, hcode⟩ := rows
  rw [hb] at hb'
  cases hb'
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k.val _ hk
  have hat := hcode k.val rw' hrw
  have hstep : FullSsa.step runtime code s = exec runtime code s rw' :=
    step_at (by rw [at_.1, at_.2]; exact hat)
  have nc := noCaught blk _ hb (List.mem_of_getElem? hk)
  obtain ⟨tblk, ht, hpl, br, -, -, -, bothers, -⟩ := bind_params_spec bind
  have nop : tblk.params.val = [] := by
    have : a.val.length = 0 := by rw [ha]; rfl
    rw [← List.length_eq_zero_iff]; simpa [BeamcProofs.Ssa.deref_val, this] using hpl
  have hrow : rw' = .prim ⟨.callBif ma.val fa.val, xs.val.map (operand entry), [slot entry dd],
      some (blockPc f base t.val)⟩ := by
    unfold NoCaughtEdge at nc
    simp only [rawFailure, Option.bind_some] at nc
    unfold instrExt at lowered
    simp only [callEdge, nc] at lowered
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
  rw [hrow] at hstep
  -- the operands read: a failed read is a stuck step, and the source is safe here
  obtain ⟨vs, hrd⟩ : ∃ vs, (xs.val.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs := by
    cases h : (xs.val.map (operand entry)).mapM (Operand.read s.frame.regs) with
    | some vs => exact ⟨vs, rfl⟩
    | none =>
      exfalso
      have nostuck := safeFrom_now safe
      rw [hstep] at nostuck
      exact nostuck (by simp [FullSsa.exec, FullSsa.execPrim, h])
  obtain ⟨exc, process, trace, hcb⟩ := raised dd ma fa xs key r ar3 ps1 w1 vs rfl hp hex hrd
  have ex : exec runtime code s (.prim ⟨.callBif ma.val fa.val, xs.val.map (operand entry),
      [slot entry dd], some (blockPc f base t.val)⟩) =
      (jump runtime { s with process } (blockPc f base t.val)).prepend trace := by
    simp [FullSsa.exec, FullSsa.execPrim, hrd, Prim.eval, hcb]
  obtain ⟨tr, s', hj', er, pc', regs', md'⟩ := jump_ok runtime { s with process } (blockPc f base t.val)
  have hres : BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next (trace ++ tr) s' :=
    BeamcProofs.Top.resumeStep_next (by rw [hstep, ex, hj']; rfl)
  have edge : BeamcProofs.Opt.Extracted.Sroa.PosEdge f (b.val, k.val) (t.val, 0) :=
    ⟨blk, hb, Or.inr (Or.inl ⟨_, t, hk, rfl, rfl, (List.getElem?_eq_some_iff.mp ht).1⟩)⟩
  -- the walk state: the pairing and the check move only cursors
  obtain ⟨nb, np, rfl⟩ := pair_barrier_shape hp
  obtain ⟨nd, rfl⟩ := exc_decide_shape hex
  refine ⟨s', trace ++ tr, hres, ⟨dd, ma, fa, xs, vs, exc, process, trace, rfl, hrd, hcb,
      by rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, er, List.append_nil]⟩,
    by rw [md']; exact at_.1, pc', ?_, wfEnd, Relation.ReflTransGen.tail reach edge⟩
  rw [regs']
  refine envDenote_edge (envDenote_keep env rfl rfl) (pre01.trans (by rw [← harr]; exact pre2)) edge ht uniq
    (fun w hw => by rw [nop] at hw; cases hw) (fun w hw => ⟨by rw [bothers w hw]; rfl, rfl⟩) br

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **Rule 8, a taken failure row** (`src_row … takes = Left t []`, then `bind_params` with no
arguments): one step to row 0 of the parameterless failure block `t`. -/
theorem src_taken_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b k : Usize}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {t : U32} {a : alloc.vec.Vec U32} {E : Env} {s : State World}
    (rows : RowsAt names code m f base entry link b.val)
    (row : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k true w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Left t a, ar', ps', w'))
    (bind : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f ps' t a.deref = ok (true, ps''))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + k.val)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, k.val))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (noCaught : ∀ blk ins, f.blocks.val[b.val]? = some blk → ins ∈ blk.instrs.val →
      NoCaughtEdge f base ins)
    (uniq : UniqueDefs f) (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f) (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k.val))
    {Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop} (just : JustifiesFails E Ok) (okLits : OkLits Ok)
    (okT : Ok ar' ps)
    -- `JUSTIFIESFAILS-DECIDED` (P2 carries it): the decided entries are true
    (dtrue : DecidedTrue E (absArena ar') ps)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s)
    -- U1 (a BIF call whose exception check decided it raised), `src_taken_exc_sound`: the arena
    -- frame of the barrier pairing and the check (`RouteB/Checker/U1Frame.lean` `u1frame_of`, P1),
    -- the end arena's WF (from the final arena's `arena_facts_ok`, RULES §238), and rule 6's
    -- `raised` outcome (P1).
    (u1frame : ∀ (ar2 : ssa_sym.sym.Arena) key r ar3 ps1 w1,
      BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1) →
      BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar3 ps1 px r.deref t true w1 =
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED, ar', ps', w') →
      (absArena ar').length + 4 < NONE → absArena ar2 <+: absArena ar')
    (u1wf : (absArena ar').WF)
    (u1raised : ∀ blk dst ma fa (xs : alloc.vec.Vec ssa.ValId) (ar2 : ssa_sym.sym.Arena) key r ar3 ps1 w1 vs,
      f.blocks.val[b.val]? = some blk →
      blk.instrs.val[k.val]? = some (.CallBif dst ma fa xs (some t)) →
      BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1) →
      BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar3 ps1 px r.deref t true w1 =
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED, ar', ps', w') →
      (xs.val.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs →
      ∃ exc process trace,
        runtime.callBif s.process s.currentModule ma.val fa.val vs = (.raised exc, process, trace)) :
    ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      (eraseInternalEvents tr = [] ∨
        ∃ blk dst ma fa, ∃ xs : alloc.vec.Vec ssa.ValId, ∃ vs exc process trace, f.blocks.val[b.val]? = some blk ∧
          blk.instrs.val[k.val]? = some (.CallBif dst ma fa xs (some t)) ∧
          (xs.val.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs ∧
          runtime.callBif s.process s.currentModule ma.val fa.val vs = (.raised exc, process, trace) ∧
          eraseInternalEvents tr = eraseInternalEvents trace) ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E f entry ps'' s'.frame.regs (t.val, 0) ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, 0) := by
  obtain ⟨blk, ins, uses, args, ar1, hb, hk, hu, hs, nov1, hn, -, s3, ar2, hq, nov2, tk, ha⟩ :=
    src_row_taken row
  rcases tk with tk | tk
  case inr =>
    obtain ⟨s', tr, h1, ⟨dst, ma, fa, xs, vs, exc, process, trace, hins, hrd, hcb, her⟩, rest⟩ :=
      src_taken_exc_sound runtime code names rows hb hk hu hs nov1 hn hq nov2 tk ha bind at_ env
      wf bound noCaught uniq pscope reach (u1frame ar2) u1wf safe
      (fun dst ma fa xs key r ar3 ps1 w1 vs he => u1raised blk dst ma fa xs ar2 key r ar3 ps1 w1 vs hb
        (he ▸ hk))
    exact ⟨s', tr, h1, .inr ⟨blk, dst, ma, fa, xs, vs, exc, process, trace, hb, hins ▸ hk, hrd, hcb, her⟩, rest⟩
  obtain ⟨hk', vi, i1, d, ps1, hdefs, hnd, hj, nov', hx, _, rfl⟩ := tk
  have huses : uses.val = symOperands ins := cc_uses_eq hu
  obtain ⟨n, rfl⟩ := next_dec_shape hnd
  obtain ⟨pre2, wfup, -, dn⟩ := just _ _ _ _ _ _ _ _ _ hj nov' (by omega)
  replace dn := dn (okLits _ ps _ rfl rfl rfl rfl okT) (dtrue.of_decided rfl)
  have l2 := pre2.length_le
  have bound2 : (absArena ar2).length < NONE := by omega
  have rel := instr_sym_realizes hq nov2 bound2
  have l1 := rel.1.length_le
  have bound1 : (absArena ar1).length < NONE := by omega
  have dom : ∀ u ∈ uses.deref.val, DefDominates f u (b.val, k.val) := by
    intro u hu'
    rw [BeamcProofs.Ssa.deref_val, huses] at hu'
    exact row_scoped pscope reach hb hk hu u hu'
  obtain ⟨pre01, wf1, inA, ops⟩ := syms_args hs nov1 bound1 hn env dom wf
  rw [BeamcProofs.Ssa.deref_val, huses] at ops
  rw [BeamcProofs.Ssa.deref_val] at rel
  obtain ⟨blk', rws, hb', hbe, hcode⟩ := rows
  rw [hb] at hb'
  cases hb'
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k.val ins hk
  have hat := hcode k.val rw' hrw
  have hstep : FullSsa.step runtime code s = exec runtime code s rw' :=
    step_at (by rw [at_.1, at_.2]; exact hat)
  have nc := noCaught blk ins hb (List.mem_of_getElem? hk)
  have inS : ∀ x ∈ args.val.map (·.val), x < (absArena ar1).length :=
    fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact inA y hy
  have sound := instrSymR_sound runtime code s wf1 bound2 (by omega) inS nc lowered ops literals hnames rel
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
  obtain ⟨tr, s', hj', er, pc', regs', md'⟩ := jump_ok runtime s (blockPc f base t.val)
  have hres : BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' :=
    BeamcProofs.Top.resumeStep_next (by rw [hstep, ex]; exact hj')
  obtain ⟨tblk, ht, hpl, br, -, -, -, bothers, -⟩ := bind_params_spec bind
  have hside := recipe_fallible_exit hrc
  have edge : BeamcProofs.Opt.Extracted.Sroa.PosEdge f (b.val, k.val) (t.val, 0) :=
    ⟨blk, hb, Or.inr (Or.inl ⟨ins, t, hk, hside, rfl, (List.getElem?_eq_some_iff.mp ht).1⟩)⟩
  refine ⟨s', tr, hres, .inl er, by rw [md']; exact at_.1, pc', ?_, wfup (realized_wf_of rel wf1
    (List.Forall₂.length_eq ops) inS (by simp [absInstrSym, absKind, hk'])
    (by simp [absInstrSym, absKind, hk'])), Relation.ReflTransGen.tail reach edge⟩
  rw [regs']
  have nop : tblk.params.val = [] := by
    have : a.val.length = 0 := by rw [ha]; rfl
    rw [← List.length_eq_zero_iff]; simpa [BeamcProofs.Ssa.deref_val, this] using hpl
  refine envDenote_edge (envDenote_keep env rfl rfl) (pre01.trans (rel.1.trans pre2)) edge ht uniq
    (fun w hw => by rw [nop] at hw; cases hw) (fun w hw => ⟨by rw [bothers w hw]; rfl, rfl⟩) br

theorem src_switch_not_exit {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {val : ssa.ValId}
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

theorem srcGoto_not_exit {ar1 ar' : ssa_sym.sym.Arena} {px : BeamcCore.CertCheck.certfmt.PathExt}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {cond : U32} {edges : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)}
    {arm : U32} {w w' : U64} {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym}
    {f : ssa.SsaFunction}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcGoto ar1 f px ps cond edges arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit ts, ar', ps', w')) : False := by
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
      bindv h as ⟨jj, ar2, w1⟩ with hjs
      bad_if ar2.overflow as c3 in h
      bindv h as ⟨assumed, ar3, ps2, w2⟩ with has
      bad_if ar3.overflow as c5 in h
      cases c4 : jj
      · replace h := iteB_f c4 h
        cases c6 : assumed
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

/-- `src_term` ending in `Exit ts`: the terminator's operands symbolised by `syms`, and `ts` is
`term_sym` of them, a `Return` or a `TailCall`. -/
theorem src_term_exit {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
    {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym} {blk : ssa.SsaBlock}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit ts, ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk) (nbif : ∀ m fn a, blk.term ≠ .TailCallBif m fn a) :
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
  case TailCallBif => exact absurd rfl (nbif _ _ _)
  all_goals
    obtain ⟨ts0, hts, h7⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h6
    cases ts0
    case Goto cond edges => exact (srcGoto_not_exit h7).elim
    all_goals first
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
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {val : ssa.ValId}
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

theorem srcGoto_not_raise {ar1 ar' : ssa_sym.sym.Arena} {px : BeamcCore.CertCheck.certfmt.PathExt}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {cond : U32} {edges : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)}
    {arm : U32} {w w' : U64} {cl : U64} {ri : U32}
    {f : ssa.SsaFunction}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcGoto ar1 f px ps cond edges arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Raise cl ri, ar', ps', w')) : False := by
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
      bindv h as ⟨jj, ar2, w1⟩ with hjs
      bad_if ar2.overflow as c3 in h
      bindv h as ⟨assumed, ar3, ps2, w2⟩ with has
      bad_if ar3.overflow as c5 in h
      cases c4 : jj
      · replace h := iteB_f c4 h
        cases c6 : assumed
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

/-- `src_term` ending in `Raise cl i`: a `Raise cl reason` terminator, `i` the symbol of `reason`. -/
theorem src_term_raise {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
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
    cases c2 : b2
    · have e := Result.ok_injective (iteB_f c2 h6); simp at e
    replace h6 := iteB_t c2 h6
    bindv h6 as i1 with hi1
    bindv h6 as imm with himm
    bindv h6 as i2 with hi2
    bindv h6 as imm1 with himm1
    bindv h6 as v with hv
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
  all_goals
    obtain ⟨ts0, hts, h7⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h6
    cases ts0
    case Goto cond edges => exact (srcGoto_not_raise h7).elim
    all_goals first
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
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize} {arm : U32}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {cl : U64} {i : U32} {E : Env} {regs : RegFile} {blk : ssa.SsaBlock} {t : Term}
    (hb : f.blocks.val[b.val]? = some blk)
    (lowered : termExt f base entry blk.term link = some t)
    (term : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Raise cl i, ar', ps', w'))
    (env : EnvDenote (absArena ar) E f entry ps regs (b.val, blk.instrs.val.length))
    (wf : (absArena ar).WF) (bound : (absArena ar').length < NONE)
    (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f) (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, blk.instrs.val.length)) :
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
  obtain ⟨pre, wf1, -, ops'⟩ := syms_args hs nov1 bound hn env dom wf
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
result symbol `r`, and `ts` returns it. -/
theorem src_term_bif {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
    {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym} {blk : ssa.SsaBlock}
    {ma fa : U32} {args : alloc.vec.Vec ssa.ValId}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit ts, ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk) (hbif : blk.term = .TailCallBif ma fa args) :
    ∃ ar1 imm, ∃ (res : alloc.vec.Vec U32) (r : U32), BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar1 f px ps (BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_BIF, imm, args) w =
        ok (some res, ar', ps', w') ∧ res.val = [r] ∧ absTermSym ts = .ret [r.val] := by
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
  cases c2 : b2
  · exact absurd (iteB_f c2 h6) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h6 := iteB_t c2 h6
  bindv h6 as i1 with hi1
  bindv h6 as imm with himm
  bindv h6 as i2 with hi2
  bindv h6 as imm1 with himm1
  bindv h6 as v with hv
  rw [clone_valid] at hv
  cases Result.ok_injective hv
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
      refine ⟨ar1, imm1, res, res.val[0], hpb, ?_, ?_⟩
      · apply List.ext_getElem (by simp [hlen])
        intro n h1 h2
        have : n = 0 := by simp at h2; omega
        subst this
        simp
      · have := BeamcProofs.Ssa.push_ok _ _ _ hvs
        simp [absTermSym, this, alloc.vec.Vec.new]
    · exact absurd (iteP_f c4 h6) (fun e => by have e' := Result.ok_injective e; simp at e')

/-- **Rule 8, the tail BIF exit** (`TailCallBif`): the BIF's semantics is rule 6's
(`Rule6.barrier_result_agree`, P1), taken here as `bifp` for the `.returned` outcome; the row
charges one reduction, runs the BIF, and returns its value, which the paired result symbol
denotes. -/
theorem src_exit_bif (runtime : Runtime World) (code : Program)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize} {arm : U32}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym} {E : Env} {s : State World}
    {blk : ssa.SsaBlock} {t : Term} {ma fa : U32} {args : alloc.vec.Vec ssa.ValId}
    (hb : f.blocks.val[b.val]? = some blk) (hbif : blk.term = .TailCallBif ma fa args)
    (lowered : termExt f base entry blk.term link = some t)
    (term : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit ts, ar', ps', w'))
    (hexp : ∀ vs, (args.val.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs →
      code.exports ma.val fa.val vs.length = .builtin)
    (bifp : ∀ ar1 imm (res : alloc.vec.Vec U32), BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar1 f px ps (BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_BIF, imm, args) w =
        ok (some res, ar', ps', w') → (h1 : res.val.length = 1) →
      ∃ vs v process trace,
        (args.val.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs ∧
        runtime.callBif (s.charge runtime 1).2.process s.currentModule ma.val fa.val vs =
          (.returned v, process, trace) ∧
        denote (absArena ar') E (res.val[0]'(by omega)).val = some v) :
    ∃ r v process trace, absTermSym ts = .ret [r] ∧ denote (absArena ar') E r = some v ∧
      execTerm runtime code s t =
        ((returnValue { (s.charge runtime 1).2 with process } v).prepend trace).prepend
          (s.charge runtime 1).1 := by
  rw [hbif] at lowered
  simp only [termExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.term, Option.some.injEq] at lowered
  subst lowered
  obtain ⟨ar1, imm, res, r, hpb, hres, hts⟩ := src_term_bif term hb hbif
  obtain ⟨vs, v, process, trace, hrd, hcb, hd⟩ := bifp ar1 imm res hpb (by simp [hres])
  refine ⟨r.val, v, process, trace, hts, by simpa [hres] using hd, ?_⟩
  simp only [execTerm, hrd, callExt, invokeExport, hexp vs hrd]
  rw [show s.charge runtime 1 = ((s.charge runtime 1).1, (s.charge runtime 1).2) from rfl]
  simp only [show (s.charge runtime 1).2.currentModule = s.currentModule from rfl, hcb]
  rfl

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
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize} {arm : U32}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym} {E : Env} {s : State World} {blk : ssa.SsaBlock} {t : Term}
    (rows : RowsAt names code m f base entry link b.val)
    (hb : f.blocks.val[b.val]? = some blk)
    (lowered : termExt f base entry blk.term link = some t)
    (term : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit ts, ar', ps', w'))
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, blk.instrs.val.length))
    (wf : (absArena ar).WF) (bound : (absArena ar').length < NONE)
    (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f) (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, blk.instrs.val.length))
    (nbif : ∀ m fn a, blk.term ≠ .TailCallBif m fn a) :
    TermSound runtime code s f base entry (absArena ar') E (absTermSym ts) t := by
  obtain ⟨uses, ops, hu, hs, nov1, hn, hts, -, hsh⟩ := src_term_exit term hb nbif
  have hrt := exit_shape hts hsh
  have dom := term_scoped_rt pterm reach hb hrt hu
  obtain ⟨-, -, inA, ops'⟩ := syms_args hs nov1 bound hn env
    (fun u hu' => dom u (by simpa using hu')) wf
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

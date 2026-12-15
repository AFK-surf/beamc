import BeamcProofs.SsaSym.Extracted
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
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)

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
  ConstRegs f E entry regs pos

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
      (keep : ps''.env = ps'.env ∧ ps''.readable = ps'.readable)
      (noPair : ps'.next_pair = ps.next_pair)
      (rest : RowsNext f px b (k + 1) (ar', ps'', w') m st) :
      RowsNext f px b k (ar, ps, w) m st

/-- **The decision rule's conclusion** (`justifies`, not rule 8): an accepted decision on a
`Fails` node says whether it holds. Named here; the decision rule supplies it. -/
def JustifiesFails (E : Env) : Prop :=
  ∀ (ar : ssa_sym.sym.Arena) ps px d (node : U32) (holds : Bool) w ar' w',
    BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
    absArena ar <+: absArena ar' ∧ denoteFails (absArena ar') E node.val = some holds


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

/-- What `const_node`'s loops keep: the arena grows, and a found symbol is the leaf of a constant
row defining `u`. -/
def CGood (f : ssa.SsaFunction) (u : U32) (ar0 ar1 : ssa_sym.sym.Arena) (out : U32) : Prop :=
  (ar0.overflow = true → ar1.overflow = true) ∧ (ar1.overflow = false → (absArena ar1).length < NONE →
    absArena ar0 <+: absArena ar1 ∧ (out.val ≠ NONE → out.val < (absArena ar1).length ∧
      ∃ blk ins nd, blk ∈ f.blocks.val ∧ ins ∈ blk.instrs.val ∧
        baseRecipe f ins [] = .pure u (.leaf (absNode nd)) ∧ (absArena ar1)[out.val]? = some (absNode nd)))

theorem cgood_init (f : ssa.SsaFunction) (u : U32) (ar : ssa_sym.sym.Arena) :
    CGood f u ar ar BeamcCore.CertCheck.ssa_sym.sym.NONE :=
  ⟨id, fun _ _ => ⟨List.prefix_refl _, fun ne => absurd none_val ne⟩⟩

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
  · refine ⟨fun o => intern_ov hi (good.1 o), fun nov bound => ?_⟩
    obtain ⟨nov1, ir⟩ := intern_full hi nov bound
    have l1 := ir.pre.length_le
    obtain ⟨pre, -⟩ := good.2 nov1 (by omega)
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
  obtain ⟨pre, found⟩ := (const_outer _ _ _ _ _ (cgood_init f u ar) h).2 nov bound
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
  obtain ⟨hbound, hread, consts⟩ := env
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
        exact ((const_outer _ _ _ _ _ (cgood_init f u ar) h).2 nov bound).1

theorem envDenote_prefix {ar ar' : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote ar E f entry ps regs pos) (pre : ar <+: ar') :
    EnvDenote ar' E f entry ps regs pos := by
  refine ⟨fun v i hv ne => ?_, env.2.1, env.2.2⟩
  obtain ⟨lt, d⟩ := env.1 v i hv ne
  exact ⟨Nat.lt_of_lt_of_le lt pre.length_le, by rw [denote_prefix E pre i lt]; exact d⟩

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
    (constOk : ∀ n, baseRecipe f ins [] = .pure dst (.leaf n) → denote [n] E 0 = some v) :
    EnvDenote ar' E f entry ps' (regs.write (slot entry dst) v) (b, k + 1) := by
  obtain ⟨e1, e2, e3⟩ := env
  have wr : ∀ (w : ssa.ValId), w ≠ dst → (regs.write (slot entry dst) v) (slot entry w) = regs (slot entry w) := by
    intro w hw
    simp only [RegFile.write]
    rw [if_neg (fun e => hw (slot_injective entry e).symm)]
  have wd : (regs.write (slot entry dst) v) (slot entry dst) = some v := by simp [RegFile.write]
  have get : ∀ (w : ssa.ValId), w ≠ dst → (envOf ps')[w.val]? = (envOf ps)[w.val]? := by
    intro w hw
    rw [envUpd, List.getElem?_set_ne]
    intro e; exact hw (UScalar.eq_of_val_eq e).symm
  refine ⟨fun w j hw nj => ?_, fun w hw r => ?_, ?_⟩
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
  obtain ⟨e1, e2, e3⟩ := envDenote_prefix env pre
  refine ⟨fun w j hw nj => e1 w j (keep ▸ hw) nj, fun w hw r => e2 w (keep ▸ hw) (read ▸ r), ?_⟩
  intro blk' ins' w n mb mi hr dom
  rcases defDominates_back hb hk dom with mem | back
  · rw [dests] at mem; simp at mem
  · exact e3 blk' ins' w n mb mi hr back

/-! ## Marker rows: one step, erased trace `[]` -/

/-- What a marker row does: one step to the next row, registers and module kept, trace erasing
to `[]` (LV 12-14 21:07: only `evYield` / `evGcSafepoint`). -/
def MarkerStep (runtime : Runtime World) (p : Program) (s : State World) (row : Block) : Prop :=
  ∃ tr s', exec runtime p s row = .next tr s' ∧ eraseRuntimeEvents tr = [] ∧
    s'.frame.regs = s.frame.regs ∧ s'.frame.point.pc = s.frame.point.pc + 1 ∧
    s'.currentModule = s.currentModule

theorem charge_erase (runtime : Runtime World) (s : State World) (c : Nat) :
    eraseRuntimeEvents (s.charge runtime c).1 = [] := by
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
      i < ar'.length ∧ denote ar' E i = regs' (slot entry w))
    (others : ∀ w, w ∉ tblk.params.val →
      (envOf ps')[w.val]? = (envOf ps)[w.val]? ∧ regs' (slot entry w) = regs (slot entry w))
    (read : ps'.readable = ps.readable) :
    EnvDenote ar' E f entry ps' regs' (t, 0) := by
  obtain ⟨e1, e2, e3⟩ := envDenote_prefix env pre
  refine ⟨fun w j hw nj => ?_, fun w hw r => ?_, ?_⟩
  · by_cases hp : w ∈ tblk.params.val
    · obtain ⟨i, hi, -, lt, d⟩ := params w hp
      rw [hi] at hw; cases hw; exact ⟨lt, d⟩
    · obtain ⟨g, rg⟩ := others w hp
      rw [g] at hw; rw [rg]; exact e1 w j hw nj
  · by_cases hp : w ∈ tblk.params.val
    · obtain ⟨i, hi, ne, -, -⟩ := params w hp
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
    ∃ tr s', jump runtime s target = .next tr s' ∧ eraseRuntimeEvents tr = [] ∧
      s'.frame.point.pc = target ∧ s'.frame.regs = s.frame.regs ∧ s'.currentModule = s.currentModule := by
  unfold jump
  split
  · exact ⟨_, _, rfl, charge_erase runtime s 1, rfl, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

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
    (literals : E.literal = link.literal)
    (noCaught : ∀ blk ins, f.blocks.val[b.val]? = some blk → ins ∈ blk.instrs.val →
      NoCaughtEdge f base ins)
    (just : JustifiesFails E) :
    ∃ s' tr, ResSteps runtime code s tr s' ∧ eraseRuntimeEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base b.val + k' ∧
      EnvDenote (absArena ar') E f entry ps' s'.frame.regs (b.val, k') := by
  sorry

/-- **Rule 8, the edge out of a block** (`src_term = Edge t a`, then `bind_params`): one step to
row 0 of block `t`, the parameters bound to the edge's argument symbols. -/
theorem src_edge_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize} {arm : U32}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {t : U32} {a : alloc.vec.Vec U32} {E : Env} {s : State World} {blk : ssa.SsaBlock}
    (rows : RowsAt names code m f base entry link b.val)
    (hb : f.blocks.val[b.val]? = some blk)
    (term : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w =
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge t a, ar', ps', w'))
    (bind : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f ps' t a.deref = ok (true, ps''))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + blk.instrs.val.length)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, blk.instrs.val.length))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (just : JustifiesFails E) :
    ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      eraseRuntimeEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E f entry ps'' s'.frame.regs (t.val, 0) := by
  sorry

/-- **Rule 8, a taken failure row** (`src_row … takes = Left t []`): one step to row 0 of the
parameterless failure block `t`. -/
theorem src_taken_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b k : Usize}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {t : U32} {a : alloc.vec.Vec U32} {E : Env} {s : State World}
    (rows : RowsAt names code m f base entry link b.val)
    (row : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k true w =
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Left t a, ar', ps', w'))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + k.val)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, k.val))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal)
    (noCaught : ∀ blk ins, f.blocks.val[b.val]? = some blk → ins ∈ blk.instrs.val →
      NoCaughtEdge f base ins)
    (just : JustifiesFails E) :
    ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      eraseRuntimeEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E f entry ps' s'.frame.regs (t.val, 0) := by
  sorry

/-- **Rule 8, the exit row**: an `Exit` / `Raise` terminator (`src_term`) is `TermSound` against
its lowered row; rule 10 (`ends`) turns it into the final step. -/
theorem src_exit_rows (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize} {arm : U32}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym} {E : Env} {s : State World} {blk : ssa.SsaBlock} {t : Term}
    (rows : RowsAt names code m f base entry link b.val)
    (hb : f.blocks.val[b.val]? = some blk)
    (lowered : termExt f base entry blk.term link = some t)
    (term : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w =
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit ts, ar', ps', w'))
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, blk.instrs.val.length)) :
    TermSound runtime code s f base entry (absArena ar') E (absTermSym ts) t := by
  sorry

end BeamcProofs.SsaSym.Ext

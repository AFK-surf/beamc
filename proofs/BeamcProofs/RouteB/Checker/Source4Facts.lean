import BeamcProofs.RouteB.Checker.ForkSrc
import BeamcProofs.RouteB.NormFact

/-!
# `AX_FACT`: DERIVE source 4 pushes true facts (`RULES.md` "DERIVE" §2, P2)

`path_check::source4_facts` seeds `ps.facts` with `(type test of Val(u), true)` (and, for a
`Tuple { n }` fact, `(TestArity(Val(u), n), true)`) for every readable, unbound, Term-lane start
value `u` whose verified fact `vals[u]` implies the test. `source4_facts_true`: when the verified
facts hold of the values the environment gives (`FactsHold`, from `runtime_program_facts` /
`factsHold_of_reference`), every pushed fact denotes `true` in the final arena (the strong form
`DecJ`'s `J` takes for source 4).

Premises besides `FactsHold`: the extending arena is well formed (src-side `Arena.WF`: `arena_facts_ok`
gives the "operands below" half; the "first operand not `NONE`" half is OPEN `ARENA-SRC-WF`), the start values the seeding reads are defined in `E` (`VDef`; no
existing lemma supplies it yet, P2 with the walk-level wiring), and a Term-lane value is not a raw
register value (`NotRaw`: `.i64` / `.f64` excluded by `ReprOf .Term`, `.bool` by S-BOOLREP, the
pending `RegsTyped` / `TermShape` tightening). A match context or raw stacktrace needs no premise:
no fact with a type test holds of it (`factValue` sends it to `.other`).
-/

namespace BeamcProofs.SsaSym.Ext
open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.SsaSym
open Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound.Fold (factValue)
open FactsProofs (gamma)

local macro "bindv " h:ident " as " x:rcasesPat " with " hx:ident : tactic =>
  `(tactic| obtain ⟨$x, $hx:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident)

/-- The facts the seeding keeps true: every `(c, b)` on `facts` denotes `b`. -/
def FactsTrue (E : Env) (a : Arena) (facts : List (U32 × Bool)) : Prop :=
  ∀ c b, (c, b) ∈ facts → denote a E c.val = some (.bool b)

theorem factsTrue_mono {E : Env} {a z : Arena} (pz : a <+: z) {facts : List (U32 × Bool)}
    (h : FactsTrue E a facts) : FactsTrue E z facts := by
  intro c b hm
  have d := h c b hm
  rw [denote_prefix E pz _ (denote_lt d)]
  exact d

/-- Not a raw CoreSSA register value (`.i64` / `.f64` / `.bool`): what a Term-lane value is, by
`ReprOf .Term` (no `.i64` / `.f64`) and S-BOOLREP (booleans as atoms). -/
def NotRaw : FullVal → Prop
  | .i64 _ | .f64 _ | .bool _ => False
  | _ => True

/-- The type test a verified fact implies holds of a value the fact describes. -/
theorem fact_test_true {vf : witness.ValFact} {x : FullVal} {code : U16}
    (hc : BeamcCore.CertCheck.certcheck_mach.path_check.fact_test_code vf = ok code)
    (ne : code ≠ BeamcCore.CertCheck.certcheck_mach.path_check.NO_TEST)
    (g : gamma vf (factValue x)) (op : NotRaw x) :
    typeTestVal code.val x = some true := by
  cases vf <;>
    simp only [BeamcCore.CertCheck.certcheck_mach.path_check.fact_test_code,
      BeamcCore.CertCheck.ssa_sym.ssa.type_test_code, Result.ok.injEq] at hc <;>
    subst hc
  · exact absurd rfl ne
  all_goals
    cases x <;> simp_all [gamma, factValue, typeTestVal, TypeTest.check, FullVal.typeTestOperand,
      atomTrue, atomFalse, NotRaw]
  all_goals omega

/-- The arity a `Tuple { n }` fact implies holds of a tuple it describes. -/
theorem fact_arity_true {vf : witness.ValFact} {x : FullVal} {n : U32}
    (hn : BeamcCore.CertCheck.certcheck_mach.path_check.fact_arity vf = ok n)
    (ne : n ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE) (g : gamma vf (factValue x)) :
    ext10 x (some (.int (n.val : Int))) = some (.bool true) := by
  cases vf <;>
    simp only [BeamcCore.CertCheck.certcheck_mach.path_check.fact_arity, Result.ok.injEq] at hn <;>
    subst hn
  all_goals first | exact absurd rfl ne | skip
  cases x with
  | bool b => cases b <;> simp_all [gamma, factValue]
  | _ => simp_all [gamma, factValue, ext10]

/-- The start values the seeding reads are defined in `E` (readable, unbound, Term lane). -/
def VDef (E : Env) (f : ssa.SsaFunction) (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  ∀ u, ps.readable.val[u]? = some true → ps.env.val[u]? = some BeamcCore.CertCheck.ssa_sym.sym.NONE →
    f.val_types.val[u]? = some .Term → ∃ x, E.val u = some x

theorem node_at {ar ar' : Arena} {n : Node} {i : Nat} (ir : InternR ar n ar' i) {z : Arena}
    (pz : ar' <+: z) : z[i]? = some n := by
  obtain ⟨t, rfl⟩ := pz
  have := ir.get
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]
  exact this

theorem cast_u32_small {u : Usize} {i : U32} (h : lift (UScalar.cast .U32 u) = ok i)
    (small : u.val < 4294967296) : i.val = u.val := by
  simp only [lift, Result.ok.injEq] at h
  subst h
  simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt small]


theorem i64_hcast_u32_val (n : U32) : (UScalar.hcast .I64 n : Std.I64).val = (n.val : Int) := by
  rw [UScalar.hcast_val_eq]
  have := n.hBounds
  simp only [IScalarTy.numBits, Int.bmod]
  have : n.val < 2 ^ 32 := by simpa using n.hBounds
  omega

theorem tt_add_val {code i : U16} (h : BeamcCore.CertCheck.ssa_sym.ssa.OP_TYPE_TEST + code = ok i) :
    i.val = 100 + code.val := by
  have := UScalar.add_equiv BeamcCore.CertCheck.ssa_sym.ssa.OP_TYPE_TEST code
  rw [h] at this
  have e : (BeamcCore.CertCheck.ssa_sym.ssa.OP_TYPE_TEST : U16).val = 100 := by
    unfold BeamcCore.CertCheck.ssa_sym.ssa.OP_TYPE_TEST; rfl
  simp at this
  have h2 := this.2.1
  rw [e] at h2
  exact h2

theorem fact_code_lt {vf : witness.ValFact} {code : U16}
    (hc : BeamcCore.CertCheck.certcheck_mach.path_check.fact_test_code vf = ok code)
    (ne : code ≠ BeamcCore.CertCheck.certcheck_mach.path_check.NO_TEST) : code.val < 100 := by
  cases vf <;>
    simp only [BeamcCore.CertCheck.certcheck_mach.path_check.fact_test_code,
      BeamcCore.CertCheck.ssa_sym.ssa.type_test_code, Result.ok.injEq] at hc <;>
    subst hc
  · exact absurd rfl ne
  all_goals decide

theorem opRow_ge {o : Nat} (h : 22 ≤ o) (a : FullVal) (b : Option FullVal) : opRow o a b = none := by
  unfold opRow
  split <;> first | rfl | omega

/-- A type-test node over a defined value whose test holds denotes `true`. -/
theorem type_test_node_true {z : Arena} (E : Env) (wf : z.WF) {c a k : Nat} {x : FullVal}
    (node : z[c]? = some (.op (100 + k) a NONE)) (dv : denote z E a = some x) (hk : k < 100)
    (ht : typeTestVal k x = some true) : denote z E c = some (.bool true) := by
  rw [denote_op E wf node, dv]
  simp only [evalOpX, opRow_ge (show 22 ≤ 100 + k by omega)]
  simp only [extEval, show 100 ≤ 100 + k ∧ 100 + k < 200 from ⟨by omega, by omega⟩,
    show 100 + k - 100 = k by omega, ht, Option.map_some]
  simp

/-- A `TestArity` node over a tuple of that arity denotes `true`. -/
theorem arity_node_true {z : Arena} (E : Env) (wf : z.WF) {c a b : Nat} {x : FullVal} {m : Int}
    (node : z[c]? = some (.op 10 a b)) (bn : b ≠ NONE) (dv : denote z E a = some x)
    (db : denote z E b = some (.int m)) (ht : ext10 x (some (.int m)) = some (.bool true)) :
    denote z E c = some (.bool true) := by
  rw [denote_op E wf node, dv]
  simp only [if_neg bn, db]
  simp only [evalOpX, opRow, extEval]
  exact ht

/-- `⟦Val u⟧ = E u`. -/
theorem denote_val_node {z : Arena} (E : Env) {i u : Nat} (node : z[i]? = some (.val u)) :
    denote z E i = E.val u := by
  rw [denote.eq_def, node]

/-- `⟦Int n⟧ = n`. -/
theorem denote_int_node {z : Arena} (E : Env) {i : Nat} {n : Int} (node : z[i]? = some (.int n)) :
    denote z E i = some (.int n) := by
  rw [denote.eq_def, node]

/-- **One seeding step** (`source4_facts_loop.body`, a `cont`): the arena grows, `readable` and
`env` stay, and the facts it pushes are true on every well-formed arena extending its result. -/
theorem source4_step {E : Env} {f : ssa.SsaFunction} {vals : Slice witness.ValFact}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {u u' : Usize}
    (hb : BeamcCore.CertCheck.certcheck_mach.path_check.source4_facts_loop.body f vals ar ps u =
      ok (cont (ar', ps', u')))
    (hold : ∀ u vf x, vals.val[u]? = some vf → E.val u = some x → gamma vf (factValue x))
    (vd : VDef E f ps)
    (op : ∀ u x, f.val_types.val[u]? = some .Term → E.val u = some x → NotRaw x)
    (small : f.val_types.val.length ≤ 4294967296) :
    ps'.readable = ps.readable ∧ ps'.env = ps.env ∧
    (ar'.overflow = false → (absArena ar').length < NONE →
      ar.overflow = false ∧ absArena ar <+: absArena ar' ∧
      ∀ z : Arena, absArena ar' <+: z → z.WF → FactsTrue E z ps.facts.val → FactsTrue E z ps'.facts.val) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.source4_facts_loop.body at hb
  dsimp only at hb
  split at hb
  swap; · simp at hb
  rename_i hu0
  split at hb
  swap; · simp at hb
  rename_i hu1
  split at hb
  swap; · simp at hb
  rename_i hu2
  split at hb
  swap; · simp at hb
  rename_i hu3
  bindv hb as b with hbr
  bindv hb as ⟨ar1, v⟩ with hin
  bindv hb as u1 with hu1'
  simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl, -⟩ := hb
  refine ⟨rfl, rfl, fun nov bound => ?_⟩
  show ar.overflow = false ∧ absArena ar <+: absArena ar1 ∧
    ∀ z : Arena, absArena ar1 <+: z → z.WF → FactsTrue E z ps.facts.val → FactsTrue E z v.val
  -- the cases that push nothing
  have keep : ∀ (e : ar1 = ar) (e2 : v = ps.facts), ar.overflow = false ∧ absArena ar <+: absArena ar1 ∧
      ∀ z : Arena, absArena ar1 <+: z → z.WF → FactsTrue E z ps.facts.val → FactsTrue E z v.val := by
    rintro rfl rfl
    exact ⟨nov, List.prefix_refl _, fun _ _ _ h => h⟩
  by_cases hbt : b = true
  swap
  · rw [if_neg hbt] at hin
    simp only [Result.ok.injEq, Prod.mk.injEq] at hin; exact keep hin.1.symm hin.2.symm
  rw [if_pos hbt] at hin
  bindv hin as i4 with hi4
  by_cases hnone : i4 = BeamcCore.CertCheck.ssa_sym.sym.NONE
  swap
  · rw [if_neg hnone] at hin
    simp only [Result.ok.injEq, Prod.mk.injEq] at hin; exact keep hin.1.symm hin.2.symm
  rw [if_pos hnone] at hin
  bindv hin as vt with hvt
  bindv hin as b1 with hb1
  by_cases hterm : b1 = true
  swap
  · rw [if_neg hterm] at hin
    simp only [Result.ok.injEq, Prod.mk.injEq] at hin; exact keep hin.1.symm hin.2.symm
  rw [if_pos hterm] at hin
  -- the seeding case
  have hlt : u.val < f.val_types.val.length := by simpa using hu3
  obtain ⟨lt0, e0⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbr
  obtain ⟨lt1, e1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi4
  obtain ⟨lt2, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvt
  have hvtT : vt = .Term := by
    have h' := hb1
    rw [vteq, hterm] at h'
    simp only [Result.ok.injEq, decide_eq_true_eq] at h'
    cases vt <;> first | rfl | (simp [valTypeCode] at h')
  have gT : f.val_types.val[u.val]? = some .Term := by
    rw [List.getElem?_eq_getElem lt2, ← e2, hvtT]
  obtain ⟨x, hx⟩ := vd u.val (by rw [List.getElem?_eq_getElem lt0, ← e0, hbt])
    (by rw [List.getElem?_eq_getElem lt1, ← e1, hnone]) gT
  have opx := op u.val x gT hx
  bindv hin as i5 with hi5
  have i5v : i5.val = u.val := cast_u32_small hi5 (by omega)
  bindv hin as ⟨v1, ar2⟩ with hval
  bindv hin as vf with hvf
  obtain ⟨lt3, e3⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hvf
  have g := hold u.val vf x (by rw [List.getElem?_eq_getElem lt3, ← e3]) hx
  bindv hin as code with hcode
  bindv hin as ⟨ar3, v2⟩ with hmid
  bindv hin as n with hn
  -- the arity part: `ar3 → ar1`
  have B : ar3.overflow = false ∧ absArena ar3 <+: absArena ar1 ∧
      ((∀ z : Arena, absArena ar3 <+: z → denote z E v1.val = some x) →
        ∀ z : Arena, absArena ar1 <+: z → z.WF → FactsTrue E z v2.val → FactsTrue E z v.val) := by
    by_cases hne : (n != BeamcCore.CertCheck.ssa_sym.sym.NONE) = true
    · rw [if_pos hne] at hin
      bindv hin as i6 with hi6
      simp only [lift, Result.ok.injEq] at hi6
      bindv hin as ⟨i7, ar4⟩ with hI
      bindv hin as ⟨c, ar5⟩ with hC
      bindv hin as v3 with hpush
      simp only [Result.ok.injEq, Prod.mk.injEq] at hin
      obtain ⟨rfl, rfl⟩ := hin
      obtain ⟨ov4, irC⟩ := intern_full hC nov bound
      have b4 : (absArena ar4).length < NONE := by have := irC.pre.length_le; omega
      obtain ⟨ov3, irI⟩ := intern_full hI ov4 b4
      refine ⟨ov3, irI.pre.trans irC.pre, fun dv z pz wf ft => ?_⟩
      have nne : n ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE := by simpa using hne
      have nodeC := node_at irC pz
      have nodeI := node_at irI (irC.pre.trans pz)
      simp only [absNode] at nodeC nodeI
      have e10 : (BeamcCore.CertCheck.ssa_sym.ssa.OP_TEST_ARITY : U16).val = 10 := by
        unfold BeamcCore.CertCheck.ssa_sym.ssa.OP_TEST_ARITY; rfl
      rw [e10, if_neg (by decide)] at nodeC
      have i7lt : i7.val < (absArena ar4).length := (List.getElem?_eq_some_iff.mp irI.get).1
      have i7ne : i7.val ≠ NONE := by omega
      have hp := BeamcProofs.Ssa.push_ok _ _ _ hpush
      intro c' b' hm
      rw [hp, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | e
      · exact ft c' b' hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        refine arity_node_true E wf nodeC i7ne (dv z (irI.pre.trans (irC.pre.trans pz)))
          (denote_int_node E nodeI) ?_
        rw [← hi6, i64_hcast_u32_val]; exact fact_arity_true hn nne g
    · rw [if_neg hne] at hin
      simp only [Result.ok.injEq, Prod.mk.injEq] at hin
      obtain ⟨rfl, rfl⟩ := hin
      exact ⟨nov, List.prefix_refl _, fun _ _ _ _ h => h⟩
  obtain ⟨ov3, p31, tB⟩ := B
  have b3 : (absArena ar3).length < NONE := by have := p31.length_le; omega
  -- the type-test part: `ar2 → ar3`
  have A : ar2.overflow = false ∧ absArena ar2 <+: absArena ar3 ∧
      ((∀ z : Arena, absArena ar2 <+: z → denote z E v1.val = some x) →
        ∀ z : Arena, absArena ar3 <+: z → z.WF → FactsTrue E z ps.facts.val → FactsTrue E z v2.val) := by
    by_cases hne : (code != BeamcCore.CertCheck.certcheck_mach.path_check.NO_TEST) = true
    · rw [if_pos hne] at hmid
      bindv hmid as i6 with hi6
      bindv hmid as ⟨c, ar4⟩ with hC
      bindv hmid as v3 with hpush
      simp only [Result.ok.injEq, Prod.mk.injEq] at hmid
      obtain ⟨rfl, rfl⟩ := hmid
      obtain ⟨ov2, irC⟩ := intern_full hC ov3 b3
      refine ⟨ov2, irC.pre, fun dv z pz wf ft => ?_⟩
      have cne : code ≠ BeamcCore.CertCheck.certcheck_mach.path_check.NO_TEST := by simpa using hne
      have klt := fact_code_lt hcode cne
      have i6v := tt_add_val hi6
      have nodeC := node_at irC pz
      simp only [absNode, i6v, if_neg (show ¬ (100 + code.val = 14) by omega), none_val] at nodeC
      have hp := BeamcProofs.Ssa.push_ok _ _ _ hpush
      intro c' b' hm
      rw [hp, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | e
      · exact ft c' b' hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact type_test_node_true E wf nodeC (dv z (irC.pre.trans pz)) klt
          (fact_test_true hcode cne g opx)
    · rw [if_neg hne] at hmid
      simp only [Result.ok.injEq, Prod.mk.injEq] at hmid
      obtain ⟨rfl, rfl⟩ := hmid
      exact ⟨ov3, List.prefix_refl _, fun _ _ _ _ h => h⟩
  obtain ⟨ov2, p23, tA⟩ := A
  have b2 : (absArena ar2).length < NONE := by have := p23.length_le; omega
  have hval' : BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar (.Val i5) = ok (v1, ar2) := hval
  obtain ⟨ov0, irV⟩ := intern_full hval' ov2 b2
  have dv : ∀ z : Arena, absArena ar2 <+: z → denote z E v1.val = some x := by
    intro z pz
    have nodeV := node_at irV pz
    simp only [absNode, i5v] at nodeV
    rw [denote_val_node E nodeV, hx]
  refine ⟨ov0, irV.pre.trans (p23.trans p31), fun z pz wf ft => ?_⟩
  exact tB (fun z' pz' => dv z' (p23.trans pz')) z pz wf (tA dv z (p31.trans pz) wf ft)

/-- The loop body stops only with its input state. -/
theorem source4_done {f : ssa.SsaFunction} {vals : Slice witness.ValFact}
    {ar : ssa_sym.sym.Arena} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {u : Usize}
    {y : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P}
    (hb : BeamcCore.CertCheck.certcheck_mach.path_check.source4_facts_loop.body f vals ar ps u =
      ok (done y)) : y = (ar, ps) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.source4_facts_loop.body at hb
  dsimp only at hb
  split at hb
  · split at hb
    · split at hb
      · split at hb
        · bindv hb as b with hbr
          bindv hb as ⟨ar1, v⟩ with hin
          bindv hb as u1 with hu1
          simp at hb
        · simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb; exact hb.symm
      · simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb; exact hb.symm
    · simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb; exact hb.symm
  · simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb; exact hb.symm

/-- **`AX_FACT` (source 4)**: when the verified facts hold of the values `E` gives, every fact
`source4_facts` pushes onto `ps.facts` is true (`FactsTrue`) on every well-formed arena extending
its result; the arena grows and `readable` / `env` stay. -/
theorem source4_facts_true {E : Env} {f : ssa.SsaFunction} {vals : Slice witness.ValFact}
    {ar arF : ssa_sym.sym.Arena} {ps psF : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.source4_facts ar f vals ps = ok (arF, psF))
    (nov : arF.overflow = false) (bound : (absArena arF).length < NONE)
    (hold : ∀ u vf x, vals.val[u]? = some vf → E.val u = some x → gamma vf (factValue x))
    (vd : VDef E f ps)
    (op : ∀ u x, f.val_types.val[u]? = some .Term → E.val u = some x → NotRaw x)
    (small : f.val_types.val.length ≤ 4294967296) :
    ar.overflow = false ∧ absArena ar <+: absArena arF ∧ psF.readable = ps.readable ∧
      psF.env = ps.env ∧
      ∀ z : Arena, absArena arF <+: z → z.WF → FactsTrue E z ps.facts.val → FactsTrue E z psF.facts.val := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.source4_facts
    BeamcCore.CertCheck.certcheck_mach.path_check.source4_facts_loop at h
  refine loop_rel (fun (x : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize) =>
      BeamcCore.CertCheck.certcheck_mach.path_check.source4_facts_loop.body f vals x.1 x.2.1 x.2.2)
    (fun x y => y.1.overflow = false → (absArena y.1).length < NONE → VDef E f x.2.1 →
      x.1.overflow = false ∧ absArena x.1 <+: absArena y.1 ∧ y.2.readable = x.2.1.readable ∧
        y.2.env = x.2.1.env ∧
        ∀ z : Arena, absArena y.1 <+: z → z.WF → FactsTrue E z x.2.1.facts.val → FactsTrue E z y.2.facts.val)
    ?_ ?_ (ar, ps, 0#usize) (arF, psF) h nov bound vd
  · rintro ⟨a, q, i⟩ ⟨a', q', i'⟩ y hb ih ovy bd vdq
    obtain ⟨r1, e1, step⟩ := source4_step (E := E) hb hold vdq op small
    have vdq' : VDef E f q' := by
      intro u hr he ht; rw [r1] at hr; rw [e1] at he; exact vdq u hr he ht
    obtain ⟨ov', p', r', e', t'⟩ := ih ovy bd vdq'
    obtain ⟨ov, p, t⟩ := step ov' (Nat.lt_of_le_of_lt p'.length_le bd)
    exact ⟨ov, p.trans p', by rw [r', r1], by rw [e', e1], fun z pz wf ft =>
      t' z pz wf (t z (p'.trans pz) wf ft)⟩
  · rintro ⟨a, q, i⟩ y hb ovy bd _
    obtain rfl := source4_done hb
    exact ⟨ovy, List.prefix_refl _, rfl, rfl, fun _ _ _ h => h⟩

end BeamcProofs.SsaSym.Ext

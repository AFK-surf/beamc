import BeamcProofs.SsaSym.SrcWalk

/-!
# The src fork (`RULES.md` §6), the parts that do not need its extraction

`Decision::Fork { merge }` at a src `Branch`: the checker walks both arms (pure rows only, inner
branches decided by derivation, no nested fork), requires the open arms to enter `merge` with the
same block-parameter nodes, restores the src environment to the one before the fork, binds
`merge`'s parameters and cuts source 3 back. `fork_sound` (P2) says: whichever arm the source
takes, the source reaches row 0 of `merge` and the checker's state there denotes it.

What is here, ahead of the Rust (R3, 12-16 04:00):
* `envDenote_restore`: the restored environment denotes the registers at `merge` when every value
  it binds is bound to the same node in the walked arm, and every value it leaves to the start
  contract (`NONE`, readable) the arm left alone too.
* `ArmKeeps` / `envDenote_merge`: the checker's "no arm row or intermediate `bind_params` rebinds a
  value bound before the fork" check (readable start-contract values counted as bound) gives those
  premises once `merge`'s parameters are bound on both environments to the same nodes.
The arms are walked by their own functions (`fork_arm` / `arm_row` / `arm_term` / `arm_decide` /
`arm_bind`, R3); their walk soundness follows the pattern of `src_rows_sound` / `src_edge_sound` and
is stated, with `fork_sound`, on the extracted fork.
-/

namespace BeamcProofs.SsaSym.Ext
open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)

variable {World : Type}

/-- **Restoring the environment** (§6.4): `EnvDenote` passes from the arm's environment `pA` to
the restored one `pM` when `pM` binds each value to the node `pA` binds it to, and each value `pM`
leaves to the start contract (`NONE`, readable) is so in `pA` as well. The register file and the
position are the arm's (the constants of `ConstRegs` do not depend on the environment). -/
theorem envDenote_restore {ar : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {pA pM : BeamcCore.CertCheck.certcheck_mach.path_check.P} {regs : RegFile} {pos : Nat × Nat}
    (h : EnvDenote ar E f entry pA regs pos)
    (bound : ∀ (v : ssa.ValId) (i : Nat), (envOf pM)[v.val]? = some i → i ≠ NONE →
      (envOf pA)[v.val]? = some i)
    (contract : ∀ (v : ssa.ValId), (envOf pM)[v.val]? = some NONE →
      pM.readable.val[v.val]? = some true →
      (envOf pA)[v.val]? = some NONE ∧ pA.readable.val[v.val]? = some true) :
    EnvDenote ar E f entry pM regs pos :=
  ⟨fun v i hv ne => h.1 v i (bound v i hv ne) ne,
   fun v hv hr => (contract v hv hr).elim fun a b => h.2.1 v a b,
   h.2.2.1,
   fun v i hv ne => h.2.2.2 v i (bound v i hv ne) ne⟩

/-- An arm's walk never rebinds a value the environment `p0` before the fork binds or leaves to
the start contract (§6.2, with readable values counted as bound): such a value keeps its entry; and
the walk does not change which values are readable. -/
def ArmKeeps (p0 pA : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  pA.readable = p0.readable ∧
  ∀ (v : ssa.ValId) (x : Nat), (envOf p0)[v.val]? = some x →
    (x ≠ NONE ∨ p0.readable.val[v.val]? = some true) → (envOf pA)[v.val]? = some x

/-- **The state at `merge`** (§6.3–6.4): `merge`'s parameters bound on the restored environment
`p0` (`bind_params f p0 merge a = pM`) and on the arm's (`bind_params f pA merge a = pA'`, the same
nodes `a`). If the arm kept `p0`'s values, `EnvDenote` passes from `pA'` to `pM`. -/
theorem envDenote_merge {ar : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {regs : RegFile} {pos : Nat × Nat}
    {p0 pA pA' pM : BeamcCore.CertCheck.certcheck_mach.path_check.P} {t : U32} {a : Slice U32}
    (keep : ArmKeeps p0 pA)
    (nodup : ∀ tb, f.blocks.val[t.val]? = some tb → tb.params.val.Nodup)
    (hA : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f pA t a = ok (true, pA'))
    (hM : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f p0 t a = ok (true, pM))
    (h : EnvDenote ar E f entry pA' regs pos) :
    EnvDenote ar E f entry pM regs pos := by
  obtain ⟨tb, htb, hlen, rA, -, -, -, oA, pA2⟩ := bind_params_spec hA
  obtain ⟨tb', htb', -, rM, -, -, -, oM, pM2⟩ := bind_params_spec hM
  rw [htb] at htb'
  cases htb'
  have nd := nodup tb htb
  have param : ∀ (v : ssa.ValId), v ∈ tb.params.val →
      (envOf pM)[v.val]? = (envOf pA')[v.val]? := by
    intro v hv
    obtain ⟨q, h1, rfl⟩ := List.getElem_of_mem hv
    have h2 : q < a.val.length := by omega
    rw [pM2 nd q h1 h2, pA2 nd q h1 h2]
  have read : pM.readable = pA'.readable := by rw [rM, rA, keep.1]
  have same : ∀ (v : ssa.ValId) (x : Nat), (envOf pM)[v.val]? = some x →
      (x ≠ NONE ∨ pM.readable.val[v.val]? = some true) → (envOf pA')[v.val]? = some x := by
    intro v x hv hx
    by_cases hp : v ∈ tb.params.val
    · rw [← param v hp]; exact hv
    · rw [oA v hp]; rw [oM v hp] at hv; rw [rM] at hx; exact keep.2 v x hv hx
  refine envDenote_restore h (fun v i hv ne => same v i hv (.inl ne)) (fun v hv hr => ?_)
  exact ⟨same v NONE hv (.inr hr), by rw [← read]; exact hr⟩


/-! ## The arm functions, decomposed -/

local macro "bindv " h:ident " as " x:rcasesPat " with " hx:ident : tactic =>
  `(tactic| obtain ⟨$x, $hx:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident)

local macro "bad_if " c:term " as " hc:ident " in " h:ident : tactic =>
  `(tactic| (cases $hc:ident : $c
             case true => exact absurd (iteB_t $hc:ident $h:ident) (fun e => by have e' := Result.ok_injective e; simp at e')
             replace $h:ident := iteB_f $hc:ident $h:ident))

local macro "bad_ifp " c:term " as " hc:ident " in " h:ident : tactic =>
  `(tactic| (by_cases $hc:ident : $c
             · exact absurd (iteP_t $hc:ident $h:ident) (fun e => by have e' := Result.ok_injective e; simp at e')
             replace $h:ident := iteP_f $hc:ident $h:ident))

local macro "okinj " h:ident : tactic =>
  `(tactic| (have e := Result.ok_injective $h:ident; simp only [Prod.mk.injEq] at e))

theorem ok4 {α β γ δ : Type} {a a' : α} {b b' : β} {c c' : γ} {d d' : δ}
    (h : (ok (a, b, c, d) : Result (α × β × γ × δ)) = ok (a', b', c', d')) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have e := Result.ok_injective h
  exact ⟨(Prod.mk.inj e).1, (Prod.mk.inj (Prod.mk.inj e).2).1,
    (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).1, (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).2⟩

/-- `arm_decide` moves only the decision cursor. -/
theorem arm_decide_shape {ar ar' : ssa_sym.sym.Arena} {px : BeamcCore.CertCheck.certfmt.PathExt}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {c : U32} {w w' : U64} {r : Option Bool × Bool}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_decide ar px ps c w = ok (r, ar', ps', w')) :
    ∃ n, ps' = { ps with next_dec := n } := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.arm_decide at h
  bindv h as ⟨o, ps1⟩ with hnd
  obtain ⟨n, hn⟩ := next_dec_shape hnd
  refine ⟨n, ?_⟩
  rw [← hn]
  rcases o with _ | d
  · exact (ok4 h).2.2.1.symm
  · bindv h as ⟨ar1, w1, st⟩ with hd
    rcases st with _ | st
    · exact (ok4 h).2.2.1.symm
    · cases hb : st.bad
      · replace h := iteB_f hb h
        cases hbt : st.bottom
        · replace h := iteB_f hbt h
          bindv h as b1 with _hh1
          cases b1
          · replace h := iteB_f rfl h
            bindv h as b2 with _hh2
            cases b2
            · exact (ok4 (iteB_f rfl h)).2.2.1.symm
            · exact (ok4 (iteB_t rfl h)).2.2.1.symm
          · exact (ok4 (iteB_t rfl h)).2.2.1.symm
        · exact (ok4 (iteB_t hbt h)).2.2.1.symm
      · exact (ok4 (iteB_t hb h)).2.2.1.symm

theorem opt_ne_false_bool {o : Option Bool} {x : Bool}
    (h : core.cmp.PartialEq.ne.trait_default
      (BeamcCore.CertCheck.core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqBool) o (some x) = ok false) :
    o = some x := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hbt : b = true := by cases b <;> simp_all
  subst hbt
  rcases o with _ | ⟨_ | _⟩ <;> cases x <;>
    simp_all [BeamcCore.CertCheck.core.option.Option.Insts.CoreCmpPartialEqOption,
      BeamcCore.CertCheck.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.cmp.PartialEqBool, core.cmp.impls.PartialEqBool.eq, read_discriminant, liftFun2]

/-- **An arm row that goes on** (`arm_row … = none`): a `Line` (nothing interned, nothing bound),
or a row with one destination `vi` not bound before the fork, bound to its structural node `i1`:
pure, or fallible after a decision (`arm_decide`) that its failure node is false, recorded in
source 3. -/
theorem arm_row_none {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {b k : Usize} {pre_len : U32} {pre_env : Slice U32} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_row ar f px ps b k pre_len pre_env w =
      ok (none, ar', ps', w')) :
    ∃ blk ins, f.blocks.val[b.val]? = some blk ∧ blk.instrs.val[k.val]? = some ins ∧
      (((∃ l, ins = .Line l) ∧ ar' = ar ∧ ps' = ps) ∨
       ∃ uses args ar1 s3 ar2 vi i1,
        BeamcCore.CertCheck.ssa.verify.instr_uses ins (alloc.vec.Vec.new _) = ok uses ∧
        BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (args, ar1) ∧
        ar1.overflow = false ∧
        BeamcCore.CertCheck.certcheck_mach.path_check.has_none args.deref = ok false ∧
        BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧
        ar2.overflow = false ∧ s3.defs.val = [(vi, i1)] ∧ i1 ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE ∧
        BeamcCore.CertCheck.certcheck_mach.path_check.pre_bound ps pre_env vi = ok false ∧
        (∃ q : BeamcCore.CertCheck.certcheck_mach.path_check.P, q.readable = ps.readable ∧
          BeamcCore.CertCheck.certcheck_mach.path_check.pre_bound q pre_env vi = ok false) ∧
        ((s3.kind = .Pure ∧ ar' = ar2 ∧ envOf ps' = (envOf ps).set vi.val i1.val ∧
            ps' = { ps with env := ps'.env }) ∨
         (s3.kind = .Fallible ∧ ∃ ps1 w0 w1 v,
            BeamcCore.CertCheck.certcheck_mach.path_check.arm_decide ar2 px ps s3.fails w0 =
              ok ((some false, false), ar', ps1, w1) ∧ ar'.overflow = false ∧
            alloc.vec.Vec.push ps1.decided (s3.fails, false) = ok v ∧
            envOf ps' = (envOf ps1).set vi.val i1.val ∧ ps' = { ps1 with env := ps'.env, decided := v }))) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.arm_row at h
  bindv h as sb with hsb
  obtain ⟨lt1, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  bindv h as ins with hins
  obtain ⟨lt2, hi⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hins
  bindv h as work1 with _hh3
  bindv h as b1 with hb1
  refine ⟨_, ins, List.getElem?_eq_getElem lt1, by rw [hi]; exact List.getElem?_eq_getElem lt2, ?_⟩
  clear hsb hins hi
  cases hb1v : b1
  case true =>
    replace h := iteB_t hb1v h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, -⟩ := e
    subst hb1v
    refine .inl ⟨?_, rfl, rfl⟩
    cases ins <;> first | exact ⟨_, rfl⟩ | (simp at hb1)
  replace h := iteB_f hb1v h
  refine .inr ?_
  bindv h as uses with hu
  bindv h as ⟨args, ar1⟩ with hs
  bad_if ar1.overflow as ov1 in h
  bindv h as bn with hn
  bad_if bn as hbn in h
  rw [hbn] at hn
  bindv h as ⟨s3, ar2⟩ with hq
  bad_if ar2.overflow as ov2 in h
  bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hl1 in h
  obtain ⟨⟨vi, i1⟩, hd⟩ := len_one (by rw [hl1]; decide)
  bindv h as ⟨vi', i1'⟩ with hx
  have e0 := Prod.mk.inj (idx0 hd hx)
  rw [e0.1, e0.2] at h
  bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
  refine ⟨uses, args, ar1, s3, ar2, vi, i1, hu, hs, ov1, hn, hq, ov2, hd, hne, ?_⟩
  bindv h as ⟨k1, okk⟩ with hk1
  cases hokk : okk
  case false => exact absurd (iteB_f hokk h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t hokk h
  rw [hokk] at hk1
  bindv h as b3 with hb3
  cases hkind : s3.kind <;> rw [hkind] at hk1 <;> have hk1' := Prod.mk.inj (Result.ok_injective hk1) <;>
    (try exact absurd hk1'.2 Bool.false_ne_true)
  case Pure =>
    obtain ⟨hk1a, -⟩ := hk1'
    rw [← hk1a] at hb3
    have b3f : b3 = false := by
      unfold BeamcCore.CertCheck.ssa_sym.ssa.Kind.Insts.CoreCmpPartialEqKind.eq at hb3
      have := Result.ok_injective hb3
      rw [← this]; simp [read_discriminant, BeamcCore.Opt.ssa_sym.ssa.Kind.read_discriminant]
    replace h := iteB_f b3f h
    bindv h as b4 with hb4
    bad_if b4 as hb4v in h
    rw [hb4v] at hb4
    bindv h as ⟨b5, ww⟩ with _hh4
    cases hb5 : b5
    case false => exact absurd (iteB_f hb5 h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t hb5 h
    bindv h as work2 with _hh5
    bindv h as i2 with hi2
    bindv h as ⟨x, back⟩ with hm
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, -⟩ := e
    exact ⟨hb4, ⟨ps, rfl, hb4⟩, .inl ⟨rfl, rfl, envOf_index_mut i1 hi2 hm, rfl⟩⟩
  case Fallible =>
    obtain ⟨hk1a, -⟩ := hk1'
    rw [← hk1a] at hb3
    have b3t : b3 = true := by
      unfold BeamcCore.CertCheck.ssa_sym.ssa.Kind.Insts.CoreCmpPartialEqKind.eq at hb3
      have := Result.ok_injective hb3
      rw [← this]; simp
    replace h := iteB_t b3t h
    bindv h as ⟨⟨val, closed⟩, ar3, ps1, work2⟩ with hdec
    bad_if ar3.overflow as ov3 in h
    bad_if closed as hcl in h
    rw [hcl] at hdec
    bindv h as b4 with hb4
    bad_if b4 as hb4v in h
    rw [hb4v] at hb4
    have hval : val = some false := opt_ne_false_bool hb4
    rw [hval] at hdec
    bindv h as v with hv
    bindv h as b5 with hb5
    bad_if b5 as hb5v in h
    rw [hb5v] at hb5
    bindv h as ⟨b6, ww⟩ with _hh6
    cases hb6 : b6
    case false => exact absurd (iteB_f hb6 h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t hb6 h
    bindv h as work3 with _hh7
    bindv h as i2 with hi2
    bindv h as ⟨x, back⟩ with hm
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, -⟩ := e
    obtain ⟨n, rfl⟩ := arm_decide_shape hdec
    refine ⟨?_, ⟨_, rfl, hb5⟩, .inr ⟨rfl, _, work1, work2, v, hdec, ov3, hv, ?_, rfl⟩⟩
    · first
        | exact hb5
        | (unfold BeamcCore.CertCheck.certcheck_mach.path_check.pre_bound at hb5 ⊢; exact hb5)
    · have := envOf_index_mut (ps := { ps with next_dec := n }) i1 hi2 hm
      simpa [envOf] using this


/-- **An arm terminator that goes on** (`arm_term … = Next t a`): a `Jump` (edge 0, no condition)
or a `Branch` whose condition a decision concludes (`arm_decide`), edge 0 for true, 1 for false,
the conclusion recorded in source 3. -/
theorem arm_term_next {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {b : Usize} {w w' : U64} {t : ssa.BlockId} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_term ar f px ps b w =
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep.Next t a, ar', ps', w')) :
    ∃ blk uses ops ar1 cond edges e, ∃ arm : U32, f.blocks.val[b.val]? = some blk ∧
      ((∃ d a, blk.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2) ∧
      BeamcCore.CertCheck.ssa.verify.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (ops, ar1) ∧
      ar1.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.has_none ops.deref = ok false ∧
      BeamcCore.CertCheck.ssa_sym.ssa.term_sym blk.term ops.deref =
        ok (BeamcCore.CertCheck.ssa_sym.ssa.TermSym.Goto cond edges) ∧
      edges.val[arm.val]? = some e ∧ e.1 = t ∧ a = e.2 ∧
      ((cond = BeamcCore.CertCheck.ssa_sym.sym.NONE ∧ ar' = ar1 ∧ ps' = ps) ∨
       (cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE ∧ edges.val.length = 2 ∧ ∃ ps1 v,
          BeamcCore.CertCheck.certcheck_mach.path_check.arm_decide ar1 px ps cond w =
            ok ((some (decide (arm = 0#u32)), false), ar', ps1, w') ∧ ar'.overflow = false ∧
          alloc.vec.Vec.push ps1.decided (cond, decide (arm = 0#u32)) = ok v ∧
          ps' = { ps1 with decided := v })) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.arm_term at h
  bindv h as sb with hsb
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have hb : f.blocks.val[b.val]? = some (f.blocks.val[b.val]'lt) := List.getElem?_eq_getElem lt
  generalize f.blocks.val[b.val]'lt = blk at hb h
  bindv h as ⟨tt, jb⟩ with hjb
  have hj : jb = true → ((∃ d a, blk.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2) ∧ tt = blk.term := by
    intro hjbt
    subst hjbt
    cases hterm : blk.term <;> rw [hterm] at hjb <;> simp only [Result.ok.injEq, Prod.mk.injEq] at hjb <;>
      first
        | (exfalso; exact Bool.false_ne_true hjb.2)
        | exact ⟨.inl ⟨_, _, rfl⟩, hjb.1.symm⟩
        | exact ⟨.inr ⟨_, _, _, _, _, rfl⟩, hjb.1.symm⟩
  cases hjbv : jb
  case false => exact absurd (iteB_f hjbv h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t hjbv h
  obtain ⟨hjt, rfl⟩ := hj hjbv
  bindv h as uses with hu
  bindv h as ⟨ops, ar1⟩ with hs
  bad_if ar1.overflow as ov1 in h
  bindv h as bn with hn
  bad_if bn as hbn in h
  rw [hbn] at hn
  bindv h as ts with hts
  cases ts with
  | Goto cond edges =>
    dsimp only at h
    by_cases hc : cond = BeamcCore.CertCheck.ssa_sym.sym.NONE
    · replace h := iteP_t hc h
      bad_if (alloc.vec.Vec.len edges != 1#usize) as hl in h
      bindv h as ⟨bi, v⟩ with hx
      bindv h as v1 with hv1
      rw [clone_u32] at hv1
      have hvv := Result.ok_injective hv1
      have e := Result.ok_injective h; simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep.Next.injEq] at e
      obtain ⟨⟨hbi, hva⟩, har, hps, -⟩ := e
      obtain ⟨lt0, ex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
      refine ⟨blk, uses, ops, ar1, cond, edges, (bi, v), 0#u32, hb, hjt, hu, hs, ov1, hn, hts,
        ?_, hbi, by rw [← hva, ← hvv], .inl ⟨hc, har.symm, hps.symm⟩⟩
      rw [ex]; exact List.getElem?_eq_getElem lt0
    · replace h := iteP_f hc h
      bad_if (alloc.vec.Vec.len edges != 2#usize) as hl in h
      have hl2 : edges.val.length = 2 := by
        have : ¬ (alloc.vec.Vec.len edges != 2#usize) = true := by rw [hl]; decide
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this
        have := congrArg (·.val) this
        simpa [alloc.vec.Vec.len] using this
      bindv h as ⟨⟨val, closed⟩, ar2, ps1, work1⟩ with hdec
      bad_if ar2.overflow as ov2 in h
      bad_if closed as hcl in h
      rw [hcl] at hdec
      rcases val with _ | bv
      · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
      dsimp only at h
      cases bv
      · replace h := iteB_f rfl h
        bindv h as v with hv
        bindv h as ⟨bi, v1⟩ with hx
        bindv h as v2 with hv2
        rw [clone_u32] at hv2
        have hvv := Result.ok_injective hv2
        have e := Result.ok_injective h; simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep.Next.injEq] at e
        obtain ⟨⟨hbi, hva⟩, har, hps, hw⟩ := e
        subst har hw
        obtain ⟨lt0, ex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
        refine ⟨blk, uses, ops, ar1, cond, edges, (bi, v1), 1#u32, hb, hjt, hu, hs, ov1, hn, hts,
          ?_, hbi, by rw [← hva, ← hvv], .inr ⟨hc, hl2, ps1, v, hdec, ov2, hv, hps.symm⟩⟩
        rw [ex]; exact List.getElem?_eq_getElem lt0
      · replace h := iteB_t rfl h
        bindv h as v with hv
        bindv h as ⟨bi, v1⟩ with hx
        bindv h as v2 with hv2
        rw [clone_u32] at hv2
        have hvv := Result.ok_injective hv2
        have e := Result.ok_injective h; simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep.Next.injEq] at e
        obtain ⟨⟨hbi, hva⟩, har, hps, hw⟩ := e
        subst har hw
        obtain ⟨lt0, ex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
        refine ⟨blk, uses, ops, ar1, cond, edges, (bi, v1), 0#u32, hb, hjt, hu, hs, ov1, hn, hts,
          ?_, hbi, by rw [← hva, ← hvv], .inr ⟨hc, hl2, ps1, v, hdec, ov2, hv, hps.symm⟩⟩
        rw [ex]; exact List.getElem?_eq_getElem lt0
  | _ => exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')


/-- `pre_bound … = false`: the value is in range, unbound before the fork and not readable. -/
theorem pre_bound_false {q : BeamcCore.CertCheck.certcheck_mach.path_check.P} {pre_env : Slice U32} {v : U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.pre_bound q pre_env v = ok false) :
    ∃ (h1 : v.val < pre_env.val.length) (h2 : v.val < q.readable.val.length),
      pre_env.val[v.val] = BeamcCore.CertCheck.ssa_sym.sym.NONE ∧ q.readable.val[v.val] = false := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.pre_bound at h
  bindv h as u with hu
  have uv := cast_usize_val hu
  dsimp only at h
  by_cases c1 : u ≥ Slice.len pre_env
  · rw [if_pos c1] at h; cases Result.ok_injective h
  rw [if_neg c1] at h
  by_cases c2 : u ≥ alloc.vec.Vec.len q.readable
  · rw [if_pos c2] at h; cases Result.ok_injective h
  rw [if_neg c2] at h
  have l1 : v.val < pre_env.val.length := by
    rw [← uv]; simp only [ge_iff_le, not_le] at c1; scalar_tac
  have l2 : v.val < q.readable.val.length := by
    rw [← uv]; simp only [ge_iff_le, not_le] at c2; scalar_tac
  bindv h as x with hx
  obtain ⟨hlt, hxe⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
  refine ⟨l1, l2, ?_⟩
  split at h
  · cases Result.ok_injective h
  rename_i hne
  obtain ⟨hlt2, e⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
  refine ⟨?_, ?_⟩
  · have : pre_env.val[u.val]'hlt = BeamcCore.CertCheck.ssa_sym.sym.NONE := by rw [← hxe]; exact hne
    simpa [uv] using this
  · have : q.readable.val[u.val]'hlt2 = false := e.symm
    simpa [uv] using this

/-- **`arm_bind`** (an arm binding block `t`'s parameters to `a`): like `bind_params`, and every
parameter passed the "not bound before the fork" check. -/
theorem arm_bind_spec {ar : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {pre_env : Slice U32} {pre_len t : U32}
    {a : Slice U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_bind ar f ps pre_env pre_len t a = ok (true, ps')) :
    ∃ tblk, f.blocks.val[t.val]? = some tblk ∧ tblk.params.val.length = a.val.length ∧
      ps' = { ps with env := ps'.env } ∧ (envOf ps').length = (envOf ps).length ∧
      (∀ w : ssa.ValId, w ∉ tblk.params.val → (envOf ps')[w.val]? = (envOf ps)[w.val]?) ∧
      (tblk.params.val.Nodup → ∀ q (h1 : q < tblk.params.val.length) (h2 : q < a.val.length),
        (envOf ps')[(tblk.params.val[q]'h1).val]? = some (a.val[q]'h2).val) ∧
      (∀ w ∈ tblk.params.val, ∃ q : BeamcCore.CertCheck.certcheck_mach.path_check.P,
        q.readable = ps.readable ∧ BeamcCore.CertCheck.certcheck_mach.path_check.pre_bound q pre_env w = ok false) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.arm_bind at h
  bindv h as i with hi
  have iv := cast_usize_val hi
  bindv h as sb with hsb
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  set prm := (f.blocks.val[i.val]'lt).params with hprm
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.arm_bind_loop at h
  have key := BeamcProofs.Opt.Escape.loop_success _
    (fun (st : BeamcCore.CertCheck.certcheck_mach.path_check.P × Bool × Usize × U64) => st.2.1 = true →
      prm.val.length = a.val.length ∧ st.2.2.1.val ≤ prm.val.length ∧
      st.1 = { ps with env := st.1.env } ∧ (envOf st.1).length = (envOf ps).length ∧
      (∀ w : ssa.ValId, w ∉ prm.val.take st.2.2.1.val → (envOf st.1)[w.val]? = (envOf ps)[w.val]?) ∧
      (prm.val.Nodup → ∀ q (h1 : q < prm.val.length) (h2 : q < a.val.length), q < st.2.2.1.val →
        (envOf st.1)[(prm.val[q]'h1).val]? = some (a.val[q]'h2).val) ∧
      (∀ q (h1 : q < prm.val.length), q < st.2.2.1.val → ∃ qq : BeamcCore.CertCheck.certcheck_mach.path_check.P,
        qq.readable = ps.readable ∧ BeamcCore.CertCheck.certcheck_mach.path_check.pre_bound qq pre_env (prm.val[q]'h1) = ok false))
    (fun (r : Bool × BeamcCore.CertCheck.certcheck_mach.path_check.P) => r.1 = true →
      prm.val.length = a.val.length ∧
      r.2 = { ps with env := r.2.env } ∧ (envOf r.2).length = (envOf ps).length ∧
      (∀ w : ssa.ValId, w ∉ prm.val → (envOf r.2)[w.val]? = (envOf ps)[w.val]?) ∧
      (prm.val.Nodup → ∀ q (h1 : q < prm.val.length) (h2 : q < a.val.length),
        (envOf r.2)[(prm.val[q]'h1).val]? = some (a.val[q]'h2).val) ∧
      (∀ w ∈ prm.val, ∃ qq : BeamcCore.CertCheck.certcheck_mach.path_check.P,
        qq.readable = ps.readable ∧ BeamcCore.CertCheck.certcheck_mach.path_check.pre_bound qq pre_env w = ok false))
    ?_ ?_ (ps, _, 0#usize, 0#u64) (true, ps')
    (fun hok => ⟨by
        have h' : alloc.vec.Vec.len prm = Slice.len a := by simpa using hok
        have := congrArg (·.val) h'
        simpa [alloc.vec.Vec.len, Slice.len] using this, by simp, rfl, rfl,
      fun w _ => rfl, fun _ q _ _ hq => absurd hq (by simp), fun q _ hq => absurd hq (by simp)⟩) h
  · obtain ⟨hlen, e1, e2, e3, e4, e5⟩ := key rfl
    refine ⟨_, by rw [← iv]; exact List.getElem?_eq_getElem lt, hlen, e1, e2, e3, e4, e5⟩
  · rintro ⟨p1, ok1, q1, w1⟩ ⟨p2, ok2, q2, w2⟩ inv step
    dsimp only at inv ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.arm_bind_loop.body at step
    cases hok : ok1
    case false =>
      rw [hok] at step; simp at step
    rw [hok] at step
    replace step := iteB_t rfl step
    obtain ⟨hlen, hle, r0, r4, r5, r6, r7⟩ := inv hok
    by_cases hq : q1 < alloc.vec.Vec.len prm
    · replace step := iteP_t hq step
      bindv step as vi with hvi
      obtain ⟨hvl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
      bindv step as bb with hbb
      bindv step as ⟨ps1, okk, w3⟩ with hm1
      bindv step as q3 with hq3
      have e3 := BeamcProofs.Ssa.add1_ok _ _ hq3
      have st := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at st
      obtain ⟨rfl, rfl, rfl, rfl⟩ := st
      intro hok2
      cases hbv : bb
      · rw [hbv] at hm1
        replace hm1 := iteB_f rfl hm1
        bindv hm1 as x with hx
        obtain ⟨hxl, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
        bindv hm1 as ⟨b1, w4⟩ with _hh8
        bindv hm1 as ⟨pp, b2⟩ with hpp
        have e := Result.ok_injective hm1
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        cases hb1 : b1
        · rw [hb1] at hpp
          have := Result.ok_injective (iteB_f rfl hpp)
          simp only [Prod.mk.injEq] at this
          rw [← this.2] at hok2; cases hok2
        rw [hb1] at hpp
        replace hpp := iteB_t rfl hpp
        bindv hpp as i2 with hi2
        bindv hpp as ⟨z, back⟩ with hm
        have e := Result.ok_injective hpp
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -⟩ := e
        have eu := envOf_index_mut (a.val[q1.val]'hxl) hi2 hm
        have i2v := cast_usize_val hi2
        have mlt : i2.val < (envOf p1).length := by
          rw [alloc.vec.Vec.index_mut_slice_index] at hm
          unfold alloc.vec.Vec.index_mut_usize at hm
          obtain ⟨y, hy, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
          obtain ⟨hlt, -⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ (by rw [alloc.vec.Vec.index_slice_index]; exact hy)
          simpa [envOf] using hlt
        refine ⟨hlen, by omega, ?_, by rw [eu]; simp [r4], fun w hw => ?_, fun nd q h1 h2 hq' => ?_,
          fun q h1 hq' => ?_⟩
        · rw [r0]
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
        · by_cases hqq : q = q1.val
          · subst hqq
            refine ⟨p1, ?_, hbb.trans (by rw [hbv])⟩
            rw [r0]
          · exact r7 q h1 (by omega)
      · rw [hbv] at hm1
        have e := Result.ok_injective (iteB_t rfl hm1)
        simp only [Prod.mk.injEq] at e
        rw [← e.2.1] at hok2; cases hok2
    · replace step := iteP_f hq step
      cases Result.ok_injective step
  · rintro ⟨p1, ok1, q1, w1⟩ r inv step
    dsimp only at inv ⊢
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.arm_bind_loop.body at step
    cases hok : ok1
    case false =>
      rw [hok] at step
      have := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at this
      subst this
      intro e; cases e
    rw [hok] at step
    replace step := iteB_t rfl step
    obtain ⟨hlen, hle, r0, r4, r5, r6, r7⟩ := inv hok
    by_cases hq : q1 < alloc.vec.Vec.len prm
    · replace step := iteP_t hq step
      bindv step as vi with _hh9
      bindv step as bb with _hh10
      bindv step as ⟨ps1, okk, w3⟩ with _hh11
      bindv step as q3 with _hh12
      cases Result.ok_injective step
    · replace step := iteP_f hq step
      have := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at this
      subst this
      intro _
      have hge : prm.val.length ≤ q1.val := by simpa [alloc.vec.Vec.len] using hq
      have tk : prm.val.take q1.val = prm.val := List.take_of_length_le hge
      refine ⟨hlen, r0, r4, fun w hw => r5 w (by rw [tk]; exact hw),
        fun nd q h1 h2 => r6 nd q h1 h2 (by omega), fun w hw => ?_⟩
      obtain ⟨q, h1, rfl⟩ := List.getElem_of_mem hw
      exact r7 q h1 (by omega)


/-! ## The arm walk, step by step -/

/-- **What a decision inside an arm says** (B3's `derive_sound`, in the form `arm_decide` uses it):
the arena only grows, and under the run invariant `Inv` a derived `⊥` is impossible and a derived
value of the condition is its value. -/
def ArmDecideSound (E : Env)
    (Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop) : Prop :=
  ∀ (ar : ssa_sym.sym.Arena) px ps (c : U32) w (v : Option Bool) (cl : Bool) ar' ps' w',
    BeamcCore.CertCheck.certcheck_mach.path_check.arm_decide ar px ps c w = ok ((v, cl), ar', ps', w') →
    ar'.overflow = false → (absArena ar').length < NONE →
    absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧
    (Inv ar ps → (cl = true → False) ∧ ∀ bv, v = some bv →
      ((denoteFails (absArena ar') E c.val).isSome ∨ (denote (absArena ar') E c.val).isSome) →
      denoteFails (absArena ar') E c.val = some bv ∨ denote (absArena ar') E c.val = some (.bool bv))

/-- **The fact a step pushes onto `decided` is true** (strong form): if `ps'`'s decided facts are
`ps`'s plus one `(c, bv)`, then `c` denotes `bv` (as a `Fails` node or as a Boolean value) in `ar'`.
What a step that pushes nothing satisfies vacuously; a step pushing more than one fact is not
constrained by it (arm rows and terminators push at most one). -/
def PushTrue (E : Env) (ar' : ssa_sym.sym.Arena)
    (ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  ∀ (c : U32) (bv : Bool), ps'.decided.val = ps.decided.val ++ [(c, bv)] →
    denoteFails (absArena ar') E c.val = some bv ∨ denote (absArena ar') E c.val = some (.bool bv)

theorem pushTrue_same {E : Env} {ar' : ssa_sym.sym.Arena}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} (h : ps'.decided = ps.decided) :
    PushTrue E ar' ps ps' := by
  intro c bv e
  rw [h] at e
  have := congrArg List.length e
  simp at this

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **One arm row that goes on** (`arm_row … = none`): one resumed src step (a `Line` marker, a
pure row, or a fallible row whose decision says it does not fail), `EnvDenote` one row on. -/
theorem arm_row_step (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b k : Usize} {pre_len : U32} {pre_env : Slice U32}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {E : Env} {s : State World}
    (rows : RowsAt names code m f base entry link b.val)
    (row : BeamcCore.CertCheck.certcheck_mach.path_check.arm_row ar f px ps b k pre_len pre_env w = ok (none, ar', ps', w'))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + k.val)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, k.val))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (noCaught : ∀ blk ins, f.blocks.val[b.val]? = some blk → ins ∈ blk.instrs.val →
      NoCaughtEdge f base ins)
    (uniq : UniqueDefs f)
    (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f) (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k.val))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) (dsafe : DstSafe f)
    {Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (dec : ArmDecideSound E Inv) (inv : ∀ a, absArena ar <+: absArena a → Inv a ps) :
    ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      eraseRuntimeEvents tr = [] ∧ s'.currentModule = m ∧
      s'.frame.point.pc = blockPc f base b.val + (k.val + 1) ∧
      EnvDenote (absArena ar') E f entry ps' s'.frame.regs (b.val, k.val + 1) ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k.val + 1) ∧ PushTrue E ar' ps ps' := by
  obtain ⟨blk, ins, hb, hk, ⟨⟨l, rfl⟩, rfl, rfl⟩ | ⟨uses, args, ar1, s3, ar2, vi, i1, hu, hs, nov1, hn,
    hq, nov2, hd, hne, -, -, eff⟩⟩ := arm_row_none row
  · -- a `Line` marker
    have reach' := preach_row hb (List.getElem?_eq_some_iff.mp hk).1 reach
    obtain ⟨blk', rws, hb', hbe, hcode⟩ := rows
    rw [hb] at hb'
    cases hb'
    obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
    obtain ⟨rw', hrw, lowered⟩ := fwd k.val _ hk
    have hat := hcode k.val rw' hrw
    have hstep : FullSsa.step runtime code s = exec runtime code s rw' :=
      step_at (by rw [at_.1, at_.2]; exact hat)
    obtain ⟨tr, s', ex, er, regs, pc, md⟩ := marker_rows runtime code s (.inl ⟨l, rfl⟩) lowered
    refine ⟨s', tr, by rw [BeamcProofs.Top.resumeStep_next (by rw [hstep]; exact ex)], er,
      by rw [md, at_.1], by rw [pc, at_.2]; omega, ?_, wf, reach', pushTrue_same rfl⟩
    rw [regs]
    exact envDenote_skip env (List.prefix_refl _) hb hk rfl rfl rfl
  · have eff' : RowEff E s3 ar2 ar' ps ps' := by
      rcases eff with ⟨hkd, rfl, henv, hps⟩ | ⟨hkd, ps1, w0, w1, v, hdec, ov3, hv, henv, hps⟩
      · exact .inr (.inl ⟨hkd, rfl, vi, i1, hd, fun e => hne (UScalar.eq_of_val_eq (by rw [e, none_val])),
          henv, by rw [hps]⟩)
      · obtain ⟨n, rfl⟩ := arm_decide_shape hdec
        obtain ⟨p, wup, dd⟩ := dec _ _ _ _ _ _ _ _ _ _ hdec ov3 (by omega)
        have bound2 : (absArena ar2).length < NONE := by have := p.length_le; omega
        have rel := instr_sym_realizes hq nov2 bound2
        have bound1 : (absArena ar1).length < NONE := by have := rel.1.length_le; omega
        have pre01 : absArena ar <+: absArena ar1 := by
          unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hs
          exact syms_loop_prefix ar ar _ _ _ _ (fun _ _ => List.prefix_refl _) hs nov1 bound1
        refine .inr (.inr ⟨hkd, p, wup, fun hsome => ?_, vi, i1, hd, ?_, by rw [hps]⟩)
        · rcases (dd (inv ar2 (pre01.trans rel.1))).2 false rfl (.inl hsome) with h | h
          · exact h
          · exfalso
            obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
            rw [denote_none_of_fails hx] at h
            cases h
        · rw [henv]; first | rfl | simp [envOf]
    obtain ⟨s', tr, h1, h2, h3, h4, h5, h6, h7, hft⟩ := row_step_core runtime code names rows hb hk hu hs nov1 hn hq nov2 eff' at_ env wf nov bound
      literals hnames noCaught uniq pscope reach safe dsafe
    refine ⟨s', tr, h1, h2, h3, h4, h5, h6, h7, ?_⟩
    rcases eff with ⟨-, -, -, hps⟩ | ⟨hkd, ps1, w0, w1, v, hdec, -, hv, -, hps⟩
    · exact pushTrue_same (by rw [hps])
    · obtain ⟨n, rfl⟩ := arm_decide_shape hdec
      intro c bv e
      have hvv : v.val = ps.decided.val ++ [(s3.fails, false)] := BeamcProofs.Ssa.push_ok _ _ _ hv
      rw [hps] at e
      simp only at e
      rw [hvv] at e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.singleton_inj.mp (List.append_cancel_left e)).symm
      exact .inl (hft hkd)


/-! ## The arm walk over a block, decomposed -/

section ArmLoops
open Lean.Order Aeneas.Data.Coinductive ControlFlow
unseal Result in
/-- Loop executions that succeed, related to their start state (the relation is built from the end,
so a bound known of the final state reaches every earlier one). -/
theorem loop_rel {α β : Type} (body : α → Result (ControlFlow α β)) (R : α → β → Prop)
    (hcont : ∀ x x' y, body x = ok (cont x') → R x' y → R x y)
    (hdone : ∀ x y, body x = ok (done y) → R x y) :
    ∀ x y, loop body x = ok y → R x y := by
  refine loop.fixpoint_induct body (fun run => ∀ x y, run x = ok y → R x y) ?_ ?_
  · refine admissible_pi_apply (fun x (r : Result β) => ∀ y, r = ok y → R x y) ?_
    intro x c hc hgood y hret
    have hmem := ITree.csup_ret_mem (E := RustEffect) (R := β) (c := c) (value := y) hc hret
    exact hgood _ hmem y rfl
  · intro run ih x y hr
    rw [BeamcProofs.Ssa.bind_eq_ok] at hr
    obtain ⟨step, hstep, hr⟩ := hr
    cases step with
    | cont x' => exact hcont x x' y hstep (ih x' y hr)
    | done z =>
      simp at hr
      subst y
      exact hdone x z hstep
end ArmLoops

/-- Rows `k … m-1` of block `b` inside an arm each go on (`arm_row … = none`). -/
inductive ArmRows (f : ssa.SsaFunction) (px : BeamcCore.CertCheck.certfmt.PathExt) (b : Usize)
    (pre_len : U32) (pre_env : Slice U32) :
    Nat → ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 → Nat →
      ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 → Prop
  | refl (k : Nat) (st) : ArmRows f px b pre_len pre_env k st k st
  | step {k m : Nat} {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
      {w w' : U64} {st} (kk : Usize) (hk : kk.val = k)
      (row : BeamcCore.CertCheck.certcheck_mach.path_check.arm_row ar f px ps b kk pre_len pre_env w =
        ok (none, ar', ps', w'))
      (rest : ArmRows f px b pre_len pre_env (k + 1) (ar', ps', w') m st) :
      ArmRows f px b pre_len pre_env k (ar, ps, w) m st

theorem isnone_none {α : Type} : core.option.Option.is_none (none : Option α) = true := rfl
theorem isnone_some {α : Type} (r : α) : core.option.Option.is_none (some r) = false := rfl

/-- **`arm_block`**: rows `0 … k-1` go on, then either the terminator (`k` = all rows) gives the
result, or row `k` does. -/
theorem arm_block_spec {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {b : Usize} {pre_len : U32} {pre_env : Slice U32} {w w' : U64}
    {r : BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_block ar f px ps b pre_len pre_env w =
      ok (r, ar', ps', w')) :
    ∃ blk, f.blocks.val[b.val]? = some blk ∧ ∃ k st, ArmRows f px b pre_len pre_env 0 (ar, ps, w) k st ∧
      ((k = blk.instrs.val.length ∧
          BeamcCore.CertCheck.certcheck_mach.path_check.arm_term st.1 f px st.2.1 b st.2.2 = ok (r, ar', ps', w')) ∨
       ∃ kk : Usize, kk.val = k ∧
          BeamcCore.CertCheck.certcheck_mach.path_check.arm_row st.1 f px st.2.1 b kk pre_len pre_env st.2.2 =
            ok (some r, ar', ps', w')) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.arm_block at h
  bindv h as sb with hsb
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  refine ⟨_, List.getElem?_eq_getElem lt, ?_⟩
  dsimp only at h
  bindv h as ⟨ar1, ps1, w1, res⟩ with hl
  set n := alloc.vec.Vec.len (f.blocks.val[b.val]'lt).instrs with hn
  have nv : n.val = (f.blocks.val[b.val]'lt).instrs.val.length := by simp [hn, alloc.vec.Vec.len]
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.arm_block_loop at hl
  have key := loop_rel _
    (fun (x : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 × Usize ×
        Option BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep)
      (y : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 ×
        Option BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep) =>
      (x.2.2.2.2 = none → x.2.2.2.1.val ≤ n.val →
        ∃ k st, ArmRows f px b pre_len pre_env x.2.2.2.1.val (x.1, x.2.1, x.2.2.1) k st ∧
          ((y.2.2.2 = none ∧ k = n.val ∧ (y.1, y.2.1, y.2.2.1) = st) ∨
           ∃ r kk, y.2.2.2 = some r ∧ kk.val = k ∧
             BeamcCore.CertCheck.certcheck_mach.path_check.arm_row st.1 f px st.2.1 b kk pre_len pre_env st.2.2 =
               ok (some r, y.1, y.2.1, y.2.2.1))) ∧
      (∀ r, x.2.2.2.2 = some r → y = (x.1, x.2.1, x.2.2.1, some r)))
    ?_ ?_ _ _ hl
  · obtain ⟨k, st, rows, fin⟩ := key.1 rfl (by simp)
    refine ⟨k, st, rows, ?_⟩
    rcases fin with ⟨hres, hk, hst⟩ | ⟨r', kk, hres, hkk, hrow⟩
    · simp only at hres hst
      subst hres; subst hst
      exact .inl ⟨by rw [hk, nv], h⟩
    · simp only at hres
      subst hres
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact .inr ⟨kk, hkk, hrow⟩
  · rintro ⟨xa, xp, xw, xk, xr⟩ x' y hb hR
    dsimp only at hb
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.arm_block_loop.body at hb
    by_cases hlt : xk < n
    · rw [if_pos hlt] at hb
      cases xr with
      | some r0 =>
        exact absurd (Result.ok_injective (iteB_f (isnone_some r0) hb)) (by simp)
      | none =>
        replace hb := iteB_t isnone_none hb
        bindv hb as ⟨res1, ar2, ps2, w2⟩ with hrow
        bindv hb as k1 with hk1
        have e := Result.ok_injective hb; simp only [ControlFlow.cont.injEq] at e; subst e
        have k1v : k1.val = xk.val + 1 := BeamcProofs.Ssa.add1_ok xk k1 hk1
        refine ⟨fun _ _ => ?_, fun r h => by cases h⟩
        cases res1 with
        | none =>
          obtain ⟨k, st, rows, fin⟩ := hR.1 rfl (by simp only; rw [k1v]; scalar_tac)
          simp only at rows
          rw [k1v] at rows
          exact ⟨k, st, .step xk rfl hrow rows, fin⟩
        | some r1 =>
          have hy := hR.2 r1 rfl
          subst hy
          exact ⟨xk.val, _, .refl _ _, .inr ⟨r1, xk, rfl, rfl, hrow⟩⟩
    · rw [if_neg hlt] at hb
      exact absurd (Result.ok_injective hb) (by simp)
  · rintro ⟨xa, xp, xw, xk, xr⟩ y hb
    dsimp only at hb
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.arm_block_loop.body at hb
    have hy : y = (xa, xp, xw, xr) := by
      by_cases hlt : xk < n
      · rw [if_pos hlt] at hb
        cases xr with
        | none =>
          replace hb := iteB_t isnone_none hb
          bindv hb as ⟨res1, ar2, ps2, w2⟩ with hrow
          bindv hb as k1 with hk1
          exact absurd (Result.ok_injective hb) (by simp)
        | some r0 =>
          replace hb := iteB_f (isnone_some r0) hb
          exact (ControlFlow.done.inj (Result.ok_injective hb)).symm
      · rw [if_neg hlt] at hb
        exact (ControlFlow.done.inj (Result.ok_injective hb)).symm
    subst hy
    constructor
    · intro hr hle
      simp only at hr hle
      subst hr
      refine ⟨xk.val, _, .refl _ _, .inl ⟨rfl, ?_, rfl⟩⟩
      by_cases hlt : xk < n
      · rw [if_pos hlt] at hb
        replace hb := iteB_t isnone_none hb
        bindv hb as ⟨res1, ar2, ps2, w2⟩ with hrow
        bindv hb as k1 with hk1
        exact absurd (Result.ok_injective hb) (by simp)
      · have : ¬ xk.val < n.val := fun h => hlt h
        omega
    · intro r hr
      simp only at hr
      subst hr
      rfl


/-! ## An arm's rows, walked -/

theorem arm_row_nov {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {b k : Usize} {pre_len : U32} {pre_env : Slice U32} {w w' : U64}
    (row : BeamcCore.CertCheck.certcheck_mach.path_check.arm_row ar f px ps b k pre_len pre_env w = ok (none, ar', ps', w'))
    (nov0 : ar.overflow = false) : ar'.overflow = false := by
  obtain ⟨blk, ins, hb, hk, ⟨-, rfl, -⟩ | ⟨uses, args, ar1, s3, ar2, vi, i1, hu, hs, nov1, hn,
    hq, nov2, hd, hne, -, -, ⟨-, rfl, -, -⟩ | ⟨-, ps1, w0, w1, v, hdec, ov3, -⟩⟩⟩ := arm_row_none row
  · exact nov0
  · exact nov2
  · exact ov3

theorem arm_row_prefix {E : Env} {Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop} (dec : ArmDecideSound E Inv)
    {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {b k : Usize} {pre_len : U32} {pre_env : Slice U32} {w w' : U64}
    (row : BeamcCore.CertCheck.certcheck_mach.path_check.arm_row ar f px ps b k pre_len pre_env w = ok (none, ar', ps', w'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE) :
    absArena ar <+: absArena ar' := by
  obtain ⟨blk, ins, hb, hk, ⟨-, rfl, -⟩ | ⟨uses, args, ar1, s3, ar2, vi, i1, hu, hs, nov1, hn,
    hq, nov2, hd, hne, -, -, eff⟩⟩ := arm_row_none row
  · exact List.prefix_refl _
  · have pre2 : absArena ar2 <+: absArena ar' := by
      rcases eff with ⟨-, rfl, -, -⟩ | ⟨-, ps1, w0, w1, v, hdec, ov3, -⟩
      · exact List.prefix_refl _
      · exact (dec _ _ _ _ _ _ _ _ _ _ hdec ov3 bound).1
    have bound2 : (absArena ar2).length < NONE := by have := pre2.length_le; omega
    have rel := instr_sym_realizes hq nov2 bound2
    have bound1 : (absArena ar1).length < NONE := by have := rel.1.length_le; omega
    have pre01 : absArena ar <+: absArena ar1 := by
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hs
      exact syms_loop_prefix ar ar _ _ _ _ (fun _ _ => List.prefix_refl _) hs nov1 bound1
    exact pre01.trans (rel.1.trans pre2)

theorem arm_rows_prefix {E : Env} {Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop} (dec : ArmDecideSound E Inv)
    {f : ssa.SsaFunction} {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize} {pre_len : U32}
    {pre_env : Slice U32} :
    ∀ {k st k' st'}, ArmRows f px b pre_len pre_env k st k' st' → st.1.overflow = false →
      (absArena st'.1).length < NONE → absArena st.1 <+: absArena st'.1 ∧ st'.1.overflow = false := by
  intro k st k' st' run
  induction run with
  | refl k st => intro nov _; exact ⟨List.prefix_refl _, nov⟩
  | @step k k2 ar1 ar2 ps1 ps2 w1 w2 st kk hk row rest ih =>
    intro nov bound
    have nov2 := arm_row_nov row nov
    obtain ⟨p2, novf⟩ := ih nov2 bound
    have b2 : (absArena ar2).length < NONE := by have := p2.length_le; simp only at this; omega
    exact ⟨(arm_row_prefix dec row nov2 b2).trans p2, novf⟩

/-- **The run invariant goes on over an arm row** (named: B3's `Ok` step for the row, and the
decided facts, the pushed one from the row's own decision). -/
def ArmInvRow (E : Env) (f : ssa.SsaFunction) (px : BeamcCore.CertCheck.certfmt.PathExt) (pre_len : U32)
    (pre_env : Slice U32) (Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop) : Prop :=
  ∀ ar ps b k w ar' ps' w',
    BeamcCore.CertCheck.certcheck_mach.path_check.arm_row ar f px ps b k pre_len pre_env w = ok (none, ar', ps', w') →
    ar'.overflow = false → (absArena ar').length < NONE → PushTrue E ar' ps ps' →
    (∀ a, absArena ar <+: absArena a → Inv a ps) → ∀ a, absArena ar' <+: absArena a → Inv a ps'

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **An arm's rows**: rows `k … k'-1` that go on are resumed src steps, `EnvDenote` carried. -/
theorem arm_rows_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize} {pre_len : U32} {pre_env : Slice U32}
    {k k' : Nat} {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {E : Env} {s : State World}
    (rows : RowsAt names code m f base entry link b.val)
    (run : ArmRows f px b pre_len pre_env k (ar, ps, w) k' (ar', ps', w'))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + k)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, k))
    (wf : (absArena ar).WF) (nov0 : ar.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (noCaught : ∀ blk ins, f.blocks.val[b.val]? = some blk → ins ∈ blk.instrs.val →
      NoCaughtEdge f base ins)
    (uniq : UniqueDefs f)
    (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f) (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) (dsafe : DstSafe f)
    {Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (dec : ArmDecideSound E Inv) (invRow : ArmInvRow E f px pre_len pre_env Inv)
    (inv : ∀ a, absArena ar <+: absArena a → Inv a ps) :
    ∃ s' tr, ResSteps runtime code s tr s' ∧ eraseRuntimeEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base b.val + k' ∧
      EnvDenote (absArena ar') E f entry ps' s'.frame.regs (b.val, k') ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k') ∧ ar'.overflow = false ∧
      absArena ar <+: absArena ar' ∧ (∀ a, absArena ar' <+: absArena a → Inv a ps') := by
  suffices H : ∀ {k st k' st'}, ArmRows f px b pre_len pre_env k st k' st' → ∀ s : State World,
      s.currentModule = m → s.frame.point.pc = blockPc f base b.val + k →
      EnvDenote (absArena st.1) E f entry st.2.1 s.frame.regs (b.val, k) → (absArena st.1).WF →
      BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s → st.1.overflow = false →
      (∀ a, absArena st.1 <+: absArena a → Inv a st.2.1) →
      BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k) →
      (absArena st'.1).length + 4 < NONE →
      ∃ s' tr, ResSteps runtime code s tr s' ∧ eraseRuntimeEvents tr = [] ∧
        s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base b.val + k' ∧
        EnvDenote (absArena st'.1) E f entry st'.2.1 s'.frame.regs (b.val, k') ∧ (absArena st'.1).WF ∧
        BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k') ∧ st'.1.overflow = false ∧
        absArena st.1 <+: absArena st'.1 ∧ (∀ a, absArena st'.1 <+: absArena a → Inv a st'.2.1) from
    H run s at_.1 at_.2 env wf safe nov0 inv reach bound
  intro k st k' st' run
  induction run with
  | refl k st =>
    intro s md pc env wf _ nov inv rc _
    exact ⟨s, [], .refl s, rfl, md, pc, env, wf, rc, nov, List.prefix_refl _, inv⟩
  | @step k k2 ar1 ar2 ps1 ps2 w1 w2 st kk hk row rest ih =>
    intro s md pc env wf safe nov inv rc bound
    have nov2 := arm_row_nov row nov
    obtain ⟨p2, -⟩ := arm_rows_prefix dec rest nov2 (by omega)
    have bmid : (absArena ar2).length + 4 < NONE := by
      have := p2.length_le; simp only at this; omega
    subst hk
    obtain ⟨s1, tr1, hstep, er1, md1, pc1, env1, wf1, rc1, pt1⟩ :=
      arm_row_step runtime code names rows row ⟨md, pc⟩ env wf nov2 bmid literals hnames
        noCaught uniq pscope rc safe dsafe dec inv
    have inv1 := invRow _ _ _ _ _ _ _ _ row nov2 (by omega) pt1 inv
    have p1 := arm_row_prefix dec row nov2 (by omega)
    obtain ⟨s2, tr2, steps, er2, md2, pc2, env2, wf2, rc2, nov3, p3, inv3⟩ :=
      ih s1 md1 (by rw [pc1]) env1 wf1 (safeFrom_next safe hstep) nov2 inv1 rc1 bound
    exact ⟨s2, tr1 ++ tr2, .step hstep steps, by
      rw [BeamcProofs.Opt.FullPassSound.eraseRuntimeEvents_append, er1, er2]; rfl, md2, pc2, env2, wf2, rc2,
      nov3, p1.trans p3, inv3⟩


/-! ## An arm's edges -/

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **An arm's terminator, then the binding into its target** (`arm_term … = Next t a`, then
`arm_bind` at the next block): one resumed src step to row 0 of `t`. -/
theorem arm_edge_step (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64} {t : U32}
    {a : alloc.vec.Vec U32} {E : Env} {s : State World} {blk : ssa.SsaBlock}
    (rows : RowsAt names code m f base entry link b.val) (hb : f.blocks.val[b.val]? = some blk)
    (term : BeamcCore.CertCheck.certcheck_mach.path_check.arm_term ar f px ps b w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep.Next t a, ar', ps', w'))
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
    (struct : BeamcProofs.Ssa.StructOK f) (dsafe : DstSafe f)
    {Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (dec : ArmDecideSound E Inv) (inv : ∀ a, absArena ar <+: absArena a → Inv a ps) :
    ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      eraseRuntimeEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E f entry ps'' s'.frame.regs (t.val, 0) ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, 0) ∧ absArena ar <+: absArena ar' := by
  obtain ⟨blk', uses, ops, ar1, cond, edges, e, arm, hb', hj, hu, hs, nov1, hn, hts, he, het, hav, eff⟩ :=
    arm_term_next term
  rw [hb] at hb'
  cases hb'
  have bound' : (absArena ar').length < NONE := by omega
  have H : absArena ar1 <+: absArena ar' ∧ ((absArena ar1).WF → (absArena ar').WF) ∧
      envOf ps' = envOf ps ∧ ps'.readable = ps.readable ∧
      (Inv ar1 ps → cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE →
        ((denoteFails (absArena ar') E cond.val).isSome ∨ (denote (absArena ar') E cond.val).isSome) →
        denoteFails (absArena ar') E cond.val = some (decide (arm = 0#u32)) ∨
        denote (absArena ar') E cond.val = some (.bool (decide (arm = 0#u32)))) := by
    rcases eff with ⟨hc, rfl, rfl⟩ | ⟨hc, hl2, ps1, v, hdec, ov3, hv, rfl⟩
    · exact ⟨List.prefix_refl _, id, rfl, rfl, fun _ h => absurd hc h⟩
    · obtain ⟨n, rfl⟩ := arm_decide_shape hdec
      obtain ⟨p, wup, dd⟩ := dec _ _ _ _ _ _ _ _ _ _ hdec ov3 bound'
      exact ⟨p, wup, rfl, rfl, fun hi _ hs' => (dd hi).2 _ rfl hs'⟩
  obtain ⟨p1, wup, envps, readps, condv⟩ := H
  have bound1 : (absArena ar1).length < NONE := by have := p1.length_le; omega
  have pre01 : absArena ar <+: absArena ar1 := by
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hs
    exact syms_loop_prefix ar ar _ _ _ _ (fun _ _ => List.prefix_refl _) hs nov1 bound1
  obtain ⟨s', tr, hstep, er, md, pc, env', wf', rc⟩ :=
    edge_step_core runtime code names rows hb hj hu hs nov1 hn hts he het hav
      ⟨p1, wup, envps, readps, condv (inv _ pre01)⟩ bspec
      at_ env wf nov bound uniq pterm reach safe struct dsafe
  exact ⟨s', tr, hstep, er, md, pc, env', wf', rc, pre01.trans p1⟩

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **The fact an arm's terminator pushes is true**: when `arm_term` decides the `Branch` and pushes
`(cond, arm = 0)`, the source's condition denotes that Boolean (`edge_cond_true`). -/
theorem arm_term_true (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64} {t : U32}
    {a : alloc.vec.Vec U32} {E : Env} {s : State World} {blk : ssa.SsaBlock}
    (rows : RowsAt names code m f base entry link b.val) (hb : f.blocks.val[b.val]? = some blk)
    (term : BeamcCore.CertCheck.certcheck_mach.path_check.arm_term ar f px ps b w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep.Next t a, ar', ps', w'))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + blk.instrs.val.length)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, blk.instrs.val.length))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (uniq : UniqueDefs f) (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, blk.instrs.val.length))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s)
    (struct : BeamcProofs.Ssa.StructOK f) (dsafe : DstSafe f)
    {Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (dec : ArmDecideSound E Inv) (inv : ∀ a, absArena ar <+: absArena a → Inv a ps) :
    PushTrue E ar' ps ps' := by
  obtain ⟨blk', uses, ops, ar1, cond, edges, e, arm, hb', hj, hu, hs, nov1, hn, hts, he, het, hav, eff⟩ :=
    arm_term_next term
  rw [hb] at hb'
  cases hb'
  have bound' : (absArena ar').length < NONE := by omega
  rcases eff with ⟨hc, rfl, rfl⟩ | ⟨hc, hl2, ps1, v, hdec, ov3, hv, rfl⟩
  · exact pushTrue_same rfl
  · obtain ⟨n, rfl⟩ := arm_decide_shape hdec
    obtain ⟨p, wup, dd⟩ := dec _ _ _ _ _ _ _ _ _ _ hdec ov3 bound'
    have bound1 : (absArena ar1).length < NONE := by have := p.length_le; omega
    have pre01 : absArena ar <+: absArena ar1 := by
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hs
      exact syms_loop_prefix ar ar _ _ _ _ (fun _ _ => List.prefix_refl _) hs nov1 bound1
    have ct := edge_cond_true (ps' := ps) runtime code names rows hb hj hu hs nov1 hn hts he het hav
      ⟨p, wup, rfl, rfl, fun _ hs' => (dd (inv _ pre01)).2 _ rfl hs'⟩ at_ env wf nov bound uniq pterm
      reach safe struct dsafe
    intro c bv e'
    simp only at e'
    rw [BeamcProofs.Ssa.push_ok _ _ _ hv] at e'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.singleton_inj.mp (List.append_cancel_left e')).symm
    exact .inr (ct hc)

/-- `arm_bind`'s result, in the form `edge_step_core` takes. -/
theorem arm_bind_bspec {ar : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {pre_env : Slice U32} {pre_len t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_bind ar f ps pre_env pre_len t a.deref = ok (true, ps')) :
    ∃ tblk, f.blocks.val[t.val]? = some tblk ∧ tblk.params.val.length = a.deref.val.length ∧
      ps'.readable = ps.readable ∧
      (∀ w : ssa.ValId, w ∉ tblk.params.val → (envOf ps')[w.val]? = (envOf ps)[w.val]?) ∧
      (tblk.params.val.Nodup → ∀ q (h1 : q < tblk.params.val.length) (h2 : q < a.deref.val.length),
        (envOf ps')[(tblk.params.val[q]'h1).val]? = some (a.deref.val[q]'h2).val) := by
  obtain ⟨tblk, htb, hlen, hps, -, keep, param, -⟩ := arm_bind_spec h
  exact ⟨tblk, htb, hlen, by rw [hps], keep, param⟩


/-! ## At `merge` -/

/-- `ps''` is `ps` with block `t`'s parameters bound to `a` (what `bind_params` / `arm_bind` do to
the environment, as `edge_step_core` takes it). -/
def BindSpec (f : ssa.SsaFunction) (t : U32) (a : Slice U32) (ps ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  ∃ tblk, f.blocks.val[t.val]? = some tblk ∧ tblk.params.val.length = a.val.length ∧
    ps''.readable = ps.readable ∧
    (∀ w : ssa.ValId, w ∉ tblk.params.val → (envOf ps'')[w.val]? = (envOf ps)[w.val]?) ∧
    (tblk.params.val.Nodup → ∀ q (h1 : q < tblk.params.val.length) (h2 : q < a.val.length),
      (envOf ps'')[(tblk.params.val[q]'h1).val]? = some (a.val[q]'h2).val)

/-- `envDenote_merge` with the arm's binding given by its effect (`BindSpec`). -/
theorem envDenote_merge' {ar : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {regs : RegFile} {pos : Nat × Nat}
    {p0 pA pA' pM : BeamcCore.CertCheck.certcheck_mach.path_check.P} {t : U32} {a : Slice U32}
    (keep : ArmKeeps p0 pA)
    (nodup : ∀ tb, f.blocks.val[t.val]? = some tb → tb.params.val.Nodup)
    (bA : BindSpec f t a pA pA')
    (hM : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f p0 t a = ok (true, pM))
    (h : EnvDenote ar E f entry pA' regs pos) :
    EnvDenote ar E f entry pM regs pos := by
  obtain ⟨tb, htb, hlen, rA, oA, pA2⟩ := bA
  obtain ⟨tb', htb', -, rM, -, -, -, oM, pM2⟩ := bind_params_spec hM
  rw [htb] at htb'
  cases htb'
  have nd := nodup tb htb
  have param : ∀ (v : ssa.ValId), v ∈ tb.params.val →
      (envOf pM)[v.val]? = (envOf pA')[v.val]? := by
    intro v hv
    obtain ⟨q, h1, rfl⟩ := List.getElem_of_mem hv
    have h2 : q < a.val.length := by omega
    rw [pM2 nd q h1 h2, pA2 nd q h1 h2]
  have read : pM.readable = pA'.readable := by rw [rM, rA, keep.1]
  have same : ∀ (v : ssa.ValId) (x : Nat), (envOf pM)[v.val]? = some x →
      (x ≠ NONE ∨ pM.readable.val[v.val]? = some true) → (envOf pA')[v.val]? = some x := by
    intro v x hv hx
    by_cases hp : v ∈ tb.params.val
    · rw [← param v hp]; exact hv
    · rw [oA v hp]; rw [oM v hp] at hv; rw [rM] at hx; exact keep.2 v x hv hx
  refine envDenote_restore h (fun v i hv ne => same v i hv (.inl ne)) (fun v hv hr => ?_)
  exact ⟨same v NONE hv (.inr hr), by rw [← read]; exact hr⟩

/-- Some `P` binds `t`'s parameters to `a` on `pA`'s environment, when `bind_params` does so on an
environment of the same length. -/
theorem bindSpec_exists {f : ssa.SsaFunction} {p0 pM pA : BeamcCore.CertCheck.certcheck_mach.path_check.P} {t : U32} {a : Slice U32}
    (hM : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f p0 t a = ok (true, pM)) (len : (envOf pA).length = (envOf p0).length) :
    ∃ pA', BindSpec f t a pA pA' ∧ pA' = { pA with env := pA'.env } := by
  obtain ⟨tb, htb, hlen, -, -, -, lenM, oM, pM2⟩ := bind_params_spec hM
  let g : Fin pA.env.val.length → U32 := fun i =>
    if ∃ p ∈ tb.params.val, p.val = i.val then (pM.env.val[i.val]?.getD 0#u32) else pA.env.val[i.val]
  have hb : (List.ofFn g).length ≤ Usize.max := by rw [List.length_ofFn]; exact pA.env.slice.property
  let Y : alloc.vec.Vec U32 := { slice := Slice.from (List.ofFn g) hb }
  have hYv : Y.val = List.ofFn g := by
    show (Slice.from (List.ofFn g) hb).val = _
    exact Slice.from_val _ _
  have hY : ∀ i : Nat, (Y.val.map (·.val))[i]? =
      if h : i < pA.env.val.length then some (g ⟨i, h⟩).val else none := by
    intro i
    rw [hYv, List.getElem?_map, List.getElem?_ofFn]
    split <;> simp
  refine ⟨{ pA with env := Y }, ⟨tb, htb, hlen, rfl, fun w hw => ?_, fun nd q h1 h2 => ?_⟩, rfl⟩
  · show (Y.val.map (·.val))[w.val]? = (envOf pA)[w.val]?
    rw [hY]
    unfold envOf
    rw [List.getElem?_map]
    split
    · rename_i hl
      have hn : ¬ ∃ p ∈ tb.params.val, p.val = w.val := by
        rintro ⟨p, hp, e⟩
        exact hw (by rw [← UScalar.eq_of_val_eq e]; exact hp)
      simp [g, hn, List.getElem?_eq_getElem hl]
    · rename_i hl
      rw [List.getElem?_eq_none (by omega)]
      rfl
  · show (Y.val.map (·.val))[(tb.params.val[q]'h1).val]? = some (a.val[q]'h2).val
    have e := pM2 nd q h1 h2
    have lt : (tb.params.val[q]'h1).val < pA.env.val.length := by
      have := (List.getElem?_eq_some_iff.mp e).1
      have l1 : (envOf pA).length = pA.env.val.length := by simp [envOf]
      omega
    have hin : ∃ p ∈ tb.params.val, p.val = (tb.params.val[q]'h1).val :=
      ⟨_, List.getElem_mem h1, rfl⟩
    unfold envOf at e
    rw [List.getElem?_map] at e
    cases hx : pM.env.val[(tb.params.val[q]'h1).val]? with
    | none => rw [hx] at e; simp at e
    | some x =>
      rw [hx] at e
      simp only [Option.map_some, Option.some.injEq] at e
      rw [hY, dif_pos lt]
      simp [g, hin, hx, e]


/-! ## A closed arm (a derived `⊥`) under the run invariant is impossible -/

theorem arm_row_closed_false {E : Env} {Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop} (dec : ArmDecideSound E Inv)
    {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {b k : Usize} {pre_len : U32} {pre_env : Slice U32} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_row ar f px ps b k pre_len pre_env w = ok (some BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep.Closed, ar', ps', w'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE) :
    absArena ar <+: absArena ar' ∧ ((∀ a, absArena ar <+: absArena a → Inv a ps) → False) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.arm_row at h
  bindv h as sb with hsb
  obtain ⟨lt1, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  bindv h as ins with hins
  bindv h as work1 with _hh3
  bindv h as b1 with hb1
  cases hb1v : b1
  case true => exact absurd (iteB_t hb1v h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_f hb1v h
  bindv h as uses with hu
  bindv h as ⟨args, ar1⟩ with hs
  bad_if ar1.overflow as ov1 in h
  bindv h as bn with hn
  bad_if bn as hbn in h
  bindv h as ⟨s3, ar2⟩ with hq
  bad_if ar2.overflow as ov2 in h
  bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hl1 in h
  obtain ⟨⟨vi, i1⟩, hd⟩ := len_one (by rw [hl1]; decide)
  bindv h as ⟨vi', i1'⟩ with hx
  have e0 := Prod.mk.inj (idx0 hd hx)
  rw [e0.1, e0.2] at h
  bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
  bindv h as ⟨k1, okk⟩ with hk1
  cases hokk : okk
  case false => exact absurd (iteB_f hokk h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t hokk h
  rw [hokk] at hk1
  bindv h as b3 with hb3
  cases hb3v : b3
  case false =>
    replace h := iteB_f hb3v h
    bindv h as b4 with hb4
    bad_if b4 as hb4v in h
    bindv h as ⟨b5, ww⟩ with _hh4
    cases hb5 : b5
    case false => exact absurd (iteB_f hb5 h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t hb5 h
    bindv h as work2 with _hh5
    bindv h as i2 with hi2
    bindv h as ⟨x, back⟩ with hm
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t hb3v h
  bindv h as ⟨⟨val, closed⟩, ar3, ps1, work2⟩ with hdec
  bad_if ar3.overflow as ov3 in h
  cases hcl : closed
  case false =>
    replace h := iteB_f hcl h
    bindv h as b4 with hb4
    bad_if b4 as hb4v in h
    bindv h as v with hv
    bindv h as b5 with hb5
    bad_if b5 as hb5v in h
    bindv h as ⟨b6, ww⟩ with _hh6
    cases hb6 : b6
    case false => exact absurd (iteB_f hb6 h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t hb6 h
    bindv h as work3 with _hh7
    bindv h as i2 with hi2
    bindv h as ⟨x, back⟩ with hm
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t hcl h
  have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl, rfl, -⟩ := e
  rw [hcl] at hdec
  obtain ⟨p, -, dd⟩ := dec _ _ _ _ _ _ _ _ _ _ hdec ov3 bound
  have bound2 : (absArena ar2).length < NONE := by have := p.length_le; omega
  have rel := instr_sym_realizes hq ov2 bound2
  have bound1 : (absArena ar1).length < NONE := by have := rel.1.length_le; omega
  have pre01 : absArena ar <+: absArena ar1 := by
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hs
    exact syms_loop_prefix ar ar _ _ _ _ (fun _ _ => List.prefix_refl _) hs ov1 bound1
  exact ⟨pre01.trans (rel.1.trans p), fun inv => (dd (inv _ (pre01.trans rel.1))).1 rfl⟩

theorem arm_row_next_false {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {b k : Usize} {t : U32} {a : alloc.vec.Vec U32} {pre_len : U32} {pre_env : Slice U32} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_row ar f px ps b k pre_len pre_env w = ok (some (BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep.Next t a), ar', ps', w'))
 : False := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.arm_row at h
  bindv h as sb with hsb
  obtain ⟨lt1, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  bindv h as ins with hins
  bindv h as work1 with _hh3
  bindv h as b1 with hb1
  cases hb1v : b1
  case true => exact absurd (iteB_t hb1v h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_f hb1v h
  bindv h as uses with hu
  bindv h as ⟨args, ar1⟩ with hs
  bad_if ar1.overflow as ov1 in h
  bindv h as bn with hn
  bad_if bn as hbn in h
  bindv h as ⟨s3, ar2⟩ with hq
  bad_if ar2.overflow as ov2 in h
  bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hl1 in h
  obtain ⟨⟨vi, i1⟩, hd⟩ := len_one (by rw [hl1]; decide)
  bindv h as ⟨vi', i1'⟩ with hx
  have e0 := Prod.mk.inj (idx0 hd hx)
  rw [e0.1, e0.2] at h
  bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
  bindv h as ⟨k1, okk⟩ with hk1
  cases hokk : okk
  case false => exact absurd (iteB_f hokk h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t hokk h
  rw [hokk] at hk1
  bindv h as b3 with hb3
  cases hb3v : b3
  case false =>
    replace h := iteB_f hb3v h
    bindv h as b4 with hb4
    bad_if b4 as hb4v in h
    bindv h as ⟨b5, ww⟩ with _hh4
    cases hb5 : b5
    case false => exact absurd (iteB_f hb5 h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t hb5 h
    bindv h as work2 with _hh5
    bindv h as i2 with hi2
    bindv h as ⟨x, back⟩ with hm
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t hb3v h
  bindv h as ⟨⟨val, closed⟩, ar3, ps1, work2⟩ with hdec
  bad_if ar3.overflow as ov3 in h
  cases hcl : closed
  case false =>
    replace h := iteB_f hcl h
    bindv h as b4 with hb4
    bad_if b4 as hb4v in h
    bindv h as v with hv
    bindv h as b5 with hb5
    bad_if b5 as hb5v in h
    bindv h as ⟨b6, ww⟩ with _hh6
    cases hb6 : b6
    case false => exact absurd (iteB_f hb6 h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t hb6 h
    bindv h as work3 with _hh7
    bindv h as i2 with hi2
    bindv h as ⟨x, back⟩ with hm
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t hcl h
  exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')

theorem arm_term_closed_false {E : Env} {Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop} (dec : ArmDecideSound E Inv)
    {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_term ar f px ps b w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep.Closed, ar', ps', w'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE) :
    absArena ar <+: absArena ar' ∧ ((∀ a, absArena ar <+: absArena a → Inv a ps) → False) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.arm_term at h
  bindv h as sb with hsb
  bindv h as ⟨tt, jb⟩ with hjb
  cases hjbv : jb
  case false => exact absurd (iteB_f hjbv h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t hjbv h
  bindv h as uses with hu
  bindv h as ⟨ops, ar1⟩ with hs
  bad_if ar1.overflow as ov1 in h
  bindv h as bn with hn
  bad_if bn as hbn in h
  bindv h as ts with hts
  cases ts with
  | Goto cond edges =>
    dsimp only at h
    by_cases hc : cond = BeamcCore.CertCheck.ssa_sym.sym.NONE
    · replace h := iteP_t hc h
      bad_if (alloc.vec.Vec.len edges != 1#usize) as hl in h
      bindv h as ⟨bi, v⟩ with hx
      bindv h as v1 with hv1
      exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    · replace h := iteP_f hc h
      bad_if (alloc.vec.Vec.len edges != 2#usize) as hl in h
      bindv h as ⟨⟨val, closed⟩, ar2, ps1, work1⟩ with hdec
      bad_if ar2.overflow as ov2 in h
      cases hcl : closed
      case false =>
        replace h := iteB_f hcl h
        rcases val with _ | bv
        · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
        dsimp only at h
        cases bv
        · replace h := iteB_f rfl h
          bindv h as v with hv
          bindv h as ⟨bi, v1⟩ with hx
          bindv h as v2 with hv2
          exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
        · replace h := iteB_t rfl h
          bindv h as v with hv
          bindv h as ⟨bi, v1⟩ with hx
          bindv h as v2 with hv2
          exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
      replace h := iteB_t hcl h
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl, -⟩ := e
      rw [hcl] at hdec
      obtain ⟨p, -, dd⟩ := dec _ _ _ _ _ _ _ _ _ _ hdec ov2 bound
      have bound1 : (absArena ar1).length < NONE := by have := p.length_le; omega
      have pre01 : absArena ar <+: absArena ar1 := by
        unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hs
        exact syms_loop_prefix ar ar _ _ _ _ (fun _ _ => List.prefix_refl _) hs ov1 bound1
      exact ⟨pre01.trans p, fun inv => (dd (inv _ pre01)).1 rfl⟩
  | _ => exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')


/-! ## The arm loop -/

theorem resSteps_append {runtime : Runtime World} {code : Program} {s s1 s2 : State World} {t1 t2 : Trace}
    (h1 : ResSteps runtime code s t1 s1) (h2 : ResSteps runtime code s1 t2 s2) :
    ResSteps runtime code s (t1 ++ t2) s2 := by
  induction h1 with
  | refl s => simpa using h2
  | step hs _ ih => simpa [List.append_assoc] using ResSteps.step hs (ih h2)

theorem safeFrom_resSteps {runtime : Runtime World} {code : Program} {s s' : State World} {t : Trace}
    (h : ResSteps runtime code s t s') :
    BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s →
    BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s' := by
  induction h with
  | refl => exact id
  | step hs _ ih => intro safe; exact ih (safeFrom_next safe hs)

/-- What an arm's terminator that goes on does to the arena and the environment. -/
theorem arm_term_next_facts {E : Env} {Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop} (dec : ArmDecideSound E Inv)
    {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {b : Usize} {w w' : U64} {t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_term ar f px ps b w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep.Next t a, ar', ps', w')) :
    ar'.overflow = false ∧ envOf ps' = envOf ps ∧ ps'.readable = ps.readable ∧
      ((absArena ar').length < NONE → absArena ar <+: absArena ar') := by
  obtain ⟨blk', uses, ops, ar1, cond, edges, e, arm, hb', hj, hu, hs, nov1, hn, hts, he, het, hav, eff⟩ :=
    arm_term_next h
  have pre01 : (absArena ar1).length < NONE → absArena ar <+: absArena ar1 := fun bound1 => by
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hs
    exact syms_loop_prefix ar ar _ _ _ _ (fun _ _ => List.prefix_refl _) hs nov1 bound1
  rcases eff with ⟨hc, rfl, rfl⟩ | ⟨hc, hl2, ps1, v, hdec, ov3, hv, rfl⟩
  · exact ⟨nov1, rfl, rfl, pre01⟩
  · obtain ⟨n, rfl⟩ := arm_decide_shape hdec
    refine ⟨ov3, rfl, rfl, fun bound => ?_⟩
    obtain ⟨p, -, -⟩ := dec _ _ _ _ _ _ _ _ _ _ hdec ov3 bound
    exact (pre01 (by have := p.length_le; omega)).trans p

/-- The arm keeps the values bound before the fork (with readable start values), and the
environment's length. -/
def Kept (p0 ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop := ArmKeeps p0 ps ∧ (envOf ps).length = (envOf p0).length

theorem kept_set {p0 ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {pre_env : Slice U32} {vi : U32} {x : Nat}
    (hpre : pre_env.val = p0.env.val) (k : Kept p0 ps)
    (hpb : BeamcCore.CertCheck.certcheck_mach.path_check.pre_bound ps pre_env vi = ok false)
    (henv : envOf ps' = (envOf ps).set vi.val x) (hrd : ps'.readable = ps.readable) : Kept p0 ps' := by
  obtain ⟨l1, l2, hn, hr⟩ := pre_bound_false hpb
  refine ⟨⟨hrd.trans k.1.1, fun v y hv hy => ?_⟩, by rw [henv, List.length_set]; exact k.2⟩
  rw [henv]
  by_cases e : vi.val = v.val
  · exfalso
    rw [← e] at hv hy
    have h0 : (envOf p0)[vi.val]? = some NONE := by
      unfold envOf
      rw [List.getElem?_map, ← hpre, List.getElem?_eq_getElem l1, hn]
      simp [none_val]
    rw [h0] at hv
    cases hv
    rcases hy with hy | hy
    · exact hy rfl
    · rw [← k.1.1, List.getElem?_eq_getElem l2, hr] at hy
      cases hy
  · rw [List.getElem?_set_ne e]
    exact k.1.2 v y hv hy

theorem kept_row {p0 ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {pre_env : Slice U32} (hpre : pre_env.val = p0.env.val)
    {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b k : Usize} {pre_len : U32} {w w' : U64}
    (row : BeamcCore.CertCheck.certcheck_mach.path_check.arm_row ar f px ps b k pre_len pre_env w = ok (none, ar', ps', w'))
    (kp : Kept p0 ps) : Kept p0 ps' := by
  obtain ⟨blk, ins, hb, hk, ⟨-, -, rfl⟩ | ⟨uses, args, ar1, s3, ar2, vi, i1, hu, hs, nov1, hn,
    hq, nov2, hd, hne, hpb, -, eff⟩⟩ := arm_row_none row
  · exact kp
  · rcases eff with ⟨-, -, henv, hps⟩ | ⟨-, ps1, w0, w1, v, hdec, ov3, hv, henv, hps⟩
    · exact kept_set hpre kp hpb henv (by rw [hps])
    · obtain ⟨n, rfl⟩ := arm_decide_shape hdec
      exact kept_set hpre kp hpb henv (by rw [hps])

theorem kept_rows {p0 : BeamcCore.CertCheck.certcheck_mach.path_check.P} {pre_env : Slice U32} (hpre : pre_env.val = p0.env.val)
    {f : ssa.SsaFunction} {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize} {pre_len : U32} :
    ∀ {k st k' st'}, ArmRows f px b pre_len pre_env k st k' st' → Kept p0 st.2.1 → Kept p0 st'.2.1 := by
  intro k st k' st' run
  induction run with
  | refl => exact id
  | step kk hk row rest ih => intro kp; exact ih (kept_row hpre row kp)

theorem kept_bind {p0 ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {pre_env : Slice U32} (hpre : pre_env.val = p0.env.val)
    {ar : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {pre_len t : U32} {a : Slice U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_bind ar f ps pre_env pre_len t a = ok (true, ps')) (kp : Kept p0 ps) : Kept p0 ps' := by
  obtain ⟨tblk, htb, hlen, hps, hl, keep, -, pb⟩ := arm_bind_spec h
  refine ⟨⟨by rw [hps]; exact kp.1.1, fun v y hv hy => ?_⟩, by rw [hl]; exact kp.2⟩
  by_cases hp : v ∈ tblk.params.val
  · exfalso
    obtain ⟨q, hq, hpb⟩ := pb v hp
    obtain ⟨l1, l2, hn, hr⟩ := pre_bound_false hpb
    have h0 : (envOf p0)[v.val]? = some NONE := by
      unfold envOf
      rw [List.getElem?_map, ← hpre, List.getElem?_eq_getElem l1, hn]
      simp [none_val]
    rw [h0] at hv
    cases hv
    rcases hy with hy | hy
    · exact hy rfl
    · rw [← kp.1.1, ← hq, List.getElem?_eq_getElem l2, hr] at hy
      cases hy
  · rw [keep v hp]; exact kp.1.2 v y hv hy

/-- **The run invariant goes on over an arm** (named premises: B3's `Ok` steps for the arm's rows,
terminators and bindings, with the decided facts the arm pushes). -/
structure ArmInv (E : Env) (f : ssa.SsaFunction) (px : BeamcCore.CertCheck.certfmt.PathExt) (pre_len : U32)
    (pre_env : Slice U32) (Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop) : Prop where
  row : ArmInvRow E f px pre_len pre_env Inv
  term : ∀ ar ps (b : Usize) w (t : U32) a ar' ps' w',
    BeamcCore.CertCheck.certcheck_mach.path_check.arm_term ar f px ps b w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep.Next t a, ar', ps', w') →
    ar'.overflow = false → (absArena ar').length < NONE → PushTrue E ar' ps ps' →
    (∀ z, absArena ar <+: absArena z → Inv z ps) → ∀ z, absArena ar' <+: absArena z → Inv z ps'
  bind : ∀ ar ps (t : U32) (a : Slice U32) ps',
    BeamcCore.CertCheck.certcheck_mach.path_check.arm_bind ar f ps pre_env pre_len t a = ok (true, ps') →
    (∀ z, absArena ar <+: absArena z → Inv z ps) → ∀ z, absArena ar <+: absArena z → Inv z ps'

/-- **An edge into `cur` with arguments `cargs`, pending**: from `s`, whatever binds `cur`'s
parameters to `cargs` on `ps`, the source reaches row 0 of `cur` with `EnvDenote` on it. -/
def Pend (runtime : Runtime World) (code : Program) (m base : Nat) (f : ssa.SsaFunction)
    (entry : List ssa.ValId) (E : Env) (s : State World) (ar : ssa_sym.sym.Arena) (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P)
    (cur : U32) (cargs : alloc.vec.Vec U32) : Prop :=
  ∀ ps'', BindSpec f cur cargs.deref ps ps'' → ∃ s' tr, ResSteps runtime code s tr s' ∧
    eraseRuntimeEvents tr = [] ∧ s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base cur.val ∧
    EnvDenote (absArena ar) E f entry ps'' s'.frame.regs (cur.val, 0) ∧ (absArena ar).WF ∧
    BeamcProofs.Opt.Extracted.Sroa.PReach f (cur.val, 0) ∧ BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s'

theorem arm_block_next_nov {E : Env} {Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop} (dec : ArmDecideSound E Inv)
    {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {px : BeamcCore.CertCheck.certfmt.PathExt}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {pre_len : U32} {pre_env : Slice U32} {w w' : U64} {t : U32}
    {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_block ar f px ps b pre_len pre_env w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep.Next t a, ar', ps', w')) :
    ar'.overflow = false := by
  obtain ⟨blkd, hb, k, st, rows, ⟨hk, term⟩ | ⟨kk, hkk, hrow⟩⟩ := arm_block_spec h
  · exact (arm_term_next_facts dec term).1
  · exact (arm_row_next_false hrow).elim

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **One arm block that goes on** (`arm_bind` into it, then `arm_block … = Next t a`): from a
pending edge into it to a pending edge into `t`. -/
theorem arm_iter (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {pre_len : U32} {pre_env : Slice U32} {p0 : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {E : Env} {Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (rowsAll : ∀ b : Nat, BeamcProofs.Opt.Extracted.Sroa.PReach f (b, 0) → RowsAt names code m f base entry link b)
    (noCaught : ∀ (b : Nat) (blk : ssa.SsaBlock) (ins : ssa.SsaInstr), f.blocks.val[b]? = some blk → ins ∈ blk.instrs.val → NoCaughtEdge f base ins)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (uniq : UniqueDefs f) (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f)
    (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f) (struct : BeamcProofs.Ssa.StructOK f)
    (dsafe : DstSafe f) (dec : ArmDecideSound E Inv) (ainv : ArmInv E f px pre_len pre_env Inv)
    (hpre : pre_env.val = p0.env.val)
    {ar ar1 : ssa_sym.sym.Arena} {ps ps1 ps2 : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w1 : U64} {cur t : U32} {i : Usize}
    {cargs a : alloc.vec.Vec U32}
    (hi : i.val = cur.val)
    (bind : BeamcCore.CertCheck.certcheck_mach.path_check.arm_bind ar f ps pre_env pre_len cur cargs.deref = ok (true, ps1))
    (blk : BeamcCore.CertCheck.certcheck_mach.path_check.arm_block ar f px ps1 i pre_len pre_env w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep.Next t a, ar1, ps2, w1))
    (nov0 : ar.overflow = false) (bound1 : (absArena ar1).length + 4 < NONE) :
    absArena ar <+: absArena ar1 ∧ ∀ s, Pend runtime code m base f entry E s ar ps cur cargs →
      Kept p0 ps → (∀ z, absArena ar <+: absArena z → Inv z ps) →
      Pend runtime code m base f entry E s ar1 ps2 t a ∧ Kept p0 ps2 ∧
        (∀ z, absArena ar1 <+: absArena z → Inv z ps2) := by
  obtain ⟨blkd, hb, k, st, rows, fin⟩ := arm_block_spec blk
  rcases fin with ⟨hk, term⟩ | ⟨kk, hkk, hrow⟩
  swap
  · exact (arm_row_next_false hrow).elim
  obtain ⟨tnov, tenv, trd, tpre⟩ := arm_term_next_facts dec term
  have pT := tpre (by omega)
  have bst : (absArena st.1).length + 4 < NONE := by have := pT.length_le; omega
  obtain ⟨pR, novR⟩ := arm_rows_prefix dec rows nov0 (by omega)
  refine ⟨pR.trans pT, fun s pend kept inv => ?_⟩
  obtain ⟨s1, tr1, st1, er1, md1, pc1, env1, wf1, rc1, safe1⟩ := pend ps1 (arm_bind_bspec bind)
  have inv1 := ainv.bind _ _ _ _ _ bind inv
  have kept1 := kept_bind hpre bind kept
  rw [← hi] at pc1 env1 rc1
  have rowsAt := rowsAll i.val rc1
  obtain ⟨st_ar, st_ps, st_w⟩ := st
  obtain ⟨s2, tr2, st2, er2, md2, pc2, env2, wf2, rc2, nov2, p2, inv2⟩ :=
    arm_rows_sound runtime code names rowsAt rows ⟨md1, by rw [pc1]; rfl⟩ env1 wf1 nov0 bst
      literals hnames (noCaught i.val) uniq pscope rc1 safe1 dsafe dec ainv.row inv1
  have kept2 := kept_rows hpre rows kept1
  subst hk
  have safe2 := safeFrom_resSteps st2 safe1
  have pt := arm_term_true runtime code names rowsAt hb term ⟨md2, pc2⟩ env2 wf2 tnov bound1 uniq pterm
    rc2 safe2 struct dsafe dec inv2
  refine ⟨fun ps'' bs => ?_, ⟨⟨by rw [trd]; exact kept2.1.1, fun v y hv hy => by
      rw [tenv]; exact kept2.1.2 v y hv hy⟩, by rw [tenv]; exact kept2.2⟩,
    ainv.term _ _ _ _ _ _ _ _ _ term tnov (by omega) pt inv2⟩
  obtain ⟨s3, tr3, hstep, er3, md3, pc3, env3, wf3, rc3, -⟩ :=
    arm_edge_step runtime code names rowsAt hb term bs ⟨md2, pc2⟩ env2 wf2 tnov bound1 uniq pterm rc2
      safe2 struct dsafe dec inv2
  refine ⟨s3, tr1 ++ (tr2 ++ (tr3 ++ [])), resSteps_append st1 (resSteps_append st2 (.step hstep (.refl _))),
    ?_, md3, pc3, env3, wf3, rc3, safeFrom_next safe2 hstep⟩
  simp only [BeamcProofs.Opt.FullPassSound.eraseRuntimeEvents_append, er1, er2, er3]
  rfl

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **An arm block that closes** (a derived `⊥`): not on a path the source runs. -/
theorem arm_iter_closed (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {pre_len : U32} {pre_env : Slice U32}
    {E : Env} {Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (rowsAll : ∀ b : Nat, BeamcProofs.Opt.Extracted.Sroa.PReach f (b, 0) → RowsAt names code m f base entry link b)
    (noCaught : ∀ (b : Nat) (blk : ssa.SsaBlock) (ins : ssa.SsaInstr), f.blocks.val[b]? = some blk → ins ∈ blk.instrs.val → NoCaughtEdge f base ins)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (uniq : UniqueDefs f) (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f)
    (dsafe : DstSafe f) (dec : ArmDecideSound E Inv) (ainv : ArmInv E f px pre_len pre_env Inv)
    {ar ar1 : ssa_sym.sym.Arena} {ps ps1 ps2 : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w1 : U64} {cur : U32} {i : Usize}
    {cargs : alloc.vec.Vec U32}
    (hi : i.val = cur.val)
    (bind : BeamcCore.CertCheck.certcheck_mach.path_check.arm_bind ar f ps pre_env pre_len cur cargs.deref = ok (true, ps1))
    (blk : BeamcCore.CertCheck.certcheck_mach.path_check.arm_block ar f px ps1 i pre_len pre_env w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep.Closed, ar1, ps2, w1))
    (nov0 : ar.overflow = false) (nov1 : ar1.overflow = false) (bound1 : (absArena ar1).length + 4 < NONE) :
    absArena ar <+: absArena ar1 ∧ ∀ s, Pend runtime code m base f entry E s ar ps cur cargs →
      (∀ z, absArena ar <+: absArena z → Inv z ps) → False := by
  obtain ⟨blkd, hb, k, st, rows, fin⟩ := arm_block_spec blk
  have H : absArena st.1 <+: absArena ar1 ∧ ((∀ z, absArena st.1 <+: absArena z → Inv z st.2.1) → False) := by
    rcases fin with ⟨-, term⟩ | ⟨kk, -, hrow⟩
    · exact arm_term_closed_false dec term nov1 (by omega)
    · exact arm_row_closed_false dec hrow nov1 (by omega)
  obtain ⟨pT, cl⟩ := H
  have bst : (absArena st.1).length + 4 < NONE := by have := pT.length_le; omega
  obtain ⟨pR, novR⟩ := arm_rows_prefix dec rows nov0 (by omega)
  refine ⟨pR.trans pT, fun s pend inv => ?_⟩
  obtain ⟨s1, tr1, st1, er1, md1, pc1, env1, wf1, rc1, safe1⟩ := pend ps1 (arm_bind_bspec bind)
  have inv1 := ainv.bind _ _ _ _ _ bind inv
  rw [← hi] at pc1 env1 rc1
  have rowsAt := rowsAll i.val rc1
  obtain ⟨st_ar, st_ps, st_w⟩ := st
  obtain ⟨s2, tr2, st2, er2, md2, pc2, env2, wf2, rc2, nov2, p2, inv2⟩ :=
    arm_rows_sound runtime code names rowsAt rows ⟨md1, by rw [pc1]; rfl⟩ env1 wf1 nov0 bst
      literals hnames (noCaught i.val) uniq pscope rc1 safe1 dsafe dec ainv.row inv1
  exact cl inv2

/-- The arm loop's body, on a live iteration. -/
theorem fork_body_true {f : ssa.SsaFunction} {px : BeamcCore.CertCheck.certfmt.PathExt} {merge pre_len : U32}
    {pre_env : Slice U32} {ar : ssa_sym.sym.Arena} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w : U64} {out : BeamcCore.CertCheck.certcheck_mach.path_check.ArmOut} {cur : U32}
    {cargs : alloc.vec.Vec U32} {hops : Usize}
    {r : ControlFlow (ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 × BeamcCore.CertCheck.certcheck_mach.path_check.ArmOut × U32 × alloc.vec.Vec U32 × Usize × Bool)
      (BeamcCore.CertCheck.certcheck_mach.path_check.ArmOut × ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64)}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.fork_arm_loop.body f px merge pre_len pre_env ar ps w out cur cargs hops true = ok r) :
    (cur = merge ∧ r = .cont (ar, ps, w, .Merge cargs, cur, cargs, hops, false)) ∨
    (∃ c a1 p1 w1 cr ca hp, r = .cont (a1, p1, w1, .Bad c, cr, ca, hp, false)) ∨
    (∃ (i : Usize) (ps1 : BeamcCore.CertCheck.certcheck_mach.path_check.P) (ar1 : ssa_sym.sym.Arena) (ps2 : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w1 : U64) (hops1 : Usize), i.val = cur.val ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.arm_bind ar f ps pre_env pre_len cur cargs.deref = ok (true, ps1) ∧
      ((∃ t a, BeamcCore.CertCheck.certcheck_mach.path_check.arm_block ar f px ps1 i pre_len pre_env w = ok (.Next t a, ar1, ps2, w1) ∧
          r = .cont (ar1, ps2, w1, out, t, a, hops1, true)) ∨
       (BeamcCore.CertCheck.certcheck_mach.path_check.arm_block ar f px ps1 i pre_len pre_env w = ok (.Closed, ar1, ps2, w1) ∧
          r = .cont (ar1, ps2, w1, .Closed, cur, cargs, hops1, false)))) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.fork_arm_loop.body at h
  dsimp only at h
  replace h := iteB_t rfl h
  by_cases hm : cur = merge
  · replace h := iteP_t hm h
    bindv h as v with hv
    rw [clone_u32] at hv
    cases Result.ok_injective hv
    exact .inl ⟨hm, (Result.ok_injective h).symm⟩
  replace h := iteP_f hm h
  by_cases h1 : hops >= alloc.vec.Vec.len f.blocks
  · exact .inr (.inl ⟨_, _, _, _, _, _, _, (Result.ok_injective (iteP_t h1 h)).symm⟩)
  replace h := iteP_f h1 h
  bindv h as i1 with hi1
  by_cases h2 : i1 >= alloc.vec.Vec.len f.blocks
  · exact .inr (.inl ⟨_, _, _, _, _, _, _, (Result.ok_injective (iteP_t h2 h)).symm⟩)
  replace h := iteP_f h2 h
  bindv h as hops1 with hh1
  try dsimp only at h
  bindv h as ⟨bb, ps1⟩ with hbind
  cases hbb : bb
  · exact .inr (.inl ⟨_, _, _, _, _, _, _, (Result.ok_injective (iteB_f hbb h)).symm⟩)
  replace h := iteB_t hbb h
  rw [hbb] at hbind
  bindv h as i3 with hi3
  bindv h as ⟨ast, ar1, ps2, work1⟩ with hblk
  have i3v : i3.val = cur.val := cast_usize_val hi3
  cases ast with
  | Next t a => exact .inr (.inr ⟨i3, ps1, ar1, ps2, work1, hops1, i3v, hbind, .inl ⟨t, a, hblk, (Result.ok_injective h).symm⟩⟩)
  | Closed => exact .inr (.inr ⟨i3, ps1, ar1, ps2, work1, hops1, i3v, hbind, .inr ⟨hblk, (Result.ok_injective h).symm⟩⟩)
  | Bad c => exact .inr (.inl ⟨_, _, _, _, _, _, _, (Result.ok_injective h).symm⟩)


open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **An arm** (`fork_arm`, accepted: not `Bad`): the arena only grows, and on the path the source
runs (a pending edge into `start` under the run invariant) the arm is not closed and ends in a pending
edge into `merge`, keeping the values bound before the fork. -/
theorem fork_arm_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {pre_len : U32} {pre_env : Slice U32} {p0 : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {E : Env} {Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (rowsAll : ∀ b : Nat, BeamcProofs.Opt.Extracted.Sroa.PReach f (b, 0) → RowsAt names code m f base entry link b)
    (noCaught : ∀ (b : Nat) (blk : ssa.SsaBlock) (ins : ssa.SsaInstr), f.blocks.val[b]? = some blk → ins ∈ blk.instrs.val → NoCaughtEdge f base ins)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (uniq : UniqueDefs f) (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f)
    (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f) (struct : BeamcProofs.Ssa.StructOK f)
    (dsafe : DstSafe f) (dec : ArmDecideSound E Inv) (ainv : ArmInv E f px pre_len pre_env Inv)
    (hpre : pre_env.val = p0.env.val)
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64} {start merge : U32}
    {args : alloc.vec.Vec U32} {out : BeamcCore.CertCheck.certcheck_mach.path_check.ArmOut}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.fork_arm ar f px ps start args merge pre_len pre_env w = ok (out, ar', ps', w'))
    (nov' : ar'.overflow = false) (bound' : (absArena ar').length + 4 < NONE)
    (notBad : ∀ c, out ≠ .Bad c) (nov0 : ar.overflow = false) :
    absArena ar <+: absArena ar' ∧ ∀ s, Pend runtime code m base f entry E s ar ps start args →
      Kept p0 ps → (∀ z, absArena ar <+: absArena z → Inv z ps) →
      ∃ a, out = .Merge a ∧ Pend runtime code m base f entry E s ar' ps' merge a ∧ Kept p0 ps' ∧
        (∀ z, absArena ar' <+: absArena z → Inv z ps') := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.fork_arm
    BeamcCore.CertCheck.certcheck_mach.path_check.fork_arm_loop at h
  have key := loop_rel _
    (fun (x : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 × BeamcCore.CertCheck.certcheck_mach.path_check.ArmOut × U32 × alloc.vec.Vec U32 × Usize × Bool)
      (y : BeamcCore.CertCheck.certcheck_mach.path_check.ArmOut × ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64) =>
      (x.2.2.2.2.2.2.2 = true → y.2.1.overflow = false → (absArena y.2.1).length + 4 < NONE →
        (∀ c, y.1 ≠ .Bad c) → x.1.overflow = false →
        absArena x.1 <+: absArena y.2.1 ∧ ∀ s, Pend runtime code m base f entry E s x.1 x.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 →
          Kept p0 x.2.1 → (∀ z, absArena x.1 <+: absArena z → Inv z x.2.1) →
          ∃ a, y.1 = .Merge a ∧ Pend runtime code m base f entry E s y.2.1 y.2.2.1 merge a ∧ Kept p0 y.2.2.1 ∧
            (∀ z, absArena y.2.1 <+: absArena z → Inv z y.2.2.1)) ∧
      (x.2.2.2.2.2.2.2 = false → y = (x.2.2.2.1, x.1, x.2.1, x.2.2.1)))
    ?_ ?_ _ _ h
  · exact key.1 rfl nov' bound' notBad nov0
  · rintro ⟨xa, xp, xw, xo, xc, xg, xh, xgo⟩ x' y hb hR
    dsimp only at hb
    cases xgo with
    | false =>
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.fork_arm_loop.body at hb
      exact absurd (Result.ok_injective (iteB_f rfl hb)) (by simp)
    | true =>
      refine ⟨fun _ novy boundy nb nov0 => ?_, fun hg => absurd hg (by simp)⟩
      rcases fork_body_true hb with ⟨hm, e⟩ | ⟨c, a1, p1, w1, cr, ca, hp, e⟩ |
        ⟨i, ps1, ar1, ps2, w1, hops1, hi, hbind, ⟨t, a, hblk, e⟩ | ⟨hblk, e⟩⟩ <;> cases e
      · have hy := hR.2 rfl
        subst hy
        exact ⟨List.prefix_refl _, fun s pend kept inv => ⟨xg, rfl, by subst hm; exact pend, kept, inv⟩⟩
      · have hy := hR.2 rfl
        subst hy
        exact absurd rfl (nb c)
      · have nov1 := arm_block_next_nov dec hblk
        obtain ⟨pY, semY⟩ := hR.1 rfl novy boundy nb nov1
        have bound1 : (absArena ar1).length + 4 < NONE := by have := pY.length_le; simp only at this; omega
        obtain ⟨pI, semI⟩ := arm_iter runtime code names rowsAll noCaught literals hnames uniq pscope pterm
          struct dsafe dec ainv hpre hi hbind hblk nov0 bound1
        refine ⟨pI.trans pY, fun s pend kept inv => ?_⟩
        obtain ⟨p', k', i'⟩ := semI s pend kept inv
        exact semY s p' k' i'
      · have hy := hR.2 rfl
        subst hy
        obtain ⟨pI, cl⟩ := arm_iter_closed runtime code names rowsAll noCaught literals hnames uniq pscope
          dsafe dec ainv hi hbind hblk nov0 novy boundy
        exact ⟨pI, fun s pend _ inv => (cl s pend inv).elim⟩
  · rintro ⟨xa, xp, xw, xo, xc, xg, xh, xgo⟩ y hb
    dsimp only at hb
    cases xgo with
    | false =>
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.fork_arm_loop.body at hb
      have e := ControlFlow.done.inj (Result.ok_injective (iteB_f rfl hb))
      exact ⟨fun hg => absurd hg (by simp), fun _ => e.symm⟩
    | true =>
      exfalso
      rcases fork_body_true hb with ⟨-, e⟩ | ⟨_, _, _, _, _, _, _, e⟩ |
        ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, e⟩ | ⟨_, e⟩⟩ <;> cases e


/-! ## The fork's own `Branch` -/

/-- A `Goto` with a condition comes from a `Branch`. -/
theorem term_goto_branch {blk : ssa.SsaBlock} {ops : alloc.vec.Vec U32} {cond : U32}
    {edges : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)}
    (hts : BeamcCore.CertCheck.ssa_sym.ssa.term_sym blk.term ops.deref =
      ok (BeamcCore.CertCheck.ssa_sym.ssa.TermSym.Goto cond edges))
    (hc : cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE) :
    ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2 := by
  have teq0 := term_sym_eq hts
  cases hterm : blk.term <;> rw [hterm] at teq0 <;> simp only [absTermSym, termSym] at teq0 <;>
    first
      | exact ⟨_, _, _, _, _, rfl⟩
      | (exfalso; exact hc (UScalar.eq_of_val_eq (by rw [none_val]; exact (TermSym.goto.inj teq0).1)))
      | (exfalso; simp at teq0)

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **The value the source branches on**: at a `Branch` whose operands the walk interned, in a safe
state, the condition node denotes a `Bool`. -/
theorem branch_cond_value (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {b : Usize} {ar ar1 : ssa_sym.sym.Arena} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {E : Env} {s : State World} {blk : ssa.SsaBlock}
    (rows : RowsAt names code m f base entry link b.val)
    (hb : f.blocks.val[b.val]? = some blk)
    {uses : alloc.vec.Vec ssa.ValId} {ops : alloc.vec.Vec U32} {cond : U32}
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
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s)
    (hc : cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE) :
    cond.val < (absArena ar1).length ∧ ∃ cb, denote (absArena ar1) E cond.val = some (.bool cb) := by
  obtain ⟨c, t1, a1, t2, a2, hbr⟩ := term_goto_branch hts hc
  have hj : (∃ d a, blk.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2 :=
    .inr ⟨_, _, _, _, _, hbr⟩
  have dom := term_scoped pterm reach hb hj hu
  obtain ⟨pre01, wf1, inA, ops'⟩ := syms_args hs nov1 bound1 hn env
    (fun u hu' => dom u (by simpa using hu')) wf
  rw [BeamcProofs.Ssa.deref_val, term_uses_jb hj hu] at ops'
  have inS : ∀ x ∈ ops.val.map (·.val), x < (absArena ar1).length :=
    fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact inA y hy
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
    rw [hbr] at htb ⊢
    simp only [termBlockExt, termExt, Option.map_eq_some_iff] at htb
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
  rw [hbr] at teq
  simp only [absTermSym, termSym, TermSym.goto.injEq] at teq
  obtain ⟨hcv, hLs⟩ := teq
  have cin : cond.val < (absArena ar1).length := by
    rw [hcv]; unfold arg
    cases h : (ops.val.map (·.val))[0]? with
    | none =>
      exfalso
      have hl := List.Forall₂.length_eq ops'
      rw [hbr] at hl
      simp at h
      simp [h, termOperands] at hl
    | some x => simpa [h] using inS x (List.mem_of_getElem? h)
  have cne : cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE := fun h => by
    rw [h, none_val] at cin; omega
  have cnv : cond.val ≠ NONE := fun h => cne (UScalar.eq_of_val_eq (by rw [h, none_val]))
  refine ⟨cin, ?_⟩
  cases hd0 : denote (absArena ar1) E cond.val with
  | none => simp [cnv, hd0] at nost
  | some v =>
    cases v <;> first | exact ⟨_, rfl⟩ | (simp [cnv, hd0] at nost)


/-! ## What an arm does to the walk state: only `env`, `decided` and `next_dec` move -/

def Shaped (ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  (∃ e d n, ps' = { ps with env := e, decided := d, next_dec := n }) ∧ ps.decided.val <+: ps'.decided.val

theorem shaped_refl (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Shaped ps ps := ⟨⟨ps.env, ps.decided, ps.next_dec, rfl⟩, List.prefix_refl _⟩

theorem shaped_trans {a b c : BeamcCore.CertCheck.certcheck_mach.path_check.P} (h1 : Shaped a b) (h2 : Shaped b c) : Shaped a c := by
  obtain ⟨⟨e, d, n, rfl⟩, p1⟩ := h1
  obtain ⟨⟨e', d', n', rfl⟩, p2⟩ := h2
  exact ⟨⟨e', d', n', rfl⟩, p1.trans p2⟩

theorem shaped_row {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {b k : Usize} {pre_len : U32} {pre_env : Slice U32} {w w' : U64}
    (row : BeamcCore.CertCheck.certcheck_mach.path_check.arm_row ar f px ps b k pre_len pre_env w = ok (none, ar', ps', w')) : Shaped ps ps' := by
  obtain ⟨blk, ins, hb, hk, ⟨-, -, rfl⟩ | ⟨uses, args, ar1, s3, ar2, vi, i1, hu, hs, nov1, hn,
    hq, nov2, hd, hne, -, -, eff⟩⟩ := arm_row_none row
  · exact shaped_refl _
  · rcases eff with ⟨-, -, -, hps⟩ | ⟨-, ps1, w0, w1, v, hdec, ov3, hv, -, hps⟩
    · exact ⟨⟨_, _, _, hps⟩, by rw [hps]; try exact List.prefix_refl _⟩
    · obtain ⟨n, rfl⟩ := arm_decide_shape hdec
      refine ⟨⟨_, _, _, hps⟩, ?_⟩
      rw [hps]
      show ps.decided.val <+: v.val
      rw [BeamcProofs.Ssa.push_ok _ _ _ hv]
      exact List.prefix_append _ _

theorem shaped_rows {f : ssa.SsaFunction} {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize}
    {pre_len : U32} {pre_env : Slice U32} :
    ∀ {k st k' st'}, ArmRows f px b pre_len pre_env k st k' st' → Shaped st.2.1 st'.2.1 := by
  intro k st k' st' run
  induction run with
  | refl => exact shaped_refl _
  | step kk hk row rest ih => exact shaped_trans (shaped_row row) ih

theorem shaped_term {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {b : Usize} {w w' : U64} {t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_term ar f px ps b w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep.Next t a, ar', ps', w')) : Shaped ps ps' := by
  obtain ⟨blk', uses, ops, ar1, cond, edges, e, arm, hb', hj, hu, hs, nov1, hn, hts, he, het, hav, eff⟩ :=
    arm_term_next h
  rcases eff with ⟨hc, rfl, rfl⟩ | ⟨hc, hl2, ps1, v, hdec, ov3, hv, rfl⟩
  · exact shaped_refl _
  · obtain ⟨n, rfl⟩ := arm_decide_shape hdec
    refine ⟨⟨_, _, _, rfl⟩, ?_⟩
    show ps.decided.val <+: v.val
    rw [BeamcProofs.Ssa.push_ok _ _ _ hv]
    exact List.prefix_append _ _

theorem shaped_bind {ar : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {pre_env : Slice U32} {pre_len t : U32} {a : Slice U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_bind ar f ps pre_env pre_len t a = ok (true, ps')) : Shaped ps ps' := by
  obtain ⟨tblk, htb, hlen, hps, -⟩ := arm_bind_spec h
  exact ⟨⟨_, _, _, hps⟩, by rw [hps]; try exact List.prefix_refl _⟩

theorem shaped_row_closed {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {b k : Usize} {pre_len : U32} {pre_env : Slice U32} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_row ar f px ps b k pre_len pre_env w = ok (some BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep.Closed, ar', ps', w'))
 :
    Shaped ps ps' ∧ ar'.overflow = false := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.arm_row at h
  bindv h as sb with hsb
  obtain ⟨lt1, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  bindv h as ins with hins
  bindv h as work1 with _hh3
  bindv h as b1 with hb1
  cases hb1v : b1
  case true => exact absurd (iteB_t hb1v h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_f hb1v h
  bindv h as uses with hu
  bindv h as ⟨args, ar1⟩ with hs
  bad_if ar1.overflow as ov1 in h
  bindv h as bn with hn
  bad_if bn as hbn in h
  bindv h as ⟨s3, ar2⟩ with hq
  bad_if ar2.overflow as ov2 in h
  bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hl1 in h
  obtain ⟨⟨vi, i1⟩, hd⟩ := len_one (by rw [hl1]; decide)
  bindv h as ⟨vi', i1'⟩ with hx
  have e0 := Prod.mk.inj (idx0 hd hx)
  rw [e0.1, e0.2] at h
  bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
  bindv h as ⟨k1, okk⟩ with hk1
  cases hokk : okk
  case false => exact absurd (iteB_f hokk h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t hokk h
  rw [hokk] at hk1
  bindv h as b3 with hb3
  cases hb3v : b3
  case false =>
    replace h := iteB_f hb3v h
    bindv h as b4 with hb4
    bad_if b4 as hb4v in h
    bindv h as ⟨b5, ww⟩ with _hh4
    cases hb5 : b5
    case false => exact absurd (iteB_f hb5 h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t hb5 h
    bindv h as work2 with _hh5
    bindv h as i2 with hi2
    bindv h as ⟨x, back⟩ with hm
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t hb3v h
  bindv h as ⟨⟨val, closed⟩, ar3, ps1, work2⟩ with hdec
  bad_if ar3.overflow as ov3 in h
  cases hcl : closed
  case false =>
    replace h := iteB_f hcl h
    bindv h as b4 with hb4
    bad_if b4 as hb4v in h
    bindv h as v with hv
    bindv h as b5 with hb5
    bad_if b5 as hb5v in h
    bindv h as ⟨b6, ww⟩ with _hh6
    cases hb6 : b6
    case false => exact absurd (iteB_f hb6 h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t hb6 h
    bindv h as work3 with _hh7
    bindv h as i2 with hi2
    bindv h as ⟨x, back⟩ with hm
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t hcl h
  have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl, rfl, -⟩ := e
  obtain ⟨n, hn⟩ := arm_decide_shape hdec
  exact ⟨⟨⟨_, _, n, hn⟩, by rw [hn]; try exact List.prefix_refl _⟩, ov3⟩

theorem shaped_term_closed {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_term ar f px ps b w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep.Closed, ar', ps', w'))
 :
    Shaped ps ps' ∧ ar'.overflow = false := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.arm_term at h
  bindv h as sb with hsb
  bindv h as ⟨tt, jb⟩ with hjb
  cases hjbv : jb
  case false => exact absurd (iteB_f hjbv h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t hjbv h
  bindv h as uses with hu
  bindv h as ⟨ops, ar1⟩ with hs
  bad_if ar1.overflow as ov1 in h
  bindv h as bn with hn
  bad_if bn as hbn in h
  bindv h as ts with hts
  cases ts with
  | Goto cond edges =>
    dsimp only at h
    by_cases hc : cond = BeamcCore.CertCheck.ssa_sym.sym.NONE
    · replace h := iteP_t hc h
      bad_if (alloc.vec.Vec.len edges != 1#usize) as hl in h
      bindv h as ⟨bi, v⟩ with hx
      bindv h as v1 with hv1
      exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    · replace h := iteP_f hc h
      bad_if (alloc.vec.Vec.len edges != 2#usize) as hl in h
      bindv h as ⟨⟨val, closed⟩, ar2, ps1, work1⟩ with hdec
      bad_if ar2.overflow as ov2 in h
      cases hcl : closed
      case false =>
        replace h := iteB_f hcl h
        rcases val with _ | bv
        · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
        dsimp only at h
        cases bv
        · replace h := iteB_f rfl h
          bindv h as v with hv
          bindv h as ⟨bi, v1⟩ with hx
          bindv h as v2 with hv2
          exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
        · replace h := iteB_t rfl h
          bindv h as v with hv
          bindv h as ⟨bi, v1⟩ with hx
          bindv h as v2 with hv2
          exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
      replace h := iteB_t hcl h
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl, -⟩ := e
      obtain ⟨n, hn⟩ := arm_decide_shape hdec
      exact ⟨⟨⟨_, _, n, hn⟩, by rw [hn]; try exact List.prefix_refl _⟩, ov2⟩
  | _ => exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')

theorem shaped_block {E : Env} {Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop} (dec : ArmDecideSound E Inv)
    {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {pre_len : U32}
    {pre_env : Slice U32} {w w' : U64} {r : BeamcCore.CertCheck.certcheck_mach.path_check.ArmStep}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_block ar f px ps b pre_len pre_env w = ok (r, ar', ps', w'))
    (hr : r = .Closed ∨ ∃ t a, r = .Next t a) : Shaped ps ps' ∧ ar'.overflow = false := by
  obtain ⟨blkd, hb, k, st, rows, fin⟩ := arm_block_spec h
  have s1 := shaped_rows rows
  rcases fin with ⟨-, term⟩ | ⟨kk, -, hrow⟩ <;> rcases hr with rfl | ⟨t, a, rfl⟩
  · exact ⟨shaped_trans s1 (shaped_term_closed term).1, (shaped_term_closed term).2⟩
  · exact ⟨shaped_trans s1 (shaped_term term), (arm_term_next_facts dec term).1⟩
  · exact ⟨shaped_trans s1 (shaped_row_closed hrow).1, (shaped_row_closed hrow).2⟩
  · exact (arm_row_next_false hrow).elim

/-- **An arm** (not `Bad`) moves only `env`, `decided` and `next_dec`. -/
theorem shaped_fork_arm {E : Env} {Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop} (dec : ArmDecideSound E Inv)
    {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64} {start merge pre_len : U32}
    {pre_env : Slice U32} {args : alloc.vec.Vec U32} {out : BeamcCore.CertCheck.certcheck_mach.path_check.ArmOut}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.fork_arm ar f px ps start args merge pre_len pre_env w = ok (out, ar', ps', w'))
    (notBad : ∀ c, out ≠ .Bad c) (nov0 : ar.overflow = false) : Shaped ps ps' ∧ ar'.overflow = false := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.fork_arm
    BeamcCore.CertCheck.certcheck_mach.path_check.fork_arm_loop at h
  have key := BeamcProofs.Opt.Escape.loop_success _
    (fun (x : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 × BeamcCore.CertCheck.certcheck_mach.path_check.ArmOut × U32 × alloc.vec.Vec U32 × Usize × Bool) =>
      (x.2.2.2.2.2.2.2 = false ∧ ∃ c, x.2.2.2.1 = .Bad c) ∨ (Shaped ps x.2.1 ∧ x.1.overflow = false))
    (fun (y : BeamcCore.CertCheck.certcheck_mach.path_check.ArmOut × ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64) => (∃ c, y.1 = .Bad c) ∨ (Shaped ps y.2.2.1 ∧ y.2.1.overflow = false))
    ?_ ?_ _ _ (.inr ⟨shaped_refl ps, nov0⟩) h
  · rcases key with ⟨c, hc⟩ | hs
    · exact absurd hc (notBad c)
    · exact hs
  · rintro ⟨xa, xp, xw, xo, xc, xg, xh, xgo⟩ x' inv hb
    dsimp only at hb inv
    cases xgo with
    | false =>
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.fork_arm_loop.body at hb
      exact absurd (Result.ok_injective (iteB_f rfl hb)) (by simp)
    | true =>
      have sx : Shaped ps xp ∧ xa.overflow = false := by
        rcases inv with ⟨h1, -⟩ | h1
        · cases h1
        · exact h1
      rcases fork_body_true hb with ⟨-, e⟩ | ⟨c, a1, p1, w1, cr, ca, hp, e⟩ |
        ⟨i, ps1, ar1, ps2, w1, hops1, hi, hbind, ⟨t, a, hblk, e⟩ | ⟨hblk, e⟩⟩ <;> cases e
      · exact .inr sx
      · exact .inl ⟨rfl, c, rfl⟩
      · have hb2 := shaped_block dec hblk (.inr ⟨t, a, rfl⟩)
        exact .inr ⟨shaped_trans sx.1 (shaped_trans (shaped_bind hbind) hb2.1), hb2.2⟩
      · have hb2 := shaped_block dec hblk (.inl rfl)
        exact .inr ⟨shaped_trans sx.1 (shaped_trans (shaped_bind hbind) hb2.1), hb2.2⟩
  · rintro ⟨xa, xp, xw, xo, xc, xg, xh, xgo⟩ y inv hb
    dsimp only at hb inv
    cases xgo with
    | false =>
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.fork_arm_loop.body at hb
      have e := ControlFlow.done.inj (Result.ok_injective (iteB_f rfl hb))
      subst e
      rcases inv with ⟨-, c, hc⟩ | h1
      · exact .inl ⟨c, hc⟩
      · exact .inr h1
    | true =>
      exfalso
      rcases fork_body_true hb with ⟨-, e⟩ | ⟨_, _, _, _, _, _, _, e⟩ |
        ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, e⟩ | ⟨_, e⟩⟩ <;> cases e

/-- `cut_decided` changes only `decided`. -/
theorem cut_decided_shape {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {n : Usize}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.cut_decided ps n = ok ps') :
    ∃ d, ps' = { ps with decided := d } ∧ d.val = ps.decided.val.take n.val := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.cut_decided at h
  bindv h as ⟨ps1, v⟩ with hl
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.cut_decided_loop at hl
  have key := BeamcProofs.Opt.Escape.loop_success _
    (fun (x : alloc.vec.Vec (U32 × Bool) × Usize) => x.1.val = ps.decided.val.take x.2.val ∧ x.2.val ≤ n.val)
    (fun (y : BeamcCore.CertCheck.certcheck_mach.path_check.P × alloc.vec.Vec (U32 × Bool)) => y.1 = ps ∧ y.2.val = ps.decided.val.take n.val)
    ?_ ?_ _ _ ⟨by simp [alloc.vec.Vec.new], by simp⟩ hl
  · obtain ⟨k1, k2⟩ := key
    simp only at k1 k2
    have e := Result.ok_injective h
    subst k1
    exact ⟨v, e.symm, k2⟩
  · rintro ⟨v1, i1⟩ x' ⟨hv1, hi1⟩ hb
    dsimp only at hb hv1 hi1
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.cut_decided_loop.body at hb
    dsimp only at hb
    split at hb
    · rename_i hlt
      split at hb
      · rename_i hlt2
        bindv hb as p with hp
        bindv hb as v2 with hv2
        bindv hb as i2 with hi2
        have e := ControlFlow.cont.inj (Result.ok_injective hb)
        subst e
        obtain ⟨lt, hpe⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hp
        have i2v := BeamcProofs.Ssa.add1_ok _ _ hi2
        have hlt' : i1.val < n.val := hlt
        refine ⟨?_, by simp only; omega⟩
        simp only
        rw [BeamcProofs.Ssa.push_ok _ _ _ hv2, hv1, i2v, hpe, List.take_add_one, List.getElem?_eq_getElem lt]
        rfl
      · exact absurd (Result.ok_injective hb) (by simp)
    · exact absurd (Result.ok_injective hb) (by simp)
  · rintro ⟨v1, i1⟩ y ⟨hv1, hi1⟩ hb
    dsimp only at hb hv1 hi1
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.cut_decided_loop.body at hb
    dsimp only at hb
    split at hb
    · rename_i hlt
      split at hb
      · bindv hb as p with hp
        bindv hb as v2 with hv2
        bindv hb as i2 with hi2
        exact absurd (Result.ok_injective hb) (by simp)
      · rename_i hge
        rw [← ControlFlow.done.inj (Result.ok_injective hb)]
        refine ⟨rfl, ?_⟩
        simp only
        have hge' : ¬ i1.val < ps.decided.val.length := hge
        rw [hv1, List.take_of_length_le (by omega), List.take_of_length_le (by have : i1.val < n.val := hlt; omega)]
    · rename_i hge
      rw [← ControlFlow.done.inj (Result.ok_injective hb)]
      refine ⟨rfl, ?_⟩
      simp only
      have hge' : ¬ i1.val < n.val := hge
      have : i1.val = n.val := by omega
      rw [hv1, this]


/-! ## `src_fork`, decomposed -/

theorem allM_eq_true : ∀ (l1 l2 : List U32), l1.length = l2.length →
    List.allM (fun p : U32 × U32 => (ok (decide (p.1 = p.2)) : Result Bool)) (l1.zip l2) = ok true → l1 = l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 hl _; cases l2 with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons x t ih =>
    intro l2 hl h
    cases l2 with
    | nil => simp at hl
    | cons y u =>
      by_cases hxy : x = y
      · subst hxy
        simp [List.allM] at h
        rw [ih u (by simpa using hl) h]
      · simp [List.allM, hxy] at h
        exact absurd (Result.ok_injective h) Bool.false_ne_true

theorem vec_eq_true {a b : alloc.vec.Vec U32}
    (h : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 a b = ok true) : a.val = b.val := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq at h
  split at h
  · rename_i hl
    have h' : List.allM (fun p : U32 × U32 => (ok (decide (p.1 = p.2)) : Result Bool)) (a.val.zip b.val) = ok true := by
      simpa [core.cmp.PartialEqU32] using h
    exact allM_eq_true _ _ hl h'
  · simp at h

/-- **`src_fork` accepted** (`Edge merge x`), in its pieces. -/
theorem src_fork_spec {ar arM : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps pR : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {w wM : U64}
    {t : ssa.BlockId} {x : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_fork ar f px ps b w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge t x, arM, pR, wM)) :
    ∃ blk uses ops ar1 cond edges ps1 merge v e0 ar2 ps2 w1 a0 ps3 v4 e1 ps4 w2 a1 pre_len,
      f.blocks.val[b.val]? = some blk ∧
      BeamcCore.CertCheck.ssa.verify.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (ops, ar1) ∧ ar1.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.has_none ops.deref = ok false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.next_dec ps px = ok (some (BeamcCore.CertCheck.certfmt.Decision.Fork merge), ps1) ∧
      BeamcCore.CertCheck.ssa_sym.ssa.term_sym blk.term ops.deref =
        ok (BeamcCore.CertCheck.ssa_sym.ssa.TermSym.Goto cond edges) ∧
      cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE ∧ t = merge ∧
      alloc.vec.Vec.push ps1.decided (cond, true) = ok v ∧ edges.val[0]? = some e0 ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.fork_arm ar1 f px { ps1 with decided := v } e0.1 e0.2 merge pre_len ps1.env.deref w =
        ok (a0, ar2, ps2, w1) ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.cut_decided { ps2 with env := ps1.env } (alloc.vec.Vec.len ps1.decided) = ok ps3 ∧
      alloc.vec.Vec.push ps3.decided (cond, false) = ok v4 ∧ edges.val[1]? = some e1 ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.fork_arm ar2 f px { ps3 with decided := v4 } e1.1 e1.2 merge pre_len ps1.env.deref w1 =
        ok (a1, arM, ps4, w2) ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.cut_decided { ps4 with env := ps1.env } (alloc.vec.Vec.len ps1.decided) = ok pR ∧
      arM.overflow = false ∧
      ((a0 = .Merge x ∧ (a1 = .Closed ∨ ∃ y, a1 = .Merge y ∧
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 x y = ok true)) ∨
       (a0 = .Closed ∧ a1 = .Merge x)) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_fork at h
  bindv h as sb with hsb
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have hb : f.blocks.val[b.val]? = some (f.blocks.val[b.val]'lt) := List.getElem?_eq_getElem lt
  generalize f.blocks.val[b.val]'lt = blk at hb h
  bindv h as uses with hu
  try dsimp only at h
  bindv h as ⟨ops, ar1⟩ with hs
  bad_if ar1.overflow as ov1 in h
  bindv h as bn with hn
  bad_if bn as hbn in h
  rw [hbn] at hn
  bindv h as ⟨o, ps1⟩ with hnd
  rcases o with _ | d
  · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  cases d with
  | Fork merge =>
    try dsimp only at h
    bindv h as ts with hts
    cases ts with
    | Goto cond edges =>
      try dsimp only at h
      by_cases hc : cond = BeamcCore.CertCheck.ssa_sym.sym.NONE
      · exact absurd (iteP_t hc h) (fun e => by have e' := Result.ok_injective e; simp at e')
      replace h := iteP_f hc h
      bad_if (alloc.vec.Vec.len edges != 2#usize) as hl in h
      bindv h as pre_env with hpe
      rw [clone_u32] at hpe
      cases Result.ok_injective hpe
      bindv h as pre_len with hpl
      bindv h as v with hv
      bindv h as ⟨bi, v1⟩ with hx0
      bindv h as v2 with hv2
      rw [clone_u32] at hv2
      cases Result.ok_injective hv2
      bindv h as ⟨a0, ar2, ps2, w1⟩ with harm0
      bindv h as v3 with hv3
      rw [clone_u32] at hv3
      cases Result.ok_injective hv3
      bindv h as ps3 with hcut0
      bindv h as v4 with hv4
      bindv h as ⟨bi1, v5⟩ with hx1
      bindv h as v6 with hv6
      rw [clone_u32] at hv6
      cases Result.ok_injective hv6
      bindv h as ⟨a1, ar3, ps4, w2⟩ with harm1
      bindv h as ps5 with hcut1
      bad_if ar3.overflow as ov3 in h
      bindv h as ⟨w3, same⟩ with hsame
      cases hsm : same
      · exact absurd (iteB_f hsm h) (fun e => by have e' := Result.ok_injective e; simp at e')
      replace h := iteB_t hsm h
      obtain ⟨lt0, ex0⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx0
      obtain ⟨lt1, ex1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx1
      have he0 : edges.val[0]? = some (bi, v1) := by rw [ex0]; exact List.getElem?_eq_getElem lt0
      have he1 : edges.val[1]? = some (bi1, v5) := by rw [ex1]; exact List.getElem?_eq_getElem lt1
      cases a0 with
      | Merge x0 =>
        cases a1 with
        | Merge y0 =>
          try dsimp only at h
          bindv h as b2 with hb2
          cases hb2v : b2
          · exact absurd (iteB_f hb2v h) (fun e => by have e' := Result.ok_injective e; simp at e')
          replace h := iteB_t hb2v h
          rw [hb2v] at hb2
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge.injEq] at e
          obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := e
          exact ⟨blk, uses, ops, ar1, cond, edges, ps1, merge, v, (bi, v1), ar2, ps2, w1, _, ps3, v4, (bi1, v5), ps4, w2, _, pre_len, hb, hu, hs, ov1, hn, hnd, hts, hc, rfl, hv, he0, harm0, hcut0, hv4, he1, harm1, hcut1, ov3, .inl ⟨rfl, .inr ⟨y0, rfl, hb2⟩⟩⟩
        | Closed =>
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge.injEq] at e
          obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := e
          exact ⟨blk, uses, ops, ar1, cond, edges, ps1, merge, v, (bi, v1), ar2, ps2, w1, _, ps3, v4, (bi1, v5), ps4, w2, _, pre_len, hb, hu, hs, ov1, hn, hnd, hts, hc, rfl, hv, he0, harm0, hcut0, hv4, he1, harm1, hcut1, ov3, .inl ⟨rfl, .inl rfl⟩⟩
        | Bad c => exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
      | Closed =>
        cases a1 with
        | Merge y0 =>
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq, BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge.injEq] at e
          obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := e
          exact ⟨blk, uses, ops, ar1, cond, edges, ps1, merge, v, (bi, v1), ar2, ps2, w1, _, ps3, v4, (bi1, v5), ps4, w2, _, pre_len, hb, hu, hs, ov1, hn, hnd, hts, hc, rfl, hv, he0, harm0, hcut0, hv4, he1, harm1, hcut1, ov3, .inr ⟨rfl, rfl⟩⟩
        | Closed => exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
        | Bad c => exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
      | Bad c => exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    | _ => exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  | _ => exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')


/-! ## `fork_sound` -/

theorem wf_of_prefix' {pre ar : Arena} (h : pre <+: ar) (wf : ar.WF) : pre.WF := by
  intro j o a b hj
  have hlt : j < pre.length := by
    rcases hj with hj | hj <;> exact (List.getElem?_eq_some_iff.mp hj).1
  rw [← getElem?_of_prefix h hlt] at hj
  exact wf j o a b hj

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **The fork's own edge, pending**: from the `Branch` of the fork block, along edge `arm` whose
value the condition denotes, into its target with whatever binds its parameters. -/
theorem fork_start_pend (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {b : Usize} {ar ar1 arS : ssa_sym.sym.Arena} {ps q : BeamcCore.CertCheck.certcheck_mach.path_check.P} {E : Env} {s : State World} {blk : ssa.SsaBlock}
    (rows : RowsAt names code m f base entry link b.val)
    (hb : f.blocks.val[b.val]? = some blk)
    {uses : alloc.vec.Vec ssa.ValId} {ops : alloc.vec.Vec U32} {cond : U32}
    {edges : alloc.vec.Vec (ssa.BlockId × alloc.vec.Vec U32)} {arm : U32} {e : ssa.BlockId × alloc.vec.Vec U32}
    (hu : BeamcCore.CertCheck.ssa.verify.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses)
    (hs : BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (ops, ar1))
    (nov1 : ar1.overflow = false)
    (hn : BeamcCore.CertCheck.certcheck_mach.path_check.has_none ops.deref = ok false)
    (hts : BeamcCore.CertCheck.ssa_sym.ssa.term_sym blk.term ops.deref =
      ok (BeamcCore.CertCheck.ssa_sym.ssa.TermSym.Goto cond edges))
    (hc : cond ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE)
    (he : edges.val[arm.val]? = some e)
    (hq : envOf q = envOf ps) (hqr : q.readable = ps.readable)
    (p1S : absArena ar1 <+: absArena arS) (wfS : (absArena arS).WF) (novS : arS.overflow = false)
    (bS : (absArena arS).length + 4 < NONE)
    (condv : denote (absArena arS) E cond.val = some (.bool (decide (arm = 0#u32))))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + blk.instrs.val.length)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, blk.instrs.val.length))
    (wf : (absArena ar).WF)
    (uniq : UniqueDefs f) (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, blk.instrs.val.length))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s)
    (struct : BeamcProofs.Ssa.StructOK f) (dsafe : DstSafe f) :
    Pend runtime code m base f entry E s arS q e.1 e.2 := by
  intro ps'' bs
  obtain ⟨c, t1, a1, t2, a2, hbr⟩ := term_goto_branch hts hc
  have hj : (∃ d a, blk.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2 :=
    .inr ⟨_, _, _, _, _, hbr⟩
  obtain ⟨s1, tr, hstep, er, md, pc, env1, wf1, rc⟩ :=
    edge_step_core runtime code names rows hb hj hu hs nov1 hn hts he rfl rfl
      ⟨p1S, fun _ => wfS, hq, hqr, fun _ _ => .inr condv⟩ bs at_ env wf novS bS uniq pterm reach safe
      struct dsafe
  exact ⟨s1, tr ++ [], .step hstep (.refl _), by rw [List.append_nil]; exact er, md, pc, env1, wf1, rc,
    safeFrom_next safe hstep⟩

theorem shaped_readable {a b : BeamcCore.CertCheck.certcheck_mach.path_check.P} (h : Shaped a b) :
    b.readable = a.readable := by
  obtain ⟨⟨e, d, n, rfl⟩, -⟩ := h
  rfl

theorem vec_ext {a b : alloc.vec.Vec U32} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr 1; exact Slice.ext _ _ h

theorem prefix_take_eq {l1 l2 : List (U32 × Bool)} {x : U32 × Bool} (h : l1 ++ [x] <+: l2) :
    l2.take l1.length = l1 := by
  obtain ⟨t, rfl⟩ := h
  simp

theorem dec0 : decide ((0#u32 : U32) = 0#u32) = true := by first | decide | rfl | simp
theorem dec1 : decide ((1#u32 : U32) = 0#u32) = false := by first | decide | rfl | simp

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- Block parameters are distinct, from `UniqueDefs`. -/
theorem params_nodup_of_uniq {f : ssa.SsaFunction} (uniq : UniqueDefs f) :
    ∀ (b : Nat) (tb : ssa.SsaBlock), f.blocks.val[b]? = some tb → tb.params.val.Nodup := by
  intro b tb ht
  have tmem : tb ∈ f.blocks.val := List.mem_of_getElem? ht
  have sub : List.Sublist (BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions tb)
      (f.blocks.val.flatMap BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions) := by
    unfold List.flatMap
    exact List.sublist_flatten_of_mem (List.mem_map_of_mem tmem)
  have := uniq.sublist sub
  unfold BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions at this
  exact (List.nodup_append.mp this).1

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **`fork_sound`** (`RULES.md` §6): at a src `Branch` whose certificate decision is `Fork merge`,
`src_fork` accepted (`Edge merge x`) and `merge`'s parameters bound on the restored environment
(`bind_params f pR merge x = pM`): the source, whichever arm it takes, reaches row 0 of `merge` with
`EnvDenote` on `pM` over the final arena; the walk state after the fork differs from the one before
only in `next_dec` (the environment and the decided facts are restored).

Named premises: `dec` (B3's `derive_sound` for an arm's decisions), `ainv` (the run invariant over an
arm's rows, terminators and bindings), `invStart` (the run invariant at an arm's start: the fork's
state with the arm's assumption added, true on the path taken), `wfM` (the final arena is well
formed, src-side `Arena.WF`: `arena_facts_ok` gives the "operands below" half only; the "first operand
not `NONE`" half is the OPEN row `ARENA-SRC-WF`). Block parameters being distinct follows from `uniq`
(`params_nodup_of_uniq`).

For `Inv` = `DecJ E J` (the decided facts true, and any `Shaped`-invariant `J`, in use source 1's
literals and source 4's facts true), `decJ_armInv` and `decJ_invStart` discharge `ainv` and
`invStart`, leaving `dec` = B3's `derive_sound` with Γ = source 1 + source 3 + source 4; and
`decJ_merge` gives it back at `merge` from the conclusion's `Shaped ps pR` and
`pR.decided = ps.decided`. -/
theorem fork_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {bF : Usize}
    {ar arM : ssa_sym.sym.Arena} {ps pR pM : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w wM : U64} {t : ssa.BlockId}
    {x : alloc.vec.Vec U32} {E : Env} {s : State World} {blk : ssa.SsaBlock}
    {Inv : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (rowsAll : ∀ b : Nat, BeamcProofs.Opt.Extracted.Sroa.PReach f (b, 0) → RowsAt names code m f base entry link b)
    (noCaught : ∀ (b : Nat) (blk : ssa.SsaBlock) (ins : ssa.SsaInstr), f.blocks.val[b]? = some blk → ins ∈ blk.instrs.val → NoCaughtEdge f base ins)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (uniq : UniqueDefs f) (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f)
    (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f) (struct : BeamcProofs.Ssa.StructOK f)
    (dsafe : DstSafe f)
    (dec : ArmDecideSound E Inv) (ainv : ∀ pre_len pre_env, ArmInv E f px pre_len pre_env Inv)
    (invStart : ∀ (a : ssa_sym.sym.Arena) (q : BeamcCore.CertCheck.certcheck_mach.path_check.P) (c : U32) (bv : Bool),
      absArena ar <+: absArena a → Shaped ps q → q.env = ps.env →
      q.decided.val = ps.decided.val ++ [(c, bv)] → denote (absArena a) E c.val = some (.bool bv) →
      ∀ z, absArena a <+: absArena z → Inv z q)
    (hb : f.blocks.val[bF.val]? = some blk) (rows : RowsAt names code m f base entry link bF.val)
    (fork : BeamcCore.CertCheck.certcheck_mach.path_check.src_fork ar f px ps bF w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge t x, arM, pR, wM))
    (hbind : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f pR t x.deref = ok (true, pM))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base bF.val + blk.instrs.val.length)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (bF.val, blk.instrs.val.length))
    (wf : (absArena ar).WF) (wfM : (absArena arM).WF)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (bF.val, blk.instrs.val.length))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s)
    (bound : (absArena arM).length + 4 < NONE) :
    ∃ s' tr, ResSteps runtime code s tr s' ∧ eraseRuntimeEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena arM) E f entry pM s'.frame.regs (t.val, 0) ∧ (absArena arM).WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, 0) ∧ absArena ar <+: absArena arM ∧
      Shaped ps pR ∧ pR.env = ps.env ∧ pR.decided.val = ps.decided.val := by
  have pnodup := params_nodup_of_uniq uniq
  obtain ⟨blk', uses, ops, ar1, cond, edges, ps1, merge, v, e0, ar2, ps2, w1, a0, ps3, v4, e1, ps4, w2, a1,
    pre_len, hb', hu, hs, ov1, hn, hnd, hts, hc, ht, hv, he0, harm0, hcut0, hv4, he1, harm1, hcut1, ovM, outc⟩ :=
    src_fork_spec fork
  subst ht
  rw [hb] at hb'
  cases hb'
  have nb0 : ∀ c, a0 ≠ .Bad c := by
    rcases outc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> intro c hc' <;> cases hc'
  have nb1 : ∀ c, a1 ≠ .Bad c := by
    rcases outc with ⟨-, rfl | ⟨y, rfl, -⟩⟩ | ⟨-, rfl⟩ <;> intro c hc' <;> cases hc'
  obtain ⟨n0, rfl⟩ := next_dec_shape hnd
  obtain ⟨sh0, ov2⟩ := shaped_fork_arm dec harm0 nb0 ov1
  obtain ⟨sh1, -⟩ := shaped_fork_arm dec harm1 nb1 ov2
  obtain ⟨d3, rfl, hd3⟩ := cut_decided_shape hcut0
  obtain ⟨dR, hpR, hdR⟩ := cut_decided_shape hcut1
  -- the decided facts at each arm's start, and after
  have hvv := BeamcProofs.Ssa.push_ok _ _ _ hv
  have hv4v := BeamcProofs.Ssa.push_ok _ _ _ hv4
  have lenv : (alloc.vec.Vec.len ps.decided).val = ps.decided.val.length := by simp [alloc.vec.Vec.len]
  have d3v : d3.val = ps.decided.val := by
    rw [hd3]
    have pre := sh0.2
    simp only at pre hvv
    rw [hvv] at pre
    simp only at lenv ⊢
    rw [lenv]
    exact prefix_take_eq pre
  have dRv : dR.val = ps.decided.val := by
    rw [hdR]
    have pre := sh1.2
    simp only at pre hv4v
    rw [hv4v, d3v] at pre
    simp only at lenv ⊢
    rw [lenv]
    exact prefix_take_eq pre
  -- arenas
  let pre_env := ps.env.deref
  have hpre : (ps.env.deref).val = pR.env.val := by
    rw [hpR]; simp [BeamcProofs.Ssa.deref_val]
  obtain ⟨pA1, sem1⟩ := fork_arm_sound runtime code names rowsAll noCaught literals hnames uniq pscope pterm
    struct dsafe dec (ainv _ _) hpre harm1 ovM bound nb1 ov2
  have b2 : (absArena ar2).length + 4 < NONE := by have := pA1.length_le; omega
  obtain ⟨pA0, sem0⟩ := fork_arm_sound runtime code names rowsAll noCaught literals hnames uniq pscope pterm
    struct dsafe dec (ainv _ _) hpre harm0 ov2 b2 nb0 ov1
  have b1 : (absArena ar1).length + 4 < NONE := by have := pA0.length_le; omega
  have pre01 : absArena ar <+: absArena ar1 := by
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.syms at hs
    exact syms_loop_prefix ar ar _ _ _ _ (fun _ _ => List.prefix_refl _) hs ov1 (by omega)
  have pM2 := pA0.trans pA1
  have wf1 := wf_of_prefix' pM2 wfM
  have wf2 := wf_of_prefix' pA1 wfM
  obtain ⟨cin, cb, hcb⟩ := branch_cond_value runtime code names rows hb hu hs ov1 hn hts at_ env wf (by omega)
    pterm reach safe hc
  -- the conclusion's frame
  obtain ⟨⟨e2, d2, n2, rfl⟩, -⟩ := sh0
  obtain ⟨⟨e4, d4, n4, rfl⟩, -⟩ := sh1
  have frame : Shaped ps pR ∧ pR.env = ps.env ∧ pR.decided.val = ps.decided.val := by
    rw [hpR]
    exact ⟨⟨⟨ps.env, dR, n4, rfl⟩, by show ps.decided.val <+: dR.val; rw [dRv]⟩, rfl, dRv⟩
  have keptS : ∀ q : BeamcCore.CertCheck.certcheck_mach.path_check.P, q.readable = ps.readable → q.env = ps.env → Kept pR q := by
    intro q hr he
    refine ⟨⟨by rw [hr, shaped_readable frame.1], fun v y h _ => ?_⟩, ?_⟩
    · unfold envOf at h ⊢; rw [frame.2.1] at h; rw [he]; exact h
    · unfold envOf; rw [he, frame.2.1]
  -- the merge: from a pending edge into it, after either arm
  have finish : ∀ (arA : ssa_sym.sym.Arena) (pA : BeamcCore.CertCheck.certcheck_mach.path_check.P), absArena arA <+: absArena arM →
      Pend runtime code m base f entry E s arA pA t x →
      Kept pR pA →
      ∃ s' tr, ResSteps runtime code s tr s' ∧ eraseRuntimeEvents tr = [] ∧
        s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
        EnvDenote (absArena arM) E f entry pM s'.frame.regs (t.val, 0) ∧ (absArena arM).WF ∧
        BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, 0) := by
    intro arA pA pAM pend kept
    obtain ⟨pA', bA, -⟩ := bindSpec_exists hbind kept.2
    obtain ⟨s', tr, steps, er, md, pc, envA, -, rc, -⟩ := pend pA' bA
    have envM := envDenote_merge' kept.1 (pnodup t.val) bA hbind envA
    exact ⟨s', tr, steps, er, md, pc, envDenote_prefix envM pAM, wfM, rc⟩
  cases cb with
  | true =>
    -- the source takes arm 0
    have pend0 := fork_start_pend runtime code names (q := { { ps with next_dec := n0 } with decided := v })
      (arm := 0#u32) rows hb hu hs ov1 hn hts hc he0 rfl rfl (List.prefix_refl _) wf1 ov1 b1
      (by rw [hcb, dec0]) at_ env wf uniq pterm reach safe struct dsafe
    have inv0 := invStart ar1 { { ps with next_dec := n0 } with decided := v } cond true pre01
      ⟨⟨ps.env, v, n0, rfl⟩, by show ps.decided.val <+: v.val; rw [hvv]; exact List.prefix_append _ _⟩ rfl
      (by simpa using hvv) hcb
    obtain ⟨a, ha, pendA, keptA, -⟩ := sem0 s pend0 (keptS _ rfl rfl) inv0
    have hax : a = x := by
      rcases outc with ⟨h0, -⟩ | ⟨h0, -⟩
      · rw [h0] at ha; cases ha; rfl
      · rw [h0] at ha; cases ha
    subst hax
    obtain ⟨s', tr, steps, er, md, pc, envM, wfM', rc⟩ := finish ar2 _ pA1 pendA keptA
    exact ⟨s', tr, steps, er, md, pc, envM, wfM', rc, pre01.trans pM2, frame⟩
  | false =>
    -- the source takes arm 1
    have hcb2 : denote (absArena ar2) E cond.val = some (.bool false) := by
      rw [denote_prefix E pA0 _ cin]; exact hcb
    have pend1 := fun q (hq : envOf q = envOf ps) (hqr : q.readable = ps.readable) =>
      fork_start_pend runtime code names (q := q)
      (arm := 1#u32) rows hb hu hs ov1 hn hts hc he1 hq hqr pA0 wf2 ov2 b2
      (by rw [hcb2, dec1]) at_ env wf uniq pterm reach safe struct dsafe
    have hq1d : v4.val = ps.decided.val ++ [(cond, false)] := by simpa [d3v] using hv4v
    have inv1 := invStart ar2 _ cond false (pre01.trans pA0)
      ⟨⟨ps.env, v4, n2, rfl⟩, by show ps.decided.val <+: v4.val; rw [hq1d]; exact List.prefix_append _ _⟩ rfl
      hq1d hcb2
    obtain ⟨a, ha, pendA, keptA, -⟩ := sem1 s (pend1 _ rfl rfl) (keptS _ rfl rfl) inv1
    have hax : a = x := by
      rcases outc with ⟨-, h1 | ⟨y, h1, hxy⟩⟩ | ⟨-, h1⟩
      · rw [h1] at ha; cases ha
      · rw [h1] at ha
        cases ha
        exact (vec_ext (vec_eq_true hxy)).symm
      · rw [h1] at ha; cases ha; rfl
    subst hax
    obtain ⟨s', tr, steps, er, md, pc, envM, wfM', rc⟩ := finish _ _ (List.prefix_refl _) pendA keptA
    exact ⟨s', tr, steps, er, md, pc, envM, wfM', rc, pre01.trans pM2, frame⟩

/-! ## The premises can hold together: `Inv` = the decided facts are true, and `J`

`fork_sound`'s named premises `dec`, `ainv` and `invStart` are about one `Inv`. Here they are
instantiated with `DecJ E J`: every fact on `decided` holds in the strong form (`DecTrue`), and `J`,
any predicate an arm cannot break (`Shaped`-invariant: an arm moves only `env`, `decided` and
`next_dec`). In use `J` is "source 1's path literals (`lit_at`) and source 4's `facts` are true",
the rest of `derive_run`'s Γ. `ainv` and `invStart` are proved for every such `J` (`invStart` from
the walk's own `DecJ` at the fork), and `decJ_merge` gives it back at `merge`; for this `Inv` the
only premise left is `dec`, `derive_sound` with Γ = source 1 + source 3 + source 4. -/

/-- **Every decided fact is true** (strong form) in arena `a`. -/
def DecTrue (E : Env) (a : ssa_sym.sym.Arena) (q : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  ∀ (c : U32) (bv : Bool), (c, bv) ∈ q.decided.val →
    denoteFails (absArena a) E c.val = some bv ∨ denote (absArena a) E c.val = some (.bool bv)

/-- The instance: the decided facts are true, and `J`. -/
def DecJ (E : Env) (J : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop) (a : ssa_sym.sym.Arena) (q : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  DecTrue E a q ∧ J a q

theorem denoteFails_lt' {ar : Arena} {E : Env} {i : Nat} {b : Bool} (h : denoteFails ar E i = some b) :
    i < ar.length := by
  unfold denoteFails at h
  cases hx : ar[i]? with
  | none => rw [hx] at h; simp at h
  | some n => exact (List.getElem?_eq_some_iff.mp hx).1

/-- A true fact stays true as the arena grows. -/
theorem fact_mono {E : Env} {a z : ssa_sym.sym.Arena} (pz : absArena a <+: absArena z) {c : U32} {bv : Bool}
    (h : denoteFails (absArena a) E c.val = some bv ∨ denote (absArena a) E c.val = some (.bool bv)) :
    denoteFails (absArena z) E c.val = some bv ∨ denote (absArena z) E c.val = some (.bool bv) :=
  h.imp (fun h => by rw [denoteFails_prefix E pz (denoteFails_lt' h)]; exact h)
    (fun h => by rw [denote_prefix E pz _ (denote_lt h)]; exact h)

/-- `DecTrue` over a step that keeps `decided` or pushes one true fact onto it. -/
theorem decTrue_step {E : Env} {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    (pre : absArena ar <+: absArena ar')
    (d : ps'.decided.val = ps.decided.val ∨ ∃ x, ps'.decided.val = ps.decided.val ++ [x])
    (pt : PushTrue E ar' ps ps') (inv : ∀ z, absArena ar <+: absArena z → DecTrue E z ps) :
    ∀ z, absArena ar' <+: absArena z → DecTrue E z ps' := by
  intro z pz c bv hm
  rcases d with d | ⟨x, d⟩
  · rw [d] at hm; exact inv z (pre.trans pz) c bv hm
  · rw [d, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact inv z (pre.trans pz) c bv hm
    · exact fact_mono pz (pt c bv d)

/-- **`ainv` holds for `DecJ E J`** (given `dec`, which only supplies that arenas grow), for any `J`
an arm step cannot break. -/
theorem decJ_armInv {E : Env} {f : ssa.SsaFunction} {px : BeamcCore.CertCheck.certfmt.PathExt}
    {pre_len : U32} {pre_env : Slice U32} {J : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (jshape : ∀ a q q', Shaped q q' → J a q → J a q') (dec : ArmDecideSound E (DecJ E J)) :
    ArmInv E f px pre_len pre_env (DecJ E J) where
  row := by
    intro ar ps b k w ar' ps' w' row nov bound pt inv
    have pre := arm_row_prefix dec row nov bound
    refine fun z pz => ⟨decTrue_step pre ?_ pt (fun z hz => (inv z hz).1) z pz,
      jshape _ _ _ (shaped_row row) (inv z (pre.trans pz)).2⟩
    obtain ⟨blk, ins, hb, hk, ⟨-, -, rfl⟩ | ⟨uses, args, ar1, s3, ar2, vi, i1, hu, hs, nov1, hn,
      hq, nov2, hd, hne, -, -, eff⟩⟩ := arm_row_none row
    · exact .inl rfl
    · rcases eff with ⟨-, -, -, hps⟩ | ⟨-, ps1, w0, w1, v, hdec, -, hv, -, hps⟩
      · exact .inl (by rw [hps])
      · obtain ⟨n, rfl⟩ := arm_decide_shape hdec
        exact .inr ⟨_, by rw [hps]; exact BeamcProofs.Ssa.push_ok _ _ _ hv⟩
  term := by
    intro ar ps b w t a ar' ps' w' term nov bound pt inv
    have pre := (arm_term_next_facts dec term).2.2.2 bound
    refine fun z pz => ⟨decTrue_step pre ?_ pt (fun z hz => (inv z hz).1) z pz,
      jshape _ _ _ (shaped_term term) (inv z (pre.trans pz)).2⟩
    obtain ⟨blk', uses, ops, ar1, cond, edges, e, arm, hb', hj, hu, hs, nov1, hn, hts, he, het, hav, eff⟩ :=
      arm_term_next term
    rcases eff with ⟨-, -, rfl⟩ | ⟨-, -, ps1, v, hdec, -, hv, rfl⟩
    · exact .inl rfl
    · obtain ⟨n, rfl⟩ := arm_decide_shape hdec
      exact .inr ⟨_, BeamcProofs.Ssa.push_ok _ _ _ hv⟩
  bind := by
    intro ar ps t a ps' bind inv z pz
    refine ⟨fun c bv hm => ?_, jshape _ _ _ (shaped_bind bind) (inv z pz).2⟩
    obtain ⟨-, -, -, hps, -⟩ := arm_bind_spec bind
    rw [hps] at hm
    exact (inv z pz).1 c bv hm

/-- **`invStart` holds for `DecJ E J`**, given the walk's own `DecJ` at the fork. -/
theorem decJ_invStart {E : Env} {ar : ssa_sym.sym.Arena} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {J : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (jshape : ∀ a q q', Shaped q q' → J a q → J a q')
    (h0 : ∀ z, absArena ar <+: absArena z → DecJ E J z ps) :
    ∀ (a : ssa_sym.sym.Arena) (q : BeamcCore.CertCheck.certcheck_mach.path_check.P) (c : U32) (bv : Bool),
      absArena ar <+: absArena a → Shaped ps q → q.env = ps.env →
      q.decided.val = ps.decided.val ++ [(c, bv)] → denote (absArena a) E c.val = some (.bool bv) →
      ∀ z, absArena a <+: absArena z → DecJ E J z q := by
  intro a q c bv pa sh _ d hc z pz
  refine ⟨fun c' bv' hm => ?_, jshape _ _ _ sh (h0 z (pa.trans pz)).2⟩
  rw [d, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | e
  · exact (h0 z (pa.trans pz)).1 c' bv' hm
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact fact_mono pz (.inr hc)

/-- **`DecJ` at `merge`**: `fork_sound` restores `decided` (`pR.decided = ps.decided`), returns
`Shaped ps pR` and `ar <+: arM`, so the walk's `DecJ` at the fork holds after it, on every larger
arena. -/
theorem decJ_merge {E : Env} {ar arM : ssa_sym.sym.Arena} {ps pR : BeamcCore.CertCheck.certcheck_mach.path_check.P} {J : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (jshape : ∀ a q q', Shaped q q' → J a q → J a q')
    (h0 : ∀ z, absArena ar <+: absArena z → DecJ E J z ps) (pre : absArena ar <+: absArena arM)
    (sh : Shaped ps pR) (d : pR.decided.val = ps.decided.val) :
    ∀ z, absArena arM <+: absArena z → DecJ E J z pR := by
  intro z pz
  refine ⟨fun c bv hm => ?_, jshape _ _ _ sh (h0 z (pre.trans pz)).2⟩
  rw [d] at hm
  exact (h0 z (pre.trans pz)).1 c bv hm

end BeamcProofs.SsaSym.Ext

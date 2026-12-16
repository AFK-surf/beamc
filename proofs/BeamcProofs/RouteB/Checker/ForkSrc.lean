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

/-- `arm_decide` moves only the decision cursor. -/
theorem arm_decide_shape {ar ar' : ssa_sym.sym.Arena} {px : BeamcCore.CertCheck.certfmt.PathExt}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {c : U32} {w w' : U64} {r : Option Bool × Bool}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.arm_decide ar px ps c w = ok (r, ar', ps', w')) :
    ∃ n, ps' = { ps with next_dec := n } := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.arm_decide at h
  bindv h as ⟨o, ps1⟩ with hnd
  obtain ⟨n, rfl⟩ := next_dec_shape hnd
  refine ⟨n, ?_⟩
  rcases o with _ | d
  · okinj h; exact e.2.2.1.symm
  · bindv h as ⟨ar1, w1, st⟩ with hd
    rcases st with _ | st
    · okinj h; exact e.2.2.1.symm
    · dsimp only at h
      split at h
      · okinj h; exact e.2.2.1.symm
      split at h
      · okinj h; exact e.2.2.1.symm
      bindv h as b1 with -
      split at h
      · okinj h; exact e.2.2.1.symm
      bindv h as b2 with -
      split at h <;> (okinj h; exact e.2.2.1.symm)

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
  bindv h as ins with hins
  bindv h as work1 with -
  bindv h as b1 with hb1
  obtain ⟨lt1, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  obtain ⟨lt2, hi⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hins
  refine ⟨_, ins, List.getElem?_eq_getElem lt1, by rw [hi]; exact List.getElem?_eq_getElem lt2, ?_⟩
  clear hsb hins hi
  cases hb1v : b1
  case true =>
    replace h := iteB_t hb1v h
    okinj h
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
  subst hbn
  bindv h as ⟨s3, ar2⟩ with hq
  bad_if ar2.overflow as ov2 in h
  bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hl1 in h
  obtain ⟨⟨vi, i1⟩, hd⟩ := len_one (by rw [hl1]; decide)
  bindv h as ⟨vi', i1'⟩ with hx
  cases idx0 hd hx
  bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
  refine ⟨uses, args, ar1, s3, ar2, vi, i1, hu, hs, ov1, hn, hq, ov2, hd, hne, ?_⟩
  bindv h as ⟨k1, okk⟩ with hk1
  bad_if okk as hokk in h
  subst hokk
  bindv h as b3 with hb3
  have keq : ∀ (x y : BeamcCore.Opt.ssa_sym.ssa.Kind) (c : Bool),
      BeamcCore.CertCheck.ssa_sym.ssa.Kind.Insts.CoreCmpPartialEqKind.eq x y = ok c → c = decide (x = y) := by
    intro x y c hc
    unfold BeamcCore.CertCheck.ssa_sym.ssa.Kind.Insts.CoreCmpPartialEqKind.eq at hc
    cases x <;> cases y <;> simp_all [read_discriminant] <;> decide
  cases hkind : s3.kind <;> rw [hkind] at hk1 <;>
    simp only [Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, and_false] at hk1
  case Pure =>
    subst hk1
    have b3f : b3 = false := by rw [keq _ _ _ hb3]; decide
    subst b3f
    replace h := iteB_f rfl h
    bindv h as b4 with hb4
    bad_if b4 as hb4v in h
    subst hb4v
    bindv h as ⟨b5, ww⟩ with -
    cases hb5 : b5
    case false => exact absurd (iteB_f hb5 h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t hb5 h
    bindv h as work2 with -
    bindv h as i2 with hi2
    bindv h as ⟨x, back⟩ with hm
    okinj h
    obtain ⟨-, rfl, rfl, -⟩ := e
    exact ⟨⟨ps, rfl, hb4⟩, .inl ⟨rfl, rfl, envOf_index_mut i1 hi2 hm, rfl⟩⟩
  case Fallible =>
    obtain ⟨rfl, -⟩ := hk1
    have b3t : b3 = true := by rw [keq _ _ _ hb3]; decide
    subst b3t
    replace h := iteB_t rfl h
    bindv h as ⟨⟨val, closed⟩, ar3, ps1, work2⟩ with hdec
    bad_if ar3.overflow as ov3 in h
    bad_if closed as hcl in h
    subst hcl
    bindv h as b4 with hb4
    bad_if b4 as hb4v in h
    subst hb4v
    have hval : val = some false := by
      unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at hb4
      rcases val with _ | ⟨_ | _⟩ <;>
        simp_all [BeamcCore.CertCheck.core.option.Option.Insts.CoreCmpPartialEqOption,
          BeamcCore.CertCheck.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
          BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
          core.cmp.PartialEqBool, core.cmp.impls.PartialEqBool.eq, read_discriminant, liftFun2]
    subst hval
    bindv h as v with hv
    bindv h as b5 with hb5
    bad_if b5 as hb5v in h
    subst hb5v
    bindv h as ⟨b6, ww⟩ with -
    cases hb6 : b6
    case false => exact absurd (iteB_f hb6 h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t hb6 h
    bindv h as work3 with -
    bindv h as i2 with hi2
    bindv h as ⟨x, back⟩ with hm
    okinj h
    obtain ⟨-, rfl, rfl, -⟩ := e
    obtain ⟨n, rfl⟩ := arm_decide_shape hdec
    refine ⟨⟨_, rfl, hb5⟩, .inr ⟨rfl, _, work1, work2, v, hdec, ov3, hv, ?_, rfl⟩⟩
    have := envOf_index_mut (ps := { ps with next_dec := n }) i1 hi2 hm
    simpa [envOf] using this

end BeamcProofs.SsaSym.Ext

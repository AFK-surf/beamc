import BeamcProofs.CertCheck.SmfCurSound

-- ===== SmfStepSound.lean =====
/-!
# Bridging `SmfCur` branch transitions to `TagsSound`, `SizesSound`, and `StayRuns.smfFacts`

Connects:
- `SmfEnvSound` (`EnvInArena`, `smfFacts_nonbranch`, `smfStep_nonbranch`),
- `SmfCurSound` (`smf_take_branch_loop1_resolve`, `smf_take_branch_loop2_resolve`,
  `smf_take_branch_sound_at`, `smfFacts_of_sound`), and
- `SmfPrefixSound` (`PrefixAt`, `prefixSound_of_safe`)

so that a `Branch` step in `smfStep` produces `TagsSound`/`SizesSound` and preserves
`NodeFacts`, `ViewFacts`, and `RegionFacts`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfStepSound

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId)
open BeamcProofs.Spec
open BeamcProofs.Spec.FullMachine (State RegFile)
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot slot_injective operand blockPc instr edge Link)
open BeamcProofs.Top (SafeFrom)
open BeamcProofs.CertCheck.SrcMustFacts (TagsSound SizesSound OnlyFactsChanged src_must_facts_loop0_sound)
open BeamcProofs.CertCheck.SmfCurSound
  (resolveAlias nodeOrig smf_take_branch_loop1_resolve smf_take_branch_loop2_resolve smfFacts_of_sound)
open BeamcProofs.CertCheck.SmfEnvSound (EnvInArena smfFacts_nonbranch smfStep_nonbranch)
open BeamcProofs.CertCheck.SmfPrefixSound (PrefixAt prefixSound_of_safe)
open BeamcProofs.Ssa (bind_eq_ok)

/-- Agreement between `σ.frame.regs` and `ev ∘ nodeOrig ar` on every entry of `smf.env`. -/
def RegsAgreeSmf (entry : List ValId)
    (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ev : Std.U32 → Option FullVal)
    (env : List Std.U32)
    (regs : RegFile) : Prop :=
  ∀ (u : Std.U32) (w : Std.U32), env[u.val]? = some w →
    nodeOrig ar w ≠ ssa_sym.sym.NONE →
    ∀ v, ev (nodeOrig ar w) = some v → regs (slot entry u) = some v

/-- If `v` agrees with `σ.frame.regs` under `ev ∘ nodeOrig ar`, and `ia` resolves every `u < v.len`
to `nodeOrig ar v[u]`, then `PrefixAt` holds at `(next_blk, 0, ia)` provided `ev` maps out-of-range
indices and `NONE` to `none`. -/
theorem prefixAt_of_resolve {World : Type} {runtime : Runtime World} {p : Program}
    {m : Nat} {f : SsaFunction} {base : Nat} {entry : List ValId}
    {ev : Std.U32 → Option FullVal}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {v : List Std.U32}
    {ia : List (Std.U32 × Std.U32)}
    {next_blk : Nat}
    {σ : State World}
    (hmod : σ.currentModule = m)
    (hpc : σ.frame.point.pc = blockPc f base next_blk)
    (hsafe : SafeFrom (FullSsa.step runtime p) σ)
    (hres : ∀ (u : Std.U32) (w : Std.U32), v[u.val]? = some w → resolveAlias ia u = nodeOrig ar w)
    (hagree : ∀ (u : Std.U32) (w : Std.U32), v[u.val]? = some w →
      nodeOrig ar w ≠ ssa_sym.sym.NONE → ¬ BeamcProofs.SsaSym.Ext.RawId f u →
      ∀ val, ev (nodeOrig ar w) = some val → σ.frame.regs (slot entry u) = some val)
    (hhi : ∀ (u : Std.U32), v.length ≤ u.val → ¬ BeamcProofs.SsaSym.Ext.RawId f u →
      resolveAlias ia u = ssa_sym.sym.NONE ∨
      ∀ val, ev (resolveAlias ia u) = some val → σ.frame.regs (slot entry u) = some val) :
    PrefixAt runtime p m f base entry ev next_blk 0 ia := by
  refine ⟨σ, hmod, fun b hb => by simp [hpc], ?_, hsafe⟩
  intro u ov hrov hov_ne hnr val hval
  by_cases hlt : u.val < v.length
  · have hw : v[u.val]? = some v[u.val] := List.getElem?_eq_getElem hlt
    have hre := hres u v[u.val] hw
    rw [hre] at hrov
    subst hrov
    exact hagree u v[u.val] hw hov_ne hnr val hval
  · rcases hhi u (Nat.le_of_not_lt hlt) hnr with hnone | hok
    · rw [hnone] at hrov
      exact absurd hrov.symm hov_ne
    · rw [← hrov] at hval
      exact hok val hval

/-- `smf_take_branch` preserves `TagsSound` and `SizesSound` when the concrete `next_blk` entry
state `σ'` satisfies `PrefixAt` for `ia1` constructed by `smf_take_branch_loop1`/`loop2`. -/
theorem smf_take_branch_sound_of_prefixAt {World : Type} {runtime : Runtime World} {p : Program}
    {m : Nat} {f : SsaFunction} {base : Nat} {entry : List ValId} {link : Link}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {st0 st st' : certcheck_mach.MState}
    {smf smf' : certcheck_mach.path_check.SmfCur}
    {next_blk : Std.Usize} {next_args : Slice ValId} {took : Bool}
    {ev : Std.U32 → Option FullVal}
    (hraw_f : BeamcProofs.SsaSym.Ext.RawFlow f)
    (hnone : ev ssa_sym.sym.NONE = none)
    (hcode : ∀ blk idx (b : SsaBlock) (ins : BeamcCore.Opt.ssa.SsaInstr),
      f.blocks.val[blk]? = some b → b.instrs.val[idx]? = some ins →
      match ins with
      | .TupleGet .. | .ConsHead .. | .ConsTail ..
      | .RedsCheck .. | .HeapCheck .. | .Line ..
      | .ConstSmall .. | .ConstAtom .. | .ConstNil .. | .ConstFloatBits ..
      | .ConstLiteral .. | .BoxI64 .. | .MakeTuple .. =>
        ∃ b', instr f base entry ins link = some b' ∧ (p.blocks m)[blockPc f base blk + idx]? = some b'
      | .MakeCons d hd tl =>
        (p.blocks m)[blockPc f base blk + idx]? =
          some (.ext (.primitive .makeCons
            [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry hd,
             BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry tl]
            [BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d] none))
      | _ => True)
    (hterm : ∀ blk (b : SsaBlock) target args,
      f.blocks.val[blk]? = some b → b.term = .Jump target args →
      ∃ e, edge f base entry target args.val = some e ∧
        (p.blocks m)[blockPc f base blk + b.instrs.val.length]? =
          some (.control (.condBr (.constant (.bool true)) e e)))
    (htm : st.terms = st0.terms) (hraw : st.raw = st0.raw)
    (ht : TagsSound ar st0 ev st.tags.val)
    (hz : SizesSound ar st0 ev st.sizes.val)
    (hlen : smf.env.val.length ≤ ssa_sym.sym.NONE.val)
    (hbranch : ∀ (v : alloc.vec.Vec Std.U32) (vals : alloc.vec.Vec Std.U32)
        (ia : alloc.vec.Vec (Std.U32 × Std.U32)),
      v.val.length = smf.env.val.length →
      (∀ (u : Std.U32) w, v.val[u.val]? = some w → resolveAlias ia.val u = nodeOrig ar w) →
      (∀ (j : Nat) (w : Std.U32), vals.val[j]? = some w → w ≠ ssa_sym.sym.NONE →
        ∃ u : ValId, next_args.val[j]? = some u ∧ smf.env.val[u.val]? = some w) →
      PrefixAt runtime p m f base entry ev next_blk.val 0 ia.val)
    (h : certcheck_mach.path_check.smf_take_branch ar f pc st smf next_blk next_args =
      ok (took, ar', st', smf')) :
    ar' = ar ∧
    TagsSound ar st0 ev st'.tags.val ∧
    SizesSound ar st0 ev st'.sizes.val :=
  BeamcProofs.CertCheck.SmfCurSound.smf_take_branch_sound_at
    (prefixSound_of_safe runtime p m f base entry link ev hraw_f hnone
      (fun blk idx b ins hb hins => by
        cases ins <;> first | trivial | exact hcode blk idx b _ hb hins) hterm)
    htm hraw ht hz hlen hbranch h

/-- Any non-`Branch` event in `StayRuns.smfFacts` closes immediately in one step. -/
theorem smfFacts_of_nonbranch_ev
    {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {f : SsaFunction} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {npin : Nat → Option (BitVec 64)}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P}
    {st2 st3 : certcheck_mach.MState}
    {ev : certcheck_mach.Ev}
    {q q' : BeamcProofs.CertCheck.CutWalk.SmfState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    (hnb : ∀ a b c, ev ≠ certcheck_mach.Ev.Branch a b c)
    (hsmf : BeamcProofs.CertCheck.CutWalk.smfStep cfg ar ps st2 ev q st3 q')
    (hnf : BeamcProofs.CertCheck.FactDefs.NodeFacts ar st2 vn) :
    BeamcProofs.CertCheck.FactDefs.NodeFacts ar st3 vn ∧
      (∀ v, BeamcProofs.CertCheck.CutWalk.ViewFacts f Zn npin ar st2 v →
        BeamcProofs.CertCheck.CutWalk.ViewFacts f Zn npin ar st3 v) ∧
      (∀ E ρ,
        BeamcProofs.RouteB.Checker.MachInv.PathVal (BeamcProofs.RouteB.Checker.MachInv.wArena ar) E ρ →
        E.valNode = vn →
        BeamcProofs.CertCheck.Walk.Pinned npin ar.nodes.val.length ρ →
        BeamcProofs.CertCheck.LiveWalk.Cov E.live ar st2 →
        BeamcProofs.CertCheck.CutWalk.ViewFacts f Zn npin ar st2 E.view →
        (∀ a x, E.view.stable a = some x → a + 8 ≤ 2 ^ 64) →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st2 →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st3) := by
  have hisb : certcheck_mach.path_check.is_branch_event ev = ok false := by
    cases ev with
    | Barrier _ _ _ _ => rfl
    | Branch a b c => exact absurd rfl (hnb a b c)
    | Fails _ _ _ => rfl
    | Gc _ => rfl
    | End _ _ => rfl
    | Bad _ => rfl
  exact smfFacts_nonbranch (smfStep_nonbranch hisb hsmf).1 hnf

private theorem bind_ok_2 {α β γ} {x : Result (α × β)}
    {f : α → β → Result γ} {r : γ}
    (h : (do let (a, b) ← x; f a b) = ok r) :
    ∃ a b, x = ok (a, b) ∧ f a b = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b⟩, hx, h⟩ := h; exact ⟨a, b, hx, h⟩

private theorem bind_ok_3 {α β γ δ} {x : Result (α × β × γ)}
    {f : α → β → γ → Result δ} {r : δ}
    (h : (do let (a, b, c) ← x; f a b c) = ok r) :
    ∃ a b c, x = ok (a, b, c) ∧ f a b c = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b, c⟩, hx, h⟩ := h; exact ⟨a, b, c, hx, h⟩

private theorem bind_ok_4 {α β γ δ ε} {x : Result (α × β × γ × δ)}
    {f : α → β → γ → δ → Result ε} {r : ε}
    (h : (do let (a, b, c, d) ← x; f a b c d) = ok r) :
    ∃ a b c d, x = ok (a, b, c, d) ∧ f a b c d = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b, c, d⟩, hx, h⟩ := h; exact ⟨a, b, c, d, hx, h⟩

private theorem uadd1_val {x z : Std.Usize} (h : x + 1#usize = ok z) : z.val = x.val + 1 := by
  have e := UScalar.add_equiv x 1#usize
  rw [h] at e; simp at e; exact e.2.1

set_option maxHeartbeats 800000 in
/-- Invariant-carrying version of `SmfSound.advance_smf_after_branch_loop0_sound`:
threads a caller-supplied `Inv : Arena → SmfCur → Prop` through `instr_sym`, `Jump`, `justifies`,
and `smf_take_branch` so that `htake` may rely on both `Inv` and `justifies = ok (true, ...)`. -/
theorem advance_smf_after_branch_loop0_sound_inv
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P}
    {st0 st : certcheck_mach.MState}
    {smf : certcheck_mach.path_check.SmfCur} {work : Std.U64}
    {hops steps : Std.Usize} {pause : Bool}
    {ev : Std.U32 → Option FullVal}
    {Inv : BeamcCore.Opt.ssa_sym.sym.Arena → certcheck_mach.path_check.SmfCur → Prop}
    {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {st1 : certcheck_mach.MState}
    {bi idx dec : Std.Usize} {done1 : Bool} {env : alloc.vec.Vec Std.U32} {work1 : Std.U64}
    (hinv0 : Inv ar smf)
    (htm0 : st.terms = st0.terms) (hraw0 : st.raw = st0.raw)
    (ht0 : TagsSound ar st0 ev st.tags.val)
    (hz0 : SizesSound ar st0 ev st.sizes.val)
    (hinstr : ∀ a ins s isym a',
      certcheck_mach.path_check.instr_sym a f ins s = ok (isym, a') →
      a.nodes.val <+: a'.nodes.val)
    (hinv_grow : ∀ a a' sm, a.nodes.val <+: a'.nodes.val → Inv a sm → Inv a' sm)
    (hinv_done : ∀ a sm, Inv a sm → Inv a { sm with done := true })
    (hinv_step : ∀ a sm sm' blk b,
      Inv a sm → sm.done = false →
      pc.f_blocks.val[sm.bi.val]? = some blk → f.blocks.val[blk.val]? = some b →
      sm'.bi = sm.bi → sm'.idx.val = sm.idx.val + 1 → sm'.dec = sm.dec → sm'.done = false →
      Inv a sm')
    (hinv_jump : ∀ a sm sm' (blk : Std.U32) b target args,
      Inv a sm → sm.done = false →
      pc.f_blocks.val[sm.bi.val]? = some blk → f.blocks.val[blk.val]? = some b →
      b.term = .Jump target args →
      sm'.bi.val = sm.bi.val + 1 → sm'.idx = 0#usize → sm'.dec = sm.dec → sm'.done = false →
      Inv a sm')
    (hjust : ∀ a d cn fl w b a' w',
      certcheck_mach.path_check.justifies a ps px d cn fl w = ok (b, a', w') →
      a.nodes.val <+: a'.nodes.val)
    (htake : ∀ ar0 a s sm i7 s1 d cn fl w w' took a' s' sm',
      Inv ar0 sm →
      certcheck_mach.path_check.justifies ar0 ps px d cn fl w = ok (true, a, w') →
      s.terms = st0.terms → s.raw = st0.raw →
      TagsSound a st0 ev s.tags.val → SizesSound a st0 ev s.sizes.val →
      certcheck_mach.path_check.smf_take_branch a f pc s sm i7 s1 = ok (took, a', s', sm') →
      a.nodes.val <+: a'.nodes.val ∧ s'.terms = st0.terms ∧ s'.raw = st0.raw ∧
        TagsSound a' st0 ev s'.tags.val ∧ SizesSound a' st0 ev s'.sizes.val ∧ Inv a' sm')
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0 ar f pc px ps st smf work n0 hops steps pause =
      ok (ar1, st1, bi, idx, dec, done1, env, work1)) :
    ar.nodes.val <+: ar1.nodes.val ∧ st1.terms = st0.terms ∧ st1.raw = st0.raw ∧
      TagsSound ar1 st0 ev st1.tags.val ∧ SizesSound ar1 st0 ev st1.sizes.val ∧
      Inv ar1 { bi := bi, idx := idx, dec := dec, done := done1, env := env } := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState ×
        certcheck_mach.path_check.SmfCur × Std.U64 × Std.Usize × Std.Usize × Bool) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0.body f pc px ps n0
        x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun x => ar.nodes.val <+: x.1.nodes.val ∧ x.2.1.terms = st0.terms ∧ x.2.1.raw = st0.raw ∧
      TagsSound x.1 st0 ev x.2.1.tags.val ∧ SizesSound x.1 st0 ev x.2.1.sizes.val ∧
      Inv x.1 x.2.2.1)
    (fun r => ar.nodes.val <+: r.1.nodes.val ∧ r.2.1.terms = st0.terms ∧ r.2.1.raw = st0.raw ∧
      TagsSound r.1 st0 ev r.2.1.tags.val ∧ SizesSound r.1 st0 ev r.2.1.sizes.val ∧
      Inv r.1 { bi := r.2.2.1, idx := r.2.2.2.1, dec := r.2.2.2.2.1, done := r.2.2.2.2.2.1, env := r.2.2.2.2.2.2.1 })
    ?_ ?_ (ar, st, smf, work, hops, steps, pause) (ar1, st1, bi, idx, dec, done1, env, work1)
    ⟨List.prefix_refl _, htm0, hraw0, ht0, hz0, hinv0⟩ h
  · rintro ⟨a1, s1, sm1, w1, h1, sp1, p1⟩ ⟨a2, s2, sm2, w2, h2, sp2, p2⟩ ⟨hpre, htm, hraw, ht, hz, hinv⟩ step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0.body at step
    dsimp only at hpre htm hraw ht hz hinv step ⊢
    cases hdn : sm1.done
    · rw [hdn, if_neg Bool.false_ne_true] at step
      cases hp : p1
      · rw [hp, if_neg Bool.false_ne_true] at step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
        · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
            · have hr := ControlFlow.cont.inj (Result.ok_injective step)
              obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
              exact ⟨hpre, htm, hraw, ht, hz, hinv_done _ _ hinv⟩
            · rw [bind_eq_ok] at step; obtain ⟨i1, hi1, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨blk, hblk, step⟩ := step
              rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
              · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                exact ⟨hpre, htm, hraw, ht, hz, hinv_done _ _ hinv⟩
              · rw [bind_eq_ok] at step; obtain ⟨b, hb, step⟩ := step
                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                · rw [bind_eq_ok] at step; obtain ⟨steps1, -, step⟩ := step
                  rw [bind_eq_ok] at step; obtain ⟨ins, hins, step⟩ := step
                  cases ins <;>
                    (repeat' first
                      | (have hr := ControlFlow.cont.inj (Result.ok_injective step);
                         obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr;
                         first
                           | exact ⟨hpre, htm, hraw, ht, hz, hinv_done _ _ hinv⟩
                           | (have hi1_get : pc.f_blocks.val[sm1.bi.val]? = some i1 := by
                                have ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi1
                                rw [List.getElem?_eq_getElem hlt, heq]
                              have hblk_val : blk.val = i1.val := by
                                simp [lift] at hblk; subst hblk; simp
                              have hb_get : f.blocks.val[i1.val]? = some b := by
                                have ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
                                rw [← hblk_val, List.getElem?_eq_getElem hlt, heq]
                              exact ⟨hpre, htm, hraw, ht, hz,
                                hinv_step _ sm1 _ i1 b hinv hdn hi1_get hb_get rfl (by assumption) rfl rfl⟩))
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (obtain ⟨isym, a', his, step⟩ := bind_ok_2 step;
                         have hp' := hinstr _ _ _ _ _ his;
                         have hpre := hpre.trans hp';
                         have ht := BeamcProofs.CertCheck.SmfSound.TagsSound.mono_prefix hp' ht;
                         have hz := BeamcProofs.CertCheck.SmfSound.SizesSound.mono_prefix hp' hz;
                         have hinv := hinv_grow _ _ _ hp' hinv)
                      | (obtain ⟨_, _, -, step⟩ := bind_ok_2 step)
                      | (rw [bind_eq_ok] at step;
                         obtain ⟨x, hx, step⟩ := step; try (have := uadd1_val hx))
                      | (simp only at step))
                · generalize htm_eq : b.term = tm at step
                  cases tm
                  case Jump target args =>
                    rw [bind_eq_ok] at step; obtain ⟨next_blk, -, step⟩ := step
                    rw [bind_eq_ok] at step; obtain ⟨i4, -, step⟩ := step
                    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                    · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                      obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                      exact ⟨hpre, htm, hraw, ht, hz, hinv_done _ _ hinv⟩
                    · rw [bind_eq_ok] at step; obtain ⟨i6, -, step⟩ := step
                      rw [bind_eq_ok] at step; obtain ⟨i7, -, step⟩ := step
                      rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                      · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                        obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                        exact ⟨hpre, htm, hraw, ht, hz, hinv_done _ _ hinv⟩
                      · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                        · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                          obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                          exact ⟨hpre, htm, hraw, ht, hz, hinv_done _ _ hinv⟩
                        · rw [bind_eq_ok] at step; obtain ⟨sb, -, step⟩ := step
                          rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                          · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                            obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                            exact ⟨hpre, htm, hraw, ht, hz, hinv_done _ _ hinv⟩
                          · rw [bind_eq_ok] at step; obtain ⟨vals, -, step⟩ := step
                            rw [bind_eq_ok] at step; obtain ⟨v, -, step⟩ := step
                            rw [bind_eq_ok] at step; obtain ⟨i11, hi11, step⟩ := step
                            rw [bind_eq_ok] at step; obtain ⟨hops1, -, step⟩ := step
                            have hr := ControlFlow.cont.inj (Result.ok_injective step)
                            obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                            have hbi_eq : i11.val = sm1.bi.val + 1 := by
                              have e := UScalar.add_equiv sm1.bi 1#usize
                              rw [hi11] at e; simp at e; exact e.2.1
                            have hi1_get : pc.f_blocks.val[sm1.bi.val]? = some i1 := by
                              have ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi1
                              rw [List.getElem?_eq_getElem hlt, heq]
                            have hblk_val : blk.val = i1.val := by
                              simp [lift] at hblk; subst hblk; simp
                            have hb_get : f.blocks.val[i1.val]? = some b := by
                              have ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
                              rw [← hblk_val, List.getElem?_eq_getElem hlt, heq]
                            exact ⟨hpre, htm, hraw, ht, hz, by
                              simpa [hdn] using
                                hinv_jump a1 sm1 { sm1 with bi := i11, idx := 0#usize, done := false, env := v }
                                  i1 b target args hinv hdn hi1_get hb_get htm_eq hbi_eq rfl rfl rfl⟩
                  case Branch cond then_bb then_args else_bb else_args =>
                    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                    · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                      obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                      exact ⟨hpre, htm, hraw, ht, hz, hinv_done _ _ hinv⟩
                    · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                      · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                        obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                        exact ⟨hpre, htm, hraw, ht, hz, hinv_done _ _ hinv⟩
                      · rw [bind_eq_ok] at step; obtain ⟨arm, -, step⟩ := step
                        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                        · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                          obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                          exact ⟨hpre, htm, hraw, ht, hz, hinv_done _ _ hinv⟩
                        · rw [bind_eq_ok] at step; obtain ⟨i6, -, step⟩ := step
                          rw [bind_eq_ok] at step; obtain ⟨cond_node, -, step⟩ := step
                          rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                          · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                            obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                            exact ⟨hpre, htm, hraw, ht, hz, hinv_done _ _ hinv⟩
                          · rw [bind_eq_ok] at step; obtain ⟨d, -, step⟩ := step
                            obtain ⟨b1, ar1', work1', hj, step⟩ := bind_ok_3 step
                            have hjp := hjust _ _ _ _ _ _ _ _ hj
                            have hpre := hpre.trans hjp
                            have ht := BeamcProofs.CertCheck.SmfSound.TagsSound.mono_prefix hjp ht
                            have hz := BeamcProofs.CertCheck.SmfSound.SizesSound.mono_prefix hjp hz
                            rw [ite_eq_iff] at step; rcases step with ⟨hjtrue, step⟩ | ⟨_, step⟩
                            · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                              · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                                exact ⟨hpre, htm, hraw, ht, hz, hinv_done _ _ (hinv_grow _ _ _ hjp hinv)⟩
                              · rw [bind_eq_ok] at step; obtain ⟨b2, -, step⟩ := step
                                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                                · obtain ⟨ar2', st1', smf1', took, hbr, step⟩ := bind_ok_4 step
                                  have hjt : certcheck_mach.path_check.justifies a1 ps px d cond_node (decide (arm = 0#u32)) w1 =
                                      ok (true, ar1', work1') := by
                                    have hb1 : b1 = true := by simpa using hjtrue
                                    rw [hb1] at hj
                                    exact hj
                                  have hinv' : ar.nodes.val <+: ar2'.nodes.val ∧ st1'.terms = st0.terms ∧
                                      st1'.raw = st0.raw ∧ TagsSound ar2' st0 ev st1'.tags.val ∧
                                      SizesSound ar2' st0 ev st1'.sizes.val ∧ Inv ar2' smf1' := by
                                    rw [ite_eq_iff] at hbr
                                    rcases hbr with ⟨_, hbr⟩ | ⟨_, hbr⟩ <;>
                                      (rw [bind_eq_ok] at hbr; obtain ⟨i7, -, hbr⟩ := hbr;
                                       obtain ⟨t1, a3, s2m, sm2m, htb, hbr⟩ := bind_ok_4 hbr;
                                       have hr := Result.ok_injective hbr;
                                       obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr;
                                       obtain ⟨hp', htm', hraw', ht', hz', hinv_sm⟩ :=
                                         htake _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv hjt htm hraw ht hz htb;
                                       exact ⟨hpre.trans hp', htm', hraw', ht', hz', hinv_sm⟩)
                                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                                  · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                                    have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                    obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr; exact hinv'
                                  · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                    obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr; exact hinv'
                                · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                  obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                                  exact ⟨hpre, htm, hraw, ht, hz, hinv_done _ _ (hinv_grow _ _ _ hjp hinv)⟩
                            · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                              obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr
                              exact ⟨hpre, htm, hraw, ht, hz, hinv_grow _ _ _ hjp hinv⟩
                  all_goals
                    repeat' first
                      | (have hr := ControlFlow.cont.inj (Result.ok_injective step);
                         obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr;
                         first
                           | exact ⟨hpre, htm, hraw, ht, hz, hinv⟩
                           | exact ⟨hpre, htm, hraw, ht, hz, hinv_done _ _ hinv⟩)
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (rw [bind_eq_ok] at step;
                         first
                           | (obtain ⟨⟨_, _⟩, -, step⟩ := step)
                           | (obtain ⟨_, -, step⟩ := step))
          · nomatch Result.ok_injective step
        · nomatch Result.ok_injective step
      · rw [hp, if_pos rfl] at step; nomatch Result.ok_injective step
    · rw [hdn, if_pos rfl] at step; nomatch Result.ok_injective step
  · rintro ⟨a1, s1, sm1, w1, h1, sp1, p1⟩ r ⟨hpre, htm, hraw, ht, hz, hinv⟩ step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0.body at step
    dsimp only at hpre htm hraw ht hz hinv step ⊢
    cases hdn : sm1.done
    · rw [hdn, if_neg Bool.false_ne_true] at step
      cases hp : p1
      · rw [hp, if_neg Bool.false_ne_true] at step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
        · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
            · nomatch Result.ok_injective step
            · rw [bind_eq_ok] at step; obtain ⟨i1, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨blk, -, step⟩ := step
              rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
              · nomatch Result.ok_injective step
              · rw [bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                · rw [bind_eq_ok] at step; obtain ⟨steps1, -, step⟩ := step
                  rw [bind_eq_ok] at step; obtain ⟨ins, -, step⟩ := step
                  cases ins <;>
                    (repeat' first
                      | (cases (Result.ok_injective step))
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (obtain ⟨_, _, -, step⟩ := bind_ok_2 step)
                      | (rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step))
                · generalize b.term = tm at step
                  cases tm <;>
                    (repeat' first
                      | (cases (Result.ok_injective step))
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (obtain ⟨_, _, _, _, -, step⟩ := bind_ok_4 step)
                      | (obtain ⟨_, _, _, -, step⟩ := bind_ok_3 step)
                      | (obtain ⟨_, _, -, step⟩ := bind_ok_2 step)
                      | (rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step))
          · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr
            exact ⟨hpre, htm, hraw, ht, hz, by cases sm1; simp only at hdn; subst hdn; exact hinv⟩
        · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr
          exact ⟨hpre, htm, hraw, ht, hz, by cases sm1; simp only at hdn; subst hdn; exact hinv⟩
      · rw [hp, if_pos rfl] at step
        have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr
        exact ⟨hpre, htm, hraw, ht, hz, by cases sm1; simp only at hdn; subst hdn; exact hinv⟩
    · rw [hdn, if_pos rfl] at step
      have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr
      exact ⟨hpre, htm, hraw, ht, hz, by cases sm1; simp only at hdn; subst hdn; exact hinv⟩

end BeamcProofs.CertCheck.SmfStepSound

-- ===== SmfAdvanceSound.lean =====
/-!
# Wrapper soundness lemmas for `advance_smf_after_branch` and `maybe_advance_smf`

Connects `SmfStepSound.advance_smf_after_branch_loop0_sound_inv` through
`Arena.snapshot` and `maybe_advance_smf`'s cleanup loop so callers get
`TagsSound` / `SizesSound` / `st1.terms = st0.terms` / `st1.raw = st0.raw`
back in the original arena `ar`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfAdvanceSound

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId)
open BeamcProofs.Spec (FullVal)
open BeamcProofs.CertCheck.SrcMustFacts (TagsSound SizesSound)
open BeamcProofs.CertCheck.SmfStepSound (advance_smf_after_branch_loop0_sound_inv)
open BeamcProofs.Ssa (bind_eq_ok)

private theorem bind_ok_4 {α β γ δ ε} {x : Result (α × β × γ × δ)}
    {f : α → β → γ → δ → Result ε} {r : ε}
    (h : (do let (a, b, c, d) ← x; f a b c d) = ok r) :
    ∃ a b c d, x = ok (a, b, c, d) ∧ f a b c d = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b, c, d⟩, hx, h⟩ := h; exact ⟨a, b, c, d, hx, h⟩

/-- `TagsSound` shrinks back to an earlier prefix arena `ar` when every term in `st0.terms`
is already in bounds of `ar`. -/
theorem tagsSound_of_prefix_terms
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st0 : certcheck_mach.MState}
    {ev : Std.U32 → Option FullVal}
    {tags : List (Std.U32 × Std.U64)}
    (hpre : ar.nodes.val <+: ar1.nodes.val)
    (hterms : ∀ w ∈ st0.terms.val, w.val < ar.nodes.val.length)
    (ht : TagsSound ar1 st0 ev tags) :
    TagsSound ar st0 ev tags := by
  intro e he
  rcases ht e he with h0 | ⟨hmem, ov, hn, hne, hraw, hptag⟩
  · exact .inl h0
  · refine .inr ⟨hmem, ov, ?_, hne, hraw, hptag⟩
    have ⟨t, ht'⟩ := hpre
    rw [← ht', List.getElem?_append_left (hterms e.1 hmem)] at hn
    exact hn

/-- `SizesSound` shrinks back to an earlier prefix arena `ar` when every term in `st0.terms`
is already in bounds of `ar`. -/
theorem sizesSound_of_prefix_terms
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st0 : certcheck_mach.MState}
    {ev : Std.U32 → Option FullVal}
    {sizes : List (Std.U32 × Std.I64)}
    (hpre : ar.nodes.val <+: ar1.nodes.val)
    (hterms : ∀ w ∈ st0.terms.val, w.val < ar.nodes.val.length)
    (hz : SizesSound ar1 st0 ev sizes) :
    SizesSound ar st0 ev sizes := by
  intro e he
  rcases hz e he with h0 | ⟨hpos, hmem, ov, hn, hne, hraw, hsz⟩
  · exact .inl h0
  · refine .inr ⟨hpos, hmem, ov, ?_, hne, hraw, hsz⟩
    have ⟨t, ht'⟩ := hpre
    rw [← ht', List.getElem?_append_left (hterms e.1 hmem)] at hn
    exact hn

/-- `Arena.snapshot` returns an identical copy of the arena. -/
theorem arena_snapshot_eq {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : ssa_sym.sym.Arena.snapshot ar = ok ar') :
    ar' = ar := by
  unfold ssa_sym.sym.Arena.snapshot at h
  rw [bind_eq_ok] at h; obtain ⟨v, hv, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨v1, hv1, h⟩ := h
  have hr := Result.ok_injective h
  have hnodes : v = ar.nodes := by
    have hcl := BeamcProofs.Opt.FullPassSound.Fold.clone_vector
      ssa_sym.sym.Node.Insts.CoreCloneClone
      (fun n => by rfl) ar.nodes
    exact Result.ok_injective (hv.symm.trans hcl)
  have htable : v1 = ar.table := by
    have hcl := BeamcProofs.Opt.FullPassSound.Fold.clone_vector
      core.clone.CloneU32
      (fun _ => rfl) ar.table
    exact Result.ok_injective (hv1.symm.trans hcl)
  cases ar
  simp only [hnodes, htable] at hr
  exact hr.symm

/-- Wrapper around `SmfStepSound.advance_smf_after_branch_loop0_sound_inv`. -/
theorem advance_smf_after_branch_sound_inv
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P}
    {st0 st : certcheck_mach.MState}
    {smf : certcheck_mach.path_check.SmfCur} {work : Std.U64}
    {ev : Std.U32 → Option FullVal}
    {Inv : BeamcCore.Opt.ssa_sym.sym.Arena → certcheck_mach.path_check.SmfCur → Prop}
    {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {st1 : certcheck_mach.MState}
    {smf1 : certcheck_mach.path_check.SmfCur} {work1 : Std.U64}
    (hinv0 : Inv ar smf)
    (htm0 : st.terms = st0.terms) (hraw0 : st.raw = st0.raw)
    (ht0 : TagsSound ar st0 ev st.tags.val)
    (hz0 : SizesSound ar st0 ev st.sizes.val)
    (hinstr : ∀ a ins s isym a',
      certcheck_mach.path_check.instr_sym a f ins s = ok (isym, a') →
      a.nodes.val <+: a'.nodes.val)
    (hinv_grow : ∀ a a' sm, a.nodes.val <+: a'.nodes.val → Inv a sm → Inv a' sm)
    (hinv_done : ∀ a sm, Inv a sm → Inv a { sm with done := true })
    (hinv_step : ∀ a sm sm' blk b,
      Inv a sm → sm.done = false →
      pc.f_blocks.val[sm.bi.val]? = some blk → f.blocks.val[blk.val]? = some b →
      sm'.bi = sm.bi → sm'.idx.val = sm.idx.val + 1 → sm'.dec = sm.dec → sm'.done = false →
      Inv a sm')
    (hinv_jump : ∀ a sm sm' (blk : Std.U32) b target args,
      Inv a sm → sm.done = false →
      pc.f_blocks.val[sm.bi.val]? = some blk → f.blocks.val[blk.val]? = some b →
      b.term = .Jump target args →
      sm'.bi.val = sm.bi.val + 1 → sm'.idx = 0#usize → sm'.dec = sm.dec → sm'.done = false →
      Inv a sm')
    (hjust : ∀ a d cn fl w b a' w',
      certcheck_mach.path_check.justifies a ps px d cn fl w = ok (b, a', w') →
      a.nodes.val <+: a'.nodes.val)
    (htake : ∀ ar0 a s sm i7 s1 d cn fl w w' took a' s' sm',
      Inv ar0 sm →
      certcheck_mach.path_check.justifies ar0 ps px d cn fl w = ok (true, a, w') →
      s.terms = st0.terms → s.raw = st0.raw →
      TagsSound a st0 ev s.tags.val → SizesSound a st0 ev s.sizes.val →
      certcheck_mach.path_check.smf_take_branch a f pc s sm i7 s1 = ok (took, a', s', sm') →
      a.nodes.val <+: a'.nodes.val ∧ s'.terms = st0.terms ∧ s'.raw = st0.raw ∧
        TagsSound a' st0 ev s'.tags.val ∧ SizesSound a' st0 ev s'.sizes.val ∧ Inv a' sm')
    (h : certcheck_mach.path_check.advance_smf_after_branch ar f pc px ps st smf work =
      ok (ar1, st1, smf1, work1)) :
    ar.nodes.val <+: ar1.nodes.val ∧ st1.terms = st0.terms ∧ st1.raw = st0.raw ∧
      TagsSound ar1 st0 ev st1.tags.val ∧ SizesSound ar1 st0 ev st1.sizes.val ∧ Inv ar1 smf1 := by
  unfold certcheck_mach.path_check.advance_smf_after_branch at h
  dsimp only at h
  rw [bind_eq_ok] at h
  obtain ⟨⟨a', s', bi, idx, dec, dn, env', w'⟩, hlp, h⟩ := h
  have hr := Result.ok_injective h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj hr
  exact advance_smf_after_branch_loop0_sound_inv
    hinv0 htm0 hraw0 ht0 hz0 hinstr hinv_grow hinv_done hinv_step hinv_jump hjust htake hlp

/-- Soundness of `maybe_advance_smf` relative to the original arena `ar`:
when `code = VALID`, `is_branch_ev = true`, and `smf.done = false`, it runs
`advance_smf_after_branch` on an isolated snapshot of `ar`, shrinks `TagsSound` / `SizesSound`
back to `ar` using `hterms`, and leaves `terms` and `raw` untouched. -/
theorem maybe_advance_smf_sound_inv
    {code : Std.U8} {is_branch_ev : Bool}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P}
    {st0 st st' : certcheck_mach.MState}
    {smf smf' : certcheck_mach.path_check.SmfCur} {work work' : Std.U64}
    {ev : Std.U32 → Option FullVal}
    {Inv : BeamcCore.Opt.ssa_sym.sym.Arena → certcheck_mach.path_check.SmfCur → Prop}
    (hterms : ∀ w ∈ st0.terms.val, w.val < ar.nodes.val.length)
    (hinv0 : Inv ar smf)
    (htm0 : st.terms = st0.terms) (hraw0 : st.raw = st0.raw)
    (ht0 : TagsSound ar st0 ev st.tags.val)
    (hz0 : SizesSound ar st0 ev st.sizes.val)
    (hinstr : ∀ a ins s isym a',
      certcheck_mach.path_check.instr_sym a f ins s = ok (isym, a') →
      a.nodes.val <+: a'.nodes.val)
    (hinv_grow : ∀ a a' sm, a.nodes.val <+: a'.nodes.val → Inv a sm → Inv a' sm)
    (hinv_done : ∀ a sm, Inv a sm → Inv a { sm with done := true })
    (hinv_step : ∀ a sm sm' blk b,
      Inv a sm → sm.done = false →
      pc.f_blocks.val[sm.bi.val]? = some blk → f.blocks.val[blk.val]? = some b →
      sm'.bi = sm.bi → sm'.idx.val = sm.idx.val + 1 → sm'.dec = sm.dec → sm'.done = false →
      Inv a sm')
    (hinv_jump : ∀ a sm sm' (blk : Std.U32) b target args,
      Inv a sm → sm.done = false →
      pc.f_blocks.val[sm.bi.val]? = some blk → f.blocks.val[blk.val]? = some b →
      b.term = .Jump target args →
      sm'.bi.val = sm.bi.val + 1 → sm'.idx = 0#usize → sm'.dec = sm.dec → sm'.done = false →
      Inv a sm')
    (hjust : ∀ a d cn fl w b a' w',
      certcheck_mach.path_check.justifies a ps px d cn fl w = ok (b, a', w') →
      a.nodes.val <+: a'.nodes.val)
    (htake : ∀ ar0 a s sm i7 s1 d cn fl w w' took a' s' sm',
      Inv ar0 sm →
      certcheck_mach.path_check.justifies ar0 ps px d cn fl w = ok (true, a, w') →
      s.terms = st0.terms → s.raw = st0.raw →
      TagsSound a st0 ev s.tags.val → SizesSound a st0 ev s.sizes.val →
      certcheck_mach.path_check.smf_take_branch a f pc s sm i7 s1 = ok (took, a', s', sm') →
      a.nodes.val <+: a'.nodes.val ∧ s'.terms = st0.terms ∧ s'.raw = st0.raw ∧
        TagsSound a' st0 ev s'.tags.val ∧ SizesSound a' st0 ev s'.sizes.val ∧ Inv a' sm')
    (h : certcheck_mach.path_check.maybe_advance_smf code is_branch_ev ar f pc px ps st smf work =
      ok (st', smf', work')) :
    st'.terms = st0.terms ∧ st'.raw = st0.raw ∧
      TagsSound ar st0 ev st'.tags.val ∧ SizesSound ar st0 ev st'.sizes.val := by
  unfold certcheck_mach.path_check.maybe_advance_smf at h
  rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · have hr := Result.ok_injective h
        obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr
        exact ⟨htm0, hraw0, ht0, hz0⟩
      · rw [bind_eq_ok] at h; obtain ⟨ar_smf, hsnap, h⟩ := h
        have hsnap_eq := arena_snapshot_eq hsnap
        subst hsnap_eq
        obtain ⟨ar1, st1, smf1, w1, hadv, h⟩ := bind_ok_4 h
        rw [bind_eq_ok] at h; obtain ⟨⟨i, i1, i2, b, v⟩, -, h⟩ := h
        have hr := Result.ok_injective h
        obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr
        obtain ⟨hpre, htm1, hraw1, ht1, hz1, -⟩ :=
          advance_smf_after_branch_sound_inv
            hinv0 htm0 hraw0 ht0 hz0 hinstr hinv_grow hinv_done hinv_step hinv_jump hjust htake hadv
        exact ⟨htm1, hraw1, tagsSound_of_prefix_terms hpre hterms ht1,
          sizesSound_of_prefix_terms hpre hterms hz1⟩
    · have hr := Result.ok_injective h
      obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr
      exact ⟨htm0, hraw0, ht0, hz0⟩
  · have hr := Result.ok_injective h
    obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr
    exact ⟨htm0, hraw0, ht0, hz0⟩

end BeamcProofs.CertCheck.SmfAdvanceSound

-- ===== SmfBranchBridge.lean =====
/-!
# Bridging `maybe_advance_smf_sound_inv` directly to `StayRuns.smfFacts`

Given the `SmfStepSound.advance_smf_after_branch_loop0_sound_inv` obligations for an
invariant `Inv`, this module proves the exact 3-conjunct postcondition of `StayRuns.smfFacts`
(`NodeFacts`, `ViewFacts`, and `RegionFacts`) for any `Branch` event in `smfStep`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfBranchBridge

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId)
open BeamcProofs.Spec (FullVal)
open BeamcProofs.CertCheck.SrcMustFacts (TagsSound SizesSound OnlyFactsChanged src_must_facts_from_frame)
open BeamcProofs.CertCheck.SmfAdvanceSound (maybe_advance_smf_sound_inv)
open BeamcProofs.CertCheck.SmfCurSound (smfFacts_of_sound)
open BeamcProofs.Ssa (bind_eq_ok)

private theorem bind_ok_2 {α β γ} {x : Result (α × β)}
    {f : α → β → Result γ} {r : γ}
    (h : (do let (a, b) ← x; f a b) = ok r) :
    ∃ a b, x = ok (a, b) ∧ f a b = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b⟩, hx, h⟩ := h; exact ⟨a, b, hx, h⟩

private theorem bind_ok_3 {α β γ δ} {x : Result (α × β × γ)}
    {f : α → β → γ → Result δ} {r : δ}
    (h : (do let (a, b, c) ← x; f a b c) = ok r) :
    ∃ a b c, x = ok (a, b, c) ∧ f a b c = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b, c⟩, hx, h⟩ := h; exact ⟨a, b, c, hx, h⟩

private theorem bind_ok_4 {α β γ δ ε} {x : Result (α × β × γ × δ)}
    {f : α → β → γ → δ → Result ε} {r : ε}
    (h : (do let (a, b, c, d) ← x; f a b c d) = ok r) :
    ∃ a b c d, x = ok (a, b, c, d) ∧ f a b c d = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b, c, d⟩, hx, h⟩ := h; exact ⟨a, b, c, d, hx, h⟩

/-- `smf_take_branch` only modifies `tags` and `sizes`. -/
theorem smf_take_branch_frame
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {st st' : certcheck_mach.MState}
    {smf smf' : certcheck_mach.path_check.SmfCur}
    {next_blk : Std.Usize} {next_args : Slice ValId} {took : Bool}
    (h : certcheck_mach.path_check.smf_take_branch ar f pc st smf next_blk next_args =
      ok (took, ar', st', smf')) :
    OnlyFactsChanged st st' := by
  unfold certcheck_mach.path_check.smf_take_branch at h
  rw [bind_eq_ok] at h; obtain ⟨i, -, h⟩ := h
  dsimp only at h
  split at h
  · have hr := Result.ok_injective h
    obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
    exact OnlyFactsChanged.refl st
  · rw [bind_eq_ok] at h; obtain ⟨i2, -, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨i3, -, h⟩ := h
    split at h
    · have hr := Result.ok_injective h
      obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
      exact OnlyFactsChanged.refl st
    · split at h
      · have hr := Result.ok_injective h
        obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
        exact OnlyFactsChanged.refl st
      · rw [bind_eq_ok] at h; obtain ⟨sb, -, h⟩ := h
        split at h
        · have hr := Result.ok_injective h
          obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
          exact OnlyFactsChanged.refl st
        · rw [bind_eq_ok] at h; obtain ⟨vals, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨ia0, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨⟨v, ia1⟩, -, h⟩ := h
          change (do
            let i7 ← smf.dec + 1#usize
            let i8 ← smf.bi + 1#usize
            let st1 ← certcheck_mach.path_check.src_must_facts_from ar f st next_blk ia1
            ok (true, ar, st1, { smf with bi := i8, idx := 0#usize, dec := i7, env := v })) = ok _ at h
          rw [bind_eq_ok] at h; obtain ⟨i7, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨i8, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨st1, hsf, h⟩ := h
          have hr := Result.ok_injective h
          obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
          exact src_must_facts_from_frame hsf

/-- `advance_smf_after_branch_loop0` only modifies `tags` and `sizes`. -/
theorem advance_smf_after_branch_loop0_frame
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P}
    {st : certcheck_mach.MState}
    {smf : certcheck_mach.path_check.SmfCur} {work : Std.U64}
    {hops steps : Std.Usize} {pause : Bool}
    {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {st1 : certcheck_mach.MState}
    {bi idx dec : Std.Usize} {done1 : Bool} {env : alloc.vec.Vec Std.U32} {work1 : Std.U64}
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0 ar f pc px ps st smf work n0 hops steps pause =
      ok (ar1, st1, bi, idx, dec, done1, env, work1)) :
    OnlyFactsChanged st st1 := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState ×
        certcheck_mach.path_check.SmfCur × Std.U64 × Std.Usize × Std.Usize × Bool) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0.body f pc px ps n0
        x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun x => OnlyFactsChanged st x.2.1)
    (fun r => OnlyFactsChanged st r.2.1)
    ?_ ?_ (ar, st, smf, work, hops, steps, pause) (ar1, st1, bi, idx, dec, done1, env, work1)
    (OnlyFactsChanged.refl st) h
  · rintro ⟨a1, s1, sm1, w1, h1, sp1, p1⟩ ⟨a2, s2, sm2, w2, h2, sp2, p2⟩ hfm step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0.body at step
    dsimp only at hfm step ⊢
    cases hdn : sm1.done
    · rw [hdn, if_neg Bool.false_ne_true] at step
      cases hp : p1
      · rw [hp, if_neg Bool.false_ne_true] at step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
        · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
            · have hr := ControlFlow.cont.inj (Result.ok_injective step)
              obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hfm
            · rw [bind_eq_ok] at step; obtain ⟨i1, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨blk, -, step⟩ := step
              rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
              · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hfm
              · rw [bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                · rw [bind_eq_ok] at step; obtain ⟨steps1, -, step⟩ := step
                  rw [bind_eq_ok] at step; obtain ⟨ins, -, step⟩ := step
                  cases ins <;>
                    (repeat' first
                      | (have hr := ControlFlow.cont.inj (Result.ok_injective step);
                         obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hfm)
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (obtain ⟨_, _, -, step⟩ := bind_ok_2 step)
                      | (rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step)
                      | (simp only at step))
                · generalize b.term = tm at step
                  cases tm
                  case Branch cond then_bb then_args else_bb else_args =>
                    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                    · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                      obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hfm
                    · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                      · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                        obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hfm
                      · rw [bind_eq_ok] at step; obtain ⟨arm, -, step⟩ := step
                        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                        · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                          obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hfm
                        · rw [bind_eq_ok] at step; obtain ⟨i6, -, step⟩ := step
                          rw [bind_eq_ok] at step; obtain ⟨cond_node, -, step⟩ := step
                          rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                          · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                            obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hfm
                          · rw [bind_eq_ok] at step; obtain ⟨d, -, step⟩ := step
                            obtain ⟨b1, ar1', work1', -, step⟩ := bind_ok_3 step
                            rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                            · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                              · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hfm
                              · rw [bind_eq_ok] at step; obtain ⟨b2, -, step⟩ := step
                                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                                · obtain ⟨ar2', st1', smf1', took, hbr, step⟩ := bind_ok_4 step
                                  have hfm' : OnlyFactsChanged st st1' := by
                                    rw [ite_eq_iff] at hbr
                                    rcases hbr with ⟨_, hbr⟩ | ⟨_, hbr⟩ <;>
                                      (rw [bind_eq_ok] at hbr; obtain ⟨i7, -, hbr⟩ := hbr;
                                       obtain ⟨t1, a3, s2m, sm2m, htb, hbr⟩ := bind_ok_4 hbr;
                                       have hr := Result.ok_injective hbr;
                                       obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr;
                                       exact hfm.trans (smf_take_branch_frame htb))
                                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                                  · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                                    have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                    obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hfm'
                                  · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                    obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hfm'
                                · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                  obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hfm
                            · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                              obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hfm
                  all_goals
                    repeat' first
                      | (have hr := ControlFlow.cont.inj (Result.ok_injective step);
                         obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hfm)
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (rw [bind_eq_ok] at step;
                         first
                           | (obtain ⟨⟨_, _⟩, -, step⟩ := step)
                           | (obtain ⟨_, -, step⟩ := step))
          · nomatch Result.ok_injective step
        · nomatch Result.ok_injective step
      · rw [hp, if_pos rfl] at step; nomatch Result.ok_injective step
    · rw [hdn, if_pos rfl] at step; nomatch Result.ok_injective step
  · rintro ⟨a1, s1, sm1, w1, h1, sp1, p1⟩ r hfm step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0.body at step
    dsimp only at hfm step ⊢
    cases hdn : sm1.done
    · rw [hdn, if_neg Bool.false_ne_true] at step
      cases hp : p1
      · rw [hp, if_neg Bool.false_ne_true] at step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
        · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
            · nomatch Result.ok_injective step
            · rw [bind_eq_ok] at step; obtain ⟨i1, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨blk, -, step⟩ := step
              rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
              · nomatch Result.ok_injective step
              · rw [bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                · rw [bind_eq_ok] at step; obtain ⟨steps1, -, step⟩ := step
                  rw [bind_eq_ok] at step; obtain ⟨ins, -, step⟩ := step
                  cases ins <;>
                    (repeat' first
                      | (cases (Result.ok_injective step))
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (obtain ⟨_, _, -, step⟩ := bind_ok_2 step)
                      | (rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step))
                · generalize b.term = tm at step
                  cases tm <;>
                    (repeat' first
                      | (cases (Result.ok_injective step))
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (obtain ⟨_, _, _, _, -, step⟩ := bind_ok_4 step)
                      | (obtain ⟨_, _, _, -, step⟩ := bind_ok_3 step)
                      | (obtain ⟨_, _, -, step⟩ := bind_ok_2 step)
                      | (rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step))
          · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact hfm
        · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact hfm
      · rw [hp, if_pos rfl] at step
        have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact hfm
    · rw [hdn, if_pos rfl] at step
      have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact hfm

/-- `maybe_advance_smf` only modifies `tags` and `sizes`. -/
theorem maybe_advance_smf_frame
    {code : Std.U8} {is_branch_ev : Bool}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P}
    {st st' : certcheck_mach.MState}
    {smf smf' : certcheck_mach.path_check.SmfCur} {work work' : Std.U64}
    (h : certcheck_mach.path_check.maybe_advance_smf code is_branch_ev ar f pc px ps st smf work =
      ok (st', smf', work')) :
    OnlyFactsChanged st st' := by
  unfold certcheck_mach.path_check.maybe_advance_smf at h
  rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · have hr := Result.ok_injective h
        obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr; exact OnlyFactsChanged.refl st
      · rw [bind_eq_ok] at h; obtain ⟨ar_smf, -, h⟩ := h
        obtain ⟨ar1, st1, smf1, w1, hadv, h⟩ := bind_ok_4 h
        rw [bind_eq_ok] at h; obtain ⟨⟨i, i1, i2, b, v⟩, -, h⟩ := h
        have hr := Result.ok_injective h
        obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr
        unfold certcheck_mach.path_check.advance_smf_after_branch at hadv
        rw [bind_eq_ok] at hadv
        obtain ⟨⟨a', s', bi, idx, dec, dn, env', w'⟩, hlp, hadv⟩ := hadv
        have hr2 := Result.ok_injective hadv
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr2
        exact advance_smf_after_branch_loop0_frame hlp
    · have hr := Result.ok_injective h
      obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr; exact OnlyFactsChanged.refl st
  · have hr := Result.ok_injective h
    obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr; exact OnlyFactsChanged.refl st

/-- Top-level `StayRuns.smfFacts` postcondition from `maybe_advance_smf_sound_inv`. -/
theorem smfFacts_of_maybe_advance
    {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {f : SsaFunction} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {npin : Nat → Option (BitVec 64)}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P}
    {st2 st3 : certcheck_mach.MState}
    {ev : certcheck_mach.Ev}
    {q q' : BeamcProofs.CertCheck.CutWalk.SmfState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {evVal : Std.U32 → Option FullVal}
    {Inv : BeamcCore.Opt.ssa_sym.sym.Arena → certcheck_mach.path_check.SmfCur → Prop}
    (hterms : ∀ w ∈ st2.terms.val, w.val < ar.nodes.val.length)
    (hagree : ∀ (w ov : Std.U32) (v : FullVal),
      w ∈ st2.terms.val → ar.nodes.val[w.val]? = some (.Val ov) →
      vn w.val = some (.Term, v) → evVal ov = some v)
    (hnoOvf : ar.overflow = false)
    (hsmall : ar.nodes.val.length ≤ 4294967295)
    (hwf : BeamcProofs.SsaSym.W.Arena.WF (BeamcProofs.RouteB.Checker.MachInv.wArena ar))
    (hty : ∀ b u t v, b ∈ st2.terms.val → ar.nodes.val[b.val]? = some (.Val u) →
      f.val_types.val[u.val]? = some .Term → vn b.val = some (t, v) → t = .Term)
    (hinv0 : Inv ar q.1)
    (hinv_grow : ∀ a a' sm, a.nodes.val <+: a'.nodes.val → Inv a sm → Inv a' sm)
    (hinv_done : ∀ a sm, Inv a sm → Inv a { sm with done := true })
    (hinv_step : ∀ a sm sm' blk b,
      Inv a sm → sm.done = false →
      cfg.pc.f_blocks.val[sm.bi.val]? = some blk → cfg.f.blocks.val[blk.val]? = some b →
      sm'.bi = sm.bi → sm'.idx.val = sm.idx.val + 1 → sm'.dec = sm.dec → sm'.done = false →
      Inv a sm')
    (hinv_jump : ∀ a sm sm' (blk : Std.U32) b target args,
      Inv a sm → sm.done = false →
      cfg.pc.f_blocks.val[sm.bi.val]? = some blk → cfg.f.blocks.val[blk.val]? = some b →
      b.term = .Jump target args →
      sm'.bi.val = sm.bi.val + 1 → sm'.idx = 0#usize → sm'.dec = sm.dec → sm'.done = false →
      Inv a sm')
    (htake : ∀ ar0 a s sm i7 s1 d cn fl w w' took a' s' sm',
      Inv ar0 sm →
      certcheck_mach.path_check.justifies ar0 ps cfg.px d cn fl w = ok (true, a, w') →
      s.terms = st2.terms → s.raw = st2.raw →
      TagsSound a st2 evVal s.tags.val → SizesSound a st2 evVal s.sizes.val →
      certcheck_mach.path_check.smf_take_branch a cfg.f cfg.pc s sm i7 s1 = ok (took, a', s', sm') →
      a.nodes.val <+: a'.nodes.val ∧ s'.terms = st2.terms ∧ s'.raw = st2.raw ∧
        TagsSound a' st2 evVal s'.tags.val ∧ SizesSound a' st2 evVal s'.sizes.val ∧ Inv a' sm')
    (hsmf : BeamcProofs.CertCheck.CutWalk.smfStep cfg ar ps st2 ev q st3 q')
    (hnf : BeamcProofs.CertCheck.FactDefs.NodeFacts ar st2 vn) :
    BeamcProofs.CertCheck.FactDefs.NodeFacts ar st3 vn ∧
      (∀ v, BeamcProofs.CertCheck.CutWalk.ViewFacts f Zn npin ar st2 v →
        BeamcProofs.CertCheck.CutWalk.ViewFacts f Zn npin ar st3 v) ∧
      (∀ E ρ,
        BeamcProofs.RouteB.Checker.MachInv.PathVal (BeamcProofs.RouteB.Checker.MachInv.wArena ar) E ρ →
        E.valNode = vn →
        BeamcProofs.CertCheck.Walk.Pinned npin ar.nodes.val.length ρ →
        BeamcProofs.CertCheck.LiveWalk.Cov E.live ar st2 →
        BeamcProofs.CertCheck.CutWalk.ViewFacts f Zn npin ar st2 E.view →
        (∀ a x, E.view.stable a = some x → a + 8 ≤ 2 ^ 64) →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st2 →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st3) := by
  obtain ⟨isb, _, -, -, hma⟩ := hsmf
  have hfm := maybe_advance_smf_frame hma
  obtain ⟨htm3, -, ht3, hz3⟩ :=
    maybe_advance_smf_sound_inv
      hterms hinv0 rfl rfl (TagsSound.init ar st2 evVal) (SizesSound.init ar st2 evVal)
      (fun _ _ _ _ _ h => (BeamcProofs.CertCheck.StartGrows.instrSym_grows h).1)
      hinv_grow hinv_done hinv_step hinv_jump
      (fun _ _ _ _ _ _ _ _ h => BeamcProofs.CertCheck.SmfBridge.justifies_grows h)
      htake hma
  exact smfFacts_of_sound htm3 hfm hagree hnoOvf hsmall hwf hty ht3 hz3 hnf

end BeamcProofs.CertCheck.SmfBranchBridge

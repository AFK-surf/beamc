import BeamcProofs.CertCheck.SmfStayWire
import BeamcProofs.CertCheck.CutInv

-- ===== SmfStepDenote.lean =====
/-!
# Single-step `SmfDenoteAt` preservation across `CutWalk.smfStep`

Wraps `SmfDenoteBridge.maybe_advance_smf_denote` directly around `CutWalk.smfStep`, handling both
branch and non-branch events uniformly without duplicating the `maybe_advance_smf` case split.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfStepDenote

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId)
open BeamcProofs.Spec
open BeamcProofs.Spec.FullSsa
open BeamcProofs.CertCheck.SrcMustFacts (TagsSound SizesSound)
open BeamcProofs.CertCheck.SmfExecAdvance (SmfDenoteAt)
open BeamcProofs.CertCheck.SmfDenoteBridge (maybe_advance_smf_denote)
open BeamcProofs.CertCheck.CutWalk (SmfCtx SmfState smfStep)

/-- Any `CutWalk.smfStep` preserves `SmfDenoteAt` (plus `terms`, `raw`, `TagsSound`, `SizesSound`)
whenever the branch leaf obligations hold. -/
theorem smfStep_denote
    {World : Type} {runtime : BeamcProofs.Spec.Runtime World} {p : Program} {m : Nat}
    {cfg : SmfCtx} {base : Nat} {entry : List ValId}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P}
    {st0 st st' : certcheck_mach.MState}
    {ev : certcheck_mach.Ev}
    {q q' : SmfState}
    {E : BeamcProofs.SsaSym.Env} {evVal : Std.U32 → Option FullVal}
    (hterms : ∀ w ∈ st0.terms.val, w.val < ar.nodes.val.length)
    (hinv0 : SmfDenoteAt runtime p m cfg.f base entry cfg.pc E ar q.1)
    (hidx0 : BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock cfg.f cfg.pc q.1)
    (hsw0 : ar.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena ar).WF)
    (htm0 : st.terms = st0.terms) (hraw0 : st.raw = st0.raw)
    (ht0 : TagsSound ar st0 evVal st.tags.val)
    (hz0 : SizesSound ar st0 evVal st.sizes.val)
    (hpure : ∀ a a' sm (blk : Std.U32) b ins uses args isym env' (idx' : Std.Usize),
      ar.nodes.val <+: a'.nodes.val →
      a.nodes.val.length ≤ 2 ^ 20 →
      (BeamcProofs.SsaSym.Ext.absArena a).WF →
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a sm →
      sm.done = false →
      cfg.pc.f_blocks.val[sm.bi.val]? = some blk →
      cfg.f.blocks.val[blk.val]? = some b →
      b.instrs.val[sm.idx.val]? = some ins →
      ssa.verify.instr_uses ins (alloc.vec.Vec.new ValId) = ok uses →
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop0
        sm.env uses (alloc.vec.Vec.new Std.U32) false 0#usize = ok (args, false) →
      certcheck_mach.path_check.instr_sym a cfg.f ins (alloc.vec.Vec.deref args) = ok (isym, a') →
      a'.overflow = false →
      isym.kind = BeamcCore.Opt.ssa_sym.ssa.Kind.Pure →
      isym.fails = ssa_sym.sym.NONE →
      isym.exit = none →
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1
        sm.env isym.defs 0#usize = ok env' →
      idx'.val = sm.idx.val + 1 →
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a' { sm with idx := idx', env := env' } ∧
        a'.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena a').WF)
    (hmarker : ∀ a sm (blk : Std.U32) b ins (idx' : Std.Usize),
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a sm →
      sm.done = false →
      cfg.pc.f_blocks.val[sm.bi.val]? = some blk →
      cfg.f.blocks.val[blk.val]? = some b →
      b.instrs.val[sm.idx.val]? = some ins →
      idx'.val = sm.idx.val + 1 →
      (match ins with | .Line _ | .HeapCheck _ | .RedsCheck _ => True | _ => False) →
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a { sm with idx := idx' })
    (hjump : ∀ a sm (blk next_blk : Std.U32) b sb target args vals env' (bi' : Std.Usize),
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a sm →
      sm.done = false →
      cfg.pc.f_blocks.val[sm.bi.val]? = some blk →
      cfg.f.blocks.val[blk.val]? = some b →
      b.term = .Jump target args →
      sm.idx.val = b.instrs.val.length →
      cfg.pc.f_blocks.val[bi'.val]? = some next_blk →
      cfg.f.blocks.val[next_blk.val]? = some sb →
      next_blk.val = target.val →
      sb.params.val.length = args.val.length →
      bi'.val = sm.bi.val + 1 →
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop58
        sm.env args (alloc.vec.Vec.new Std.U32) 0#usize = ok vals →
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59
        sm.env sb.params vals 0#usize = ok env' →
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a { sm with bi := bi', idx := 0#usize, env := env' })
    (htake : ∀ ar0 a s sm (blk : Std.U32) b cond then_bb then_args else_bb else_args
        (arm : Std.U32) (i6 : Std.Usize) cond_node i7 s1 d w w' took a' s' sm',
      ar.nodes.val <+: a.nodes.val →
      ar0.nodes.val.length ≤ 2 ^ 20 →
      (BeamcProofs.SsaSym.Ext.absArena a).WF →
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E ar0 sm →
      sm.done = false →
      cfg.pc.f_blocks.val[sm.bi.val]? = some blk →
      cfg.f.blocks.val[blk.val]? = some b →
      b.term = .Branch cond then_bb then_args else_bb else_args →
      sm.idx.val = b.instrs.val.length →
      (arm = 0#u32 ∨ arm = 1#u32) →
      i6.val = cond.val →
      certcheck_mach.path_check.env_get (alloc.vec.Vec.deref sm.env) i6 = ok cond_node →
      cond_node ≠ ssa_sym.sym.NONE →
      certcheck_mach.path_check.justifies ar0 ps cfg.px d cond_node (decide (arm = 0#u32)) w = ok (true, a, w') →
      a.overflow = false →
      certcheck_mach.smf_tail_ok a cfg.f (alloc.vec.Vec.len ar.nodes) = ok true →
      (if arm = 0#u32 then i7.val = then_bb.val ∧ s1 = alloc.vec.Vec.deref then_args
        else i7.val = else_bb.val ∧ s1 = alloc.vec.Vec.deref else_args) →
      s.terms = st0.terms → s.raw = st0.raw →
      TagsSound a st0 evVal s.tags.val → SizesSound a st0 evVal s.sizes.val →
      sm.env.val.length = q.1.env.val.length →
      certcheck_mach.path_check.smf_take_branch a cfg.f cfg.pc s sm i7 s1 = ok (took, a', s', sm') →
      a.nodes.val <+: a'.nodes.val ∧ s'.terms = st0.terms ∧ s'.raw = st0.raw ∧
        TagsSound a' st0 evVal s'.tags.val ∧ SizesSound a' st0 evVal s'.sizes.val ∧
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a' sm' ∧
        (sm'.done = false → a'.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena a').WF) ∧
        sm'.env.val.length = sm.env.val.length)
    (hsmf : smfStep cfg ar ps st ev q st' q') :
    st'.terms = st0.terms ∧ st'.raw = st0.raw ∧
      TagsSound ar st0 evVal st'.tags.val ∧ SizesSound ar st0 evVal st'.sizes.val ∧
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E ar q'.1 := by
  obtain ⟨isb, w1, -, -, hmay⟩ := hsmf
  exact maybe_advance_smf_denote hterms hinv0 hidx0 hsw0 htm0 hraw0 ht0 hz0 hpure hmarker hjump htake hmay

end BeamcProofs.CertCheck.SmfStepDenote

-- ===== SmfPureLeaf.lean =====
/-!
# Single-def pure instruction step via `SsaSym.Ext.pure_step` and `SsaSym.instrSym_sound`

Bridges `SsaSym.instrSym_sound` + `SsaSym.Ext.pure_step` + `SsaSym.Ext.step_at` into the
exact `hstep_pure` single-definition obligation of `SmfLeafOps.pure_leaf`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfPureLeaf

open BeamcCore.Opt.ssa (SsaFunction ValId SsaInstr)
open BeamcProofs.Spec
open BeamcProofs.Spec.FullMachine (State)
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc instr slot Link)
open BeamcProofs.SsaSym (denote InstrSound instrSym)
open BeamcProofs.SsaSym.Ext (absArena step_at pure_step advance_withRegs_pc)

/-- Given `InstrSound` for a single-definition `.pure` row and a denotation `val` of `node`,
`FullSsa.step` executes in one silent `.next []` step writing `val` to `slot entry dst`. -/
theorem pure_single_step
    {World : Type} {runtime : BeamcProofs.Spec.Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {E : BeamcProofs.SsaSym.Env}
    {syms : List Nat} {dst : ValId} {node : Std.U32} {val : FullVal}
    {row : Block} {pc0 : Nat} {σ : State World}
    (hrow : (p.blocks m)[pc0]? = some row)
    (hm : σ.currentModule = m)
    (hpc : σ.frame.point.pc = pc0)
    (hsound : InstrSound runtime p σ f base entry (absArena ar) E syms
      ⟨.pure, [(dst, node.val)], BeamcProofs.SsaSym.NONE, none⟩ row)
    (hval : denote (absArena ar) E node.val = some val) :
    ∃ tr σ',
      FullSsa.step runtime p σ = .next tr σ' ∧
      σ'.currentModule = m ∧
      σ'.frame.point.pc = pc0 + 1 ∧
      σ'.frame.regs = σ.frame.regs.write (slot entry dst) val := by
  have hst := step_at (runtime := runtime) (code := p) (s := σ) (by rw [hm, hpc]; exact hrow)
  have hp := pure_step runtime p σ hsound hval
  have ⟨hpc', hm', hregs'⟩ := advance_withRegs_pc σ (σ.frame.regs.write (slot entry dst) val)
  refine ⟨[], σ.advance.withRegs (σ.frame.regs.write (slot entry dst) val), ?_, ?_, ?_, hregs'⟩
  · rw [hst, hp]
  · rw [hm', hm]
  · rw [hpc', hpc]

end BeamcProofs.CertCheck.SmfPureLeaf

-- ===== SmfJumpLeaf.lean =====
/-!
# Unconditional `.Jump` step via `execTerm (.condBr (.constant (.bool true)) e e)`

Bridges `SmfRowsBridge.hterm_jump_of_rowsAt` + `FullSsa.execEdge` into the exact `hstep`
obligation of `SmfDenoteOps.jump_step_denote` (and `SmfJustifyBridge.htake_of_justifies_ok`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfJumpLeaf

open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId BlockId)
open BeamcProofs.Spec
open BeamcProofs.Spec.FullMachine (State RegFile)
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc slot)
open BeamcProofs.SsaSym.Ext (step_at)

/-- Executes one unconditional `.condBr (.constant (.bool true)) e e` row when `e.arguments`
all evaluate to `some`, landing at `e.target` with `regs` updated by folding `writes`. -/
theorem condBr_true_step
    {World : Type} {runtime : BeamcProofs.Spec.Runtime World} {p : Program} {m : Nat}
    {e : Edge} {writes : List (Nat × FullVal)} {pc0 : Nat} {σ : State World}
    (hrow : (p.blocks m)[pc0]? = some (.control (.condBr (.constant (.bool true)) e e)))
    (hm : σ.currentModule = m)
    (hpc : σ.frame.point.pc = pc0)
    (hargs : e.arguments.mapM (fun (dst, op) => (op.read σ.frame.regs).map (dst, ·)) = some writes) :
    ∃ tr σ',
      FullSsa.step runtime p σ = .next tr σ' ∧
      σ'.currentModule = m ∧
      σ'.frame.point.pc = e.target ∧
      σ'.frame.regs = writes.foldl (fun r (dst, v) => r.write dst v) σ.frame.regs := by
  have hst := step_at (runtime := runtime) (code := p) (s := σ) (by rw [hm, hpc]; exact hrow)
  have hcond : FullSsa.exec runtime p σ (.control (.condBr (.constant (.bool true)) e e)) =
      execEdge runtime σ e := rfl
  let s1 := σ.withRegs (writes.foldl (fun r (dst, v) => r.write dst v) σ.frame.regs)
  have hjump : FullSsa.step runtime p σ = FullMachine.jump runtime s1 e.target := by
    rw [hst, hcond, execEdge, hargs]
  by_cases hle : e.target ≤ s1.frame.point.pc
  · refine ⟨(s1.charge runtime 1).1, (s1.charge runtime 1).2.atPc e.target, ?_, ?_, rfl, ?_⟩
    · rw [hjump, FullMachine.jump, if_pos hle]
    · simp [FullMachine.State.atPc, FullMachine.State.charge, FullMachine.State.currentModule,
        FullMachine.State.withRegs, s1, ← hm]
    · simp [FullMachine.State.atPc, FullMachine.State.charge, FullMachine.State.withRegs, s1]
  · refine ⟨[], s1.atPc e.target, ?_, ?_, rfl, rfl⟩
    · rw [hjump, FullMachine.jump, if_neg hle]
    · simp [FullMachine.State.atPc, FullMachine.State.currentModule,
        FullMachine.State.withRegs, s1, ← hm]

end BeamcProofs.CertCheck.SmfJumpLeaf

-- ===== SmfValLinkBridge.lean =====
/-!
# Bridging `CutInv.ValLinkV` + `DeadIsMapGet` to `SmfBranchClose`'s `hagree` obligation

When `arT.nodes.val <+: arS.nodes.val`, any `.Val ov` node `w ∈ st2.terms.val` with
`vn w.val = some (.Term, v)` cannot be `DeadRaw` (ruled out by `DeadIsMapGet`), so `ValLinkV`
directly yields `Es.val ov.val = some v`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfValLinkBridge

open BeamcCore.CertCheck
open BeamcProofs.Spec (FullVal)
open BeamcProofs.SsaSym (Env denote)
open BeamcProofs.SsaSym.Ext (absArena absNode)
open BeamcProofs.CertCheck.CutWalk (ValLinkV DeadIsMapGet)

/-- Derives the exact `hagree` obligation of `SmfBranchClose.smfFacts_close` from
`ValLinkV`, `DeadIsMapGet`, and `arT.nodes.val <+: arS.nodes.val`. -/
theorem hagree_of_valLinkV
    {arT arS : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS psT : certcheck_mach.path_check.P}
    {st2 : certcheck_mach.MState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {Es : Env}
    (hpre : arT.nodes.val <+: arS.nodes.val)
    (hvl : ValLinkV arT arS vn Es)
    (hdead : DeadIsMapGet arS psS psT vn Es) :
    ∀ (w ov : Std.U32) (v : FullVal),
      w ∈ st2.terms.val → arT.nodes.val[w.val]? = some (.Val ov) →
      vn w.val = some (.Term, v) → Es.val ov.val = some v := by
  intro w ov v _ hget hvn
  have hlt : w.val < arT.nodes.val.length := (List.getElem?_eq_some_iff.mp hget).1
  have hgetS : arS.nodes.val[w.val]? = some (.Val ov) := by
    obtain ⟨tail, htail⟩ := hpre
    rw [← htail, List.getElem?_append_left hlt]
    exact hget
  rcases hvl w.val .Term v hlt hvn with hden | hraw
  · rw [denote.eq_def] at hden
    have haget : (absArena arS)[w.val]? = some (.val ov.val) := by
      simp [absArena, List.getElem?_map, hgetS, absNode]
    rw [haget] at hden
    exact hden
  · exact absurd hgetS ((hdead w.val .Term v hraw hvn).2 ov)

/-- For an unconditional `.Jump` terminator, `SafeFrom` forces `edge.arguments.mapM` to succeed,
giving `writes` directly without needing `sm.env[a] ≠ NONE`. -/
theorem condBr_true_writes_of_safe
    {World : Type} {runtime : BeamcProofs.Spec.Runtime World}
    {p : BeamcProofs.Spec.FullSsa.Program} {m : Nat}
    {e : BeamcProofs.Spec.FullSsa.Edge} {pc0 : Nat}
    {σ : BeamcProofs.Spec.FullMachine.State World}
    (hrow : (p.blocks m)[pc0]? =
      some (.control (.condBr (.constant (.bool true)) e e)))
    (hm : σ.currentModule = m)
    (hpc : σ.frame.point.pc = pc0)
    (hsafe : BeamcProofs.Top.SafeFrom (BeamcProofs.Spec.FullSsa.step runtime p) σ) :
    ∃ writes,
      e.arguments.mapM (fun (dst, op) => (op.read σ.frame.regs).map (dst, ·)) = some writes := by
  cases h : e.arguments.mapM (fun (dst, op) => (op.read σ.frame.regs).map (dst, ·)) with
  | some writes => exact ⟨writes, rfl⟩
  | none =>
    exfalso
    have hst : BeamcProofs.Spec.FullSsa.step runtime p σ = .stuck := by
      have h1 := BeamcProofs.SsaSym.Ext.step_at (runtime := runtime) (code := p) (s := σ)
        (by rw [hm, hpc]; exact hrow)
      have hcond : BeamcProofs.Spec.FullSsa.exec runtime p σ
          (.control (.condBr (.constant (.bool true)) e e)) =
          BeamcProofs.Spec.FullSsa.execEdge runtime σ e := rfl
      rw [h1, hcond, BeamcProofs.Spec.FullSsa.execEdge, h]
    exact hsafe 0 [] σ (.nil σ) hst

/-- Derives the `hty` obligation of `SmfCurSound.smfFacts_of_sound` from `ValLinkV`,
`DeadIsMapGet`, `EnvTyped`, and `VnLane`. -/
theorem hty_of_valLinkV
    {arT arS : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS psT : certcheck_mach.path_check.P}
    {st2 : certcheck_mach.MState}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {Es : Env}
    (hpre : arT.nodes.val <+: arS.nodes.val)
    (hvl : ValLinkV arT arS vn Es)
    (hdead : DeadIsMapGet arS psS psT vn Es)
    (hety : BeamcProofs.SsaSym.EnvTyped f Es)
    (hvnl : BeamcProofs.CertCheck.VnLane.VnLane vn) :
    ∀ b u t v, b ∈ st2.terms.val → arT.nodes.val[b.val]? = some (.Val u) →
      f.val_types.val[u.val]? = some .Term → vn b.val = some (t, v) → t = .Term := by
  intro b u t v _ hget hft hvn
  have hlt : b.val < arT.nodes.val.length := (List.getElem?_eq_some_iff.mp hget).1
  have hgetS : arS.nodes.val[b.val]? = some (.Val u) := by
    obtain ⟨tail, htail⟩ := hpre
    rw [← htail, List.getElem?_append_left hlt]
    exact hget
  rcases hvl b.val t v hlt hvn with hden | hraw
  · rw [denote.eq_def] at hden
    have haget : (absArena arS)[b.val]? = some (.val u.val) := by
      simp [absArena, List.getElem?_map, hgetS, absNode]
    rw [haget] at hden
    exact (hvnl b.val t v hvn).trans (hety.1 u.val .Term v hft hden).1
  · exact absurd hgetS ((hdead b.val t v hraw hvn).2 u)

/-- Exact `hwrite_hit` premise of `SmfDenoteOps.jump_step_denote` for `write_params`
(`advance_smf_after_branch_loop0_loop59`), assuming `prm.val.Nodup`. -/
theorem write_params_hit
    {v v' : alloc.vec.Vec Std.U32} {prm : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {vals : alloc.vec.Vec Std.U32}
    (hnd : prm.val.Nodup)
    (_hlen : vals.val.length = prm.val.length)
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59 v prm vals 0#usize = ok v') :
    ∀ (k : Nat) (d : BeamcCore.Opt.ssa.ValId) (w : Std.U32),
      prm.val[k]? = some d → v'.val[d.val]? = some w → vals.val[k]? = some w := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59 at h
  have hinv := BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59.body prm vals x.1 x.2)
    (fun x => x.1.val.length = v.val.length ∧ x.2.val ≤ prm.val.length ∧
      ∀ (k : Nat) (d : BeamcCore.Opt.ssa.ValId) (w : Std.U32),
        k < x.2.val → prm.val[k]? = some d → x.1.val[d.val]? = some w → vals.val[k]? = some w)
    (fun r => ∀ (k : Nat) (d : BeamcCore.Opt.ssa.ValId) (w : Std.U32),
      prm.val[k]? = some d → r.val[d.val]? = some w → vals.val[k]? = some w)
    ?_ ?_ (v, 0#usize) v' ⟨rfl, Nat.zero_le _, fun _ _ _ hk => by cases hk⟩ h
  · exact hinv
  · rintro ⟨v1, i1⟩ ⟨v2, i2⟩ ⟨hlen1, hi1le, hinv1⟩ step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59.body at step
    dsimp only at hlen1 hi1le hinv1 step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨hlt, step⟩ | ⟨_, step⟩
    · have hi1lt : i1.val < prm.val.length := by simpa [alloc.vec.Vec.len] using hlt
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨vi, hvi, step⟩ := step
      obtain ⟨hvi_lt, hvi_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨i1u, hi1u, step⟩ := step
      have hi1u_val : i1u.val = vi.val := by
        have := Result.ok_injective hi1u
        rw [← this]
        exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize vi
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨v1', hv1', step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨i2', hi2', step⟩ := step
      have hi2val : i2'.val = i1.val + 1 := by
        have e := UScalar.add_equiv i1 1#usize
        rw [hi2'] at e; simpa using e.2.1
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      rw [ite_eq_iff] at hv1'; rcases hv1' with ⟨_, hv1'⟩ | ⟨hge, hv1'⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at hv1'; obtain ⟨w0, hw0, hv1'⟩ := hv1'
        obtain ⟨hw0_lt, hw0_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hw0
        rw [BeamcProofs.Ssa.bind_eq_ok] at hv1'; obtain ⟨i4u, hi4u, hv1'⟩ := hv1'
        have hi4u_val : i4u.val = vi.val := by
          have := Result.ok_injective hi4u
          rw [← this]
          exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize vi
        rw [BeamcProofs.Ssa.bind_eq_ok] at hv1'; obtain ⟨⟨_, back⟩, hmut, hv1'⟩ := hv1'
        have hback := Result.ok_injective hv1'
        subst hback
        have hset : (back w0).val = v1.val.set i4u.val w0 :=
          (BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hmut).2.2 w0
        have hlt4 : i4u.val < v1.val.length :=
          (BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hmut).1
        refine ⟨by rw [hset, List.length_set, hlen1], by omega, fun k d w hk hpk hdw => ?_⟩
        rw [hset] at hdw
        by_cases hkeq : k = i1.val
        · subst hkeq
          have hdeq : d = vi := Option.some.inj (hpk.symm.trans (by rw [List.getElem?_eq_getElem hvi_lt, ← hvi_eq]))
          subst hdeq
          rw [hi4u_val] at hdw
          have := List.getElem?_set_self (l := v1.val) (i := d.val) (a := w0) (by omega)
          rw [this] at hdw
          have hweq : w0 = w := Option.some.inj hdw
          subst hweq
          rw [List.getElem?_eq_getElem hw0_lt, ← hw0_eq]
        · have hklt : k < i1.val := by omega
          have hdne : vi.val ≠ d.val := by
            intro heq
            have hdeq : vi = d := UScalar.eq_of_val_eq heq
            subst hdeq
            have hfin := (List.nodup_iff_injective_getElem.mp hnd)
              (a₁ := ⟨i1.val, hvi_lt⟩)
              (a₂ := ⟨k, (List.getElem?_eq_some_iff.mp hpk).1⟩)
              (by simpa [hvi_eq] using (List.getElem?_eq_some_iff.mp hpk).2.symm)
            exact hkeq (congrArg Fin.val hfin).symm
          rw [List.getElem?_set_ne (by omega)] at hdw
          exact hinv1 k d w hklt hpk hdw
      · have := Result.ok_injective hv1'; subst this
        refine ⟨hlen1, by omega, fun k d w hk hpk hdw => ?_⟩
        by_cases hkeq : k = i1.val
        · subst hkeq
          have hdeq : d = vi := Option.some.inj (hpk.symm.trans (by rw [List.getElem?_eq_getElem hvi_lt, ← hvi_eq]))
          subst hdeq
          have hlt_d := (List.getElem?_eq_some_iff.mp hdw).1
          simp [alloc.vec.Vec.len] at hge
          omega
        · exact hinv1 k d w (by omega) hpk hdw
    · nomatch Result.ok_injective step
  · rintro ⟨v1, i1⟩ r ⟨hlen1, hi1le, hinv1⟩ step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59.body at step
    dsimp only at hlen1 hi1le hinv1 step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨hge, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr
      have hi1ge : prm.val.length ≤ i1.val := by simpa [alloc.vec.Vec.len] using hge
      intro k d w hpk hdw
      exact hinv1 k d w (lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hpk).1 hi1ge) hpk hdw

/-- Folding register writes leaves every untouched register unchanged. -/
theorem foldl_write_other (writes : List (Nat × FullVal))
    (r : BeamcProofs.Spec.FullMachine.RegFile) (x : Nat)
    (hnot : ∀ p ∈ writes, p.1 ≠ x) :
    (writes.foldl (fun r (dst, v) => r.write dst v) r) x = r x := by
  induction writes generalizing r with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun q hq => hnot q (List.mem_cons_of_mem p hq))]
    simp [BeamcProofs.Spec.FullMachine.RegFile.write, hnot p List.mem_cons_self]

/-- Folding register writes with distinct keys sets each key to its corresponding value. -/
theorem foldl_write_hit (writes : List (Nat × FullVal))
    (r : BeamcProofs.Spec.FullMachine.RegFile) (k : Nat) (v : FullVal)
    (hnd : (writes.map Prod.fst).Nodup)
    (hmem : (k, v) ∈ writes) :
    (writes.foldl (fun r (dst, val) => r.write dst val) r) k = some v := by
  induction writes generalizing r with
  | nil => cases hmem
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hps
    · rw [foldl_write_other ps _ k (fun q hq heq => hnd.1 (List.mem_map.mpr ⟨q, hq, heq⟩))]
      simp [BeamcProofs.Spec.FullMachine.RegFile.write]
    · exact ih _ hnd.2 hps

private theorem option_mapM_length {α β} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp at h; subst h; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some zs =>
        simp [hx, hxs] at h
        subst h
        simp [ih hxs]

private theorem option_mapM_getElem? {α β} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) (i : Nat) :
    (xs[i]?).bind f = ys[i]? := by
  induction xs generalizing ys i with
  | nil => simp at h; subst h; simp
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some zs =>
        simp [hx, hxs] at h
        subst h
        cases i with
        | zero => simp [hx]
        | succ i => simp [ih hxs i]

private theorem getElem?_zip_eq {α β} (xs : List α) (ys : List β) (i : Nat)
    (hx : i < xs.length) (hy : i < ys.length) :
    (xs.zip ys)[i]? = some (xs[i], ys[i]) := by
  induction xs generalizing ys i with
  | nil => cases hx
  | cons x xs ih =>
    cases ys with
    | nil => cases hy
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact ih ys i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

/-- Discharges `SmfDenoteAt` across an unconditional `.Jump` terminator from `RowsAt` and
`SmfValLinkBridge.condBr_true_writes_of_safe` + `SmfJumpLeaf.condBr_true_step`. -/
theorem jump_leaf_of_rowsAt
    {World : Type} {runtime : BeamcProofs.Spec.Runtime World}
    {p : BeamcProofs.Spec.FullSsa.Program} {m : Nat}
    {names : BeamcProofs.Opt.Extracted.CoreToFullSsa.ExtCtx}
    {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat}
    {entry : List BeamcCore.Opt.ssa.ValId}
    {link : BeamcProofs.Opt.Extracted.CoreToFullSsa.Link}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {E : BeamcProofs.SsaSym.Env} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {sm : certcheck_mach.path_check.SmfCur}
    {blk next_blk : Std.U32} {b sb : BeamcCore.Opt.ssa.SsaBlock}
    {target : BeamcCore.Opt.ssa.BlockId} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {vals env' : alloc.vec.Vec Std.U32} {bi' : Std.Usize}
    (hrows : ∀ b0, b0 < f.blocks.val.length →
      BeamcProofs.SsaSym.Ext.RowsAt names p m f base entry link b0)
    (h : BeamcProofs.CertCheck.SmfExecAdvance.SmfDenoteAt runtime p m f base entry pc E ar sm)
    (hdn : sm.done = false)
    (hblk : pc.f_blocks.val[sm.bi.val]? = some blk)
    (hb : f.blocks.val[blk.val]? = some b)
    (hterm : b.term = .Jump target args)
    (hidx_end : sm.idx.val = b.instrs.val.length)
    (hnb : pc.f_blocks.val[bi'.val]? = some next_blk)
    (hsb : f.blocks.val[next_blk.val]? = some sb)
    (hnbeq : next_blk.val = target.val)
    (hnd : sb.params.val.Nodup)
    (hlen_vals : vals.val.length = sb.params.val.length)
    (hraw_edge : ∀ (k : Nat) (d a : BeamcCore.Opt.ssa.ValId),
      sb.params.val[k]? = some d → args.val[k]? = some a →
      (BeamcProofs.SsaSym.Ext.RawId f a ↔ BeamcProofs.SsaSym.Ext.RawId f d))
    (hgather : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop58
      sm.env args (alloc.vec.Vec.new Std.U32) 0#usize = ok vals)
    (hwrite : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59
      sm.env sb.params vals 0#usize = ok env') :
    BeamcProofs.CertCheck.SmfExecAdvance.SmfDenoteAt runtime p m f base entry pc E ar
      { sm with bi := bi', idx := 0#usize, env := env' } := by
  refine BeamcProofs.CertCheck.SmfDenoteOps.jump_step_denote h hdn hnb hsb hgather hwrite
    (write_params_hit hnd hlen_vals hwrite) ?_ hraw_edge
  intro blk1 b1 σ hb1 hb2 hm hpc hsafe _
  have hblk_eq : blk1 = blk := Option.some.inj (hb1.symm.trans hblk)
  subst blk1
  have hb_eq : b1 = b := Option.some.inj (hb2.symm.trans hb)
  subst b1
  rw [hidx_end] at hpc
  obtain ⟨e, he, hrow⟩ := BeamcProofs.CertCheck.SmfRowsBridge.hterm_jump_of_rowsAt hrows
    blk.val b target args hb hterm
  obtain ⟨writes, hargs⟩ := condBr_true_writes_of_safe hrow hm hpc hsafe
  obtain ⟨tr, σ', hst, hm', hpc', hregs'⟩ :=
    BeamcProofs.CertCheck.SmfJumpLeaf.condBr_true_step hrow hm hpc hargs
  -- Unfold `CoreToFullSsa.edge` to relate `e.target` and `e.arguments` to `sb.params` and `args`.
  unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.edge at he
  have hbt : f.blocks.val[target.val]? = some sb := by rwa [← hnbeq]
  simp only [hbt, Option.bind_eq_bind, Option.bind_some] at he
  by_cases hlen_pa : sb.params.val.length = args.val.length
  · simp [hlen_pa] at he
    have heq := he
    subst heq
    dsimp only at hpc' hargs
    have hmap_len : writes.length = (sb.params.val.zip args.val).length := by
      have := option_mapM_length hargs
      simpa using this
    have hzip_len : (sb.params.val.zip args.val).length = sb.params.val.length := by
      simp [List.length_zip, hlen_pa]
    refine ⟨tr, σ', hst, hm', by rw [hpc', hnbeq], ?_, ?_⟩
    · intro u hnot
      rw [hregs']
      refine foldl_write_other writes σ.frame.regs _ ?_
      intro ⟨dst, val⟩ hmem heq
      have ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem
      have harg_j := option_mapM_getElem? hargs j
      have hj_zip : j < (sb.params.val.zip args.val).length := by omega
      have hj_p : j < sb.params.val.length := by omega
      have hj_a : j < args.val.length := by omega
      have hzip_j := getElem?_zip_eq sb.params.val args.val j hj_p hj_a
      simp only [List.getElem?_map, hzip_j, Option.map_some, Option.bind_some,
        List.getElem?_eq_getElem hj] at harg_j
      cases hop : BeamcProofs.Spec.FullSsa.Operand.read σ.frame.regs
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry args.val[j]) with
      | none => simp [hop] at harg_j
      | some v0 =>
        simp [hop, hj_eq] at harg_j
        have hdst : BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry sb.params.val[j] = dst :=
          harg_j.1
        rw [← hdst] at heq
        exact hnot j sb.params.val[j] (List.getElem?_eq_getElem hj_p)
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot_injective entry heq)
    · intro k d a w hpk hak _ _ _
      rw [hregs']
      have hk_p : k < sb.params.val.length := (List.getElem?_eq_some_iff.mp hpk).1
      have hk_a : k < args.val.length := (List.getElem?_eq_some_iff.mp hak).1
      have hk_w : k < writes.length := by omega
      have harg_k := option_mapM_getElem? hargs k
      have hzip_k := getElem?_zip_eq sb.params.val args.val k hk_p hk_a
      have hd_eq : sb.params.val[k] = d := (List.getElem?_eq_some_iff.mp hpk).2
      have ha_eq : args.val[k] = a := (List.getElem?_eq_some_iff.mp hak).2
      rw [hd_eq, ha_eq] at hzip_k
      simp only [List.getElem?_map, hzip_k, Option.map_some, Option.bind_some,
        List.getElem?_eq_getElem hk_w] at harg_k
      cases hop : BeamcProofs.Spec.FullSsa.Operand.read σ.frame.regs
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry a) with
      | none => simp [hop] at harg_k
      | some v0 =>
        simp [hop] at harg_k
        have hfst_nd : (writes.map Prod.fst).Nodup := by
          refine List.nodup_iff_injective_getElem.mpr ?_
          intro ⟨j1, hj1⟩ ⟨j2, hj2⟩ heq_fst
          simp only [List.length_map] at hj1 hj2
          have h1 := option_mapM_getElem? hargs j1
          have h2 := option_mapM_getElem? hargs j2
          have hj1p : j1 < sb.params.val.length := by omega
          have hj2p : j2 < sb.params.val.length := by omega
          have hj1a : j1 < args.val.length := by omega
          have hj2a : j2 < args.val.length := by omega
          have hzip_1 := getElem?_zip_eq sb.params.val args.val j1 hj1p hj1a
          have hzip_2 := getElem?_zip_eq sb.params.val args.val j2 hj2p hj2a
          simp only [List.getElem?_map, hzip_1, Option.map_some, Option.bind_some,
            List.getElem?_eq_getElem hj1] at h1
          simp only [List.getElem?_map, hzip_2, Option.map_some, Option.bind_some,
            List.getElem?_eq_getElem hj2] at h2
          cases ho1 : BeamcProofs.Spec.FullSsa.Operand.read σ.frame.regs
              (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry args.val[j1]) with
          | none => simp [ho1] at h1
          | some x1 =>
            cases ho2 : BeamcProofs.Spec.FullSsa.Operand.read σ.frame.regs
                (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry args.val[j2]) with
            | none => simp [ho2] at h2
            | some x2 =>
              simp [ho1] at h1; simp [ho2] at h2
              have hf1 : writes[j1].1 = BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry sb.params.val[j1] := by
                rw [← h1]
              have hf2 : writes[j2].1 = BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry sb.params.val[j2] := by
                rw [← h2]
              have heq_slot : BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry sb.params.val[j1] =
                  BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry sb.params.val[j2] := by
                simpa [hf1, hf2] using heq_fst
              have heq_p := BeamcProofs.Opt.Extracted.CoreToFullSsa.slot_injective entry heq_slot
              have hfin := (List.nodup_iff_injective_getElem.mp hnd)
                (a₁ := ⟨j1, hj1p⟩) (a₂ := ⟨j2, hj2p⟩) heq_p
              exact Fin.ext (Fin.mk.inj hfin)
        have hwk_mem : (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d, v0) ∈ writes := by
          rw [harg_k]; exact List.getElem_mem hk_w
        have hhit := foldl_write_hit writes σ.frame.regs _ v0 hfst_nd hwk_mem
        rw [hhit]
        exact hop.symm
  · simp [hlen_pa] at he

end BeamcProofs.CertCheck.SmfValLinkBridge

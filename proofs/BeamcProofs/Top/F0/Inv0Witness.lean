import BeamcProofs.CertCheck.ArenaFactsOk
import BeamcProofs.CertCheck.ArenaOk
import BeamcProofs.CertCheck.BootAccept
import BeamcProofs.CertCheck.BootSrc
import BeamcProofs.CertCheck.CheckMachAll
import BeamcProofs.CertCheck.Eval
import BeamcProofs.CertCheck.PathGrows
import BeamcProofs.CertCheck.SrcToNext
import BeamcProofs.CertCheck.StartReadsOf
import BeamcProofs.RouteB.Checker.CutBoot
import BeamcProofs.RouteB.Checker.CutStepGlue
import BeamcProofs.RouteB.Checker.FinPre
import BeamcProofs.RouteB.Checker.WordRule
import BeamcProofs.Top.CutBootOf
import BeamcProofs.Top.CutFnStat
import BeamcProofs.Top.F0.CutAccepted
import BeamcProofs.Top.F0.CutStats

/-!
# Real compiled CUT witness for `inv0` premises on `stF0` function 2 (`fnC`, `CUTWALK-INV0-REAL-WITNESS`)

On the really compiled F0 sample `stF0`, function `2` (`fnC`, `CutCerts.cert2`), already accepted
by the extracted checker `check_program_cut` in the kernel (`CutAccepted.accepted_f0`):

* `GcGrows` is discharged unconditionally by `RouteB.Checker.CutStepGlue.gcGrows` (no longer a
  hypothesis as in `CertCheck/Inv0Max.lean`);
* `check_mach_listed` finishes with `d.arE.overflow = false` (`CheckMachAll.checkMach_allPaths`
  with `CutStepGlue.gcGrows`);
* `Walk.Facts d.arE` (including `ValKids` on value nodes) and `d.arE.nodes.val.length ≤ 1048576`
  follow from `d.facts : arena_facts_ok d.arE = ok true` (`ArenaFactsOk.facts_of_ok`), giving
  `RouteB.Cut.Word.ArenaWF d.arE` (`FinPre.finPre_of_facts`);
* `CutCerts.cert2`'s contract at cut `0` names a real value leaf
  `((MachLoc.Reg 7#u32), (LocMeaning.Val 0#u8 (ValExpr.Val 0#u32)))`, and `path_loop0` interns
  `Node.Val 0#u32` into the arena (`path_loop0_val`), so `d.arE` contains that leaf and is
  explicitly **non-empty** (`0 < d.arE.nodes.val.length`);
* `StartReads` names no `NONE` value (`CutFnStat.named_ne_none`);
* `fnC_boot_inv0_witness` ties `EntryPin` (`sp`/`ctx`/`view`) to the boot state `s0` via
  `CutBoot.bootContract_ctx` (the core of `Top.CutBootOf.bootContract_cutCtxOf` / `bootAt_cut_ctx`)
  and exhibits a concrete `i` with `bootValNode (wArena d.arE) (vnOf fnC Es (IsParam [0#u32])) i = some (.Term, v)`
  (eliminating vacuity of `ValLink`).

This module is a pure leaf outside `Top.Headline`'s import closure (zero `closure_sha256` change).
It closes the substantive `stF0` `fnC` half of `CUTWALK-INV0-REAL-WITNESS` in
`proofs/scoreboard/PER_PROCESS_GAPS.jsonl`; only the whole-program `hello88` certified object
(not yet exported into Lean) remains open.
-/

namespace BeamcProofs.Top.F0.Inv0Witness

open scoped BeamcProofs.CertCheck.Eval

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.AddSound (Grows)
open BeamcProofs.CertCheck.ArenaFactsOk (facts_of_ok)
open BeamcProofs.CertCheck.ArenaOk (intern_ok)
open BeamcProofs.CertCheck.BootCoh (IsParam)
open BeamcProofs.CertCheck.BootEntry (EntryLocR ValSelf entryLocR_of_regsCtx rowSound_valSelf start_loc_entry valSelf_mono)
open BeamcProofs.CertCheck.BootSrc (vnOf)
open BeamcProofs.CertCheck.BootStart (bootValNode)
open BeamcProofs.CertCheck.CheckMachAll (checkMach_allPaths)
open BeamcProofs.CertCheck.CutWalk (CutContract EntryPin GcGrows path_valid_start)
open BeamcProofs.CertCheck.RegFile (Sorted)
open BeamcProofs.CertCheck.StartCoh (Named)
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.RouteB.Checker.CutBoot (BootCtxArgs EntryRegions bootContract_ctx entryRegions_real)
open BeamcProofs.RouteB.Checker.CutStepGlue (gcGrows)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.Cut.Word (ArenaWF finPre_of_facts)
open BeamcProofs.Sim.F0.WitnessStF0 (fnC)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.SsaSym (Env)
open BeamcProofs.Top.CutBootOf (args_fit_of_accepts cut_abi_stack_x86)
open BeamcProofs.Top.CutCtxOf (CutFnData certCut cutCtxOf entryAbiCtx_cutCtxOf fcLink_cutCtxOf)
open BeamcProofs.Top.CutProg (exists_data)
open BeamcProofs.Top.F0.CutAccepted (accepted_f0)
open BeamcProofs.Top.F0.CutCerts (cert2 certsF0)
open BeamcProofs.Top.F0.CutStats (envF0 linked_f0 rt_f0 rt_of_all)
open BeamcProofs.Top.F0.RunData (stF0)
open BeamcProofs.Top.General (lowOf)

private abbrev NodeVal (u : U32) : BeamcCore.Opt.ssa_sym.sym.Node :=
  BeamcCore.Opt.ssa_sym.sym.Node.Val u

private abbrev MeanVal (lane : U8) (u : U32) : BeamcCore.Opt.certfmt.LocMeaning :=
  BeamcCore.Opt.certfmt.LocMeaning.Val lane (BeamcCore.Opt.opt_verify.cut.ValExpr.Val u)

/-- Every `CallRt` in `stF0` is in the certified set. -/
private theorem rt_f0_all : ∀ g pc s sp,
    (envF0 (World := Bool) BeamcProofs.Top.ThunkReturnLive.runtimeLive).prog.opAt g pc = some (.CallRt s sp) →
    s = .Yield ∨ s = .GcAlloc ∨ s = .Raise ∨ s = .GrowStack ∨ s = .BifCmp ∨ s = .MakeFun ∨
      s = .ApplyMfa ∨ s = .Prim ∨ s = .BifAdd ∨ s = .BifSub ∨ s = .BifMul ∨ s = .Send ∨ s = .ApplyFun := by
  intro g pc s sp hop
  rcases rt_of_all rt_f0 g pc s sp hop with h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-- `stF0` function 2 (`fnC`) has `cert2`, whose cut 0 contract binds `Reg 7` to `Val 0`. -/
theorem cert2_has_val (hc : 0 < cert2.contracts.val.length) :
    (BeamcCore.Opt.certfmt.MachLoc.Reg 7#u32, MeanVal 0#u8 0#u32) ∈
      (cert2.contracts.val[0]).mach_locs.val := by
  change _ ∈ [(_, _), (_, _), (_, _), (_, _)]
  simp

/-- Any accepted `Arena` from `check_mach` with `arena_facts_ok = ok true` and `overflow = false`
satisfies both `Walk.Facts` (including `ValKids`) and `RouteB.Cut.Word.ArenaWF`. -/
theorem facts_and_arenaWF {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hf : certcheck_mach.arena_facts_ok ar = ok true) (ho : ar.overflow = false) :
    Facts ar ∧ ArenaWF ar ∧ ar.nodes.val.length ≤ 1048576 := by
  obtain ⟨fa, hlen⟩ := facts_of_ok hf ho
  exact ⟨fa, (finPre_of_facts fa ar (List.prefix_refl _)).2, hlen⟩

/-- Any `Node.Val 0#u32` in the arena gives a concrete non-vacuous entry in `bootValNode` for
`fnC` (whose parameter `0` has type `.Term`). -/
theorem bootValNode_val0 {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {i : Nat} {Es : Env} {v : FullVal}
    (hi : ar.nodes.val[i]? = some (NodeVal 0#u32)) (hv : Es.val 0 = some v) :
    bootValNode (wArena ar) (vnOf fnC Es (IsParam [0#u32])) i =
      some (BeamcCore.Opt.ssa.ValType.Term, v) := by
  have hw : (wArena ar)[i]? = some (.Val 0#u32) := by
    simp only [wArena, List.getElem?_map, hi, Option.map_some]
    rfl
  have hp : IsParam [0#u32] 0 := ⟨0, 0#u32, rfl, rfl⟩
  have hty : fnC.val_types.val[0]? = some BeamcCore.Opt.ssa.ValType.Term := rfl
  simp [bootValNode, hw, vnOf, hp, hty, hv]

/-- `start_loc` on a `LocMeaning.Val lane (ValExpr.Val u)` entry leaves `Node.Val u` in the arena
when it does not overflow. -/
private theorem start_loc_has_val {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {r : U32} {lane : U8} {u : U32}
    {st st' : certcheck_mach.MState} {alive : Slice U32} {work work' : U64} {code : U8}
    (h : certcheck_mach.path_check.start_loc ar f (.Reg r, MeanVal lane u) st alive work =
      ok (code, ar', st', work'))
    (ho : ar'.overflow = false) :
    ∃ i : Nat, ar'.nodes.val[i]? = some (NodeVal u) := by
  unfold certcheck_mach.path_check.start_loc at h
  obtain ⟨⟨v, ar1⟩, hmn, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [certcheck_mach.path_check.meaning_node, certcheck_mach.path_check.val_expr,
    ssa_sym.sym.Arena.val] at hmn
  obtain ⟨p1, o1, s1⟩ := intern_ok hmn
  have g1 : Grows ar1 ar' := by
    change (if v = ssa_sym.sym.NONE then _ else _) = _ at h
    split at h
    · cases Result.ok_injective h; exact ⟨List.prefix_refl _, id⟩
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _, _⟩, hwx, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _, _⟩, hwe, hwx⟩ := (bind_eq_ok _ _ _).mp hwx
      cases Result.ok_injective hwx
      have g2 := (BeamcProofs.RouteB.Cut.Wexpand.wexpand_sound_of
        (Good := ValSelf) (fun _ _ _ _ g v => valSelf_mono g v)
        (rowSound_valSelf _ _ _) hwe).1
      change (if _ = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · cases Result.ok_injective h; exact g2
      · obtain ⟨⟨ar4, st4⟩, hst, h⟩ := (bind_eq_ok _ _ _).mp h
        dsimp only at h
        obtain ⟨g4, -, -⟩ := BeamcProofs.CertCheck.BootEntry.start_term_spec hst
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases Result.ok_injective h; exact g2.trans g4
  have ho1 : ar1.overflow = false := by
    cases e : ar1.overflow
    · rfl
    · rw [g1.2 e] at ho; cases ho
  rcases o1 with o1 | hnode
  · rw [o1] at ho1; cases ho1
  · exact ⟨v.val, BeamcProofs.RouteB.Cut.Wexpand.prefix_get g1.1 hnode⟩

/-- If `path_loop0` succeeds with `VALID` and `res.1.overflow = false` on a contract whose entries
satisfy `EntryLocR`, any `(.Reg r, MeanVal lane u)` entry in `k.mach_locs` is present as `NodeVal u`
in `res.1`. -/
private theorem path_loop0_val {ps : List U32} {al : List BeamcCore.Opt.certfmt.MachLoc}
    {f : BeamcCore.Opt.ssa.SsaFunction} {k : BeamcCore.Opt.certfmt.ContractExt}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {work : U64} {st0 : certcheck_mach.MState}
    {alive0 : alloc.vec.Vec U32} {code : U8} {i0 : Usize} {res}
    (hk : ∀ x ∈ k.mach_locs.val, EntryLocR ps al x)
    (hs0 : Sorted st0.regs.val)
    (h : certcheck_mach.path_check.path_loop0 ar0 f work k st0 alive0 code i0 = ok res)
    (hi0 : i0.val = 0)
    (_hcode0 : code = opt_verify.VALID)
    (hresC : res.2.2.2.2.2.2.2.2.2.2 = opt_verify.VALID)
    (ho : res.1.overflow = false)
    {r : U32} {lane : U8} {u : U32}
    (hmem : (.Reg r, MeanVal lane u) ∈ k.mach_locs.val) :
    ∃ i : Nat, res.1.nodes.val[i]? = some (NodeVal u) := by
  obtain ⟨m, hm, he⟩ := List.getElem_of_mem hmem
  unfold certcheck_mach.path_check.path_loop0 at h
  refine loop_success _
    (fun x => Sorted x.2.2.1.regs.val ∧
      (x.2.2.2.1 = opt_verify.VALID →
        (x.2.2.2.2.val ≤ m ∨ x.1.overflow = true ∨ ∃ i : Nat, x.1.nodes.val[i]? = some (NodeVal u))))
    (fun y => y.2.2.2.2.2.2.2.2.2.2 = opt_verify.VALID → y.1.overflow = false →
      ∃ i : Nat, y.1.nodes.val[i]? = some (NodeVal u))
    ?_ ?_ (ar0, work, st0, code, i0) res
    ⟨hs0, fun _ => .inl (show i0.val ≤ m by rw [hi0]; exact Nat.zero_le m)⟩ h hresC ho
  · rintro ⟨ar1, w1, st1, c1, j⟩ x' ⟨srt1, inv⟩ step
    unfold certcheck_mach.path_check.path_loop0.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      split at step
      · rename_i hc
        obtain ⟨p, hp, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨c2, ar2, st2, w2⟩, hsl, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j2, hj2, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        obtain ⟨hl, hp'⟩ := vidx_ok _ _ _ hp
        have hpm : p ∈ k.mach_locs.val := by rw [hp']; exact List.getElem_mem hl
        obtain ⟨g2, srt2, -, -, -, -⟩ := start_loc_entry (hk p hpm) srt1 hsl
        refine ⟨srt2, fun hc2 => ?_⟩
        have hjm : j2.val = j.val + 1 := by
          have := UScalar.add_equiv j 1#usize
          rw [hj2] at this; exact this.2.1
        rcases inv hc with hle | hov | ⟨i, hi⟩
        · by_cases eqm : j.val = m
          · have hpeq : p = (.Reg r, MeanVal lane u) := by
              rw [hp']; simp [eqm, he]
            subst hpeq
            cases e2 : ar2.overflow
            · exact .inr (.inr (start_loc_has_val hsl e2))
            · exact .inr (.inl rfl)
          · exact .inl (show j2.val ≤ m by dsimp only at hle; omega)
        · exact .inr (.inl (g2.2 hov))
        · exact .inr (.inr ⟨i, BeamcProofs.RouteB.Cut.Wexpand.prefix_get g2.1 hi⟩)
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨ar1, w1, st1, c1, j⟩ y ⟨-, inv⟩ step
    unfold certcheck_mach.path_check.path_loop0.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · cases Result.ok_injective step
        intro hcv; exact absurd hcv (by assumption)
    · rename_i hge
      cases Result.ok_injective step
      intro hcv hov
      rcases inv hcv with hle | ht | hex
      · exfalso
        have hlen : k.mach_locs.val.length ≤ j.val := by
          simp [alloc.vec.Vec.len] at hge; scalar_tac
        dsimp only at hle
        omega
      · rw [ht] at hov; cases hov
      · exact hex

/-- `Fr` preserves any `Node.Val u` entry when the later arena does not overflow and stays below
`SsaSym.NONE`. -/
private theorem fr_nodeVal {a b : BeamcCore.Opt.ssa_sym.sym.Arena} {u : U32} {i : Nat}
    (fr : BeamcProofs.RouteB.Checker.ArenaFrame.Fr a b)
    (hb_ov : b.overflow = false)
    (hb_lt : b.nodes.val.length < BeamcProofs.SsaSym.NONE)
    (hi : a.nodes.val[i]? = some (NodeVal u)) :
    b.nodes.val[i]? = some (NodeVal u) := by
  have hlt_abs : (BeamcProofs.SsaSym.Ext.absArena b).length < BeamcProofs.SsaSym.NONE := by
    simpa [BeamcProofs.SsaSym.Ext.absArena] using hb_lt
  have hpre := fr.2 hb_ov hlt_abs
  have hi_abs : (BeamcProofs.SsaSym.Ext.absArena a)[i]? = some (.val u.val) := by
    simp [BeamcProofs.SsaSym.Ext.absArena, hi, NodeVal, BeamcProofs.SsaSym.Ext.absNode]
  have hb_abs := BeamcProofs.RouteB.Cut.Wexpand.prefix_get hpre hi_abs
  simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map] at hb_abs
  cases hn : b.nodes.val[i]? with
  | none => simp [hn] at hb_abs
  | some n =>
    simp [hn] at hb_abs
    cases n <;> simp [BeamcProofs.SsaSym.Ext.absNode, NodeVal] at hb_abs ⊢
    · exact UScalar.eq_of_val_eq hb_abs
    · split at hb_abs <;> cases hb_abs

/-- If `path` succeeds with `VALID`, the `path_loop0` arena grows via `ArenaFrame.Fr` into the
returned arena `a`, and the initial `st0` passed to `path_loop0` has sorted empty registers. -/
private theorem path_fr_after_loop0 (gcG : GcGrows)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {segs : Slice opt_verify.seg.Segment} {cert : BeamcCore.Opt.certfmt.Cert} {pi ci : Usize}
    {bifs : Slice (U32 × U32 × Usize)} {abi : certcheck_mach.path_check.Abi}
    {work : U64} {a : BeamcCore.Opt.ssa_sym.sym.Arena} {w : U64}
    (h : certcheck_mach.path_check.path ar f segs cert pi ci bifs abi work =
      ok (opt_verify.VALID, a, w)) :
    ∃ (hci : ci.val < cert.contracts.val.length)
      (ar1a ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (work1 : U64)
      (st0 st1 : certcheck_mach.MState) (alive0 : alloc.vec.Vec U32),
      Sorted st0.regs.val ∧
      certcheck_mach.path_check.path_loop0 ar1a f work cert.contracts.val[ci.val]
        st0 alive0 opt_verify.VALID 0#usize =
        ok (ar2, work1, cert.contracts.val[ci.val].copies, cert.contracts.val[ci.val].claims,
          cert.contracts.val[ci.val].pending, cert.contracts.val[ci.val].avail,
          cert.contracts.val[ci.val].live, cert.contracts.val[ci.val].mach,
          cert.contracts.val[ci.val].mach_locs, st1, opt_verify.VALID) ∧
      BeamcProofs.RouteB.Checker.ArenaFrame.Fr ar2 a := by
  have j0 := @BeamcProofs.CertCheck.PathGrows.gt_reg_get
  have j1 := @BeamcProofs.CertCheck.PathGrows.gt_exit_ok
  have j2 := @BeamcProofs.CertCheck.PathGrows.gt_csr_exit_ok
  have j3 := @BeamcProofs.CertCheck.PathGrows.gt_raise_ok
  have j4 := @BeamcProofs.CertCheck.PathGrows.gt_path_loop3
  have j5 := @BeamcProofs.CertCheck.PathGrows.gt_path_loop5
  unfold certcheck_mach.path_check.path at h
  obtain ⟨pc, hpc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨px, hpx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hpcl, rfl⟩ := vidx_ok _ _ _ hpc
  obtain ⟨hpxl, rfl⟩ := vidx_ok _ _ _ hpx
  obtain ⟨k, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hkl, rfl⟩ := vidx_ok _ _ _ hk
  obtain ⟨seg, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st0, hst0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨vub, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨vraw, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨homes, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨alive0, ar1a⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar2, work1, v5, v6, v7, v8, v9, mc, v10, st1, code⟩, h1, h⟩ :=
    (bind_eq_ok _ _ _).mp h
  rcases BeamcProofs.CertCheck.PathRank.path_loop0_k h1 with ⟨_, _, _, _, e1⟩
  simp only [Prod.mk.injEq] at e1
  rcases e1 with ⟨-, -, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, -⟩
  change (if (code != opt_verify.VALID) = true then _ else _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hne, h⟩ | ⟨hcode, h⟩
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    simp [e.1] at hne
  have hcode' := BeamcProofs.CertCheck.PathRank.bne_false hcode
  subst hcode'
  obtain ⟨⟨ar3, st2⟩, hheap, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v11, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨l, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v12, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lt, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨al, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v13, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v14, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v15, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ci1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar40, l1⟩, hsf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨o, ar4⟩, hpr, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases o with _ | br
  · change ok _ = _ at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact absurd e.1 BeamcProofs.SsaSym.Ext.nv_sync
  obtain ⟨tr, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨stM, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar5, work2, pc1, st3, code1, ps, cur, tend⟩, hloop, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if (code1 != opt_verify.VALID) = true then _ else _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hne, h⟩ | ⟨hcode1, h⟩
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    simp [e.1] at hne
  have hcode1' := BeamcProofs.CertCheck.PathRank.bne_false hcode1
  subst hcode1'
  obtain ⟨i5, -, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if _ then _ else _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact absurd e.1 BeamcProofs.SsaSym.Ext.nv_sync
  obtain ⟨v16, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar7, stH, hpv⟩, hh1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨stH2, hp0⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨stH3, rm⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mv, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨pst, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨fo, ar8, ps1, work3⟩, hsrc, h⟩ := (bind_eq_ok _ _ _).mp h
  have g4 : BeamcProofs.RouteB.Checker.ArenaFrame.Fr ar2 ar3 := by
    refine BeamcProofs.CertCheck.PathGrows.gt_apply (f := fun x => x.1) hheap ?_
    split
    · exact BeamcProofs.RouteB.Checker.ArenaFrame.gt_bind_snd1 j0 (fun _ _ =>
        BeamcProofs.RouteB.Checker.ArenaFrame.gt_ok (BeamcProofs.RouteB.Checker.ArenaFrame.Fr.refl _))
    · exact BeamcProofs.RouteB.Checker.ArenaFrame.gt_ok (BeamcProofs.RouteB.Checker.ArenaFrame.Fr.refl _)
  have g5 : BeamcProofs.RouteB.Checker.ArenaFrame.Fr ar3 ar40 :=
    BeamcProofs.CertCheck.PathGrows.fr_grows (BeamcProofs.CertCheck.StartGrows.startFacts_grows hsf)
  have g6 : BeamcProofs.RouteB.Checker.ArenaFrame.Fr ar40 ar4 :=
    BeamcProofs.CertCheck.PathGrows.fr_grows (BeamcProofs.CertCheck.CutWalk.paired_results_grow hpr)
  have g7 : BeamcProofs.RouteB.Checker.ArenaFrame.Fr ar4 ar5 := by
    obtain ⟨n, stp, e, -, hw⟩ := BeamcProofs.CertCheck.CutWalk.path_loop1_walk hloop
    have g := BeamcProofs.CertCheck.CutWalk.walkRun_grow
      ⟨fun _ => 0, fun _ => 0, none, none, none⟩ gcG
      (BeamcProofs.CertCheck.CutWalk.barGrows gcG) hw (.inr fun k hk => by cases hk)
    exact BeamcProofs.RouteB.Checker.ArenaFrame.Fr.of_grows ⟨g.1, g.2⟩
  have g8 : BeamcProofs.RouteB.Checker.ArenaFrame.Fr ar5 ar7 := by
    refine BeamcProofs.CertCheck.PathGrows.gt_apply (f := fun x => x.1) hh1 ?_
    split
    · exact BeamcProofs.RouteB.Checker.ArenaFrame.gt_ok (BeamcProofs.RouteB.Checker.ArenaFrame.Fr.refl _)
    · exact BeamcProofs.RouteB.Checker.ArenaFrame.gt_bind_snd1 j0 (fun _ _ =>
        BeamcProofs.RouteB.Checker.ArenaFrame.gt_ok (BeamcProofs.RouteB.Checker.ArenaFrame.Fr.refl _))
  have g9 : BeamcProofs.RouteB.Checker.ArenaFrame.Fr ar7 ar8 :=
    BeamcProofs.CertCheck.PathGrows.gt_src_walk _ hsrc
  have g10 : BeamcProofs.RouteB.Checker.ArenaFrame.Fr ar8 a := by
    generalize cert.paths.val[pi.val] = px at h
    generalize cert.cut.paths.val[pi.val] = pc at h
    refine BeamcProofs.CertCheck.PathGrows.gt_apply (f := fun x => x.2.1) h ?_
    open BeamcProofs.RouteB.Checker.ArenaFrame BeamcProofs.RouteB.Checker.JustifiesFrame
      BeamcProofs.RouteB.Checker.SrcFrame in
    clear * - j1 j2 j3 j4 j5
    kcrawl
  unfold certcheck_mach.MState.new at hst0
  cases Result.ok_injective hst0
  exact ⟨hkl, ar1a, ar2, work1, _, st1, alive0, by simp [Sorted], h1,
    (((((g4.trans g5).trans g6).trans g7).trans g8).trans g9).trans g10⟩

private theorem cert2_cutOf0 :
    certcheck_mach.path_check.path_of_cut cert2.cut 0#usize 0#usize = ok true := by
  certcheck_eval

/-- **Real compiled `inv0` premises for `stF0` function 2 (`fnC`, `cert2`)**:
`GcGrows` is discharged by `CutStepGlue.gcGrows`, `Facts` (with `ValKids`) and `ArenaWF` come from
`arena_facts_ok` and `checkMach_allPaths`, no contract value is `NONE`, cut 0's contract names
a real value leaf `NodeVal 0#u32` at `Reg 7`, and `d.arE` explicitly contains that leaf and is
non-empty (`0 < d.arE.nodes.val.length`). -/
theorem fnC_inv0_premises :
    ∃ (sigs : Slice (U32 × U32)) (d : CutFnData),
      d.Accepts stF0.low .LinuxX86_64 stF0.mach certsF0 sigs 2 ∧
      d.lf.ssa = fnC ∧
      d.cert = cert2 ∧
      GcGrows ∧
      d.arE.overflow = false ∧
      Facts d.arE ∧
      ArenaWF d.arE ∧
      0 < d.arE.nodes.val.length ∧
      d.arE.nodes.val.length ≤ 1048576 ∧
      (∃ i : Nat, d.arE.nodes.val[i]? = some (NodeVal 0#u32)) ∧
      (∀ c (hc : c < d.cert.contracts.val.length) v,
        Named (d.cert.contracts.val[c]).mach_locs.val v →
          v ≠ ssa_sym.sym.NONE.val) ∧
      (∀ hc : 0 < d.cert.contracts.val.length,
        (BeamcCore.Opt.certfmt.MachLoc.Reg 7#u32, MeanVal 0#u8 0#u32) ∈
          (d.cert.contracts.val[0]).mach_locs.val) := by
  let E := envF0 (World := Bool) BeamcProofs.Top.ThunkReturnLive.runtimeLive
  obtain ⟨sigs, D, W, -, A⟩ :=
    exists_data accepted_f0 (linked_f0 (World := Bool) BeamcProofs.Top.ThunkReturnLive.runtimeLive)
      (lowOf stF0) none
      (by rw [BeamcProofs.Top.F0.ComposeWitness.funcs_len3]; decide)
      rt_f0_all
  have hg : 2 < stF0.mach.functions.val.length := by
    rw [BeamcProofs.Top.F0.ComposeWitness.funcs_len3]; decide
  have acc := A.acc 2 hg
  have hcert : (D 2).cert = cert2 := by
    have h := acc.cert
    simp [certsF0, BeamcProofs.Top.F0.RunData.slice] at h
    exact h.symm
  have hlf : (D 2).lf.ssa = fnC := by
    have h := BeamcProofs.Top.CutProg.row_of A BeamcProofs.Top.CutInst.hp_lowOf hg
    rcases BeamcProofs.Top.F0.CutSrcChecked.fn_cases h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩
    · omega
    · omega
    · exact e
  obtain ⟨ho, -, hall⟩ := checkMach_allPaths gcGrows acc.listed acc.bifs
  obtain ⟨fa, wf, hlen⟩ := facts_and_arenaWF acc.facts ho
  -- Obtain EntryLocR for cert2's cut 0 contract from check_mach_listed
  have hval_in : ∃ i : Nat, (D 2).arE.nodes.val[i]? = some (NodeVal 0#u32) := by
    obtain ⟨-, e, he, -, hb0e, hkl, hok⟩ :=
      BeamcProofs.CertCheck.BootAccept.checkMach_entry acc.listed
    have he0 : e = 0 := by
      have : (D 2).cert.cut.cuts.val.length = 1 := by rw [hcert]; rfl
      omega
    have harch : E.arch = BeamcProofs.Sim.MachEv.Arch.x86 := rfl
    have hcArg : E.arch.cArgs = BeamcProofs.CertCheck.CutArgLoc.regArgs .LinuxX86_64 := by
      rw [harch]; rfl
    have ver : BeamcProofs.Opt.Preserve.VerifiedFacts (D 2).lf.ssa := by
      rw [hlf]; exact .of_verify BeamcProofs.Top.F0.CutSrcChecked.verified_C
    have fits : BeamcProofs.Opt.FullPassSound.Gvn.instructionCount (D 2).lf.ssa.blocks.val < 2 ^ 32 := by
      rw [hlf]; decide +kernel
    have raw : BeamcProofs.SsaSym.Ext.RawFlow (D 2).lf.ssa := by
      rw [hlf]; exact BeamcProofs.SsaSym.Ext.rawFlow_noGet (by decide +kernel)
    have ea := entryAbiCtx_cutCtxOf acc E (lowOf stF0) none ver fits hcArg raw
    obtain ⟨b0, hb0, hps⟩ := ea.block0
    have hloc := BeamcProofs.CertCheck.BootEntry.entry_ok_spec hb0 hok
    rw [hps] at hloc
    have hk : ∀ x ∈ ((D 2).cert.contracts.val[0]).mach_locs.val,
        EntryLocR (cutCtxOf E (lowOf stF0) none 2 (D 2)).entry (D 2).abi.arg_locs.val x := by
      intro x hx
      have hx' : x ∈ ((D 2).cert.contracts.val[e]).mach_locs.val := by
        simpa [he0] using hx
      exact entryLocR_of_regsCtx
        (BeamcProofs.RouteB.Checker.CutBoot.argsInRegsCtx_of ea) hx' (hloc x hx')
    obtain ⟨ar0, w0, ar', -, frE, hp⟩ := hall 0#usize (by rw [hcert]; decide)
    obtain ⟨w', hpath⟩ := hp 0#usize (by rw [hcert]; exact cert2_cutOf0) (by decide)
    obtain ⟨_, ar1a, ar2, _, st0, _, alive0, hs0, hl0, fr2⟩ := path_fr_after_loop0 gcGrows hpath
    have hnone : (D 2).arE.nodes.val.length < BeamcProofs.SsaSym.NONE := by
      unfold BeamcProofs.SsaSym.NONE; omega
    have fr2E : BeamcProofs.RouteB.Checker.ArenaFrame.Fr ar2 (D 2).arE := fr2.trans frE
    have ho2 : ar2.overflow = false := by
      cases e : ar2.overflow
      · rfl
      · rw [fr2E.1 e] at ho; cases ho
    obtain ⟨i, hi⟩ :=
      path_loop0_val hk hs0 hl0 rfl rfl rfl ho2
        (by
          have hmem := cert2_has_val (by decide)
          have hlen_c : 0 < (D 2).cert.contracts.val.length := by rw [hcert]; decide
          simpa [hcert] using hmem)
    exact ⟨i, fr_nodeVal fr2E ho hnone hi⟩
  have hpos : 0 < (D 2).arE.nodes.val.length := by
    obtain ⟨i, hi⟩ := hval_in
    exact Nat.lt_of_le_of_lt (Nat.zero_le i) (List.getElem?_eq_some_iff.mp hi).1
  refine ⟨sigs, D 2, acc, hlf, hcert, gcGrows, ho, fa, wf, hpos, hlen, hval_in,
    BeamcProofs.Top.CutFnStat.named_ne_none acc E (lowOf stF0) none,
    fun hc => by
      simp only [hcert] at hc ⊢
      exact cert2_has_val hc⟩

/-- **Real compiled boot-pinned `inv0` witness on `stF0` function 2 (`fnC`, `cert2`)**:
for any boot state `s0` of `fnC` (`Init`, `BootOk`, `SafeFrom`), `CutBoot.bootContract_ctx`
(the core of `Top.CutBootOf.bootContract_cutCtxOf` / `bootAt_cut_ctx`) binds `EntryPin`'s
`sp`/`ctx`/`view` directly to `s0` and establishes `CutContract` at cut `0`, while `d.arE` is
non-empty with a concrete `NodeVal 0#u32` node whose `bootValNode` entry is non-vacuously
`some (.Term, v)`. -/
theorem fnC_boot_inv0_witness
    {sigs : Slice (U32 × U32)} {d : CutFnData}
    (acc : d.Accepts stF0.low .LinuxX86_64 stF0.mach certsF0 sigs 2)
    (hlf : d.lf.ssa = fnC) (_hcert : d.cert = cert2)
    (hpos : 0 < d.arE.nodes.val.length)
    (hval : ∃ i : Nat, d.arE.nodes.val[i]? = some (NodeVal 0#u32))
    {s0 : BeamcProofs.Sim.MachEv.State Bool}
    (init : BeamcProofs.Sim.MachEv.Init
      (envF0 (World := Bool) BeamcProofs.Top.ThunkReturnLive.runtimeLive).arch
      BeamcProofs.Sim.F0.AbiWitness.abiReal
      (envF0 (World := Bool) BeamcProofs.Top.ThunkReturnLive.runtimeLive).prog 2 s0)
    {fc : BeamcProofs.Sim.MachRel.FuncCert}
    (hfc : (certCut stF0.low (lowOf stF0)).funcs 2 = some fc)
    {process : Process Bool} {args : List FullVal}
    (boot : BeamcProofs.Sim.F0.BootOk
      (envF0 (World := Bool) BeamcProofs.Top.ThunkReturnLive.runtimeLive).arch
      BeamcProofs.Sim.F0.AbiWitness.abiReal
      (envF0 (World := Bool) BeamcProofs.Top.ThunkReturnLive.runtimeLive).prog
      (envF0 (World := Bool) BeamcProofs.Top.ThunkReturnLive.runtimeLive).runtime s0 fc process args)
    (safe : BeamcProofs.Top.SafeFrom
      (FullSsa.step
        (envF0 (World := Bool) BeamcProofs.Top.ThunkReturnLive.runtimeLive).runtime
        (envF0 (World := Bool) BeamcProofs.Top.ThunkReturnLive.runtimeLive).code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    let E := envF0 (World := Bool) BeamcProofs.Top.ThunkReturnLive.runtimeLive
    let X := cutCtxOf E (lowOf stF0) none 2 d
    ∃ (e : Nat) (eC : Nat → BitVec 64) (pin : EntryPin),
      pin.sp = s0.m.regs E.arch.spReg ∧
      pin.ctx = s0.proc.ctxAddr ∧
      pin.view = BeamcProofs.Sim.MachEv.heapView E.arch E.prog s0 ∧
      CutContract X eC pin e (State.initial ⟨fc.modAtom, fc.base⟩ process args) s0 ∧
      0 < d.arE.nodes.val.length ∧
      ∃ i : Nat, d.arE.nodes.val[i]? = some (NodeVal 0#u32) ∧
        ∀ (Es : Env) (v : FullVal), Es.val 0 = some v →
          bootValNode (wArena d.arE) (vnOf fnC Es (IsParam [0#u32])) i =
            some (BeamcCore.Opt.ssa.ValType.Term, v) := by
  let E := envF0 (World := Bool) BeamcProofs.Top.ThunkReturnLive.runtimeLive
  let X := cutCtxOf E (lowOf stF0) none 2 d
  have harch : E.arch = BeamcProofs.Sim.MachEv.Arch.x86 := rfl
  have hc : E.arch.cArgs = BeamcProofs.CertCheck.CutArgLoc.regArgs .LinuxX86_64 := by
    rw [harch]; rfl
  have ver : BeamcProofs.Opt.Preserve.VerifiedFacts d.lf.ssa := by
    rw [hlf]; exact .of_verify BeamcProofs.Top.F0.CutSrcChecked.verified_C
  have fits : BeamcProofs.Opt.FullPassSound.Gvn.instructionCount d.lf.ssa.blocks.val < 2 ^ 32 := by
    rw [hlf]; decide +kernel
  have raw : BeamcProofs.SsaSym.Ext.RawFlow d.lf.ssa := by
    rw [hlf]; exact BeamcProofs.SsaSym.Ext.rawFlow_noGet (by decide +kernel)
  obtain ⟨hlo0, hhi⟩ := cut_abi_stack_x86 acc.abi
  have hbc : BootCtxArgs X.arch BeamcProofs.Sim.F0.AbiWitness.abiReal X.prog s0 fc args := by
    refine BeamcProofs.RouteB.Checker.CutBootNative.bootCtxArgs_of_bootOk boot ?_
    show args.length ≤ E.arch.cArgs.length + 16
    rw [hc]
    exact args_fit_of_accepts acc hfc boot.count
  have hrg : EntryRegions X s0 (s0.m.regs X.arch.spReg) s0.proc.ctxAddr := by
    refine entryRegions_real (X := X) init hlo0 ?_ ?_ rfl
    · show d.abi.stack_hi.val ≤ E.arch.raPush
      rw [hhi, harch]; decide
    · show E.arch.raPush ≤ 8
      rw [harch]; decide
  obtain ⟨e, -, -, -, eC, pin, ⟨hsp, hctx, hview⟩, hcontract⟩ :=
    bootContract_ctx (X := X) acc.listed rfl init (fcLink_cutCtxOf acc E (lowOf stF0) none hfc)
      (entryAbiCtx_cutCtxOf acc E (lowOf stF0) none ver fits hc raw) boot hbc safe hrg
  obtain ⟨i, hi⟩ := hval
  exact ⟨e, eC, pin, hsp, hctx, hview, hcontract, hpos, i, hi,
    fun Es v hv => bootValNode_val0 hi hv⟩

end BeamcProofs.Top.F0.Inv0Witness

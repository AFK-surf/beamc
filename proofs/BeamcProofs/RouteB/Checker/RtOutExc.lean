import BeamcProofs.RouteB.Checker.RtOutPrim

/-!
# What a primitive's call did, on the run (`StepFacts.out` at `Prim`; EXC-RAW)

`out_prim` is `RtcallClause.RtOut` at a `CallRt Prim`. A `ReRaise` raised (`RtOutPrim.prim_site`), and the callers are
as the unwinding needs them (`RtOutRun.unwStacked_here`). A `GetException` came back: the source, whose frame holds the
exception, lands at the next row with its class, its reason and its raw stack trace, and the machine is back at the op
after the call with the same three in the first three x registers' words.

Its results come back in `ctx` words, not in the return register, so the target's half is `BarTgtRun.barTgt_at` at those
places (`XPlace`), and what the source reads is an `ExcRow`: `prim_places` says which word holds which of the barrier's
three results.

Named premise: `RtOutPrim.PrimOk`. The consumer is `StepsOwed.steps_owed`.
-/

namespace BeamcProofs.RouteB.Checker.RtOutExc

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarPlace (Place Has CtxOff ctxOff_of)
open BeamcProofs.CertCheck.BarRetReg (LocAt OnlyPlaces callClobbers_onlyRets)
open BeamcProofs.CertCheck.BarResHeld (valued)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CutArgLoc (ctxOffXRegs)
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.FinishBarrierRun (CtxXNode)
open BeamcProofs.CertCheck.GcTgtWalk (step_tree_roots)
open BeamcProofs.CertCheck.RetWord (pwOf wordAt)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc exec_landing)
open BeamcProofs.Opt.Extracted.SinkLayout (Defines UniqueDefs)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.BarTgtRun (BarAnswer RetsOpen back_at barHere_of_run barTgt_at barrier_at)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CallClause (BarHere)
open BeamcProofs.RouteB.Checker.CallHomes (homes_bar)
open BeamcProofs.RouteB.Checker.CallResume (NotArith facts_next noArithAt_of)
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun (EpochOpens entry_inline row_run)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.PrimStep
open BeamcProofs.RouteB.Checker.RetSiteOf (CallOp NextOk)
open BeamcProofs.RouteB.Checker.RtcallArm (Answered)
open BeamcProofs.RouteB.Checker.RtcallClause
open BeamcProofs.RouteB.Checker.RtOutMakeFun (stack_makeFun)
open BeamcProofs.RouteB.Checker.RtOutPrim
open BeamcProofs.RouteB.Checker.RtOutRun (bar_here not_atTail unwStacked_here)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StayRunsOf (atrav_next macro_at)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.Cut.Word (sil_det)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.Sim.MachEv (Arch heapView)
open BeamcProofs.Ssa (deref_val)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep RawId step_at safeFrom_next safeFrom_now)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## The source's landing -/

/-- **Of a `GetException`'s results only the third is a raw stack trace**: each value has one definition. -/
theorem not_raw {f : BeamcCore.Opt.ssa.SsaFunction} (uniq : UniqueDefs f) {b k : Nat}
    {blk : BeamcCore.Opt.ssa.SsaBlock} (hb : f.blocks.val[b]? = some blk)
    {ds us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {x : Option BeamcCore.Opt.ssa.BlockId}
    (hk : blk.instrs.val[k]? = some (.Prim ds .GetException us x)) {j : Nat} {d : BeamcCore.Opt.ssa.ValId}
    (hd : ds.val[j]? = some d) (hj : j ≠ 2) : ¬ RawId f d := by
  have here : Defines f d b (some k) := ⟨blk, _, hb, hk, List.mem_of_getElem? hd⟩
  have nd : ds.val.Nodup := by
    have h1 := (List.nodup_flatMap.mp uniq).1 blk (List.mem_of_getElem? hb)
    unfold BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions at h1
    exact (List.nodup_flatMap.mp (List.nodup_append.mp h1).2.1).1 _ (List.mem_of_getElem? hk)
  intro r
  cases r with
  | @get blk2 ds2 ar x2 _ hb2 hi2 hv2 =>
    obtain ⟨b2, hb2'⟩ := List.getElem?_of_mem hb2
    obtain ⟨k2, hk2⟩ := List.getElem?_of_mem hi2
    have there : Defines f d b2 (some k2) := ⟨blk2, _, hb2', hk2, List.mem_of_getElem? hv2⟩
    obtain ⟨eb, ek⟩ := Defines.unique uniq here there
    cases ek
    subst eb
    obtain rfl := Option.some.inj (hb.symm.trans hb2')
    have e := Option.some.inj (hk.symm.trans hk2)
    injection e with e1
    subst e1
    exact hj ((List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hd).1 nd).mp (hd.trans hv2.symm))
  | param _ _ ht _ hp _ =>
    have there : Defines f d _ none := ⟨_, ht, List.mem_of_getElem? hp⟩
    cases (Defines.unique uniq here there).2

section Source
variable {P : WProg World} {mabi : MachEv.Abi} {g : Nat} {σ1 : State World} {σt : MachEv.State World} {b k : Nat}
  {sb : BeamcCore.Opt.ssa.SsaBlock} {ds us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}

/-- **A `GetException` lands** at the next row with the held exception's class, reason and raw stack trace, silently,
and the frame holds it no more. -/
theorem getException_lands (Q : SrcPrim P mabi g σ1 σt b k sb ds .GetException us)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1) (d3 : ds.val.length = 3)
    {h : Handler} {e : Exception} (hc : σ1.frame.caught = some (h, e)) :
    ∃ σ', FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next [] σ' ∧
      ExcLand (P.X g) (.Prim ds .GetException us none) σ1 σ'
        [.atom (Beam.classAtom e.cls), e.reason, .rawStacktrace e.cls e.stacktrace] ∧
      ProcKeep σ1 σ' ∧ σ'.frame.caught = none := by
  obtain ⟨empty, -⟩ := getException_held Q safe
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := Q.rows
  obtain rfl : sb = blk := Option.some.inj (Q.hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ Q.hk
  rw [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt_landing .tryHandler ds us empty] at lowered
  obtain rfl := Option.some.inj lowered
  have hs := step_at (runtime := (P.X g).runtime) (code := (P.X g).code) (s := σ1)
    (by rw [Q.md, Q.pc]; exact hcode k _ hrw)
  have kind : h.kind = .tryHandler := by
    by_contra ne
    refine absurd ?_ (safeFrom_now safe)
    rw [hs]
    simp only [FullSsa.exec, FullSsa.execExt, hc, if_neg ne]
  rw [exec_landing (P.X g).runtime (P.X g).code σ1 .tryHandler (ds.val.map (slot (P.X g).entry)) h e hc kind (by
    rw [List.length_map, d3]
    rfl)] at hs
  refine ⟨_, hs, ⟨⟨_, _, _, rfl⟩, rfl, rfl, safeFrom_next safe (BeamcProofs.Top.resumeStep_next hs), d3, ?_⟩,
    ⟨rfl, rfl, rfl, rfl, id, fun _ h => by cases h⟩, rfl⟩
  show ((ds.val.map (slot (P.X g).entry)).zip _).foldl _ _ = (ds.val.zip _).foldl _ _
  rw [List.zip_map_left, List.foldl_map]
  rfl

end Source

/-! ## Where the results come back -/

/-- **The first three x registers' words**, where a `GetException` leaves its results. -/
def XPlace (p : Place) : Prop := ∃ j, j < 3 ∧ p = .ctx (BitVec.ofNat 64 (ctxOffXRegs + 8 * j))

/-- The address of an x register's word is one from before the barrier: the nodes a barrier's results add are fresh. -/
theorem ctxX_back {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {vals res : List U32}
    (l1 : BeamcProofs.CertCheck.TgtBarrier.L1Inv ar vals ar1 res) (no : ar1.overflow = false) {x : Nat}
    (h : CtxXNode ar1 x) : CtxXNode ar x := by
  have back : ∀ {i : Nat} {n : BeamcCore.Opt.ssa_sym.sym.Node}, ar1.nodes.val[i]? = some n → (∀ q, n ≠ .Fresh q) →
      ar.nodes.val[i]? = some n := by
    intro i n hi ne
    rcases Nat.lt_or_ge i ar.nodes.val.length with lt | ge
    · obtain ⟨t, e⟩ := l1.1
      rw [← e, List.getElem?_append_left lt] at hi
      exact hi
    · obtain ⟨q, hq⟩ := l1.2.2.1 no i n ge hi
      exact absurd hq (ne q)
  rcases h with h | ⟨b, k, c, h, hb, hk⟩
  · exact .inl (back h nofun)
  · exact .inr ⟨b, k, c, h.imp (fun h => back h nofun) (fun h => back h nofun), back hb nofun, back hk nofun⟩

/-- Of writes the first of which have no value and the others one, `j` of the first `ws0.length + j` take a result. -/
theorem valued_tail {ws0 new : List opt_verify.seg.Write} (h0 : ∀ w ∈ ws0, w.val = ssa_sym.sym.NONE)
    (h1 : ∀ w ∈ new, w.val ≠ ssa_sym.sym.NONE) {j : Nat} (hj : j ≤ new.length) :
    valued ((ws0 ++ new).take (ws0.length + j)) = j := by
  have z : ws0.countP (fun w => decide (w.val ≠ ssa_sym.sym.NONE)) = 0 :=
    List.countP_eq_zero.mpr fun w hw => by simp [h0 w hw]
  have o : (new.take j).countP (fun w => decide (w.val ≠ ssa_sym.sym.NONE)) = (new.take j).length :=
    List.countP_eq_length.mpr fun w hw => by simp [h1 w (List.mem_of_mem_take hw)]
  unfold valued
  rw [List.take_length_add_append, List.countP_append, z, o, List.length_take]
  omega

/-- One call names one primitive. -/
theorem code_same {W : SegCalls} {c : Call W.mf W.sigs W.atoms} {a a' : SymStep} {code code' nr nr' n n' : U32}
    {key key' : alloc.vec.Vec U64} {xs xs' : alloc.vec.Vec U32} {ro ro' : alloc.vec.Vec opt_verify.seg.Loc}
    (B : PrimStep W c a code nr n key xs ro) (B' : PrimStep W c a' code' nr' n' key' xs' ro') : code' = code := by
  obtain ⟨r1, h1, d1⟩ := B.desc
  obtain ⟨r1', h1', d1'⟩ := B'.desc
  obtain rfl := Option.some.inj (h1.symm.trans h1')
  have e := d1.symm.trans d1'
  simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at e
  exact e.1.symm

/-- A `GetException` has three results. -/
theorem three_results {W : SegCalls} {c : Call W.mf W.sigs W.atoms} {a : SymStep} {nr n : U32}
    {key : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (B : PrimStep W c a 18#u32 nr n key xs ro) : nr = 3#u32 := by
  rcases B.row with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h (by first | decide | simp | scalar_tac)

/-- A primitive's row collects. -/
theorem collects_prim : certcheck_mach.barrier_collects 7#u32 = ok true := by
  rw [BeamcProofs.CertCheck.BarrierRow.barrier_collects_eq]
  simp (config := { decide := true }) [BeamcProofs.CertCheck.BarrierRow.IsArith, mach_verify.segprod.B_BIFCMP,
    mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB]

section Here
variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {g c k0 i : Nat} {π : Nat → Nat}
  {p : CPath} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {σt : MachEv.State World} {pi ci : Usize}
  {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {t : List (Nat × Nat)} {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
  {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
  {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}

/-- The word of x register `j`, read as the walk reads a place and as the runtime writes it. -/
theorem wordAt_x (S : ProgStat P mabi row sigs) (hg : g < P.nfun) {σb : MachEv.State World}
    (hctx : σb.m.regs P.arch.ctxReg = σb.proc.ctxAddr) {j : Nat} (hj : j < 16) :
    wordAt (P.X g) (Reads.ofState σb.m) (.ctx (BitVec.ofNat 64 (ctxOffXRegs + 8 * j))) =
      MachEv.ctxWord mabi σb (.xReg j) := by
  obtain ⟨eA, -⟩ := S.shared g hg
  show σb.m.mem.read64 (σb.m.regs (P.X g).arch.ctxReg + BitVec.ofNat 64 (ctxOffXRegs + 8 * j)) =
    σb.m.mem.read64 (σb.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff (.xReg j)))
  rw [eA, hctx, S.call.hoff j hj]

/-- **A primitive's barrier step** as `barTgt_at` reads it. -/
theorem prim_answer (G : MoveStat P g) (hs : ci.val < (P.X g).segs.val.length) {j : Nat} {a : SymStep}
    (ha : ((P.X g).segs.val[ci.val]'hs).steps.val[j]? = some a) {code nr n : U32} {immB : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc} (nr16 : nr.val ≤ 16)
    (B : PrimStep (P.W g) cl a code nr n immB xs ro) : BarAnswer P g cl a 7#u32 immB xs ro := by
  obtain ⟨arX, ws0, arY, ar3, -, hcc, hxr, hcr, gA⟩ := B.writes
  obtain ⟨new, ew, -, -⟩ := BeamcProofs.CertCheck.SegprodSound.xreg_results_writes nr16 hxr
  have noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val := by
    have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
      (step_tree_roots (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps (G.chk ci hs) _ a ha).2 B.kind)
    rwa [deref_val] at h
  exact ⟨B.kind, collects_prim,
    ⟨cl.pB, _, ws0, arX, arY, rfl, hcc, fun w hw => by rw [ew]; exact List.mem_append_left _ hw⟩,
    ⟨cl.pB, ar3, cl.arA, hcr, gA⟩, noNone⟩

set_option maxHeartbeats 1000000 in
/-- **Which word holds which result of a `GetException`**: only the first three x registers' words get a value, the
barrier has three results, and result `j` is in word `j`. -/
theorem prim_places (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    {a : SymStep} (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a) {n : U32}
    {immB : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (B : PrimStep (P.W g) cl a 18#u32 3#u32 n immB xs ro) :
    OnlyPlaces (wArena ar) XPlace a.writes.val ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results.val.length = 3 ∧
        ∀ (j : Nat) r, bar.results.val[j]? = some r →
          Has (wArena ar2) st2 (.ctx (BitVec.ofNat 64 (ctxOffXRegs + 8 * j))) r.val := by
  have F := S.fn g hg
  have gc := CutStepGlue.gcGrows
  obtain ⟨est, -⟩ := barrier_at H.iter
  have hstp : ((P.X g).segs.val[ci.val]'H.hs).steps.val[step.val]? = some a := by
    rw [← est] at ha
    exact ha
  -- the walk's words before the barrier
  obtain ⟨_, _, _, coh, -⟩ := id H.body
  obtain ⟨below, -, -, -, E, ρ, φ, co, -⟩ := BeamcProofs.CertCheck.CutWalk.stop_coh
    (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) H.iter H.facts H.noNew coh
  have pv := co.pv
  have cs : BeamcProofs.CertCheck.SegprodSound.CS E ρ ar := ⟨H.facts.1, H.facts.2.2.2.1, pv⟩
  -- the event: the results, then the barrier's step
  obtain ⟨vals, ar1, res, terms, -, l1, hfin, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish H.event
  have gF : BeamcProofs.CertCheck.Walk.Grow (ar1, st) (ar2, st2) := finishBarrier_grow gc.2 hfin
  have no1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gF H.facts2.2.2.1
  have pre12 : (wArena ar) <+: (wArena ar2) := BeamcProofs.CertCheck.Coh.wArena_prefix (l1.1.trans gF.1)
  obtain ⟨len, at_⟩ := BeamcProofs.CertCheck.BarrierSorted.results_at' R0 hfin below.1 hstp
  -- the producer's writes
  obtain ⟨arX, ws0, arY, ar3, -, hcc, hxr, hcr, gA⟩ := B.writes
  obtain ⟨new, ew, ln, adr⟩ := BeamcProofs.CertCheck.SegprodSound.xreg_results_writes
    (by first | decide | simp | scalar_tac) hxr
  have ln3 : new.length = 3 := ln.trans (by first | rfl | simp | scalar_tac)
  have g3 : Grows ar3 (P.W g).arF := (call_roots_grows hcr).trans gA
  have pre3 : ar3.nodes.val <+: ar.nodes.val := g3.1.trans
    ((F.grow i pi ci ar0 w0 y psT lits H.path.2.1 H.tgt).trans (iter_grow H.iter (good_of_event H.event)).1)
  have no3 : ar3.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g3 F.room
  have none0 : ∀ w ∈ ws0.val, w.val = ssa_sym.sym.NONE := by
    intro w hw
    by_contra ne
    obtain ⟨r, hr, -⟩ := callClobbers_onlyRets hcc w hw (by
      rw [BeamcProofs.CertCheck.SegCheckSound.seg_none_eq]
      exact ne)
    have hr : r ∈ ([] : List U32) := hr
    cases hr
  -- write `ws0.length + j` is x register `j`'s
  have one : ∀ j (hj : j < new.length), new[j].val ≠ ssa_sym.sym.NONE ∧ ∃ ad : U32, new[j].loc = .Mem ad 8#u8 ∧
      CtxOff (wArena ar) ad.val (BitVec.ofNat 64 (ctxOffXRegs + 8 * j)) ∧
      ∀ r, (alloc.vec.Vec.deref res).val[valued (a.writes.val.take (ws0.val.length + j))]? = some r →
        (ad, 8#u8, r) ∈ st2.mem.val := by
    intro j hj
    obtain ⟨ad, hl, hv⟩ := adr j hj
    have hw : a.writes.val[ws0.val.length + j]? = some new[j] := by
      rw [ew, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem hj]
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hw
    obtain ⟨hx, nn, hm, mem⟩ := at_ (ws0.val.length + j) hi ad 8#u8 (by rw [e]; exact hl)
    rw [e] at nn
    obtain ⟨off, ho⟩ := ctxOff_of (ctxX_back l1 no1 hx)
    have e1 := (ho.word pv).symm.trans (hv E ρ ar cs pre3 no3)
    have eo : off = BitVec.ofNat 64 (ctxOffXRegs + 8 * j) := (BitVec.add_right_inj _).mp e1
    rw [eo] at ho
    refine ⟨nn, ad, hl, ho, fun r hr => ?_⟩
    obtain ⟨_, er⟩ := List.getElem?_eq_some_iff.mp hr
    rw [← er]
    exact mem
  have some1 : ∀ w ∈ new, w.val ≠ ssa_sym.sym.NONE := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    exact (one j hj).1
  have count : ∀ j, j ≤ 3 → valued (a.writes.val.take (ws0.val.length + j)) = j := by
    intro j hj
    rw [ew]
    exact valued_tail none0 some1 (by omega)
  refine ⟨fun w hw hv => ?_, fun bar hbar => ?_⟩
  · rw [BeamcProofs.CertCheck.SegCheckSound.seg_none_eq] at hv
    rw [ew] at hw
    rcases List.mem_append.mp hw with h | h
    · exact absurd (none0 w h) hv
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
      obtain ⟨-, ad, hl, ho, -⟩ := one j hj
      exact ⟨_, ⟨j, by omega, rfl⟩, ad, 8#u8, hl, ho⟩
  · rw [hbars] at hbar
    simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbar
    subst hbar
    have len3 : res.val.length = 3 := by
      have h := count 3 le_rfl
      rw [List.take_of_length_le (by rw [ew, List.length_append]; omega), ← len, deref_val] at h
      exact h
    refine ⟨len3, fun j r hr => ?_⟩
    have hj : j < 3 := by
      have h := (List.getElem?_eq_some_iff.mp hr).1
      have h : j < res.val.length := h
      omega
    obtain ⟨-, ad, -, ho, mem⟩ := one j (by omega)
    exact ⟨(ad, 8#u8, r), mem r (by rw [count j (by omega), deref_val]; exact hr), ho.mono pre12, rfl⟩

/-- **Both sides after a `GetException`** (`RtOut.returned`): the source from its row `σ1` to `σ'`, the machine back at
`σb`. `tgt`: at every accepted run of the step the target's half, and how the call ended (`CallEnd`: read off the places
the results come back in, where `RtOutRun.runs_core` reads one register). -/
theorem runs_prim (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs σt)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    (nar : NotArith cl)
    {σ1 σ' : State World} {tr1 : Trace}
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    (hb : (P.X g).f.blocks.val[b]? = some sb) {ins : BeamcCore.Opt.ssa.SsaInstr} (hins : sb.instrs.val[k]? = some ins)
    (pcs : σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b + k)
    (hs1 : FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next [] σ') {eC' : Nat → BitVec 64}
    {Stack : List (Kont World) → State World → MachEv.State World → Prop} {ks : List (Kont World)}
    {σb : MachEv.State World} {ev : Trace} (hev : ev = []) (after : Stack ks σ' σb)
    (tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
      (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
        cl),
      (CallTgt (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs σt σb pi ci ar0 w0
        ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
      ∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
        HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog σb ∧
        RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m) ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
        CallEnd (P.X g) (wArena ar2) (heapView (P.X g).arch (P.X g).prog σb)
          (Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m) st2 bar.results.val σ1 σ') :
    CallRuns (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i)) i σs σt σb
      (Answered P mabi (P.X g) Stack ks σb ev) := by
  have F := S.fn g hg
  have hQ : Answered P mabi (P.X g) Stack ks σb ev σ1 σ' :=
    Or.inl ⟨not_atTail hb hins pcs, ⟨[], hs1, congrArg eraseInternalEvents hev.symm⟩, after⟩
  have bars : ∀ {pi ci ar0 w0 t}, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t →
      ∀ (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length) {y psT lits ar st
        cur step op imm args ps' ar2 st2 cur2}, TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      Iter (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, .Barrier step op imm args, false) →
      certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur (.Barrier step op imm args) =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
      BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
        args cl := by
    intro pi ci ar0 w0 t hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hi hte
    obtain ⟨fa, vu, fa2⟩ := facts_next hr hpc hs ht hi hte
    have ib := hI pi ci ar0 w0 t hr.1 hr.2.1 hr.2.2.1 (by have := hr.2.2.2.1; omega)
      (fun j hj => (hr.2.2.2.2 j (by omega)).trans (by unfold push; rw [if_neg (by omega)])) y psT lits ht fa vu
      (BeamcProofs.RouteB.Checker.Walk.iter_running hi)
    exact barHere_of_run R0 CutStepGlue.gcGrows F.table H hr hpc hs ht ib hi hte fa2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ch, hn⟩ := H.here
    exact noArithAt_of F.table H.run hn H.call nar
  · intro pi ci ar0 w0 t hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht _ hi hte _
    exact (tgt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bars hr hpc hs ht hi hte)).1
  · intro σ2 tr2 run2 stop2 _
    obtain ⟨e2, -⟩ := sil_det run2 run stop2 stop
    rw [e2]
    refine ⟨σ', hQ, ?_⟩
    intro pi ci ar0 w0 t hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hi hte bar hbar
    exact (tgt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bars hr hpc hs ht hi hte)).2 bar hbar

end Here

/-! ## The call -/

section Tgt
variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P mabi}

/-- **The target's half at the return of a `GetException`** (`CallTgt`: BAR-TGT), at one accepted run of the call's
step, and that the walk reads the machine there as it is. `vals`: the first three x registers' words are terms. -/
theorem prim_tgt (R0 : Reads) (S : ProgStat P mabi row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (BF : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) (epo : EpochOpens R) (pwo : RetsOpen R) {c k0 i : Nat}
    {k : Nat × Nat} {π : Nat → Nat} {p : CPath} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {t : List (Nat × Nat)} {y : WState}
    {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
    {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl) {n0 : U32} (hcop : cl.op = .CallRt .Prim n0) (named : n0 ≠ opt_verify.seg.NONE) {a : SymStep}
    (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a) {n : U32}
    {immB : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (B : PrimStep (P.W g) cl a 18#u32 3#u32 n immB xs ro) {kr : Nat} (hk : k.1 ≤ kr) (hin : InLen R.T.len kr)
    (trav : R.ATrav k0 (i + 1) (kr, 0)) {rowC : MachEv.AbiRow} (coll : rowC.collects = true)
    (cb : CallContract.CallBack P.arch mabi P.prog rowC (movePc (R.T.st k.1) cl.pos.val) (R.T.st kr))
    (hctx : (R.T.st kr).m.regs P.arch.ctxReg = (R.T.st kr).proc.ctxAddr)
    (vals : ∀ j, j < 3 → ∃ v, FullRepr (heapView P.arch P.prog (R.T.st kr))
      (MachEv.ctxWord mabi (R.T.st kr) (.xReg j)) v)
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
      ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term)
    (nmd : ResNamed ar psT ps' step) :
    (CallTgt (P.X g) eC (homeCsr P.arch P.prog (R.T.st kr)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
      (R.T.st k.1) (R.T.st kr) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
    ∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
      HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st kr) ∧
      RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2)).m) ∧
    seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2) = R.T.st kr := by
  obtain ⟨eA, -⟩ := S.shared g hg
  have BA := prim_answer G H.hs ha (by first | decide | simp | scalar_tac) B
  obtain ⟨onlyR, places⟩ := prim_places R0 S hg H ha B
  have ops : CallOp cl.op := .inl ⟨.Prim, n0, hcop, .inr trivial⟩
  obtain ⟨pc, seenB⟩ := back_at S hg frame H ops (.inr ⟨_, hcop⟩) ha BA cb
  have hpin : pin.ctx = (R.T.st kr).m.regs (P.X g).arch.ctxReg := by
    obtain ⟨_, _, _, -, -, ⟨h, -⟩, -⟩ := id H.body
    rw [eA, hctx]
    exact h.trans cb.ctxAddr.symm
  refine ⟨barTgt_at R0 CutStepGlue.gcGrows S r x86 hg G BF hmf frame epo pwo H (.inr ⟨_, hcop⟩) named ha BA hk hin trav
    pc cb (cb.rootsMove coll) (by rw [seenB]) rfl rfl onlyR ?_ ?_ (fun _ _ => nmd) ?_ resTy, seenB⟩
  · rintro _ ⟨j, -, rfl⟩
    show (R.T.st kr).m.mem.read64 (pin.ctx + _) =
      (R.T.st kr).m.mem.read64 ((R.T.st kr).m.regs (P.X g).arch.ctxReg + _)
    rw [hpin]
  · rintro _ ⟨j, hj, rfl⟩
    obtain ⟨v, hv⟩ := vals j hj
    refine .inl ⟨v, ?_⟩
    rw [wordAt_x S hg hctx (by omega)]
    exact hv
  · intro bar hbar q hq
    have h := (places bar hbar).1
    rw [hq] at h
    simp at h

end Tgt

section Run
variable {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

set_option maxHeartbeats 2000000 in
/-- **What a primitive's call did** (`StepFacts.out` there): a `ReRaise` raised; a `GetException` returned, the source
past its row with the class, the reason and the raw stack trace of the exception the machine has pending. -/
theorem out_prim (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (BF : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (nx : ∀ (ci : Usize) (h : ci.val < (P.X g).segs.val.length), NextOk (P.X g).segs.val[ci.val])
    {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl)
    (epo : EpochOpens R) (pwo : RetsOpen R) (PO : PrimOk P) {f0 : Nat}
    (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (callers : ∀ m pc cal, InLen R.T.len m → P.tbl.calleeAt P.prog (R.T.st m).func pc = some cal →
      ¬ CallChecks.Quiet cal → ∀ fr ∈ (R.T.st m).frames, ∃ L' ∈ P.ulens, CutUnwind.PropSite P.arch P.prog L' fr ∧
        CutUnwind.RetSite P fr.func fr.retOp)
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC : Nat → BitVec 64}
    {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    (arm : OnArm (P.X g) eC pin c π i p (R.T.st k.1)) {ks : List (Kont World)}
    (stack : StackR P abiReal R row ks σs (R.T.st k.1)) (entC : EntryCsr P abiReal eC ks (R.T.st k.1))
    (pend : Pend P R ks k.1) {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {σ1 : State World} {tr1 : Trace}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {n0 : U32} (hcop : cl.op = .CallRt .Prim n0) :
    RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val) := by
  have split := prim_site R0 S r hg nx cs PO init callers hop trav hI hp hx hl hk stack A he ra run stop pk hcop
  have F := S.fn g hg
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  obtain ⟨hlt, hin', -, -⟩ := macro_at r hop he
  have hm := r.mem k.1 (hin'.le (Nat.le_of_lt hlt))
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      (R.T.st k.1).proc.ctxAddrs a = false := fun a h1 h2 => hm.sep.2.2.2.2.2 a h1 (h2.trans hm.sep.1)
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  -- the row
  obtain ⟨coll, next, sem⟩ : (P.tbl.row (.rt .Prim)).collects = true ∧
      (P.tbl.row (.rt .Prim)).resumes = .next ∧ (P.tbl.row (.rt .Prim)).sem = .prim := by
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    exact ⟨rfl, rfl, rfl⟩
  have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .Prim n0) := by
    simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .Prim) := by
    simp [MachEv.AbiTable.calleeAt, hopP]
  obtain ⟨j, tr, hkj, hk', hinj, hsj, hcal', sat, hev⟩ := row_run S r hg hop he br A.pos A.call hcal
    (by rintro (h | h | h) <;> cases h)
  have hk0 : k' = (k'.1, 0) := by rw [hk']
  have hereS : RunHere P dep (movePc (R.T.st k.1) cl.pos.val) := by
    have h := here j (hinj.le (Nat.le_succ j)) (by rw [hsj]; exact stack.1.1)
    rwa [hsj] at h
  have cb := CallContract.rowSat_callBack sat next hereS.extra
  have hereE : RunHere P dep (R.T.st k'.1) := here k'.1 hin' cb.running
  have hctx : (R.T.st k'.1).m.regs P.arch.ctxReg = (R.T.st k'.1).proc.ctxAddr := by
    rw [x86]
    exact hereE.frames.ctx
  -- both sides at the call
  obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H⟩ :=
    bar_here S hg hp hx hl hk hI A ra
  obtain ⟨a, code, nr, n, immB, xs, ro, σ1', tr1', b', kb', sb', ds', pop', us', ha, B, run', stop', safe, Q', -, hcase,
    -⟩ := prim_pair R0 S hg H hcop al8 hnc
  -- the homes hold the entry words, before the row and after it
  have nr16 : nr.val ≤ 16 := by
    rcases B.row with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> first | decide | simp | scalar_tac
  have BA := prim_answer G H.hs ha nr16 B
  have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
    obtain ⟨_, _, _, hcr, -⟩ := BA.roots
    have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BA.noNone
      fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
    rw [x86] at fr
    exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BA.kind BA.col fr
  have ent : EntryCsr P abiReal eC ks (R.T.st k.1) →
      EntryCsr P abiReal (homeCsr P.arch P.prog (R.T.st k'.1)) ks (R.T.st k'.1) := fun ent =>
    entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcal' next sat homes
      (fun h => by rw [coll] at h; cases h) stack.2.1 ent
  rcases split with ⟨site, free, e, rf, tn⟩ | ⟨b, kb, sb, ds, us, Q, d3⟩
  · -- a `ReRaise`: the machine is at the frame's propagation code, the source at its raise
    have up : dep (R.T.st k'.1).func (R.T.st k'.1).m.pc = true ∨ P.prog.frameSize (R.T.st k'.1).func = 0 := by
      have fE : (R.T.st k'.1).func = g := cb.func.trans fk
      have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
      rw [fE, pE]
      by_cases h0 : P.prog.frameSize g = 0
      · exact .inr h0
      · exact .inl ((cs.run.depth.next _ _ _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).trans
          (cs.run.callRt _ _ _ _ hopP h0))
    exact .prim site (unwStacked_here S x86 cs hereE up rf tn
      (by rw [← e4, ← e5, ← (sil_det run' run stop' stop).1]; exact safe)
      (stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inr sem) sat stack pk free) (ent entC)
      (Pending.pend_hop S.ret.nr r.B hop (Nat.le_of_eq (congrArg List.length cb.frames).symm) pend))
  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
  rw [eσ] at safe Q'
  -- the source's row is the `GetException`, so the call's code is
  obtain rfl : code = 18#u32 := by
    rcases hcase with ⟨h, -⟩ | ⟨-, rfl, -⟩
    · exact h
    · exfalso
      obtain ⟨rfl, rfl⟩ := pos_uniq Q.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q.hk).1)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (Q.pc.symm.trans Q'.pc)
      cases Option.some.inj (Q.hk.symm.trans Q'.hk)
  obtain rfl := three_results B
  -- the machine's call
  obtain ⟨r1, hr1, hdesc⟩ := B.desc
  obtain ⟨l, im, K, o1, i1, e1, e2⟩ := B.check
  have hz : im.bv.signExtend 64 = 0 := (BeamcProofs.CertCheck.SegprodSound.imm_cast_bv e1 e2).symm.trans rfl
  have C := PO g hg ci _ cl A.call n0 hcop 18#u32 immB r1 hr1 hdesc ⟨l, im, K, o1, hz⟩
  have isGet : P.prog.primOf (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1).toNat = some 18 := by
    obtain ⟨j0, hj0, str, main⟩ := C.desc
    obtain ⟨ms, lr, hm, henv⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
      (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
      (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
      (fun l h => by
        rw [cl.atOp, hcop] at h
        cases h)
      (fun cal h => cs.run.noPoll _ _ _ h)
    rw [hsj] at hm henv
    have d := main ms lr (by rw [← hm]; exact henv)
    rw [← hm] at d
    exact d
  obtain ⟨htr, em, exM, hret, x0, x1, rest, hrest, x2⟩ : tr = [] ∧ ∃ em,
      MachEv.ExcOf P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) em ∧
      (R.T.st k'.1).m.regs P.arch.retReg = 1 ∧
      FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (MachEv.ctxWord abiReal (R.T.st k'.1) (.xReg 0))
        (.atom (Beam.classAtom em.cls)) ∧
      FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (MachEv.ctxWord abiReal (R.T.st k'.1) (.xReg 1)) em.reason ∧
      MachEv.RawTrace (heapView P.arch P.prog (R.T.st k'.1)) (MachEv.ctxWord abiReal (R.T.st k'.1) (.xReg 2))
        em.cls := by
    have h := sat
    unfold MachEv.RowSat at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, h, -⟩ := h
    rw [sem] at h
    unfold MachEv.RowSem.holds at h
    obtain ⟨htr, -, ⟨-, -, e, h1, -, h2⟩ | ⟨h, -⟩⟩ := h
    · exact ⟨htr, e, h1, h2⟩
    · exact absurd (isGet.symm.trans h) (by simp [MachEv.primReRaise])
  have x2 : FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (MachEv.ctxWord abiReal (R.T.st k'.1) (.xReg 2))
      (.tuple (.atom P.prog.literals.rawMark :: .atom (Beam.classAtom em.cls) :: rest)) := x2
  -- the source's half: its frame holds the machine's exception
  obtain ⟨-, hd, e, hc⟩ := getException_held Q safe
  obtain ⟨exS, nil⟩ := stack.2.2.2.2.2.link.1 hd e (pk.caught _ hc)
  have exS : MachEv.ExcOf P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) e := exS
  obtain ⟨ec, er⟩ := CutUnwind.excOf_same exM exS
  rw [ec] at x0 x2
  rw [er] at x1
  obtain ⟨σ', hs1, land1, pk1, freeE⟩ := getException_lands Q safe d3 hc
  have fE : (R.T.st k'.1).func = g := cb.func.trans fk
  have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
  -- where it lands: its answer is `1`, and the check is against `0`
  have nf : ¬ AtFail P (R.T.st k'.1) := by
    rintro ⟨-, q, l', im', -, -, ho, hr⟩
    have hn : P.prog.opAt g (cl.pos.val + 1) = some (.CmpRI (P.W g).p0.ri.cret im) := by
      simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
      exact o1
    have ho : P.prog.opAt (R.T.st k'.1).func (R.T.st k'.1).m.pc =
        some (.CmpRI (P.W (R.T.st k'.1).func).p0.ri.cret im') := ho
    rw [fE, pE, hn] at ho
    have e := Option.some.inj ho
    have e' : im = im' := (beamc_core.mach.MachOp.CmpRI.inj e).2
    rw [← e', hz, hret] at hr
    exact absurd hr (by decide)
  have land : Landed R g k k' := landed_next r.B r.frames r.pc S.thunk F.table S.shared
    (cutLabels_of (S.facts g hg) F.entry) hg hop he br A hcal (by rintro (h | h | h) <;> cases h) next
    (fun j' _ h => by
      rintro ⟨cal, h1, -, h2, -⟩
      rw [h] at h1 h2
      cases Option.some.inj (hcal'.symm.trans h1)
      rw [sem] at h2
      rcases h2 with h2 | ⟨_, _, ho, hy⟩
      · cases h2
      · have ho : P.prog.opAt (R.T.st k.1).func cl.pos.val = _ := ho
        rw [fk, hopP] at ho
        cases ho
        rcases hy with e | e | e | e <;> cases e)
    (fun sp h => by rw [hcop] at h; cases h) nf
  have trav' : R.ATrav k0 (i + 1) (k'.1, 0) := by
    rw [← hk0]
    exact atrav_next S r hg hop trav ep hI hp hx hl arm he ⟨land.stub, land.func, land.prop, land.window⟩ fk cb.frames
  have named : n0 ≠ opt_verify.seg.NONE := by
    rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨s', n', h, hn⟩
    · cases h.symm.trans hopP
    · cases h.symm.trans hopP
    · cases Option.some.inj (h.symm.trans hopP)
      exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
  have vals : ∀ j, j < 3 → ∃ v, FullRepr (heapView P.arch P.prog (R.T.st k'.1))
      (MachEv.ctxWord abiReal (R.T.st k'.1) (.xReg j)) v := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact ⟨_, x0⟩
    · exact ⟨_, x1⟩
    · exact ⟨_, x2⟩
  -- the target's half, at every accepted run
  have tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
      (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op
        imm args cl),
      (CallTgt (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
        (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2
        cur2 ∧
      ∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
        HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1) ∧
        RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
        CallEnd (P.X g) (wArena ar2) (heapView (P.X g).arch (P.X g).prog (R.T.st k'.1))
          (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) st2 bar.results.val σ1
          σ' := by
    intro pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args H
    obtain ⟨a2, code2, nr2, n2, imm2, xs2, ro2, _, _, _, _, _, _, _, _, ha2, B2, -, -, -, -, -, -, resTy, nmd⟩ :=
      prim_pair R0 S hg H hcop al8 hnc
    obtain rfl := code_same B B2
    obtain rfl := three_results B2
    obtain ⟨T, seenB⟩ := prim_tgt R0 S r x86 hg G BF hmf frame epo pwo H hcop named ha2 B2 (Nat.le_of_lt hlt) hin' trav'
      coll cb hctx vals resTy nmd
    refine ⟨T, fun bar hbar => .inl ?_⟩
    rw [seenB]
    obtain ⟨-, places⟩ := (prim_places R0 S hg H ha2 B2).2 bar hbar
    refine callBack_exc Q.hb Q.pc Q.hk ⟨_, land1, fun j d q v hd hq hv => ?_⟩
    have hd : ds.val[j]? = some d := hd
    have hj : j < 3 := by
      have h := (List.getElem?_eq_some_iff.mp hd).1
      omega
    have ty := Q.dty d (List.mem_of_getElem? hd)
    have at_ := places j q hq
    have w := wordAt_x S hg hctx (j := j) (by omega)
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · obtain rfl := Option.some.inj hv
      refine ⟨.Term, _, _, ty, at_, ?_, fun _ => rfl, fun h => absurd h (not_raw Q.uniq Q.hb Q.hk hd (by omega))⟩
      rw [w, eA, eP]
      exact x0
    · obtain rfl := Option.some.inj hv
      refine ⟨.Term, _, _, ty, at_, ?_, fun _ => rfl, fun h => absurd h (not_raw Q.uniq Q.hb Q.hk hd (by omega))⟩
      rw [w, eA, eP]
      exact x1
    · obtain rfl := Option.some.inj hv
      refine ⟨.Term, _, .tuple (.atom P.prog.literals.rawMark :: .atom (Beam.classAtom e.cls) :: rest), ty, at_, ?_,
        fun h => absurd (RawId.get (List.mem_of_getElem? Q.hb) (List.mem_of_getElem? Q.hk) hd) h,
        fun _ => ⟨e.cls, rest, ?_, by rw [nil], hrest⟩⟩
      · rw [w, eA, eP]
        exact x2
      · show _ = some (FullVal.tuple (.atom (P.X g).prog.literals.rawMark :: _))
        rw [eP]
  refine .returned land (homeCsr P.arch P.prog (R.T.st k'.1)) ?_ ent
  exact runs_prim R0 S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩)
    run stop Q.hb Q.hk Q.pc hs1 (hev.trans htr)
    (stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inr sem) sat stack (pk.trans pk1) freeE) tgt

end Run

end BeamcProofs.RouteB.Checker.RtOutExc

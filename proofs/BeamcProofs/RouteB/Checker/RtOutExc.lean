import BeamcProofs.RouteB.Checker.RtOutPrim
import BeamcProofs.CertCheck.PendFresh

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
open BeamcProofs.RouteB.Checker.BarTgtRun (BarAnswer RetsOpen back_at barHere_of_run barTgt_at_ty barrier_at)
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
  refine ⟨_, hs, ⟨⟨_, _, _, _, rfl, fun h => by cases h⟩, rfl, rfl, safeFrom_next safe (BeamcProofs.Top.resumeStep_next hs), d3, ?_⟩,
    ⟨rfl, rfl, rfl, rfl, id, fun _ h => by cases h⟩, rfl⟩
  show ((ds.val.map (slot (P.X g).entry)).zip _).foldl _ _ = (ds.val.zip _).foldl _ _
  rw [List.zip_map_left, List.foldl_map]
  rfl

end Source

/-! ## Where the results come back -/

/-- **The first `n` x registers' words**, where a `GetException` (`n = 3`) or `UpdateRecord` (`n = 1`) leaves its results. -/
def XPlaceN (n : Nat) (p : Place) : Prop := ∃ j, j < n ∧ p = .ctx (BitVec.ofNat 64 (ctxOffXRegs + 8 * j))

/-- **The first three x registers' words**, where a `GetException` leaves its results. -/
abbrev XPlace (p : Place) : Prop := XPlaceN 3 p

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
  rcases B.row with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h (by first | decide | simp | scalar_tac)
  · exact h
  · exact absurd h (by first | decide | simp | scalar_tac)
  · exact absurd h (by first | decide | simp | scalar_tac)
  · exact absurd h (by first | decide | simp | scalar_tac)
  · exact absurd h (by first | decide | simp | scalar_tac)

/-- An `UpdateRecord` has one result. -/
theorem one_result {W : SegCalls} {c : Call W.mf W.sigs W.atoms} {a : SymStep} {nr n : U32}
    {key : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (B : PrimStep W c a 10#u32 nr n key xs ro) : nr = 1#u32 := by
  rcases B.row with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h (by first | decide | simp | scalar_tac)
  · exact absurd h (by first | decide | simp | scalar_tac)
  · exact absurd h (by first | decide | simp | scalar_tac)
  · exact absurd h (by first | decide | simp | scalar_tac)
  · exact absurd h (by first | decide | simp | scalar_tac)

/-- A primitive's row collects. -/
theorem collects_prim : certcheck_mach.barrier_collects 7#u32 = ok true := by
  rw [BeamcProofs.CertCheck.BarrierRow.barrier_collects_eq]
  simp (config := { decide := true }) [BeamcProofs.CertCheck.BarrierRow.IsArith,
    mach_verify.segprod.B_BIFCMP, mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB,
    mach_verify.segprod.B_BS_START]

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
  have hnoBsm : immB.val[0]? ≠ some (UScalar.cast .U64 BeamcCore.CertCheck.ssa.PRIM_BS_START_MATCH) := by
    obtain ⟨r1, -, hdesc⟩ := B.desc
    obtain ⟨_, _, _, -, -, -, hpk, -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
    have hh := BeamcProofs.RouteB.Checker.PrimStep.prim_key_head hpk
    rw [hh]
    rcases B.row with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      (intro heq; simp only [Option.some.injEq] at heq;
       have := congrArg UScalar.val heq; simp [BeamcCore.CertCheck.ssa.PRIM_BS_START_MATCH] at this)
  exact ⟨B.kind, collects_prim, .inr hnoBsm,
    ⟨cl.pB, _, ws0, arX, arY, rfl, hcc, fun w hw => by rw [ew]; exact List.mem_append_left _ hw⟩,
    ⟨cl.pB, ar3, cl.arA, hcr, gA⟩, noNone⟩

set_option maxHeartbeats 1000000 in
/-- **Which word holds which result of a primitive call**: only the first `nr` x registers' words get a value, the
barrier has `nr` results, and result `j` is in word `j`. -/
theorem prim_places (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    {a : SymStep} (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a) {code nr n : U32}
    {immB : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (nr16 : nr.val ≤ 16) (B : PrimStep (P.W g) cl a code nr n immB xs ro) :
    OnlyPlaces (wArena ar) (XPlaceN nr.val) a.writes.val ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results.val.length = nr.val ∧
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
  obtain ⟨st1, hfin, cs', rfl⟩ := hfin
  have gF : BeamcProofs.CertCheck.Walk.Grow (ar1, st) (ar2, st1) := finishBarrier_grow gc.2 hfin
  have no1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gF H.facts2.2.2.1
  have pre12 : (wArena ar) <+: (wArena ar2) := BeamcProofs.CertCheck.Coh.wArena_prefix (l1.1.trans gF.1)
  obtain ⟨len, at_⟩ := BeamcProofs.CertCheck.BarrierSorted.results_at' R0 hfin below.1 hstp
  -- the producer's writes
  obtain ⟨arX, ws0, arY, ar3, -, hcc, hxr, hcr, gA⟩ := B.writes
  obtain ⟨new, ew, ln, adr⟩ := BeamcProofs.CertCheck.SegprodSound.xreg_results_writes nr16 hxr
  have ln3 : new.length = nr.val := ln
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
        (ad, 8#u8, r) ∈ st1.mem.val := by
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
  have count : ∀ j, j ≤ nr.val → valued (a.writes.val.take (ws0.val.length + j)) = j := by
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
    have len3 : res.val.length = nr.val := by
      have h := count nr.val le_rfl
      rw [List.take_of_length_le (by rw [ew, List.length_append]; omega), ← len, deref_val] at h
      exact h
    refine ⟨len3, fun j r hr => ?_⟩
    have hj : j < nr.val := by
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
    (nar : NotArith cl) (nfa : BeamcProofs.RouteB.Checker.CallResume.NotFunArity cl)
    {σ1 σ' : State World} {tr1 tr_s : Trace}
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    (hb : (P.X g).f.blocks.val[b]? = some sb) {ins : BeamcCore.Opt.ssa.SsaInstr} (hins : sb.instrs.val[k]? = some ins)
    (pcs : σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b + k)
    (hs1 : FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next tr_s σ')
    (htr_s : eraseInternalEvents tr_s = []) {eC' : Nat → BitVec 64}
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
    Or.inl ⟨not_atTail hb hins pcs, ⟨tr_s, hs1, htr_s.trans (congrArg eraseInternalEvents hev.symm)⟩, after⟩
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
    have ib := (hI pi ci ar0 w0 t hr.1 hr.2.1 hr.2.2.1 (by have := hr.2.2.2.1; omega)
      (fun j hj => (hr.2.2.2.2 j (by omega)).trans (by unfold push; rw [if_neg (by omega)])) y psT lits ht fa vu
      (BeamcProofs.RouteB.Checker.Walk.iter_running hi)).1
    exact barHere_of_run R0 CutStepGlue.gcGrows F.table H hr hpc hs ht ib hi hte fa2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ch, hn⟩ := H.here
    exact noArithAt_of F.table H.run hn H.call nar nfa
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

/-- **The target's half at the return of a primitive call** (`CallTgt`: BAR-TGT), at one accepted run of the call's
step, and that the walk reads the machine there as it is. `vals`: the first `nr` x registers' words are terms. -/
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
    (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a) {code nr n : U32}
    {immB : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (nr16 : nr.val ≤ 16) (B : PrimStep (P.W g) cl a code nr n immB xs ro) {kr : Nat} (hk : k.1 ≤ kr)
    (hin : InLen R.T.len kr)
    (trav : R.ATrav k0 (i + 1) (kr, 0)) {rowC : MachEv.AbiRow} (coll : rowC.collects = true)
    (cb : CallContract.CallBack P.arch mabi P.prog rowC (movePc (R.T.st k.1) cl.pos.val) (R.T.st kr))
    (hctx : (R.T.st kr).m.regs P.arch.ctxReg = (R.T.st kr).proc.ctxAddr)
    (vals : ∀ j, j < nr.val → ∃ v, FullRepr (heapView P.arch P.prog (R.T.st kr))
      (MachEv.ctxWord mabi (R.T.st kr) (.xReg j)) v)
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
      ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term)
    (nmd : ResNamed ar psT ps' step)
    (stOk : BeamcProofs.RouteB.Checker.BarTgtRun.BarStackOk P g cl.pos.val (R.T.st k.1)) :
    (CallTgt (P.X g) eC (homeCsr P.arch P.prog (R.T.st kr)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
      (R.T.st k.1) (R.T.st kr) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
    ∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
      HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st kr) ∧
      RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2)).m) ∧
    seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2) = R.T.st kr := by
  obtain ⟨eA, -⟩ := S.shared g hg
  have BA := prim_answer G H.hs ha nr16 B
  obtain ⟨onlyR, places⟩ := prim_places R0 S hg H ha nr16 B
  have ops : CallOp cl.op := .inl ⟨.Prim, n0, hcop, .inr trivial⟩
  obtain ⟨pc, seenB⟩ := back_at S hg frame H ops (.inr ⟨_, hcop⟩) ha BA cb
  have hpin : pin.ctx = (R.T.st kr).m.regs (P.X g).arch.ctxReg := by
    obtain ⟨_, _, _, -, -, ⟨h, -⟩, -⟩ := id H.body
    rw [eA, hctx]
    exact h.trans cb.ctxAddr.symm
  have notMap : ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64) := by
    intro ⟨_, himm⟩
    obtain ⟨_, hii, -, -⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.iter_args H.iter ha B.kind
    obtain ⟨r1, -, hdesc⟩ := B.desc
    obtain ⟨_, _, _, -, -, -, hpk, -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
    have h1 := BeamcProofs.RouteB.Checker.PrimStep.prim_key_head hpk
    rw [← hii, himm] at h1
    rcases B.row with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ <;> rw [hc] at h1 <;> cases h1
  refine ⟨barTgt_at_ty (ty := .Term) R0 CutStepGlue.gcGrows S r x86 hg G BF hmf frame epo pwo H (.inr ⟨_, hcop⟩) named ha BA hk hin trav
    pc cb (cb.rootsMove coll) (by rw [seenB]) rfl rfl onlyR ?_ ?_ (fun _ _ => nmd)
    (fun bar hb q hq u hu => .inl (resTy bar hb q hq u hu))
    (BeamcProofs.CertCheck.NoFresh.noFresh_of_accepted_notMap R0 CutStepGlue.gcGrows H.path.2.2.1 H.path.2.1 H.tgt H.hpc
      H.hs ((S.fn g hg).fwd ci H.hs) H.iter H.event H.facts2 notMap)
    stOk, seenB⟩
  · rintro _ ⟨j, -, rfl⟩
    show (R.T.st kr).m.mem.read64 (pin.ctx + _) =
      (R.T.st kr).m.mem.read64 ((R.T.st kr).m.regs (P.X g).arch.ctxReg + _)
    rw [hpin]
  · rintro _ ⟨j, hj, rfl⟩
    obtain ⟨v, hv⟩ := vals j hj
    refine .inl ⟨⟨v, ?_⟩, resTy⟩
    rw [wordAt_x S hg hctx (by omega)]
    exact hv

end Tgt

section MapPrim
variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {g : Nat}

open private mapPutMany mapGetMany evalIndependent from BeamcProofs.Spec.FullPrim in
private theorem mapPutMany_failed_trace {exact : Bool} {proc : BeamcProofs.Spec.Process World}
    {e : Exception} {p' : BeamcProofs.Spec.Process World} {tr' : Trace} :
    ∀ (args : List FullVal) (entries : List (FullVal × FullVal)),
      mapPutMany exact proc entries args = .failed e p' tr' → tr' = []
  | [], _, hh => by simp [mapPutMany] at hh
  | [_], _, hh => by cases hh
  | _ :: _ :: rs, entries, hh => by
    simp only [mapPutMany] at hh
    split at hh
    · simp only [PrimOutcome.failed.injEq] at hh; exact hh.2.2.symm
    · exact mapPutMany_failed_trace rs _ hh

open private mapPutMany mapGetMany evalIndependent from BeamcProofs.Spec.FullPrim in
private theorem mapPutMany_values_trace {exact : Bool} {proc : BeamcProofs.Spec.Process World}
    {vs : List FullVal} {p' : BeamcProofs.Spec.Process World} {tr' : Trace} :
    ∀ (args : List FullVal) (entries : List (FullVal × FullVal)),
      mapPutMany exact proc entries args = .values vs p' tr' → tr' = []
  | [], _, hh => by simp only [mapPutMany, PrimOutcome.values.injEq] at hh; exact hh.2.2.symm
  | [_], _, hh => by simp [mapPutMany] at hh
  | _ :: _ :: rs, entries, hh => by
    simp only [mapPutMany] at hh
    split at hh
    · cases hh
    · exact mapPutMany_values_trace rs _ hh

open private mapGetMany evalIndependent from BeamcProofs.Spec.FullPrim in
/-- `evalMapPrim` always produces an empty trace on `.failed`. -/
theorem evalMapPrim_trace_nil {runtime : Runtime World} {s : MachEv.State World}
    {op : Prim} {args : List FullVal} {e : Exception} {p' : BeamcProofs.Spec.Process World} {tr' : Trace}
    (hop : op = .hasMapFields ∨ op = .getMapElements ∨ op = .putMapAssoc ∨ op = .putMapExact)
    (h : MachEv.evalMapPrim runtime s op args = .failed e p' tr') :
    tr' = [] := by
  have hget : ∀ withRes (proc : BeamcProofs.Spec.Process World) args,
      mapGetMany withRes proc args = .failed e p' tr' → tr' = [] := by
    intro withRes proc args hh
    unfold mapGetMany at hh
    repeat (first | (simp only [PrimOutcome.failed.injEq] at hh; exact hh.2.2.symm) | cases hh | split at hh)
  unfold MachEv.evalMapPrim at h
  rcases hop with rfl | rfl | rfl | rfl
  · exact hget false _ args h
  · exact hget true _ args h
  · cases args with
    | nil => cases h
    | cons m rs =>
      cases m with
      | map entries => exact mapPutMany_failed_trace rs entries h
      | _ => simp only [Prim.eval, evalIndependent, PrimOutcome.failed.injEq] at h; exact h.2.2.symm
  · cases args with
    | nil => cases h
    | cons m rs =>
      cases m with
      | map entries => exact mapPutMany_failed_trace rs entries h
      | _ => simp only [Prim.eval, evalIndependent, PrimOutcome.failed.injEq] at h; exact h.2.2.symm

open private mapPutMany badarg taggedError from BeamcProofs.Spec.FullPrim in
private theorem mapPutMany_failed_stacktrace {exact : Bool} {proc : BeamcProofs.Spec.Process World}
    {e : Exception} {p' : BeamcProofs.Spec.Process World} {tr' : Trace} :
    ∀ (args : List FullVal) (entries : List (FullVal × FullVal)),
      mapPutMany exact proc entries args = .failed e p' tr' → e.stacktrace = .nil
  | [], _, hh => by simp [mapPutMany] at hh
  | [_], _, hh => by cases hh
  | _ :: _ :: rs, entries, hh => by
    simp only [mapPutMany] at hh
    split at hh
    · simp only [PrimOutcome.failed.injEq] at hh; rw [← hh.1]; rfl
    · exact mapPutMany_failed_stacktrace rs _ hh

open private mapGetMany badarg taggedError evalIndependent from BeamcProofs.Spec.FullPrim in
/-- `evalMapPrim` always produces an empty stacktrace on `.failed`. -/
theorem evalMapPrim_failed_stacktrace_nil {runtime : Runtime World} {s : MachEv.State World}
    {op : Prim} {args : List FullVal} {e : Exception} {p' : BeamcProofs.Spec.Process World} {tr' : Trace}
    (hop : op = .hasMapFields ∨ op = .getMapElements ∨ op = .putMapAssoc ∨ op = .putMapExact)
    (h : MachEv.evalMapPrim runtime s op args = .failed e p' tr') :
    e.stacktrace = .nil := by
  have hget : ∀ withRes (proc : BeamcProofs.Spec.Process World) args,
      mapGetMany withRes proc args = .failed e p' tr' → e.stacktrace = .nil := by
    intro withRes proc args hh
    unfold mapGetMany at hh
    repeat (first | (simp only [PrimOutcome.failed.injEq] at hh; rw [← hh.1]; rfl) | cases hh | split at hh)
  unfold MachEv.evalMapPrim at h
  rcases hop with rfl | rfl | rfl | rfl
  · exact hget false _ args h
  · exact hget true _ args h
  · cases args with
    | nil => cases h
    | cons m rs =>
      cases m with
      | map entries => exact mapPutMany_failed_stacktrace rs entries h
      | _ => simp only [Prim.eval, evalIndependent, PrimOutcome.failed.injEq] at h; rw [← h.1]; rfl
  · cases args with
    | nil => cases h
    | cons m rs =>
      cases m with
      | map entries => exact mapPutMany_failed_stacktrace rs entries h
      | _ => simp only [Prim.eval, evalIndependent, PrimOutcome.failed.injEq] at h; rw [← h.1]; rfl

open private mapGetMany evalIndependent from BeamcProofs.Spec.FullPrim in
/-- `evalMapPrim` always produces an empty trace on `.values`. -/
theorem evalMapPrim_values_trace_nil {runtime : Runtime World} {s : MachEv.State World}
    {op : Prim} {args vs : List FullVal} {p' : BeamcProofs.Spec.Process World} {tr' : Trace}
    (hop : op = .hasMapFields ∨ op = .getMapElements ∨ op = .putMapAssoc ∨ op = .putMapExact)
    (h : MachEv.evalMapPrim runtime s op args = .values vs p' tr') :
    tr' = [] := by
  have hget : ∀ withRes (proc : BeamcProofs.Spec.Process World) args,
      mapGetMany withRes proc args = .values vs p' tr' → tr' = [] := by
    intro withRes proc args hh
    unfold mapGetMany at hh
    repeat (first | (simp only [PrimOutcome.values.injEq] at hh; exact hh.2.2.symm) | cases hh | split at hh)
  unfold MachEv.evalMapPrim at h
  rcases hop with rfl | rfl | rfl | rfl
  · exact hget false _ args h
  · exact hget true _ args h
  · cases args with
    | nil => simp [Prim.eval, evalIndependent] at h
    | cons m rs =>
      cases m with
      | map entries => exact mapPutMany_values_trace rs entries h
      | _ => simp [Prim.eval, evalIndependent] at h
  · cases args with
    | nil => simp [Prim.eval, evalIndependent] at h
    | cons m rs =>
      cases m with
      | map entries => exact mapPutMany_values_trace rs entries h
      | _ => simp [Prim.eval, evalIndependent] at h

/-- `evalMapPrim` matches `Prim.eval` at any caller module and process state on `.values`. -/
theorem evalMapPrim_values {runtime : Runtime World} {s : MachEv.State World} {m : Nat}
    {proc : BeamcProofs.Spec.Process World}
    {op : Prim} {args vs : List FullVal} {p' : BeamcProofs.Spec.Process World} {tr' : Trace}
    (hop : op = .hasMapFields ∨ op = .getMapElements ∨ op = .putMapAssoc ∨ op = .putMapExact)
    (h : MachEv.evalMapPrim runtime s op args = .values vs p' tr') :
    op.eval runtime m proc args = .values vs proc tr' := by
  have heq := Prim.eval_map_withProcess op hop runtime 0 m ⟨s.proc.pid, 0, #[], {}, s.proc.world⟩ proc args
  unfold MachEv.evalMapPrim at h
  rw [h] at heq
  exact heq.symm

/-- `evalMapPrim` matches `Prim.eval` at any caller module and process state on `.failed`. -/
theorem evalMapPrim_failed {runtime : Runtime World} {s : MachEv.State World} {m : Nat}
    {proc : BeamcProofs.Spec.Process World}
    {op : Prim} {args : List FullVal} {e : Exception} {p' : BeamcProofs.Spec.Process World} {tr' : Trace}
    (hop : op = .hasMapFields ∨ op = .getMapElements ∨ op = .putMapAssoc ∨ op = .putMapExact)
    (h : MachEv.evalMapPrim runtime s op args = .failed e p' tr') :
    op.eval runtime m proc args = .failed e proc tr' := by
  have heq := Prim.eval_map_withProcess op hop runtime 0 m ⟨s.proc.pid, 0, #[], {}, s.proc.world⟩ proc args
  unfold MachEv.evalMapPrim at h
  rw [h] at heq
  exact heq.symm

/-- If the source reads `vs` from `us` (via `SrcMapPrim.words`) and the machine decodes `args` from
`x_regs[0..us.length]` (`xArgsRepr`), then `vs = args`. -/
theorem map_args_eq {h : HeapView} {entry : List BeamcCore.Opt.ssa.ValId}
    {regs : Nat → Option FullVal} {X : CutCtx World}
    {σt : MachEv.State World} {mabi : MachEv.Abi}
    {us : List BeamcCore.Opt.ssa.ValId} {vs args : List FullVal}
    (hwords : ∀ j u v, us[j]? = some u → vs[j]? = some v →
      BeamcProofs.CertCheck.BifVals.WordIs X u h (MachEv.xWord mabi σt j) v)
    (hnotRaw : ∀ (j : Nat) (u : BeamcCore.Opt.ssa.ValId), us[j]? = some u → ¬ BeamcProofs.SsaSym.Ext.RawId X.f u)
    (hreads : (us.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry)).mapM (FullSsa.Operand.read regs) = some vs)
    (hargs : List.Forall₂ (FullRepr h) ((List.range us.length).map (fun j => MachEv.ctxWord mabi σt (.xReg j))) args)
    (hxr : us.length ≤ mabi.xRegs)
    (harch : X.arch = Arch.x86) :
    vs = args := by
  have hlen_mapM : ∀ {α β : Type} (f : α → Option β) (xs : List α) (ys : List β),
      xs.mapM f = some ys → ys.length = xs.length := by
    intro α β f xs
    induction xs with
    | nil => intro ys h; simp at h; subst h; rfl
    | cons x xs ih =>
      intro ys h
      simp only [List.mapM_cons] at h
      cases hfx : f x with
      | none => simp [hfx] at h
      | some y =>
        simp only [hfx] at h
        cases hxs : xs.mapM f with
        | none => simp [hxs] at h
        | some ys' =>
          simp [hxs] at h
          subst h; simp [ih ys' hxs]
  have hlen_us : vs.length = us.length := by
    simpa using hlen_mapM _ _ _ hreads
  have hlen_args : args.length = us.length := by
    have h2 := List.Forall₂.length_eq hargs
    simpa using h2.symm
  apply List.ext_getElem (hlen_us.trans hlen_args.symm)
  intro j h1 h2
  have hj : j < us.length := by omega
  have hu : us[j]? = some us[j] := List.getElem?_eq_getElem hj
  have hv : vs[j]? = some vs[j] := by rw [List.getElem?_eq_getElem h1]
  have hw := hwords j us[j] vs[j] hu hv
  have hfr_src : FullRepr h (MachEv.ctxWord mabi σt (.xReg j)) vs[j] := by
    obtain ⟨w, hraw, -, hrep⟩ := hw
    rw [← hraw (hnotRaw j us[j] hu)]
    rw [MachEv.xWord_lt (i := j) (by omega)] at hrep
    exact hrep
  have hfr_mach : FullRepr h (MachEv.ctxWord mabi σt (.xReg j)) args[j] := by
    have h' := (List.forall₂_iff_get.mp hargs).2 j (by simpa using hj)
    simpa [List.getElem_map, List.getElem_range] using h' h2
  exact FullRepr.functional hfr_src hfr_mach

/-- At a `MapPrimStep`, `code` is not `11` when it is `8`, `12`, or `13`, so the barrier's
`op = B_PRIM → imm[0]? ≠ some 11#u64` holds. -/
theorem map_notMap_of_ne {W : SegCalls} {cl : Call W.mf W.sigs W.atoms} {a : SymStep}
    {code n : U32} {key : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32}
    {ro : alloc.vec.Vec opt_verify.seg.Loc} {op : U32} {imm : alloc.vec.Vec U64}
    (B : MapPrimStep W cl a code n key xs ro)
    (hii : imm.val = key.val) (hne : code ≠ 11#u32) :
    ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64) := by
  intro ⟨_, himm⟩
  obtain ⟨r1, -, hdesc⟩ := B.desc
  obtain ⟨_, _, _, -, -, -, hpk, -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
  have h1 := BeamcProofs.RouteB.Checker.PrimStep.prim_key_head hpk
  rw [← hii, himm] at h1
  have : code.val = 11 := by
    have hval := congrArg UScalar.val (Option.some.inj h1)
    simpa using hval
  exact hne (by
    apply UScalar.eq_of_val_eq
    simpa using this)

/-- `call_clobbers` writing only `[cret]` writes only `retReg`. -/
theorem onlyPlaces_ret {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {p : mach_verify.segprod.Prod} {ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hcc : mach_verify.segprod.call_clobbers p ar1
      (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 p.ri.cret])) = ok (ws, ar2)) :
    BeamcProofs.CertCheck.BarRetReg.OnlyPlaces (wArena ar)
      (fun pl => pl = .reg p.ri.cret.val) ws.val := by
  intro w hw hv
  obtain ⟨r, hr, hloc⟩ := callClobbers_onlyRets hcc w hw hv
  have er : r = UScalar.cast .U32 p.ri.cret := by simpa using hr
  exact ⟨.reg p.ri.cret.val, rfl, r, hloc, by
    rw [er]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)⟩

private theorem pushNone_false_valued {p : mach_verify.segprod.Prod}
    {ws ws' : alloc.vec.Vec opt_verify.seg.Write} {keep : Slice Std.U32}
    (h : mach_verify.segprod.push_caller_saved_none p ws keep false = ok ws') :
    valued ws'.val = valued ws.val := by
  have valued_adds : ∀ {a b : List opt_verify.seg.Write}, BeamcProofs.CertCheck.BifCmpEff.Adds a b →
      valued b = valued a := by
    rintro a b ⟨t, rfl, ht⟩
    unfold valued
    rw [List.countP_append]
    have hz : List.countP (fun w => decide (w.val ≠ ssa_sym.sym.NONE)) t = 0 := by
      rw [List.countP_eq_zero]
      intro w hw
      obtain ⟨hval, -⟩ := ht w hw
      simp [hval, BeamcProofs.CertCheck.SegCheckSound.seg_none_eq]
    rw [hz, Nat.add_zero]
  have valued_push_none : ∀ {v v' : alloc.vec.Vec opt_verify.seg.Write} {loc : opt_verify.seg.Loc},
      alloc.vec.Vec.push v { loc, val := opt_verify.seg.NONE } = ok v' → valued v'.val = valued v.val := by
    intro v v' loc hp
    have e := BeamcProofs.CertCheck.SubstMemo.vec_push_ok hp
    unfold valued
    rw [e, List.countP_append, List.countP_singleton]
    simp [BeamcProofs.CertCheck.SegCheckSound.seg_none_eq]
  unfold mach_verify.segprod.push_caller_saved_none at h
  obtain ⟨y, hy, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have a0 := BeamcProofs.CertCheck.BifCmpEff.pool_adds hy
  obtain ⟨v, i, i1, i2, i3, i4, i5, ws1⟩ := y
  simp only [BeamcProofs.CertCheck.SegprodTrace.uncurry_eq] at h
  try dsimp only at h a0
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ws2, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ws3, h3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ws4, h4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ws5, h5, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ws6, h6, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ws7, h7, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have a6 := ((((a0.trans (BeamcProofs.CertCheck.BifCmpEff.unless_adds h2)).trans
    (BeamcProofs.CertCheck.BifCmpEff.unless_adds h3)).trans
    (BeamcProofs.CertCheck.BifCmpEff.f_adds h4)).trans
    (BeamcProofs.CertCheck.BifCmpEff.unless_adds h5)).trans
    (BeamcProofs.CertCheck.BifCmpEff.unless_adds h6)
  rw [valued_push_none h, valued_push_none h7, valued_adds a6]

private theorem pushNone_false_prefix {p : mach_verify.segprod.Prod}
    {ws ws' : alloc.vec.Vec opt_verify.seg.Write} {keep : Slice Std.U32}
    (h : mach_verify.segprod.push_caller_saved_none p ws keep false = ok ws') :
    ws.val <+: ws'.val := by
  have push_pre : ∀ {a b : alloc.vec.Vec opt_verify.seg.Write} {w : opt_verify.seg.Write},
      alloc.vec.Vec.push a w = ok b → a.val <+: b.val := fun hp =>
    ⟨_, (BeamcProofs.CertCheck.SubstMemo.vec_push_ok hp).symm⟩
  unfold mach_verify.segprod.push_caller_saved_none at h
  obtain ⟨y, hy, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have a0 := BeamcProofs.CertCheck.BifCmpEff.pool_adds hy
  obtain ⟨v, i, i1, i2, i3, i4, i5, ws1⟩ := y
  simp only [BeamcProofs.CertCheck.SegprodTrace.uncurry_eq] at h
  try dsimp only at h a0
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ws2, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ws3, h3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ws4, h4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ws5, h5, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ws6, h6, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ws7, h7, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have a6 := ((((a0.trans (BeamcProofs.CertCheck.BifCmpEff.unless_adds h2)).trans
    (BeamcProofs.CertCheck.BifCmpEff.unless_adds h3)).trans
    (BeamcProofs.CertCheck.BifCmpEff.f_adds h4)).trans
    (BeamcProofs.CertCheck.BifCmpEff.unless_adds h5)).trans
    (BeamcProofs.CertCheck.BifCmpEff.unless_adds h6)
  obtain ⟨t, ht, -⟩ := a6
  exact (show ws.val <+: ws6.val from ⟨t, ht.symm⟩).trans ((push_pre h7).trans (push_pre h))

/-- `call_clobbers` writing `[cret]` followed by `xreg_results nr` writes `retReg` (result `0`) and the first `nr` x
registers (results `1..nr`). -/
theorem xreg_ret_onlyPlaces {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {p : mach_verify.segprod.Prod} {cret : U8} {ar1 ar2 ar3 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ws0 ws : alloc.vec.Vec opt_verify.seg.Write} {nr : U32} (hnr : nr.val ≤ 16)
    {P : WProg World} {g c k0 i : Nat} {π : Nat → Nat} {p' : CPath} {eC : Nat → BitVec 64}
    {pin : EntryPin} {σs : State World} {σt : MachEv.State World} {pi ci : Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {t : List (Nat × Nat)} {y : WState}
    {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar2' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
    {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    {ro : alloc.vec.Vec opt_verify.seg.Loc} {a : SymStep}
    (H : BarHere P g c k0 π i p' eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2' st st2 cur cur2 step op imm args cl)
    {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs}
    (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a)
    (hcc : mach_verify.segprod.call_clobbers p ar1
      (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 cret])) = ok (ws0, ar2))
    (hxr : mach_verify.segprod.xreg_results ar2 ws0 nr = ok (ws, ar3))
    (hwa : ws = a.writes)
    (hcr : mach_verify.segprod.call_roots cl.pB (P.W g).mf ar3 cl.pos cl.sp = ok (ro, cl.arA))
    (gA : Grows cl.arA (P.W g).arF) :
    OnlyPlaces (wArena ar)
      (fun pl => pl = .reg cret.val ∨
        ∃ j, j < nr.val ∧ pl = .ctx (BitVec.ofNat 64 (ctxOffXRegs + 8 * j)))
      a.writes.val ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
        bar.results.val.length = nr.val + 1 ∧
        (∀ (j : Nat) r, bar.results.val[j + 1]? = some r →
          Has (wArena ar2') st2 (.ctx (BitVec.ofNat 64 (ctxOffXRegs + 8 * j))) r.val) := by
  subst hwa
  have F := S.fn g hg
  have gc := CutStepGlue.gcGrows
  obtain ⟨est, -⟩ := barrier_at H.iter
  have hstp : ((P.X g).segs.val[ci.val]'H.hs).steps.val[step.val]? = some a := by
    rw [← est] at ha; exact ha
  obtain ⟨_, _, _, coh, -⟩ := id H.body
  obtain ⟨below, -, -, -, E, ρ, φ, co, -⟩ := BeamcProofs.CertCheck.CutWalk.stop_coh
    (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) H.iter H.facts H.noNew coh
  have pv := co.pv
  have cs : BeamcProofs.CertCheck.SegprodSound.CS E ρ ar := ⟨H.facts.1, H.facts.2.2.2.1, pv⟩
  obtain ⟨vals, ar1', res, terms, -, l1, hfin, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish H.event
  obtain ⟨st1, hfin, cs_m, hcs_m⟩ := hfin
  have gF : BeamcProofs.CertCheck.Walk.Grow (ar1', st) (ar2', st1) := finishBarrier_grow gc.2 hfin
  have no1 : ar1'.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gF H.facts2.2.2.1
  have pre12 : (wArena ar) <+: (wArena ar2') := BeamcProofs.CertCheck.Coh.wArena_prefix (l1.1.trans gF.1)
  obtain ⟨len, at_⟩ := BeamcProofs.CertCheck.BarrierSorted.results_at' R0 hfin below.1 hstp
  obtain ⟨new, ew, ln, adr⟩ := BeamcProofs.CertCheck.SegprodSound.xreg_results_writes hnr hxr
  have g3 : Grows ar3 (P.W g).arF := (call_roots_grows hcr).trans gA
  have pre3 : ar3.nodes.val <+: ar.nodes.val := g3.1.trans
    ((F.grow i pi ci ar0 w0 y psT lits H.path.2.1 H.tgt).trans (iter_grow H.iter (good_of_event H.event)).1)
  have no3 : ar3.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g3 F.room
  have hval0 : valued ws0.val = 1 := by
    unfold mach_verify.segprod.call_clobbers at hcc
    obtain ⟨⟨ph, ar1c⟩, himm, hcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcc
    try dsimp only at hcc
    obtain ⟨ws1, hws1, hcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcc
    obtain ⟨ws2, hws2, hcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcc
    obtain ⟨w, hw, hcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcc
    obtain ⟨ws3, hws3, hcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcc
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective hcc)
    subst e1; subst e2
    have ew : w = { loc := opt_verify.seg.Loc.Flags, val := opt_verify.seg.NONE } := (Result.ok_injective hw).symm
    rw [BeamcProofs.CertCheck.SubstMemo.vec_push_ok hws3, ew]
    unfold valued
    rw [List.countP_append, List.countP_singleton]
    simp only [BeamcProofs.CertCheck.SegCheckSound.seg_none_eq, ne_eq, not_true_eq_false, decide_false,
      Bool.false_eq_true, ite_false, Nat.add_zero]
    have hv2 : ws2.val.countP (fun w => decide (w.val ≠ ssa_sym.sym.NONE)) =
        ws1.val.countP (fun w => decide (w.val ≠ ssa_sym.sym.NONE)) := pushNone_false_valued hws2
    rw [hv2]
    change valued ws1.val = 1
    rw [BeamcProofs.CertCheck.BifCmpEff.rets_loop hws1]
    have hph_ne : ph ≠ ssa_sym.sym.NONE := by
      have g_xr : Grows ar1c ar3 := BeamcProofs.CertCheck.SegprodTrace.xreg_results_grows_x hxr
      have no1c : ar1c.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g_xr no3
      have pre1c : ar1c.nodes.val <+: ar.nodes.val := g_xr.1.trans pre3
      have hn := (BeamcProofs.CertCheck.AddSound.intern_node himm pre1c no1c).1
      intro e; exact BeamcProofs.CertCheck.SegprodSound.ne_none_of_lt (List.getElem?_eq_some_iff.mp hn).1 cs.2.1 (by rw [e, ← BeamcProofs.CertCheck.SegCheckSound.seg_none_eq]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
    simp [Array.to_slice, Array.make, valued, hph_ne]
    exact fun e => hph_ne (UScalar.eq_of_val_eq e)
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
    rw [← er, hcs_m]
    exact mem
  have some1 : ∀ w ∈ new, w.val ≠ ssa_sym.sym.NONE := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    exact (one j hj).1
  have count : ∀ j, j ≤ nr.val → valued (a.writes.val.take (ws0.val.length + j)) = 1 + j := by
    intro j hj
    unfold valued
    rw [ew, List.take_length_add_append, List.countP_append]
    have h0 : ws0.val.countP (fun w => decide (w.val ≠ ssa_sym.sym.NONE)) = 1 := hval0
    have o : (new.take j).countP (fun w => decide (w.val ≠ ssa_sym.sym.NONE)) = (new.take j).length :=
      List.countP_eq_length.mpr fun w hw => by simp [some1 w (List.mem_of_mem_take hw)]
    rw [h0, o, List.length_take]; omega
  refine ⟨fun w hw hv => ?_, fun bar hbar => ?_⟩
  · rw [BeamcProofs.CertCheck.SegCheckSound.seg_none_eq] at hv
    rw [ew] at hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨r', hr', hl'⟩ := callClobbers_onlyRets hcc w h (by
        rw [BeamcProofs.CertCheck.SegCheckSound.seg_none_eq]; exact hv)
      have er : r' = UScalar.cast .U32 cret := by simpa using hr'
      exact ⟨.reg cret.val, .inl rfl, r', hl', by simp [er]⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
      obtain ⟨-, ad, hl, ho, -⟩ := one j hj
      exact ⟨_, .inr ⟨j, by omega, rfl⟩, ad, 8#u8, hl, ho⟩
  · rw [hbars] at hbar
    simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbar
    subst hbar
    have lenN : res.val.length = nr.val + 1 := by
      have h := count nr.val le_rfl
      rw [List.take_of_length_le (by rw [ew, List.length_append]; omega), ← len, deref_val] at h
      omega
    refine ⟨lenN, fun j r hr => ?_⟩
    · have hj : j < nr.val := by
        have h := (List.getElem?_eq_some_iff.mp hr).1
        have h : j + 1 < res.val.length := h
        omega
      obtain ⟨-, ad, -, ho, mem⟩ := one j (by omega)
      exact ⟨(ad, 8#u8, r), mem r (by rw [count j (by omega), deref_val]; exact Nat.add_comm 1 j ▸ hr), ho.mono pre12, rfl⟩

/-- `call_clobbers` writing `[cret]` followed by `xreg_results nr` puts result `0` (the branch-only `flag`) in
register `cret` and nowhere else (when `flag` is an old `.Fresh` node not in `st`, `NoKid`, and `res` is `Nodup`). -/
theorem xreg_ret_flag_reg {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {p : mach_verify.segprod.Prod} {cret : U8} {ar1 ar2 ar3 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ws0 ws : alloc.vec.Vec opt_verify.seg.Write} {nr : U32} (hnr : nr.val ≤ 16)
    {P : WProg World} {g c k0 i : Nat} {π : Nat → Nat} {p' : CPath} {eC : Nat → BitVec 64}
    {pin : EntryPin} {σs : State World} {σt : MachEv.State World} {pi ci : Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {t : List (Nat × Nat)} {y : WState}
    {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar2' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
    {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    {ro : alloc.vec.Vec opt_verify.seg.Loc} {a : SymStep}
    (H : BarHere P g c k0 π i p' eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2' st st2 cur cur2 step op imm args cl)
    {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs}
    (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a)
    (hcc : mach_verify.segprod.call_clobbers p ar1
      (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 cret])) = ok (ws0, ar2))
    (hxr : mach_verify.segprod.xreg_results ar2 ws0 nr = ok (ws, ar3))
    (hwa : ws = a.writes)
    (hcr : mach_verify.segprod.call_roots cl.pB (P.W g).mf ar3 cl.pos cl.sp = ok (ro, cl.arA))
    (gA : Grows cl.arA (P.W g).arF) :
    ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
      ∀ flag, bar.results.val[0]? = some flag → flag ≠ ssa_sym.sym.NONE →
        Has (wArena ar2') st2 (.reg cret.val) flag.val ∧
        BeamcProofs.CertCheck.RegFile.Sorted st2.regs.val ∧
        (bar.results.val.Nodup →
         ((∃ kf, ar.nodes.val[flag.val]? = some (.Fresh kf)) ∨
           (∀ e ∈ psT.bar_res.val, e.1 = step → e.2.val = [])) →
         BeamcProofs.CertCheck.PendFresh.NoKid flag.val ar →
         ¬ BeamcProofs.CertCheck.LiveWalk.StateNodeF st flag.val →
         (∀ q ∈ st.csr_homes.val, q.2.val ≠ flag.val) →
         (∀ op' imm' args' roots', a.kind = .Barrier op' imm' args' roots' →
           ∀ ad wd, opt_verify.seg.Loc.Mem ad wd ∈ roots'.val → ad.val ≠ flag.val) →
         ∀ pl, Has (wArena ar2') st2 pl flag.val → pl = .reg cret.val) := by
  subst hwa
  have F := S.fn g hg
  have gc := CutStepGlue.gcGrows
  obtain ⟨est, -⟩ := barrier_at H.iter
  have hstp : ((P.X g).segs.val[ci.val]'H.hs).steps.val[step.val]? = some a := by
    rw [← est] at ha; exact ha
  obtain ⟨_, _, _, coh, -⟩ := id H.body
  obtain ⟨below, -, -, -, E, ρ, φ, co, -⟩ := BeamcProofs.CertCheck.CutWalk.stop_coh
    (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) H.iter H.facts H.noNew coh
  have cs : BeamcProofs.CertCheck.SegprodSound.CS E ρ ar := ⟨H.facts.1, H.facts.2.2.2.1, co.pv⟩
  obtain ⟨vals, ar1', res, terms, hvals_src, l1, hfin, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish H.event
  obtain ⟨new, ew, ln, -⟩ := BeamcProofs.CertCheck.SegprodSound.xreg_results_writes hnr hxr
  have g3 : Grows ar3 (P.W g).arF := (call_roots_grows hcr).trans gA
  have pre3 : ar3.nodes.val <+: ar.nodes.val := g3.1.trans
    ((F.grow i pi ci ar0 w0 y psT lits H.path.2.1 H.tgt).trans (iter_grow H.iter (good_of_event H.event)).1)
  have no3 : ar3.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g3 F.room
  have hw0 : ∃ ph, ph ≠ ssa_sym.sym.NONE ∧
      ws0.val[0]? = some { loc := .Reg (UScalar.cast .U32 cret), val := ph } := by
    unfold mach_verify.segprod.call_clobbers at hcc
    obtain ⟨⟨ph, ar1c⟩, himm, hcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcc
    try dsimp only at hcc
    obtain ⟨ws1, hws1, hcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcc
    obtain ⟨ws2, hws2, hcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcc
    obtain ⟨w, hw, hcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcc
    obtain ⟨ws3, hws3, hcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcc
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective hcc)
    subst e1; subst e2
    have hph_ne : ph ≠ ssa_sym.sym.NONE := by
      have g_xr : Grows ar1c ar3 := BeamcProofs.CertCheck.SegprodTrace.xreg_results_grows_x hxr
      have no1c : ar1c.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g_xr no3
      have pre1c : ar1c.nodes.val <+: ar.nodes.val := g_xr.1.trans pre3
      have hn := (BeamcProofs.CertCheck.AddSound.intern_node himm pre1c no1c).1
      intro e; exact BeamcProofs.CertCheck.SegprodSound.ne_none_of_lt (List.getElem?_eq_some_iff.mp hn).1 cs.2.1
        (by rw [e, ← BeamcProofs.CertCheck.SegCheckSound.seg_none_eq]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
    have h1 : ws1.val = [{ loc := .Reg (UScalar.cast .U32 cret), val := ph }] := by
      simpa [Array.to_slice, Array.make] using BeamcProofs.CertCheck.BifCmpEff.rets_loop hws1
    have h2 : ws1.val <+: ws2.val := pushNone_false_prefix hws2
    have h3 : ws2.val <+: ws3.val := ⟨[w], (BeamcProofs.CertCheck.SubstMemo.vec_push_ok hws3).symm⟩
    have hpre : ws1.val <+: ws3.val := h2.trans h3
    refine ⟨ph, hph_ne, BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre (by rw [h1]; rfl)⟩
  obtain ⟨ph, hph_ne, hws0_0⟩ := hw0
  have ha0 : a.writes.val[0]? = some { loc := .Reg (UScalar.cast .U32 cret), val := ph } := by
    rw [ew]; exact BeamcProofs.CertCheck.AddSound.prefix_getElem? ⟨new, rfl⟩ hws0_0
  intro bar hbar flag hflag hflag_ne
  rw [hbars] at hbar
  simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbar
  subst hbar
  -- unpack finish_barrier to apply loop0_order and loop2_held
  obtain ⟨st1, hfin, cs_h, hcs_h⟩ := hfin
  have hno1 : ar1'.overflow = false :=
    BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (finishBarrier_grow gc.2 hfin) H.facts2.2.2.1
  unfold certcheck_mach.finish_barrier at hfin
  obtain ⟨idx, hidx_ok, hfin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfin
  obtain ⟨stp', hstp', hfin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfin
  obtain ⟨hil, estp⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hstp'
  have hidx_eq : ((P.X g).segs.val[ci.val]'H.hs).steps.val[step.val]? = some stp' := by
    have hiv : idx.val = step.val := by
      first
        | (cases hidx_ok; rfl)
        | (simp only [lift, ok.injEq] at hidx_ok; rw [← hidx_ok]; simp)
        | (have := Result.ok_injective hidx_ok; rw [← this]; simp)
    rw [estp, ← hiv]; exact List.getElem?_eq_getElem hil
  obtain rfl : a = stp' := Option.some.inj (hstp.symm.trans hidx_eq)
  try dsimp only at hfin
  obtain ⟨bw, hbw, hfin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfin
  cases bw with
  | false =>
    have e := Result.ok_injective hfin; simp at e
  | true =>
  try simp only [↓reduceIte] at hfin
  obtain ⟨⟨wsb, k, ok1⟩, h0, hfin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfin
  try dsimp only at hfin
  change (if ok1 = true then _ else _) = ok (true, ar2', st1, cur2) at hfin
  split at hfin
  swap
  · have e := Result.ok_injective hfin; simp at e
  rename_i hok1; subst hok1
  change (if k = (alloc.vec.Vec.deref res).len then _ else _) = ok (true, ar2', st1, cur2) at hfin
  split at hfin
  swap
  · have e := Result.ok_injective hfin; simp at e
  rename_i hk
  try dsimp only at hfin
  obtain ⟨⟨o, ar1b, st1b⟩, hgb, hfin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfin
  obtain ⟨lenb, -, -, allb⟩ := BeamcProofs.CertCheck.FinishBarrier.loop0_spec h0
  obtain ⟨-, orderb⟩ := BeamcProofs.CertCheck.BarResHeld.loop0_order h0
  cases o with
  | none => have e := Result.ok_injective hfin; simp at e
  | some cb =>
    try dsimp only at hfin
    obtain ⟨nc, hnc, hfin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfin
    obtain ⟨st2n, hst2n, hfin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfin
    obtain ⟨st2b, hst2b, hfin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfin
    obtain ⟨cm, hcm, hfin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfin
    obtain ⟨v, hv, hfin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfin
    obtain ⟨⟨ar2b, st3b⟩, h2, hfin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfin
    obtain ⟨v1, hv1, hfin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfin
    simp only [Result.ok.injEq, Prod.mk.injEq] at hfin
    obtain ⟨-, rfl, rfl, -⟩ := hfin
    have srt1 := BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted R0 hgb below.1
    have hst2n_regs : st2n.regs = st1b.regs := by
      split at hst2n
      · obtain ⟨T', -, hT'⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hst2n
        rw [hT']
      · rw [← Result.ok_injective hst2n]
    obtain ⟨ie, ve, hie, hve, est2b⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst2b
    have hs0 : BeamcProofs.CertCheck.RegFile.Sorted st2b.regs.val := by
      rw [est2b, hst2n_regs]; exact srt1
    have hlen_pos : 0 < a.writes.val.length := (List.getElem?_eq_some_iff.mp ha0).1
    have ha0_el : a.writes.val[0] = { loc := .Reg (UScalar.cast .U32 cret), val := ph } := by
      have := List.getElem?_eq_getElem hlen_pos
      rw [ha0] at this; exact Option.some.inj this.symm
    obtain ⟨hw0b, hm0b, hval0b⟩ := orderb 0 hlen_pos (by rw [ha0_el]; exact hph_ne)
    have hwsb_loc : wsb.val[0].loc = .Reg (UScalar.cast .U32 cret) := by
      rw [(allb 0 hw0b hlen_pos).1, ha0_el]
    have hwsb_val : wsb.val[0].val = flag := by
      rw [hval0b]
      simp only [List.take_zero, BeamcProofs.CertCheck.BarResHeld.valued, List.countP_nil] at hm0b ⊢
      rw [List.getElem?_eq_getElem (by simpa [BeamcProofs.Ssa.deref_val] using hm0b)] at hflag
      simpa [BeamcProofs.Ssa.deref_val] using Option.some.inj hflag
    have hne_flag : wsb.val[0].val ≠ ssa_sym.sym.NONE := by
      rw [hwsb_val]; exact hflag_ne
    have wok := BeamcProofs.CertCheck.FinishBarrierRun.barrier_writes_ok_spec hbw
    simp only [BeamcProofs.Ssa.deref_val] at wok
    have uniq_b : ∀ i (hi : i < wsb.val.length) c, wsb.val[i].loc = .Reg c →
        ∀ j (hj : j < wsb.val.length), j < i → wsb.val[j].loc ≠ .Reg c := by
      intro i hi c hc j hj hji
      have hi' : i < a.writes.val.length := lenb ▸ hi
      have hj' : j < a.writes.val.length := lenb ▸ hj
      rw [(allb i hi hi').1] at hc
      rw [(allb j hj hj').1]
      exact (wok i hi').2.1 c hc j hj' hji
    have held := BeamcProofs.CertCheck.BarResHeld.loop2_held
      (st0 := { st2b with flags := ssa_sym.sym.NONE, mem := cm, terms := v, mem_facts := alloc.vec.Vec.len cm })
      hs0 uniq_b h2 0 hw0b (UScalar.cast .U32 cret) hwsb_loc hne_flag
    rw [hwsb_val] at held
    obtain ⟨⟨ra, rb⟩, hm, hra, hrb⟩ := held
    refine ⟨⟨⟨ra, rb⟩, by rw [hcs_h]; exact hm, hra.trans (by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (lt_trans cret.hBounds (by show 2 ^ 8 < 2 ^ 32; decide))), hrb⟩,
      by rw [hcs_h]; exact (BeamcProofs.CertCheck.FinishBarrier.loop2_spec
        (st0 := { st2b with flags := ssa_sym.sym.NONE, mem := cm, terms := v, mem_facts := alloc.vec.Vec.len cm })
        rfl hs0 h2).2.2.1, ?_⟩
    intro hnd hfr hnk hnst hcsr hroots pl hpl
    have hnn : flag.val ≠ ssa_sym.sym.NONE.val := fun heq => hflag_ne (UScalar.eq_of_val_eq heq)
    have hnk1 : BeamcProofs.CertCheck.PendFresh.NoKid flag.val ar1' := by
      intro idx nd hnd' ch hch
      by_cases hlt : idx < ar.nodes.val.length
      · have hlen_w : (wArena ar).length = ar.nodes.val.length := by simp [wArena]
        have hltw : idx < (wArena ar).length := hlen_w.symm ▸ hlt
        have hp := BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix l1.1)
          (List.getElem?_eq_getElem hltw)
        rw [hp] at hnd'; injection hnd' with heq; subst heq
        exact hnk idx _ (List.getElem?_eq_getElem hltw) ch hch
      · have hge : ar.nodes.val.length ≤ idx := Nat.le_of_not_lt hlt
        have hlen_w : (wArena ar1').length = ar1'.nodes.val.length := by simp [wArena]
        have hlt1 : idx < ar1'.nodes.val.length := hlen_w ▸ (List.getElem?_eq_some_iff.mp hnd').1
        obtain ⟨k', hk'⟩ := l1.2.2.1 hno1 idx ar1'.nodes.val[idx] hge (List.getElem?_eq_getElem hlt1)
        have hw' : (wArena ar1')[idx]? = some (.Fresh k') := by
          rw [BeamcProofs.CertCheck.SegStep.wArena_plain (by rw [List.getElem?_eq_getElem hlt1, hk'])
            (by simp [BeamcProofs.RouteB.Checker.MachInv.decodeLeaf])]
          rfl
        rw [hw'] at hnd'; injection hnd' with heq; subst heq
        simp [BeamcProofs.CertCheck.EvalStable.kidsW] at hch
    have hfr1 : ∃ kf, ar1'.nodes.val[flag.val]? = some (.Fresh kf) := by
      rcases hfr with ⟨kf, hkf⟩ | hempty
      · exact ⟨kf, BeamcProofs.CertCheck.AddSound.prefix_getElem? l1.1 hkf⟩
      · have hvals_nil : vals.val = [] := by
          rcases hvals_src with h0 | ⟨e, he, hst, heq⟩
          · exact h0
          · rw [← heq]; exact hempty e he hst
        rcases l1.2.2.2 flag (List.mem_of_getElem? hflag) with h | h
        · rw [hvals_nil] at h; cases h
        · obtain ⟨hge1, hlt1⟩ := h hno1
          have hnd1 := List.getElem?_eq_getElem hlt1
          obtain ⟨kf, hkf⟩ := l1.2.2.1 hno1 flag.val _ hge1 hnd1
          exact ⟨kf, hnd1.trans (congrArg some hkf)⟩
    obtain ⟨kf, hfr1⟩ := hfr1
    have hMv_st : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val := by
      have ht0 := H.tgt
      unfold BeamcProofs.CertCheck.CutWalk.TgtAt at ht0
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, st2s0, _, _, _, _,
        hsr0, -, -, -, hsm0, -, -, hasp0, -, hw0⟩ := ht0
      have up0 : BeamcProofs.CertCheck.MovedRec.UpTo st2s0 := by
        obtain ⟨-, h1, h2⟩ := BeamcProofs.CertCheck.TagsWalk.startRun_facts hsr0
        have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm0
        unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf
        obtain ⟨-, -, ⟨_, _, _, hst2s⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp0
        exact ⟨by rw [hst2s, hmf, h1]; simp, by rw [hst2s, hmf, h2]; simp⟩
      exact ((BeamcProofs.CertCheck.MovedRec.run_later R0
        (BeamcProofs.CertCheck.WalkRecord.rtg_of_walkRun (.iter hw0 H.iter))
        (BeamcProofs.CertCheck.MovedRec.good_event H.event)).2 up0).1
    obtain ⟨ggb, rgbs⟩ := BeamcProofs.CertCheck.PendFresh.barrierGc_noKid R0 hfr1 hnn hnk1 hnst hcsr hroots hMv_st hgb
    have wi := BeamcProofs.CertCheck.FinishBarrier.loop2_spec
      (st0 := { st2b with flags := ssa_sym.sym.NONE, mem := cm, terms := v, mem_facts := alloc.vec.Vec.len cm })
      rfl hs0 h2
    have ho1b : ar1b.overflow = false :=
      BeamcProofs.CertCheck.LiveWalk.ovf_of_grows ⟨wi.1.1, wi.1.2.1⟩ H.facts2.2.2.1
    obtain ⟨-, nst1b, hcb⟩ := rgbs ho1b
    have hlt1b : flag.val < ar1b.nodes.val.length :=
      (List.getElem?_eq_some_iff.mp (BeamcProofs.CertCheck.AddSound.prefix_getElem? ggb.1 hfr1)).1
    have hcm_eq := BeamcProofs.CertCheck.FinishBarrier.barrierMem_spec hcm
    have hidx0 : ∀ j' (hj' : j' < wsb.val.length), wsb.val[j'].val = flag → j' = 0 := by
      intro j' hj' hvj'
      by_contra hne0
      have hpos : 0 < j' := Nat.pos_of_ne_zero hne0
      have hj'_a : j' < a.writes.val.length := lenb ▸ hj'
      have hne_a : a.writes.val[j'].val ≠ ssa_sym.sym.NONE := by
        have := (allb j' hj' hj'_a).2.2
        intro he; rw [hvj'] at this; exact hflag_ne (by
          by_contra h; exact absurd he (by
            have h2' := (allb j' hj' hj'_a).2.1 he
            rw [hvj'] at h2'; exact absurd h2' hflag_ne))
      obtain ⟨hwj', hmj', hvalj'⟩ := orderb j' hj'_a hne_a
      have hval_pos : 0 < BeamcProofs.CertCheck.BarResHeld.valued (a.writes.val.take j') := by
        unfold BeamcProofs.CertCheck.BarResHeld.valued
        obtain ⟨rest, htk⟩ : ∃ rest, a.writes.val.take j' = a.writes.val[0] :: rest := by
          obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hlen_pos)
          cases j' with
          | zero => omega
          | succ m => exact ⟨tl.take m, by simp [hcons]⟩
        rw [htk, List.countP_cons, if_pos (by rw [ha0_el]; simpa using hph_ne)]
        omega
      have hm0b' : 0 < res.val.length := by
        simpa [List.take_zero, BeamcProofs.CertCheck.BarResHeld.valued, List.countP_nil, BeamcProofs.Ssa.deref_val] using hm0b
      have heq_res : res.val[BeamcProofs.CertCheck.BarResHeld.valued (a.writes.val.take j')]'(by simpa [BeamcProofs.Ssa.deref_val] using hmj') =
          res.val[0]'hm0b' := by
        have h1 : res.val[BeamcProofs.CertCheck.BarResHeld.valued (a.writes.val.take j')]'(by simpa [BeamcProofs.Ssa.deref_val] using hmj') = flag := by
          rw [← hvj']; simpa [BeamcProofs.Ssa.deref_val] using hvalj'.symm
        have h2' : res.val[0]'hm0b' = flag := by
          rw [List.getElem?_eq_getElem hm0b'] at hflag
          exact Option.some.inj hflag
        exact h1.trans h2'.symm
      have heq_idx := (List.Nodup.getElem_inj_iff hnd).mp heq_res
      omega
    cases pl with
    | reg r =>
      have hpl' : BeamcProofs.RouteB.Checker.MachInv.RegHolds st3b r flag.val := by
        rwa [hcs_h] at hpl
      rcases wi.2.2.2.2 r flag.val hpl' with ⟨hr0, -⟩ | ⟨j', -, hj', ⟨_, r', hl', hr'⟩, hv'⟩
      · exfalso
        obtain ⟨e, he, -, h2'⟩ := hr0
        have he' : e ∈ st1b.regs.val := by rwa [est2b, hst2n_regs] at he
        exact nst1b (.inl (.inl ⟨e, he', h2'⟩))
      · rcases hv' with ⟨-, hy'⟩ | ⟨-, hy'⟩
        · have hj0 : j' = 0 := hidx0 j' hj' (UScalar.eq_of_val_eq hy'.symm)
          subst hj0
          rw [hwsb_loc] at hl'; injection hl' with hr_eq; subst hr_eq
          rw [← hr', UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_trans cret.hBounds (by show 2 ^ 8 < 2 ^ 32; decide))]
        · exfalso
          rcases hy' with hle | hov
          · exact Nat.not_lt_of_ge hle hlt1b
          · rw [H.facts2.2.2.1] at hov; cases hov
    | ctx off =>
      exfalso
      obtain ⟨e, he, -, hx⟩ := hpl
      have he' : e ∈ cm.val := by
        rw [hcs_h] at he
        have em : st3b.mem = cm := congrArg (·.mem) wi.2.1
        rwa [em] at he
      rw [hcm_eq] at he'
      rcases List.mem_append.mp he' with hec | hem
      · exact hcb e hec hx
      · obtain ⟨j', hj', hl', hv'⟩ := BeamcProofs.CertCheck.FinishBarrier.mem_memWrites.mp hem
        simp only [BeamcProofs.Ssa.deref_val] at hj' hl' hv'
        have hj0 : j' = 0 := hidx0 j' hj' (hv'.trans (UScalar.eq_of_val_eq hx))
        subst hj0
        rw [hwsb_loc] at hl'; cases hl'

/-- `call_clobbers` writing `[]` followed by `xreg_results nr` writes only the first `nr` x registers. -/
theorem xreg_onlyPlaces {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {p : mach_verify.segprod.Prod} {ar1 ar2 ar3 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ws0 ws : alloc.vec.Vec opt_verify.seg.Write} {nr : U32} (hnr : nr.val ≤ 16)
    {P : WProg World} {g c k0 i : Nat} {π : Nat → Nat} {p' : CPath} {eC : Nat → BitVec 64}
    {pin : EntryPin} {σs : State World} {σt : MachEv.State World} {pi ci : Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {t : List (Nat × Nat)} {y : WState}
    {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar2' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
    {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    {ro : alloc.vec.Vec opt_verify.seg.Loc} {a : SymStep}
    (H : BarHere P g c k0 π i p' eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2' st st2 cur cur2 step op imm args cl)
    {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs}
    (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a)
    (hcc : mach_verify.segprod.call_clobbers p ar1 (Array.to_slice (Std.Array.empty Std.U32)) = ok (ws0, ar2))
    (hxr : mach_verify.segprod.xreg_results ar2 ws0 nr = ok (ws, ar3))
    (hwa : ws = a.writes)
    (hcr : mach_verify.segprod.call_roots cl.pB (P.W g).mf ar3 cl.pos cl.sp = ok (ro, cl.arA))
    (gA : Grows cl.arA (P.W g).arF) :
    OnlyPlaces (wArena ar) (fun pl => ∃ j, j < nr.val ∧ pl = .ctx (BitVec.ofNat 64 (ctxOffXRegs + 8 * j)))
      a.writes.val ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results.val.length = nr.val ∧
        ∀ (j : Nat) r, bar.results.val[j]? = some r →
          Has (wArena ar2') st2 (.ctx (BitVec.ofNat 64 (ctxOffXRegs + 8 * j))) r.val := by
  subst hwa
  have F := S.fn g hg
  have gc := CutStepGlue.gcGrows
  obtain ⟨est, -⟩ := barrier_at H.iter
  have hstp : ((P.X g).segs.val[ci.val]'H.hs).steps.val[step.val]? = some a := by
    rw [← est] at ha; exact ha
  obtain ⟨_, _, _, coh, -⟩ := id H.body
  obtain ⟨below, -, -, -, E, ρ, φ, co, -⟩ := BeamcProofs.CertCheck.CutWalk.stop_coh
    (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) H.iter H.facts H.noNew coh
  have pv := co.pv
  have cs : BeamcProofs.CertCheck.SegprodSound.CS E ρ ar := ⟨H.facts.1, H.facts.2.2.2.1, pv⟩
  obtain ⟨vals, ar1', res, terms, -, l1, hfin, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish H.event
  obtain ⟨st1, hfin, cs_m, hcs_m⟩ := hfin
  have gF : BeamcProofs.CertCheck.Walk.Grow (ar1', st) (ar2', st1) := finishBarrier_grow gc.2 hfin
  have no1 : ar1'.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gF H.facts2.2.2.1
  have pre12 : (wArena ar) <+: (wArena ar2') := BeamcProofs.CertCheck.Coh.wArena_prefix (l1.1.trans gF.1)
  obtain ⟨len, at_⟩ := BeamcProofs.CertCheck.BarrierSorted.results_at' R0 hfin below.1 hstp
  obtain ⟨new, ew, ln, adr⟩ := BeamcProofs.CertCheck.SegprodSound.xreg_results_writes hnr hxr
  have g3 : Grows ar3 (P.W g).arF := (call_roots_grows hcr).trans gA
  have pre3 : ar3.nodes.val <+: ar.nodes.val := g3.1.trans
    ((F.grow i pi ci ar0 w0 y psT lits H.path.2.1 H.tgt).trans (iter_grow H.iter (good_of_event H.event)).1)
  have no3 : ar3.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g3 F.room
  have none0 : ∀ w ∈ ws0.val, w.val = ssa_sym.sym.NONE := by
    intro w hw
    by_contra ne
    obtain ⟨r, hr, -⟩ := callClobbers_onlyRets hcc w hw (by
      rw [BeamcProofs.CertCheck.SegCheckSound.seg_none_eq]; exact ne)
    cases (hr : r ∈ ([] : List U32))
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
    rw [← er, hcs_m]
    exact mem
  have some1 : ∀ w ∈ new, w.val ≠ ssa_sym.sym.NONE := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    exact (one j hj).1
  have count : ∀ j, j ≤ nr.val → valued (a.writes.val.take (ws0.val.length + j)) = j := by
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
    have lenN : res.val.length = nr.val := by
      have h := count nr.val le_rfl
      rw [List.take_of_length_le (by rw [ew, List.length_append]; omega), ← len, deref_val] at h
      exact h
    refine ⟨lenN, fun j r hr => ?_⟩
    have hj : j < nr.val := by
      have h := (List.getElem?_eq_some_iff.mp hr).1
      have h : j < res.val.length := h
      omega
    obtain ⟨-, ad, -, ho, mem⟩ := one j (by omega)
    exact ⟨(ad, 8#u8, r), mem r (by rw [count j (by omega), deref_val]; exact hr), ho.mono pre12, rfl⟩

/-- **A `HasMapFields` barrier step** (`code = 8#u32`) as `barTgt_at` reads it. -/
theorem map_prim_answer_has {P : WProg World} {g : Nat} {ci : Usize}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (G : MoveStat P g) (hs : ci.val < (P.X g).segs.val.length) {j : Nat} {a : SymStep}
    (ha : ((P.X g).segs.val[ci.val]'hs).steps.val[j]? = some a) {code n : U32} {immB : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hc : code = 8#u32)
    (B : MapPrimStep (P.W g) cl a code n immB xs ro) : BarAnswer P g cl a 7#u32 immB xs ro := by
  obtain ⟨arX, ws0, arY, ar3, -, hw, hcr, gA⟩ := B.writes
  rw [if_pos hc] at hw
  obtain ⟨hcc, hws, -⟩ := hw
  have noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val := by
    have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
      (step_tree_roots (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps (G.chk ci hs) _ a ha).2 B.kind)
    rwa [deref_val] at h
  have hnoBsm : immB.val[0]? ≠ some (UScalar.cast .U64 BeamcCore.CertCheck.ssa.PRIM_BS_START_MATCH) := by
    obtain ⟨r1, -, hdesc⟩ := B.desc
    obtain ⟨_, _, _, -, -, -, hpk, -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
    have hh := BeamcProofs.RouteB.Checker.PrimStep.prim_key_head hpk
    rw [hh]
    rcases B.row with rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Option.some.injEq] at heq;
       have := congrArg UScalar.val heq; simp [BeamcCore.CertCheck.ssa.PRIM_BS_START_MATCH] at this)
  exact ⟨B.kind, collects_prim, .inr hnoBsm,
    ⟨cl.pB, _, ws0, arX, arY, rfl, hcc, fun w hw' => by rwa [hws] at hw'⟩,
    ⟨cl.pB, ar3, cl.arA, hcr, gA⟩, noNone⟩

/-- **A `MapGetElements` barrier step** (`code = 11#u32`) as `barTgt_at` reads it. -/
theorem map_prim_answer_get {P : WProg World} {g : Nat} {ci : Usize}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (G : MoveStat P g) (hs : ci.val < (P.X g).segs.val.length) {j : Nat} {a : SymStep}
    (ha : ((P.X g).segs.val[ci.val]'hs).steps.val[j]? = some a) {code n : U32} {immB : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hc : code = 11#u32)
    (B : MapPrimStep (P.W g) cl a code n immB xs ro) : BarAnswer P g cl a 7#u32 immB xs ro := by
  obtain ⟨arX, ws0, arY, ar3, -, hw, hcr, gA⟩ := B.writes
  have hne8 : code ≠ 8#u32 := by rw [hc]; decide
  rw [if_neg hne8, if_pos hc] at hw
  obtain ⟨hcc_or, nr, hnr, hxr⟩ := hw
  have hle : nr.val ≤ 16 := by
    obtain ⟨ar1, hxw, -⟩ := B.words
    have hnle : n.val ≤ 16 := by
      have h1 := xreg_words_ok_le hxw
      have c16 : abi.CTX_X_REG_COUNT.val = 16 := by unfold abi.CTX_X_REG_COUNT; rfl
      omega
    have hnr_val : nr.val = n.val - 1 := by
      have fact := UScalar.sub_equiv n 1#u32
      rw [hnr] at fact
      simp at fact
      omega
    omega
  obtain ⟨new, ew, -, -⟩ := BeamcProofs.CertCheck.SegprodSound.xreg_results_writes hle hxr
  have noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val := by
    have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
      (step_tree_roots (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps (G.chk ci hs) _ a ha).2 B.kind)
    rwa [deref_val] at h
  have hclob : ∃ (q : mach_verify.segprod.Prod) (rets : Slice U32) (ws0' : alloc.vec.Vec opt_verify.seg.Write)
      (ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena), q.ri = cl.pB.ri ∧ mach_verify.segprod.call_clobbers q ar1 rets = ok (ws0', ar2) ∧
      ∀ w ∈ ws0'.val, w ∈ a.writes.val := by
    rcases hcc_or with hcc | ⟨hcc, -⟩
    · exact ⟨cl.pB, _, ws0, arX, arY, rfl, hcc, fun w hw' => by rw [ew]; exact List.mem_append_left _ hw'⟩
    · exact ⟨cl.pB, _, ws0, arX, arY, rfl, hcc, fun w hw' => by rw [ew]; exact List.mem_append_left _ hw'⟩
  have hnoBsm : immB.val[0]? ≠ some (UScalar.cast .U64 BeamcCore.CertCheck.ssa.PRIM_BS_START_MATCH) := by
    obtain ⟨r1, -, hdesc⟩ := B.desc
    obtain ⟨_, _, _, -, -, -, hpk, -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
    have hh := BeamcProofs.RouteB.Checker.PrimStep.prim_key_head hpk
    rw [hh]
    rcases B.row with rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Option.some.injEq] at heq;
       have := congrArg UScalar.val heq; simp [BeamcCore.CertCheck.ssa.PRIM_BS_START_MATCH] at this)
  exact ⟨B.kind, collects_prim, .inr hnoBsm, hclob, ⟨cl.pB, ar3, cl.arA, hcr, gA⟩, noNone⟩

/-- **A map primitive's barrier step** (for `code = 12#u32` or `13#u32`) as `barTgt_at` reads it. -/
theorem map_prim_answer_put {P : WProg World} {g : Nat} {ci : Usize}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (G : MoveStat P g) (hs : ci.val < (P.X g).segs.val.length) {j : Nat} {a : SymStep}
    (ha : ((P.X g).segs.val[ci.val]'hs).steps.val[j]? = some a) {code n : U32} {immB : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hc : code = 12#u32 ∨ code = 13#u32)
    (B : MapPrimStep (P.W g) cl a code n immB xs ro) : BarAnswer P g cl a 7#u32 immB xs ro := by
  obtain ⟨arX, ws0, arY, ar3, -, hw, hcr, gA⟩ := B.writes
  have hne8 : code ≠ 8#u32 := by rcases hc with rfl | rfl <;> decide
  have hne11 : code ≠ 11#u32 := by rcases hc with rfl | rfl <;> decide
  rw [if_neg hne8, if_neg hne11] at hw
  obtain ⟨hcc, hxr, -⟩ := hw
  obtain ⟨new, ew, -, -⟩ := BeamcProofs.CertCheck.SegprodSound.xreg_results_writes (by decide : (1#u32).val ≤ 16) hxr
  have noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val := by
    have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
      (step_tree_roots (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps (G.chk ci hs) _ a ha).2 B.kind)
    rwa [deref_val] at h
  have hnoBsm : immB.val[0]? ≠ some (UScalar.cast .U64 BeamcCore.CertCheck.ssa.PRIM_BS_START_MATCH) := by
    obtain ⟨r1, -, hdesc⟩ := B.desc
    obtain ⟨_, _, _, -, -, -, hpk, -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
    have hh := BeamcProofs.RouteB.Checker.PrimStep.prim_key_head hpk
    rw [hh]
    rcases B.row with rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Option.some.injEq] at heq;
       have := congrArg UScalar.val heq; simp [BeamcCore.CertCheck.ssa.PRIM_BS_START_MATCH] at this)
  exact ⟨B.kind, collects_prim, .inr hnoBsm,
    ⟨cl.pB, _, ws0, arX, arY, rfl, hcc, fun w hw => by rw [ew]; exact List.mem_append_left _ hw⟩,
    ⟨cl.pB, ar3, cl.arA, hcr, gA⟩, noNone⟩

/-- **A map primitive's source row** (`SrcMapPrim`) lowered to `FullSsa.step` with its operand reads. -/
theorem srcMapPrim_step {P : WProg World} {mabi : MachEv.Abi} {g : Nat} {σ1 : State World}
    {s : MachEv.State World} {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {pop : BeamcCore.Opt.ssa.PrimOp}
    {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fl : Option BeamcCore.Opt.ssa.BlockId}
    (Q : SrcMapPrim P mabi g σ1 s b k sb ds pop us fl)
    (hmap : pop = .HasMapFields ∨ pop = .MapGetElements ∨ pop = .MapPutAssoc ∨ pop = .MapPutExact) :
    ∃ (ep : FullSsa.ExtPrim) (writes : List Nat) (failure : Option Nat),
      FullSsa.step (P.X g).runtime (P.X g).code σ1 =
        FullSsa.exec (P.X g).runtime (P.X g).code σ1
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock (P.X g).f (P.X g).base ep
            (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)) writes fl failure) ∧
      ((pop = .HasMapFields ∧ ∃ boxed, ep = .test .hasMapFields boxed ∧
        BeamcProofs.Opt.Extracted.CoreToFullSsa.boolRep (P.X g).f ds.val = some boxed) ∨
       (pop = .MapGetElements ∧ ep = .reference .getMapElements) ∨
       (pop = .MapPutAssoc ∧ ep = .reference .putMapAssoc) ∨
       (pop = .MapPutExact ∧ ep = .reference .putMapExact)) ∧
      writes = ds.val.map (slot (P.X g).entry) ∧
      (pop ≠ .HasMapFields → fl = none → failure = none) ∧
      (∀ tf, fl = some tf → ∃ sbT, (P.X g).f.blocks.val[tf.val]? = some sbT ∧ sbT.params.val = [] ∧
        failure = some (blockPc (P.X g).f (P.X g).base tf.val)) := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := Q.rows
  obtain rfl : sb = blk := Option.some.inj (Q.hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ Q.hk
  have hst : FullSsa.step (P.X g).runtime (P.X g).code σ1 =
      FullSsa.exec (P.X g).runtime (P.X g).code σ1 rw' :=
    BeamcProofs.SsaSym.Ext.step_at (by rw [Q.md, Q.pc]; exact hcode k rw' hrw)
  rcases hmap with rfl | rfl | rfl | rfl
  · unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at lowered
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.testPrim, Option.bind_eq_bind, Option.bind_none,
      Option.bind_some, pure] at lowered
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at lowered
    obtain ⟨boxed, hbr, failure, hfl, h⟩ := lowered
    have htf : ∀ tf, fl = some tf → ∃ sbT, (P.X g).f.blocks.val[tf.val]? = some sbT ∧ sbT.params.val = [] ∧
        failure = some (blockPc (P.X g).f (P.X g).base tf.val) := by
      intro tf hfeq; subst hfeq
      simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation, Option.bind_eq_some_iff] at hfl
      cases hsbT_eq : (P.X g).f.blocks.val[tf.val]? with
      | none => simp [hsbT_eq] at hfl
      | some sbT =>
        simp only [hsbT_eq, Option.bind_some] at hfl
        by_cases hem : sbT.params.val.isEmpty = true
        · change (if sbT.params.val.isEmpty = true then some (some (blockPc (P.X g).f (P.X g).base tf.val)) else none) = some failure at hfl
          rw [ite_eq_left hem] at hfl
          exact ⟨sbT, rfl, List.isEmpty_iff.mp hem, (Option.some.inj hfl).symm⟩
        · change (if sbT.params.val.isEmpty = true then some (some (blockPc (P.X g).f (P.X g).base tf.val)) else none) = some failure at hfl
          rw [ite_eq_right hem] at hfl; cases hfl
    exact ⟨.test .hasMapFields boxed, _, failure, hst.trans (congrArg _ h.symm),
      .inl ⟨rfl, boxed, rfl, hbr⟩, rfl, fun hne _ => absurd rfl hne, htf⟩
  all_goals
    unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at lowered
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
      Option.bind_eq_bind, Option.bind_some, pure,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure] at lowered
    split at lowered
    · rename_i body hb
      rw [Option.bind_eq_some_iff] at hb
      obtain ⟨failure, hfail, hf⟩ := hb
      simp only [Option.some.injEq] at hf lowered
      have hbody := FullSsa.Block.prim.inj hf
      rw [← hbody] at lowered
      dsimp only at lowered
      have hfn : fl = none → failure = none := fun hn => by
        subst hn
        first
        | exact hfail.symm
        | exact (Option.some.inj hfail).symm
        | exact (Option.some.inj (by simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure] using hfail)).symm
        | (cases failure <;> first | rfl | (exfalso; simp_all [BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure]))
      have htf : ∀ tf, fl = some tf → ∃ sbT, (P.X g).f.blocks.val[tf.val]? = some sbT ∧ sbT.params.val = [] ∧
          failure = some (blockPc (P.X g).f (P.X g).base tf.val) := by
        intro tf hfeq; subst hfeq
        simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation, Option.bind_eq_some_iff] at hfail
        cases hsbT_eq : (P.X g).f.blocks.val[tf.val]? with
        | none => simp [hsbT_eq] at hfail
        | some sbT =>
          simp only [hsbT_eq, Option.bind_some] at hfail
          by_cases hem : sbT.params.val.isEmpty = true
          · change (if sbT.params.val.isEmpty = true then some (some (blockPc (P.X g).f (P.X g).base tf.val)) else none) = some failure at hfail
            rw [ite_eq_left hem] at hfail
            exact ⟨sbT, rfl, List.isEmpty_iff.mp hem, (Option.some.inj hfail).symm⟩
          · change (if sbT.params.val.isEmpty = true then some (some (blockPc (P.X g).f (P.X g).base tf.val)) else none) = some failure at hfail
            rw [ite_eq_right hem] at hfail; cases hfail
      first
      | exact ⟨.reference .getMapElements, _, failure, hst.trans (congrArg _ lowered.symm),
          .inr (.inl ⟨rfl, rfl⟩), rfl, fun _ hn => hfn hn, htf⟩
      | exact ⟨.reference .putMapAssoc, _, failure, hst.trans (congrArg _ lowered.symm),
          .inr (.inr (.inl ⟨rfl, rfl⟩)), rfl, fun _ hn => hfn hn, htf⟩
      | exact ⟨.reference .putMapExact, _, failure, hst.trans (congrArg _ lowered.symm),
          .inr (.inr (.inr ⟨rfl, rfl⟩)), rfl, fun _ hn => hfn hn, htf⟩
    · rename_i other ne hb
      rw [Option.bind_eq_some_iff] at hb
      obtain ⟨_, _, hf⟩ := hb
      simp only [Option.some.injEq] at hf
      exact absurd hf.symm (ne _)
    · rename_i hb
      simp only [Option.bind_eq_none_iff] at hb
      simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveWithOperands,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.prim, Option.bind_eq_bind, Option.bind_some,
        Option.bind_none, pure] at lowered
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at lowered
      obtain ⟨_, _, failure, hcont, -⟩ := lowered
      exact absurd (hb failure hcont) (by simp)

/-- **At a map primitive row the frame holds no exception.** -/
private theorem free_mapPrim {P : WProg World} {mabi : MachEv.Abi} {g : Nat} {σ1 : State World}
    {s : MachEv.State World} {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {pop : BeamcCore.Opt.ssa.PrimOp}
    {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fl : Option BeamcCore.Opt.ssa.BlockId}
    (Q : SrcMapPrim P mabi g σ1 s b k sb ds pop us fl)
    (hmap : pop = .HasMapFields ∨ pop = .MapGetElements ∨ pop = .MapPutAssoc ∨ pop = .MapPutExact)
    (pos : BeamcProofs.CertCheck.CaughtPos.CaughtPos (P.X g).code σ1) :
    σ1.frame.caught = none := by
  obtain ⟨ep, writes, failure, hst, hep, -⟩ := srcMapPrim_step Q hmap
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := Q.rows
  obtain rfl : sb = blk := Option.some.inj (Q.hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ Q.hk
  have at_ : ((P.X g).code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some rw' := by
    rw [Q.md, Q.pc]; exact hcode k rw' hrw
  have hprim : ∃ p' a' w' r' l',
      rw' = BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock (P.X g).f (P.X g).base p' a' w' r' l' ∧
      (∀ w, p' ≠ .reference (.gcSafepoint w)) := by
    rcases hmap with rfl | rfl | rfl | rfl
    · unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at lowered
      simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.testPrim, Option.bind_eq_bind, Option.bind_none,
        Option.bind_some, pure] at lowered
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at lowered
      obtain ⟨boxed, _, failure, _, h⟩ := lowered
      exact ⟨_, _, _, _, _, h.symm, by intro w he; cases he⟩
    all_goals
      unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at lowered
      simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
        Option.bind_eq_bind, Option.bind_some, pure,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure] at lowered
      split at lowered
      · rename_i body hb
        rw [Option.bind_eq_some_iff] at hb
        obtain ⟨failure, _, hf⟩ := hb
        simp only [Option.some.injEq] at hf lowered
        have hbody := FullSsa.Block.prim.inj hf
        rw [← hbody] at lowered
        exact ⟨_, _, _, _, _, lowered.symm, by intro w he; cases he⟩
      · rename_i other ne hb
        rw [Option.bind_eq_some_iff] at hb
        obtain ⟨_, _, hf⟩ := hb
        simp only [Option.some.injEq] at hf
        exact absurd hf.symm (ne _)
      · rename_i hb
        simp only [Option.bind_eq_none_iff] at hb
        simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveWithOperands,
          Option.bind_eq_bind, Option.bind_some, Option.bind_none, pure] at lowered
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at lowered
        obtain ⟨_, _, failure, hcont, -⟩ := lowered
        exact absurd (hb failure hcont) (by simp)
  obtain ⟨p', a', w', r', l', hrw', hngc⟩ := hprim
  subst hrw'
  have hnc : ¬ BeamcProofs.CertCheck.CaughtPos.IsCheck
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock (P.X g).f (P.X g).base p' a' w' r' l') := by
    intro hc
    unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock at hc
    split at hc
    · cases hc
    · unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive at hc
      split at hc <;> first | (cases hc with | heap w => exact hngc w rfl) | cases hc
  have hnl : ∀ k w,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock (P.X g).f (P.X g).base p' a' w' r' l' ≠
        .ext (.landing k w) := by
    intro k w h
    unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock at h
    split at h
    · cases h
    · unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive at h
      split at h <;> cases h
  have hnj : ∀ e,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock (P.X g).f (P.X g).base p' a' w' r' l' ≠
        .control (.condBr (.constant (.bool true)) e e) := by
    intro e h
    unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock at h
    split at h
    · cases h
    · unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive at h
      split at h <;> cases h
  exact pos.none_at_row at_ hnc hnl hnj

/-- **`HasMapFields` (code 8, `.Query`) has no fail sentinel, so `call_exc_value` rejects it.** -/
private theorem hasMapFields_noExc {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {q : Usize} {n0 : U32} {r1 : U8} {key : alloc.vec.Vec U64}
    (hat : mf.ops.val[q.val]? = some (.CallRt .Prim n0))
    (h1 : p.ri.args.val[1]? = some r1)
    (desc : mach_verify.segprod.prim_desc_before mf q r1 = ok (some (8#u32, key))) {k : U64} :
    mach_verify.segprod.call_exc_value p mf q k ≠ ok true := by
  intro h
  unfold mach_verify.segprod.call_exc_value at h
  rw [BeamcProofs.RouteB.Checker.ResolverTgt.index_of hat] at h
  simp only [bind_ok] at h
  have h : mach_verify.segprod.rt_exc_value p mf q .Prim k = ok true := h
  unfold mach_verify.segprod.rt_exc_value at h
  have e0 : abi_names.native_thunk.NativeThunk.from_rt .Prim = ok .Prim := rfl
  rw [e0] at h
  simp only [bind_ok] at h
  obtain ⟨o, ho, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases o with
  | none => simp at h
  | some row =>
    simp only [(BeamcProofs.RouteB.Checker.PrimStep.prim_row_facts ho).1] at h
    unfold mach_verify.segprod.prim_exc_value at h
    have i1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 1#usize = ok r1 :=
      BeamcProofs.RouteB.Checker.ResolverTgt.index_of (by simpa using h1)
    rw [i1] at h
    simp only [bind_ok, desc] at h
    obtain ⟨o', ho', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases o' with
    | none => simp at h
    | some pr =>
      obtain ⟨-, -, hcases⟩ := BeamcProofs.SsaSym.Ext.prim_row_ok ho' pr rfl
      have hq : pr.result = .Query := by
        rcases hcases with ⟨he, _⟩ | ⟨_, hr⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
        · cases he
        · exact hr.1
        all_goals cases he
      simp [hq, mach_verify.linear.table.prim_fail_sentinel,
        core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant] at h

/-- **Back from a `HasMapFields` call the machine is at no check that fails.** -/
private theorem noFail_hasMapFields {P : WProg World} {g : Nat} {q0 : Usize} {s : MachEv.State World}
    (hf : s.func = g) (hp : s.m.pc = q0.val + 1) {n0 : U32} {r1 : U8} {key : alloc.vec.Vec U64}
    (o3 : (P.W g).mf.ops.val[q0.val]? = some (.CallRt .Prim n0))
    (h1 : (P.W g).p0.ri.args.val[1]? = some r1)
    (desc : mach_verify.segprod.prim_desc_before (P.W g).mf q0 r1 = ok (some (8#u32, key))) :
    ¬ AtFail P s := by
  subst hf
  rintro ⟨-, q, l, im, K, hpc, -, -⟩
  obtain ⟨im', k, -, -, exc⟩ := K.cmp
  have hq : q = q0 := UScalar.eq_of_val_eq (by omega)
  subst hq
  exact hasMapFields_noExc o3 h1 desc
    (exc (P.W s.func).p0 rfl fun r n h => by rw [o3] at h; cases h)

/-- A branch-only `MapGetElements` call (`PRIM_BRANCH_ONLY` bit set) signals no exception. -/
private theorem mapGet_branchOnly_noExc {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {q : Usize} {n0 : U32} (hat : mf.ops.val[q.val]? = some (.CallRt .Prim n0))
    {r1 r2 : U8} (h1 : p.ri.args.val[1]? = some r1) (h2 : p.ri.args.val[2]? = some r2)
    {key : alloc.vec.Vec U64}
    (desc : mach_verify.segprod.prim_desc_before mf q r1 = ok (some (11#u32, key)))
    {raw : U64} (hcnt : mach_verify.segprod.count_before mf q r2 = ok (some raw))
    (hbo : (raw.val / 2 ^ 32) % 2 = 1) {k : U64} :
    mach_verify.segprod.call_exc_value p mf q k ≠ ok true := by
  intro h
  unfold mach_verify.segprod.call_exc_value at h
  rw [BeamcProofs.RouteB.Checker.ResolverTgt.index_of hat] at h
  simp only [bind_ok] at h
  have h : mach_verify.segprod.rt_exc_value p mf q .Prim k = ok true := h
  unfold mach_verify.segprod.rt_exc_value at h
  have e0 : abi_names.native_thunk.NativeThunk.from_rt .Prim = ok .Prim := rfl
  rw [e0] at h
  simp only [bind_ok] at h
  obtain ⟨o, ho, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases o with
  | none => simp at h
  | some row =>
    simp only [(BeamcProofs.RouteB.Checker.PrimStep.prim_row_facts ho).1] at h
    unfold mach_verify.segprod.prim_exc_value at h
    have i1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 1#usize = ok r1 :=
      BeamcProofs.RouteB.Checker.ResolverTgt.index_of (by simpa using h1)
    rw [i1] at h
    simp only [bind_ok, desc] at h
    obtain ⟨o', ho', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases o' with
    | none => simp at h
    | some pr =>
      obtain ⟨-, -, hcases⟩ := BeamcProofs.SsaSym.Ext.prim_row_ok ho' pr rfl
      have hxt : pr.result = .XRegsTail := by
        rcases hcases with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, hr⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
        · cases he
        · cases he
        · cases he
        · exact hr.1
        · cases he
        · cases he
        · cases he
        · cases he
        · cases he
        · cases he
        · cases he
        · cases he
        · cases he
      have i2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 2#usize = ok r2 :=
        BeamcProofs.RouteB.Checker.ResolverTgt.index_of (by simpa using h2)
      have hpbo : abi_names.PRIM_BRANCH_ONLY = ok 4294967296#u64 := by
        unfold abi_names.PRIM_BRANCH_ONLY
        show UScalar.shiftLeft_IScalar 1#u64 32#i32 = ok 4294967296#u64
        unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft
        have h0 : 0 ≤ (32#i32 : I32).val := by decide
        have h1 : (32#i32 : I32).toNat < UScalarTy.U64.numBits := by decide
        simp only [h0, h1, ite_true]
        rfl
      have hne0 : (raw &&& 4294967296#u64 != 0#u64) = true := by
        have hv : (raw &&& 4294967296#u64).val = 2 ^ 32 := by
          change (raw.bv &&& BitVec.ofNat 64 4294967296).toNat = 2 ^ 32
          rw [BitVec.toNat_and]
          have hmask : (BitVec.ofNat 64 4294967296).toNat = 2 ^ 32 := by decide
          rw [hmask, Nat.and_two_pow]
          have ht : Nat.testBit raw.bv.toNat 32 = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, show raw.bv.toNat = raw.val from rfl, hbo]; decide
          rw [ht]; simp
        have : raw &&& 4294967296#u64 ≠ 0#u64 := fun he => by rw [he] at hv; simp at hv
        simp [this]
      dsimp only at h
      rw [hxt] at h
      simp only [bind_ok, ↓reduceIte, i2, hcnt, hpbo] at h
      obtain ⟨i3, hi3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have hi3_eq : i3 = raw &&& 4294967296#u64 := (Result.ok_injective hi3).symm
      subst hi3_eq
      rw [if_pos (by simpa [bne_iff_ne] using hne0)] at h
      exact absurd (Result.ok_injective h) (by decide)

/-- **Back from a branch-only `MapGetElements` call the machine is at no check that fails.** -/
private theorem noFail_mapGet_branchOnly {P : WProg World} {g : Nat} {q0 : Usize} {s : MachEv.State World}
    (hf : s.func = g) (hp : s.m.pc = q0.val + 1) {n0 : U32} {r1 r2 : U8} {key : alloc.vec.Vec U64}
    (o3 : (P.W g).mf.ops.val[q0.val]? = some (.CallRt .Prim n0))
    (h1 : (P.W g).p0.ri.args.val[1]? = some r1) (h2 : (P.W g).p0.ri.args.val[2]? = some r2)
    (desc : mach_verify.segprod.prim_desc_before (P.W g).mf q0 r1 = ok (some (11#u32, key)))
    {raw : U64} (hcnt : mach_verify.segprod.count_before (P.W g).mf q0 r2 = ok (some raw))
    (hbo : (raw.val / 2 ^ 32) % 2 = 1) :
    ¬ AtFail P s := by
  subst hf
  rintro ⟨-, q, l, im, K, hpc, -, -⟩
  obtain ⟨im', k, -, -, exc⟩ := K.cmp
  have hq : q = q0 := UScalar.eq_of_val_eq (by omega)
  subst hq
  exact mapGet_branchOnly_noExc o3 h1 h2 desc hcnt hbo
    (exc (P.W s.func).p0 rfl fun r n h => by rw [o3] at h; cases h)

/-- `xArgsRepr` is functional in its decoded argument list. -/
theorem xArgsRepr_eq {arch : MachEv.Arch} {mabi : MachEv.Abi} {prog : MachEv.Prog}
    {s : MachEv.State World} {n : Nat} {a1 a2 : List FullVal}
    (h1 : MachEv.xArgsRepr arch mabi prog s n a1) (h2 : MachEv.xArgsRepr arch mabi prog s n a2) :
    a1 = a2 := by
  have hl1 : a1.length = n := by simpa using (List.Forall₂.length_eq h1).symm
  have hl2 : a2.length = n := by simpa using (List.Forall₂.length_eq h2).symm
  apply List.ext_getElem (hl1.trans hl2.symm)
  intro j hj1 hj2
  have hj : j < n := by omega
  have hr1 := (List.forall₂_iff_get.mp h1).2 j (by simpa [List.length_map, List.length_range] using hj)
  have hr2 := (List.forall₂_iff_get.mp h2).2 j (by simpa [List.length_map, List.length_range] using hj)
  dsimp only [List.get_eq_getElem] at hr1 hr2
  simp only [List.getElem_map, List.getElem_range] at hr1 hr2
  exact FullRepr.functional (hr1 hj1) (hr2 hj2)

end MapPrim

private theorem usize_add_ok {a b c : Std.Usize} (hab : a.val + b.val = c.val) :
    (a + b : Result Std.Usize) = ok c := by
  have h := UScalar.add_spec (x := a) (y := b) (by scalar_tac)
  cases hadd : (a + b : Result Std.Usize) with
  | ret r =>
    rw [hadd] at h
    have hv : r.val = a.val + b.val := (Aeneas.Std.WP.spec_ok r).mp h
    exact congrArg ok (UScalar.eq_of_val_eq (by omega))
  | vis e f => rw [hadd] at h; exact ((Aeneas.Std.WP.spec_vis e f).mp h).elim
  | div => rw [hadd] at h; exact (Aeneas.Std.WP.spec_div.mp h).elim

private theorem prim_key_loop_nil (k : alloc.vec.Vec Std.U64) :
    encode.prim_key_loop (alloc.vec.Vec.new Std.U8) k 0#usize = ok k := by
  unfold encode.prim_key_loop
  rw [loop.eq_def]
  simp [encode.prim_key_loop.body, alloc.vec.Vec.len, alloc.vec.Vec.new]

private theorem prim_key_ok_empty {op : BeamcCore.Opt.ssa.PrimOp} {c : Std.U32}
    (hser : encode.serialize_prim op (alloc.vec.Vec.new Std.U8) =
      ok (c, alloc.vec.Vec.new Std.U8)) :
    ∃ k, encode.prim_key op = ok (c, k) := by
  have h1 : 1 ≤ Std.U32.max ∨ 1 ≤ Std.Usize.max := .inl (by scalar_tac)
  refine ⟨alloc.vec.Vec.from [UScalar.cast .U64 c] (by scalar_tac), ?_⟩
  unfold encode.prim_key
  rw [hser]
  simp [lift, alloc.vec.Vec.push, alloc.vec.Vec.new, prim_key_loop_nil, h1]

private theorem prim_key_ok_8 : ∃ k, encode.prim_key .HasMapFields = ok (8#u32, k) :=
  prim_key_ok_empty (by simp [encode.serialize_prim, BeamcCore.CertCheck.ssa.prim_opcode,
    BeamcCore.CertCheck.ssa.PRIM_HAS_MAP_FIELDS])

private theorem prim_key_ok_11 : ∃ k, encode.prim_key .MapGetElements = ok (11#u32, k) :=
  prim_key_ok_empty (by simp [encode.serialize_prim, BeamcCore.CertCheck.ssa.prim_opcode,
    BeamcCore.CertCheck.ssa.PRIM_MAP_GET_ELEMENTS])

private theorem prim_key_ok_12 : ∃ k, encode.prim_key .MapPutAssoc = ok (12#u32, k) :=
  prim_key_ok_empty (by simp [encode.serialize_prim, BeamcCore.CertCheck.ssa.prim_opcode,
    BeamcCore.CertCheck.ssa.PRIM_MAP_PUT_ASSOC])

private theorem prim_key_ok_13 : ∃ k, encode.prim_key .MapPutExact = ok (13#u32, k) :=
  prim_key_ok_empty (by simp [encode.serialize_prim, BeamcCore.CertCheck.ssa.prim_opcode,
    BeamcCore.CertCheck.ssa.PRIM_MAP_PUT_EXACT])

private theorem prim_key_ok_18 : ∃ k, encode.prim_key .GetException = ok (18#u32, k) :=
  prim_key_ok_empty (by simp [encode.serialize_prim, BeamcCore.CertCheck.ssa.prim_opcode,
    BeamcCore.CertCheck.ssa.PRIM_GET_EXCEPTION])

private theorem prim_key_ok_24 : ∃ k, encode.prim_key .FloatFromTerm = ok (24#u32, k) :=
  prim_key_ok_empty (by simp [encode.serialize_prim, BeamcCore.CertCheck.ssa.prim_opcode,
    BeamcCore.CertCheck.ssa.PRIM_FLOAT_FROM_TERM])

private theorem prim_key_ok_25 : ∃ k, encode.prim_key .FloatUnbox = ok (25#u32, k) :=
  prim_key_ok_empty (by simp [encode.serialize_prim, BeamcCore.CertCheck.ssa.prim_opcode,
    BeamcCore.CertCheck.ssa.PRIM_FLOAT_UNBOX])

private theorem prim_row_24 :
    mach_verify.linear.table.prim_row 24#u32 =
      ok (some ⟨24#u32, .XRegs 1#u32, false, mach_verify.linear.table.BAR_PRIM, false⟩) := by
  have ha01 : (0#usize + 1#usize : Result Std.Usize) = ok 1#usize := usize_add_ok (by decide)
  have ha12 : (1#usize + 1#usize : Result Std.Usize) = ok 2#usize := usize_add_ok (by decide)
  have ha23 : (2#usize + 1#usize : Result Std.Usize) = ok 3#usize := usize_add_ok (by decide)
  have ha34 : (3#usize + 1#usize : Result Std.Usize) = ok 4#usize := usize_add_ok (by decide)
  have ha45 : (4#usize + 1#usize : Result Std.Usize) = ok 5#usize := usize_add_ok (by decide)
  have ha56 : (5#usize + 1#usize : Result Std.Usize) = ok 6#usize := usize_add_ok (by decide)
  have ha67 : (6#usize + 1#usize : Result Std.Usize) = ok 7#usize := usize_add_ok (by decide)
  have ha78 : (7#usize + 1#usize : Result Std.Usize) = ok 8#usize := usize_add_ok (by decide)
  unfold mach_verify.linear.table.prim_row mach_verify.linear.table.prim_row_loop
  repeat (rw [loop.eq_def]; simp [mach_verify.linear.table.prim_row_loop.body,
    mach_verify.linear.table.admitted_prim_at, mach_verify.linear.table.ADMITTED_PRIMS,
    Array.to_slice, Array.index_usize, Slice.len, lift,
    ha01, ha12, ha23, ha34, ha45, ha56, ha67, ha78])

private theorem prim_row_25 :
    mach_verify.linear.table.prim_row 25#u32 =
      ok (some ⟨25#u32, .XRegs 1#u32, false, mach_verify.linear.table.BAR_PRIM, false⟩) := by
  have ha01 : (0#usize + 1#usize : Result Std.Usize) = ok 1#usize := usize_add_ok (by decide)
  have ha12 : (1#usize + 1#usize : Result Std.Usize) = ok 2#usize := usize_add_ok (by decide)
  have ha23 : (2#usize + 1#usize : Result Std.Usize) = ok 3#usize := usize_add_ok (by decide)
  have ha34 : (3#usize + 1#usize : Result Std.Usize) = ok 4#usize := usize_add_ok (by decide)
  have ha45 : (4#usize + 1#usize : Result Std.Usize) = ok 5#usize := usize_add_ok (by decide)
  have ha56 : (5#usize + 1#usize : Result Std.Usize) = ok 6#usize := usize_add_ok (by decide)
  have ha67 : (6#usize + 1#usize : Result Std.Usize) = ok 7#usize := usize_add_ok (by decide)
  have ha78 : (7#usize + 1#usize : Result Std.Usize) = ok 8#usize := usize_add_ok (by decide)
  have ha89 : (8#usize + 1#usize : Result Std.Usize) = ok 9#usize := usize_add_ok (by decide)
  unfold mach_verify.linear.table.prim_row mach_verify.linear.table.prim_row_loop
  repeat (rw [loop.eq_def]; simp [mach_verify.linear.table.prim_row_loop.body,
    mach_verify.linear.table.admitted_prim_at, mach_verify.linear.table.ADMITTED_PRIMS,
    Array.to_slice, Array.index_usize, Slice.len, lift,
    ha01, ha12, ha23, ha34, ha45, ha56, ha67, ha78, ha89])

private theorem prim_row_27 :
    mach_verify.linear.table.prim_row 27#u32 =
      ok (some ⟨27#u32, .XRegs 1#u32, false, mach_verify.linear.table.BAR_PRIM, false⟩) := by
  have ha01 : (0#usize + 1#usize : Result Std.Usize) = ok 1#usize := usize_add_ok (by decide)
  have ha12 : (1#usize + 1#usize : Result Std.Usize) = ok 2#usize := usize_add_ok (by decide)
  have ha23 : (2#usize + 1#usize : Result Std.Usize) = ok 3#usize := usize_add_ok (by decide)
  have ha34 : (3#usize + 1#usize : Result Std.Usize) = ok 4#usize := usize_add_ok (by decide)
  have ha45 : (4#usize + 1#usize : Result Std.Usize) = ok 5#usize := usize_add_ok (by decide)
  have ha56 : (5#usize + 1#usize : Result Std.Usize) = ok 6#usize := usize_add_ok (by decide)
  have ha67 : (6#usize + 1#usize : Result Std.Usize) = ok 7#usize := usize_add_ok (by decide)
  have ha78 : (7#usize + 1#usize : Result Std.Usize) = ok 8#usize := usize_add_ok (by decide)
  have ha89 : (8#usize + 1#usize : Result Std.Usize) = ok 9#usize := usize_add_ok (by decide)
  have ha910 : (9#usize + 1#usize : Result Std.Usize) = ok 10#usize := usize_add_ok (by decide)
  unfold mach_verify.linear.table.prim_row mach_verify.linear.table.prim_row_loop
  repeat (rw [loop.eq_def]; simp [mach_verify.linear.table.prim_row_loop.body,
    mach_verify.linear.table.admitted_prim_at, mach_verify.linear.table.ADMITTED_PRIMS,
    Array.to_slice, Array.index_usize, Slice.len, lift,
    ha01, ha12, ha23, ha34, ha45, ha56, ha67, ha78, ha89, ha910])

private theorem clone_valId_vec (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) :
    alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone us = ok us := by
  have hcl : ∀ (c : BeamcCore.Opt.ssa.ValId → Result BeamcCore.Opt.ssa.ValId)
      (_ : ∀ a, c a = ok a) (xs : List BeamcCore.Opt.ssa.ValId),
      List.clone c xs = ok ⟨xs, rfl⟩ := by
    intro c hc xs
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      unfold List.clone at ih ⊢
      simp only [List.mapM_with_length, bind_tc_eq]
      rw [ih, bind_ok, hc a, bind_ok]; rfl
  unfold alloc.vec.CloneVec.clone Slice.clone
  simp only [bind_tc_eq]
  rw [hcl ssa.ValId.Insts.CoreCloneClone.clone (fun _ => rfl), bind_ok, bind_ok]
  congr 1
  cases us
  simp [Slice.val_from]

private theorem prim_row_8 :
    mach_verify.linear.table.prim_row 8#u32 =
      ok (some ⟨8#u32, .Query, false, mach_verify.linear.table.BAR_PRIM, false⟩) := by
  have ha01 : (0#usize + 1#usize : Result Std.Usize) = ok 1#usize := usize_add_ok (by decide)
  unfold mach_verify.linear.table.prim_row mach_verify.linear.table.prim_row_loop
  repeat (rw [loop.eq_def]; simp [mach_verify.linear.table.prim_row_loop.body,
    mach_verify.linear.table.admitted_prim_at, mach_verify.linear.table.ADMITTED_PRIMS,
    Array.to_slice, Array.index_usize, Slice.len, lift, ha01])

private theorem prim_row_10 :
    mach_verify.linear.table.prim_row 10#u32 =
      ok (some ⟨10#u32, .XRegs 1#u32, true, mach_verify.linear.table.BAR_PRIM, false⟩) := by
  have ha01 : (0#usize + 1#usize : Result Std.Usize) = ok 1#usize := usize_add_ok (by decide)
  have ha12 : (1#usize + 1#usize : Result Std.Usize) = ok 2#usize := usize_add_ok (by decide)
  unfold mach_verify.linear.table.prim_row mach_verify.linear.table.prim_row_loop
  repeat (rw [loop.eq_def]; simp [mach_verify.linear.table.prim_row_loop.body,
    mach_verify.linear.table.admitted_prim_at, mach_verify.linear.table.ADMITTED_PRIMS,
    Array.to_slice, Array.index_usize, Slice.len, lift, ha01, ha12])

private theorem prim_row_11 :
    mach_verify.linear.table.prim_row 11#u32 =
      ok (some ⟨11#u32, .XRegsTail, false, mach_verify.linear.table.BAR_PRIM, true⟩) := by
  have ha01 : (0#usize + 1#usize : Result Std.Usize) = ok 1#usize := usize_add_ok (by decide)
  have ha12 : (1#usize + 1#usize : Result Std.Usize) = ok 2#usize := usize_add_ok (by decide)
  have ha23 : (2#usize + 1#usize : Result Std.Usize) = ok 3#usize := usize_add_ok (by decide)
  unfold mach_verify.linear.table.prim_row mach_verify.linear.table.prim_row_loop
  repeat (rw [loop.eq_def]; simp [mach_verify.linear.table.prim_row_loop.body,
    mach_verify.linear.table.admitted_prim_at, mach_verify.linear.table.ADMITTED_PRIMS,
    Array.to_slice, Array.index_usize, Slice.len, lift, ha01, ha12, ha23])

private theorem prim_row_12 :
    mach_verify.linear.table.prim_row 12#u32 =
      ok (some ⟨12#u32, .XRegs 1#u32, true, mach_verify.linear.table.BAR_PRIM, false⟩) := by
  have ha01 : (0#usize + 1#usize : Result Std.Usize) = ok 1#usize := usize_add_ok (by decide)
  have ha12 : (1#usize + 1#usize : Result Std.Usize) = ok 2#usize := usize_add_ok (by decide)
  have ha23 : (2#usize + 1#usize : Result Std.Usize) = ok 3#usize := usize_add_ok (by decide)
  have ha34 : (3#usize + 1#usize : Result Std.Usize) = ok 4#usize := usize_add_ok (by decide)
  unfold mach_verify.linear.table.prim_row mach_verify.linear.table.prim_row_loop
  repeat (rw [loop.eq_def]; simp [mach_verify.linear.table.prim_row_loop.body,
    mach_verify.linear.table.admitted_prim_at, mach_verify.linear.table.ADMITTED_PRIMS,
    Array.to_slice, Array.index_usize, Slice.len, lift, ha01, ha12, ha23, ha34])

private theorem prim_row_13 :
    mach_verify.linear.table.prim_row 13#u32 =
      ok (some ⟨13#u32, .XRegs 1#u32, true, mach_verify.linear.table.BAR_PRIM, false⟩) := by
  have ha01 : (0#usize + 1#usize : Result Std.Usize) = ok 1#usize := usize_add_ok (by decide)
  have ha12 : (1#usize + 1#usize : Result Std.Usize) = ok 2#usize := usize_add_ok (by decide)
  have ha23 : (2#usize + 1#usize : Result Std.Usize) = ok 3#usize := usize_add_ok (by decide)
  have ha34 : (3#usize + 1#usize : Result Std.Usize) = ok 4#usize := usize_add_ok (by decide)
  have ha45 : (4#usize + 1#usize : Result Std.Usize) = ok 5#usize := usize_add_ok (by decide)
  unfold mach_verify.linear.table.prim_row mach_verify.linear.table.prim_row_loop
  repeat (rw [loop.eq_def]; simp [mach_verify.linear.table.prim_row_loop.body,
    mach_verify.linear.table.admitted_prim_at, mach_verify.linear.table.ADMITTED_PRIMS,
    Array.to_slice, Array.index_usize, Slice.len, lift, ha01, ha12, ha23, ha34, ha45])

private theorem prim_row_18 :
    mach_verify.linear.table.prim_row 18#u32 =
      ok (some ⟨18#u32, .XRegs 3#u32, true, mach_verify.linear.table.BAR_PRIM, false⟩) := by
  have ha01 : (0#usize + 1#usize : Result Std.Usize) = ok 1#usize := usize_add_ok (by decide)
  have ha12 : (1#usize + 1#usize : Result Std.Usize) = ok 2#usize := usize_add_ok (by decide)
  have ha23 : (2#usize + 1#usize : Result Std.Usize) = ok 3#usize := usize_add_ok (by decide)
  have ha34 : (3#usize + 1#usize : Result Std.Usize) = ok 4#usize := usize_add_ok (by decide)
  have ha45 : (4#usize + 1#usize : Result Std.Usize) = ok 5#usize := usize_add_ok (by decide)
  have ha56 : (5#usize + 1#usize : Result Std.Usize) = ok 6#usize := usize_add_ok (by decide)
  unfold mach_verify.linear.table.prim_row mach_verify.linear.table.prim_row_loop
  repeat (rw [loop.eq_def]; simp [mach_verify.linear.table.prim_row_loop.body,
    mach_verify.linear.table.admitted_prim_at, mach_verify.linear.table.ADMITTED_PRIMS,
    Array.to_slice, Array.index_usize, Slice.len, lift, ha01, ha12, ha23, ha34, ha45, ha56])

private theorem callClobbers_valued_le {p : mach_verify.segprod.Prod} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {rets : Slice Std.U32} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.call_clobbers p ar rets = ok (ws, ar')) :
    valued ws.val ≤ rets.val.length := by
  unfold mach_verify.segprod.call_clobbers at h
  obtain ⟨⟨ph, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨ws1, hws1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ws2, hws2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨w, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ws3, hws3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨e1, -⟩ := Prod.mk.inj (Result.ok_injective h)
  subst e1
  have ew : w = { loc := opt_verify.seg.Loc.Flags, val := opt_verify.seg.NONE } := (Result.ok_injective hw).symm
  rw [BeamcProofs.CertCheck.SubstMemo.vec_push_ok hws3, ew]
  unfold valued
  rw [List.countP_append, List.countP_singleton]
  simp only [BeamcProofs.CertCheck.SegCheckSound.seg_none_eq, ne_eq, not_true_eq_false, decide_false,
    Bool.false_eq_true, ite_false, Nat.add_zero]
  change valued ws2.val ≤ rets.val.length
  rw [pushNone_false_valued hws2, BeamcProofs.CertCheck.BifCmpEff.rets_loop hws1]
  exact List.countP_le_length.trans (by simp)

section Run
variable {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

private theorem mach_tree_ok_ne_of_ge {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar)) {n : U32} {x : Nat}
    (hm : opt_verify.seg.mach_tree_ok ar n = ok true) (hge : ar.nodes.val.length ≤ x)
    (hnn : x ≠ ssa_sym.sym.NONE.val) : n.val ≠ x := by
  by_cases hn : n = opt_verify.seg.NONE
  · subst hn; rw [BeamcProofs.CertCheck.SegCheckSound.seg_none_eq]; exact hnn.symm
  · have hmt := (BeamcProofs.CertCheck.SegCheckSound.machTree_of_ok wf hn hm).1
    have hlt : n.val < ar.nodes.val.length := by
      cases hmt with
      | mk hnd _ _ _ _ =>
        have h := (List.getElem?_eq_some_iff.mp hnd).1
        simpa [wArena, List.length_map] using h
    omega

private theorem loc_tree_ok_mem_ne_of_ge {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar)) {ad : U32} {wd : U8} {x : Nat}
    (hl : opt_verify.seg.loc_tree_ok ar (.Mem ad wd) = ok true) (hge : ar.nodes.val.length ≤ x)
    (hnn : x ≠ ssa_sym.sym.NONE.val) : ad.val ≠ x := by
  unfold opt_verify.seg.loc_tree_ok at hl
  dsimp only at hl
  split at hl
  · exact mach_tree_ok_ne_of_ge wf hl hge hnn
  · have := Result.ok_injective hl; cases this

private theorem all_trees_ne_of_ge {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar)) {xs : Slice U32} {x : Nat}
    (ha : opt_verify.seg.all_trees ar xs = ok true) (hge : ar.nodes.val.length ≤ x)
    (hnn : x ≠ ssa_sym.sym.NONE.val) : ∀ u ∈ xs.val, u.val ≠ x := by
  unfold opt_verify.seg.all_trees opt_verify.seg.all_trees_loop at ha
  have post := BeamcProofs.Opt.Escape.loop_success
    (fun (st : Bool × Usize) => opt_verify.seg.all_trees_loop.body ar xs st.1 st.2)
    (fun st => st.1 = true → ∀ j (_ : j < st.2.val) (hj : j < xs.val.length), xs.val[j].val ≠ x)
    (fun b => b = true → ∀ j (hj : j < xs.val.length), xs.val[j].val ≠ x)
    (by
      rintro ⟨g, i⟩ ⟨g', i'⟩ I step
      dsimp only at I ⊢
      unfold opt_verify.seg.all_trees_loop.body at step
      dsimp only at step
      split at step
      · split at step
        · rename_i hg
          obtain ⟨u, hu, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨b, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨i1, hi1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          have e := Result.ok_injective step
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          intro hbt j hj hjl
          have hiv : i1.val = i.val + 1 := by
            have := UScalar.add_equiv i 1#usize; rw [hi1] at this; exact this.2.1
          rw [hiv] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact I hg j hlt hjl
          · obtain ⟨hil, heu⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hu
            rw [← heu]
            exact mach_tree_ok_ne_of_ge wf (by simpa using (by
              have : b = true := by simpa using hbt
              exact this ▸ hb)) hge hnn
        · have e := Result.ok_injective step; simp at e
      · have e := Result.ok_injective step; simp at e)
    (by
      rintro ⟨g, i⟩ b I step
      dsimp only at I ⊢
      unfold opt_verify.seg.all_trees_loop.body at step
      dsimp only at step
      split at step
      · split at step
        · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          have e := Result.ok_injective step; simp at e
        · rename_i hg
          have e := Result.ok_injective step
          simp only [ControlFlow.done.injEq] at e
          subst e; intro hf; exact absurd hf hg
      · rename_i hi
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e; intro hbt j hj
        have : ¬ i.val < xs.val.length := by simpa [Slice.len, Slice.length] using hi
        exact I hbt j (by omega) hj)
    (true, 0#usize) true (fun _ j hj => by simp at hj) ha rfl
  intro u hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
  exact post j hj

private def EregsBelow (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st : certcheck_mach.MState) : Prop :=
  ∀ e ∈ st.epoch_regs.val, e.2.val < ar.nodes.val.length

private theorem eregsBelow_mono {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} (pre : ar.nodes.val <+: ar'.nodes.val)
    (heq : st'.epoch_regs = st.epoch_regs) (h : EregsBelow ar st) : EregsBelow ar' st' := by
  intro e he
  rw [heq] at he
  exact lt_of_lt_of_le (h e he) pre.length_le

private theorem eregsBelow_of_newEpoch {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} (hn : certcheck_mach.new_epoch st = ok st')
    (hb : ∀ r x, BeamcProofs.RouteB.Checker.MachInv.RegHolds st r x → x < ar.nodes.val.length) :
    EregsBelow ar st' := by
  unfold certcheck_mach.new_epoch at hn
  peel_bind hn as i
  peel_bind hn as v with hv
  ok_inj hn
  rw [← hn]
  intro e he
  have hcl : v.val = st.regs.val := by
    rw [BeamcProofs.CertCheck.BootRun.vec_clone_id (fun _ => rfl)] at hv
    exact congrArg (·.val) (Result.ok_injective hv).symm
  dsimp only at he
  rw [hcl] at he
  exact hb e.1.val e.2.val ⟨e, he, rfl, rfl⟩

private theorem eregsBelow_of_step {a b : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState}
    (hs : BeamcProofs.CertCheck.Coh.Step a b) (h : EregsBelow a.1 a.2) : EregsBelow b.1 b.2 :=
  eregsBelow_mono hs.1.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.1 h

private theorem eregsEq_of_applyWrites (R : BeamcProofs.SsaSym.W.Reads)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {ws : Slice opt_verify.seg.Write}
    (ba : BeamcProofs.CertCheck.SubstState.Below (ar, st))
    (no : ar'.overflow = false)
    (hw : certcheck_mach.apply_writes ar st ws = ok (true, ar', st')) :
    st'.epoch_regs = st.epoch_regs :=
  (BeamcProofs.CertCheck.YoungBelowHeap0.applyWrites_regionSame R ba no hw).2.2.2.2.2.2.2.1

private theorem eregsEq_of_gcBoundary (R : BeamcProofs.SsaSym.W.Reads)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {roots saved : Slice opt_verify.seg.Loc} {en : Bool}
    {o : Option (alloc.vec.Vec (U32 × U8 × U32))}
    (h : certcheck_mach.gc_boundary ar st roots saved en = ok (o, ar2, st2)) :
    st2.epoch_regs = st.epoch_regs ∧ ar.nodes.val <+: ar2.nodes.val := by
  rcases BeamcProofs.CertCheck.ApplyGcSpec.gc_boundary_spec (lits := ⟨alloc.vec.Vec.new _⟩) R h with
    ⟨-, rfl, rfl⟩ | ⟨carry, okb, ar1, st1, -, v, T, G, Z, Mv, Pa, C, hst2, -, hch, -, -, -, hfg, -⟩
  · exact ⟨rfl, List.prefix_refl _⟩
  · have her1 : st1.epoch_regs = st.epoch_regs :=
      hch.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpa : ar.nodes.val <+: ar1.nodes.val :=
      hch.1.1.1
    rw [hst2]
    exact ⟨her1, hpa.trans hfg.1⟩

private theorem eregsBelow_of_applyGc (R : BeamcProofs.SsaSym.W.Reads)
    {ar arF : BeamcCore.Opt.ssa_sym.sym.Arena} {st stF : certcheck_mach.MState}
    {roots kept : Slice opt_verify.seg.Loc} {room : U32} {en : Bool}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF))
    (hbF : ∀ r x, BeamcProofs.RouteB.Checker.MachInv.RegHolds stF r x → x < arF.nodes.val.length) :
    EregsBelow arF stF := by
  unfold certcheck_mach.apply_gc at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  swap
  · ok_inj h; cases h.1
  obtain ⟨sv, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨o, ar3, st3⟩, hg, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    dsimp only at h
    exact absurd (congrArg Prod.fst (Result.ok_injective h)) Bool.false_ne_true
  | some c =>
  try dsimp only at h
  obtain ⟨st4, hn, h⟩ := (BeamcProofs.Ssa.bind_eq_ok (α := certcheck_mach.MState) _ _ _).mp h
  have hcl : st4.epoch_regs = st4.regs := by
    unfold certcheck_mach.new_epoch at hn
    peel_bind hn as i
    peel_bind hn as v with hv
    ok_inj hn
    rw [← hn]
    rw [BeamcProofs.CertCheck.BootRun.vec_clone_id (fun _ => rfl)] at hv
    exact (Result.ok_injective hv).symm
  intro e he
  split at h
  · split at h
    · peel_bind h as ⟨i1, ar4, st5⟩ with hrg
      peel_bind h as i2
      ok_inj h; obtain ⟨-, rfl, rfl⟩ := h
      have hs := (BeamcProofs.CertCheck.Rebuild.reg_get_holds hrg).1
      have he4 : e ∈ st4.epoch_regs.val := by
        rwa [hs.2.2.2.2.2.2.2.2.2.2.2.2.1] at he
      rw [hcl] at he4
      exact hbF e.1.val e.2.val (hs.2.1 e.1.val e.2.val ⟨e, he4, rfl, rfl⟩)
    · ok_inj h; obtain ⟨-, rfl, rfl⟩ := h; rw [hcl] at he; exact hbF e.1.val e.2.val ⟨e, he, rfl, rfl⟩
  · ok_inj h; obtain ⟨-, rfl, rfl⟩ := h; rw [hcl] at he; exact hbF e.1.val e.2.val ⟨e, he, rfl, rfl⟩

private theorem eregsEq_of_barrierGcStep (R : BeamcProofs.SsaSym.W.Reads)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {kind : opt_verify.seg.StepKind} {ws : Slice opt_verify.seg.Write}
    {o : Option (alloc.vec.Vec (U32 × U8 × U32))}
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (o, ar', st')) :
    st'.epoch_regs = st.epoch_regs ∧ ar.nodes.val <+: ar'.nodes.val := by
  unfold certcheck_mach.barrier_gc_step at h
  cases kind with
  | Barrier op _ args roots =>
    dsimp only at h
    peel_bind h as b
    split at h
    · peel_bind h as b1
      split at h
      · peel_bind h as saved
        exact eregsEq_of_gcBoundary R h
      · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e; exact ⟨rfl, List.prefix_refl _⟩
    · peel_bind h as b1
      split at h
      · peel_bind h as v
        have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e; exact ⟨rfl, List.prefix_refl _⟩
      · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e; exact ⟨rfl, List.prefix_refl _⟩
  | _ =>
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e; exact ⟨rfl, List.prefix_refl _⟩

private theorem eregsBelow_of_finishBarrier (R : BeamcProofs.SsaSym.W.Reads)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {s : opt_verify.seg.Segment}
    {st st' : certcheck_mach.MState} {step : Std.U32} {results terms : Slice Std.U32}
    {cur cur' : certcheck_mach.Cursor} {b : Bool}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (b, ar', st', cur'))
    (hb : EregsBelow ar st)
    (hb' : ∀ r x, BeamcProofs.RouteB.Checker.MachInv.RegHolds st' r x → x < ar'.nodes.val.length) :
    EregsBelow ar' st' := by
  unfold certcheck_mach.finish_barrier at h
  peel_bind h as i
  peel_bind h as stp
  peel_bind h as bw
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · peel_bind h as ⟨ws, k, ok1⟩
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · peel_bind h as ⟨o, ar1, st1⟩ with hg
        obtain ⟨her1, hpre1⟩ := eregsEq_of_barrierGcStep R hg
        rcases o with _ | c
        · have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, rfl, -⟩ := e
          exact eregsBelow_mono hpre1 her1 hb
        · change (Std.bind _ _) = _ at h
          peel_bind h as nc
          peel_bind h as st2n
          peel_bind h as st2
          peel_bind h as v
          peel_bind h as vt
          peel_bind h as ⟨ar2, st3⟩ with hl
          peel_bind h as v2 with hcl
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, rfl, -⟩ := e
          rw [BeamcProofs.CertCheck.BootRun.vec_clone_id (fun _ => by rfl)] at hcl
          have hv2 : v2 = st3.regs := (Result.ok_injective hcl).symm
          intro e he
          dsimp only at he
          rw [hv2] at he
          exact hb' e.1.val e.2.val ⟨e, he, rfl, rfl⟩
      · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl, -⟩ := e; exact hb
    · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl, -⟩ := e; exact hb
  · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, -⟩ := e; exact hb

private theorem eregsEq_of_startRun {f : BeamcCore.Opt.ssa.SsaFunction}
    {cert : BeamcCore.Opt.certfmt.Cert} {abi : certcheck_mach.path_check.Abi}
    {bifs : Slice (U32 × U32 × Usize)} {c : Nat} {ar0 ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {work work1 : U64} {st : certcheck_mach.MState} {env : alloc.vec.Vec U32}
    {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits}
    (h : BeamcProofs.CertCheck.CutWalk.StartRun f cert abi bifs c ar0 work work1 ar st env rd lits) :
    st.epoch_regs = st.regs := by
  obtain ⟨_, _, _, _, st2, _, _, _, _, _, v11, _, _, _, -, -, -, -, -, hcl, rfl, -, -, -, -, -, -⟩ := h
  rw [BeamcProofs.CertCheck.BootRun.vec_clone_id (fun _ => rfl) st2.regs] at hcl
  exact (Result.ok_injective hcl).symm

set_option maxHeartbeats 3000000 in
private theorem eregsBelow_of_iter (R : BeamcProofs.SsaSym.W.Reads) (s : opt_verify.seg.Segment)
    (choices : Slice U32) {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (hb : EregsBelow ar st)
    (hbelow : ar.overflow = false → BeamcProofs.CertCheck.SubstState.Below (ar, st))
    (hbelow' : ar'.overflow = false → BeamcProofs.CertCheck.SubstState.Below (ar', st'))
    (hno : ar'.overflow = false) :
    EregsBelow ar' st' := by
  have viaStep : ∀ {a : BeamcCore.Opt.ssa_sym.sym.Arena} {t : certcheck_mach.MState},
      BeamcProofs.CertCheck.Coh.Step (ar, st) (a, t) → a = ar' → t = st' →
      EregsBelow ar' st' := by
    intro a t hs ea et; subst ea et; exact eregsBelow_of_step hs hb
  by_cases hgc : ∃ k ro ke rm, stp.kind = .Gc k ro ke rm
  · obtain ⟨k, ro, ke, rm, hk⟩ := hgc
    exact eregsBelow_of_applyGc R
      (BeamcProofs.CertCheck.WalkGcStep.iter_applyGc s choices stp h hstp nobad hk)
      (hbelow' hno).2.1
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
  split at h
  · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
  obtain ⟨stp', hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est] at h
  split at h
  case h_1 hk =>
    split at h
    · split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨e1, e2, -, -, -⟩ := e
        exact viaStep (BeamcProofs.CertCheck.SubstState.substS R hs).1.1 e1 e2
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · rename_i hbt; subst hbt
          try simp only [h81, ↓reduceIte] at h
          have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, -, -⟩ := e
          have s1 := (BeamcProofs.CertCheck.SubstState.substS R hs).1
          have hpre := (BeamcProofs.CertCheck.Walk.applyWrites_grows R hw).1
          have hno1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.Walk.applyWrites_grows R hw) hno
          have hno0 : ar.overflow = false := BeamcProofs.CertCheck.WalkGcStep.no_back s1.1.1.2 hno1
          have hb1 : BeamcProofs.CertCheck.SubstState.Below (ar1, st1) :=
            (s1.2 (hbelow hno0) hno1).1
          exact eregsBelow_mono hpre (eregsEq_of_applyWrites R hb1 hno hw) (eregsBelow_of_step s1.1 hb)
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · rename_i hbt; subst hbt
        have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        have hno0 : ar.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.Walk.applyWrites_grows R hw) hno
        exact eregsBelow_mono (BeamcProofs.CertCheck.Walk.applyWrites_grows R hw).1 (eregsEq_of_applyWrites R (hbelow hno0) hno hw) hb
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
  case h_2 hk =>
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · rename_i hbt; subst hbt
      have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      have hno0 : ar.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.Walk.applyWrites_grows R hw) hno
      exact eregsBelow_mono (BeamcProofs.CertCheck.Walk.applyWrites_grows R hw).1 (eregsEq_of_applyWrites R (hbelow hno0) hno hw) hb
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
  case h_3 op imm args hk =>
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · obtain ⟨⟨a, ar0, st0⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨hb0, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      swap
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
      obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · obtain ⟨carry, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st3, hnk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st2, hne, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        have hregs3 : st3.regs = st1.regs := by
          unfold certcheck_mach.name_known at hnk
          obtain ⟨known, -, hnk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hnk
          unfold certcheck_mach.name_known_loop at hnk
          exact BeamcProofs.Opt.Escape.loop_success
            (fun (x : certcheck_mach.MState × Usize) => certcheck_mach.name_known_loop.body known x.1 x.2)
            (fun x => x.1.regs = st1.regs) (fun r => r.regs = st1.regs)
            (by
              rintro ⟨s1, j1⟩ ⟨s2, j2⟩ inv step
              dsimp only at inv ⊢
              unfold certcheck_mach.name_known_loop.body at step; dsimp only at step
              split at step
              · obtain ⟨⟨w, tg, sz⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨b0, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨v0, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨j3, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                have e' := Result.ok_injective step
                simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e'
                rw [← e'.1]; exact inv
              · simp at step)
            (by
              rintro ⟨s1, j1⟩ s2 inv step
              dsimp only at inv ⊢
              unfold certcheck_mach.name_known_loop.body at step; dsimp only at step
              split at step
              · obtain ⟨⟨w, tg, sz⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨b0, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨v0, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨j3, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                simp at step
              · have e' := Result.ok_injective step
                simp only [ControlFlow.done.injEq] at e'
                rw [← e']; exact inv)
            ({ st1 with flags := ssa_sym.sym.NONE }, 0#usize) st3 rfl hnk
        have hcl : st2.epoch_regs = st1.regs := by
          unfold certcheck_mach.new_epoch at hne
          peel_bind hne as i'
          peel_bind hne as v' with hv'
          ok_inj hne; rw [← hne]
          rw [BeamcProofs.CertCheck.BootRun.vec_clone_id (fun _ => by rfl)] at hv'
          exact (Result.ok_injective hv').symm.trans hregs3
        have hregs : st2.regs = st1.regs := by
          unfold certcheck_mach.new_epoch at hne
          peel_bind hne as i'
          peel_bind hne as v'
          ok_inj hne; rw [← hne]; exact hregs3
        intro e he
        rw [hcl, ← hregs] at he
        exact (hbelow' hno).2.1 e.1.val e.2.val ⟨e, he, rfl, rfl⟩
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, -, -, -⟩ := e
    exact viaStep (BeamcProofs.CertCheck.Walk.chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1 e1 e2
  case h_4 k ro ke rm hk =>
    exact (hgc ⟨k, ro, ke, rm, by first | exact hk | simpa using hk⟩).elim
  case h_5 cond th el hk =>
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
    obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
    obtain ⟨⟨ar2, st2⟩, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have fin : ar' = ar2 ∧ st' = st2 := by
      by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact ⟨e.1.symm, e.2.1.symm⟩
    obtain ⟨rfl, rfl⟩ := fin
    obtain ⟨e21, t, z, tm, crb, rfl, -⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hb2
    subst e21
    exact eregsBelow_of_step (BeamcProofs.CertCheck.SubstState.substS R hs).1.1 hb
  case h_6 hk =>
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · rename_i hbt; subst hbt
      have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      have hno0 : ar.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.Walk.applyWrites_grows R hw) hno
      exact eregsBelow_mono (BeamcProofs.CertCheck.Walk.applyWrites_grows R hw).1 (eregsEq_of_applyWrites R (hbelow hno0) hno hw) hb
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
  case h_7 hk =>
    obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
    obtain ⟨⟨o1, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (match o1 with | none => _ | some r => _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
    have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, -, -, -⟩ := e
    exact viaStep (BeamcProofs.CertCheck.Walk.chain_resolveEnd (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1 e1 e2

private theorem eregsBelow_of_tgtEvent (R : BeamcProofs.SsaSym.W.Reads)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {seg : opt_verify.seg.Segment}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (hb : EregsBelow ar st)
    (hb' : ∀ r x, BeamcProofs.RouteB.Checker.MachInv.RegHolds st2 r x → x < ar2.nodes.val.length) :
    EregsBelow ar2 st2 := by
  unfold certcheck_mach.path_check.tgt_event at h
  cases ev with
  | Barrier step op imm args =>
    simp only at h
    peel_bind h as i
    peel_bind h as ss
    peel_bind h as nres
    peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', v9t, v10g, v11a, vmv, vps, vsd, vals⟩
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨ar1, res⟩ with hl
    change (Std.bind _ _) = _ at h
    peel_bind h as prev
    change (Std.bind _ _) = _ at h
    peel_bind h as terms
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨b, ar3, st1, cur1⟩ with hf
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨hbN, h⟩ | ⟨-, h⟩
    · peel_bind h as st1' with hrec
      obtain ⟨cs_r, hcs_r⟩ := BeamcProofs.CertCheck.TgtBarrier.record_ctx_slots_eq hrec
      peel_bind h as L
      peel_bind h as v13
      peel_bind h
      peel_bind h as b1
      have heq : ar3 = ar2 ∧ st1' = st2 := by
        change (ite _ _ _) = _ at h
        rw [ite_eq_iff] at h
        rcases h with ⟨-, h⟩ | ⟨-, h⟩
        · peel_bind h as l1'
          peel_bind h as now
          peel_bind h as v12
          peel_bind h as v16
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          exact ⟨e.2.1, e.2.2.1⟩
        · peel_bind h as now
          peel_bind h as now1
          peel_bind h as v11
          peel_bind h as v16
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          exact ⟨e.2.1, e.2.2.1⟩
      rw [← heq.1, ← heq.2, hcs_r] at hb' ⊢
      have l1G := BeamcProofs.CertCheck.TgtBarrier.loop1_spec hl rfl
      have hg1 : BeamcProofs.CertCheck.AddSound.Grows ar ar1 := ⟨l1G.1, l1G.2.1⟩
      have hb1 : EregsBelow ar1 st := eregsBelow_mono hg1.1 rfl hb
      have hres : EregsBelow ar3 st1 := eregsBelow_of_finishBarrier R hf hb1 hb'
      exact hres
    · ok_inj h
      exact absurd h.1.1 (by simp [certcheck.CC_SYNC, opt_verify.VALID])
  | Branch step cond taken =>
    simp only at h; peel_bind h as l; peel_bind h as v
    ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h; exact hb
  | Fails step fails failed =>
    simp only at h; peel_bind h as l; peel_bind h as v
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> (ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h; exact hb)
  | Gc _ =>
    try simp only at h
    peel_bind h as ep; peel_bind h as L; peel_bind h as v1; peel_bind h as l
    peel_bind h as b; peel_bind h as v; peel_bind h as prev; peel_bind h as now; peel_bind h as v3
    ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h; exact hb
  | End _ e => simp only at h; ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h; exact hb
  | Bad x => simp only at h; ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h; exact hb

private theorem eregsBelow_of_walkRun (R : BeamcProofs.SsaSym.W.Reads)
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : BeamcProofs.CertCheck.CutWalk.SmfState}
    {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    {q : BeamcProofs.CertCheck.CutWalk.SmfState}
    (h : BeamcProofs.CertCheck.CutWalk.WalkRun s choices cfg x0 ps0 q0 n y ps q)
    (hb0 : EregsBelow x0.1 x0.2.1)
    (hbelow : ∀ m z psz qz, BeamcProofs.CertCheck.CutWalk.WalkRun s choices cfg x0 ps0 q0 m z psz qz →
      BeamcProofs.CertCheck.Walk.Grow (z.1, z.2.1) (y.1, y.2.1) →
      (z.2.2.2.2 = true ∨ ∀ k, z.2.2.2.1 = .Bad k → k = opt_verify.VALID) →
      z.1.overflow = false → BeamcProofs.CertCheck.SubstState.Below (z.1, z.2.1))
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID)
    (hno : y.1.overflow = false) :
    EregsBelow y.1 y.2.1 := by
  induction h with
  | refl => exact hb0
  | @iter n y z ps qz hw hi ih =>
    have hgi : BeamcProofs.CertCheck.Walk.Grow (y.1, y.2.1) (z.1, z.2.1) := by
      rcases y with ⟨ar, st, cur, ev, run⟩
      rcases z with ⟨ar', st', cur', ev', run'⟩
      have hr : run = true := BeamcProofs.RouteB.Checker.Walk.iter_running hi
      subst hr
      unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
      rcases hs : s.steps.val[cur.step.val]? with _ | stp
      · obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.iter_nostep hi hs
        exact ⟨List.prefix_refl _, id⟩
      · exact BeamcProofs.CertCheck.Walk.iter_grows_v R s choices stp hi hs
          (fun hf k hk => by
            subst hk
            rcases hy with hy | hy
            · simp only at hy; rw [hy] at hf; cases hf
            · exact (BeamcProofs.CertCheck.CutEndLabel.body_bad hi hf (hy k rfl)).elim)
          (fun roots kept room en arF stF h => CutStepGlue.gcGrows.1 _ _ _ _ roots kept room en h)
    have hno_y : y.1.overflow = false :=
      BeamcProofs.CertCheck.LiveWalk.ovf_of_grows hgi hno
    have g0 := ih (fun m w psw qw hwm hgw hw' hnw => hbelow m w psw qw hwm (BeamcProofs.CertCheck.Walk.grow_trans hgw hgi) hw' hnw)
      (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running hi)) hno_y
    rcases y with ⟨ar, st, cur, ev, run⟩
    rcases z with ⟨ar', st', cur', ev', run'⟩
    have hr : run = true := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    subst hr
    unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
    rcases hs : s.steps.val[cur.step.val]? with _ | stp
    · obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.iter_nostep hi hs
      exact g0
    · refine eregsBelow_of_iter R s choices stp hi hs ?_ g0
        (fun h => hbelow _ _ _ _ hw hgi (.inl rfl) h)
        (fun _ => (hbelow _ _ _ _ (.iter hw hi) ⟨List.prefix_refl _, id⟩ hy hno)) hno
      intro hf k hk; subst hk
      rcases hy with hy | hy
      · simp only at hy; rw [hy] at hf; cases hf
      · exact BeamcProofs.CertCheck.CutEndLabel.body_bad hi hf (hy k rfl)
  | @event n ar st cur ev ps qz ar2 st2 st3 ps1 cur2 q2 hw ht hsmf ih =>
    have hbd : ∀ k, ev = .Bad k → k = opt_verify.VALID := by
      intro k hk; subst hk
      unfold certcheck_mach.path_check.tgt_event at ht; simp only at ht
      ok_inj ht; first | exact ht.1.1 | exact ht.1
    have hge : BeamcProofs.CertCheck.Walk.Grow (ar, st) (ar2, st2) :=
      BeamcProofs.CertCheck.CutWalk.tgt_event_grow (BeamcProofs.CertCheck.CutWalk.barGrows CutStepGlue.gcGrows) ht
    have hno_y : ar.overflow = false :=
      BeamcProofs.CertCheck.LiveWalk.ovf_of_grows hge hno
    have g0 := ih (fun m w psw qw hwm hgw hw' hnw => hbelow m w psw qw hwm (BeamcProofs.CertCheck.Walk.grow_trans hgw hge) hw' hnw)
      (.inr hbd) hno_y
    have hsmf_copy := hsmf
    obtain ⟨_, _, _, _, hmay⟩ := hsmf
    have hfm := BeamcProofs.CertCheck.SrcMustFacts.maybe_advance_smf_frame hmay
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hfm
    have hst2_eb := eregsBelow_of_tgtEvent R ht g0
      (fun r x h => (hbelow _ _ _ _ (.event hw ht hsmf_copy) ⟨List.prefix_refl _, id⟩ (.inl rfl) hno).2.1 r x (by
        unfold BeamcProofs.RouteB.Checker.MachInv.RegHolds at h ⊢; rwa [hfm]))
    intro e he; rw [hfm] at he; exact hst2_eb e he

private theorem check_segment_avoid {arC : BeamcCore.Opt.ssa_sym.sym.Arena}
    (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena arC)) {s : opt_verify.seg.Segment}
    (chk : opt_verify.seg.check_segment arC s = ok true) {x : Nat}
    (hge : arC.nodes.val.length ≤ x) (hnn : x ≠ ssa_sym.sym.NONE.val) :
    ∀ (j : Nat) (stp : opt_verify.seg.SymStep), s.steps.val[j]? = some stp →
      stp.fails.val ≠ x ∧
      (∀ k (hk : k < stp.writes.val.length),
        stp.writes.val[k].val.val ≠ x ∧ ∀ an wd, stp.writes.val[k].loc = .Mem an wd → an.val ≠ x) ∧
      (match stp.kind with
        | .Branch cond _ _ => cond.val ≠ x
        | .Barrier _ _ args _ => ∀ u ∈ args.val, u.val ≠ x
        | .Gc _ roots _ _ => ∀ a wd, opt_verify.seg.Loc.Mem a wd ∈ roots.val → a.val ≠ x
        | _ => True) ∧
      (∀ op imm args (roots : alloc.vec.Vec opt_verify.seg.Loc),
        stp.kind = .Barrier op imm args roots →
        ∀ (a : U32) wd, opt_verify.seg.Loc.Mem a wd ∈ roots.val → a.val ≠ x) := by
  intro j stp hs
  have hst := (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps chk j stp hs).2
  have hg := BeamcProofs.CertCheck.SegCheckSound.step_tree_good wf hst
  have hfails : stp.fails.val ≠ x := by
    unfold opt_verify.seg.step_tree_ok at hst
    obtain ⟨ok1, hok1, hst⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst
    obtain ⟨ok2, hok2, hst⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst
    have hok1T : ok1 = true := by
      by_contra hn
      have : ok1 = false := by simpa using hn
      subst this
      unfold opt_verify.seg.step_tree_ok_loop at hok2
      have hlp : ok2 = false := BeamcProofs.Opt.Escape.loop_success _ (fun y => y.1 = false) (fun y => y = false)
        (by
          rintro ⟨g, idx⟩ y' hg' hb
          subst hg'
          unfold opt_verify.seg.step_tree_ok_loop.body at hb
          dsimp only at hb
          by_cases hi : idx < alloc.vec.Vec.len stp.writes
          · rw [if_pos hi, if_neg (by decide)] at hb
            cases Result.ok_injective hb
          · rw [if_neg hi] at hb
            cases Result.ok_injective hb)
        (by
          rintro ⟨g, idx⟩ y' hg' hb
          subst hg'
          unfold opt_verify.seg.step_tree_ok_loop.body at hb
          dsimp only at hb
          by_cases hi : idx < alloc.vec.Vec.len stp.writes
          · rw [if_pos hi, if_neg (by decide)] at hb
            have e := Result.ok_injective hb; simp only [ControlFlow.done.injEq] at e; exact e.symm
          · rw [if_neg hi] at hb
            have e := Result.ok_injective hb; simp only [ControlFlow.done.injEq] at e; exact e.symm)
        (false, 0#usize) ok2 rfl hok2
      subst hlp; cases Result.ok_injective hst
    subst hok1T
    exact mach_tree_ok_ne_of_ge wf hok1 hge hnn
  have hws : ∀ k (hk : k < stp.writes.val.length),
      stp.writes.val[k].val.val ≠ x ∧ ∀ an wd, stp.writes.val[k].loc = .Mem an wd → an.val ≠ x := by
    intro k hk
    have hgk := hg k stp.writes.val[k] (List.getElem?_eq_getElem hk)
    refine ⟨?_, fun an wd hl => ?_⟩
    · by_cases hn : stp.writes.val[k].val = opt_verify.seg.NONE
      · rw [hn, BeamcProofs.CertCheck.SegCheckSound.seg_none_eq]; exact hnn.symm
      · rcases (hgk.1 hn).1 with hmt | ⟨-, htc⟩
        · have hlt : stp.writes.val[k].val.val < arC.nodes.val.length := by
            cases hmt with
            | mk hnd _ _ _ _ =>
              have h := (List.getElem?_eq_some_iff.mp hnd).1
              simpa [wArena, List.length_map] using h
          omega
        · obtain ⟨_, _, _, _, hnd, -⟩ := htc
          have hlt : stp.writes.val[k].val.val < arC.nodes.val.length := by
            have h := (List.getElem?_eq_some_iff.mp hnd).1
            simpa [wArena, List.length_map] using h
          omega
    · have hmt := (hgk.2 an wd hl).2.1
      have hlt : an.val < arC.nodes.val.length := by
        cases hmt with
        | mk hnd _ _ _ _ =>
          have h := (List.getElem?_eq_some_iff.mp hnd).1
          simpa [wArena, List.length_map] using h
      omega
  have hbar_ro : ∀ op imm args (roots : alloc.vec.Vec opt_verify.seg.Loc),
      stp.kind = .Barrier op imm args roots →
      ∀ (a : U32) wd, opt_verify.seg.Loc.Mem a wd ∈ roots.val → a.val ≠ x := by
    intro op imm args roots hk a wd hm
    have hro := BeamcProofs.CertCheck.GcTgtWalk.rootsOk_loc
      (BeamcProofs.CertCheck.GcTgtWalk.step_tree_roots hst hk) (.Mem a wd)
      (by simpa [BeamcProofs.Ssa.deref_val] using hm)
    exact loc_tree_ok_mem_ne_of_ge wf hro hge hnn
  have hkind : match stp.kind with
      | .Branch cond _ _ => cond.val ≠ x
      | .Barrier _ _ args _ => ∀ u ∈ args.val, u.val ≠ x
      | .Gc _ roots _ _ => ∀ a wd, opt_verify.seg.Loc.Mem a wd ∈ roots.val → a.val ≠ x
      | _ => True := by
    cases hk : stp.kind with
    | Branch cond _ _ =>
      have hst2 := (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps chk j stp hs).2
      unfold opt_verify.seg.step_tree_ok at hst2
      obtain ⟨ok1, -, hst2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst2
      obtain ⟨ok2, -, hst2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst2
      by_cases h2 : ok2 = true
      · rw [if_pos h2, hk] at hst2
        exact mach_tree_ok_ne_of_ge wf hst2 hge hnn
      · rw [if_neg h2] at hst2; exact absurd (Result.ok_injective hst2) h2
    | Barrier op imm args roots =>
      have hst2 := (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps chk j stp hs).2
      unfold opt_verify.seg.step_tree_ok at hst2
      obtain ⟨ok1, -, hst2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst2
      obtain ⟨ok2, -, hst2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst2
      by_cases h2 : ok2 = true
      · rw [if_pos h2, hk] at hst2
        obtain ⟨b1, hb1, hst2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst2
        cases b1 with
        | true => exact fun u hu => all_trees_ne_of_ge wf hb1 hge hnn u (by simpa [BeamcProofs.Ssa.deref_val] using hu)
        | false => simp at hst2
      · rw [if_neg h2] at hst2; exact absurd (Result.ok_injective hst2) h2
    | Gc sp roots ke rm =>
      intro a wd hm
      have hro := BeamcProofs.CertCheck.GcTgtWalk.rootsOk_loc
        (BeamcProofs.CertCheck.GcTgtWalk.gcRoots_ok chk hs hk) (.Mem a wd)
        (by simpa [BeamcProofs.Ssa.deref_val] using hm)
      exact loc_tree_ok_mem_ne_of_ge wf hro hge hnn
    | _ => trivial
  exact ⟨hfails, hws, hkind, hbar_ro⟩

private theorem base_off_kid_or_eq {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {x b : U32} {k : I64}
    (h : certcheck_mach.base_off ar x = ok (b, k)) :
    x = b ∨ ∃ nd, (wArena ar)[x.val]? = some nd ∧ b ∈ BeamcProofs.CertCheck.EvalStable.kidsW nd := by
  unfold certcheck_mach.base_off at h
  obtain ⟨nd, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hraw : ar.nodes.val[x.val]? = some nd := by
    unfold ssa_sym.sym.Arena.get at hnd
    simp only [lift, bind_ok] at hnd
    obtain ⟨hlt, e⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hnd
    have hxv : (UScalar.cast .Usize x).val = x.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    rw [← hxv, List.getElem?_eq_getElem hlt, e]
  cases nd with
  | Add a c =>
    dsimp only at h
    obtain ⟨nc, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases nc with
    | Imm cc =>
      dsimp only at h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
      have hwa : (wArena ar)[x.val]? = some (.Add a c) := by
        simp [wArena, List.getElem?_map, hraw, BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
          BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, BeamcProofs.SsaSym.W.ofExtracted]
      exact .inr ⟨.Add a c, hwa, by simp [BeamcProofs.CertCheck.EvalStable.kidsW]⟩
    | _ =>
      dsimp only at h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .inl rfl
  | Sub a c =>
    dsimp only at h
    obtain ⟨nc, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases nc with
    | Imm cc =>
      dsimp only at h
      obtain ⟨i, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨i1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
      have hwa : (wArena ar)[x.val]? = some (.Sub a c) := by
        simp [wArena, List.getElem?_map, hraw, BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
          BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, BeamcProofs.SsaSym.W.ofExtracted]
      exact .inr ⟨.Sub a c, hwa, by simp [BeamcProofs.CertCheck.EvalStable.kidsW]⟩
    | _ =>
      dsimp only at h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .inl rfl
  | _ =>
    dsimp only at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl rfl

private theorem iter_fails_event (R : Reads) {s : opt_verify.seg.Segment} {choices : Slice U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {step p : U32} {failed : Bool}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', .Fails step p failed, false))) :
    ∃ stp ar1 st1, s.steps.val[cur.step.val]? = some stp ∧
      certcheck_mach.subst ar st stp.fails = ok (p, ar1, st1) ∧
      BeamcProofs.CertCheck.AddSound.Grows ar1 ar' := by
  have no_ev : ∀ {β} {r : Bool} {e : certcheck_mach.Ev}
      {a : BeamcCore.Opt.ssa_sym.sym.Arena} {s' : certcheck_mach.MState} {c' : certcheck_mach.Cursor},
      (r = true ∨ ∀ s0 p0 f0, e ≠ .Fails s0 p0 f0) →
      (ok (ControlFlow.cont (a, s', c', e, r)) :
        Result (ControlFlow (BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState ×
          certcheck_mach.Cursor × certcheck_mach.Ev × Bool) β)) ≠
        ok (ControlFlow.cont (ar', st', cur', .Fails step p failed, false)) := by
    intro β r e a s' c' hne heq
    have e1 := Result.ok_injective heq
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e1
    rcases hne with hr | hne
    · rw [hr] at e1; cases e1.2.2.2.2
    · exact hne _ _ _ e1.2.2.2.1
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
  split at h
  · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
  obtain ⟨stp, hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, estp⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hstp : s.steps.val[cur.step.val]? = some stp := by
    rw [← hcv, List.getElem?_eq_getElem hlt, ← estp]
  split at h
  · split at h
    · split at h
      · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p1, ar1, st1⟩, hsub, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p1 = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        have e1 := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e1
        have hp : p1 = p := by
          have := e1.2.2.2.1; simp only [certcheck_mach.Ev.Fails.injEq] at this; exact this.2.1
        subst hp
        have ha : ar' = ar1 := e1.1.symm
        subst ha
        exact ⟨stp, ar', st1, hstp, hsub, BeamcProofs.CertCheck.AddSound.grows_refl _⟩
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hwr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = _ at h
        split at h
        · have e1 := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e1
          have hp : p1 = p := by
            have := e1.2.2.2.1; simp only [certcheck_mach.Ev.Fails.injEq] at this; exact this.2.1
          subst hp
          have ha : ar' = ar2 := e1.1.symm
          subst ha
          exact ⟨stp, ar1, st1, hstp, hsub, BeamcProofs.CertCheck.Walk.applyWrites_grows R hwr⟩
        · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
    · obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = _ at h
      split at h
      · exact absurd h (no_ev (.inl rfl))
      · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
  · obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = _ at h
    split at h
    · exact absurd h (no_ev (.inl rfl))
    · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
  · rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · obtain ⟨⟨a, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
      · obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨⟨b3, ar2, st2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if b3 = true then _ else _) = _ at h
          split at h
          · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            exact absurd h (no_ev (.inr (by intro _ _ _ hh; cases hh)))
          · exact absurd h (no_ev (.inr (by intro _ _ _ hh; cases hh)))
        · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
    · obtain ⟨⟨a, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
      · obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
        · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
  · obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = _ at h
    split at h
    · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
    · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
  · split at h
    · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
    · obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
      · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨⟨c1, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if c1 = ssa_sym.sym.NONE then _ else _) = _ at h
        split at h
        · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
        · obtain ⟨⟨ar2, st2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          split at h
          · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
          · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
  · obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = _ at h
    split at h
    · exact absurd h (no_ev (.inl rfl))
    · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
  · obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases o with
    | none => exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
    | some e =>
      obtain ⟨⟨o1, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases o1 with
      | none => exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
      | some r =>
        obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = _ at h
        split at h
        · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))
        · exact absurd h (no_ev (.inr (by intro _ _ _; intro hh; cases hh)))

private theorem walkRun_lits_ne (R : Reads) (gcG : BeamcProofs.CertCheck.CutWalk.GcGrows) {x : Nat} {kf : U32}
    {s : opt_verify.seg.Segment} {choices : Slice U32}
    {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : BeamcProofs.CertCheck.CutWalk.SmfState}
    {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    {q : BeamcProofs.CertCheck.CutWalk.SmfState}
    (w : BeamcProofs.CertCheck.CutWalk.WalkRun s choices cfg x0 ps0 q0 n y ps q)
    (hl0 : ∀ p ∈ ps0.lits.v.val, p.1.val ≠ x)
    (hev0 : x0.2.2.2.2 = true ∨ match x0.2.2.2.1 with | .Branch _ c _ => c.val ≠ x | .Fails _ c _ => c.val ≠ x | _ => True)
    (hy : y.2.2.2.2 = true ∨ ((∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) ∧ ∀ stp e, y.2.2.2.1 ≠ .End stp e))
    (ho : y.1.overflow = false)
    (hfr0 : x0.1.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (nk0 : BeamcProofs.CertCheck.PendFresh.NoKid x x0.1)
    (nst0 : ¬ BeamcProofs.CertCheck.LiveWalk.StateNodeF x0.2.1 x)
    (hba : ∀ m z psz qz, BeamcProofs.CertCheck.CutWalk.WalkRun s choices cfg x0 ps0 q0 m z psz qz →
      BeamcProofs.CertCheck.Walk.Grow (z.1, z.2.1) (y.1, y.2.1) →
      z.2.2.2.2 = true → z.1.overflow = false →
      BeamcProofs.CertCheck.SubstState.Below (z.1, z.2.1))
    (hsrt : ∀ m z psz qz, BeamcProofs.CertCheck.CutWalk.WalkRun s choices cfg x0 ps0 q0 m z psz qz →
      BeamcProofs.CertCheck.Walk.Grow (z.1, z.2.1) (y.1, y.2.1) →
      (z.2.2.2.2 = true ∨ ∀ k, z.2.2.2.1 = .Bad k → k = opt_verify.VALID) →
      z.1.overflow = false → BeamcProofs.CertCheck.RegFile.Sorted z.2.1.regs.val)
    (hcsr : ∀ m z psz qz, BeamcProofs.CertCheck.CutWalk.WalkRun s choices cfg x0 ps0 q0 m z psz qz →
      (z.2.2.2.2 = true ∨ ∀ k, z.2.2.2.1 = .Bad k → k = opt_verify.VALID) →
      ∀ q ∈ z.2.1.csr_homes.val, q.2.val ≠ x)
    (hMv : ∀ m z psz qz, BeamcProofs.CertCheck.CutWalk.WalkRun s choices cfg x0 ps0 q0 m z psz qz →
      (z.2.2.2.2 = true ∨ ∀ k, z.2.2.2.1 = .Bad k → k = opt_verify.VALID) →
      ∀ mv ∈ z.2.1.moved.val, mv.1.val ≤ z.2.1.epoch.val)
    (hseg : ∀ (j : Nat) (stp : opt_verify.seg.SymStep), s.steps.val[j]? = some stp →
      stp.fails.val ≠ x ∧
      (∀ k (hk : k < stp.writes.val.length),
        stp.writes.val[k].val.val ≠ x ∧ ∀ an wd, stp.writes.val[k].loc = .Mem an wd → an.val ≠ x) ∧
      (match stp.kind with
        | .Branch cond _ _ => cond.val ≠ x
        | .Barrier _ _ args _ => ∀ u ∈ args.val, u.val ≠ x
        | .Gc _ roots _ _ => ∀ a wd, opt_verify.seg.Loc.Mem a wd ∈ roots.val → a.val ≠ x
        | _ => True) ∧
      (∀ op imm args (roots : alloc.vec.Vec opt_verify.seg.Loc),
        stp.kind = .Barrier op imm args roots →
        ∀ (a : U32) wd, opt_verify.seg.Loc.Mem a wd ∈ roots.val → a.val ≠ x))
    (hbr : ∀ m ar st cur step op imm args psz qz ar2 st2 ps1 cur2,
      BeamcProofs.CertCheck.CutWalk.WalkRun s choices cfg x0 ps0 q0 m
        (ar, st, cur, .Barrier step op imm args, false) psz qz →
      certcheck_mach.path_check.tgt_event ar s st psz cur (.Barrier step op imm args) =
        ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2) →
      (∀ b ∈ ps1.bars.val, b ∈ ps.bars.val) →
      ∀ e ∈ psz.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, t.val ≠ x) :
    (∀ p ∈ ps.lits.v.val, p.1.val ≠ x) ∧
    (y.2.2.2.2 = true ∨ match y.2.2.2.1 with | .Branch _ c _ => c.val ≠ x | .Fails _ c _ => c.val ≠ x | _ => True) := by
  induction w with
  | refl => exact ⟨hl0, hev0⟩
  | @iter m y0 z psz qz hw hi ih =>
    have hrun0 : y0.2.2.2.2 = true := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    have hgz : BeamcProofs.CertCheck.Walk.Grow (y0.1, y0.2.1) (z.1, z.2.1) := by
      rcases y0 with ⟨ar, st, cur, ev, run⟩
      rcases z with ⟨ar', st', cur', ev', run'⟩
      simp only at hrun0
      subst hrun0
      unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
      rcases hs : s.steps.val[cur.step.val]? with _ | stp
      · obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.iter_nostep hi hs
        exact ⟨List.prefix_refl _, id⟩
      · exact BeamcProofs.CertCheck.Walk.iter_grows_v R s choices stp hi hs
          (fun hf k hk => by
            rcases hy with hy | ⟨hy, -⟩
            · simp only at hy; rw [hy] at hf; cases hf
            · exact hy k hk)
          (fun roots kept room en arF stF hg => gcG.1 _ _ _ _ roots kept room en hg)
    have ho0 : y0.1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows hgz ho
    obtain ⟨hl_y0, -⟩ := ih (.inl hrun0) ho0
      (fun m' z' psz' qz' hw' hgr' => hba m' z' psz' qz' hw' (BeamcProofs.CertCheck.Walk.grow_trans hgr' hgz))
      (fun m' z' psz' qz' hw' hgr' => hsrt m' z' psz' qz' hw' (BeamcProofs.CertCheck.Walk.grow_trans hgr' hgz))
      hbr
    refine ⟨hl_y0, ?_⟩
    obtain ⟨nky, nsty⟩ := BeamcProofs.CertCheck.PendFresh.walkRun_noKid R gcG hw (.inl hrun0) ho0
      hfr0 hnn nk0 nst0
      (fun m' z' psz' qz' hw' hgr' => hba m' z' psz' qz' hw' (BeamcProofs.CertCheck.Walk.grow_trans hgr' hgz))
      (fun m' z' psz' qz' hw' hgr' => hsrt m' z' psz' qz' hw' (BeamcProofs.CertCheck.Walk.grow_trans hgr' hgz))
      hcsr
      hMv
      hseg
      hbr
    have g0 : BeamcProofs.CertCheck.Walk.Grow (x0.1, x0.2.1) (y0.1, y0.2.1) :=
      BeamcProofs.CertCheck.CutWalk.walkRun_grow R gcG (BeamcProofs.CertCheck.CutWalk.barGrows gcG) hw (.inl hrun0)
    have hfr_y : y0.1.nodes.val[x]? = some (.Fresh kf) :=
      BeamcProofs.CertCheck.AddSound.prefix_getElem? g0.1 hfr0
    rcases y0 with ⟨ar, st, cur, ev, run⟩
    rcases z with ⟨ar', st', cur', ev', run'⟩
    simp only at hrun0
    subst hrun0
    cases ev' with
    | Branch step' c' taken' =>
      cases run' with
      | true => exact .inl rfl
      | false =>
        right
        unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
        obtain ⟨stp, cond, th, el, ch, ar1, st1, hstp, hkind, -, hsub, -, hbf, -, -⟩ :=
          BeamcProofs.CertCheck.CutWalk.iter_branch_event hi
        have hcond : cond.val ≠ x := by have := (hseg cur.step.val stp hstp).2.2.1; rw [hkind] at this; exact this
        have ⟨hgs, hsnk⟩ := BeamcProofs.CertCheck.PendFresh.subst_noKid R hfr_y hnn nky nsty hcond hsub
        obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hbf
        exact (hsnk ho).2.2
    | Fails step' p' failed' =>
      cases run' with
      | true => exact .inl rfl
      | false =>
        right
        unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
        obtain ⟨stp, ar1, st1, hstp, hsub, hg1⟩ := iter_fails_event R hi
        have hfl : stp.fails.val ≠ x := (hseg cur.step.val stp hstp).1
        have ⟨_, hsnk⟩ := BeamcProofs.CertCheck.PendFresh.subst_noKid R hfr_y hnn nky nsty hfl hsub
        exact (hsnk (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows hg1 ho)).2.2
    | _ => exact .inr trivial
  | @event m ar st cur ev psz qz ar2 st2 st3 ps1 cur2 q2 hw ht _hsmf ih =>
    have hb : ∀ k, ev = .Bad k → k = opt_verify.VALID := by
      intro k hk; subst hk
      unfold certcheck_mach.path_check.tgt_event at ht
      simp only at ht
      have e := Result.ok_injective ht
      simp only [Prod.mk.injEq] at e
      exact e.1.1
    have hne_end : ∀ stp e, ev ≠ .End stp e := by
      intro stp e hk; subst hk
      unfold certcheck_mach.path_check.tgt_event at ht
      simp only at ht
      have e := Result.ok_injective ht
      simp only [Prod.mk.injEq] at e
      cases e.1.2
    have hge : BeamcProofs.CertCheck.Walk.Grow (ar, st) (ar2, st2) :=
      BeamcProofs.CertCheck.CutWalk.tgt_event_grow (BeamcProofs.CertCheck.CutWalk.barGrows gcG) ht
    have ho0 : ar.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows hge ho
    obtain ⟨hl_y, hev_y⟩ := ih (.inr ⟨hb, hne_end⟩) ho0
      (fun m' z' psz' qz' hw' hgr' => hba m' z' psz' qz' hw' (BeamcProofs.CertCheck.Walk.grow_trans hgr' hge))
      (fun m' z' psz' qz' hw' hgr' => hsrt m' z' psz' qz' hw' (BeamcProofs.CertCheck.Walk.grow_trans hgr' hge))
      (fun m' ar' st' cur' step' op' imm' args' psz' qz' ar2' st2' ps1' cur2' hw' ht' hbu' =>
        hbr m' ar' st' cur' step' op' imm' args' psz' qz' ar2' st2' ps1' cur2' hw' ht'
          (fun b hb' => BeamcProofs.CertCheck.RetWord.tgtEvent_barsUp ht b (hbu' b hb')))
    refine ⟨?_, .inr trivial⟩
    have hrec := BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R ht
    intro p hp
    cases hrec with
    | same _ _ _ hps => rw [hps] at hp; exact hl_y p hp
    | lit stp l pol hng hnb _ _ hlits _ _ _ =>
      rw [hlits] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hl_y p hp
      · simp only [List.mem_singleton] at hp; subst hp
        cases ev with
        | Branch step' c' taken' =>
          have hlit_eq : l = c' := by
            unfold certcheck_mach.path_check.tgt_event at ht
            simp only at ht
            obtain ⟨l', hl', ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
            obtain ⟨_, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
            have e := Result.ok_injective ht
            simp only [Prod.mk.injEq] at e
            unfold certcheck_word.Lits.push at hl'
            obtain ⟨v1, hv1, hl'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl'
            obtain rfl := Result.ok_injective hl'
            have hpush := BeamcProofs.Ssa.push_ok _ _ _ hv1
            rw [← e.2.2.2.1, hpush] at hlits
            have := List.append_inj_right hlits (by simp)
            simp only [List.cons.injEq, Prod.mk.injEq] at this
            exact this.1.1.symm
          rw [hlit_eq]; exact hev_y.resolve_left (by simp)
        | Fails step' c' failed' =>
          have hlit_eq : l = c' := by
            unfold certcheck_mach.path_check.tgt_event at ht
            simp only at ht
            obtain ⟨l', hl', ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
            obtain ⟨_, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
            rw [ite_eq_iff] at ht
            rcases ht with ⟨-, ht⟩ | ⟨-, ht⟩
            · have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e
              exact absurd e.1.1 (by simp [certcheck.CC_END, opt_verify.VALID])
            · have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e
              unfold certcheck_word.Lits.push at hl'
              obtain ⟨v1, hv1, hl'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl'
              obtain rfl := Result.ok_injective hl'
              have hpush := BeamcProofs.Ssa.push_ok _ _ _ hv1
              rw [← e.2.2.2.1, hpush] at hlits
              have := List.append_inj_right hlits (by simp)
              simp only [List.cons.injEq, Prod.mk.injEq] at this
              exact this.1.1.symm
          rw [hlit_eq]; exact hev_y.resolve_left (by simp)
        | Gc _ => exact absurd rfl (hng _)
        | Barrier _ _ _ _ => exact absurd rfl (hnb _ _ _ _)
        | _ =>
          unfold certcheck_mach.path_check.tgt_event at ht
          simp only at ht
          try (have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e; rw [← e.2.2.2.1] at hlits; have := congrArg List.length hlits; simp at this)
          try (obtain ⟨_, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht; have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e; rw [← e.2.2.2.1] at hlits; have := congrArg List.length hlits; simp at this)
    | gc _ _ _ _ _ _ _ _ _ hsub _ => exact hl_y p (hsub p hp)
    | barrier _ _ _ _ _ _ _ _ _ hsub _ _ => exact hl_y p (hsub p hp)

private theorem paired_results_fst_nodup
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {readable : Slice Bool} {br : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px readable = ok (some br, ar'))
    (hnd : (px.pairs.val.map Prod.fst).Nodup) :
    (br.val.map Prod.fst).Nodup := by
  unfold certcheck_mach.path_check.paired_results at h
  obtain ⟨seen0, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar1, out1, ok1⟩, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (if ok1 = true then _ else _) = _ at h
  split at h
  · have e1 := Result.ok_injective h
    simp only [Prod.mk.injEq, Option.some.injEq] at e1
    have hout : out1 = br := e1.1
    subst hout
    unfold certcheck_mach.path_check.paired_results_loop at hl
    have inv : (out1.val.map Prod.fst).Nodup ∧
        ∀ e ∈ out1.val, ∃ k, k < px.pairs.val.length ∧ ∃ ss, px.pairs.val[k]? = some (e.1, ss) := by
      refine BeamcProofs.Opt.Escape.loop_success _
        (fun s => (s.2.1.val.map Prod.fst).Nodup ∧
          ∀ e ∈ s.2.1.val, ∃ k, k < s.2.2.2.2.val ∧ ∃ ss, px.pairs.val[k]? = some (e.1, ss))
        (fun s => (s.2.1.val.map Prod.fst).Nodup ∧
          ∀ e ∈ s.2.1.val, ∃ k, k < px.pairs.val.length ∧ ∃ ss, px.pairs.val[k]? = some (e.1, ss))
        ?_ ?_ _ _ ⟨by simp [alloc.vec.Vec.new], fun e he => by simp [alloc.vec.Vec.new] at he⟩ hl
      · rintro ⟨a, ou, sn, k1, i⟩ x' ⟨hno, hpre⟩ step
        unfold certcheck_mach.path_check.paired_results_loop.body at step
        dsimp only at step
        rw [ite_eq_iff] at step
        rcases step with ⟨hlt_i, step⟩ | ⟨_, step⟩
        · rw [ite_eq_iff] at step
          rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · obtain ⟨⟨ts, ss'⟩, hq, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨hlt, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hq
            obtain ⟨⟨r, a1, sn1⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨⟨a2, ou1, ok2, sn2⟩, hm, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨i2, hi2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            have e2 := Result.ok_injective step
            simp only [ControlFlow.cont.injEq] at e2
            subst e2
            have hi2_val : i2.val = i.val + 1 := by
              have := UScalar.add_equiv i 1#usize
              rw [hi2] at this; simp at this; exact this.2.1
            rcases r with o | _
            · obtain ⟨v, hpush, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
              have e3 := Result.ok_injective hm
              simp only [Prod.mk.injEq] at e3
              obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
              rcases o with _ | vs
              · have hv := Result.ok_injective hpush; subst hv
                exact ⟨hno, fun e he => by
                  obtain ⟨k, hk, ss0, hpk⟩ := hpre e he
                  exact ⟨k, by dsimp only; rw [hi2_val]; exact Nat.lt_succ_of_lt hk, ss0, hpk⟩⟩
              · rw [BeamcProofs.Ssa.push_ok _ _ _ hpush]
                refine ⟨?_, ?_⟩
                · rw [List.map_append, List.map_singleton, List.nodup_append]
                  refine ⟨hno, List.nodup_singleton _, fun a ha b hb => ?_⟩
                  simp only [List.mem_singleton] at hb
                  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp ha
                  obtain ⟨k, hk, ss0, hpk⟩ := hpre e0 he0
                  intro heq_ts
                  have hpw := List.pairwise_iff_getElem.mp hnd
                  have hklt : k < px.pairs.val.length := (List.getElem?_eq_some_iff.mp hpk).1
                  have hkl : k < (px.pairs.val.map Prod.fst).length := by simp; exact hklt
                  have hil : i.val < (px.pairs.val.map Prod.fst).length := by simp; exact hlt
                  have hne := hpw k i.val hkl hil hk
                  simp only [List.getElem_map] at hne
                  have hk_eq : (px.pairs.val[k]'hklt).1 = e0.1 := by
                    have := (List.getElem?_eq_some_iff.mp hpk).2
                    exact congrArg Prod.fst this
                  have hi_eq : (px.pairs.val[i.val]'hlt).1 = ts := congrArg Prod.fst eq.symm
                  exact hne (hk_eq.trans (heq_ts.trans (hb.trans hi_eq.symm)))
                · intro e he
                  rcases List.mem_append.mp he with he | he
                  · obtain ⟨k, hk, ss0, hpk⟩ := hpre e he
                    exact ⟨k, by dsimp only; rw [hi2_val]; exact Nat.lt_succ_of_lt hk, ss0, hpk⟩
                  · simp only [List.mem_singleton] at he; subst he
                    exact ⟨i.val, by dsimp only; rw [hi2_val]; omega, ss', by rw [List.getElem?_eq_getElem hlt, eq]⟩
            · have e3 := Result.ok_injective hm
              simp only [Prod.mk.injEq] at e3
              obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
              exact ⟨hno, fun e he => by
                obtain ⟨k, hk, ss0, hpk⟩ := hpre e he
                exact ⟨k, by dsimp only; rw [hi2_val]; exact Nat.lt_succ_of_lt hk, ss0, hpk⟩⟩
          · simp at step
        · simp at step
      · rintro ⟨a, ou, sn, k1, i⟩ y ⟨hno, hpre⟩ step
        unfold certcheck_mach.path_check.paired_results_loop.body at step
        dsimp only at step
        rw [ite_eq_iff] at step
        rcases step with ⟨hlt_i, step⟩ | ⟨hge_i, step⟩
        · rw [ite_eq_iff] at step
          rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            simp at step
          · have e2 := Result.ok_injective step
            simp only [ControlFlow.done.injEq] at e2
            subst e2
            exact ⟨hno, fun e he => by
              obtain ⟨k, -, ss0, hpk⟩ := hpre e he
              exact ⟨k, (List.getElem?_eq_some_iff.mp hpk).1, ss0, hpk⟩⟩
        · have e2 := Result.ok_injective step
          simp only [ControlFlow.done.injEq] at e2
          subst e2
          exact ⟨hno, fun e he => by
            obtain ⟨k, -, ss0, hpk⟩ := hpre e he
            exact ⟨k, (List.getElem?_eq_some_iff.mp hpk).1, ss0, hpk⟩⟩
    exact inv.1
  · simp at h

private theorem bar_res_step_uniq (R0 : Reads) (gcG : GcGrows)
    {X : CutCtx World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    {tr : List (Nat × Nat)} {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (sf : BeamcProofs.CertCheck.BarStepOnce.SegFwd X.segs.val[ci.val])
    (hy : y.2.2.2.2 = true)
    {e1 e2 : U32 × alloc.vec.Vec U32}
    (h1 : e1 ∈ psT.bar_res.val) (h2 : e2 ∈ psT.bar_res.val) (heq : e1.1 = e2.1) :
    e1 = e2 := by
  obtain ⟨hpc', hpx, arS0, psS0, wS0, fo, arE, psE, wE, hs, hwalk, hbad, hall⟩ :=
    src_walk_of_accepted hA
  have nbE : ∀ e', fo ≠ .Bad e' := fun e' he' => src_walk_nv hwalk (hbad e' he' ▸ he')
  obtain ⟨-, hpairE⟩ := hall nbE
  have ht_copy := ht
  obtain ⟨hpc_t, hpx_t, hsg_t, w1, ar3, st0, stM0, env, rd, ar4, br, bf, trs, sp0, ar4s, st2s, ps0, al, smf0, q0,
    h1_t, h2_t, hpr, h4_t, h5_t, h6_t, h7_t, hasp, h9_t, hw⟩ := ht
  obtain ⟨-, -, -, ws0, hps0⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
  have hbr : psT.bar_res = br := by
    rw [BeamcProofs.CertCheck.ResVal.walkRun_barRes hw, hps0]; rfl
  have hs_copy := hs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hsr', hal', hpr', htr', hsm', hbf', hsp', hasp', ⟨smf', hsmf', hloop⟩, -, -, -, -, -, ⟨_, hpsS0_eq⟩⟩ := hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.startRun_det hsr' h1_t
  obtain rfl := BeamcProofs.CertCheck.CutWalk.AliveRun.det h2_t hal'
  rw [hpr] at hpr'; simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr'; obtain ⟨rfl, rfl⟩ := hpr'
  rw [h4_t] at htr'; obtain rfl := Result.ok_injective htr'
  rw [h5_t] at hsm'; obtain rfl := Result.ok_injective hsm'
  rw [h6_t] at hbf'; obtain rfl := Result.ok_injective hbf'
  rw [h7_t] at hsp'; obtain rfl := Result.ok_injective hsp'
  rw [hasp] at hasp'; have eap := Result.ok_injective hasp'; simp only [Prod.mk.injEq] at eap; obtain ⟨rfl, rfl, rfl⟩ := eap
  rw [h9_t] at hsmf'; obtain rfl := Result.ok_injective hsmf'
  obtain ⟨n2, stpET, eET, qET, -, hw2⟩ := BeamcProofs.CertCheck.CutWalk.path_loop1_walk hloop
  have r1 := BeamcProofs.CertCheck.WalkRecord.rtg_of_walkRun hw
  have r2 := BeamcProofs.CertCheck.WalkRecord.rtg_of_walkRun hw2
  have runT := BeamcProofs.CertCheck.WalkRecord.rtg_rest r1 r2 BeamcProofs.CertCheck.WalkRecord.end_stuck
  obtain ⟨_, _, _, _, _, _, _, _, psET, _, _, _, hlogT, -, -, -⟩ := tgt_rest R0 ht_copy hy hs_copy
  obtain ⟨nET, wET⟩ := BeamcProofs.CertCheck.CutWalk.walkRun_append_mstep runT hw
  obtain ⟨_, _, crun⟩ := ct
  have cr0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
      { step := 0#u32, choice := 0#u32 } tr := by
    unfold CurRun; simpa [BeamcProofs.Ssa.deref_val] using crun
  have hpwS : psS0.bars.val.Pairwise (fun a b => a.step.val < b.step.val) := by
    have hpb := bars_pairwise_lt sf hw2 rfl cr0 (by rw [hps0]; rfl)
    have hbe := congrArg (·.bars) hpsS0_eq
    dsimp only at hbe
    rwa [hbe]
  obtain ⟨s0, np0, nb0⟩ := srcStart_zero hs_copy
  have hnd : (X.cert.paths.val[pi.val].pairs.val.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i1, hi1⟩ ⟨i2, hi2⟩ hij
    simp only [Fin.mk.injEq]
    have hi1' : i1 < X.cert.paths.val[pi.val].pairs.val.length := by simpa using hi1
    have hi2' : i2 < X.cert.paths.val[pi.val].pairs.val.length := by simpa using hi2
    by_cases hne : X.cert.cut.paths.val[pi.val].f_blocks.val = []
    · have heps := src_walk_empty_ps hwalk hne
      have hpE : (X.cert.paths.val[pi.val]).pairs.val.length = psE.next_pair.val := by
        simpa [alloc.vec.Vec.len] using congrArg UScalar.val hpairE.symm
      rw [hpE, heps, np0] at hi1'; omega
    obtain ⟨biE, gE, chE, -⟩ := src_walk_trace hwalk nbE hne
    have pkE : BeamcProofs.CertCheck.NoFresh.PairedKey X.f X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] psE := by
      have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
        rw [s0]; exact Cnt.zero
      have pk0 : BeamcProofs.CertCheck.NoFresh.PairedKey X.f X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] psS0 :=
        ⟨by omega, fun idx' hidx' => by omega⟩
      cases hg : gE with
      | true => exact (BeamcProofs.CertCheck.NoFresh.walk_pairedKey chE nbE c0 pk0 .refl hg).2
      | false =>
        subst hg
        have hne_end : (arS0, psS0, wS0, .Bad certcheck.CC_END, (0#usize : Std.Usize), true) ≠
            (arE, psE, wE, fo, biE, false) := by intro heq; cases heq
        rcases Relation.ReflTransGen.cases_tail chE with hrefl | ⟨xPrev, chPrev, stepLast⟩
        · exact absurd hrefl.symm hne_end
        · have gu : xPrev.2.2.2.2.2 = true := (walk_cont stepLast).1
          obtain ⟨cPrev, pkPrev⟩ := BeamcProofs.CertCheck.NoFresh.walk_pairedKey chPrev nbE c0 pk0 (.single stepLast) gu
          exact BeamcProofs.CertCheck.NoFresh.edge_pairedKey stepLast nbE cPrev pkPrev
    have hlt1 : i1 < psE.next_pair.val := by rw [hpairE]; exact hi1'
    have hlt2 : i2 < psE.next_pair.val := by rw [hpairE]; exact hi2'
    obtain ⟨q1, b1, hb1q, hb1, hqb1, -⟩ := pkE.2 i1 hlt1
    obtain ⟨q2, b2, hb2q, hb2, hqb2, -⟩ := pkE.2 i2 hlt2
    have hbars_eq : psE.bars = psS0.bars := congrArg (·.1) (walk_cursors chE nbE).log
    rw [hbars_eq] at hb1 hb2
    simp only [List.getElem_map] at hij
    have hq1_val : q1.1 = (X.cert.paths.val[pi.val].pairs.val[i1]'hi1').1 := by
      have := (List.getElem?_eq_some_iff.mp hb1q).2; exact congrArg Prod.fst this.symm
    have hq2_val : q2.1 = (X.cert.paths.val[pi.val].pairs.val[i2]'hi2').1 := by
      have := (List.getElem?_eq_some_iff.mp hb2q).2; exact congrArg Prod.fst this.symm
    have hb_step_eq : b1.step = b2.step := hqb1.symm.trans (hq1_val.trans (hij.trans (hq2_val.symm.trans hqb2)))
    have hpw := List.pairwise_iff_getElem.mp hpwS
    obtain ⟨l1, eb1⟩ := List.getElem?_eq_some_iff.mp hb1
    obtain ⟨l2, eb2⟩ := List.getElem?_eq_some_iff.mp hb2
    rcases Nat.lt_trichotomy i1 i2 with lt | eq | gt
    · have := hpw i1 i2 l1 l2 lt; simp only [eb1, eb2] at this; rw [hb_step_eq] at this; exact absurd this (Nat.lt_irrefl _)
    · exact eq
    · have := hpw i2 i1 l2 l1 gt; simp only [eb1, eb2] at this; rw [hb_step_eq] at this; exact absurd this (Nat.lt_irrefl _)
  have hbr_nd : (psT.bar_res.val.map Prod.fst).Nodup := by
    rw [hbr]
    exact paired_results_fst_nodup hpr hnd
  obtain ⟨k1, hk1, he1⟩ := List.getElem_of_mem h1
  obtain ⟨k2, hk2, he2⟩ := List.getElem_of_mem h2
  have hk_eq : k1 = k2 := by
    have hinj := List.nodup_iff_injective_getElem.mp hbr_nd
    have h := @hinj ⟨k1, by simpa using hk1⟩ ⟨k2, by simpa using hk2⟩
      (by simp only [List.getElem_map]; rw [he1, he2]; exact heq)
    simpa [Fin.mk.injEq] using h
  rw [← he1, ← he2]; congr 1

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
      ¬ CallChecks.Quiet cal → ∀ fr ∈ (R.T.st m).frames, (∃ L' ∈ P.ulens, CutUnwind.PropSite P.arch P.prog L' fr ∧
        CutUnwind.RetSite P fr.func fr.retOp) ∨ CutUnwind.LocalCheck P fr.func (fr.retOp - 1))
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
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {n0 : U32} (hcop : cl.op = .CallRt .Prim n0)
    (nfa : BeamcProofs.RouteB.Checker.CallResume.NotFunArity cl)
    (nns : BeamcProofs.RouteB.Checker.CallResume.NotNifStart cl) :
    RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val) := by
  have split_res := prim_site R0 S r hg nx cs PO init callers hop trav hI hp hx hl hk stack A he ra run stop pk hcop nfa nns
  have split_or : ((PrimSite P abiReal R (movePc (R.T.st k.1) cl.pos.val) σ1 ∧ σ1.frame.caught = none ∧
        ∃ e, RaiseFrom.RaisesFrom P.runtime P.code σ1 [] e σ1 ∧ e.stacktrace = .nil) ∨
      (∃ b kb sb ds us, SrcPrim P abiReal g σ1 (movePc (R.T.st k.1) cl.pos.val) b kb sb ds .GetException us ∧
        ds.val.length = 3) ∨
      (∃ sz idxs ip b kb sb ds us,
        SrcPrim P abiReal g σ1 (movePc (R.T.st k.1) cl.pos.val) b kb sb ds (.UpdateRecord sz idxs ip) us ∧
          ds.val.length = 1)) ∨
      (∃ (a : SymStep) (code nr n : U32) (immB : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32)
        (ro : alloc.vec.Vec opt_verify.seg.Loc) (b kb : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
        (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (pop : BeamcCore.Opt.ssa.PrimOp)
        (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
        PrimStep (P.W g) cl a code nr n immB xs ro ∧
        SrcFloatPrim P abiReal g σ1 (movePc (R.T.st k.1) cl.pos.val) b kb sb ds pop us ∧ us.val.length = n.val ∧
        ((code = 24#u32 ∧ pop = .FloatFromTerm ∧
            BeamcCore.CertCheck.encode.prim_key .FloatFromTerm = ok (code, immB) ∧ ds.val.length = 1) ∨
          (code = 25#u32 ∧ pop = .FloatUnbox ∧
            BeamcCore.CertCheck.encode.prim_key .FloatUnbox = ok (code, immB) ∧ ds.val.length = 1) ∨
          (code = 27#u32 ∧ (∃ fop, fop ≠ .Sqrt ∧ pop = .FloatArith fop ∧
            BeamcCore.CertCheck.encode.prim_key (.FloatArith fop) = ok (code, immB)) ∧ ds.val.length = 1))) ∨
      (∃ (a : SymStep) (code n : U32) (immB : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32)
        (ro : alloc.vec.Vec opt_verify.seg.Loc) (b kb : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
        (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (pop : BeamcCore.Opt.ssa.PrimOp)
        (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (fl : Option BeamcCore.Opt.ssa.BlockId),
        MapPrimStep (P.W g) cl a code n immB xs ro ∧
        SrcMapPrim P abiReal g σ1 (movePc (R.T.st k.1) cl.pos.val) b kb sb ds pop us fl ∧ us.val.length = n.val ∧
        ((code = 8#u32 ∧ pop = .HasMapFields ∧ ds.val.length = 1) ∨
          (code = 11#u32 ∧ pop = .MapGetElements ∧ 2 ≤ us.val.length ∧ ds.val.length = us.val.length - 1) ∨
          (code = 12#u32 ∧ pop = .MapPutAssoc ∧ ds.val.length = 1) ∨
          (code = 13#u32 ∧ pop = .MapPutExact ∧ ds.val.length = 1)) ∧
        (fl = none ∨ (pop = .MapGetElements ∧ ∃ h, fl = some h)) ∧
        BeamcProofs.SsaSym.AllTy (P.X g).f us.val .Term ∧
        (pop = .HasMapFields → ∀ d ∈ ds.val, (P.X g).f.val_types.val[d.val]? = some .Bool)) := by
    rcases split_res with h | h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h))
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  rcases split_or with split |
    ⟨aF, codeF, nrF, nF, immBF, xsF, roF, bF, kbF, sbF, dsF, popF, usF, BF, QF, hlenF, hfltF⟩ |
    ⟨aM, codeM, nM, immBM, xsM, roM, bM, kbM, sbM, dsM, popM, usM, flM, BM, QM, hlenM, hmapM, hflM, hallTyM, hboolM⟩
  swap
  · -- float primitive (24 / 25 / 27, `.F64` destination lane)
    have F := S.fn g hg
    obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
    have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
    obtain ⟨hlt, hin', -, -⟩ := macro_at r hop he
    have hin : InLen R.T.len k.1 := hin'.le (Nat.le_of_lt hlt)
    have hm := r.mem k.1 hin
    have al8 := hm.al8
    have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
        ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false :=
      fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
    have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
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
      rw [x86]; exact hereE.frames.ctx
    have ft : (movePc (R.T.st k.1) cl.pos.val).func = g := fk
    have hopS : P.prog.opAt (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
        some (.CallRt .Prim n0) := by rw [ft]; exact hopP
    obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0,
      args0, H0⟩ := bar_here S hg hp hx hl hk hI A ra
    obtain ⟨_, a0, ha0⟩ := barrier_at H0.iter
    have hF_code : codeF = 24#u32 ∨ codeF = 25#u32 ∨ codeF = 27#u32 := by
      rcases hfltF with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    obtain ⟨r1, hr1, hdesc⟩ := BF.desc
    have C := PO g hg ci0 _ cl H0.call n0 hcop codeF immBF r1 hr1 hdesc
    have isCode : P.prog.primOf (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1).toNat = some codeF.val := by
      obtain ⟨j0, hj0, str, main⟩ := C.desc
      obtain ⟨ms, lr, hm, henv⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
        (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
        (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
        (fun l h => by rw [cl.atOp, hcop] at h; cases h)
        (cs.run.noPoll_at_of (op := cl.op) (by simp [MachEv.Prog.opAt, (S.facts g hg).code, cl.atOp]) (by rw [hcop]; simp))
      rw [hsj] at hm henv
      have d := main ms lr (by rw [← hm]; exact henv)
      rw [← hm] at d
      exact d
    obtain ⟨code0, nr0, n0F, imm0F, xs0F, ro0F, BF0⟩ : ∃ code0 nr0 n0F imm0F xs0F ro0F,
        PrimStep (P.W g) cl a0 code0 nr0 n0F imm0F xs0F ro0F := by
      rcases prim_step (F.table.inv ci0 H0.hs) (F.table.noErr ci0 H0.hs) H0.call hcop ha0
          (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd)
          (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with h | ⟨codeM, nM, immM, xsM, roM, MB⟩
      · exact h
      · exfalso
        obtain ⟨σ1', _, _, _, _, _, _, _, _, run', -, stop', -, Q', -, hmap', -⟩ :=
          map_prim_core R0 S hg H0.path.2.1 H0.tgt H0.hpc H0.hs H0.iter H0.event H0.body
            (BeamcProofs.RouteB.Checker.CallHomes.bar_at H0).2.1 H0.facts H0.noNew H0.call hcop al8 hnc ha0 MB
        obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
        rw [eσ] at Q'
        obtain ⟨rfl, rfl⟩ := pos_uniq QF.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QF.hk).1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QF.pc.symm.trans Q'.pc)
        have e := Option.some.inj (QF.hk.symm.trans Q'.hk)
        injection e with _ epop _
        rcases hfltF with ⟨-, hpF, -⟩ | ⟨-, hpF, -⟩ | ⟨-, ⟨_, _, hpF, -⟩, -⟩ <;>
          rcases hmap' with ⟨_, hpM, -⟩ | ⟨_, hpM, -⟩ | ⟨_, hpM, -⟩ | ⟨_, hpM, -⟩ <;>
          (rw [hpF] at epop; rw [hpM] at epop; cases epop)
    obtain rfl := code_same BF BF0
    have hsafe1 : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 := by
      obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', safe', -, -, -, -, -⟩ :=
        prim_float_pair R0 S hg H0 hcop nfa al8 hnc ha0 BF0 hF_code
      obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
      rwa [eσ] at safe'
    have nr16F : nr0.val ≤ 16 := by
      rcases BF0.row with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> first | decide | simp | scalar_tac
    have BAF := prim_answer G H0.hs ha0 nr16F BF0
    have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
      obtain ⟨_, _, _, hcr, -⟩ := BAF.roots
      have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BAF.noNone
        fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
      rw [x86] at fr
      exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H0 ha0 BAF.kind BAF.col fr
    have ent : EntryCsr P abiReal eC ks (R.T.st k.1) →
        EntryCsr P abiReal (homeCsr P.arch P.prog (R.T.st k'.1)) ks (R.T.st k'.1) := fun ent =>
      entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcal' next sat homes
        (fun h => by rw [coll] at h; cases h) stack.2.1 ent
    have free1 : σ1.frame.caught = none := by
      have pos' : BeamcProofs.CertCheck.CaughtPos.CaughtPos (P.X g).code σ1 := by
        rw [e5]; exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk
      obtain ⟨blk', rws, hb', hbe, hcode⟩ := QF.rows
      obtain rfl : sbF = blk' := Option.some.inj (QF.hb.symm.trans hb')
      obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
      obtain ⟨rw', hrw, lowered⟩ := fwd kbF _ QF.hk
      rcases hfltF with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, ⟨fop, hns, rfl, -⟩, -⟩
      · have h : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt (P.X g).names (P.X g).f (P.X g).base (P.X g).entry
            (.Prim dsF .FloatFromTerm usF none) (P.X g).link
            (BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeAt (P.X g).f (P.X g).base (P.X g).entry sbF kbF) =
            some (.prim ⟨.floatFromTerm,
              usF.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry),
              dsF.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X g).entry), none⟩) := by
          simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep, BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock, BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure]
        obtain rfl := Option.some.inj (lowered.symm.trans h)
        exact pos'.none_at_row (by rw [QF.md, QF.pc]; exact hcode kbF _ hrw) (by intro h; cases h) (by intro _ _ h; cases h) (by intro _ h; cases h)
      · have h : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt (P.X g).names (P.X g).f (P.X g).base (P.X g).entry
            (.Prim dsF .FloatUnbox usF none) (P.X g).link
            (BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeAt (P.X g).f (P.X g).base (P.X g).entry sbF kbF) =
            some (.prim ⟨.floatUnbox,
              usF.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry),
              dsF.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X g).entry), none⟩) := by
          simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep, BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock, BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure]
        obtain rfl := Option.some.inj (lowered.symm.trans h)
        exact pos'.none_at_row (by rw [QF.md, QF.pc]; exact hcode kbF _ hrw) (by intro h; cases h) (by intro _ _ h; cases h) (by intro _ h; cases h)
      · cases fop with
        | Sqrt => exact absurd rfl hns
        | Add | Sub | Mul | Div | Neg =>
          simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.primExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure] at lowered
          obtain rfl := Option.some.inj lowered.symm
          exact pos'.none_at_row (by rw [QF.md, QF.pc]; exact hcode kbF _ hrw) (by intro h; cases h) (by intro _ _ h; cases h) (by intro _ h; cases h)
    have badarith_done : (R.T.st k'.1).m.regs P.arch.retReg = 0 →
        (∀ (tr' : Trace) (σt' : MachEv.State World),
          MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row (.rt .Prim))
            (movePc (R.T.st k.1) cl.pos.val) tr' σt' →
          tr' = [] ∧ σt'.m.regs P.arch.retReg = 0 ∧
            MachEv.ExcOf P.arch abiReal P.prog σt' ⟨.error, .atom BeamcProofs.Spec.atomBadarith, .nil⟩) →
        RaiseFrom.RaisesFrom (P.X g).runtime (P.X g).code σ1 []
          ⟨.error, .atom BeamcProofs.Spec.atomBadarith, .nil⟩ σ1 →
        RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
          (movePc (R.T.st k.1) cl.pos.val) := by
      intro _ hsat_bad hrf
      obtain ⟨l, im, K, o1, i1, e1, e2⟩ := BF.check
      have hz : im.bv.signExtend 64 = 0 := (BeamcProofs.CertCheck.SegprodSound.imm_cast_bv e1 e2).symm.trans rfl
      have up : dep (R.T.st k'.1).func (R.T.st k'.1).m.pc = true ∨ P.prog.frameSize (R.T.st k'.1).func = 0 := by
        have fE : (R.T.st k'.1).func = g := cb.func.trans fk
        have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
        rw [fE, pE]
        by_cases h0 : P.prog.frameSize g = 0
        · exact .inr h0
        · exact .inl ((cs.run.depth.next _ _ _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).trans
            (cs.run.callRt _ _ _ _ hopP h0))
      have st : CutUnwind.StepAt P g cl.pos.val := by
        obtain ⟨hs, a', _, _, _, _, ha', -⟩ := A.bar
        exact ⟨hg, ci, hs, _, cl, (List.getElem?_eq_some_iff.mp ha').1, A.call, rfl, fun l h => by
          rw [hcop] at h; cases h⟩
      have site : PrimSite P abiReal R (movePc (R.T.st k.1) cl.pos.val) σ1 := by
        refine ⟨⟨n0, hopS⟩, ?_, fun m hm e h => ?_, ?_, ?_, ?_⟩
        · obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
          rw [htbl]; rfl
        · obtain ⟨op, ho, hs⟩ := r.stub m hm h
          have ho' : P.prog.opAt (R.T.st m).func (R.T.st m).m.pc = some op := ho
          rw [e, hopS] at ho'; cases ho'
          rcases hs.2.2.2.2.2 _ _ rfl with h | h <;> cases h
        · obtain ⟨ops', pcs, h1, h2, h3, h4, h5, h6⟩ := C.prop ⟨l, im, K, o1, hz⟩
          refine ⟨ops', pcs, ⟨h2, ?_, ?_, h4, stack.1.2, ?_⟩, h5, h6⟩
          · show P.prog.funcs[(R.T.st k.1).func]? = some ops'
            rw [fk]; exact h1
          · show CutUnwind.PropCode P.arch P.prog (R.T.st k.1).func ops' pcs
            rw [fk]; exact h3
          · exact callers k.1 cl.pos.val (.rt .Prim) (hinj.le (by omega)) (by rw [fk]; exact hcal) (fun h => h)
        · show CutUnwind.RetSite P (R.T.st k.1).func (cl.pos.val + 1)
          rw [fk]
          have ops : CallOp cl.op := .inl ⟨.Prim, n0, hcop, .inr trivial⟩
          exact RetSiteOf.retSite_of F.table hg nx K cl.atOp ops st
        · refine ⟨by rw [sem]; nofun, fun tr' σt' sat' => ?_⟩
          obtain ⟨htr', hret', exc'⟩ := hsat_bad tr' σt' sat'
          exact ⟨hret', _, [], σ1, by rw [htr'], by rwa [e4, e5] at hrf, exc'⟩
      have nh1 : RaiseLand.StackLand P.code σ1 := stack.2.2.2.2.1.keep pk.handlers pk.stack
      exact .prim site (unwStacked_here S x86 cs hereE up
        (by rw [← e4, ← e5]; exact hrf) rfl (by rw [← e4, ← e5]; exact hsafe1)
        (stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inr sem) sat stack pk free1)
        (ent entC) (Pending.pend_hop S.ret.nr r.B hop (Nat.le_of_eq (congrArg List.length cb.frames).symm) pend))
    have ret_f64_done : ∀ (bits : UInt64) (d0 : BeamcCore.Opt.ssa.ValId)
        (hd0 : dsF.val = [d0])
        (hkeyF : certcheck_mach.path_check.barrier_key (.Prim dsF popF usF none) =
          ok (some (mach_verify.linear.table.BAR_PRIM, immBF, usF)))
        (hstepF : FullSsa.step (P.X g).runtime (P.X g).code σ1 =
          .next [] (σ1.withRegs (BeamcProofs.SsaSym.Ext.writesOf (P.X g).entry dsF.val [.f64 bits] σ1.frame.regs)
            |>.advance))
        (htr : tr = [])
        (hx0 : (MachEv.ctxWord abiReal (R.T.st k'.1) (.xReg 0)) = BitVec.ofNat 64 bits.toNat),
        RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
          (movePc (R.T.st k.1) cl.pos.val) := by
      intro bits d0 hd0 hkeyF hstepF htr hx0
      set σ' := (σ1.withRegs (BeamcProofs.SsaSym.Ext.writesOf (P.X g).entry dsF.val [.f64 bits] σ1.frame.regs)).advance
      have safe' : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ' :=
        safeFrom_next hsafe1 (BeamcProofs.Top.resumeStep_next hstepF)
      have freeE : σ'.frame.caught = none := free1
      have land : Landed R g k k' := landed_next r.B r.frames r.pc S.thunk F.table S.shared
        (cutLabels_of (S.facts g hg) F.entry) hg hop he br A hcal (by rintro (h | h | h) <;> cases h) next
        (fun j' _ h => by
          rintro ⟨cal, h1, -, h2, -⟩; rw [h] at h1 h2
          cases Option.some.inj (hcal'.symm.trans h1); rw [sem] at h2
          exact absurd h2 (by decide))
        hin' (by rw [cb.func.trans fk]; exact cb.pc) (by rw [cb.func.trans fk]; exact cb.frames)
      have trav' : R.ATrav k0 (i + 1) (k'.1, 0) := by
        rw [← hk0]
        exact atrav_next S r hg hop trav ep hI hp hx hl arm he ⟨land.stub, land.func, land.prop, land.window⟩ fk cb.frames
      have tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
          (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step
            op imm args cl),
          (CallTgt (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g)
            σs (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2
            st2 cur2 ∧
          ∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
            HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1) ∧
            RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) ∧
          ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
            CallEnd (P.X g) (wArena ar2) (heapView (P.X g).arch (P.X g).prog (R.T.st k'.1))
              (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) st2 bar.results.val
              σ1 σ' := by
        intro pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args H
        obtain ⟨_, a2, ha2⟩ := barrier_at H.iter
        obtain ⟨code2, nr2, n2, imm2, xs2, ro2, B2⟩ : ∃ code2 nr2 n2 imm2 xs2 ro2,
            PrimStep (P.W g) cl a2 code2 nr2 n2 imm2 xs2 ro2 := by
          rcases prim_step (F.table.inv ci H.hs) (F.table.noErr ci H.hs) H.call hcop ha2
              (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd)
              (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with h | ⟨codeM, nM, immM, xsM, roM, MB⟩
          · exact h
          · exfalso
            obtain ⟨σ1', _, _, _, _, _, _, _, _, run', -, stop', -, Q', -, hmap', -⟩ :=
              map_prim_core R0 S hg H.path.2.1 H.tgt H.hpc H.hs H.iter H.event H.body
                (BeamcProofs.RouteB.Checker.CallHomes.bar_at H).2.1 H.facts H.noNew H.call hcop al8 hnc ha2 MB
            obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
            rw [eσ] at Q'
            obtain ⟨rfl, rfl⟩ := pos_uniq QF.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QF.hk).1)
              (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QF.pc.symm.trans Q'.pc)
            have e := Option.some.inj (QF.hk.symm.trans Q'.hk)
            injection e with _ epop _
            rcases hfltF with ⟨-, hpF, -⟩ | ⟨-, hpF, -⟩ | ⟨-, ⟨_, _, hpF, -⟩, -⟩ <;>
              rcases hmap' with ⟨_, hpM, _⟩ | ⟨_, hpM, _⟩ | ⟨_, hpM, _⟩ | ⟨_, hpM, _⟩ <;>
              (rw [hpF] at epop; rw [hpM] at epop; cases epop)
        obtain rfl := code_same BF B2
        have one2 : nr2.val = 1 := by
          rcases B2.row with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · rcases hF_code with h' | h' | h' <;> cases h.symm.trans h'
          · rcases hF_code with h' | h' | h' <;> cases h.symm.trans h'
          · rcases hF_code with h' | h' | h' <;> cases h.symm.trans h'
          · rfl
          · rfl
          · rfl
        have hF2 : code2 = 24#u32 ∨ code2 = 25#u32 ∨ code2 = 27#u32 := hF_code
        obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, resTy, nmd⟩ :=
          prim_float_pair R0 S hg H hcop nfa al8 hnc ha2 B2 hF2
        have hnamed : P.prog.primOf (P.arch.arg (R.T.st k.1).m 1).toNat = some code2.val := isCode
        obtain ⟨T, seenB⟩ := prim_tgt R0 S r x86 hg G BF hmf frame epo pwo H hcop hnamed ha2 (by omega) B2
          (Nat.le_of_lt hlt) hin' trav' coll cb hctx [.f64 bits] resTy nmd
          (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_rt S cs hereS fk hopP)
        refine ⟨T, fun bar hbar => .inr (.inl ?_)⟩
        rw [seenB]
        obtain ⟨-, places⟩ := (prim_places R0 S hg H ha2 (by omega) B2).2 bar hbar
        refine ⟨_, _, _, _, (mach_verify.linear.table.BAR_PRIM, immBF, usF), QF.hb, QF.hk, hkeyF, QF.pc,
          ⟨[.f64 bits],
            ⟨⟨_, _, _, _, rfl, nofun⟩, rfl, rfl, safe',
              by simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations, hd0],
              by simp only [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations, hd0,
                  BeamcProofs.SsaSym.Ext.writesOf, State.withRegs, State.advance, State.atPc,
                  List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]⟩,
            fun j d q v hd hq hv => ?_⟩,
          fun ds pa t h => by cases h⟩
        · have hj : j < 1 := by
            have h := (List.getElem?_eq_some_iff.mp hd).1
            simp only [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations, hd0, List.length_singleton] at h
            exact h
          obtain rfl : j = 0 := by omega
          obtain rfl := Option.some.inj hv
          refine ⟨.F64, _, _, QF.dty d (List.mem_of_getElem? hd), places 0 q hq, ?_, fun _ => rfl,
            fun h => absurd h (QF.raw.dst sbF (List.mem_of_getElem? QF.hb) _ (List.mem_of_getElem? QF.hk)
              (by intro _ _ _ he; cases he) d (List.mem_of_getElem? hd))⟩
          rw [wordAt_x S hg hctx (j := 0) (by omega), eA, eP]
          simpa [BeamcProofs.Sim.LaneRepr] using hx0
      exact .returned land (homeCsr P.arch P.prog (R.T.st k'.1))
        (runs_prim R0 S hg hI H0 (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩)
          nfa run stop QF.hb QF.hk QF.pc hstepF rfl (hev.trans htr)
          (stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inr sem) sat stack
            (pk.trans ⟨rfl, rfl, rfl, rfl, id, fun _ h => h⟩) freeE) tgt) ent
    have hsat := sat
    unfold MachEv.RowSat at hsat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hh, -⟩ := hsat
    rw [sem] at hh
    unfold MachEv.RowSem.holds at hh
    rcases hfltF with ⟨rfl, rfl, hpkF, hd1⟩ | ⟨rfl, rfl, hpkF, hd1⟩ | ⟨rfl, ⟨fop, hns, rfl, hpkF⟩, hd1⟩
    · -- `FloatFromTerm` (24)
      obtain ⟨d0, hd0⟩ := List.length_eq_one_iff.mp hd1
      obtain ⟨htr, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
          ⟨-, -, vM, hvM, hmatch⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := hh
      any_goals exact absurd (isCode.symm.trans h) (by simp [MachEv.primGetException, MachEv.primReRaise,
        MachEv.primIsFunctionArity, MachEv.primHasMapFields, MachEv.primMapGetElements,
        MachEv.primMapPutAssoc, MachEv.primMapPutExact, MachEv.primUpdateRecord,
        MachEv.primNifStart, MachEv.primFloatUnbox, MachEv.primFloatArith])
      have hstep := step_floatFromTerm QF.rows QF.hb QF.md QF.pc QF.hk
      have hwf := (F.edge.wf.2 bF sbF QF.hb).1 _ (List.mem_of_getElem? QF.hk)
      obtain ⟨tv, htv⟩ := List.length_eq_one_iff.mp hwf.1
      have tyT : BeamcProofs.SsaSym.AllTy (P.X g).f usF.val .Term := hwf.2.1
      obtain ⟨vs, reads⟩ : ∃ vs, (usF.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) = some vs := by
        cases h : (usF.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) with
        | some vs => exact ⟨vs, rfl⟩
        | none => exact absurd (by rw [hstep]; simp [FullSsa.execPrim, h]) (safeFrom_now hsafe1)
      have len : vs.length = 1 := by rw [(BeamcProofs.CertCheck.SameArgs.reads_at reads).1, htv]; rfl
      obtain ⟨v0, rfl⟩ := List.length_eq_one_iff.mp len
      obtain ⟨y0, w1, -, f0⟩ := QF.wordsTerm _ tyT reads 0 tv v0 (by rw [htv]; rfl) rfl
      have hnr : ¬ RawId (P.X g).f tv := QF.raw.row sbF (List.mem_of_getElem? QF.hb) _ (List.mem_of_getElem? QF.hk)
        (by intro _ _ _ h; cases h) tv (by rw [htv]; simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands])
      obtain rfl := w1 hnr
      rw [eA, eP, MachEv.xWord_lt (i := 0) (by have := S.call.xr; omega)] at f0
      obtain rfl := FullRepr.functional hvM f0
      have hkeyF : certcheck_mach.path_check.barrier_key (.Prim dsF .FloatFromTerm usF none) =
          ok (some (mach_verify.linear.table.BAR_PRIM, immBF, usF)) := by
        have hlen1 : Slice.len dsF.deref = 1#usize := by apply UScalar.eq_of_val_eq; simpa [Slice.length] using hd1
        have hdefs : certcheck_mach.path_check.prim_defs_ok dsF.deref .FloatFromTerm usF.deref false = ok true := by
          unfold certcheck_mach.path_check.prim_defs_ok
          simp [hpkF, bind_ok, prim_row_24, hlen1, lift]
        have hqk : certcheck_mach.path_check.prim_query_key .FloatFromTerm = ok (some immBF) := by
          unfold certcheck_mach.path_check.prim_query_key
          simp only [hpkF, bind_ok, prim_row_24]
        unfold certcheck_mach.path_check.barrier_key
        simp [hdefs, hqk, certcheck_mach.path_check.B_PRIM, mach_verify.linear.table.BAR_PRIM]
        rw [clone_valId_vec, bind_ok]
      cases v0 with
      | floatBits bits =>
        obtain ⟨hret, hx0⟩ := hmatch
        refine ret_f64_done bits d0 hd0 hkeyF ?_ htr hx0
        rw [hstep]
        simp [FullSsa.execPrim, reads, Prim.eval, hd0, State.withRegs, State.advance]
      | int n =>
        cases hfb : Spec.integerFloatBits n with
        | some bits =>
          simp only [hfb] at hmatch
          obtain ⟨hret, hx0⟩ := hmatch
          refine ret_f64_done bits d0 hd0 hkeyF ?_ htr hx0
          rw [hstep]
          simp [FullSsa.execPrim, reads, Prim.eval, hfb, hd0, State.withRegs, State.advance]
        | none =>
          simp only [hfb] at hmatch
          exact badarith_done hmatch.1 (fun tr' σt' sat' => by
            unfold MachEv.RowSat at sat'
            obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w', hh', -⟩ := sat'
            rw [sem] at hh'; unfold MachEv.RowSem.holds at hh'
            obtain ⟨htr', -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
                ⟨-, -, v', hv', hm'⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := hh'
            any_goals exact absurd (isCode.symm.trans h) (by simp [MachEv.primGetException, MachEv.primReRaise,
              MachEv.primIsFunctionArity, MachEv.primHasMapFields, MachEv.primMapGetElements,
              MachEv.primMapPutAssoc, MachEv.primMapPutExact, MachEv.primUpdateRecord,
              MachEv.primNifStart, MachEv.primFloatUnbox, MachEv.primFloatArith])
            obtain rfl := FullRepr.functional hv' f0
            simp only [hfb] at hm'
            exact ⟨htr', hm'.1, hm'.2⟩)
            (RaiseFrom.low_of_unwind (pr := σ1.process) (by rw [hstep]; simp [FullSsa.execPrim, reads, Prim.eval, hfb, State.raise])
              (stack.2.2.2.2.1.keep pk.handlers pk.stack).frame)
      | _ =>
        exact badarith_done hmatch.1 (fun tr' σt' sat' => by
          unfold MachEv.RowSat at sat'
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w', hh', -⟩ := sat'
          rw [sem] at hh'; unfold MachEv.RowSem.holds at hh'
          obtain ⟨htr', -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
              ⟨-, -, v', hv', hm'⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := hh'
          any_goals exact absurd (isCode.symm.trans h) (by simp [MachEv.primGetException, MachEv.primReRaise,
            MachEv.primIsFunctionArity, MachEv.primHasMapFields, MachEv.primMapGetElements,
            MachEv.primMapPutAssoc, MachEv.primMapPutExact, MachEv.primUpdateRecord,
            MachEv.primNifStart, MachEv.primFloatUnbox, MachEv.primFloatArith])
          obtain rfl := FullRepr.functional hv' f0
          exact ⟨htr', hm'.1, hm'.2⟩)
          (RaiseFrom.low_of_unwind (pr := σ1.process) (by rw [hstep]; simp [FullSsa.execPrim, reads, Prim.eval, State.raise])
            (stack.2.2.2.2.1.keep pk.handlers pk.stack).frame)
    · -- `FloatUnbox` (25)
      obtain ⟨d0, hd0⟩ := List.length_eq_one_iff.mp hd1
      obtain ⟨htr, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
          ⟨-, -, vM, hvM, hmatch⟩ | ⟨h, -⟩⟩ := hh
      any_goals exact absurd (isCode.symm.trans h) (by simp [MachEv.primGetException, MachEv.primReRaise,
        MachEv.primIsFunctionArity, MachEv.primHasMapFields, MachEv.primMapGetElements,
        MachEv.primMapPutAssoc, MachEv.primMapPutExact, MachEv.primUpdateRecord,
        MachEv.primNifStart, MachEv.primFloatFromTerm, MachEv.primFloatArith])
      have hstep := step_floatUnbox QF.rows QF.hb QF.md QF.pc QF.hk
      have hwf := (F.edge.wf.2 bF sbF QF.hb).1 _ (List.mem_of_getElem? QF.hk)
      obtain ⟨tv, htv⟩ := List.length_eq_one_iff.mp hwf.1
      have tyT : BeamcProofs.SsaSym.AllTy (P.X g).f usF.val .Term := hwf.2.1
      obtain ⟨vs, reads⟩ : ∃ vs, (usF.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) = some vs := by
        cases h : (usF.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) with
        | some vs => exact ⟨vs, rfl⟩
        | none => exact absurd (by rw [hstep]; simp [FullSsa.execPrim, h]) (safeFrom_now hsafe1)
      have len : vs.length = 1 := by rw [(BeamcProofs.CertCheck.SameArgs.reads_at reads).1, htv]; rfl
      obtain ⟨v0, rfl⟩ := List.length_eq_one_iff.mp len
      obtain ⟨y0, w1, -, f0⟩ := QF.wordsTerm _ tyT reads 0 tv v0 (by rw [htv]; rfl) rfl
      have hnr : ¬ RawId (P.X g).f tv := QF.raw.row sbF (List.mem_of_getElem? QF.hb) _ (List.mem_of_getElem? QF.hk)
        (by intro _ _ _ h; cases h) tv (by rw [htv]; simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands])
      obtain rfl := w1 hnr
      rw [eA, eP, MachEv.xWord_lt (i := 0) (by have := S.call.xr; omega)] at f0
      obtain rfl := FullRepr.functional hvM f0
      have hkeyF : certcheck_mach.path_check.barrier_key (.Prim dsF .FloatUnbox usF none) =
          ok (some (mach_verify.linear.table.BAR_PRIM, immBF, usF)) := by
        have hlen1 : Slice.len dsF.deref = 1#usize := by apply UScalar.eq_of_val_eq; simpa [Slice.length] using hd1
        have hdefs : certcheck_mach.path_check.prim_defs_ok dsF.deref .FloatUnbox usF.deref false = ok true := by
          unfold certcheck_mach.path_check.prim_defs_ok
          simp [hpkF, bind_ok, prim_row_25, hlen1, lift]
        have hqk : certcheck_mach.path_check.prim_query_key .FloatUnbox = ok (some immBF) := by
          unfold certcheck_mach.path_check.prim_query_key
          simp only [hpkF, bind_ok, prim_row_25]
        unfold certcheck_mach.path_check.barrier_key
        simp [hdefs, hqk, certcheck_mach.path_check.B_PRIM, mach_verify.linear.table.BAR_PRIM]
        rw [clone_valId_vec, bind_ok]
      cases v0 with
      | floatBits bits =>
        obtain ⟨hret, hx0⟩ := hmatch
        refine ret_f64_done bits d0 hd0 hkeyF ?_ htr hx0
        rw [hstep]
        simp [FullSsa.execPrim, reads, Prim.eval, hd0, State.withRegs, State.advance]
      | _ =>
        exact badarith_done hmatch.1 (fun tr' σt' sat' => by
          unfold MachEv.RowSat at sat'
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w', hh', -⟩ := sat'
          rw [sem] at hh'; unfold MachEv.RowSem.holds at hh'
          obtain ⟨htr', -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
              ⟨-, -, v', hv', hm'⟩ | ⟨h, -⟩⟩ := hh'
          any_goals exact absurd (isCode.symm.trans h) (by simp [MachEv.primGetException, MachEv.primReRaise,
            MachEv.primIsFunctionArity, MachEv.primHasMapFields, MachEv.primMapGetElements,
            MachEv.primMapPutAssoc, MachEv.primMapPutExact, MachEv.primUpdateRecord,
            MachEv.primNifStart, MachEv.primFloatFromTerm, MachEv.primFloatArith])
          obtain rfl := FullRepr.functional hv' f0
          exact ⟨htr', hm'.1, hm'.2⟩)
          (RaiseFrom.low_of_unwind (pr := σ1.process) (by rw [hstep]; simp [FullSsa.execPrim, reads, Prim.eval, State.raise])
            (stack.2.2.2.2.1.keep pk.handlers pk.stack).frame)
    · -- `FloatArith` (27)
      obtain ⟨d0, hd0⟩ := List.length_eq_one_iff.mp hd1
      obtain ⟨htr, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
          ⟨-, -, opCodeM, hopCodeM, hmatch⟩⟩ := hh
      any_goals exact absurd (isCode.symm.trans h) (by simp [MachEv.primGetException, MachEv.primReRaise,
        MachEv.primIsFunctionArity, MachEv.primHasMapFields, MachEv.primMapGetElements,
        MachEv.primMapPutAssoc, MachEv.primMapPutExact, MachEv.primUpdateRecord,
        MachEv.primNifStart, MachEv.primFloatFromTerm, MachEv.primFloatUnbox])
      have hkeyF : certcheck_mach.path_check.barrier_key (.Prim dsF (.FloatArith fop) usF none) =
          ok (some (mach_verify.linear.table.BAR_PRIM, immBF, usF)) := by
        have hlen1 : Slice.len dsF.deref = 1#usize := by apply UScalar.eq_of_val_eq; simpa [Slice.length] using hd1
        have hdefs : certcheck_mach.path_check.prim_defs_ok dsF.deref (.FloatArith fop) usF.deref false = ok true := by
          unfold certcheck_mach.path_check.prim_defs_ok
          simp [hpkF, bind_ok, prim_row_27, hlen1, lift]
        have hqk : certcheck_mach.path_check.prim_query_key (.FloatArith fop) = ok (some immBF) := by
          unfold certcheck_mach.path_check.prim_query_key
          simp only [hpkF, bind_ok, prim_row_27]
        unfold certcheck_mach.path_check.barrier_key
        simp [hdefs, hqk, certcheck_mach.path_check.B_PRIM, mach_verify.linear.table.BAR_PRIM]
        rw [clone_valId_vec, bind_ok]
      have hstep := step_floatArith QF.rows QF.hb QF.md QF.pc hns QF.hk
      obtain ⟨codeNat, hfoc⟩ : ∃ cn, BeamcCore.CertCheck.ssa.float_op_code fop = ok cn := by
        cases fop <;> first | exact absurd rfl hns | exact ⟨_, rfl⟩
      have hpay : P.prog.primFloatArithOf (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1).toNat = some codeNat.val := by
        obtain ⟨j0, hj0, str, main⟩ := C.floatArithPayload fop codeNat hpkF hfoc
        obtain ⟨ms, lr, hm, henv⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
          (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
          (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
          (fun l h => by rw [cl.atOp, hcop] at h; cases h)
          (cs.run.noPoll_at_of (op := cl.op) (by simp [MachEv.Prog.opAt, (S.facts g hg).code, cl.atOp]) (by rw [hcop]; simp))
        rw [hsj] at hm henv
        have d := main ms lr (by rw [← hm]; exact henv)
        rw [← hm] at d
        exact d
      obtain rfl := Option.some.inj (hpay.symm.trans hopCodeM)
      obtain ⟨vs, reads⟩ : ∃ vs, (usF.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) = some vs := by
        cases h : (usF.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) with
        | some vs => exact ⟨vs, rfl⟩
        | none => exact absurd (by rw [hstep]; simp [FullSsa.execPrim, h]) (safeFrom_now hsafe1)
      cases fop with
      | Sqrt => exact absurd rfl hns
      | Neg =>
        simp [BeamcCore.CertCheck.ssa.float_op_code] at hfoc
        subst hfoc
        have hwf := (F.edge.wf.2 bF sbF QF.hb).1 _ (List.mem_of_getElem? QF.hk)
        have htyU : BeamcProofs.SsaSym.AllTy (P.X g).f usF.val .F64 := hwf.1.2
        have hlen1 : vs.length = 1 := by rw [(BeamcProofs.CertCheck.SameArgs.reads_at reads).1]; exact hwf.1.1
        obtain ⟨v0, rfl⟩ := List.length_eq_one_iff.mp hlen1
        obtain ⟨u0, hu0⟩ : ∃ u0, usF.val[0]? = some u0 := by
          cases hu : usF.val with
          | nil => simp [hu] at hlen1
          | cons u0 _ => exact ⟨u0, rfl⟩
        obtain ⟨bits0, rfl, hw0⟩ := QF.wordsF64 _ htyU reads 0 u0 v0 hu0 rfl
        rw [eA, eP, MachEv.xWord_lt (i := 0) (by have := S.call.xr; omega)] at hw0
        dsimp only at hmatch
        split at hmatch
        · obtain ⟨hret, hx0⟩ := hmatch
          refine ret_f64_done (bits0 ^^^ 0x8000000000000000) d0 hd0 hkeyF ?_ htr ?_
          · rw [hstep]; simp [FullSsa.execPrim, reads, Prim.eval, hd0, State.withRegs, State.advance]
          · simpa [hw0] using hx0
        · exact badarith_done hmatch.1 (fun tr' σt' sat' => by
            unfold MachEv.RowSat at sat'
            obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w', hh', -⟩ := sat'
            rw [sem] at hh'; unfold MachEv.RowSem.holds at hh'
            obtain ⟨htr', -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
                ⟨-, -, oc', hoc', hm'⟩⟩ := hh'
            any_goals exact absurd (isCode.symm.trans h) (by simp [MachEv.primGetException, MachEv.primReRaise,
              MachEv.primIsFunctionArity, MachEv.primHasMapFields, MachEv.primMapGetElements,
              MachEv.primMapPutAssoc, MachEv.primMapPutExact, MachEv.primUpdateRecord,
              MachEv.primNifStart, MachEv.primFloatFromTerm, MachEv.primFloatUnbox])
            obtain rfl := Option.some.inj (hpay.symm.trans hoc')
            dsimp only at hm'
            exact ⟨htr', by split at hm' <;> simp_all⟩)
            (by
              exfalso
              have := ‹¬ Sim.F64.exponent _ < 2047›
              exact sorry)
      | Add | Sub | Mul | Div =>
        have hwf := (F.edge.wf.2 bF sbF QF.hb).1 _ (List.mem_of_getElem? QF.hk)
        have htyU : BeamcProofs.SsaSym.AllTy (P.X g).f usF.val .F64 := hwf.1.2
        have hlen2 : vs.length = 2 := by rw [(BeamcProofs.CertCheck.SameArgs.reads_at reads).1]; exact hwf.1.1
        obtain ⟨v0, v1, rfl⟩ := List.length_eq_two.mp hlen2
        obtain ⟨u0, u1, hu01⟩ := List.length_eq_two.mp hwf.1.1
        obtain ⟨bits0, rfl, hw0⟩ := QF.wordsF64 _ htyU reads 0 u0 v0 (by rw [hu01]; rfl) rfl
        obtain ⟨bits1, rfl, hw1⟩ := QF.wordsF64 _ htyU reads 1 u1 v1 (by rw [hu01]; rfl) rfl
        rw [eA, eP, MachEv.xWord_lt (i := 0) (by have := S.call.xr; omega)] at hw0
        rw [eA, eP, MachEv.xWord_lt (i := 1) (by have := S.call.xr; omega)] at hw1
        simp only [BeamcCore.CertCheck.ssa.float_op_code] at hfoc
        subst hfoc
        dsimp only at hmatch
        have hfin : Sim.F64.exponent (BitVec.ofNat 64 bits0.toNat) < 2047 ∧
            Sim.F64.exponent (BitVec.ofNat 64 bits1.toNat) < 2047 := by
          by_contra hnf
          exact absurd (by rw [hstep]; simp [FullSsa.execPrim, reads, Prim.eval, hnf]) (safeFrom_now hsafe1)
        by_cases hres : Sim.F64.exponent (Sim.F64.binWord (match fop with
            | .Add => .Add | .Sub => .Sub | .Mul => .Mul | .Div => .Div | .Neg => .Add | .Sqrt => .Add)
            (BitVec.ofNat 64 bits0.toNat) (BitVec.ofNat 64 bits1.toNat)) < 2047
        · simp only [hw0, hw1, hres, ↓reduceIte] at hmatch
          obtain ⟨hret, hx0⟩ := hmatch
          refine ret_f64_done (UInt64.ofNat (Sim.F64.binWord (match fop with
              | .Add => .Add | .Sub => .Sub | .Mul => .Mul | .Div => .Div | .Neg => .Add | .Sqrt => .Add)
              (BitVec.ofNat 64 bits0.toNat) (BitVec.ofNat 64 bits1.toNat)).toNat) d0 hd0 hkeyF ?_ htr ?_
          · rw [hstep]; simp [FullSsa.execPrim, reads, Prim.eval, hfin, hres, hd0, State.withRegs, State.advance]
          · simpa [BitVec.ofNat_toNat] using hx0
        · simp only [hw0, hw1, hres, ↓reduceIte] at hmatch
          exact badarith_done hmatch.1 (fun tr' σt' sat' => by
            unfold MachEv.RowSat at sat'
            obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w', hh', -⟩ := sat'
            rw [sem] at hh'; unfold MachEv.RowSem.holds at hh'
            obtain ⟨htr', -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
                ⟨-, -, oc', hoc', hm'⟩⟩ := hh'
            any_goals exact absurd (isCode.symm.trans h) (by simp [MachEv.primGetException, MachEv.primReRaise,
              MachEv.primIsFunctionArity, MachEv.primHasMapFields, MachEv.primMapGetElements,
              MachEv.primMapPutAssoc, MachEv.primMapPutExact, MachEv.primUpdateRecord,
              MachEv.primNifStart, MachEv.primFloatFromTerm, MachEv.primFloatUnbox])
            obtain rfl := Option.some.inj (hpay.symm.trans hoc')
            simp only [hw0, hw1, hres, ↓reduceIte] at hm'
            exact ⟨htr', hm'.1, hm'.2⟩)
            (RaiseFrom.low_of_unwind (pr := σ1.process)
              (by rw [hstep]; simp [FullSsa.execPrim, reads, Prim.eval, hfin, hres, State.raise])
              (stack.2.2.2.2.1.keep pk.handlers pk.stack).frame)
  swap
  · -- map primitive (8 / 11 / 12 / 13)
    have F := S.fn g hg
    obtain ⟨eA, eP, -, -, -, eF⟩ := S.shared g hg
    have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
    obtain ⟨hlt, hin', -, -⟩ := macro_at r hop he
    have hin : InLen R.T.len k.1 := hin'.le (Nat.le_of_lt hlt)
    have al8 := (r.mem k.1 hin).al8
    have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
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
      rw [x86]; exact hereE.frames.ctx
    have ft : (movePc (R.T.st k.1) cl.pos.val).func = g := fk
    have hopS : P.prog.opAt (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
        some (.CallRt .Prim n0) := by rw [ft]; exact hopP
    obtain ⟨r1, hr1, hdesc⟩ := BM.desc
    have C := PO g hg ci _ cl A.call n0 hcop codeM immBM r1 hr1 hdesc
    have isCode : P.prog.primOf (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1).toNat = some codeM.val := by
      obtain ⟨j0, hj0, str, main⟩ := C.desc
      obtain ⟨ms, lr, hm, henv⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
        (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
        (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
        (fun l h => by rw [cl.atOp, hcop] at h; cases h)
        (cs.run.noPoll_at_of (op := cl.op) (by simp [MachEv.Prog.opAt, (S.facts g hg).code, cl.atOp]) (by rw [hcop]; simp))
      rw [hsj] at hm henv
      have d := main ms lr (by rw [← hm]; exact henv)
      rw [← hm] at d
      exact d
    have raised_site : (∃ l imm, BeamcProofs.RouteB.Checker.RetSiteOf.CheckAt (P.W g).p0 (P.W g).mf cl.pos l ∧
          (P.W g).mf.ops.val[cl.pos.val + 1]? = some (.CmpRI (P.W g).p0.ri.cret imm) ∧
          ∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok 0#u64) →
        CutUnwindEntry.RowRaises P abiReal (P.tbl.row (.rt .Prim)) σ1 (movePc (R.T.st k.1) cl.pos.val) →
        PrimSite P abiReal R (movePc (R.T.st k.1) cl.pos.val) σ1 := by
      intro ⟨l, imm, K, o1, i1, e1, e2⟩ hr
      have hz : imm.bv.signExtend 64 = 0 := (BeamcProofs.CertCheck.SegprodSound.imm_cast_bv e1 e2).symm.trans rfl
      have st : CutUnwind.StepAt P g cl.pos.val := by
        obtain ⟨hs, a', _, _, _, _, ha', -⟩ := A.bar
        exact ⟨hg, ci, hs, _, cl, (List.getElem?_eq_some_iff.mp ha').1, A.call, rfl, fun l h => by
          rw [hcop] at h; cases h⟩
      refine ⟨⟨n0, hopS⟩, next, fun m hm e h => ?_, ?_, ?_, hr⟩
      · obtain ⟨op', ho, hs'⟩ := r.stub m hm h
        have ho' : P.prog.opAt (R.T.st m).func (R.T.st m).m.pc = some op' := ho
        rw [e, hopS] at ho'; cases ho'
        rcases hs'.2.2.2.2.2 _ _ rfl with h | h <;> cases h
      · obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ := C.prop ⟨l, imm, K, o1, hz⟩
        refine ⟨ops, pcs, ⟨h2, ?_, ?_, h4, stack.1.2, ?_⟩, h5, h6⟩
        · show P.prog.funcs[(R.T.st k.1).func]? = some ops; rw [fk]; exact h1
        · show CutUnwind.PropCode P.arch P.prog (R.T.st k.1).func ops pcs; rw [fk]; exact h3
        · exact callers k.1 cl.pos.val (.rt .Prim) hin (by rw [fk]; exact hcal) (fun h => h)
      · show CutUnwind.RetSite P (R.T.st k.1).func (cl.pos.val + 1)
        rw [fk]
        exact BeamcProofs.RouteB.Checker.RetSiteOf.retSite_of F.table hg nx K cl.atOp
          (.inl ⟨.Prim, n0, hcop, .inr trivial⟩) st
    -- extract RowSem.holds .prim
    have hholds := sat
    unfold MachEv.RowSat at hholds
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hholds, -⟩ := hholds
    rw [sem] at hholds
    unfold MachEv.RowSem.holds at hholds
    obtain ⟨htr, -, hprim_arms⟩ := hholds
    -- dispatch on which map primitive this call is
    have hmap_op : popM = .HasMapFields ∨ popM = .MapGetElements ∨ popM = .MapPutAssoc ∨ popM = .MapPutExact := by
      rcases hmapM with ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ <;> simp [hp]
    obtain ⟨epM, writesM, failM, hstepM, hepM, hwrites_eq, hfail_none, hfail_some⟩ := srcMapPrim_step QM hmap_op
    have hsafe1 : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 := by
      obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0,
        args0, H0⟩ := bar_here S hg hp hx hl hk hI A ra
      obtain ⟨_, a0, ha0⟩ := barrier_at H0.iter
      rcases prim_step (F.table.inv ci0 H0.hs) (F.table.noErr ci0 H0.hs) H0.call hcop ha0 (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd) (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with
        ⟨_, _, _, _, _, _, B0⟩ | ⟨_, _, _, _, _, MB0⟩
      · by_cases hF0 : _ = 24#u32 ∨ _ = 25#u32 ∨ _ = 27#u32
        · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', safe', -, -, -, -, -⟩ := prim_float_pair R0 S hg H0 hcop nfa al8
            (by
              have hm := r.mem k.1 hin
              exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 B0 hF0
          obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
          rwa [eσ] at safe'
        · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', safe', -, -, -, -, -⟩ := prim_pair R0 S hg H0 hcop nfa al8
            (by
              have hm := r.mem k.1 hin
              exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 B0
            ⟨fun h => hF0 (.inl h), fun h => hF0 (.inr (.inl h)), fun h => hF0 (.inr (.inr h))⟩
          obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
          rwa [eσ] at safe'
      · obtain ⟨σ1', _, _, _, _, _, _, _, _, run', -, stop', safe', -, -, -, -⟩ :=
          map_prim_core R0 S hg H0.path.2.1 H0.tgt H0.hpc H0.hs H0.iter H0.event H0.body
            (BeamcProofs.RouteB.Checker.CallHomes.bar_at H0).2.1 H0.facts
            H0.noNew H0.call hcop al8
            (by
              have hm := r.mem k.1 hin
              exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 MB0
        obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
        rwa [eσ] at safe'
    obtain ⟨vsM, hreadsM⟩ : ∃ vsM,
        (usM.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)).mapM
          (FullSsa.Operand.read σ1.frame.regs) = some vsM := by
      cases hr : (usM.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)).mapM
          (FullSsa.Operand.read σ1.frame.regs) with
      | some vs => exact ⟨vs, rfl⟩
      | none =>
        exfalso
        have hbad : FullSsa.step (P.X g).runtime (P.X g).code σ1 = .stuck := by
          rw [hstepM, hwrites_eq]
          unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock
          rcases hepM with ⟨_, _, h, -⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (
            rw [h]
            cases flM <;> (try split) <;> try simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
              FullSsa.exec, FullSsa.execExt, FullSsa.execExtPrimitive, FullSsa.execPrim, hr])
        exact absurd hbad (hsafe1 0 [] σ1 (.nil σ1))
    -- for code 12/13 (MapPutAssoc/MapPutExact), both sides share a clean proof
    have put_case : (codeM = 12#u32 ∧ popM = .MapPutAssoc ∧ dsM.val.length = 1) ∨
        (codeM = 13#u32 ∧ popM = .MapPutExact ∧ dsM.val.length = 1) →
        RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
          (movePc (R.T.st k.1) cl.pos.val) := by
      intro hput
      have hc1213 : codeM = 12#u32 ∨ codeM = 13#u32 := by rcases hput with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
      have hne8 : codeM ≠ 8#u32 := by rcases hc1213 with rfl | rfl <;> decide
      have hne11 : codeM ≠ 11#u32 := by rcases hc1213 with rfl | rfl <;> decide
      have hchk : ∃ l imm, BeamcProofs.RouteB.Checker.RetSiteOf.CheckAt (P.W g).p0 (P.W g).mf cl.pos l ∧
          (P.W g).mf.ops.val[cl.pos.val + 1]? = some (.CmpRI (P.W g).p0.ri.cret imm) ∧
          ∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok 0#u64 := by
        obtain ⟨_, _, _, _, -, hw, -, -⟩ := BM.writes
        rw [if_neg hne8, if_neg hne11] at hw
        exact hw.2.2
      obtain ⟨hpop_eq, hd1⟩ : (popM = .MapPutAssoc ∨ popM = .MapPutExact) ∧ dsM.val.length = 1 := by
        rcases hput with ⟨_, hp, hd⟩ | ⟨_, hp, hd⟩ <;> exact ⟨by simp [hp], hd⟩
      have hep_put : (codeM = 12#u32 ∧ epM = .reference .putMapAssoc) ∨
          (codeM = 13#u32 ∧ epM = .reference .putMapExact) := by
        rcases hput with ⟨hc, hp, _⟩ | ⟨hc, hp, _⟩
        · rcases hepM with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, he⟩ | ⟨h, -⟩
          · cases hp.symm.trans h
          · cases hp.symm.trans h
          · exact .inl ⟨hc, he⟩
          · cases hp.symm.trans h
        · rcases hepM with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, he⟩
          · cases hp.symm.trans h
          · cases hp.symm.trans h
          · cases hp.symm.trans h
          · exact .inr ⟨hc, he⟩
      let primOp : Prim := if codeM = 12#u32 then .putMapAssoc else .putMapExact
      have hprim_is : primOp = .putMapAssoc ∨ primOp = .putMapExact := by
        dsimp [primOp]; rcases hc1213 with rfl | rfl <;> simp
      have hprim_map : primOp = .hasMapFields ∨ primOp = .getMapElements ∨
          primOp = .putMapAssoc ∨ primOp = .putMapExact := by
        rcases hprim_is with h | h <;> simp [h]
      have harg2 : (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 2).toNat = nM.val := by
        obtain ⟨r2, kcnt, hr2, hcnt, hkc⟩ := BM.count
        rw [if_neg hne11] at hkc
        obtain ⟨j0, hj0, str, main⟩ := C.count r2 kcnt hr2 hcnt
        obtain ⟨ms, lr, hm, _⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
          (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
          (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
          (fun l h => by rw [cl.atOp, hcop] at h; cases h)
          (cs.run.noPoll_at_of (op := cl.op) (by simp [MachEv.Prog.opAt, (S.facts g hg).code, cl.atOp]) (by rw [hcop]; simp))
        rw [hsj] at hm
        have d := main ms lr
        rw [← hm] at d
        have hk_eq : nM = UScalar.cast .U32 kcnt := hkc.2
        rw [d, hk_eq]
        exact (UScalar.cast_val_mod_pow_of_inBounds_eq .U32 kcnt (Nat.lt_of_le_of_lt hkc.1 (by decide))).symm
      have hbranch : nM.val % 2 = 1 ∧
          ∃ args, MachEv.xArgsRepr P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) nM.val args ∧
          ((∃ v proc' tr', MachEv.evalMapPrim P.runtime (movePc (R.T.st k.1) cl.pos.val) primOp args =
              .values [v] proc' tr' ∧ (R.T.st k'.1).m.regs P.arch.retReg = 1 ∧
              FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (MachEv.ctxWord abiReal (R.T.st k'.1) (.xReg 0)) v) ∨
           (∃ e proc' tr', MachEv.evalMapPrim P.runtime (movePc (R.T.st k.1) cl.pos.val) primOp args =
              .failed e proc' tr' ∧ (R.T.st k'.1).m.regs P.arch.retReg = 0 ∧
              MachEv.ExcOf P.arch abiReal P.prog (R.T.st k'.1) e)) := by
        rcases hprim_arms with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, hrest⟩ | ⟨h, hrest⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · rw [isCode] at h; rcases hc1213 with rfl | rfl <;> simp [MachEv.primGetException] at h
        · rw [isCode] at h; rcases hc1213 with rfl | rfl <;> simp [MachEv.primReRaise] at h
        · rw [isCode] at h; rcases hc1213 with rfl | rfl <;> simp [MachEv.primIsFunctionArity] at h
        · rw [isCode] at h; rcases hc1213 with rfl | rfl <;> simp [MachEv.primHasMapFields] at h
        · rw [isCode] at h; rcases hc1213 with rfl | rfl <;> simp [MachEv.primMapGetElements] at h
        · rcases hc1213 with rfl | rfl
          · dsimp only [primOp]; simp only [↓reduceIte]
            dsimp only at hrest; rw [harg2] at hrest
            exact ⟨hrest.2.2.1, hrest.2.2.2⟩
          · rw [isCode] at h; simp [MachEv.primMapPutAssoc] at h
        · rcases hc1213 with rfl | rfl
          · rw [isCode] at h; simp [MachEv.primMapPutExact] at h
          · dsimp only [primOp]; simp only [show (13#u32 = 12#u32) = False by decide, ↓reduceIte]
            dsimp only at hrest; rw [harg2] at hrest
            exact ⟨hrest.2.2.1, hrest.2.2.2⟩
        · rw [isCode] at h; rcases hc1213 with rfl | rfl <;> simp [MachEv.primUpdateRecord] at h
        · rw [isCode] at h; rcases hc1213 with rfl | rfl <;> simp [MachEv.primNifStart] at h
      obtain ⟨hoddM, args, hargs, hout⟩ := hbranch
      have hvs_eq : vsM = args := by
        have hnotRaw : ∀ (j : Nat) (u : BeamcCore.Opt.ssa.ValId), usM.val[j]? = some u →
            ¬ BeamcProofs.SsaSym.Ext.RawId (P.X g).f u :=
          fun j u hu => QM.raw.row sbM (List.mem_of_getElem? QM.hb) _ (List.mem_of_getElem? QM.hk)
            (by rintro _ _ _ h; injection h with _ hp _; rcases hmap_op with rfl | rfl | rfl | rfl <;> cases hp)
            u (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands,
              List.mem_of_getElem? hu])
        have hxrM : usM.val.length ≤ abiReal.xRegs := by
          obtain ⟨_, hxw, -⟩ := BM.words
          have hle := xreg_words_ok_le hxw
          have hctx : abi.CTX_X_REG_COUNT.val = abiReal.xRegs := by
            unfold abi.CTX_X_REG_COUNT abiReal; rfl
          rw [hlenM]; exact hctx ▸ hle
        refine map_args_eq (h := heapView (P.X g).arch (P.X g).prog (movePc (R.T.st k.1) cl.pos.val))
          (X := P.X g) (σt := movePc (R.T.st k.1) cl.pos.val) (mabi := abiReal)
          (QM.words vsM hallTyM hreadsM) hnotRaw hreadsM ?_ hxrM (eA.trans x86)
        rw [hlenM, eA, eP]; exact hargs
      rcases hout with ⟨v, proc', tr', heval, hret1, hrep0⟩ | ⟨e, proc', tr', heval, hret0, hexc⟩
      · -- `.values [v]`: normal return with 1 `.Term` in `x_regs[0]`
        have eR : (P.X g).runtime = P.runtime := (S.shared g hg).2.2.2.1
        have htr_nil_v : tr' = [] := evalMapPrim_values_trace_nil hprim_map heval
        have heval_s : primOp.eval (P.X g).runtime σ1.currentModule σ1.process vsM = .values [v] σ1.process [] :=
          htr_nil_v ▸ evalMapPrim_values hprim_map (eR.symm ▸ hvs_eq ▸ heval)
        obtain ⟨hfl_none, hstep_v⟩ : flM = none ∧
            ∃ σ', FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next [] σ' ∧
              ExcLand (P.X g) (.Prim dsM popM usM none) σ1 σ' [v] ∧ ProcKeep σ1 σ' := by
          have hfl_n : flM = none := by
            rcases hflM with h | ⟨hp, -⟩
            · exact h
            · rcases hpop_eq with h' | h' <;> cases h'.symm.trans hp
          subst hfl_n
          have hs1 : FullSsa.step (P.X g).runtime (P.X g).code σ1 =
              FullSsa.exec (P.X g).runtime (P.X g).code σ1
                (BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock (P.X g).f (P.X g).base
                  (.reference primOp) (usM.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
                  (dsM.val.map (slot (P.X g).entry)) none failM) := by
            rw [hstepM, hwrites_eq]
            rcases hep_put with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
          refine ⟨rfl, ?_⟩
          -- evaluate `primitiveBlock` on `.values [v]`
          have hlen1 : (dsM.val.map (·.val)).length = [v].length := by simp [hd1]
          have hexec : ∃ σ', FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next [] σ' ∧
              σ'.currentModule = σ1.currentModule ∧ σ'.frame.point.pc = σ1.frame.point.pc + 1 ∧
              σ'.frame.regs = BeamcProofs.SsaSym.Ext.writesOf (P.X g).entry dsM.val [v] σ1.frame.regs ∧
              ProcKeep σ1 σ' := by
            rw [hs1]
            unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock
            cases hds : dsM.val with
            | nil => rw [hds] at hd1; cases hd1
            | cons d rest =>
              cases rest with
              | cons _ _ => rw [hds] at hd1; cases hd1
              | nil =>
                simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive, FullSsa.exec,
                  FullSsa.execExtPrimitive, FullSsa.execPrim, hreadsM,
                  FullSsa.ExtPrim.eval, heval_s, FullSsa.bindResults, BeamcProofs.SsaSym.Ext.writesOf,
                  State.advance, State.withRegs]
                repeat' first
                  | rfl
                  | exact { world := rfl, mailbox := rfl, pid := rfl, stack := rfl, handlers := id, caught := fun _ => id }
                  | constructor
          obtain ⟨σ', hs', hmd', hpc', hreg', hpk'⟩ := hexec
          exact ⟨σ', hs', ⟨⟨_, _, _, _, rfl, by rcases hpop_eq with h | h <;> simp [h]⟩,
            hmd', hpc', safeFrom_next hsafe1 (BeamcProofs.Top.resumeStep_next hs'),
            by simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations, hd1], hreg'⟩, hpk'⟩
        obtain ⟨σ', hs1, land1, pk1⟩ := hstep_v
        have fE : (R.T.st k'.1).func = g := cb.func.trans fk
        have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
        have nf : ¬ AtFail P (R.T.st k'.1) := by
          obtain ⟨l, im, K, o1, i1, e1, e2⟩ := hchk
          have hz : im.bv.signExtend 64 = 0 := (BeamcProofs.CertCheck.SegprodSound.imm_cast_bv e1 e2).symm.trans rfl
          rintro ⟨-, q, l', im', -, -, ho, hr⟩
          have hn : P.prog.opAt g (cl.pos.val + 1) = some (.CmpRI (P.W g).p0.ri.cret im) := by
            simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]; exact o1
          have ho : P.prog.opAt (R.T.st k'.1).func (R.T.st k'.1).m.pc =
              some (.CmpRI (P.W (R.T.st k'.1).func).p0.ri.cret im') := ho
          rw [fE, pE, hn] at ho
          have e' : im = im' := (beamc_core.mach.MachOp.CmpRI.inj (Option.some.inj ho)).2
          rw [← e', hz, hret1] at hr
          exact absurd hr (by decide)
        have land : Landed R g k k' := landed_next r.B r.frames r.pc S.thunk F.table S.shared
          (cutLabels_of (S.facts g hg) F.entry) hg hop he br A hcal (by rintro (h | h | h) <;> cases h) next
          (fun j' _ h => by
            rintro ⟨cal, h1, -, h2, -⟩; rw [h] at h1 h2
            cases Option.some.inj (hcal'.symm.trans h1); rw [sem] at h2
            rcases h2 with h2 | ⟨_, _, ho, hy⟩
            · cases h2
            · have ho : P.prog.opAt (R.T.st k.1).func cl.pos.val = _ := ho
              rw [fk, hopP] at ho; cases ho; rcases hy with e | e | e | e <;> cases e)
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
        have tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
            (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2
              step op imm args cl),
            (CallTgt (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g)
              σs (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2
              st2 cur2 ∧
            ∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
              HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1) ∧
              RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) ∧
            ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
              CallEnd (P.X g) (wArena ar2) (heapView (P.X g).arch (P.X g).prog (R.T.st k'.1))
                (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) st2 bar.results.val
                σ1 σ' := by
          intro pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args H
          obtain ⟨_, a2, ha2⟩ := barrier_at H.iter
          obtain ⟨code2, n2, imm2, xs2, ro2, B2⟩ : ∃ code2 n2 imm2 xs2 ro2,
              MapPrimStep (P.W g) cl a2 code2 n2 imm2 xs2 ro2 := by
            rcases prim_step (F.table.inv ci H.hs) (F.table.noErr ci H.hs) H.call hcop ha2 (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd) (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with
              ⟨codeP2, _, _, _, _, _, BP2⟩ | h
            · exfalso
              by_cases hFP2 : codeP2 = 24#u32 ∨ codeP2 = 25#u32 ∨ codeP2 = 27#u32
              · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hflt', -⟩ := prim_float_pair R0 S hg H hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha2 BP2 hFP2
                obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
                rw [eσ] at Q'
                obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                  (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
                have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
                injection e with _ epop _
                rcases hflt' with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, ⟨_, _, rfl, -⟩, -⟩ <;> rcases hpop_eq with hp | hp <;> (rw [hp] at epop; cases epop)
              · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hcase', -, -⟩ := prim_pair R0 S hg H hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha2 BP2 ⟨fun h => hFP2 (.inl h), fun h => hFP2 (.inr (.inl h)), fun h => hFP2 (.inr (.inr h))⟩
                obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
                rw [eσ] at Q'
                obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                  (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
                have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
                injection e with _ epop _
                rcases hcase' with ⟨-, ⟨_, _, _, rfl, -⟩, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rcases hpop_eq with hp | hp <;> (rw [hp] at epop; cases epop)
            · exact h
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hput2, -⟩ :=
            map_prim_core R0 S hg H.path.2.1 H.tgt H.hpc H.hs H.iter H.event H.body (BeamcProofs.RouteB.Checker.CallHomes.bar_at H).2.1 H.facts H.noNew
              H.call hcop al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha2 B2
          have ec2 : code2 = codeM := by
            obtain ⟨r1a, h1a, d1a⟩ := BM.desc
            obtain ⟨r1b, h1b, d1b⟩ := B2.desc
            obtain rfl := Option.some.inj (h1a.symm.trans h1b)
            have e := d1a.symm.trans d1b
            simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at e
            exact e.1.symm
          subst ec2
          obtain ⟨resTy, nmd⟩ := hput2 (by rcases hc1213 with rfl | rfl; exact .inr (.inl rfl); exact .inr (.inr (.inl rfl))) _ H.path.2.2.1 H.facts2.2.2.1
          have resTyT : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
              ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term := by
            simpa [hne8] using resTy
          have BA := map_prim_answer_put G H.hs ha2 hc1213 B2
          obtain ⟨arX, ws0, arY, ar3, -, hw2, hcr2, gA2⟩ := B2.writes
          rw [if_neg hne8, if_neg hne11] at hw2
          obtain ⟨hcc2, hxr2, -⟩ := hw2
          obtain ⟨onlyR, places⟩ := xreg_onlyPlaces (by decide : (1#u32).val ≤ 16) H R0 S hg ha2 hcc2 hxr2 rfl hcr2 gA2
          have ops : CallOp cl.op := .inl ⟨.Prim, n0, hcop, .inr trivial⟩
          obtain ⟨pc, seenB⟩ := back_at S hg frame H ops (.inr ⟨_, hcop⟩) ha2 BA cb
          have hpin : pin.ctx = (R.T.st k'.1).m.regs (P.X g).arch.ctxReg := by
            obtain ⟨_, _, _, -, -, ⟨h, -⟩, -⟩ := id H.body
            rw [eA, hctx]; exact h.trans cb.ctxAddr.symm
          obtain ⟨_, hii2, -, -⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.iter_args H.iter ha2 B2.kind
          have notMap := map_notMap_of_ne (op := op) B2 hii2 hne11
          have T := barTgt_at_ty (ty := .Term) R0 CutStepGlue.gcGrows S r x86 hg G BF hmf frame epo pwo H (.inr ⟨_, hcop⟩) named ha2 BA
            (Nat.le_of_lt hlt) hin' trav' pc cb (cb.rootsMove coll) (by rw [seenB]) rfl rfl onlyR
            (by rintro _ ⟨j0, -, rfl⟩; show (R.T.st k'.1).m.mem.read64 (pin.ctx + _) =
                  (R.T.st k'.1).m.mem.read64 ((R.T.st k'.1).m.regs (P.X g).arch.ctxReg + _); rw [hpin])
            (by rintro _ ⟨j0, hj0, rfl⟩; have : j0 = 0 := Nat.lt_one_iff.mp hj0
                subst this; refine .inl ⟨⟨v, ?_⟩, resTyT⟩; rw [wordAt_x S hg hctx (by decide)]; exact hrep0)
            (fun _ _ => nmd)
            (fun bar hb q hq u hu => .inl (resTyT bar hb q hq u hu))
            (BeamcProofs.CertCheck.NoFresh.noFresh_of_accepted_notMap R0 CutStepGlue.gcGrows H.path.2.2.1 H.path.2.1 H.tgt
              H.hpc H.hs (F.fwd ci H.hs) H.iter H.event H.facts2 notMap)
            (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_rt S cs hereS fk hopP)
          refine ⟨T, fun bar hbar => .inr ?_⟩
          rw [seenB]
          obtain ⟨_, at1⟩ := places bar hbar
          have hkey_put : ∃ key, certcheck_mach.path_check.barrier_key (.Prim dsM popM usM flM) = ok (some key) := by
            have hfl_n : flM = none := by
              rcases hflM with h | ⟨hp, -⟩
              · exact h
              · rcases hpop_eq with h' | h' <;> cases h'.symm.trans hp
            rw [hfl_n]
            have hrem1 : (Slice.len usM.deref % 2#usize : Result Std.Usize) = ok 1#usize := by
              have hne : (2#usize : Std.Usize).val ≠ 0 := by decide
              have h := UScalar.rem_spec (x := Slice.len usM.deref) (y := 2#usize) hne
              cases hmod : (Slice.len usM.deref % 2#usize : Result Std.Usize) with
              | ret r =>
                rw [hmod] at h
                have hv : r.val = (Slice.len usM.deref).val % 2 := (Aeneas.Std.WP.spec_ok r).mp h
                have hlv : (Slice.len usM.deref).val = nM.val := by simpa [Slice.length] using hlenM
                exact congrArg ok (UScalar.eq_of_val_eq (by rw [hv, hlv, hoddM]; rfl))
              | vis e f => rw [hmod] at h; exact ((Aeneas.Std.WP.spec_vis e f).mp h).elim
              | div => rw [hmod] at h; exact (Aeneas.Std.WP.spec_div.mp h).elim
            have hc1 : (1#usize : Std.Usize) = UScalar.cast .Usize 1#u32 := by
              apply UScalar.eq_of_val_eq; simp
            rcases hput with ⟨_, rfl, hd1⟩ | ⟨_, rfl, hd1⟩
            · obtain ⟨kp, hkp⟩ := prim_key_ok_12
              have hlen1 : Slice.len dsM.deref = 1#usize := by apply UScalar.eq_of_val_eq; simpa [Slice.length] using hd1
              have hdefs : certcheck_mach.path_check.prim_defs_ok dsM.deref .MapPutAssoc usM.deref false = ok true := by
                unfold certcheck_mach.path_check.prim_defs_ok
                simp only [hkp, bind_ok]
                change (do let o ← mach_verify.linear.table.prim_row 12#u32; _) = ok true
                simp only [prim_row_12, hlen1, lift, bind_ok, Bool.false_eq_true, ite_false, ite_true]
                simp [hc1, hrem1]
              have hqk : certcheck_mach.path_check.prim_query_key .MapPutAssoc = ok (some kp) := by
                unfold certcheck_mach.path_check.prim_query_key
                simp only [hkp, bind_ok]
                change (do let o ← mach_verify.linear.table.prim_row 12#u32; _) = ok (some kp)
                simp only [prim_row_12, bind_ok]
              refine ⟨(mach_verify.linear.table.BAR_PRIM, kp, usM), ?_⟩
              unfold certcheck_mach.path_check.barrier_key
              simp [hdefs, hqk, certcheck_mach.path_check.B_PRIM, mach_verify.linear.table.BAR_PRIM]
              rw [clone_valId_vec, bind_ok]
            · obtain ⟨kp, hkp⟩ := prim_key_ok_13
              have hlen1 : Slice.len dsM.deref = 1#usize := by apply UScalar.eq_of_val_eq; simpa [Slice.length] using hd1
              have hdefs : certcheck_mach.path_check.prim_defs_ok dsM.deref .MapPutExact usM.deref false = ok true := by
                unfold certcheck_mach.path_check.prim_defs_ok
                simp only [hkp, bind_ok]
                change (do let o ← mach_verify.linear.table.prim_row 13#u32; _) = ok true
                simp only [prim_row_13, hlen1, lift, bind_ok, Bool.false_eq_true, ite_false, ite_true]
                simp [hc1, hrem1]
              have hqk : certcheck_mach.path_check.prim_query_key .MapPutExact = ok (some kp) := by
                unfold certcheck_mach.path_check.prim_query_key
                simp only [hkp, bind_ok]
                change (do let o ← mach_verify.linear.table.prim_row 13#u32; _) = ok (some kp)
                simp only [prim_row_13, bind_ok]
              refine ⟨(mach_verify.linear.table.BAR_PRIM, kp, usM), ?_⟩
              unfold certcheck_mach.path_check.barrier_key
              simp [hdefs, hqk, certcheck_mach.path_check.B_PRIM, mach_verify.linear.table.BAR_PRIM]
              rw [clone_valId_vec, bind_ok]
          obtain ⟨keyPut, hkeyPut⟩ := hkey_put
          have hfl_n' : flM = none := by
            rcases hflM with h | ⟨hp, -⟩
            · exact h
            · rcases hpop_eq with h' | h' <;> cases h'.symm.trans hp
          have land1' : ExcLand (P.X g) (.Prim dsM popM usM flM) σ1 σ' [v] := by
            rw [hfl_n']; exact land1
          refine .inl ⟨_, _, _, _, _, QM.hb, QM.hk, hkeyPut, QM.pc, ⟨[v], land1', fun j0 d q v0 hd hq hv => ?_⟩, fun ds pa t h => by
            injection h with _ epop
            rcases hpop_eq with h' | h' <;> cases h'.symm.trans epop⟩
          have hj0 : j0 = 0 := by
            have h := (List.getElem?_eq_some_iff.mp hv).1; simp at h; omega
          subst hj0
          obtain rfl := Option.some.inj hv
          have ty : (P.X g).f.val_types.val[d.val]? = some .Term := by
            have wf : BeamcProofs.SsaSym.PrimTyped (P.X g).f popM dsM.val usM.val :=
              (F.edge.wf.2 bM sbM QM.hb).1 _ (List.mem_of_getElem? QM.hk)
            have hd' : d ∈ dsM.val := by
              simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using List.mem_of_getElem? hd
            rcases hpop_eq with h | h <;> (rw [h] at wf; exact wf.2.2 d hd')
          refine ⟨.Term, _, v, ty, at1 0 q hq, ?_, fun _ => rfl, fun h => ?_⟩
          · rw [wordAt_x S hg hctx (by decide), eA, eP]; exact hrep0
          · exfalso
            have hd' : d ∈ dsM.val := by
              simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using List.mem_of_getElem? hd
            have here : Defines (P.X g).f d bM (some kbM) := ⟨sbM, _, QM.hb, QM.hk, hd'⟩
            cases h with
            | @get blk2 ds2 ar2 x2 _ hb2 hi2 hv2 =>
              obtain ⟨b2, hb2'⟩ := List.getElem?_of_mem hb2
              obtain ⟨k2, hk2⟩ := List.getElem?_of_mem hi2
              have there : Defines (P.X g).f d b2 (some k2) := ⟨blk2, _, hb2', hk2, List.mem_of_getElem? hv2⟩
              obtain ⟨eb, ek⟩ := Defines.unique QM.uniq here there
              cases ek
              subst eb
              obtain rfl := Option.some.inj (QM.hb.symm.trans hb2')
              have e := Option.some.inj (QM.hk.symm.trans hk2)
              injection e with _ epop _
              rcases hpop_eq with h' | h' <;> cases h'.symm.trans epop
            | param _ _ ht _ hp _ =>
              have there : Defines (P.X g).f d _ none := ⟨_, ht, List.mem_of_getElem? hp⟩
              cases (Defines.unique QM.uniq here there).2
        -- homes
        obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0,
          args0, H0⟩ := bar_here S hg hp hx hl hk hI A ra
        obtain ⟨_, a0, ha0⟩ := barrier_at H0.iter
        obtain ⟨code0, n0', imm0', xs0', ro0', B0⟩ : ∃ code0 n0' imm0' xs0' ro0',
            MapPrimStep (P.W g) cl a0 code0 n0' imm0' xs0' ro0' := by
          rcases prim_step (F.table.inv ci0 H0.hs) (F.table.noErr ci0 H0.hs) H0.call hcop ha0 (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd) (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with
            ⟨codeP0, _, _, _, _, _, BP0⟩ | h
          · exfalso
            by_cases hFP0 : codeP0 = 24#u32 ∨ codeP0 = 25#u32 ∨ codeP0 = 27#u32
            · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hflt', -⟩ := prim_float_pair R0 S hg H0 hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 BP0 hFP0
              obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
              rw [eσ] at Q'
              obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
              have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
              injection e with _ epop _
              rcases hflt' with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, ⟨_, _, rfl, -⟩, -⟩ <;> rcases hpop_eq with hp | hp <;> (rw [hp] at epop; cases epop)
            · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hcase', -, -⟩ := prim_pair R0 S hg H0 hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 BP0 ⟨fun h => hFP0 (.inl h), fun h => hFP0 (.inr (.inl h)), fun h => hFP0 (.inr (.inr h))⟩
              obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
              rw [eσ] at Q'
              obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
              have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
              injection e with _ epop _
              rcases hcase' with ⟨-, ⟨_, _, _, rfl, -⟩, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rcases hpop_eq with hp | hp <;> (rw [hp] at epop; cases epop)
          · exact h
        have ec0 : code0 = codeM := by
          obtain ⟨r1a, h1a, d1a⟩ := BM.desc
          obtain ⟨r1b, h1b, d1b⟩ := B0.desc
          obtain rfl := Option.some.inj (h1a.symm.trans h1b)
          have e := d1a.symm.trans d1b
          simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at e
          exact e.1.symm
        subst ec0
        have BA0 := map_prim_answer_put G H0.hs ha0 hc1213 B0
        have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
          obtain ⟨_, _, _, hcr0, -⟩ := BA0.roots
          have fr0 := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr0 BA0.noNone
            fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
          rw [x86] at fr0
          exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H0 ha0 BA0.kind BA0.col fr0
        have free1 : σ1.frame.caught = none := free_mapPrim QM hmap_op (by
          rw [(S.shared g hg).2.2.2.2.1]
          exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk)
        have freeE : σ'.frame.caught = none := by
          cases hc : σ'.frame.caught with
          | none => rfl
          | some x => exact absurd (free1.symm.trans (pk1.caught x hc)) (by simp)
        exact .returned land (homeCsr P.arch P.prog (R.T.st k'.1))
          (runs_prim R0 S hg hI H0 (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) nfa run stop QM.hb QM.hk QM.pc hs1 rfl (hev.trans htr)
            (stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inr sem) sat stack (pk.trans pk1) freeE) tgt)
          fun ent => entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcal' next sat homes
            (fun h => by rw [coll] at h; cases h) stack.2.1 ent
      · -- `.failed e`: `PrimSite` via `raised_site`
        have hfl_n : flM = none := by
          rcases hflM with h | ⟨hp, -⟩
          · exact h
          · rcases hpop_eq with h' | h' <;> cases h'.symm.trans hp
        have htr_nil : tr' = [] := evalMapPrim_trace_nil hprim_map heval
        have eR : (P.X g).runtime = P.runtime := (S.shared g hg).2.2.2.1
        have heval_s : primOp.eval (P.X g).runtime σ1.currentModule σ1.process vsM = .failed e σ1.process tr' :=
          evalMapPrim_failed hprim_map (eR.symm ▸ hvs_eq ▸ heval)
        have hnh1 : RaiseLand.StackLand P.code σ1 := stack.2.2.2.2.1.keep pk.handlers pk.stack
        have rf : RaiseFrom.RaisesFrom P.runtime P.code σ1 [] e σ1 := by
          refine ⟨?_, hnh1.frame⟩
          unfold BeamcProofs.RouteB.Checker.CutCompose.low BeamcProofs.Top.resumeStep
          have hne_has : popM ≠ .HasMapFields := by
            rcases hput with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> intro h <;> cases h
          rw [← (S.shared g hg).2.2.2.1, ← (S.shared g hg).2.2.2.2.1, hstepM, hwrites_eq, hfl_n, hfail_none hne_has hfl_n]
          rcases hep_put with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
            simp only [primOp, show (13#u32 = 12#u32) = False by decide, ↓reduceIte] at heval_s
            simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive, FullSsa.exec,
              FullSsa.execExtPrimitive, FullSsa.execPrim, hreadsM,
              FullSsa.ExtPrim.eval, heval_s, State.raise, TracedStep.prepend, htr_nil]
            cases hu : unwind σ1.process e σ1.frame σ1.stack with
            | next _ _ => rfl
            | done _ _ => rfl
            | blocked _ _ => exact absurd hu (RaiseFrom.unwind_not_blocked _ _)
            | stuck => rfl)
        have tn : e.stacktrace = .nil := evalMapPrim_failed_stacktrace_nil hprim_map heval
        have free1 : σ1.frame.caught = none := free_mapPrim QM hmap_op (by
          rw [(S.shared g hg).2.2.2.2.1]
          exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk)
        have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
          obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0,
            args0, H0⟩ := bar_here S hg hp hx hl hk hI A ra
          obtain ⟨_, a0, ha0⟩ := barrier_at H0.iter
          obtain ⟨code0, n0', imm0', xs0', ro0', B0⟩ : ∃ code0 n0' imm0' xs0' ro0',
              MapPrimStep (P.W g) cl a0 code0 n0' imm0' xs0' ro0' := by
            rcases prim_step (F.table.inv ci0 H0.hs) (F.table.noErr ci0 H0.hs) H0.call hcop ha0 (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd) (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with
              ⟨codeP0, _, _, _, _, _, BP0⟩ | h
            · exfalso
              by_cases hFP0 : codeP0 = 24#u32 ∨ codeP0 = 25#u32 ∨ codeP0 = 27#u32
              · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hflt', -⟩ := prim_float_pair R0 S hg H0 hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 BP0 hFP0
                obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
                rw [eσ] at Q'
                obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                  (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
                have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
                injection e with _ epop _
                rcases hflt' with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, ⟨_, _, rfl, -⟩, -⟩ <;> rcases hpop_eq with hp | hp <;> (rw [hp] at epop; cases epop)
              · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hcase', -, -⟩ := prim_pair R0 S hg H0 hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 BP0 ⟨fun h => hFP0 (.inl h), fun h => hFP0 (.inr (.inl h)), fun h => hFP0 (.inr (.inr h))⟩
                obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
                rw [eσ] at Q'
                obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                  (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
                have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
                injection e with _ epop _
                rcases hcase' with ⟨-, ⟨_, _, _, rfl, -⟩, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rcases hpop_eq with hp | hp <;> (rw [hp] at epop; cases epop)
            · exact h
          have ec0 : code0 = codeM := by
            obtain ⟨r1a, h1a, d1a⟩ := BM.desc
            obtain ⟨r1b, h1b, d1b⟩ := B0.desc
            obtain rfl := Option.some.inj (h1a.symm.trans h1b)
            have e := d1a.symm.trans d1b
            simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at e
            exact e.1.symm
          subst ec0
          have BA0 := map_prim_answer_put G H0.hs ha0 hc1213 B0
          obtain ⟨_, _, _, hcr0, -⟩ := BA0.roots
          have fr0 := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr0 BA0.noNone
            fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
          rw [x86] at fr0
          exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H0 ha0 BA0.kind BA0.col fr0
        have up : dep (R.T.st k'.1).func (R.T.st k'.1).m.pc = true ∨ P.prog.frameSize (R.T.st k'.1).func = 0 := by
          have fE : (R.T.st k'.1).func = g := cb.func.trans fk
          have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
          rw [fE, pE]
          by_cases h0 : P.prog.frameSize g = 0
          · exact .inr h0
          · exact .inl ((cs.run.depth.next _ _ _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).trans
              (cs.run.callRt _ _ _ _ hopP h0))
        have land := unwStacked_here S x86 cs hereE up rf tn
          (by rw [← (S.shared g hg).2.2.2.1, ← (S.shared g hg).2.2.2.2.1]; exact hsafe1)
          (stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inr sem) sat stack pk free1)
          (entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcal' next sat homes
            (fun h => by rw [coll] at h; cases h) stack.2.1 entC)
          (Pending.pend_hop S.ret.nr r.B hop (Nat.le_of_eq (congrArg List.length cb.frames).symm) pend)
        refine .prim (raised_site hchk ⟨(by rw [sem]; intro h; cases h), fun tr2 σt2 sat2 => ?_⟩) land
        have hholds2 := sat2
        unfold MachEv.RowSat at hholds2
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w2, hholds2, -⟩ := hholds2
        rw [sem] at hholds2
        unfold MachEv.RowSem.holds at hholds2
        obtain ⟨htr2, -, harms2⟩ := hholds2
        have hbranch2 : ∃ args2, MachEv.xArgsRepr P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) nM.val args2 ∧
            ((∃ v proc' tr', MachEv.evalMapPrim P.runtime (movePc (R.T.st k.1) cl.pos.val) primOp args2 =
                .values [v] proc' tr' ∧ σt2.m.regs P.arch.retReg = 1) ∨
             (∃ e2 proc' tr', MachEv.evalMapPrim P.runtime (movePc (R.T.st k.1) cl.pos.val) primOp args2 =
                .failed e2 proc' tr' ∧ σt2.m.regs P.arch.retReg = 0 ∧
                MachEv.ExcOf P.arch abiReal P.prog σt2 e2)) := by
          rcases harms2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, hr⟩ | ⟨h, hr⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · rw [isCode] at h; rcases hc1213 with rfl | rfl <;> simp [MachEv.primGetException] at h
          · rw [isCode] at h; rcases hc1213 with rfl | rfl <;> simp [MachEv.primReRaise] at h
          · rw [isCode] at h; rcases hc1213 with rfl | rfl <;> simp [MachEv.primIsFunctionArity] at h
          · rw [isCode] at h; rcases hc1213 with rfl | rfl <;> simp [MachEv.primHasMapFields] at h
          · rw [isCode] at h; rcases hc1213 with rfl | rfl <;> simp [MachEv.primMapGetElements] at h
          · rcases hc1213 with rfl | rfl
            · obtain ⟨a2, ha2, hres⟩ := hr.2.2.2; rw [harg2] at ha2
              exact ⟨a2, ha2, hres.imp (fun ⟨v, p', t', he, h1, _⟩ => ⟨v, p', t', he, h1⟩) id⟩
            · rw [isCode] at h; simp [MachEv.primMapPutAssoc] at h
          · rcases hc1213 with rfl | rfl
            · rw [isCode] at h; simp [MachEv.primMapPutExact] at h
            · obtain ⟨a2, ha2, hres⟩ := hr.2.2.2; rw [harg2] at ha2
              exact ⟨a2, ha2, hres.imp (fun ⟨v, p', t', he, h1, _⟩ => ⟨v, p', t', he, h1⟩) id⟩
          · rw [isCode] at h; rcases hc1213 with rfl | rfl <;> simp [MachEv.primUpdateRecord] at h
          · rw [isCode] at h; rcases hc1213 with rfl | rfl <;> simp [MachEv.primNifStart] at h
          · rw [isCode] at h; rcases hc1213 with rfl | rfl <;> simp [MachEv.primFloatFromTerm] at h
          · rw [isCode] at h; rcases hc1213 with rfl | rfl <;> simp [MachEv.primFloatUnbox] at h
          · rw [isCode] at h; rcases hc1213 with rfl | rfl <;> simp [MachEv.primFloatArith] at h
        obtain ⟨args2, hargs2, hout2⟩ := hbranch2
        obtain rfl : args2 = args := xArgsRepr_eq hargs2 hargs
        rcases hout2 with ⟨_, _, _, he2, -⟩ | ⟨e2, _, tr2', he2, hret0', hexc2⟩
        · rw [heval] at he2; cases he2
        · rw [heval] at he2
          cases he2
          exact ⟨hret0', e, tr', σ1, by simp [htr2, htr_nil], htr_nil ▸ rf, hexc2⟩
    have has_case : codeM = 8#u32 ∧ popM = .HasMapFields ∧ dsM.val.length = 1 →
        RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
          (movePc (R.T.st k.1) cl.pos.val) := by
      rintro ⟨rfl, hpop_eq, hd1⟩
      obtain ⟨boxedM, hep_has, hbrM⟩ : ∃ boxed, epM = .test .hasMapFields boxed ∧
          BeamcProofs.Opt.Extracted.CoreToFullSsa.boolRep (P.X g).f dsM.val = some boxed := by
        rcases hepM with ⟨_, b, hb, hbr⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact ⟨b, hb, hbr⟩
        · cases hpop_eq.symm.trans h
        · cases hpop_eq.symm.trans h
        · cases hpop_eq.symm.trans h
      have hfl_n : flM = none := by
        rcases hflM with h | ⟨hp, -⟩
        · exact h
        · cases hpop_eq.symm.trans hp
      have harg2 : (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 2).toNat = nM.val := by
        obtain ⟨r2, kcnt, hr2, hcnt, hkc⟩ := BM.count
        rw [if_neg (by decide : (8#u32) ≠ 11#u32)] at hkc
        obtain ⟨j0, hj0, str, main⟩ := C.count r2 kcnt hr2 hcnt
        obtain ⟨ms, lr, hm, _⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
          (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
          (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
          (fun l h => by rw [cl.atOp, hcop] at h; cases h)
          (cs.run.noPoll_at_of (op := cl.op) (by simp [MachEv.Prog.opAt, (S.facts g hg).code, cl.atOp]) (by rw [hcop]; simp))
        rw [hsj] at hm
        have d := main ms lr
        rw [← hm] at d
        have hk_eq : nM = UScalar.cast .U32 kcnt := hkc.2
        rw [d, hk_eq]
        exact (UScalar.cast_val_mod_pow_of_inBounds_eq .U32 kcnt (Nat.lt_of_le_of_lt hkc.1 (by decide))).symm
      have hbranch : 1 ≤ nM.val ∧ ∃ args, MachEv.xArgsRepr P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) nM.val args ∧
          ((∃ vs proc' tr', MachEv.evalMapPrim P.runtime (movePc (R.T.st k.1) cl.pos.val) .hasMapFields args =
              .values vs proc' tr' ∧ (R.T.st k'.1).m.regs P.arch.retReg = 1) ∨
           (∃ e proc' tr', MachEv.evalMapPrim P.runtime (movePc (R.T.st k.1) cl.pos.val) .hasMapFields args =
              .failed e proc' tr' ∧ (R.T.st k'.1).m.regs P.arch.retReg = 0)) := by
        rcases hprim_arms with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, hrest⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · rw [isCode] at h; simp [MachEv.primGetException] at h
        · rw [isCode] at h; simp [MachEv.primReRaise] at h
        · rw [isCode] at h; simp [MachEv.primIsFunctionArity] at h
        · dsimp only at hrest; rw [harg2] at hrest; exact ⟨hrest.1, hrest.2.2⟩
        · rw [isCode] at h; simp [MachEv.primMapGetElements] at h
        · rw [isCode] at h; simp [MachEv.primMapPutAssoc] at h
        · rw [isCode] at h; simp [MachEv.primMapPutExact] at h
        · rw [isCode] at h; simp [MachEv.primUpdateRecord] at h
        · rw [isCode] at h; simp [MachEv.primNifStart] at h
      obtain ⟨hn1M, args, hargs, hout⟩ := hbranch
      have hvs_eq : vsM = args := by
        have hnotRaw : ∀ (j : Nat) (u : BeamcCore.Opt.ssa.ValId), usM.val[j]? = some u →
            ¬ BeamcProofs.SsaSym.Ext.RawId (P.X g).f u :=
          fun j u hu => QM.raw.row sbM (List.mem_of_getElem? QM.hb) _ (List.mem_of_getElem? QM.hk)
            (by rintro _ _ _ h; injection h with _ hp _; rcases hmap_op with rfl | rfl | rfl | rfl <;> cases hp)
            u (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands,
              List.mem_of_getElem? hu])
        have hxrM : usM.val.length ≤ abiReal.xRegs := by
          obtain ⟨_, hxw, -⟩ := BM.words
          have hle := xreg_words_ok_le hxw
          have hctx : abi.CTX_X_REG_COUNT.val = abiReal.xRegs := by
            unfold abi.CTX_X_REG_COUNT abiReal; rfl
          rw [hlenM]; exact hctx ▸ hle
        refine map_args_eq (h := heapView (P.X g).arch (P.X g).prog (movePc (R.T.st k.1) cl.pos.val))
          (X := P.X g) (σt := movePc (R.T.st k.1) cl.pos.val) (mabi := abiReal)
          (QM.words vsM hallTyM hreadsM) hnotRaw hreadsM ?_ hxrM (eA.trans x86)
        rw [hlenM, eA, eP]; exact hargs
      subst hvs_eq
      obtain ⟨bv, hret_bv, hstep_bv⟩ : ∃ bv : Bool,
          (R.T.st k'.1).m.regs P.arch.retReg = (if bv then 1 else 0) ∧
          ∃ σ', FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next [] σ' ∧
            ExcLand (P.X g) (.Prim dsM popM usM flM) σ1 σ'
              [if boxedM then FullVal.atom (if bv then BeamcProofs.Spec.atomTrue else BeamcProofs.Spec.atomFalse)
               else FullVal.bool bv] ∧
            ProcKeep σ1 σ' := by
        have hs1 : FullSsa.step (P.X g).runtime (P.X g).code σ1 =
            FullSsa.exec (P.X g).runtime (P.X g).code σ1
              (BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock (P.X g).f (P.X g).base
                (.test .hasMapFields boxedM)
                (usM.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
                (dsM.val.map (slot (P.X g).entry)) none failM) := by
          rw [hstepM, hwrites_eq, hfl_n, hep_has]
        rcases hout with ⟨vs, proc', tr', heval, hret1⟩ | ⟨e, proc', tr', heval, hret0⟩
        · have heval_s : Prim.eval (P.X g).runtime σ1.currentModule σ1.process .hasMapFields vsM =
              .values vs σ1.process tr' := by
            rw [(S.shared g hg).2.2.2.1]
            exact evalMapPrim_values (proc := σ1.process) (m := σ1.currentModule) (.inl rfl) heval
          have htr_nil : tr' = [] := evalMapPrim_values_trace_nil (.inl rfl) heval
          refine ⟨true, by simpa using hret1, ?_⟩
          have hlen1 : (dsM.val.map (·.val)).length =
              [if boxedM then FullVal.atom BeamcProofs.Spec.atomTrue else FullVal.bool true].length := by simp [hd1]
          have hexec : ∃ σ', FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next [] σ' ∧
              σ'.currentModule = σ1.currentModule ∧ σ'.frame.point.pc = σ1.frame.point.pc + 1 ∧
              σ'.frame.regs = BeamcProofs.SsaSym.Ext.writesOf (P.X g).entry dsM.val
                [if boxedM then FullVal.atom BeamcProofs.Spec.atomTrue else FullVal.bool true] σ1.frame.regs ∧
              ProcKeep σ1 σ' := by
            rw [hs1]
            obtain ⟨d0, hd0⟩ := List.length_eq_one_iff.mp hd1
            refine ⟨{ σ1 with frame := { σ1.frame with
              point := { σ1.frame.point with pc := σ1.frame.point.pc + 1 }
              regs := σ1.frame.regs.write (slot (P.X g).entry d0)
                (if boxedM then FullVal.atom BeamcProofs.Spec.atomTrue else FullVal.bool true) } },
              ?_, rfl, rfl, by simp [BeamcProofs.SsaSym.Ext.writesOf, hd0], ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩⟩
            unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock
            split <;> simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive, FullSsa.exec,
              FullSsa.execExt, FullSsa.execExtPrimitive, FullSsa.execPrim, hreadsM,
              FullSsa.ExtPrim.eval, heval_s, htr_nil, hd0, hlen1, FullSsa.bindResults,
              State.advance, State.withRegs, State.atPc]
          obtain ⟨σ', hs', hmd', hpc', hreg', hpk'⟩ := hexec
          exact ⟨σ', hs', ⟨⟨_, _, _, _, rfl, by simp [hpop_eq]⟩,
            hmd', hpc', safeFrom_next hsafe1 (BeamcProofs.Top.resumeStep_next hs'),
            by simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations, hd1], hreg'⟩, hpk'⟩
        · have heval_s : Prim.eval (P.X g).runtime σ1.currentModule σ1.process .hasMapFields vsM =
              .failed e σ1.process tr' := by
            rw [(S.shared g hg).2.2.2.1]
            exact evalMapPrim_failed (proc := σ1.process) (m := σ1.currentModule) (.inl rfl) heval
          have htr_nil : tr' = [] := evalMapPrim_trace_nil (.inl rfl) heval
          refine ⟨false, by simpa using hret0, ?_⟩
          have hlen1 : (dsM.val.map (·.val)).length =
              [if boxedM then FullVal.atom BeamcProofs.Spec.atomFalse else FullVal.bool false].length := by simp [hd1]
          have hexec : ∃ σ', FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next [] σ' ∧
              σ'.currentModule = σ1.currentModule ∧ σ'.frame.point.pc = σ1.frame.point.pc + 1 ∧
              σ'.frame.regs = BeamcProofs.SsaSym.Ext.writesOf (P.X g).entry dsM.val
                [if boxedM then FullVal.atom BeamcProofs.Spec.atomFalse else FullVal.bool false] σ1.frame.regs ∧
              ProcKeep σ1 σ' := by
            rw [hs1]
            obtain ⟨d0, hd0⟩ := List.length_eq_one_iff.mp hd1
            refine ⟨{ σ1 with frame := { σ1.frame with
              point := { σ1.frame.point with pc := σ1.frame.point.pc + 1 }
              regs := σ1.frame.regs.write (slot (P.X g).entry d0)
                (if boxedM then FullVal.atom BeamcProofs.Spec.atomFalse else FullVal.bool false) } },
              ?_, rfl, rfl, by simp [BeamcProofs.SsaSym.Ext.writesOf, hd0], ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩⟩
            unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock
            split <;> simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive, FullSsa.exec,
              FullSsa.execExt, FullSsa.execExtPrimitive, FullSsa.execPrim, hreadsM,
              FullSsa.ExtPrim.eval, heval_s, htr_nil, hd0, hlen1, FullSsa.bindResults,
              State.advance, State.withRegs, State.atPc]
          obtain ⟨σ', hs', hmd', hpc', hreg', hpk'⟩ := hexec
          exact ⟨σ', hs', ⟨⟨_, _, _, _, rfl, by simp [hpop_eq]⟩,
            hmd', hpc', safeFrom_next hsafe1 (BeamcProofs.Top.resumeStep_next hs'),
            by simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations, hd1], hreg'⟩, hpk'⟩
      obtain ⟨σ', hs1, land1, pk1⟩ := hstep_bv
      have fE : (R.T.st k'.1).func = g := cb.func.trans fk
      have land : Landed R g k k' := landed_next r.B r.frames r.pc S.thunk F.table S.shared
        (cutLabels_of (S.facts g hg) F.entry) hg hop he br A hcal (by rintro (h | h | h) <;> cases h) next
        (fun j' _ h => by
          rintro ⟨cal, h1, -, h2, -⟩; rw [h] at h1 h2
          cases Option.some.inj (hcal'.symm.trans h1); rw [sem] at h2
          rcases h2 with h2 | ⟨_, _, ho, hy⟩
          · cases h2
          · have ho : P.prog.opAt (R.T.st k.1).func cl.pos.val = _ := ho
            rw [fk, hopP] at ho; cases ho; rcases hy with e | e | e | e <;> cases e)
        (fun sp h => by rw [hcop] at h; cases h)
        (fun h => by
          obtain ⟨r1d, hr1d, hdescd⟩ := BM.desc
          exact noFail_hasMapFields fE cb.pc (cl.atOp.trans (congrArg some hcop)) hr1d hdescd h)
      have trav' : R.ATrav k0 (i + 1) (k'.1, 0) := by
        rw [← hk0]
        exact atrav_next S r hg hop trav ep hI hp hx hl arm he ⟨land.stub, land.func, land.prop, land.window⟩ fk cb.frames
      have named : n0 ≠ opt_verify.seg.NONE := by
        rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨s', n', h, hn⟩
        · cases h.symm.trans hopP
        · cases h.symm.trans hopP
        · cases Option.some.inj (h.symm.trans hopP)
          exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
      have hdt_bool : ∀ d, d ∈ dsM.val → (P.X g).f.val_types.val[d.val]? = some .Bool :=
        hboolM hpop_eq
      have hres_bool : boxedM = false := by
        cases hds : dsM.val with
        | nil => rw [hds] at hd1; cases hd1
        | cons d rest =>
          cases rest with
          | cons _ _ => rw [hds] at hd1; cases hd1
          | nil =>
            have hdb : (P.X g).f.val_types.val[d.val]? = some .Bool := hdt_bool d (by rw [hds]; simp)
            rw [hds] at hbrM
            simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.boolRep, hdb, Option.some.injEq] at hbrM
            exact hbrM.symm
      have tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
          (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2
            step op imm args cl),
          (CallTgt (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g)
            σs (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2
            st2 cur2 ∧
          ∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
            HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1) ∧
            RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) ∧
          ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
            CallEnd (P.X g) (wArena ar2) (heapView (P.X g).arch (P.X g).prog (R.T.st k'.1))
              (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) st2 bar.results.val
              σ1 σ' := by
        intro pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args H
        obtain ⟨_, a2, ha2⟩ := barrier_at H.iter
        obtain ⟨code2, n2, imm2, xs2, ro2, B2⟩ : ∃ code2 n2 imm2 xs2 ro2,
            MapPrimStep (P.W g) cl a2 code2 n2 imm2 xs2 ro2 := by
          rcases prim_step (F.table.inv ci H.hs) (F.table.noErr ci H.hs) H.call hcop ha2 (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd) (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with
            ⟨codeP2, _, _, _, _, _, BP2⟩ | h
          · exfalso
            by_cases hFP2 : codeP2 = 24#u32 ∨ codeP2 = 25#u32 ∨ codeP2 = 27#u32
            · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hflt', -⟩ := prim_float_pair R0 S hg H hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha2 BP2 hFP2
              obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
              rw [eσ] at Q'
              obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
              have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
              injection e with _ epop
              rcases hflt' with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, ⟨_, _, rfl, -⟩, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
            · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hcase', -, -⟩ := prim_pair R0 S hg H hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha2 BP2 ⟨fun h => hFP2 (.inl h), fun h => hFP2 (.inr (.inl h)), fun h => hFP2 (.inr (.inr h))⟩
              obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
              rw [eσ] at Q'
              obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
              have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
              injection e with _ epop
              rcases hcase' with ⟨-, ⟨_, _, _, rfl, -⟩, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
          · exact h
        have ec2 : code2 = 8#u32 := by
          obtain ⟨r1a, h1a, d1a⟩ := BM.desc
          obtain ⟨r1b, h1b, d1b⟩ := B2.desc
          obtain rfl := Option.some.inj (h1a.symm.trans h1b)
          have e := d1a.symm.trans d1b
          simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at e
          exact e.1.symm
        subst ec2
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hput2, -⟩ :=
          map_prim_core R0 S hg H.path.2.1 H.tgt H.hpc H.hs H.iter H.event H.body (BeamcProofs.RouteB.Checker.CallHomes.bar_at H).2.1 H.facts H.noNew
            H.call hcop al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha2 B2
        obtain ⟨resTy, nmd⟩ := hput2 (.inl rfl) _ H.path.2.2.1 H.facts2.2.2.1
        have resB : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
            ar.nodes.val[r.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Bool := by
          simpa using resTy
        have BA := map_prim_answer_has G H.hs ha2 rfl B2
        obtain ⟨arX, ws0, arY, ar3, -, hw2, hcr2, gA2⟩ := B2.writes
        rw [if_pos rfl] at hw2
        obtain ⟨hcc2, hws2, -⟩ := hw2
        have onlyR : BeamcProofs.CertCheck.BarRetReg.OnlyRets [UScalar.cast .U32 (P.W g).p0.ri.cret] a2.writes.val := by
          rw [← hws2]
          exact BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc2
        have ops : CallOp cl.op := .inl ⟨.Prim, n0, hcop, .inr trivial⟩
        obtain ⟨pc, seenB⟩ := back_at S hg frame H ops (.inr ⟨_, hcop⟩) ha2 BA cb
        obtain ⟨_, hii2, -, -⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.iter_args H.iter ha2 B2.kind
        have notMap := map_notMap_of_ne (op := op) B2 hii2 (by decide : (8#u32) ≠ 11#u32)
        have T := barTgt_at_ty (ty := .Bool) R0 CutStepGlue.gcGrows S r x86 hg G BF hmf frame epo pwo H (.inr ⟨_, hcop⟩) named ha2 BA
          (Nat.le_of_lt hlt) hin' trav' pc cb (cb.rootsMove coll) (by rw [seenB]) rfl rfl (onlyR.places _)
          (by rintro _ ⟨q, -, rfl⟩; rfl)
          (by rintro _ ⟨q, hq, rfl⟩
              have hq' := List.mem_singleton.mp hq; subst hq'
              refine .inr (.inr ⟨bv, ?_, nmd, fun bar hb r hr u hu _ => resB bar hb r hr u hu⟩)
              simp only [BeamcProofs.CertCheck.RetWord.wordAt, Reads.ofState]
              rw [show (UScalar.cast .U32 (P.W g).p0.ri.cret).val = P.arch.retReg from by
                rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
                · exact S.prod.cret g
                · rw [S.prod.cret g, x86]; decide]
              exact hret_bv)
          (by rintro off ⟨q, -, h⟩; cases h)
          (fun bar hb q hq u hu => .inr (resB bar hb q hq u hu))
          (BeamcProofs.CertCheck.NoFresh.noFresh_of_accepted_notMap R0 CutStepGlue.gcGrows H.path.2.2.1 H.path.2.1 H.tgt
            H.hpc H.hs (F.fwd ci H.hs) H.iter H.event H.facts2 notMap)
          (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_rt S cs hereS fk hopP)
        refine ⟨T, fun bar hbar => .inr ?_⟩
        rw [seenB]
        obtain ⟨Zn, vn, npin, coh, -, -, -, ⟨pf, al⟩, -⟩ := id H.body
        have ba := (stop_coh (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) H.iter H.facts
          H.noNew coh).1
        have hkey_has : ∃ key, certcheck_mach.path_check.barrier_key (.Prim dsM popM usM flM) = ok (some key) := by
          rw [hfl_n, hpop_eq]
          obtain ⟨kp, hkp⟩ := prim_key_ok_8
          have hlen1 : Slice.len dsM.deref = 1#usize := by apply UScalar.eq_of_val_eq; simpa [Slice.length] using hd1
          have hdefs : certcheck_mach.path_check.prim_defs_ok dsM.deref .HasMapFields usM.deref false = ok true := by
            unfold certcheck_mach.path_check.prim_defs_ok
            simp only [hkp, bind_ok]
            change (do let o ← mach_verify.linear.table.prim_row 8#u32; _) = ok true
            simp only [prim_row_8, hlen1, lift, bind_ok, Bool.false_eq_true, ite_false, ite_true]
            unfold core.slice.Slice.is_empty
            have hne : usM.val.length ≠ 0 := by omega
            simp [Slice.len, hne]
          have hqk : certcheck_mach.path_check.prim_query_key .HasMapFields = ok (some kp) := by
            unfold certcheck_mach.path_check.prim_query_key
            simp only [hkp, bind_ok]
            change (do let o ← mach_verify.linear.table.prim_row 8#u32; _) = ok (some kp)
            simp only [prim_row_8, bind_ok]
          refine ⟨(mach_verify.linear.table.BAR_PRIM, kp, usM), ?_⟩
          unfold certcheck_mach.path_check.barrier_key
          simp [hdefs, hqk, certcheck_mach.path_check.B_PRIM, mach_verify.linear.table.BAR_PRIM]
          rw [clone_valId_vec, bind_ok]
        obtain ⟨keyHas, hkeyHas⟩ := hkey_has
        refine .inl ⟨_, _, _, _, keyHas, QM.hb, QM.hk, hkeyHas, QM.pc,
          ⟨[if boxedM then FullVal.atom (if bv then BeamcProofs.Spec.atomTrue else BeamcProofs.Spec.atomFalse)
            else FullVal.bool bv], land1, fun j0 d q v0 hd hq hv => ?_⟩,
          fun ds pa t h => by injection h with _ epop; cases hpop_eq.symm.trans epop⟩
        have hj0 : j0 = 0 := by have h := (List.getElem?_eq_some_iff.mp hv).1; simp at h; omega
        subst hj0
        obtain rfl := Option.some.inj hv
        have hd' : d ∈ dsM.val := by
          simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using List.mem_of_getElem? hd
        have hstp_a2 : ((P.X g).segs.val[ci.val]'H.hs).steps.val[step.val]? = some a2 := by
          obtain ⟨est, -⟩ := barrier_at H.iter
          rw [← est] at ha2; exact ha2
        have hbar_len : bar.results.val.length = 1 := by
          obtain ⟨_, _, res, _, _, -, hfin, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish H.event
          have heq : bar = { step, op, imm, args, results := res, epoch := st.epoch } := by
            rw [hbars] at hbar
            exact Option.some.inj (hbar.symm.trans List.getElem?_concat_length)
          obtain ⟨st1, hfin, -, -⟩ := hfin
          obtain ⟨hlen, -⟩ := BeamcProofs.CertCheck.BarrierSorted.results_at' R0 hfin ba.1 hstp_a2
          have hle : bar.results.val.length ≤ 1 := by
            rw [heq]
            dsimp only
            rw [BeamcProofs.Ssa.deref_val] at hlen
            rw [hlen, ← hws2]
            exact (callClobbers_valued_le hcc2).trans (by simp)
          have hge : 1 ≤ bar.results.val.length := by
            have := (List.getElem?_eq_some_iff.mp hq).1; omega
          omega
        have hbar_one : bar.results.val = [q] := by
          obtain ⟨r0, hr0⟩ := List.length_eq_one_iff.mp hbar_len
          simp [hr0] at hq
          rw [hr0, hq]
        have hheld := BeamcProofs.CertCheck.RetWord.result_held H.hs H.hpc H.tgt H.iter H.event H.facts2 ba
          (fun stp h => by
            cases Option.some.inj (hstp_a2.symm.trans h)
            exact onlyR.noMem) hbar (t := q) (by rw [hbar_one]; simp)
        obtain ⟨qreg, hqreg⟩ := hheld
        have hword := BeamcProofs.CertCheck.CallRet.call_held R0 CutStepGlue.gcGrows H.path.2.2.1 H.tgt H.hpc H.hs
          (F.fwd ci H.hs) H.iter H.event H.facts2 ba
          (pendFree_stop R0 H.iter coh.1 pf)
          (cret := UScalar.cast .U32 (P.W g).p0.ri.cret)
          (fun stp h => by
            cases Option.some.inj (hstp_a2.symm.trans h)
            exact onlyR)
          (R' := Reads.ofState (R.T.st k'.1).m) (ret := (R.T.st k'.1).m.regs P.arch.retReg)
          (by rw [show (UScalar.cast .U32 (P.W g).p0.ri.cret).val = P.arch.retReg from by
                rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
                · exact S.prod.cret g
                · rw [S.prod.cret g, x86]; decide]; rfl)
          hbar
          (BeamcProofs.CertCheck.NoFresh.noFresh_of_accepted_notMap R0 CutStepGlue.gcGrows H.path.2.2.1 H.path.2.1 H.tgt
            H.hpc H.hs (F.fwd ci H.hs) H.iter H.event H.facts2 notMap)
        have hnotRawD : ¬ BeamcProofs.SsaSym.Ext.RawId (P.X g).f d := by
          intro hrw
          have here : Defines (P.X g).f d bM (some kbM) := ⟨sbM, _, QM.hb, QM.hk, hd'⟩
          cases hrw with
          | @get blk2 ds2 ar2 x2 _ hb2 hi2 hv2 =>
            obtain ⟨b2, hb2'⟩ := List.getElem?_of_mem hb2
            obtain ⟨k2, hk2⟩ := List.getElem?_of_mem hi2
            have there : Defines (P.X g).f d b2 (some k2) := ⟨blk2, _, hb2', hk2, List.mem_of_getElem? hv2⟩
            obtain ⟨eb, ek⟩ := Defines.unique QM.uniq here there
            cases ek; subst eb
            obtain rfl := Option.some.inj (QM.hb.symm.trans hb2')
            have e := Option.some.inj (QM.hk.symm.trans hk2)
            injection e with _ epop _
            cases hpop_eq.symm.trans epop
          | param _ _ ht _ hp _ =>
            have there : Defines (P.X g).f d _ none := ⟨_, ht, List.mem_of_getElem? hp⟩
            cases (Defines.unique QM.uniq here there).2
        refine ⟨.Bool, .reg qreg, .bool bv, hdt_bool d hd', hqreg, ?_, fun _ => by simp [hres_bool], fun h => absurd h hnotRawD⟩
        show LaneRepr _ .Bool ((R.T.st k'.1).m.regs qreg) (.bool bv)
        have hw := hword q hbar_one qreg hqreg
        dsimp only [Reads.ofState] at hw
        rw [hw, hret_bv]; cases bv <;> simp [LaneRepr]
      obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0,
        args0, H0⟩ := bar_here S hg hp hx hl hk hI A ra
      obtain ⟨_, a0, ha0⟩ := barrier_at H0.iter
      obtain ⟨code0, n0', imm0', xs0', ro0', B0⟩ : ∃ code0 n0' imm0' xs0' ro0',
          MapPrimStep (P.W g) cl a0 code0 n0' imm0' xs0' ro0' := by
        rcases prim_step (F.table.inv ci0 H0.hs) (F.table.noErr ci0 H0.hs) H0.call hcop ha0 (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd) (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with
          ⟨codeP0, _, _, _, _, _, BP0⟩ | h
        · exfalso
          by_cases hFP0 : codeP0 = 24#u32 ∨ codeP0 = 25#u32 ∨ codeP0 = 27#u32
          · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hflt', -⟩ := prim_float_pair R0 S hg H0 hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 BP0 hFP0
            obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
            rw [eσ] at Q'
            obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
              (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
            have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
            injection e with _ epop
            rcases hflt' with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, ⟨_, _, rfl, -⟩, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
          · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hcase', -, -⟩ := prim_pair R0 S hg H0 hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 BP0 ⟨fun h => hFP0 (.inl h), fun h => hFP0 (.inr (.inl h)), fun h => hFP0 (.inr (.inr h))⟩
            obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
            rw [eσ] at Q'
            obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
              (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
            have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
            injection e with _ epop
            rcases hcase' with ⟨-, ⟨_, _, _, rfl, -⟩, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
        · exact h
      have ec0 : code0 = 8#u32 := by
        obtain ⟨r1a, h1a, d1a⟩ := BM.desc
        obtain ⟨r1b, h1b, d1b⟩ := B0.desc
        obtain rfl := Option.some.inj (h1a.symm.trans h1b)
        have e := d1a.symm.trans d1b
        simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at e
        exact e.1.symm
      subst ec0
      have BA0 := map_prim_answer_has G H0.hs ha0 rfl B0
      have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
        obtain ⟨_, _, _, hcr0, -⟩ := BA0.roots
        have fr0 := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr0 BA0.noNone
          fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
        rw [x86] at fr0
        exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H0 ha0 BA0.kind BA0.col fr0
      have free1 : σ1.frame.caught = none := free_mapPrim QM hmap_op (by
        rw [(S.shared g hg).2.2.2.2.1]
        exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk)
      have freeE : σ'.frame.caught = none := by
        cases hc : σ'.frame.caught with
        | none => rfl
        | some x => exact absurd (free1.symm.trans (pk1.caught x hc)) (by simp)
      exact .returned land (homeCsr P.arch P.prog (R.T.st k'.1))
        (runs_prim R0 S hg hI H0 (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) nfa run stop QM.hb QM.hk QM.pc hs1 rfl (hev.trans htr)
          (stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inr sem) sat stack (pk.trans pk1) freeE) tgt)
        fun ent => entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcal' next sat homes
          (fun h => by rw [coll] at h; cases h) stack.2.1 ent
    have get_case : codeM = 11#u32 ∧ popM = .MapGetElements ∧ 2 ≤ usM.val.length ∧
        dsM.val.length = usM.val.length - 1 →
        RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
          (movePc (R.T.st k.1) cl.pos.val) := by
      rintro ⟨rfl, hpop_eq, hus2, hdlen⟩
      have hep_get : epM = .reference .getMapElements := by
        rcases hepM with ⟨h, -⟩ | ⟨-, he⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · cases hpop_eq.symm.trans h
        · exact he
        · cases hpop_eq.symm.trans h
        · cases hpop_eq.symm.trans h
      have harg2_mod : (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 2).toNat % MachEv.primBranchOnlyFlag = nM.val ∧
          2 ≤ nM.val ∧ nM.val ≤ 65535 := by
        obtain ⟨r2, kcnt, hr2, hcnt, hkc⟩ := BM.count
        rw [if_pos rfl] at hkc
        obtain ⟨j0, hj0, str, main⟩ := C.count r2 kcnt hr2 hcnt
        obtain ⟨ms, lr, hm, _⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
          (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
          (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
          (fun l h => by rw [cl.atOp, hcop] at h; cases h)
          (cs.run.noPoll_at_of (op := cl.op) (by simp [MachEv.Prog.opAt, (S.facts g hg).code, cl.atOp]) (by rw [hcop]; simp))
        rw [hsj] at hm
        have d := main ms lr
        rw [← hm] at d
        have hk_mod : kcnt.bv.toNat % 2 ^ 32 = nM.val := hkc.1
        rw [d]; exact ⟨by rw [MachEv.primBranchOnlyFlag]; exact hk_mod, hkc.2.1, hkc.2.2⟩
      obtain ⟨harg2_n, hn2, hnmax⟩ := harg2_mod
      have hbranch :
          ∃ args, MachEv.xArgsRepr P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) nM.val args ∧
          ((∃ vs proc' tr', MachEv.evalMapPrim P.runtime (movePc (R.T.st k.1) cl.pos.val) .getMapElements args =
              .values vs proc' tr' ∧ vs.length = nM.val - 1 ∧ (R.T.st k'.1).m.regs P.arch.retReg = 1 ∧
              MachEv.xArgsRepr P.arch abiReal P.prog (R.T.st k'.1) (nM.val - 1) vs) ∨
           (∃ e proc' tr', MachEv.evalMapPrim P.runtime (movePc (R.T.st k.1) cl.pos.val) .getMapElements args =
              .failed e proc' tr' ∧ (R.T.st k'.1).m.regs P.arch.retReg = 0 ∧
              ((¬(((P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 2).toNat / MachEv.primBranchOnlyFlag) % 2 = 1)) →
                MachEv.ExcOf P.arch abiReal P.prog (R.T.st k'.1) e))) := by
        rcases hprim_arms with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, hrest⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · rw [isCode] at h; cases h
        · rw [isCode] at h; cases h
        · rw [isCode] at h; cases h
        · rw [isCode] at h; cases h
        · dsimp only at hrest; rw [harg2_n] at hrest; exact hrest.2.2
        · rw [isCode] at h; cases h
        · rw [isCode] at h; cases h
        · rw [isCode] at h; cases h
        · rw [isCode] at h; cases h
        · rw [isCode] at h; cases h
        · rw [isCode] at h; cases h
        · rw [isCode] at h; cases h
      obtain ⟨args, hargs, hout⟩ := hbranch
      have hvs_eq : vsM = args := by
        have hnotRaw : ∀ (j : Nat) (u : BeamcCore.Opt.ssa.ValId), usM.val[j]? = some u →
            ¬ BeamcProofs.SsaSym.Ext.RawId (P.X g).f u :=
          fun j u hu => QM.raw.row sbM (List.mem_of_getElem? QM.hb) _ (List.mem_of_getElem? QM.hk)
            (by rintro _ _ _ h; injection h with _ hp _; rcases hmap_op with rfl | rfl | rfl | rfl <;> cases hp)
            u (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands,
              List.mem_of_getElem? hu])
        have hxrM : usM.val.length ≤ abiReal.xRegs := by
          obtain ⟨_, hxw, -⟩ := BM.words
          have hle := xreg_words_ok_le hxw
          have hctx : abi.CTX_X_REG_COUNT.val = abiReal.xRegs := by
            unfold abi.CTX_X_REG_COUNT abiReal; rfl
          rw [hlenM]; exact hctx ▸ hle
        refine map_args_eq (h := heapView (P.X g).arch (P.X g).prog (movePc (R.T.st k.1) cl.pos.val))
          (X := P.X g) (σt := movePc (R.T.st k.1) cl.pos.val) (mabi := abiReal)
          (QM.words vsM hallTyM hreadsM) hnotRaw hreadsM ?_ hxrM (eA.trans x86)
        rw [hlenM, eA, eP]; exact hargs
      obtain ⟨r2b, kb, hr2b, hcntb, hbo⟩ := BM.branchOnly rfl
      cases hflM_eq : flM with
      | none =>
        have hbo0 : (kb.val / 2 ^ 32) % 2 = 0 ∧ ∃ ar1 ws0 ar2 ar3, Grows cl.arB ar1 ∧
            mach_verify.segprod.call_clobbers cl.pB ar1 (Array.to_slice (Std.Array.empty Std.U32)) = ok (ws0, ar2) ∧
            (∃ l imm, BeamcProofs.RouteB.Checker.RetSiteOf.CheckAt (P.W g).p0 (P.W g).mf cl.pos l ∧
              (P.W g).mf.ops.val[cl.pos.val + 1]? = some (.CmpRI (P.W g).p0.ri.cret imm) ∧
              ∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok 0#u64) ∧
            ∃ nr, nM - 1#u32 = ok nr ∧ mach_verify.segprod.xreg_results ar2 ws0 nr = ok (aM.writes, ar3) := by
          rcases hbo with ⟨h1, _⟩ |
            ⟨h0, ar1, ws0, ar2, ar3, g1, hcc, hchk, hxr_rest⟩
          · exfalso
            obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0,
              args0, H0⟩ := bar_here S hg hp hx hl hk hI A ra
            obtain ⟨_, a0, ha0⟩ := barrier_at H0.iter
            obtain ⟨code0, n0', imm0', xs0', ro0', B0⟩ : ∃ code0 n0' imm0' xs0' ro0',
                MapPrimStep (P.W g) cl a0 code0 n0' imm0' xs0' ro0' := by
              rcases prim_step (F.table.inv ci0 H0.hs) (F.table.noErr ci0 H0.hs) H0.call hcop ha0 (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd) (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with
                ⟨codeP0, _, _, _, _, _, BP0⟩ | h
              · exfalso
                by_cases hFP0 : codeP0 = 24#u32 ∨ codeP0 = 25#u32 ∨ codeP0 = 27#u32
                · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hflt', -⟩ := prim_float_pair R0 S hg H0 hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 BP0 hFP0
                  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
                  rw [eσ] at Q'
                  obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
                  have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
                  injection e with _ epop
                  rcases hflt' with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, ⟨_, _, rfl, -⟩, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
                · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hcase', -, -⟩ := prim_pair R0 S hg H0 hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 BP0 ⟨fun h => hFP0 (.inl h), fun h => hFP0 (.inr (.inl h)), fun h => hFP0 (.inr (.inr h))⟩
                  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
                  rw [eσ] at Q'
                  obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
                  have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
                  injection e with _ epop
                  rcases hcase' with ⟨-, ⟨_, _, _, rfl, -⟩, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
              · exact h
            have ec0 : code0 = 11#u32 := by
              obtain ⟨r1a, h1a, d1a⟩ := BM.desc
              obtain ⟨r1b, h1b, d1b⟩ := B0.desc
              obtain rfl := Option.some.inj (h1a.symm.trans h1b)
              have e := d1a.symm.trans d1b
              simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at e
              exact e.1.symm
            subst ec0
            have hn0_eq : n0' = nM := by
              obtain ⟨r2a, ka, ha, hca, hkca⟩ := BM.count
              obtain ⟨r2b', kb', hb', hcb', hkcb'⟩ := B0.count
              rw [if_pos rfl] at hkca hkcb'
              obtain rfl := Option.some.inj (ha.symm.trans hb')
              obtain rfl := Option.some.inj (Result.ok_injective (hca.symm.trans hcb'))
              exact UScalar.eq_of_val_eq (hkcb'.1.symm.trans hkca.1)
            obtain ⟨r20, k0b, hr20, hcnt0, hbo0'⟩ := B0.branchOnly rfl
            obtain rfl := Option.some.inj (hr2b.symm.trans hr20)
            obtain rfl := Option.some.inj (Result.ok_injective (hcntb.symm.trans hcnt0))
            rcases hbo0' with ⟨-, ar10, ws00, ar20, ar30, g10, hcc0, nr0, hnr0, hxr0, hcr0, gA0⟩ | ⟨h0', -⟩
            · have hnr0_val : nr0.val = nM.val - 1 := by
                have f := UScalar.sub_equiv n0' 1#u32; rw [hnr0] at f; simp at f; rw [hn0_eq] at f; omega
              have hnr0_le : nr0.val ≤ 16 := by
                obtain ⟨ar1', hxw', -⟩ := BM.words
                have h1w := xreg_words_ok_le hxw'
                have c16 : abi.CTX_X_REG_COUNT.val = 16 := by unfold abi.CTX_X_REG_COUNT; rfl
                omega
              obtain ⟨_, _, _, _, _, _, _, _, _, run0, -, stop0, -, Q0, -, -, -, -, -, resLen0, -⟩ :=
                map_prim_core R0 S hg H0.path.2.1 H0.tgt H0.hpc H0.hs H0.iter H0.event H0.body
                  (BeamcProofs.RouteB.Checker.CallHomes.bar_at H0).2.1 H0.facts H0.noNew H0.call hcop al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 B0
              obtain ⟨eσ0, -⟩ := sil_det run0 run stop0 stop
              rw [eσ0] at Q0
              obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q0.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q0.hk).1) (QM.pc.symm.trans Q0.pc)
              have eQ := Option.some.inj (QM.hk.symm.trans Q0.hk)
              injection eQ with eds epop _ efl
              have hbar0_ex : ∃ bar0, ps0.bars.val[psT0.bars.val.length]? = some bar0 := by
                obtain ⟨_, _, _, -, -, -, -, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish H0.event
                exact ⟨_, by rw [hbars, List.getElem?_append_right le_rfl]; simp only [Nat.sub_self, List.getElem?_cons_zero]; rfl⟩
              obtain ⟨bar0, hbar0⟩ := hbar0_ex
              have hlen_src := resLen0 (epop ▸ hpop_eq) _ H0.path.2.2.1 H0.facts2.2.2.1 bar0 hbar0
              rw [← efl, hflM_eq, ← eds] at hlen_src
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlen_src
              have hret_len := (xreg_ret_onlyPlaces hnr0_le H0 R0 S hg ha0 hcc0 hxr0 rfl hcr0 gA0).2
              have hlen_tgt := (hret_len bar0 hbar0).1
              omega
            · omega
          · obtain ⟨nr, hnr, hxr, -, -⟩ := hxr_rest
            exact ⟨h0, ar1, ws0, ar2, ar3, g1, hcc, hchk, nr, hnr, hxr⟩
        obtain ⟨hbo_z, _, _, _, _, _, _, hchk, nrM, hnrM, _⟩ := hbo0
        have harg2_bo : ¬(((P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 2).toNat / MachEv.primBranchOnlyFlag) % 2 = 1) := by
          obtain ⟨j0, hj0, str, main⟩ := C.count r2b kb hr2b hcntb
          obtain ⟨ms, lr, hm, _⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
            (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
            (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
            (fun l h => by rw [cl.atOp, hcop] at h; cases h)
            (cs.run.noPoll_at_of (op := cl.op) (by simp [MachEv.Prog.opAt, (S.facts g hg).code, cl.atOp]) (by rw [hcop]; simp))
          rw [hsj] at hm
          have d := main ms lr
          rw [← hm] at d
          rw [d]
          have : kb.bv.toNat / 2 ^ 32 % 2 = 0 := hbo_z
          rw [MachEv.primBranchOnlyFlag, this]; exact by omega
        rcases hout with ⟨vs, proc', tr', heval, hvslen, hret1, hreps⟩ | ⟨e, proc', tr', heval, hret0, hexc⟩
        · -- `.values vs`: normal return with `nM - 1` `.Term`s in `x_regs[0..nM-2]`
          have eR : (P.X g).runtime = P.runtime := (S.shared g hg).2.2.2.1
          have htr_nil_v : tr' = [] := evalMapPrim_values_trace_nil (by simp) heval
          have heval_s : Prim.getMapElements.eval (P.X g).runtime σ1.currentModule σ1.process vsM =
              .values vs σ1.process [] :=
            htr_nil_v ▸ evalMapPrim_values (by simp) (eR.symm ▸ hvs_eq ▸ heval)
          have hds_vs : dsM.val.length = vs.length := by rw [hdlen, hlenM, hvslen]
          have hs1_block : FullSsa.step (P.X g).runtime (P.X g).code σ1 =
              FullSsa.exec (P.X g).runtime (P.X g).code σ1
                (BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock (P.X g).f (P.X g).base
                  (.reference .getMapElements)
                  (usM.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
                  (dsM.val.map (slot (P.X g).entry)) none failM) := by
            rw [hstepM, hwrites_eq, hep_get, hflM_eq]
          obtain ⟨σ', hs1, hmd', hpc', hreg', hpk'⟩ :
              ∃ σ', FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next [] σ' ∧
                σ'.currentModule = σ1.currentModule ∧ σ'.frame.point.pc = σ1.frame.point.pc + 1 ∧
                σ'.frame.regs = BeamcProofs.SsaSym.Ext.writesOf (P.X g).entry dsM.val vs σ1.frame.regs ∧
                ProcKeep σ1 σ' := by
            rw [hs1_block]
            unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock
            simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive, FullSsa.exec,
              FullSsa.execExtPrimitive, FullSsa.execPrim, hreadsM,
              FullSsa.ExtPrim.eval, heval_s, Option.bind_none]
            have hbr : ∀ (ds0 : List BeamcCore.Opt.ssa.ValId) (vs0 : List FullVal) (regs : RegFile),
                ds0.length = vs0.length →
                FullSsa.bindResults regs (ds0.map (slot (P.X g).entry)) vs0 =
                some (BeamcProofs.SsaSym.Ext.writesOf (P.X g).entry ds0 vs0 regs) := by
              intro ds0 vs0 regs hl
              simp only [FullSsa.bindResults, BeamcProofs.SsaSym.Ext.writesOf]
              rw [if_pos (by simp; exact hl)]
              congr 1
              rw [List.zip_map_left, List.foldl_map]
              rfl
            rw [hbr dsM.val vs σ1.frame.regs hds_vs]
            exact ⟨_, rfl, rfl, rfl, rfl,
              { world := rfl, mailbox := rfl, pid := rfl, stack := rfl, handlers := id, caught := fun _ => id }⟩
          have land1 : ExcLand (P.X g) (.Prim dsM popM usM flM) σ1 σ' vs :=
            ⟨⟨_, _, _, _, rfl, fun _ => hflM_eq⟩, hmd', hpc',
              safeFrom_next hsafe1 (BeamcProofs.Top.resumeStep_next hs1),
              by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hds_vs, hreg'⟩
          have fE : (R.T.st k'.1).func = g := cb.func.trans fk
          have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
          have nf : ¬ AtFail P (R.T.st k'.1) := by
            obtain ⟨l, im, K, o1, i1, e1, e2⟩ := hchk
            have hz : im.bv.signExtend 64 = 0 := (BeamcProofs.CertCheck.SegprodSound.imm_cast_bv e1 e2).symm.trans rfl
            rintro ⟨-, q, l', im', -, -, ho, hr⟩
            have hn : P.prog.opAt g (cl.pos.val + 1) = some (.CmpRI (P.W g).p0.ri.cret im) := by
              simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]; exact o1
            have ho : P.prog.opAt (R.T.st k'.1).func (R.T.st k'.1).m.pc =
                some (.CmpRI (P.W (R.T.st k'.1).func).p0.ri.cret im') := ho
            rw [fE, pE, hn] at ho
            have e' : im = im' := (beamc_core.mach.MachOp.CmpRI.inj (Option.some.inj ho)).2
            rw [← e', hz, hret1] at hr
            exact absurd hr (by decide)
          have land : Landed R g k k' := landed_next r.B r.frames r.pc S.thunk F.table S.shared
            (cutLabels_of (S.facts g hg) F.entry) hg hop he br A hcal (by rintro (h | h | h) <;> cases h) next
            (fun j' _ h => by
              rintro ⟨cal, h1, -, h2, -⟩; rw [h] at h1 h2
              cases Option.some.inj (hcal'.symm.trans h1); rw [sem] at h2
              rcases h2 with h2 | ⟨_, _, ho, hy⟩
              · cases h2
              · have ho : P.prog.opAt (R.T.st k.1).func cl.pos.val = _ := ho
                rw [fk, hopP] at ho; cases ho; rcases hy with e | e | e | e <;> cases e)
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
          have tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
              (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2
                step op imm args cl),
              (CallTgt (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g)
                σs (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2
                st2 cur2 ∧
              ∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
                HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1) ∧
                RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) ∧
              ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
                CallEnd (P.X g) (wArena ar2) (heapView (P.X g).arch (P.X g).prog (R.T.st k'.1))
                  (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) st2 bar.results.val
                  σ1 σ' := by
            intro pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args H
            obtain ⟨_, a2, ha2⟩ := barrier_at H.iter
            obtain ⟨code2, n2, imm2, xs2, ro2, B2⟩ : ∃ code2 n2 imm2 xs2 ro2,
                MapPrimStep (P.W g) cl a2 code2 n2 imm2 xs2 ro2 := by
              rcases prim_step (F.table.inv ci H.hs) (F.table.noErr ci H.hs) H.call hcop ha2 (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd) (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with
                ⟨codeP2, _, _, _, _, _, BP2⟩ | h
              · exfalso
                by_cases hFP2 : codeP2 = 24#u32 ∨ codeP2 = 25#u32 ∨ codeP2 = 27#u32
                · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hflt', -⟩ := prim_float_pair R0 S hg H hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha2 BP2 hFP2
                  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
                  rw [eσ] at Q'
                  obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
                  have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
                  injection e with _ epop _
                  rcases hflt' with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, ⟨_, _, rfl, -⟩, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
                · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hcase', -, -⟩ := prim_pair R0 S hg H hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha2 BP2 ⟨fun h => hFP2 (.inl h), fun h => hFP2 (.inr (.inl h)), fun h => hFP2 (.inr (.inr h))⟩
                  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
                  rw [eσ] at Q'
                  obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
                  have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
                  injection e with _ epop _
                  rcases hcase' with ⟨-, ⟨_, _, _, rfl, -⟩, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
              · exact h
            have ec2 : code2 = 11#u32 := by
              obtain ⟨r1a, h1a, d1a⟩ := BM.desc
              obtain ⟨r1b, h1b, d1b⟩ := B2.desc
              obtain rfl := Option.some.inj (h1a.symm.trans h1b)
              have e := d1a.symm.trans d1b
              simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at e
              exact e.1.symm
            subst ec2
            have BA := map_prim_answer_get G H.hs ha2 rfl B2
            obtain ⟨arX, ws0, arY, ar3, -, hw2, hcr2, gA2⟩ := B2.writes
            rw [if_neg (by decide : (11#u32) ≠ 8#u32), if_pos rfl] at hw2
            obtain ⟨hcc_or2, nr2, hnr2, hxr2⟩ := hw2
            have hnr2_val : nr2.val = nM.val - 1 := by
              have hne : n2 = nM := by
                obtain ⟨r2a, ka, ha, hca, hkca⟩ := BM.count
                obtain ⟨r2b, kb', hb, hcb, hkcb⟩ := B2.count
                rw [if_pos rfl] at hkca hkcb
                obtain rfl := Option.some.inj (ha.symm.trans hb)
                obtain rfl := Option.some.inj (Result.ok_injective (hca.symm.trans hcb))
                exact UScalar.eq_of_val_eq (hkcb.1.symm.trans hkca.1)
              subst hne
              have f := UScalar.sub_equiv n2 1#u32; rw [hnr2] at f; simp at f; omega
            have hnr2_le : nr2.val ≤ 16 := by
              obtain ⟨ar1', hxw', -⟩ := B2.words
              have h1 := xreg_words_ok_le hxw'
              have c16 : abi.CTX_X_REG_COUNT.val = 16 := by unfold abi.CTX_X_REG_COUNT; rfl
              have hne : n2 = nM := by
                obtain ⟨r2a, ka, ha, hca, hkca⟩ := BM.count
                obtain ⟨r2b, kb', hb, hcb, hkcb⟩ := B2.count
                rw [if_pos rfl] at hkca hkcb
                obtain rfl := Option.some.inj (ha.symm.trans hb)
                obtain rfl := Option.some.inj (Result.ok_injective (hca.symm.trans hcb))
                exact UScalar.eq_of_val_eq (hkcb.1.symm.trans hkca.1)
              subst hne; omega
            obtain ⟨hcc2, -⟩ : mach_verify.segprod.call_clobbers cl.pB arX (Array.to_slice (Std.Array.empty Std.U32)) =
                ok (ws0, arY) ∧ True := by
              rcases hcc_or2 with h1 | ⟨h2, -⟩
              · exfalso
                have hret_len := (xreg_ret_onlyPlaces hnr2_le H R0 S hg ha2 h1 hxr2 rfl hcr2 gA2).2
                obtain ⟨_, _, _, _, _, _, _, _, _, runm, -, stopm, -, Qm, -, -, -, -, -, resLenm, -⟩ :=
                  map_prim_core R0 S hg H.path.2.1 H.tgt H.hpc H.hs H.iter H.event H.body
                    (BeamcProofs.RouteB.Checker.CallHomes.bar_at H).2.1 H.facts H.noNew H.call hcop al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha2 B2
                obtain ⟨eσm, -⟩ := sil_det runm run stopm stop
                rw [eσm] at Qm
                obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Qm.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                  (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Qm.hk).1) (QM.pc.symm.trans Qm.pc)
                have eQ := Option.some.inj (QM.hk.symm.trans Qm.hk)
                injection eQ with eds epop _ efl
                obtain ⟨_, _, _, -, -, -, -, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish H.event
                have hbar_ex : ∃ bar0, ps'.bars.val[psT.bars.val.length]? = some bar0 :=
                  ⟨_, by rw [hbars, List.getElem?_append_right le_rfl]; simp only [Nat.sub_self, List.getElem?_cons_zero]; rfl⟩
                obtain ⟨bar0, hbar0⟩ := hbar_ex
                have hlen_src := resLenm (epop ▸ hpop_eq) _ H.path.2.2.1 H.facts2.2.2.1 bar0 hbar0
                rw [← efl, hflM_eq, ← eds] at hlen_src
                simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlen_src
                have hlen_tgt := (hret_len bar0 hbar0).1
                omega
              · exact ⟨h2, trivial⟩
            obtain ⟨onlyR, places⟩ := xreg_onlyPlaces hnr2_le H R0 S hg ha2 hcc2 hxr2 rfl hcr2 gA2
            have ops : CallOp cl.op := .inl ⟨.Prim, n0, hcop, .inr trivial⟩
            obtain ⟨pc, seenB⟩ := back_at S hg frame H ops (.inr ⟨_, hcop⟩) ha2 BA cb
            have hpin : pin.ctx = (R.T.st k'.1).m.regs (P.X g).arch.ctxReg := by
              obtain ⟨_, _, _, -, -, ⟨h, -⟩, -⟩ := id H.body
              rw [eA, hctx]; exact h.trans cb.ctxAddr.symm
            have wf_get : BeamcProofs.SsaSym.PrimTyped (P.X g).f .MapGetElements dsM.val usM.val := by
              have wf := (F.edge.wf.2 bM sbM QM.hb).1 _ (List.mem_of_getElem? QM.hk)
              rwa [hpop_eq] at wf
            obtain ⟨σ1m, _, bm, km, sbm, dsm, popm, usm, flm, runm, -, stopm, -, Qm, -, -, -, -, resTyNmd, -, pairRowm⟩ :=
              map_prim_core R0 S hg H.path.2.1 H.tgt H.hpc H.hs H.iter H.event H.body
                (BeamcProofs.RouteB.Checker.CallHomes.bar_at H).2.1 H.facts H.noNew H.call hcop al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha2 B2
            obtain ⟨eσm, -⟩ := sil_det runm run stopm stop
            rw [eσm] at Qm
            obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Qm.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
              (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Qm.hk).1) (QM.pc.symm.trans Qm.pc)
            have hflm_none : flm = none := by
              have e := Option.some.inj (QM.hk.symm.trans Qm.hk)
              injection e with _ _ _ efl
              exact efl.symm.trans hflM_eq
            have notMapFail : op = certcheck_mach.path_check.B_PRIM → imm.val[0]? = some 11#u64 →
                ∀ (b k1 : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) ds pa tf,
                  (P.X g).f.blocks.val[b]? = some sb →
                  sb.instrs.val[k1]? = some (.Prim ds .MapGetElements pa (some tf)) →
                  (∃ px ss b' k', (P.X g).cert.paths.val[pi.val]? = some px ∧
                    px.pairs.val[psT.bars.val.length]? = some (step, ss) ∧
                    b'.val = b ∧ k'.val = k1 ∧
                    certcheck_mach.path_check.src_row_at (P.X g).f ((P.X g).cert.cut.paths.val[pi.val]'H.hpc) ss =
                      ok (some (b', k', false))) →
                  False := by
              intro _ _ b k1 sb ds pa tf hb1 hk1 ⟨px, ss, b', k', hpx', hpair, eb', ek', hsr⟩
              obtain ⟨eb, ek⟩ := pairRowm px ss b' k' hpx' hpair hsr
              have ebf : b = bm := eb'.symm.trans eb
              have ekf : k1 = km := ek'.symm.trans ek
              subst ebf; subst ekf
              obtain rfl := Option.some.inj (Qm.hb.symm.trans hb1)
              have e := Option.some.inj (Qm.hk.symm.trans hk1)
              injection e with _ _ _ hfl
              exact absurd (hfl.symm.trans hflm_none) (by simp)
            have ⟨resTyT', nmd⟩ := resTyNmd (.inr (.inr (.inr ⟨rfl, hflm_none⟩))) _ H.path.2.2.1 H.facts2.2.2.1
            have resTyT : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
                ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term := by
              simpa [if_neg (by decide : (11#u32) ≠ 8#u32)] using resTyT'
            have T := barTgt_at_ty (ty := .Term) R0 CutStepGlue.gcGrows S r x86 hg G BF hmf frame epo pwo H (.inr ⟨_, hcop⟩) named ha2 BA
              (Nat.le_of_lt hlt) hin' trav' pc cb (cb.rootsMove coll) (by rw [seenB]) rfl rfl onlyR
              (by rintro _ ⟨j0, -, rfl⟩; show (R.T.st k'.1).m.mem.read64 (pin.ctx + _) =
                    (R.T.st k'.1).m.mem.read64 ((R.T.st k'.1).m.regs (P.X g).arch.ctxReg + _); rw [hpin])
              (by rintro _ ⟨j0, hj0, rfl⟩
                  refine .inl ⟨?_, resTyT⟩
                  have hj0' : j0 < nM.val - 1 := by omega
                  have hfa_get : ∀ {α β} {r : α → β → Prop} {l1 : List α} {l2 : List β},
                      List.Forall₂ r l1 l2 → ∀ k (h1 : k < l1.length) (h2 : k < l2.length), r l1[k] l2[k] := by
                    intro α β r l1 l2 hf
                    induction hf with
                    | nil => intro k h1; cases h1
                    | cons hr _ ih =>
                      intro k h1 h2
                      cases k with
                      | zero => exact hr
                      | succ k => exact ih k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
                  have hj_lt : j0 < vs.length := by simpa [hvslen] using hj0'
                  refine ⟨vs[j0]'hj_lt, ?_⟩
                  have hr := hfa_get hreps j0 (by simp; exact hj0') hj_lt
                  simp only [List.getElem_map, List.getElem_range] at hr
                  rw [wordAt_x S hg hctx (by omega)]; exact hr)
              (fun _ _ => nmd)
              (fun bar hb q hq u hu => .inl (resTyT bar hb q hq u hu))
              (BeamcProofs.CertCheck.NoFresh.noFresh_of_accepted_notMapFail R0 CutStepGlue.gcGrows H.path.2.2.1 H.path.2.1 H.tgt
                H.hpc H.hs (F.fwd ci H.hs) H.iter H.event H.facts2 notMapFail)
              (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_rt S cs hereS fk hopP)
            refine ⟨T, fun bar hbar => .inr ?_⟩
            rw [seenB]
            obtain ⟨_, at1⟩ := places bar hbar
            have hkey_get : ∃ key, certcheck_mach.path_check.barrier_key (.Prim dsM popM usM flM) = ok (some key) := by
              rw [hflM_eq, hpop_eq]
              obtain ⟨kp, hkp⟩ := prim_key_ok_11
              have hdefs : certcheck_mach.path_check.prim_defs_ok dsM.deref .MapGetElements usM.deref false = ok true := by
                unfold certcheck_mach.path_check.prim_defs_ok
                simp only [hkp, bind_ok]
                change (do let o ← mach_verify.linear.table.prim_row 11#u32; _) = ok true
                simp [prim_row_11, bind_ok]
                have h2 : (2#usize ≤ Slice.len usM.deref) = true := by
                  simp [Slice.len, deref_val]; omega
                simp [Slice.len, deref_val, show 2 ≤ usM.val.length by omega, bind_ok]
                obtain ⟨i3, hi3, hi3v⟩ : ∃ i3, Slice.len usM.deref - 1#usize = ok i3 ∧ i3.val = usM.val.length - 1 := by
                  have hge : (1#usize).val ≤ (Slice.len usM.deref).val := by simp [Slice.len, deref_val]; omega
                  have sp := UScalar.sub_spec (x := Slice.len usM.deref) (y := 1#usize) hge
                  have ⟨i3, hi3⟩ : ∃ i3, Slice.len usM.deref - 1#usize = ok i3 := by
                    have h := UScalar.sub_equiv (Slice.len usM.deref) 1#usize
                    revert sp h
                    generalize Slice.len usM.deref - 1#usize = r
                    cases r with
                    | ret z => intro _ _; exact ⟨z, rfl⟩
                    | vis e _ =>
                      intro _ h
                      cases e with
                      | fail _ =>
                        have hlt : (Slice.len usM.deref).val < (1#usize).val := h
                        exact absurd hlt (Nat.not_lt.mpr hge)
                    | div => intro _ h; exact h.elim
                  rw [hi3, WP.spec_ok] at sp
                  exact ⟨i3, hi3, by simp [Slice.len, deref_val] at sp; omega⟩
                simp [Slice.len, deref_val] at hi3
                simp only [hi3, bind_ok, ok.injEq, decide_eq_true_eq]
                exact UScalar.eq_of_val_eq (by rw [hi3v]; simpa [Slice.len, deref_val] using hdlen)
              have hqk : certcheck_mach.path_check.prim_query_key .MapGetElements = ok (some kp) := by
                unfold certcheck_mach.path_check.prim_query_key
                simp only [hkp, bind_ok]
                change (do let o ← mach_verify.linear.table.prim_row 11#u32; _) = ok (some kp)
                simp only [prim_row_11, bind_ok]
              refine ⟨(mach_verify.linear.table.BAR_PRIM, kp, usM), ?_⟩
              unfold certcheck_mach.path_check.barrier_key
              simp [hdefs, hqk, certcheck_mach.path_check.B_PRIM, mach_verify.linear.table.BAR_PRIM]
              rw [clone_valId_vec, bind_ok]
            obtain ⟨keyGet, hkeyGet⟩ := hkey_get
            refine .inl ⟨_, _, _, _, _, QM.hb, QM.hk, hkeyGet, QM.pc, ⟨vs, land1, fun j0 d q v0 hd hq hv => ?_⟩,
              fun _ _ _ h => by injection h with _ _ _ hfl; rw [hflM_eq] at hfl; cases hfl⟩
            have hd' : d ∈ dsM.val := by
              simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using List.mem_of_getElem? hd
            have hj0 : j0 < nM.val - 1 := by
              have h := (List.getElem?_eq_some_iff.mp hv).1; omega
            have ty : (P.X g).f.val_types.val[d.val]? = some .Term := wf_get.2.2 d hd'
            refine ⟨.Term, _, v0, ty, at1 j0 q hq, ?_, fun _ => rfl, fun h => ?_⟩
            · have hfa_get : ∀ {α β} {r : α → β → Prop} {l1 : List α} {l2 : List β},
                  List.Forall₂ r l1 l2 → ∀ k (h1 : k < l1.length) (h2 : k < l2.length), r l1[k] l2[k] := by
                intro α β r l1 l2 hf
                induction hf with
                | nil => intro k h1; cases h1
                | cons hr _ ih =>
                  intro k h1 h2
                  cases k with
                  | zero => exact hr
                  | succ k => exact ih k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
              have hj_lt : j0 < vs.length := (List.getElem?_eq_some_iff.mp hv).1
              have hrep := hfa_get hreps j0 (by simp; exact hj0) hj_lt
              simp only [List.getElem_map, List.getElem_range] at hrep
              rw [List.getElem?_eq_getElem hj_lt] at hv
              obtain rfl := Option.some.inj hv
              rw [wordAt_x S hg hctx (by omega), eA, eP]; exact hrep
            · exfalso
              have here : Defines (P.X g).f d bm (some km) := ⟨sbm, _, Qm.hb, Qm.hk, by
                have eQ := Option.some.inj (QM.hk.symm.trans Qm.hk)
                injection eQ with eds _ _ _
                rwa [← eds]⟩
              cases h with
              | @get blk2 ds2 ar2 x2 _ hb2 hi2 hv2 =>
                obtain ⟨b2, hb2'⟩ := List.getElem?_of_mem hb2
                obtain ⟨k2, hk2⟩ := List.getElem?_of_mem hi2
                have there : Defines (P.X g).f d b2 (some k2) := ⟨blk2, _, hb2', hk2, List.mem_of_getElem? hv2⟩
                obtain ⟨eb, ek⟩ := Defines.unique QM.uniq here there
                cases ek; subst eb
                obtain rfl := Option.some.inj (Qm.hb.symm.trans hb2')
                have e := Option.some.inj (Qm.hk.symm.trans hk2)
                injection e with _ epopM _
                have eQ := Option.some.inj (QM.hk.symm.trans Qm.hk)
                injection eQ with _ epopQ _
                rw [← epopQ, hpop_eq] at epopM; cases epopM
              | param _ _ ht _ hp _ =>
                have there : Defines (P.X g).f d _ none := ⟨_, ht, List.mem_of_getElem? hp⟩
                cases (Defines.unique QM.uniq here there).2
          obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0,
            args0, H0⟩ := bar_here S hg hp hx hl hk hI A ra
          obtain ⟨_, a0, ha0⟩ := barrier_at H0.iter
          obtain ⟨code0, n0', imm0', xs0', ro0', B0⟩ : ∃ code0 n0' imm0' xs0' ro0',
              MapPrimStep (P.W g) cl a0 code0 n0' imm0' xs0' ro0' := by
            rcases prim_step (F.table.inv ci0 H0.hs) (F.table.noErr ci0 H0.hs) H0.call hcop ha0 (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd) (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with
              ⟨codeP0, _, _, _, _, _, BP0⟩ | h
            · exfalso
              by_cases hFP0 : codeP0 = 24#u32 ∨ codeP0 = 25#u32 ∨ codeP0 = 27#u32
              · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hflt', -⟩ := prim_float_pair R0 S hg H0 hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 BP0 hFP0
                obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
                rw [eσ] at Q'
                obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                  (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
                have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
                injection e with _ epop _
                rcases hflt' with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, ⟨_, _, rfl, -⟩, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
              · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hcase', -, -⟩ := prim_pair R0 S hg H0 hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 BP0 ⟨fun h => hFP0 (.inl h), fun h => hFP0 (.inr (.inl h)), fun h => hFP0 (.inr (.inr h))⟩
                obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
                rw [eσ] at Q'
                obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                  (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
                have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
                injection e with _ epop _
                rcases hcase' with ⟨-, ⟨_, _, _, rfl, -⟩, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
            · exact h
          have ec0 : code0 = 11#u32 := by
            obtain ⟨r1a, h1a, d1a⟩ := BM.desc
            obtain ⟨r1b, h1b, d1b⟩ := B0.desc
            obtain rfl := Option.some.inj (h1a.symm.trans h1b)
            have e := d1a.symm.trans d1b
            simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at e
            exact e.1.symm
          subst ec0
          have BA0 := map_prim_answer_get G H0.hs ha0 rfl B0
          have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
            obtain ⟨_, _, _, hcr0, -⟩ := BA0.roots
            have fr0 := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr0 BA0.noNone
              fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
            rw [x86] at fr0
            exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H0 ha0 BA0.kind BA0.col fr0
          have free1 : σ1.frame.caught = none := free_mapPrim QM hmap_op (by
            rw [(S.shared g hg).2.2.2.2.1]
            exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk)
          have freeE : σ'.frame.caught = none := by
            cases hc : σ'.frame.caught with
            | none => rfl
            | some x => exact absurd (free1.symm.trans (hpk'.caught x hc)) (by simp)
          exact .returned land (homeCsr P.arch P.prog (R.T.st k'.1))
            (runs_prim R0 S hg hI H0 (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) nfa run stop QM.hb QM.hk QM.pc hs1 rfl (hev.trans htr)
              (stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inr sem) sat stack (pk.trans hpk') freeE) tgt)
            fun ent => entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcal' next sat homes
              (fun h => by rw [coll] at h; cases h) stack.2.1 ent
        · -- `.failed e`: `PrimSite` via `raised_site`
          have htr_nil : tr' = [] := evalMapPrim_trace_nil (by simp) heval
          have eR : (P.X g).runtime = P.runtime := (S.shared g hg).2.2.2.1
          have heval_s : Prim.getMapElements.eval (P.X g).runtime σ1.currentModule σ1.process vsM =
              .failed e σ1.process [] :=
            htr_nil ▸ evalMapPrim_failed (by simp) (eR.symm ▸ hvs_eq ▸ heval)
          have hnh1 : RaiseLand.StackLand P.code σ1 := stack.2.2.2.2.1.keep pk.handlers pk.stack
          have rf : RaiseFrom.RaisesFrom P.runtime P.code σ1 [] e σ1 := by
            refine ⟨?_, hnh1.frame⟩
            unfold BeamcProofs.RouteB.Checker.CutCompose.low BeamcProofs.Top.resumeStep
            rw [← (S.shared g hg).2.2.2.1, ← (S.shared g hg).2.2.2.2.1, hstepM, hwrites_eq, hep_get, hflM_eq,
              hfail_none (by rw [hpop_eq]; intro h; cases h) hflM_eq]
            simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive, FullSsa.exec,
              FullSsa.ExtPrim.eval, FullSsa.execExtPrimitive, FullSsa.execPrim, hreadsM,
              heval_s, State.raise, TracedStep.prepend, htr_nil]
            cases hu : unwind σ1.process e σ1.frame σ1.stack with
            | next _ _ => rfl
            | done _ _ => rfl
            | blocked _ _ => exact absurd hu (RaiseFrom.unwind_not_blocked _ _)
            | stuck => rfl
          have tn : e.stacktrace = .nil := evalMapPrim_failed_stacktrace_nil (by simp) heval
          have free1 : σ1.frame.caught = none := free_mapPrim QM hmap_op (by
            rw [(S.shared g hg).2.2.2.2.1]
            exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk)
          have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
            obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0,
              args0, H0⟩ := bar_here S hg hp hx hl hk hI A ra
            obtain ⟨_, a0, ha0⟩ := barrier_at H0.iter
            obtain ⟨code0, n0', imm0', xs0', ro0', B0⟩ : ∃ code0 n0' imm0' xs0' ro0',
                MapPrimStep (P.W g) cl a0 code0 n0' imm0' xs0' ro0' := by
              rcases prim_step (F.table.inv ci0 H0.hs) (F.table.noErr ci0 H0.hs) H0.call hcop ha0 (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd) (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with
                ⟨codeP0, _, _, _, _, _, BP0⟩ | h
              · exfalso
                by_cases hFP0 : codeP0 = 24#u32 ∨ codeP0 = 25#u32 ∨ codeP0 = 27#u32
                · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hflt', -⟩ := prim_float_pair R0 S hg H0 hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 BP0 hFP0
                  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
                  rw [eσ] at Q'
                  obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
                  have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
                  injection e with _ epop _
                  rcases hflt' with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, ⟨_, _, rfl, -⟩, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
                · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hcase', -, -⟩ := prim_pair R0 S hg H0 hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 BP0 ⟨fun h => hFP0 (.inl h), fun h => hFP0 (.inr (.inl h)), fun h => hFP0 (.inr (.inr h))⟩
                  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
                  rw [eσ] at Q'
                  obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
                  have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
                  injection e with _ epop _
                  rcases hcase' with ⟨-, ⟨_, _, _, rfl, -⟩, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
              · exact h
            have ec0 : code0 = 11#u32 := by
              obtain ⟨r1a, h1a, d1a⟩ := BM.desc
              obtain ⟨r1b, h1b, d1b⟩ := B0.desc
              obtain rfl := Option.some.inj (h1a.symm.trans h1b)
              have e := d1a.symm.trans d1b
              simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at e
              exact e.1.symm
            subst ec0
            have BA0 := map_prim_answer_get G H0.hs ha0 rfl B0
            obtain ⟨_, _, _, hcr0, -⟩ := BA0.roots
            have fr0 := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr0 BA0.noNone
              fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
            rw [x86] at fr0
            exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H0 ha0 BA0.kind BA0.col fr0
          have up : dep (R.T.st k'.1).func (R.T.st k'.1).m.pc = true ∨ P.prog.frameSize (R.T.st k'.1).func = 0 := by
            have fE : (R.T.st k'.1).func = g := cb.func.trans fk
            have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
            rw [fE, pE]
            by_cases h0 : P.prog.frameSize g = 0
            · exact .inr h0
            · exact .inl ((cs.run.depth.next _ _ _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).trans
                (cs.run.callRt _ _ _ _ hopP h0))
          have land := unwStacked_here S x86 cs hereE up rf tn
            (by rw [← (S.shared g hg).2.2.2.1, ← (S.shared g hg).2.2.2.2.1]; exact hsafe1)
            (stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inr sem) sat stack pk free1)
            (entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcal' next sat homes
              (fun h => by rw [coll] at h; cases h) stack.2.1 entC)
            (Pending.pend_hop S.ret.nr r.B hop (Nat.le_of_eq (congrArg List.length cb.frames).symm) pend)
          refine .prim (raised_site hchk ⟨(by rw [sem]; intro h; cases h), fun tr2 σt2 sat2 => ?_⟩) land
          have hholds2 := sat2
          unfold MachEv.RowSat at hholds2
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w2, hholds2, -⟩ := hholds2
          rw [sem] at hholds2
          unfold MachEv.RowSem.holds at hholds2
          obtain ⟨htr2, -, harms2⟩ := hholds2
          have hbranch2 : ∃ args2, MachEv.xArgsRepr P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) nM.val args2 ∧
              ((∃ vs proc' tr', MachEv.evalMapPrim P.runtime (movePc (R.T.st k.1) cl.pos.val) .getMapElements args2 =
                  .values vs proc' tr' ∧ vs.length = nM.val - 1 ∧ σt2.m.regs P.arch.retReg = 1 ∧
                  MachEv.xArgsRepr P.arch abiReal P.prog σt2 (nM.val - 1) vs) ∨
               (∃ e2 proc' tr', MachEv.evalMapPrim P.runtime (movePc (R.T.st k.1) cl.pos.val) .getMapElements args2 =
                  .failed e2 proc' tr' ∧ σt2.m.regs P.arch.retReg = 0 ∧
                  ((¬(((P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 2).toNat / MachEv.primBranchOnlyFlag) % 2 = 1)) →
                    MachEv.ExcOf P.arch abiReal P.prog σt2 e2))) := by
            rcases harms2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, hr⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
            · rw [isCode] at h; simp [MachEv.primGetException] at h
            · rw [isCode] at h; simp [MachEv.primReRaise] at h
            · rw [isCode] at h; simp [MachEv.primIsFunctionArity] at h
            · rw [isCode] at h; simp [MachEv.primHasMapFields] at h
            · dsimp only at hr; rw [harg2_n] at hr; exact hr.2.2
            · rw [isCode] at h; simp [MachEv.primMapPutAssoc] at h
            · rw [isCode] at h; simp [MachEv.primMapPutExact] at h
            · rw [isCode] at h; simp [MachEv.primUpdateRecord] at h
            · rw [isCode] at h; simp [MachEv.primNifStart] at h
            · rw [isCode] at h; simp [MachEv.primFloatFromTerm] at h
            · rw [isCode] at h; simp [MachEv.primFloatUnbox] at h
            · rw [isCode] at h; simp [MachEv.primFloatArith] at h
          obtain ⟨args2, hargs2, hout2⟩ := hbranch2
          have hvs_eq2 : vsM = args2 := by
            have hnotRaw : ∀ (j : Nat) (u : BeamcCore.Opt.ssa.ValId), usM.val[j]? = some u →
                ¬ BeamcProofs.SsaSym.Ext.RawId (P.X g).f u :=
              fun j u hu => QM.raw.row sbM (List.mem_of_getElem? QM.hb) _ (List.mem_of_getElem? QM.hk)
                (by rintro _ _ _ h; injection h with _ hp _; rcases hmap_op with rfl | rfl | rfl | rfl <;> cases hp)
                u (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands,
                  List.mem_of_getElem? hu])
            have hxrM : usM.val.length ≤ abiReal.xRegs := by
              obtain ⟨_, hxw, -⟩ := BM.words
              have hle := xreg_words_ok_le hxw
              have hctx : abi.CTX_X_REG_COUNT.val = abiReal.xRegs := by
                unfold abi.CTX_X_REG_COUNT abiReal; rfl
              rw [hlenM]; exact hctx ▸ hle
            refine map_args_eq (h := heapView (P.X g).arch (P.X g).prog (movePc (R.T.st k.1) cl.pos.val))
              (X := P.X g) (σt := movePc (R.T.st k.1) cl.pos.val) (mabi := abiReal)
              (QM.words vsM hallTyM hreadsM) hnotRaw hreadsM ?_ hxrM (eA.trans x86)
            rw [hlenM, eA, eP]; exact hargs2
          rcases hout2 with ⟨vs2, p2, t2, he2, -, hr1, -⟩ | ⟨e2, p2, t2, he2, hr0, hexc2⟩
          · rw [← hvs_eq2, hvs_eq] at he2; rw [he2] at heval; cases heval
          · have he2' : e2 = e := by
              rw [← hvs_eq2, hvs_eq] at he2; rw [he2] at heval; cases heval; rfl
            subst he2'
            exact ⟨hr0, e2, tr', σ1, by simp [htr2, htr_nil], htr_nil ▸ rf, hexc2 harg2_bo⟩
      | some tf =>
        have hbo1 : (kb.val / 2 ^ 32) % 2 = 1 ∧ ∃ ar1 ws0 ar2 ar3, Grows cl.arB ar1 ∧
            mach_verify.segprod.call_clobbers cl.pB ar1
              (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 (P.W g).p0.ri.cret])) = ok (ws0, ar2) ∧
            ∃ nr, nM - 1#u32 = ok nr ∧ mach_verify.segprod.xreg_results ar2 ws0 nr = ok (aM.writes, ar3) ∧
            mach_verify.segprod.call_roots cl.pB (P.W g).mf ar3 cl.pos cl.sp = ok (roM, cl.arA) ∧ Grows cl.arA (P.W g).arF := by
          rcases hbo with ⟨h1, ar1, ws0, ar2, ar3, g1, hcc, nr, hnr, hxr, hcr, gA⟩ | ⟨h0, _⟩
          · exact ⟨h1, ar1, ws0, ar2, ar3, g1, hcc, nr, hnr, hxr, hcr, gA⟩
          · exfalso
            obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0,
              args0, H0⟩ := bar_here S hg hp hx hl hk hI A ra
            obtain ⟨_, a0, ha0⟩ := barrier_at H0.iter
            obtain ⟨code0, n0', imm0', xs0', ro0', B0⟩ : ∃ code0 n0' imm0' xs0' ro0',
                MapPrimStep (P.W g) cl a0 code0 n0' imm0' xs0' ro0' := by
              rcases prim_step (F.table.inv ci0 H0.hs) (F.table.noErr ci0 H0.hs) H0.call hcop ha0 (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd) (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with
                ⟨codeP0, _, _, _, _, _, BP0⟩ | h
              · exfalso
                by_cases hFP0 : codeP0 = 24#u32 ∨ codeP0 = 25#u32 ∨ codeP0 = 27#u32
                · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hflt', -⟩ := prim_float_pair R0 S hg H0 hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 BP0 hFP0
                  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
                  rw [eσ] at Q'
                  obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
                  have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
                  injection e with _ epop
                  rcases hflt' with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, ⟨_, _, rfl, -⟩, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
                · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hcase', -, -⟩ := prim_pair R0 S hg H0 hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 BP0 ⟨fun h => hFP0 (.inl h), fun h => hFP0 (.inr (.inl h)), fun h => hFP0 (.inr (.inr h))⟩
                  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
                  rw [eσ] at Q'
                  obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
                  have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
                  injection e with _ epop
                  rcases hcase' with ⟨-, ⟨_, _, _, rfl, -⟩, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
              · exact h
            have ec0 : code0 = 11#u32 := by
              obtain ⟨r1a, h1a, d1a⟩ := BM.desc
              obtain ⟨r1b, h1b, d1b⟩ := B0.desc
              obtain rfl := Option.some.inj (h1a.symm.trans h1b)
              have e := d1a.symm.trans d1b
              simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at e
              exact e.1.symm
            subst ec0
            have hn0_eq : n0' = nM := by
              obtain ⟨r2a, ka, ha, hca, hkca⟩ := BM.count
              obtain ⟨r2b', kb', hb', hcb', hkcb'⟩ := B0.count
              rw [if_pos rfl] at hkca hkcb'
              obtain rfl := Option.some.inj (ha.symm.trans hb')
              obtain rfl := Option.some.inj (Result.ok_injective (hca.symm.trans hcb'))
              exact UScalar.eq_of_val_eq (hkcb'.1.symm.trans hkca.1)
            obtain ⟨r20, k0b, hr20, hcnt0, hbo0'⟩ := B0.branchOnly rfl
            obtain rfl := Option.some.inj (hr2b.symm.trans hr20)
            obtain rfl := Option.some.inj (Result.ok_injective (hcntb.symm.trans hcnt0))
            rcases hbo0' with ⟨h1', -⟩ | ⟨-, ar10, ws00, ar20, ar30, g10, hcc0, -, nr0, hnr0, hxr0, hcr0, gA0⟩
            · omega
            · have hnr0_val : nr0.val = nM.val - 1 := by
                have f := UScalar.sub_equiv n0' 1#u32; rw [hnr0] at f; simp at f; rw [hn0_eq] at f; omega
              have hnr0_le : nr0.val ≤ 16 := by
                obtain ⟨ar1', hxw', -⟩ := BM.words
                have h1w := xreg_words_ok_le hxw'
                have c16 : abi.CTX_X_REG_COUNT.val = 16 := by unfold abi.CTX_X_REG_COUNT; rfl
                omega
              obtain ⟨_, _, _, _, _, _, _, _, _, run0, -, stop0, -, Q0, -, -, -, -, -, resLen0, -⟩ :=
                map_prim_core R0 S hg H0.path.2.1 H0.tgt H0.hpc H0.hs H0.iter H0.event H0.body
                  (BeamcProofs.RouteB.Checker.CallHomes.bar_at H0).2.1 H0.facts H0.noNew H0.call hcop al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 B0
              obtain ⟨eσ0, -⟩ := sil_det run0 run stop0 stop
              rw [eσ0] at Q0
              obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q0.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q0.hk).1) (QM.pc.symm.trans Q0.pc)
              have eQ := Option.some.inj (QM.hk.symm.trans Q0.hk)
              injection eQ with eds epop _ efl
              have hbar0_ex : ∃ bar0, ps0.bars.val[psT0.bars.val.length]? = some bar0 := by
                obtain ⟨_, _, _, -, -, -, -, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish H0.event
                exact ⟨_, by rw [hbars, List.getElem?_append_right le_rfl]; simp only [Nat.sub_self, List.getElem?_cons_zero]; rfl⟩
              obtain ⟨bar0, hbar0⟩ := hbar0_ex
              have hlen_src := resLen0 (epop ▸ hpop_eq) _ H0.path.2.2.1 H0.facts2.2.2.1 bar0 hbar0
              rw [← efl, hflM_eq, ← eds] at hlen_src
              simp only [Option.isSome_some, ↓reduceIte] at hlen_src
              have hret_len := (xreg_onlyPlaces hnr0_le H0 R0 S hg ha0 hcc0 hxr0 rfl hcr0 gA0).2
              have hlen_tgt := (hret_len bar0 hbar0).1
              omega
        obtain ⟨hbo_one, _, _, _, _, _, _, nrM, hnrM, _, _, _⟩ := hbo1
        have harg2_bo : (((P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 2).toNat / MachEv.primBranchOnlyFlag) % 2 = 1) := by
          obtain ⟨j0, hj0, str, main⟩ := C.count r2b kb hr2b hcntb
          obtain ⟨ms, lr, hm, _⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
            (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
            (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
            (fun l h => by rw [cl.atOp, hcop] at h; cases h)
            (cs.run.noPoll_at_of (op := cl.op) (by simp [MachEv.Prog.opAt, (S.facts g hg).code, cl.atOp]) (by rw [hcop]; simp))
          rw [hsj] at hm
          have d := main ms lr
          rw [← hm] at d
          rw [d]
          have : kb.bv.toNat / 2 ^ 32 % 2 = 1 := hbo_one
          rw [MachEv.primBranchOnlyFlag, this]
        have fE : (R.T.st k'.1).func = g := cb.func.trans fk
        have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
        have nf : ¬ AtFail P (R.T.st k'.1) := by
          obtain ⟨r1d, hr1d, hdescd⟩ := BM.desc
          exact noFail_mapGet_branchOnly fE pE (cl.atOp.trans (congrArg some hcop)) hr1d hr2b hdescd hcntb hbo_one
        have land : Landed R g k k' := landed_next r.B r.frames r.pc S.thunk F.table S.shared
          (cutLabels_of (S.facts g hg) F.entry) hg hop he br A hcal (by rintro (h | h | h) <;> cases h) next
          (fun j' _ h => by
            rintro ⟨cal, h1, -, h2, -⟩; rw [h] at h1 h2
            cases Option.some.inj (hcal'.symm.trans h1); rw [sem] at h2
            rcases h2 with h2 | ⟨_, _, ho, hy⟩
            · cases h2
            · have ho : P.prog.opAt (R.T.st k.1).func cl.pos.val = _ := ho
              rw [fk, hopP] at ho; cases ho; rcases hy with e | e | e | e <;> cases e)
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
        have hkey_get : ∃ key, certcheck_mach.path_check.barrier_key (.Prim dsM popM usM flM) = ok (some key) := by
          rw [hflM_eq, hpop_eq]
          obtain ⟨kp, hkp⟩ := prim_key_ok_11
          have hdefs : certcheck_mach.path_check.prim_defs_ok dsM.deref .MapGetElements usM.deref true = ok true := by
            unfold certcheck_mach.path_check.prim_defs_ok
            simp only [hkp, bind_ok]
            change (do let o ← mach_verify.linear.table.prim_row 11#u32; _) = ok true
            simp [prim_row_11, bind_ok]
            have h2 : (2#usize ≤ Slice.len usM.deref) = true := by
              simp [Slice.len, deref_val]; omega
            simp [Slice.len, deref_val, show 2 ≤ usM.val.length by omega, bind_ok]
            obtain ⟨i3, hi3, hi3v⟩ : ∃ i3, Slice.len usM.deref - 1#usize = ok i3 ∧ i3.val = usM.val.length - 1 := by
              have hge : (1#usize).val ≤ (Slice.len usM.deref).val := by simp [Slice.len, deref_val]; omega
              have sp := UScalar.sub_spec (x := Slice.len usM.deref) (y := 1#usize) hge
              have ⟨i3, hi3⟩ : ∃ i3, Slice.len usM.deref - 1#usize = ok i3 := by
                have h := UScalar.sub_equiv (Slice.len usM.deref) 1#usize
                revert sp h
                generalize Slice.len usM.deref - 1#usize = r
                cases r with
                | ret z => intro _ _; exact ⟨z, rfl⟩
                | vis e _ =>
                  intro _ h
                  cases e with
                  | fail _ =>
                    have hlt : (Slice.len usM.deref).val < (1#usize).val := h
                    exact absurd hlt (Nat.not_lt.mpr hge)
                | div => intro _ h; exact h.elim
              rw [hi3, WP.spec_ok] at sp
              exact ⟨i3, hi3, by simp [Slice.len, deref_val] at sp; omega⟩
            simp [Slice.len, deref_val] at hi3
            simp only [hi3, bind_ok, ok.injEq, decide_eq_true_eq]
            exact UScalar.eq_of_val_eq (by rw [hi3v]; simpa [Slice.len, deref_val] using hdlen)
          have hqk : certcheck_mach.path_check.prim_query_key .MapGetElements = ok (some kp) := by
            unfold certcheck_mach.path_check.prim_query_key
            simp only [hkp, bind_ok]
            change (do let o ← mach_verify.linear.table.prim_row 11#u32; _) = ok (some kp)
            simp only [prim_row_11, bind_ok]
          refine ⟨(mach_verify.linear.table.BAR_PRIM, kp, usM), ?_⟩
          unfold certcheck_mach.path_check.barrier_key
          simp [hdefs, hqk, certcheck_mach.path_check.B_PRIM, mach_verify.linear.table.BAR_PRIM]
          rw [clone_valId_vec, bind_ok]
        obtain ⟨keyGet, hkeyGet⟩ := hkey_get
        have hstep_res : ∃ (σ' : State World) (tr_s : Trace) (hres_br :
            (∃ vs, σ'.currentModule = σ1.currentModule ∧
              σ'.frame.point.pc = σ1.frame.point.pc + 1 ∧
              BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ' ∧
              dsM.val.length = vs.length ∧
              σ'.frame.regs = BeamcProofs.SsaSym.Ext.writesOf (P.X g).entry dsM.val vs σ1.frame.regs ∧
              (R.T.st k'.1).m.regs P.arch.retReg = 1 ∧
              MachEv.xArgsRepr P.arch abiReal P.prog (R.T.st k'.1) (nM.val - 1) vs ∧
              FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next tr_s σ' ∧
              ProcKeep σ1 σ' ∧ eraseInternalEvents tr_s = []) ∨
            (∃ sbT, (P.X g).f.blocks.val[tf.val]? = some sbT ∧ sbT.params.val = [] ∧
              σ'.currentModule = σ1.currentModule ∧
              σ'.frame.point.pc = blockPc (P.X g).f (P.X g).base tf.val ∧
              σ'.frame.regs = σ1.frame.regs ∧
              BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ' ∧
              (R.T.st k'.1).m.regs P.arch.retReg = 0 ∧
              FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next tr_s σ' ∧
              ProcKeep σ1 σ' ∧ eraseInternalEvents tr_s = [])), True := by
          have eR : (P.X g).runtime = P.runtime := (S.shared g hg).2.2.2.1
          have hs1_block : FullSsa.step (P.X g).runtime (P.X g).code σ1 =
              FullSsa.exec (P.X g).runtime (P.X g).code σ1
                (BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock (P.X g).f (P.X g).base
                  (.reference .getMapElements)
                  (usM.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
                  (dsM.val.map (slot (P.X g).entry)) (some tf) failM) := by
            rw [hstepM, hwrites_eq, hep_get, hflM_eq]
          rcases hout with ⟨vs, proc', tr', heval, hvslen, hret1, hreps⟩ | ⟨e, proc', tr', heval, hret0, _⟩
          · have htr_nil_v : tr' = [] := evalMapPrim_values_trace_nil (by simp) heval
            have heval_s : Prim.getMapElements.eval (P.X g).runtime σ1.currentModule σ1.process vsM =
                .values vs σ1.process [] :=
              htr_nil_v ▸ evalMapPrim_values (by simp) (eR.symm ▸ hvs_eq ▸ heval)
            have hds_vs : dsM.val.length = vs.length := by rw [hdlen, hlenM, hvslen]
            have hbr : ∀ (ds0 : List BeamcCore.Opt.ssa.ValId) (vs0 : List FullVal) (regs : RegFile),
                ds0.length = vs0.length →
                FullSsa.bindResults regs (ds0.map (slot (P.X g).entry)) vs0 =
                some (BeamcProofs.SsaSym.Ext.writesOf (P.X g).entry ds0 vs0 regs) := by
              intro ds0 vs0 regs hl
              simp only [FullSsa.bindResults, BeamcProofs.SsaSym.Ext.writesOf]
              rw [if_pos (by simp; exact hl)]
              congr 1
              rw [List.zip_map_left, List.foldl_map]
              rfl
            let σ' := State.advance (State.withRegs σ1 (BeamcProofs.SsaSym.Ext.writesOf (P.X g).entry dsM.val vs σ1.frame.regs))
            have hs1 : FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next [] σ' := by
              rw [hs1_block]
              unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock
              split <;> simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive, FullSsa.exec,
                FullSsa.execExt, FullSsa.execExtPrimitive, FullSsa.execPrim, hreadsM,
                FullSsa.ExtPrim.eval, heval_s, hbr dsM.val vs σ1.frame.regs hds_vs,
                State.advance, State.withRegs, State.atPc, σ']
            exact ⟨σ', [], .inl ⟨vs, rfl, rfl, safeFrom_next hsafe1 (BeamcProofs.Top.resumeStep_next hs1),
              hds_vs, rfl, hret1, hreps, hs1,
              { world := rfl, mailbox := rfl, pid := rfl, stack := rfl, handlers := id, caught := fun _ => id }, rfl⟩, trivial⟩
          · have htr_nil : tr' = [] := evalMapPrim_trace_nil (by simp) heval
            have heval_s : Prim.getMapElements.eval (P.X g).runtime σ1.currentModule σ1.process vsM =
                .failed e σ1.process [] :=
              htr_nil ▸ evalMapPrim_failed (by simp) (eR.symm ▸ hvs_eq ▸ heval)
            obtain ⟨sbT, hsbT, hsbT_p, hfail_tf⟩ := hfail_some tf hflM_eq
            let target := blockPc (P.X g).f (P.X g).base tf.val
            let res_j := if target ≤ σ1.frame.point.pc then σ1.charge (P.X g).runtime 1 else ([], σ1)
            let tr_j := res_j.1
            let σ' := State.atPc res_j.2 target
            have hs1 : FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next tr_j σ' := by
              rw [hs1_block]
              unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock
              cases hxt : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget (P.X g).f (P.X g).base tf with
              | none =>
                rw [Option.bind_some, hxt]
                simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive, FullSsa.exec,
                  FullSsa.execExt, FullSsa.execExtPrimitive, FullSsa.execPrim, hreadsM,
                  FullSsa.ExtPrim.eval, heval_s, hfail_tf, FullMachine.jump, TracedStep.prepend, State.atPc,
                  target, res_j, tr_j, σ']
                by_cases hle : target ≤ σ1.frame.point.pc
                · dsimp only [target] at hle
                  simp only [hle, ↓reduceIte]
                  cases hc : σ1.charge (P.X g).runtime 1
                  simp [target, hc]
                · dsimp only [target] at hle
                  simp [hle, target]
              | some _ =>
                have hnc := QM.nc
                rw [hflM_eq] at hnc
                simp only [BeamcProofs.SsaSym.Ext.NoCaughtEdge,
                  BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure, Option.bind_some] at hnc
                rw [hxt] at hnc; cases hnc
            have htr_j : eraseInternalEvents tr_j = [] := by
              dsimp only [tr_j, res_j]
              split
              · unfold State.charge
                cases hch : Spec.charge (P.X g).runtime.sliceReds σ1.process.reds 1 with
                | mk tr reds =>
                  unfold Spec.charge at hch
                  split at hch <;> simp only [Prod.mk.injEq] at hch <;> (rw [← hch.1]; simp [Spec.yieldTrace, eraseInternalEvents])
              · rfl
            have hcm' : σ'.currentModule = σ1.currentModule := by
              dsimp only [σ', res_j, State.atPc]; split <;> rfl
            have hrg' : σ'.frame.regs = σ1.frame.regs := by
              dsimp only [σ', res_j, State.atPc]; split <;> rfl
            have hpk_j : ProcKeep σ1 σ' := by
              dsimp only [σ', res_j, State.atPc]
              split <;> exact { world := rfl, mailbox := rfl, pid := rfl, stack := rfl, handlers := id, caught := fun _ => id }
            exact ⟨σ', tr_j, .inr ⟨sbT, hsbT, hsbT_p, hcm', rfl, hrg',
              safeFrom_next hsafe1 (BeamcProofs.Top.resumeStep_next hs1), hret0, hs1, hpk_j, htr_j⟩, trivial⟩
        obtain ⟨σ', tr_s, hres_br, -⟩ := hstep_res
        have tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
            (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2
              step op imm args cl),
            (CallTgt (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g)
              σs (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2
              st2 cur2 ∧
            ∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
              HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1) ∧
              RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) ∧
            ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
              CallEnd (P.X g) (wArena ar2) (heapView (P.X g).arch (P.X g).prog (R.T.st k'.1))
                (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) st2 bar.results.val
                σ1 σ' := by
          intro pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args H
          obtain ⟨_, a2, ha2⟩ := barrier_at H.iter
          obtain ⟨code2, n2, imm2, xs2, ro2, B2⟩ : ∃ code2 n2 imm2 xs2 ro2,
              MapPrimStep (P.W g) cl a2 code2 n2 imm2 xs2 ro2 := by
            rcases prim_step (F.table.inv ci H.hs) (F.table.noErr ci H.hs) H.call hcop ha2 (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd) (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with
              ⟨codeP2, _, _, _, _, _, BP2⟩ | h
            · exfalso
              by_cases hFP2 : codeP2 = 24#u32 ∨ codeP2 = 25#u32 ∨ codeP2 = 27#u32
              · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hflt', -⟩ := prim_float_pair R0 S hg H hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha2 BP2 hFP2
                obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
                rw [eσ] at Q'
                obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                  (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
                have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
                injection e with _ epop _
                rcases hflt' with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, ⟨_, _, rfl, -⟩, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
              · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hcase', -, -⟩ := prim_pair R0 S hg H hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha2 BP2 ⟨fun h => hFP2 (.inl h), fun h => hFP2 (.inr (.inl h)), fun h => hFP2 (.inr (.inr h))⟩
                obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
                rw [eσ] at Q'
                obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                  (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
                have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
                injection e with _ epop _
                rcases hcase' with ⟨-, ⟨_, _, _, rfl, -⟩, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
            · exact h
          have ec2 : code2 = 11#u32 := by
            obtain ⟨r1a, h1a, d1a⟩ := BM.desc
            obtain ⟨r1b, h1b, d1b⟩ := B2.desc
            obtain rfl := Option.some.inj (h1a.symm.trans h1b)
            have e := d1a.symm.trans d1b
            simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at e
            exact e.1.symm
          subst ec2
          have BA := map_prim_answer_get G H.hs ha2 rfl B2
          obtain ⟨r22, k22, hr22, hcnt22, hbo2_or⟩ := B2.branchOnly rfl
          have hne2 : n2 = nM := by
            obtain ⟨r2a, ka, ha, hca, hkca⟩ := BM.count
            obtain ⟨r2b', kb', hb', hcb', hkcb'⟩ := B2.count
            rw [if_pos rfl] at hkca hkcb'
            obtain rfl := Option.some.inj (ha.symm.trans hb')
            obtain rfl := Option.some.inj (Result.ok_injective (hca.symm.trans hcb'))
            exact UScalar.eq_of_val_eq (hkcb'.1.symm.trans hkca.1)
          obtain ⟨arX, ws0, arY, ar3, -, hcc2, nr2, hnr2, hxr2, hcr2, gA2⟩ :
              ∃ arX ws0 arY ar3, Grows cl.arB arX ∧
                mach_verify.segprod.call_clobbers cl.pB arX
                  (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 (P.W g).p0.ri.cret])) = ok (ws0, arY) ∧
                ∃ nr2, n2 - 1#u32 = ok nr2 ∧ mach_verify.segprod.xreg_results arY ws0 nr2 = ok (a2.writes, ar3) ∧
                mach_verify.segprod.call_roots cl.pB (P.W g).mf ar3 cl.pos cl.sp = ok (ro2, cl.arA) ∧
                Grows cl.arA (P.W g).arF := by
            rcases hbo2_or with ⟨-, rest⟩ | ⟨h0', _⟩
            · exact rest
            · exfalso
              obtain rfl := Option.some.inj (hr2b.symm.trans hr22)
              obtain rfl := Option.some.inj (Result.ok_injective (hcntb.symm.trans hcnt22))
              omega
          have hnr2_val : nr2.val = nM.val - 1 := by
            have f := UScalar.sub_equiv n2 1#u32; rw [hnr2] at f; simp at f; rw [hne2] at f; omega
          have hnr2_le : nr2.val ≤ 16 := by
            obtain ⟨ar1', hxw', -⟩ := B2.words
            have h1w := xreg_words_ok_le hxw'
            have c16 : abi.CTX_X_REG_COUNT.val = 16 := by unfold abi.CTX_X_REG_COUNT; rfl
            have hne2v : n2.val = nM.val := congrArg UScalar.val hne2
            omega
          obtain ⟨onlyR, places⟩ := xreg_ret_onlyPlaces hnr2_le H R0 S hg ha2 hcc2 hxr2 rfl hcr2 gA2
          have hflag_fn := xreg_ret_flag_reg hnr2_le H R0 S hg ha2 hcc2 hxr2 rfl hcr2 gA2
          have ops : CallOp cl.op := .inl ⟨.Prim, n0, hcop, .inr trivial⟩
          obtain ⟨pc, seenB⟩ := back_at S hg frame H ops (.inr ⟨_, hcop⟩) ha2 BA cb
          have hpin : pin.ctx = (R.T.st k'.1).m.regs (P.X g).arch.ctxReg := by
            obtain ⟨_, _, _, -, -, ⟨h, -⟩, -⟩ := id H.body
            rw [eA, hctx]; exact h.trans cb.ctxAddr.symm
          have wf_get : BeamcProofs.SsaSym.PrimTyped (P.X g).f .MapGetElements dsM.val usM.val := by
            have wf := (F.edge.wf.2 bM sbM QM.hb).1 _ (List.mem_of_getElem? QM.hk)
            rwa [hpop_eq] at wf
          obtain ⟨σ1m, _, bm, km, sbm, dsm, popm, usm, flm, runm, -, stopm, -, Qm, -, -, -, -, -, ⟨resLenm, pairRow⟩⟩ :=
            map_prim_core R0 S hg H.path.2.1 H.tgt H.hpc H.hs H.iter H.event H.body
              (BeamcProofs.RouteB.Checker.CallHomes.bar_at H).2.1 H.facts H.noNew H.call hcop al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha2 B2
          obtain ⟨eσm, -⟩ := sil_det runm run stopm stop
          rw [eσm] at Qm
          obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Qm.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
            (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Qm.hk).1) (QM.pc.symm.trans Qm.pc)
          have eQ := Option.some.inj (QM.hk.symm.trans Qm.hk)
          injection eQ with eds epop _ efl
          have hfl_some : flm.isSome = true := by rw [← efl, hflM_eq]; rfl
          obtain ⟨vals0, ar10, res0, terms0, -, l10, hfin0, hbars0⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish H.event
          have hbar0_ex : ∃ bar0, ps'.bars.val[psT.bars.val.length]? = some bar0 :=
            ⟨_, by rw [hbars0, List.getElem?_append_right le_rfl]; simp only [Nat.sub_self, List.getElem?_cons_zero]; rfl⟩
          obtain ⟨bar0, hbar0⟩ := hbar0_ex
          have hcret_val : (UScalar.cast .U32 (P.W g).p0.ri.cret).val = P.arch.retReg := by
            rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
            · exact S.prod.cret g
            · rw [S.prod.cret g, x86]; decide
          have hlen_bar0 : bar0.results.val.length = nr2.val + 1 := (places bar0 hbar0).1
          have hflag0_ex : ∃ flag0, bar0.results.val[0]? = some flag0 := by
            have hlt : 0 < bar0.results.val.length := by omega
            exact ⟨bar0.results.val[0]'hlt, List.getElem?_eq_getElem hlt⟩
          obtain ⟨flag0, hflag0⟩ := hflag0_ex
          have hres_split := (resLenm (by rw [← epop]; exact hpop_eq) _ H.path.2.2.1 H.facts2.2.2.1 bar0 hbar0).2 hfl_some
          obtain ⟨T, hflag_at, hreg_flag, hflag0_fresh2⟩ :
              (CallTgt (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin c
                (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0
                ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
                ∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
                  HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1) ∧
                  RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) ∧
              Has (wArena ar2) st2 (.reg (UScalar.cast .U32 (P.W g).p0.ri.cret).val) flag0.val ∧
              (∀ q, BeamcProofs.RouteB.Checker.MachInv.RegHolds st2 q flag0.val →
                q = (P.W g).p0.ri.cret.val) ∧
              (∃ kf, (BeamcProofs.RouteB.Checker.MachInv.wArena ar2)[flag0.val]? = some (.Fresh kf)) := by
            rcases hres_split with hbar_pair0 | ⟨eE, heE, hstE, hemptyE⟩
            · have hbar_res0 := hbar_pair0.1
              have nmd : BeamcProofs.CertCheck.CutWalk.ResNamed ar psT ps' step := by
                obtain ⟨e, he, hst, -⟩ := hbar_res0
                exact .inr ⟨e, he, hst⟩
              have hflag0_shape : (∃ kf, ar.nodes.val[flag0.val]? = some (.Fresh kf)) ∧
                  (∀ j d x, dsm.val[j]? = some d → bar0.results.val[j + 1]? = some x →
                    ar.nodes.val[x.val]? = some (.Val d)) := by
                obtain ⟨e, he, hst, he2⟩ := hbar_res0
                obtain ⟨ss, b0, k0, hpair_ss, hsrc_row⟩ := hbar_pair0.2
                have hpx_pi : ∃ px, (P.X g).cert.paths.val[pi.val]? = some px := by
                  have hlt : pi.val < (P.X g).cert.paths.val.length :=
                    (BeamcProofs.CertCheck.CutWalk.src_walk_of_accepted H.path.2.1).2.1
                  exact ⟨(P.X g).cert.paths.val[pi.val]'hlt, List.getElem?_eq_getElem hlt⟩
                obtain ⟨px0, hpx0⟩ := hpx_pi
                obtain ⟨eb0, ek0⟩ := pairRow px0 ss b0 k0 hpx0 (hpair_ss px0 hpx0) hsrc_row
                have hshape := BeamcProofs.CertCheck.NoFresh.mapGet_shape_of_accepted
                  R0 CutStepGlue.gcGrows H.path.2.2.1 H.path.2.1 H.tgt H.hpc H.hs
                  (F.fwd ci H.hs) H.iter H.event H.facts2 he hst hpair_ss
                  hsrc_row (by rw [eb0]; exact Qm.hb) (by
                    rw [ek0]
                    have hhk := Qm.hk
                    rw [← epop, ← efl, hpop_eq, hflM_eq] at hhk
                    exact hhk)
                refine ⟨?_, fun j d x hdj hxj => ?_⟩
                · obtain ⟨fl, kf, hfl, hkf⟩ := hshape.1
                  have h0 : e.2.val[0]? = some flag0 := by rw [he2]; exact hflag0
                  obtain rfl := Option.some.inj (hfl.symm.trans h0)
                  exact ⟨kf, hkf⟩
                · exact hshape.2 j d x hdj (by rw [he2]; exact hxj)
              have hbar0_res : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
                  ∀ q ∈ bar.results.val, ∀ u, ar.nodes.val[q.val]? = some (.Val u) →
                    (P.X g).f.val_types.val[u.val]? = some .Term := by
                intro bar hb q hq u hu
                obtain rfl : bar = bar0 := Option.some.inj (hb.symm.trans hbar0)
                obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
                cases idx with
                | zero =>
                  obtain ⟨kf, hkf⟩ := hflag0_shape.1
                  have h0 : bar.results.val[0]? = some (bar.results.val[0]'hidx) := List.getElem?_eq_getElem hidx
                  obtain rfl := Option.some.inj (hflag0.symm.trans h0)
                  rw [hkf] at hu; cases hu
                | succ j =>
                  have hj_lt : j < dsm.val.length := by
                    have := (resLenm (by rw [← epop]; exact hpop_eq) _ H.path.2.2.1 H.facts2.2.2.1 bar hbar0).1
                    rw [hfl_some] at this; simp only [↓reduceIte] at this; omega
                  have hdv := hflag0_shape.2 j (dsm.val[j]'hj_lt) (bar.results.val[j + 1]'hidx)
                    (List.getElem?_eq_getElem hj_lt) (List.getElem?_eq_getElem hidx)
                  rw [hdv] at hu
                  obtain rfl : u = dsm.val[j]'hj_lt := by cases hu; rfl
                  have hd_mem : dsm.val[j]'hj_lt ∈ dsM.val := by
                    have hdeq : dsm.val = dsM.val := congrArg (·.val) eds.symm
                    exact hdeq ▸ List.getElem_mem hj_lt
                  exact wf_get.2.2 _ hd_mem
              have resTyT : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
                  ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term := hbar0_res
              have hnodup_bar0 : bar0.results.val.Nodup := by
                obtain ⟨e, he, hst, he2⟩ := hbar_res0
                have ht_copy := H.tgt
                unfold BeamcProofs.CertCheck.CutWalk.TgtAt at ht_copy
                obtain ⟨_, _, _, _, _, _, _, _, _, ar40, br0, _, _, _, ar4s0, _, _, _, _, _, -, -, hpr0, -, -, -, -, hasp0, -, hw0⟩ := ht_copy
                obtain ⟨hpre4s, hov4s, -, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp0
                have hgr_ev := BeamcProofs.CertCheck.Walk.grow_trans
                  (iter_grow H.iter (good_of_event H.event))
                  (BeamcProofs.CertCheck.CutWalk.tgt_event_grow (BeamcProofs.CertCheck.CutWalk.barGrows CutStepGlue.gcGrows) H.event)
                have hgr_y := BeamcProofs.CertCheck.CutWalk.walkRun_grow R0 CutStepGlue.gcGrows
                  (BeamcProofs.CertCheck.CutWalk.barGrows CutStepGlue.gcGrows) hw0 (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running H.iter))
                have hgr_ev := BeamcProofs.CertCheck.Walk.grow_trans hgr_y hgr_ev
                have no40 : ar40.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
                  ⟨hpre4s.trans hgr_ev.1, fun h => hgr_ev.2 (hov4s h)⟩
                  H.facts2.2.2.1
                have hnd := BeamcProofs.CertCheck.PairedVal.paired_results_nodup hpr0 no40 e
                  (by
                    obtain ⟨-, -, -, ws00, hps00⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp0
                    rwa [← (show psT.bar_res = br0 by
                      rw [BeamcProofs.CertCheck.ResVal.walkRun_barRes hw0, hps00]; rfl)])
                rwa [← he2]
              have hflag0_ne_none : flag0 ≠ ssa_sym.sym.NONE := by
                obtain ⟨kf, hkf⟩ := hflag0_shape.1
                have hlt := (List.getElem?_eq_some_iff.mp hkf).1
                have hbd : ar.nodes.val.length ≤ 4294967295 := H.facts.2.2.2.1
                have hnone : ssa_sym.sym.NONE.val = 4294967295 := by unfold ssa_sym.sym.NONE; rfl
                intro heq; subst heq; omega
              have hflag0_fresh : ∃ kf, (BeamcProofs.RouteB.Checker.MachInv.wArena ar)[flag0.val]? = some (.Fresh kf) := by
                obtain ⟨kf, hkf⟩ := hflag0_shape.1
                exact ⟨kf, BeamcProofs.CertCheck.Rebuild.w_plain hkf (by rfl)⟩
              obtain ⟨hflag_at, hsrt2, hflag_uniq⟩ := hflag_fn bar0 hbar0 flag0 hflag0 hflag0_ne_none
              have hflag_pre : BeamcProofs.CertCheck.PendFresh.NoKid flag0.val ar ∧
                  ¬ BeamcProofs.CertCheck.LiveWalk.StateNodeF st flag0.val ∧
                  (∀ q ∈ st.csr_homes.val, q.2.val ≠ flag0.val) ∧
                  (∀ op' imm' args' roots', a2.kind = .Barrier op' imm' args' roots' →
                    ∀ ad wd, opt_verify.seg.Loc.Mem ad wd ∈ roots'.val → ad.val ≠ flag0.val) ∧
                  (∀ p ∈ psT.lits.v.val, p.1.val ≠ flag0.val) ∧
                  BeamcProofs.CertCheck.InArenaWalk.Kept (P.X g).abi.heap_reg ar st := by
                obtain ⟨e, he, hst, he2⟩ := hbar_res0
                have ht0 := H.tgt
                unfold BeamcProofs.CertCheck.CutWalk.TgtAt at ht0
                obtain ⟨hpc0, hpx0, hsg0, w10, ar30, st00, stM00, env0, rd0, ar40, br0, bf0, tr0, sp00, ar4s0, st2s0, ps00, al0, smf0, q0, hsr0, hal0, hpr0, htr0, hsm0, hbf0, hsp0, hasp0, hsmf0, hw0⟩ := ht0
                have g34 := BeamcProofs.CertCheck.CutWalk.paired_results_grow hpr0
                obtain ⟨hpre4s0, hov4s0, -, ws00, hps00⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp0
                have g4s : BeamcProofs.CertCheck.AddSound.Grows ar40 ar4s0 := ⟨hpre4s0, hov4s0⟩
                have g4y_raw := BeamcProofs.CertCheck.CutWalk.walkRun_grow R0 CutStepGlue.gcGrows
                  (BeamcProofs.CertCheck.CutWalk.barGrows CutStepGlue.gcGrows) hw0 (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running H.iter))
                have g4y : BeamcProofs.CertCheck.AddSound.Grows ar40 y.1 := BeamcProofs.CertCheck.LiveWalk.grows_trans g4s g4y_raw
                have gyar : BeamcProofs.CertCheck.Walk.Grow (y.1, y.2.1) (ar, st) :=
                  iter_grow H.iter (good_of_event H.event)
                have hoy : y.1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gyar H.facts.2.2.1
                have ho4 : ar40.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g4y hoy
                have hbr0 : psT.bar_res = br0 := by
                  rw [BeamcProofs.CertCheck.ResVal.walkRun_barRes hw0, hps00]; rfl
                have he_br0 : e ∈ br0.val := by rwa [← hbr0]
                have hflag_br0 : flag0 ∈ e.2.val := by
                  rw [he2]; exact List.mem_of_getElem? hflag0
                obtain ⟨-, hfresh_pr⟩ := BeamcProofs.CertCheck.PairedVal.paired_results_fresh hpr0
                obtain ⟨kf4, hfr_ar4, hge3⟩ : ∃ kf4, ar40.nodes.val[flag0.val]? = some (.Fresh kf4) ∧
                    ar30.nodes.val.length ≤ flag0.val := by
                  rcases hfresh_pr e he_br0 flag0 hflag_br0 with hov | ⟨kv, hkv, -⟩ | ⟨kf4, hkf4, hge3⟩
                  · rw [ho4] at hov; cases hov
                  · exfalso
                    have hp := BeamcProofs.CertCheck.AddSound.prefix_getElem? (g4y.1.trans gyar.1) hkv
                    obtain ⟨kf, hkf⟩ := hflag0_shape.1
                    rw [hp] at hkf; cases hkf
                  · exact ⟨kf4, hkf4, hge3⟩
                have hnn : flag0.val ≠ ssa_sym.sym.NONE.val := fun heq => hflag0_ne_none (UScalar.eq_of_val_eq heq)
                obtain ⟨homes0, ar10, hch0, hcsr0⟩ := BeamcProofs.CertCheck.HomesStart.startRun_homes hsr0
                have g13 := BeamcProofs.CertCheck.StartGrows.startGrows (P.X g) ci.val ar0 w0 w10 ar30 st00 env0 rd0 lits hsr0 homes0 ar10 hch0
                have h01 := BeamcProofs.CertCheck.BootRun.csr_home_nodes_grows hch0
                have hpreF : (P.W g).arF.nodes.val <+: ar.nodes.val :=
                  (F.grow i pi ci ar0 w0 y psT lits H.path.2.1 H.tgt).trans gyar.1
                have hwfC : BeamcProofs.SsaSym.W.Arena.WF (wArena (P.W g).arF) := by
                  intro i' nd hnd
                  have := H.facts.1 i' nd (BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix hpreF) hnd)
                  exact this
                have hgeC : (P.W g).arF.nodes.val.length ≤ flag0.val := by
                  obtain ⟨_, _, _, _, hP0, -⟩ := H.path.2.1
                  rw [F.arP] at hP0
                  have h13l := g13.1.length_le
                  have h01l := h01.1.length_le
                  have hP0l := hP0.length_le
                  omega
                have hseg := check_segment_avoid hwfC (G.chk ci H.hs) hgeC hnn
                have hcsr_walk : ∀ m z psz qz,
                    BeamcProofs.CertCheck.CutWalk.WalkRun ((P.X g).segs.val[ci.val]'H.hs)
                      (alloc.vec.Vec.deref ((P.X g).cert.cut.paths.val[pi.val]'H.hpc).g_arms)
                      { f := (P.X g).f, pc := (P.X g).cert.cut.paths.val[pi.val]'H.hpc, px := (P.X g).cert.paths.val[pi.val]'hpx0 }
                      (ar4s0, st2s0, { step := 0#u32, choice := 0#u32 },
                        certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
                      ps00 (smf0, w10) m z psz qz →
                    (z.2.2.2.2 = true ∨ ∀ k, z.2.2.2.1 = .Bad k → k = opt_verify.VALID) →
                    ∀ q ∈ z.2.1.csr_homes.val, q.2.val ≠ flag0.val := by
                  intro m z psz qz hwm hz q hq
                  have heq := BeamcProofs.CertCheck.HomesWalk.walkRun_homes R0 hwm hz
                  have hmf0 := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm0
                  obtain ⟨-, -, ⟨_, _, _, hst2s⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp0
                  rw [heq, hst2s, hmf0, hcsr0] at hq
                  have hsp := (BeamcProofs.CertCheck.CsrHomesAt.csr_home_nodes_spec hch0).2
                  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
                  have hpre1 : ar10.nodes.val <+: ar.nodes.val := g13.1.trans (g34.1.trans (g4y.1.trans gyar.1))
                  have hwf1 : BeamcProofs.SsaSym.W.Arena.WF (wArena ar10) := by
                    intro i' nd hnd
                    exact H.facts.1 i' nd (BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix hpre1) hnd)
                  have g1ar : BeamcProofs.CertCheck.AddSound.Grows ar10 ar :=
                    BeamcProofs.CertCheck.LiveWalk.grows_trans g13
                      (BeamcProofs.CertCheck.LiveWalk.grows_trans g34 (BeamcProofs.CertCheck.LiveWalk.grows_trans g4y gyar))
                  have ho1 : ar10.overflow = false :=
                    BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1ar H.facts.2.2.1
                  obtain ⟨_, _, _, hha⟩ := hsp idx (homes0.val[idx]'hidx) (List.getElem?_eq_getElem hidx)
                  have hat := hha ar10 hwf1 (List.prefix_refl _) ho1 ho1
                  have hlt1 : (homes0.val[idx]'hidx).2.val < ar10.nodes.val.length := by
                    simpa only [wArena, List.length_map] using BeamcProofs.CertCheck.SegprodSound.arith_lt hat.1
                  have h13l := g13.1.length_le
                  omega
                have hcsr_y := hcsr_walk i y psT q0 hw0 (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running H.iter))
                have hcsr_ar : ∀ q ∈ st.csr_homes.val, q.2.val ≠ flag0.val := by
                  have hyr : y.2.2.2.2 = true := BeamcProofs.RouteB.Checker.Walk.iter_running H.iter
                  have heq : BeamcProofs.CertCheck.HomesWalk.fixedPart st = BeamcProofs.CertCheck.HomesWalk.fixedPart y.2.1 := by
                    rcases y with ⟨yr1, yr2, yr3, yr4, yr5⟩
                    dsimp only at hyr
                    subst hyr
                    exact BeamcProofs.CertCheck.HomesWalk.iter_fixed R0 _ _ a2 H.iter ha2 (fun _ _ h => by cases h)
                  have heq1 : st.csr_homes = y.2.1.csr_homes := congrArg Prod.fst heq
                  rwa [heq1]
                have hwf3 : ∀ i nd, (wArena ar30)[i]? = some nd →
                    ∀ ch ∈ BeamcProofs.CertCheck.EvalStable.kidsW nd, ch ≠ ssa_sym.sym.NONE → ch.val < i := by
                  intro i nd hnd ch hch hne
                  have hpre3 : ar30.nodes.val <+: ar.nodes.val := g34.1.trans (g4y.1.trans gyar.1)
                  have hnd' := BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix hpre3) hnd
                  have hw := H.facts.1 i nd hnd'
                  cases nd with
                  | Add a b | Sub a b | And a b | Or a b | Xor a b | Mul a b | SetCC _ a b | Opaque _ a b =>
                    simp only [BeamcProofs.CertCheck.EvalStable.kidsW, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hch
                    rcases hch with rfl | rfl
                    · exact hw.1
                    · exact hw.2
                  | Shift _ a _ | Load a _ | InMem a _ =>
                    simp only [BeamcProofs.CertCheck.EvalStable.kidsW, List.mem_singleton] at hch
                    subst hch; exact hw
                  | Op o a b =>
                    simp only [BeamcProofs.CertCheck.EvalStable.kidsW, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hch
                    have hraw : ar.nodes.val[i]? = some (.Op o a b) := by
                      simp only [wArena, List.getElem?_map, Option.map_eq_some_iff] at hnd'
                      obtain ⟨rn, hrn, hmap⟩ := hnd'
                      cases rn <;> simp [BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
                        BeamcProofs.RouteB.Checker.MachInv.decodeLeaf,
                        BeamcProofs.SsaSym.W.ofExtracted] at hmap
                      · rcases hmap with ⟨rfl, rfl, rfl⟩; exact hrn
                      · split_ifs at hmap <;> simp at hmap
                    have hvk := (H.facts.2.2.2.2 i o a b).1 hraw
                    rcases hch with rfl | rfl
                    · exact hvk.1 hne
                    · exact hvk.2.1 hne
                  | Fails o a b =>
                    simp only [BeamcProofs.CertCheck.EvalStable.kidsW, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hch
                    have hraw : ar.nodes.val[i]? = some (.Fails o a b) := by
                      simp only [wArena, List.getElem?_map, Option.map_eq_some_iff] at hnd'
                      obtain ⟨rn, hrn, hmap⟩ := hnd'
                      cases rn <;> simp [BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
                        BeamcProofs.RouteB.Checker.MachInv.decodeLeaf,
                        BeamcProofs.SsaSym.W.ofExtracted] at hmap
                      · rcases hmap with ⟨rfl, rfl, rfl⟩; exact hrn
                      · split_ifs at hmap <;> simp at hmap
                    have hvk := (H.facts.2.2.2.2 i o a b).2 hraw
                    rcases hch with rfl | rfl
                    · exact hvk.1 hne
                    · exact hvk.2.1 hne
                  | _ => simp [BeamcProofs.CertCheck.EvalStable.kidsW] at hch
                have nk0 := BeamcProofs.CertCheck.PendFresh.paired_results_noKid hwf3 hpr0 hge3 hnn
                have hnst0 : ¬ BeamcProofs.CertCheck.LiveWalk.StateNodeF stM00 flag0.val := by
                  have hmf0 := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm0
                  have g3ar : BeamcProofs.CertCheck.AddSound.Grows ar30 ar :=
                    BeamcProofs.CertCheck.LiveWalk.grows_trans g34 (BeamcProofs.CertCheck.LiveWalk.grows_trans g4y gyar)
                  have sh := BeamcProofs.CertCheck.StartNodes.startShape_of_startRun hsr0 ⟨List.prefix_refl _, id⟩
                    (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g3ar H.facts.2.2.1)
                  intro hs
                  have hsb := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_below hsm0
                  have hs0 : BeamcProofs.CertCheck.LiveWalk.StateNodeF st00 flag0.val := by
                    rw [hmf0] at hs
                    rcases hs with h | h
                    · left
                      rcases h with h | h | ⟨e, he, hv⟩ | h | h
                      · exact .inl h
                      · exact .inr (.inl h)
                      · rcases hsb.2.1 e he with he0 | ⟨ht0, -⟩
                        · exact .inr (.inr (.inl ⟨e, he0, hv⟩))
                        · exact .inr (.inr (.inr (.inr ⟨e.1, ht0, hv⟩)))
                      · exact .inr (.inr (.inr (.inl h)))
                      · exact .inr (.inr (.inr (.inr h)))
                    · exact .inr h
                  have hlt : flag0.val < ar30.nodes.val.length := by
                    have ex : ∃ w, (wArena ar30)[flag0.val]? = some w := by
                      rcases sh.named flag0.val hs0 with ⟨w, hw, -⟩ | hsp'
                      · exact ⟨w, hw⟩
                      · obtain ⟨w, hw, -⟩ := hsp' flag0.val .refl
                        exact ⟨w, hw⟩
                    obtain ⟨w, hw⟩ := ex
                    have := (List.getElem?_eq_some_iff.mp hw).1
                    simpa only [wArena, List.length_map] using this
                  omega
                obtain ⟨est_step, -⟩ := barrier_at H.iter
                have hba_walk : ∀ m z psz qz,
                    BeamcProofs.CertCheck.CutWalk.WalkRun ((P.X g).segs.val[ci.val]'H.hs)
                      (alloc.vec.Vec.deref ((P.X g).cert.cut.paths.val[pi.val]'H.hpc).g_arms)
                      { f := (P.X g).f, pc := (P.X g).cert.cut.paths.val[pi.val]'H.hpc, px := (P.X g).cert.paths.val[pi.val]'hpx0 }
                      (ar4s0, st2s0, { step := 0#u32, choice := 0#u32 },
                        certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
                      ps00 (smf0, w10) m z psz qz →
                    BeamcProofs.CertCheck.Walk.Grow (z.1, z.2.1) (y.1, y.2.1) →
                    z.2.2.2.2 = true → z.1.overflow = false →
                    BeamcProofs.CertCheck.SubstState.Below (z.1, z.2.1) := by
                  intro m z psz qz hwm hgz hzr _
                  have hfz : BeamcProofs.CertCheck.Walk.Facts z.1 :=
                    BeamcProofs.CertCheck.Walk.facts_back' (BeamcProofs.CertCheck.Walk.grow_trans hgz gyar) H.facts
                  exact (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R0 CutStepGlue.gcGrows
                    ⟨hpc0, hpx0, hsg0, w10, ar30, st00, stM00, env0, rd0, ar40, br0, bf0, tr0, sp00, ar4s0, st2s0, ps00, al0, smf0, qz,
                      hsr0, hal0, hpr0, htr0, hsm0, hbf0, hsp0, hasp0, hsmf0, hwm⟩
                    (.inl hzr) hfz).1.1
                have hsrt_walk : ∀ m z psz qz,
                    BeamcProofs.CertCheck.CutWalk.WalkRun ((P.X g).segs.val[ci.val]'H.hs)
                      (alloc.vec.Vec.deref ((P.X g).cert.cut.paths.val[pi.val]'H.hpc).g_arms)
                      { f := (P.X g).f, pc := (P.X g).cert.cut.paths.val[pi.val]'H.hpc, px := (P.X g).cert.paths.val[pi.val]'hpx0 }
                      (ar4s0, st2s0, { step := 0#u32, choice := 0#u32 },
                        certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
                      ps00 (smf0, w10) m z psz qz →
                    BeamcProofs.CertCheck.Walk.Grow (z.1, z.2.1) (y.1, y.2.1) →
                    (z.2.2.2.2 = true ∨ ∀ k, z.2.2.2.1 = .Bad k → k = opt_verify.VALID) →
                    z.1.overflow = false → BeamcProofs.CertCheck.RegFile.Sorted z.2.1.regs.val := by
                  intro m z psz qz hwm hgz hz _
                  have hfz : BeamcProofs.CertCheck.Walk.Facts z.1 :=
                    BeamcProofs.CertCheck.Walk.facts_back' (BeamcProofs.CertCheck.Walk.grow_trans hgz gyar) H.facts
                  exact (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R0 CutStepGlue.gcGrows
                    ⟨hpc0, hpx0, hsg0, w10, ar30, st00, stM00, env0, rd0, ar40, br0, bf0, tr0, sp00, ar4s0, st2s0, ps00, al0, smf0, qz,
                      hsr0, hal0, hpr0, htr0, hsm0, hbf0, hsp0, hasp0, hsmf0, hwm⟩
                    hz hfz).1.1.1
                have hMv_walk : ∀ m z psz qz,
                    BeamcProofs.CertCheck.CutWalk.WalkRun ((P.X g).segs.val[ci.val]'H.hs)
                      (alloc.vec.Vec.deref ((P.X g).cert.cut.paths.val[pi.val]'H.hpc).g_arms)
                      { f := (P.X g).f, pc := (P.X g).cert.cut.paths.val[pi.val]'H.hpc, px := (P.X g).cert.paths.val[pi.val]'hpx0 }
                      (ar4s0, st2s0, { step := 0#u32, choice := 0#u32 },
                        certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
                      ps00 (smf0, w10) m z psz qz →
                    (z.2.2.2.2 = true ∨ ∀ k, z.2.2.2.1 = .Bad k → k = opt_verify.VALID) →
                    ∀ mv ∈ z.2.1.moved.val, mv.1.val ≤ z.2.1.epoch.val := by
                  intro m z psz qz hwm hz
                  have up0 : BeamcProofs.CertCheck.MovedRec.UpTo st2s0 := by
                    obtain ⟨-, h1, h2⟩ := BeamcProofs.CertCheck.TagsWalk.startRun_facts hsr0
                    have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm0
                    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf
                    obtain ⟨-, -, ⟨_, _, _, hst2s⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp0
                    exact ⟨by rw [hst2s, hmf, h1]; simp, by rw [hst2s, hmf, h2]; simp⟩
                  exact ((BeamcProofs.CertCheck.MovedRec.run_later R0
                    (BeamcProofs.CertCheck.WalkRecord.rtg_of_walkRun hwm) hz).2 up0).1
                have hbr_walk : ∀ m ar' st' cur' step' op' imm' args' psz qz ar2' st2' ps1' cur2',
                    BeamcProofs.CertCheck.CutWalk.WalkRun ((P.X g).segs.val[ci.val]'H.hs)
                      (alloc.vec.Vec.deref ((P.X g).cert.cut.paths.val[pi.val]'H.hpc).g_arms)
                      { f := (P.X g).f, pc := (P.X g).cert.cut.paths.val[pi.val]'H.hpc, px := (P.X g).cert.paths.val[pi.val]'hpx0 }
                      (ar4s0, st2s0, { step := 0#u32, choice := 0#u32 },
                        certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
                      ps00 (smf0, w10) m
                      (ar', st', cur', .Barrier step' op' imm' args', false) psz qz →
                    certcheck_mach.path_check.tgt_event ar' ((P.X g).segs.val[ci.val]'H.hs) st' psz cur'
                      (.Barrier step' op' imm' args') = ok ((opt_verify.VALID, none), ar2', st2', ps1', cur2') →
                    (∀ b ∈ ps1'.bars.val, b ∈ psT.bars.val) →
                    ∀ e' ∈ psz.bar_res.val, e'.1 = step' → ∀ t ∈ e'.2.val, t.val ≠ flag0.val := by
                  intro m ar' st' cur' step' op' imm' args' psz qz ar2' st2' ps1' cur2' hwm htem hbu e' he' hst' t ht' heq
                  have hbr_eq := BeamcProofs.CertCheck.ResVal.walkRun_barRes hwm
                  have he'_br0 : e' ∈ br0.val := by rw [hbr_eq, hps00] at he'; exact he'
                  have hne_e : e' ≠ e := by
                    intro heq_e; subst heq_e
                    obtain ⟨_, _, res', _, -, -, -, hbars1⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish htem
                    have hmem_ps1 : { step := step', op := op', imm := imm', args := args', results := res', epoch := st'.epoch } ∈ ps1'.bars.val := by
                      rw [hbars1]; exact List.mem_append_right _ (List.mem_singleton_self _)
                    have hmem_psT := hbu _ hmem_ps1
                    have hB := BeamcProofs.CertCheck.BarStepOnce.barsBelow_walk
                      (BeamcProofs.CertCheck.BarStepOnce.segFwd_of_check_segment (G.chk ci H.hs)) hw0 rfl
                      (by unfold BeamcProofs.CertCheck.CutWalk.CurRun
                          simpa [BeamcProofs.Ssa.deref_val] using H.path.2.2.1.2.2) (by rw [hps00]; rfl)
                    have hlt_s : step'.val < y.2.2.1.step.val :=
                      hB.1 (fun h => by rw [BeamcProofs.RouteB.Checker.Walk.iter_running H.iter] at h; cases h) _ hmem_psT
                    rw [← est_step] at hlt_s
                    exact Nat.ne_of_lt hlt_s (congrArg UScalar.val (hst'.symm.trans hst))
                  have htv : t = flag0 := UScalar.eq_of_val_eq heq
                  subst htv
                  have heq_e : e' = e :=
                    BeamcProofs.CertCheck.PairedVal.paired_results_disj hpr0 ho4 e' he'_br0 e he_br0 t ht' hflag_br0
                  exact absurd heq_e hne_e
                have hfr_ar4s : ar4s0.nodes.val[flag0.val]? = some (.Fresh kf4) :=
                  BeamcProofs.CertCheck.AddSound.prefix_getElem? g4s.1 hfr_ar4
                have ho4s : ar4s0.overflow = false :=
                  BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.LiveWalk.grows_trans g4y_raw gyar) H.facts.2.2.1
                obtain ⟨nk0s, hnst0s⟩ := BeamcProofs.CertCheck.PendFresh.apply_src_projs_noKid hasp0 hfr_ar4 nk0 hnst0
                  (fun t ht heq => hnst0 (.inl (.inr (.inr (.inr (.inr ⟨t, ht, heq⟩))))))
                  (fun q hq => by cases hq) ho4s
                obtain ⟨nky, nsty⟩ := BeamcProofs.CertCheck.PendFresh.walkRun_noKid R0 CutStepGlue.gcGrows hw0
                  (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running H.iter)) hoy hfr_ar4s hnn nk0s hnst0s
                  hba_walk hsrt_walk hcsr_walk hMv_walk hseg hbr_walk
                have ha2_s : ((P.X g).segs.val[ci.val]'H.hs).steps.val[step.val]? = some a2 := by
                  simpa [est_step] using ha2
                obtain ⟨hfails2, hws2, hkind2, hbar2⟩ := hseg step.val a2 ha2_s
                have hfr_y : y.1.nodes.val[flag0.val]? = some (.Fresh kf4) :=
                  BeamcProofs.CertCheck.AddSound.prefix_getElem? g4y.1 hfr_ar4
                obtain ⟨nk_ar, nst_ar⟩ : BeamcProofs.CertCheck.PendFresh.NoKid flag0.val ar ∧
                    ¬ BeamcProofs.CertCheck.LiveWalk.StateNodeF st flag0.val := by
                  have hyr : y.2.2.2.2 = true := BeamcProofs.RouteB.Checker.Walk.iter_running H.iter
                  have hba_y := hba_walk i y psT q0 hw0 ⟨List.prefix_refl _, id⟩ hyr hoy
                  have hMv_y := hMv_walk i y psT q0 hw0 (.inl hyr)
                  rcases y with ⟨yr1, yr2, yr3, yr4, yr5⟩
                  dsimp only at hyr nky nsty hcsr_y hMv_y hfr_y hba_y
                  subst hyr
                  exact BeamcProofs.CertCheck.PendFresh.iter_noKid R0 CutStepGlue.gcGrows
                    _ _ a2 H.iter ha2 hfr_y hnn H.facts.2.2.1 hba_y
                    nky nsty hcsr_y hMv_y (fun _ k hk => by cases hk) hfails2 hws2 hkind2 (fun _ _ h => by cases h)
                have hlits_y : ∀ p ∈ psT.lits.v.val, p.1.val ≠ flag0.val := by
                  have hl0 : ∀ p ∈ lits.v.val, p.1.val ≠ flag0.val := by
                    have g3ar : BeamcProofs.CertCheck.AddSound.Grows ar30 ar :=
                      BeamcProofs.CertCheck.LiveWalk.grows_trans g34 (BeamcProofs.CertCheck.LiveWalk.grows_trans g4y gyar)
                    have sh := BeamcProofs.CertCheck.StartNodes.startShape_of_startRun hsr0 ⟨List.prefix_refl _, id⟩
                      (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g3ar H.facts.2.2.1)
                    intro p hp
                    obtain ⟨w, hw, -⟩ := sh.lits p hp p.1.val .refl
                    have hlt : p.1.val < ar30.nodes.val.length := by
                      have := (List.getElem?_eq_some_iff.mp hw).1
                      simpa only [wArena, List.length_map] using this
                    omega
                  have hl0s : ∀ p ∈ ps00.lits.v.val, p.1.val ≠ flag0.val := by
                    obtain ⟨-, -, -, ws00, hps00⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp0
                    rw [hps00]; exact hl0
                  exact (walkRun_lits_ne R0 CutStepGlue.gcGrows hw0 hl0s (.inr trivial)
                    (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running H.iter)) hoy hfr_ar4s hnn nk0s hnst0s
                    hba_walk hsrt_walk hcsr_walk hMv_walk hseg hbr_walk).1
                have hkept_ar : BeamcProofs.CertCheck.InArenaWalk.Kept (P.X g).abi.heap_reg ar st := by
                  have ht_ar : BeamcProofs.CertCheck.CutWalk.TgtAt (P.X g) pi ci ar0 w0 (i + 1)
                      (ar, st, cur, .Barrier step op imm args, false) psT lits :=
                    ⟨hpc0, hpx0, hsg0, w10, ar30, st00, stM00, env0, rd0, ar40, br0, bf0, tr0, sp00, ar4s0, st2s0, ps00, al0, smf0, q0,
                      hsr0, hal0, hpr0, htr0, hsm0, hbf0, hsp0, hasp0, hsmf0, .iter hw0 H.iter⟩
                  exact BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R0 CutStepGlue.gcGrows ht_ar
                    (.inr fun _ h => by cases h) H.facts
                exact ⟨nk_ar, nst_ar, hcsr_ar,
                  fun op' imm' args' roots' hk' ad wd hm => hbar2 op' imm' args' roots' hk' ad wd hm,
                  hlits_y, hkept_ar⟩
              have T := BeamcProofs.RouteB.Checker.BarTgtRun.barTgt_at_mapGet R0 CutStepGlue.gcGrows S r x86 hg G BF hmf frame epo pwo H (.inr ⟨_, hcop⟩) named ha2 BA
                (Nat.le_of_lt hlt) hin' trav' coll pc cb (by rw [seenB]) rfl rfl onlyR
                (by rintro _ (rfl | ⟨j0, -, rfl⟩)
                    · show (R.T.st k'.1).m.regs (P.W g).p0.ri.cret.val = _
                      rfl
                    · show (R.T.st k'.1).m.mem.read64 (pin.ctx + _) =
                        (R.T.st k'.1).m.mem.read64 ((R.T.st k'.1).m.regs (P.X g).arch.ctxReg + _); rw [hpin])
                (by rintro _ (rfl | ⟨j0, hj0, rfl⟩)
                    · rcases hres_br with ⟨vs, -, -, -, -, -, hret1, -, -, -, -⟩ | ⟨-, -, -, -, -, -, -, hret0, -, -, -⟩
                      · exact .inr (.inr (.inl ⟨true, by
                          simp only [BeamcProofs.CertCheck.RetWord.wordAt, Reads.ofState, Place.word, S.prod.cret g, ↓reduceIte]
                          exact hret1, nmd, fun bar hb r hr u hu hhas => by
                          obtain ⟨kf, hkf⟩ := hflag0_shape.1
                          have hrf : r.val = flag0.val :=
                            BeamcProofs.CertCheck.YoungBelowHeap0.regHolds_unique hsrt2 hhas hflag_at
                          rw [hrf, hkf] at hu; cases hu⟩))
                      · exact .inr (.inr (.inl ⟨false, by
                          simp only [BeamcProofs.CertCheck.RetWord.wordAt, Reads.ofState, Place.word, S.prod.cret g, Bool.false_eq_true, ↓reduceIte]
                          exact hret0, nmd, fun bar hb r hr u hu hhas => by
                          obtain ⟨kf, hkf⟩ := hflag0_shape.1
                          have hrf : r.val = flag0.val :=
                            BeamcProofs.CertCheck.YoungBelowHeap0.regHolds_unique hsrt2 hhas hflag_at
                          rw [hrf, hkf] at hu; cases hu⟩))
                    · rcases hres_br with ⟨vs, -, -, -, hds_vs, -, -, hreps, -, -, -⟩ | ⟨-, -, -, -, -, -, -, hret0, -, -, -⟩
                      · refine .inl ⟨?_, resTyT⟩
                        have hj0' : j0 < nM.val - 1 := by omega
                        have hj_lt : j0 < vs.length := by rw [← hds_vs, hdlen, hlenM]; exact hj0'
                        refine ⟨vs[j0]'hj_lt, ?_⟩
                        have hfa_get : ∀ {α β} {r : α → β → Prop} {l1 : List α} {l2 : List β},
                            List.Forall₂ r l1 l2 → ∀ k (h1 : k < l1.length) (h2 : k < l2.length), r l1[k] l2[k] := by
                          intro α β r l1 l2 hf
                          induction hf with
                          | nil => intro k h1; cases h1
                          | cons hr _ ih =>
                            intro k h1 h2
                            cases k with
                            | zero => exact hr
                            | succ k => exact ih k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
                        have hr := hfa_get hreps j0 (by simp; exact hj0') hj_lt
                        simp only [List.getElem_map, List.getElem_range] at hr
                        rw [wordAt_x S hg hctx (by omega)]; exact hr
                      · exact .inr (.inr (.inr ⟨flag0, UScalar.cast .U32 (P.W g).p0.ri.cret,
                          hflag0_fresh,
                          fun bar hb => by
                            obtain rfl : bar0 = bar := Option.some.inj (hbar0.symm.trans hb)
                            obtain ⟨hopE, hii, -, -⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.iter_args H.iter ha2 B2.kind
                            have hb_eq : bar0 = { step, op, imm, args, results := res0, epoch := st.epoch } := by
                              rw [hbars0, List.getElem?_append_right le_rfl] at hbar0
                              simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbar0
                              exact hbar0.symm
                            refine ⟨by rw [hb_eq]; dsimp only; rw [hopE]; unfold certcheck_mach.path_check.B_PRIM; rfl, ?_, hflag0⟩
                            rw [hb_eq]; dsimp only
                            obtain ⟨r1b, -, hdesc2⟩ := B2.desc
                            obtain ⟨_, _, _, -, -, -, hpk2, -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc2
                            rw [hii]
                            exact BeamcProofs.RouteB.Checker.PrimStep.prim_key_head hpk2,
                          fun q hq => by
                            exact hflag_uniq hnodup_bar0 (.inl hflag0_shape.1) hflag_pre.1 hflag_pre.2.1 hflag_pre.2.2.1 hflag_pre.2.2.2.1 q hq,
                          by
                            simp only [BeamcProofs.CertCheck.RetWord.wordAt, Reads.ofState, Place.word, hcret_val]
                            exact hret0,
                          by intro h; cases h⟩)))
                (fun _ _ => nmd)
                (fun bar hb q hq u hu => .inl (resTyT bar hb q hq u hu))
                (fun npin => by
                  refine ⟨flag0, UScalar.cast .U32 (P.W g).p0.ri.cret,
                    ⟨hflag0_fresh,
                     (fun e' he' hst' => by
                       have heq_e : e' = hbar_res0.choose :=
                         bar_res_step_uniq R0 CutStepGlue.gcGrows H.path.2.1 H.path.2.2.1 H.tgt H.hpc H.hs
                           (F.fwd ci H.hs) (BeamcProofs.RouteB.Checker.Walk.iter_running H.iter)
                           he' hbar_res0.choose_spec.1 (hst'.trans hbar_res0.choose_spec.2.1.symm)
                       subst heq_e
                       refine ⟨by rw [hbar_res0.choose_spec.2.2]; exact hflag0, fun j hj t ht' kf' hkf' => ?_⟩
                       obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
                       have hlen_t : j' < dsm.val.length := by
                         have := (resLenm (by rw [← epop]; exact hpop_eq) _ H.path.2.2.1 H.facts2.2.2.1 bar0 hbar0).1
                         rw [hfl_some] at this; simp only [↓reduceIte] at this
                         have ht_lt : j' + 1 < bar0.results.val.length := by
                           rw [← hbar_res0.choose_spec.2.2]; exact (List.getElem?_eq_some_iff.mp ht').1
                         omega
                       have hval := hflag0_shape.2 j' _ t (List.getElem?_eq_getElem hlen_t)
                         (by rwa [← hbar_res0.choose_spec.2.2])
                       rw [hval] at hkf'
                       nomatch hkf'),
                     (fun hs => hflag_pre.2.1 (.inl hs)),
                     hflag_pre.1,
                     hflag_pre.2.2.2.2.1,
                     (fun b o sz hsz hhw heq => by
                       have hb_eq : b = flag0 := UScalar.eq_of_val_eq heq
                       rw [hb_eq] at hhw
                       have hkept := hflag_pre.2.2.2.2.2
                       have hreg_nn : st.heap_reg ≠ ssa_sym.sym.NONE := by
                         intro h0
                         have hv := congrArg UScalar.val h0
                         rw [hkept.2.2, G.hreg, x86] at hv
                         simp [Arch.x86, ssa_sym.sym.NONE] at hv
                         exact absurd hv (by decide)
                       obtain ⟨⟨yv, hyv⟩, hall⟩ := hkept.2.1.2.2 (by rw [← hhw.1]; exact hflag0_ne_none) hhw.2.1 hreg_nn
                       have hlt_y : yv < ar.nodes.val.length := hkept.1.1.2.1 st.heap_reg.val yv hyv
                       have hbd : ar.nodes.val.length ≤ 4294967295 := H.facts.2.2.2.1
                       let yu : U32 := ⟨BitVec.ofNat 32 yv⟩
                       have hyu_val : yu.val = yv := by
                         show (BitVec.ofNat 32 yv).toNat = yv
                         rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                       rcases hall yu (by rwa [hyu_val]) with heq_y | ⟨k_off, hbo, -⟩
                       · have : yv = flag0.val := by rw [← hyu_val, heq_y, hhw.1]
                         exact hflag_pre.2.1 (.inl (.inl ⟨(st.heap_reg, yu), by
                           obtain ⟨e_r, he_r, hr1, hr2⟩ := hyv
                           have : e_r = (st.heap_reg, yu) := Prod.ext (UScalar.eq_of_val_eq hr1) (UScalar.eq_of_val_eq (hr2.trans hyu_val.symm))
                           rwa [← this], hyu_val.trans this⟩))
                       · rcases base_off_kid_or_eq hbo with heq_y | ⟨nd, hnd, hmem⟩
                         · have : yv = flag0.val := by rw [← hyu_val, heq_y, hhw.1]
                           exact hflag_pre.2.1 (.inl (.inl ⟨(st.heap_reg, yu), by
                             obtain ⟨e_r, he_r, hr1, hr2⟩ := hyv
                             have : e_r = (st.heap_reg, yu) := Prod.ext (UScalar.eq_of_val_eq hr1) (UScalar.eq_of_val_eq (hr2.trans hyu_val.symm))
                             rwa [← this], hyu_val.trans this⟩))
                         · exact hflag_pre.1 yu.val nd hnd st.heap0 hmem (congrArg UScalar.val hhw.1.symm)),
                     (fun b o sz _ htw heq => by
                       have hb_eq : b = flag0 := UScalar.eq_of_val_eq heq
                       rw [hb_eq] at htw
                       have hmem : flag0 ∈ st.terms.val := by
                         simpa [BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem htw.1
                       exact hflag_pre.2.1 (.inl (.inr (.inr (.inr (.inr ⟨flag0, hmem, rfl⟩))))))⟩,
                    fun bar hb y hy => by
                      obtain rfl : bar0 = bar := Option.some.inj (hbar0.symm.trans hb)
                      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
                      cases idx with
                      | zero =>
                        right
                        exact Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans hflag0)
                      | succ j =>
                        left
                        have hj_lt : j < dsm.val.length := by
                          have := (resLenm (by rw [← epop]; exact hpop_eq) _ H.path.2.2.1 H.facts2.2.2.1 bar0 hbar0).1
                          rw [hfl_some] at this; simp only [↓reduceIte] at this; omega
                        exact ⟨dsm.val[j]'hj_lt, hflag0_shape.2 j _ _ (List.getElem?_eq_getElem hj_lt) (List.getElem?_eq_getElem hidx)⟩,
                    fun pl hpl => hflag_uniq hnodup_bar0 (.inl hflag0_shape.1) hflag_pre.1 hflag_pre.2.1 hflag_pre.2.2.1 hflag_pre.2.2.2.1 pl hpl,
                    fun bar hb => by
                      obtain rfl : bar0 = bar := Option.some.inj (hbar0.symm.trans hb)
                      obtain ⟨hopE, hii, -, -⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.iter_args H.iter ha2 B2.kind
                      have hb_eq : bar0 = { step, op, imm, args, results := res0, epoch := st.epoch } := by
                        rw [hbars0, List.getElem?_append_right le_rfl] at hbar0
                        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbar0
                        exact hbar0.symm
                      rw [hb_eq]; dsimp only
                      refine ⟨by rw [hopE]; unfold certcheck_mach.path_check.B_PRIM; rfl, ?_⟩
                      obtain ⟨r1b, -, hdesc2⟩ := B2.desc
                      obtain ⟨_, _, _, -, -, -, hpk2, -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc2
                      rw [hii]
                      exact BeamcProofs.RouteB.Checker.PrimStep.prim_key_head hpk2,
                    hflag_at⟩)
                (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_rt S cs hereS fk hopP)
              exact ⟨T, hflag_at,
                fun q hq => by
                  have := hflag_uniq hnodup_bar0 (.inl hflag0_shape.1) hflag_pre.1 hflag_pre.2.1 hflag_pre.2.2.1 hflag_pre.2.2.2.1 (.reg q) hq
                  cases this; rfl,
                by
                  obtain ⟨kf, hkf⟩ := hflag0_shape.1
                  obtain ⟨st10, hfin0, -, -⟩ := hfin0
                  have hpre : ar.nodes.val <+: ar2.nodes.val :=
                    l10.1.trans (BeamcProofs.CertCheck.CutWalk.finishBarrier_grow CutStepGlue.gcGrows.2 hfin0).1
                  exact ⟨kf, BeamcProofs.CertCheck.Rebuild.w_plain (BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre hkf) (by rfl)⟩⟩
            · -- `.inr`: `eE.2.val = []` (`takes = true` in `prim_bo_row`); every result node is newly allocated `.Fresh` in `ar2`
              have nmd : BeamcProofs.CertCheck.CutWalk.ResNamed ar psT ps' step := .inr ⟨eE, heE, hstE⟩
              have hbr_empty : ∀ e' ∈ psT.bar_res.val, e'.1 = step → e'.2.val = [] := by
                intro e' he' hst'
                have heq_e : e' = eE :=
                  bar_res_step_uniq R0 CutStepGlue.gcGrows H.path.2.1 H.path.2.2.1 H.tgt H.hpc H.hs
                    (F.fwd ci H.hs) (BeamcProofs.RouteB.Checker.Walk.iter_running H.iter)
                    he' heE (hst'.trans hstE.symm)
                rw [heq_e]; exact hemptyE
              have noF_e : ∀ e ∈ psT.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, ∀ j,
                  ar.nodes.val[t.val]? ≠ some (.Fresh j) := by
                intro e he hst t ht; rw [hbr_empty e he hst] at ht; cases ht
              have hfin_vals := BeamcProofs.CertCheck.RetWord.barrier_finish H.event
              obtain ⟨valsE, ar1E, resE, termsE, hvE, l1E, hfinE, hbarsE⟩ := hfin_vals
              have hvalsE_nil : valsE.val = [] := by
                rcases hvE with h | ⟨e', he', hst', rfl⟩
                · exact h
                · exact hbr_empty e' he' hst'
              have hbar0_eqE : bar0 = { step, op, imm, args, results := resE, epoch := st.epoch } := by
                rw [hbarsE, List.getElem?_append_right le_rfl] at hbar0
                simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbar0
                exact hbar0.symm
              obtain ⟨st1E, hfinE, -, -⟩ := hfinE
              have hno1E : ar1E.overflow = false :=
                BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.CutWalk.finishBarrier_grow CutStepGlue.gcGrows.2 hfinE) H.facts2.2.2.1
              have hall_newE : ∀ q ∈ bar0.results.val, ar.nodes.val.length ≤ q.val ∧
                  ∃ kf, ar1E.nodes.val[q.val]? = some (.Fresh kf) := by
                intro q hq
                rw [hbar0_eqE] at hq; dsimp only at hq
                rcases l1E.2.2.2 q hq with h | h
                · rw [hvalsE_nil] at h; cases h
                · obtain ⟨hge, hlt1⟩ := h hno1E
                  have hnd1 := List.getElem?_eq_getElem hlt1
                  obtain ⟨kf, hkf⟩ := l1E.2.2.1 hno1E q.val _ hge hnd1
                  exact ⟨hge, kf, hnd1.trans (congrArg some hkf)⟩
              have hflag0_newE := hall_newE flag0 (List.mem_of_getElem? hflag0)
              have hflag0_fresh2E : ∃ kf, (BeamcProofs.RouteB.Checker.MachInv.wArena ar2)[flag0.val]? = some (.Fresh kf) := by
                obtain ⟨kf, hkf⟩ := hflag0_newE.2
                have hpre : ar1E.nodes.val <+: ar2.nodes.val :=
                  (BeamcProofs.CertCheck.CutWalk.finishBarrier_grow CutStepGlue.gcGrows.2 hfinE).1
                exact ⟨kf, BeamcProofs.CertCheck.Rebuild.w_plain (BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre hkf) (by rfl)⟩
              have hflag0_ne_noneE : flag0 ≠ ssa_sym.sym.NONE := by
                obtain ⟨kf, hkf⟩ := hflag0_newE.2
                have hlt := (List.getElem?_eq_some_iff.mp hkf).1
                have hbd : ar1E.nodes.val.length ≤ 4294967295 :=
                  (BeamcProofs.CertCheck.CutWalk.finishBarrier_grow CutStepGlue.gcGrows.2 hfinE).1.length_le.trans H.facts2.2.2.2.1
                have hnone : ssa_sym.sym.NONE.val = 4294967295 := by unfold ssa_sym.sym.NONE; rfl
                intro heq; subst heq; omega
              obtain ⟨hflag_atE, hsrt2E, hflag_uniqE⟩ := hflag_fn bar0 hbar0 flag0 hflag0 hflag0_ne_noneE
              have resTyE : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
                  ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term := by
                intro bar hb q hq u hu
                obtain rfl : bar = bar0 := Option.some.inj (hb.symm.trans hbar0)
                have hge := (hall_newE q hq).1
                have hlt := (List.getElem?_eq_some_iff.mp hu).1
                omega
              have hnd_bar0E : bar0.results.val.Nodup := by
                have hev := H.event
                unfold certcheck_mach.path_check.tgt_event at hev
                simp only at hev
                peel_bind hev as idxN
                peel_bind hev as ssN
                peel_bind hev as nresN
                peel_bind hev as ⟨vN, v1N, lN, v2N, vlN, v3N, i1N, i2N, i3N, i4N, i5N, v4N, v5N, i6N, i7N, v6N, v7N, v8N, v9N, v10N, v11N, vmvN, vpsN, vsdN, vcsN, vcxN, vltN, _, pvN⟩ with h0N
                rcases pvN with ⟨_, valsN⟩
                have hvN : valsN.val = [] := by
                  rcases (by simpa using BeamcProofs.CertCheck.TgtBarrier.loop0_vals h0N (.inl rfl) :
                      valsN.val = [] ∨ ∃ e ∈ psT.bar_res.val, e.1 = step ∧ e.2 = valsN) with h0 | ⟨e', he', hst', heq⟩
                  · exact h0
                  · simp [← heq, hbr_empty e' he' hst']
                have kN := BeamcProofs.CertCheck.WalkRecord.loop0_log h0N
                simp only at kN
                obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := kN
                change (Std.bind _ _) = _ at hev
                peel_bind hev as ⟨ar1N, resN⟩ with h1N
                change (Std.bind _ _) = _ at hev
                peel_bind hev as prevN
                change (Std.bind _ _) = _ at hev
                peel_bind hev as termsN
                change (Std.bind _ _) = _ at hev
                peel_bind hev as ⟨bN, ar3N, st1N, cur1N⟩ with hfN
                change (ite _ _ _) = _ at hev
                rw [ite_eq_iff] at hev
                rcases hev with ⟨hbN, hev⟩ | ⟨-, hev⟩
                · subst hbN
                  peel_bind hev as st1N
                  peel_bind hev as LN
                  peel_bind hev as v13N
                  peel_bind hev
                  peel_bind hev as b1N
                  change (ite _ _ _) = _ at hev
                  rw [ite_eq_iff] at hev
                  rcases hev with ⟨-, hev⟩ | ⟨-, hev⟩
                  · peel_bind hev as l1N
                    peel_bind hev as nowN
                    peel_bind hev as v12N
                    peel_bind hev as v16N with h16N
                    have eN := Result.ok_injective hev
                    simp only [Prod.mk.injEq, true_and] at eN
                    obtain ⟨rfl, -, rfl, -⟩ := eN
                    have hno1N : ar1N.overflow = false :=
                      BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.CutWalk.finishBarrier_grow CutStepGlue.gcGrows.2 hfN) H.facts2.2.2.1
                    have hres_nd : resN.val.Nodup := by
                      rcases BeamcProofs.CertCheck.TgtBarrier.loop1_shape h1N with heq | ⟨-, hnd⟩
                      · rw [heq, hvN]; simp
                      · exact hnd hno1N
                    have hbarsN := BeamcProofs.Ssa.push_ok _ _ _ h16N
                    rw [hbarsN, List.getElem?_append_right le_rfl] at hbar0
                    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbar0
                    rw [← hbar0]; exact hres_nd
                  · peel_bind hev as nowN
                    peel_bind hev as now1N
                    peel_bind hev as v11N
                    peel_bind hev as v16N with h16N
                    have eN := Result.ok_injective hev
                    simp only [Prod.mk.injEq, true_and] at eN
                    obtain ⟨rfl, -, rfl, -⟩ := eN
                    have hno1N : ar1N.overflow = false :=
                      BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.CutWalk.finishBarrier_grow CutStepGlue.gcGrows.2 hfN) H.facts2.2.2.1
                    have hres_nd : resN.val.Nodup := by
                      rcases BeamcProofs.CertCheck.TgtBarrier.loop1_shape h1N with heq | ⟨-, hnd⟩
                      · rw [heq, hvN]; simp
                      · exact hnd hno1N
                    have hbarsN := BeamcProofs.Ssa.push_ok _ _ _ h16N
                    rw [hbarsN, List.getElem?_append_right le_rfl] at hbar0
                    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbar0
                    rw [← hbar0]; exact hres_nd
                · have eN := Result.ok_injective hev
                  simp only [Prod.mk.injEq] at eN
                  exact absurd eN.1.1 (by simp [certcheck.CC_SYNC, opt_verify.VALID])
              have hnnE : flag0.val ≠ ssa_sym.sym.NONE.val := fun heq => hflag0_ne_noneE (UScalar.eq_of_val_eq heq)
              have hnkE : BeamcProofs.CertCheck.PendFresh.NoKid flag0.val ar := by
                intro idx nd hnd ch hch hcf
                have hlt_idx : idx < ar.nodes.val.length := by
                  have := (List.getElem?_eq_some_iff.mp hnd).1
                  simpa only [wArena, List.length_map] using this
                have hne_none : ch ≠ ssa_sym.sym.NONE := by
                  intro heq; subst heq; exact hnnE hcf.symm
                have hlt_ch : ch.val < idx := by
                  have hw := H.facts.1 idx nd hnd
                  cases nd with
                  | Add a b | Sub a b | And a b | Or a b | Xor a b | Mul a b | SetCC _ a b | Opaque _ a b =>
                    simp only [BeamcProofs.CertCheck.EvalStable.kidsW, List.mem_cons, List.not_mem_nil, or_false] at hch
                    rcases hch with rfl | rfl
                    · exact hw.1
                    · exact hw.2
                  | Shift _ a _ | Load a _ | InMem a _ =>
                    simp only [BeamcProofs.CertCheck.EvalStable.kidsW, List.mem_singleton] at hch
                    subst hch; exact hw
                  | Op o a b =>
                    simp only [BeamcProofs.CertCheck.EvalStable.kidsW, List.mem_cons, List.not_mem_nil, or_false] at hch
                    have hraw : ar.nodes.val[idx]? = some (.Op o a b) := by
                      simp only [wArena, List.getElem?_map, Option.map_eq_some_iff] at hnd
                      obtain ⟨rn, hrn, hmap⟩ := hnd
                      cases rn <;> simp [BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
                        BeamcProofs.RouteB.Checker.MachInv.decodeLeaf,
                        BeamcProofs.SsaSym.W.ofExtracted] at hmap
                      · rcases hmap with ⟨rfl, rfl, rfl⟩; exact hrn
                      · split_ifs at hmap <;> simp at hmap
                    have hvk := (H.facts.2.2.2.2 idx o a b).1 hraw
                    rcases hch with rfl | rfl
                    · exact hvk.1 hne_none
                    · exact hvk.2.1 hne_none
                  | Fails o a b =>
                    simp only [BeamcProofs.CertCheck.EvalStable.kidsW, List.mem_cons, List.not_mem_nil, or_false] at hch
                    have hraw : ar.nodes.val[idx]? = some (.Fails o a b) := by
                      simp only [wArena, List.getElem?_map, Option.map_eq_some_iff] at hnd
                      obtain ⟨rn, hrn, hmap⟩ := hnd
                      cases rn <;> simp [BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
                        BeamcProofs.RouteB.Checker.MachInv.decodeLeaf,
                        BeamcProofs.SsaSym.W.ofExtracted] at hmap
                      · rcases hmap with ⟨rfl, rfl, rfl⟩; exact hrn
                      · split_ifs at hmap <;> simp at hmap
                    have hvk := (H.facts.2.2.2.2 idx o a b).2 hraw
                    rcases hch with rfl | rfl
                    · exact hvk.1 hne_none
                    · exact hvk.2.1 hne_none
                  | _ =>
                    simp [BeamcProofs.CertCheck.EvalStable.kidsW] at hch
                omega
              have ⟨hbelowE, hbelowME, hregbE⟩ :
                  BeamcProofs.CertCheck.SubstState.Below (ar, st) ∧
                  BeamcProofs.CertCheck.SegStep.BelowM (ar, st) ∧
                  BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length := by
                obtain ⟨_, _, _, coh, -⟩ := id H.body
                have hc := BeamcProofs.CertCheck.CutWalk.stop_coh
                  (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) H.iter H.facts H.noNew coh
                exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
              have htagsInE : ∀ e ∈ st.tags.val, e.1.val < ar.nodes.val.length := by
                obtain ⟨_, _, _, -, -, ⟨-, -, -, nfY, -⟩, -⟩ := id H.body
                have fk := BeamcProofs.CertCheck.TagsWalk.iter_factsKept_of_not_gc
                  (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k.1) y).m) H.iter
                  (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
                  (fun stp hstp _ _ _ _ hgc => by
                    rw [Option.some.inj (hstp.symm.trans ha2)] at hgc
                    have hk := B2.kind
                    rw [hgc] at hk
                    cases hk)
                intro e he
                exact lt_of_lt_of_le (nfY.tagsIn e (fk.1 e he))
                  (iter_grow H.iter (good_of_event H.event)).1.length_le
              have ht0E := H.tgt
              unfold BeamcProofs.CertCheck.CutWalk.TgtAt at ht0E
              obtain ⟨hpc0E, hpx0E, hsg0E, w10E, ar30E, st00E, stM00E, env0E, rd0E, ar40E, br0E, bf0E, tr0E, sp00E, ar4s0E, st2s0E, ps00E, al0E, smf0E, q0E,
                hsr0E, hal0E, hpr0E, htr0E, hsm0E, hbf0E, hsp0E, hasp0E, hsmf0E, hw0E⟩ := ht0E
              have g34E := BeamcProofs.CertCheck.CutWalk.paired_results_grow hpr0E
              obtain ⟨hpre4sE, hov4sE, ⟨_, _, _, hst2s0E⟩, _⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp0E
              have g4sE : BeamcProofs.CertCheck.AddSound.Grows ar40E ar4s0E := ⟨hpre4sE, hov4sE⟩
              have g4yE_raw := BeamcProofs.CertCheck.CutWalk.walkRun_grow R0 CutStepGlue.gcGrows
                (BeamcProofs.CertCheck.CutWalk.barGrows CutStepGlue.gcGrows) hw0E (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running H.iter))
              have g4yE : BeamcProofs.CertCheck.AddSound.Grows ar40E y.1 := BeamcProofs.CertCheck.LiveWalk.grows_trans g4sE g4yE_raw
              have gyarE : BeamcProofs.CertCheck.Walk.Grow (y.1, y.2.1) (ar, st) :=
                iter_grow H.iter (good_of_event H.event)
              obtain ⟨homes0E, ar10E, hch0E, hcsr0E⟩ := BeamcProofs.CertCheck.HomesStart.startRun_homes hsr0E
              have g13E := BeamcProofs.CertCheck.StartGrows.startGrows (P.X g) ci.val ar0 w0 w10E ar30E st00E env0E rd0E lits hsr0E homes0E ar10E hch0E
              have hcsrE : ∀ q ∈ st.csr_homes.val, q.2.val ≠ flag0.val := by
                have hyr : y.2.2.2.2 = true := BeamcProofs.RouteB.Checker.Walk.iter_running H.iter
                have heq : BeamcProofs.CertCheck.HomesWalk.fixedPart st = BeamcProofs.CertCheck.HomesWalk.fixedPart y.2.1 := by
                  rcases y with ⟨yr1, yr2, yr3, yr4, yr5⟩
                  dsimp only at hyr
                  subst hyr
                  exact BeamcProofs.CertCheck.HomesWalk.iter_fixed R0 _ _ a2 H.iter ha2 (fun _ _ h => by cases h)
                have heq1 : st.csr_homes = y.2.1.csr_homes := congrArg Prod.fst heq
                rw [heq1]
                intro q hq
                have heqy := BeamcProofs.CertCheck.HomesWalk.walkRun_homes R0 hw0E (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running H.iter))
                have hmf0 := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm0E
                rw [heqy, hst2s0E, hmf0, hcsr0E] at hq
                have hsp := (BeamcProofs.CertCheck.CsrHomesAt.csr_home_nodes_spec hch0E).2
                obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
                have hpre1 : ar10E.nodes.val <+: ar.nodes.val := g13E.1.trans (g34E.1.trans (g4yE.1.trans gyarE.1))
                have hwf1 : BeamcProofs.SsaSym.W.Arena.WF (wArena ar10E) := fun i' nd hnd =>
                  H.facts.1 i' nd (BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix hpre1) hnd)
                have g1ar : BeamcProofs.CertCheck.AddSound.Grows ar10E ar :=
                  BeamcProofs.CertCheck.LiveWalk.grows_trans g13E
                    (BeamcProofs.CertCheck.LiveWalk.grows_trans g34E (BeamcProofs.CertCheck.LiveWalk.grows_trans g4yE gyarE))
                have ho1 : ar10E.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1ar H.facts.2.2.1
                obtain ⟨_, _, _, hha⟩ := hsp idx (homes0E.val[idx]'hidx) (List.getElem?_eq_getElem hidx)
                have hat := hha ar10E hwf1 (List.prefix_refl _) ho1 ho1
                have hlt1 : (homes0E.val[idx]'hidx).2.val < ar10E.nodes.val.length := by
                  simpa only [wArena, List.length_map] using BeamcProofs.CertCheck.SegprodSound.arith_lt hat.1
                have h13l := g13E.1.length_le
                have h34l := g34E.1.length_le
                have h4yl := g4yE.1.length_le
                have hyal := gyarE.1.length_le
                have hf0l := hflag0_newE.1
                dsimp only at h13l h34l h4yl hyal hf0l
                omega
              have hnstE : ¬ BeamcProofs.CertCheck.LiveWalk.StateNodeF st flag0.val := by
                intro hs
                rcases hs with h | ⟨hfn, hfe⟩
                · rcases h with ⟨e, he, heq⟩ | ⟨e, he, hmem⟩ | ⟨e, he, heq⟩ | ⟨e, he, heq⟩ | ⟨t, ht, heq⟩
                  · have hlt := hbelowE.2.1 e.1.val e.2.val ⟨e, he, rfl, rfl⟩; dsimp only at hlt; have := hflag0_newE.1; omega
                  · have hm := hbelowME e he; dsimp only at hm; have := hflag0_newE.1; rcases hmem with h1 | h1 <;> omega
                  · have hlt := htagsInE e he; have := hflag0_newE.1; omega
                  · -- `st.epoch_regs` entries are bounded by `ar.nodes.val.length`
                    have hba_walkE : ∀ m z psz qz,
                        BeamcProofs.CertCheck.CutWalk.WalkRun ((P.X g).segs.val[ci.val]'H.hs)
                          (alloc.vec.Vec.deref ((P.X g).cert.cut.paths.val[pi.val]'H.hpc).g_arms)
                          { f := (P.X g).f, pc := (P.X g).cert.cut.paths.val[pi.val]'H.hpc, px := (P.X g).cert.paths.val[pi.val]'hpx0E }
                          (ar4s0E, st2s0E, { step := 0#u32, choice := 0#u32 },
                            certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
                          ps00E (smf0E, w10E) m z psz qz →
                        BeamcProofs.CertCheck.Walk.Grow (z.1, z.2.1) (y.1, y.2.1) →
                        (z.2.2.2.2 = true ∨ ∀ k, z.2.2.2.1 = .Bad k → k = opt_verify.VALID) →
                        z.1.overflow = false →
                        BeamcProofs.CertCheck.SubstState.Below (z.1, z.2.1) := by
                      intro m z psz qz hwm hgz hzr _
                      have hfz : BeamcProofs.CertCheck.Walk.Facts z.1 :=
                        BeamcProofs.CertCheck.Walk.facts_back' (BeamcProofs.CertCheck.Walk.grow_trans hgz gyarE) H.facts
                      exact (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R0 CutStepGlue.gcGrows
                        ⟨hpc0E, hpx0E, hsg0E, w10E, ar30E, st00E, stM00E, env0E, rd0E, ar40E, br0E, bf0E, tr0E, sp00E, ar4s0E, st2s0E, ps00E, al0E, smf0E, qz,
                          hsr0E, hal0E, hpr0E, htr0E, hsm0E, hbf0E, hsp0E, hasp0E, hsmf0E, hwm⟩
                        hzr hfz).1.1
                    have hno_yE : y.1.overflow = false :=
                      BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gyarE H.facts.2.2.1
                    have hno_40E : ar4s0E.overflow = false :=
                      BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g4yE_raw hno_yE
                    have hb0E : EregsBelow ar4s0E st2s0E := by
                      intro e' he'
                      have hmf0E := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm0E
                      have hcl0E := eregsEq_of_startRun hsr0E
                      unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf0E
                      rw [hst2s0E, hmf0E] at he'
                      dsimp only at he'
                      rw [hcl0E] at he'
                      have hregM : e' ∈ st2s0E.regs.val := by rw [hst2s0E, hmf0E]; exact he'
                      exact (hba_walkE 0 _ _ _ .refl g4yE_raw (.inl rfl) hno_40E).2.1 e'.1.val e'.2.val ⟨e', hregM, rfl, rfl⟩
                    have hb_yE : EregsBelow y.1 y.2.1 :=
                      eregsBelow_of_walkRun R0 hw0E hb0E hba_walkE
                        (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running H.iter)) hno_yE
                    have hb_arE : EregsBelow ar st := by
                      have hyr : y.2.2.2.2 = true := BeamcProofs.RouteB.Checker.Walk.iter_running H.iter
                      rcases y with ⟨yr1, yr2, yr3, yr4, yr5⟩
                      dsimp only at hyr
                      subst hyr
                      exact eregsBelow_of_iter R0 _ _ a2 H.iter ha2 (fun _ _ h => by cases h) hb_yE
                        (fun h => hba_walkE _ _ _ _ hw0E ⟨List.prefix_refl _, id⟩ (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running H.iter)) h)
                        (fun _ => hbelowE) H.facts.2.2.1
                    have := hb_arE e he
                    have := hflag0_newE.1
                    omega
                  · have := hregbE.2.1 t ht; have := hflag0_newE.1; omega
                · rcases hbelowE.2.2 with hfl | hfl
                  · exact hfn hfl
                  · dsimp only at hfl; have := hflag0_newE.1; omega
              have hrootsE : ∀ op' imm' args' roots', a2.kind = .Barrier op' imm' args' roots' →
                  ∀ ad wd, opt_verify.seg.Loc.Mem ad wd ∈ roots'.val → ad.val ≠ flag0.val := by
                have hgeC : (P.W g).arF.nodes.val.length ≤ flag0.val := by
                  have hpreF : (P.W g).arF.nodes.val <+: ar.nodes.val :=
                    (F.grow i pi ci ar0 w0 y psT lits H.path.2.1 H.tgt).trans
                      (iter_grow H.iter (good_of_event H.event)).1
                  exact hpreF.length_le.trans hflag0_newE.1
                have hwfC : BeamcProofs.SsaSym.W.Arena.WF (wArena (P.W g).arF) := by
                  intro i' nd hnd
                  have hpreF : (P.W g).arF.nodes.val <+: ar.nodes.val :=
                    (F.grow i pi ci ar0 w0 y psT lits H.path.2.1 H.tgt).trans
                      (iter_grow H.iter (good_of_event H.event)).1
                  exact H.facts.1 i' nd (BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix hpreF) hnd)
                have hseg := check_segment_avoid hwfC (G.chk ci H.hs) hgeC hnnE
                obtain ⟨est_step, -⟩ := barrier_at H.iter
                have ha2_s : ((P.X g).segs.val[ci.val]'H.hs).steps.val[step.val]? = some a2 := by
                  rw [← est_step] at ha2; exact ha2
                exact (hseg step.val a2 ha2_s).2.2.2
              have hreg_flagE : ∀ pl, Has (wArena ar2) st2 pl flag0.val →
                  pl = .reg (UScalar.cast .U32 (P.W g).p0.ri.cret).val := fun pl hpl =>
                hflag_uniqE hnd_bar0E (.inr hbr_empty) hnkE hnstE hcsrE hrootsE pl hpl
              have TE := BeamcProofs.RouteB.Checker.BarTgtRun.barTgt_at_mapGet_empty R0 CutStepGlue.gcGrows S r x86 hg G BF hmf frame epo pwo H (.inr ⟨_, hcop⟩) named ha2 BA
                (Nat.le_of_lt hlt) hin' trav' coll pc cb (by rw [seenB]) rfl rfl onlyR
                (by rintro _ (rfl | ⟨j0, -, rfl⟩)
                    · show (R.T.st k'.1).m.regs (P.W g).p0.ri.cret.val = _; rfl
                    · show (R.T.st k'.1).m.mem.read64 (pin.ctx + _) =
                        (R.T.st k'.1).m.mem.read64 ((R.T.st k'.1).m.regs (P.X g).arch.ctxReg + _); rw [hpin])
                (by rintro _ (rfl | ⟨j0, hj0, rfl⟩)
                    · rcases hres_br with ⟨vs, -, -, -, -, -, hret1, -, -, -, -⟩ | ⟨-, -, -, -, -, -, -, hret0, -, -, -⟩
                      · exact .inr (.inr (.inl ⟨true, by
                          simp only [BeamcProofs.CertCheck.RetWord.wordAt, Reads.ofState, Place.word, S.prod.cret g, ↓reduceIte]
                          exact hret1, nmd, fun bar hb r hr u hu _ => by
                          obtain rfl : bar = bar0 := Option.some.inj (hb.symm.trans hbar0)
                          have := (hall_newE r hr).1; have := (List.getElem?_eq_some_iff.mp hu).1; omega⟩))
                      · exact .inr (.inr (.inl ⟨false, by
                          simp only [BeamcProofs.CertCheck.RetWord.wordAt, Reads.ofState, Place.word, S.prod.cret g, Bool.false_eq_true, ↓reduceIte]
                          exact hret0, nmd, fun bar hb r hr u hu _ => by
                          obtain rfl : bar = bar0 := Option.some.inj (hb.symm.trans hbar0)
                          have := (hall_newE r hr).1; have := (List.getElem?_eq_some_iff.mp hu).1; omega⟩))
                    · rcases hres_br with ⟨vs, -, -, -, hds_vs, -, -, hreps, -, -, -⟩ | ⟨-, -, -, -, -, -, -, hret0, -, -, -⟩
                      · refine .inl ⟨?_, resTyE⟩
                        have hj0' : j0 < nM.val - 1 := by omega
                        have hj_lt : j0 < vs.length := by rw [← hds_vs, hdlen, hlenM]; exact hj0'
                        refine ⟨vs[j0]'hj_lt, ?_⟩
                        have hfa_get : ∀ {α β} {r : α → β → Prop} {l1 : List α} {l2 : List β},
                            List.Forall₂ r l1 l2 → ∀ k (h1 : k < l1.length) (h2 : k < l2.length), r l1[k] l2[k] := by
                          intro α β r l1 l2 hf
                          induction hf with
                          | nil => intro k h1; cases h1
                          | cons hr _ ih =>
                            intro k h1 h2
                            cases k with
                            | zero => exact hr
                            | succ k => exact ih k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
                        have hr := hfa_get hreps j0 (by simp; exact hj0') hj_lt
                        simp only [List.getElem_map, List.getElem_range] at hr
                        rw [wordAt_x S hg hctx (by omega)]; exact hr
                      · exact .inr (.inr (.inr ⟨flag0, UScalar.cast .U32 (P.W g).p0.ri.cret,
                          ⟨eE, heE, hstE⟩,
                          fun bar hb => by
                            obtain rfl : bar0 = bar := Option.some.inj (hbar0.symm.trans hb)
                            obtain ⟨hopE, hii, -, -⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.iter_args H.iter ha2 B2.kind
                            refine ⟨by rw [hbar0_eqE]; dsimp only; rw [hopE]; unfold certcheck_mach.path_check.B_PRIM; rfl, ?_, hflag0⟩
                            rw [hbar0_eqE]; dsimp only
                            obtain ⟨r1b, -, hdesc2⟩ := B2.desc
                            obtain ⟨_, _, _, -, -, -, hpk2, -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc2
                            rw [hii]
                            exact BeamcProofs.RouteB.Checker.PrimStep.prim_key_head hpk2,
                          hreg_flagE,
                          by
                            simp only [BeamcProofs.CertCheck.RetWord.wordAt, Reads.ofState, Place.word, hcret_val]
                            exact hret0,
                          by intro h; cases h⟩)))
                (fun _ _ => nmd)
                (fun bar hb q hq u hu => .inl (resTyE bar hb q hq u hu))
                noF_e
                (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_rt S cs hereS fk hopP)
              exact ⟨TE, hflag_atE, fun q hq => by have := hreg_flagE (.reg q) hq; cases this; rfl, hflag0_fresh2E⟩
          refine ⟨T, fun bar hbar => .inr (.inr ?_)⟩
          rw [seenB]
          obtain rfl : bar0 = bar := Option.some.inj (hbar0.symm.trans hbar)
          refine ⟨_, _, _, _, _, _, keyGet, flag0, QM.hb, by rw [← hpop_eq, ← hflM_eq]; exact QM.hk, hflM_eq ▸ hpop_eq ▸ hkeyGet, QM.pc, hflag0, hflag0_fresh2, wf_get.2.2, ?_⟩
          rcases hres_br with ⟨vs, hmd', hpc', hsafe', hds_vs, hreg', hret1, hreps, -, -, -⟩ |
            ⟨sbT, hsbT, hsbT_p, hmd', hpc', hreg', hsafe', hret0, -, -, -⟩
          · left
            refine ⟨vs, hmd', hpc', hsafe', hds_vs, hreg',
              fun q hq => by rw [hreg_flag q hq]; simp only [Reads.ofState, S.prod.cret g]; exact hret1,
              ⟨(P.W g).p0.ri.cret.val, hflag_at⟩,
              fun j0 d r v hd hr hv => ?_⟩
            have hd' : d ∈ dsM.val := by
              simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using List.mem_of_getElem? hd
            have ty : (P.X g).f.val_types.val[d.val]? = some .Term := wf_get.2.2 d hd'
            have hj_lt : j0 < vs.length := (List.getElem?_eq_some_iff.mp hv).1
            have hj0' : j0 < nM.val - 1 := by rw [← hlenM, ← hdlen, hds_vs]; exact hj_lt
            have hfa_get : ∀ {α β} {r : α → β → Prop} {l1 : List α} {l2 : List β},
                List.Forall₂ r l1 l2 → ∀ k (h1 : k < l1.length) (h2 : k < l2.length), r l1[k] l2[k] := by
              intro α β r l1 l2 hf
              induction hf with
              | nil => intro k h1; cases h1
              | cons hr _ ih =>
                intro k h1 h2
                cases k with
                | zero => exact hr
                | succ k => exact ih k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
            have hrep := hfa_get hreps j0 (by simp; exact hj0') hj_lt
            simp only [List.getElem_map, List.getElem_range] at hrep
            rw [List.getElem?_eq_getElem hj_lt] at hv
            obtain rfl := Option.some.inj hv
            refine ⟨.ctx (BitVec.ofNat 64 (ctxOffXRegs + 8 * j0)), ty, (places bar0 hbar0).2 j0 r hr, ?_⟩
            rw [wordAt_x S hg hctx (by omega), eA, eP]; exact hrep
          · right
            refine ⟨hmd', hpc', hreg', hsafe', ⟨sbT, hsbT, hsbT_p⟩,
              fun q hq => by rw [hreg_flag q hq]; simp only [Reads.ofState, S.prod.cret g]; exact hret0,
              ⟨(P.W g).p0.ri.cret.val, hflag_at⟩⟩
        obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0,
          args0, H0⟩ := bar_here S hg hp hx hl hk hI A ra
        obtain ⟨_, a0, ha0⟩ := barrier_at H0.iter
        obtain ⟨code0, n0', imm0', xs0', ro0', B0⟩ : ∃ code0 n0' imm0' xs0' ro0',
            MapPrimStep (P.W g) cl a0 code0 n0' imm0' xs0' ro0' := by
          rcases prim_step (F.table.inv ci0 H0.hs) (F.table.noErr ci0 H0.hs) H0.call hcop ha0 (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd) (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with
            ⟨codeP0, _, _, _, _, _, BP0⟩ | h
          · exfalso
            by_cases hFP0 : codeP0 = 24#u32 ∨ codeP0 = 25#u32 ∨ codeP0 = 27#u32
            · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hflt', -⟩ := prim_float_pair R0 S hg H0 hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 BP0 hFP0
              obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
              rw [eσ] at Q'
              obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
              have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
              injection e with _ epop _
              rcases hflt' with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, ⟨_, _, rfl, -⟩, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
            · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hcase', -, -⟩ := prim_pair R0 S hg H0 hcop nfa al8 (by have hm := r.mem k.1 hin; exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha0 BP0 ⟨fun h => hFP0 (.inl h), fun h => hFP0 (.inr (.inl h)), fun h => hFP0 (.inr (.inr h))⟩
              obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
              rw [eσ] at Q'
              obtain ⟨rfl, rfl⟩ := pos_uniq QM.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp QM.hk).1)
                (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (QM.pc.symm.trans Q'.pc)
              have e := Option.some.inj (QM.hk.symm.trans Q'.hk)
              injection e with _ epop _
              rcases hcase' with ⟨-, ⟨_, _, _, rfl, -⟩, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> (rw [hpop_eq] at epop; cases epop)
          · exact h
        have ec0 : code0 = 11#u32 := by
          obtain ⟨r1a, h1a, d1a⟩ := BM.desc
          obtain ⟨r1b, h1b, d1b⟩ := B0.desc
          obtain rfl := Option.some.inj (h1a.symm.trans h1b)
          have e := d1a.symm.trans d1b
          simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at e
          exact e.1.symm
        subst ec0
        have BA0 := map_prim_answer_get G H0.hs ha0 rfl B0
        have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
          obtain ⟨_, _, _, hcr0, -⟩ := BA0.roots
          have fr0 := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr0 BA0.noNone
            fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
          rw [x86] at fr0
          exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H0 ha0 BA0.kind BA0.col fr0
        have free1 : σ1.frame.caught = none := free_mapPrim QM hmap_op (by
          rw [(S.shared g hg).2.2.2.2.1]
          exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk)
        have hpk' : ProcKeep σ1 σ' := by
          rcases hres_br with ⟨-, -, -, -, -, -, -, -, -, pk', -⟩ | ⟨-, -, -, -, -, -, -, -, -, pk', -⟩ <;> exact pk'
        have hs1' : FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next tr_s σ' ∧ eraseInternalEvents tr_s = [] := by
          rcases hres_br with ⟨-, -, -, -, -, -, -, -, hs1, -, htr1⟩ | ⟨-, -, -, -, -, -, -, -, hs1, -, htr1⟩ <;> exact ⟨hs1, htr1⟩
        have freeE : σ'.frame.caught = none := by
          cases hc : σ'.frame.caught with
          | none => rfl
          | some x => exact absurd (free1.symm.trans (hpk'.caught x hc)) (by simp)
        exact .returned land (homeCsr P.arch P.prog (R.T.st k'.1))
          (runs_prim R0 S hg hI H0 (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) nfa run stop QM.hb QM.hk QM.pc hs1'.1 hs1'.2 (hev.trans htr)
            (stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inr sem) sat stack (pk.trans hpk') freeE) tgt)
          fun ent => entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcal' next sat homes
            (fun h => by rw [coll] at h; cases h) stack.2.1 ent
    rcases hmapM with ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hus2, hdlen⟩ | ⟨rfl, rfl, hd1⟩ | ⟨rfl, rfl, hd1⟩
    · exact has_case ⟨rfl, rfl, hd1⟩
    · exact get_case ⟨rfl, rfl, hus2, hdlen⟩
    · exact put_case (.inl ⟨rfl, rfl, hd1⟩)
    · exact put_case (.inr ⟨rfl, rfl, hd1⟩)
  have F := S.fn g hg
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  obtain ⟨hlt, hin', -, -⟩ := macro_at r hop he
  have hm := r.mem k.1 (hin'.le (Nat.le_of_lt hlt))
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false := fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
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
  obtain ⟨_, a, ha⟩ := barrier_at H.iter
  rcases prim_step (F.table.inv ci0 H.hs) (F.table.noErr ci0 H.hs) H.call hcop ha (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd) (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with
    ⟨code, nr, n, immB, xs, ro, B⟩ | ⟨code, n, immB, xs, ro, MB⟩
  swap
  · -- MapPrimStep can't occur for ReRaise/GetException; handle ReRaise via map_prim_answer_* for homes
    have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
      rcases MB.row with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · have BA := map_prim_answer_has G H.hs ha rfl MB
        obtain ⟨_, _, _, hcr, -⟩ := BA.roots
        have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BA.noNone
          fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
        rw [x86] at fr
        exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BA.kind BA.col fr
      · have BA := map_prim_answer_get G H.hs ha rfl MB
        obtain ⟨_, _, _, hcr, -⟩ := BA.roots
        have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BA.noNone
          fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
        rw [x86] at fr
        exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BA.kind BA.col fr
      · have BA := map_prim_answer_put G H.hs ha (.inl rfl) MB
        obtain ⟨_, _, _, hcr, -⟩ := BA.roots
        have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BA.noNone
          fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
        rw [x86] at fr
        exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BA.kind BA.col fr
      · have BA := map_prim_answer_put G H.hs ha (.inr rfl) MB
        obtain ⟨_, _, _, hcr, -⟩ := BA.roots
        have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BA.noNone
          fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
        rw [x86] at fr
        exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BA.kind BA.col fr
    have ent : EntryCsr P abiReal eC ks (R.T.st k.1) →
        EntryCsr P abiReal (homeCsr P.arch P.prog (R.T.st k'.1)) ks (R.T.st k'.1) := fun ent =>
      entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcal' next sat homes
        (fun h => by rw [coll] at h; cases h) stack.2.1 ent
    rcases split with ⟨site, free, e, rf, tn⟩ | rest
    · have up : dep (R.T.st k'.1).func (R.T.st k'.1).m.pc = true ∨ P.prog.frameSize (R.T.st k'.1).func = 0 := by
        have fE : (R.T.st k'.1).func = g := cb.func.trans fk
        have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
        rw [fE, pE]
        by_cases h0 : P.prog.frameSize g = 0
        · exact .inr h0
        · exact .inl ((cs.run.depth.next _ _ _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).trans
            (cs.run.callRt _ _ _ _ hopP h0))
      have hsafe1 : BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) σ1 := by
        obtain ⟨σ1', _, _, _, _, _, _, _, _, run', -, stop', safe', -, -, -, -⟩ :=
          map_prim_core R0 S hg H.path.2.1 H.tgt H.hpc H.hs H.iter H.event H.body
            (BeamcProofs.RouteB.Checker.CallHomes.bar_at H).2.1 H.facts H.noNew H.call hcop al8 hnc ha MB
        obtain ⟨eσ', -⟩ := sil_det run' run stop' stop
        rw [← (S.shared g hg).2.2.2.1, ← (S.shared g hg).2.2.2.2.1, ← eσ']
        exact safe'
      exact .prim site (unwStacked_here S x86 cs hereE up rf tn hsafe1
        (stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inr sem) sat stack pk free) (ent entC)
        (Pending.pend_hop S.ret.nr r.B hop (Nat.le_of_eq (congrArg List.length cb.frames).symm) pend))
    · exfalso
      obtain ⟨σ1', _, _, _, _, _, _, _, _, run', -, stop', -, Q', -, hmap', -⟩ :=
        map_prim_core R0 S hg H.path.2.1 H.tgt H.hpc H.hs H.iter H.event H.body
          (BeamcProofs.RouteB.Checker.CallHomes.bar_at H).2.1 H.facts H.noNew H.call hcop al8 hnc ha MB
      obtain ⟨eσ', -⟩ := sil_det run' run stop' stop
      rw [eσ'] at Q'
      rcases rest with ⟨b0, kb0, sb0, ds0, us0, Q0, _⟩ | ⟨_, _, _, b0, kb0, sb0, ds0, us0, Q0, _⟩ <;>
        (obtain ⟨rfl, rfl⟩ := pos_uniq Q0.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q0.hk).1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (Q0.pc.symm.trans Q'.pc)
         have := Option.some.inj (Q0.hk.symm.trans Q'.hk)
         rcases hmap' with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> simp [h] at this)
  have safe_split : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 := by
    by_cases hF : code = 24#u32 ∨ code = 25#u32 ∨ code = 27#u32
    · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', safe', -, -, -, -, -⟩ :=
        prim_float_pair R0 S hg H hcop nfa al8 hnc ha B hF
      obtain ⟨eσ', -⟩ := sil_det run' run stop' stop
      rwa [eσ'] at safe'
    · obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', safe', -, -, -, -, -⟩ :=
        prim_pair R0 S hg H hcop nfa al8 hnc ha B ⟨fun h => hF (.inl h), fun h => hF (.inr (.inl h)), fun h => hF (.inr (.inr h))⟩
      obtain ⟨eσ', -⟩ := sil_det run' run stop' stop
      rwa [eσ'] at safe'
  -- the homes hold the entry words, before the row and after it
  have nr16 : nr.val ≤ 16 := by
    rcases B.row with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> first | decide | simp | scalar_tac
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
  rcases split with ⟨site, free, e, rf, tn⟩ | rest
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
      (by rw [← e4, ← e5]; exact safe_split)
      (stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inr sem) sat stack pk free) (ent entC)
      (Pending.pend_hop S.ret.nr r.B hop (Nat.le_of_eq (congrArg List.length cb.frames).symm) pend))
  have hnotF_rest : code ≠ 24#u32 ∧ code ≠ 25#u32 ∧ code ≠ 27#u32 := by
    by_contra hF
    push_neg at hF
    have hF' : code = 24#u32 ∨ code = 25#u32 ∨ code = 27#u32 := by
      by_cases h24 : code = 24#u32
      · exact .inl h24
      · by_cases h25 : code = 25#u32
        · exact .inr (.inl h25)
        · exact .inr (.inr (hF h24 h25))
    obtain ⟨σ1', _, _, _, _, _, _, _, run', stop', -, Q', -, hflt', -⟩ :=
      prim_float_pair R0 S hg H hcop nfa al8 hnc ha B hF'
    obtain ⟨eσ', -⟩ := sil_det run' run stop' stop
    rw [eσ'] at Q'
    rcases rest with ⟨b0, kb0, sb0, ds0, us0, Q0, _⟩ | ⟨_, _, _, b0, kb0, sb0, ds0, us0, Q0, _⟩ <;>
      (obtain ⟨rfl, rfl⟩ := pos_uniq Q0.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q0.hk).1)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (Q0.pc.symm.trans Q'.pc)
       have e := Option.some.inj (Q0.hk.symm.trans Q'.hk)
       injection e with _ epop _
       rcases hflt' with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, ⟨_, _, rfl, -⟩, -⟩ <;> cases epop)
  obtain ⟨σ1', tr1', b', kb', sb', ds', pop', us', run', stop', safe, Q', -, hcase, -⟩ :=
    prim_pair R0 S hg H hcop nfa al8 hnc ha B hnotF_rest
  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
  rw [eσ] at safe Q'
  rcases rest with ⟨b, kb, sb, ds, us, Q, d3⟩ | ⟨sz, idxs, ip, b, kb, sb, ds, us, Q, d1⟩
  swap
  · -- an `UpdateRecord`: success (`retReg = 1`, updated tuple in `xReg 0`) or `error:badarg` (`retReg = 0`)
    obtain ⟨rfl, hpkU, hds⟩ : code = 10#u32 ∧
        BeamcCore.CertCheck.encode.prim_key (.UpdateRecord sz idxs ip) = ok (10#u32, immB) ∧
        ds.val.length = 1 := by
      rcases hcase with ⟨rfl, ⟨sz', idxs', ip', e, hpk'⟩, hds⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
      · rw [e] at Q'
        obtain ⟨rfl, rfl⟩ := pos_uniq Q.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q.hk).1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (Q.pc.symm.trans Q'.pc)
        cases Option.some.inj (Q.hk.symm.trans Q'.hk)
        exact ⟨rfl, hpk', hds⟩
      · exfalso
        rw [e] at Q'
        obtain ⟨rfl, rfl⟩ := pos_uniq Q.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q.hk).1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (Q.pc.symm.trans Q'.pc)
        cases Option.some.inj (Q.hk.symm.trans Q'.hk)
      · exfalso
        rw [e] at Q'
        obtain ⟨rfl, rfl⟩ := pos_uniq Q.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q.hk).1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (Q.pc.symm.trans Q'.pc)
        cases Option.some.inj (Q.hk.symm.trans Q'.hk)
    obtain rfl := one_result B
    obtain ⟨r1, hr1, hdesc⟩ := B.desc
    obtain ⟨l, im, K, o1, i1, e1, e2⟩ := B.check
    have hz : im.bv.signExtend 64 = 0 := (BeamcProofs.CertCheck.SegprodSound.imm_cast_bv e1 e2).symm.trans rfl
    have C := PO g hg ci _ cl A.call n0 hcop 10#u32 immB r1 hr1 hdesc
    have isUpd : P.prog.primOf (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1).toNat = some 10 := by
      obtain ⟨j0, hj0, str, main⟩ := C.desc
      obtain ⟨ms, lr, hm, henv⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
        (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
        (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
        (fun l h => by rw [cl.atOp, hcop] at h; cases h)
        (cs.run.noPoll_at_of (op := cl.op) (by simp [MachEv.Prog.opAt, (S.facts g hg).code, cl.atOp]) (by rw [hcop]; simp))
      rw [hsj] at hm henv
      have d := main ms lr (by rw [← hm]; exact henv)
      rw [← hm] at d
      exact d
    have hpay : P.prog.primUpdateRecordOf (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1).toNat =
        some (sz.val, idxs.val.map (·.val)) := by
      obtain ⟨j0, hj0, str, main⟩ := C.updatePayload sz idxs ip hpkU
      obtain ⟨ms, lr, hm, henv⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
        (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
        (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
        (fun l h => by rw [cl.atOp, hcop] at h; cases h)
        (cs.run.noPoll_at_of (op := cl.op) (by simp [MachEv.Prog.opAt, (S.facts g hg).code, cl.atOp]) (by rw [hcop]; simp))
      rw [hsj] at hm henv
      have d := main ms lr (by rw [← hm]; exact henv)
      rw [← hm] at d
      exact d
    have hsat := sat
    unfold MachEv.RowSat at hsat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hh, -⟩ := hsat
    rw [sem] at hh
    unfold MachEv.RowSem.holds at hh
    obtain ⟨htr, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, size, idxsM, hpayM, -, harg2M, tM, valsM, hvalsLenM, htM, hvalsM, hmatch⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := hh
    · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primGetException])
    · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primReRaise])
    · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primIsFunctionArity])
    · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primHasMapFields])
    · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primMapGetElements])
    · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primMapPutAssoc])
    · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primMapPutExact])
    · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primNifStart])
    · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primFloatFromTerm])
    · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primFloatUnbox])
    · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primFloatArith])
    have ePay := Option.some.inj (hpay.symm.trans hpayM)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ePay
    obtain ⟨hlen', -, ty⟩ :=
      Q.raw.updateRecord sb (List.mem_of_getElem? Q.hb) ds sz idxs ip us none (List.mem_of_getElem? Q.hk)
    have hxr : us.val.length ≤ abiReal.xRegs := by
      obtain ⟨r2, cnt, hr2, hcnt, hcntBd, en⟩ := B.count
      obtain ⟨j0, hj0, str, main⟩ := C.count r2 cnt hr2 hcnt
      obtain ⟨ms, lr, hm, -⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
        (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
        (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
        (fun l h => by rw [cl.atOp, hcop] at h; cases h)
        (cs.run.noPoll_at_of (op := cl.op) (by simp [MachEv.Prog.opAt, (S.facts g hg).code, cl.atOp]) (by rw [hcop]; simp))
      rw [hsj] at hm
      have harg2_cnt : (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 2).toNat = cnt.val := by
        rw [hm]
        exact congrArg BitVec.toNat (main ms lr)
      have hn1 : n.val = cnt.val := by
        rw [en, UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by have := hcntBd; change cnt.val < 2 ^ 32; omega)
      obtain ⟨ar1, hxw, -⟩ := B.words
      have hn16 : n.val ≤ 16 := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw).2.1
      have hx := S.call.xr
      have : 1 + idxs.val.length = cnt.val := by simpa [List.length_map] using harg2M.symm.trans harg2_cnt
      omega
    have badarg_done : (R.T.st k'.1).m.regs P.arch.retReg = 0 →
        (∀ (tr' : Trace) (σt' : MachEv.State World),
          MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row (.rt .Prim))
            (movePc (R.T.st k.1) cl.pos.val) tr' σt' →
          tr' = [] ∧ σt'.m.regs P.arch.retReg = 0 ∧
            MachEv.ExcOf P.arch abiReal P.prog σt' ⟨.error, .atom BeamcProofs.Spec.atomBadarg, .nil⟩) →
        RaiseFrom.RaisesFrom (P.X g).runtime (P.X g).code σ1 []
          ⟨.error, .atom BeamcProofs.Spec.atomBadarg, .nil⟩ σ1 →
        RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
          (movePc (R.T.st k.1) cl.pos.val) := by
      intro hret hsat_bad hrf
      have up : dep (R.T.st k'.1).func (R.T.st k'.1).m.pc = true ∨ P.prog.frameSize (R.T.st k'.1).func = 0 := by
        have fE : (R.T.st k'.1).func = g := cb.func.trans fk
        have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
        rw [fE, pE]
        by_cases h0 : P.prog.frameSize g = 0
        · exact .inr h0
        · exact .inl ((cs.run.depth.next _ _ _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).trans
            (cs.run.callRt _ _ _ _ hopP h0))
      have hopS : P.prog.opAt (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
          some (.CallRt .Prim n0) := by
        change P.prog.opAt (R.T.st k.1).func cl.pos.val = _
        rw [fk]
        exact hopP
      have ops : CallOp cl.op := .inl ⟨.Prim, n0, hcop, .inr trivial⟩
      have st : CutUnwind.StepAt P g cl.pos.val := by
        obtain ⟨hs, a', _, _, _, _, ha', -⟩ := A.bar
        exact ⟨hg, ci, hs, _, cl, (List.getElem?_eq_some_iff.mp ha').1, A.call, rfl, fun l h => by
          rw [hcop] at h; cases h⟩
      have site : PrimSite P abiReal R (movePc (R.T.st k.1) cl.pos.val) σ1 := by
        refine ⟨⟨n0, hopS⟩, ?_, fun m hm e h => ?_, ?_, ?_, ?_⟩
        · obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
          rw [htbl]
          rfl
        · obtain ⟨op, ho, hs⟩ := r.stub m hm h
          have ho' : P.prog.opAt (R.T.st m).func (R.T.st m).m.pc = some op := ho
          rw [e, hopS] at ho'
          cases ho'
          rcases hs.2.2.2.2.2 _ _ rfl with h | h <;> cases h
        · obtain ⟨ops', pcs, h1, h2, h3, h4, h5, h6⟩ := C.prop ⟨l, im, K, o1, hz⟩
          refine ⟨ops', pcs, ⟨h2, ?_, ?_, h4, stack.1.2, ?_⟩, h5, h6⟩
          · show P.prog.funcs[(R.T.st k.1).func]? = some ops'
            rw [fk]; exact h1
          · show CutUnwind.PropCode P.arch P.prog (R.T.st k.1).func ops' pcs
            rw [fk]; exact h3
          · exact callers k.1 cl.pos.val (.rt .Prim) (hinj.le (by omega)) (by rw [fk]; exact hcal) (fun h => h)
        · show CutUnwind.RetSite P (R.T.st k.1).func (cl.pos.val + 1)
          rw [fk]
          have ops : CallOp cl.op := .inl ⟨.Prim, n0, hcop, .inr trivial⟩
          exact RetSiteOf.retSite_of F.table hg nx K cl.atOp ops st
        · refine ⟨by rw [sem]; nofun, fun tr' σt' sat' => ?_⟩
          obtain ⟨htr', hret', exc'⟩ := hsat_bad tr' σt' sat'
          exact ⟨hret', _, [], σ1, by rw [htr'], by rwa [e4, e5] at hrf, exc'⟩
      have free : σ1.frame.caught = none := by
        have pos' : BeamcProofs.CertCheck.CaughtPos.CaughtPos (P.X g).code σ1 := by
          rw [e5]; exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk
        obtain ⟨blk', rws, hb', hbe, hcode⟩ := Q.rows
        obtain rfl : sb = blk' := Option.some.inj (Q.hb.symm.trans hb')
        obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
        obtain ⟨rw', hrw, lowered⟩ := fwd kb _ Q.hk
        have e : rw' = .prim ⟨.updateRecord sz.val (idxs.val.map (·.val)), us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry),
            ds.val.map (slot (P.X g).entry), none⟩ := by
          have h : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt (P.X g).names (P.X g).f (P.X g).base
              (P.X g).entry (.Prim ds (.UpdateRecord sz idxs ip) us none) (P.X g).link
              (BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeAt (P.X g).f (P.X g).base (P.X g).entry sb kb) =
              some (.prim ⟨.updateRecord sz.val (idxs.val.map (·.val)), us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry),
                ds.val.map (slot (P.X g).entry), none⟩) := by
            simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.instr,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure]
          exact Option.some.inj (lowered.symm.trans h)
        have at_ : ((P.X g).code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some rw' := by
          rw [Q.md, Q.pc]; exact hcode kb rw' hrw
        exact pos'.none_at_row at_ (by rw [e]; intro hc; cases hc)
          (by rw [e]; nofun) (by rw [e]; nofun)
      exact .prim site (unwStacked_here S x86 cs hereE up (by rw [← e4, ← e5]; exact hrf) rfl
        (by rw [← e4, ← e5]; exact safe)
        (stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inr sem) sat stack pk free) (ent entC)
        (Pending.pend_hop S.ret.nr r.B hop (Nat.le_of_eq (congrArg List.length cb.frames).symm) pend))
    obtain ⟨tS, valsS, valsSLen, readsS, htS, hvalsS⟩ := updateRecord_args S hg Q safe ty hlen' hxr
    have et : tM = tS := FullRepr.functional htM htS
    subst et
    have evals : valsM = valsS := by
      apply List.ext_getElem (by rw [hvalsLenM, valsSLen, List.length_map])
      intro q h1 h2
      exact FullRepr.functional (hvalsM q h1) (hvalsS q h2)
    subst evals
    have hstep := step_updateRecord Q.rows Q.hb Q.md Q.pc Q.hk
    cases tM with
    | tuple fields =>
      by_cases hf : fields.length = sz.val
      · simp only [hf, ↓reduceIte] at hmatch
        cases hu : BeamcProofs.Spec.updateTuple fields (idxs.val.map (·.val)) valsM with
        | some updated =>
          simp only [hu] at hmatch
          obtain ⟨hret, hx0⟩ := hmatch
          -- success: machine returns 1 with updated tuple in xReg 0
          have fE : (R.T.st k'.1).func = g := cb.func.trans fk
          have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
          have nf : ¬ AtFail P (R.T.st k'.1) := by
            rintro ⟨-, q, l', im', -, -, ho, hr⟩
            have hn : P.prog.opAt g (cl.pos.val + 1) = some (.CmpRI (P.W g).p0.ri.cret im) := by
              simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
              exact o1
            have ho : P.prog.opAt (R.T.st k'.1).func (R.T.st k'.1).m.pc =
                some (.CmpRI (P.W (R.T.st k'.1).func).p0.ri.cret im') := ho
            rw [fE, pE, hn] at ho
            have e' : im = im' := (beamc_core.mach.MachOp.CmpRI.inj (Option.some.inj ho)).2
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
            exact atrav_next S r hg hop trav ep hI hp hx hl arm he ⟨land.stub, land.func, land.prop, land.window⟩ fk
              cb.frames
          have named : n0 ≠ opt_verify.seg.NONE := by
            rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ |
                ⟨s', n', h, hn⟩
            · cases h.symm.trans hopP
            · cases h.symm.trans hopP
            · cases Option.some.inj (h.symm.trans hopP)
              exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
          have vals : ∀ j, j < 1 → ∃ v, FullRepr (heapView P.arch P.prog (R.T.st k'.1))
              (MachEv.ctxWord abiReal (R.T.st k'.1) (.xReg j)) v := fun j hj => by
            obtain rfl : j = 0 := by omega
            exact ⟨_, hx0⟩
          obtain ⟨d0, hd0⟩ := List.length_eq_one_iff.mp hds
          have freeE : σ1.frame.caught = none := by
            have pos' : BeamcProofs.CertCheck.CaughtPos.CaughtPos (P.X g).code σ1 := by
              rw [e5]; exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk
            obtain ⟨blk', rws, hb', hbe, hcode⟩ := Q.rows
            obtain rfl : sb = blk' := Option.some.inj (Q.hb.symm.trans hb')
            obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
            obtain ⟨rw', hrw, lowered⟩ := fwd kb _ Q.hk
            have e : rw' = .prim ⟨.updateRecord sz.val (idxs.val.map (·.val)), us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry),
                ds.val.map (slot (P.X g).entry), none⟩ := by
              have h : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt (P.X g).names (P.X g).f (P.X g).base
                  (P.X g).entry (.Prim ds (.UpdateRecord sz idxs ip) us none) (P.X g).link
                  (BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeAt (P.X g).f (P.X g).base (P.X g).entry sb kb) =
                  some (.prim ⟨.updateRecord sz.val (idxs.val.map (·.val)), us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry),
                    ds.val.map (slot (P.X g).entry), none⟩) := by
                simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
                  BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
                  BeamcProofs.Opt.Extracted.CoreToFullSsa.instr,
                  BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
                  BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep,
                  BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation,
                  BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
                  BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
                  BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure]
              exact Option.some.inj (lowered.symm.trans h)
            have at_ : ((P.X g).code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some rw' := by
              rw [Q.md, Q.pc]; exact hcode kb rw' hrw
            exact pos'.none_at_row at_ (by rw [e]; intro hc; cases hc)
              (by rw [e]; nofun) (by rw [e]; nofun)
          have hs1 : FullSsa.step (P.X g).runtime (P.X g).code σ1 =
              .next [] (σ1.advance.withRegs (σ1.frame.regs.write (slot (P.X g).entry d0) (.tuple updated))) := by
            simp [hstep, FullSsa.execPrim, readsS, Prim.eval, hf, hu, hd0, FullSsa.bindResults]
          have safe' := safeFrom_next safe (BeamcProofs.Top.resumeStep_next hs1)
          have tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
              (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2
                step op imm args cl),
              (CallTgt (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0)
                (P.W g) σs (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st
                cur step ar2 st2 cur2 ∧
              ∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
                HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1) ∧
                RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1)
                  (restart ar2 st2 cur2)).m) ∧
              ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
                CallEnd (P.X g) (wArena ar2) (heapView (P.X g).arch (P.X g).prog (R.T.st k'.1))
                  (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) st2
                  bar.results.val σ1
                  (σ1.advance.withRegs (σ1.frame.regs.write (slot (P.X g).entry d0) (.tuple updated))) := by
            intro pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args H
            obtain ⟨_, a2, ha2⟩ := barrier_at H.iter
            have hri_cl : cl.pB.ri = (P.W g).p0.ri := ((F.table.inv ci H.hs).lp _ _ H.call).2.ri
            have nfaU : ∀ r1' key', cl.pB.ri.args.val[1]? = some r1' →
                mach_verify.segprod.prim_desc_before (P.W g).mf cl.pos r1' = ok (some (2#u32, key')) → False := by
              intro r1' key' hr1' hdesc'
              rw [hri_cl, hr1] at hr1'; cases hr1'
              rw [hdesc] at hdesc'
              cases (Prod.mk.inj (Option.some.inj (Result.ok_injective hdesc'))).1
            rcases prim_step (F.table.inv ci H.hs) (F.table.noErr ci H.hs) H.call hcop ha2 nfaU (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with
              ⟨code2, nr2, n2, imm2, xs2, ro2, B2⟩ | ⟨code2, n2, imm2, xs2, ro2, MB⟩
            swap
            · exfalso
              obtain ⟨_, _, _, _, _, _, _, _, _, run', -, stop', -, Q', -, hmap', -⟩ :=
                map_prim_core R0 S hg H.path.2.1 H.tgt H.hpc H.hs H.iter H.event H.body
                  (BeamcProofs.RouteB.Checker.CallHomes.bar_at H).2.1 H.facts H.noNew H.call
                  hcop al8 hnc ha2 MB
              obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
              rw [eσ] at Q'
              obtain ⟨rfl, rfl⟩ := pos_uniq Q.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q.hk).1)
                (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (Q.pc.symm.trans Q'.pc)
              have e := Option.some.inj (Q.hk.symm.trans Q'.hk)
              injection e with _ epop _
              rcases hmap' with ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ <;> cases epop.trans hp
            obtain rfl := code_same B B2
            obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, resTy, nmd⟩ :=
              prim_pair R0 S hg H hcop (fun _ _ _ _ hr1' hdesc' => nfaU _ _ hr1' hdesc') al8 hnc ha2 B2 (by decide)
            obtain rfl := one_result B2
            obtain ⟨T, seenB⟩ := prim_tgt R0 S r x86 hg G BF hmf frame epo pwo H hcop named ha2 (by decide) B2
              (Nat.le_of_lt hlt) hin' trav' coll cb hctx vals resTy nmd
              (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_rt S cs hereS fk hopP)
            refine ⟨T, fun bar hbar => .inr (.inl ?_)⟩
            rw [seenB]
            obtain ⟨-, places⟩ := (prim_places R0 S hg H ha2 (by decide) B2).2 bar hbar
            have hkeyU : certcheck_mach.path_check.barrier_key (.Prim ds (.UpdateRecord sz idxs ip) us none) =
                ok (some (mach_verify.linear.table.BAR_PRIM, immB, us)) := by
              have hdefs_u : certcheck_mach.path_check.prim_defs_ok ds.deref (.UpdateRecord sz idxs ip) us.deref false =
                  ok true := by
                unfold certcheck_mach.path_check.prim_defs_ok
                have hlen1 : Slice.len ds.deref = 1#usize := by
                  apply UScalar.eq_of_val_eq; simpa [Slice.length] using hds
                simp only [hpkU, bind_ok]
                change (do let o ← mach_verify.linear.table.prim_row 10#u32; _) = ok true
                simp [prim_row_10, hlen1, lift, bind_ok]
              have hqk_u : certcheck_mach.path_check.prim_query_key (.UpdateRecord sz idxs ip) = ok (some immB) := by
                unfold certcheck_mach.path_check.prim_query_key
                simp only [hpkU, bind_ok]
                change (do let o ← mach_verify.linear.table.prim_row 10#u32; _) = ok (some immB)
                simp only [prim_row_10, bind_ok]
              unfold certcheck_mach.path_check.barrier_key
              simp [hdefs_u, hqk_u, certcheck_mach.path_check.B_PRIM, mach_verify.linear.table.BAR_PRIM]
              rw [clone_valId_vec, bind_ok]
            refine ⟨_, _, _, _, (mach_verify.linear.table.BAR_PRIM, immB, us), Q.hb, Q.hk, hkeyU, Q.pc,
              ⟨[.tuple updated],
                ⟨⟨_, _, _, _, rfl, nofun⟩, rfl, rfl, safe',
                  by simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations, hd0],
                  by simp only [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations, hd0,
                      BeamcProofs.SsaSym.Ext.writesOf, State.withRegs, State.advance, State.atPc,
                      List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]⟩,
                fun j d q v hd hq hv => ?_⟩,
              fun ds pa t h => by cases h⟩
            · have hj : j < 1 := by
                have h := (List.getElem?_eq_some_iff.mp hd).1
                simp only [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations, hd0, List.length_singleton] at h
                exact h
              obtain rfl : j = 0 := by omega
              obtain rfl := Option.some.inj hv
              refine ⟨.Term, _, _, Q.dty d (List.mem_of_getElem? hd), places 0 q hq, ?_, fun _ => rfl,
                fun h => absurd h (Q.raw.dst sb (List.mem_of_getElem? Q.hb) _ (List.mem_of_getElem? Q.hk)
                  (by intro _ _ _ he; cases he) d (List.mem_of_getElem? hd))⟩
              rw [wordAt_x S hg hctx (j := 0) (by omega), eA, eP]
              exact hx0
          exact .returned land (homeCsr P.arch P.prog (R.T.st k'.1))
            (runs_prim R0 S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩)
              (fun _ r1' key' _ hr1' hdesc' => by
                have hri_cl : cl.pB.ri = (P.W g).p0.ri := ((F.table.inv ci0 H.hs).lp _ _ H.call).2.ri
                rw [hri_cl, hr1] at hr1'; cases hr1'
                rw [hdesc] at hdesc'
                cases (Prod.mk.inj (Option.some.inj (Result.ok_injective hdesc'))).1)
              run stop Q.hb Q.hk Q.pc hs1 rfl (hev.trans htr)
              (stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inr sem) sat stack
                (pk.trans ⟨rfl, rfl, rfl, rfl, id, fun _ h => h⟩) freeE) tgt) ent
        | none =>
          simp only [hu] at hmatch
          obtain ⟨hret, _⟩ := hmatch
          have nh1 : RaiseLand.StackLand P.code σ1 := stack.2.2.2.2.1.keep pk.handlers pk.stack
          have hrf : RaiseFrom.RaisesFrom (P.X g).runtime (P.X g).code σ1 []
              ⟨.error, .atom BeamcProofs.Spec.atomBadarg, .nil⟩ σ1 := by
            refine RaiseFrom.low_of_unwind (pr := σ1.process) ?_ nh1.frame
            simp [hstep, FullSsa.execPrim, readsS, Prim.eval, hf, hu, State.raise]
            rfl
          refine badarg_done hret (fun tr' σt' sat' => ?_) hrf
          unfold MachEv.RowSat at sat'
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, _, hh', -⟩ := sat'
          rw [sem] at hh'
          unfold MachEv.RowSem.holds at hh'
          obtain ⟨htr', -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, _, _, hpay', -, _, t', vals', hvlen', ht', hvals', hm'⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := hh'
          · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primGetException])
          · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primReRaise])
          · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primIsFunctionArity])
          · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primHasMapFields])
          · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primMapGetElements])
          · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primMapPutAssoc])
          · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primMapPutExact])
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hpay.symm.trans hpay'))
            obtain rfl : t' = .tuple fields := FullRepr.functional ht' htM
            obtain rfl : vals' = valsM := List.ext_getElem (by rw [hvlen', hvalsLenM])
              fun q h1 h2 => FullRepr.functional (hvals' q h1) (hvalsM q h2)
            simp only [hf, ↓reduceIte, hu] at hm'
            exact ⟨htr', hm'.1, hm'.2⟩
          · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primNifStart])
      · simp only [hf, ↓reduceIte] at hmatch
        obtain ⟨hret, _⟩ := hmatch
        have nh1 : RaiseLand.StackLand P.code σ1 := stack.2.2.2.2.1.keep pk.handlers pk.stack
        have hrf : RaiseFrom.RaisesFrom (P.X g).runtime (P.X g).code σ1 []
            ⟨.error, .atom BeamcProofs.Spec.atomBadarg, .nil⟩ σ1 := by
          refine RaiseFrom.low_of_unwind (pr := σ1.process) ?_ nh1.frame
          simp [hstep, FullSsa.execPrim, readsS, Prim.eval, hf, State.raise]
          rfl
        refine badarg_done hret (fun tr' σt' sat' => ?_) hrf
        unfold MachEv.RowSat at sat'
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, _, hh', -⟩ := sat'
        rw [sem] at hh'
        unfold MachEv.RowSem.holds at hh'
        obtain ⟨htr', -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, _, _, hpay', -, _, t', vals', hvlen', ht', hvals', hm'⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := hh'
        · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primGetException])
        · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primReRaise])
        · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primIsFunctionArity])
        · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primHasMapFields])
        · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primMapGetElements])
        · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primMapPutAssoc])
        · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primMapPutExact])
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hpay.symm.trans hpay'))
          obtain rfl : t' = .tuple fields := FullRepr.functional ht' htM
          simp only [hf, ↓reduceIte] at hm'
          exact ⟨htr', hm'.1, hm'.2⟩
        · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primNifStart])
    | _ =>
      obtain ⟨hret, _⟩ := hmatch
      have nh1 : RaiseLand.StackLand P.code σ1 := stack.2.2.2.2.1.keep pk.handlers pk.stack
      have hrf : RaiseFrom.RaisesFrom (P.X g).runtime (P.X g).code σ1 []
          ⟨.error, .atom BeamcProofs.Spec.atomBadarg, .nil⟩ σ1 := by
        refine RaiseFrom.low_of_unwind (pr := σ1.process) ?_ nh1.frame
        simp [hstep, FullSsa.execPrim, readsS, Prim.eval, State.raise]
        rfl
      refine badarg_done hret (fun tr' σt' sat' => ?_) hrf
      unfold MachEv.RowSat at sat'
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, _, hh', -⟩ := sat'
      rw [sem] at hh'
      unfold MachEv.RowSem.holds at hh'
      obtain ⟨htr', -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, _, _, hpay', -, _, t', vals', hvlen', ht', hvals', hm'⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := hh'
      · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primGetException])
      · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primReRaise])
      · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primIsFunctionArity])
      · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primHasMapFields])
      · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primMapGetElements])
      · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primMapPutAssoc])
      · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primMapPutExact])
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hpay.symm.trans hpay'))
        have et' := FullRepr.functional ht' htM
        subst et'
        exact ⟨htr', hm'.1, hm'.2⟩
      · exact absurd (isUpd.symm.trans h) (by simp [MachEv.primNifStart])
  -- the source's row is the `GetException`, so the call's code is
  obtain rfl : code = 18#u32 := by
    rcases hcase with ⟨h, ⟨_, _, _, e, -⟩, -⟩ | ⟨h, -⟩ | ⟨-, rfl, -⟩
    · exfalso
      rw [e] at Q'
      obtain ⟨rfl, rfl⟩ := pos_uniq Q.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q.hk).1)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (Q.pc.symm.trans Q'.pc)
      cases Option.some.inj (Q.hk.symm.trans Q'.hk)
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
  have C := PO g hg ci _ cl A.call n0 hcop 18#u32 immB r1 hr1 hdesc
  have isGet : P.prog.primOf (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1).toNat = some 18 := by
    obtain ⟨j0, hj0, str, main⟩ := C.desc
    obtain ⟨ms, lr, hm, henv⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
      (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
      (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
      (fun l h => by
        rw [cl.atOp, hcop] at h
        cases h)
      (cs.run.noPoll_at_of (op := cl.op) (by simp [MachEv.Prog.opAt, (S.facts g hg).code, cl.atOp]) (by rw [hcop]; simp))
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
    obtain ⟨htr, -, ⟨-, -, e, h1, -, h2⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := h
    · exact ⟨htr, e, h1, h2⟩
    · exact absurd (isGet.symm.trans h) (by simp [MachEv.primReRaise])
    · exact absurd (isGet.symm.trans h) (by simp [MachEv.primIsFunctionArity])
    · exact absurd (isGet.symm.trans h) (by simp [MachEv.primHasMapFields])
    · exact absurd (isGet.symm.trans h) (by simp [MachEv.primMapGetElements])
    · exact absurd (isGet.symm.trans h) (by simp [MachEv.primMapPutAssoc])
    · exact absurd (isGet.symm.trans h) (by simp [MachEv.primMapPutExact])
    · exact absurd (isGet.symm.trans h) (by simp [MachEv.primUpdateRecord])
    · exact absurd (isGet.symm.trans h) (by simp [MachEv.primNifStart])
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
    obtain ⟨_, a2, ha2⟩ := barrier_at H.iter
    obtain ⟨code2, nr2, n2, imm2, xs2, ro2, B2⟩ : ∃ code2 nr2 n2 imm2 xs2 ro2,
        PrimStep (P.W g) cl a2 code2 nr2 n2 imm2 xs2 ro2 := by
      rcases prim_step (F.table.inv ci H.hs) (F.table.noErr ci H.hs) H.call hcop ha2 (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd) (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with
        h | ⟨codeM, nM, immM, xsM, roM, MB⟩
      · exact h
      · exfalso
        obtain ⟨σ1', tr1', b', kb', sb', ds', pop', us', fl', run', -, stop', -, Q', -, hmap', -⟩ :=
          map_prim_core R0 S hg H.path.2.1 H.tgt H.hpc H.hs H.iter H.event H.body (BeamcProofs.RouteB.Checker.CallHomes.bar_at H).2.1 H.facts H.noNew H.call
            hcop al8 hnc ha2 MB
        obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
        rw [eσ] at Q'
        obtain ⟨rfl, rfl⟩ := pos_uniq Q.hb Q'.hb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q.hk).1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp Q'.hk).1) (Q.pc.symm.trans Q'.pc)
        have e := Option.some.inj (Q.hk.symm.trans Q'.hk)
        injection e with _ epop _
        rcases hmap' with ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ <;> cases epop.trans hp
    obtain rfl := code_same B B2
    obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, resTy, nmd⟩ :=
      prim_pair R0 S hg H hcop nfa al8 hnc ha2 B2 (by decide)
    obtain rfl := three_results B2
    obtain ⟨T, seenB⟩ := prim_tgt R0 S r x86 hg G BF hmf frame epo pwo H hcop named ha2 (by decide) B2 (Nat.le_of_lt hlt) hin' trav'
      coll cb hctx vals resTy nmd (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_rt S cs hereS fk hopP)
    refine ⟨T, fun bar hbar => .inr ?_⟩
    rw [seenB]
    obtain ⟨-, places⟩ := (prim_places R0 S hg H ha2 (by decide) B2).2 bar hbar
    obtain ⟨kp18, hkp18⟩ := prim_key_ok_18
    refine .inl ⟨_, _, _, _, (mach_verify.linear.table.BAR_PRIM, kp18, us), Q.hb, Q.hk, (by
      have hdefs_get : certcheck_mach.path_check.prim_defs_ok ds.deref .GetException us.deref false = ok true := by
        unfold certcheck_mach.path_check.prim_defs_ok
        have hlen3 : Slice.len ds.deref = 3#usize := by apply UScalar.eq_of_val_eq; simpa [Slice.length] using d3
        simp only [hkp18, bind_ok]
        change (do let o ← mach_verify.linear.table.prim_row 18#u32; _) = ok true
        simp [prim_row_18, hlen3, lift, bind_ok]
      have hqk_get : certcheck_mach.path_check.prim_query_key .GetException = ok (some kp18) := by
        unfold certcheck_mach.path_check.prim_query_key
        simp only [hkp18, bind_ok]
        change (do let o ← mach_verify.linear.table.prim_row 18#u32; _) = ok (some kp18)
        simp only [prim_row_18, bind_ok]
      unfold certcheck_mach.path_check.barrier_key
      simp [hdefs_get, hqk_get, certcheck_mach.path_check.B_PRIM, mach_verify.linear.table.BAR_PRIM]
      rw [clone_valId_vec, bind_ok]), Q.pc,
      ⟨_, land1, fun j d q v hd hq hv => ?_⟩, fun ds pa t h => by cases h⟩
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
  exact runs_prim R0 S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) nfa
    run stop Q.hb Q.hk Q.pc hs1 rfl (hev.trans htr)
    (stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inr sem) sat stack (pk.trans pk1) freeE) tgt

end Run

end BeamcProofs.RouteB.Checker.RtOutExc

/-
# F0 template: `tail_bif_direct`

Table entry `tail_bif_direct: Moves; CallFunc CallBifDirect sp; FrameExit FRAME (iff FRAME != 0);
Ret | at call: A(1) = key(m, f, n), A(2 + i) ~ arg i, roots; at Ret: R(0) = result`
(`table.rs`, form 5; `mach_verify::cert::tail_bif_direct_row`), for an F0 builtin with a
direct-BIF key (`direct_bif::call_key`): the selector's `call_direct` (`mach/inline_bif.rs`).
`RowSem.bifDirect` (R-RT-CallBifDirect) runs the builtin the key names (`prog.bifOfKey`) on the
argument registers after the key and leaves its result, or the non-value with the exception
pending, in the return register; the template then leaves the frame and returns it.

The source side is `tail_mfa`'s (`step_tail_bif`): at the top level the source charges a
reduction, calls the builtin and ends. **The builtin's trace is emitted mid-instance**, as for
`tail_mfa`: the Mach run emits it at the call (`Runtime.bifStep`), then ends with `[.evReturn v]`
(`Ends.returned`, the result word in `R(0)`) or `[.evExit e]` (`Ends.uncaught`, the non-value
with the exception pending).

`RowSem.bifDirect`'s two calling-state conditions with no successor (CALLBIFDIRECT-NOT-ADMITTED's
close) are the certificate's: `2 + arity ≤ |cArgs|` (`TailBifDirectRowOk`) and `F0Builtin` (the
row's premise `f0`, from `tail_bif_direct_row`'s `f0_builtin`).

**Named premises** (see `Moves.lean`): `FullReprFunctional`, `HeapViewWriteOutside`, `AbiOk`;
`modAgree` and `builtin` (as for `tail_mfa_top`), `f0` (the certificate).
-/
import BeamcProofs.Sim.F0.TailMfa

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open MachEv MachRel

variable {W : Type}

/-- **The certificate of a top-level `TailCallBif m f args` row** through `CallBifDirect`.

A hand-written Lean mirror of the linear checker's entry `Form::TailBifDirect` (`table.rs`) and
of `mach_verify::cert::tail_bif_direct_row`: the moves, the call (a thunk the table maps to
`bifDirect`), the frame exit and `Ret`; `A(1)` the key, which names `m:f/n`; argument `i` in
`A(2 + i)`. -/
structure TailBifDirectRowOk (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (g : Nat)
    (fc : FuncCert) (pc : Nat) (m f : Nat) (args : List ssa.ValId) : Prop where
  ops : ∃ (ops : List mach.MachOp) (k : Nat) (moves : List mach.MachOp) (thunk sym : Std.U32)
      (kRet a1 : Nat) (key : BitVec 64),
    prog.funcs[g]? = some ops ∧ fc.opAt pc = some k ∧
    (∀ i (h : i < moves.length), ops[k + i]? = some moves[i]) ∧
    (MovesOk arch abi prog g moves) ∧
    ops[k + moves.length]? = some (.CallFunc thunk sym) ∧
    tbl.thunkOf thunk.val = some .bifDirect ∧
    ExitOps prog g ops (k + moves.length + 1) kRet ∧ ops[kRet]? = some .Ret ∧
    2 + args.length ≤ arch.cArgs.length ∧
    arch.cArgs[1]? = some a1 ∧ movesSrc arch moves (.reg a1) = .imm key ∧
    prog.bifOfKey key.toNat = some (m, f, args.length) ∧
    (∀ i a, args[i]? = some a → SsaSym.TyIs fc.fn a .Term ∧
      ∃ ai l, arch.cArgs[2 + i]? = some ai ∧ fc.loc pc a = some l ∧
        movesSrc arch moves (.reg ai) = Src.ofVLoc l) ∧
    CallCert arch prog tbl g (k + moves.length) (.thunk .bifDirect)
  roots : RootsInFrame arch prog g
  raFrame : ∀ r, arch.raReg = some r → prog.frameSize g ≠ 0

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- **`tail_bif_direct`, top level, with an F0 builtin.** The source calls the builtin and ends.
The Mach state runs the moves to the `CallBifDirect` call, where `CallSiteOk` holds; for every
step the row allows, the call emits the builtin's trace (the source's, on the same request and
world) and the run continues to an end with the source's result. The conclusion is
`tail_mfa_top`'s with the callee `.thunk .bifDirect`. -/
theorem tail_bif_direct_top (runtime : Runtime W) (one : runtime.ArrivalsOk prog.f0Adm) (code : Program)
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (functional : FullReprFunctional)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert runtime bootSp s t)
    (parity : prog.frameSize s.func = 0 ∨ (prog.frameSize s.func + arch.raPush) % 16 = 0)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = [])
    (modAgree : prog.modAtom s.func = fc.modAtom)
    {m f : Nat} {args : List ssa.ValId}
    (ok : TailBifDirectRowOk arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s.func
      fc t.frame.point.pc m f args)
    (f0 : F0Commutes (prog.atomName m) (prog.atomName f) args.length)
    (applyFree : F0ApplyFree runtime prog)
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.callImport m f (args.map (operand fc.entry)) .tail)))
    {vals : List FullVal}
    (reads : (args.map (operand fc.entry)).mapM (Operand.read t.frame.regs) = some vals)
    (builtin : code.exports m f vals.length = .builtin) :
    let tbl := abiTable (W := W) arch thunkOf unpack exportOf
    let result := runtime.bifCall t.process t.frame.point.modAtom m f vals
    let outcome := result.1
    (∃ trc, eraseInternalEvents trc = [] ∧
      FullSsa.step runtime code t =
        match outcome with
        | .returned v => .done (trc ++ result.2.2 ++ [.evReturn v]) (.returned v)
        | .raised e => .done (trc ++ result.2.2 ++ [.evExit e]) (.exited e)) ∧
    ∃ sc, Run arch abi prog tbl runtime s [] sc ∧ sc.proc.pendingExit = s.proc.pendingExit ∧
      tbl.calleeAt prog sc.func sc.m.pc = some (.thunk .bifDirect) ∧
      CallSiteOk arch abi prog (tbl.row (.thunk .bifDirect)) (.thunk .bifDirect) sc ∧
      ChainHereF arch prog tbl sc ∧
      (tbl.row (.thunk .bifDirect)).sem.pre arch abi prog sc ∧
      ∀ tr sr, RowSat arch abi prog runtime tbl.signals (tbl.row (.thunk .bifDirect)) sc tr sr →
        tr = result.2.2 ∧ ∃ se, Run arch abi prog tbl runtime sr [] se ∧
          match outcome with
          | .returned v => MachEv.Ends arch abi prog tbl se [.evReturn v] (.returned v)
          | .raised e => MachEv.Ends arch abi prog tbl se [.evExit e] (.exited e) := by
  intro tbl result outcome
  have stack : t.stack = [] := by
    have frames := rel.frames
    rw [top] at frames
    cases hst : t.stack with
    | nil => rfl
    | cons c cs => rw [hst] at frames; simp [FramesRel] at frames
  have lenVals : vals.length = args.length := by
    have := (List.mapM_eq_some_iff_forall₂.mp reads).length_eq
    simpa using this.symm
  have notApply : runtime.isApply m f vals.length = false := by
    rw [lenVals]
    exact applyFree m f _ f0.1
  refine ⟨step_tail_bif runtime code t row reads notApply builtin rel.plain.1 stack, ?_⟩
  obtain ⟨ops, k, moves, thunk, sym, kRet, a1, key, hops, hk, laid, movesOk, hcall, hthunk,
    exitOps, hret, hcargs, ha1, hkeySrc, hkey, argLocs, hcc⟩ := ok.ops
  obtain ⟨fc', hfc', hmod, hop, -, vals0, -⟩ := rel.here
  have efc : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  subst fc'
  obtain rfl : k = s.m.pc := Option.some.inj (hk.symm.trans hop)
  have spP : arch.spReg ∈ pinned arch := by simp [pinned]
  have ctxP : arch.ctxReg ∈ pinned arch := by simp [pinned]
  have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
  obtain ⟨m1, run1, pc1, env1, keep1, view1, untouched1, words1⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok moves s rel.running hops laid
      movesOk (machRel_moveEnv rel)
  let sc : MachEv.State W := { s with m := m1 }
  have callAt : prog.opAt s.func m1.pc = some (.CallFunc thunk sym) :=
    opAt_of hops (by rw [pc1]; exact hcall)
  have callee : tbl.calleeAt prog sc.func sc.m.pc = some (.thunk .bifDirect) := by
    show (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt prog s.func m1.pc = _
    simp only [AbiTable.calleeAt, callAt]
    show Option.map _ (thunkOf thunk.val) = _
    rw [show thunkOf thunk.val = some .bifDirect from hthunk]; rfl
  have siteOk : CallSiteOk arch abi prog (tbl.row (.thunk .bifDirect)) (.thunk .bifDirect) sc :=
    machRel_callSiteOk rel parity (keep1 _ spP) (keep1 _ ctxP) (by rw [pc1]; exact hcc)
      (by intro fr h; rw [top] at h; cases h) (by have := archOk.raPush_le; omega)
  -- The key the row decodes.
  have arg1 : arch.arg sc.m 1 = key := by
    have := words1 (.reg a1) trivial (by rw [hkeySrc]; simp)
    rw [hkeySrc] at this
    simpa [Arch.arg, ha1, srcWord] using this
  -- Argument `i`'s word: the moves leave its location's word in `A(2 + i)`.
  have argWord : ∀ i (hi : i < args.length), ∃ l, fc.loc t.frame.point.pc args[i] = some l ∧
      SsaSym.TyIs fc.fn args[i] .Term ∧ arch.arg sc.m (2 + i) = vlocWord arch s l := by
    intro i hi
    obtain ⟨hterm, ai, l, hai, hl, hsrc⟩ := argLocs i args[i] (List.getElem?_eq_getElem hi)
    refine ⟨l, hl, hterm, ?_⟩
    have := words1 (.reg ai) trivial (by rw [hsrc]; exact ofVLoc_ne_none l)
    rw [hsrc, srcWord_ofVLoc] at this
    simpa [Arch.arg, hai, srcWord] using this
  have argsRep : ArgsRepr (heapView arch prog sc)
      ((List.range args.length).map (fun i => arch.arg sc.m (2 + i))) vals := by
    have rel1 := List.mapM_eq_some_iff_forall₂.mp reads
    refine List.forall₂_iff_get.mpr ⟨by simp [lenVals], fun i h1 h2 => ?_⟩
    simp only [List.length_map, List.length_range] at h1
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    obtain ⟨l, hl, hterm, word⟩ := argWord i h1
    have readI : (operand fc.entry args[i]).read t.frame.regs = some vals[i] := by
      have := (List.forall₂_iff_get.mp rel1).2 i (by simp; omega) h2
      simpa using this
    obtain ⟨ty, hty, lane⟩ := vals0 args[i] vals[i] l readI hl
    obtain rfl : ty = .Term :=
      Option.some.inj ((show _ = _ from hty).symm.trans (show _ = _ from hterm))
    rw [word]
    show FullRepr (heapView arch prog { s with m := m1 }) _ _
    rw [view1]; exact lane
  have pre : (tbl.row (.thunk .bifDirect)).sem.pre arch abi prog sc := by
    show RowSem.pre arch abi prog .bifDirect sc
    exact ⟨m, f, args.length, vals, by rw [arg1]; exact hkey, hcargs, argsRep⟩
  refine ⟨sc, run1, rfl, callee, siteOk, chainHereF_of_rel rel top keep1 untouched1, pre, ?_⟩
  intro tr sr sat
  obtain ⟨cr, w₁, holds, hworld⟩ :=
    osBody_collect rfl (by simp) (Nat.zero_le _)
      (show RowSat arch abi prog runtime tbl.signals
        (osBodyRow true true [.excClass, .excReason, .excTrace] (fun _ => 0) .bifDirect) sc tr sr
        from sat) rel.noExit
  obtain ⟨mA, fA, nA, mvals, mout, hk', -, -, argsRepr, hinv, hres⟩ := holds
  rw [arg1, hkey] at hk'
  obtain ⟨rfl, rfl, rfl⟩ : m = mA ∧ f = fA ∧ args.length = nA := by
    simp only [Option.some.injEq, Prod.mk.injEq] at hk'; exact ⟨hk'.1, hk'.2.1, hk'.2.2⟩
  -- The source's argument values are the row's.
  have sameVals : mvals = vals := by
    have rel1 := List.mapM_eq_some_iff_forall₂.mp reads
    apply List.ext_getElem?
    intro i
    by_cases hi : i < args.length
    · obtain ⟨l, hl, hterm, word⟩ := argWord i hi
      have hvi : vals[i]? = some vals[i] := List.getElem?_eq_getElem (by omega)
      have readI : (operand fc.entry args[i]).read t.frame.regs = some vals[i] := by
        have := (List.forall₂_iff_get.mp rel1).2 i (by simp; omega) (by omega)
        simpa using this
      obtain ⟨ty, hty, lane⟩ := vals0 args[i] vals[i] l readI hl
      obtain rfl : ty = .Term :=
        Option.some.inj ((show _ = _ from hty).symm.trans (show _ = _ from hterm))
      have hmi : i < mvals.length := by
        have := (List.forall₂_iff_get.mp argsRepr).1; simp at this; omega
      have mrepr := (List.forall₂_iff_get.mp argsRepr).2 i (by simp; omega) hmi
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at mrepr
      rw [word] at mrepr
      have lane' : FullRepr (heapView arch prog sc) (vlocWord arch s l) vals[i] := by
        show FullRepr (heapView arch prog { s with m := m1 }) _ _
        rw [view1]; exact lane
      have : mvals[i]'hmi = vals[i] := functional _ _ _ _ mrepr lane'
      rw [List.getElem?_eq_getElem hmi, hvi, this]
    · have l1 : mvals.length = args.length := by
        have := (List.forall₂_iff_get.mp argsRepr).1; simpa using this.symm
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  subst sameVals
  have sameCaller : prog.modAtom sc.func = t.frame.point.modAtom := by
    show prog.modAtom s.func = t.frame.point.modAtom
    rw [modAgree, hmod]
  rw [sameCaller] at hinv
  -- The machine calls the BIF on its world, a few fetches ahead of the source's: an admitted BIF
  -- answers the same (`FETCH-LOCAL`). Note: `rel.ahead` here is `Runtime.Fetches`, not
  -- `Runtime.Apart`; supporting `!commutes` (`fetch_local: false`) rows under Wall 1 Route A2
  -- requires first lifting `F0` from `Runtime.Fetches` to `Runtime.Apart` / `SyncStep`.
  obtain ⟨pending, hfp, -⟩ := rel.ahead
  have eo := one.fetchLocal s.proc.pid _ _ pending t.frame.point.modAtom m f mvals
    (by show F0Commutes _ _ _; rw [lenVals]; exact f0) hfp
  have etr := runtime.bifStep_trace_of_outcome eo
  have reads' := Runtime.bifCall_of_no_ctx (runtime := runtime) (process := t.process)
    (argsRepr_no_ctx argsRepr) t.frame.point.modAtom m f
  have hout : mout = outcome := by
    show mout = result.1
    have h1 := congrArg Prod.fst hinv
    exact (h1.symm.trans eo).trans (congrArg Prod.fst reads').symm
  have htr : tr = result.2.2 := by
    have h2 := congrArg (fun r => r.2.2) hinv
    exact (h2.symm.trans etr).trans (congrArg (fun r => r.2.2) reads').symm
  subst hout
  refine ⟨htr, ?_⟩
  -- After the call: the frame exit and `Ret`.
  have envS := machRel_moveEnv rel
  have envC : MoveEnv arch abi prog sc (ctxWord abi s .heapLimit).toNat :=
    envS.with (keep1 _ spP) (keep1 _ ctxP) (keep1 _ heapP)
      (untouched1 _ (untouched_ctx abiOk envS (fun _ h => by cases h)))
  have funcR : sr.func = s.func := cr.func
  have spR : sr.m.regs arch.spReg = s.m.regs arch.spReg := by rw [cr.sp]; exact keep1 _ spP
  have eta : ∀ mm : MState, ({ sr with m := mm } : MachEv.State W) =
      { s with m := mm, proc := sr.proc } := fun mm =>
    state_eta funcR cr.frames (by rw [cr.running]; exact rel.running.symm) cr.stackTop cr.stackLo
      cr.entered
  have raWord : ∀ a, Untouched arch abi prog s a → (s.m.regs arch.spReg).toNat ≤ a.toNat →
      a.toNat + 8 ≤ s.stackTop.toNat → a.toNat % 8 = 0 → sr.m.mem.read64 a = s.m.mem.read64 a := by
    intro a ua lo hi al
    have inStack : InStack arch sc a.toNat :=
      ⟨by show (m1.regs arch.spReg).toNat ≤ _; rw [keep1 _ spP]; exact lo, hi⟩
    rcases cr.stack a.toNat inStack al with h | h
    · rw [bv_ofNat_toNat] at h; rw [h]; exact untouched1 a ua
    · rw [bv_ofNat_toNat] at h
      exfalso
      obtain ⟨-, frame, -⟩ := ua
      refine not_root envC ok.roots top ?_ hi (machRoots_sub h)
      show (m1.regs arch.spReg).toNat + _ ≤ _
      rw [keep1 _ spP]
      rcases frame with h' | h'
      · omega
      · exact h'
  have retNotRa : ∀ x, arch.raReg = some x → arch.retReg ≠ x := by
    intro x hx
    rcases archOk.ra with ⟨hnone, -⟩ | ⟨r, -, hra, -, -, -, -, ne, -⟩
    · rw [hnone] at hx; cases hx
    · rw [hra] at hx; cases hx; exact Ne.symm ne
  have heapNotRa : ∀ x, arch.raReg = some x → arch.heapReg ≠ x := by
    intro x hx
    rcases archOk.ra with ⟨hnone, -⟩ | ⟨r, -, hra, -, -, -, ne, -⟩
    · rw [hnone] at hx; cases hx
    · rw [hra] at hx; cases hx; exact Ne.symm ne
  have pcR : sr.m.pc = s.m.pc + moves.length + 1 := by rw [cr.pc]; show m1.pc + 1 = _; rw [pc1]
  rw [← pcR] at exitOps
  obtain ⟨m7, run7, pc7, ra7, mem7, -, -, regs7⟩ :=
    exit_frame (tbl := tbl) (runtime := runtime) (m1 := sr.m) archOk fits rel top sr.proc
      spR (fun r hr hf => absurd hf (ok.raFrame r hr)) parity raWord hops exitOps
  let u7 : MachEv.State W := { s with m := m7, proc := sr.proc }
  have retAt : prog.opAt s.func m7.pc = some .Ret := opAt_of hops (by rw [pc7]; exact hret)
  have eRet : MachEvStep arch abi prog tbl runtime u7 []
      { u7 with outcome := .returned (u7.m.regs arch.retReg) } :=
    .retTop rel.running retAt top ra7
  have ret7 : m7.regs arch.retReg = sr.m.regs arch.retReg :=
    regs7 _ archOk.ret_sp archOk.ret_csr (notLr_of archOk retNotRa)
  have heap7 : m7.regs arch.heapReg = sr.m.regs arch.heapReg :=
    regs7 _ archOk.heap_sp archOk.heap_csr (notLr_of archOk heapNotRa)
  let se : MachEv.State W := { u7 with outcome := .returned (u7.m.regs arch.retReg) }
  have viewE : heapView arch prog se = heapView arch prog sr :=
    heapView_eq (arch := arch) (prog := prog) (s := sr) (s' := se) rfl heap7 mem7
  have runE : Run arch abi prog tbl runtime sr [] se := by
    have run7' : Run arch abi prog tbl runtime sr [] u7 :=
      (congrArg (fun x => Run arch abi prog tbl runtime x [] u7) (eta sr.m)).mpr run7
    have run := run7'.trans (Run.single eRet (step_retTop rel.running retAt top))
    simpa only [List.nil_append] using run
  have noExitR : se.proc.pendingExit = none := by
    show sr.proc.pendingExit = none; rw [cr.pending]; exact rel.noExit
  refine ⟨se, runE, ?_⟩
  cases hcase : outcome with
  | returned v =>
    rw [hcase] at hres
    show MachEv.Ends arch abi prog tbl se [.evReturn v] (.returned v)
    exact .returned rfl noExitR (by rw [viewE]; show FullRepr _ (m7.regs arch.retReg) v; rw [ret7]; exact hres)
  | raised e =>
    rw [hcase] at hres
    obtain ⟨hnv, hcls, hrsn, htrc⟩ := hres
    have ctxE : ∀ f, ctxWord abi se f = ctxWord abi sr f := by
      intro f
      show m7.mem.read64 _ = _
      rw [mem7]; rfl
    have excE : ExcOf arch abi prog se e :=
      ⟨by rw [ctxE]; exact hcls, by rw [ctxE, viewE]; exact hrsn, by rw [ctxE, viewE]; exact htrc⟩
    have classNe : ctxWord abi se .excClass ≠ 0 := by
      intro h0
      have := excE.1
      rw [h0, abiOk.noClassZero] at this
      cases this
    show MachEv.Ends arch abi prog tbl se [.evExit e] (.exited e)
    exact .uncaught (by show MachEv.Outcome.returned (m7.regs arch.retReg) = _; rw [ret7, hnv])
      noExitR classNe excE

/-- **A top-level F0 builtin tail call**, through either template (`tail_mfa` or
`tail_bif_direct`): the runtime call is at some callee `c` whose row may exhaust, with
`tail_mfa_top`'s conclusion at `c`. -/
theorem tail_bif_any_top (runtime : Runtime W) (one : runtime.ArrivalsOk prog.f0Adm) (code : Program)
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (functional : FullReprFunctional)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert runtime bootSp s t)
    (parity : prog.frameSize s.func = 0 ∨ (prog.frameSize s.func + arch.raPush) % 16 = 0)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = [])
    (modAgree : prog.modAtom s.func = fc.modAtom)
    (xretNe : prog.xret ≠ 0)
    {m f : Nat} {args : List ssa.ValId}
    (ok : TailMfaRowOk arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s.func fc
        t.frame.point.pc m f args unpack ∨
      TailBifDirectRowOk arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s.func fc
        t.frame.point.pc m f args)
    (f0 : F0Commutes (prog.atomName m) (prog.atomName f) args.length)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.callImport m f (args.map (operand fc.entry)) .tail)))
    {vals : List FullVal}
    (reads : (args.map (operand fc.entry)).mapM (Operand.read t.frame.regs) = some vals)
    (builtin : code.exports m f vals.length = .builtin) :
    let tbl := abiTable (W := W) arch thunkOf unpack exportOf
    let result := runtime.bifCall t.process t.frame.point.modAtom m f vals
    let outcome := result.1
    (∃ trc, eraseInternalEvents trc = [] ∧
      FullSsa.step runtime code t =
        match outcome with
        | .returned v => .done (trc ++ result.2.2 ++ [.evReturn v]) (.returned v)
        | .raised e => .done (trc ++ result.2.2 ++ [.evExit e]) (.exited e)) ∧
    ∃ c, (tbl.row c).mayExhaust = true ∧ ∃ sc, Run arch abi prog tbl runtime s [] sc ∧
      sc.proc.pendingExit = s.proc.pendingExit ∧
      tbl.calleeAt prog sc.func sc.m.pc = some c ∧
      CallSiteOk arch abi prog (tbl.row c) c sc ∧
      ChainHereF arch prog tbl sc ∧
      (tbl.row c).sem.pre arch abi prog sc ∧
      ∀ tr sr, RowSat arch abi prog runtime tbl.signals (tbl.row c) sc tr sr →
        tr = result.2.2 ∧ ∃ se, Run arch abi prog tbl runtime sr [] se ∧
          match outcome with
          | .returned v => MachEv.Ends arch abi prog tbl se [.evReturn v] (.returned v)
          | .raised e => MachEv.Ends arch abi prog tbl se [.evExit e] (.exited e) := by
  intro tbl result outcome
  rcases ok with ok | ok
  · obtain ⟨src, sc, h⟩ := tail_mfa_top runtime one code archOk abiOk hv pok functional fits rel parity
      hfc top modAgree xretNe ok f0 applyFree exportsFree row reads builtin
    exact ⟨src, _, rfl, sc, h⟩
  · obtain ⟨src, sc, h⟩ := tail_bif_direct_top runtime one code archOk abiOk hv pok functional fits
      rel parity hfc top modAgree ok f0 applyFree row reads builtin
    exact ⟨src, _, rfl, sc, h⟩

end BeamcProofs.Sim.F0

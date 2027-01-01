/-
# F0 templates: `tail_mfa` and `cold_propagate`

Table entries `tail_mfa: Moves; CallFunc ApplyMfaPacked sp; CmpRI CRET,0; Jcc Eq -> cold_propagate;
FrameExit FRAME (iff FRAME != 0); TailJmpInd CRET; Trap* | at call: A(1)=packed(m,f,n), X(i) ~ arg
i, roots; at jump: CRET = result, X(i) ~ arg i` and `cold_propagate: Moves; FrameExit FRAME (iff
FRAME != 0); Ret [R(0) = THE_NON_VALUE]; Trap*` (`table.rs`), for the entry function and an F0
builtin (`RowSem.applyMfa` resolves a builtin before the exports: the resolver runs the BIF itself
and returns `beamc_xret`, or `0` with a pending exception).

The lowered row of `TailCallBif m f args` is `callImport m f args .tail` (`termExt`). At the top
level, with `m:f/n` a builtin of the program's exports, the source charges a reduction, calls the
builtin and ends: `[ev, .evReturn v]` / `.returned v`, or `[ev, .evExit e]` / `.exited e`, where
`ev` is the builtin's event.

**The builtin's trace is emitted mid-instance** (the owed-events case of `TemplateSim`): the Mach
run emits the builtin's trace at the call (`Runtime.bifStep`: empty for a `pureOutcome`, one
`evBif` otherwise), then ends with `[.evReturn v]` (`Ends.returned`, through `xretTop`)
or `[.evExit e]` (`Ends.uncaught`, through `cold_propagate`); the source's step is the whole
`.done` at the boundary state. The two sides call the same `runtime.invokeBif` on the same world
and request: the argument values agree because the `x_regs` words represent the source's
arguments and `FullRepr` is functional (`FullReprFunctional`, B3's `FullRepr.functional`).

**Named premises** (see `Moves.lean`): `FullReprFunctional`, `HeapViewWriteOutside`, `AbiOk`;
`modAgree` and `builtin` (assembly, from `Cert.WellFormed` and the `programExt` link), `f0`
(the certificate), `xretNe` (the layout witness, B2).
-/
import BeamcProofs.Sim.F0.Shared
import BeamcProofs.Sim.F0.Raise
import BeamcProofs.Sim.F0.Jump

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open MachEv MachRel

variable {W : Type}
variable {runtime : Runtime W}

/-! ## The source side -/

/-- **No F0 builtin is `erlang:apply/2,3` to the runtime**: an MFA the Mach program names as an F0
builtin is not unwrapped by the source's `invokeExport` (`Runtime.isApply`, by the runtime's atom
names). It holds when the runtime's atom table is the program's (`RuntimeAtomsAgree.names`), since
`f0Builtins` has no `erlang:apply`; the hop takes it as a premise. -/
def F0ApplyFree (runtime : Runtime W) (prog : Prog) : Prop :=
  ∀ m f n, F0Builtin (prog.atomName m) (prog.atomName f) n → runtime.isApply m f n = false

/-- **The runtime's `erlang:apply/2,3` is the Mach program's**: an MFA the runtime unwraps as
`erlang:apply/2,3` (`Runtime.isApply`, by the runtime's atom names) carries those names in the
Mach program's table too. It holds when the runtime's atom table is the program's
(`RuntimeAtomsAgree.names`; `General.applyNamesAgree_of_table`); `tail_fun_top` takes it to turn
the Mach-side "this export fun is no `erlang:apply/2,3`" into the source's `isApply = false`. -/
def ApplyNamesAgree (runtime : Runtime W) (prog : Prog) : Prop :=
  ∀ m f n, runtime.isApply m f n = true →
    prog.atomName m = "erlang" ∧ prog.atomName f = "apply" ∧ (n = 2 ∨ n = 3)

/-- **No export of the source program is `erlang:apply/2,3` to the runtime**: a direct tail call
to a program export enters it (the runtime unwraps `erlang:apply/2,3` before the export table).
In the certified build a program's `erlang:apply/2,3` export is shadowed (#1649:
`source_export_not_apply`, `core_exports_not_shadowed`). -/
def ExportsApplyFree (runtime : Runtime W) (code : Program) : Prop :=
  ∀ m f n pc, code.exports m f n = .function pc → runtime.isApply m f n = false

private theorem mapM_length {α β : Type} (f : α → Option β) :
    ∀ (l : List α) {vs : List β}, l.mapM f = some vs → vs.length = l.length
  | [], vs, h => by
    simp only [List.mapM_nil] at h
    cases h; rfl
  | x :: xs, vs, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => rw [hx] at h; simp at h
    | some b =>
      cases hxs : xs.mapM f with
      | none => rw [hx, hxs] at h; simp at h
      | some bs =>
        rw [hx, hxs] at h
        simp at h
        subst h
        simp [mapM_length f xs hxs]

/-- The source step of a lowered top-level builtin tail call. -/
theorem step_tail_bif (runtime : Runtime W) (code : Program) (t : FullMachine.State W)
    {m f : Nat} {args : List Operand}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.callImport m f args .tail)))
    {vals : List FullVal} (reads : args.mapM (Operand.read t.frame.regs) = some vals)
    (notApply : runtime.isApply m f vals.length = false)
    (builtin : code.exports m f vals.length = .builtin)
    (handlers : t.frame.handlers = []) (stack : t.stack = []) :
    ∃ trc, eraseInternalEvents trc = [] ∧
      let result := runtime.bifCall t.process t.frame.point.modAtom m f vals
      FullSsa.step runtime code t =
        match result.1 with
        | .returned v => .done (trc ++ result.2.2 ++ [.evReturn v]) (.returned v)
        | .raised e => .done (trc ++ result.2.2 ++ [.evExit e]) (.exited e) := by
  obtain ⟨tr, reds, hc, htr⟩ := charge_spec runtime.sliceReds t.process.reds 1
  refine ⟨tr, htr, ?_⟩
  intro result
  simp only [FullSsa.step, State.currentModule, row, exec, execTerm, reads, callExt,
    State.charge, hc, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, builtin,
    Runtime.callBif_bifStep, Runtime.bifCall_with_reds]
  cases hb : runtime.bifCall t.process t.frame.point.modAtom m f vals with
  | mk outcome rest =>
    obtain ⟨w, bt⟩ := rest
    have hres : result = (outcome, w, bt) := hb
    rw [hres]
    cases outcome with
    | returned v =>
      simp [returnCall, returnValue, returnValues, stack, TracedStep.prepend, List.append_assoc]
    | raised e =>
      simp [State.raise, TracedStep.prepend, List.append_assoc]
      rw [unwind.eq_def]
      simp [handlers, stack]

/-! ## The certificate -/

/-- **The certificate of a top-level `TailCallBif m f args` row** resolved through
`ApplyMfaPacked`, with its cold fragment `cold_propagate` at `kCold`.

A hand-written Lean mirror of the linear checker's entries `Form::TailMfa` (`table.rs:314`) and
`Form::ColdPropagate` (`table.rs:359`) (`crates/beamc-core/src/mach_verify/linear/`). That the
extracted `linear_check` accepting implies it is the open scoreboard row `VERIFY-LINEAR-ROWS`. -/
structure TailMfaRowOk (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (g : Nat)
    (fc : FuncCert) (pc : Nat) (m f : Nat) (args : List ssa.ValId)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat)) : Prop where
  ops : ∃ (ops : List mach.MachOp) (k : Nat) (moves : List mach.MachOp) (thunk sym : Std.U32)
      (cret : Std.U8) (cmp : Std.I32) (cold : Std.U32) (kCold kTail a1 : Nat) (packed : BitVec 64)
      (cm : List mach.MachOp) (kRet : Nat),
    prog.funcs[g]? = some ops ∧ fc.opAt pc = some k ∧
    (∀ i (h : i < moves.length), ops[k + i]? = some moves[i]) ∧
    (MovesOk arch abi prog g moves) ∧
    ops[k + moves.length]? = some (.CallFunc thunk sym) ∧
    tbl.thunkOf thunk.val = some .applyMfaPacked ∧
    ops[k + moves.length + 1]? = some (.CmpRI cret cmp) ∧ cmp.bv.signExtend 64 = 0 ∧
    IsGpr cret ∧ cret.val = arch.retReg ∧
    ops[k + moves.length + 2]? = some (.Jcc .Eq cold) ∧ LabelAt ops cold kCold ∧
    ExitOps prog g ops (k + moves.length + 3) kTail ∧ ops[kTail]? = some (.TailJmpInd cret) ∧
    arch.cArgs[1]? = some a1 ∧ movesSrc arch moves (.reg a1) = .imm packed ∧
    unpack packed = some (m, f, args.length) ∧
    (∀ i a, args[i]? = some a → i < abi.xRegs ∧ SsaSym.TyIs fc.fn a .Term ∧
      ∃ l, fc.loc pc a = some l ∧
        movesSrc arch moves (.ctxw (BitVec.ofNat 64 (abi.ctxOff (.xReg i)))) = Src.ofVLoc l) ∧
    (∀ i (h : i < cm.length), ops[kCold + 1 + i]? = some cm[i]) ∧
    (MovesOk arch abi prog g cm) ∧
    movesSrc arch cm (.reg arch.retReg) = .imm theNonValue ∧
    ExitOps prog g ops (kCold + 1 + cm.length) kRet ∧ ops[kRet]? = some .Ret ∧
    CallCert arch prog tbl g (k + moves.length) (.thunk .applyMfaPacked)
  roots : RootsInFrame arch prog g
  raFrame : ∀ r, arch.raReg = some r → prog.frameSize g ≠ 0
  /-- The overflow buffer is not empty (`CTX_X_REG_COUNT` 16 < `CTX_X_MAX_ARGS` 256), so an arity
  the in-`ctx` registers hold is below `resolve_call`'s `undef` bound (`exports.rs:1624-1625`).
  A fact of the concrete ABI, closed by `decide` where the row is built (`abiReal`); kept here
  rather than in `Abi` so that the pinned `AbiReal.lean` is unchanged. -/
  xlt : abi.xRegs < abi.xMax := by decide

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- **`tail_mfa`, top level, with an F0 builtin.** The source calls the builtin and ends. The
Mach state runs the moves to the `ApplyMfaPacked` call, where `CallSiteOk` holds; for every step
the resolver's row allows, the call emits the builtin's trace (the source's, on the same
request and world) and the run continues to an end with the source's result: `[.evReturn v]`
through `beamc_xret`, or `[.evExit e]` through `cold_propagate`. -/
theorem tail_mfa_top (runtime : Runtime W) (one : runtime.ArrivalsOk prog.f0Adm) (code : Program)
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
      t.frame.point.pc m f args unpack)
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
    ∃ sc, Run arch abi prog tbl runtime s [] sc ∧ sc.proc.pendingExit = s.proc.pendingExit ∧
      tbl.calleeAt prog sc.func sc.m.pc = some (.thunk .applyMfaPacked) ∧
      CallSiteOk arch abi prog (tbl.row (.thunk .applyMfaPacked)) (.thunk .applyMfaPacked) sc ∧
      ChainHereF arch prog tbl sc ∧
      (tbl.row (.thunk .applyMfaPacked)).sem.pre arch abi prog sc ∧
      ∀ tr sr, RowSat arch abi prog runtime tbl.signals (tbl.row (.thunk .applyMfaPacked)) sc tr
          sr →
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
  have notApply : runtime.isApply m f vals.length = false := by
    rw [mapM_length _ _ reads, List.length_map]
    exact applyFree m f _ f0.1
  refine ⟨step_tail_bif runtime code t row reads notApply builtin rel.plain.1 stack, ?_⟩
  obtain ⟨ops, k, moves, thunk, sym, cret, cmp, cold, kCold, kTail, a1, packed, cm, kRet, hops,
    hk, laid, movesOk, hcall, hthunk, hcmp, hcmp0, hcretGpr, hcret, hjcc, hcold, exitOps, htail,
    ha1, hpacked, hunpack, argLocs, laidCold, cmOk, hcmRet, exitCold, hret, hcc⟩ := ok.ops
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
  have callee : tbl.calleeAt prog sc.func sc.m.pc = some (.thunk .applyMfaPacked) := by
    show (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt prog s.func m1.pc = _
    simp only [AbiTable.calleeAt, callAt]
    show Option.map _ (thunkOf thunk.val) = _
    rw [show thunkOf thunk.val = some .applyMfaPacked from hthunk]; rfl
  have siteOk : CallSiteOk arch abi prog (tbl.row (.thunk .applyMfaPacked)) (.thunk .applyMfaPacked)
      sc :=
    machRel_callSiteOk rel parity (keep1 _ spP) (keep1 _ ctxP) (by rw [pc1]; exact hcc)
      (by intro fr h; rw [top] at h; cases h) (by have := archOk.raPush_le; omega)
  -- The request the resolver runs.
  have arg1 : arch.arg sc.m 1 = packed := by
    have := words1 (.reg a1) trivial (by rw [hpacked]; simp)
    rw [hpacked] at this
    simpa [Arch.arg, ha1, srcWord] using this
  have lenVals : vals.length = args.length := by
    have := (List.mapM_eq_some_iff_forall₂.mp reads).length_eq
    simpa using this.symm
  -- The arguments in the `ctx` x registers represent the source's values (`THUNK-RETURN-ROWPRE`'s
  -- `ApplyMfaPacked` site: the moves put each argument's location in its x register).
  have argsRep : ArgsRepr (heapView arch prog sc)
      ((List.range args.length).map (fun i => xWord abi sc i)) vals := by
    have rel1 := List.mapM_eq_some_iff_forall₂.mp reads
    refine List.forall₂_iff_get.mpr ⟨by simp [lenVals], fun i h1 h2 => ?_⟩
    simp only [List.length_map, List.length_range] at h1
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    have ha : args[i]? = some args[i] := List.getElem?_eq_getElem h1
    obtain ⟨hix, hterm, l, hl, hsrc⟩ := argLocs i args[i] ha
    have readI : (operand fc.entry args[i]).read t.frame.regs = some vals[i] := by
      have := (List.forall₂_iff_get.mp rel1).2 i (by simp; omega) h2
      simpa using this
    obtain ⟨ty, hty, lane⟩ := vals0 args[i] vals[i] l readI hl
    obtain rfl : ty = .Term :=
      Option.some.inj ((show _ = _ from hty).symm.trans (show _ = _ from hterm))
    have word : ctxWord abi sc (.xReg i) = vlocWord arch s l := by
      have := words1 (.ctxw (BitVec.ofNat 64 (abi.ctxOff (.xReg i))))
        ⟨i, hix, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := abiOk.small (.xReg i) hix; omega)]⟩
        (by rw [hsrc]; exact ofVLoc_ne_none l)
      rw [hsrc, srcWord_ofVLoc] at this
      show m1.mem.read64 _ = _
      rw [← this]
      show _ = m1.mem.read64 (m1.regs arch.ctxReg + _)
      rw [keep1 _ ctxP, rel.ctx.1]
    rw [xWord_lt hix, word]
    show FullRepr (heapView arch prog { s with m := m1 }) _ _
    rw [view1]; exact lane
  have arityLe : args.length ≤ abi.xRegs := by
    rcases Nat.eq_zero_or_pos args.length with h0 | hpos
    · omega
    · have ha : args[args.length - 1]? = some args[args.length - 1] :=
        List.getElem?_eq_getElem (by omega)
      have := (argLocs _ _ ha).1
      omega
  have pre : (tbl.row (.thunk .applyMfaPacked)).sem.pre arch abi prog sc := by
    show RowSem.pre arch abi prog (.applyMfa (.packed unpack) exportOf) sc
    refine ⟨m, f, args.length, by rw [arg1]; exact hunpack, fun _ => ⟨?_, fun _ => ⟨vals, argsRep⟩⟩⟩
    -- an F0 builtin is not `erlang:apply/2,3`
    rintro ⟨hm, hf, ha⟩
    rw [hm, hf] at f0
    rcases ha with ha | ha <;> rw [ha] at f0 <;> exact absurd f0 (by decide)
  refine ⟨sc, run1, rfl, callee, siteOk, chainHereF_of_rel rel top keep1 untouched1, pre, ?_⟩
  intro tr sr sat
  obtain ⟨cr, w₁, holds, hworld⟩ :=
    osBody_collect rfl (by simp)
      (show ((unpack (arch.arg sc.m 1)).map (·.2.2)).getD 0 ≤ abi.xRegs by simpa [arg1, hunpack] using arityLe) (show RowSat arch abi prog runtime tbl.signals
      (osBodyRow true true [.excClass, .excReason, .excTrace]
        (fun m => ((unpack (arch.arg m 1)).map (·.2.2)).getD 0)
        (.applyMfa (.packed unpack) exportOf) xWritesX0) sc tr sr from sat) rel.noExit
  obtain ⟨mA, fA, nA, hun, branch⟩ := holds
  rw [arg1, hunpack] at hun
  obtain ⟨rfl, rfl, rfl⟩ : m = mA ∧ f = fA ∧ args.length = nA := by
    simp only [Option.some.injEq, Prod.mk.injEq] at hun; exact ⟨hun.1, hun.2.1, hun.2.2⟩
  rw [if_pos (Nat.lt_of_le_of_lt arityLe ok.xlt)] at branch
  obtain ⟨-, -, branch⟩ := branch
  rw [if_pos (Or.inl f0.1)] at branch
  obtain ⟨mvals, mout, argsRepr, -, hinv, hres⟩ := branch
  -- The source's argument values are the resolver's.
  have sameVals : mvals = vals := by
    have rel1 := List.mapM_eq_some_iff_forall₂.mp reads
    apply List.ext_getElem?
    intro i
    by_cases hi : i < args.length
    · have ha : args[i]? = some args[i] := List.getElem?_eq_getElem hi
      obtain ⟨hix, hterm, l, hl, hsrc⟩ := argLocs i args[i] ha
      have hvi : vals[i]? = some vals[i] := List.getElem?_eq_getElem (by omega)
      have readI : (operand fc.entry args[i]).read t.frame.regs = some vals[i] := by
        have := (List.forall₂_iff_get.mp rel1).2 i (by simp; omega) (by omega)
        simpa using this
      obtain ⟨ty, hty, lane⟩ := vals0 args[i] vals[i] l readI hl
      obtain rfl : ty = .Term :=
        Option.some.inj ((show _ = _ from hty).symm.trans (show _ = _ from hterm))
      have word : ctxWord abi sc (.xReg i) = vlocWord arch s l := by
        have := words1 (.ctxw (BitVec.ofNat 64 (abi.ctxOff (.xReg i))))
          ⟨i, hix, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := abiOk.small (.xReg i) hix; omega)]⟩
          (by rw [hsrc]; exact ofVLoc_ne_none l)
        rw [hsrc, srcWord_ofVLoc] at this
        show m1.mem.read64 _ = _
        rw [← this]
        show _ = m1.mem.read64 (m1.regs arch.ctxReg + _)
        rw [keep1 _ ctxP, rel.ctx.1]
      have hmi : i < mvals.length := by
        have := (List.forall₂_iff_get.mp argsRepr).1; simp at this; omega
      have mrepr := (List.forall₂_iff_get.mp argsRepr).2 i (by simp; omega) hmi
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at mrepr
      rw [xWord_lt hix, word] at mrepr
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
  -- answers the same (`FETCH-LOCAL`).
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
  -- Common facts after the call.
  have envS := machRel_moveEnv rel
  have envC : MoveEnv arch abi prog sc (ctxWord abi s .heapLimit).toNat :=
    envS.with (keep1 _ spP) (keep1 _ ctxP) (keep1 _ heapP)
      (untouched1 _ (untouched_ctx abiOk envS (fun _ h => by cases h)))
  have funcR : sr.func = s.func := cr.func
  have spR : sr.m.regs arch.spReg = s.m.regs arch.spReg := by rw [cr.sp]; exact keep1 _ spP
  have ctxR : sr.m.regs arch.ctxReg = sr.proc.ctxAddr := by
    rw [cr.ctxReg, cr.ctxAddr]; exact (keep1 _ ctxP).trans rel.ctx.1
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
  -- `CmpRI CRET, 0`.
  let m4 := (sr.m.setFlags (some (sr.m.regs cret.val, cmp.bv.signExtend 64))).adv
  have pcR : sr.m.pc = s.m.pc + moves.length + 1 := by rw [cr.pc]; show m1.pc + 1 = _; rw [pc1]
  have eCmp : MachEvStep arch abi prog tbl runtime sr [] { sr with m := m4 } := by
    have := MachEvStep.localOp (arch := arch) (abi := abi) (tbl := tbl) (runtime := runtime)
      (s := sr) cr.running (by rw [funcR]; exact hops)
      (MachStep.cmpRI (by rw [pcR]; exact hcmp) hcretGpr) (.of_mem rfl)
    exact this
  have deCmp : Det arch abi prog tbl runtime sr [] { sr with m := m4 } := by
    have := step_local' pok (arch := arch) (abi := abi) (tbl := tbl) (runtime := runtime)
      (s := sr) cr.running (by rw [funcR]; exact hops)
      (MachStep.cmpRI (by rw [pcR]; exact hcmp) hcretGpr) (wkAt_ops (s := sr) (by rw [funcR]; exact hops) (by rw [pcR]; exact hcmp) (by simp [Quiet]))
    exact this
  have cond4 : m4.condition .Eq = some (decide (sr.m.regs arch.retReg = 0)) := by
    simp [m4, MState.condition, MState.setFlags, MState.adv, cmpCond, hcmp0, hcret]
  cases hcase : outcome with
  | returned v =>
    rw [hcase] at hres
    obtain ⟨hxret, hrepr⟩ := hres
    have cond : m4.condition .Eq = some false := by
      rw [cond4, hxret, decide_eq_false xretNe]
    let m5 := m4.adv
    have eJcc : MachEvStep arch abi prog tbl runtime { sr with m := m4 } [] { sr with m := m5 } :=
      .localOp cr.running (by rw [funcR]; exact hops)
        (.jccNot (by show ops[sr.m.pc + 1]? = _; rw [pcR]; exact hjcc) cond) (.of_mem rfl)
    have deJcc : Det arch abi prog tbl runtime { sr with m := m4 } [] { sr with m := m5 } :=
      step_local' (s := { sr with m := m4 }) pok cr.running (by rw [funcR]; exact hops)
        (.jccNot (by show ops[sr.m.pc + 1]? = _; rw [pcR]; exact hjcc) cond) (wkAt_ops (s := { sr with m := m4 }) (by rw [funcR]; exact hops) (by show ops[sr.m.pc + 1]? = _; rw [pcR]; exact hjcc) (by simp [Quiet]))
    have pc5 : m5.pc = s.m.pc + moves.length + 3 := by
      show sr.m.pc + 1 + 1 = _; rw [pcR]
    rw [← pc5] at exitOps
    obtain ⟨m6, run6, pc6, ra6, mem6, -, -, regs6⟩ :=
      exit_frame (tbl := tbl) (runtime := runtime) (m1 := m5) archOk fits rel top sr.proc
        (by show sr.m.regs arch.spReg = _; exact spR)
        (fun r hr hf => absurd hf (ok.raFrame r hr)) parity raWord hops exitOps
    have ret6 : m6.regs cret.val = prog.xret := by
      rw [hcret, regs6 _ archOk.ret_sp archOk.ret_csr (notLr_of archOk retNotRa)]
      exact hxret
    let u6 : MachEv.State W := { s with m := m6, proc := sr.proc }
    have eX : MachEvStep arch abi prog tbl runtime u6 []
        { u6 with outcome := .returned (ctxWord abi u6 (.xReg 0)) } :=
      .xretTop rel.running (opAt_of hops (by show ops[m6.pc]? = _; rw [pc6]; exact htail))
        ret6 top ra6
    have heap6 : m6.regs arch.heapReg = sr.m.regs arch.heapReg :=
      regs6 _ archOk.heap_sp archOk.heap_csr (notLr_of archOk heapNotRa)
    have viewE : heapView arch prog { u6 with outcome := .returned (ctxWord abi u6 (.xReg 0)) } =
        heapView arch prog sr :=
      heapView_eq rfl heap6 mem6
    have x0 : ctxWord abi u6 (.xReg 0) = ctxWord abi sr (.xReg 0) := by
      show m6.mem.read64 _ = sr.m.mem.read64 _; rw [mem6]; rfl
    refine ⟨{ u6 with outcome := .returned (ctxWord abi u6 (.xReg 0)) }, ?_, ?_⟩
    · have run := (Run.single eCmp deCmp).trans ((Run.single eJcc deJcc).trans
        ((by rw [eta]; exact run6 : Run arch abi prog tbl runtime { sr with m := m5 } [] u6).trans
          (Run.single eX (step_xretTop pok rel.running (opAt_of hops (by show ops[m6.pc]? = _; rw [pc6]; exact htail)) ret6 top))))
      simpa only [List.nil_append] using run
    · show MachEv.Ends arch abi prog tbl _ [.evReturn v] (.returned v)
      exact .returned rfl (by show sr.proc.pendingExit = none; rw [cr.pending]; exact rel.noExit)
        (by rw [viewE, x0]; exact hrepr)
  | raised e =>
    rw [hcase] at hres
    obtain ⟨hzero, hexc⟩ := hres
    have cond : m4.condition .Eq = some true := by rw [cond4, hzero]; simp
    let m5 := (m4.goto kCold).adv
    have eJcc : MachEvStep arch abi prog tbl runtime { sr with m := m4 } []
        { sr with m := m4.goto kCold } :=
      .localOp cr.running (by rw [funcR]; exact hops)
        (.jccTaken (by show ops[sr.m.pc + 1]? = _; rw [pcR]; exact hjcc) cond hcold) (.of_mem rfl)
    have deJcc : Det arch abi prog tbl runtime { sr with m := m4 } []
        { sr with m := m4.goto kCold } :=
      step_local' (s := { sr with m := m4 }) pok cr.running (by rw [funcR]; exact hops)
        (.jccTaken (by show ops[sr.m.pc + 1]? = _; rw [pcR]; exact hjcc) cond hcold) (wkAt_ops (s := { sr with m := m4 }) (by rw [funcR]; exact hops) (by show ops[sr.m.pc + 1]? = _; rw [pcR]; exact hjcc) (by simp [Quiet]))
    have eLab : MachEvStep arch abi prog tbl runtime { sr with m := m4.goto kCold } []
        { sr with m := m5 } :=
      .localOp cr.running (by rw [funcR]; exact hops) (.label hcold) (.of_mem rfl)
    have deLab : Det arch abi prog tbl runtime { sr with m := m4.goto kCold } []
        { sr with m := m5 } :=
      step_local' (s := { sr with m := m4.goto kCold }) pok cr.running (by rw [funcR]; exact hops) (.label hcold) (wkAt_ops (s := { sr with m := m4.goto kCold }) (by rw [funcR]; exact hops) hcold (by simp [Quiet]))
    -- The moves of `cold_propagate`.
    have sepR : Separated arch abi sr := cr.sep (sep_after abiOk rel keep1 untouched1)
    have xpR : XExtraPlaced abi sr := cr.xplace (xplace_after abiOk rel untouched1)
    have regs5 : m5.regs = sr.m.regs := rfl
    have envR : MoveEnv arch abi prog { sr with m := m5 } (ctxWord abi sr .heapLimit).toNat := {
      ctx := by show m5.regs _ = _; rw [regs5]; exact ctxR,
      lo := by
        show _ ≤ (m5.regs _).toNat; rw [regs5, spR, cr.stackLo]; exact envS.lo,
      room := by
        show (m5.regs _).toNat + prog.frameSize sr.func ≤ _
        rw [regs5, spR, cr.stackTop, funcR]; exact envS.room,
      heap := by show (m5.regs _).toNat ≤ _; rw [regs5]; exact sepR.1,
      stackYoung := sepR.2.1,
      ctxw := sepR.2.2.1,
      ent := by
        show sr.entered = true ∨ prog.frameSize sr.func = 0
        rw [cr.entered, funcR]; exact rel.entered
      xpin := xpR.1,
      xctx := xpR.2.2,
      xyoung := xpR.2.1 }
    have laidCm : ∀ i (h : i < cm.length), ops[m5.pc + i]? = some cm[i] := by
      intro i h; show ops[kCold + 1 + i]? = _; exact laidCold i h
    have hopsR : prog.funcs[sr.func]? = some ops := by rw [funcR]; exact hops
    have cmOkR : MovesOk arch abi prog sr.func cm := by rw [funcR]; exact cmOk
    obtain ⟨m6, run6, pc6, -, keep6, view6, untouched6, words6⟩ :=
      moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok cm { sr with m := m5 }
        cr.running hopsR laidCm cmOkR envR
    have pc6' : m6.pc = kCold + 1 + cm.length := by rw [pc6]; rfl
    rw [← pc6'] at exitCold
    have untR : ∀ a, Untouched arch abi prog s a →
        Untouched arch abi prog ({ sr with m := m5 } : MachEv.State W) a := by
      intro a ⟨fits', frame, xs, xb⟩
      refine ⟨fits', ?_, ?_,
        (show a.toNat + 8 + 8 * xExtraCap abi ≤ sr.stackLo.toNat ∨ sr.stackLo.toNat ≤ a.toNat
          by rw [cr.stackLo]; exact xb)⟩
      · show _ ∨ (m5.regs arch.spReg).toNat + (prog.frameSize sr.func - _) ≤ _
        rw [regs5, spR, funcR]; exact frame
      · intro i hi; simp only [ctxA, cr.ctxAddr]; exact xs i hi
    obtain ⟨m7, run7, pc7, ra7, mem7, -, -, regs7⟩ :=
      exit_frame (tbl := tbl) (runtime := runtime) (m1 := m6) archOk fits rel top sr.proc
        (by rw [keep6 _ spP]; exact spR)
        (fun r hr hf => absurd hf (ok.raFrame r hr)) parity
        (fun a ua lo hi al => by
          rw [untouched6 a (untR a ua)]
          exact raWord a ua lo hi al)
        hops exitCold
    let u7 : MachEv.State W := { s with m := m7, proc := sr.proc }
    have eRet : MachEvStep arch abi prog tbl runtime u7 []
        { u7 with outcome := .returned (u7.m.regs arch.retReg) } :=
      .retTop rel.running (opAt_of hops (by show ops[m7.pc]? = _; rw [pc7]; exact hret)) top ra7
    have ret7 : m7.regs arch.retReg = theNonValue := by
      rw [regs7 _ archOk.ret_sp archOk.ret_csr (notLr_of archOk retNotRa)]
      have := words6 (.reg arch.retReg) trivial (by rw [hcmRet]; simp)
      show srcWord arch m6 (.reg arch.retReg) = _
      rw [this, hcmRet]; rfl
    have heap7 : m7.regs arch.heapReg = m6.regs arch.heapReg :=
      regs7 _ archOk.heap_sp archOk.heap_csr (notLr_of archOk heapNotRa)
    let se : MachEv.State W := { u7 with outcome := .returned (u7.m.regs arch.retReg) }
    have viewE : heapView arch prog se = heapView arch prog sr :=
      ((heapView_eq (arch := arch) (prog := prog) (s := { sr with m := m6 }) (s' := se) rfl heap7 mem7).trans view6)
    have ctxE : ∀ f, (∀ i, f ≠ .xReg i) → ctxWord abi se f = ctxWord abi sr f := by
      intro f notX
      show m7.mem.read64 _ = _
      rw [mem7]
      exact untouched6 _ (untouched_ctx abiOk envR notX)
    have notXc : ∀ i, CtxField.excClass ≠ .xReg i := fun _ h => by cases h
    have notXr : ∀ i, CtxField.excReason ≠ .xReg i := fun _ h => by cases h
    have notXt : ∀ i, CtxField.excTrace ≠ .xReg i := fun _ h => by cases h
    obtain ⟨hcls, hrsn, htrc⟩ := hexc
    have excE : ExcOf arch abi prog se e :=
      ⟨by rw [ctxE _ notXc]; exact hcls, by rw [ctxE _ notXr, viewE]; exact hrsn,
        by rw [ctxE _ notXt, viewE]; exact htrc⟩
    have classNe : ctxWord abi se .excClass ≠ 0 := by
      intro h0
      have := excE.1
      rw [h0, abiOk.noClassZero] at this
      cases this
    refine ⟨se, ?_, ?_⟩
    · have run := (Run.single eCmp deCmp).trans ((Run.single eJcc deJcc).trans ((Run.single eLab deLab).trans
        (run6.trans ((by rw [eta]; exact run7 : Run arch abi prog tbl runtime { sr with m := m6 } []
          u7).trans (Run.single eRet (step_retTop rel.running (opAt_of hops (by show ops[m7.pc]? = _; rw [pc7]; exact hret)) top))))))
      simpa only [List.nil_append] using run
    · show MachEv.Ends arch abi prog tbl se [.evExit e] (.exited e)
      exact .uncaught (by show MachEv.Outcome.returned (m7.regs arch.retReg) = _; rw [ret7])
        (by show sr.proc.pendingExit = none; rw [cr.pending]; exact rel.noExit) classNe excE

end BeamcProofs.Sim.F0

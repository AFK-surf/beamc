/-
# F0: the MachEv → lowered FullSsa hop (F0 ledger rows 21 and 22)

* `boundary_flight`: from every boundary (`HopR`) the current row's instance finishes
  (`Sim/F0/HopRows.lean`, by induction on the rank of empty instances);
* `init_flight`: from the boot state (`MachEv.Init`) the entry template (`entry_probe` /
  `preFrame_leaf`, `cold_grow` for every grow post-state, `FrameEnter` for every post-state,
  `entry_body`) runs to the first row's boundary, related to the initial source state;
* `f0_hop` (**row 21**, the second hop of `BackendSim.simulates`): a `RankedSimulationRel` of
  `MachEv` into the resumed lowered program, related at the boot state and the initial source
  state with nothing owed, every related state satisfying the call-site guard `MachEv.Guard`
  (`compose`'s `hopGuard`); `f0_simulates` composes it with any first hop whose guard is
  `MachEv.Guard`, giving `BackendSim.simulates`' shape;
* `f0_hop_live` (**row 22**): the same hop, whose related states each step, end, or are at a
  permitted middle terminal (`MachEv.Halts`, `MachEv.StackExit`): the `deadEnd` premise of
  `progress_of_hops_avoid`; `f0_progress` gives native progress from the first hop's local progress
  and the source's safety.

Premises: `HopOk` (`Sim/F0/HopRows.lean`), the boot facts of `entry_body` (the arguments in the
argument registers, an empty mailbox, equal worlds: the top theorem's premises, `MachRel`'s
header), the source's safety from its entry (`SafeFrom`, a premise of `BackendSim.simulates`).
Exits are matched up to their stack traces (`EndsUpTo`, `TemplateSim.ends`, `SCOPE-STACKTRACE`): the hop's source ends are `EndsUpTo`
of the resumed lowered program's, so `f0_simulates` gives a simulation whose ends are up to stack
traces, stripped at the top (`NativeSimulation.stripUpTo`). Row 22 also needs a trace for `raise`
(`TraceReprTotal`, `R-RT-Raise`) and `FrameEnter` post-states to exist (`FrameEnterTotal`, proved
for both targets: `frameEnterTotal_x86`, `frameEnterTotal_a64`).
-/
import BeamcProofs.Sim.F0.HopRows
import BeamcProofs.Sim.F0.TailDirect
import BeamcProofs.Sim.F0.StoreKeptRows
import BeamcProofs.Sim.F0.FrameEnter
import BeamcProofs.Sim.MachEvLanding
import BeamcProofs.Sim.FullReprFacts

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine BeamcProofs.Top
open BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound (StepFn Segment eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Sim (EventPath)
open MachEv MachRel

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {p : ssa.SsaProgram} {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  {code : FullSsa.Program} {runtime : Runtime W}
  {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {stop : MachEv.State W → Prop}

/-- **`const_lit`.** The Mach instance (the moves and the `LeaSym`) completes with the source's
`move` of the linked literal. -/
theorem flight_lit (ok : HopCore W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}
    (at_ : At arch abi prog cert bootSp runtime code s t fc)
    {dst : ssa.ValId} {lit : Std.U32}
    (lok : LitRowOk arch abi prog s.func fc t.frame.point.pc dst lit.val)
    (words : LitWords W arch abi prog cert p s.func lit)
    {blk : FullSsa.Block} {resume : Option FullSsa.Edge}
    (row : (code.blocks fc.modAtom)[t.frame.point.pc]? = some blk)
    (lowered : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt (.ofProgram p) fc.fn fc.base fc.entry
      (.ConstLiteral dst lit) (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink p funIndex) resume =
      some blk) :
    ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (4, b) s t
      [] := by
  have row' := row
  rw [← at_.mod] at row'
  obtain ⟨v, step, s', ⟨s₁, e, d, run⟩, rel'⟩ :=
    const_lit (tbl := abiTable (W := W) arch thunkOf unpack exportOf) runtime code ok.archOk
      ok.abiOk ok.hv ok.pok ok.fits at_.rel at_.hfc at_.top lok row' lowered
      (fun v hv => words runtime bootSp s t v at_.rel at_.off rfl hv)
      (fun v hv => BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink_literal_notRaw p hv)
  have stk' : (t.advance.withRegs (t.frame.regs.write
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot fc.entry dst) v)).stack = [] := at_.stk
  have seg : Segment (resumeStep (FullSsa.step runtime code)) t 1 ([] ++ [])
      (t.advance.withRegs (t.frame.regs.write
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot fc.entry dst) v)) :=
    .cons (resumeStep_next step) (.nil _)
  have safe' := safe_after at_.safe seg
  have done : Completes (FullSsa.step runtime code) (HopR arch abi prog cert bootSp runtime code)
      t [] s' :=
    ⟨1, [] ++ [], _, Nat.one_pos, seg, rfl, rel', stk', safe'⟩
  exact MFlight.ofRunDone (fun h => (h rfl).elim) at_.kept 4 run rfl e d done

/-- **`cons_get`.** The Mach instance (the moves and the `Load`) completes with the source's read
of the list's head (tail). -/
theorem flight_cons (ok : HopCore W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}
    (at_ : At arch abi prog cert bootSp runtime code s t fc)
    {dst list : ssa.ValId} {tail : Bool}
    (cok : ConsRowOk arch abi prog s.func fc t.frame.point.pc dst list tail)
    {blk : FullSsa.Block} {resume : Option FullSsa.Edge}
    (row : (code.blocks fc.modAtom)[t.frame.point.pc]? = some blk)
    (lowered : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt (.ofProgram p) fc.fn fc.base fc.entry
      (consInstr tail dst list) (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink p funIndex)
      resume = some blk) :
    ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (4, b) s t
      [] := by
  have row' := row
  rw [← at_.mod, lowered_cons lowered] at row'
  obtain ⟨v, step, s', ⟨s₁, e, d, run⟩, rel'⟩ :=
    cons_get (tbl := abiTable (W := W) arch thunkOf unpack exportOf) runtime code ok.archOk
      ok.abiOk ok.hv ok.pok ok.fits at_.rel at_.hfc at_.top at_.inv cok row' (safe_now at_.safe)
  have stk' : (t.advance.withRegs (t.frame.regs.write
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot fc.entry dst) v)).stack = [] := at_.stk
  have seg : Segment (resumeStep (FullSsa.step runtime code)) t 1 ([] ++ [])
      (t.advance.withRegs (t.frame.regs.write
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot fc.entry dst) v)) :=
    .cons (resumeStep_next step) (.nil _)
  have safe' := safe_after at_.safe seg
  have done : Completes (FullSsa.step runtime code) (HopR arch abi prog cert bootSp runtime code)
      t [] s' :=
    ⟨1, [] ++ [], _, Nat.one_pos, seg, rfl, rel', stk', safe'⟩
  exact MFlight.ofRunDone (fun h => (h rfl).elim) at_.kept 4 run rfl e d done

/-- **`switch`.** The Mach instance (the moves, the comparisons and the edge) completes with the
source's step to the chosen target. -/
theorem flight_switch (ok : HopCore W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}
    (at_ : At arch abi prog cert bootSp runtime code s t fc)
    {val : ssa.ValId} {cases : alloc.vec.Vec ssa.SwitchCase} {d : ssa.BlockId}
    {da : alloc.vec.Vec ssa.ValId}
    (sok : SwitchRowOk arch abi prog s.func fc t.frame.point.pc val cases.val d da.val)
    {blk : FullSsa.Block} {link : BeamcProofs.Opt.Extracted.CoreToFullSsa.Link}
    (row : (code.blocks fc.modAtom)[t.frame.point.pc]? = some blk)
    (lowered : BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt fc.fn fc.base fc.entry
      (.Switch val .Exact cases d da) link t.frame.point.pc = some blk) :
    ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (4, b) s t
      [] := by
  have row' := row
  rw [← at_.mod] at row'
  obtain ⟨tr, t', step, htr, hstack, s', ⟨s₁, e, d', run⟩, rel'⟩ :=
    switch_top (tbl := abiTable (W := W) arch thunkOf unpack exportOf) runtime code ok.archOk
      ok.abiOk ok.hv ok.pok ok.fits at_.rel at_.hfc at_.top sok row' lowered (safe_now at_.safe)
  have stk' : t'.stack = [] := by rw [hstack]; exact at_.stk
  have seg : Segment (resumeStep (FullSsa.step runtime code)) t 1 (tr ++ []) t' :=
    .cons (resumeStep_next step) (.nil t')
  have safe' := safe_after at_.safe seg
  have done : Completes (FullSsa.step runtime code) (HopR arch abi prog cert bootSp runtime code)
      t [] s' :=
    ⟨1, tr ++ [], t', Nat.one_pos, seg, by rw [List.append_nil, htr]; rfl, rel', stk', safe'⟩
  exact MFlight.ofRunDone (fun h => (h rfl).elim) at_.kept 4 run rfl e d' done

/-- **`cmp_branch`.** The Mach instance (the moves, the comparison and the edge) completes with two
source steps: the comparison, and the branch to the chosen target. -/
theorem flight_cmp (ok : HopCore W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}
    (at_ : At arch abi prog cert bootSp runtime code s t fc)
    {dsts args : alloc.vec.Vec ssa.ValId} {c x k : ssa.ValId} {yes no : ssa.BlockId}
    {ys ns : alloc.vec.Vec ssa.ValId} (hd : dsts.val = [c]) (ha : args.val = [x, k])
    (cok : CmpRowOk arch abi prog s.func fc t.frame.point.pc c x k yes ys.val no ns.val)
    {blk blk' : FullSsa.Block} {names : BeamcProofs.Opt.Extracted.CoreToFullSsa.ExtCtx}
    {link link' : BeamcProofs.Opt.Extracted.CoreToFullSsa.Link} {resume : Option FullSsa.Edge}
    (row : (code.blocks fc.modAtom)[t.frame.point.pc]? = some blk)
    (lowered : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt names fc.fn fc.base fc.entry
      (.Prim dsts (.Cmp .EqExact) args none) link resume = some blk)
    (row' : (code.blocks fc.modAtom)[t.frame.point.pc + 1]? = some blk')
    (lowered' : BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt fc.fn fc.base fc.entry
      (.Branch c yes ys no ns) link' (t.frame.point.pc + 1) = some blk') :
    ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (4, b) s t
      [] := by
  rw [← at_.mod] at row row'
  have next : ∀ t1, FullSsa.step runtime code t = .next [] t1 →
      FullSsa.step runtime code t1 ≠ .stuck := fun t1 step => by
    have seg : Segment (resumeStep (FullSsa.step runtime code)) t 1 ([] ++ []) t1 :=
      .cons (resumeStep_next step) (.nil t1)
    exact safe_now (safe_after at_.safe seg)
  obtain ⟨t1, tr, t', step1, step2, htr, hstack, s', ⟨s₁, e, d, run⟩, rel'⟩ :=
    cmp_top (tbl := abiTable (W := W) arch thunkOf unpack exportOf) runtime code ok.archOk
      ok.abiOk ok.hv ok.pok ok.fits at_.rel at_.hfc at_.top cok hd ha row lowered row' lowered'
      (safe_now at_.safe) next
  have stk' : t'.stack = [] := by rw [hstack]; exact at_.stk
  have seg : Segment (resumeStep (FullSsa.step runtime code)) t 2 ([] ++ (tr ++ [])) t' :=
    .cons (resumeStep_next step1) (.cons (resumeStep_next step2) (.nil t'))
  have safe' := safe_after at_.safe seg
  have done : Completes (FullSsa.step runtime code) (HopR arch abi prog cert bootSp runtime code)
      t [] s' :=
    ⟨2, [] ++ (tr ++ []), t', by omega, seg, by rw [List.nil_append, List.append_nil, htr]; rfl,
      rel', stk', safe'⟩
  exact MFlight.ofRunDone (fun h => (h rfl).elim) at_.kept 4 run rfl e d done

/-- **Every boundary finishes.** -/
theorem boundary_flight {tails : Prop}
    (ok : HopOkT tails W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (hHalt : ∀ m, Halts arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m → stop m)
    (hTrace : ∀ se : MachEv.State W, stop se ∨ ∃ st, abi.traceRepr (heapView arch prog se)
      (ctxWord abi se .excTrace) se.proc.excTrace st)
    (hEnter : ∀ (u : MachEv.State W) (fr : Std.U32), prog.frameSize u.func ≠ 0 →
      fr.val = prog.frameSize u.func →
      ∃ m', FrameEnterPost arch (prog.saved arch u.func) fr.val u.m m')
    {s : MachEv.State W} {t : FullMachine.State W}
    (hr : HopR arch abi prog cert bootSp runtime code s t) (hI : HopInv abi prog s) :
    ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (4, b) s t
      [] := by
  obtain ⟨fc, hfc, -⟩ := hr.1.here
  obtain ⟨rank, rows⟩ := ok.rows s.func fc hfc
  suffices key : ∀ n (t : FullMachine.State W), rank t.frame.point.pc = n →
      HopR arch abi prog cert bootSp runtime code s t →
      ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (4, b) s t
        [] from key _ t rfl hr
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro t hn hr
    obtain ⟨rel, stk, safe⟩ := hr
    have at_ : At arch abi prog cert bootSp runtime code s t fc :=
      ⟨rel, stk, safe, hfc, fun hr => ⟨(hopR_kept ok hr).1, (hopR_kept ok hr).2,
        fun tbl' => by
          have h := chainHereF_of_rel (tbl := tbl') hr.1 (frames_nil hr.1 hr.2.1)
            (fun _ _ => rfl) (fun _ _ => rfl)
          exact h⟩, hI, one⟩
    have ih : IH arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop s t rank :=
      fun t' hr' lt => ihn _ (by omega) t' rfl hr'
    have wf := (ok.certWf s.func fc hfc).2
    rcases rows _ _ at_.op with
      (⟨n', iat, sok, rk⟩ |
      ⟨d, ins, sigs, kind, typed, iat, sok, rk⟩ |
      ⟨cost, ops, moves, k, iat, rok, coldOk, rk⟩ |
      ⟨target, args, b, empty, tat, hb, jok, nodup, typedEdge, rk⟩ |
      ⟨vs, v, tat, hv, rok⟩ |
      ⟨tag, reason, cls0, tat, hc0, rok⟩ |
      ⟨m, f, args, tat, rok, f0, builtin⟩) |
      ⟨htails, callee, id, args, fc', hfc', tat, hl, boxed, rok⟩ |
      ⟨dst, lit, liat, lok, words⟩ |
      ⟨dst, list, tail, ciat, cok⟩ |
      ⟨val, cases, d, da, stat, swok⟩ |
      ⟨dsts, args, c, x, k, yes, ys, no, ns, piat, hd, ha, btat, cmpok⟩
    · obtain ⟨blk, resume, row, lowered⟩ := wf.instr_row iat
      exact flight_line at_ ih row lowered sok rk
    · obtain ⟨blk, resume, row, lowered⟩ := wf.instr_row iat
      exact flight_const at_ ih kind typed row lowered sok rk
    · obtain ⟨blk, resume, row, lowered⟩ := wf.instr_row iat
      rw [lowered_reds lowered] at row
      exact flight_reds ok.toHopCore hHalt at_ ih row rok coldOk rk
    · obtain ⟨blk, row, lowered⟩ := wf.term_row tat
      obtain ⟨len, rfl⟩ := lowered_jump hb lowered
      exact flight_jump ok.toHopCore at_ ih row jok nodup len typedEdge rk
    · obtain ⟨blk, row, lowered⟩ := wf.term_row tat
      rw [lowered_return lowered, hv] at row
      exact flight_return ok.toHopCore at_ row rok
    · obtain ⟨blk, row, lowered⟩ := wf.term_row tat
      obtain ⟨cls, hc, rfl⟩ := lowered_raise lowered
      obtain rfl : cls0 = cls := Option.some.inj (hc0.symm.trans hc)
      exact flight_raise ok.toHopCore hHalt hTrace at_ row rok
    · obtain ⟨blk, row, lowered⟩ := wf.term_row tat
      rw [lowered_tail lowered] at row
      exact flight_tail ok.toHopCore hHalt at_ row rok f0 applyFree exportsFree builtin
    · obtain ⟨e, linked⟩ := ok.linked htails
      exact flight_tailDirect ok.toHopCore exportsFree hHalt hEnter at_ hfc'
        (tailSrc_of wf (ok.certWf callee fc' hfc').2 ⟨e, linked⟩ tat hl boxed) rok
    · obtain ⟨blk, resume, row, lowered⟩ := wf.instr_row liat
      exact flight_lit ok.toHopCore at_ lok words row lowered
    · obtain ⟨blk, resume, row, lowered⟩ := wf.instr_row ciat
      exact flight_cons ok.toHopCore at_ cok row lowered
    · obtain ⟨blk, row, lowered⟩ := wf.term_row stat
      exact flight_switch ok.toHopCore at_ swok row lowered
    · obtain ⟨blk, resume, row, lowered⟩ := wf.instr_row piat
      obtain ⟨blk', row', lowered'⟩ := wf.term_row btat
      exact flight_cmp ok.toHopCore at_ hd ha cmpok row lowered row' lowered'

/-- **The entry template finishes**, from the boot state to the first row's boundary. -/
theorem init_flight {tails : Prop}
    (ok : HopOkT tails W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (hHalt : ∀ m, Halts arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m → stop m)
    (hTrace : ∀ se : MachEv.State W, stop se ∨ ∃ st, abi.traceRepr (heapView arch prog se)
      (ctxWord abi se .excTrace) se.proc.excTrace st)
    (hEnter : ∀ (u : MachEv.State W) (fr : Std.U32), prog.frameSize u.func ≠ 0 →
      fr.val = prog.frameSize u.func →
      ∃ m', FrameEnterPost arch (prog.saved arch u.func) fr.val u.m m')
    {s0 : MachEv.State W} {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog runtime s0 fc process args)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ r, HopFlight arch abi prog cert (s0.m.regs arch.spReg) thunkOf unpack exportOf runtime code
      stop r s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] := by
  let tbl := abiTable (W := W) arch thunkOf unpack exportOf
  let t0 : FullMachine.State W := State.initial ⟨fc.modAtom, fc.base⟩ process args
  obtain ⟨ops, moves, hops, entry⟩ := ok.entries s0.func fc hfc
  -- From `PreFrame`: the frame step and the body to the first boundary.
  have body : ∀ u : MachEv.State W, PreFrame arch abi prog runtime s0 u →
      EntryBodyOk arch abi prog s0.func fc ops moves u.m.pc → HopInv abi prog u →
      ∃ b, HopFlight arch abi prog cert (s0.m.regs arch.spReg) thunkOf unpack exportOf runtime
        code stop (5, b) u t0 [] := by
    intro u pre bok hIu
    have hfu : u.func = s0.func := pre.func
    have hfcU : cert.funcs u.func = some fc := by rw [hfu]; exact hfc
    have hopsU : prog.funcs[u.func]? = some ops := by rw [hfu]; exact hops
    have bokU : EntryBodyOk arch abi prog u.func fc ops moves u.m.pc := by rw [hfu]; exact bok
    have fromBoundary : ∀ {m' : MState} {ent : Bool}, EnterStep arch prog ops u m' ent →
        ∃ b, HopFlight arch abi prog cert (s0.m.regs arch.spReg) thunkOf unpack exportOf runtime
          code stop (4, b) { u with m := m', entered := ent } t0 [] := by
      intro m' ent enter
      -- the heap-side invariant past the frame step (`HopInv`)
      have hIe : HopInv abi prog ({ u with m := m', entered := ent } : MachEv.State W) := by
        rcases enter with ⟨-, rfl, rfl⟩ | ⟨hf, rfl, fr, hfr, hfe, post⟩
        · exact hIu
        · have hop : prog.opAt u.func u.m.pc = some (.FrameEnter fr) := opAt_of hopsU hfe
          have room : u.stackLo.toNat + fr.val ≤ (u.m.regs arch.spReg).toNat := by
            rw [hfr]; have := pre.fits; omega
          have top : (u.m.regs arch.spReg).toNat ≤ u.stackTop.toNat := by have := pre.hi; omega
          exact HopInv.step (tbl := tbl) (runtime := runtime)
            (.frameEnter pre.running hop (by rw [hfr]; exact hf) room post)
            (wkAt_enter hop room top) hIu
      obtain ⟨sb, run, rel⟩ := entry_body (tbl := tbl) (runtime := runtime) ok.archOk ok.abiOk ok.hv
        ok.pok ok.fits pre hfcU bokU process args boot.count boot.argsRepr boot.typed boot.ahead
        enter
      obtain ⟨b, h⟩ := boundary_flight ok applyFree exportsFree one hHalt hTrace hEnter (s := sb) (t := t0)
        (bootSp := s0.m.regs arch.spReg) ⟨rel, rfl, safe⟩ (HopInv.run run hIe)
      exact MFlight.ofRun (fun h => (h rfl).elim) run rfl h
    rcases bokU.frame with ⟨h0, -, -⟩ | ⟨hf, ⟨fr, hfr, hfe⟩, -, -⟩
    · obtain ⟨b, h⟩ := fromBoundary (m' := u.m) (ent := u.entered) (.inl ⟨h0, rfl, rfl⟩)
      exact ⟨0, Flight.mono h (rlt_left (by decide))⟩
    · have nz : fr.val ≠ 0 := by rw [hfr]; exact hf
      have hop : prog.opAt u.func u.m.pc = some (.FrameEnter fr) := opAt_of hopsU hfe
      have noExit : u.proc.pendingExit = none := pre.pending
      exact ⟨0, MFlight.atEnter (low := FullSsa.step runtime code)
        (R := HopR arch abi prog cert (s0.m.regs arch.spReg) runtime code) (stop := stop)
        (s := t0) (owed := []) pre.running hop nz noExit (fun h => (h rfl).elim)
        (hEnter u fr hf hfr) (by rw [hfr]; have := pre.fits; omega) (by have := pre.hi; omega)
        (a := 4) (fun m' post =>
          fromBoundary (.inr ⟨hf, rfl, fr, hfr, hfe, post⟩))⟩
  rcases entry with ⟨leaf, bok⟩ | ⟨probe, bok⟩
  · -- The stack check elided.
    have pc0 : s0.m.pc = 0 := init.2.1
    obtain ⟨b, h⟩ := body s0 (preFrame_leaf init.entry init.xplace leaf (by have := ok.archOk.raPush_le; omega)) (by rw [pc0]; exact bok)
      (HopInv.of_init init)
    exact ⟨_, h⟩
  · -- The probe, and `cold_grow` for every grow post-state.
    rcases entry_probe runtime one ok.archOk ok.pok init.entry init.xplace hops probe with
      ⟨m5, run, pc5, pre⟩ | ⟨mg, run, callee, site, post⟩
    · obtain ⟨b, h⟩ := body _ pre (by show EntryBodyOk _ _ _ _ _ _ _ m5.pc; rw [pc5]; exact bok)
        (HopInv.run run (HopInv.of_init init))
      obtain ⟨b', h'⟩ := MFlight.ofRun (fun h => (h rfl).elim) run rfl h
      exact ⟨_, h'⟩
    · have running : ({ s0 with m := mg } : MachEv.State W).outcome = .running := init.2.2.2.1
      have noExit : ({ s0 with m := mg } : MachEv.State W).proc.pendingExit = none :=
        init.2.2.2.2.2.2.2.2.1
      have callAt := MFlight.atCall (archOk := ok.archOk) (low := FullSsa.step runtime code)
        (R := HopR arch abi prog cert (s0.m.regs arch.spReg) runtime code) (stop := stop)
        (s := t0) (owed := []) running callee site (chainHereF_grow callee) trivial noExit
        (fun h => (h rfl).elim)
        (.inr (hHalt _ ⟨running, _, callee, site, rfl⟩)) (a := 5) (fun tr sr sat => by
          have hIr : HopInv abi prog sr := HopInv.step (.rtCall running callee site sat)
            (wkAt_of_callee ok.archOk callee site) (HopInv.run run (HopInv.of_init init))
          obtain ⟨rfl, u, run2, pcU, pre⟩ := post tr sr sat
          obtain ⟨b, h⟩ := body u pre (by rw [pcU]; exact bok) (HopInv.run run2 hIr)
          exact .inr (MFlight.ofRun (fun h => (h rfl).elim) run2 rfl h))
      obtain ⟨b', h'⟩ := MFlight.ofRun (fun h => (h rfl).elim) run rfl callAt
      exact ⟨_, h'⟩

/-! ## Row 21: the hop -/

/-- **The hop's boundary relation**: `HopR` with the heap-side invariant of the boundary
(`HopInv`, lead 12-20 06:25: what `LitWords` reads, carried by the boundary relation and not by
`MachRel`). Every flight from such a boundary completes at one (`MFlight.liftInv`). -/
def HopRI (arch : Arch) (abi : Abi) (prog : Prog) (cert : Cert) (bootSp : BitVec 64)
    (runtime : Runtime W) (code : FullSsa.Program) (s : MachEv.State W)
    (t : FullMachine.State W) : Prop :=
  HopR arch abi prog cert bootSp runtime code s t ∧ HopInv abi prog s

/-- **The hop's template simulation**, for any choice of permitted stops. -/
theorem f0Template {tails : Prop}
    (ok : HopOkT tails W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (bootSp : BitVec 64) (runtime : Runtime W) (one : runtime.ArrivalsOk prog.f0Adm)
    (stop : MachEv.State W → Prop)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    (hHalt : ∀ m, Halts arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m → stop m)
    (hTrace : ∀ se : MachEv.State W, stop se ∨ ∃ st, abi.traceRepr (heapView arch prog se)
      (ctxWord abi se .excTrace) se.proc.excTrace st)
    (hEnter : ∀ (u : MachEv.State W) (fr : Std.U32), prog.frameSize u.func ≠ 0 →
      fr.val = prog.frameSize u.func →
      ∃ m', FrameEnterPost arch (prog.saved arch u.func) fr.val u.m m')
    :
    TemplateSim
      (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
      (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
      (FullSsa.step runtime code) (HopRI arch abi prog cert bootSp runtime code)
      (fun m s owed => ∃ r, MFlight arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
        runtime (FullSsa.step runtime code) (HopRI arch abi prog cert bootSp runtime code) stop
        r m s owed) RLt
      (finRank (midEdge := MachEvStep arch abi prog
          (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
        (midEnds := MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
        (low := FullSsa.step runtime code) (R := HopRI arch abi prog cert bootSp runtime code)
        (stop := stop) (inv := fun u => MachEv.Guard arch abi prog
          (abiTable (W := W) arch thunkOf unpack exportOf) u ∧ WKAt arch abi prog u ∧
          ChainHereF arch prog (abiTable (W := W) arch thunkOf unpack exportOf) u ∧
          PreAt arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) u)) :=
  templateSim_of_flight (fun hr =>
    match boundary_flight ok applyFree exportsFree one hHalt hTrace hEnter hr.1 hr.2 with
    | ⟨b, h⟩ => ⟨(4, b), MFlight.liftInv h hr.2⟩)

/-- The hop, for any choice of permitted stops. -/
noncomputable def f0Sim {tails : Prop}
    (ok : HopOkT tails W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (bootSp : BitVec 64) (runtime : Runtime W) (one : runtime.ArrivalsOk prog.f0Adm)
    (stop : MachEv.State W → Prop)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    (hHalt : ∀ m, Halts arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m → stop m)
    (hTrace : ∀ se : MachEv.State W, stop se ∨ ∃ st, abi.traceRepr (heapView arch prog se)
      (ctxWord abi se .excTrace) se.proc.excTrace st)
    (hEnter : ∀ (u : MachEv.State W) (fr : Std.U32), prog.frameSize u.func ≠ 0 →
      fr.val = prog.frameSize u.func →
      ∃ m', FrameEnterPost arch (prog.saved arch u.func) fr.val u.m m')
    :
    RankedSimulationRel
      (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
      (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
      (stepEdge (resumeStep (FullSsa.step runtime code)))
      (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime code)))) :=
  (f0Template ok bootSp runtime one stop applyFree exportsFree hHalt hTrace hEnter).sim

/-- A nonzero `FrameEnter` of a function's own frame has a post-state (the save slots are
distinct words of the frame). Proved for `Arch.x86` and `Arch.a64` under `Prog.FrameFits`
(`frameEnterTotal_x86`, `frameEnterTotal_a64`, writing the saved registers into their slots). -/
def FrameEnterTotal (arch : Arch) (prog : Prog) : Prop :=
  ∀ (g : Nat) (m : MState), prog.frameSize g ≠ 0 →
    ∃ m', FrameEnterPost arch (prog.saved arch g) (prog.frameSize g) m m'

theorem frameEnterTotal_x86 {prog : Prog} (fits : prog.FrameFits Arch.x86) :
    FrameEnterTotal Arch.x86 prog := by
  intro g m hne
  obtain ⟨h1, h2⟩ := (fits g).resolve_left hne
  exact frameEnter_x86 m (by simpa [Arch.x86] using h1) h2

theorem frameEnterTotal_a64 {prog : Prog} (fits : prog.FrameFits Arch.a64) :
    FrameEnterTotal Arch.a64 prog := by
  intro g m hne
  obtain ⟨h1, h2⟩ := (fits g).resolve_left hne
  exact frameEnter_a64 m (by simpa [Arch.a64] using h1) h2

/-- **F0 row 21, the second backend hop.** For every boot state of a certified program, a ranked
simulation of `MachEv` into the resumed lowered program, related at the boot state and the
initial source state with nothing owed, whose related states satisfy the call-site guard. -/
theorem f0_hopT {tails : Prop}
    (ok : HopOkT tails W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    (enters : FrameEnterTotal arch prog)
    {s0 : MachEv.State W} {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog runtime s0 fc process args)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel
        (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
        (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime code)))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      ∀ {m s owed}, hop.related m s owed →
        MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m := by
  refine ⟨f0Sim ok (s0.m.regs arch.spReg) runtime one (fun _ => True) applyFree exportsFree (fun _ _ => trivial)
    (fun _ => .inl trivial) (fun _ fr hf hfr => by rw [hfr]; exact enters _ _ hf), ?_,
    fun related => (flight_inv related).1⟩
  obtain ⟨r, h⟩ := init_flight ok applyFree exportsFree one (fun _ _ => trivial) (fun _ => .inl trivial)
    (fun _ fr hf hfr => by rw [hfr]; exact enters _ _ hf) init hfc boot safe
  exact ⟨r, MFlight.liftInv h (HopInv.of_init init)⟩

/-- **`f0_hopT` with `WKAt`**: the same hop, whose related states also satisfy `WKAt` (what the next
edge writes may be written when the state is separated; `w` of `MachEv.reach_mem`). -/
theorem f0_hopT_wk {tails : Prop}
    (ok : HopOkT tails W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    (enters : FrameEnterTotal arch prog)
    {s0 : MachEv.State W} {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog runtime s0 fc process args)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel
        (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
        (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime code)))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      ∀ {m s owed}, hop.related m s owed →
        MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m ∧
          WKAt arch abi prog m ∧
          ChainHereF arch prog (abiTable (W := W) arch thunkOf unpack exportOf) m ∧
          PreAt arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m := by
  refine ⟨f0Sim ok (s0.m.regs arch.spReg) runtime one (fun _ => True) applyFree exportsFree (fun _ _ => trivial)
    (fun _ => .inl trivial) (fun _ fr hf hfr => by rw [hfr]; exact enters _ _ hf), ?_,
    fun related => ⟨(flight_inv related).1, (flight_inv related).2.1, (flight_inv related).2.2.1,
      (flight_inv related).2.2.2⟩⟩
  obtain ⟨r, h⟩ := init_flight ok applyFree exportsFree one (fun _ _ => trivial) (fun _ => .inl trivial)
    (fun _ fr hf hfr => by rw [hfr]; exact enters _ _ hf) init hfc boot safe
  exact ⟨r, MFlight.liftInv h (HopInv.of_init init)⟩

/-- `f0_hopT` for `HopOk` (no tail rows). -/
theorem f0_hop (ok : HopOk W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    (enters : FrameEnterTotal arch prog)
    {s0 : MachEv.State W} {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog runtime s0 fc process args)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel
        (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
        (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime code)))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      ∀ {m s owed}, hop.related m s owed →
        MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m :=
  f0_hopT ok.toT applyFree exportsFree enters init hfc boot one safe

/-- **F0 row 21, composed** (`BackendSim.simulates`' shape): with any first hop into `MachEv`
whose guard is the call-site guard, related at the native boot state and `s0`, a ranked
simulation of the native edges into the resumed lowered program related at the entries. -/
theorem f0_simulates {T : Type} {edge : T → Trace → T → Prop} {ends : T → Trace → Final → Prop}
    (ok : HopOk W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    (enters : FrameEnterTotal arch prog)
    (outer : RankedSimulationRel edge ends
      (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
      (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
      (MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)))
    {t₀ : T} {s0 : MachEv.State W} (startOuter : outer.related t₀ s0 [])
    {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog runtime s0 fc process args)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ sim : RankedSimulationRel edge ends (stepEdge (resumeStep (FullSsa.step runtime code)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime code)))),
      sim.related t₀ (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] := by
  obtain ⟨hop, start, guard⟩ := f0_hop ok applyFree exportsFree enters init hfc boot one safe
  exact composeAt outer hop guard startOuter start

/-! ## Row 22: progress -/

/-- The permitted middle terminals: an instance-level fail-stop at a runtime call, or the
stack-reservation exit. The kill by a fetched exit (`MachEv.Killed`) is not among them: every state
the F0 hops relate has no pending exit (`MachRel.noExit`, kept by `RowSat`'s per-row exit clause:
the certified calls end the process inside the call on a fetched exit), so none is killed
(`killed_absent`). -/
def MidStop (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (s : MachEv.State W) :
    Prop :=
  Halts arch abi prog tbl s ∨ ∃ trace, StackExit arch abi prog tbl s trace

/-- The ABI decodes some stack trace from every recorded trace word (`R-RT-Raise`: `raise`
records `exc_trace = NIL` and a fresh raw trace, which decode). -/
def TraceReprTotal (abi : Abi) : Prop :=
  ∀ h w ws, ∃ st, abi.traceRepr h w ws st

/-- **F0 row 22, the second hop's part.** The hop of `f0_hop`, whose related states each take a
step, end, or are at a permitted middle terminal: a dead end (`progress_of_hops`' `deadEnd`)
does not occur. -/
theorem f0_hop_liveT {tails : Prop}
    (ok : HopOkT tails W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    (traces : TraceReprTotal abi)
    (enters : FrameEnterTotal arch prog)
    {s0 : MachEv.State W} {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog runtime s0 fc process args)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel
        (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
        (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime code)))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      (∀ {m s owed}, hop.related m s owed →
        MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m) ∧
      ∀ {m s owed}, hop.related m s owed →
        (¬ ∃ trace m', MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
          runtime m trace m') →
        (¬ ∃ last final, MachEv.Ends arch abi prog
          (abiTable (W := W) arch thunkOf unpack exportOf) m last final) →
        ¬ MidStop arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m →
        ∃ n trace s', Segment (resumeStep (FullSsa.step runtime code)) s n trace s' ∧
          FullSsa.step runtime code s' = .stuck := by
  let stop := MidStop arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
  have hHalt : ∀ m, Halts arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m →
      stop m := fun _ h => .inl h
  have hTrace : ∀ se : MachEv.State W, stop se ∨ ∃ st, abi.traceRepr (heapView arch prog se)
      (ctxWord abi se .excTrace) se.proc.excTrace st := fun _ => .inr (traces _ _ _)
  have hEnter : ∀ (u : MachEv.State W) (fr : Std.U32), prog.frameSize u.func ≠ 0 →
      fr.val = prog.frameSize u.func →
      ∃ m', FrameEnterPost arch (prog.saved arch u.func) fr.val u.m m' :=
    fun u fr hf hfr => by rw [hfr]; exact enters _ _ hf
  refine ⟨f0Sim ok (s0.m.regs arch.spReg) runtime one stop applyFree exportsFree hHalt hTrace hEnter, ?_,
    fun related => (flight_inv related).1, fun related noStep noEnd noStop =>
      TemplateSim.deadEnd
        (f0Template ok (s0.m.regs arch.spReg) runtime one stop applyFree exportsFree hHalt hTrace hEnter)
        stop (fun r nS nE nP => flight_stuckLocal r nS nE nP) related noStep noEnd noStop⟩
  obtain ⟨r, h⟩ := init_flight ok applyFree exportsFree one hHalt hTrace hEnter init hfc boot safe
  exact ⟨r, MFlight.liftInv h (HopInv.of_init init)⟩

/-- **`f0_hop_liveT` with `WKAt` and `ChainHereF`** on the related states. -/
theorem f0_hop_live_wkT {tails : Prop}
    (ok : HopOkT tails W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    (traces : TraceReprTotal abi)
    (enters : FrameEnterTotal arch prog)
    {s0 : MachEv.State W} {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog runtime s0 fc process args)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel
        (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
        (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime code)))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      (∀ {m s owed}, hop.related m s owed →
        MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m ∧
          WKAt arch abi prog m ∧
          ChainHereF arch prog (abiTable (W := W) arch thunkOf unpack exportOf) m ∧
          PreAt arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m) ∧
      (∀ {m s owed}, hop.related m s owed →
        ∃ r, HopFlight arch abi prog cert (s0.m.regs arch.spReg) thunkOf unpack exportOf runtime code
          (MidStop arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)) r m s owed) ∧
      ∀ {m s owed}, hop.related m s owed →
        (¬ ∃ trace m', MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
          runtime m trace m') →
        (¬ ∃ last final, MachEv.Ends arch abi prog
          (abiTable (W := W) arch thunkOf unpack exportOf) m last final) →
        ¬ MidStop arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m →
        ∃ n trace s', Segment (resumeStep (FullSsa.step runtime code)) s n trace s' ∧
          FullSsa.step runtime code s' = .stuck := by
  let stop := MidStop arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
  have hHalt : ∀ m, Halts arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m →
      stop m := fun _ h => .inl h
  have hTrace : ∀ se : MachEv.State W, stop se ∨ ∃ st, abi.traceRepr (heapView arch prog se)
      (ctxWord abi se .excTrace) se.proc.excTrace st := fun _ => .inr (traces _ _ _)
  have hEnter : ∀ (u : MachEv.State W) (fr : Std.U32), prog.frameSize u.func ≠ 0 →
      fr.val = prog.frameSize u.func →
      ∃ m', FrameEnterPost arch (prog.saved arch u.func) fr.val u.m m' :=
    fun u fr hf hfr => by rw [hfr]; exact enters _ _ hf
  refine ⟨f0Sim ok (s0.m.regs arch.spReg) runtime one stop applyFree exportsFree hHalt hTrace hEnter, ?_,
    fun related => ⟨(flight_inv related).1, (flight_inv related).2.1, (flight_inv related).2.2.1,
      (flight_inv related).2.2.2⟩,
    fun related => match related with | ⟨r, h⟩ => ⟨r, Flight.dropInv h⟩,
    fun related noStep noEnd noStop =>
      TemplateSim.deadEnd
        (f0Template ok (s0.m.regs arch.spReg) runtime one stop applyFree exportsFree hHalt hTrace hEnter)
        stop (fun r nS nE nP => flight_stuckLocal r nS nE nP) related noStep noEnd noStop⟩
  obtain ⟨r, h⟩ := init_flight ok applyFree exportsFree one hHalt hTrace hEnter init hfc boot safe
  exact ⟨r, MFlight.liftInv h (HopInv.of_init init)⟩



/-! ## The landing value (K2's `LandingValX86`, through the second hop) -/

/-- A state that ends satisfies `LandingVal` (`Sim/MachEvLanding.lean`): the `returned` end represents its word, the
`uncaught` end records its exception, `nonValueNormal` has class `0`. -/
theorem landingVal_of_ends {tbl : AbiTable W} {s : MachEv.State W} {last : Trace} {final : Final}
    (e : MachEv.Ends arch abi prog tbl s last final) : LandingVal arch abi prog s := by
  intro w out noExit
  cases e with
  | returned hout _ hr =>
    rw [hout] at out
    cases out
    exact ⟨fun _ => ⟨_, hr⟩, fun hn => (FullRepr.not_theNonValue (hn ▸ hr)).elim⟩
  | uncaught hout _ _ hexc =>
    rw [hout] at out
    cases out
    exact ⟨fun hn => (hn rfl).elim, fun _ _ => ⟨_, hexc⟩⟩
  | nonValueNormal hout _ hc =>
    rw [hout] at out
    cases out
    exact ⟨fun hn => (hn rfl).elim, fun _ hne => (hne hc).elim⟩

/-- The permitted middle terminals are running states. -/
theorem midStop_running {tbl : AbiTable W} {s : MachEv.State W}
    (h : MidStop arch abi prog tbl s) : s.outcome = .running := by
  rcases h with ⟨running, _⟩ | ⟨_, running, _⟩ <;> exact running

/-- **Every state in flight of the live hop satisfies `LandingVal`.** A returned state takes no
`MachEv` step and is no middle terminal (both need `running`), so by the flight's `live` clause it
ends, and `landingVal_of_ends` applies. -/
theorem flight_landing {tbl : AbiTable W} {runtime : Runtime W} {S : Type} {low : StepFn S}
    {R : MachEv.State W → S → Prop} {m : MachEv.State W} {s : S} {owed : Trace}
    (related : ∃ r, MFlight arch abi prog tbl runtime low R (MidStop arch abi prog tbl) r m s owed) :
    LandingVal arch abi prog m := by
  intro w out noExit
  obtain ⟨r, h⟩ := related
  rcases h.live' with ⟨_, _, st⟩ | ⟨_, _, en⟩ | sp
  · have := st.running'
    rw [out] at this
    cases this
  · exact landingVal_of_ends en w out noExit
  · have := midStop_running sp
    rw [out] at this
    cases this

/-- `f0_hop_liveT` for `HopOk` (no tail rows). -/
theorem f0_hop_live (ok : HopOk W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    (traces : TraceReprTotal abi)
    (enters : FrameEnterTotal arch prog)
    {s0 : MachEv.State W} {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog runtime s0 fc process args)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel
        (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
        (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime code)))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      (∀ {m s owed}, hop.related m s owed →
        MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m) ∧
      ∀ {m s owed}, hop.related m s owed →
        (¬ ∃ trace m', MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
          runtime m trace m') →
        (¬ ∃ last final, MachEv.Ends arch abi prog
          (abiTable (W := W) arch thunkOf unpack exportOf) m last final) →
        ¬ MidStop arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m →
        ∃ n trace s', Segment (resumeStep (FullSsa.step runtime code)) s n trace s' ∧
          FullSsa.step runtime code s' = .stuck :=
  f0_hop_liveT ok.toT applyFree exportsFree traces enters init hfc boot one safe

/-- A `fault` state (after a `Trap`: `ud2` / `brk #0`) is dead: every `MachEvStep` and every
`Ends` constructor needs `outcome = .running` or `.returned`, and so do `Halts` and `StackExit`
(`progress_of_hops_avoid`'s `badDead`). -/
theorem fault_dead {tbl : AbiTable W} {s : MachEv.State W} (h : s.outcome = .fault) :
    (¬ ∃ tr s', MachEvStep arch abi prog tbl runtime s tr s') ∧
      (¬ ∃ last final, MachEv.Ends arch abi prog tbl s last final) ∧
      ¬ MidStop arch abi prog tbl s := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, _, step⟩
    cases step <;> simp_all
  · rintro ⟨_, _, ends⟩
    cases ends <;> simp_all
  · rintro (⟨running, _⟩ | ⟨_, running, _⟩) <;> simp_all

/-- No `MachEv` path from `m` reaches a `fault` state (lead ruling 12-11 08:56, `ud2` (ii)): the
second hop supplies it for every state it relates (`hop_noBadAhead` with `fault_dead`), so the first
hop's local progress may assume it. -/
abbrev NoFaultAhead (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (runtime : Runtime W)
    (m : MachEv.State W) : Prop :=
  ∀ k tr m', RelSeg (MachEvStep arch abi prog tbl runtime) m k tr m' → m'.outcome ≠ .fault

/-- **F0 row 22, composed** (`BackendSim.progress`' shape, through `progress_of_hops_avoid`): with
any first hop into `MachEv` whose guard is the call-site guard and whose local progress maps the
middle terminals to permitted target terminals, every state the target reaches from the boot
state steps, ends, or is at a permitted terminal, given that the source is safe from its entry.
The first hop's local progress is asked only of middle states with no `fault` ahead
(`NoFaultAhead`): the second hop replays a path to a `fault` state into a stuck source run
(`fault_dead`), which `safe` excludes. -/
theorem f0_progress {T : Type} {edge : T → Trace → T → Prop} {ends : T → Trace → Final → Prop}
    (failStop : T → Prop)
    (ok : HopOk W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    (traces : TraceReprTotal abi)
    (enters : FrameEnterTotal arch prog)
    (outer : RankedSimulationRel edge ends
      (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
      (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
      (MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)))
    (local_ : ∀ {t m owed}, outer.related t m owed →
      MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m →
      NoFaultAhead arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime m →
      ((∃ trace m', MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
          runtime m trace m') ∨
        (∃ last final, MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
          m last final) ∨
        MidStop arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m) →
      (∃ events t', edge t events t') ∨ (∃ last final, ends t last final) ∨ failStop t)
    {t₀ : T} {s0 : MachEv.State W} (startOuter : outer.related t₀ s0 [])
    {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog runtime s0 fc process args)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∀ trace t, EventPath edge t₀ trace t →
      (∃ events t', edge t events t') ∨ (∃ last final, ends t last final) ∨ failStop t := by
  obtain ⟨hop, start, guard, deadEnd⟩ := f0_hop_live ok applyFree exportsFree traces enters init hfc boot one safe
  exact progress_of_hops_avoid failStop
    (MidStop arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
    (fun m => m.outcome = .fault) fault_dead outer hop guard local_ deadEnd startOuter start safe

end BeamcProofs.Sim.F0

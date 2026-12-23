import BeamcProofs.CertCheck.RetVals
import BeamcProofs.CertCheck.XregWrites

/-!
# The arguments at a path's `TailJmpFunc` (CUT-P-ENDS; LV)

Where the machine stands at a `TailJmpFunc` with the source in the function, the source runs silently to its
`TailCallDirect` of the same function, and its arguments are represented by the machine's argument locations, each in
the lane of the callee's parameter type (`tail_vals`; `RetVals.ret_vals` at a `Ret`): a register, or past them a context
x register (`end_xregs`). The callee-saved registers are back at the activation's entry words. `tail_run`: the source's
step enters the callee with these arguments. The consumer is `StepW`'s `.tail` clause (`TailArm`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.TailVals

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutArgLoc (ctxOffXRegs)
open BeamcProofs.CertCheck.RetAt
open BeamcProofs.CertCheck.RetVals
open BeamcProofs.CertCheck.RetWords
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.SegprodSound (WFC xreg_word_writes)
open BeamcProofs.CertCheck.LiveWalk (ovf_of_grows)
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk (Facts InArena)
open BeamcProofs.RouteB.Checker.ExitWords (WordsRepr ExitMatch)
open BeamcProofs.RouteB.Checker.MachInv (FlagState)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.RouteB.Cut.Wexpand (LitsIn)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym (Env EnvTyped denote denoteAll TyIs WfTyped Sigs callArgs TermSound)
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (absArena ResVia Quiet absTermSym ProcKeep)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (Link termExt operand)
open BeamcProofs.Spec FullMachine
open private directCall from BeamcProofs.Opt.Extracted.CoreToFullSsa

/-! ## The words -/

/-- The producer refuses a call with more arguments than the registers and the 16 context x registers hold. -/
theorem argWords_le {p : mach_verify.segprod.Prod} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {n : U32} {sp : I64}
    {vals : alloc.vec.Vec U32} (h : mach_verify.segprod.arg_words p ar n sp = ok (.Ok vals, ar')) :
    n.val ≤ p.ri.args.val.length + 16 := by
  unfold mach_verify.segprod.arg_words at h
  simp only [lift, bind_ok] at h
  obtain ⟨i2, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact absurd (Result.ok_injective h) (by simp)
  rename_i hle
  have h2 := UScalar.add_equiv (alloc.vec.Vec.len p.ri.args) abi.CTX_X_REG_COUNT
  rw [hi] at h2
  have h16 : (abi.CTX_X_REG_COUNT : Usize).val = 16 := by unfold abi.CTX_X_REG_COUNT; rfl
  have h3 : i2.val = p.ri.args.val.length + 16 := by
    have := h2.2.1
    simp only [alloc.vec.Vec.len_val] at this
    have e : p.ri.args.length = p.ri.args.val.length := rfl
    omega
  have h4 : ¬ i2.val < (UScalar.cast .Usize n).val := hle
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)] at h4
  omega

/-- **A resolved word past the registers holds its context x register's word** (`RetWords.locs_reg` for the others). -/
theorem locs_xreg {p : mach_verify.segprod.Prod} {rs : List U8} {sp : I64} {arP : BeamcCore.Opt.ssa_sym.sym.Arena}
    {xs vals : alloc.vec.Vec U32} (runs : ∀ j (hj : j < xs.val.length), LocRun p rs sp arP j xs.val[j])
    {Zn : BeamcProofs.CertCheck.Region.Zones} {ar ar' T : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' stT : certcheck_mach.MState}
    (h : certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref xs) = ok (vals, ar', st'))
    (ne : ∀ j (hj : j < vals.val.length), vals.val[j] ≠ ssa_sym.sym.NONE)
    (later : BeamcProofs.CertCheck.Coh.Step (ar', st') (T, stT)) (wf : WFC T)
    (pre : arP.nodes.val <+: T.nodes.val) (no : arP.overflow = false) (sm : T.nodes.val.length ≤ 4294967295)
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState} {m : BeamcProofs.Sim.MState}
    (hc : Coh Zn (Reads.ofState m) T stT E ρ φ) :
    ∀ j (hj : j < vals.val.length), rs.length ≤ j → j < rs.length + 16 →
      ρ vals.val[j].val = m.mem.readSized (E.ctx + BitVec.ofNat 64 (ctxOffXRegs + 8 * (j - rs.length))) 8 := by
  have ev : ∀ v : alloc.vec.Vec U32, (alloc.vec.Vec.deref v).val = v.val := fun v => by simp [alloc.vec.Vec.deref]
  obtain ⟨hl, hg⟩ := SameArgs.resolveAll_good (Reads.ofState m) h
  rw [ev] at hl
  intro j hj hge h16
  have hx : j < xs.val.length := hl ▸ hj
  rcases runs j hx with ⟨hr, -⟩ | ⟨-, i, a, b, hi, hreg, g⟩
  · omega
  have wr := xreg_word_writes (by omega) hreg E ρ T ⟨wf, sm, hc.pv⟩ (g.1.trans pre) (ovf_of_grows g no) m
  have gd := good_mono (Reads.ofState m) _ _ _ _ _ _ later (hg j hj (by rw [ev]; exact hx) (ne j hj))
  simp only [ev] at gd
  rw [BeamcProofs.CertCheck.Rebuild.good_word gd wr.tree wr.not_flags hc, ← hi]
  exact wr.eval hc.pv

section Walk
variable {World : Type} {X : CutCtx World} {pin : EntryPin} {y : BeamcProofs.RouteB.Checker.Walk.WState}
  {arE : BeamcCore.Opt.ssa_sym.sym.Arena} {stE : certcheck_mach.MState}

/-- **The words of an end's context x registers hold what the machine's memory has there** (`RetAt.end_regs` for the
registers). -/
theorem end_xregs (R : Reads) {p : mach_verify.segprod.Prod} {rs : List U8} {sp : I64}
    {arP arW : BeamcCore.Opt.ssa_sym.sym.Arena} {xs vals : alloc.vec.Vec U32}
    (runs : ∀ j (hj : j < xs.val.length), LocRun p rs sp arP j xs.val[j]) (gr : Grows arP arW)
    (hr : certcheck_mach.resolve_all y.1 y.2.1 (alloc.vec.Vec.deref xs) = ok (vals, arE, stE))
    (ne : ∀ j (hj : j < vals.val.length), vals.val[j] ≠ ssa_sym.sym.NONE) (ia : InArena (y.1, y.2.1))
    (no : arW.overflow = false) (pre : arW.nodes.val <+: arE.nodes.val)
    {hreg : U32} {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {st4 : certcheck_mach.MState}
    {psS0 : certcheck_mach.path_check.P} (er : EndRead hreg arE stE arS0 st4 psS0) (fa0 : Facts arS0)
    {m : BeamcProofs.Sim.MState} {ρ : Nat → BitVec 64} (ec : EndCoh (AtEntry pin) (Reads.ofState m) arS0 st4 ρ) :
    ∀ j (hj : j < vals.val.length), rs.length ≤ j → j < rs.length + 16 →
      ρ vals.val[j].val = m.mem.readSized (pin.ctx + BitVec.ofNat 64 (ctxOffXRegs + 8 * (j - rs.length))) 8 := by
  obtain ⟨Zn, E0, ρ0, φ0, ⟨hE1, -⟩, coh, old⟩ := ec
  have ss := er.step.1
  have faE : Facts arE := BeamcProofs.CertCheck.Walk.facts_back ss fa0
  have hw := locs_xreg runs hr ne ss fa0.1 ((gr.1.trans pre).trans ss.1.1) (ovf_of_grows gr no) fa0.2.2.2.1 coh
  intro j hj hge h16
  rw [old _ (lt_of_lt_of_le (resolveAll_lt R hr ia faE.2.2.1 faE.1 j hj (ne j hj)) ss.1.1.length_le), hw j hj hge h16,
    hE1]

end Walk

/-! ## The source's step -/

section Source
variable {World : Type} {runtime : Runtime World} {code : FullSsa.Program}

/-- **At a direct tail call's end the source's row is a tail call** of the values the walk's exit nodes denote. -/
theorem src_tail {X : CutCtx World} {arT : BeamcCore.Opt.ssa_sym.sym.Arena} {Es : Env} {σ1 : State World}
    {t : FullSsa.Term} (hstep : FullSsa.step X.runtime X.code σ1 = FullSsa.execTerm X.runtime X.code σ1 t)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1) {c : U32} {ss : alloc.vec.Vec U32}
    (sound : TermSound X.runtime X.code σ1 X.f X.base X.entry (absArena arT) Es (absTermSym (.TailCall c ss)) t) :
    ∃ args vals, callArgs t = some (args, .tail) ∧ args.mapM (FullSsa.Operand.read σ1.frame.regs) = some vals ∧
      List.Forall₂ (fun s v => denote (absArena arT) Es s = some v) (ss.val.map (·.val)) vals := by
  have ns := BeamcProofs.SsaSym.Ext.safeFrom_now safe
  unfold TermSound at sound
  simp only [absTermSym] at sound
  obtain ⟨args, hc, hr⟩ := sound
  cases hd : denoteAll (absArena arT) Es (ss.val.map (·.val)) with
  | none =>
    refine absurd ?_ ns
    rw [hstep]
    rw [hd] at hr
    cases t <;> simp only [callArgs, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hc <;>
      (obtain ⟨rfl, rfl⟩ := hc; simp only [FullSsa.execTerm, hr])
  | some vals => exact ⟨args, vals, hc, hr.trans hd, forall₂_denoteAll hd⟩

/-- **A lowered direct tail call**: the callee the link gives, entered by its pc, or by its exported name. -/
theorem tail_lower {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat} {entry : List BeamcCore.Opt.ssa.ValId}
    {link : Link} {c : BeamcCore.Opt.ssa.FuncId} {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : FullSsa.Term}
    (h : termExt f base entry (.TailCallDirect c us) link = some t) :
    ∃ cf pc, link.callee c = some (cf, pc) ∧
      ((cf.mod_atom.val = f.mod_atom.val ∧ (t = .callDirect pc (us.val.map (operand entry)) .tail ∨
          ∃ reps, t = .callWorker pc reps (us.val.map (operand entry)) .tail)) ∨
        link.exportId cf.mod_atom.val cf.fun_atom.val us.val.length = some c ∧
          t = .callImport cf.mod_atom.val cf.fun_atom.val (us.val.map (operand entry)) .tail) := by
  simp only [termExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.term] at h
  cases hlc : link.callee c with
  | none => simp [hlc] at h
  | some q =>
    obtain ⟨cf, pc⟩ := q
    simp only [hlc, directCall, Bind.bind, Option.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨cf, pc, rfl, ?_⟩
    split at h
    · cases h
    cases hconv : cf.conv with
    | Boxed =>
      simp only [hconv] at h
      split at h
      · rename_i hm
        cases h
        exact .inl ⟨hm, .inl rfl⟩
      · split at h
        · rename_i he
          cases h
          exact .inr ⟨he, rfl⟩
        · cases h
    | UnboxedWorker =>
      simp only [hconv] at h
      split at h
      · cases h
      · rename_i hm
        split at h
        · cases h
        · cases h
          exact .inl ⟨not_not.mp hm, .inr ⟨_, rfl⟩⟩

theorem mapM_length {α β : Type} {g : α → Option β} : ∀ {l : List α} {vs : List β}, l.mapM g = some vs →
    vs.length = l.length
  | [], _, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: l, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, -, vs, hvs, rfl⟩ := h
    simp [mapM_length hvs]

theorem charge_erase (s : State World) (n : Nat) :
    BeamcProofs.Opt.FullPassSound.eraseInternalEvents (s.charge runtime n).1 = [] := by
  simp only [State.charge, Spec.charge]
  split <;> rfl

/-- The state at the callee's entry: its frame, the caller's own callers, one reduction charged. -/
def entered (runtime : Runtime World) (s : State World) (m pc : Nat) (vs : List FullVal) : State World :=
  ⟨⟨⟨m, pc⟩, fun n => vs[n]?, [], none⟩, s.stack, (s.charge runtime 1).2.process⟩

/-- **The source's step at a direct tail call enters the callee.** `export_`: a name the link exports is a function's
entry in the source's export table and is no `erlang:apply` (the program's; `Top.ImportResolvesExportReal`). -/
theorem tail_run {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat} {entry : List BeamcCore.Opt.ssa.ValId}
    {link : Link} {c : BeamcCore.Opt.ssa.FuncId} {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : FullSsa.Term}
    (low : termExt f base entry (.TailCallDirect c us) link = some t) {s : State World}
    (md : s.currentModule = f.mod_atom.val)
    (export_ : ∀ m n a id cf pc, link.exportId m n a = some id → link.callee id = some (cf, pc) →
      code.exports m n a = .function pc ∧ runtime.isApply m n a = false)
    {args : List FullSsa.Operand} {vs : List FullVal} (hc : callArgs t = some (args, .tail))
    (hr : args.mapM (FullSsa.Operand.read s.frame.regs) = some vs)
    (ns : FullSsa.execTerm runtime code s t ≠ .stuck) :
    ∃ cf pc, link.callee c = some (cf, pc) ∧
      FullSsa.execTerm runtime code s t =
        .next (s.charge runtime 1).1 (entered runtime s cf.mod_atom.val pc vs) := by
  obtain ⟨cf, pc, hl, h⟩ := tail_lower low
  refine ⟨cf, pc, hl, ?_⟩
  have loc : callLocal runtime s pc vs .tail =
      .next (s.charge runtime 1).1 (entered runtime s s.currentModule pc vs) := by
    simp only [callLocal, enterCall, TracedStep.prepend, List.append_nil]
    rfl
  rcases h with ⟨hm, rfl | ⟨reps, rfl⟩⟩ | ⟨he, rfl⟩ <;> simp only [callArgs, Option.some.injEq, Prod.mk.injEq,
    and_true] at hc <;> subst hc
  · simp only [FullSsa.execTerm, hr]
    rw [loc, md, hm]
  · simp only [FullSsa.execTerm, hr] at ns ⊢
    split at ns
    · rename_i ha
      rw [if_pos ha, loc, md, hm]
    · exact absurd rfl ns
  · have hlen : vs.length = us.val.length := by
      rw [mapM_length hr, List.length_map]
    obtain ⟨h1, h2⟩ := export_ _ _ _ _ _ _ he hl
    rw [← hlen] at h1 h2
    simp only [FullSsa.execTerm, hr, callExt]
    rw [invokeExport_of_not_apply _ _ _ _ _ h2]
    simp only [invokeResolved, h1, enterCall, TracedStep.prepend, List.append_nil]
    rfl

end Source

/-! ## At the jump -/

variable {World : Type} {X : CutCtx World} {c : Nat} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
  {lits : certcheck_word.Lits}
  {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {stp : U32}
  {e : opt_verify.seg.SegEnd}

/-- The word of argument `j` at the machine: its register, or past them its context x register. -/
def argAt (rs : List U8) (pin : EntryPin) (m : BeamcProofs.Sim.MState) (j : Nat) : BitVec 64 :=
  if h : j < rs.length then m.regs rs[j].val
  else m.mem.readSized (pin.ctx + BitVec.ofNat 64 (ctxOffXRegs + 8 * (j - rs.length))) 8

/-- **At the machine's `TailJmpFunc` the source is at the tail call of the same function, whose argument locations
represent its arguments.** The premises are `RetVals.ret_vals`'s, without the return register's. -/
theorem tail_vals (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (nl : ¬ LeftAt X c pi ci ar0 w0 psT.bars.val.length) (fa : Facts y.1) (hy : y.2.2.2.2 = true)
    (lk : X.LinkOk) (lf : X.LitFacts)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (lin : ∀ a, EndFacts X.f X.linked a → LitsIn X.linked a)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (hret : X.arch.heapReg ≠ X.arch.retReg) (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (I : Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci))
    (en : EndsInv (W.C ci) X.segs.val[ci.val].steps.val X.segs.val[ci.val].ends.val)
    (no : W.arF.overflow = false) (pre : W.arF.nodes.val <+: y.1.nodes.val) (hT : TgtPc X W pin ci σt y)
    {cl : Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some cl) {func : U32}
    (hop : cl.op = .TailJmpFunc func) {sigs : Sigs} (wf : WfTyped sigs X.f)
    (csrs : ∀ r ∈ X.arch.csrs, r ∈ ([3, 5, 12] : List Nat) ∧ r ≠ X.arch.retReg) :
    ∃ (σ1 : State World) (tr : BeamcProofs.Spec.Trace) (t : FullSsa.Term) (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
      (args : List FullSsa.Operand) (vs : List FullVal) (ps : List BeamcCore.Opt.ssa.ValType),
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr = [] ∧ ProcKeep σs σ1 ∧ σ1.currentModule = X.m ∧
      FullSsa.step X.runtime X.code σ1 = FullSsa.execTerm X.runtime X.code σ1 t ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1 ∧
      termExt X.f X.base X.entry (.TailCallDirect func us) X.link = some t ∧ callArgs t = some (args, .tail) ∧
      args.mapM (FullSsa.Operand.read σ1.frame.regs) = some vs ∧
      sigs.params func = some ps ∧ sigs.rets func = some X.f.ret_types.val ∧ vs.length = ps.length ∧
      vs.length ≤ cl.pB.ri.args.val.length + 16 ∧
      (∀ j (h1 : j < ps.length) (h3 : j < vs.length),
        BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) ps[j]
          (argAt cl.pB.ri.args.val pin σt.m j) vs[j]) ∧
      ∀ r ∈ X.arch.csrs, σt.m.regs r = entryCsr r := by
  obtain ⟨np, nr, xs, vals, imm, -, rfl, hrw, gr, hres, nn⟩ := tail_end_at hsg I en hc hop hy hi
  obtain ⟨hpx, arS0, psS0, wS0, ts, arE, psE, wE, arF, wF, hs, hwalk, hex, fF, hcsr⟩ :=
    walk_exit hA ht hpc hsg hi (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  obtain ⟨npin, Es, arT, σ1, tr, t, st4, E, ρ, envT, run, er1, pk, hstep, safe, frT, finE, preF, sound, ety, er, ev, ec,
    hm⟩ := path_exit R gcG hA ht hpc hsg hi hb nl fa lk lf stat hs hpx hwalk hex fF (lin _ fF) hreg hret al8
  obtain ⟨hseen, hctx, hsp⟩ := endOp_at hT hc (.inr ⟨_, hop⟩)
  rw [hseen] at ec
  cases hm with
  | @tail _ ss _ _ wr =>
    obtain ⟨args, svals, hca, hread, den⟩ := src_tail hstep safe sound
    obtain ⟨b, sb, hsb, ⟨md, low⟩, hety⟩ := ety
    obtain ⟨us, hterm, ty⟩ : ∃ us, sb.term = .TailCallDirect func us ∧
        NodesTyped X.f Es (absArena arT) us.val (ss.val.map (·.val)) := by
      rcases hety with ⟨_, _, _, h, -⟩ | ⟨_, us, _, h1, h, ty⟩ | ⟨-, h⟩
      · cases h
      · cases h; exact ⟨us, h1, ty⟩
      · cases h
    rw [hterm] at low
    obtain ⟨⟨ps, hps, tys⟩, hrets⟩ : (∃ ps, sigs.params func = some ps ∧ List.Forall₂ (TyIs X.f) us.val ps) ∧
        sigs.rets func = some X.f.ret_types.val := by
      have h := (wf.2 b sb hsb).2
      rw [hterm] at h
      exact h
    have leT : absArena arT <+: absArena arF := (frT.2 finE.1 (by have := finE.2.1; omega)).trans preF
    obtain ⟨l1, l2, key⟩ := repr_typed ty tys den leT wr
    have g0 : Fr arS0 arF := (PathGrows.gt_src_walk _ hwalk).trans (PathGrows.gt_exit_ok _ hex)
    have fa0 : Facts arS0 := (PathGrows.endFacts_down g0 fF).1
    have bdF : (absArena arF).length < BeamcProofs.SsaSym.NONE := by
      simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
      have := fF.2.1; omega
    obtain ⟨hlx, runs⟩ := argWords_runs hrw
    have hle := argWords_le hrw
    have ia : InArena (y.1, y.2.1) :=
      (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R gcG ht (.inl hy) fa).1
    obtain ⟨-, -, -, -, preY, -⟩ := src_end_st R gcG ht hs hpc hsg hi
    obtain ⟨hlv, regs⟩ := end_regs R runs gr hres nn ia no (pre.trans preY) er fa0 ec hctx hsp
    have xregs := end_xregs R runs gr hres nn ia no (pre.trans preY) er fa0 ec
    refine ⟨σ1, tr, t, us, args, svals, ps, run, er1, pk, md, hstep, safe, low, hca, hread, hps, hrets, l2, by omega,
      fun j h1 h3 => ?_, fun r hr => ?_⟩
    · have h2 : j < vals.val.length := by omega
      have k := key j h1 h2 h3
      unfold argAt
      split
      · rename_i hr
        rwa [regs j h2 hr] at k
      · rwa [xregs j h2 (by omega) (by omega)] at k
    · obtain ⟨hr3, hne⟩ := csrs r hr
      rw [← seen_reg (W := W) (ci := ci) (y := y) (σ := σt) hne]
      exact CsrWords.exit_csrs R gcG ht hpc hsg hi hcsr (.inr ⟨_, _, rfl⟩) er fa0
        (BeamcProofs.SsaSym.Ext.ext_prefix (g0.2 fF.1.2.2.1 bdF)) ev hr3

end BeamcProofs.CertCheck.TailVals

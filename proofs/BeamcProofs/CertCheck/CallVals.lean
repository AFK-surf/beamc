import BeamcProofs.CertCheck.TailVals
import BeamcProofs.CertCheck.BarVal
import BeamcProofs.CertCheck.BarrierStop
import BeamcProofs.CertCheck.SrcBarRow
import BeamcProofs.CertCheck.RaisedEntry
import BeamcProofs.RouteB.Checker.RetSiteOf
import BeamcProofs.CertCheck.SrcOff

/-!
# The arguments at a call of a compiled function (CUT-P-CALLEE; LV)

Where the machine stands at a `CallFunc` of a compiled function with the source in the function, the source runs
silently to its `CallDirect` row of the same function, and its arguments are represented by the machine's argument
locations, each in the lane of the callee's parameter type (`call_vals`; `TailVals.tail_vals` at a `TailJmpFunc`).

* `call_words`: the target walk stops there at the barrier of that callee, its arguments the words the producer read;
* `callOp_at`: the machine is read as it is, its stack pointer at the call's offset;
* `key_callDirect` / `step_callDirect`: the source's row is a `CallDirect` without a handler edge, and its step;
* `args_of_runs`: rule 6's words are the operands' values, each in its operand's lane; `words_of_runs`: what they are at
  a row that may read a raw stack trace (`ReRaise`).

The consumer is `StepW`'s `.call` clause (`CallArm`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CallVals

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.RetWords
open BeamcProofs.CertCheck.TailVals
open BeamcProofs.CertCheck.SegprodTrace hiding Grows
open BeamcProofs.CertCheck.AddSound (Grows)
open BeamcProofs.CertCheck.LiveWalk (grows_trans)
open BeamcProofs.CertCheck.Walk (Facts InArena)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.Checker.RetSiteOf (packed_ok hands_barrier)
open BeamcProofs.RouteB.Checker.Rule6Args (ArgRun MovedIsSound fr_down gt_arg_ok arg_ok_regis arg_ok_sound imm_eq_of_ne_false)
open BeamcProofs.RouteB.Cut.Word (WexpandSound)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim (FullRepr LaneRepr)
open BeamcProofs.SsaSym (Env EnvTyped TypedOps denote laneOf valType valTypeCode TyIs WfTyped Sigs valLane)
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (AtBarrier absArena ResVia Quiet ProcKeep EnvDenote DefDominates NoCaughtEdge RowsAt Log
  envDenote_prefix ext_prefix)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (Link operand slot blockPc)
open BeamcProofs.Spec FullMachine FullSsa
open private directCall from BeamcProofs.Opt.Extracted.CoreToFullSsa

/-! ## The target's stop -/

theorem packed_ne {func : U32} (direct : func.val < 4294967040) :
    mach_verify.segprod.THUNK_APPLY_MFA_PACKED ≠ ok func := by
  intro h
  have v := BeamcProofs.RouteB.E2.u32_max_sub
    (by unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED at h; exact h)
  have h3 : (3#u32 : U32).val = 3 := rfl
  omega

section Target
variable {World : Type} {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Usize}
  {σt : BeamcProofs.Sim.MachEv.State World} {y : BeamcProofs.RouteB.Checker.Walk.WState}
  {cl : Call W.mf W.sigs W.atoms} {func n : U32}

/-- **At a `CallFunc` other than the packed resolver's the machine is read as it is**, its stack pointer at the call's
offset (`RetAt.endOp_at` at an op that ends the activation). -/
theorem funcOp_at (hpc : TgtPc X W pin ci σt y) (hc : W.C ci y.2.2.1.step.val = some cl)
    (hop : cl.op = .CallFunc func n) (np : mach_verify.segprod.THUNK_APPLY_MFA_PACKED ≠ ok func) :
    seen X W ci σt y = σt ∧ σt.m.regs cl.pB.ri.ctx.val = pin.ctx ∧
      σt.m.regs cl.pB.ri.sp.val = pin.sp + cl.sp.bv := by
  have nt : ¬ TailRes W cl := by
    rintro ⟨-, h, -⟩
    rw [hop] at h
    exact np h.callFunc
  obtain ⟨-, -, c1, d, -, -, hc1, pos, hctx, hsp, -⟩ := hpc
  rw [hc] at hc1
  cases hc1
  have hd : cl.sp = d := by
    rcases pos with ⟨h, -⟩ | h | h
    · exact BeamcProofs.CertCheck.OpenTgt.absorb_offset h
    · exact absurd h.1 nt
    · exact h.2.1.symm
  subst hd
  refine ⟨if_neg ?_, hctx, hsp⟩
  rintro ⟨c2, hc2, h, -⟩
  rw [hc] at hc2
  cases hc2
  exact nt h

/-- `funcOp_at` at a call of a compiled function. -/
theorem callOp_at (hpc : TgtPc X W pin ci σt y) (hc : W.C ci y.2.2.1.step.val = some cl)
    (hop : cl.op = .CallFunc func n) (direct : func.val < 4294967040) :
    seen X W ci σt y = σt ∧ σt.m.regs cl.pB.ri.ctx.val = pin.ctx ∧
      σt.m.regs cl.pB.ri.sp.val = pin.sp + cl.sp.bv :=
  funcOp_at hpc hc hop (packed_ne direct)

/-- **At a call of a compiled function the walk stops at that callee's barrier**, whose arguments are the producer's
`arg_words`, one per parameter of the callee, resolved at the walk's state. -/
theorem call_words {arms : Slice U32} {s : opt_verify.seg.Segment}
    (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (hc : W.C ci y.2.2.1.step.val = some cl) (hop : cl.op = .CallFunc func n) (direct : func.val < 4294967040)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s arms y (ar, st, cur, .Barrier step op imm args, false)) :
    ∃ (np nr : U32) (xs : alloc.vec.Vec U32) (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena) (own : Bool),
      op = mach_verify.segprod.B_CALL_DIRECT ∧
      mach_verify.segprod.own_check cl.pB W.mf cl.pos = ok own ∧
      imm.val = [UScalar.cast .U64 func] ++ (if own then [1#u64] else []) ∧
      mach_verify.segprod.arg_words cl.pB cl.arB np cl.sp = ok (.Ok xs, ar1) ∧ Grows ar1 W.arF ∧
      certcheck_mach.resolve_all y.1 y.2.1 (alloc.vec.Vec.deref xs) = ok (args, ar, st) ∧
      ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ary, sty, cury, evy, ry⟩ := y
  simp only at hc hy ⊢
  subst hy
  unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
  obtain ⟨-, -, a, ha, -⟩ := BeamcProofs.CertCheck.CutEndLabel.body_barrier hi rfl
  obtain ⟨hp, op0, imm0, xs, roots, ws, hr⟩ := hands_barrier hc ne (.inr ⟨func, n, hop, packed_ne direct⟩)
  have e := cl.eq
  rw [hop, hr] at e
  obtain ⟨-, -, np, nr, -, args0, ar1, haw, _, -, ws0, ar2, roots0, imm1, hcc, hcr, ⟨own, hown, hdimm⟩, ho⟩ :=
    BeamcProofs.RouteB.E2.one_op_callFunc direct e
  simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
  obtain ⟨c1, hc1, o, -⟩ := I.get _ a ha
  rw [hc] at hc1
  cases hc1
  have g1 : Grows ar1 cl.arA := grows_trans (call_clobbers_grows hcc) (call_roots_grows hcr)
  cases o with
  | inCall lo hb _ _ =>
    have := (List.getElem?_eq_some_iff.mp hb).1
    rw [hp] at this
    exact absurd lo (by omega)
  | stepped hr' _ same pre =>
    rw [hr] at hr'
    cases hr'
    have hk : a.kind = .Barrier mach_verify.segprod.B_CALL_DIRECT imm0 xs roots := by
      have h := same.1
      generalize a.kind = k at h ⊢
      cases k <;> simp_all [skel, fresh]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := SameArgs.stop_args hi ha hk
    exact ⟨np, nr, xs, ar1, own, h1, hown, h2.trans (BeamcProofs.RouteB.E2.direct_imm_val hdimm),
      haw, grows_trans g1 pre, h3, h4⟩

end Target

/-! ## The source's row -/

/-- An accepted pair is of the barrier's operation and immediates (`Rule6Args.pair_barrier_args`, without what it asks
of the operands). -/
theorem pair_barrier_op {f : BeamcCore.Opt.ssa.SsaFunction} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : certcheck_mach.path_check.P}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {work work' : Std.U64} {res : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key work = ok (some res, ar', ps', work')) :
    ∃ bar, ps.bars.val[ps.next_bar.val]? = some bar ∧ bar.op = key.1 ∧ bar.imm.val = key.2.1.val := by
  obtain ⟨kop, kimm, kvs⟩ := key
  unfold certcheck_mach.path_check.pair_barrier at h
  simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  obtain ⟨⟨ts, ss⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨bar, hbarIdx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨blt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbarIdx
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  rename_i opEq
  obtain ⟨bimm, himm, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  rename_i immNe
  exact ⟨_, List.getElem?_eq_getElem blt, UScalar.eq_of_val_eq (by simpa using opEq), imm_eq_of_ne_false himm immNe⟩

/-- The other barriers' codes are not a direct call's. -/
theorem key_ne : certcheck_mach.path_check.B_CALL_BIF ≠ 1#u32 ∧
    certcheck_mach.path_check.B_CALL_APPLY ≠ 1#u32 ∧
    certcheck_mach.path_check.B_SEND ≠ 1#u32 ∧
    certcheck_mach.path_check.B_CALL_FUN ≠ 1#u32 ∧
    certcheck_mach.path_check.B_MAKE_FUN ≠ 1#u32 ∧
    certcheck_mach.path_check.B_PRIM ≠ 1#u32 ∧
    certcheck_mach.path_check.B_ADD ≠ 1#u32 ∧
    certcheck_mach.path_check.B_SUB ≠ 1#u32 := by
  unfold certcheck_mach.path_check.B_CALL_BIF certcheck_mach.path_check.B_CALL_APPLY certcheck_mach.path_check.B_SEND
    certcheck_mach.path_check.B_CALL_FUN certcheck_mach.path_check.B_MAKE_FUN certcheck_mach.path_check.B_PRIM
    certcheck_mach.path_check.B_ADD certcheck_mach.path_check.B_SUB
  decide

set_option maxHeartbeats 1000000 in
/-- **The row whose key is `B_CALL_DIRECT` is a `CallDirect`** of the function the immediate names, on the key's
operands, carrying the `own` exception-edge flag (U1-EXC-KEY). -/
theorem key_callDirect {ins : BeamcCore.Opt.ssa.SsaInstr}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.barrier_key ins = ok (some key))
    (hop : key.1 = mach_verify.segprod.B_CALL_DIRECT) :
    ∃ ds f us fail own, ins = .CallDirect ds f us fail ∧
      key.2.1.val = [UScalar.cast .U64 f] ++ (if own then [1#u64] else []) ∧ key.2.2 = us ∧
      (fail = none → own = false) ∧
      (∀ t : BeamcCore.Opt.ssa.BlockId, fail = some t → own = ((t : U32) != ssa_sym.sym.NONE)) := by
  unfold certcheck_mach.path_check.barrier_key at h
  unfold mach_verify.segprod.B_CALL_DIRECT at hop
  cases ins
  case CallDirect ds f us fail =>
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨imm, himm, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [BeamcProofs.SsaSym.Ext.clone_valid] at hv
    obtain rfl := Result.ok_injective hv
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    refine ⟨ds, f, us, fail, (i != ssa_sym.sym.NONE), rfl, BeamcProofs.RouteB.E2.direct_imm_val himm, rfl, ?_, ?_⟩
    · intro hf
      subst hf
      obtain rfl : ssa_sym.sym.NONE = i := Result.ok_injective hi
      simp
    · intro t hf
      subst hf
      obtain rfl : t = i := Result.ok_injective hi
      rfl
  all_goals exfalso
  all_goals try exact absurd (Result.ok_injective h) (by simp)
  case Prim ds op args o =>
    dsimp only at h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    swap
    · exact absurd (Result.ok_injective h) (by simp)
    obtain ⟨o1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases o1 with
    | none => exact absurd (Result.ok_injective h) (by simp)
    | some imm =>
      obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Option.some.inj (Result.ok_injective h)
      subst e
      exact absurd hop key_ne.2.2.2.2.2.1
  case CallApply =>
    dsimp only at h
    iterate 4 (obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h)
    split at h
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Option.some.inj (Result.ok_injective h)
      subst e
      exact absurd hop key_ne.2.1
    · have e := Option.some.inj (Result.ok_injective h)
      subst e
      exact absurd hop key_ne.2.1
  all_goals
    iterate 6 (try (rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h))
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    first
      | exact absurd hop key_ne.1
      | exact absurd hop key_ne.2.1
      | exact absurd hop key_ne.2.2.1
      | exact absurd hop key_ne.2.2.2.1
      | exact absurd hop key_ne.2.2.2.2.2.2.1
      | exact absurd hop key_ne.2.2.2.2.2.2.2
      | exact absurd hop key_ne.2.2.2.2.1
      | exact absurd hop (by simp [certcheck_mach.path_check.B_MUL])

section Source
variable {World : Type} {X : CutCtx World} {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}

/-- **The source's step at a `CallDirect` row without a handler edge**: the row has no failure edge at all (its
lowering takes none), and is the direct call the link gives. -/
theorem step_callDirect {σ : State World} (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k) {ds us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {f : U32}
    {fail : Option BeamcCore.Opt.ssa.BlockId} (hk : sb.instrs.val[k]? = some (.CallDirect ds f us fail))
    (nc : NoCaughtEdge X.f X.base (.CallDirect ds f us fail)) :
    fail = none ∧ ∃ t, directCall X.f.mod_atom.val X.entry X.link f us.val
        (.keepMany (ds.val.map (slot X.entry))) = some t ∧
      FullSsa.step X.runtime X.code σ = execTerm X.runtime X.code σ t := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  have hf : fail = none := by
    cases fail with
    | none => rfl
    | some e =>
      exfalso
      have nc' : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base e = none := nc
      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge, nc',
        BeamcProofs.Opt.Extracted.CoreToFullSsa.bifFailure] at lowered
  subst hf
  obtain ⟨-, t, rfl, hd⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.instr_callDirect
    (BeamcProofs.SsaSym.Ext.instr_of_instrExt nc rfl rfl lowered)
  refine ⟨rfl, t, hd, ?_⟩
  rw [BeamcProofs.SsaSym.Ext.step_at (by rw [md, pc]; exact hcode k _ hrw)]
  rfl

variable {runtime : Runtime World} {code : FullSsa.Program}

/-- **A lowered direct call**: the callee the link gives, entered by its pc, or by its exported name; it takes as many
arguments as the row passes, and returns as many results as the row writes. -/
theorem call_lower {caller : Nat} {entry : List BeamcCore.Opt.ssa.ValId} {link : Link} {c : BeamcCore.Opt.ssa.FuncId}
    {us : List BeamcCore.Opt.ssa.ValId} {dsts : List Nat} {t : FullSsa.Term}
    (h : directCall caller entry link c us (.keepMany dsts) = some t) :
    ∃ cf pc, link.callee c = some (cf, pc) ∧ cf.param_types.val.length = us.length ∧
      cf.ret_types.val.length = dsts.length ∧
      ((cf.mod_atom.val = caller ∧ (t = .callDirect pc (us.map (operand entry)) (.keepMany dsts) ∨
          ∃ reps, t = .callWorker pc reps (us.map (operand entry)) (.keepMany dsts))) ∨
        link.exportId cf.mod_atom.val cf.fun_atom.val us.length = some c ∧
          t = .callImport cf.mod_atom.val cf.fun_atom.val (us.map (operand entry)) (.keepMany dsts)) := by
  cases hlc : link.callee c with
  | none => simp [directCall, hlc] at h
  | some q =>
    obtain ⟨cf, pc⟩ := q
    simp only [directCall, hlc, Bind.bind, Option.bind] at h
    refine ⟨cf, pc, rfl, ?_⟩
    split at h
    · cases h
    rename_i hp
    split at h
    · cases h
    rename_i hr
    refine ⟨not_not.mp hp, by simpa using hr, ?_⟩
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

/-- The continuation a direct call pushes: the caller at the next row, its results in the slots `dsts`. -/
def callCont (s : State World) (dsts : List Nat) : Continuation := ⟨s.advance.frame, 0, some dsts, none⟩

/-- **The source's step at a direct call enters the callee**, its caller pushed. `export_` as in `TailVals.tail_run`. -/
theorem call_run {caller : Nat} {entry : List BeamcCore.Opt.ssa.ValId} {link : Link} {c : BeamcCore.Opt.ssa.FuncId}
    {us : List BeamcCore.Opt.ssa.ValId} {dsts : List Nat} {t : FullSsa.Term}
    (low : directCall caller entry link c us (.keepMany dsts) = some t) {s : State World}
    (md : s.currentModule = caller)
    (export_ : ∀ m n a id cf pc, link.exportId m n a = some id → link.callee id = some (cf, pc) →
      code.exports m n a = .function pc ∧ runtime.isApply m n a = false)
    (ns : FullSsa.execTerm runtime code s t ≠ .stuck) :
    ∃ cf pc vs, link.callee c = some (cf, pc) ∧ cf.ret_types.val.length = dsts.length ∧
      (us.map (operand entry)).mapM (FullSsa.Operand.read s.frame.regs) = some vs ∧
      FullSsa.execTerm runtime code s t = .next (s.charge runtime 1).1
        (entered runtime { s with stack := callCont s dsts :: s.stack } cf.mod_atom.val pc vs) := by
  obtain ⟨cf, pc, hl, -, hret, h⟩ := call_lower low
  cases hr : (us.map (operand entry)).mapM (FullSsa.Operand.read s.frame.regs) with
  | none =>
    exfalso
    rcases h with ⟨-, rfl | ⟨reps, rfl⟩⟩ | ⟨-, rfl⟩ <;> exact ns (by simp only [FullSsa.execTerm, hr])
  | some vs =>
    refine ⟨cf, pc, vs, hl, hret, rfl, ?_⟩
    have loc : callLocal runtime s pc vs (.keepMany dsts) = .next (s.charge runtime 1).1
        (entered runtime { s with stack := callCont s dsts :: s.stack } s.currentModule pc vs) := by
      simp only [callLocal, enterCall, TracedStep.prepend, List.append_nil]
      rfl
    rcases h with ⟨hm, rfl | ⟨reps, rfl⟩⟩ | ⟨he, rfl⟩
    · simp only [FullSsa.execTerm, hr]
      rw [loc, md, hm]
    · simp only [FullSsa.execTerm, hr] at ns ⊢
      split at ns
      · rename_i ha
        rw [if_pos ha, loc, md, hm]
      · exact absurd rfl ns
    · have hlen : vs.length = us.length := by rw [mapM_length hr, List.length_map]
      obtain ⟨h1, h2⟩ := export_ _ _ _ _ _ _ he hl
      rw [← hlen] at h1 h2
      simp only [FullSsa.execTerm, hr, callExt]
      rw [invokeExport_of_not_apply _ _ _ _ _ h2]
      simp only [invokeResolved, h1, enterCall, TracedStep.prepend, List.append_nil]
      rfl

end Source

/-! ## The words -/

/-- **Rule 6's words are the operands' values**, each in the lane of its operand's type. `snd`: the arena's words `ρ`
(`CutWalk.bar_val`). -/
theorem args_of_runs {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} {ps : certcheck_mach.path_check.P}
    {us : List BeamcCore.Opt.ssa.ValId} {args : List U32} {ep : U32} {ar a : BeamcCore.Opt.ssa_sym.sym.Arena}
    (runs : ∀ j < us.length, ArgRun f ps us args ep ar a j) (nov : a.overflow = false)
    (bd : (absArena a).length < BeamcProofs.SsaSym.NONE) {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile}
    {pos : Nat × Nat} (env : EnvDenote (absArena ar) V f entry ps regs pos) (dom : ∀ u ∈ us, DefDominates f u pos)
    (rf : BeamcProofs.SsaSym.Ext.RawFlow f) (nr : ∀ u ∈ us, ¬ BeamcProofs.SsaSym.Ext.RawId f u)
    (envT : EnvTyped f V) (tyA : TypedOps f (absArena a)) {ts : List BeamcCore.Opt.ssa.ValType}
    (tys : List.Forall₂ (TyIs f) us ts) {Ew : WEnv} {ρ : Nat → BitVec 64}
    (snd : ∀ alv ls, certcheck_mach.path_check.alive_at ps ep = ok alv →
      certcheck_mach.path_check.lits_at ps ep = ok ls →
      WexpandSound V Ew ρ a ls (alloc.vec.Vec.deref alv) ep ∧ ∀ u ∈ (alloc.vec.Vec.deref alv).val, Ew.live u.val)
    {hv : BeamcProofs.Sim.HeapView} (le : Ew.view.Le hv) (ms : MovedIsSound V ρ a ps ep hv)
    {vs : List FullVal} (reads : (us.map (operand entry)).mapM (Operand.read regs) = some vs) :
    vs.length = ts.length ∧ vs.length ≤ args.length ∧
      ∀ j (h1 : j < ts.length) (h2 : j < args.length) (h3 : j < vs.length),
        LaneRepr hv ts[j] (ρ args[j].val) vs[j] := by
  obtain ⟨hl, hr⟩ := SameArgs.reads_at reads
  have ht := tys.length_eq
  have hle : us.length ≤ args.length := by
    by_contra hn
    obtain ⟨_, h, -⟩ := runs args.length (by omega)
    omega
  refine ⟨by omega, by omega, fun j h1 h2 h3 => ?_⟩
  have hj : j < us.length := by omega
  have hd := dom _ (List.getElem_mem hj)
  have hx := hr j hj h3
  have hn := nr _ (List.getElem_mem hj)
  obtain ⟨_, _, a0, a1, w0, w1, f0, run, f1⟩ := id (runs j hj)
  obtain ⟨nov0, pre0⟩ := fr_down ((gt_arg_ok _ run).trans f1) nov bd
  have bd0 : (absArena a0).length < BeamcProofs.SsaSym.NONE := Nat.lt_of_le_of_lt pre0.length_le bd
  have env0 := envDenote_prefix env (fr_down f0 nov0 bd0).2
  obtain ⟨n, -, hw⟩ := arg_ok_sound run f1 nov bd env0 hd rf hn
  have r := hw snd le ms _ hx
  obtain ⟨i, den, lane⟩ := SameArgs.argRun_node (runs j hj) nov bd env (BeamcProofs.SsaSym.Ext.dstSafe f) hj hd
    rf hn
  have hty : valType f us[j] = some ts[j] := (List.forall₂_iff_get.mp tys).2 j hj h1
  rw [hty] at lane
  have hv : valLane vs[j] = ts[j] := by
    cases hln : laneOf f (absArena a) i with
    | none => rw [hln] at lane; simp at lane
    | some t =>
      rw [hln] at lane
      obtain rfl : t = ts[j] := valTypeCode_inj (by simpa using lane)
      exact (BeamcProofs.SsaSym.denote_laneValue envT tyA i _ _ hln (den.trans hx)).1
  rwa [hv] at r

/-- **Rule 6's words at operands of which some may be raw stack traces**: each represents its operand's value, a raw
trace its tuple in memory (`RegIs`). -/
theorem words_of_runs {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} {ps : certcheck_mach.path_check.P}
    {us : List BeamcCore.Opt.ssa.ValId} {args : List U32} {ep : U32} {ar a : BeamcCore.Opt.ssa_sym.sym.Arena}
    (runs : ∀ j < us.length, ArgRun f ps us args ep ar a j) (nov : a.overflow = false)
    (bd : (absArena a).length < BeamcProofs.SsaSym.NONE) {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile}
    {pos : Nat × Nat} (env : EnvDenote (absArena ar) V f entry ps regs pos) (dom : ∀ u ∈ us, DefDominates f u pos)
    (rf : BeamcProofs.SsaSym.Ext.RawFlow f) (envT : EnvTyped f V) (tyA : TypedOps f (absArena a))
    (ty : ∀ u ∈ us, TyIs f u .Term) {Ew : WEnv} {ρ : Nat → BitVec 64}
    (snd : ∀ alv ls, certcheck_mach.path_check.alive_at ps ep = ok alv →
      certcheck_mach.path_check.lits_at ps ep = ok ls →
      WexpandSound V Ew ρ a ls (alloc.vec.Vec.deref alv) ep ∧ ∀ u ∈ (alloc.vec.Vec.deref alv).val, Ew.live u.val)
    {hv : BeamcProofs.Sim.HeapView} (le : Ew.view.Le hv) (ms : MovedIsSound V ρ a ps ep hv)
    {vs : List FullVal} (reads : (us.map (operand entry)).mapM (Operand.read regs) = some vs) :
    ∀ (j : Nat) (u : BeamcCore.Opt.ssa.ValId) (v : FullVal), us[j]? = some u → vs[j]? = some v →
      ∃ (h2 : j < args.length) (y : FullVal),
        BeamcProofs.SsaSym.Ext.RegIs V (BeamcProofs.SsaSym.Ext.RawId f u) (some y) (some v) ∧
          FullRepr hv (ρ args[j].val) y := by
  intro j u v hu hv'
  obtain ⟨-, hr⟩ := SameArgs.reads_at reads
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hu
  obtain ⟨h3, rfl⟩ := List.getElem?_eq_some_iff.mp hv'
  have hd := dom _ (List.getElem_mem hj)
  have hx := hr j hj h3
  obtain ⟨_, h2, a0, a1, w0, w1, f0, run, f1⟩ := id (runs j hj)
  obtain ⟨nov0, pre0⟩ := fr_down ((gt_arg_ok _ run).trans f1) nov bd
  have bd0 : (absArena a0).length < BeamcProofs.SsaSym.NONE := Nat.lt_of_le_of_lt pre0.length_le bd
  have env0 := envDenote_prefix env (fr_down f0 nov0 bd0).2
  obtain ⟨n, ri, hw⟩ := arg_ok_regis run f1 nov bd env0 hd rf
  obtain ⟨y, hy⟩ := ri.some hx
  have r := hw snd le ms y hy
  have hv : valLane y = .Term := by
    by_cases hn : BeamcProofs.SsaSym.Ext.RawId f us[j]
    · obtain ⟨_, _, e, -⟩ := ri.2 hn
      cases Option.some.inj (hy.symm.trans e)
      rfl
    · have e : y = vs[j] := Option.some.inj (hy.symm.trans ((ri.1 hn).trans hx))
      obtain ⟨i, den, lane⟩ := SameArgs.argRun_node (runs j hj) nov bd env (BeamcProofs.SsaSym.Ext.dstSafe f) hj hd
        rf hn
      have hty : valType f us[j] = some .Term := ty _ (List.getElem_mem hj)
      rw [hty] at lane
      cases hln : laneOf f (absArena a) i with
      | none => rw [hln] at lane; simp at lane
      | some t =>
        rw [hln] at lane
        obtain rfl : t = .Term := valTypeCode_inj (by simpa using lane)
        rw [e]
        exact (BeamcProofs.SsaSym.denote_laneValue envT tyA i _ _ hln (den.trans hx)).1
  rw [hv] at r
  rw [hy, hx] at ri
  exact ⟨h2, y, ri, r⟩

/-- Single-index variant of `words_of_runs`: requires only that operand `j` reads `some v` (without requiring
unrelated operands in `us` to be defined in `regs`). -/
theorem words_of_runs_at {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} {ps : certcheck_mach.path_check.P}
    {us : List BeamcCore.Opt.ssa.ValId} {args : List U32} {ep : U32} {ar a : BeamcCore.Opt.ssa_sym.sym.Arena}
    (runs : ∀ j < us.length, ArgRun f ps us args ep ar a j) (nov : a.overflow = false)
    (bd : (absArena a).length < BeamcProofs.SsaSym.NONE) {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile}
    {pos : Nat × Nat} (env : EnvDenote (absArena ar) V f entry ps regs pos) (dom : ∀ u ∈ us, DefDominates f u pos)
    (rf : BeamcProofs.SsaSym.Ext.RawFlow f) (envT : EnvTyped f V) (tyA : TypedOps f (absArena a))
    (ty : ∀ u ∈ us, TyIs f u .Term) {Ew : WEnv} {ρ : Nat → BitVec 64}
    (snd : ∀ alv ls, certcheck_mach.path_check.alive_at ps ep = ok alv →
      certcheck_mach.path_check.lits_at ps ep = ok ls →
      WexpandSound V Ew ρ a ls (alloc.vec.Vec.deref alv) ep ∧ ∀ u ∈ (alloc.vec.Vec.deref alv).val, Ew.live u.val)
    {hv : BeamcProofs.Sim.HeapView} (le : Ew.view.Le hv) (ms : MovedIsSound V ρ a ps ep hv)
    {j : Nat} {u : BeamcCore.Opt.ssa.ValId} {v : FullVal}
    (hu : us[j]? = some u) (hx : Operand.read regs (operand entry u) = some v) :
    ∃ (h2 : j < args.length) (y : FullVal),
      BeamcProofs.SsaSym.Ext.RegIs V (BeamcProofs.SsaSym.Ext.RawId f u) (some y) (some v) ∧
        FullRepr hv (ρ args[j].val) y := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hu
  have hd := dom _ (List.getElem_mem hj)
  obtain ⟨_, h2, a0, a1, w0, w1, f0, run, f1⟩ := id (runs j hj)
  obtain ⟨nov0, pre0⟩ := fr_down ((gt_arg_ok _ run).trans f1) nov bd
  have bd0 : (absArena a0).length < BeamcProofs.SsaSym.NONE := Nat.lt_of_le_of_lt pre0.length_le bd
  have env0 := envDenote_prefix env (fr_down f0 nov0 bd0).2
  obtain ⟨n, ri, hw⟩ := arg_ok_regis run f1 nov bd env0 hd rf
  obtain ⟨y, hy⟩ := ri.some hx
  have r := hw snd le ms y hy
  have hv : valLane y = .Term := by
    by_cases hn : BeamcProofs.SsaSym.Ext.RawId f us[j]
    · obtain ⟨_, _, e, -⟩ := ri.2 hn
      cases Option.some.inj (hy.symm.trans e)
      rfl
    · have e : y = v := Option.some.inj (hy.symm.trans ((ri.1 hn).trans hx))
      obtain ⟨i, den, lane⟩ := SameArgs.argRun_node (runs j hj) nov bd env (BeamcProofs.SsaSym.Ext.dstSafe f) hj hd
        rf hn
      have hty : valType f us[j] = some .Term := ty _ (List.getElem_mem hj)
      rw [hty] at lane
      cases hln : laneOf f (absArena a) i with
      | none => rw [hln] at lane; simp at lane
      | some t =>
        rw [hln] at lane
        obtain rfl : t = .Term := valTypeCode_inj (by simpa using lane)
        rw [e]
        exact (BeamcProofs.SsaSym.denote_laneValue envT tyA i _ _ hln (den.trans hx)).1
  rw [hv] at r
  rw [hy, show regs (slot entry us[j]) = some v from hx] at ri
  exact ⟨h2, y, ri, r⟩

/-! ## At the call -/

variable {World : Type} {X : CutCtx World} {c : Nat} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
  {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
  {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}

/-- **At the machine's call of a compiled function the source is at its call of the same function, whose argument
locations represent its arguments.** `hi`, `hte`: the target walk stops at the call's barrier and takes it
(`CallMove.barrier_of_src`). -/
theorem call_vals (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT) (fa : Facts ar)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar)) (lk : X.LinkOk) (lf : X.LitFacts)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (I : Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (no : W.arF.overflow = false) (pre : W.arF.nodes.val <+: y.1.nodes.val)
    {cl : Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some cl) {func n : U32}
    (hop : cl.op = .CallFunc func n) (direct : func.val < 4294967040) (small : X.f.blocks.val.length < 2 ^ 32)
    {sigs : Sigs} (wf : WfTyped sigs X.f)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) :
    ∃ (σ1 : State World) (tr : BeamcProofs.Spec.Trace) (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
      (ds us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (fail : Option BeamcCore.Opt.ssa.BlockId)
      (t : FullSsa.Term) (ps rs : List BeamcCore.Opt.ssa.ValType),
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr = [] ∧ ProcKeep σs σ1 ∧ σ1.currentModule = X.m ∧
      AtBarrier X.f X.base σ1 ∧ σ1.frame.point.pc = blockPc X.f X.base b + k ∧ X.f.blocks.val[b]? = some sb ∧
      sb.instrs.val[k]? = some (.CallDirect ds func us fail) ∧
      directCall X.f.mod_atom.val X.entry X.link func us.val (.keepMany (ds.val.map (slot X.entry))) = some t ∧
      (fail = none →
        mach_verify.segprod.own_check cl.pB W.mf cl.pos = ok false ∧
        FullSsa.step X.runtime X.code σ1 = FullSsa.execTerm X.runtime X.code σ1 t) ∧
      (∀ edge, fail = some edge →
        mach_verify.segprod.own_check cl.pB W.mf cl.pos = ok true ∧
        BeamcProofs.CertCheck.CutWalk.ResNamed ar psT ps' step ∧
        ∃ xt, BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base edge = some xt) ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1 ∧
      sigs.params func = some ps ∧ sigs.rets func = some rs ∧ List.Forall₂ (TyIs X.f) ds.val rs ∧
      ds.val.length ≤ 1 ∧
      -- a paired result of the barrier is the row's destination (SRC-ROW-AT-DST)
      (∃ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 ∧ ar2.nodes.val <+: arS0.nodes.val ∧
        ∀ bar, psS0.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          arS0.nodes.val[r.val]? = some (.Val u) → u ∈ ds.val) ∧
      ∀ vs, (us.val.map (operand X.entry)).mapM (FullSsa.Operand.read σ1.frame.regs) = some vs →
        vs.length = ps.length ∧ vs.length ≤ cl.pB.ri.args.val.length + 16 ∧
        ∀ j (h1 : j < ps.length) (h3 : j < vs.length),
          LaneRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) ps[j]
            (argAt cl.pB.ri.args.val pin σt.m j) vs[j] := by
  obtain ⟨np, nr, xs, arW, own, hopE, hown, himm, haw, gW, hres, nn⟩ := call_words I ne hc hop direct hi
  obtain ⟨Zn, vn, npin, coh, zin, ⟨-, -, -, -, mvi, -⟩, -, ⟨-, al⟩, src, hT⟩ := hb
  replace src := BeamcProofs.CertCheck.CutWalk.srcPart_of_stop R ht hpc hsg hi (.inr (.inr ⟨_, _, _, _, rfl⟩)) src
  obtain ⟨hseen, hctx, hsp⟩ := callOp_at hT hc hop direct
  rw [hseen] at coh
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have hep : st.epoch = y.2.1.epoch := by
    have ev := BeamcProofs.CertCheck.WalkRecord.iter_evEp R hi (.inr (fun k hk => by cases hk))
      (.inr ⟨.inl hy, rfl⟩)
    rcases ev with ⟨⟨-, k, hk⟩, -⟩ | ⟨-, h⟩
    · cases hk
    · exact UScalar.eq_of_val_eq h
  have preY : y.1.nodes.val <+: ar.nodes.val :=
    (BeamcProofs.RouteB.Checker.WalkStateAt.iter_grow hi
      (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event hte)).1
  obtain ⟨_, _, arS0, psS0, wS0, _, _, _, _, hs, -⟩ := src_walk_of_accepted hA
  obtain ⟨-, -, ⟨p1, p2⟩, hnb0, ⟨res, hbar⟩, hrec⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  have hlt := (List.getElem?_eq_some_iff.mp hbar).1
  rcases src arS0 psS0 wS0 hs with ⟨b0, k0, arS, psS, Es, σp, sil, sy, hnp, hmod, hpcσ, env, envT, hlit,
    hnames, ⟨link, vin⟩, hnd, pend, eps, reach, safe⟩ |
    ⟨-, -, -, -, -, -, psS, -, -, -, -, -, -, -, -, -, -, g5, g6, -, -, -, g10, -⟩
  swap
  · exfalso
    have hbars : psS.bars = psS0.bars := congrArg (·.1) g10
    rw [hbars] at g6
    omega
  have S := stat Es envT hlit hnames
  obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma pi ar0 w0)
    (Vw := ViewFacts X.f Zn npin y.1 y.2.1) hep al preY hlit hnames
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, h1, h2, h5, hn, st1, er1, at1, coh1, frz, pk, -⟩ :=
    barrier_ready R gcG hA ht hy hpc hsg hi hte
      (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) coh fa side aliveLt nnv
      BeamcProofs.CertCheck.BootShape.termLane hs sy hnp hmod hpcσ env S link
      (fun i t v hd hv u => (hnd i t v hd hv).2 u) eps reach safe.1
      (typed_of_accepted hA _ _ _ hs _ _ _ _ sy)
      (fun _ h => litTuplesOk_of_facts lf hlit hnames.1 h)
  obtain ⟨tr1, st1, er1, pk⟩ := sil.1.andThen st1 er1 pk
  -- the record at the row
  obtain ⟨-, p3, logZ, curZ⟩ := src_sync_facts hA hs
    (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 h2) hnb0 (by omega)
  have heldZ := src_sync_held hA hs (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 h2) hnb0 (by omega)
  have nov0 := (src_sync_facts_of hA hs (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 h2) hnb0
    (fun _ _ => by omega)).2.2.2.2.1
  have hbz : z.2.1.bars.val[z.2.1.next_bar.val]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
  rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, arm, ts, a', q', w', hterm, hst, -⟩ | hrais
  rotate_left
  · -- a tail BIF's pair is a BIF's, a dynamic tail apply's an apply's
    exfalso
    obtain ⟨_, _, _, _, _, _, hp, -, -, hopT⟩ := BeamcProofs.SsaSym.Ext.src_term_left hst (by rw [h2.hbu]; exact h2.hsb)
      hterm
    obtain ⟨bar, hb1, h, -⟩ := pair_barrier_op hp
    rw [hbz] at hb1
    cases hb1
    rw [hopE] at h
    rcases hopT with e | e | e <;> rw [e] at h
    · exact absurd (show mach_verify.segprod.B_CALL_DIRECT = certcheck_mach.path_check.B_CALL_BIF from h) (by
        unfold mach_verify.segprod.B_CALL_DIRECT certcheck_mach.path_check.B_CALL_BIF; decide)
    · exact absurd (show mach_verify.segprod.B_CALL_DIRECT = certcheck_mach.path_check.B_TAIL_APPLY from h) (by
        unfold mach_verify.segprod.B_CALL_DIRECT certcheck_mach.path_check.B_TAIL_APPLY; decide)
    · exact absurd (show mach_verify.segprod.B_CALL_DIRECT = certcheck_mach.path_check.B_TAIL_FUN from h) (by
        unfold mach_verify.segprod.B_CALL_DIRECT certcheck_mach.path_check.B_TAIL_FUN; decide)
  · -- a raised row: a `CallBif` is impossible; a `CallDirect` with `some edge` is a caught direct call (U1)
    have hre := raised_call_exc hA hs (hpc := hpc) (hpx := hpx) h1 h2 hrais
    rcases hre with ⟨_, _, _, _, _, hbif⟩ | ⟨_, _, _, _, _, hca⟩ | ⟨ds0, fn0, xs0, t0, hcd, hd1⟩ | ⟨_, _, _, hmp⟩
    · exfalso
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, hins, -, -, -, -, -, -, -, tk, -⟩ := raisedAt_exc h2 hrais
      rcases tk with ⟨-, -, key, _, _, _, _, _, hkey, hp, -⟩ | ⟨-, -, key, _, _, _, _, hkey, hp, -⟩ <;>
      · obtain ⟨bar, hb1, h, -⟩ := pair_barrier_op hp
        rw [hbz] at hb1; cases hb1
        obtain ⟨_, _, _, _, _, rfl, -, -, -, -⟩ := key_callDirect hkey (h.symm.trans hopE)
        rw [hbif] at hins; cases hins
    · exfalso
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, hins, -, -, -, -, -, -, -, tk, -⟩ := raisedAt_exc h2 hrais
      rcases tk with ⟨-, -, key, _, _, _, _, _, hkey, hp, -⟩ | ⟨-, -, key, _, _, _, _, hkey, hp, -⟩ <;>
      · obtain ⟨bar, hb1, h, -⟩ := pair_barrier_op hp
        rw [hbz] at hb1; cases hb1
        obtain ⟨_, _, _, _, _, rfl, -, -, -, -⟩ := key_callDirect hkey (h.symm.trans hopE)
        rw [hca] at hins; cases hins
    · obtain ⟨t2, a2', ar2', ps2', w2', ins, uses, argsv, a1, a2, s3, ⟨z', hstep, rfl⟩, -, hins, huses, hsy,
        -, -, -, hsym, nov2, tk, hnil⟩ := raisedAt_exc h2 hrais
      have tkE := tk.resolve_right fun ⟨_, _, key, _, _, _, _, hkey', hp', _, his', _⟩ => by
        obtain ⟨bar, hb1, h, -⟩ := pair_barrier_op hp'
        rw [hbz] at hb1; cases hb1
        obtain ⟨_, _, _, _, _, rfl, -, -, -, -⟩ := key_callDirect hkey' (h.symm.trans hopE)
        have hneq : key.1 ≠ certcheck_mach.path_check.B_PRIM := by
          rw [h.symm.trans hopE]
          unfold mach_verify.segprod.B_CALL_DIRECT certcheck_mach.path_check.B_PRIM
          decide
        simp [certcheck_mach.path_check.is_prim_branch_only, hneq] at his'
      obtain ⟨-, -, key, rr, a3, ps3, w3, ps4, hkey, hpb, nov3, -, hnm, hex, -⟩ := id tkE
      obtain ⟨bar, hb1, hbop, hbimm⟩ := pair_barrier_op hpb
      rw [hbz] at hb1
      cases hb1
      obtain ⟨ds, f, us, fail, ownS, hke, hkimm, hkus, -, hflag⟩ := key_callDirect hkey (hbop.symm.trans hopE)
      have ecd := (Option.some.inj (hcd.symm.trans hins)).trans hke
      obtain ⟨hdsEq, hfEq, husEq, hfailEq⟩ := BeamcCore.Opt.ssa.SsaInstr.CallDirect.inj ecd
      subst ds0
      subst fn0
      subst xs0
      subst fail
      rw [hke] at hins huses hkey
      have hEq := himm.symm.trans (hbimm.trans hkimm)
      obtain hfeq : f = func := by
        have h : (UScalar.cast .U64 func : U64) = UScalar.cast .U64 f := by
          have hh := congrArg List.head? hEq
          cases own <;> cases ownS <;> simpa using hh
        have h' := congrArg UScalar.val h
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac),
          UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)] at h'
        exact UScalar.eq_of_val_eq h'.symm
      subst f
      have hownEq : own = ownS := by
        have h := congrArg List.length hEq
        cases own <;> cases ownS <;> simp at h ⊢
      have fF : EndFacts X.f X.linked z'.1 := by
        obtain ⟨hpc', hpx', arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, hbad, -⟩ := src_walk_of_accepted hA
        obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
        have nb : ∀ e, fo ≠ .Bad e := by
          intro e he; have := hbad e he; subst this; exact src_walk_nv hwalk he
        have hne : X.cert.cut.paths.val[pi.val].f_blocks.val ≠ [] := by
          intro he; have := h2.blk; rw [he] at this; simp at this
        obtain ⟨_, _, chE, last⟩ := src_walk_trace hwalk nb hne
        exact PathGrows.endFacts_down (raised_fr (rtg_to_last h1 chE last) last nb h2 hstep)
          (end_of_accepted hA _ _ _ hs hpc' hpx' _ _ _ _ hwalk)
      -- `t0` is a valid exception target and `directCall` lowers the row
      have ⟨xt, het, t, hdc⟩ :
          ∃ xt, BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base t0 = some xt ∧
            ∃ t, directCall X.f.mod_atom.val X.entry X.link func us.val
              (.keepMany (ds.val.map (slot X.entry))) = some t := by
        obtain ⟨blk, rws, hb', hbe, -⟩ := S.rows b' (List.getElem?_eq_some_iff.mp h2.hsb).1
        obtain rfl : sb = blk := Option.some.inj (h2.hsb.symm.trans hb')
        obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
        obtain ⟨rw', -, lowered⟩ := fwd z.2.2.2.1.val _ hins
        cases het : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base t0 with
        | none =>
          simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge, het,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.bifFailure] at lowered
        | some xt =>
          refine ⟨xt, rfl, ?_⟩
          cases hdc : directCall X.f.mod_atom.val X.entry X.link func us.val
              (.keepMany (ds.val.map (slot X.entry))) with
          | none =>
            simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge, het,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, hdc] at lowered
          | some t => exact ⟨t, rfl⟩
      have hownT : own = true := by
        cases hownS : ownS with
        | true => rwa [hownEq]
        | false =>
          have ht := hflag t0 rfl
          rw [hownS] at ht
          have he : t0 = ssa_sym.sym.NONE := by simpa using ht
          exfalso
          obtain ⟨blk, hblk, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget_in_func het
          have hlt0 := (List.getElem?_eq_some_iff.mp hblk).1
          rw [he] at hlt0
          have := small
          rw [BeamcProofs.CertCheck.AddSound.none_val] at hlt0
          omega
      rw [hownT] at hown
      obtain ⟨⟨ps, hps, tys⟩, rs, hrs, tyd⟩ :
          (∃ ps, sigs.params func = some ps ∧ List.Forall₂ (TyIs X.f) us.val ps) ∧
            ∃ rs, sigs.rets func = some rs ∧ List.Forall₂ (TyIs X.f) ds.val rs :=
        (wf.2 b' sb h2.hsb).1 _ (List.mem_of_getElem? hins)
      have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
        intro he; have := h2.blk; rw [he] at this; simp at this
      have hres1 : rr = res := by
        obtain ⟨bar, hb1, e, -⟩ := BeamcProofs.CertCheck.CutWalk.pair_barrier_shape hpb
        rw [hbz] at hb1; cases hb1; exact e
      have Fe : Fr a3 z'.1 := BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hex
      have Fa : Fr z.1 a1 := BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy
      have Fb : Fr a1 a2 := BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym
      have bd : (absArena z'.1).length < BeamcProofs.SsaSym.NONE := by
        simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
        have := fF.2.1; omega
      have bd3 : (absArena a3).length < BeamcProofs.SsaSym.NONE :=
        Nat.lt_of_le_of_lt (Fe.2 fF.1.2.2.1 bd).length_le bd
      have p02 : absArena z.1 <+: absArena a2 := (Fa.trans Fb).2 nov2
        (Nat.lt_of_le_of_lt ((BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).2 nov3 bd3).length_le bd3)
      have pc2 := (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).2 nov3 bd3
      have preA : ar.nodes.val <+: a3.nodes.val :=
        ((p1.trans p2).trans p3).trans (ext_prefix (p02.trans pc2))
      have preS : arS.nodes.val <+: z'.1.nodes.val :=
        ext_prefix ((frz.trans (((Fa.trans Fb).trans (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb)).trans Fe)).2
          fF.1.2.2.1 bd)
      have env2 := envDenote_prefix at1.env p02
      have dom : ∀ u ∈ us.val, DefDominates X.f u (b', z.2.2.2.1.val) :=
        BeamcProofs.SsaSym.Ext.row_scoped S.pscope at1.reach h2.hsb hins huses
      have nr : ∀ u ∈ us.val, ¬ BeamcProofs.SsaSym.Ext.RawId X.f u := fun u hu =>
        S.raw.row sb (List.mem_of_getElem? h2.hsb) _ (List.mem_of_getElem? hins) (by intros; simp) u
          (by simpa [BeamcProofs.SsaSym.Ext.symOperands,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands] using hu)
      have entry := BeamcProofs.CertCheck.CutWalk.raised_entry R gcG hA ht hpc hsg hi hte hs h1 h2 hrais hn
        (by intro ds' pa' t' hpr; rw [hcd] at hpr; cases hpr)
        (by intro _ _ _ _ _ hca; rw [hcd] at hca; cases hca)
      refine ⟨σ1, tr1, b', z.2.2.2.1.val, sb, ds, us, some t0, t, ps, rs, st1, er1, pk, at1.md,
        ⟨b', sb, h2.hsb, .inl ⟨z.2.2.2.1.val, _, key, hins, at1.pc, hkey, rfl, rfl⟩⟩, at1.pc, h2.hsb, hins, hdc,
        (by intro h; cases h), (fun edge he => by cases he; exact ⟨hown, .inr entry, xt, het⟩), at1.safe,
        hps, hrs, tyd, by omega, ⟨arS0, psS0, wS0, hs, p2, fun bar hb r hr u hu => ?_⟩, fun vs reads => ?_⟩
      · exfalso
        rw [hbar] at hb; cases hb
        rw [← hres1] at hr
        unfold certcheck_mach.path_check.results_named at hnm
        rw [if_pos rfl] at hnm
        obtain ⟨k', hk'⟩ := all_fresh_spec hnm r
          (by rw [BeamcProofs.Ssa.deref_val]; exact hr)
        rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? (p3.trans (ext_prefix (p02.trans pc2))) hu] at hk'
        cases hk'
      · obtain ⟨E, Ew, ρ0, ρ, φ, hP, cohE, old, vle, snd, mvs⟩ := bar_val coh1 fa
          (preA.trans (ext_prefix (Fe.2 fF.1.2.2.1 bd))) fF
          BeamcProofs.CertCheck.BootShape.termLane side aliveLt (fun E h n => congrFun h.1.2.2.2.2.1 n) envT hnames.2.1
          (fun j t v hj h => (ValLinkV.grow preS vin link).1 j t v
            (lt_of_lt_of_le hj (preA.trans (ext_prefix (Fe.2 fF.1.2.2.1 bd))).length_le) h)
          (heapTop_at (kept_stop R gcG ht hpc hsg hi (fun _ h => by cases h) fa) zin hreg al8 hnc)
        obtain ⟨-, rec2, rec3⟩ := id (hrec z.2.1 logZ)
        obtain ⟨bar2, hb2, runs⟩ := SameArgs.pair_barrier_runs hpb
        rw [hbz] at hb2; cases hb2
        rw [hkus] at runs
        have runs := fun j hj => (runs j hj).mono Fe
        obtain ⟨l1, l2, key2⟩ := args_of_runs runs fF.1.2.2.1 bd env2 dom S.raw nr envT fF.2.2.1 tys
          (fun alv ls ha hls => snd alv ls (rec3 alv ha) ((hrec z.2.1 logZ).1 ls hls)) vle
          (mvs z.2.1 (recAt_barrier R gcG ht hy hs hpc hsg hi hte coh1.1 nov0 heldZ)
            (past_stop R hi (fun _ h => by cases h) hep mvi hs fF
              (p3.trans (ext_prefix (p02.trans (pc2.trans (Fe.2 fF.1.2.2.1 bd))))) heldZ envT hlit
              hnames fun j t v hj h => (ValLinkV.grow preS vin link).1 j t v
                (lt_of_lt_of_le hj (preY.trans (preA.trans (ext_prefix (Fe.2 fF.1.2.2.1 bd)))).length_le) h)) reads
        have l2 : vs.length ≤ args.val.length := l2
        obtain ⟨hlx, wruns⟩ := argWords_runs haw
        have hle := argWords_le haw
        have ia : InArena (y.1, y.2.1) :=
          (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R gcG ht (.inl hy)
            (BeamcProofs.CertCheck.Walk.facts_back (BeamcProofs.CertCheck.CovIter.sstep_resolveAll R hres).1 fa)).1
        have hAt : E.ctx = pin.ctx ∧ E.spEntry = pin.sp := ⟨hP.1.1.2.2, hP.1.1.2.1⟩
        have rf := BeamcProofs.CertCheck.Coh.step_refl (ar, st)
        have noW := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gW no
        have preW := (gW.1.trans pre).trans preY
        obtain ⟨hlv, regs⟩ := locs_reg wruns hres nn rf fa.1 preW noW fa.2.2.2.1 cohE
          ⟨hctx.trans hAt.1.symm, by rw [hsp, hAt.2]⟩
        have xregs := locs_xreg wruns hres nn rf fa.1 preW noW fa.2.2.2.1 cohE
        refine ⟨l1, by omega, fun j h1 h3 => ?_⟩
        have h2 : j < args.val.length := by omega
        have k2 := key2 j h1 h2 h3
        rw [old _ (resolveAll_lt R hres ia fa.2.2.1 fa.1 j h2 (nn j h2))] at k2
        unfold argAt
        split
        · rename_i hr
          rwa [regs j h2 hr] at k2
        · rwa [xregs j h2 (by omega) (by omega), hAt.1] at k2
    · exfalso
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, hins, -, -, -, -, -, -, -, tk, -⟩ := raisedAt_exc h2 hrais
      rcases tk with ⟨-, -, key, _, _, _, _, _, hkey, hp, -⟩ | ⟨-, -, key, _, _, _, _, hkey, hp, -⟩ <;>
      · obtain ⟨bar, hb1, h, -⟩ := pair_barrier_op hp
        rw [hbz] at hb1; cases hb1
        obtain ⟨_, _, _, _, _, rfl, -, -, -, -⟩ := key_callDirect hkey (h.symm.trans hopE)
        rw [hmp] at hins; cases hins
  have r' : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z' :=
    ⟨h2.going, h2.blk, h2.hbu, h2.hsb, h2.harm, h2.rows.tail hstep, hl⟩
  have fF := endFacts_sync hA hs (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 r')
  have hleft := h2.left
  have hsb := h2.hsb
  have hbu := h2.hbu
  obtain ⟨arz, psz, wz, k, left⟩ := z
  simp only at hleft
  subst hleft
  obtain ⟨-, -, takes, r, a, ps1, w1, left1, st1', k1, -, hrow, hl1, -, hk1, rfl⟩ := blk_cont hstep
  simp only at hl
  subst hl
  obtain rfl := row_left_none hl1
  cases takes with
  | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
  | false =>
  simp only at hq fF hbz logZ p3 at1 frz hn
  obtain ⟨blk, ins, uses, argsv, a1, hbk, hins, huses, hsy, nov1, -, hedge, s3, a2, hsym, nov2, hbn⟩ :=
    BeamcProofs.SsaSym.Ext.src_row_barrier hrow (fun e => by rw [e] at hq; omega)
      (fun b2 hb2 hop => by
        rw [hbz] at hb2
        cases hb2
        rw [hopE] at hop
        unfold certcheck_mach.path_check.B_CALL_APPLY mach_verify.segprod.B_CALL_DIRECT at hop
        cases hop)
  rcases hbn with ⟨hkind, key, psp, a3p, rr, w1p, psq, a3, hkey, hpb, nov3p, hlen, hexc, hbind⟩ |
    ⟨-, key, _, _, _, _, _, hkey, hpb, -, -, his, -⟩
  swap
  · exfalso
    obtain ⟨bar, hb1, hbop, -⟩ := pair_barrier_op hpb
    rw [hbz] at hb1; cases hb1
    obtain ⟨_, _, _, _, hcd, -⟩ := key_callDirect hkey (hbop.symm.trans hopE)
    have hneq : key.1 ≠ certcheck_mach.path_check.B_PRIM := by
      rw [hbop.symm.trans hopE]
      unfold mach_verify.segprod.B_CALL_DIRECT certcheck_mach.path_check.B_PRIM
      decide
    simp [certcheck_mach.path_check.is_prim_branch_only, hneq] at his
  rw [hbu, hsb] at hbk
  cases hbk
  have hres1 : rr = res := by
    obtain ⟨bar, hb1, e, -⟩ := BeamcProofs.CertCheck.CutWalk.pair_barrier_shape hpb
    rw [hbz] at hb1
    cases hb1
    exact e
  obtain ⟨bar, hb1, hbop, hbimm⟩ := pair_barrier_op hpb
  rw [hbz] at hb1
  cases hb1
  obtain ⟨ds, f, us, fail, ownS, rfl, hkimm, hkus, hflag0, hflag1⟩ := key_callDirect hkey (hbop.symm.trans hopE)
  -- the same function
  have hEq := himm.symm.trans (hbimm.trans hkimm)
  obtain hfeq : f = func := by
    have h : (UScalar.cast .U64 func : U64) = UScalar.cast .U64 f := by
      have hh := congrArg List.head? hEq
      cases own <;> cases ownS <;> simpa using hh
    have h' := congrArg UScalar.val h
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac),
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)] at h'
    exact UScalar.eq_of_val_eq h'.symm
  subst f
  have hownEq : own = ownS := by
    have h := congrArg List.length hEq
    cases own <;> cases ownS <;> simp at h ⊢
  obtain rfl : a = a3 := hbind.arena
  -- the arenas
  have bd : (absArena a).length < BeamcProofs.SsaSym.NONE := by
    simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
    have := fF.2.1; omega
  have nova : a.overflow = false := fF.1.2.2.1
  have Fa : Fr arz a1 := BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy
  have Fb : Fr a1 a2 := BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym
  have Fc : Fr a2 a := (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans
    (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_next hexc)
  have pc2 := Fc.2 nova bd
  have bd2 : (absArena a2).length < BeamcProofs.SsaSym.NONE := Nat.lt_of_le_of_lt pc2.length_le bd
  have p02 : absArena arz <+: absArena a2 := (Fa.trans Fb).2 nov2 bd2
  have preA : ar.nodes.val <+: a.nodes.val :=
    ((p1.trans p2).trans p3).trans (ext_prefix (p02.trans pc2))
  have preS : arS.nodes.val <+: a.nodes.val :=
    ext_prefix ((frz.trans ((Fa.trans Fb).trans Fc)).2 nova bd)
  obtain ⟨hd0, hd1, -, -⟩ := BeamcProofs.SsaSym.Ext.bar_row_dests hsym nov2 bd2 hkind hkey
  replace hd1 := hd1 (by intros; simp) (by intros; simp)
  have env2 := envDenote_prefix at1.env p02
  have dom : ∀ u ∈ us.val, DefDominates X.f u (b', k.val) :=
    BeamcProofs.SsaSym.Ext.row_scoped S.pscope at1.reach hsb hins huses
  have nr : ∀ u ∈ us.val, ¬ BeamcProofs.SsaSym.Ext.RawId X.f u := fun u hu =>
    S.raw.row sb (List.mem_of_getElem? hsb) _ (List.mem_of_getElem? hins) (by intros; simp) u
      (by simpa [BeamcProofs.SsaSym.Ext.symOperands,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands] using hu)
  -- the source's row
  have ⟨t, hdc, hstepS, hcaught⟩ :
      ∃ t, directCall X.f.mod_atom.val X.entry X.link func us.val (.keepMany (ds.val.map (slot X.entry))) = some t ∧
        (fail = none →
          mach_verify.segprod.own_check cl.pB W.mf cl.pos = ok false ∧
          FullSsa.step X.runtime X.code σ1 = FullSsa.execTerm X.runtime X.code σ1 t) ∧
        (∀ edge, fail = some edge →
          mach_verify.segprod.own_check cl.pB W.mf cl.pos = ok true ∧
          BeamcProofs.CertCheck.CutWalk.ResNamed ar psT ps' step ∧
          ∃ xt, BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base edge = some xt) := by
    cases fail with
    | none =>
      obtain ⟨-, t, hdc, hstepS⟩ := step_callDirect (S.rows b' (List.getElem?_eq_some_iff.mp hsb).1) hsb at1.md at1.pc
        hins
        ((BeamcProofs.SsaSym.Ext.noCaught_of_unrelated hedge).resolve_right (by
          rintro (⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩) <;> cases h))
      have hownF : own = false := hownEq.trans (hflag0 rfl)
      rw [hownF] at hown
      exact ⟨t, hdc, fun _ => ⟨hown, hstepS⟩, fun _ h => by cases h⟩
    | some edge =>
      obtain ⟨blk, rws, hb', hbe, -⟩ := S.rows b' (List.getElem?_eq_some_iff.mp hsb).1
      obtain rfl : sb = blk := Option.some.inj (hsb.symm.trans hb')
      obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
      obtain ⟨rw', -, lowered⟩ := fwd k.val _ hins
      cases het : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base edge with
      | none =>
        simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge, het,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.bifFailure] at lowered
      | some xt =>
        cases hdc : directCall X.f.mod_atom.val X.entry X.link func us.val
            (.keepMany (ds.val.map (slot X.entry))) with
        | none =>
          simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge, het,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, hdc] at lowered
        | some t =>
          have hownT : own = true := by
            cases hownS : ownS with
            | true => rwa [hownEq]
            | false =>
              have ht := hflag1 edge rfl
              rw [hownS] at ht
              have he : edge = ssa_sym.sym.NONE := by simpa using ht
              exfalso
              obtain ⟨blk', hblk', -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget_in_func het
              have hlt0 := (List.getElem?_eq_some_iff.mp hblk').1
              rw [he] at hlt0
              have := small
              rw [BeamcProofs.CertCheck.AddSound.none_val] at hlt0
              omega
          rw [hownT] at hown
          have entry := BeamcProofs.CertCheck.CutWalk.bif_entry R gcG hA ht hpc hsg hi hte hs h1 h2 hins hkey hpb
            (fun ne => BeamcProofs.CertCheck.CutWalk.next_runs h2 hstep rfl ne) hn
          exact ⟨t, rfl, (fun h => by cases h), fun edge' he' => by cases he'; exact ⟨hown, .inr entry, xt, het⟩⟩
  obtain ⟨⟨ps, hps, tys⟩, rs, hrs, tyd⟩ :
      (∃ ps, sigs.params func = some ps ∧ List.Forall₂ (TyIs X.f) us.val ps) ∧
        ∃ rs, sigs.rets func = some rs ∧ List.Forall₂ (TyIs X.f) ds.val rs :=
    (wf.2 b' sb hsb).1 _ (List.mem_of_getElem? hins)
  have own : ∀ r ∈ res.val, ∀ u, arS0.nodes.val[r.val]? = some (.Val u) → u ∈ ds.val := by
    intro r hr u hu
    have hd0 : s3.defs.val.map (·.1) = ds.val := hd0
    have l : ds.val.length = rr.val.length := by rw [← hd0, List.length_map]; exact hlen
    rw [← hres1] at hr
    have pos := List.length_pos_of_mem hr
    have hd1 : ds.val.length ≤ 1 := hd1
    obtain ⟨d, ed⟩ := List.length_eq_one_iff.mp (show ds.val.length = 1 by omega)
    obtain ⟨x, ex⟩ := List.length_eq_one_iff.mp (show rr.val.length = 1 by omega)
    rw [ex] at hr
    obtain rfl := List.mem_singleton.mp hr
    have h := BeamcProofs.RouteB.Checker.SrcFrame.node_exc_next hexc nova bd (hbind.leaf 0 d r (by rw [hd0, ed]; rfl) (by rw [ex]; rfl))
    rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? (p3.trans (ext_prefix (p02.trans pc2))) hu] at h
    cases h
    rw [ed]
    exact List.mem_singleton_self _
  refine ⟨σ1, tr1, b', k.val, sb, ds, us, fail, t, ps, rs, st1, er1, pk, at1.md,
    ⟨b', sb, hsb, .inl ⟨k.val, _, key, hins, at1.pc, hkey, rfl, rfl⟩⟩, at1.pc, hsb, hins, hdc,
    hstepS, hcaught, at1.safe,
    hps, hrs, tyd, hd1, ⟨arS0, psS0, wS0, hs, p2, fun bar hb r hr u hu => ?_⟩, fun vs reads => ?_⟩
  · rw [hbar] at hb
    cases hb
    exact own r hr u hu
  -- the words
  obtain ⟨E, Ew, ρ0, ρ, φ, hP, cohE, old, vle, snd, mvs⟩ := bar_val coh1 fa preA fF
    BeamcProofs.CertCheck.BootShape.termLane side aliveLt (fun E h n => congrFun h.1.2.2.2.2.1 n) envT hnames.2.1
    (fun j t v hj h => (ValLinkV.grow preS vin link).1 j t v (lt_of_lt_of_le hj preA.length_le) h)
    (heapTop_at (kept_stop R gcG ht hpc hsg hi (fun _ h => by cases h) fa) zin hreg al8 hnc)
  obtain ⟨-, rec2, rec3⟩ := id (hrec psz logZ)
  obtain ⟨bar2, hb2, runs⟩ := SameArgs.pair_barrier_runs hpb
  rw [hbz] at hb2
  cases hb2
  rw [hkus] at runs
  -- the exception check after the pair only grows the arena
  have runs := fun j hj => (runs j hj).mono (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_next hexc)
  obtain ⟨l1, l2, key2⟩ := args_of_runs runs nova bd env2 dom S.raw nr envT fF.2.2.1 tys
    (fun alv ls ha hls => snd alv ls (rec3 alv ha) ((hrec psz logZ).1 ls hls)) vle
    (mvs psz (recAt_barrier R gcG ht hy hs hpc hsg hi hte coh1.1 nov0 heldZ)
      (past_stop R hi (fun _ h => by cases h) hep mvi hs fF (p3.trans (ext_prefix (p02.trans pc2))) heldZ envT hlit
        hnames fun j t v hj h => (ValLinkV.grow preS vin link).1 j t v
          (lt_of_lt_of_le hj (preY.trans preA).length_le) h)) reads
  have l2 : vs.length ≤ args.val.length := l2
  -- the machine's argument locations
  obtain ⟨hlx, wruns⟩ := argWords_runs haw
  have hle := argWords_le haw
  have ia : InArena (y.1, y.2.1) :=
    (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R gcG ht (.inl hy)
      (BeamcProofs.CertCheck.Walk.facts_back (BeamcProofs.CertCheck.CovIter.sstep_resolveAll R hres).1 fa)).1
  have hAt : E.ctx = pin.ctx ∧ E.spEntry = pin.sp := ⟨hP.1.1.2.2, hP.1.1.2.1⟩
  have rf := BeamcProofs.CertCheck.Coh.step_refl (ar, st)
  have noW := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gW no
  have preW := (gW.1.trans pre).trans preY
  obtain ⟨hlv, regs⟩ := locs_reg wruns hres nn rf fa.1 preW noW fa.2.2.2.1 cohE
    ⟨hctx.trans hAt.1.symm, by rw [hsp, hAt.2]⟩
  have xregs := locs_xreg wruns hres nn rf fa.1 preW noW fa.2.2.2.1 cohE
  refine ⟨l1, by omega, fun j h1 h3 => ?_⟩
  have h2 : j < args.val.length := by omega
  have k2 := key2 j h1 h2 h3
  rw [old _ (resolveAll_lt R hres ia fa.2.2.1 fa.1 j h2 (nn j h2))] at k2
  unfold argAt
  split
  · rename_i hr
    rwa [regs j h2 hr] at k2
  · rwa [xregs j h2 (by omega) (by omega), hAt.1] at k2

end BeamcProofs.CertCheck.CallVals

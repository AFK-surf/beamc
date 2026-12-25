import BeamcProofs.CertCheck.BifReturn
import BeamcProofs.CertCheck.CallVals
import BeamcProofs.CertCheck.SrcTail

/-!
# The arguments at a builtin call are values (GUARD-PRE; LV)

Where the target walk stops at a builtin call's barrier with the source in the function, the source runs silently to
its `CallBif` row, or to its `TailCallBif`, that the walk paired with it, and does not get stuck there. So it reads the
call's operands, and rule 6's words, the machine's argument words, represent them (`bif_vals`). `bif_pair` keeps the
whole pair: the source at its row (`BifRow`), the builtin's key, which is the barrier's immediate, and the type of the
barrier's paired results.

`CallVals.call_vals` is the same at a call of a compiled function. Here nothing is asked of how the producer made the
step: `argWord` and `words` say which machine words the barrier's argument nodes hold (`SameArgs.bifDirect_words` at
`CallBifDirect`, `SameArgs.resolver_words` at the packed resolver).

The consumer is `GuardRun.GuardPre`: the called row's domain, before the call's step is known to exist.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BifVals

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CallVals (pair_barrier_op args_of_runs)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace hiding Grows
open BeamcProofs.CertCheck.TailVals
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.Walk (Facts InArena)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.RouteB.Checker.MachInv (wArena FlagState)
open BeamcProofs.RouteB.Checker.Rule6Args (ArgRun fr_down)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim (LaneRepr FullRepr)
open BeamcProofs.Sim.MachEv (ArgsRepr heapView)
open BeamcProofs.SsaSym (AllTy Env EnvTyped TyIs WfTyped Sigs)
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.SsaSym.Ext (absArena EnvDenote DefDominates NoCaughtEdge RowsAt envDenote_prefix ext_prefix iteB_f
  iteB_t iteP_f iteP_t step_at safeFrom_now)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot blockPc)
open BeamcProofs.Spec FullMachine FullSsa

/-! ## The pair -/

/-- **An accepted pair compares as many operands as the barrier has arguments.** -/
theorem pair_barrier_len {f : BeamcCore.Opt.ssa.SsaFunction} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : certcheck_mach.path_check.P}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {work work' : Std.U64} {res : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key work = ok (some res, ar', ps', work')) :
    ∃ bar, ps.bars.val[ps.next_bar.val]? = some bar ∧ bar.args.val.length = key.2.2.val.length := by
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
  obtain ⟨bimm, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  rename_i lenNe
  refine ⟨_, List.getElem?_eq_getElem blt, ?_⟩
  have : ¬ ((alloc.vec.Vec.len (ps.bars.val[ps.next_bar.val]).args != alloc.vec.Vec.len kvs) = true) := lenNe
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this
  have := congrArg (·.val) this
  simpa [alloc.vec.Vec.len] using this

/-- The other barriers' codes are not a builtin call's. -/
theorem key_ne : certcheck_mach.path_check.B_CALL_DIRECT ≠ 2#u32 ∧
    certcheck_mach.path_check.B_CALL_APPLY ≠ 2#u32 ∧
    certcheck_mach.path_check.B_SEND ≠ 2#u32 ∧
    certcheck_mach.path_check.B_CALL_FUN ≠ 2#u32 ∧
    certcheck_mach.path_check.B_MAKE_FUN ≠ 2#u32 ∧
    certcheck_mach.path_check.B_PRIM ≠ 2#u32 := by
  unfold certcheck_mach.path_check.B_CALL_DIRECT certcheck_mach.path_check.B_CALL_APPLY
    certcheck_mach.path_check.B_SEND certcheck_mach.path_check.B_CALL_FUN certcheck_mach.path_check.B_MAKE_FUN
    certcheck_mach.path_check.B_PRIM
  decide

/-- A builtin's two-word immediate, as both of the source's rows build it. -/
theorem imm_words {m f : U32} {i1 i2 : U64} {imm imm1 : alloc.vec.Vec U64} (h1 : lift (UScalar.cast .U64 m) = ok i1)
    (h2 : alloc.vec.Vec.push (alloc.vec.Vec.new U64) i1 = ok imm) (h3 : lift (UScalar.cast .U64 f) = ok i2)
    (h4 : alloc.vec.Vec.push imm i2 = ok imm1) : imm1.val = [UScalar.cast .U64 m, UScalar.cast .U64 f] := by
  obtain rfl := Result.ok_injective h1
  obtain rfl := Result.ok_injective h3
  have e := BeamcProofs.CertCheck.SubstMemo.vec_push_ok h4
  rw [BeamcProofs.CertCheck.SubstMemo.vec_push_ok h2] at e
  simpa using e

/-- **A paired `CallBif` has no failure edge**: with one the row has no symbol. -/
theorem callBif_noEdge {ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {dst : BeamcCore.Opt.ssa.ValId} {m fn : U32} {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {fail : Option BeamcCore.Opt.ssa.BlockId} {args : Slice U32} {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (h : certcheck_mach.path_check.instr_sym ar1 f (.CallBif dst m fn us fail) args = ok (s3, ar2))
    (nov : ar2.overflow = false) (bound : (absArena ar2).length < BeamcProofs.SsaSym.NONE)
    (hk : s3.kind = .Raising ∨ s3.kind = .Effect) : fail = none := by
  cases fail with
  | none => rfl
  | some e =>
    exfalso
    have ne : (BeamcProofs.SsaSym.Ext.absInstrSym s3).kind ≠ .unsupported := by
      rcases hk with hk | hk <;>
        simp [BeamcProofs.SsaSym.Ext.absInstrSym, BeamcProofs.SsaSym.Ext.absKind, hk]
    have RR : absArena ar1 <+: absArena ar2 ∧ (BeamcProofs.SsaSym.Ext.absInstrSym s3).kind = .unsupported :=
      (BeamcProofs.SsaSym.Ext.instr_sym_realizes h nov bound).2.resolve_left ne
    exact ne RR.2

set_option maxHeartbeats 1000000 in
/-- **The row whose key is `B_CALL_BIF` is a `CallBif`** on the key's operands. -/
theorem key_callBif {ins : BeamcCore.Opt.ssa.SsaInstr}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.barrier_key ins = ok (some key))
    (hop : key.1 = mach_verify.segprod.B_CALL_BIF) :
    ∃ dst m f us fail, ins = .CallBif dst m f us fail ∧
      key.2.1.val = [UScalar.cast .U64 m, UScalar.cast .U64 f] ∧ key.2.2 = us := by
  unfold certcheck_mach.path_check.barrier_key at h
  unfold mach_verify.segprod.B_CALL_BIF at hop
  cases ins
  case CallBif dst m f us fail =>
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨imm, himm, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨imm1, himm1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [BeamcProofs.SsaSym.Ext.clone_valid] at hv
    obtain rfl := Result.ok_injective hv
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    exact ⟨dst, m, f, us, fail, rfl, imm_words hi1 himm hi2 himm1, rfl⟩
  all_goals exfalso
  all_goals try exact absurd (Result.ok_injective h) (by simp)
  case Prim ds op args o =>
    cases o with
    | some _ => exact absurd (Result.ok_injective h) (by simp)
    | none =>
      dsimp only at h
      split at h
      · exact absurd (Result.ok_injective h) (by simp)
      obtain ⟨o1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases o1 with
      | none => exact absurd (Result.ok_injective h) (by simp)
      | some imm =>
        obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Option.some.inj (Result.ok_injective h)
        subst e
        exact absurd hop key_ne.2.2.2.2.2
  all_goals
    iterate 6 (try (rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h))
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    first
      | exact absurd hop key_ne.1
      | exact absurd hop key_ne.2.1
      | exact absurd hop key_ne.2.2.1
      | exact absurd hop key_ne.2.2.2.1
      | exact absurd hop key_ne.2.2.2.2.1

/-- **A `TailCallBif`'s pair is of its operands**, in an arena its operands' symbols grew (`src_term_bif`, which does
not say where that arena comes from). -/
theorem term_bif_syms {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
    {ts : ssa_sym.ssa.TermSym} {blk : BeamcCore.Opt.ssa.SsaBlock} {ma fa : U32}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.src_term ar f px ps b arm w = ok (.Exit ts, ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk) (hbif : blk.term = .TailCallBif ma fa args) :
    ∃ (uses : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (ops : alloc.vec.Vec U32)
      (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena) (imm : alloc.vec.Vec U64) (res : alloc.vec.Vec U32),
      certcheck_mach.path_check.syms ar f ps (alloc.vec.Vec.deref uses) = ok (ops, ar1) ∧
      certcheck_mach.path_check.pair_barrier ar1 f px ps (certcheck_mach.path_check.B_CALL_BIF, imm, args) w =
        ok (some res, ar', ps', w') ∧ imm.val = [UScalar.cast .U64 ma, UScalar.cast .U64 fa] := by
  have bad : ∀ {c : U8} {a : BeamcCore.Opt.ssa_sym.sym.Arena} {q : certcheck_mach.path_check.P} {d : U64},
      ok (certcheck_mach.path_check.SrcOut.Bad c, a, q, d) ≠
        ok (certcheck_mach.path_check.SrcOut.Exit ts, ar', ps', w') := fun e => by
    have e' := Result.ok_injective e
    simp at e'
  unfold certcheck_mach.path_check.src_term at h
  obtain ⟨sb, hsb, h1⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have eb : f.blocks.val[b.val] = blk := by
    rw [List.getElem?_eq_getElem lt] at hb; exact Option.some.inj hb
  obtain ⟨uses, -, h2⟩ := (bind_eq_ok _ _ _).mp h1
  obtain ⟨⟨ops, ar1⟩, hs, h3⟩ := (bind_eq_ok _ _ _).mp h2
  cases hov : ar1.overflow
  case true => exact absurd (iteB_t hov h3) bad
  have h4 := iteB_f hov h3
  obtain ⟨b1, -, h5⟩ := (bind_eq_ok _ _ _).mp h4
  cases hb1f : b1
  case true => exact absurd (iteB_t hb1f h5) bad
  have h6 := iteB_f hb1f h5
  rw [eb, hbif] at h6
  cases c1 : (arm != 0#u32)
  case true => exact absurd (iteB_t c1 h6) bad
  replace h6 := iteB_f c1 h6
  obtain ⟨b2, -, h6⟩ := (bind_eq_ok _ _ _).mp h6
  cases c2 : b2
  case false => exact absurd (iteB_f c2 h6) bad
  replace h6 := iteB_t c2 h6
  obtain ⟨_, hi1, h6⟩ := (bind_eq_ok _ _ _).mp h6
  obtain ⟨_, himm, h6⟩ := (bind_eq_ok _ _ _).mp h6
  obtain ⟨_, hi2, h6⟩ := (bind_eq_ok _ _ _).mp h6
  obtain ⟨imm1, himm1, h6⟩ := (bind_eq_ok _ _ _).mp h6
  obtain ⟨v, hv, h6⟩ := (bind_eq_ok _ _ _).mp h6
  rw [BeamcProofs.SsaSym.Ext.clone_valid] at hv
  cases Result.ok_injective hv
  obtain ⟨⟨paired, ar2, ps1, w1⟩, hpb, h6⟩ := (bind_eq_ok _ _ _).mp h6
  cases c3 : ar2.overflow
  case true => exact absurd (iteB_t c3 h6) bad
  replace h6 := iteB_f c3 h6
  cases paired with
  | none => exact absurd h6 bad
  | some res =>
    by_cases c4 : alloc.vec.Vec.len res = 1#usize
    · replace h6 := iteP_t c4 h6
      obtain ⟨_, -, h6⟩ := (bind_eq_ok _ _ _).mp h6
      obtain ⟨_, -, h6⟩ := (bind_eq_ok _ _ _).mp h6
      have e := Result.ok_injective h6
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl, rfl⟩ := e
      exact ⟨uses, ops, ar1, imm1, res, hs, hpb, imm_words hi1 himm hi2 himm1⟩
    · exact absurd (iteP_f c4 h6) bad

/-- **A `TailCallBif`'s operands are defined** where it is reached. -/
theorem term_scoped_bif {f : BeamcCore.Opt.ssa.SsaFunction} {b : Nat} {blk : BeamcCore.Opt.ssa.SsaBlock} {m fn : U32}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b, blk.instrs.val.length))
    (hb : f.blocks.val[b]? = some blk) (hbif : blk.term = .TailCallBif m fn args) :
    ∀ u ∈ args.val, DefDominates f u (b, blk.instrs.val.length) := by
  obtain ⟨us, er, hr⟩ := BeamcProofs.SsaSym.Ext.push_all_ex (alloc.vec.Vec.deref args)
    (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    (by simp [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val])
  intro u hu
  exact pterm b blk hb reach us (by rw [hbif]; unfold BeamcCore.Opt.opt.ir.term_uses; exact er) u
    (by rw [hr, BeamcProofs.Ssa.deref_val]; exact List.mem_append_right _ hu)

/-! ## The source reads its operands -/

section Source
variable {World : Type} {X : CutCtx World} {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}

/-- **A `CallBif` row that is not stuck reads its operands**, with a failure edge or without. -/
theorem callBif_reads {σ : State World} (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k) {dst : BeamcCore.Opt.ssa.ValId} {m fn : U32}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fail : Option BeamcCore.Opt.ssa.BlockId}
    (hk : sb.instrs.val[k]? = some (.CallBif dst m fn args fail))
    (nc : NoCaughtEdge X.f X.base (.CallBif dst m fn args fail))
    (ns : FullSsa.step X.runtime X.code σ ≠ .stuck) :
    ∃ vs, (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs := by
  cases hr : (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) with
  | some vs => exact ⟨vs, rfl⟩
  | none =>
    exfalso
    cases fail with
    | none =>
      apply ns
      rw [BeamcProofs.CertCheck.BifReturn.step_callBif rows hb md pc hk]
      simp only [execTerm, hr]
    | some e =>
      obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
      obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
      obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
      obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
      have nc' : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base e = none := nc
      simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        nc', BeamcProofs.Opt.Extracted.CoreToFullSsa.bifFailure, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at lowered
      obtain ⟨fl, -, rfl⟩ := lowered
      apply ns
      rw [step_at (by rw [md, pc]; exact hcode k _ hrw)]
      simp only [exec, execPrim, hr]

/-- **A `TailCallBif` that is not stuck reads its operands.** -/
theorem tailBif_reads {σ : State World} (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length) {m fn : U32}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (hbif : sb.term = .TailCallBif m fn args)
    (ns : FullSsa.step X.runtime X.code σ ≠ .stuck) :
    ∃ vs, (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs := by
  cases hr : (args.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) with
  | some vs => exact ⟨vs, rfl⟩
  | none =>
    exfalso
    apply ns
    rw [BeamcProofs.CertCheck.BifReturn.step_tailBif rows hb md pc hbif]
    simp only [execTerm, hr]

end Source

/-! ## At the call -/

/-- **The source at its row of the call** of the builtin `(m, fn)`, whose arguments `vs` its registers hold: a
`CallBif` without a failure edge, its destination a term, or a `TailCallBif`. -/
inductive BifRow {World : Type} (X : CutCtx World) (σ : State World) (m fn : U32) (vs : List FullVal) : Prop
  | row {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {dst : BeamcCore.Opt.ssa.ValId}
      {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
      (code : RowsAt X.names X.code X.m X.f X.base X.entry X.link b) (hb : X.f.blocks.val[b]? = some sb)
      (hk : sb.instrs.val[k]? = some (.CallBif dst m fn us none))
      (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
      (reads : (us.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs)
      (ty : X.f.val_types.val[dst.val]? = some .Term)
  | tail {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
      (code : RowsAt X.names X.code X.m X.f X.base X.entry X.link b) (hb : X.f.blocks.val[b]? = some sb)
      (hbif : sb.term = .TailCallBif m fn us)
      (pc : σ.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length)
      (reads : (us.val.map (operand X.entry)).mapM (Operand.read σ.frame.regs) = some vs)

variable {World : Type} {X : CutCtx World} {c : Nat} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
  {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
  {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}

set_option maxHeartbeats 1000000 in
/-- **The pair at the machine's builtin call**: the source runs silently to its row of the builtin the barrier names,
and the argument words represent the values it reads there.
`hi`, `hte`: the target walk stops at the call's barrier and takes it (`CallMove.barrier_of_src`); `hseen`: the machine
is read as it is (not yet past a tail call's arguments); `hres`, `nn`: the barrier's arguments are the step's nodes
`xs`, resolved; `words`: what they hold. -/
theorem bif_pair (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hopE : op = mach_verify.segprod.B_CALL_BIF)
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT) (hseen : seen X W ci σt y = σt)
    (fa : Facts ar)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar)) (lk : X.LinkOk) (lf : X.LitFacts)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    {sigs : Sigs} (wf : WfTyped sigs X.f)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    {xs : Slice U32}
    (hres : certcheck_mach.resolve_all y.1 y.2.1 xs = ok (args, ar, st))
    (nn : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) {argWord : Nat → BitVec 64}
    (words : ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState},
      BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState σt.m) ar st E ρ φ → E.ctx = pin.ctx → E.spEntry = pin.sp →
        ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j) :
    ∃ (σ1 : State World) (tr1 : BeamcProofs.Spec.Trace) (m fn : U32) (vs : List FullVal),
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] ∧ ProcKeep σs σ1 ∧ σ1.currentModule = X.m ∧
      AtBarrier X.f X.base σ1 ∧ BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1 ∧
      imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 fn] ∧ BifRow X σ1 m fn vs ∧
      -- a paired result of the barrier is the row's destination (SRC-ROW-AT-DST), so a term
      (SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false →
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term) ∧
      ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) vs := by
  obtain ⟨Zn, vn, npin, coh, zin, ⟨-, -, -, -, mvi⟩, -, ⟨-, al⟩, src, -⟩ := hb
  rw [hseen] at coh
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have hep : st.epoch = y.2.1.epoch := by
    have ev := BeamcProofs.CertCheck.WalkRecord.iter_evEp R hi (.inr (fun k hk => by cases hk))
      (.inr ⟨.inl hy, rfl⟩)
    rcases ev with ⟨⟨-, k, hk⟩, -⟩ | ⟨-, h⟩
    · cases hk
    · exact UScalar.eq_of_val_eq h
  have preY : y.1.nodes.val <+: ar.nodes.val :=
    rtg_grow R gcG (b := ((ar, st, cur, certcheck_mach.Ev.Barrier step op imm args, false), psT))
      (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)
  obtain ⟨_, _, arS0, psS0, wS0, fo, arE, psE, wE, hs, hwalk, hbad, -⟩ := src_walk_of_accepted hA
  obtain ⟨-, -, ⟨p1, p2⟩, hnb0, ⟨res, hbar⟩, hrec⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  have hlt := (List.getElem?_eq_some_iff.mp hbar).1
  rcases src arS0 psS0 wS0 hs with ⟨b0, k0, arS, psS, Es, sy, hnp, hmod, hpcσ, env, envT, hlit, hnames,
    ⟨link, vin⟩, pend, eps, reach, safe⟩ |
    ⟨-, -, -, -, -, -, psS, -, -, -, -, -, -, -, -, -, -, -, g5, g6, -, -, -, g10, -⟩
  swap
  · exfalso
    have hbars : psS.bars = psS0.bars := congrArg (·.1) g10
    rw [hbars] at g6
    omega
  have S := stat Es envT hlit hnames
  obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma pi ar0 w0)
    (Vw := ViewFacts X.f Zn npin y.1 y.2.1) hep al preY hlit hnames
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, h1, h2, h5, hn, st1, er1, at1, coh1, frz, pk⟩ :=
    barrier_ready R gcG hA ht hy hpc hsg hi hte
      (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) coh fa side aliveLt nnv
      BeamcProofs.CertCheck.BootShape.termLane hs sy hnp hmod hpcσ env S link eps reach safe
      (typed_of_accepted hA _ _ _ hs _ _ _ _ sy)
  -- the record at the row
  obtain ⟨-, p3, logZ, curZ⟩ := src_sync_facts hA hs
    (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 h2) hnb0 (by omega)
  have heldZ := src_sync_held hA hs (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 h2) hnb0 (by omega)
  have nov0 := (src_sync_facts_of hA hs (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 h2) hnb0
    (fun _ _ => by omega)).2.2.2.2.1
  have hbz : z.2.1.bars.val[z.2.1.next_bar.val]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
  have resEq : SegFwd X.segs.val[ci.val] → ∀ tr, PathTrace X pi ci tr → ar2.overflow = false →
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results = res := by
    intro sf tr ct no2 bar hbT
    obtain ⟨-, res1, r1, r2, -⟩ := tgt_bar_pend R gcG ht hs hpc hsg sf ct hi hte no2 p2
    rw [r2] at hbT
    cases Option.some.inj hbT
    rw [hbar] at r1
    exact (congrArg (·.results) (Option.some.inj r1)).symm
  have ns := safeFrom_now at1.safe
  have ia : InArena (y.1, y.2.1) :=
    (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R gcG ht (.inl hy)
      (BeamcProofs.CertCheck.Walk.facts_back (BeamcProofs.CertCheck.CovIter.sstep_resolveAll R hres).1 fa)).1
  -- a pair whose operands the source reads
  have fin : ∀ {a2 a : BeamcCore.Opt.ssa_sym.sym.Arena} {q : certcheck_mach.path_check.P} {w1 w2 : U64}
      {rr : alloc.vec.Vec U32} {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
      {vs : List FullVal},
      certcheck_mach.path_check.pair_barrier a2 X.f X.cert.paths.val[pi.val] z.2.1 key w1 = ok (some rr, a, q, w2) →
      EndFacts X.f X.linked a → Fr z.1 a2 → (∀ u ∈ key.2.2.val, DefDominates X.f u (b', z.2.2.2.1.val)) →
      AllTy X.f key.2.2.val .Term →
      (key.2.2.val.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = some vs →
      ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) vs := by
    intro a2 a q w1 w2 rr key vs hpb fF Fa dom ty reads
    have bd : (absArena a).length < BeamcProofs.SsaSym.NONE := by
      simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
      have := fF.2.1; omega
    have nova : a.overflow = false := fF.1.2.2.1
    have Fc : Fr a2 a := BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb
    obtain ⟨nov2, pc2⟩ := fr_down Fc nova bd
    have bd2 : (absArena a2).length < BeamcProofs.SsaSym.NONE := Nat.lt_of_le_of_lt pc2.length_le bd
    have p02 : absArena z.1 <+: absArena a2 := Fa.2 nov2 bd2
    have preA : ar.nodes.val <+: a.nodes.val :=
      ((p1.trans p2).trans p3).trans (ext_prefix (p02.trans pc2))
    have preS : arS.nodes.val <+: a.nodes.val := ext_prefix ((frz.trans (Fa.trans Fc)).2 nova bd)
    have env2 := envDenote_prefix at1.env p02
    obtain ⟨E, Ew, ρ0, ρ, φ, hP, cohE, old, vle, snd, mvs⟩ := bar_val coh1 fa preA fF
      BeamcProofs.CertCheck.BootShape.termLane side aliveLt envT hnames.2
      (fun j t v hj h => (ValLinkV.grow preS vin link).1 j t v (lt_of_lt_of_le hj preA.length_le) h)
      (heapTop_at (kept_stop R gcG ht hpc hsg hi (fun _ h => by cases h) fa) zin hreg al8)
    obtain ⟨-, -, rec3⟩ := id (hrec z.2.1 logZ)
    obtain ⟨bar2, hb2, runs⟩ := SameArgs.pair_barrier_runs hpb
    rw [hbz] at hb2
    cases hb2
    obtain ⟨bar3, hb3, hlen⟩ := pair_barrier_len hpb
    rw [hbz] at hb3
    cases hb3
    have hlen : args.val.length = key.2.2.val.length := hlen
    have tys : List.Forall₂ (TyIs X.f) key.2.2.val (List.replicate key.2.2.val.length .Term) := by
      rw [List.forall₂_iff_get]
      refine ⟨by simp, fun j h1 h2 => ?_⟩
      have h := ty _ (List.getElem_mem h1)
      simpa using h
    obtain ⟨l1, l2, key2⟩ := args_of_runs runs nova bd env2 dom envT fF.2.2.1 tys
      (fun alv ls ha hls => snd alv ls (rec3 alv ha) ((hrec z.2.1 logZ).1 ls hls)) vle
      (mvs z.2.1 (recAt_barrier R gcG ht hy hs hpc hsg hi hte coh1.1 nov0 heldZ)
        (past_stop R hi (fun _ h => by cases h) hep mvi hs fF (p3.trans (ext_prefix (p02.trans pc2))) heldZ envT hlit
          hnames fun j t v hj h => (ValLinkV.grow preS vin link).1 j t v
            (lt_of_lt_of_le hj (preY.trans preA).length_le) h)) reads
    rw [List.length_replicate] at l1
    have l2 : vs.length ≤ args.val.length := l2
    unfold ArgsRepr
    rw [List.forall₂_iff_get]
    refine ⟨by simp; omega, fun j h1 h3 => ?_⟩
    have hj : j < args.val.length := by simpa using h1
    have k2 := key2 j (by simp; omega) hj h3
    rw [old _ (RetWords.resolveAll_lt R hres ia fa.2.2.1 fa.1 j hj (nn j hj)),
      words cohE hP.1.1.2.2 hP.1.1.2.1 j hj, List.getElem_replicate] at k2
    change FullRepr (heapView X.arch X.prog σt) (argWord j) vs[j] at k2
    simpa using k2
  rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, arm, ts, a', q', w', m, fn, bargs, hterm, hst, -⟩
  · -- a `CallBif` row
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
    obtain ⟨blk, ins, uses, argsv, a1, hbk, hins, huses, hsy, -, -, hedge, s3, a2, hsym, nov2, hkind, key, psp, a3,
      rr, hkey, hpb, -, hlen, hbind⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_barrier hrow (fun e => by rw [e] at hq; omega)
    rw [hbu, hsb] at hbk
    cases hbk
    obtain ⟨bar, hb1, hbop, hbimm⟩ := pair_barrier_op hpb
    rw [hbz] at hb1
    cases hb1
    obtain ⟨dst, m, f, us, fail, rfl, hkimm, hkus⟩ := key_callBif hkey (hbop.symm.trans hopE)
    obtain rfl : a = a3 := by
      cases hbind with
      | results _ _ e => exact e
      | send h => cases h
    have bd : (absArena a).length < BeamcProofs.SsaSym.NONE := by
      simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
      have := fF.2.1; omega
    have nova : a.overflow = false := fF.1.2.2.1
    have Fc : Fr a2 a := BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb
    have bd2 : (absArena a2).length < BeamcProofs.SsaSym.NONE :=
      Nat.lt_of_le_of_lt (Fc.2 nova bd).length_le bd
    have Fz : Fr arz a2 := (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
      (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym)
    have preA : ar.nodes.val <+: a.nodes.val :=
      ((p1.trans p2).trans p3).trans (ext_prefix ((Fz.trans Fc).2 nova bd))
    obtain ⟨hd0, -, -, -⟩ := BeamcProofs.SsaSym.Ext.bar_row_dests hsym nov2 bd2 hkind hkey
    obtain rfl : fail = none := callBif_noEdge hsym nov2 bd2 hkind
    have hres1 : rr = res := by
      obtain ⟨bar, hb1, e, -⟩ := pair_barrier_shape hpb
      rw [hbz] at hb1
      cases hb1
      exact e
    have ty := SameArgs.callBif_types wf hsb hins
    have resTy : ∀ r ∈ rr.val, ∀ u, ar.nodes.val[r.val]? = some (.Val u) →
        X.f.val_types.val[u.val]? = some .Term := by
      intro r hr u hu
      cases hbind with
      | send h => cases h
      | results _ _ _ dst1 =>
        have hd0 : s3.defs.val.map (·.1) = [dst] := hd0
        have l : 1 = rr.val.length := by
          have h := congrArg List.length hd0
          rw [List.length_map] at h
          exact h.symm.trans hlen
        obtain ⟨x, ex⟩ := List.length_eq_one_iff.mp l.symm
        rw [ex] at hr
        obtain rfl := List.mem_singleton.mp hr
        have h := dst1 dst r hd0 ex
        rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? preA hu] at h
        cases h
        exact ty.1
    have rows := S.rows b' (List.getElem?_eq_some_iff.mp hsb).1
    have dom : ∀ u ∈ us.val, DefDominates X.f u (b', k.val) :=
      BeamcProofs.SsaSym.Ext.row_scoped S.pscope at1.reach hsb hins huses
    obtain ⟨vs, reads⟩ := callBif_reads rows hsb at1.md at1.pc hins
      (BeamcProofs.SsaSym.Ext.noCaught_of_edge hedge) ns
    subst hkus
    refine ⟨σ1, tr1, m, f, vs, st1, er1, pk, at1.md, ⟨b', sb, hsb, .inl ⟨k.val, _, key, hins, at1.pc, hkey⟩⟩,
      at1.safe, hbimm.trans hkimm, .row rows hsb hins at1.pc reads ty.1, fun sf tr ct no2 bar hbT r hr => ?_,
      fin hpb fF Fz dom ty.2 reads⟩
    rw [resEq sf tr ct no2 bar hbT, ← hres1] at hr
    exact resTy r hr
  · -- a `TailCallBif`: the src walk ends there
    have hsb : X.f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
    have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
      intro he
      have := h2.blk
      rw [he] at this; simp at this
    have nb : ∀ e, fo ≠ .Bad e := by
      intro e he
      have := hbad e he
      subst this
      exact src_walk_nv hwalk he
    obtain ⟨biE, gE, chE, last⟩ := src_walk_trace hwalk nb hne
    obtain ⟨e1, -⟩ := walk_exit_tail (rtg_to_last h1 chE last) last nb h2 hidx hterm hst
    simp only at e1
    subst e1
    have fF := end_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalk
    obtain ⟨uses, ops, a2, kimm, rr, hsy, hpb, hkimm⟩ := term_bif_syms hst hsb hterm
    have reach' : BeamcProofs.Opt.Extracted.Sroa.PReach X.f (b', sb.instrs.val.length) := hidx ▸ at1.reach
    have dom := term_scoped_bif S.pterm reach' h2.hsb hterm
    have rows := S.rows b' (List.getElem?_eq_some_iff.mp h2.hsb).1
    have pcT : σ1.frame.point.pc = blockPc X.f X.base b' + sb.instrs.val.length := by rw [← hidx]; exact at1.pc
    obtain ⟨vs, reads⟩ := tailBif_reads rows h2.hsb at1.md pcT hterm ns
    have Fz : Fr z.1 a2 := BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy
    have bd : (absArena arE).length < BeamcProofs.SsaSym.NONE := by
      simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
      have := fF.2.1; omega
    have preA : ar.nodes.val <+: arE.nodes.val := ((p1.trans p2).trans p3).trans
      (ext_prefix ((Fz.trans (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb)).2 fF.1.2.2.1 bd))
    obtain ⟨bar, hb1, -, hbimm⟩ := pair_barrier_op hpb
    rw [hbz] at hb1
    cases hb1
    refine ⟨σ1, tr1, m, fn, vs, st1, er1, pk, at1.md, ⟨b', sb, h2.hsb, .inr ⟨pcT, m, fn, bargs, hterm⟩⟩, at1.safe,
      hbimm.trans hkimm, .tail rows h2.hsb hterm pcT reads, fun sf tr ct no2 bar hbT r hr u hu => ?_,
      fin hpb fF Fz (by rw [hidx]; exact dom) (SameArgs.tailBif_types wf h2.hsb hterm) reads⟩
    -- the pair's one result is a node of the target's own
    exfalso
    obtain ⟨_, _, res', r', hp', hr', -⟩ := BeamcProofs.SsaSym.Ext.src_term_bif hst hsb hterm
    have e' : res' = res := by
      obtain ⟨bar, hb1, e, -⟩ := pair_barrier_shape hp'
      rw [hbz] at hb1
      cases hb1
      exact e
    have one : bar.results.val = [r'] := by
      rw [resEq sf tr ct no2 bar hbT, ← e']
      exact hr'
    obtain ⟨n, hf⟩ := tail_fresh R gcG hA ht hpc hsg sf ct hi hte no2 hs h1 h2 hidx hterm hst hn bar r' hbT one
    rw [one] at hr
    obtain rfl := List.mem_singleton.mp hr
    rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? preA hu] at hf
    cases hf

/-- `bif_pair`'s argument words alone. -/
theorem bif_vals (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hopE : op = mach_verify.segprod.B_CALL_BIF)
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT) (hseen : seen X W ci σt y = σt)
    (fa : Facts ar)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar)) (lk : X.LinkOk) (lf : X.LitFacts)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    {sigs : Sigs} (wf : WfTyped sigs X.f)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    {xs : Slice U32}
    (hres : certcheck_mach.resolve_all y.1 y.2.1 xs = ok (args, ar, st))
    (nn : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) {argWord : Nat → BitVec 64}
    (words : ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState},
      BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState σt.m) ar st E ρ φ → E.ctx = pin.ctx → E.spEntry = pin.sp →
        ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j) :
    ∃ vs, ArgsRepr (heapView X.arch X.prog σt) ((List.range args.val.length).map argWord) vs := by
  obtain ⟨_, _, _, _, vs, -, -, -, -, -, -, -, -, -, h⟩ := bif_pair R gcG hA ht hpc hsg hi hte hopE hb hseen fa
    nnv lk lf stat wf hreg al8 hres nn words
  exact ⟨vs, h⟩

end BeamcProofs.CertCheck.BifVals

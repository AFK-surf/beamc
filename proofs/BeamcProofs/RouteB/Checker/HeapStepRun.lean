import BeamcProofs.CertCheck.InArenaWalk
import BeamcProofs.CertCheck.SegprodGoto
import BeamcProofs.RouteB.Checker.CutAhead
import BeamcProofs.RouteB.Checker.CutGuardOf
import BeamcProofs.RouteB.Checker.CutStepGlue
import BeamcProofs.RouteB.Checker.HeapWalk
import BeamcProofs.RouteB.Checker.MidState
import BeamcProofs.RouteB.Checker.WalkStore

/-!
# The heap register's move at a local step, and its bound along a run (HEAP-BUMP-8, CUT-HEAP-BUMP; P3)

`HeapMove` / `HeapWalk` say how an accepted walk step moves the machine's heap register. Here a machine step is
matched with the walk's step, from the walk invariant at the state before it (`CutInv.InvBody`):

* `one_op_data` / `data_step`: a data op's call pushes nothing itself, so the walk's current step there is the
  infallible step the call returned;
* `machStep_data`: a local step that changes a register is a data op's (not `CmpRI`): `Label`, `Jmp`,
  `Jcc` and the compares keep all of them;
* `data_current`: so where `TgtPc` holds, the op of such a step is the one of the walk's current call, with
  `CutInv.seen` the machine itself (`seen_data`);
* `heapMoves_of_invBody`: `HeapRun.HeapMoves` at every local step from a state where `InvBody` holds, which is
  `RunGuard.moves_of_walk`'s premise `loc` there. Inside a cold stub or a resolver's call no walk step holds; those
  states are not covered.

And the first hop's bound (`HeapRegOkAt`) is no second fact of the walk: the state after a local step is one more state
of the run, where the regions are apart (`heapRegOkAt_of_here`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.HeapStepRun

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.RegsIn
open BeamcProofs.CertCheck.SegprodTrace (Call OriginAt skel uncurry_eq)
open BeamcProofs.CertCheck.SegprodDispatch (DataOp OpPrem segSound_step_full)
open BeamcProofs.CertCheck.Walk (Facts SegWF)
open BeamcProofs.CertCheck.WalkNext (Fine iter_writes)
open BeamcProofs.CertCheck.InArenaWalk (heapReg_tgtAt)
open BeamcProofs.RouteB.Checker.HeapRun (HeapMoves)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.CutAhead (HeapRegOkAt)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top

variable {World : Type}

/-! ## A data op's call -/

/-- Every result of `x` has the producer `p`. -/
def Keep {α β : Type} (p : mach_verify.segprod.Prod) (x : Result (α × mach_verify.segprod.Prod × β)) : Prop :=
  ∀ r q t, x = ok (r, q, t) → q = p

theorem keep_ok {α β : Type} {p : mach_verify.segprod.Prod} (r : α) (t : β) :
    Keep p (Result.ok (r, p, t)) := fun _ _ _ h => (BeamcProofs.CertCheck.SegprodTrace.ok_snd h).symm

theorem keep_bind {α β γ : Type} {p : mach_verify.segprod.Prod} {x : Result γ}
    {f : γ → Result (α × mach_verify.segprod.Prod × β)} (h : ∀ a, Keep p (f a)) : Keep p (x >>= f) := by
  intro r q t e
  obtain ⟨a, -, e⟩ := (bind_eq_ok _ _ _).mp e
  exact h a r q t e

/-- **A data op's call leaves the producer as it was**, whatever it returns. -/
theorem one_op_data {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {op : beamc_core.mach.MachOp} {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) (dat : DataOp op) : p' = p := by
  obtain ⟨cov, nE, nX⟩ := dat
  revert h
  refine fun h => (?_ : Keep p _) _ _ _ h
  clear h
  cases op <;>
    first
    | exact (cov : False).elim
    | exact absurd rfl (nE _)
    | exact absurd rfl (nX _)
    | (clear cov nE nX
       unfold mach_verify.segprod.one_op
       dsimp only
       repeat' (first
         | with_reducible exact keep_ok _ _
         | (with_reducible_and_instances refine keep_bind fun _ => ?_)
         | (refine keep_bind fun _ => ?_)
         | (simp only [uncurry_eq])
         | split
         | (dsimp only)))

/-- **The walk's step at a data op's call** is the one the call returned: its writes, no failure condition. -/
theorem data_step {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) (dat : DataOp c.op)
    {arF : BeamcCore.Opt.ssa_sym.sym.Arena} {j : Nat} {a : opt_verify.seg.SymStep} (o : OriginAt c arF j a) :
    ∃ kind, c.r = .Ok (.Step kind a.writes) ∧ skel kind = skel a.kind ∧ a.fails = ssa_sym.sym.NONE ∧
      BeamcProofs.CertCheck.AddSound.Grows c.arA arF := by
  cases o with
  | @stepped kind ws hr _ same pre =>
    obtain ⟨k, w, f, -⟩ := same
    have hw : ws = a.writes := w
    subst hw
    exact ⟨kind, hr, k, f.symm.trans (by
      show opt_verify.seg.NONE = ssa_sym.sym.NONE
      unfold opt_verify.seg.NONE ssa_sym.sym.NONE; rfl), pre⟩
  | inCall lo hb _ _ =>
    exfalso
    rw [one_op_data c.eq dat] at hb
    have := (List.getElem?_eq_some_iff.mp hb).1
    omega

/-- **An infallible `Float` step leaves the walk running** (beside `WalkNext.iter_writes`): it is no event. -/
theorem iter_float_run {s : opt_verify.seg.Segment} {choices : Slice U32} {y z : WState} {stp : opt_verify.seg.SymStep}
    (h : Iter s choices y z) (fz : Fine z) (hr : y.2.2.2.2 = true) (hs : s.steps.val[y.2.2.1.step.val]? = some stp)
    (hk : stp.kind = .Float) (hf : stp.fails = ssa_sym.sym.NONE) : z.2.2.2.2 = true := by
  obtain ⟨ar, st, cur, ev, run⟩ := y
  obtain ⟨ar', st', cur', ev', run'⟩ := z
  dsimp only at hr hs ⊢
  subst hr
  have bad : ∀ {k : U8}, ev' = certcheck_mach.Ev.Bad k → run' = false → k ≠ opt_verify.VALID → False := by
    intro k e1 e2 hk
    rcases fz with h | h
    · rw [show run' = true from h] at e2; cases e2
    · rcases h k with h | h
      · exact h e1
      · exact hk h
  unfold Iter at h
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte] at h
  split at h
  · have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact (bad e.2.2.2.1.symm e.2.2.2.2.symm (by unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide)).elim
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact (bad e.2.2.2.1.symm e.2.2.2.2.symm (by unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide)).elim
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨stp', hstp', h⟩ := (bind_eq_ok _ _ _).mp h
  have hs' := step_at hi2 hstp'
  obtain rfl : stp = stp' := Option.some.inj (hs.symm.trans hs')
  rw [hk] at h
  have hb : (stp.fails != ssa_sym.sym.NONE) = false := by simp [hf]
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | true =>
    have e := Result.ok_injective h
    simp only [↓reduceIte, ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact e.2.2.2.2.symm
  | false =>
    have e := Result.ok_injective h
    simp only [Bool.false_eq_true, ↓reduceIte, ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact (bad e.2.2.2.1.symm e.2.2.2.2.symm (by unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)).elim

/-! ## The op of a step that changes a register -/

/-- **A local step that changes a register is a data op's**, and no `CmpRI`'s. -/
theorem machStep_data {ops : List beamc_core.mach.MachOp} {m m' : MState} (h : MachStep ops m m') {r : Nat}
    (ne : m'.regs r ≠ m.regs r) :
    ∃ op, ops[m.pc]? = some op ∧ DataOp op ∧ ∀ a i, op ≠ .CmpRI a i := by
  cases h <;>
    first
    | exact absurd rfl ne
    | (refine ⟨_, by assumption, ?_, ?_⟩
       · exact ⟨trivial, fun _ => nofun, fun _ => nofun⟩
       · exact fun _ _ => nofun)

/-- `NOPOS`, the label table's "no position", is past every op. -/
theorem nopos_val : mach_verify.segprod.NOPOS.val = Usize.max := by
  unfold mach_verify.segprod.NOPOS
  first
    | (simp [core.num.Usize.MAX]; done)
    | (simp [core.num.Usize.MAX, UScalar.max_USize_eq]; done)
    | scalar_tac

/-- **Where the walk's position holds, a data op (no `CmpRI`) at the pc is the current call's**, at the call's
stack offset. At a branch's edge (`CutInv.EdgeAt`) the machine is at an entry of the label table, a `Label`
(`CallOk.pb`), so at no data op. -/
theorem data_current {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Std.Usize}
    {σt : MachEv.State World} {y : WState} (h : TgtPc X W pin ci σt y) {op : beamc_core.mach.MachOp}
    (hop : W.mf.ops.val[σt.m.pc]? = some op) (dat : DataOp op) (ncmp : ∀ a i, op ≠ .CmpRI a i) :
    ∃ (hs : ci.val < X.segs.val.length) (c : Call W.mf W.sigs W.atoms),
      X.prog.funcs[σt.func]? = some W.mf.ops.val ∧
      BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF
        (W.C ci) ∧
      W.C ci y.2.2.1.step.val = some c ∧ c.op = op ∧
      σt.m.regs c.pB.ri.ctx.val = pin.ctx ∧ σt.m.regs c.pB.ri.sp.val = pin.sp + c.sp.bv := by
  obtain ⟨hf, hs, c, d, hfn, hI, hc, ha, hctx, hsp, -⟩ := h
  have hfn' : X.prog.funcs[σt.func]? = some W.mf.ops.val := by rw [hf]; exact hfn
  have at_op : ∀ c' : Call W.mf W.sigs W.atoms, σt.m.pc = c'.pos.val → c'.op = op := fun c' hp => by
    have e := c'.atOp
    rw [← hp, hop] at e
    exact (Option.some.inj e).symm
  obtain ⟨cov, nE, nX⟩ := dat
  rcases ha with ⟨ha, -⟩ | tl | ed
  · generalize hx : (σt.m.pc, d) = x at ha
    cases ha with
    | refl =>
      have hp : σt.m.pc = c.pos.val := congrArg Prod.fst hx
      have hd : d = c.sp := congrArg Prod.snd hx
      subst hd
      exact ⟨hs, c, hfn', hI, hc, at_op c hp, hctx, hsp⟩
    | goto ca hx' hr np lp rest =>
      exfalso
      have e := at_op ca (congrArg Prod.fst (hx.trans hx'.symm))
      rcases BeamcProofs.CertCheck.SegprodTrace.goto_op ca hr with
        ⟨l, h⟩ | ⟨l, h⟩ | ⟨_, l, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [e] at h <;> subst h
      · exact cov
      · exact cov
      · exact cov
      · exact cov
      · exact ncmp _ _ rfl
  · exfalso
    have hop' : X.prog.opAt σt.func σt.m.pc = some op := by
      unfold MachEv.Prog.opAt; rw [hfn']; exact hop
    rcases BeamcProofs.RouteB.Checker.MidState.tailAt_op hfn' tl with ⟨n, h⟩ | ⟨r, h⟩
    · exact nX n (Option.some.inj (hop'.symm.trans h))
    · obtain rfl := Option.some.inj (hop'.symm.trans h)
      exact cov
  · exfalso
    obtain ⟨-, -, cond, l, l', -, -, hpc⟩ := ed
    rcases (hI.ok _ _ hc).pb.1.labOk l' with h | ⟨l2, h⟩
    · have lt := (List.getElem?_eq_some_iff.mp hop).1
      have le : W.mf.ops.val.length ≤ Usize.max := W.mf.ops.property
      rw [hpc, h, nopos_val] at lt
      omega
    · rw [← hpc, hop] at h
      obtain rfl := Option.some.inj h
      exact cov

/-- **At a data op the walk reads the machine as it is** (`WalkStore.seen_store` for every data op). -/
theorem seen_data {X : CutCtx World} {W : SegCalls} {ci : Std.Usize} {σ : MachEv.State World} {y : WState}
    {c : Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some c) (dat : DataOp c.op) :
    seen X W ci σ y = σ := by
  refine if_neg fun ⟨c', hc', t, _⟩ => ?_
  rw [hc] at hc'
  obtain rfl := Option.some.inj hc'
  obtain ⟨-, func, k, l, n, -, hcall, -⟩ := t
  rw [hcall] at dat
  exact dat.1

/-! ## The heap register's move at one local step -/

/-- **HEAP-BUMP-8 at a local step from a state where the walk's invariant holds**: the step keeps the machine's
heap register, or it is the current step of the walk, whose write the checker accepted
(`HeapMove.applyWrites_heapWord`). It is the premise `loc` of `RunGuard.moves_of_walk` at such a state.

It speaks of this one state and its next step only: no premise reads a later state or another run, so the induction
along a run (LV's `moves`) may use it at its last step. `here` is what that induction gives at the state.

Named premises, each of the walk at this step: `it` / `fz` (the accepted path's iteration), `swf`
(`segWF_of_check_segment`), `fa` / `fa'` (`Facts` of the walk's arenas, from the path's end) and `nnv`, both asked
after the step only where the walk still runs (`iter_float_run`), `cmp` (the
epoch's writes fit 32 bits, TERMCMP-COUNT-U32; the rest of `CmpAt` is `InvBody`'s `SlotMem`), `prem` (`OpPrem`, #2077;
asked only where the machine is at the current call's op, not at one the producer goes over before it), and `gW` (the
walk's arena grew from the producer's). -/
theorem heapMoves_of_invBody {X : CutCtx World} {eC : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : FullMachine.State World}
    {σt : MachEv.State World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {y z : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {i : Nat} {arch : Arch}
    (hb : InvBody X eC pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (hT : TgtAt X pi ci ar0 w0 i y psT lits) (run : y.2.2.2.2 = true)
    (hn : X.abi.heap_reg ≠ ssa_sym.sym.NONE) (hreg : X.abi.heap_reg.val = arch.heapReg)
    (here : HeapRun.HeapHere arch X.mabi σt)
    {choices : Slice U32}
    (it : ∀ h : ci.val < X.segs.val.length, Iter X.segs.val[ci.val] choices y z) (fz : Fine z)
    (gW : BeamcProofs.CertCheck.AddSound.Grows W.arF y.1)
    (fa : Facts y.1) (fa' : z.2.2.2.2 = true → Facts z.1)
    (nnv : z.2.2.2.2 = true → y.1.nodes.val <+: z.1.nodes.val →
      BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena z.1))
    (swf : ∀ (h : ci.val < X.segs.val.length) stp,
      X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some stp →
        SegWF (wArena y.1) (alloc.vec.Vec.deref stp.writes))
    (cmp : ∀ (h : ci.val < X.segs.val.length) stp,
      X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some stp →
        BeamcProofs.CertCheck.TermCmpSubst.CmpWrites (wArena y.1) (alloc.vec.Vec.deref stp.writes).val →
          y.2.1.mem.val.length < 4294967296)
    {ops : List beamc_core.mach.MachOp} {m' : MState} (hops : X.prog.funcs[σt.func]? = some ops)
    (step : MachStep ops σt.m m')
    (prem : ∀ c, W.C ci y.2.2.1.step.val = some c → DataOp c.op →
      ops[σt.m.pc]? = some c.op → ∀ E,
      BeamcProofs.CertCheck.Walk.WalkEnv eC pin.sp pin.ctx X.syms E → OpPrem W.mf c.pB c.op E ops σt.m m') :
    HeapMoves arch X.mabi σt { σt with m := m' } := by
  by_cases keep : m'.regs arch.heapReg = σt.m.regs arch.heapReg
  · exact .inl keep
  obtain ⟨Zn, vn, npin, co, zi, ⟨-, -, slot, -⟩, -, -, -, tp⟩ := hb
  obtain ⟨op, hop, dat, ncmp⟩ := machStep_data step keep
  have hfn : X.prog.funcs[σt.func]? = some W.mf.ops.val := by
    obtain ⟨hf, _, _, _, h, -⟩ := id tp
    rw [hf]; exact h
  obtain rfl : ops = W.mf.ops.val := Option.some.inj (hops.symm.trans hfn)
  obtain ⟨hs, cl, -, hI, hc, hclop, hctx, hsp⟩ := data_current tp hop dat ncmp
  rw [← hclop] at dat
  rw [seen_data hc dat] at co
  obtain ⟨cl', hc', o, -⟩ := hI.get _ _ (List.getElem?_eq_getElem (hI.lt hc))
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have hj := hI.lt hc
  have hstp := List.getElem?_eq_getElem hj
  generalize X.segs.val[ci.val].steps.val[y.2.2.1.step.val] = stp at o hstp
  obtain ⟨kind, hcr, hk, hf, gr⟩ := data_step cl dat o
  have sw := swf hs stp hstp
  have no : W.arF.overflow = false := by
    cases ho : W.arF.overflow
    · rfl
    · have := gW.2 ho
      rw [fa.2.2.1] at this
      cases this
  obtain ⟨wf, -, -, sm, -⟩ := id fa
  have out := fun {Zn} E ρ φ (hcoh : BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState σt.m) y.1 y.2.1 E ρ φ)
      (hP : BeamcProofs.CertCheck.Walk.WalkEnv eC pin.sp pin.ctx X.syms E) =>
    segSound_step_full cl hcr dat ⟨wf, sm, hcoh.pv⟩ (gr.1.trans gW.1)
      (BeamcProofs.CertCheck.SegprodSound.ovf_of_grows gr no) sw (prem cl hc dat (by rw [hop, hclop]) E hP)
      ⟨hctx.trans hP.1.2.2.symm, by rw [hsp, hP.1.2.1]⟩
  have hak : stp.kind = .Float := by
    obtain ⟨-, -, -, -, E, ρ, φ, hcoh, -, -, -, -, -, -, -, -, -, -, hP⟩ := id co
    rw [(out E ρ φ hcoh hP.1).1] at hk
    generalize stp.kind = k at hk
    cases k <;> simp [skel] at hk ⊢
  have hw := iter_writes (it hs) fz run hstp hak hf
  have rz := iter_float_run (it hs) fz run hstp hak hf
  have nnv := nnv rz (BeamcProofs.CertCheck.Walk.applyWrites_grows (Reads.ofState σt.m) hw).1
  have fa' := fa' rz
  obtain ⟨sia, hH, eh⟩ := heapReg_tgtAt (Reads.ofState σt.m) CutStepGlue.gcGrows hT (.inl run) fa
  have hname : y.2.1.heap_reg.val = arch.heapReg := by rw [eh]; exact hreg
  have w := BeamcProofs.CertCheck.HeapMove.applyWrites_heapWord
    (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) (Reads.ofState σt.m) (Reads.ofState m')
    hw co fa' nnv (BeamcProofs.CertCheck.SubstBound.applyWrites_inArena (Reads.ofState σt.m) sia fa'.2.2.1 fa'.1 hw)
    (fun E ρ φ hcoh hP => by rw [BeamcProofs.Ssa.deref_val]; exact (out E ρ φ hcoh hP.1).2.1) sw
    (fun h => ⟨slot, cmp hs stp hstp h⟩) hH (by rw [eh]; exact hn) (ctxWord X.mabi σt .heapLimit).isLt
    (HeapWalk.zone_bounds zi)
  rw [hname] at w
  rcases w with e | ⟨l, u, m⟩
  · exact .inl e
  · exact .inr ⟨l, u, m.trans here.al8⟩

/-! ## The bound along a run (CUT-HEAP-BUMP) -/

/-- **A local step from a running state of a run keeps the heap register's bound**, from the facts of every state the run
reaches: the state after the step is one of them. `here` is `FollowStub.memHere_run`'s, whose premise is what the
steps write and how they move the register (`RunsOwe.writes` / `moves`). -/
theorem heapRegOkAt_of_here {arch : Arch} {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable World}
    {runtime : Runtime World} {s0 t : MachEv.State World} (reach : ReachFromM arch abi prog tbl runtime s0 t)
    (run : t.outcome = .running) (w : LocalWritesKeep abi prog t)
    (here : ∀ u, ReachFromM arch abi prog tbl runtime s0 u → Separated arch abi u) :
    HeapRegOkAt abi prog arch.heapReg t := by
  intro ops m' hf step
  have kept : ctxWord abi { t with m := m' } .heapLimit = ctxWord abi t .heapLimit :=
    heapLimit_keep rfl (localOp_keepsOff hf step w)
  obtain ⟨k, tr, seg⟩ := reach
  have sep := here { t with m := m' } ⟨_, _, seg.append (.cons (.localOp run hf step kept) (.nil _))⟩
  refine .inr ⟨sep.2.2.2, ?_⟩
  rw [← kept]
  exact sep.1

/-- **A run's bound from its running states**: `HeapRegOkAt` reads no outcome, and a stopped state is a running
one with its outcome set (`CutGuardOf.stopped_pred`). With `hr = 13` it is the first hop's `X86HeapAhead`. -/
theorem heapAhead_of_running {arch : Arch} {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable World}
    {runtime : Runtime World} {hr : Nat} {s0 : MachEv.State World} (run0 : s0.outcome = .running)
    (walk : ∀ t, ReachFromM arch abi prog tbl runtime s0 t → t.outcome = .running → HeapRegOkAt abi prog hr t) :
    GuardAhead (MachEvStep arch abi prog tbl runtime) (HeapRegOkAt abi prog hr) s0 := by
  intro k tr t seg
  by_cases run : t.outcome = .running
  · exact walk t ⟨k, tr, seg⟩ run
  · obtain ⟨u, ru, hu, e⟩ := CutGuardOf.stopped_pred seg ⟨0, [], .nil s0⟩ run0 run
    rw [e]
    exact walk u ru hu

end BeamcProofs.RouteB.Checker.HeapStepRun

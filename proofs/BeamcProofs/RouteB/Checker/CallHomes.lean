import BeamcProofs.CertCheck.BarrierSorted
import BeamcProofs.CertCheck.CsrHomesOk
import BeamcProofs.CertCheck.CsrHomesWalk
import BeamcProofs.CertCheck.GcTgtWalk
import BeamcProofs.RouteB.Checker.CallClause
import BeamcProofs.RouteB.Checker.HeapMovesRun

/-!
# At a direct call the CSRs' homes hold the entry words (`StepFacts.homes`; CSR-HOMES-HELD, LV; x86-64)

`csr_homes_ok` accepts at every collecting barrier; P3's `CsrHomesOk.homeCsr_held` reads the machine's homes off it.

* `homesAt_up`: the machine's homes at a call inside the frame are the checker's table;
* `homes_words`: where it accepted inside the frame, the word at each callee-saved register's home is the walk's entry
  word;
* `homes_barrier`: so at every barrier the walk of an accepted run stops at;
* `call_framed`: a direct call is made inside the frame, or by a function that saves nothing (`check_segment` refuses
  the producer's `Reg NONE` root);
* `call_up`: so there a function that saves a register is entered, its SP a frame below the entry SP;
* `homes_call`: the two at a `.call` step (`CallClause.CallHere`).
-/

namespace BeamcProofs.RouteB.Checker.CallHomes

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CallVals (packed_ne)
open BeamcProofs.CertCheck.CsrHomesAt (HomesTab homesAt_of_tab)
open BeamcProofs.CertCheck.CsrSiteMach (HomesAt homesAt_nosave)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.GcTgtWalk (step_tree_roots)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (CohAtP Facts FrameStable facts_back' frameStable_walkEnvS)
open BeamcProofs.RouteB.Checker.CallClause (BarHere CallHere)
open BeamcProofs.RouteB.Checker.Callee (FrameCert homeCsr)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WholeStep (FnStat)
open BeamcProofs.RouteB.E2.CsrSlots (slotsSpec slotsSpec_length)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch)

variable {World : Type}

/-! ## The homes' words -/

/-- **The machine's homes at a call inside the frame are the checker's table.** `slots`: the checker's table is the
mask's (CHECKMACH-CSR-SLOTS); `up`: a function that saves a register is entered, SP its frame below the entry SP. -/
theorem homesAt_up {X : CutCtx World} {eC : Nat → BitVec 64} {pin : EntryPin} {ma : BeamcProofs.SsaSym.W.Openings}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {npin : Nat → Option (BitVec 64)} {y : WState}
    {psT : certcheck_mach.path_check.P} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {s : MachEv.State World} {P : MachEv.Prog} (fa : Facts ar) (tab : HomesTab X.abi.csr_slots.val (ar, st))
    (slots : X.abi.csr_slots.val.map (fun p => (p.1.val, p.2.val)) = slotsSpec Arch.x86.csrs (P.savedCsrMask s.func))
    (fit : 8 * (P.saved Arch.x86 s.func).length ≤ P.frameSize s.func)
    (up : P.saved Arch.x86 s.func ≠ [] →
      s.entered = true ∧ pin.sp = s.m.regs Arch.x86.spReg + BitVec.ofNat 64 (P.frameSize s.func)) :
    HomesAt Arch.x86 P s true Zn ar st (CutEnvV X eC pin ma Zn npin y psT) := by
  by_cases hs : P.saved Arch.x86 s.func = []
  · refine homesAt_nosave true hs (List.eq_nil_of_length_eq_zero ?_)
    have h1 := congrArg List.length slots
    rw [List.length_map, slotsSpec_length] at h1
    have h2 : (MachEv.savedCsrs Arch.x86.csrs (P.savedCsrMask s.func)).length = 0 := congrArg List.length hs
    exact tab.1.trans (h1.trans h2)
  · exact homesAt_of_tab tab slots fit fa.1 fa.2.2.1 fa.2.2.2.1 (fun _ => (up hs).1) fun E' _ _ _ hP _ => by
      have e : E'.spEntry = pin.sp := hP.1.1.2.1
      rw [e]
      exact (up hs).2

/-- **Where `csr_homes_ok` accepted inside the frame, the homes hold the entry words** (`homesAt_up`'s premises). -/
theorem homes_words {X : CutCtx World} {eC : Nat → BitVec 64} {pin : EntryPin} {ma : BeamcProofs.SsaSym.W.Openings}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {npin np : Nat → Option (BitVec 64)} {hv : HeapView}
    {cm : Nat → Nat → Option Memory} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {lits : certcheck_word.Lits} {y : WState} {psT : certcheck_mach.path_check.P}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {s : MachEv.State World} {P : MachEv.Prog}
    (coh : CohAtP (CutEnvV X eC pin ma Zn npin y psT) Zn (Reads.ofState s.m) hv cm ma vn np lits (ar, st))
    (fa : Facts ar) (tab : HomesTab X.abi.csr_slots.val (ar, st))
    (ok : certcheck_mach.csr_homes_ok ar st true = ok true)
    (slots : X.abi.csr_slots.val.map (fun p => (p.1.val, p.2.val)) = slotsSpec Arch.x86.csrs (P.savedCsrMask s.func))
    (fit : 8 * (P.saved Arch.x86 s.func).length ≤ P.frameSize s.func)
    (up : P.saved Arch.x86 s.func ≠ [] →
      s.entered = true ∧ pin.sp = s.m.regs Arch.x86.spReg + BitVec.ofNat 64 (P.frameSize s.func)) :
    ∀ r ∈ Arch.x86.csrs, homeCsr Arch.x86 P s r = eC r := by
  obtain ⟨-, -, -, -, E, ρ, φ, hc, -, -, -, -, -, -, -, -, -, -, hp⟩ := coh
  have hm : HomesAt Arch.x86 P s true Zn ar st (CutEnvV X eC pin ma Zn npin y psT) := homesAt_up fa tab slots fit up
  intro r hr
  obtain ⟨q, rfl⟩ : ∃ q : U32, q.val = r := by
    simp only [Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨3#u32, rfl⟩
    · exact ⟨5#u32, rfl⟩
    · exact ⟨12#u32, rfl⟩
  have h := BeamcProofs.CertCheck.CsrHomesOk.homeCsr_held ok hm hc hp q hr
  have e : E.csr q.val = some (eC q.val) := congrFun hp.1.1.1 q.val
  exact (Option.some.inj (e.symm.trans h)).symm

/-- The step that stops at a barrier only adds to the state. -/
theorem stop_step (R : Reads) (lits : certcheck_word.Lits) {s : opt_verify.seg.Segment} {choices : Slice U32}
    {y : WState} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {step op imm args} (hi : Iter s choices y (ar, st, cur, .Barrier step op imm args, false)) :
    BeamcProofs.CertCheck.Coh.Step (y.1, y.2.1) (ar, st) := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ar0, st0, cur0, ev0, run0⟩ := y
  simp only at hr
  subst hr
  exact (stop_chain R (lits := lits) s choices hi).1

/-- **At a barrier whose row collects the homes hold the entry words**: a collecting barrier asks `csr_homes_ok` of the state it stands in. -/
theorem homes_barrier (R0 : Reads) (gcG : GcGrows) {X : CutCtx World} {eC : Nat → BitVec 64} {pin : EntryPin}
    {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {i : Nat} {y : WState}
    {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    {seg : opt_verify.seg.Segment} {choices : Slice U32} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
    {args : alloc.vec.Vec U32} (hi : Iter seg choices y (ar, st, cur, .Barrier step op imm args, false)) {a : SymStep}
    (ha : seg.steps.val[step.val]? = some a) {op0 : U32} {imm0 : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32}
    {ro : alloc.vec.Vec opt_verify.seg.Loc} (hka : a.kind = .Barrier op0 imm0 xs ro)
    (hcol : certcheck_mach.barrier_collects op0 = ok true)
    (hte : certcheck_mach.path_check.tgt_event ar seg st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa2 : Facts ar2) (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (nnv2 : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar2))
    {ma : BeamcProofs.SsaSym.W.Openings} {Zn : BeamcProofs.CertCheck.Region.Zones} {npin np : Nat → Option (BitVec 64)}
    {hv : HeapView} {cm : Nat → Nat → Option Memory}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {ls : certcheck_word.Lits} {s : MachEv.State World}
    {P : MachEv.Prog}
    (coh : CohAtP (CutEnvV X eC pin ma Zn npin y psT) Zn (Reads.ofState s.m) hv cm ma vn np ls (y.1, y.2.1))
    (slots : X.abi.csr_slots.val.map (fun p => (p.1.val, p.2.val)) = slotsSpec Arch.x86.csrs (P.savedCsrMask s.func))
    (fit : 8 * (P.saved Arch.x86 s.func).length ≤ P.frameSize s.func)
    (up : P.saved Arch.x86 s.func ≠ [] →
      s.entered = true ∧ pin.sp = s.m.regs Arch.x86.spReg + BitVec.ofNat 64 (P.frameSize s.func)) :
    ∀ r ∈ Arch.x86.csrs, homeCsr Arch.x86 P s r = eC r := by
  obtain ⟨vals, ar1, res, terms, arB, stB, psMid, psAsp, ⟨-, l1, -, ⟨st1, hf, -⟩, -⟩, -, hasp⟩ :=
    BeamcProofs.CertCheck.EventBarrier.barParts_of hte
  obtain ⟨hpreB2, hovB2, -, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
  have g1 : BeamcProofs.CertCheck.Walk.Grow (ar, st) (ar1, st) := ⟨l1.1, l1.2.1⟩
  have g2 := finishBarrier_grow gcG.2 hf
  have gB2 : BeamcProofs.CertCheck.Walk.Grow (arB, stB) (ar2, st2) := ⟨hpreB2, hovB2⟩
  have faB : Facts arB := facts_back' (a := (arB, stB)) (b := (ar2, st2)) gB2 fa2
  have fa1 : Facts ar1 := facts_back' (a := (ar1, st)) (b := (arB, st1)) g2 faB
  have fa : Facts ar := facts_back' (a := (ar, st)) (b := (ar1, st)) g1 fa1
  have hP : FrameStable (CutEnvV X eC pin ma Zn npin y psT) := frameStable_walkEnvS _ _ _ _ _ _ _ _ _
  have c1 := stop_coh hP hi fa nnv coh
  have c2 := BeamcProofs.CertCheck.FinishBarrierWalk.cohAtP_grow_pin hP (Reads.ofState s.m) c1 g1 fa1
    (nnv2.split (BeamcProofs.CertCheck.Coh.wArena_prefix g1.1)
      ((BeamcProofs.CertCheck.Coh.wArena_prefix g2.1).trans (BeamcProofs.CertCheck.Coh.wArena_prefix gB2.1))).1
    (fun _ => none) (fun _ _ h => by cases h)
  have tab : HomesTab X.abi.csr_slots.val (ar1, st) :=
    (BeamcProofs.CertCheck.CsrHomesAt.homesTab_step (stop_step R0 ls hi)
      (BeamcProofs.CertCheck.CsrHomesWalk.homesTab_tgtAt R0 gcG ht
        (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running hi)))).keep rfl ⟨g1.1, g1.2⟩
  obtain ⟨stp, ws, c, arA, stA, _, _, _, hstp, hgc, -⟩ :=
    BeamcProofs.CertCheck.FinishBarrierRun.finish_barrier_spec1 hf
      fun _ _ _ _ _ _ h => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted R0 h c1.1.1
  have col : ∀ op1 imm1 args1 roots1, stp.kind = .Barrier op1 imm1 args1 roots1 →
      certcheck_mach.barrier_collects op1 = ok true := by
    intro op1 imm1 args1 roots1 k1
    rw [← Option.some.inj (ha.symm.trans hstp), hka] at k1
    cases k1
    exact hcol
  obtain ⟨op', imm', args', roots, _, hk, -⟩ := BeamcProofs.CertCheck.FinishBarrierCollect.barrierGc_c hgc col
  rw [hk] at hgc
  exact homes_words c2 fa1 tab
    (BeamcProofs.CertCheck.CsrHomesOk.barrier_gc_homes hgc (col _ _ _ _ hk)) slots fit up

/-! ## A direct call is made inside the frame -/

/-- **A direct call is made where the frame is entered, or by a function that saves nothing**, at a `B_CALL_DIRECT`
step. -/
theorem call_framed {W : SegCalls} {ci : Usize} {y : WState} {s : opt_verify.seg.Segment} {arms : Slice U32}
    {cl : Call W.mf W.sigs W.atoms} {func n : U32}
    (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (hc : W.C ci y.2.2.1.step.val = some cl) (hop : cl.op = .CallFunc func n) (direct : func.val < 4294967040)
    {arC ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {step op imm args} (hi : Iter s arms y (ar, st, cur, .Barrier step op imm args, false))
    (chk : opt_verify.seg.check_segment arC s = ok true) {saved : List Nat}
    (sv0 : W.mf.frame_size = 0#u32 → saved = []) : (cl.sp.val ≠ 0 ∨ saved = []) ∧
      ∃ a imm0 xs roots, s.steps.val[y.2.2.1.step.val]? = some a ∧
        a.kind = .Barrier mach_verify.segprod.B_CALL_DIRECT imm0 xs roots := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ary, sty, cury, evy, ry⟩ := y
  simp only at hc hy
  subst hy
  unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
  obtain ⟨-, -, a, ha, -⟩ := BeamcProofs.CertCheck.CutEndLabel.body_barrier hi rfl
  obtain ⟨hp, op0, imm0, xs, roots, ws, hr⟩ :=
    RetSiteOf.hands_barrier hc ne (.inr ⟨func, n, hop, packed_ne direct⟩)
  have e := cl.eq
  rw [hop, hr] at e
  obtain ⟨-, -, np, nr, -, args0, ar1, -, _, -, ws0, ar2, roots0, imm1, -, hcr, -, ho⟩ :=
    BeamcProofs.RouteB.E2.one_op_callFunc direct e
  simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
  obtain ⟨c1, hc1, o, -⟩ := I.get _ a ha
  rw [hc] at hc1
  cases hc1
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
    have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
      (step_tree_roots (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps chk _ a ha).2 hk)
    rw [BeamcProofs.Ssa.deref_val] at h
    exact ⟨BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr h sv0, a, imm0, xs, roots, ha, hk⟩

/-! ## At a `.call` step -/

/-- The step a barrier's event stops at is no branch's and no path end. -/
theorem stop_plain {s : opt_verify.seg.Segment} {choices : Slice U32} {y : WState}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {step op imm args}
    (hi : Iter s choices y (ar, st, cur, .Barrier step op imm args, false)) :
    ∃ a, s.steps.val[y.2.2.1.step.val]? = some a ∧ BeamcProofs.CertCheck.ArmsReach.Plain a.kind := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ar0, st0, cur0, ev0, run⟩ := y
  simp only at hr
  subst hr
  unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
  exact (BeamcProofs.CertCheck.CutEndLabel.body_barrier hi rfl).2.2

/-- The step a barrier's event names is the walk's. -/
theorem stop_at {s : opt_verify.seg.Segment} {choices : Slice U32} {y : WState}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {step op imm args}
    (hi : Iter s choices y (ar, st, cur, .Barrier step op imm args, false)) : step = y.2.2.1.step := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ar0, st0, cur0, ev0, run⟩ := y
  simp only at hr
  subst hr
  unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
  exact (BeamcProofs.CertCheck.CutEndLabel.body_barrier hi rfl).1

section Here
variable {P : WProg World} {mabi : MachEv.Abi} {sigs : Sigs} {g : Nat} {c k0 i : Nat} {π : Nat → Nat} {p : CPath}
  {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {σt : MachEv.State World} {pi ci : Usize}
  {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {t : List (Nat × Nat)} {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
  {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
  {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {f n : U32}
  (x86 : P.arch = Arch.x86) (Sh : P.Shared) (hg : g < P.nfun) (S : FnStat P mabi sigs g) (G : MoveStat P g)
  (fc : FrameCert P.arch P.prog) (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val)
  (H : CallHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
    cl f n)

/-- **At a paired barrier the machine is read as it is**, its stack pointer at the call's offset, whatever the call is:
a tail resolver's call is at its first step. -/
theorem bar_at (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl) : (TailRes (P.W g) cl → y.2.2.1.step.val = cl.pB.steps.val.length) ∧
    seen (P.X g) (P.W g) ci σt y = σt ∧ σt.m.regs cl.pB.ri.ctx.val = pin.ctx ∧
    σt.m.regs cl.pB.ri.sp.val = pin.sp + cl.sp.bv ∧
    BeamcProofs.RouteB.E2.EnterInv (P.W g).mf.frame_size.val σt cl.sp.val := by
  obtain ⟨_, _, _, -, -, -, -, -, -, hpc⟩ := H.body
  obtain ⟨-, _, c1, d, -, I, hc1, pos, hctx, hsp, hen, -⟩ := hpc
  rw [H.call] at hc1
  cases hc1
  obtain ⟨a, ha, plain⟩ := stop_plain H.iter
  have first : TailRes (P.W g) cl → y.2.2.1.step.val = cl.pB.steps.val.length := fun t => by
    obtain ⟨-, -, -, b, hb, h⟩ := tail_steps I H.call (tailCall_of_tailRes t)
    rw [ha] at hb
    cases hb
    rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · rw [h] at plain
      exact plain.elim
    · rw [h] at plain
      exact plain.elim
  have hd : cl.sp = d := by
    rcases pos with ⟨h, -⟩ | h | h
    · exact BeamcProofs.CertCheck.OpenTgt.absorb_offset h
    · have := first h.1
      rcases h.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    · exact h.2.1.symm
  subst hd
  refine ⟨first, if_neg ?_, hctx, hsp, hen⟩
  rintro ⟨c2, hc2, t, lt⟩
  rw [H.call] at hc2
  cases hc2
  have := first t
  omega

include x86 S in
/-- **SP at a paired barrier**: the walk's offset is the call's. -/
theorem bar_sp (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl) : σt.m.regs Arch.x86.spReg = pin.sp + cl.sp.bv := by
  obtain ⟨-, -, -, hsp, -⟩ := bar_at H
  rw [((S.table.inv ci H.hs).lp _ _ H.call).2.ri, S.ri.1] at hsp
  rw [x86] at hsp
  exact hsp

include x86 S H in
/-- `bar_sp` at a direct call. -/
theorem call_sp : σt.m.regs Arch.x86.spReg = pin.sp + cl.sp.bv :=
  bar_sp x86 S H.toBarHere

include x86 S frame in
/-- **At a call made inside the frame a function that saves a register is entered**, SP its frame below the entry
SP. -/
theorem bar_up (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl) (fr : cl.sp.val ≠ 0 ∨ P.prog.saved Arch.x86 g = []) : P.prog.saved Arch.x86 g ≠ [] →
    σt.entered = true ∧ pin.sp = σt.m.regs Arch.x86.spReg + BitVec.ofNat 64 (P.prog.frameSize g) := by
  have hsp := bar_sp x86 S H
  obtain ⟨-, -, -, -, hen⟩ := bar_at H
  intro hs
  obtain ⟨hd, he⟩ := hen.resolve_left (fr.resolve_right hs)
  refine ⟨he, ?_⟩
  have hdb : cl.sp.bv = -(BitVec.ofNat 64 (P.W g).mf.frame_size.val) := by
    have e : cl.sp.bv = BitVec.ofInt 64 cl.sp.val := (BitVec.ofInt_toInt).symm
    rw [e, hd, BitVec.ofInt_neg, BitVec.ofInt_natCast]
  rw [hsp, frame, hdb, BitVec.add_assoc, BitVec.add_comm (-_), BitVec.add_neg_eq_sub, BitVec.sub_self,
    BitVec.add_zero]

include x86 S G fc frame H in
/-- `bar_up` at a direct call. -/
theorem call_up : P.prog.saved Arch.x86 g ≠ [] →
    σt.entered = true ∧ pin.sp = σt.m.regs Arch.x86.spReg + BitVec.ofNat 64 (P.prog.frameSize g) := by
  rw [x86] at fc
  exact bar_up x86 S frame H.toBarHere
    (call_framed (S.table.inv ci H.hs) (S.table.noErr ci H.hs) H.call H.isCall H.direct H.iter (G.chk ci H.hs)
      fun h => fc.noSave0 g (by rw [frame, h]; rfl)).1

/-- The save slots fit in the frame. -/
theorem saved_fit {P : MachEv.Prog} (fc : FrameCert Arch.x86 P) (g : Nat) :
    8 * (P.saved Arch.x86 g).length ≤ P.frameSize g := by
  rcases fc.fits g with h | ⟨h, -⟩
  · rw [fc.noSave0 g h]
    simp
  · exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_add_right _ _)) h

include x86 Sh hg S fc frame in
/-- **At a call made inside the frame**, or by a function that saves nothing, **the homes hold the entry words**. -/
theorem homes_bar (R0 : Reads) (gcG : GcGrows)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    {a : SymStep} (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a) {op0 : U32}
    {imm0 : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hka : a.kind = .Barrier op0 imm0 xs ro) (hcol : certcheck_mach.barrier_collects op0 = ok true)
    (fr : cl.sp.val ≠ 0 ∨ P.prog.saved Arch.x86 g = []) :
    ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog σt r = eC r := by
  have up := bar_up x86 S frame H fr
  obtain ⟨Zn, vn, npin, coh, -, -, -, -, -, hpc⟩ := H.body
  obtain ⟨-, es, -⟩ := bar_at H
  have hf : σt.func = g := hpc.1.trans (Sh g hg).2.2.2.2.2
  rw [es] at coh
  have slots := S.slots
  rw [x86] at fc slots ⊢
  have ha' : ((P.X g).segs.val[ci.val]'H.hs).steps.val[step.val]? = some a :=
    (congrArg (fun z : U32 => ((P.X g).segs.val[ci.val]'H.hs).steps.val[z.val]?) (stop_at H.iter)).trans ha
  exact homes_barrier R0 gcG H.tgt H.iter ha' hka hcol H.event H.facts2 H.noNew H.noNew2 coh
    (by rw [hf]; exact slots) (by rw [hf]; exact saved_fit fc g) (by rw [hf]; exact up)

include x86 Sh hg S G fc frame H in
/-- **`StepFacts.homes`**: at a direct call of an accepted run the homes hold the entry words. -/
theorem homes_call (R0 : Reads) (gcG : GcGrows) :
    ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog σt r = eC r := by
  obtain ⟨fr, a, imm0, xs, ro, ha, hk⟩ :=
    call_framed (S.table.inv ci H.hs) (S.table.noErr ci H.hs) H.call H.isCall H.direct H.iter (G.chk ci H.hs)
      (saved := P.prog.saved Arch.x86 g) fun h => by rw [← x86]; exact fc.noSave0 g (by rw [frame, h]; rfl)
  exact homes_bar x86 Sh hg S fc frame R0 gcG H.toBarHere ha hk BeamcProofs.CertCheck.BarrierRow.collects_direct fr

end Here

end BeamcProofs.RouteB.Checker.CallHomes

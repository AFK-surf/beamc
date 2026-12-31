import BeamcProofs.RouteB.Checker.ArithCode
import BeamcProofs.RouteB.Checker.EmptySel
import BeamcProofs.RouteB.Checker.HeapStepRun
import BeamcProofs.RouteB.Checker.PProp
import BeamcProofs.RouteB.Checker.RunBounds

/-!
# The walk is at no unwinding jump (UNW-BOUNDARY; LV)

* `unw_of`: a walk position outside `Raising` is at no unwinding jump. At the folded check's `Jcc`, taken, the step
  before was its `CmpRI` with the exception's word in the return register (`AtFail`); at the `Jmp` after
  `CallRt Raise`, the step before was that call. At a failed addition's or subtraction's `Jcc` the run came through the
  whole window from the call (`arith_back`), so the state is in propagation code since then (`BifRaised`). The walk's
  other positions are at no such op.
* `retSafe_of`: a return whose value the return register represents lands at no check that fails: the caller's check
  compares with the non-value, which represents nothing.
* `body_here`, `tgtPc_here`, `pinCtx_here`: the walk's position from the invariant and a listed path that extends it.
-/

namespace BeamcProofs.RouteB.Checker.RaisingRun

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodSound (call_exc_value_spec p_prop_spec jcc_goto imm_cast_bv)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.ArithCode (window_op window_imm)
open BeamcProofs.RouteB.Checker.BranchHopOf (absorbed_noStub)
open BeamcProofs.RouteB.Checker.CutUnwind (WinOp ms_movRR ms_load)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptyWire (trajOf)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroPred
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.ResolverTgt (index_of)
open BeamcProofs.RouteB.Checker.RetSiteOf (CheckAt packed_ok)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

/-! ## What a check compares with -/

theorem nonValue_bv : (abi.TERM_THE_NON_VALUE : U64).bv = MachEv.theNonValue := by
  unfold abi.TERM_THE_NON_VALUE
  rfl

/-- A direct call of another function than the packed resolver signals an exception by the non-value only. -/
theorem exc_direct {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {q : Usize} {k : U64}
    {f n : U32} (hat : mf.ops.val[q.val]? = some (.CallFunc f n))
    (nf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED ≠ ok f)
    (h : mach_verify.segprod.call_exc_value p mf q k = ok true) : k = abi.TERM_THE_NON_VALUE := by
  obtain ⟨t, ht⟩ := packed_ok
  have ne : f ≠ t := by
    rintro rfl
    exact nf ht
  unfold mach_verify.segprod.call_exc_value at h
  rw [index_of hat] at h
  simpa [ht, ne] using h

section
variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **The check an absorbed `Jcc` ends**, as the producer reads it: a call's (`CheckAt`), or an arithmetic call's. -/
theorem checkAt_absorbed {p0 : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} (c : Call mf sigs atoms) {l : U32} (hop : c.op = .Jcc .Eq l)
    {g : Usize} (hr : c.r = .Ok (.Goto g)) (np : c.pA.steps.val.length = c.pB.steps.val.length) (ok' : CallOk p0 c) :
    (∃ (q : Usize) (imm : I32), c.pos.val = q.val + 2 ∧ CheckAt p0 mf q l ∧
      mf.ops.val[q.val + 1]? = some (.CmpRI p0.ri.cret imm)) ∨
    (mach_verify.segprod.arith_check (alloc.vec.Vec.deref mf.ops) p0.ri.cret c.pos = ok true ∧
      mach_verify.segprod.prop_block p0 mf l = ok true) ∨
    (∃ (q : Usize) (op : beamc_core.mach.MachOp), c.pos.val = q.val + 2 ∧
      ResCall op ∧ mf.ops.val[q.val]? = some op ∧
      mach_verify.segprod.resolver_handler_call_at p0 mf q = ok true ∧
      mf.ops.val[q.val + 1]? = some (.CmpRI p0.ri.cret 0#i32)) := by
  have hst := absorbed_noStub c hop hr np
  have e := c.eq
  rw [hop, hr] at e
  rcases one_op_jcc_split e with ⟨-, -, -, -, -, -, -, hc, hp⟩ |
    ⟨-, -, -, -, -, -, -, h2, hrp, hrhc, -⟩ | ⟨e, -, -⟩
  · refine .inr (.inl ⟨by rw [← ok'.pb.2.ri]; exact hc, ?_⟩)
    rcases past_check_cases hp with ⟨hb, -⟩ | ⟨-, h⟩
    · rw [← propBlock_congr ok'.pb.2]
      exact hb
    · cases h
  · have hpos : c.pos.val = c.pB.resolver_pos.val + 2 := by omega
    have hlt := (List.getElem?_eq_some_iff.mp c.atOp).1
    have hne : c.pB.resolver_pos ≠ mach_verify.segprod.NOPOS := by
      intro he; rw [he, HeapStepRun.nopos_val] at hpos
      have le : mf.ops.val.length ≤ Usize.max := mf.ops.property
      omega
    obtain ⟨op, hrc, hop_r⟩ := ok'.res hne
    have hrhc0 : mach_verify.segprod.resolver_handler_call_at p0 mf c.pB.resolver_pos = ok true := by
      rw [← BeamcProofs.RouteB.Checker.ResolverTgt.resolver_handler_call_at_congr ok'.pb.2]
      exact hrhc
    obtain ⟨_, _, hcmp1, _, _⟩ := BeamcProofs.RouteB.Checker.MacroWindow.resolver_handler_ops hrhc0
    exact .inr (.inr ⟨c.pB.resolver_pos, op, hpos, hrc, hop_r, hrhc0, hcmp1⟩)
  have hstn : mach_verify.segprod.stub_at c.pB mf l = ok none := by
    have e' := e
    unfold mach_verify.segprod.jcc at e'
    obtain ⟨o, ho, -⟩ := (bind_eq_ok _ _ _).mp e'
    cases o with
    | none => exact ho
    | some sb => exact absurd ho (hst sb)
  obtain ⟨-, -, -, -, -, -, -, -, imm, k, o1, conv, hp⟩ := jcc_goto e hstn
  obtain ⟨h2, q, hq, hx, hb⟩ := p_prop_spec hp
  have hpos : c.pos.val = q.val + 2 := by omega
  have o1 : mf.ops.val[q.val + 1]? = some (.CmpRI p0.ri.cret imm) := by
    rw [show q.val + 1 = c.pos.val - 1 by omega, o1, ok'.pb.2.ri]
  have hat : mf.ops.val[c.pos.val]? = some (.Jcc .Eq l) := by rw [c.atOp, hop]
  refine .inl ⟨q, imm, hpos, ⟨?_, by rw [← hpos]; exact hat, imm, k, o1, conv, fun p hri hl => ?_⟩, o1⟩
  · rw [← propBlock_congr ok'.pb.2]
    exact hb
  · exact call_exc_value_congr (hri.trans ok'.pb.2.ri.symm) (fun r n h => (hl r n h).trans
      (UScalar.eq_of_val_eq (ok'.ci.2 .Eq l q.val r n p0.ri.cret imm hat hpos h o1)).symm) hx

/-! ## Back through an arithmetic call's window -/

/-- Before the check's `Jcc` the window is moves, reloads and the check. -/
theorem window_win {ops : List beamc_core.mach.MachOp} {cret : U8} {c q : Nat} {l : U32}
    (w : ArithWindow ops cret c q l) {i : Nat} (h1 : c < i) (h2 : i < q) : ∃ op, ops[i]? = some op ∧ WinOp op := by
  obtain ⟨i0, r, imm, start, hle, loads, hcmp, conv, -⟩ := w
  rcases Nat.lt_or_ge i i0 with h | h
  · rcases start with ⟨rfl, -⟩ | ⟨rfl, hm⟩
    · omega
    · obtain rfl : i = c + 1 := by omega
      exact ⟨_, hm, .move⟩
  rcases Nat.lt_or_ge (i + 1) q with h3 | h3
  · obtain ⟨d, b, o, ho, -⟩ := loads i h h3
    exact ⟨_, ho, .load⟩
  · obtain rfl : i = q - 1 := by omega
    exact ⟨_, hcmp, .check (window_imm conv)⟩

/-- The code checks no arithmetic call itself whose window the producer folded. -/
theorem window_noLocal {ops : List beamc_core.mach.MachOp} {cret : U8} {c q : Nat} {l l' : U32}
    (w : ArithWindow ops cret c q l) (h : ops[c + 2]? = some (.Jcc .Eq l')) : l' = l := by
  obtain ⟨i0, r, imm, start, hle, loads, hcmp, -, hjcc⟩ := w
  have hi : i0 ≤ c + 2 ∧ c + 1 ≤ i0 := by rcases start with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  rcases Nat.lt_or_ge (c + 2 + 1) q with h3 | h3
  · obtain ⟨_, _, _, ho, -⟩ := loads (c + 2) hi.1 h3
    rw [h] at ho
    cases ho
  rcases Nat.lt_or_ge (c + 2) q with h4 | h4
  · rw [show q - 1 = c + 2 by omega, h] at hcmp
    cases hcmp
  · rw [show q = c + 2 by omega, h] at hjcc
    cases hjcc
    rfl

/-- The only edge at a register move. -/
theorem step_movRR {s s' : MachEv.State World} {tr : Trace} {d r : U8}
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    (hop : P.prog.opAt s.func s.m.pc = some (.MovRR d r)) : s'.m = (s.m.set d.val (s.m.regs r.val)).adv := by
  cases e with
  | localOp _ hf ms _ => exact ms_movRR ms (PProp.ops_of_opAt hf hop)
  | rtCall _ hc => simp [MachEv.AbiTable.calleeAt, hop] at hc
  | _ => simp_all

/-- The only edge at a reload. -/
theorem step_load {s s' : MachEv.State World} {tr : Trace} {d b : U8} {o : I32}
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    (hop : P.prog.opAt s.func s.m.pc = some (.Load d b o)) : s'.m = (s.m.load64 d.val b.val o).adv := by
  cases e with
  | localOp _ hf ms _ => exact ms_load ms (PProp.ops_of_opAt hf hop)
  | rtCall _ hc => simp [MachEv.AbiTable.calleeAt, hop] at hc
  | _ => simp_all

/-- **Where the check of an arithmetic call fails, the run came from the call** (at `c`) through every op of the window,
and the call handed back the non-value. -/
theorem arith_back {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0) {k : Nat} (hin : InLen τ.len k)
    (run : (τ.st k).outcome = .running) {g : Nat} (hf : (τ.st k).func = g) {ops : List beamc_core.mach.MachOp}
    (at_ : ∀ j, P.prog.opAt g j = ops[j]?) {cret : U8} {c : Nat} {l : U32} {y : beamc_core.mach.RtSym} {n : U32}
    (hcall : ops[c]? = some (.CallRt y n)) (w : ArithWindow ops cret c (τ.st k).m.pc l)
    (hcond : (τ.st k).m.condition .Eq = some true) :
    ∃ i, k = i + ((τ.st k).m.pc - c) ∧ c < (τ.st k).m.pc ∧
      (∀ s, i + s ≤ k → (τ.st (i + s)).func = g ∧ (τ.st (i + s)).m.pc = c + s) ∧
      (τ.st (i + 1)).m.regs cret.val = MachEv.theNonValue := by
  generalize hq : (τ.st k).m.pc = q at w ⊢
  have wop := fun i => window_op w (i := i)
  obtain ⟨i0, r, imm, start, hle, loads, hcmp, conv, -⟩ := w
  have hi0 : c + 1 ≤ i0 := by rcases start with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  -- the positions, backwards
  have back : ∀ t, c + t ≤ q → ∃ i, k = i + t ∧ (τ.st i).func = g ∧ (τ.st i).m.pc = q - t := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨k, rfl, hf, hq⟩
    | succ t ih =>
      intro ht
      obtain ⟨i, hk, hfi, hpi⟩ := ih (by omega)
      have hri : (τ.st i).outcome = .running := by
        rcases Nat.eq_zero_or_pos t with rfl | h
        · rw [show i = k by omega]
          exact run
        · exact edge_running (τ.step i (hin.le (by omega)))
      obtain ⟨op, ho, hc⟩ := wop (q - (t + 1) + 1) (by omega) (by omega)
      have ho' : P.prog.opAt g (q - (t + 1) + 1) = some op := by rw [at_]; exact ho
      obtain ⟨i', rfl, hf', hp'⟩ := pred_at (p := q - (t + 1)) h0 hz (hin.le (by omega)) hri hfi (by omega)
        (by rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
              simp [MachEv.AbiTable.calleeAt, ho'])
        (fun l' h => by
          rw [ho'] at h
          rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> cases h)
        (by
          rintro ⟨-, h⟩
          rcases Nat.lt_or_ge c (q - (t + 1)) with h1 | h1
          · obtain ⟨op', ho1, hc'⟩ := wop (q - (t + 1)) h1 (by omega)
            rw [at_, ho1] at h
            rcases hc' with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
              rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
          · rw [at_, show q - (t + 1) = c by omega, hcall] at h
            rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)
      exact ⟨i', by omega, hf', hp'⟩
  obtain ⟨i, hk, -, -⟩ := back (q - c) (by omega)
  have pos : ∀ s, i + s ≤ k → (τ.st (i + s)).func = g ∧ (τ.st (i + s)).m.pc = c + s := by
    intro s hs
    obtain ⟨j, hj, hfj, hpj⟩ := back (q - c - s) (by omega)
    obtain rfl : j = i + s := by omega
    exact ⟨hfj, by omega⟩
  have opAt : ∀ s, i + s ≤ k → P.prog.opAt (τ.st (i + s)).func (τ.st (i + s)).m.pc = ops[c + s]? := by
    intro s hs
    rw [(pos s hs).1, (pos s hs).2, at_]
  -- what the check read
  have hr0 : (τ.st (i + (q - 1 - c))).m.regs r.val = MachEv.theNonValue := by
    have hopi := opAt (q - 1 - c) (by omega)
    rw [show c + (q - 1 - c) = q - 1 by omega, hcmp] at hopi
    have hs := τ.step (i + (q - 1 - c)) (hin.le (by omega))
    rw [show i + (q - 1 - c) + 1 = k by omega] at hs
    obtain ⟨-, e1⟩ := BeamcProofs.RouteB.E2.step_cmpRI hopi hs
    rw [e1, MState.condition_of_flags _ .Eq nofun (a := (τ.st (i + (q - 1 - c))).m.regs r.val)
      (b := imm.bv.signExtend 64) rfl] at hcond
    rw [← window_imm conv]
    simpa [cmpCond] using hcond
  -- the reloads leave it
  have hr1 : ∀ t, i0 + t ≤ q - 1 → (τ.st (i + (q - 1 - t - c))).m.regs r.val = MachEv.theNonValue := by
    intro t
    induction t with
    | zero => exact fun _ => hr0
    | succ t ih =>
      intro ht
      have h := ih (by omega)
      obtain ⟨d, b, o, ho, hne⟩ := loads (q - 1 - (t + 1)) (by omega) (by omega)
      have hopi := opAt (q - 1 - (t + 1) - c) (by omega)
      rw [show c + (q - 1 - (t + 1) - c) = q - 1 - (t + 1) by omega, ho] at hopi
      have e1 := step_load (τ.step (i + (q - 1 - (t + 1) - c)) (hin.le (by omega))) hopi
      rw [show i + (q - 1 - t - c) = i + (q - 1 - (t + 1) - c) + 1 by omega, e1] at h
      have hn : r.val ≠ d.val := fun e => hne (UScalar.eq_of_val_eq e.symm)
      simpa [MState.adv, MState.load64, MState.set, Function.update_of_ne hn] using h
  have hr2 := hr1 (q - 1 - i0) (by omega)
  rw [show q - 1 - (q - 1 - i0) - c = i0 - c by omega] at hr2
  refine ⟨i, hk, by omega, pos, ?_⟩
  rcases start with ⟨rfl, rfl⟩ | ⟨rfl, hmv⟩
  · rw [show c + 1 - c = 1 by omega] at hr2
    exact hr2
  · have hopi := opAt 1 (by omega)
    rw [hmv] at hopi
    have e1 := step_movRR (τ.step (i + 1) (hin.le (by omega))) hopi
    rw [show i + (c + 2 - c) = i + 1 + 1 by omega, e1] at hr2
    simpa [MState.adv, MState.set] using hr2

/-- **Where the check of an arithmetic call fails, the run is in propagation code** since the call. -/
theorem inProp_arith {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0) {k : Nat}
    (hin : InLen τ.len k) (run : (τ.st k).outcome = .running) {g : Nat} (T : TableOf P g) (hf : (τ.st k).func = g)
    (hcret : (P.W g).p0.ri.cret.val = P.arch.retReg) {c : Nat} {l : U32} {y : beamc_core.mach.RtSym} {n : U32}
    (hcall : (P.W g).mf.ops.val[c]? = some (.CallRt y n)) (hy : y = .BifAdd ∨ y = .BifSub ∨ y = .BifMul)
    (w : ArithWindow (P.W g).mf.ops.val (P.W g).p0.ri.cret c (τ.st k).m.pc l)
    (hb : mach_verify.segprod.prop_block (P.W g).p0 (P.W g).mf l = ok true)
    (hcond : (τ.st k).m.condition .Eq = some true) : InProp P τ.st k := by
  have at_ : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, T.code]
  obtain ⟨i, hk, hlt, pos, hret⟩ := arith_back h0 hz hin run hf at_ hcall w hcond
  obtain ⟨hfi, hpi⟩ := pos 0 (by omega)
  rw [Nat.add_zero] at hfi hpi
  have hopi : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some (.CallRt y n) := by
    rw [hfi, hpi, at_]
    exact hcall
  refine .inl ⟨i, by omega, .inr ⟨.rt y, by simp [MachEv.AbiTable.calleeAt, hopi], ?_, .inr ⟨y, n, hopi, by
      rcases hy with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))⟩,
    by rw [← hcret]; exact hret, ?_⟩, fun m h1 h2 => ?_⟩
  · rcases hy with rfl | rfl | rfl <;> rintro (h | h | h) <;> cases h
  · rintro ⟨q', l', -, -, hj, hn⟩
    rw [hfi] at hj hn
    rw [hpi] at hj
    exact hn (by rw [window_noLocal w hj]; exact hb)
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt h1
    obtain ⟨hfm, hpm⟩ := pos (s + 1) (by omega)
    obtain ⟨hfn, hpn⟩ := pos (s + 1 + 1) (by omega)
    rw [show i + s + 1 = i + (s + 1) by omega]
    obtain ⟨op, ho, hw⟩ := window_win w (i := c + (s + 1)) (by omega) (by omega)
    refine ⟨_, by rw [hfm]; exact T.code, by rw [hfm]; exact hfn, .inr ⟨op, by rw [hpm]; exact ho, hw, ?_⟩⟩
    rw [hpm]
    exact hpn

/-- **A walk position outside `Raising` is at no unwinding jump.** -/
theorem unw_of (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0) {k : Nat}
    (hin : InLen τ.len k) (run : (τ.st k).outcome = .running) {g : Nat} (hg : g < P.nfun) (T : TableOf P g)
    (hf : (τ.st k).func = g) {pin : EntryPin} {ci : Usize} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    (hpc : TgtPc (P.X g) (P.W g) pin ci (τ.st k) y) (nr : ¬ Raising P τ.st k) : ¬ UnwindJump P (τ.st k) := by
  have at_ : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, T.code]
  rintro (⟨l, hop, np, hcond⟩ | ⟨l, p, sf, hop, hp, hcall⟩)
  · obtain ⟨-, hs, c, d, -, I, hc, pos, -⟩ := hpc
    have hop1 : (P.W g).mf.ops.val[(τ.st k).m.pc]? = some (.Jcc .Eq l) := by
      rw [← at_, ← hf]
      exact hop
    rcases pos with ⟨ab, -, -⟩ | tl | ed
    · generalize hy : c.entry = y' at ab
      cases ab with
      | refl =>
        have hp : c.pos.val = (τ.st k).m.pc := congrArg Prod.fst hy
        refine np ?_
        unfold Produced
        rw [hf]
        refine ⟨hg, ci, hs, _, c, I.lt hc, hc, hp, fun l' h' => ?_⟩
        have h := c.atOp
        rw [hp, hop1, h'] at h
        cases h
      | goto ca hx hr nps ok' _ _ =>
        have hp : ca.pos.val = (τ.st k).m.pc := congrArg Prod.fst hx
        have hop2 : ca.op = .Jcc .Eq l := Option.some.inj (ca.atOp.symm.trans (by rw [hp]; exact hop1))
        rcases checkAt_absorbed ca hop2 hr nps ok' with ⟨q, imm, hpos, K, o1⟩ | ⟨hac, hb⟩ | ⟨q, op, hpos, hrc, hop_r, hrhc, o1⟩
        · have oj : P.prog.opAt g (q.val + 1 + 1) = some (.Jcc .Eq l) := by
            rw [at_, show q.val + 1 + 1 = (τ.st k).m.pc by omega]
            exact hop1
          have oc : P.prog.opAt g (q.val + 1) = some (.CmpRI (P.W g).p0.ri.cret imm) := by rw [at_]; exact o1
          obtain ⟨i, rfl, hfi, hpi⟩ := pred_at (p := q.val + 1) h0 hz hin run hf (by omega)
            (by simp [MachEv.AbiTable.calleeAt, oj]) (fun _ h => by cases oj.symm.trans h) (by
              rintro ⟨-, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> cases oc.symm.trans h)
          have hopi : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some (.CmpRI (P.W g).p0.ri.cret imm) := by
            rw [hfi, hpi]
            exact oc
          obtain ⟨-, e1⟩ := BeamcProofs.RouteB.E2.step_cmpRI hopi (τ.step i hin)
          rw [e1, MState.condition_of_flags _ .Eq nofun
            (a := (τ.st i).m.regs (P.W g).p0.ri.cret.val) (b := imm.bv.signExtend 64) rfl] at hcond
          have hreg : (τ.st i).m.regs (P.W g).p0.ri.cret.val = imm.bv.signExtend 64 := by
            simpa [cmpCond] using hcond
          rw [hP.cret g] at hreg
          refine nr (.inr (.inr ⟨i, rfl, .inl ⟨edge_running (τ.step i hin), q, l, imm, .inl K, ?_⟩⟩))
          rw [hfi]
          exact ⟨hpi, hopi, hreg⟩
        · have hlt := (List.getElem?_eq_some_iff.mp ca.atOp).1
          obtain ⟨c0, y0, n0, l0, hcall, hy, w⟩ := arith_check_window hac hlt
          have hl : l0 = l := by
            obtain ⟨_, _, _, -, -, -, -, -, hj⟩ := id w
            rw [ca.atOp, hop2] at hj
            cases hj
            rfl
          subst hl
          rw [hp] at w
          exact nr (.inl (inProp_arith h0 hz hin run T hf (hP.cret g) hcall hy w hb hcond))
        · have oj : P.prog.opAt g (q.val + 1 + 1) = some (.Jcc .Eq l) := by
            rw [at_, show q.val + 1 + 1 = (τ.st k).m.pc by omega]
            exact hop1
          have oc : P.prog.opAt g (q.val + 1) = some (.CmpRI (P.W g).p0.ri.cret 0#i32) := by rw [at_]; exact o1
          obtain ⟨i, rfl, hfi, hpi⟩ := pred_at (p := q.val + 1) h0 hz hin run hf (by omega)
            (by simp [MachEv.AbiTable.calleeAt, oj]) (fun _ h => by cases oj.symm.trans h) (by
              rintro ⟨-, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> cases oc.symm.trans h)
          have hopi : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some (.CmpRI (P.W g).p0.ri.cret 0#i32) := by
            rw [hfi, hpi]
            exact oc
          obtain ⟨-, e1⟩ := BeamcProofs.RouteB.E2.step_cmpRI hopi (τ.step i hin)
          rw [e1, MState.condition_of_flags _ .Eq nofun
            (a := (τ.st i).m.regs (P.W g).p0.ri.cret.val) (b := (0#i32).bv.signExtend 64) rfl] at hcond
          have hreg : (τ.st i).m.regs (P.W g).p0.ri.cret.val = (0#i32).bv.signExtend 64 := by
            simpa [cmpCond] using hcond
          rw [hP.cret g] at hreg
          have hj2 : (P.W g).mf.ops.val[q.val + 2]? = some (.Jcc .Eq l) := by
            rw [show q.val + 2 = (τ.st k).m.pc by omega]; exact hop1
          refine nr (.inr (.inr ⟨i, rfl, .inl ⟨edge_running (τ.step i hin), q, l, 0#i32,
            .inr ⟨op, hrc, hop_r, hrhc, o1, hj2, rfl⟩, ?_⟩⟩))
          rw [hfi]
          exact ⟨hpi, hopi, hreg⟩
    · obtain ⟨⟨-, -, _, n, -, -, h3, h4⟩, ⟨-, hp, -⟩ | ⟨-, hp, -⟩⟩ := tl
      · rw [hp] at hop1
        cases hop1.symm.trans h3
      · rw [hp] at hop1
        cases hop1.symm.trans h4
    · obtain ⟨-, -, cond, l1, l', -, -, hp⟩ := ed
      rcases (I.ok _ _ hc).pb.1.labOk l' with h | ⟨l2, h⟩
      · have lt := (List.getElem?_eq_some_iff.mp hop1).1
        have le : (P.W g).mf.ops.val.length ≤ Usize.max := (P.W g).mf.ops.property
        rw [hp, h, HeapStepRun.nopos_val] at lt
        omega
      · rw [← hp, hop1] at h
        cases h
  · rw [hf] at hcall
    have oj : P.prog.opAt g (p + 1) = some (.Jmp l) := by
      rw [← hf, ← hp]
      exact hop
    obtain ⟨i, rfl, hfi, hpi⟩ := pred_at (p := p) h0 hz hin run hf hp
      (by simp [MachEv.AbiTable.calleeAt, oj]) (fun _ h => by cases oj.symm.trans h) (by
        rintro ⟨-, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> cases hcall.symm.trans h)
    refine nr (.inr (.inr ⟨i, rfl, .inr ⟨sf, ?_⟩⟩))
    show P.prog.opAt (τ.st i).func (τ.st i).m.pc = _
    rw [hfi, hpi]
    exact hcall

/-- **A value returned is no failure** (`RetSafe`). -/
theorem retSafe_of (hP : ProducerOf P)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {R : WRun P mabi} (h0 : (R.T.st 0).frames = []) : RetSafe P R := by
  rintro i hin hop h v hv ⟨run, q, l, imm, K | ⟨opR, hrc, hopR, -, -, -, -⟩, hpc, hopc, hreg⟩
  swap
  · have code : P.prog.funcs[(R.T.st (i + 1)).func]? = some (P.W (R.T.st (i + 1)).func).mf.ops.val := by
      cases hfs : P.prog.funcs[(R.T.st (i + 1)).func]? with
      | none => simp [MachEv.Prog.opAt, hfs] at hopc
      | some ops => rw [hP.ops _ _ hfs]
    have at_ : ∀ j, P.prog.opAt (R.T.st (i + 1)).func j = (P.W (R.T.st (i + 1)).func).mf.ops.val[j]? := by
      intro j
      simp [MachEv.Prog.opAt, code]
    rcases pred_step (R.T.step i hin) (framesOk_run (τ := trajOf R) h0 i (hin.le (Nat.le_succ i))) run
        (by simp [MachEv.AbiTable.calleeAt, hopc]) (by omega) (fun _ h => by cases hopc.symm.trans h) with
      ⟨a, b⟩ | ⟨pc, a, b⟩
    · have h1 : opOf P (R.T.st i) = some opR := by
        show P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some opR
        rw [a, show (R.T.st i).m.pc = q.val by omega, at_]
        exact hopR
      rcases hop with h2 | ⟨r, h2⟩ <;>
        rcases hrc with ⟨_, _, -, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h1.symm.trans h2
    · obtain rfl : pc = q.val := by omega
      rcases hrc with ⟨f, n, hp, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
      · have h1 := b.1
        have h2 : P.prog.opAt (R.T.st (i + 1)).func q.val = some (.CallFunc f n) := by rw [at_]; exact hopR
        simp [MachEv.AbiTable.calleeAt, h2, thunk f hp] at h1
      · rcases b.2 with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> rw [at_, hopR] at h1 <;> cases h1
      · rcases b.2 with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> rw [at_, hopR] at h1 <;> cases h1
  obtain ⟨imm', k, o1, conv, exc⟩ := K.cmp
  have hopc : P.prog.opAt (R.T.st (i + 1)).func (R.T.st (i + 1)).m.pc =
    some (.CmpRI (P.W (R.T.st (i + 1)).func).p0.ri.cret imm) := hopc
  have code : P.prog.funcs[(R.T.st (i + 1)).func]? = some (P.W (R.T.st (i + 1)).func).mf.ops.val := by
    cases hfs : P.prog.funcs[(R.T.st (i + 1)).func]? with
    | none => simp [MachEv.Prog.opAt, hfs] at hopc
    | some ops => rw [hP.ops _ _ hfs]
  have at_ : ∀ j, P.prog.opAt (R.T.st (i + 1)).func j = (P.W (R.T.st (i + 1)).func).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, code]
  obtain rfl : imm = imm' := by
    have h1 := hopc
    rw [at_, hpc, o1] at h1
    cases h1
    rfl
  have hx := exc { (P.W (R.T.st (i + 1)).func).p0 with last_callind := q } rfl fun _ _ _ => rfl
  obtain ⟨op, ho, alt⟩ := call_exc_value_spec hx
  rcases pred_step (R.T.step i hin) (framesOk_run (τ := trajOf R) h0 i (hin.le (Nat.le_succ i))) run
      (by simp [MachEv.AbiTable.calleeAt, hopc]) (by omega) (fun _ h => by cases hopc.symm.trans h) with
    ⟨a, b⟩ | ⟨pc, a, b⟩
  · have h1 : opOf P (R.T.st i) = some op := by
      show P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some op
      rw [a, show (R.T.st i).m.pc = q.val by omega, at_]
      exact ho
    rcases hop with h2 | ⟨r, h2⟩ <;>
      rcases alt with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> cases h1.symm.trans h2
  · obtain rfl : pc = q.val := by omega
    have hk : k = abi.TERM_THE_NON_VALUE := by
      rcases alt with ⟨f, n, rfl, -⟩ | ⟨_, _, rfl, hk, -⟩ | ⟨_, rfl, hk⟩ | ⟨rs, n, rfl, -⟩
      · refine exc_direct ho (fun hp => ?_) hx
        have h1 := b.1
        have h2 : P.prog.opAt (R.T.st (i + 1)).func q.val = some (.CallFunc f n) := by rw [at_]; exact ho
        simp [MachEv.AbiTable.calleeAt, h2, thunk f hp] at h1
      · exact hk
      · exact hk
      · exfalso
        rcases b.2 with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> rw [at_, ho] at h1 <;> cases h1
    obtain ⟨i1, c1, c2⟩ := conv
    have e : k.bv = imm.bv.signExtend 64 := imm_cast_bv c1 c2
    have e2 : (R.T.st (i + 1)).m.regs P.arch.retReg = MachEv.theNonValue :=
      hreg.trans (e.symm.trans (by rw [hk]; exact nonValue_bv))
    rw [e2] at hv
    exact FullRepr.not_theNonValue hv

/-- **`Inv`'s conclusion on one accepted run** where it holds and a listed path goes on. -/
theorem body_here {g : Nat} (F : FnFacts P g) {eC : Nat → BitVec 64} {pin : EntryPin}
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {c i : Nat} {π : Nat → Nat} {σs : State World}
    {σt : MachEv.State World} (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin cm ma pw (P.W g) c π i σs σt)
    (hpx : ∃ p ∈ P.paths g, Extends p c π i) : ∃ pi ci ar0 w0 y psT,
      InvBody (P.X g) eC pin c cm ma pw (P.W g) σs σt pi ci ar0 w0 y psT := by
  obtain ⟨p, hp, hc0, hlt, hch⟩ := hpx
  obtain ⟨xp, c', hxp, hsg, t, hpo, harm, hpe⟩ := (F.paths p).mp hp
  have lenp : p.shape.len = t.length := by rw [hpe]; rfl
  have chp : ∀ j, p.choice j = BeamcProofs.CertCheck.CutShape.choiceAt t j := fun j => by rw [hpe]; rfl
  have cst : p.shape.startCut = c' := by rw [hpe]; rfl
  obtain ⟨pi, ci, ar0, w0, hpi, hci, hA⟩ := F.acc xp c' hsg hpo
  subst hpi hci
  have ht : PathTrace (P.X g) pi ci t := ⟨hxp, hsg, harm⟩
  have hit : i < t.length := by omega
  obtain ⟨y, psT, lits, hT, hr, fa, vu⟩ := WalkPos.tgtAt_facts hA ht i hit
  exact ⟨pi, ci, ar0, w0, y, psT, hI pi ci ar0 w0 t (cst.symm.trans hc0) hA ht hit
    (fun j hj => by rw [← chp]; exact hch j hj) y psT lits hT fa vu hr⟩

/-- **The walk's position** where the invariant holds and a listed path goes on. -/
theorem tgtPc_here {g : Nat} (F : FnFacts P g) {eC : Nat → BitVec 64} {pin : EntryPin}
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {c i : Nat} {π : Nat → Nat} {σs : State World}
    {σt : MachEv.State World} (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin cm ma pw (P.W g) c π i σs σt)
    (hpx : ∃ p ∈ P.paths g, Extends p c π i) : ∃ ci y, TgtPc (P.X g) (P.W g) pin ci σt y := by
  obtain ⟨_, ci, _, _, y, _, _, _, _, -, -, -, -, -, -, h⟩ := body_here F hI hpx
  exact ⟨ci, y, h⟩

/-- **The pinned `ctx` word is the machine's `ctx` address** where the invariant holds and a listed path goes on. -/
theorem pinCtx_here {g : Nat} (F : FnFacts P g) {eC : Nat → BitVec 64} {pin : EntryPin}
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {c i : Nat} {π : Nat → Nat} {σs : State World}
    {σt : MachEv.State World} (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin cm ma pw (P.W g) c π i σs σt)
    (hpx : ∃ p ∈ P.paths g, Extends p c π i) : pin.ctx = σt.proc.ctxAddr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, ⟨h, -⟩, -⟩ := body_here F hI hpx
  exact h

end

end BeamcProofs.RouteB.Checker.RaisingRun

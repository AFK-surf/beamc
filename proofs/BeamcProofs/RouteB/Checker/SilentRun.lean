import BeamcProofs.RouteB.Checker.BranchHopOf

/-!
# The run of a silent walk step (HOP-EFF; LV, for P4)

A silent step's call `c` is reached over `Label` / `Jmp` calls only (`AbsorbLJ`). `silent_run`: one count `n` serves
both sides: the absorbed ops are `n` silent calls (`AbsorbS`), the run is at no boundary up to `k + n`, where it stands
at `c`'s op, and is at one just after it: `SegprodLand.SilentRun`, from which `SegprodLand.oneStep_of_run` gives
`HopEff`'s and `SegprodLand.tgtSel_of`'s premise `one`.

Premises: `BranchRun` at the boundary the macro step starts at and `EntryLabel`, as for BRANCH-HOP; and of the call,
that it is no `Label`, no `Jcc` and no call of the runtime's table. A return's `FrameExit` is such a step too. One after
a call with a folded exception check is not reached by an `AbsorbLJ` (E2-SEGSOUND-PREMISES (7)).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.SilentRun

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.JccSteps (kinds kinds_length call_shape)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.MacroPred
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.RouteB.Checker.RunPos (OnGoto)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.RouteB.Checker.BranchHopOf

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

section Run
variable {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0)
  (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
  {g : Nat} (T : TableOf P g)
include h0 hz thunk T

/-- **Over a `Label` / `Jmp` absorption**: the silent calls and the positions the run passes, with one count `n`; up to
position `N`, the run stands where they lead after `n` steps. -/
theorem run_absorbedLJ (CL : CutLabels P g) {N : Nat} (hin : InLen τ.len N) {x y : Nat × I64}
    (a : AbsorbLJ (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 x y) :
    (∀ l, (P.W g).mf.ops.val[y.1]? = some (.Label l) → ¬ IsCut (P.W g).p0 l) →
    ∀ k, ¬ InRes P τ.st k → (OnGoto P (τ.st k) → ¬ UnwindJump P (τ.st k)) →
      (τ.st k).func = g → (τ.st k).m.pc = x.1 →
      ∃ n, AbsorbS P.arch mabi P.prog P.tbl P.runtime (P.W g).mf (P.W g).sigs (P.W g).atoms x y n ∧
        (∀ m, k ≤ m → m < k + n → m < N → Passed P τ.st m) ∧
        (k + n ≤ N → ¬ InRes P τ.st (k + n) ∧ τ.st (k + n) = movePc (τ.st k) y.1) := by
  induction a with
  | refl x =>
    intro _ k out _ _ hp
    exact ⟨0, .refl x, fun m h1 h2 => by omega, fun _ => ⟨out, by rw [← hp]; rfl⟩⟩
  | @goto ca x y q hx hr np ok' nc lj rest ih =>
    intro hy k out hnu hf hp
    subst hx
    have gs := gotoStep_of_lj (arch := P.arch) (abi := mabi) (prog := P.prog) (tbl := P.tbl) (runtime := P.runtime)
      ca hr ok' lj T.below T.uniq
    rcases Nat.lt_or_ge k N with hlt | hge
    swap
    · -- past `N` only the silent calls are asked
      obtain ⟨n, h⟩ := rest.silent (arch := P.arch) (abi := mabi) (prog := P.prog) (tbl := P.tbl)
        (runtime := P.runtime) T.below T.uniq
      exact ⟨n + 1, .goto ca rfl hr gs h, fun m h1 _ h3 => by omega, fun h => by omega⟩
    have hgo : OnGoto P (τ.st k) := by
      unfold OnGoto
      rw [hf]
      exact ⟨T.code, ca, _, hp, hr, np, ok'⟩
    have nr : ¬ ((∃ reg n, ca.op = .CallInd reg n) ∨ ∃ reg imm, ca.op = .CmpRI reg imm) := by
      rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> rcases lj with ⟨l, hl⟩ | ⟨l, hl⟩ <;> rw [hl] at h <;> cases h
    obtain ⟨-, e1, -⟩ := absorbed_silent h0 hz thunk T (hin.le hlt) out (hnu hgo) hf hp hr np ok'
    have hnc := goto_noCallee T hf hp hr
    have hf1 : (τ.st (k + 1)).func = g := by rw [e1]; exact hf
    have hp1 : (τ.st (k + 1)).m.pc = q.val := by rw [e1]; rfl
    have af : AfterGoto (P.W g).mf.ops.val (τ.st (k + 1)).m.pc := by
      rw [hp1]
      exact afterGoto_of hr np ok' nr
    have cut : ¬ AtCut P (τ.st (k + 1)) := by
      refine not_atCut_of CL hf1 af fun l hl hc => ?_
      rw [hp1] at hl
      exact hy l (by rw [nc l hl hc]; exact hl) hc
    have hnh' : ¬ HandlerJump P (τ.st k) := by
      rintro ⟨q', c', l', hpq', -, -, hres', hop', -⟩
      have hop_ca : opOf P (τ.st k) = some ca.op := call_opAt ca (by rw [hf]; exact T.code) hp
      have h_eq : ca.op = .Jcc .Eq l' := Option.some.inj (hop_ca.symm.trans hop')
      exact not_handlerJump_of_jcc_goto (P := P) hr np ok' h_eq (q' := q') (by change ca.entry.1 = _; rw [← hp]; exact hpq') (by rwa [← hf])
    have here : Passed P τ.st k := ⟨hgo, hnu hgo, hnh', not_produced_of_goto T hf hp hr np ok' nr, hnc, cut,
      ncmp_of T.code hf hp nr⟩
    obtain ⟨n, h1, h2, h3⟩ := ih hy (k + 1) (not_inRes_succ out hnc) (not_unwind_of hf1 af) hf1 hp1
    refine ⟨n + 1, .goto ca rfl hr gs h1, fun m a b hN => ?_, fun h => ?_⟩
    · rcases Nat.lt_or_ge k m with hm | hm
      · exact h2 m hm (by omega) hN
      · obtain rfl : m = k := by omega
        exact here
    · have h' := h3 (by omega)
      rw [show k + 1 + n = k + (n + 1) by omega] at h'
      exact ⟨h'.1, by rw [h'.2, e1]; rfl⟩

/-- **A silent step's macro step**, started among no resolver's ops: from the boundary `k` over `n` silent calls to the
call `c`'s op, no boundary on the way and one just after it. -/
theorem silent_run_out (F : FnFacts P g) (E0 : EntryLabel P g) (hg : g < P.nfun) {k k' : Nat} (hlt : k < k')
    (hin : InLen τ.len k') (hB : B P τ.st k') (R : BranchRun P τ.st k) (hf : (τ.st k).func = g) {ci : Usize}
    (hs : ci.val < (P.X g).segs.val.length) {j : Nat} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hc : (P.W g).C ci j = some c) {d : I64}
    (a : AbsorbLJ (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry)
    (nl : ∀ l, c.op ≠ .Label l) (nj : ∀ cond l, c.op ≠ .Jcc cond l)
    (nc : P.tbl.calleeAt P.prog g c.pos.val = none) (out : ¬ InRes P τ.st k) :
    ∃ n, AbsorbS P.arch mabi P.prog P.tbl P.runtime (P.W g).mf (P.W g).sigs (P.W g).atoms ((τ.st k).m.pc, d)
        c.entry n ∧ (∀ i, k < i → i ≤ k + n → ¬ B P τ.st i) ∧ B P τ.st (k + n + 1) ∧
        τ.st (k + n) = movePc (τ.st k) c.pos.val ∧ ∀ m, k ≤ m → m < k + n → Passed P τ.st m := by
  have I := T.inv ci hs
  obtain ⟨n, h1, h2, h3⟩ := run_absorbedLJ h0 hz thunk T (cutLabels_of F E0) hin a
    (fun l h _ => nl l (Option.some.inj (c.atOp.symm.trans h))) k out (fun _ => R.unw) hf rfl
  -- the run comes to the call before the next boundary
  have hn : k + n < k' := by
    rcases Nat.lt_or_ge (k + n) k' with h | h
    · exact h
    · exact absurd hB (notB_of_passed R hlt fun m a b => h2 m a (by omega) b)
  have pass : ∀ m, k ≤ m → m < k + n → Passed P τ.st m := fun m a b => h2 m a b (by omega)
  obtain ⟨hri, hsi⟩ := h3 (Nat.le_of_lt hn)
  have hfi : (τ.st (k + n)).func = g := by rw [hsi]; exact hf
  have hpi : (τ.st (k + n)).m.pc = c.pos.val := by rw [hsi]; rfl
  have hopi : P.prog.opAt (τ.st (k + n)).func (τ.st (k + n)).m.pc = some c.op :=
    call_opAt c (by rw [hfi]; exact T.code) hpi
  refine ⟨n, h1, fun i a b => notB_of_passed R a fun m a' b' => pass m a' (by omega), b_of_produced ?_ ?_ ?_ (fun h => by
    obtain ⟨⟨⟨c', hc', -⟩, -⟩, -⟩ := h
    rw [hfi, hpi, nc] at hc'; cases hc') (by
      rintro ⟨i0, h1', h2', hres, hz0⟩
      rcases Nat.lt_or_ge i0 k with hlt' | hge'
      · exact R.inh ⟨i0, hlt', by omega, hres, hz0⟩
      · rcases Nat.lt_or_ge i0 (k + n) with hlt'' | hge''
        · have hc0 := (pass i0 hge' hlt'').call
          obtain ⟨⟨c', hcal', -⟩, -⟩ := hres
          rw [hc0] at hcal'; cases hcal'
        · obtain rfl : i0 = k + n := by omega
          obtain ⟨⟨c', hcal', -⟩, -⟩ := hres
          rw [hfi, hpi, nc] at hcal'; cases hcal'), hsi,
    pass⟩
  · unfold Produced
    rw [hfi]
    exact ⟨hg, ci, hs, _, c, I.lt hc, hc, hpi.symm, nl⟩
  · rintro ⟨i0, sb, hi0, hat, nobk⟩
    rcases Nat.lt_or_ge i0 k with h | h
    · exact R.stub ⟨i0, sb, h, hat, fun m a b => nobk m a (by omega)⟩
    rcases Nat.lt_or_ge i0 (k + n) with h' | h'
    · exact onGoto_noStub (pass i0 h h').goto sb hat
    obtain rfl : i0 = k + n := by omega
    obtain ⟨cd, l, hop, -⟩ := hat
    exact nj cd l (Option.some.inj (hopi.symm.trans hop))
  · rintro ⟨i, h1, h2, rs, -⟩
    exact not_inRes_succ hri (by rw [hfi, hpi]; exact nc) ⟨i, h1, h2, rs.1, fun ⟨_, _, z, _⟩ => rs.2 z⟩

omit h0 hz thunk T in
/-- **A state at a `FrameExit` is not followed by a position in a resolver's call**, unless the state is the resolver's:
the two ops after a resolver that returned are its `CmpRI` and `Jcc`, and a tail call's `FrameExit` is one past them. -/
theorem not_window_of_exit (hP : ProducerOf P) {k : Nat} (hin : InLen τ.len k) {f : U32}
    (hop : opOf P (τ.st k) = some (.FrameExit f)) : ¬ InWindow P τ.st (k + 1) := by
  rintro ⟨i, h1, h2, hr, h3⟩
  rcases Nat.lt_or_ge i k with h | h
  swap
  · obtain rfl : i = k := by omega
    obtain ⟨c, hc, hcr⟩ := hr.1.1
    unfold opOf at hop
    simp [MachEv.AbiTable.calleeAt, hop] at hc
  obtain ⟨⟨⟨c, hcal, hcr⟩, q, hq, hshape⟩, -⟩ := hr
  have s0' := τ.step i (hin.le (by omega))
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal s0'
  unfold MachEv.RowSat at hrow
  obtain ⟨hres, -, -⟩ := hrow
  rw [hP.next c hcr] at hres
  obtain ⟨hpc, hfn, -, -, -⟩ := hres
  obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i).func]? = some ops := by
    cases hf : P.prog.funcs[(τ.st i).func]? with
    | some ops => exact ⟨ops, rfl⟩
    | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf] at hcal
  have hmf := hP.ops _ _ hops
  obtain ⟨l, e1, e2⟩ : ∃ l, ops[(τ.st i).m.pc + 1]? = some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) ∧
      ops[(τ.st i).m.pc + 2]? = some (.Jcc .Eq l) := by
    rw [hmf, hq]
    rcases hshape with h | h
    · rcases h with h | h
      · obtain ⟨l, n, a, b, -⟩ := resolver_ops h
        exact ⟨l, a, b⟩
      · obtain ⟨a, l, -, -, -, b, -, -, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec h
        exact ⟨l, a, b⟩
    · obtain ⟨l, n, a, b, -⟩ := tail_ops h
      exact ⟨l, a, b⟩
  have at_ : ∀ k, P.prog.opAt (τ.st i).func k = ops[k]? := by
    intro k; simp [MachEv.Prog.opAt, hops]
  have o1 : P.prog.opAt (τ.st (i + 1)).func (τ.st (i + 1)).m.pc =
      some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by rw [hfn, hpc, at_, e1]
  unfold opOf at hop
  rcases Nat.lt_or_ge k (i + 2) with hj | hj
  · obtain rfl : k = i + 1 := by omega
    rw [o1] at hop
    cases hop
  obtain rfl : k = i + 2 := by omega
  obtain ⟨-, e⟩ := BeamcProofs.RouteB.E2.step_cmpRI o1 (τ.step (i + 1) (hin.le (by omega)))
  have o2 : P.prog.opAt (τ.st (i + 2)).func (τ.st (i + 2)).m.pc = some (.Jcc .Eq l) := by
    have f2 : (τ.st (i + 2)).func = (τ.st i).func := by rw [e]; exact hfn
    have p2 : (τ.st (i + 2)).m.pc = (τ.st i).m.pc + 2 := by
      rw [e]; simp [MState.adv, MState.setFlags, hpc]
    rw [f2, p2, at_, e2]
  rw [o2] at hop
  cases hop

/-- **A silent step's macro step**, a `FrameExit` of a return too: the run stands at `c`'s op after `n` silent calls,
which moved the pc alone. -/
theorem silent_run_at (hP : ProducerOf P) (F : FnFacts P g) (E0 : EntryLabel P g) (hg : g < P.nfun) {k k' : Nat}
    (hlt : k < k') (hin : InLen τ.len k') (hB : B P τ.st k') (R : BranchRun P τ.st k) (hf : (τ.st k).func = g)
    {ci : Usize} (hs : ci.val < (P.X g).segs.val.length) {j : Nat}
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci j = some c) {d : I64}
    (a : AbsorbLJ (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry)
    (nl : ∀ l, c.op ≠ .Label l) (nj : ∀ cond l, c.op ≠ .Jcc cond l)
    (nc : P.tbl.calleeAt P.prog g c.pos.val = none) :
    ∃ n, AbsorbS P.arch mabi P.prog P.tbl P.runtime (P.W g).mf (P.W g).sigs (P.W g).atoms ((τ.st k).m.pc, d)
        c.entry n ∧ (∀ i, k < i → i ≤ k + n → ¬ B P τ.st i) ∧ B P τ.st (k + n + 1) ∧
        τ.st (k + n) = movePc (τ.st k) c.pos.val ∧ ∀ m, k ≤ m → m < k + n → Passed P τ.st m := by
  by_cases hx : ∃ f, c.op = .FrameExit f
  swap
  · exact silent_run_out h0 hz thunk T F E0 hg hlt hin hB R hf hs hc a nl nj nc
      (R.out hf T.code a.absorb fun f h => hx ⟨f, h⟩)
  obtain ⟨f, hx⟩ := hx
  have a' := a.absorb
  generalize hy : c.entry = y at a'
  generalize hz' : ((τ.st k).m.pc, d) = z at a'
  cases a' with
  | refl =>
    -- the step starts at the `FrameExit` itself
    have hpi : (τ.st k).m.pc = c.pos.val := by
      rw [← hy] at hz'
      exact congrArg Prod.fst hz'
    have hop : opOf P (τ.st k) = some (.FrameExit f) := by
      unfold opOf
      rw [← hx]
      exact call_opAt c (by rw [hf]; exact T.code) hpi
    refine ⟨0, .refl _, fun i a b => by omega, b_of_produced ?_ ?_
      (not_window_of_exit hP (hin.le (Nat.le_of_lt hlt)) hop) (fun h => by
        obtain ⟨⟨⟨c', hc', -⟩, -⟩, -⟩ := h
        unfold opOf at hop
        simp [MachEv.AbiTable.calleeAt, hop] at hc') (by
          rintro ⟨i0, h1', h2', hres, hz0⟩
          rcases Nat.lt_or_ge i0 k with hlt' | hge'
          · exact R.inh ⟨i0, hlt', by omega, hres, hz0⟩
          · obtain rfl : i0 = k := by omega
            obtain ⟨⟨c', hcal', -⟩, -⟩ := hres
            unfold opOf at hop
            simp [MachEv.AbiTable.calleeAt, hop] at hcal'), by rw [← hpi]; rfl, fun m a b => by omega⟩
    · unfold Produced
      rw [hf]
      exact ⟨hg, ci, hs, _, c, (T.inv ci hs).lt hc, hc, hpi.symm, nl⟩
    · rintro ⟨i0, sb, hi0, hat, nobk⟩
      rcases Nat.lt_or_ge i0 k with h | h
      · exact R.stub ⟨i0, sb, h, hat, fun m a b => nobk m a (by omega)⟩
      obtain rfl : i0 = k := by omega
      obtain ⟨cd, l, h', -⟩ := hat
      rw [hop] at h'
      cases h'
  | goto c' hx' hr _ _ _ _ =>
    subst hx'
    rw [← hz', ← hy]
    refine silent_run_out h0 hz thunk T F E0 hg hlt hin hB R hf hs hc a nl nj nc
      (R.res c'.op ?_ (goto_notExit c' hr))
    have e : (τ.st k).m.pc = c'.pos.val := congrArg Prod.fst hz'
    unfold opOf MachEv.Prog.opAt
    rw [hf, T.code, e]
    exact c'.atOp

/-- **A silent step's macro step** (HOP-EFF's `run`), as `silent_run_at` without the states. -/
theorem silent_run (hP : ProducerOf P) (F : FnFacts P g) (E0 : EntryLabel P g) (hg : g < P.nfun) {k k' : Nat}
    (hlt : k < k') (hin : InLen τ.len k') (hB : B P τ.st k') (R : BranchRun P τ.st k) (hf : (τ.st k).func = g)
    {ci : Usize} (hs : ci.val < (P.X g).segs.val.length) {j : Nat}
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci j = some c) {d : I64}
    (a : AbsorbLJ (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry)
    (nl : ∀ l, c.op ≠ .Label l) (nj : ∀ cond l, c.op ≠ .Jcc cond l)
    (nc : P.tbl.calleeAt P.prog g c.pos.val = none) :
    ∃ n, AbsorbS P.arch mabi P.prog P.tbl P.runtime (P.W g).mf (P.W g).sigs (P.W g).atoms ((τ.st k).m.pc, d)
        c.entry n ∧ (∀ i, k < i → i ≤ k + n → ¬ B P τ.st i) ∧ B P τ.st (k + n + 1) :=
  have ⟨n, h1, h2, h3, _⟩ := silent_run_at (mabi := mabi) h0 hz thunk T hP F E0 hg hlt hin hB R hf hs hc a nl nj nc
  ⟨n, h1, h2, h3⟩

end Run

end BeamcProofs.RouteB.Checker.SilentRun

import BeamcProofs.CertCheck.OpEnds
import BeamcProofs.RouteB.Checker.EmptyCall

/-!
# The path's end at a cut (EMPTY-STEPS; LV)

`StepW` (at a `plain` step), `StepSrc` and `SrcMove` ask that a path's last step comes to a cut point, `R.Cut k'`. That
step is the `End Edge` of a cut `Label`, of a `Jmp` to a cut or of a `Jcc` (`SegprodTrace.end_ops`), and

* it is an empty step where the machine is already at the cut (`empty_call`): from `(k, 0)` to `(k, 1)`;
* else a macro step to the cut's `Label`, with nothing left of the path there (`arr = 0`): over absorbed ops only
  (`macro_label`), or by the `Jmp` (`macro_jmp`). It is no `Jcc`'s (`not_edge`): the machine is at the cut then, and the
  edge is its empty step.

`cut_end` puts them together at an `End` step of an accepted run; `plain_end` is it for a listed path whose last step
is of the kind `plain`, in the form `StepW` asks. Named premise: `run` (`BranchRun`, at a macro step).
-/

namespace BeamcProofs.RouteB.Checker.EmptyEnd

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutChecked (EmptyPos)
open BeamcProofs.CertCheck.CutShape (choiceAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.JccSteps (inCall_end jcc_end edgeStep_of)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutPathsOf (cpathOf)
open BeamcProofs.RouteB.Checker.CutWholeRuns (edgeW)
open BeamcProofs.RouteB.Checker.EmptyCall (SegsOk np_step)
open BeamcProofs.RouteB.Checker.EmptyMoved
open BeamcProofs.RouteB.Checker.EmptySel
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.EmptyWire (trajOf)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RunPos
open BeamcProofs.RouteB.Checker.WalkPos
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **A `Jcc`'s `End Edge` is not its call's first step.** -/
theorem edge_past {W : SegCalls} {c : Call W.mf W.sigs W.atoms} {n : Nat} (h : EdgeStep W c n)
    (lo : c.pB.steps.val.length ≤ n) : c.pB.steps.val.length < n := by
  obtain ⟨-, ⟨cond, l, hop⟩, b, hb, hk⟩ := h
  obtain ⟨-, _, ks, _, _, hl, -, hj, -⟩ := jcc_end c hop lo hb hk
  rcases hl with ⟨-, -, _, _, _, rfl | rfl⟩ | ⟨_, -, -, _, _, _, _, rfl⟩ <;>
    simp only [List.length_cons, List.length_nil] at hj <;> omega

/-- **A `Jmp` that pushed a step is to a cut.** -/
theorem jmp_cut {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {c : Call mf sigs atoms} {l : U32} (hop : c.op = .Jmp l) (h : c.pB.steps.val.length < c.pA.steps.val.length) :
    ∃ cc, mach_verify.segprod.cut_of c.pB l = ok cc ∧ cc ≠ opt_verify.seg.NONE := by
  have e := c.eq
  rw [hop] at e
  unfold mach_verify.segprod.one_op at e
  try dsimp only at e
  obtain ⟨_, -, e⟩ := (bind_eq_ok _ _ _).mp e
  split at e
  · have e1 := Result.ok_injective e
    simp only [Prod.mk.injEq] at e1
    rw [← e1.2.1] at h
    exact absurd h (Nat.lt_irrefl _)
  · obtain ⟨cc, hcc, e⟩ := (bind_eq_ok _ _ _).mp e
    split at e
    · rename_i hne
      exact ⟨cc, hcc, by simpa using hne⟩
    · have e1 := Result.ok_injective e
      simp only [Prod.mk.injEq] at e1
      rw [← e1.2.1] at h
      exact absurd h (Nat.lt_irrefl _)

/-- What the producer goes over at `m`, without `Passed`'s word on the position after it. -/
structure Over (P : WProg World) (st : Nat → MachEv.State World) (m : Nat) : Prop where
  goto : OnGoto P (st m)
  np : ¬ Produced P (st m)
  call : P.tbl.calleeAt P.prog (st m).func (st m).m.pc = none
  nu : ¬ UnwindJump P (st m)
  nh : ¬ HandlerJump P (st m)
  ncmp : ∀ r imm, opOf P (st m) ≠ some (.CmpRI r imm)

/-- **Over ops the producer goes over nothing is left of a path**: no stub's label and no resolver's call's end is
met, and no op with a step. -/
theorem arr_over {st : Nat → MachEv.State World} {k j : Nat} (R : BranchRun P st k) (hkj : k < j)
    (out : ¬ InRes P st k) (over : ∀ m, k ≤ m → m < j → OnGoto P (st m) ∧
      P.tbl.calleeAt P.prog (st m).func (st m).m.pc = none) :
    ¬ StubBack P st j ∧ ¬ AfterWindow P st j ∧ ¬ InStub P st j := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, sb, hi, hat, -, nobk⟩
    rcases Nat.lt_or_ge i k with h | h
    · exact R.stub ⟨i, sb, h, hat, fun m a b => nobk m a (by omega)⟩
    · exact onGoto_noStub (over i h hi).1 sb hat
  · rintro ⟨i, rs, hi⟩
    rcases Nat.lt_or_ge i k with h | h
    · exact out ⟨i, h, by omega, rs.1, fun ⟨_, _, z, _⟩ => rs.2 z⟩
    · obtain ⟨_, hc, -⟩ := rs.1.1
      cases hc.symm.trans (over i h (by omega)).2
  · rintro ⟨i, sb, hi, hat, nobk⟩
    rcases Nat.lt_or_ge i k with h | h
    · exact R.stub ⟨i, sb, h, hat, fun m a b => nobk m a (by omega)⟩
    · exact onGoto_noStub (over i h hi).1 sb hat

section Run
variable {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0)
  (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
  {g : Nat} (T : TableOf P g) (CL : CutLabels P g)
include h0 hz thunk T CL

/-- **Over the absorbed ops up to where they lead**, a cut's `Label` too (`run_absorbed` stops before one): the run
comes there with the pc alone moved, or is still on them at `n`. -/
theorem run_to {n k0 : Nat} (hin : InLen τ.len n) {x y : Nat × I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 x y) :
    ∀ k, k0 ≤ k → k ≤ n → (∀ m, k0 ≤ m → m < k → Passed P τ.st m) → ¬ InRes P τ.st k →
      (OnGoto P (τ.st k) → ¬ UnwindJump P (τ.st k)) →
      (τ.st k).func = g → (τ.st k).m.pc = x.1 →
      (∃ i, k ≤ i ∧ i ≤ n ∧ τ.st i = movePc (τ.st k) y.1 ∧ ∀ m, k0 ≤ m → m < i → Over P τ.st m) ∨
      ∀ m, k0 ≤ m → m < n → Passed P τ.st m := by
  induction a with
  | refl x =>
    intro k _ hk hist _ _ _ hp
    exact .inl ⟨k, Nat.le_refl k, hk, by rw [← hp]; rfl, fun m h1 h2 =>
      ⟨(hist m h1 h2).goto, (hist m h1 h2).np, (hist m h1 h2).call, (hist m h1 h2).nu, (hist m h1 h2).nh, (hist m h1 h2).ncmp⟩⟩
  | @goto ca x y q hx hr np ok' nc rest ih =>
    intro k hk0 hk hist out hnu hf hp
    subst hx
    rcases Nat.lt_or_ge k n with hlt | hge
    swap
    · obtain rfl : k = n := by omega
      exact .inr hist
    have hgo : OnGoto P (τ.st k) := by
      unfold OnGoto
      rw [hf]
      exact ⟨T.code, ca, _, hp, hr, np, ok'⟩
    have nr : ¬ ((∃ reg n, ca.op = .CallInd reg n) ∨ ∃ reg imm, ca.op = .CmpRI reg imm) := fun h =>
      out (inRes_of h0 hz thunk T (hin.le hlt) hf hp hr ok' h)
    obtain ⟨-, e1, -⟩ := absorbed_silent h0 hz thunk T (hin.le hlt) out (hnu hgo) hf hp hr np ok'
    have hnc := goto_noCallee T hf hp hr
    have npk := not_produced_of_goto T hf hp hr np ok' nr
    have hf1 : (τ.st (k + 1)).func = g := by rw [e1]; exact hf
    have hp1 : (τ.st (k + 1)).m.pc = q.val := by rw [e1]; rfl
    have af : AfterGoto (P.W g).mf.ops.val (τ.st (k + 1)).m.pc := by
      rw [hp1]
      exact afterGoto_of hr np ok' nr
    by_cases hcl : ∃ l, (P.W g).mf.ops.val[q.val]? = some (.Label l) ∧ IsCut (P.W g).p0 l
    · -- the absorption ends at a cut's `Label`
      obtain ⟨l, hl, hc⟩ := hcl
      refine .inl ⟨k + 1, Nat.le_succ k, hlt, by rw [e1, nc l hl hc], fun m h1 h2 => ?_⟩
      rcases Nat.lt_or_ge m k with h | h
      · exact ⟨(hist m h1 h).goto, (hist m h1 h).np, (hist m h1 h).call, (hist m h1 h).nu, (hist m h1 h).nh, (hist m h1 h).ncmp⟩
      · obtain rfl : m = k := by omega
        have hnh' : ¬ HandlerJump P (τ.st m) := by
          rintro ⟨q', c', l', hpq', -, -, hres', hop', -⟩
          have hop_ca : opOf P (τ.st m) = some ca.op := call_opAt ca (by rw [hf]; exact T.code) hp
          have h_eq : ca.op = .Jcc .Eq l' := Option.some.inj (hop_ca.symm.trans hop')
          exact BranchHopOf.not_handlerJump_of_jcc_goto (P := P) hr np ok' h_eq (q' := q')
            (by change ca.entry.1 = _; rw [← hp]; exact hpq') (by rwa [← hf])
        exact ⟨hgo, npk, hnc, hnu hgo, hnh', ncmp_of T.code hf hp nr⟩
    have cut : ¬ AtCut P (τ.st (k + 1)) :=
      not_atCut_of CL hf1 af fun l hl hc => hcl ⟨l, by rw [← hp1]; exact hl, hc⟩
    have hist' : ∀ m, k0 ≤ m → m < k + 1 → Passed P τ.st m := by
      intro m h1 h2
      rcases Nat.lt_or_ge m k with h | h
      · exact hist m h1 h
      · obtain rfl : m = k := by omega
        have hnh' : ¬ HandlerJump P (τ.st m) := by
          rintro ⟨q', c', l', hpq', -, -, hres', hop', -⟩
          have hop_ca : opOf P (τ.st m) = some ca.op := call_opAt ca (by rw [hf]; exact T.code) hp
          have h_eq : ca.op = .Jcc .Eq l' := Option.some.inj (hop_ca.symm.trans hop')
          exact BranchHopOf.not_handlerJump_of_jcc_goto (P := P) hr np ok' h_eq (q' := q')
            (by change ca.entry.1 = _; rw [← hp]; exact hpq') (by rwa [← hf])
        exact ⟨hgo, hnu hgo, hnh', npk, hnc, cut, ncmp_of T.code hf hp nr⟩
    rcases ih (k + 1) (by omega) hlt hist' (not_inRes_succ out hnc) (not_unwind_of hf1 af)
      hf1 hp1 with
      ⟨i, h1, h2, h3, h4⟩ | h
    · exact .inl ⟨i, by omega, h2, by rw [h3, e1]; rfl, h4⟩
    · exact .inr h

omit CL in
/-- **After ops the producer goes over** the run is in the function, among no resolver's ops, and just after an op of
theirs. -/
theorem after_passed {k : Nat} (out : ¬ InRes P τ.st k) (hf : (τ.st k).func = g) :
    ∀ d, InLen τ.len (k + d) → (∀ m, k ≤ m → m < k + d → Passed P τ.st m) →
      (τ.st (k + d)).func = g ∧ ¬ InRes P τ.st (k + d) ∧
        (0 < d → AfterGoto (P.W g).mf.ops.val (τ.st (k + d)).m.pc)
  | 0, _, _ => ⟨hf, out, fun h => absurd h (Nat.lt_irrefl _)⟩
  | d + 1, hin, pass => by
    obtain ⟨hf0, out0, -⟩ := after_passed out hf d (hin.le (by omega)) fun m a b => pass m a (by omega)
    have h := pass (k + d) (by omega) (by omega)
    have hgo := h.goto
    unfold OnGoto at hgo
    rw [hf0] at hgo
    obtain ⟨-, ca, q, hp, hr, np, ok'⟩ := hgo
    have nr : ¬ ((∃ reg n, ca.op = .CallInd reg n) ∨ ∃ reg imm, ca.op = .CmpRI reg imm) := fun h =>
      out0 (inRes_of h0 hz thunk T hin hf0 hp hr ok' h)
    obtain ⟨-, e1, -⟩ := absorbed_silent h0 hz thunk T hin out0 h.nu hf0 hp hr np ok'
    have e2 : τ.st (k + (d + 1)) = movePc (τ.st (k + d)) q.val := e1
    refine ⟨by rw [e2]; exact hf0, not_inRes_succ out0 h.call, fun _ => ?_⟩
    rw [e2]
    exact afterGoto_of hr np ok' nr

omit h0 hz thunk CL in
/-- A `Jmp` just after an op the producer goes over follows no `CallRt Raise`: it is no unwinding jump. -/
theorem jmp_notUnwind {s : MachEv.State World} (hf : s.func = g) {l : U32}
    (hop : P.prog.opAt s.func s.m.pc = some (.Jmp l)) (af : AfterGoto (P.W g).mf.ops.val s.m.pc) :
    ¬ UnwindJump P s := by
  have at_ : ∀ j, P.prog.opAt s.func j = (P.W g).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, hf, T.code]
  rintro (⟨l', h, -⟩ | ⟨l', p, sf, -, hpc, hcall⟩)
  · cases hop.symm.trans h
  · rw [at_] at hop hcall
    rcases af with ⟨l2, h⟩ | ⟨p', hp', h⟩
    · cases hop.symm.trans h
    · obtain rfl : p' = p := by omega
      rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases hcall.symm.trans h

variable (hg : g < P.nfun) (F : FnFacts P g) {k k' : Nat} (hlt : k < k') (hin : InLen τ.len k') (hB : B P τ.st k')
  (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j) (R : BranchRun P τ.st k) (hf : (τ.st k).func = g) {ci : Usize}
  (hs : ci.val < (P.X g).segs.val.length) {n : Nat} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
  (hc : (P.W g).C ci n = some c) {d : I64}
  (ha : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry)
include hg F hlt hin hB nB R hf hs hc ha

/-- **The macro step to a cut's `Label` over absorbed ops**: the `End Edge` is that step. `ne`: the machine is not at
the `Label` yet. -/
theorem macro_label {l : U32} (hop : c.op = .Label l) (ne : c.pos.val ≠ (τ.st k).m.pc) :
    CutAt P τ.st (k', 0) ∧ τ.st k' = movePc (τ.st k) c.pos.val ∧
      ∀ m, k ≤ m → m < k' → P.tbl.calleeAt P.prog (τ.st m).func (τ.st m).m.pc = none ∧
        ¬ UnwindJump P (τ.st m) ∧ ∀ r imm, opOf P (τ.st m) ≠ some (.CmpRI r imm) := by
  have out : ¬ InRes P τ.st k := R.out hf T.code ha fun f h => by rw [hop] at h; cases h
  rcases run_to h0 hz thunk T CL (k0 := k) hin ha k (Nat.le_refl k) (Nat.le_of_lt hlt) (fun m h1 h2 => by omega) out
    (fun _ => R.unw) hf rfl with ⟨i, h1, h2, h3, over⟩ | h
  swap
  · exact absurd hB (notB_of_passed R hlt h)
  have hpi : (τ.st i).m.pc = c.pos.val := by rw [h3]; rfl
  have hki : k < i := by
    rcases Nat.lt_or_eq_of_le h1 with h | rfl
    · exact h
    · exact absurd hpi.symm ne
  obtain ⟨hsb, haw, hst⟩ := arr_over R hki out fun m a b => ⟨(over m a b).goto, (over m a b).call⟩
  have hcut : Cut P τ.st i := by
    obtain ⟨e, he, hpe⟩ := F.cutLabel ci hs n c l hc hop
    refine ⟨?_, hst⟩
    unfold AtCut
    rw [show (τ.st i).func = g by rw [h3]; exact hf]
    exact ⟨hg, e, he, hpi.trans hpe⟩
  obtain rfl : i = k' := by
    rcases Nat.lt_or_eq_of_le h2 with h | h
    · exact absurd (cut_sub hcut) (nB i hki h)
    · exact h
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have om := over m (by omega) (Nat.lt_succ_self m)
  refine ⟨⟨hcut, (arr_absorbed hsb haw om.np ?_ om.nh).symm⟩, h3, fun m a b =>
    ⟨(over m a b).call, (over m a b).nu, (over m a b).ncmp⟩⟩
  rintro ⟨op, h4, he⟩
  obtain ⟨hfn, ca, q, hpc, hr, -⟩ := om.goto
  have h5 : opOf P (τ.st m) = some ca.op := call_opAt ca hfn hpc
  rw [h4] at h5
  cases h5
  exact BeamcProofs.CertCheck.SegprodLand.call_endOp_not_goto ca he hr

/-- **The macro step of a `Jmp` to a cut**: the `End Edge` is that step. -/
theorem macro_jmp {l : U32} (hop : c.op = .Jmp l) (hcc : ∃ cc, mach_verify.segprod.cut_of c.pB l = ok cc ∧
    cc ≠ opt_verify.seg.NONE) :
    CutAt P τ.st (k', 0) ∧ τ.st k' = movePc (τ.st k) (labelAt c.pB l) ∧
      ∀ m, k ≤ m → m < k' → P.tbl.calleeAt P.prog (τ.st m).func (τ.st m).m.pc = none ∧
        ¬ UnwindJump P (τ.st m) ∧ ∀ r imm, opOf P (τ.st m) ≠ some (.CmpRI r imm) := by
  have nx : ∀ f, c.op ≠ .FrameExit f := fun f h => by rw [hop] at h; cases h
  have out := R.out hf T.code ha nx
  obtain ⟨i, hki, hik, -, hsi, hri, pass⟩ := reach_call h0 hz thunk T CL (Nat.le_of_lt hlt) hin
    (fun h => notB_of_passed R hlt h hB) R hf ha (fun l' h => by rw [hop] at h; cases h) out
  have hfi : (τ.st i).func = g := by rw [hsi]; exact hf
  have hfni : P.prog.funcs[(τ.st i).func]? = some (P.W g).mf.ops.val := by rw [hfi]; exact T.code
  have hopi : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some (.Jmp l) := by
    rw [call_opAt c hfni (by rw [hsi]; rfl), hop]
  have cali : P.tbl.calleeAt P.prog (τ.st i).func (τ.st i).m.pc = none := by simp [MachEv.AbiTable.calleeAt, hopi]
  obtain ⟨-, q, hq, e⟩ := step_jmp hfni (τ.step i (hin.le hik)) hopi
  have hst : ¬ InStub P τ.st (i + 1) := by
    rintro ⟨i0, sb, hi0, hat, nobk⟩
    rcases Nat.lt_or_ge i0 k with h | h
    · exact R.stub ⟨i0, sb, h, hat, fun m a b => nobk m a (by omega)⟩
    rcases Nat.lt_or_ge i0 i with h' | h'
    · exact onGoto_noStub (pass i0 h h').goto sb hat
    obtain rfl : i0 = i := by omega
    obtain ⟨cd', l', hop', -⟩ := hat
    cases hopi.symm.trans hop'
  obtain ⟨cc, hcc, hne⟩ := hcc
  have hq' : labelAt c.pB l = q := F.edgePc ci hs n c l cc q hc hcc hne hq
  have hcut : Cut P τ.st (i + 1) := by
    obtain ⟨e', he, hpe⟩ := F.edgeCut ci hs n c l cc hc hcc hne
    refine ⟨?_, hst⟩
    unfold AtCut
    rw [show (τ.st (i + 1)).func = g by rw [e]; exact hfi]
    exact ⟨hg, e', he, by rw [e]; exact hq'.symm.trans hpe⟩
  obtain rfl : k' = i + 1 := by
    rcases Nat.lt_or_ge (i + 1) k' with h | h
    · exact absurd (cut_sub hcut) (nB _ (by omega) h)
    · omega
  refine ⟨⟨hcut, (arr_jmp ?_ ?_ hopi).symm⟩, by rw [e, hsi, hq']; rfl, fun m a b => ?_⟩
  rotate_right
  · rcases Nat.lt_or_ge m i with h | h
    · exact ⟨(pass m a h).call, (pass m a h).nu, (pass m a h).ncmp⟩
    · obtain rfl : m = i := by omega
      refine ⟨cali, ?_, fun r imm h => by cases hopi.symm.trans h⟩
      rcases Nat.lt_or_eq_of_le hki with h | rfl
      · obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
        exact jmp_notUnwind T hfi hopi ((after_passed h0 hz thunk T out hf d (hin.le (by omega)) pass).2.2 (by omega))
      · exact R.unw
  · rintro ⟨i0, sb, hi0, hat, -, nobk⟩
    rcases Nat.lt_or_ge i0 k with h | h
    · exact R.stub ⟨i0, sb, h, hat, fun m a b => nobk m a (by omega)⟩
    rcases Nat.lt_or_ge i0 i with h' | h'
    · exact onGoto_noStub (pass i0 h h').goto sb hat
    obtain rfl : i0 = i := by omega
    obtain ⟨cd', l', hop', -⟩ := hat
    cases hopi.symm.trans hop'
  · rintro ⟨i0, rs, hi0⟩
    rcases Nat.lt_or_ge i0 k with h | h
    · exact out ⟨i0, h, by omega, rs.1, fun ⟨_, _, z, _⟩ => rs.2 z⟩
    rcases Nat.lt_or_ge i0 i with h' | h'
    · obtain ⟨_, hc, -⟩ := rs.1.1
      cases hc.symm.trans (pass i0 h h').call
    obtain rfl : i0 = i := by omega
    obtain ⟨_, hc, -⟩ := rs.1.1
    cases hc.symm.trans cali

end Run

/-! ## The path's last step -/

/-- **Where the edge a call pushed leads**: the label `l'` of a `Label`, a `Jmp` or a `Jcc` (a cold stub's way back),
and the position `q` the run comes to: the `Label` itself, or the producer's position of `l'`. -/
def EdgeTo (W : SegCalls) (c : Call W.mf W.sigs W.atoms) (l' : U32) (q : Nat) : Prop :=
  (c.op = .Label l' ∧ q = c.pos.val) ∨ (c.op = .Jmp l' ∧ q = labelAt c.pB l') ∨
    ∃ cond l, c.op = .Jcc cond l ∧ EdgeLabel W c l l' ∧ q = labelAt c.pB l'

variable {R : WRun P mabi} {g k0 c i : Nat} {eC : Nat → BitVec 64} {pin : EntryPin} {π : Nat → Nat}
  {σs : State World}

/-- **The walk's position of an accepted run at `i`** (`at_inv`, with the invariant's body). -/
theorem onWalk_at (hg : g < P.nfun) {x : Nat × Nat} (trav : R.Trav g c k0 i x)
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st x.1)) {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hp : InvPath (P.X g) c π i pi ci ar0 w0 tr) :
    ∃ y ch, OnWalk R g pin ci y x ∧ TgtPc (P.X g) (P.W g) pin ci (R.T.st x.1) y ∧
      tr[i]? = some (y.2.2.1.step.val, ch) := by
  obtain ⟨hcc, hA, ht, hlt, hch⟩ := hp
  obtain ⟨y, psT, lits, hT, hr, fa, vu⟩ := tgtAt_facts hA ht i hlt
  have hb := (hI pi ci ar0 w0 tr hcc hA ht hlt hch y psT lits hT fa vu hr).1
  have hpcT : TgtPc (P.X g) (P.W g) pin ci (R.T.st x.1) y := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := hb
    exact h
  have h' := hpcT
  obtain ⟨-, _, c1, _, -, I, hc, -⟩ := h'
  subst hcc
  rcases step_of_trace hT ht hr with ⟨ch, h⟩ | h
  · exact ⟨y, ch, ⟨hg, k0, eC, pi, ar0, w0, tr, i, psT, lits, σs, trav, hA, ht, hlt, hT, hr, fa, hb⟩, hpcT, h⟩
  · have := I.lt hc
    have := I.cap
    omega

/-- Steps at no runtime call show no event. -/
theorem evs_silent (T : WTrace P mabi) : ∀ n k, InLen T.len (k + n) →
    (∀ m, k ≤ m → m < k + n → P.tbl.calleeAt P.prog (T.st m).func (T.st m).m.pc = none) → T.evs k n = []
  | 0, _, _, _ => rfl
  | n + 1, k, hin, h => by
    have h1 := BeamcProofs.RouteB.Checker.MacroWindow.silent_off
      (T.step k (hin.le (by omega))) (h k (Nat.le_refl k) (by omega))
    have h2 := evs_silent T n (k + 1) (by rw [show k + 1 + n = k + (n + 1) by omega]; exact hin)
      fun m a b => h m (by omega) (by omega)
    show T.ev k ++ T.evs (k + 1) n = []
    rw [h1, h2]
    rfl

/-- **A path's last step comes to a cut point**, when its call is a `Label`, a `Jmp` or a `Jcc` (`ops`), it shows no
event, and nothing of the machine changes but the pc, which is then the position of the label the edge leads to
(`EdgeTo`). `run`: at a macro step only. -/
theorem cut_end (fn : ∀ g, g < P.nfun → FnFacts P g)
    (hops : ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val) (hRB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st)
    (hE : R.E = E P R.T.st R.T.len) (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (hnd : ∀ i, InLen R.T.len (i + 1) → AtHandlerResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0 →
      (InLen R.T.len (i + 8) → HandlerJump P (R.T.st (i + 8))) ∧
      ∀ m, InLen R.T.len m → i < m → m ≤ i + 8 → ¬ LeadOp P (R.T.st m))
    (htr : ∀ i, InLen R.T.len (i + 1) → WalkReach.TrampolineJump P (R.T.st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (R.T.st i0) ∧ (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0)
    (hg : g < P.nfun) (T : TableOf P g) (CL : CutLabels P g)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1)
    (trav : R.Trav g c k0 i k) (hop : R.T.hop R.B R.E k ev k')
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1)) (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k)
    (run : k.2 = R.E k.1 → BranchRun P R.T.st k.1) {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    {tr : List (Nat × Nat)} (hp : InvPath (P.X g) c π i pi ci ar0 w0 tr) (hs : ci.val < (P.X g).segs.val.length)
    {n ch : Nat} (hn : tr[i]? = some (n, ch)) {a : SymStep}
    (ha : (P.X g).segs.val[ci.val].steps.val[n]? = some a) (hk : a.kind = .End)
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci n = some cl)
    (ops : (∃ l, cl.op = .Label l) ∨ (∃ l, cl.op = .Jmp l) ∨ ∃ cond l, cl.op = .Jcc cond l) :
    (R.Cut k' ∧ ¬ R.U k'.1) ∧ ev = [] ∧ ∃ l' q, EdgeTo (P.W g) cl l' q ∧ R.T.st k'.1 = movePc (R.T.st k.1) q := by
  have I : Inv (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 (P.X g).segs.val[ci.val].steps.val (P.W g).arF
    ((P.W g).C ci) := T.inv ci hs
  obtain ⟨y, ch', ow, hpc, hstep⟩ := onWalk_at hg trav hI hp
  obtain ⟨rfl, rfl⟩ : n = y.2.2.1.step.val ∧ ch = ch' := by
    rw [hn] at hstep
    exact Prod.mk.inj (Option.some.inj hstep)
  have hedge : ∀ cond l, cl.op = .Jcc cond l → EdgeStep (P.W g) cl y.2.2.1.step.val := fun cond l h =>
    edgeStep_of I ha hk hc h
  have past : ∀ cond l, cl.op = .Jcc cond l → cl.pB.steps.val.length < y.2.2.1.step.val := fun cond l h =>
    edge_past (hedge cond l h) (inCall_end I ha hk hc h).1
  have epk := ep pi ci ar0 w0 tr hp _ ch cl hn hc
  obtain ⟨k, e⟩ := k
  obtain ⟨k', e'⟩ := k'
  rcases hop with ⟨he, hk1, hev, -⟩ | ⟨he, h2, hlt, hB, nB, hlen, hev⟩
  · -- an empty step: the machine is at the cut
    cases hk1
    obtain ⟨hcc, -, ht, -, -⟩ := hp
    obtain ⟨c1, hc1, h⟩ := empty_call fn hops hRB hC hE abs hnd htr hg CL stubB sf trav he hcc ht hstep hpc
      (fun c1 h1 h0 => by
        rw [hc] at h1
        cases h1
        exact epk.1 (.inl h0))
      (fun c1 h1 he0 hnc => by
        rw [hc] at h1; cases h1
        exact epk.2.2.1 he0 hnc)
    rw [hc] at hc1
    cases hc1
    rcases h with ⟨lc, hf1, -⟩ | ⟨-, h, at'⟩ | hh | ⟨hCl, -⟩
    · exfalso
      rcases ops with ⟨l, h⟩ | ⟨l, h⟩ | ⟨cond, l, h⟩
      · exact lc.not_label l h
      · rcases lc with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, _, h', -⟩ <;> cases h.symm.trans h'
      · have := past cond l h
        omega
    · refine ⟨⟨h, trav.2.2⟩, hev, ?_⟩
      rcases at' with ⟨l, h1, h2⟩ | ⟨d, -, -, cond, l, l', h1, h2, h3⟩
      · exact ⟨l, _, .inl ⟨h1, h2.symm⟩, rfl⟩
      · exact ⟨l', _, .inr (.inr ⟨cond, l, h1, h2, h3⟩), rfl⟩
    · rcases hh with ⟨hh_arr, hlt_a, h_sub⟩
      exfalso
      have h_arr : arr P R.T.st k = 2 := by
        have h_cut_np : Cut P R.T.st k ∧ ¬ InProp P R.T.st k := by
          by_contra h
          unfold arr at hlt_a
          rw [ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩, ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩] at hlt_a
          omega
        unfold arr
        rw [ite_eq_left ⟨h_cut_np.1, h_cut_np.2, hh_arr⟩]
      have hcut_k : Cut P R.T.st k := by
        unfold arr at h_arr
        split at h_arr
        · rename_i h; exact h.1
        · split at h_arr <;> omega
      have hc2 : R.Cut (k, 2) := by rw [hC]; exact ⟨hcut_k, h_arr.symm⟩
      have he_lt2 : e < 2 := by rw [← h_arr]; exact hlt_a
      rcases h_sub with ⟨l, hlab⟩ | ⟨-, ne, ncl, -⟩
      · by_cases he0 : e = 0
        · have hnc0 : ¬ R.Cut (k, e) := fun hc0 => by
            rw [hC] at hc0
            have : e = arr P R.T.st k := hc0.2
            omega
          obtain ⟨-, ⟨cond, l', hop⟩, -⟩ := epk.2.1 he0 hnc0 hc2
          rw [hlab] at hop; cases hop
        · have he1 : e = 1 := by omega
          have hnc1 : ¬ R.Cut (k, e) := fun hc1 => by
            rw [hC] at hc1
            have : e = arr P R.T.st k := hc1.2
            omega
          obtain ⟨-, ⟨cond, l', hop⟩, -⟩ := epk.2.2.2 he1 hnc1 hc2
          rw [hlab] at hop; cases hop
      · by_cases he0 : e = 0
        · have hnc0 : ¬ R.Cut (k, e) := fun hc0 => by
            rw [hC] at hc0
            have : e = arr P R.T.st k := hc0.2
            omega
          exact ncl (epk.2.1 he0 hnc0 hc2)
        · have he1 : e = 1 := by omega
          have hnc1 : ¬ R.Cut (k, e) := fun hc1 => by
            rw [hC] at hc1
            have : e = arr P R.T.st k := hc1.2
            omega
          exact ne (epk.2.2.2 he1 hnc1 hc2)
    · obtain ⟨hd, -, -, b, -, hb, hkb, -⟩ := hCl
      obtain ⟨-, b', hb', same⟩ := BeamcProofs.RouteB.Checker.EmptyInner.pushed_step I (fun _ _ hr => by rw [hd] at hr; cases hr) ha hc
      rw [hb] at hb'
      cases hb'
      have hkf : a.kind = .Float := kind_of_skel (by have h1 := same.1; rw [hkb] at h1; exact h1) fun _ _ _ e => by cases e
      rw [hk] at hkf
      cases hkf
  -- a macro step
  obtain rfl : e' = 0 := h2
  obtain rfl : e = R.E k := he
  have hin : InLen R.T.len k' := fun n h => by
    have h1 : k < k' := hlt
    have := hlen (k' - 1) (by show k' - 1 < k'; omega) n h
    omega
  have rk := run rfl
  have hfg : (R.T.st k).func = g := hpc.1.trans (fn g hg).func
  -- at a cut point the walk is at a path's first step, or at no `Label` and no edge
  have cutk : ∀ a, R.Cut (k, a) → Cut P R.T.st k := fun a h => by rw [hC] at h; exact h.1
  have atc := fun h : Cut P R.T.st k => at_cut fn hops hRB hC hE abs hnd htr h ow hc
  obtain ⟨-, _, c1, d, -, -, hc1, pos, -⟩ := hpc
  rw [hc] at hc1
  cases hc1
  have nJ : ∀ cond l, cl.op ≠ .Jcc cond l := by
    intro cond l h
    have h3 := past cond l h
    by_cases hcut : Cut P R.T.st k
    · rcases atc hcut with ⟨h4, -⟩ | ⟨-, h4, -⟩
      · omega
      · exact h4 (hedge cond l h)
    by_cases h5 : R.E k = 0
    · rcases epk.1 (.inl h5) with h4 | h4 | ⟨-, h4⟩ | ⟨-, h4⟩ | h4
      · subst h4
        obtain ⟨_, h6⟩ := trace_zero hp.2.2.1
        rw [hn] at h6
        have : y.2.2.1.step.val = 0 := congrArg Prod.fst (Option.some.inj h6)
        omega
      · omega
      · exact hcut (cutk _ h4)
      · exact hcut (cutk _ h4)
      · obtain ⟨-, h6, -⟩ := h4
        exact (h6.ne_jcc _ _ h).elim
    · exact hcut (cutk _ ((epk.2.2.1 h5 fun h4 => hcut (cutk _ h4)).2.1 (hedge cond l h)))
  have ab : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k).m.pc, d) cl.entry := by
    rcases pos with ⟨h, -⟩ | ⟨h, -⟩ | h
    · exact h
    · obtain ⟨-, h6, -⟩ := h
      rcases h6 with ⟨_, _, -, h6⟩ | ⟨_, h6⟩ | ⟨_, h6⟩ <;>
        rcases ops with ⟨l, h⟩ | ⟨l, h⟩ | ⟨cond, l, h⟩ <;> cases h.symm.trans h6
    · rcases h.1 with ⟨-, ⟨cond, l, h⟩, -⟩ | ⟨-, ⟨cond, l, h⟩, -⟩ <;>
        exact (nJ cond l h).elim
  rw [hRB] at hB nB
  rw [hC]
  have quiet : (∀ m, k ≤ m → m < k' → P.tbl.calleeAt P.prog ((trajOf R).st m).func ((trajOf R).st m).m.pc = none ∧
      ¬ UnwindJump P ((trajOf R).st m) ∧ ∀ r imm, opOf P ((trajOf R).st m) ≠ some (.CmpRI r imm)) → ev = [] := fun h => by
    have hlt' : k < k' := hlt
    have e : k + (k' - k) = k' := by omega
    exact hev.trans (evs_silent R.T _ _ (by rw [e]; exact hin) fun m a b => (h m a (by omega)).1)
  have npx : (∀ m, k ≤ m → m < k' → P.tbl.calleeAt P.prog ((trajOf R).st m).func ((trajOf R).st m).m.pc = none ∧
      ¬ UnwindJump P ((trajOf R).st m) ∧ ∀ r imm, opOf P ((trajOf R).st m) ≠ some (.CmpRI r imm)) →
      R.T.st k' = movePc (R.T.st k) (R.T.st k').m.pc → AtCut P (R.T.st k') → ¬ R.U k' := fun h hsk hat => by
    have hlt' : k < k' := hlt
    obtain ⟨m, rfl⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by omega⟩
    have hm := h m (by omega) (Nat.lt_succ_self m)
    have hfk : (R.T.st (m + 1)).func = g := by rw [hsk]; exact hfg
    rw [hU]
    exact raising_land (np_step hlt' nB rk.prop hm.1 hm.2.1) hm.2.2 (noRaise_of hm.1)
      (nofail_cut (by rw [hfk]; exact T.code) (by rw [hfk]; exact CL) hat)
  rcases ops with ⟨l, h⟩ | ⟨l, h⟩ | ⟨cond, l, h⟩
  · suffices hm : CutAt P R.T.st (k', 0) ∧ R.T.st k' = movePc (R.T.st k) cl.pos.val ∧ ∀ m, k ≤ m → m < k' →
        P.tbl.calleeAt P.prog ((trajOf R).st m).func ((trajOf R).st m).m.pc = none ∧
          ¬ UnwindJump P ((trajOf R).st m) ∧ ∀ r imm, opOf P ((trajOf R).st m) ≠ some (.CmpRI r imm) from
      ⟨⟨hm.1, npx hm.2.2 (by rw [hm.2.1] <;> rfl) hm.1.1.1⟩, quiet hm.2.2, l, _, .inl ⟨h, rfl⟩, hm.2.1⟩
    refine macro_label (τ := trajOf R) h0 hz thunk T CL hg (fn g hg) hlt hin hB nB rk hfg hs hc ab h fun hpe => ?_
    have hcut : Cut P R.T.st k := by
      obtain ⟨e, he, hpe'⟩ := (fn g hg).cutLabel ci hs _ cl l hc h
      have hat : AtCut P (R.T.st k) := by
        unfold AtCut
        rw [hfg]
        exact ⟨hg, e, he, hpe.symm.trans hpe'⟩
      exact ⟨hat, stubB hat⟩
    rcases atc hcut with ⟨-, h4⟩ | ⟨h4, -⟩
    · exact h4 l h hpe
    · exact h4 l h
  · suffices hm : CutAt P R.T.st (k', 0) ∧ R.T.st k' = movePc (R.T.st k) (labelAt cl.pB l) ∧ ∀ m, k ≤ m → m < k' →
        P.tbl.calleeAt P.prog ((trajOf R).st m).func ((trajOf R).st m).m.pc = none ∧
          ¬ UnwindJump P ((trajOf R).st m) ∧ ∀ r imm, opOf P ((trajOf R).st m) ≠ some (.CmpRI r imm) from
      ⟨⟨hm.1, npx hm.2.2 (by rw [hm.2.1] <;> rfl) hm.1.1.1⟩, quiet hm.2.2, l, _, .inr (.inl ⟨h, rfl⟩), hm.2.1⟩
    refine macro_jmp (τ := trajOf R) h0 hz thunk T CL hg (fn g hg) hlt hin hB nB rk hfg hs hc ab h (jmp_cut h ?_)
    -- the call pushed the `End`
    obtain ⟨c1, hc1, o, -⟩ := I.get _ a ha
    rw [hc] at hc1
    cases hc1
    cases o with
    | stepped hr _ _ _ =>
      have e1 := cl.eq
      rw [hr, h] at e1
      obtain ⟨-, -, ⟨h, -⟩ | ⟨_, h, -⟩⟩ := BeamcProofs.RouteB.E2.one_op_jmp e1 <;> cases h
    | inCall lo hb _ _ =>
      have := (List.getElem?_eq_some_iff.mp hb).1
      omega
  · exact (nJ cond l h).elim

/-! ## A listed path's last step -/

/-- The last step of an arm run is an `End`, or a `Float` that failed. -/
theorem armRun_last {s : opt_verify.seg.Segment} {st : Nat} {arms : List U32} {tr : List (Nat × Nat)}
    (r : BeamcProofs.CertCheck.ArmsReach.ArmRun s st arms tr) : ∀ i n ch, i + 1 = tr.length → tr[i]? = some (n, ch) →
      ∃ a, s.steps.val[n]? = some a ∧ (a.kind = .End ∨ a.fails ≠ ssa_sym.sym.NONE) := by
  have more : ∀ {x : Nat × Nat} {t : List (Nat × Nat)}, t ≠ [] → (∀ i n ch, i + 1 = t.length → t[i]? = some (n, ch) →
      ∃ a, s.steps.val[n]? = some a ∧ (a.kind = .End ∨ a.fails ≠ ssa_sym.sym.NONE)) →
      ∀ i n ch, i + 1 = (x :: t).length → (x :: t)[i]? = some (n, ch) →
        ∃ a, s.steps.val[n]? = some a ∧ (a.kind = .End ∨ a.fails ≠ ssa_sym.sym.NONE) := by
    intro x t ht ih i n ch hi hn
    have := List.length_pos_iff.mpr ht
    rw [List.length_cons] at hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact ih j n ch (by omega) (by simpa using hn)
  induction r with
  | stop hs hk =>
    intro i n ch hi hn
    obtain rfl : i = 0 := by simpa using hi
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hn
    exact ⟨_, hn.1 ▸ hs, .inl hk⟩
  | fail hs hk hf =>
    intro i n ch hi hn
    obtain rfl : i = 0 := by simpa using hi
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hn
    exact ⟨_, hn.1 ▸ hs, .inr hf⟩
  | pass _ _ _ r ih => exact more r.ne_nil ih
  | float _ _ _ r ih => exact more r.ne_nil ih
  | branch _ _ _ r ih => exact more r.ne_nil ih
  | plain _ _ r ih => exact more r.ne_nil ih

/-- **A `plain` `End` step's entry is an `Edge`.** -/
theorem entry_edge {s : opt_verify.seg.Segment} {st : Nat} (hk : kindOfStep s st = .plain) {a : SymStep}
    (ha : s.steps.val[st]? = some a) (hE : a.kind = .End) {v : U32} {e : opt_verify.seg.SegEnd}
    (hm : (v, e) ∈ s.ends.val) (hv : v.val = st) (hs : s.ends.val.Pairwise (fun a b => a.1.val < b.1.val)) :
    ∃ b ws, e = .Edge b ws := by
  have hf : s.ends.val.reverse.find? (fun x => x.1.val = st) = some (v, e) := by
    cases hf : s.ends.val.reverse.find? (fun x => x.1.val = st) with
    | none =>
      have := List.find?_eq_none.mp hf (v, e) (List.mem_reverse.mpr hm)
      simp [hv] at this
    | some x =>
      have h1 : x.1.val = st := by simpa using List.find?_some hf
      have h2 := List.mem_reverse.mp (List.mem_of_find?_eq_some hf)
      obtain ⟨m, hm1, hm2⟩ := List.mem_iff_getElem.mp hm
      obtain ⟨n, hn1, hn2⟩ := List.mem_iff_getElem.mp h2
      have pw := List.pairwise_iff_getElem.mp hs
      rcases Nat.lt_trichotomy m n with h | h | h
      · have := pw m n hm1 hn1 h
        rw [hm2, hn2] at this
        have h3 : v.val < x.1.val := this
        omega
      · subst h
        rw [← hm2, hn2]
      · have := pw n m hn1 hm1 h
        rw [hm2, hn2] at this
        have h3 : x.1.val < v.val := this
        omega
  unfold kindOfStep at hk
  rw [ha] at hk
  simp only [hE] at hk
  rw [hf] at hk
  cases e with
  | Edge b ws => exact ⟨b, ws, rfl⟩
  | _ => cases hk

/-- **At a listed path's last step**: the accepted run, the segment's `End` there, its call, and its kind. -/
theorem path_last (F : FnFacts P g) (T : TableOf P g) (tr : P.TraceOk) (segs : SegsOk P g) {p : CPath}
    (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : ¬ i + 1 < p.shape.len) :
    ∃ (pi ci : Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : U64) (t : List (Nat × Nat))
      (hs : ci.val < (P.X g).segs.val.length) (hpx : pi.val < (P.X g).cert.cut.paths.val.length) (n ch : Nat)
      (a : SymStep) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms),
      InvPath (P.X g) c π i pi ci ar0 w0 t ∧
      p = cpathOf (P.X g).f (P.X g).cert.cut (P.X g).segs.val[ci.val] ((P.X g).cert.cut.paths.val[pi.val]) ci.val t ∧
      i + 1 = t.length ∧ t[i]? = some (n, ch) ∧
      (P.X g).segs.val[ci.val].steps.val[n]? = some a ∧ a.kind = .End ∧ (P.W g).C ci n = some cl ∧
      kindOfStep (P.X g).segs.val[ci.val] n = P.kind g p i := by
  obtain ⟨xp, c', hxp, hsg, t, hpo, harm, hpe⟩ := (F.paths p).mp hp
  have lenp : p.shape.len = t.length := by rw [hpe]; rfl
  have chp : ∀ j, p.choice j = choiceAt t j := fun j => by rw [hpe]; rfl
  have cst : p.shape.startCut = c' := by rw [hpe]; rfl
  obtain ⟨pi, ci, ar0, w0, hpi, hci, hA⟩ := F.acc xp c' hsg hpo
  subst hpi hci
  obtain ⟨hc0, hlt, hch⟩ := hx
  have hit : i < t.length := by omega
  have ip : InvPath (P.X g) c π i pi ci ar0 w0 t :=
    ⟨cst.symm.trans hc0, hA, ⟨hxp, hsg, harm⟩, hit, fun j hj => by rw [← chp]; exact hch j hj⟩
  obtain ⟨⟨n, ch⟩, hn⟩ : ∃ x, t[i]? = some x := ⟨_, List.getElem?_eq_getElem hit⟩
  have r := harm
  obtain ⟨⟨a1, r1⟩, hl1, hc1⟩ := tr.1 g p hp
  have hseg : (P.X g).segs.val[ci.val] = P.seg g p := by
    have h := segs p hp
    rw [cst, List.getElem?_eq_getElem hsg] at h
    exact Option.some.inj h
  have hi1 : i < (P.trace g p).length := by omega
  have same := armRun_det_fst r1 (hseg ▸ r) i hi1 hit fun j h1 h2 _ => by
    have h3 : choiceAt t j = choiceAt (P.trace g p) j := by rw [← chp j, hc1 j]
    simpa [choiceAt, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using h3.symm
  have hn1 : (t[i]).1 = n := by
    rw [List.getElem?_eq_getElem hit] at hn
    exact congrArg Prod.fst (Option.some.inj hn)
  have hk1 : kindOfStep (P.X g).segs.val[ci.val] n = P.kind g p i := by
    unfold WProg.kind kindOfTrace
    rw [List.getElem?_eq_getElem hi1]
    simp only [Option.map_some, Option.getD_some]
    rw [hseg, ← hn1, ← same]
  have I := T.inv ci hsg
  obtain ⟨a, ha, he⟩ := armRun_last r i n ch (by omega) hn
  have hkE : a.kind = .End := by
    rcases he with h | h
    · exact h
    · refine absurd ((step_fails_none I ha).trans ?_) h
      simp only [opt_verify.seg.NONE, ssa_sym.sym.NONE]
  obtain ⟨cl, hc, -⟩ := I.get n a ha
  exact ⟨pi, ci, ar0, w0, t, hsg, hxp, n, ch, a, cl, ip, hpe, by omega, hn, ha, hkE, hc, hk1⟩

/-- **At a listed path's last step, when it is of the kind `plain`, the run comes to a cut point**: what `StepW` asks of
the position there; no event; and the accepted run, its last step and the label its edge leads to, where the machine is, moved in
the pc only. `run`: at a macro step only. -/
theorem plain_end (fn : ∀ g, g < P.nfun → FnFacts P g)
    (hops : ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val) (hRB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st)
    (hE : R.E = E P R.T.st R.T.len) (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (hnd : ∀ i, InLen R.T.len (i + 1) → AtHandlerResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0 →
      (InLen R.T.len (i + 8) → HandlerJump P (R.T.st (i + 8))) ∧
      ∀ m, InLen R.T.len m → i < m → m ≤ i + 8 → ¬ LeadOp P (R.T.st m))
    (htr : ∀ i, InLen R.T.len (i + 1) → WalkReach.TrampolineJump P (R.T.st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (R.T.st i0) ∧ (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0)
    (hg : g < P.nfun) (T : TableOf P g) (CL : CutLabels P g)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    (tr : P.TraceOk) (segs : SegsOk P g) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1)
    (trav : R.Trav g c k0 i k) (hop : R.T.hop R.B R.E k ev k')
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1)) (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k)
    (run : k.2 = R.E k.1 → BranchRun P R.T.st k.1) {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i)
    (hl : ¬ i + 1 < p.shape.len) (hk : P.kind g p i = .plain) :
    (R.Cut k' ∧ ¬ R.U k'.1) ∧ ev = [] ∧
    ∃ (pi ci : Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : U64) (t : List (Nat × Nat))
      (hs : ci.val < (P.X g).segs.val.length) (hpx : pi.val < (P.X g).cert.cut.paths.val.length) (n ch : Nat)
      (a : SymStep)
      (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (l' : U32) (q : Nat),
      InvPath (P.X g) c π i pi ci ar0 w0 t ∧
      p = cpathOf (P.X g).f (P.X g).cert.cut (P.X g).segs.val[ci.val] ((P.X g).cert.cut.paths.val[pi.val]) ci.val t ∧
      i + 1 = t.length ∧ t[i]? = some (n, ch) ∧
      (P.X g).segs.val[ci.val].steps.val[n]? = some a ∧ a.kind = .End ∧ (P.W g).C ci n = some cl ∧
      EdgeTo (P.W g) cl l' q ∧ R.T.st k'.1 = movePc (R.T.st k.1) q := by
  have F := fn g hg
  obtain ⟨pi, ci, ar0, w0, t, hsg, hxp, n, ch, a, cl, ip, hpe, hlen, hn, ha, hkE, hc, hk0⟩ :=
    path_last F T tr segs hp hx hl
  have hk1 := hk0.trans hk
  have I := T.inv ci hsg
  have ops : (∃ l, cl.op = .Label l) ∨ (∃ l, cl.op = .Jmp l) ∨ ∃ cond l, cl.op = .Jcc cond l := by
    rcases end_ops I (F.ends ci hsg) ha hkE hc with h | ⟨v, e, hm, hv, hne⟩
    · exact h
    · obtain ⟨b, ws, rfl⟩ := entry_edge hk1 ha hkE hm hv (F.ends ci hsg).sorted
      exact absurd rfl (hne b ws)
  obtain ⟨hcut, hev, l', q, het, hst⟩ :=
    cut_end fn hops hRB hC hU hE h0 hz thunk abs hnd htr hg T CL sf stubB trav hop hI ep run ip hsg hn ha hkE hc ops
  exact ⟨hcut, hev, pi, ci, ar0, w0, t, hsg, hxp, n, ch, a, cl, l', q, ip, hpe, hlen, hn, ha, hkE, hc, het, hst⟩

end BeamcProofs.RouteB.Checker.EmptyEnd

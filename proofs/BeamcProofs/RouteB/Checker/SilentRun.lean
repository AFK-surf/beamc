import BeamcProofs.RouteB.Checker.BranchHopOf

/-!
# The run of a silent walk step (HOP-EFF; LV, for P4)

A silent step's call `c` is reached over `Label` / `Jmp` calls only (`AbsorbLJ`). `silent_run`: one count `n` serves
both sides: the absorbed ops are `n` silent calls (`AbsorbS`), the run is at no boundary up to `k + n`, where it stands
at `c`'s op, and is at one just after it. This is `HopEff`'s premise `run` (`SegprodLand.tgtSel_of`'s `sil` and `brun`).

Premises: `BranchRun` at the boundary the macro step starts at and `EntryLabel`, as for BRANCH-HOP; and of the call,
that it is no `Label`, no `Jcc`, no call of the runtime's table and no `FrameExit` (a silent data step's op; a
`FrameExit` may be a tail resolver's, `SegprodLand.tgtSel_of`'s `TailLand`).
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
    ∀ k, ¬ InRes P τ.st k → (OnGoto P (τ.st k) → ¬ UnwindJump P (τ.st k)) → (τ.st k).func = g →
      (τ.st k).m.pc = x.1 →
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
    have here : Passed P τ.st k := ⟨hgo, hnu hgo, not_produced_of_goto T hf hp hr np ok' nr, hnc, cut⟩
    obtain ⟨n, h1, h2, h3⟩ := ih hy (k + 1) (not_inRes_succ out hnc) (not_unwind_of hf1 af) hf1 hp1
    refine ⟨n + 1, .goto ca rfl hr gs h1, fun m a b hN => ?_, fun h => ?_⟩
    · rcases Nat.lt_or_ge k m with hm | hm
      · exact h2 m hm (by omega) hN
      · obtain rfl : m = k := by omega
        exact here
    · have h' := h3 (by omega)
      rw [show k + 1 + n = k + (n + 1) by omega] at h'
      exact ⟨h'.1, by rw [h'.2, e1]; rfl⟩

/-- **A silent step's macro step**: from the boundary `k` over `n` silent calls to the call `c`'s op, no boundary on the
way and one just after it. -/
theorem silent_run (F : FnFacts P g) (E0 : EntryLabel P g) (hg : g < P.nfun) {k k' : Nat} (hlt : k < k')
    (hin : InLen τ.len k') (hB : B P τ.st k') (R : BranchRun P τ.st k) (hf : (τ.st k).func = g) {ci : Usize}
    (hs : ci.val < (P.X g).segs.val.length) {j : Nat} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hc : (P.W g).C ci j = some c) {d : I64}
    (a : AbsorbLJ (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry)
    (nl : ∀ l, c.op ≠ .Label l) (nj : ∀ cond l, c.op ≠ .Jcc cond l)
    (nc : P.tbl.calleeAt P.prog g c.pos.val = none) (nx : ∀ f, c.op ≠ .FrameExit f) :
    ∃ n, AbsorbS P.arch mabi P.prog P.tbl P.runtime (P.W g).mf (P.W g).sigs (P.W g).atoms ((τ.st k).m.pc, d)
        c.entry n ∧ (∀ i, k < i → i ≤ k + n → ¬ B P τ.st i) ∧ B P τ.st (k + n + 1) := by
  have I := T.inv ci hs
  obtain ⟨n, h1, h2, h3⟩ := run_absorbedLJ h0 hz thunk T (cutLabels_of F E0) hin a
    (fun l h _ => nl l (Option.some.inj (c.atOp.symm.trans h))) k (R.out hf T.code a.absorb nx) (fun _ => R.unw) hf rfl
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
  refine ⟨n, h1, fun i a b => notB_of_passed R a fun m a' b' => pass m a' (by omega), b_of_produced ?_ ?_ ?_⟩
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
    exact not_inRes_succ hri (by rw [hfi, hpi]; exact nc) ⟨i, h1, h2, rs.1⟩

end Run

end BeamcProofs.RouteB.Checker.SilentRun

import BeamcProofs.RouteB.Checker.FollowStubCut
import BeamcProofs.RouteB.Checker.StubInside
import BeamcProofs.RouteB.Checker.MacroFactsCut
import BeamcProofs.RouteB.Checker.CutDead
import BeamcProofs.RouteB.Checker.NoTrapRun
import BeamcProofs.RouteB.Checker.WalkPos
import BeamcProofs.RouteB.Checker.HeapRun
import BeamcProofs.Sim.F0.Hop

/-!
# `MacroFactsCut` of every CUT run from the boot state (`Wall 1 A2`)

Exact relational mirror of `StubRun.macroFacts_run`: combines `FollowStubCut` (`follow_all_cut`,
`followedAt_all_cut`, `owes_all_cut`, `falls_all_cut`), `MacroRunCut.macroFactsCut_followed`, and
G7's `StubInside.{quiet_run, back_run}`.
-/

namespace BeamcProofs.RouteB.Checker.StubRunCut

open BeamcProofs.CertCheck.SegprodGcStub (GoesOnAt)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeSync (SafeFromWCut)
open BeamcProofs.RouteB.Checker.CutWholeBoot (BootX)
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph)
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowCut
open BeamcProofs.RouteB.Checker.FollowRun (Boot selfProg selfRun)
open BeamcProofs.RouteB.Checker.FollowStubCut
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroFactsCut
open BeamcProofs.RouteB.Checker.MacroRunCut
open BeamcProofs.RouteB.Checker.StubInside (quiet_run back_run)
open BeamcProofs.RouteB.Checker.WholeStep (ProgStat)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}
  {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
  {σ0 : State World} {row : MachEv.AbiRow} {sigs : Sigs}

/-- **MACRO-FACTS of every CUT run from the boot state**, its cold stubs included. -/
theorem macroFactsCut_run (R0 : Reads)
    (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) mabi row sigs)
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens)
    {cert : MachRel.Cert} (hX : BootX P mabi cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun)
    (b : Boot P mabi cert s0 σ0)
    (O : RunsOweCut P mabi drainPrefix row σ0 s0)
    (safeCut : ∀ τ : Traj (edgeW P mabi) s0,
      SafeFromWCut (selfProg τ) mabi (selfRun τ) drainPrefix σ0)
    (τ : Traj (edgeW P mabi) s0) :
    MacroFactsCut (follow_all_cut R0 S ulens hne hX hcert b O safeCut τ) := by
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  obtain ⟨_, _, _, htbl⟩ := S0.tbl
  have falls : ∀ i sb, InLen τ.len (i + 1) → AtStub P (τ.st i) sb →
      GoesOnAt (P.W (τ.st i).func).mf.ops.val (τ.st i).m.pc sb.back :=
    fun _ _ hin hat => falls_all_cut R0 S ulens hne hX hcert b O safeCut τ hin hat
  exact macroFactsCut_followed htbl S0.prod
    (followedAt_all_cut R0 S ulens hne hX hcert b O safeCut τ) S0.facts
    (len_of S0.trace) (lastNoCall_of S0.trace)
    (fun _ _ _ _ h => by rw [S0.unw] at h; exact h)
    (fun n hin _ => owes_all_cut R0 S ulens hne hX hcert b O safeCut τ hin)
    (quiet_run S0 τ falls) (back_run S0 τ falls)

end BeamcProofs.RouteB.Checker.StubRunCut


/-!
# `RunFactsRel` of the followed CUT whole program (`Wall 1 A2`)

Exact relational mirror of `CutSelHop.runFacts_followed`: combines `StubRunCut.macroFactsCut_run`,
`MacroFactsCut.{macroStepsCut_of, resettlesCut_of}`, `MacroWindowCut.settles_of_cut`,
`FollowCutRuns.runFactsRel_of_boundariesCut`, and `CutDead.not_dead` / `CutNoTrap.noTrap_reach`.
-/

namespace BeamcProofs.Top.CutSelHopSync

open BeamcCore.CertCheck
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.CertCheck.SegprodGcStub (GoesOnAt)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutDead (LiveGuard)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBoot (BootX)
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph)
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.CutWholeSync (SafeFromWCut)
open BeamcProofs.RouteB.Checker.FollowCut
open BeamcProofs.RouteB.Checker.FollowCutRuns
open BeamcProofs.RouteB.Checker.FollowRun (Boot selfProg selfRun)
open BeamcProofs.RouteB.Checker.FollowStubCut
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroFactsCut
open BeamcProofs.RouteB.Checker.MacroWindowCut
open BeamcProofs.RouteB.Checker.StubInside (stubsOf_prog)
open BeamcProofs.RouteB.Checker.StubRunCut
open BeamcProofs.RouteB.Checker.WholeStep (ProgStat)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.MachRel BeamcProofs.Sim.F0
open BeamcProofs.Top

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}
  {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
  {s0 : MachEv.State World} {σ0 : FullMachine.State World}
  {row : MachEv.AbiRow} {sigs : Sigs}

private theorem stubOp_not_trap' {p : mach_verify.segprod.Prod} {op : beamc_core.mach.MachOp}
    (h : BeamcProofs.CertCheck.SegprodGcStubTrack.StubOp p op) : op ≠ .Trap := by
  rintro rfl
  rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | h
  · rcases h with ⟨_, h⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ <;> cases h
  · rcases h with ⟨_, h, -⟩ | ⟨⟨_, h⟩, -⟩ <;> cases h
  · rcases h with ⟨_, h⟩ | ⟨_, _, h, -⟩ | ⟨_, h⟩ <;> cases h

private theorem noTrap_stub' (S0 : ProgStat P mabi row sigs) (τ : Traj (edgeW P mabi) s0)
    (falls : ∀ i sb, InLen τ.len (i + 1) → AtStub P (τ.st i) sb →
      GoesOnAt (P.W (τ.st i).func).mf.ops.val (τ.st i).m.pc sb.back) {j : Nat} (hin : InLen τ.len j)
    (h : InStub P τ.st j) : BeamcProofs.RouteB.Checker.NoTrapRun.NoTrap P (τ.st j) := by
  obtain ⟨_, _, _, htbl⟩ := S0.tbl
  obtain ⟨i, sb, h⟩ := h
  have F : ∀ k, k < j → BeamcProofs.RouteB.Checker.MacroStub.FallsAt P τ.st k :=
    fun k hk sb' hat' _ => falls k sb' (hin.le (Nat.succ_le_of_lt hk)) hat'
  have hij : i < j := h.1
  have out := BeamcProofs.RouteB.Checker.MacroStub.branch_outside htbl S0.prod.ops (stubsOf_prog S0) i
    (hin.le (Nat.le_of_lt hij)) (fun k hk => F k (Nat.lt_trans hk hij)) sb h.2.1
  obtain ⟨op, ho, hso⟩ := BeamcProofs.RouteB.Checker.MacroStub.inside_op htbl S0.prod.ops (stubsOf_prog S0)
    hin h out (F i hij)
  intro ht
  exact stubOp_not_trap' hso (Option.some.inj (ho.symm.trans ht))

/-- **`RunFactsRel` of the followed CUT whole program at a boot state**, from the guard at the
reachable states and relational safety `safeCut`. -/
theorem runFactsRel_followed_cut (R0 : Reads)
    (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) mabi row sigs)
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens)
    {cert : MachRel.Cert} (hX : BootX P mabi cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun)
    (b : Boot P mabi cert s0 σ0)
    (O : RunsOweCut P mabi drainPrefix row σ0 s0)
    (safeCut : ∀ τ : Traj (edgeW P mabi) s0,
      SafeFromWCut (selfProg τ) mabi (selfRun τ) drainPrefix σ0)
    (ap : RecvTotal.RetApart P.arch)
    {guard : MachEv.State World → Prop}
    (guarded : ∀ {n tr t}, RelSeg (edgeW P mabi) s0 n tr t → guard t)
    (live : ∀ {t}, guard t → LiveGuard P.arch mabi P.prog P.tbl t) :
    RunFactsRel (edgeW P mabi) (MachEv.Ends P.arch mabi P.prog P.tbl)
      (lowCut P.runtime P.prog.f0Adm drainPrefix P.code)
      (fun s last final => CutCompose.low P.runtime P.code s = .done last final)
      (fun s => CutCompose.low P.runtime P.code s = .stuck)
      guard (MidStop P.arch mabi P.prog P.tbl) s0 σ0 := by
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  have at' := followedAt_all_cut R0 S ulens hne hX hcert b O safeCut
  have M := macroFactsCut_run R0 S ulens hne hX hcert b O safeCut
  have can : ∀ (τ : Traj (edgeW P mabi) s0) j, InLen τ.len j →
      CanStep P.arch mabi P.prog P.tbl (τ.st j) :=
    fun τ j hin => by
      obtain ⟨tr, p⟩ := HeapRun.path_traj τ j hin
      exact (live (guarded p)).canStep
  have dead : ∀ {n tr t}, RelSeg (edgeW P mabi) s0 n tr t →
      (¬ ∃ output t', edgeW P mabi t output t') →
      (¬ ∃ output final, MachEv.Ends P.arch mabi P.prog P.tbl t output final) →
      ¬ MidStop P.arch mabi P.prog P.tbl t →
      ∃ k trace σ, RelSeg (lowCut P.runtime P.prog.f0Adm drainPrefix P.code) σ0 k trace σ ∧
        CutCompose.low P.runtime P.code σ = .stuck := by
    intro n tr t path noStep noEnd noStop
    exfalso
    obtain ⟨_, _, _, htbl⟩ := S0.tbl
    have run0 : s0.outcome ≠ .fault := by
      obtain ⟨_, _, _, _, init, -⟩ := b.boot
      rw [init.2.2.2.1]
      exact nofun
    have nd := CutDead.not_dead (runtime := P.runtime) (abi := mabi) (prog := P.prog) ap run0
      (fun k tr' t' p => by
        rw [← htbl] at p ⊢
        exact live (guarded p))
      (fun k tr' t' p run => by
        rw [← htbl] at p
        obtain ⟨τ, hl, rfl, -⟩ := exists_traj p
        have hin : InLen τ.len k := fun m e => by rw [hl] at e; cases e; exact Nat.le_refl _
        let hF := follow_all_cut R0 S ulens hne hX hcert b O safeCut τ
        have hnt := BeamcProofs.RouteB.Checker.NoTrapRun.no_trap_run (b_zero_cut (at' τ))
          (fun m hm hb => (atB_followed_cut hF (at' τ) S0.facts (len_of S0.trace)
            (lastNoCall_of S0.trace) (fun _ _ _ _ h => by rw [S0.unw] at h; exact h)
            hin run (owes_all_cut R0 S ulens hne hX hcert b O safeCut τ hin) m hm hb).imp_right
            fun ⟨⟨_, _, _, hj, hf, hc, hp⟩, hn⟩ =>
              ⟨BeamcProofs.RouteB.Checker.NoTrapRun.noTrap_of_prop hf hc hj hp, hn⟩)
          (fun j hj hst => noTrap_stub' S0 τ
            (fun i sb hi hat => falls_all_cut R0 S ulens hne hX hcert b O safeCut τ hi hat)
            (hin.le hj) hst)
          (fun j hj hw => BeamcProofs.RouteB.Checker.NoTrapRun.noTrap_window S0.prod (hin.le hj) hw)
          k (Nat.le_refl _)
        exact hnt)
      (by rw [← htbl]; exact path)
    rw [← htbl] at nd
    exact nd.elim noStep fun h => h.elim noEnd noStop
  exact runFactsRel_of_boundariesCut
    (fun τ => (follow_all_cut R0 S ulens hne hX hcert b O safeCut τ).boundaries)
    (fun τ => macroStepsCut_of (M τ))
    (resettlesCut_of M (settles_of_cut S0.prod at' can))
    guarded dead

/-- On an infinite run, from any boundary `D.At k K ...` there is a strictly later boundary `k'`
connected by a nonempty `RelSeg srcEdge σ m y σ'` (`0 < m`) with preserved trace accounting
and immediate prefix flushing whenever `eraseInternalEvents o ≠ []`. -/
theorem at_moves_seg {S World : Type} {edge : S → Trace → S → Prop}
    {ends : S → Trace → Final → Prop}
    {srcEdge : FullMachine.State World → Trace → FullMachine.State World → Prop}
    {srcEnds : FullMachine.State World → Trace → Final → Prop}
    {s0 : S} {σ0 : FullMachine.State World} {τ : Traj edge s0}
    {D : BoundariesCut edge ends srcEdge srcEnds σ0 τ}
    (M : MacroStepsCut D) (inf : τ.len = none) :
    ∀ (w : D.W) {k K trace σ o}, D.At k K trace σ o w →
      ∃ k' m y σ' o' w', k < k' ∧ 0 < m ∧ RelSeg srcEdge σ m y σ' ∧
        D.At k' (K + m) (trace ++ y) σ' o' w' ∧
        (BeamcProofs.Opt.FullPassSound.eraseInternalEvents o ≠ [] →
          BeamcProofs.Opt.FullPassSound.eraseInternalEvents o <+:
            BeamcProofs.Opt.FullPassSound.eraseInternalEvents y) := by
  intro w
  refine D.wf.induction (C := fun w => ∀ {k K trace σ o}, D.At k K trace σ o w →
      ∃ k' m y σ' o' w', k < k' ∧ 0 < m ∧ RelSeg srcEdge σ m y σ' ∧
        D.At k' (K + m) (trace ++ y) σ' o' w' ∧
        (BeamcProofs.Opt.FullPassSound.eraseInternalEvents o ≠ [] →
          BeamcProofs.Opt.FullPassSound.eraseInternalEvents o <+:
            BeamcProofs.Opt.FullPassSound.eraseInternalEvents y)) w ?_
  intro w ih k K trace σ o ⟨p, r, e⟩
  obtain ⟨k', hk, hB', hno⟩ := M.later inf k
  have hin' : InLen τ.len k' := fun m e => by rw [inf] at e; cases e
  obtain ⟨n, y, σ', o', w', q, r', e', hw, hfl⟩ := D.next r hk hB' hno hin'
  have hat' : D.At k' (K + n) (trace ++ y) σ' o' w' := by
    refine ⟨p.append q, r', ?_⟩
    have hsplit : runEvents τ.ev k' =
        runEvents τ.ev k ++ runEvents (fun i => τ.ev (k + i)) (k' - k) := by
      have hk' : k' = k + (k' - k) := by omega
      conv_lhs => rw [hk']
      exact runEvents_add τ.ev k (k' - k)
    rw [hsplit, BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, e,
      ← BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, List.append_assoc,
      List.append_assoc, BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append trace,
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append trace, e']
  by_cases hn : n = 0
  · subst hn
    have hdec := hw rfl
    obtain ⟨k'', m, y', σ'', o'', w'', hk'', hm, q', hat'', hfl'⟩ := ih w' hdec hat'
    have hq_nil : σ = σ' ∧ y = [] := by cases q with | nil _ => exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hq_nil
    refine ⟨k'', m, y', σ'', o'', w'', Nat.lt_trans hk hk'', hm, q', ?_, fun hne => ?_⟩
    · simpa only [Nat.add_zero, List.append_nil] using hat''
    · have hpref : BeamcProofs.Opt.FullPassSound.eraseInternalEvents o <+:
          BeamcProofs.Opt.FullPassSound.eraseInternalEvents o' := by
        have := congrArg (List.take (BeamcProofs.Opt.FullPassSound.eraseInternalEvents o).length) e'
        rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, List.nil_append] at e'
        exact ⟨_, (by rw [← e', BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append])⟩
      have hne' : BeamcProofs.Opt.FullPassSound.eraseInternalEvents o' ≠ [] := by
        intro hz; rw [hz] at hpref; exact hne (List.eq_nil_of_prefix_nil hpref)
      exact hpref.trans (hfl' hne')
  · exact ⟨k', n, y, σ', o', w', hk, Nat.pos_of_ne_zero hn, q, hat', fun hne => hfl hne (Nat.pos_of_ne_zero hn)⟩

/-- Construct an infinite chain of nonempty `RelSeg` steps from an infinite `BoundariesCut`
trajectory (`τ.len = none`), starting at `σ0` (`k 0 = 0`, `trace 0 = []`). -/
theorem chain_of_boundariesCut {S World : Type} {edge : S → Trace → S → Prop}
    {ends : S → Trace → Final → Prop}
    {srcEdge : FullMachine.State World → Trace → FullMachine.State World → Prop}
    {srcEnds : FullMachine.State World → Trace → Final → Prop}
    {s0 : S} {σ0 : FullMachine.State World} {τ : Traj edge s0}
    {D : BoundariesCut edge ends srcEdge srcEnds σ0 τ}
    (M : MacroStepsCut D) (inf : τ.len = none) :
    ∃ (k : Nat → Nat) (K : Nat → Nat) (trAcc : Nat → Trace)
      (σ : Nat → FullMachine.State World) (o : Nat → Trace) (w : Nat → D.W)
      (m : Nat → Nat) (y : Nat → Trace),
      σ 0 = σ0 ∧ trAcc 0 = [] ∧
      (∀ i, k i < k (i + 1)) ∧
      (∀ i, 0 < m i) ∧
      (∀ i, RelSeg srcEdge (σ i) (m i) (y i) (σ (i + 1))) ∧
      (∀ i, trAcc (i + 1) = trAcc i ++ y i) ∧
      (∀ i, D.At (k i) (K i) (trAcc i) (σ i) (o i) (w i)) ∧
      (∀ i, BeamcProofs.Opt.FullPassSound.eraseInternalEvents (o i) <+:
        BeamcProofs.Opt.FullPassSound.eraseInternalEvents (y i)) := by
  classical
  have hstart : ∃ K0 tr0 σ' o0 w0, D.At 0 K0 tr0 σ' o0 w0 ∧ σ' = σ0 ∧ tr0 = [] := by
    obtain ⟨w0, r0⟩ := D.start
    exact ⟨0, [], σ0, [], w0, ⟨.nil _, r0, by rw [runEvents_zero]; rfl⟩, rfl, rfl⟩
  obtain ⟨K0, tr0, σ0', o0, w0, hat0, hσ0, htr0⟩ := hstart
  let St := Σ (k : Nat) (K : Nat) (tr : Trace) (s : FullMachine.State World) (o : Trace) (w : D.W),
    PLift (D.At k K tr s o w)
  let step : ∀ (st : St), Σ (m : Nat) (y : Trace) (st' : St),
      PLift (st.1 < st'.1 ∧ 0 < m ∧ RelSeg srcEdge st.2.2.2.1 m y st'.2.2.2.1 ∧
        st'.2.2.1 = st.2.2.1 ++ y ∧
        BeamcProofs.Opt.FullPassSound.eraseInternalEvents st.2.2.2.2.1 <+:
          BeamcProofs.Opt.FullPassSound.eraseInternalEvents y) := by
    intro ⟨k, K, tr, s, o, w, ⟨hat⟩⟩
    have hex := at_moves_seg M inf w hat
    let k' := Classical.choose hex
    have h1 := Classical.choose_spec hex
    let m := Classical.choose h1
    have h2 := Classical.choose_spec h1
    let y := Classical.choose h2
    have h3 := Classical.choose_spec h2
    let σ' := Classical.choose h3
    have h4 := Classical.choose_spec h3
    let o' := Classical.choose h4
    have h5 := Classical.choose_spec h4
    let w' := Classical.choose h5
    have hspec := Classical.choose_spec h5
    refine ⟨m, y, ⟨k', K + m, tr ++ y, σ', o', w', ⟨hspec.2.2.2.1⟩⟩,
      ⟨hspec.1, hspec.2.1, hspec.2.2.1, rfl, ?_⟩⟩
    by_cases hne : BeamcProofs.Opt.FullPassSound.eraseInternalEvents o = []
    · rw [hne]; exact ⟨_, rfl⟩
    · exact hspec.2.2.2.2 hne
  let seq : Nat → St := Nat.rec ⟨0, K0, tr0, σ0', o0, w0, ⟨hat0⟩⟩ (fun _ cur => (step cur).2.2.1)
  refine ⟨fun i => (seq i).1, fun i => (seq i).2.1, fun i => (seq i).2.2.1,
    fun i => (seq i).2.2.2.1, fun i => (seq i).2.2.2.2.1, fun i => (seq i).2.2.2.2.2.1,
    fun i => (step (seq i)).1, fun i => (step (seq i)).2.1,
    hσ0, htr0,
    fun i => (step (seq i)).2.2.2.down.1,
    fun i => (step (seq i)).2.2.2.down.2.1,
    fun i => (step (seq i)).2.2.2.down.2.2.1,
    fun i => (step (seq i)).2.2.2.down.2.2.2.1,
    fun i => (seq i).2.2.2.2.2.2.down,
    fun i => (step (seq i)).2.2.2.down.2.2.2.2⟩

end BeamcProofs.Top.CutSelHopSync

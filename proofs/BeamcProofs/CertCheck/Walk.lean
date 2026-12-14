import BeamcProofs.CertCheck.SegStep

/-!
# The walk of a segment (rule 5): moves that only substitute

Between the machine steps of a segment, the checker substitutes (`subst` for a branch condition, a
failure predicate, a barrier's or an end's operands): the arena grows and the state gains
`reg_get` / flags `Fresh` nodes, the machine does not move (the reads stay `R`).

**`cohMove`**: a coherent valuation of the state before such a move extends to one of the state
after it, for the same reads: a new register node gets the register's word, a new flags node the
flag state. With `segStep` (a machine step) this is the walk invariant's step for every kind of
`next_event` step but `Gc`.
-/

namespace BeamcProofs.CertCheck.Walk

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.ApplyWrites
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.SegStep
open BeamcProofs.Sim (cmpCond)

open Classical in
/-- The word a new `Fresh` node gets at a substitution: its register's word. -/
noncomputable def moveWord (R : Reads) (n0 : Nat) (st1 : MState) (x : Nat) : BitVec 64 :=
  if h : ∃ r, RegHolds st1 r x ∧ n0 ≤ x then R.reg (Classical.choose h) else 0

open Classical in
/-- The flag state a new node gets at a substitution: the current flag state. -/
noncomputable def moveFlags (R : Reads) (st st1 : MState) (x : Nat) : FlagState :=
  if st1.flags ≠ st.flags ∧ x = st1.flags.val then R.flagState else (none, none)

set_option maxHeartbeats 4000000 in
/-- **A substituting move keeps a coherent valuation** (same reads). -/
theorem cohMove (R : Reads) {ar ar' : Arena} {st st1 : MState}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : Coh R ar st E ρ φ) (ba : Below (ar, st)) (bm : BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (s01 : SStep (ar, st) (ar', st1))
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar')) (opq : OpqFree E)
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295) :
    ∃ E' ρ' φ', Coh R ar' st1 E' ρ' φ' ∧ OpqFree E' ∧ E'.memAt = E.memAt ∧
      (∀ x, x < ar.nodes.val.length → ρ' x = ρ x) := by
  have af : AddsFresh (ar, st) (ar', st1) := (s01.2 ba noOvf).2
  have pre : ar.nodes.val <+: ar'.nodes.val := s01.1.1.1
  have preW : wArena ar <+: wArena ar' := wArena_prefix pre
  have hn0 : (wArena ar).length = ar.nodes.val.length := by simp [wArena]
  set n0 := ar.nodes.val.length with hn0def
  set fv := moveWord R n0 st1
  set flv := moveFlags R st st1
  set E' := Ex (wArena ar') n0 E ρ φ fv flv
  set ρ' := ρx (wArena ar') n0 E ρ φ fv flv
  set φ' := φx (wArena ar') n0 E ρ φ fv flv
  have pv' : PathVal (wArena ar') E' ρ' := extend_pathVal wf fu opq preW hn0 hc.pv
  have fv' : FlagsVal (wArena ar') ρ' φ' := extend_flagsVal wf opq preW hn0 hc.fv
  have ρold : ∀ x, x < n0 → ρ' x = ρ x := fun x hx => ρx_old hx
  have φold : ∀ x, x < n0 → φ' x = φ x := fun x hx => φx_old hx
  have freshW : ∀ x k, n0 ≤ x → ar'.nodes.val[x]? = some (.Fresh k) → ρ' x = fv x := by
    intro x k hx hk
    show ρx (wArena ar') n0 E ρ φ fv flv x = fv x
    rw [ρx_new wf hx, wArena_plain hk (by simp [decodeLeaf])]
    rfl
  have freshF : ∀ x k, n0 ≤ x → ar'.nodes.val[x]? = some (.Fresh k) → φ' x = flv x := by
    intro x k hx hk
    show phiOf _ _ _ _ _ _ = _
    unfold phiOf
    rw [if_neg (by omega), wArena_plain hk (by simp [decodeLeaf])]
    rfl
  have memOld : ∀ M, applyWrites ρ' M st.mem.val = applyWrites ρ M st.mem.val :=
    fun M => applyWrites_congr _ M (fun e he => ⟨ρold _ (bm e he).1, ρold _ (bm e he).2⟩)
  have stmem : st1.mem = st.mem := s01.1.2.2.2.1
  have step_ : st1.epoch = st.epoch := s01.1.2.2.2.2.1
  have reg1 := hc.region.extend (E' := E') (ρ' := ρ') rfl rfl rb ρold s01.1.2.2.2.2.2
  refine ⟨E', ρ', φ', ⟨pv', fv', ⟨fun r x hx => ?_, fun hne => ?_, ?_⟩, noOvf, small, ?_, reg1⟩,
    fun k a b hk => opq k a b hk, rfl, ρold⟩
  · rcases af.1 r x hx with h0 | nf
    · rw [ρold x (ba.2.1 r x h0)]; exact hc.hm.regs r x h0
    · obtain ⟨hx0, k, hk⟩ := nf
      rw [freshW x k hx0 hk]
      have ex : ∃ r, RegHolds st1 r x ∧ n0 ≤ x := ⟨r, hx, hx0⟩
      show _ = moveWord R n0 st1 x
      unfold moveWord
      rw [dif_pos ex]
      have := af.2.1 r _ x hx (Classical.choose_spec ex).1 hx0
      rw [← this]
  · by_cases hf : st1.flags = st.flags
    · have hne' : st.flags.val ≠ 4294967295 := by rw [← hf]; exact hne
      have hlt : st.flags.val < n0 := by
        rcases ba.2.2 with h0 | h0
        · exact absurd (by rw [h0, none_val]) hne'
        · exact h0
      rw [hf, φold _ hlt]
      exact hc.hm.flags hne'
    · obtain ⟨-, hx0, k, hk⟩ := af.2.2 hf
      rw [freshF _ k hx0 hk]
      show R.flagState.Equiv (moveFlags R st st1 st1.flags.val)
      unfold moveFlags
      rw [if_pos ⟨hf, rfl⟩]
      exact fun c => rfl
  · obtain ⟨M, hM, hmem⟩ := hc.hm.mem
    refine ⟨M, by rw [step_]; exact hM, ?_⟩
    rw [hmem, stmem, memOld]
  · rw [stmem]; exact hc.mem8

/-- **`subst` keeps a coherent valuation**, and the substituted node's `Good` holds against it. -/
theorem cohSubst (R : Reads) {ar ar' : Arena} {st st' : MState} {n r : U32}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : Coh R ar st E ρ φ) (ba : Below (ar, st)) (bm : BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (h : certcheck_mach.subst ar st n = ok (r, ar', st'))
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar')) (opq : OpqFree E)
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295) :
    (r ≠ ssa_sym.sym.NONE → Good R ar' st' n r) ∧
    ∃ E' ρ' φ', Coh R ar' st' E' ρ' φ' ∧ OpqFree E' ∧ E'.memAt = E.memAt ∧
      (∀ x, x < ar.nodes.val.length → ρ' x = ρ x) := by
  obtain ⟨hs, hg⟩ := substS R h
  exact ⟨hg, cohMove R hc ba bm rb hs wf fu opq noOvf small⟩

/-- **`OpaqueFlagsCond`** (for B3's rule 9): a flags condition node `Opaque(OPQ_FLAGS_COND, Imm c,
fl)` over an addition's flags is the condition of that addition's flag source (`FlagsVal.cond` /
`FlagsVal.add`; `E.opaqueOp` is `none` at the reserved code, `OpqFree`). -/
theorem opaqueFlagsCond_add {R : Reads} {ar : Arena} {st : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh R ar st E ρ φ)
    {i : Nat} {k ci fl p q : U32} {c : U64} {cond : beamc_core.mach.Cond}
    (hi : (wArena ar)[i]? = some (.Opaque k ci fl)) (hk : k.val = 61862)
    (hci : (wArena ar)[u ci]? = some (.Imm c)) (h11 : c.val ≤ 11)
    (hcc : condOfCode c.val = some cond) (hfl : (wArena ar)[u fl]? = some (.Add p q)) :
    ρ i = optWord ((BeamcProofs.Sim.FlagSrc.add (ρ (u p)) (ρ (u q))).condition cond) := by
  rw [hc.fv.cond i k ci fl c cond hi hk hci h11 hcc, hc.fv.add _ p q hfl]
  rfl

/-- `OpaqueFlagsCond` over a compare's flags: the compare's condition. -/
theorem opaqueFlagsCond_sub {R : Reads} {ar : Arena} {st : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh R ar st E ρ φ)
    {i : Nat} {k ci fl p q : U32} {c : U64} {cond : beamc_core.mach.Cond}
    (hi : (wArena ar)[i]? = some (.Opaque k ci fl)) (hk : k.val = 61862)
    (hci : (wArena ar)[u ci]? = some (.Imm c)) (h11 : c.val ≤ 11)
    (hcc : condOfCode c.val = some cond) (hfl : (wArena ar)[u fl]? = some (.Sub p q)) :
    ρ i = optWord (cmpCond cond (ρ (u p)) (ρ (u q))) := by
  rw [hc.fv.cond i k ci fl c cond hi hk hci h11 hcc]
  unfold FlagState.condition
  rw [hc.fv.sub _ p q hfl]

end BeamcProofs.CertCheck.Walk

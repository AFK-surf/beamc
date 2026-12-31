import BeamcProofs.CertCheck.SegStep
import BeamcProofs.CertCheck.LiveWalk
import BeamcProofs.CertCheck.TermCmpCoh
import BeamcProofs.CertCheck.BarrierRow
import BeamcProofs.CertCheck.NameField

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
open BeamcProofs.CertCheck.TermCmpSubst
open BeamcProofs.Sim (cmpCond)

variable {Zn : BeamcProofs.CertCheck.Region.Zones}
variable {hv : BeamcProofs.Sim.HeapView}
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {ma : BeamcProofs.SsaSym.W.Openings}
variable {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
variable {pin : Nat → Option (BitVec 64)}

open Classical in
/-- The word a new `Fresh` node gets at a substitution: its register's word. -/
noncomputable def moveWord (R : Reads) (n0 : Nat) (st1 : MState) (x : Nat) : BitVec 64 :=
  if h : ∃ r, RegHolds st1 r x ∧ n0 ≤ x then R.reg (Classical.choose h) else 0

open Classical in
/-- The flag state a new node gets at a substitution: the current flag state. -/
noncomputable def moveFlags (R : Reads) (st st1 : MState) (x : Nat) : FlagState :=
  if st1.flags ≠ st.flags ∧ x = st1.flags.val then R.flagState else (none, none)

set_option maxHeartbeats 3000000 in
/-- **A substituting move keeps a coherent valuation** (same reads), with the extension `Ex`
as the new environment and any live set `L` between `E`'s and `E`'s on the old nodes (the default
makes every new node live, `cohMove_ex`; a growth whose new value nodes are not yet defined keeps
`E.live`, `CohGrow.cohGrow_dead`). -/
theorem cohMove_exL (R : Reads) {ar ar' : Arena} {st st1 : MState}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : Coh Zn R ar st E ρ φ) (ba : Below (ar, st)) (bm : BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (s01 : SStep (ar, st) (ar', st1))
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar')) (opq : OpqFree E)
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295)
    (L : Nat → Prop) (hLE : ∀ i, E.live i → L i) (hL : ∀ i, L i → i < ar.nodes.val.length → E.live i)
    (hnv : ∀ i w, L i → ar.nodes.val.length ≤ i → (wArena ar')[i]? = some w → isValueNode w = true →
      ∃ t v, E.valNode i = some (t, v) ∧
        BeamcProofs.Sim.LaneRepr E.view t (moveWord R ar.nodes.val.length st1 i) v) :
    Coh Zn R ar' st1
        { Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R ar.nodes.val.length st1)
          (moveFlags R st st1) with live := L }
        (ρx (wArena ar') ar.nodes.val.length E ρ φ (moveWord R ar.nodes.val.length st1)
          (moveFlags R st st1))
        (φx (wArena ar') ar.nodes.val.length E ρ φ (moveWord R ar.nodes.val.length st1)
          (moveFlags R st st1)) ∧
      OpqFree { Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R ar.nodes.val.length st1)
          (moveFlags R st st1) with live := L } ∧
      { Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R ar.nodes.val.length st1)
          (moveFlags R st st1) with live := L }.memAt = E.memAt ∧
      { Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R ar.nodes.val.length st1)
          (moveFlags R st st1) with live := L }.view = E.view ∧
      (∀ x, x < ar.nodes.val.length → ρx (wArena ar') ar.nodes.val.length E ρ φ
          (moveWord R ar.nodes.val.length st1) (moveFlags R st st1) x = ρ x) ∧
      (∀ i, E.live i → L i) := by
  have af : AddsFresh (ar, st) (ar', st1) := (s01.2 ba noOvf).2
  have pre : ar.nodes.val <+: ar'.nodes.val := s01.1.1.1
  have preW : wArena ar <+: wArena ar' := wArena_prefix pre
  have hn0 : (wArena ar).length = ar.nodes.val.length := by simp [wArena]
  set n0 := ar.nodes.val.length with hn0def
  set fv := moveWord R n0 st1
  set flv := moveFlags R st st1
  set E' := { Ex (wArena ar') n0 E ρ φ fv flv with live := L }
  set ρ' := ρx (wArena ar') n0 E ρ φ fv flv
  set φ' := φx (wArena ar') n0 E ρ φ fv flv
  have pv' : PathVal (wArena ar') E' ρ' := extend_pathVal_live L wf fu opq preW hn0 hc.pv hL hnv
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
  refine ⟨⟨pv', fv', ⟨fun r x hx => ?_, fun hne => ?_, ?_, ?_, by
      show E.view = E.memAt.view st1.epoch.val
      rw [step_]; exact hc.hm.view⟩, noOvf, small, ?_, reg1, ?_⟩,
    fun k a b hk => opq k a b hk, rfl, rfl, ρold, hLE⟩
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
      show R.CondEquiv (moveFlags R st st1 st1.flags.val)
      unfold moveFlags
      rw [if_pos ⟨hf, rfl⟩]
      exact fun c => R.condition_eq_all c
  · obtain ⟨M, hM, hmem⟩ := hc.hm.mem
    refine ⟨M, by rw [step_]; exact hM, ?_⟩
    rw [hmem, stmem, memOld]
  · -- HOLDSM-FACTS: a move keeps the write list and `mem_facts`
    obtain ⟨hlen, hf⟩ := hc.hm.facts
    have ef1 : st1.mem_facts = st.mem_facts := s01.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨by rw [stmem, ef1]; exact hlen, fun M hM j hj hjf => ?_⟩
    have hv : st1.mem.val = st.mem.val := by rw [stmem]
    have hj0 : j < st.mem.val.length := by rw [← hv]; exact hj
    have hjf0 : j < st.mem_facts.val := by rw [← ef1]; exact hjf
    have hb := hf M (by rw [step_] at hM; exact hM) j hj0 hjf0
    have bj := bm _ (List.getElem_mem hj0)
    simp only [hv]
    rw [ρold _ bj.1, ρold _ bj.2]
    exact hb
  · rw [stmem]; exact hc.mem8
  · rw [stmem]; exact hc.memSpCtx.extend pre wf (fun x hx => (bm x hx).1) ρold

/-- **A substituting move keeps a coherent valuation** (same reads), every new node live. -/
theorem cohMove_ex (R : Reads) {ar ar' : Arena} {st st1 : MState}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : Coh Zn R ar st E ρ φ) (ba : Below (ar, st)) (bm : BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (s01 : SStep (ar, st) (ar', st1))
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar')) (opq : OpqFree E)
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295)
    (hnv : ∀ i w, ar.nodes.val.length ≤ i → (wArena ar')[i]? = some w → isValueNode w = true →
      ∃ t v, E.valNode i = some (t, v) ∧
        BeamcProofs.Sim.LaneRepr E.view t (moveWord R ar.nodes.val.length st1 i) v) :
    Coh Zn R ar' st1
        (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R ar.nodes.val.length st1)
          (moveFlags R st st1))
        (ρx (wArena ar') ar.nodes.val.length E ρ φ (moveWord R ar.nodes.val.length st1)
          (moveFlags R st st1))
        (φx (wArena ar') ar.nodes.val.length E ρ φ (moveWord R ar.nodes.val.length st1)
          (moveFlags R st st1)) ∧
      OpqFree (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R ar.nodes.val.length st1)
          (moveFlags R st st1)) ∧
      (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R ar.nodes.val.length st1)
          (moveFlags R st st1)).memAt = E.memAt ∧
      (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R ar.nodes.val.length st1)
          (moveFlags R st st1)).view = E.view ∧
      (∀ x, x < ar.nodes.val.length → ρx (wArena ar') ar.nodes.val.length E ρ φ
          (moveWord R ar.nodes.val.length st1) (moveFlags R st st1) x = ρ x) ∧
      (∀ i, E.live i → (Ex (wArena ar') ar.nodes.val.length E ρ φ
          (moveWord R ar.nodes.val.length st1) (moveFlags R st st1)).live i) :=
  cohMove_exL R hc ba bm rb s01 wf fu opq noOvf small
    (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R ar.nodes.val.length st1)
      (moveFlags R st st1)).live (fun i h => Or.inl h)
    (fun i h hi => h.resolve_right (by omega)) (fun i w _ => hnv i w)

/-- **A substituting move keeps a coherent valuation** (same reads). -/
theorem cohMove (R : Reads) {ar ar' : Arena} {st st1 : MState}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : Coh Zn R ar st E ρ φ) (ba : Below (ar, st)) (bm : BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (s01 : SStep (ar, st) (ar', st1))
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar')) (opq : OpqFree E)
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295)
    (nnv : NoNewVal (wArena ar) (wArena ar')) :
    ∃ E' ρ' φ', Coh Zn R ar' st1 E' ρ' φ' ∧ OpqFree E' ∧ E'.memAt = E.memAt ∧ E'.view = E.view ∧
      (∀ x, x < ar.nodes.val.length → ρ' x = ρ x) ∧ (∀ i, E.live i → E'.live i) ∧ Keeps E E' ∧
      (BeamcProofs.CertCheck.TermCmpCoh.CmpInv (wArena ar) E ρ →
        BeamcProofs.CertCheck.TermCmpCoh.CmpInv (wArena ar') E' ρ') ∧ E'.cmpMem = E.cmpMem :=
  let h := cohMove_ex R hc ba bm rb s01 wf fu opq noOvf small (nnv.hnv (by simp [wArena]))
  ⟨_, _, _, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, keeps_Ex _ _ _ _ _ _ _,
    fun ci => BeamcProofs.CertCheck.TermCmpCoh.cmpInv_extend wf (wArena_prefix s01.1.1.1)
      (by simp [wArena]) ci, rfl⟩

/-- **`subst` keeps a coherent valuation**, and the substituted node's `Good` holds against it. -/
theorem cohSubst (R : Reads) {ar ar' : Arena} {st st' : MState} {n r : U32}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : Coh Zn R ar st E ρ φ) (ba : Below (ar, st)) (bm : BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (h : certcheck_mach.subst ar st n = ok (r, ar', st'))
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar')) (opq : OpqFree E)
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295)
    (nnv : NoNewVal (wArena ar) (wArena ar')) :
    (r ≠ ssa_sym.sym.NONE → Good R ar' st' n r) ∧
    ∃ E' ρ' φ', Coh Zn R ar' st' E' ρ' φ' ∧ OpqFree E' ∧ E'.memAt = E.memAt ∧ E'.view = E.view ∧
      (∀ x, x < ar.nodes.val.length → ρ' x = ρ x) ∧ (∀ i, E.live i → E'.live i) ∧ Keeps E E' ∧
      (BeamcProofs.CertCheck.TermCmpCoh.CmpInv (wArena ar) E ρ →
        BeamcProofs.CertCheck.TermCmpCoh.CmpInv (wArena ar') E' ρ') ∧ E'.cmpMem = E.cmpMem := by
  obtain ⟨hs, hg⟩ := substS R h
  exact ⟨hg, cohMove R hc ba bm rb hs wf fu opq noOvf small nnv⟩

/-- **`OpaqueFlagsCond`** (for B3's rule 9): a flags condition node `Opaque(OPQ_FLAGS_COND, Imm c,
fl)` over an addition's flags is the condition of that addition's flag source (`FlagsVal.cond` /
`FlagsVal.add`; `E.opaqueOp` is `none` at the reserved code, `OpqFree`). -/
theorem opaqueFlagsCond_add {R : Reads} {ar : Arena} {st : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ)
    {i : Nat} {k ci fl p q : U32} {c : U64} {cond : beamc_core.mach.Cond}
    (hi : (wArena ar)[i]? = some (.Opaque k ci fl)) (hk : k.val = 61862)
    (hci : (wArena ar)[u ci]? = some (.Imm c)) (h12 : c.val ≤ 12)
    (hcc : condOfCode c.val = some cond) (hfl : (wArena ar)[u fl]? = some (.Add p q)) :
    ρ i = optWord ((BeamcProofs.Sim.FlagSrc.add (ρ (u p)) (ρ (u q))).condition cond) := by
  rw [hc.fv.cond i k ci fl c cond hi hk hci h12 hcc, hc.fv.add _ p q hfl]
  rfl

/-- `OpaqueFlagsCond` over a multiply's flags: the multiply overflow condition. -/
theorem opaqueFlagsCond_mul {R : Reads} {ar : Arena} {st : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ)
    {i : Nat} {k ci fl p q : U32} {c : U64} {cond : beamc_core.mach.Cond}
    (hi : (wArena ar)[i]? = some (.Opaque k ci fl)) (hk : k.val = 61862)
    (hci : (wArena ar)[u ci]? = some (.Imm c)) (h12 : c.val ≤ 12)
    (hcc : condOfCode c.val = some cond) (hfl : (wArena ar)[u fl]? = some (.Mul p q)) :
    ρ i = optWord ((BeamcProofs.Sim.FlagSrc.mul (BeamcProofs.Sim.mulOverflow64 (ρ (u p)) (ρ (u q)))).condition cond) := by
  rw [hc.fv.cond i k ci fl c cond hi hk hci h12 hcc, hc.fv.mul _ p q hfl]
  rfl

/-- `OpaqueFlagsCond` over a compare's flags: the compare's condition. -/
theorem opaqueFlagsCond_sub {R : Reads} {ar : Arena} {st : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ)
    {i : Nat} {k ci fl p q : U32} {c : U64} {cond : beamc_core.mach.Cond}
    (hi : (wArena ar)[i]? = some (.Opaque k ci fl)) (hk : k.val = 61862)
    (hci : (wArena ar)[u ci]? = some (.Imm c)) (h12 : c.val ≤ 12)
    (hcc : condOfCode c.val = some cond) (hfl : (wArena ar)[u fl]? = some (.Sub p q)) :
    ρ i = optWord (cmpCond cond (ρ (u p)) (ρ (u q))) := by
  rw [hc.fv.cond i k ci fl c cond hi hk hci h12 hcc]
  unfold FlagState.condition
  rw [hc.fv.sub _ p q hfl]

/-! ### Several substitutions (`resolve_all`: a barrier's arguments, an end's operands) -/

/-- `arena_facts_ok`'s check (1) on the value nodes (`kids_needed` of `Op` / `Fails`; LV 12-19
FIN-PRE-OF-FACTS): every operand is `NONE` or an earlier node, and the operand that is always there
is not `NONE`: the arity of `Op(OP_MAKE_TUPLE, list, Int n)` (whose element list is `NONE` for the
empty tuple), the first operand of any other `Op` and of `Fails`. With `Arena.WF (wArena ar)` (the
machine nodes) this is B3's `KidsIn` and the value side's `Arena.WF` (`FinPre.lean`). -/
def ValKids (ar : Arena) : Prop :=
  ∀ (i : Nat) (o : U16) (a b : U32),
    (ar.nodes.val[i]? = some (.Op o a b) →
      (a ≠ ssa_sym.sym.NONE → a.val < i) ∧ (b ≠ ssa_sym.sym.NONE → b.val < i) ∧
      (o.val = 14 → b ≠ ssa_sym.sym.NONE) ∧ (o.val ≠ 14 → a ≠ ssa_sym.sym.NONE)) ∧
    (ar.nodes.val[i]? = some (.Fails o a b) →
      (a ≠ ssa_sym.sym.NONE → a.val < i) ∧ (b ≠ ssa_sym.sym.NONE → b.val < i) ∧
      a ≠ ssa_sym.sym.NONE)

/-- `ValKids` holds of every prefix (the arena only appends). -/
theorem ValKids.of_prefix {ar ar' : Arena} (pre : ar.nodes.val <+: ar'.nodes.val) (h : ValKids ar') :
    ValKids ar := fun i o a b =>
  ⟨fun hi => (h i o a b).1 (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hi),
    fun hi => (h i o a b).2 (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hi)⟩

/-- What the step lemmas need of the arena they end in: what `arena_facts_ok` checks of the final
arena of a `check_mach` run (`certcheck_mach.rs`), and no overflow. -/
def Facts (ar : Arena) : Prop :=
  Arena.WF (wArena ar) ∧ FreshUnique (wArena ar) ∧ ar.overflow = false ∧
    ar.nodes.val.length ≤ 4294967295 ∧ ValKids ar

theorem facts_back {a b : Arena × MState} (s : Step a b) (h : Facts b.1) : Facts a.1 := by
  obtain ⟨wf, fu, no, sm, vk⟩ := h
  have pre := wArena_prefix s.1.1
  refine ⟨fun i n hi => wf i n (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hi),
    fun i j k hi hj => fu i j k (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hi)
      (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hj), ?_,
    le_trans s.1.1.length_le sm, vk.of_prefix s.1.1⟩
  cases ho : a.1.overflow
  · rfl
  · have := s.1.2 ho; rw [no] at this; cases this

theorem belowM_mono {a b : Arena × MState} (s : Step a b) (h : BelowM a) : BelowM b := by
  intro e he
  rw [s.2.2.2.1] at he
  obtain ⟨h1, h2⟩ := h e he
  exact ⟨lt_of_lt_of_le h1 s.1.1.length_le, lt_of_lt_of_le h2 s.1.1.length_le⟩

/-- **Pinned words** (`TERMCMP-OPERAND-WORDS`, P1 12-17): the valuation gives each pinned node
(below the arena length `n`) its pinned word. A step that only extends the valuation keeps every
pin (`Pinned.mono`); a collection keeps only pins every coherent valuation after it forces. The
composer pins a node where `HoldsM` forces its word (a register's node, `Pinned.forced`), e.g. a
`CallRt BifCmp`'s argument nodes at the call, and reads the word back at a later decision. -/
def Pinned (pin : Nat → Option (BitVec 64)) (n : Nat) (ρ : Nat → BitVec 64) : Prop :=
  ∀ x w, pin x = some w → x < n ∧ ρ x = w

theorem Pinned.mono {pin : Nat → Option (BitVec 64)} {n n' : Nat} {ρ ρ' : Nat → BitVec 64}
    (h : Pinned pin n ρ) (le : n ≤ n') (old : ∀ x, x < n → ρ' x = ρ x) : Pinned pin n' ρ' :=
  fun x w hx => let ⟨hl, hw⟩ := h x w hx; ⟨lt_of_lt_of_le hl le, (old x hl).trans hw⟩

/-- The walk's state at a point: a coherent valuation and the bookkeeping the steps need.
**CMPMEM-COH** (P1 12-17, the prophecy form): the term-comparison invariant `CmpInv` (L1's
`TermCmpVal` and `TERMCMP-OPQ-FREE`), and the environment's comparison memories are the path's
`cm`, fixed at the path's start from the run (`CMPMEM-PROPHECY`: `cm e n` is the memory of the
path's point with epoch `e` and `n` writes, so a substitution at that point resolves a comparison
in the memory the runtime compares in).
**VIEW-PIN** (P1 12-16 09:50): the valuation's heap view is below `hv`, the machine's heap view
(`MachEv.heapView`) at this point; `Relocated` keeps representations only from the machine's
view, so a collection needs it (`gcSite_collect`). -/
def CohAt (Zn : BeamcProofs.CertCheck.Region.Zones) (R : Reads) (hv : BeamcProofs.Sim.HeapView)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ma : BeamcProofs.SsaSym.W.Openings)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (pin : Nat → Option (BitVec 64)) (lits : certcheck_word.Lits) (a : Arena × MState) : Prop :=
  Below a ∧ BelowM a ∧ BeamcProofs.CertCheck.Region.RegionBelow a.2 a.1.nodes.val.length ∧
    (∀ p ∈ lits.v.val, p.1.val < a.1.nodes.val.length) ∧
    ∃ E ρ φ, Coh Zn R a.1 a.2 E ρ φ ∧ OpqFree E ∧ BeamcProofs.CertCheck.LiveWalk.Cov E.live a.1 a.2 ∧
      LitsTrue ρ lits ∧ BeamcProofs.CertCheck.LiveWalk.LitsRL E.live a.1 lits ∧ E.view.Le hv ∧
      BeamcProofs.CertCheck.TermCmpCoh.CmpInv (wArena a.1) E ρ ∧ E.cmpMem = cm ∧
      E.memAt = ma ∧ E.valNode = vn ∧ Pinned pin a.1.nodes.val.length ρ

/-- **The frame of the environment** (LV `EventBarrier`, lead 12-19 14:04): the entry CSR words
(every one known), the entry SP and `ctx`. -/
def Frame (entryCsr : Nat → BitVec 64) (sp ctx : BitVec 64) (E : WEnv) : Prop :=
  E.csr = (fun k => some (entryCsr k)) ∧ E.spEntry = sp ∧ E.ctx = ctx

/-- The words of an environment that every change of it on a path keeps, a new epoch's too: `spEntry`,
`ctx`, every known CSR word, the run's constants (`KeepsSyms`). -/
def WordAgree (E E' : WEnv) : Prop :=
  E'.spEntry = E.spEntry ∧ E'.ctx = E.ctx ∧ (∀ k w, E.csr k = some w → E'.csr k = some w) ∧
    BeamcProofs.CertCheck.Extend.KeepsSyms E E'

/-- What an environment step inside an epoch keeps: the words (`WordAgree`), the heap view, the epoch
and its memory; and the live value nodes only grow (`Extend.Keeps`, `Extend.Ex`). What opens an epoch
(a collection, a barrier, `B_BIFCMP`) goes from one predicate to the next instead (`cohAtP_*`'s
`P` and `P'`). -/
def FrameAgree (E E' : WEnv) : Prop :=
  WordAgree E E' ∧ E'.view = E.view ∧ E'.epoch = E.epoch ∧ E'.memAt = E.memAt ∧
    ∀ i, E.live i → E'.live i

theorem WordAgree.refl (E : WEnv) : WordAgree E E :=
  ⟨rfl, rfl, fun _ _ h => h, BeamcProofs.CertCheck.Extend.KeepsSyms.refl E⟩

theorem WordAgree.trans {E E' E'' : WEnv} (h1 : WordAgree E E') (h2 : WordAgree E' E'') :
    WordAgree E E'' :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun k w h => h2.2.2.1 k w (h1.2.2.1 k w h),
    h1.2.2.2.trans h2.2.2.2⟩

/-- An extension (`Extend.Ex`) keeps the words. -/
theorem WordAgree.ex {E : WEnv} {A : WArena} {n0 : Nat} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} {fv : Nat → BitVec 64} {flv : Nat → FlagState} :
    WordAgree E (BeamcProofs.CertCheck.Extend.Ex A n0 E ρ φ fv flv) :=
  ⟨rfl, rfl, fun k w h => by
    show some ((E.csr k).getD 0) = some w
    rw [h]; rfl, BeamcProofs.CertCheck.Extend.keepsSyms_Ex A n0 E ρ φ fv flv⟩

theorem FrameAgree.refl (E : WEnv) : FrameAgree E E :=
  ⟨WordAgree.refl E, rfl, rfl, rfl, fun _ h => h⟩

theorem FrameAgree.trans {E E' E'' : WEnv} (h1 : FrameAgree E E') (h2 : FrameAgree E' E'') :
    FrameAgree E E'' :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    fun i h => h2.2.2.2.2 i (h1.2.2.2.2 i h)⟩

theorem FrameAgree.of_keeps {E E' : WEnv} (h : BeamcProofs.CertCheck.Extend.Keeps E E')
    (hm : E'.memAt = E.memAt) (hl : ∀ i, E.live i → E'.live i) : FrameAgree E E' :=
  ⟨⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩, h.2.1, h.2.2.2.2.2.2, hm, hl⟩

/-- An extension (`Extend.Ex`) is a step inside an epoch. -/
theorem FrameAgree.ex {E : WEnv} {A : WArena} {n0 : Nat} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} {fv : Nat → BitVec 64} {flv : Nat → FlagState} :
    FrameAgree E (BeamcProofs.CertCheck.Extend.Ex A n0 E ρ φ fv flv) :=
  ⟨.ex, rfl, rfl, rfl, fun _ h => Or.inl h⟩

/-- A predicate on environments that reads only their words (`WordAgree`): a new epoch keeps it. -/
def WordStable (P : WEnv → Prop) : Prop := ∀ E E', WordAgree E E' → P E → P E'

/-- A predicate on environments kept by every step's environment change (`FrameAgree`). -/
def FrameStable (P : WEnv → Prop) : Prop := ∀ E E', FrameAgree E E' → P E → P E'

theorem WordStable.frame {P : WEnv → Prop} (h : WordStable P) : FrameStable P :=
  fun E E' a => h E E' a.1

theorem wordStable_true : WordStable (fun _ => True) := fun _ _ _ _ => trivial

theorem frameStable_true : FrameStable (fun _ => True) := fun _ _ _ _ => trivial

/-- `Frame` is kept: every entry CSR word is known, so a kept known word is the same word. -/
theorem wordStable_frame (entryCsr : Nat → BitVec 64) (sp ctx : BitVec 64) :
    WordStable (Frame entryCsr sp ctx) := fun E E' h f =>
  ⟨funext fun k => h.2.2.1 k _ (by rw [f.1]), h.1.trans f.2.1, h.2.1.trans f.2.2⟩

/-- **The run's constants fixed** (EFF-ENV-FIXED): the words `Coh` leaves free that a step's writes
read, each the run's own: the comparison's function (the runtime's as the walk reads it, `viewCmp`, TERMCMP-ENV-WORD), the
uninterpreted operations, `xret`, and every literal, entry and descriptor word. -/
structure Syms where
  termCmpWord : BeamcProofs.Sim.HeapView → BitVec 64 → BeamcProofs.Sim.Memory → BitVec 64 → BitVec 64 → BitVec 64
  opaqueOp : Nat → BitVec 64 → BitVec 64 → Option (BitVec 64)
  xret : BitVec 64
  literal : Nat → BitVec 64
  xentry : Nat → BitVec 64
  primDesc : Nat → BitVec 64

/-- `E` has the constants `Y`, every symbol word known. -/
def Syms.Of (Y : Syms) (E : WEnv) : Prop :=
  E.termCmpWord = Y.termCmpWord ∧ E.opaqueOp = Y.opaqueOp ∧ E.xret = Y.xret ∧
    E.literal = (fun n => some (Y.literal n)) ∧ E.xentry = (fun n => some (Y.xentry n)) ∧
    E.primDesc = fun n => some (Y.primDesc n)

/-- The constants are kept: every word is known, so a kept known word is the same word. -/
theorem wordStable_syms (Y : Syms) : WordStable Y.Of := fun E E' h f => by
  obtain ⟨-, -, -, k1, k2, k3, k4, k5, k6⟩ := h
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f
  exact ⟨k1.trans f1, k2.trans f2, k3.trans f3, funext fun n => k4 n _ (by rw [f4]),
    funext fun n => k5 n _ (by rw [f5]), funext fun n => k6 n _ (by rw [f6])⟩

theorem FrameStable.and {P Q : WEnv → Prop} (hP : FrameStable P) (hQ : FrameStable Q) :
    FrameStable (fun E => P E ∧ Q E) := fun E E' h p => ⟨hP E E' h p.1, hQ E E' h p.2⟩

/-- **The walk's environment** (EFF-ENV-FIXED): the entry frame (`Frame`) and the run's constants
(`Syms.Of`). The predicate the step effects `eff` are asked at. -/
def WalkEnv (entryCsr : Nat → BitVec 64) (sp ctx : BitVec 64) (Y : Syms) (E : WEnv) : Prop :=
  Frame entryCsr sp ctx E ∧ Y.Of E

theorem wordStable_walkEnv (entryCsr : Nat → BitVec 64) (sp ctx : BitVec 64) (Y : Syms) :
    WordStable (WalkEnv entryCsr sp ctx Y) := fun E E' h p =>
  ⟨wordStable_frame entryCsr sp ctx E E' h p.1, wordStable_syms Y E E' h p.2⟩

theorem frameStable_walkEnv (entryCsr : Nat → BitVec 64) (sp ctx : BitVec 64) (Y : Syms) :
    FrameStable (WalkEnv entryCsr sp ctx Y) := (wordStable_walkEnv entryCsr sp ctx Y).frame

/-- **`CohAt` with a predicate `P` on its environment**: the steps keep `P` when it is
`FrameStable` (`cohAtP_*`), so one proof serves `CohAt` (`P := True`) and `CohAtW`. -/
def CohAtP (P : WEnv → Prop) (Zn : BeamcProofs.CertCheck.Region.Zones) (R : Reads)
    (hv : BeamcProofs.Sim.HeapView)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ma : BeamcProofs.SsaSym.W.Openings)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (pin : Nat → Option (BitVec 64)) (lits : certcheck_word.Lits) (a : Arena × MState) : Prop :=
  Below a ∧ BelowM a ∧ BeamcProofs.CertCheck.Region.RegionBelow a.2 a.1.nodes.val.length ∧
    (∀ p ∈ lits.v.val, p.1.val < a.1.nodes.val.length) ∧
    ∃ E ρ φ, Coh Zn R a.1 a.2 E ρ φ ∧ OpqFree E ∧ BeamcProofs.CertCheck.LiveWalk.Cov E.live a.1 a.2 ∧
      LitsTrue ρ lits ∧ BeamcProofs.CertCheck.LiveWalk.LitsRL E.live a.1 lits ∧ E.view.Le hv ∧
      BeamcProofs.CertCheck.TermCmpCoh.CmpInv (wArena a.1) E ρ ∧ E.cmpMem = cm ∧
      E.memAt = ma ∧ E.valNode = vn ∧ Pinned pin a.1.nodes.val.length ρ ∧ P E

theorem CohAtP.toCohAt {P : WEnv → Prop} {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads}
    {hv : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits} {a : Arena × MState}
    (c : CohAtP P Zn R hv cm ma vn pin lits a) : CohAt Zn R hv cm ma vn pin lits a :=
  let ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, _⟩ := c
  ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn⟩

theorem CohAt.toP {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads}
    {hv : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits} {a : Arena × MState}
    (c : CohAt Zn R hv cm ma vn pin lits a) : CohAtP (fun _ => True) Zn R hv cm ma vn pin lits a :=
  let ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn⟩ := c
  ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, trivial⟩

/-- **`CohAt` at the walk's whole environment** (EFF-ENV-FIXED): `CohAt` with the entry words
(`Frame`) and the run's constants `Y` fixed. What a step's `eff` can be discharged at; the steps keep it by the `cohAtP_*` lemmas
with `frameStable_walkEnv`. The cut walk carries it at the machine's constants (`CutCtx.syms`). -/
def CohAtW (Zn : BeamcProofs.CertCheck.Region.Zones) (R : Reads) (hv : BeamcProofs.Sim.HeapView)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ma : BeamcProofs.SsaSym.W.Openings)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (pin : Nat → Option (BitVec 64)) (lits : certcheck_word.Lits)
    (entryCsr : Nat → BitVec 64) (sp ctx : BitVec 64) (Y : Syms) (a : Arena × MState) : Prop :=
  CohAtP (WalkEnv entryCsr sp ctx Y) Zn R hv cm ma vn pin lits a

theorem CohAtP.imp {P Q : WEnv → Prop} (h : ∀ E, P E → Q E)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads}
    {hv : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits} {a : Arena × MState}
    (c : CohAtP P Zn R hv cm ma vn pin lits a) : CohAtP Q Zn R hv cm ma vn pin lits a :=
  let ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, h E hp⟩

variable {lits : certcheck_word.Lits}

/-- `HeapView.Le` is transitive. -/
theorem heapViewLe_trans {h1 h2 h3 : BeamcProofs.Sim.HeapView} (a : h1.Le h2) (b : h2.Le h3) :
    h1.Le h3 :=
  a.trans b

/-- **VIEW-PIN along a step without a collection**: the machine's view only grows (no write meets
it, STORE-REGION; the heap register only rises), so `CohAt` moves to the new view. -/
theorem CohAt.viewMono {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads}
    {hv hv' : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits} {a : Arena × MState}
    (le : hv.Le hv') (c : CohAt Zn R hv cm ma vn pin lits a) : CohAt Zn R hv' cm ma vn pin lits a := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn⟩ := c
  exact ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, heapViewLe_trans vw le, ci, ecm, ema, evn, pn⟩


theorem regionBelow_mono {a b : Arena × MState} (s : Step a b)
    (h : BeamcProofs.CertCheck.Region.RegionBelow a.2 a.1.nodes.val.length) :
    BeamcProofs.CertCheck.Region.RegionBelow b.2 b.1.nodes.val.length := by
  obtain ⟨-, -, e3, -, -, e6, e7, -, -, -, -, -, -, -, e15⟩ := s.2.2.2.2.2
  have hl := s.1.1.length_le
  refine ⟨fun hr => ?_, fun t ht => ?_, fun b hb => ?_⟩
  · rw [e7] at hr; rw [e6]; exact lt_of_lt_of_le (h.1 hr) hl
  · rw [e3] at ht; exact lt_of_lt_of_le (h.2.1 t ht) hl
  · rw [e15] at hb; exact lt_of_lt_of_le (h.2.2 b hb) hl

/-- A node's word that every coherent valuation at a state has (`HoldsM` forces it, e.g. a
register's node: `HoldsM.regs`). -/
def Forced (Zn : BeamcProofs.CertCheck.Region.Zones) (R : Reads) (a : Arena × MState) (x : Nat)
    (w : BitVec 64) : Prop :=
  x < a.1.nodes.val.length ∧ ∀ E ρ φ, Coh Zn R a.1 a.2 E ρ φ → ρ x = w

/-- **Re-pinning** (`TERMCMP-OPERAND-WORDS`): a new pin set whose pins are old pins or forced
words keeps `CohAt`. -/
theorem CohAt.repin {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads}
    {hv : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings}
    {pin pin' : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits} {a : Arena × MState}
    (c : CohAt Zn R hv cm ma vn pin lits a)
    (h : ∀ x w, pin' x = some w → pin x = some w ∨ Forced Zn R a x w) :
    CohAt Zn R hv cm ma vn pin' lits a := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn⟩ := c
  refine ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, fun x w hx => ?_⟩
  rcases h x w hx with ho | ⟨hl, hf⟩
  · exact pn x w ho
  · exact ⟨hl, hf E ρ φ hc⟩

theorem CohAtP.viewMono {P : WEnv → Prop} {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads}
    {hv hv' : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits} {a : Arena × MState}
    (le : hv.Le hv') (c : CohAtP P Zn R hv cm ma vn pin lits a) : CohAtP P Zn R hv' cm ma vn pin lits a := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  exact ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, heapViewLe_trans vw le, ci, ecm, ema, evn, pn, hp⟩

theorem CohAtP.repin {P : WEnv → Prop} {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads}
    {hv : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings}
    {pin pin' : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits} {a : Arena × MState}
    (c : CohAtP P Zn R hv cm ma vn pin lits a)
    (h : ∀ x w, pin' x = some w → pin x = some w ∨ Forced Zn R a x w) :
    CohAtP P Zn R hv cm ma vn pin' lits a := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  refine ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, fun x w hx => ?_, hp⟩
  rcases h x w hx with ho | ⟨hl, hf⟩
  · exact pn x w ho
  · exact ⟨hl, hf E ρ φ hc⟩

/-- **A substitution keeps `CohAt`** (given the facts of the arena it ends in). -/
theorem cohAtP_substR {P : WEnv → Prop} (hP : FrameStable P) (R : Reads) {ar ar' : Arena} {st st' : MState} {n r : U32}
    (h : certcheck_mach.subst ar st n = ok (r, ar', st')) (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st))
    (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar')) :
    Below (ar', st') ∧ BelowM (ar', st') ∧
      BeamcProofs.CertCheck.Region.RegionBelow st' ar'.nodes.val.length ∧
      (∀ p ∈ lits.v.val, p.1.val < ar'.nodes.val.length) ∧
      ∃ E ρ φ, Coh Zn R ar' st' E ρ φ ∧ OpqFree E ∧ BeamcProofs.CertCheck.LiveWalk.Cov E.live ar' st' ∧
        LitsTrue ρ lits ∧ BeamcProofs.CertCheck.LiveWalk.LitsRL E.live ar' lits ∧ E.view.Le hv ∧
        BeamcProofs.CertCheck.TermCmpCoh.CmpInv (wArena ar') E ρ ∧ E.cmpMem = cm ∧ E.memAt = ma ∧
        E.valNode = vn ∧ Pinned pin ar'.nodes.val.length ρ ∧
        (r ≠ ssa_sym.sym.NONE → ∀ T : Arena, BeamcProofs.CertCheck.AddSound.Grows ar' T →
          T.overflow = false → T.nodes.val.length ≤ 4294967295 → Arena.WF (wArena T) →
          MachTree (wArena T) n.val → BeamcProofs.CertCheck.LiveStep.ReachL E.live (wArena T) r.val) ∧ P E := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  have ss := (substS R h).1
  obtain ⟨ba', -⟩ := ss.2 ba no
  obtain ⟨-, E', ρ', φ', hc', opq', hma, hvw, ρold, hl, hkp, hci, hcm⟩ :=
    cohSubst R hc ba bm rb h wf fu opq no sm nnv
  obtain ⟨cv', rr⟩ := BeamcProofs.CertCheck.LiveWalk.cov_subst R (fun _ => ba) h cv
  exact ⟨ba', belowM_mono ss.1 bm, regionBelow_mono ss.1 rb,
    fun p hp => lt_of_lt_of_le (lb p hp) ss.1.1.1.length_le, E', ρ', φ', hc', opq', cv'.monoL hl,
    lt.extend lb ρold, fun p hp => ((ll p hp).mono ss.1.1).monoL hl, hvw ▸ vw, hci ci,
    hcm.trans ecm, hma.trans ema, hkp.1.trans evn, pn.mono ss.1.1.1.length_le ρold, fun hr T g no sm wf mt y hy hv => hl y (rr hr T g no sm wf mt y hy hv),
    hP _ _ (FrameAgree.of_keeps hkp hma hl) hp⟩

/-- **A substitution keeps `CohAt`** (given the facts of the arena it ends in). -/
theorem cohAt_substR (R : Reads) {ar ar' : Arena} {st st' : MState} {n r : U32}
    (h : certcheck_mach.subst ar st n = ok (r, ar', st')) (c : CohAt Zn R hv cm ma vn pin lits (ar, st))
    (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar')) :
    Below (ar', st') ∧ BelowM (ar', st') ∧
      BeamcProofs.CertCheck.Region.RegionBelow st' ar'.nodes.val.length ∧
      (∀ p ∈ lits.v.val, p.1.val < ar'.nodes.val.length) ∧
      ∃ E ρ φ, Coh Zn R ar' st' E ρ φ ∧ OpqFree E ∧ BeamcProofs.CertCheck.LiveWalk.Cov E.live ar' st' ∧
        LitsTrue ρ lits ∧ BeamcProofs.CertCheck.LiveWalk.LitsRL E.live ar' lits ∧ E.view.Le hv ∧
        BeamcProofs.CertCheck.TermCmpCoh.CmpInv (wArena ar') E ρ ∧ E.cmpMem = cm ∧ E.memAt = ma ∧
        E.valNode = vn ∧ Pinned pin ar'.nodes.val.length ρ ∧
        (r ≠ ssa_sym.sym.NONE → ∀ T : Arena, BeamcProofs.CertCheck.AddSound.Grows ar' T →
          T.overflow = false → T.nodes.val.length ≤ 4294967295 → Arena.WF (wArena T) →
          MachTree (wArena T) n.val → BeamcProofs.CertCheck.LiveStep.ReachL E.live (wArena T) r.val) :=
  let ⟨a, b, c', lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, rr, _⟩ :=
    cohAtP_substR frameStable_true R h c.toP fa nnv
  ⟨a, b, c', lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, rr⟩

/-- **A substitution keeps `CohAt`** (given the facts of the arena it ends in). -/
theorem cohAt_subst (R : Reads) {ar ar' : Arena} {st st' : MState} {n r : U32}
    (h : certcheck_mach.subst ar st n = ok (r, ar', st')) (c : CohAt Zn R hv cm ma vn pin lits (ar, st))
    (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar')) : CohAt Zn R hv cm ma vn pin lits (ar', st') := by
  obtain ⟨a, b, c', lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, -⟩ := cohAt_substR R h c fa nnv
  exact ⟨a, b, c', lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn⟩

/-- **A substitution keeps `CohAtP P`** for a `FrameStable` `P` (`cohSubst`'s `Keeps`). -/
theorem cohAtP_subst {P : WEnv → Prop} (hP : FrameStable P) (R : Reads) {ar ar' : Arena}
    {st st' : MState} {n r : U32}
    (h : certcheck_mach.subst ar st n = ok (r, ar', st'))
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st))
    (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar')) :
    CohAtP P Zn R hv cm ma vn pin lits (ar', st') := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  have ss := (substS R h).1
  obtain ⟨ba', -⟩ := ss.2 ba no
  obtain ⟨-, E', ρ', φ', hc', opq', hma, hvw, ρold, hl, hkp, hci, hcm⟩ :=
    cohSubst R hc ba bm rb h wf fu opq no sm nnv
  obtain ⟨cv', -⟩ := BeamcProofs.CertCheck.LiveWalk.cov_subst R (fun _ => ba) h cv
  exact ⟨ba', belowM_mono ss.1 bm, regionBelow_mono ss.1 rb,
    fun p hp => lt_of_lt_of_le (lb p hp) ss.1.1.1.length_le, E', ρ', φ', hc', opq', cv'.monoL hl,
    lt.extend lb ρold, fun p hp => ((ll p hp).mono ss.1.1).monoL hl, hvw ▸ vw, hci ci,
    hcm.trans ecm, hma.trans ema, hkp.1.trans evn, pn.mono ss.1.1.1.length_le ρold,
    hP _ _ (FrameAgree.of_keeps hkp hma hl) hp⟩

/-- **`resolve_all` keeps `CohAt`**: each argument is a substitution. -/
theorem cohAt_resolveAll (R : Reads) {ar : Arena} {st : MState} {xs : Slice U32}
    {out : alloc.vec.Vec U32} {ar' : Arena} {st' : MState}
    (h : certcheck_mach.resolve_all ar st xs = ok (out, ar', st')) (c : CohAt Zn R hv cm ma vn pin lits (ar, st))
    (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar')) :
    Step (ar, st) (ar', st') ∧ CohAt Zn R hv cm ma vn pin lits (ar', st') := by
  unfold certcheck_mach.resolve_all certcheck_mach.resolve_all_loop at h
  have post := BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × MState × alloc.vec.Vec U32 × Usize) =>
      certcheck_mach.resolve_all_loop.body xs x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => Step (ar, st) (x.1, x.2.1) ∧ (Facts x.1 → NoNewVal (wArena ar) (wArena x.1) →
      CohAt Zn R hv cm ma vn pin lits (x.1, x.2.1)))
    (fun y => Step (ar, st) (y.2.1, y.2.2) ∧ (Facts y.2.1 → NoNewVal (wArena ar) (wArena y.2.1) →
      CohAt Zn R hv cm ma vn pin lits (y.2.1, y.2.2)))
    (by
      rintro ⟨ar1, st1, out1, i⟩ ⟨ar2, st2, out2, i2⟩ ⟨s1, c1⟩ step
      unfold certcheck_mach.resolve_all_loop.body at step
      dsimp only at step
      split at step
      · obtain ⟨y, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨r, ar3, st3⟩, hs, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨o, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨j, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -⟩ := e
        have s12 := (substS R hs).1.1
        refine ⟨step_trans _ _ _ s1 s12, fun fa2 nv2 => ?_⟩
        obtain ⟨nv1, nv12⟩ := nv2.split (wArena_prefix s1.1.1) (wArena_prefix s12.1.1)
        exact cohAt_subst R hs (c1 (facts_back s12 fa2) nv1) fa2 nv12
      · exact absurd (Result.ok_injective step) (by simp))
    (by
      rintro ⟨ar1, st1, out1, i⟩ ⟨o, ar2, st2⟩ ⟨s1, c1⟩ step
      unfold certcheck_mach.resolve_all_loop.body at step
      dsimp only at step
      split at step
      · obtain ⟨y, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨r, ar3, st3⟩, hs, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨o', -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨j, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        exact absurd (Result.ok_injective step) (by simp)
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e
        exact ⟨s1, c1⟩)
  obtain ⟨s, c'⟩ := post _ _ ⟨step_refl _, fun _ _ => c⟩ h
  exact ⟨s, c' fa nnv⟩

/-- The bookkeeping of a state (**`STATE-IN-ARENA`**, a named premise: every node the state
names is in the arena; the region's bases too). -/
def InArena (a : Arena × MState) : Prop :=
  Below a ∧ BelowM a ∧ BeamcProofs.CertCheck.Region.RegionBelow a.2 a.1.nodes.val.length

/-- `apply_writes` grows the arena (its loop 0 is substitutions and fresh nodes). -/
theorem applyWrites_grows (R : Reads) {ar ar' : Arena} {st st' : MState} {ws : Slice SegWrite}
    {b : Bool} (h : certcheck_mach.apply_writes ar st ws = ok (b, ar', st')) :
    ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true) := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨st2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl, -⟩ := e
  exact (BeamcProofs.CertCheck.ApplyWrites.loop0_sstep R h0).1.1

/-- **An accepted `apply_writes` (a machine step) keeps `CohAtP P`**, the step's `StepEffect` given
for every coherent environment (P1 12-14 23:40). -/
theorem cohAtP_write {P : WEnv → Prop} (hP : FrameStable P) (R R' : Reads) {ar ar' : Arena} {st st' : MState} {ws : Slice SegWrite}
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st')) (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st))
    (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar')) (sia : InArena (ar', st'))
    (eff : ∀ {Zn} E ρ φ, Coh Zn R ar st E ρ φ → P E → StepEffect (wArena ar) E R R' ws.val)
    (mtv : ∀ k (hk : k < ws.val.length), ws.val[k].val ≠ ssa_sym.sym.NONE →
      MachTree (wArena ar) ws.val[k].val.val ∨
        (∃ r, ws.val[k].loc = .Reg r) ∧ TermCmpNode (wArena ar) ws.val[k].val.val)
    (cmp : CmpWrites (wArena ar) ws.val → CmpAt cm R st)
    (nfv : ∀ k (hk : k < ws.val.length), ws.val[k].val ≠ ssa_sym.sym.NONE → ws.val[k].loc ≠ .Flags →
      isFlagsLeaf (wArena ar)[ws.val[k].val.val]? = false)
    (mta : ∀ k (hk : k < ws.val.length) a wd, ws.val[k].loc = .Mem a wd →
      MachTree (wArena ar) a.val ∧ isFlagsLeaf (wArena ar)[a.val]? = false)
    (nfr : ∀ k (hk : k < ws.val.length), ws.val[k].loc = .Flags → ws.val[k].val ≠ ssa_sym.sym.NONE →
      ∀ kk, (wArena ar)[ws.val[k].val.val]? ≠ some (.Fresh kk))
    :
    CohAtP P Zn R' hv cm ma vn pin lits (ar', st') := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  obtain ⟨E', ρ', φ', hc', opq', hma, hvw, ρold, hl, hkp, fv, flv, rfl, rfl⟩ :=
    segStep R R' hc ba bm rb h (eff E ρ φ hc hp) mtv (fun h => ⟨ci, by rw [ecm]; exact cmp h⟩) nfv mta nfr
      wf fu opq no sm nnv
  have g := applyWrites_grows R h
  exact ⟨sia.1, sia.2.1, sia.2.2, fun p hp => lt_of_lt_of_le (lb p hp) g.1.length_le, _, _, φ',
    hc', opq', (BeamcProofs.CertCheck.LiveWalk.cov_applyWrites R (fun _ => ba) h cv mtv
      (fun k hk an wd hl => (mta k hk an wd hl).1)).monoL hl,
    lt.extend lb ρold, fun p hp => ((ll p hp).mono g).monoL hl, hvw ▸ vw,
    BeamcProofs.CertCheck.TermCmpCoh.cmpInv_extend wf (wArena_prefix g.1) (by simp [wArena]) ci,
    ecm, hma.trans ema, hkp.1.trans evn, pn.mono g.1.length_le ρold, hP _ _ (FrameAgree.of_keeps hkp hma hl) hp⟩

/-- **An accepted `apply_writes` (a machine step) keeps `CohAt`**, the step's `StepEffect` given
for every coherent environment (P1 12-14 23:40). -/
theorem cohAt_write (R R' : Reads) {ar ar' : Arena} {st st' : MState} {ws : Slice SegWrite}
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st')) (c : CohAt Zn R hv cm ma vn pin lits (ar, st))
    (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar')) (sia : InArena (ar', st'))
    (eff : ∀ {Zn} E ρ φ, Coh Zn R ar st E ρ φ → StepEffect (wArena ar) E R R' ws.val)
    (mtv : ∀ k (hk : k < ws.val.length), ws.val[k].val ≠ ssa_sym.sym.NONE →
      MachTree (wArena ar) ws.val[k].val.val ∨
        (∃ r, ws.val[k].loc = .Reg r) ∧ TermCmpNode (wArena ar) ws.val[k].val.val)
    (cmp : CmpWrites (wArena ar) ws.val → CmpAt cm R st)
    (nfv : ∀ k (hk : k < ws.val.length), ws.val[k].val ≠ ssa_sym.sym.NONE → ws.val[k].loc ≠ .Flags →
      isFlagsLeaf (wArena ar)[ws.val[k].val.val]? = false)
    (mta : ∀ k (hk : k < ws.val.length) a wd, ws.val[k].loc = .Mem a wd →
      MachTree (wArena ar) a.val ∧ isFlagsLeaf (wArena ar)[a.val]? = false)
    (nfr : ∀ k (hk : k < ws.val.length), ws.val[k].loc = .Flags → ws.val[k].val ≠ ssa_sym.sym.NONE →
      ∀ kk, (wArena ar)[ws.val[k].val.val]? ≠ some (.Fresh kk))
    :
    CohAt Zn R' hv cm ma vn pin lits (ar', st') :=
  (cohAtP_write frameStable_true R R' h c.toP fa nnv sia (fun E ρ φ hc _ => eff E ρ φ hc) mtv cmp nfv mta nfr).toCohAt

set_option maxHeartbeats 2000000 in
/-- **`branch_facts` only adds facts**: the arena is unchanged, the state gains tag / size facts, and a field of a
term's object among its terms (`Grown`). -/
theorem branchFacts_shape {ar ar' : Arena} {st st' : MState} {c : U32} {taken : Bool}
    (h : certcheck_mach.branch_facts ar st c taken = ok (ar', st')) :
    ar' = ar ∧ ∃ t z tm crb, st' = { st with tags := t, sizes := z, terms := tm, ctx_rem_bounds := crb } ∧
      BeamcProofs.CertCheck.NameField.Grown ar st tm := by
  have fin : ∀ t z tm crb, BeamcProofs.CertCheck.NameField.Grown ar st tm →
      (ok (ar, { st with tags := t, sizes := z, terms := tm, ctx_rem_bounds := crb }) : Result (Arena × MState)) = ok (ar', st') →
      ar' = ar ∧ ∃ t z tm crb, st' = { st with tags := t, sizes := z, terms := tm, ctx_rem_bounds := crb } ∧
        BeamcProofs.CertCheck.NameField.Grown ar st tm := by
    intro t z tm crb g e
    have e := Result.ok_injective e
    simp only [Prod.mk.injEq] at e
    exact ⟨e.1.symm, t, z, tm, crb, e.2.symm, g⟩
  have triv : (ok (ar, st) : Result (Arena × MState)) = ok (ar', st') →
      ar' = ar ∧ ∃ t z tm crb, st' = { st with tags := t, sizes := z, terms := tm, ctx_rem_bounds := crb } ∧
        BeamcProofs.CertCheck.NameField.Grown ar st tm :=
    fun e => fin st.tags st.sizes st.terms st.ctx_rem_bounds (.inl rfl) e
  have ugeLoad : ∀ {a e : U32} {size_off : I64} {k : U64},
      (do
        let (b, off) ← certcheck_mach.base_off ar a
        if e = st.epoch then
          if off = size_off then
            let s := alloc.vec.Vec.deref st.ctx_slots
            let b1 ← certcheck_mach.contains s b
            if b1 then
              let b2 ← certcheck_mach.mem_unmodified_base_off ar st b size_off 8#u8
              if b2 then
                let v ← alloc.vec.Vec.push st.ctx_rem_bounds (b, st.epoch, k)
                ok (ar, { st with ctx_rem_bounds := v })
              else ok (ar, st)
            else ok (ar, st)
          else ok (ar, st)
        else ok (ar, st)) = ok (ar', st') →
      ar' = ar ∧ ∃ t z tm crb, st' = { st with tags := t, sizes := z, terms := tm, ctx_rem_bounds := crb } ∧
        BeamcProofs.CertCheck.NameField.Grown ar st tm := by
    intro a e size_off k hu
    obtain ⟨⟨b, off⟩, -, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
    split at hu
    · change (if off = size_off then _ else _) = ok (ar', st') at hu
      split at hu
      · obtain ⟨b1, -, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
        split at hu
        · obtain ⟨b2, -, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
          split at hu
          · obtain ⟨v, -, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
            exact fin st.tags st.sizes st.terms v (.inl rfl) hu
          · exact triv hu
        · exact triv hu
      · exact triv hu
    · exact triv hu
  unfold certcheck_mach.branch_facts at h
  obtain ⟨n, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases n
  case SetCC cc p q =>
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨eq, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨uge, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases eq
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases uge
      · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact triv h
      · simp only [↓reduceIte] at h
        obtain ⟨n1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases n1
        case Imm k =>
          dsimp only at h
          obtain ⟨flag, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨size_off, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          split at h
          · obtain ⟨n2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            cases n2
            case Load a e => exact ugeLoad h
            all_goals exact triv h
          · exact triv h
        all_goals exact triv h
    simp only [↓reduceIte] at h
    obtain ⟨n1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases n1
    case Imm k =>
      cases uge
      case true =>
        simp only [↓reduceIte] at h
        obtain ⟨flag, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨size_off, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨n2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases n2
          case Load a e => exact ugeLoad h
          all_goals exact triv h
        · exact triv h
      case false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨n2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases n2
      case And x y =>
        dsimp only at h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨⟨w, m⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases b1
        · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact triv h
        simp only [↓reduceIte] at h
        by_cases hk1 : k = abi.TAG_PRIMARY_BOXED
        · rw [if_pos hk1] at h
          obtain ⟨st1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨tm, rfl, g⟩ := BeamcProofs.CertCheck.NameField.nameField_grown h1
          obtain ⟨v, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          exact fin v st.sizes tm st.ctx_rem_bounds (g.imp id fun g => ⟨w, g⟩) h
        rw [if_neg hk1] at h
        by_cases hk2 : k = abi.TAG_PRIMARY_LIST
        · rw [if_pos hk2] at h
          obtain ⟨st1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨tm, rfl, g⟩ := BeamcProofs.CertCheck.NameField.nameField_grown h1
          obtain ⟨v, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          exact fin v st.sizes tm st.ctx_rem_bounds (g.imp id fun g => ⟨w, g⟩) h
        rw [if_neg hk2] at h
        exact triv h
      case Load a e =>
        dsimp only at h
        obtain ⟨⟨w, off⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if off = (-2)#i64 then _ else _) = ok (ar', st') at h
        rcases ite_eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
        · rcases ite_eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
          · obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            rcases ite_eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
            · try dsimp only at h
              obtain ⟨i1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              rcases ite_eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
              · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                rcases ite_eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
                · exact triv h
                obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                obtain ⟨v, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                exact fin st.tags v st.terms st.ctx_rem_bounds (.inl rfl) h
              · exact triv h
            · exact triv h
          · exact triv h
        · exact triv h
      all_goals exact triv h
    all_goals exact triv h
  all_goals exact triv h

/-- **A branch keeps `CohAtP P`**: the condition's substitution, then `branch_facts`, whose new tag /
size facts are true (**`BRANCH-FACTS`**, from the branch taken: given as the region facts of the
state after). They are asked where the walk is: at `P`, its pins, value map, slot memories, cover,
literals and view, since the tested value may be in no register or write any more, and `Coh` alone does not fix
it (EFF-ENV-FIXED (d)). -/
theorem cohAtP_branch {P : WEnv → Prop} (hP : FrameStable P) (R : Reads) {ar ar1 ar2 : Arena} {st st1 st2 : MState} {cond c : U32}
    {taken : Bool}
    (hs : certcheck_mach.subst ar st cond = ok (c, ar1, st1))
    (hb : certcheck_mach.branch_facts ar1 st1 c taken = ok (ar2, st2))
    (c0 : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar1) (nnv : NoNewVal (wArena ar) (wArena ar1))
    (facts : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → P E → Pinned pin ar1.nodes.val.length ρ → E.valNode = vn →
      E.memAt = ma → OpqFree E → BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → LitsTrue ρ lits →
      BeamcProofs.CertCheck.LiveWalk.LitsRL E.live ar1 lits → E.view.Le hv →
      BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st2)
    (mt : MachTree (wArena ar) cond.val) :
    CohAtP P Zn R hv cm ma vn pin lits (ar2, st2) := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, rc, hp⟩ := cohAtP_substR hP R hs c0 fa nnv
  have cv2 := BeamcProofs.CertCheck.LiveWalk.cov_branchFacts hb cv
    (BeamcProofs.CertCheck.LiveWalk.rl_of_subst rc mt (substS R hs).1.1.1.1)
  obtain ⟨rfl, t, z, tm, crb, rfl, g⟩ := branchFacts_shape hb
  refine ⟨ba, bm, ⟨rb.1, g.below rb.2.1, rb.2.2⟩, lb, E, ρ, φ, ?_, opq, cv2, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩
  exact ⟨hc.pv, hc.fv, ⟨hc.hm.regs, hc.hm.flags, hc.hm.mem, hc.hm.facts, hc.hm.view⟩, hc.noOvf, hc.small, hc.mem8,
    facts E ρ φ hc hp pn evn ema opq cv lt ll vw, hc.memSpCtx⟩

/-- **A branch keeps `CohAt`** (`cohAtP_branch` at `True`). -/
theorem cohAt_branch (R : Reads) {ar ar1 ar2 : Arena} {st st1 st2 : MState} {cond c : U32}
    {taken : Bool}
    (hs : certcheck_mach.subst ar st cond = ok (c, ar1, st1))
    (hb : certcheck_mach.branch_facts ar1 st1 c taken = ok (ar2, st2))
    (c0 : CohAt Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar1) (nnv : NoNewVal (wArena ar) (wArena ar1))
    (facts : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ →
      BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st2)
    (mt : MachTree (wArena ar) cond.val) :
    CohAt Zn R hv cm ma vn pin lits (ar2, st2) :=
  (cohAtP_branch frameStable_true R hs hb c0.toP fa nnv (fun E ρ φ hc _ _ _ _ _ _ _ _ _ => facts E ρ φ hc) mt).toCohAt

/-! ### Chains of substitutions -/

/-- A move of the walk that keeps `CohAt` once its end arena has its facts. -/
def Chain (R : Reads) (lits : certcheck_word.Lits) (a b : Arena × MState) : Prop :=
  Step a b ∧ (Facts b.1 → NoNewVal (wArena a.1) (wArena b.1) → ∀ {Zn hv cm ma vn pin},
    CohAt Zn R hv cm ma vn pin lits a → CohAt Zn R hv cm ma vn pin lits b) ∧
  (Facts b.1 → NoNewVal (wArena a.1) (wArena b.1) → ∀ {P : WEnv → Prop}, FrameStable P →
    ∀ {Zn hv cm ma vn pin}, CohAtP P Zn R hv cm ma vn pin lits a → CohAtP P Zn R hv cm ma vn pin lits b)

theorem chain_refl (R : Reads) (a : Arena × MState) : Chain R lits a a :=
  ⟨step_refl a, fun _ _ {_ _ _ _ _ _} c => c, fun _ _ {_} _ {_ _ _ _ _ _} c => c⟩

theorem chain_trans {R : Reads} {a b c : Arena × MState} (h1 : Chain R lits a b) (h2 : Chain R lits b c) :
    Chain R lits a c :=
  ⟨step_trans _ _ _ h1.1 h2.1, fun fc nc {_ _ _ _ _ _} ca =>
    have nv := nc.split (wArena_prefix h1.1.1.1) (wArena_prefix h2.1.1.1)
    h2.2.1 fc nv.2 (h1.2.1 (facts_back h2.1 fc) nv.1 ca), fun fc nc {_} hP {_ _ _ _ _ _} ca =>
    have nv := nc.split (wArena_prefix h1.1.1.1) (wArena_prefix h2.1.1.1)
    h2.2.2 fc nv.2 hP (h1.2.2 (facts_back h2.1 fc) nv.1 hP ca)⟩

theorem chain_subst (R : Reads) {ar ar' : Arena} {st st' : MState} {n r : U32}
    (h : certcheck_mach.subst ar st n = ok (r, ar', st')) : Chain R lits (ar, st) (ar', st') :=
  ⟨(substS R h).1.1, fun fa nnv {_ _ _ _ _ _} c => cohAt_subst R h c fa nnv,
    fun fa nnv {_} hP {_ _ _ _ _ _} c => cohAtP_subst hP R h c fa nnv⟩

theorem chain_resolveAll (R : Reads) {ar : Arena} {st : MState} {xs : Slice U32}
    {out : alloc.vec.Vec U32} {ar' : Arena} {st' : MState}
    (h : certcheck_mach.resolve_all ar st xs = ok (out, ar', st')) :
    Chain R lits (ar, st) (ar', st') := by
  unfold certcheck_mach.resolve_all certcheck_mach.resolve_all_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × MState × alloc.vec.Vec U32 × Usize) =>
      certcheck_mach.resolve_all_loop.body xs x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => Chain R lits (ar, st) (x.1, x.2.1))
    (fun y => Chain R lits (ar, st) (y.2.1, y.2.2)) ?_ ?_ _ _ (chain_refl R _) h
  · rintro ⟨ar1, st1, out1, i⟩ ⟨ar2, st2, out2, i2⟩ c1 step
    unfold certcheck_mach.resolve_all_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨y, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, ar3, st3⟩, hs, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨o, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨j, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -⟩ := e
      exact chain_trans c1 (chain_subst R hs)
    · exact absurd (Result.ok_injective step) (by simp)
  · rintro ⟨ar1, st1, out1, i⟩ ⟨o, ar2, st2⟩ c1 step
    unfold certcheck_mach.resolve_all_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨y, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, ar3, st3⟩, hs, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨o', -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨j, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      exact absurd (Result.ok_injective step) (by simp)
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      exact c1

theorem chain_of_eq {R : Reads} {a : Arena × MState} {ar' : Arena} {st' : MState} {α : Type}
    {x y : α} (h : (ok (x, a.1, a.2) : Result (α × Arena × MState)) = ok (y, ar', st')) :
    Chain R lits a (ar', st') := by
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl, rfl⟩ := e
  exact chain_refl R _

set_option maxHeartbeats 2000000 in
/-- **`resolve_end` is a chain of substitutions** (an end's operands). -/
theorem chain_resolveEnd (R : Reads) {ar ar' : Arena} {st st' : MState}
    {e : opt_verify.seg.SegEnd} {o : Option opt_verify.seg.SegEnd}
    (h : certcheck_mach.resolve_end ar st e = ok (o, ar', st')) : Chain R lits (ar, st) (ar', st') := by
  unfold certcheck_mach.resolve_end at h
  cases e
  case Edge blk args =>
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c1 := chain_resolveAll (lits := lits) R hr
    split at h
    · exact chain_trans c1 (chain_of_eq h)
    · obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h <;> exact chain_trans c1 (chain_of_eq h)
  case Return vals =>
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c1 := chain_resolveAll (lits := lits) R hr
    split at h <;> exact chain_trans c1 (chain_of_eq h)
  case TailCall callee imm args =>
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c1 := chain_resolveAll (lits := lits) R hr
    obtain ⟨⟨ar2, st2, cl⟩, hm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c2 : Chain R lits (ar1, st1) (ar2, st2) := by
      split at hm
      · obtain ⟨_, -, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
        have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        exact chain_refl R _
      · obtain ⟨_, -, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
        have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        exact chain_refl R _
      · obtain ⟨⟨x, ar3, st3⟩, hs, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
        have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        exact chain_subst R hs
    have c12 := chain_trans c1 c2
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · exact chain_trans c12 (chain_of_eq h)
    split at h
    · exact chain_trans c12 (chain_of_eq h)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    exact chain_trans c12 (chain_of_eq h)
  case Raise cls reason =>
    obtain ⟨⟨c, ar1, st1⟩, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨r, ar2, st2⟩, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c12 := chain_trans (lits := lits) (chain_subst R h1) (chain_subst R h2)
    split at h
    · exact chain_trans c12 (chain_of_eq h)
    change (if r = ssa_sym.sym.NONE then _ else _) = ok (o, ar', st') at h
    split at h <;> exact chain_trans c12 (chain_of_eq h)
  case Unreachable => exact chain_of_eq h

/-- The arena only grows (a prefix, overflow kept). -/
def Grow (a b : Arena × MState) : Prop :=
  a.1.nodes.val <+: b.1.nodes.val ∧ (a.1.overflow = true → b.1.overflow = true)

theorem grow_of_step {a b : Arena × MState} (s : Step a b) : Grow a b := ⟨s.1.1, s.1.2⟩

theorem grow_trans {a b c : Arena × MState} (h1 : Grow a b) (h2 : Grow b c) : Grow a c :=
  ⟨h1.1.trans h2.1, fun h => h2.2 (h1.2 h)⟩

theorem facts_back' {a b : Arena × MState} (g : Grow a b) (h : Facts b.1) : Facts a.1 := by
  obtain ⟨wf, fu, no, sm, vk⟩ := h
  have pre := wArena_prefix g.1
  refine ⟨fun i n hi => wf i n (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hi),
    fun i j k hi hj => fu i j k (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hi)
      (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hj), ?_, le_trans g.1.length_le sm,
    vk.of_prefix g.1⟩
  cases ho : a.1.overflow
  · rfl
  · have := g.2 ho; rw [no] at this; cases this

/-- The segment-side well-formedness `segStep` reads of a step's writes (`check_segment`): a
written value is a machine tree, or a register's term comparison (`term_cmp_write_ok`,
BIFCMP-TERMCMP-WRITE). Weaker than the Rust check, which admits a comparison only in a `Float` or
`B_BIFCMP` step without a failure condition: that is a fact of the step, not of its writes. -/
def SegWF (A : WArena) (ws : Slice SegWrite) : Prop :=
  (∀ k (hk : k < ws.val.length), ws.val[k].val ≠ ssa_sym.sym.NONE → MachTree A ws.val[k].val.val ∨
    (∃ r, ws.val[k].loc = .Reg r) ∧ TermCmpNode A ws.val[k].val.val) ∧
  (∀ k (hk : k < ws.val.length), ws.val[k].val ≠ ssa_sym.sym.NONE → ws.val[k].loc ≠ .Flags →
    isFlagsLeaf A[ws.val[k].val.val]? = false) ∧
  (∀ k (hk : k < ws.val.length) a wd, ws.val[k].loc = .Mem a wd →
    MachTree A a.val ∧ isFlagsLeaf A[a.val]? = false) ∧
  (∀ k (hk : k < ws.val.length), ws.val[k].loc = .Flags → ws.val[k].val ≠ ssa_sym.sym.NONE →
    ∀ kk, A[ws.val[k].val.val]? ≠ some (.Fresh kk))

/-- `SegWF` holds in a longer arena (its nodes are in the arena). -/
theorem SegWF.mono {A A' : WArena} {ws : Slice SegWrite} (pre : A <+: A') (h : SegWF A ws) :
    SegWF A' ws := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have lt : ∀ {x : Nat}, MachTree A x → A'[x]? = A[x]? := fun mt => by
    obtain ⟨w, hw, -⟩ := BeamcProofs.CertCheck.Rebuild.machTree_inv mt
    rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hw, hw]
  have lt1 : ∀ k (hk : k < ws.val.length), ws.val[k].val ≠ ssa_sym.sym.NONE →
      A'[ws.val[k].val.val]? = A[ws.val[k].val.val]? := fun k hk hn => by
    rcases h1 k hk hn with mt | ⟨-, c, a, b, x, hc, -⟩
    · exact lt mt
    · rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hc, hc]
  refine ⟨fun k hk hn => (h1 k hk hn).imp (MachTree.mono pre) (And.imp_right (TermCmpNode.mono pre)),
    fun k hk hn hl => ?_,
    fun k hk a wd hl => ⟨MachTree.mono pre (h3 k hk a wd hl).1, ?_⟩, fun k hk hl hn kk => ?_⟩
  · rw [lt1 k hk hn]; exact h2 k hk hn hl
  · rw [lt (h3 k hk a wd hl).1]; exact (h3 k hk a wd hl).2
  · rw [lt1 k hk hn]; exact h4 k hk hl hn kk

/-- A comparison written in a longer arena is one in the shorter arena. -/
theorem SegWF.cmpWrites_back {A A' : WArena} {ws : Slice SegWrite} (pre : A <+: A')
    (h : SegWF A ws) (c : CmpWrites A' ws.val) : CmpWrites A ws.val := by
  obtain ⟨k, hk, hn, tc⟩ := c
  rcases h.1 k hk hn with mt | ⟨-, tc'⟩
  · exact absurd (MachTree.mono pre mt) tc.not_tree
  · exact ⟨k, hk, hn, tc'⟩

/-- A write step's `apply_writes`, accepted, from a `CohAtP P` state. -/
theorem cohAtP_write' {P : WEnv → Prop} (hP : FrameStable P) (R R' : Reads) {ar ar' : Arena} {st st' : MState} {ws : Slice SegWrite}
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st')) (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st))
    (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar')) (sia : InArena (ar', st'))
    (eff : ∀ {Zn} E ρ φ, Coh Zn R ar st E ρ φ → P E → StepEffect (wArena ar) E R R' ws.val)
    (swf : SegWF (wArena ar) ws) (cmp : CmpWrites (wArena ar) ws.val → CmpAt cm R st) :
    CohAtP P Zn R' hv cm ma vn pin lits (ar', st') := by
  obtain ⟨m1, m2, m3, m4⟩ := swf
  exact cohAtP_write hP R R' h c fa nnv sia eff m1 cmp m2 m3 m4

/-- A write step's `apply_writes`, accepted, from a `CohAt` state. -/
theorem cohAt_write' (R R' : Reads) {ar ar' : Arena} {st st' : MState} {ws : Slice SegWrite}
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st')) (c : CohAt Zn R hv cm ma vn pin lits (ar, st))
    (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar')) (sia : InArena (ar', st'))
    (eff : ∀ {Zn} E ρ φ, Coh Zn R ar st E ρ φ → StepEffect (wArena ar) E R R' ws.val)
    (swf : SegWF (wArena ar) ws) (cmp : CmpWrites (wArena ar) ws.val → CmpAt cm R st) :
    CohAt Zn R' hv cm ma vn pin lits (ar', st') :=
  (cohAtP_write' frameStable_true R R' h c.toP fa nnv sia (fun E ρ φ hc _ => eff E ρ φ hc) swf cmp).toCohAt

set_option maxHeartbeats 3000000 in
/-- **One iteration of the target walk keeps `CohAtP P`** (`cohAt_step` at `True`) (LV's `Obligations.step`). The step at the
cursor is `stp`; a write step's (`Stutter`, `Join`, `Float`) machine effect is `eff`; a branch, a taken failure,
a barrier's or an end's operands keep the reads (`keep`, `failR`); a `B_BIFCMP`
boundary, whose call writes registers, is `bifcmp`; a collection, which moves the
registers and the memory, is `gc` alone (`Collect.cohCollect`); an accepted path has no `Bad` event. -/
theorem cohAtP_step {P : WEnv → Prop} (hP : FrameStable P) (R R' : Reads) (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar') (sia : InArena (ar', st'))
    (nnv : NoNewVal (wArena ar) (wArena ar'))
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (eff : (stp.kind = .Stutter ∨ stp.kind = .Join ∨ stp.kind = .Float) →
      ∀ {Zn} A S, ((A, S) = (ar, st) ∨ ∃ cond c, certcheck_mach.subst ar st cond = ok (c, A, S)) →
      ∀ E ρ φ, Coh Zn R A S E ρ φ → P E →
      StepEffect (wArena A) E R R' (alloc.vec.Vec.deref stp.writes).val)
    (swf : SegWF (wArena ar) (alloc.vec.Vec.deref stp.writes))
    (cmp : CmpWrites (wArena ar) (alloc.vec.Vec.deref stp.writes).val → CmpAt cm R st)
    (keep : (stp.kind ≠ .Stutter ∧ stp.kind ≠ .Join ∧ stp.kind ≠ .Float ∧
      (∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) ∧
      ∀ imm args ro, stp.kind ≠ .Barrier mach_verify.segprod.B_BIFCMP imm args ro) → R' = R)
    (failR : ∀ p, ev' = certcheck_mach.Ev.Fails cur.step p true → R' = R)
    (branch : ∀ cond th el, stp.kind = .Branch cond th el → ∀ c ar1 st1,
      certcheck_mach.subst ar st cond = ok (c, ar1, st1) →
      ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → P E → Pinned pin ar1.nodes.val.length ρ → E.valNode = vn →
        E.memAt = ma → OpqFree E → BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → LitsTrue ρ lits →
        BeamcProofs.CertCheck.LiveWalk.LitsRL E.live ar1 lits → E.view.Le hv →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st')
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    {pin' : Nat → Option (BitVec 64)}
    (gc : ∀ k ro ke rm, stp.kind = .Gc k ro ke rm → CohAtP P Zn' R' hv' cm ma vn pin' lits (ar', st'))
    (bifcmp : ∀ imm args ro, stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro →
      CohAtP P Zn R' hv cm ma vn pin lits (ar', st'))
    (zn : (∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) → Zn' = Zn)
    (vle : (∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) → hv.Le hv')
    (pins : (∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) → ∀ x w, pin' x = some w →
      pin x = some w ∨ Forced Zn' R' (ar', st') x w)
    (bmt : ∀ cond th el, stp.kind = .Branch cond th el → MachTree (wArena ar) cond.val) :
    CohAtP P Zn' R' hv' cm ma vn pin' lits (ar', st') := by
  by_cases hgc : ∃ k ro ke rm, stp.kind = .Gc k ro ke rm
  · obtain ⟨k, ro, ke, rm, hk⟩ := hgc
    exact gc k ro ke rm hk
  have ngc : ∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm := fun k ro ke rm e => hgc ⟨k, ro, ke, rm, e⟩
  refine CohAtP.repin (pin := pin) ?_ (pins ngc)
  obtain rfl := zn ngc
  refine CohAtP.viewMono (vle ngc) ?_
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  obtain ⟨stp', hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est] at h
  have keepR := keep
  split at h
  case h_1 hk =>
    -- Float
    split at h
    · split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, hev, -⟩ := e
        rw [failR p (by rw [← hev]; simp [h81])]
        exact (chain_subst R hs).2.2 fa nnv hP c
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · try simp only [h81, ↓reduceIte] at h
          have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, hev, -⟩ := e
          obtain rfl : b = true := by assumption
          have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (ar2, st2)) (applyWrites_grows R hw) fa
          have nv := nnv.split (wArena_prefix (substS R hs).1.1.1.1)
            (wArena_prefix (applyWrites_grows R hw).1)
          have c1 := (chain_subst R hs).2.2 fa1 nv.1 hP c
          exact cohAtP_write' hP R R' hw c1 fa nv.2 sia (fun E ρ φ hc hp => eff (.inr (.inr hk)) ar1 st1 (.inr ⟨_, _, hs⟩) E ρ φ hc hp)
            (SegWF.mono (wArena_prefix (substS R hs).1.1.1.1) swf)
            (fun hw => CmpAt.step (a := (ar, st)) (b := (ar1, st1)) (substS R hs).1.1
              (cmp (swf.cmpWrites_back (wArena_prefix (substS R hs).1.1.1.1) hw)))
        · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, hev, -⟩ := e
        obtain rfl : b = true := by assumption
        exact cohAtP_write' hP R R' hw c fa nnv sia (fun E ρ φ hc hp => eff (.inr (.inr hk)) ar st (.inl rfl) E ρ φ hc hp) swf cmp
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_2 hk =>
    -- Stutter
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, hev, -⟩ := e
      obtain rfl : b = true := by assumption
      exact cohAtP_write' hP R R' hw c fa nnv sia (fun E ρ φ hc hp => eff (.inl hk) ar st (.inl rfl) E ρ φ hc hp) swf cmp
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_3 op imm args hk =>
    -- Barrier
    -- BIFCMP-ROW-TRUSTED (a): the boundary is read from the runtime row (`BarrierRow`)
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · -- `B_BIFCMP`: a target-only epoch boundary (BIFCMP-FLOAT-NOT-BARRIER), the premise `bifcmp`
      rename_i hop
      subst hop
      exact bifcmp _ _ _ hk
    rename_i hop
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    -- BITMAP-PROVENANCE: an argument holding a bitmap base is refused
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -, hev, -⟩ := e
    rw [keep ⟨by rw [hk]; simp, by rw [hk]; simp, by rw [hk]; simp, ngc,
      fun _ _ _ e => by rw [hk] at e; injection e with e1; exact hop e1⟩]
    exact (chain_resolveAll R hr).2.2 fa nnv hP c
  case h_4 k ro ke rm hk =>
    -- Gc (handled before the view moved)
    exact (hgc ⟨k, ro, ke, rm, by first | exact hk | simpa using hk⟩).elim
  case h_5 cond th el hk =>
    -- Branch
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨⟨ar2, st2⟩, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rw [keep ⟨by rw [hk]; simp, by rw [hk]; simp, by rw [hk]; simp, ngc, fun _ _ _ => by rw [hk]; simp⟩]
    have fin : ar' = ar2 ∧ st' = st2 := by
      by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact ⟨e.1.symm, e.2.1.symm⟩
    obtain ⟨rfl, rfl⟩ := fin
    obtain ⟨e21, -⟩ := branchFacts_shape hb
    exact cohAtP_branch hP R hs hb c (by rw [← e21]; exact fa) (by rw [← e21]; exact nnv) (branch cond th el hk cc ar1 st1 hs)
      (bmt cond th el hk)
  case h_6 hk =>
    -- Join
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, hev, -⟩ := e
      obtain rfl : b = true := by assumption
      exact cohAtP_write' hP R R' hw c fa nnv sia (fun E ρ φ hc hp => eff (.inr (.inl hk)) ar st (.inl rfl) E ρ φ hc hp) swf cmp
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_7 hk =>
    -- End
    obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨⟨o1, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (match o1 with | none => _ | some r => _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    -- BITMAP-PROVENANCE: an end value or a register holding a bitmap base is refused
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -, hev, -⟩ := e
    rw [keep ⟨by rw [hk]; simp, by rw [hk]; simp, by rw [hk]; simp, ngc, fun _ _ _ => by rw [hk]; simp⟩]
    exact (chain_resolveEnd R hr).2.2 fa nnv hP c

/-- **One iteration of the target walk keeps `CohAt`** (`cohAtP_step` at `True`). -/
theorem cohAt_step (R R' : Reads) (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (c : CohAt Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar') (sia : InArena (ar', st'))
    (nnv : NoNewVal (wArena ar) (wArena ar'))
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (eff : (stp.kind = .Stutter ∨ stp.kind = .Join ∨ stp.kind = .Float) →
      ∀ {Zn} A S, ((A, S) = (ar, st) ∨ ∃ cond c, certcheck_mach.subst ar st cond = ok (c, A, S)) →
      ∀ E ρ φ, Coh Zn R A S E ρ φ →
      StepEffect (wArena A) E R R' (alloc.vec.Vec.deref stp.writes).val)
    (swf : SegWF (wArena ar) (alloc.vec.Vec.deref stp.writes))
    (cmp : CmpWrites (wArena ar) (alloc.vec.Vec.deref stp.writes).val → CmpAt cm R st)
    (keep : (stp.kind ≠ .Stutter ∧ stp.kind ≠ .Join ∧ stp.kind ≠ .Float ∧
      (∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) ∧
      ∀ imm args ro, stp.kind ≠ .Barrier mach_verify.segprod.B_BIFCMP imm args ro) → R' = R)
    (failR : ∀ p, ev' = certcheck_mach.Ev.Fails cur.step p true → R' = R)
    (branch : ∀ cond th el, stp.kind = .Branch cond th el → ∀ c ar1 st1,
      certcheck_mach.subst ar st cond = ok (c, ar1, st1) →
      ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st')
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    {pin' : Nat → Option (BitVec 64)}
    (gc : ∀ k ro ke rm, stp.kind = .Gc k ro ke rm → CohAt Zn' R' hv' cm ma vn pin' lits (ar', st'))
    (bifcmp : ∀ imm args ro, stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro →
      CohAt Zn R' hv cm ma vn pin lits (ar', st'))
    (zn : (∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) → Zn' = Zn)
    (vle : (∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) → hv.Le hv')
    (pins : (∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) → ∀ x w, pin' x = some w →
      pin x = some w ∨ Forced Zn' R' (ar', st') x w)
    (bmt : ∀ cond th el, stp.kind = .Branch cond th el → MachTree (wArena ar) cond.val) :
    CohAt Zn' R' hv' cm ma vn pin' lits (ar', st') :=
  (cohAtP_step frameStable_true R R' s choices stp h hstp c.toP fa sia nnv nobad
    (fun hk {_} A S h E ρ φ hc _ => eff hk A S h E ρ φ hc) swf cmp keep failR
    (fun cond th el hk c' ar1 st1 hs E ρ φ hc _ _ _ _ _ _ _ _ _ => branch cond th el hk c' ar1 st1 hs E ρ φ hc)
    (fun k ro ke rm hk => (gc k ro ke rm hk).toP)
    (fun imm args ro hk => (bifcmp imm args ro hk).toP) zn vle pins bmt).toCohAt

set_option maxHeartbeats 3000000 in
/-- **One iteration of the target walk only grows the arena** (prefix, overflow kept). The step at the
cursor is `stp`; a write step's machine effect is `eff`; a step without writes (a branch, a taken
failure, a barrier's or an end's operands) keeps the reads; a collection is `gc`
(`Collect.cohCollect`); an accepted path has no `Bad` event. -/
theorem iter_grows (R : Reads) (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp) (ba : Below (ar, st))
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (gcG : ∀ k ro ke rm, stp.kind = .Gc k ro ke rm → Grow (ar, st) (ar', st')) :
    Grow (ar, st) (ar', st') := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  obtain ⟨stp', hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est] at h
  split at h
  case h_1 hk =>
    -- Float
    split at h
    · split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, hev, -⟩ := e
        exact grow_of_step (substS R hs).1.1
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · try simp only [h81, ↓reduceIte] at h
          have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, hev, -⟩ := e
          obtain rfl : b = true := by assumption
          exact grow_trans (grow_of_step (substS R hs).1.1) (applyWrites_grows R hw)
        · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, hev, -⟩ := e
        obtain rfl : b = true := by assumption
        exact applyWrites_grows R hw
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_2 hk =>
    -- Stutter
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, hev, -⟩ := e
      obtain rfl : b = true := by assumption
      exact applyWrites_grows R hw
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_3 op imm args hk =>
    -- Barrier
    -- BIFCMP-ROW-TRUSTED (a): the boundary is read from the runtime row (`BarrierRow`)
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · -- `B_BIFCMP`: BITMAP-PROVENANCE on its arguments (`resolve_all`: the arena grows), the
      -- writes (the arena grows), then `new_epoch` (no arena change)
      obtain ⟨⟨a, ar0, st0⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨hb, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      -- CMP-OPERANDS: both operands are terms
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      swap
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · obtain ⟨carry, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, hev, -⟩ := e
        have g0 := grow_of_step (chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1
        have g1 := applyWrites_grows R hw
        exact ⟨g0.1.trans g1.1, fun h => g1.2 (g0.2 h)⟩
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    -- BITMAP-PROVENANCE: an argument holding a bitmap base is refused
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -, hev, -⟩ := e
    exact grow_of_step (chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1
  case h_4 k ro ke rm hk =>
    -- Gc
    exact gcG k ro ke rm hk
  case h_5 cond th el hk =>
    -- Branch
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨⟨ar2, st2⟩, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have fin : ar' = ar2 ∧ st' = st2 := by
      by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact ⟨e.1.symm, e.2.1.symm⟩
    obtain ⟨rfl, rfl⟩ := fin
    obtain ⟨e21, -⟩ := branchFacts_shape hb
    rw [e21]; exact (grow_of_step (substS R hs).1.1 : Grow (ar, st) (ar1, st1))
  case h_6 hk =>
    -- Join
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, hev, -⟩ := e
      obtain rfl : b = true := by assumption
      exact applyWrites_grows R hw
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_7 hk =>
    -- End
    obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨⟨o1, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (match o1 with | none => _ | some r => _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    -- BITMAP-PROVENANCE: an end value or a register holding a bitmap base is refused
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -, hev, -⟩ := e
    exact grow_of_step (chain_resolveEnd (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1

end BeamcProofs.CertCheck.Walk

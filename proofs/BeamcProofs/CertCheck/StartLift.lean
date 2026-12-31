import BeamcProofs.CertCheck.MemAtProphecy
import BeamcProofs.CertCheck.PendPin
import BeamcProofs.CertCheck.CutContract

/-!
# The path start's `CohAtW` from the contract's `CohAtE` (`CUT-P-START`'s `lift`; P1)

At a cut's start the contract gives a coherent valuation of the preamble's state (`CohAtE`). The
walk starts from more: the run's prophecies `cm` / `ma` in the environment, `CmpInv`, and every
pending paired result pinned to the word its call returns (`PendPinned`). `cohAtP_start` gives it by
evaluating the whole arena afresh, as a collection does with nothing moved
(`WalkGc.cohAtP_collect_pin`): the leaves keep their words, but a pending result, a `Val` leaf no
state node and no literal reaches (`PendFree`), takes its prophecy word. The contract's valuation
says nothing of that word, and need not: the pending results are dropped from the live nodes.

What the nodes of the preamble's state are is `StartShape` (START-NODES' node part): each is a value
node, a `Fresh`, an entry word `Csr`, or a closed machine expression (`Stable`), at epoch 0, with no
flags, no allocation room, and every memory entry a fact of the entry memory.
-/

namespace BeamcProofs.CertCheck.StartLift

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.LiveWalk
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.LiveStep
open BeamcProofs.CertCheck.MemAtProphecy (startEnvP envAgree_startEnvP)
open BeamcProofs.CertCheck.PendPin (Pend PendPinned PendFree pwAt)
open BeamcProofs.Sim (Memory)

/-- **A node the preamble's state names**: a value node, a `Fresh`, an entry word, or a closed
machine expression (no value node but a constant's, no read leaf, no load). -/
def StartNode (A : WArena) (x : Nat) : Prop :=
  (∃ w, A[x]? = some w ∧ (isValueNode w = true ∨ (∃ k, w = .Fresh k) ∨ ∃ k, w = .Csr k)) ∨
    Stable A 0 (fun _ => false) x

/-- The nodes `x` reaches read nothing of the machine: no read leaf, no load. -/
def ReadFree (A : WArena) (x : Nat) : Prop :=
  ∀ y, Reaches A x y → ∃ w, A[y]? = some w ∧ isReadLeaf w = false ∧ epOK 0 w = true

/-- **The preamble's state and literals** (`START-NODES`' node part). -/
structure StartShape (ar : Arena) (st : MState) (lits : certcheck_word.Lits) : Prop where
  flags : st.flags = ssa_sym.sym.NONE
  epoch : st.epoch.val = 0
  /-- Every memory entry is a fact of the epoch's entry memory (`mem_facts := len mem`). -/
  facts : st.mem_facts.val = st.mem.val.length
  /-- No allocation area yet. -/
  room : ¬ st.room > 0#i64
  ctx_slots : st.ctx_slots.val = []
  named : ∀ x, StateNodeF st x → StartNode (wArena ar) x
  lits : ∀ p ∈ lits.v.val, ReadFree (wArena ar) p.1.val

/-- A leaf or a value node reaches only itself. -/
theorem reaches_self {A : WArena} {x y : Nat} {w : WNode} (hw : A[x]? = some w)
    (h : isValueNode w = true ∨ BeamcProofs.CertCheck.EvalStable.kidsW w = [])
    (r : Reaches A x y) : y = x := by
  rcases Relation.ReflTransGen.cases_head r with e | ⟨c, ⟨w', hw', nv, k, hk, -⟩, -⟩
  · exact e.symm
  · rw [hw] at hw'; cases hw'
    rcases h with h | h
    · rw [nv] at h; cases h
    · rw [h] at hk; cases hk

/-- A node of the start's state reads nothing of the machine. -/
theorem StartNode.readFree {A : WArena} {x : Nat} (h : StartNode A x) : ReadFree A x := by
  intro y hy
  rcases h with ⟨w, hw, hk⟩ | h
  · have hself : isValueNode w = true ∨ BeamcProofs.CertCheck.EvalStable.kidsW w = [] := by
      rcases hk with hv | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact .inl hv
      · exact .inr rfl
      · exact .inr rfl
    obtain rfl := reaches_self hw hself hy
    refine ⟨w, hw, ?_⟩
    rcases hk with hv | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · cases w <;> simp_all [isValueNode, isReadLeaf, epOK]
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · obtain ⟨w, hw, -, nl, he, -⟩ := h y hy
    exact ⟨w, hw, nl, he⟩

/-- An unboxed constant is a value node. -/
theorem unbVal_value {w : WNode} (h : unbVal (fun _ => false) w = true) : isValueNode w = true := by
  cases w <;> first | rfl | (simp [unbVal] at h)

open Classical in
/-- The start's leaf words: a pending result takes its prophecy word, every other keeps its own. -/
noncomputable def startFv (ps : certcheck_mach.path_check.P) (pw : Nat → Option (BitVec 64))
    (ρ : Nat → BitVec 64) (y : Nat) : BitVec 64 :=
  if Pend ps y then (pw y).getD (ρ y) else ρ y

open Classical in
set_option maxHeartbeats 1000000 in
/-- **The path start's `CohAtP` with the run's prophecies and the pending results' pins**, from the
contract's `CohAtE`: `pendVal` (a pending result is a `Val` leaf, `PendFreeStart.resVal_start`),
`pf` (`pendFree_start`), `pwAll` (the call's returned word is prophesied for every pending result's value)
and `hma` (epoch 0 opens in the prophecy with the machine's memory and the view at the start). -/
theorem cohAtP_start {P : WEnv → Prop} (hP : FrameStable P)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {hv : BeamcProofs.Sim.HeapView}
    {ar : Arena} {st : MState} {lits : certcheck_word.Lits} {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} (cm : Nat → Nat → Option Memory) (ma : BeamcProofs.SsaSym.W.Openings)
    (ps : certcheck_mach.path_check.P) (pw : Nat → Option (BitVec 64))
    (hc : BeamcProofs.CertCheck.CutWalk.CohAtE Zn R lits (ar, st) E ρ φ) (fa : Facts ar)
    (sh : StartShape ar st lits) (pf : PendFree ps lits (ar, st))
    (pendVal : ∀ y, Pend ps y →
      (∃ k, ar.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val k)) ∨
        ∃ j, ar.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh j))
    (pwAll : ∀ y (k : U32), Pend ps y → ar.nodes.val[y]? = some (.Val k) → ∃ w, pw k.val = some w)
    (hma : ma.Opens 0 R.mem E.view) (opf : BeamcProofs.CertCheck.TermCmpCoh.TermCmpOpqFree E)
    (vw : E.view.Le hv)
    (hp : P { startEnvP E cm ma with live := fun i => E.live i ∧ ¬ Pend ps i }) :
    ∃ npin, CohAtP P Zn R hv cm ma E.valNode npin lits (ar, st) ∧ PendPinned pw ar ps npin := by
  obtain ⟨ba, bm, rb, lb, hco, opq, cv, lt, ll⟩ := hc
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  have refl : BeamcProofs.CertCheck.AddSound.Grows ar ar := ⟨List.prefix_refl _, id⟩
  -- a pending result is a `Val` or `Fresh` leaf node
  have pendW : ∀ y, Pend ps y → (∃ k, (wArena ar)[y]? = some (.Val k)) ∨ ∃ j, (wArena ar)[y]? = some (.Fresh j) :=
    fun y hy => by
      rcases pendVal y hy with ⟨k, hk⟩ | ⟨j, hj⟩
      · exact .inl ⟨k, BeamcProofs.CertCheck.SegStep.wArena_plain hk (by simp [decodeLeaf])⟩
      · exact .inr ⟨j, BeamcProofs.CertCheck.SegStep.wArena_plain hj (by simp [decodeLeaf])⟩
  have fvN : ∀ y, ¬ Pend ps y → startFv ps (pwAt ar pw) ρ y = ρ y := fun y hy => if_neg hy
  have hfv : ∀ i w, (wArena ar)[i]? = some w → isValueNode w = false → startFv ps (pwAt ar pw) ρ i = ρ i := by
    intro i w hw hv0
    by_cases hy : Pend ps i
    · rcases pendW i hy with ⟨k, hk⟩ | ⟨j, hj⟩
      · rw [hk] at hw; cases hw; simp [isValueNode] at hv0
      · rcases pendVal i hy with ⟨k, hk⟩ | ⟨j', hj'⟩
        · have := BeamcProofs.CertCheck.SegStep.wArena_plain hk (by simp [decodeLeaf])
          rw [hj] at this; cases this
        · simp [startFv, hy, pwAt, hj']
    · exact fvN i hy
  have np : ∀ x y w, RL (fun i => ¬ Pend ps i) ar x → Reaches (wArena ar) x y →
      (wArena ar)[y]? = some w → isValueNode w = true → ¬ Pend ps y := fun x y w h hy hw hv1 =>
    h ar refl no sm wf y hy (by rw [hw]; simpa using hv1)
  have lv : ∀ x y w, RL E.live ar x → Reaches (wArena ar) x y →
      (wArena ar)[y]? = some w → isValueNode w = true → E.live y := fun x y w h hy hw hv1 =>
    h ar refl no sm wf y hy (by rw [hw]; simpa using hv1)
  -- a node that reads nothing and reaches no pending result keeps its word
  have sfv : ∀ x, ReadFree (wArena ar) x → RL (fun i => ¬ Pend ps i) ar x →
      StableFv (wArena ar) 0 (startFv ps (pwAt ar pw) ρ) ρ x := fun x rf h y hy => by
    obtain ⟨w, hw, nl, he⟩ := rf y hy
    exact ⟨w, hw, nl, fun hv1 => fvN y (np x y w h hy hw hv1), he⟩
  have ag := envAgree_startEnvP (wArena ar) 0 E cm ma (fun e he => absurd he (Nat.not_lt_zero _))
  have ev : ∀ x, StableFv (wArena ar) 0 (startFv ps (pwAt ar pw) ρ) ρ x →
      collectVal (wArena ar) (startEnvP E cm ma) ρ φ (startFv ps (pwAt ar pw) ρ) x = ρ x := fun x h =>
    stableFv_eval (List.prefix_refl _) wf hco.pv hco.fv ag hfv (fun _ => rfl) x h (fun _ _ _ _ => rfl)
  have evN : ∀ x, StateNodeF st x →
      collectVal (wArena ar) (startEnvP E cm ma) ρ φ (startFv ps (pwAt ar pw) ρ) x = ρ x := fun x hx =>
    ev x (sfv x (sh.named x hx).readFree (pf.1 x hx))
  -- the machine's memory is the epoch's entry memory: every start entry is a fact of it
  obtain ⟨M, hM, hRM⟩ := hco.hm.mem
  have entry : ∀ e ∈ st.mem.val, M.read64 (ρ e.1.val) = ρ e.2.2.val := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    exact hco.hm.facts.2 M hM j hj (by rw [sh.facts]; exact hj)
  have hRM' : R.mem = M := by rw [hRM]; exact applyWrites_fixed _ _ _ entry
  have memNode : ∀ e ∈ st.mem.val, StateNodeF st e.1.val ∧ StateNodeF st e.2.2.val := fun e he =>
    ⟨.inl (.inr (.inl ⟨e, he, .inl rfl⟩)), .inl (.inr (.inl ⟨e, he, .inr rfl⟩))⟩
  refine ⟨fun x => if Pend ps x then pwAt ar pw x else none,
    BeamcProofs.CertCheck.WalkGc.cohAtP_collect_pin (ub := fun _ => false) hP hco (List.prefix_refl _)
      wf fu no sm (ep := 0) (startEnvP E cm ma) ag opq (startFv ps (pwAt ar pw) ρ)
      (fun i => E.live i ∧ ¬ Pend ps i) hfv ?hub ?hval ?regs sh.flags ?memEnv ?mem ?region
      (fun x b off0 hx hbo hbc => by
        rw [evN _ (memNode x hx).1]
        exact hco.memSpCtx x b off0 hx hbo hbc)
      (le_of_eq sh.facts) ⟨ba, bm, rb⟩ ?live lb lt
      (fun p hp' => ⟨sfv _ (sh.lits p hp') (pf.2.1 p hp'), fun _ _ _ _ => rfl⟩)
      (fun p hp' T g no' sm' wf' y hy hv1 =>
        ⟨ll p hp' T g no' sm' wf' y hy hv1, pf.2.1 p hp' T g no' sm' wf' y hy hv1⟩)
      vw opf rfl rfl rfl hp ?pin, fun y hy => ?_⟩
  case hub =>
    intro i w hw hu
    refine fvN i fun hy => ?_
    rcases pendW i hy with ⟨k, hk⟩ | ⟨j, hj⟩
    · rw [hk] at hw; cases hw; simp [unbVal] at hu
    · rw [hj] at hw; cases hw; simp [unbVal] at hu
  case hval =>
    rintro i w hw hv1 ⟨hl, hn⟩
    rw [fvN i hn]
    exact hco.pv.value i hl (by rw [hw]; simpa using hv1)
  case regs =>
    intro r x hx
    have sn : StateNodeF st x := by
      obtain ⟨e, he, -, rfl⟩ := hx
      exact .inl (.inl ⟨e, he, rfl⟩)
    have hr := hco.hm.regs r x hx
    rcases sh.named x sn with ⟨w, hw, hv1 | ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ | h
    · exact .inr (.inl ⟨hr.trans (fvN x (np x x w (pf.1 x sn) .refl hw hv1)).symm, w, hw, .inl hv1⟩)
    · exact .inr (.inl ⟨hr.trans (hfv x _ hw rfl).symm, _, hw, .inr ⟨k, rfl⟩⟩)
    · refine .inr (.inr ⟨k, hw, hr.trans ?_⟩)
      show ρ x = (E.csr k.val).getD 0
      rw [hco.pv.csr x k hw]
      rfl
    · exact .inl ⟨h, rfl, hx⟩
  case memEnv =>
    show ma.Opens st.epoch.val R.mem E.view
    rw [sh.epoch]; exact hma
  case mem =>
    intro e he
    obtain ⟨n1, n2⟩ := memNode e he
    exact ⟨hco.mem8 e he, by rw [evN _ n1, evN _ n2, hRM']; exact entry e he⟩
  case region =>
    refine hco.region.mono rfl rfl (fun b hb => ?_)
      (BeamcProofs.CertCheck.Region.RegionSame.refl st)
    rcases hb with ⟨-, hr⟩ | hb | hb
    · exact absurd hr sh.room
    · have ht : b ∈ st.terms.val := by
        simpa [alloc.vec.Vec.deref] using BeamcProofs.CertCheck.Region.contains_mem hb
      exact evN _ (.inl (.inr (.inr (.inr (.inr ⟨b, ht, rfl⟩)))))
    · have hc : b ∈ st.ctx_slots.val := by
        simpa [alloc.vec.Vec.deref] using BeamcProofs.CertCheck.Region.contains_mem hb
      rw [sh.ctx_slots] at hc; cases hc
  case live =>
    intro x sn
    rcases sh.named x sn with ⟨w, hw, hv1 | h | h⟩ | h
    · exact .inr ⟨w, hw, .inl ⟨hv1, lv x x w (cv x sn) .refl hw hv1,
        np x x w (pf.1 x sn) .refl hw hv1⟩⟩
    · exact .inr ⟨w, hw, .inr (.inl h)⟩
    · exact .inr ⟨w, hw, .inr (.inr h)⟩
    · refine .inl ⟨h, fun y w hy hw hu => ?_⟩
      have hv1 := unbVal_value hu
      exact ⟨lv x y w (cv x sn) hy hw hv1, np x y w (pf.1 x sn) hy hw hv1⟩
  case pin =>
    intro x w hx
    simp only at hx
    by_cases hpx : Pend ps x
    · rw [ite_eq_left hpx] at hx
      rcases pendW x hpx with ⟨k, hk⟩ | ⟨j, hj⟩
      · refine ⟨by simpa [wArena] using (List.getElem?_eq_some_iff.mp hk).1, ?_⟩
        show ρx (wArena ar) 0 (startEnvP E cm ma) ρ φ (startFv ps (pwAt ar pw) ρ) φ x = w
        rw [ρx_new wf (Nat.zero_le _), hk]
        show startFv ps (pwAt ar pw) ρ x = w
        simp [startFv, hpx, hx]
      · rcases pendVal x hpx with ⟨k, hk⟩ | ⟨j', hj'⟩
        · have := BeamcProofs.CertCheck.SegStep.wArena_plain hk (by simp [decodeLeaf])
          rw [hj] at this; cases this
        · simp [pwAt, hj'] at hx
    · rw [ite_eq_right hpx] at hx; cases hx
  · rcases pendVal y hy with ⟨k, hk⟩ | ⟨j, hj⟩
    · obtain ⟨w, hw⟩ := pwAll y k hy hk
      exact .inr ⟨k.val, w, ⟨k, hk, rfl⟩, hw, by
        simp only; rw [ite_eq_left hy]; simp only [pwAt, hk]; exact hw⟩
    · exact .inl ⟨j, hj⟩

end BeamcProofs.CertCheck.StartLift

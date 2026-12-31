import BeamcProofs.CertCheck.Extend
import BeamcProofs.CertCheck.CutContract

/-!
# Boot: a path valuation of the entry cut's start arena (rule 12, `start_sound`, P3)

The entry cut's preamble (`StartRun`) runs in a shared arena that may already hold nodes of other
paths. A valuation of the whole arena is built by `Extend` from the empty prefix: each node's word
from its children's; a `Val u` leaf gets the caller's word (`bootFv`: the machine word the boot
state holds for `u`, the argument register of an entry parameter). The meanings are then set to
the entry's own: the base environment carries them (`valNode`, `view`, kept by `Extend`), and the
live set is the start state's value nodes only, each with the value the boot passes.
-/

namespace BeamcProofs.CertCheck.BootStart

open Aeneas.Std
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Extend

/-- The word `Extend` asks the caller for at a new leaf: `w u` at a `Val u` leaf (the boot state's
word for `u`), `d` at every other one (the only other such leaf of the entry state is the heap-top
register's `Fresh` node, `d` its machine word). -/
def bootFv (A : WArena) (w : Nat → BitVec 64) (d : BitVec 64) (i : Nat) : BitVec 64 :=
  match A[i]? with
  | some (.Val v) => w v.val
  | _ => d

/-- The empty arena has every path valuation. -/
theorem pathVal_nil (E : WEnv) (ρ : Nat → BitVec 64) : PathVal [] E ρ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;> intros <;> simp_all

/-- The boot environment: `Extend`'s from the empty prefix, live set `L`. The base environment
`E` carries the entry's meanings (`valNode`, `view`), which `Extend` keeps. -/
noncomputable abbrev Eb (A : WArena) (E : WEnv) (ρ : Nat → BitVec 64) (φ : Nat → FlagState)
    (w : Nat → BitVec 64) (d : BitVec 64) (flv : Nat → FlagState) (L : Nat → Prop) : WEnv :=
  { Ex A 0 E ρ φ (bootFv A w d) flv with live := L }

/-- The boot valuation. -/
noncomputable abbrev ρb (A : WArena) (E : WEnv) (ρ : Nat → BitVec 64) (φ : Nat → FlagState)
    (w : Nat → BitVec 64) (d : BitVec 64) (flv : Nat → FlagState) : Nat → BitVec 64 :=
  ρx A 0 E ρ φ (bootFv A w d) flv

/-- The boot flags valuation. -/
noncomputable abbrev φb (A : WArena) (E : WEnv) (ρ : Nat → BitVec 64) (φ : Nat → FlagState)
    (w : Nat → BitVec 64) (d : BitVec 64) (flv : Nat → FlagState) : Nat → FlagState :=
  φx A 0 E ρ φ (bootFv A w d) flv

/-- **A path valuation of any well-formed arena** with the `Val` leaves at `w`: `Extend` from the
empty prefix, every live value node's word representing its meaning (`hnv`). -/
theorem boot_pathVal {A : WArena} (wf : Arena.WF A) (fu : FreshUnique A) {E : WEnv}
    (opq : OpqFree E) (ρ : Nat → BitVec 64) (φ : Nat → FlagState) (w : Nat → BitVec 64)
    (d : BitVec 64) (flv : Nat → FlagState) (L : Nat → Prop)
    (hnv : ∀ i w', L i → A[i]? = some w' → isValueNode w' = true →
      ∃ t v, E.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E.view t (bootFv A w d i) v) :
    PathVal A (Eb A E ρ φ w d flv L) (ρb A E ρ φ w d flv) :=
  extend_pathVal_live L wf fu opq (List.nil_prefix) rfl (pathVal_nil E ρ)
    (fun _ _ hi => absurd hi (Nat.not_lt_zero _)) (fun i w' hl _ => hnv i w' hl)

/-- A `Val v` leaf's extended word is `w v`. -/
theorem ρb_val {A : WArena} (wf : Arena.WF A) {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} {w : Nat → BitVec 64} {d : BitVec 64} {flv : Nat → FlagState} {i : Nat}
    {v : U32} (hi : A[i]? = some (.Val v)) : ρb A E ρ φ w d flv i = w v.val := by
  rw [ρb, ρx_new wf (Nat.zero_le i), hi]
  simp [nodeVal, bootFv, hi]

/-- A `Fresh` leaf's extended word is `d`. -/
theorem ρb_fresh {A : WArena} (wf : Arena.WF A) {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} {w : Nat → BitVec 64} {d : BitVec 64} {flv : Nat → FlagState} {i : Nat}
    {k : U32} (hi : A[i]? = some (.Fresh k)) : ρb A E ρ φ w d flv i = d := by
  rw [ρb, ρx_new wf (Nat.zero_le i), hi]
  simp [nodeVal, bootFv, hi]

/-- The empty arena has every flags valuation. -/
theorem flagsVal_nil (ρ : Nat → BitVec 64) (φ : Nat → FlagState) : FlagsVal [] ρ φ :=
  ⟨fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h,
    fun _ _ _ _ _ _ h => by simp at h⟩

theorem Eb_memAt {A E ρ φ w d flv L} : (Eb A E ρ φ w d flv L).memAt = E.memAt := rfl

theorem Eb_spEntry {A E ρ φ w d flv L} : (Eb A E ρ φ w d flv L).spEntry = E.spEntry := rfl

theorem Eb_ctx {A E ρ φ w d flv L} : (Eb A E ρ φ w d flv L).ctx = E.ctx := rfl

theorem Eb_valNode {A E ρ φ w d flv L} : (Eb A E ρ φ w d flv L).valNode = E.valNode := rfl

/-- The entry CSRs survive `Extend` when the base environment has every one. -/
theorem Eb_csr {A E ρ φ w d flv L} {c : Nat → BitVec 64}
    (h : E.csr = fun k => some (c k)) :
    (Eb A E ρ φ w d flv L).csr = fun k => some (c k) := by
  funext k; simp [Eb, Ex, h]

theorem Eb_opqFree {A E ρ φ w d flv L} (opq : OpqFree E) : OpqFree (Eb A E ρ φ w d flv L) := opq

/-- **`CohAtE` at the entry from the start state's shape.** The arena facts, the start state's
register nodes holding the machine's words under the boot valuation (`hreg`), its memory writes
(`hmem`), no flags node, no literals, the regions in zones (`hrg`), the live value nodes
represented (`hnv`) and the state naming only live value nodes (`cov`). What `StartRun` builds at
the entry cut discharges the shape premises (`BootEntry`), `BootOk` the meanings. -/
theorem boot_cohAtE {Zn : BeamcProofs.CertCheck.Region.Zones}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {lits : certcheck_word.Lits} {R : Reads} {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} {w : Nat → BitVec 64} {d : BitVec 64} {flv : Nat → FlagState}
    {L : Nat → Prop}
    (fa : BeamcProofs.CertCheck.Walk.Facts ar) (opq : OpqFree E)
    (b : BeamcProofs.CertCheck.SubstState.Below (ar, st))
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (hl : lits.v.val = []) (hfl : st.flags = ssa_sym.sym.NONE)
    (hnv : ∀ i w', L i → (wArena ar)[i]? = some w' → isValueNode w' = true →
      ∃ t v, E.valNode i = some (t, v) ∧
        BeamcProofs.Sim.LaneRepr E.view t (bootFv (wArena ar) w d i) v)
    (hreg : ∀ r x, RegHolds st r x → R.reg r = ρb (wArena ar) E ρ φ w d flv x)
    (hmem : ∃ M, E.memAt st.epoch.val = some M ∧
      R.mem = applyWrites (ρb (wArena ar) E ρ φ w d flv) M st.mem.val)
    (mem8 : ∀ x ∈ st.mem.val, x.2.1 = 8#u8)
    (memSpCtx : BeamcProofs.CertCheck.Coh.MemSpCtx Zn ar (ρb (wArena ar) E ρ φ w d flv) st.mem.val)
    (hrg : BeamcProofs.CertCheck.Region.RegionFacts Zn (Eb (wArena ar) E ρ φ w d flv L)
      (ρb (wArena ar) E ρ φ w d flv) st)
    (cov : BeamcProofs.CertCheck.LiveWalk.Cov L ar st)
    (hmf : st.mem_facts.val ≤ st.mem.val.length)
    (hfx : ∀ M, (Eb (wArena ar) E ρ φ w d flv L).memAt st.epoch.val = some M →
      ∀ j (hj : j < st.mem.val.length), j < st.mem_facts.val →
      M.read64 (ρb (wArena ar) E ρ φ w d flv st.mem.val[j].1.val) =
        ρb (wArena ar) E ρ φ w d flv st.mem.val[j].2.2.val)
    (hvw : E.view = E.memAt.view st.epoch.val) :
    BeamcProofs.CertCheck.CutWalk.CohAtE Zn R lits (ar, st) (Eb (wArena ar) E ρ φ w d flv L)
      (ρb (wArena ar) E ρ φ w d flv) (φb (wArena ar) E ρ φ w d flv) := by
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  have pv := boot_pathVal wf fu opq ρ φ w d flv L hnv
  have fv := extend_flagsVal (fv := bootFv (wArena ar) w d) (flv := flv) (E := E) wf opq
    (List.nil_prefix) rfl (flagsVal_nil ρ φ)
  refine ⟨b, bm, rb, by simp [hl], ⟨pv, fv, ⟨hreg, ?_, hmem, ⟨hmf, hfx⟩, hvw⟩, no, sm, mem8, hrg, memSpCtx⟩, opq, cov,
    by simp [LitsTrue, hl], by simp [BeamcProofs.CertCheck.LiveWalk.LitsRL, hl]⟩
  intro h
  exact (h (by rw [hfl]; exact BeamcProofs.CertCheck.Coh.none_val)).elim

/-! ## The entry's meanings: the start state's `Val` nodes -/

open BeamcProofs.CertCheck.Live (Reaches Kid StateNode)
open BeamcProofs.CertCheck.LiveStep (ReachL)
open BeamcProofs.CertCheck.LiveWalk (RL Cov StateNodeF)

/-- The live nodes at the entry: the `Val v` nodes with `P v` (`P`: an entry parameter bound by
`start_loc`). -/
def bootLive (A : WArena) (P : Nat → Prop) (i : Nat) : Prop :=
  ∃ v, A[i]? = some (.Val v) ∧ P v.val

/-- The meanings at the entry: a `Val v` node means `vn v` (the parameter's lane and value). -/
def bootValNode (A : WArena) (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (i : Nat) : Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal) :=
  match A[i]? with
  | some (.Val v) => vn v.val
  | _ => none

/-- **The live value nodes are represented** when every entry parameter's word represents its
value (`hnv` of `boot_cohAtE`, with the entry's meanings `bootValNode` in the base environment). -/
theorem boot_hv {A : WArena} {E : WEnv} {w : Nat → BitVec 64} {d : BitVec 64}
    {P : Nat → Prop} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    (hvn : E.valNode = bootValNode A vn)
    (hP : ∀ u, P u → ∃ t x, vn u = some (t, x) ∧ BeamcProofs.Sim.LaneRepr E.view t (w u) x) :
    ∀ i w', bootLive A P i → A[i]? = some w' → isValueNode w' = true →
      ∃ t v, E.valNode i = some (t, v) ∧
        BeamcProofs.Sim.LaneRepr E.view t (bootFv A w d i) v := by
  rintro i - ⟨v, hi, hp⟩ - -
  obtain ⟨t, x, hx, hr⟩ := hP v.val hp
  refine ⟨t, x, by simp [hvn, bootValNode, hi, hx], ?_⟩
  simp only [bootFv, hi]
  exact hr

/-- From a value node only itself is reachable (`Kid` does not look below a value node). -/
theorem reaches_value {A : WArena} {x y : Nat} {w : WNode} (hx : A[x]? = some w)
    (hv : isValueNode w = true) (h : Reaches A x y) : y = x := by
  rcases Relation.ReflTransGen.cases_head h with e | ⟨c, ⟨w', hw', nv, -⟩, -⟩
  · exact e.symm
  · rw [hx] at hw'; cases hw'; rw [hv] at nv; cases nv

/-- A live `Val` node reaches only live value nodes. -/
theorem reachL_bootVal {A : WArena} {P : Nat → Prop} {x : Nat} {v : U32}
    (hx : A[x]? = some (.Val v)) (hp : P v.val) : ReachL (bootLive A P) A x := by
  intro y hy _
  rw [reaches_value hx (by rfl) hy]
  exact ⟨v, hx, hp⟩

/-- `ReachL` in the current arena gives `RL` (every later arena). -/
theorem rl_of_reachL {L : Nat → Prop} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {x : Nat}
    (hx : x < ar.nodes.val.length) (h : ReachL L (wArena ar) x) : RL L ar x :=
  fun _ g _ _ wf => BeamcProofs.CertCheck.LiveStep.reachL_down
    (BeamcProofs.CertCheck.Coh.wArena_prefix g.1) wf (by simpa [wArena] using hx) h

/-- **The entry's cover**: every node the start state names is a live `Val` node or reaches no
value node (`Csr`, `Fresh`, an address over `SpEntry` / `Ctx`). -/
theorem boot_cov {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {P : Nat → Prop}
    (hs : ∀ x, StateNodeF st x → x < ar.nodes.val.length ∧
      ((∃ v, (wArena ar)[x]? = some (.Val v) ∧ P v.val) ∨ ReachL (fun _ => False) (wArena ar) x)) :
    Cov (bootLive (wArena ar) P) ar st := by
  intro x hx
  obtain ⟨hl, ⟨v, hv, hp⟩ | hn⟩ := hs x hx
  · exact rl_of_reachL hl (reachL_bootVal hv hp)
  · exact rl_of_reachL hl (fun y hy hval => (hn y hy hval).elim)

end BeamcProofs.CertCheck.BootStart

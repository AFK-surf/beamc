import BeamcProofs.CertCheck.Live
import BeamcProofs.CertCheck.Extend

/-!
# A collection keeps a coherent valuation (`cohCollect`, rule 5 Gc step; P1's collecting barriers)

After a collection the view changes, so value nodes get new words (`Relocated`), and every node
built over them would too. The checker keeps only **GC-stable** locations besides the roots' value
nodes (P1 12-14 20:55, (A)/(R): a kept node's machine-side subgraph holds no value node and no read
leaf). The new valuation re-evaluates the whole arena under the new environment
(`Extend.ρx` with `n0 = 0`); on a GC-stable node it is the old word (`stable_eval`), so the kept
locations' machine words still match.
-/

namespace BeamcProofs.CertCheck.Collect

open Aeneas.Std
open BeamcProofs.Sim (shiftVal cmpCond boolWord)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.Live
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Coh
variable {Zn : BeamcProofs.CertCheck.Region.Zones}

/-- A read leaf (`InReg` / `InFlags` / `InMem`), as a test. -/
def isReadLeaf : WNode → Bool
  | .InReg _ | .InFlags | .InMem _ _ => true
  | _ => false

/-- A node a collection cannot change, epoch-wise (`gc_stable_node`): a load only of an epoch
before `ep`, no `Opaque` (not known stable). -/
def epOK (ep : Nat) : WNode → Bool
  | .Load _ e => decide (e.val < ep)
  | .Opaque .. => false
  | _ => true

/-- **GC-stable** at checker epoch `ep` (`gc_stable ar x ep`): every node the machine-side
subgraph reaches is in the arena, neither a value node nor a read leaf, and loads only an epoch
before `ep` (the arena is shared by the paths, so a later epoch's load may be there). -/
def Stable (A : WArena) (ep : Nat) (x : Nat) : Prop :=
  ∀ y, Reaches A x y → ∃ w, A[y]? = some w ∧ isValueNode w = false ∧ isReadLeaf w = false ∧
    epOK ep w = true

theorem Stable.kid {A : WArena} {ep x c : Nat} (h : Stable A ep x) (k : Kid A x c) : Stable A ep c :=
  fun y r => h y (Relation.ReflTransGen.head k r)

theorem epOK_mono {ep ep' : Nat} (le : ep ≤ ep') {w : WNode} (h : epOK ep w = true) :
    epOK ep' w = true := by
  cases w <;> simp_all [epOK] <;> omega

theorem Stable.ep_mono {A : WArena} {ep ep' x : Nat} (le : ep ≤ ep') (h : Stable A ep x) :
    Stable A ep' x := fun y r => by
  obtain ⟨w, hw, nv, nl, he⟩ := h y r
  exact ⟨w, hw, nv, nl, epOK_mono le he⟩

/-- The environment fields old nodes read, kept by the new environment. -/
structure EnvAgree (A : WArena) (ep : Nat) (E E' : WEnv) : Prop where
  spEntry : E'.spEntry = E.spEntry
  ctx : E'.ctx = E.ctx
  xret : E'.xret = E.xret
  csr : ∀ k w, E.csr k = some w → E'.csr k = some w
  callRet : ∀ c k w, E.callRet c k = some w → E'.callRet c k = some w
  callExc : ∀ c w, E.callExc c = some w → E'.callExc c = some w
  literal : ∀ n w, E.literal n = some w → E'.literal n = some w
  xentry : ∀ n w, E.xentry n = some w → E'.xentry n = some w
  primDesc : ∀ n w, E.primDesc n = some w → E'.primDesc n = some w
  opaqueOp : E'.opaqueOp = E.opaqueOp
  /-- The epochs before `ep` keep their memory (the new epoch is `ep`; a load of it may be in
  the shared arena, from another path, but no stable node reaches one). -/
  load : ∀ (i : Nat) (a e : U32), A[i]? = some (WNode.Load a e) → u e < ep →
    E'.memAt (u e) = E.memAt (u e)

theorem condition_of_fst {f g : FlagState} {p : BitVec 64 × BitVec 64} (hf : f.1 = some p)
    (hg : g.1 = some p) (c : beamc_core.mach.Cond) : f.condition c = g.condition c := by
  unfold FlagState.condition; rw [hf, hg]

/-- Machine-side subgraph without read leaves (loads before `ep`, no `Opaque`) whose value nodes
keep their words under `fv`. -/
def StableFv (A : WArena) (ep : Nat) (fv ρ : Nat → BitVec 64) (x : Nat) : Prop :=
  ∀ y, Reaches A x y → ∃ w, A[y]? = some w ∧ isReadLeaf w = false ∧
    (isValueNode w = true → fv y = ρ y) ∧ epOK ep w = true

theorem StableFv.kid {A : WArena} {ep : Nat} {fv ρ : Nat → BitVec 64} {x c : Nat}
    (h : StableFv A ep fv ρ x) (k : Kid A x c) : StableFv A ep fv ρ c :=
  fun y r => h y (Relation.ReflTransGen.head k r)

theorem stableFv_of_stable {A : WArena} {ep : Nat} {fv ρ : Nat → BitVec 64} {x : Nat}
    (h : Stable A ep x) : StableFv A ep fv ρ x := fun y r => by
  obtain ⟨w, hw, nv, nl, he⟩ := h y r
  exact ⟨w, hw, nl, (fun hv => by rw [nv] at hv; cases hv), he⟩

/-- **A node whose machine-side subgraph reads no leaf and whose value nodes keep their words
(`fv = ρ`) re-evaluates to its old word** (GC-stable nodes; tag literals over an immediate).: the old arena `O` (coherent with `ρ`) is a
prefix of the new `A`, re-evaluated under `E'` with the old words as fallbacks. -/
theorem stableFv_eval {O A : WArena} {E E' : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    {fv : Nat → BitVec 64} {flv : Nat → FlagState}
    {ep : Nat} (pre : O <+: A) (wf : Arena.WF A) (pv : PathVal O E ρ) (fl : FlagsVal O ρ φ)
    (ag : EnvAgree O ep E E')
    (hfv : ∀ i w, O[i]? = some w → isValueNode w = false → fv i = ρ i)
    (hflv : ∀ i, flv i = φ i) :
    ∀ x, StableFv O ep fv ρ x → ρx A 0 E' ρ φ fv flv x = ρ x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro st
  obtain ⟨w, hwO, nl, hval, hep⟩ := st x .refl
  have hlen : x < O.length := (List.getElem?_eq_some_iff.mp hwO).1
  have hw : A[x]? = some w := by rw [old_at pre hlen]; exact hwO
  have hfvx : fv x = ρ x := by
    cases hv : isValueNode w
    · exact hfv x w hwO hv
    · exact hval hv
  have toO : ∀ {j : Nat} {v : WNode}, j < x → A[j]? = some v → O[j]? = some v :=
    fun {j v} hj h => by rw [← old_at pre (by omega)]; exact h
  have kid : isValueNode w = false → ∀ k ∈ kidsW w, u k < x →
      ρx A 0 E' ρ φ fv flv (u k) = ρ (u k) :=
    fun nv k hk hlt => ih _ hlt (st.kid ⟨w, hwO, nv, k, hk, rfl⟩)
  rw [ρx_new wf (Nat.zero_le x), hw]
  have hwf := wf x w hw
  cases w <;> simp only [isReadLeaf] at nl <;>
    simp only [nodeVal]
  case Imm c => exact (pv.imm x c hwO).symm
  case Fresh k => exact hfvx
  case SpEntry => rw [ag.spEntry]; exact (pv.spEntry x hwO).symm
  case Ctx => rw [ag.ctx]; exact (pv.ctx x hwO).symm
  case Csr k => rw [ag.csr _ _ (pv.csr x k hwO)]; rfl
  case CallRet c k => rw [ag.callRet _ _ _ (pv.callRet x c k hwO)]; rfl
  case CallExc c => rw [ag.callExc _ _ (pv.callExc x c hwO)]; rfl
  case Literal n => rw [ag.literal _ _ (pv.literal x n hwO)]; rfl
  case XEntry n => rw [ag.xentry _ _ (pv.xentry x n hwO)]; rfl
  case XRet => rw [ag.xret]; exact (pv.xret x hwO).symm
  case PrimDesc n => rw [ag.primDesc _ _ (pv.primDesc x n hwO)]; rfl
  case Add a b =>
    rw [kid rfl a (by simp [kidsW]) hwf.1, kid rfl b (by simp [kidsW]) hwf.2]; exact (pv.add x a b hwO).symm
  case Sub a b =>
    rw [kid rfl a (by simp [kidsW]) hwf.1, kid rfl b (by simp [kidsW]) hwf.2]; exact (pv.sub x a b hwO).symm
  case And a b =>
    rw [kid rfl a (by simp [kidsW]) hwf.1, kid rfl b (by simp [kidsW]) hwf.2]; exact (pv.band x a b hwO).symm
  case Or a b =>
    rw [kid rfl a (by simp [kidsW]) hwf.1, kid rfl b (by simp [kidsW]) hwf.2]; exact (pv.bor x a b hwO).symm
  case Xor a b =>
    rw [kid rfl a (by simp [kidsW]) hwf.1, kid rfl b (by simp [kidsW]) hwf.2]; exact (pv.bxor x a b hwO).symm
  case Mul a b =>
    rw [kid rfl a (by simp [kidsW]) hwf.1, kid rfl b (by simp [kidsW]) hwf.2]; exact (pv.mul x a b hwO).symm
  case Shift s a k =>
    rw [kid rfl a (by simp [kidsW]) hwf]
    cases hs : shiftOfCode s.val with
    | some op => exact (pv.shift x s a k op hwO hs).symm
    | none => exact hfvx
  case Load a e =>
    have he : u e < ep := by simpa [epOK, u] using hep
    rw [kid rfl a (by simp [kidsW]) hwf, ag.load x a e hwO he]
    cases hm : E.memAt (u e) with
    | some m => exact (pv.load x a e m hwO hm).symm
    | none => exact hfvx
  case SetCC c a b =>
    rw [kid rfl a (by simp [kidsW]) hwf.1, kid rfl b (by simp [kidsW]) hwf.2]
    cases hc : condOfCode c.val with
    | none => exact hfvx
    | some cond =>
      simp only
      cases hr : cmpCond cond (ρ (u a)) (ρ (u b)) with
      | some r => exact (pv.setCC x c a b cond r hwO hc hr).symm
      | none => exact hfvx
  case Opaque k a b => simp [epOK] at hep
  all_goals exact hfvx


/-- **A GC-stable node re-evaluates to its old word.** -/
theorem stable_eval {O A : WArena} {E E' : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    {fv : Nat → BitVec 64} {flv : Nat → FlagState}
    {ep : Nat} (pre : O <+: A) (wf : Arena.WF A) (pv : PathVal O E ρ) (fl : FlagsVal O ρ φ)
    (ag : EnvAgree O ep E E')
    (hfv : ∀ i w, O[i]? = some w → isValueNode w = false → fv i = ρ i)
    (hflv : ∀ i, flv i = φ i) :
    ∀ x, Stable O ep x → ρx A 0 E' ρ φ fv flv x = ρ x :=
  fun x st => stableFv_eval pre wf pv fl ag hfv hflv x (stableFv_of_stable st)

/-- Writing a word that is already there changes nothing. -/
theorem write64_read64_self (m : BeamcProofs.Sim.Memory) (p : BitVec 64) :
    m.write64 p (m.read64 p) = m := by
  unfold BeamcProofs.Sim.Memory.write64
  have step : ∀ i ∈ List.range 8,
      Function.update m (p + BitVec.ofNat 64 i) ((m.read64 p).extractLsb' (8 * i) 8) = m := by
    intro i hi
    rw [List.mem_range] at hi
    apply Function.update_eq_self_iff.mpr
    unfold BeamcProofs.Sim.Memory.read64
    generalize hb0 : m p = b0
    generalize hb1 : m (p + 1) = b1
    generalize hb2 : m (p + 2) = b2
    generalize hb3 : m (p + 3) = b3
    generalize hb4 : m (p + 4) = b4
    generalize hb5 : m (p + 5) = b5
    generalize hb6 : m (p + 6) = b6
    generalize hb7 : m (p + 7) = b7
    interval_cases i
    · rw [show p + BitVec.ofNat 64 0 = p by simp, hb0]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
    · rw [show BitVec.ofNat 64 1 = 1 by rfl, hb1]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
    · rw [show BitVec.ofNat 64 2 = 2 by rfl, hb2]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
    · rw [show BitVec.ofNat 64 3 = 3 by rfl, hb3]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
    · rw [show BitVec.ofNat 64 4 = 4 by rfl, hb4]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
    · rw [show BitVec.ofNat 64 5 = 5 by rfl, hb5]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
    · rw [show BitVec.ofNat 64 6 = 6 by rfl, hb6]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
    · rw [show BitVec.ofNat 64 7 = 7 by rfl, hb7]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
  have gen : ∀ l : List Nat, (∀ i ∈ l,
      Function.update m (p + BitVec.ofNat 64 i) ((m.read64 p).extractLsb' (8 * i) 8) = m) →
      l.foldl (fun bytes i =>
        Function.update bytes (p + BitVec.ofNat 64 i) ((m.read64 p).extractLsb' (8 * i) 8)) m = m := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons i l ih =>
      intro h
      simp only [List.foldl_cons]
      rw [h i (by simp)]
      exact ih (fun j hj => h j (by simp [hj]))
  exact gen _ step

section
variable (A : WArena) (E0 : WEnv) (ρ : Nat → BitVec 64) (φ : Nat → FlagState)
  (fv : Nat → BitVec 64) (live' : Nat → Prop)

/-- **The environment after a collection**: `E0` (the new view, epoch and memory) extended by `Ex`
over the whole arena, with the value layer's meanings (`E0.valNode`) and the new live set. -/
noncomputable def collectEnv : WEnv :=
  { Ex A 0 E0 ρ φ fv φ with valNode := E0.valNode, live := live' }

/-- **The valuation after a collection**: the whole arena re-evaluated under `E0`, `fv` giving the
leaves' words (the relocated words of live value nodes, the clobbers' words, else the old words). -/
noncomputable def collectVal : Nat → BitVec 64 := ρx A 0 E0 ρ φ fv φ

/-- The flag states after a collection. -/
noncomputable def collectFlags : Nat → FlagState := φx A 0 E0 ρ φ fv φ

end

theorem pathVal_nil (E : WEnv) (ρ : Nat → BitVec 64) : PathVal [] E ρ := by
  constructor <;> intros <;> simp_all

theorem flagsVal_nil (ρ : Nat → BitVec 64) (φ : Nat → FlagState) : FlagsVal [] ρ φ := by
  constructor <;> intros <;> simp_all

/-- **The re-evaluated valuation is coherent** with the collected environment, given that every
live value node's word (`fv`) represents its value in the new view. -/
theorem collect_pathVal {A : WArena} {E0 : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    {fv : Nat → BitVec 64} {live' : Nat → Prop}
    (wf : Arena.WF A) (fu : FreshUnique A) (opq : OpqFree E0)
    (hval : ∀ i w, A[i]? = some w → isValueNode w = true → live' i →
      ∃ t v, E0.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E0.view t (fv i) v) :
    PathVal A (collectEnv A E0 ρ φ fv live') (collectVal A E0 ρ φ fv) := by
  have p := extend_pathVal (A := A) (n0 := 0) (E := E0) (ρ := ρ) (φ := φ) (fv := fv) (flv := φ)
    wf fu opq (List.nil_prefix) rfl (pathVal_nil _ _)
  refine ⟨?_, p.imm, p.fresh, p.spEntry, p.ctx, p.csr, p.callRet, p.callExc, p.literal,
    p.xentry, p.xret, p.primDesc, p.add, p.sub, p.band, p.bor, p.bxor, p.mul, p.shift, p.load,
    p.setCC, p.opaqueOp, p.loadNarrow⟩
  intro i hl hv
  cases hw : A[i]? with
  | none => rw [hw] at hv; simp at hv
  | some w =>
    rw [hw] at hv
    have hv' : isValueNode w = true := by simpa using hv
    have e : collectVal A E0 ρ φ fv i = fv i := by
      unfold collectVal
      rw [ρx_new wf (Nat.zero_le i), hw]
      cases w <;> simp_all [isValueNode, nodeVal]
    rw [e]
    exact hval i w hw hv' hl

theorem collect_flagsVal {A : WArena} {E0 : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    {fv : Nat → BitVec 64} (wf : Arena.WF A) (opq : OpqFree E0) :
    FlagsVal A (collectVal A E0 ρ φ fv) (collectFlags A E0 ρ φ fv) :=
  extend_flagsVal (A := A) (n0 := 0) (E := E0) (ρ := ρ) (φ := φ) (fv := fv) (flv := φ)
    wf opq (List.nil_prefix) rfl (flagsVal_nil _ _)

/-- A value node's word under `nodeVal` is the caller's. -/
theorem nodeVal_of_value {A : WArena} {n0 : Nat} {E : WEnv} {φ : Nat → FlagState}
    {fv : Nat → BitVec 64} {flv : Nat → FlagState} {g : Nat → BitVec 64} {i : Nat} {w : WNode}
    (h : isValueNode w = true) : nodeVal A n0 E φ fv flv g i (some w) = fv i := by
  cases w <;> first | rfl | (simp [isValueNode] at h)

/-- Writes that put back the words already there leave the memory as it is. -/
theorem applyWrites_fixed (ρ : Nat → BitVec 64) (M : BeamcProofs.Sim.Memory) :
    ∀ ws : List (U32 × U8 × U32), (∀ e ∈ ws, M.read64 (ρ e.1.val) = ρ e.2.2.val) →
      applyWrites ρ M ws = M := by
  intro ws
  induction ws with
  | nil => intro _; rfl
  | cons e ws ih =>
    intro h
    unfold applyWrites
    simp only [List.foldl_cons]
    rw [← h e (by simp), write64_read64_self]
    exact ih (fun e' he' => h e' (by simp [he']))

set_option maxHeartbeats 1000000 in
open BeamcProofs.CertCheck.Coh in
/-- **`cohCollect`: a collection keeps a coherent valuation** (rule 5's `Gc` step, P1's possibly
collecting barriers). The checker's new state `st'` keeps, per register, a GC-stable old node
(the machine register unchanged) or a node whose word is the caller's `fv` (a root's value node,
relocated; a clobber's `Fresh`); its flags are unknown; its memory writes are words the machine
memory holds; the new environment `E0` agrees with the old one on what old nodes read. The new
valuation re-evaluates the whole arena (`collectVal`). -/
theorem cohCollect {R R' : Reads} {ar ar' : Arena} {st st' : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ)
    (pre : ar.nodes.val <+: ar'.nodes.val)
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar'))
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295)
    {ep : Nat} (E0 : WEnv) (ag : EnvAgree (wArena ar) ep E E0) (opq : OpqFree E0)
    (fv : Nat → BitVec 64) (live' : Nat → Prop)
    (hfv : ∀ i w, (wArena ar)[i]? = some w → isValueNode w = false → fv i = ρ i)
    (hval : ∀ i w, (wArena ar')[i]? = some w → isValueNode w = true → live' i →
      ∃ t v, E0.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E0.view t (fv i) v)
    (regs : ∀ r x, RegHolds st' r x →
      (Stable (wArena ar) ep x ∧ R'.reg r = R.reg r ∧ RegHolds st r x) ∨
      (R'.reg r = fv x ∧ ∃ w, (wArena ar')[x]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)))
    (flags : st'.flags = ssa_sym.sym.NONE)
    (memEnv : E0.memAt st'.epoch.val = some R'.mem)
    (mem : ∀ e ∈ st'.mem.val, e.2.1 = 8#u8 ∧
      R'.mem.read64 (collectVal (wArena ar') E0 ρ φ fv e.1.val) =
        collectVal (wArena ar') E0 ρ φ fv e.2.2.val)
    {Zn' : BeamcProofs.CertCheck.Region.Zones}
    (region : BeamcProofs.CertCheck.Region.RegionFacts Zn'
      (collectEnv (wArena ar') E0 ρ φ fv live') (collectVal (wArena ar') E0 ρ φ fv) st') :
    Coh Zn' R' ar' st' (collectEnv (wArena ar') E0 ρ φ fv live') (collectVal (wArena ar') E0 ρ φ fv)
      (collectFlags (wArena ar') E0 ρ φ fv) := by
  refine ⟨collect_pathVal wf fu opq hval, collect_flagsVal wf opq,
    ⟨fun r x hx => ?_, fun hne => ?_, ?_⟩, noOvf, small, fun e he => (mem e he).1, region⟩
  · rcases regs r x hx with ⟨stb, e1, hold⟩ | ⟨e1, w, hw, hk⟩
    · rw [e1, hc.hm.regs r x hold]
      exact (stable_eval (wArena_prefix pre) wf hc.pv hc.fv ag hfv (fun _ => rfl) x stb).symm
    · rw [e1]
      show fv x = ρx (wArena ar') 0 E0 ρ φ fv φ x
      rw [ρx_new wf (Nat.zero_le x), hw]
      rcases hk with hk | ⟨k, rfl⟩
      · exact (nodeVal_of_value hk).symm
      · rfl
  · exact (hne (by rw [flags]; exact none_val)).elim
  · exact ⟨R'.mem, memEnv,
      (applyWrites_fixed _ _ _ (fun e he => (mem e he).2)).symm⟩

/-- **Literals across a collection** (P1 12-15 00:19 / 01:31): a literal the filter keeps (its
subgraph GC-stable, or a tag test of an immediate: its value nodes keep their words under `fv`)
stays true under the re-evaluated valuation. -/
theorem litsTrue_collect {ar ar' : Arena} {E E0 : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} {fv : Nat → BitVec 64} {pre : certcheck_word.Lits}
    (pr : ar.nodes.val <+: ar'.nodes.val) (wf : Arena.WF (wArena ar'))
    {ep : Nat} (pv : PathVal (wArena ar) E ρ) (fl : FlagsVal (wArena ar) ρ φ) (ag : EnvAgree (wArena ar) ep E E0)
    (hfv : ∀ i w, (wArena ar)[i]? = some w → isValueNode w = false → fv i = ρ i)
    (kept : ∀ p ∈ pre.v.val, StableFv (wArena ar) ep fv ρ p.1.val)
    (h : LitsTrue ρ pre) : LitsTrue (collectVal (wArena ar') E0 ρ φ fv) pre := by
  intro p hp
  unfold LitTrue
  show ρx (wArena ar') 0 E0 ρ φ fv φ p.1.val = _
  rw [stableFv_eval (wArena_prefix pr) wf pv fl ag hfv (fun _ => rfl) _ (kept p hp)]
  exact h p hp

end BeamcProofs.CertCheck.Collect

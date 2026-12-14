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

/-- A read leaf (`InReg` / `InFlags` / `InMem`), as a test. -/
def isReadLeaf : WNode → Bool
  | .InReg _ | .InFlags | .InMem _ _ => true
  | _ => false

/-- **GC-stable**: every node the machine-side subgraph reaches is in the arena, neither a value
node nor a read leaf. -/
def Stable (A : WArena) (x : Nat) : Prop :=
  ∀ y, Reaches A x y → ∃ w, A[y]? = some w ∧ isValueNode w = false ∧ isReadLeaf w = false

theorem Stable.kid {A : WArena} {x c : Nat} (h : Stable A x) (k : Kid A x c) : Stable A c :=
  fun y r => h y (Relation.ReflTransGen.head k r)

/-- The environment fields old nodes read, kept by the new environment. -/
structure EnvAgree (A : WArena) (E E' : WEnv) : Prop where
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
  /-- The epochs the arena's loads name keep their memory (the new epoch is not one of them). -/
  load : ∀ (i : Nat) (a e : U32), A[i]? = some (WNode.Load a e) → E'.memAt (u e) = E.memAt (u e)
  loadNarrow : ∀ (i : Nat) (k a ei : U32) (c : U64), A[i]? = some (WNode.Opaque k a ei) → A[u ei]? = some (WNode.Imm c) →
    E'.memAt c.val = E.memAt c.val

theorem condition_of_fst {f g : FlagState} {p : BitVec 64 × BitVec 64} (hf : f.1 = some p)
    (hg : g.1 = some p) (c : beamc_core.mach.Cond) : f.condition c = g.condition c := by
  unfold FlagState.condition; rw [hf, hg]

/-- **A GC-stable node re-evaluates to its old word**, and a stable flags node to its old flag
state's conditions. -/
theorem stable_eval {A : WArena} {E E' : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    {fv : Nat → BitVec 64} {flv : Nat → FlagState}
    (wf : Arena.WF A) (pv : PathVal A E ρ) (fl : FlagsVal A ρ φ) (ag : EnvAgree A E E')
    (hfv : ∀ i, i < A.length → fv i = ρ i) (hflv : ∀ i, flv i = φ i) :
    ∀ x, Stable A x → ρx A 0 E' ρ φ fv flv x = ρ x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro st
  obtain ⟨w, hw, nv, nl⟩ := st x .refl
  have hlen : x < A.length := (List.getElem?_eq_some_iff.mp hw).1
  have kid : ∀ k ∈ kidsW w, u k < x → ρx A 0 E' ρ φ fv flv (u k) = ρ (u k) :=
    fun k hk hlt => ih _ hlt (st.kid ⟨w, hw, nv, k, hk, rfl⟩)
  rw [ρx_new wf (Nat.zero_le x), hw]
  have hwf := wf x w hw
  cases w <;> simp only [isValueNode, isReadLeaf, Bool.false_eq_true] at nv nl <;>
    simp only [nodeVal]
  case Imm c => exact (pv.imm x c hw).symm
  case Fresh k => exact hfv x hlen
  case SpEntry => rw [ag.spEntry]; exact (pv.spEntry x hw).symm
  case Ctx => rw [ag.ctx]; exact (pv.ctx x hw).symm
  case Csr k => rw [ag.csr _ _ (pv.csr x k hw)]; rfl
  case CallRet c k => rw [ag.callRet _ _ _ (pv.callRet x c k hw)]; rfl
  case CallExc c => rw [ag.callExc _ _ (pv.callExc x c hw)]; rfl
  case Literal n => rw [ag.literal _ _ (pv.literal x n hw)]; rfl
  case XEntry n => rw [ag.xentry _ _ (pv.xentry x n hw)]; rfl
  case XRet => rw [ag.xret]; exact (pv.xret x hw).symm
  case PrimDesc n => rw [ag.primDesc _ _ (pv.primDesc x n hw)]; rfl
  case Add a b =>
    rw [kid a (by simp [kidsW]) hwf.1, kid b (by simp [kidsW]) hwf.2]; exact (pv.add x a b hw).symm
  case Sub a b =>
    rw [kid a (by simp [kidsW]) hwf.1, kid b (by simp [kidsW]) hwf.2]; exact (pv.sub x a b hw).symm
  case And a b =>
    rw [kid a (by simp [kidsW]) hwf.1, kid b (by simp [kidsW]) hwf.2]; exact (pv.band x a b hw).symm
  case Or a b =>
    rw [kid a (by simp [kidsW]) hwf.1, kid b (by simp [kidsW]) hwf.2]; exact (pv.bor x a b hw).symm
  case Xor a b =>
    rw [kid a (by simp [kidsW]) hwf.1, kid b (by simp [kidsW]) hwf.2]; exact (pv.bxor x a b hw).symm
  case Mul a b =>
    rw [kid a (by simp [kidsW]) hwf.1, kid b (by simp [kidsW]) hwf.2]; exact (pv.mul x a b hw).symm
  case Shift s a k =>
    rw [kid a (by simp [kidsW]) hwf]
    cases hs : shiftOfCode s.val with
    | some op => exact (pv.shift x s a k op hw hs).symm
    | none => exact hfv x hlen
  case Load a e =>
    rw [kid a (by simp [kidsW]) hwf, ag.load x a e hw]
    cases hm : E.memAt (u e) with
    | some m => exact (pv.load x a e m hw hm).symm
    | none => exact hfv x hlen
  case SetCC c a b =>
    rw [kid a (by simp [kidsW]) hwf.1, kid b (by simp [kidsW]) hwf.2]
    cases hc : condOfCode c.val with
    | none => exact hfv x hlen
    | some cond =>
      simp only
      cases hr : cmpCond cond (ρ (u a)) (ρ (u b)) with
      | some r => exact (pv.setCC x c a b cond r hw hc hr).symm
      | none => exact hfv x hlen
  case Opaque k a b =>
    have ea := kid a (by simp [kidsW]) hwf.1
    have eb := kid b (by simp [kidsW]) hwf.2
    rw [ea, eb, ag.opaqueOp]
    cases ho : E.opaqueOp (u k) (ρ (u a)) (ρ (u b)) with
    | some w' => exact (pv.opaqueOp x k a b w' hw ho).symm
    | none =>
      simp only
      unfold opqVal
      by_cases hn : 279773184 ≤ k.val ∧ k.val - 279773184 < 256
      · rw [if_pos hn]
        cases hb : A[u b]? with
        | none => exact hfv x hlen
        | some wb =>
          cases wb
          case Imm c =>
            simp only
            rw [ag.loadNarrow x k a b c hw hb, ea]
            cases hm : E.memAt c.val with
            | some m => exact (pv.loadNarrow x k a b c m hw hn.1 hn.2 hb hm).symm
            | none => exact hfv x hlen
          all_goals exact hfv x hlen
      · rw [if_neg hn]
        by_cases h6 : k.val = 61862
        · rw [if_pos h6]
          cases ha : A[u a]? with
          | none => exact hfv x hlen
          | some wa =>
            cases wa
            case Imm c =>
              simp only
              by_cases h11 : c.val ≤ 11
              · rw [if_pos h11]
                cases hcc : condOfCode c.val with
                | none => exact hfv x hlen
                | some cond =>
                  simp only
                  have hcond := fl.cond x k a b c cond hw h6 ha h11 hcc
                  rw [hcond]
                  congr 1
                  -- the flags node `b`: stable, so a compare, an addition, or the caller's
                  obtain ⟨wfl, hfl, -, -⟩ := (st.kid ⟨_, hw, rfl, b, by simp [kidsW], rfl⟩) _ .refl
                  unfold phiOf
                  rw [if_neg (by omega), hfl]
                  have hwfl := wf _ wfl hfl
                  cases wfl
                  case Sub p q =>
                    simp only
                    have sk := st.kid ⟨_, hw, rfl, b, by simp [kidsW], rfl⟩
                    rw [ih _ (lt_trans hwfl.1 hwf.2) (sk.kid ⟨_, hfl, rfl, p, by simp [kidsW], rfl⟩),
                      ih _ (lt_trans hwfl.2 hwf.2) (sk.kid ⟨_, hfl, rfl, q, by simp [kidsW], rfl⟩)]
                    exact condition_of_fst rfl (fl.sub _ p q hfl) cond
                  case Add p q =>
                    simp only
                    have sk := st.kid ⟨_, hw, rfl, b, by simp [kidsW], rfl⟩
                    rw [ih _ (lt_trans hwfl.1 hwf.2) (sk.kid ⟨_, hfl, rfl, p, by simp [kidsW], rfl⟩),
                      ih _ (lt_trans hwfl.2 hwf.2) (sk.kid ⟨_, hfl, rfl, q, by simp [kidsW], rfl⟩),
                      fl.add _ p q hfl]
                  all_goals ((try simp only); rw [hflv])
              · rw [if_neg h11]; exact hfv x hlen
            all_goals exact hfv x hlen
        · rw [if_neg h6]; exact hfv x hlen
  all_goals exact hfv x hlen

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
    · rw [show p + BitVec.ofNat 64 0 = p by simp, hb0]; bv_decide
    · rw [show BitVec.ofNat 64 1 = 1 by rfl, hb1]; bv_decide
    · rw [show BitVec.ofNat 64 2 = 2 by rfl, hb2]; bv_decide
    · rw [show BitVec.ofNat 64 3 = 3 by rfl, hb3]; bv_decide
    · rw [show BitVec.ofNat 64 4 = 4 by rfl, hb4]; bv_decide
    · rw [show BitVec.ofNat 64 5 = 5 by rfl, hb5]; bv_decide
    · rw [show BitVec.ofNat 64 6 = 6 by rfl, hb6]; bv_decide
    · rw [show BitVec.ofNat 64 7 = 7 by rfl, hb7]; bv_decide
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

end BeamcProofs.CertCheck.Collect

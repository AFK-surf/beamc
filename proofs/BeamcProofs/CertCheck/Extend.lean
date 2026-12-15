import BeamcProofs.CertCheck.EvalStable

/-!
# Extending a coherent valuation to nodes appended to the arena (rule 5)

The walk keeps one valuation per path; when a step appends nodes (`subst`'s rebuilt nodes, a
`reg_get` or clobber `Fresh`, a flags node), it needs a valuation coherent with the longer arena
that agrees with the old one on the old nodes. Each appended node's word is computed from its
children's (`nodeVal`), as `PathVal` / `FlagsVal` ask, by recursion on the index: children are
earlier nodes (**named premise `ARENA-CHILDREN-BELOW`**, `Arena.WF`, agreed with P2 12-13 23:30:
checked fail-closed in `intern` after closure). A new `Fresh` node gets the word the caller
chooses (`fv`: the register's word before the step for a `reg_get` node, after the step for a
clobber); its key is new (**`FRESH-UNIQUE`**, same premise family: `fresh` is the only producer of
`Fresh`). A new flags node not built from a compare or an addition gets the caller's flag state
(`flv`). The environment keeps every field the old nodes read; it gains the new `Fresh` keys, a
`valNode` entry for each new value node (an `I64` lane, any word represents some value there) and
`some` for environment leaves it had no word for. The reserved opaque codes (flags condition,
narrow load) are not uninterpreted operations (`OpqFree`; LV defines `E.opaqueOp` from the ISA,
none at those codes).
-/

namespace BeamcProofs.CertCheck.Extend

open Aeneas.Std
open BeamcProofs.Sim (shiftVal cmpCond boolWord)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable

/-- The reserved opaque codes are not uninterpreted operations. -/
def OpqFree (E : WEnv) : Prop :=
  ∀ k a b, (k = 61862 ∨ (279773184 ≤ k ∧ k - 279773184 < 256)) → E.opaqueOp k a b = none

/-- **`FRESH-UNIQUE`**: a `Fresh` key names one node. -/
def FreshUnique (A : WArena) : Prop :=
  ∀ (i j : Nat) k, A[i]? = some (WNode.Fresh k) → A[j]? = some (WNode.Fresh k) → i = j

section
variable (A : WArena) (n0 : Nat) (E : WEnv) (ρ : Nat → BitVec 64) (φ : Nat → FlagState)
  (fv : Nat → BitVec 64) (flv : Nat → FlagState)

/-- The flag state of node `x` under the words `g`: the old one below `n0`, a compare's or an
addition's from its operands, else the caller's. -/
def phiOf (g : Nat → BitVec 64) (x : Nat) : FlagState :=
  if x < n0 ∨ x = wNone then φ x else
  match A[x]? with
  | some (.Sub p q) => (some (g (u p), g (u q)), none)
  | some (.Add p q) => (none, some (.add (g (u p)) (g (u q))))
  | _ => flv x

/-- An opaque node's word when no uninterpreted operation applies: the narrow load, the flags
condition. -/
def opqVal (g : Nat → BitVec 64) (dflt : BitVec 64) (k a b : U32) : BitVec 64 :=
  if 279773184 ≤ k.val ∧ k.val - 279773184 < 256 then
    match A[u b]? with
    | some (.Imm c) =>
      match E.memAt c.val with
      | some m => m.readSized (g (u a)) (k.val - 279773184)
      | none => dflt
    | _ => dflt
  else if k.val = 61862 then
    match A[u a]? with
    | some (.Imm c) =>
      if c.val ≤ 11 then
        match condOfCode c.val with
        | some cond => optWord ((phiOf A n0 φ flv g (u b)).condition cond)
        | none => dflt
      else dflt
    | _ => dflt
  else dflt

/-- A node's word from its children's words `g`. -/
def nodeVal (g : Nat → BitVec 64) (i : Nat) : Option WNode → BitVec 64
  | some (.Imm c) => BitVec.ofNat 64 c.val
  | some (.Fresh _) => fv i
  | some .SpEntry => E.spEntry
  | some .Ctx => E.ctx
  | some (.Csr k) => (E.csr k.val).getD 0
  | some (.CallRet c k) => (E.callRet (u c) k.val).getD 0
  | some (.CallExc c) => (E.callExc (u c)).getD 0
  | some (.Literal n) => (E.literal (u n)).getD 0
  | some (.XEntry n) => (E.xentry (u n)).getD 0
  | some .XRet => E.xret
  | some (.PrimDesc n) => (E.primDesc (u n)).getD 0
  | some (.Add a b) => g (u a) + g (u b)
  | some (.Sub a b) => g (u a) - g (u b)
  | some (.And a b) => g (u a) &&& g (u b)
  | some (.Or a b) => g (u a) ||| g (u b)
  | some (.Xor a b) => g (u a) ^^^ g (u b)
  | some (.Mul a b) => g (u a) * g (u b)
  | some (.Shift s a k) =>
    match shiftOfCode s.val with
    | some op => shiftVal op (g (u a)) (k.val % 64)
    | none => fv i
  | some (.Load a e) =>
    match E.memAt (u e) with
    | some m => m.read64 (g (u a))
    | none => fv i
  | some (.SetCC c a b) =>
    match condOfCode c.val with
    | some cond =>
      match cmpCond cond (g (u a)) (g (u b)) with
      | some r => boolWord r
      | none => fv i
    | none => fv i
  | some (.Opaque k a b) =>
    match E.opaqueOp (u k) (g (u a)) (g (u b)) with
    | some w => w
    | none => opqVal A n0 E φ flv g (fv i) k a b
  | _ => fv i

/-- The words with fuel: the old valuation below `n0`. -/
def ext : Nat → Nat → BitVec 64
  | 0, i => ρ i
  | f + 1, i => if i < n0 ∨ i = wNone then ρ i else nodeVal A n0 E φ fv flv (ext f) i A[i]?

/-- **The extended valuation.** -/
def ρx (i : Nat) : BitVec 64 := ext A n0 E ρ φ fv flv (i + 1) i

/-- **The extended flags valuation.** -/
def φx : Nat → FlagState := phiOf A n0 φ flv (ρx A n0 E ρ φ fv flv)

/-- **The extended environment.** -/
noncomputable def Ex : WEnv :=
  open Classical in
  { E with
    live := fun i => E.live i ∨ n0 ≤ i
    valNode := fun i => if i < n0 then E.valNode i else
      some (.I64, .i64 (Int64.ofInt (ρx A n0 E ρ φ fv flv i).toInt))
    csr := fun k => some ((E.csr k).getD 0)
    callRet := fun c k => some ((E.callRet c k).getD 0)
    callExc := fun c => some ((E.callExc c).getD 0)
    literal := fun n => some ((E.literal n).getD 0)
    xentry := fun n => some ((E.xentry n).getD 0)
    primDesc := fun n => some ((E.primDesc n).getD 0)
    fresh := fun n =>
      if h : ∃ x k, n0 ≤ x ∧ A[x]? = some (.Fresh k) ∧ u k = n then
        some (fv (Classical.choose h))
      else E.fresh n }

end

variable {A : WArena} {n0 : Nat} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
  {fv : Nat → BitVec 64} {flv : Nat → FlagState}

/-- A child's word agrees when the words agree below the node and at `NONE`. -/
theorem kidEq {g g' : Nat → BitVec 64} {i : Nat} {k : U32} (h : ∀ c, c < i → g c = g' c)
    (hN : g wNone = g' wNone) (hk : KidBelow k i) : g (u k) = g' (u k) := by
  by_cases e : u k = wNone
  · rw [e]; exact hN
  · exact h _ (hk e)

theorem phiOf_congr {g g' : Nat → BitVec 64} {x : Nat} (wf : Arena.WF A)
    (h : ∀ c, c < x → g c = g' c) (hN : g wNone = g' wNone) :
    phiOf A n0 φ flv g x = phiOf A n0 φ flv g' x := by
  unfold phiOf
  split
  · rfl
  · cases hx : A[x]? with
    | none => rfl
    | some w =>
      have hw := (wf x w hx).2
      cases w <;> simp only at hw ⊢ <;> (try rw [kidEq h hN hw.1, kidEq h hN hw.2])

/-- `nodeVal` reads `g` only below the node (children, and an opaque condition's flags node's
operands). -/
theorem nodeVal_congr {g g' : Nat → BitVec 64} {i : Nat} (wf : Arena.WF A)
    (h : ∀ c, c < i → g c = g' c) (hN : g wNone = g' wNone) :
    nodeVal A n0 E φ fv flv g i A[i]? = nodeVal A n0 E φ fv flv g' i A[i]? := by
  cases hi : A[i]? with
  | none => rfl
  | some w =>
    have hw := (wf i w hi).2
    cases w <;> simp only [nodeVal] at hw ⊢
    all_goals first
      | rfl
      | (rw [kidEq h hN hw.1, kidEq h hN hw.2])
      | (rw [kidEq h hN hw])
      | skip
    case Opaque k a b =>
      have ha := kidEq h hN hw.1
      have hphi : phiOf A n0 φ flv g (u b) = phiOf A n0 φ flv g' (u b) := by
        by_cases e : u b = wNone
        · unfold phiOf; rw [if_pos (.inr e), if_pos (.inr e)]
        · exact phiOf_congr wf (fun c hc => h c (lt_trans hc (hw.2 e))) hN
      unfold opqVal
      first
        | (rw [ha, hphi])
        | (simp only [ha, hphi])

theorem ext_none : ∀ f, ext A n0 E ρ φ fv flv f wNone = ρ wNone
  | 0 => rfl
  | _ + 1 => by simp [ext]

theorem ρx_none : ρx A n0 E ρ φ fv flv wNone = ρ wNone := ext_none _

theorem ext_stable (wf : Arena.WF A) :
    ∀ i f, i < f → ext A n0 E ρ φ fv flv f i = ρx A n0 E ρ φ fv flv i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    unfold ρx
    simp only [ext]
    split
    · rfl
    · apply nodeVal_congr wf
      · intro c hc
        rw [ih c hc f' (by omega), ih c hc i hc]
      · rw [ext_none, ext_none]

theorem ρx_old {i : Nat} (hi : i < n0) : ρx A n0 E ρ φ fv flv i = ρ i := by
  unfold ρx; simp [ext, hi]

theorem ρx_new (wf : Arena.WF A) {i : Nat} (hi : n0 ≤ i) (hiN : i ≠ wNone) :
    ρx A n0 E ρ φ fv flv i = nodeVal A n0 E φ fv flv (ρx A n0 E ρ φ fv flv) i A[i]? := by
  conv_lhs => unfold ρx
  simp only [ext, show ¬ (i < n0 ∨ i = wNone) by omega, if_false]
  apply nodeVal_congr wf
  · intro c hc
    exact ext_stable wf c i hc
  · rw [ext_none, ρx_none]

/-- A new node is not `NONE` (`Arena.WF`). -/
theorem ne_none_of (wf : Arena.WF A) {i : Nat} {w : WNode} (h : A[i]? = some w) : i ≠ wNone :=
  Nat.ne_of_lt (wf i w h).1

theorem φx_old {x : Nat} (hx : x < n0) : φx A n0 E ρ φ fv flv x = φ x := by
  unfold φx phiOf; simp [hx]

theorem φx_none : φx A n0 E ρ φ fv flv wNone = φ wNone := by
  unfold φx phiOf; simp

/-- An old node's child (or a missing one): its old word. -/
theorem ρx_kid {c : U32} {i : Nat} (hc : KidBelow c i) (hi : i < n0) :
    ρx A n0 E ρ φ fv flv (u c) = ρ (u c) := by
  by_cases e : u c = wNone
  · rw [e]; exact ρx_none
  · exact ρx_old (lt_trans (hc e) hi)

theorem φx_kid {c : U32} {i : Nat} (hc : KidBelow c i) (hi : i < n0) :
    φx A n0 E ρ φ fv flv (u c) = φ (u c) := by
  by_cases e : u c = wNone
  · rw [e]; exact φx_none
  · exact φx_old (lt_trans (hc e) hi)

theorem old_at {old : WArena} (pre : old <+: A) {i : Nat} (hi : i < old.length) :
    A[i]? = old[i]? := by
  obtain ⟨t, rfl⟩ := pre
  exact List.getElem?_append_left hi

theorem u_inj {a b : U32} (h : u a = u b) : a = b := UScalar.eq_of_val_eq h

/-- **The extension is coherent** with the longer arena (`PathVal`). -/
theorem extend_pathVal (wf : Arena.WF A) (fu : FreshUnique A) (opq : OpqFree E) {old : WArena}
    (pre : old <+: A) (hn0 : old.length = n0) (pv : PathVal old E ρ) :
    PathVal A (Ex A n0 E ρ φ fv flv) (ρx A n0 E ρ φ fv flv) := by
  -- an old node: its slot in `old`, its children old
  have oldN : ∀ {i w}, A[i]? = some w → i < n0 → old[i]? = some w := fun {i w} hw hi => by
    rw [← old_at pre (by omega)]; exact hw
  have newN : ∀ {i w}, A[i]? = some w → n0 ≤ i →
      ρx A n0 E ρ φ fv flv i = nodeVal A n0 E φ fv flv (ρx A n0 E ρ φ fv flv) i (some w) :=
    fun {i w} hw hi => by rw [ρx_new wf hi (ne_none_of wf hw), hw]
  have kid : ∀ {c : U32} {i : Nat}, KidBelow c i → i < n0 → ρx A n0 E ρ φ fv flv (u c) = ρ (u c) :=
    fun hc hi => ρx_kid hc hi
  refine ⟨?value, ?imm, ?fresh, ?sp, ?ctx, ?csr, ?callRet, ?callExc, ?literal, ?xentry, ?xret,
    ?primDesc, ?add, ?sub, ?band, ?bor, ?bxor, ?mul, ?shift, ?load, ?setCC, ?opaqueOp,
    ?loadNarrow⟩
  case value =>
    intro i hl hv
    by_cases hi : i < n0
    · have hl' : E.live i := by
        rcases hl with hl | hl
        · exact hl
        · omega
      cases hw : A[i]? with
      | none => rw [hw] at hv; simp at hv
      | some w =>
        rw [hw] at hv
        obtain ⟨t, v, h1, h2⟩ := pv.value i hl' (by rw [oldN hw hi]; exact hv)
        refine ⟨t, v, ?_, ?_⟩
        · show (if i < n0 then E.valNode i else _) = _; rw [if_pos hi]; exact h1
        · rw [ρx_old hi]; exact h2
    · refine ⟨.I64, _, ?_, rfl⟩
      show (if i < n0 then E.valNode i else _) = _; rw [if_neg hi]
  case imm =>
    intro i c hw
    by_cases hi : i < n0
    · rw [ρx_old hi]; exact pv.imm i c (oldN hw hi)
    · rw [newN hw (by omega)]; rfl
  case fresh =>
    intro i k hw
    classical
    show (if h : ∃ x k', n0 ≤ x ∧ A[x]? = some (.Fresh k') ∧ u k' = u k then
      some (fv (Classical.choose h)) else E.fresh (u k)) = _
    by_cases hi : i < n0
    · rw [dif_neg]
      · rw [ρx_old hi]; exact pv.fresh i k (oldN hw hi)
      · rintro ⟨x, k', hx, hxk, hk⟩
        rw [u_inj hk] at hxk
        have := fu x i k hxk hw
        omega
    · have ex : ∃ x k', n0 ≤ x ∧ A[x]? = some (.Fresh k') ∧ u k' = u k := ⟨i, k, by omega, hw, rfl⟩
      rw [dif_pos ex, newN hw (by omega)]
      obtain ⟨k', hx, hxk, hk⟩ := Classical.choose_spec ex
      rw [u_inj hk] at hxk
      rw [fu _ i k hxk hw]
      rfl
  case sp =>
    intro i hw
    by_cases hi : i < n0
    · rw [ρx_old hi]; exact pv.spEntry i (oldN hw hi)
    · rw [newN hw (by omega)]; rfl
  case ctx =>
    intro i hw
    by_cases hi : i < n0
    · rw [ρx_old hi]; exact pv.ctx i (oldN hw hi)
    · rw [newN hw (by omega)]; rfl
  case csr =>
    intro i k hw
    show some ((E.csr k.val).getD 0) = _
    by_cases hi : i < n0
    · rw [ρx_old hi, pv.csr i k (oldN hw hi)]; rfl
    · rw [newN hw (by omega)]; rfl
  case callRet =>
    intro i c k hw
    show some ((E.callRet (u c) k.val).getD 0) = _
    by_cases hi : i < n0
    · rw [ρx_old hi, pv.callRet i c k (oldN hw hi)]; rfl
    · rw [newN hw (by omega)]; rfl
  case callExc =>
    intro i c hw
    show some ((E.callExc (u c)).getD 0) = _
    by_cases hi : i < n0
    · rw [ρx_old hi, pv.callExc i c (oldN hw hi)]; rfl
    · rw [newN hw (by omega)]; rfl
  case literal =>
    intro i n hw
    show some ((E.literal (u n)).getD 0) = _
    by_cases hi : i < n0
    · rw [ρx_old hi, pv.literal i n (oldN hw hi)]; rfl
    · rw [newN hw (by omega)]; rfl
  case xentry =>
    intro i n hw
    show some ((E.xentry (u n)).getD 0) = _
    by_cases hi : i < n0
    · rw [ρx_old hi, pv.xentry i n (oldN hw hi)]; rfl
    · rw [newN hw (by omega)]; rfl
  case xret =>
    intro i hw
    by_cases hi : i < n0
    · rw [ρx_old hi]; exact pv.xret i (oldN hw hi)
    · rw [newN hw (by omega)]; rfl
  case primDesc =>
    intro i n hw
    show some ((E.primDesc (u n)).getD 0) = _
    by_cases hi : i < n0
    · rw [ρx_old hi, pv.primDesc i n (oldN hw hi)]; rfl
    · rw [newN hw (by omega)]; rfl
  case add =>
    intro i a b hw
    have hc := (wf i _ hw).2
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc.1 hi, kid hc.2 hi]; exact pv.add i a b (oldN hw hi)
    · rw [newN hw (by omega)]; rfl
  case sub =>
    intro i a b hw
    have hc := (wf i _ hw).2
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc.1 hi, kid hc.2 hi]; exact pv.sub i a b (oldN hw hi)
    · rw [newN hw (by omega)]; rfl
  case band =>
    intro i a b hw
    have hc := (wf i _ hw).2
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc.1 hi, kid hc.2 hi]; exact pv.band i a b (oldN hw hi)
    · rw [newN hw (by omega)]; rfl
  case bor =>
    intro i a b hw
    have hc := (wf i _ hw).2
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc.1 hi, kid hc.2 hi]; exact pv.bor i a b (oldN hw hi)
    · rw [newN hw (by omega)]; rfl
  case bxor =>
    intro i a b hw
    have hc := (wf i _ hw).2
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc.1 hi, kid hc.2 hi]; exact pv.bxor i a b (oldN hw hi)
    · rw [newN hw (by omega)]; rfl
  case mul =>
    intro i a b hw
    have hc := (wf i _ hw).2
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc.1 hi, kid hc.2 hi]; exact pv.mul i a b (oldN hw hi)
    · rw [newN hw (by omega)]; rfl
  case shift =>
    intro i s a k op hw hop
    have hc := (wf i _ hw).2
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc hi]; exact pv.shift i s a k op (oldN hw hi) hop
    · rw [newN hw (by omega)]; simp only [nodeVal, hop]
  case load =>
    intro i a e m hw hm
    have hc := (wf i _ hw).2
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc hi]; exact pv.load i a e m (oldN hw hi) hm
    · rw [newN hw (by omega)]; simp only [nodeVal]; rw [show E.memAt (u e) = some m from hm]
  case setCC =>
    intro i c a b cond r hw hcond hr
    have hc := (wf i _ hw).2
    by_cases hi : i < n0
    · rw [ρx_old hi]
      rw [kid hc.1 hi, kid hc.2 hi] at hr
      exact pv.setCC i c a b cond r (oldN hw hi) hcond hr
    · rw [newN hw (by omega)]; simp only [nodeVal, hcond, hr]
  case opaqueOp =>
    intro i k a b w hw hop
    have hc := (wf i _ hw).2
    by_cases hi : i < n0
    · rw [ρx_old hi]
      rw [kid hc.1 hi, kid hc.2 hi] at hop
      exact pv.opaqueOp i k a b w (oldN hw hi) hop
    · rw [newN hw (by omega)]; simp only [nodeVal]; rw [show E.opaqueOp (u k) _ _ = some w from hop]
  case loadNarrow =>
    intro i k a ei c m hw hk1 hk2 hei hm
    have hc := (wf i _ hw).2
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc.1 hi]
      exact pv.loadNarrow i k a ei c m (oldN hw hi) hk1 hk2
        (oldN hei (lt_trans (hc.2 (ne_none_of wf hei)) hi)) hm
    · rw [newN hw (by omega)]
      simp only [nodeVal]
      rw [opq (u k) _ _ (.inr ⟨hk1, hk2⟩)]
      simp only [opqVal, show 279773184 ≤ k.val ∧ k.val - 279773184 < 256 from ⟨hk1, hk2⟩,
        and_self, if_true, hei]
      rw [show E.memAt c.val = some m from hm]

/-- **The extension is coherent for flags** (`FlagsVal`). -/
theorem extend_flagsVal (wf : Arena.WF A) (opq : OpqFree E) {old : WArena} (pre : old <+: A)
    (hn0 : old.length = n0) (fvl : FlagsVal old ρ φ) :
    FlagsVal A (ρx A n0 E ρ φ fv flv) (φx A n0 E ρ φ fv flv) := by
  have oldN : ∀ {i w}, A[i]? = some w → i < n0 → old[i]? = some w := fun {i w} hw hi => by
    rw [← old_at pre (by omega)]; exact hw
  have kid : ∀ {c : U32} {i : Nat}, KidBelow c i → i < n0 → ρx A n0 E ρ φ fv flv (u c) = ρ (u c) :=
    fun hc hi => ρx_kid hc hi
  refine ⟨fun fl p q hw => ?_, fun fl p q hw => ?_, fun i k ci fl c cond hw hk hci hc11 hcond => ?_⟩
  · have hc := (wf fl _ hw).2
    by_cases hi : fl < n0
    · rw [φx_old hi, kid hc.1 hi, kid hc.2 hi]; exact fvl.sub fl p q (oldN hw hi)
    · unfold φx phiOf
      rw [if_neg (by have := (wf fl _ hw).1; omega), hw]
  · have hc := (wf fl _ hw).2
    by_cases hi : fl < n0
    · rw [φx_old hi, kid hc.1 hi, kid hc.2 hi]; exact fvl.add fl p q (oldN hw hi)
    · unfold φx phiOf
      rw [if_neg (by have := (wf fl _ hw).1; omega), hw]
  · have hc := (wf i _ hw).2
    by_cases hi : i < n0
    · rw [ρx_old hi, φx_kid hc.2 hi]
      exact fvl.cond i k ci fl c cond (oldN hw hi) hk
        (oldN hci (lt_trans (hc.1 (ne_none_of wf hci)) hi)) hc11 hcond
    · rw [ρx_new wf (by omega) (ne_none_of wf hw), hw]
      simp only [nodeVal]
      rw [opq (u k) _ _ (.inl hk)]
      simp only [opqVal, hk, show ¬ (279773184 ≤ 61862 ∧ 61862 - 279773184 < 256) by omega,
        if_false, if_true, hci, hc11, hcond]
      rfl

/-- **A machine tree's word ignores the valuation's choices outside it**: the words of `evalW`
on a machine tree read ρ only at its nodes (environment leaves) and the environment only through
fields a machine tree does not use (no `Load`, no `Opaque`). -/
theorem evalW_congr {A : WArena} {E E' : WEnv} {ρ ρ' : Nat → BitVec 64} {R : Reads}
    (hρ : ∀ x, x < A.length → ρ' x = ρ x) {x : Nat} (mt : MachTree A x) :
    ∀ f, evalW A E' ρ' R f x = evalW A E ρ R f x := by
  induction mt with
  | @mk x w hx hal hfp hlt hmt ih =>
    intro f
    have hxl : x < A.length := (List.getElem?_eq_some_iff.mp hx).1
    cases f with
    | zero => exact hρ x hxl
    | succ f =>
      simp only [evalW]
      rw [hx]
      cases w <;> simp only [allowedW, Bool.false_eq_true] at hal <;>
        simp only [evalNode, u, kidsW, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq] at ih ⊢ <;>
        (try rw [ih.1 f, ih.2 f]) <;> (try rw [ih f]) <;> (try rw [hρ x hxl]) <;> (try rfl)
      all_goals (try (split <;> simp_all))

end BeamcProofs.CertCheck.Extend

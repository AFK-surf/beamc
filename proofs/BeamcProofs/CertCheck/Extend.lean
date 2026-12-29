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
`some` for environment leaves it had no word for. It keeps `valNode`: the value layer's meanings
are one global `V` (the source denotation on the final arena, P1 ruling 12-15 13:15), never chosen
by the walk, so a new value node's word (`fv`) must represent `V`'s value there (`hnv`; vacuous for
a step that appends no value node). The reserved opaque codes (flags condition,
narrow load) are not uninterpreted operations (`OpqFree`; LV defines `E.opaqueOp` from the ISA,
none at those codes).
-/

namespace BeamcProofs.CertCheck.Extend

open Aeneas.Std
open BeamcProofs.Sim (shiftVal cmpCond boolWord mulOverflow64)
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

/-- The flag state of node `x` under the words `g`: the old one below `n0`, a compare's, an
addition's, or a multiply's from its operands, else the caller's. -/
def phiOf (g : Nat → BitVec 64) (x : Nat) : FlagState :=
  if x < n0 then φ x else
  match A[x]? with
  | some (.Sub p q) => (some (g (u p), g (u q)), none)
  | some (.Add p q) => (none, some (.add (g (u p)) (g (u q))))
  | some (.Mul p q) => (none, some (.mul (mulOverflow64 (g (u p)) (g (u q)))))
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
      if c.val ≤ 12 then
        match condOfCode c.val with
        | some cond => optWord ((phiOf A n0 φ flv g (u b)).condition cond)
        | none => dflt
      else dflt
    | _ => dflt
  else if 2097152000 ≤ k.val ∧ k.val - 2097152000 < 67108864 then
    -- A resolved term comparison `TermCmp(x, a, b, e, n)` (`OPQ_TERM_CMP + 2 (e·65536 + n) + x`,
    -- `RouteB/E2/TermCmp.lean`): the runtime's comparison word of the memory `subst` recorded for
    -- `(e, n)` (`E.slotMem`, CMPMEM-COH), of the view epoch `e` has, and the operands' words.
    E.termCmpWord (E.memAt.view ((k.val - 2097152000) / 2 / 65536)) (BitVec.ofNat 64 ((k.val - 2097152000) % 2))
      (E.slotMem ((k.val - 2097152000) / 2 / 65536) ((k.val - 2097152000) / 2 % 65536))
      (g (u a)) (g (u b))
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
  | f + 1, i => if i < n0 then ρ i else nodeVal A n0 E φ fv flv (ext f) i A[i]?

/-- **The extended valuation.** -/
def ρx (i : Nat) : BitVec 64 := ext A n0 E ρ φ fv flv (i + 1) i

/-- **The extended flags valuation.** -/
def φx : Nat → FlagState := phiOf A n0 φ flv (ρx A n0 E ρ φ fv flv)

/-- **The extended environment.** -/
noncomputable def Ex (A : WArena) (n0 : Nat) (E : WEnv) (_ρ : Nat → BitVec 64)
    (_φ : Nat → FlagState) (fv : Nat → BitVec 64) (_flv : Nat → FlagState) : WEnv :=
  open Classical in
  { E with
    live := fun i => E.live i ∨ n0 ≤ i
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

/-- **The run's constants a step keeps** (EFF-ENV-FIXED): the comparison's word function, the
uninterpreted operations, `xret`, and every known literal, entry and descriptor word. `Coh` fixes
none of them, and the words a step writes read them. -/
def KeepsSyms (E E' : WEnv) : Prop :=
  E'.termCmpWord = E.termCmpWord ∧ E'.opaqueOp = E.opaqueOp ∧ E'.xret = E.xret ∧
    (∀ n w, E.literal n = some w → E'.literal n = some w) ∧
    (∀ n w, E.xentry n = some w → E'.xentry n = some w) ∧
    ∀ n w, E.primDesc n = some w → E'.primDesc n = some w

theorem KeepsSyms.refl (E : WEnv) : KeepsSyms E E :=
  ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem KeepsSyms.trans {E E' E'' : WEnv} (h1 : KeepsSyms E E') (h2 : KeepsSyms E' E'') :
    KeepsSyms E E'' :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    fun n w h => h2.2.2.2.1 n w (h1.2.2.2.1 n w h),
    fun n w h => h2.2.2.2.2.1 n w (h1.2.2.2.2.1 n w h),
    fun n w h => h2.2.2.2.2.2 n w (h1.2.2.2.2.2 n w h)⟩

theorem keepsSyms_Ex (A : WArena) (n0 : Nat) (E : WEnv) (ρ : Nat → BitVec 64) (φ : Nat → FlagState)
    (fv : Nat → BitVec 64) (flv : Nat → FlagState) : KeepsSyms E (Ex A n0 E ρ φ fv flv) :=
  ⟨rfl, rfl, rfl, fun _ _ h => by simp [Ex, h], fun _ _ h => by simp [Ex, h],
    fun _ _ h => by simp [Ex, h]⟩

/-- **What a non-collecting walk step keeps of the environment** (LV, CutWalk `Inv` step): the
value layer's meanings (`valNode`, the global `V`), the heap view, the entry sp / ctx, every
known CSR word, the run's constants (`KeepsSyms`), and the epoch. -/
def Keeps (E E' : WEnv) : Prop :=
  E'.valNode = E.valNode ∧ E'.view = E.view ∧ E'.spEntry = E.spEntry ∧ E'.ctx = E.ctx ∧
    (∀ k v, E.csr k = some v → E'.csr k = some v) ∧ KeepsSyms E E' ∧ E'.epoch = E.epoch

theorem Keeps.refl (E : WEnv) : Keeps E E :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ h => h, KeepsSyms.refl E, rfl⟩

theorem Keeps.trans {E E' E'' : WEnv} (h1 : Keeps E E') (h2 : Keeps E' E'') : Keeps E E'' :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    fun k v h => h2.2.2.2.2.1 k v (h1.2.2.2.2.1 k v h),
    h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

theorem keeps_Ex (A : WArena) (n0 : Nat) (E : WEnv) (ρ : Nat → BitVec 64) (φ : Nat → FlagState)
    (fv : Nat → BitVec 64) (flv : Nat → FlagState) : Keeps E (Ex A n0 E ρ φ fv flv) :=
  ⟨rfl, rfl, rfl, rfl, fun k v h => by simp [Ex, h], keepsSyms_Ex A n0 E ρ φ fv flv, rfl⟩

variable {A : WArena} {n0 : Nat} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
  {fv : Nat → BitVec 64} {flv : Nat → FlagState}

theorem phiOf_congr {g g' : Nat → BitVec 64} {x : Nat} (wf : Arena.WF A)
    (h : ∀ c, c < x → g c = g' c) : phiOf A n0 φ flv g x = phiOf A n0 φ flv g' x := by
  unfold phiOf
  split
  · rfl
  · cases hx : A[x]? with
    | none => rfl
    | some w =>
      have hw := wf x w hx
      cases w <;> simp only at hw ⊢ <;> (try rw [h _ hw.1, h _ hw.2])

/-- `nodeVal` reads `g` only below the node (children, and an opaque condition's flags node's
operands). -/
theorem nodeVal_congr {g g' : Nat → BitVec 64} {i : Nat} (wf : Arena.WF A)
    (h : ∀ c, c < i → g c = g' c) :
    nodeVal A n0 E φ fv flv g i A[i]? = nodeVal A n0 E φ fv flv g' i A[i]? := by
  cases hi : A[i]? with
  | none => rfl
  | some w =>
    have hw := wf i w hi
    cases w <;> simp only [nodeVal] at hw ⊢
    all_goals first
      | rfl
      | (rw [h _ hw.1, h _ hw.2])
      | (rw [h _ hw])
      | skip
    case Opaque k a b =>
      have ha := h _ hw.1
      have hb := h _ hw.2
      have hphi := phiOf_congr (n0 := n0) (φ := φ) (flv := flv) wf
        (fun c hc => h c (lt_trans hc hw.2))
      unfold opqVal
      first
        | (rw [ha, hb, hphi])
        | (simp only [ha, hb, hphi])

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
      intro c hc
      rw [ih c hc f' (by omega), ih c hc i hc]

theorem ρx_old {i : Nat} (hi : i < n0) : ρx A n0 E ρ φ fv flv i = ρ i := by
  unfold ρx; simp [ext, hi]

theorem ρx_new (wf : Arena.WF A) {i : Nat} (hi : n0 ≤ i) :
    ρx A n0 E ρ φ fv flv i = nodeVal A n0 E φ fv flv (ρx A n0 E ρ φ fv flv) i A[i]? := by
  conv_lhs => unfold ρx
  simp only [ext, show ¬ i < n0 by omega, if_false]
  apply nodeVal_congr wf
  intro c hc
  exact ext_stable wf c i hc

/-- A value node's word under `nodeVal` is the caller's. -/
theorem nodeVal_of_value {g : Nat → BitVec 64} {i : Nat} {w : WNode}
    (h : isValueNode w = true) : nodeVal A n0 E φ fv flv g i (some w) = fv i := by
  cases w <;> first | rfl | (simp [isValueNode] at h)

theorem φx_old {x : Nat} (hx : x < n0) : φx A n0 E ρ φ fv flv x = φ x := by
  unfold φx phiOf; simp [hx]

theorem old_at {old : WArena} (pre : old <+: A) {i : Nat} (hi : i < old.length) :
    A[i]? = old[i]? := by
  obtain ⟨t, rfl⟩ := pre
  exact List.getElem?_append_left hi

theorem u_inj {a b : U32} (h : u a = u b) : a = b := UScalar.eq_of_val_eq h

/-- **The extension is coherent** with the longer arena (`PathVal`), for any live set `L` that is
`E`'s on the old nodes: a new live value node's word (`fv`) represents its value (`hnv`). -/
theorem extend_pathVal_live (L : Nat → Prop) (wf : Arena.WF A) (fu : FreshUnique A)
    (opq : OpqFree E) {old : WArena} (pre : old <+: A) (hn0 : old.length = n0)
    (pv : PathVal old E ρ) (hL : ∀ i, L i → i < n0 → E.live i)
    (hnv : ∀ i w, L i → n0 ≤ i → A[i]? = some w → isValueNode w = true →
      ∃ t v, E.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E.view t (fv i) v) :
    PathVal A { Ex A n0 E ρ φ fv flv with live := L } (ρx A n0 E ρ φ fv flv) := by
  -- an old node: its slot in `old`, its children old
  have oldN : ∀ {i w}, A[i]? = some w → i < n0 → old[i]? = some w := fun {i w} hw hi => by
    rw [← old_at pre (by omega)]; exact hw
  have newN : ∀ {i w}, A[i]? = some w → n0 ≤ i →
      ρx A n0 E ρ φ fv flv i = nodeVal A n0 E φ fv flv (ρx A n0 E ρ φ fv flv) i (some w) :=
    fun {i w} hw hi => by rw [ρx_new wf hi, hw]
  have kid : ∀ {c i : Nat}, c < i → i < n0 → ρx A n0 E ρ φ fv flv c = ρ c :=
    fun hc hi => ρx_old (lt_trans hc hi)
  refine ⟨?value, ?imm, ?fresh, ?sp, ?ctx, ?csr, ?callRet, ?callExc, ?literal, ?xentry, ?xret,
    ?primDesc, ?add, ?sub, ?band, ?bor, ?bxor, ?mul, ?shift, ?load, ?setCC, ?opaqueOp,
    ?loadNarrow⟩
  case value =>
    intro i hl hv
    cases hw : A[i]? with
    | none => rw [hw] at hv; simp at hv
    | some w =>
      rw [hw] at hv
      by_cases hi : i < n0
      · obtain ⟨t, v, h1, h2⟩ := pv.value i (hL i hl hi) (by rw [oldN hw hi]; exact hv)
        exact ⟨t, v, h1, by rw [ρx_old hi]; exact h2⟩
      · have hv' : isValueNode w = true := by simpa using hv
        obtain ⟨t, v, h1, h2⟩ := hnv i w hl (by omega) hw hv'
        refine ⟨t, v, h1, ?_⟩
        rw [newN hw (by omega), nodeVal_of_value hv']
        exact h2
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
    have hc := wf i _ hw
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc.1 hi, kid hc.2 hi]; exact pv.add i a b (oldN hw hi)
    · rw [newN hw (by omega)]; rfl
  case sub =>
    intro i a b hw
    have hc := wf i _ hw
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc.1 hi, kid hc.2 hi]; exact pv.sub i a b (oldN hw hi)
    · rw [newN hw (by omega)]; rfl
  case band =>
    intro i a b hw
    have hc := wf i _ hw
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc.1 hi, kid hc.2 hi]; exact pv.band i a b (oldN hw hi)
    · rw [newN hw (by omega)]; rfl
  case bor =>
    intro i a b hw
    have hc := wf i _ hw
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc.1 hi, kid hc.2 hi]; exact pv.bor i a b (oldN hw hi)
    · rw [newN hw (by omega)]; rfl
  case bxor =>
    intro i a b hw
    have hc := wf i _ hw
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc.1 hi, kid hc.2 hi]; exact pv.bxor i a b (oldN hw hi)
    · rw [newN hw (by omega)]; rfl
  case mul =>
    intro i a b hw
    have hc := wf i _ hw
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc.1 hi, kid hc.2 hi]; exact pv.mul i a b (oldN hw hi)
    · rw [newN hw (by omega)]; rfl
  case shift =>
    intro i s a k op hw hop
    have hc := wf i _ hw
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc hi]; exact pv.shift i s a k op (oldN hw hi) hop
    · rw [newN hw (by omega)]; simp only [nodeVal, hop]
  case load =>
    intro i a e m hw hm
    have hc := wf i _ hw
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc hi]; exact pv.load i a e m (oldN hw hi) hm
    · rw [newN hw (by omega)]; simp only [nodeVal]; rw [show E.memAt (u e) = some m from hm]
  case setCC =>
    intro i c a b cond r hw hcond hr
    have hc := wf i _ hw
    by_cases hi : i < n0
    · rw [ρx_old hi]
      rw [kid hc.1 hi, kid hc.2 hi] at hr
      exact pv.setCC i c a b cond r (oldN hw hi) hcond hr
    · rw [newN hw (by omega)]; simp only [nodeVal, hcond, hr]
  case opaqueOp =>
    intro i k a b w hw hop
    have hc := wf i _ hw
    by_cases hi : i < n0
    · rw [ρx_old hi]
      rw [kid hc.1 hi, kid hc.2 hi] at hop
      exact pv.opaqueOp i k a b w (oldN hw hi) hop
    · rw [newN hw (by omega)]; simp only [nodeVal]; rw [show E.opaqueOp (u k) _ _ = some w from hop]
  case loadNarrow =>
    intro i k a ei c m hw hk1 hk2 hei hm
    have hc := wf i _ hw
    by_cases hi : i < n0
    · rw [ρx_old hi, kid hc.1 hi]
      exact pv.loadNarrow i k a ei c m (oldN hw hi) hk1 hk2 (oldN hei (lt_trans hc.2 hi)) hm
    · rw [newN hw (by omega)]
      simp only [nodeVal]
      rw [opq (u k) _ _ (.inr ⟨hk1, hk2⟩)]
      simp only [opqVal, show 279773184 ≤ k.val ∧ k.val - 279773184 < 256 from ⟨hk1, hk2⟩,
        and_self, if_true, hei]
      rw [show E.memAt c.val = some m from hm]

/-- **The extension is coherent** with the longer arena (`PathVal`): every new node is live, so
every new value node's word must represent its value (`hnv`). -/
theorem extend_pathVal (wf : Arena.WF A) (fu : FreshUnique A) (opq : OpqFree E) {old : WArena}
    (pre : old <+: A) (hn0 : old.length = n0) (pv : PathVal old E ρ)
    (hnv : ∀ i w, n0 ≤ i → A[i]? = some w → isValueNode w = true →
      ∃ t v, E.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E.view t (fv i) v) :
    PathVal A (Ex A n0 E ρ φ fv flv) (ρx A n0 E ρ φ fv flv) :=
  extend_pathVal_live (Ex A n0 E ρ φ fv flv).live wf fu opq pre hn0 pv
    (fun i h hi => h.resolve_right (by omega)) (fun i w _ => hnv i w)

/-- **No new value node**: the nodes appended past `old` are not value nodes (a target step:
`rebuild`, `reg_get`, `apply_writes` intern machine nodes and `Fresh` only). -/
def NoNewVal (old A : WArena) : Prop :=
  ∀ i w, old.length ≤ i → A[i]? = some w → isValueNode w = false

theorem NoNewVal.hnv {old : WArena} (h : NoNewVal old A) (hn0 : old.length = n0) :
    ∀ i w, n0 ≤ i → A[i]? = some w → isValueNode w = true →
      ∃ t v, E.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E.view t (fv i) v :=
  fun i w hi hw hv => by rw [h i w (by omega) hw] at hv; exact absurd hv (by decide)

theorem NoNewVal.left {old mid : WArena} (h : NoNewVal old A) (p : mid <+: A) :
    NoNewVal old mid := fun i w hi hw => by
  obtain ⟨t, rfl⟩ := p
  have hl : i < mid.length := (List.getElem?_eq_some_iff.mp hw).1
  exact h i w hi (by rw [List.getElem?_append_left hl]; exact hw)

theorem NoNewVal.right {old mid : WArena} (h : NoNewVal old A) (hl : old.length ≤ mid.length) :
    NoNewVal mid A := fun i w hi hw => h i w (le_trans hl hi) hw

/-- The two halves of a move inside a checked one (`a <+: b <+: c`). -/
theorem NoNewVal.split {a b : WArena} (h : NoNewVal a A) (p1 : a <+: b) (p2 : b <+: A) :
    NoNewVal a b ∧ NoNewVal b A := ⟨h.left p2, h.right p1.length_le⟩

/-- **The extension is coherent for flags** (`FlagsVal`). -/
theorem extend_flagsVal (wf : Arena.WF A) (opq : OpqFree E) {old : WArena} (pre : old <+: A)
    (hn0 : old.length = n0) (fvl : FlagsVal old ρ φ) :
    FlagsVal A (ρx A n0 E ρ φ fv flv) (φx A n0 E ρ φ fv flv) := by
  have oldN : ∀ {i w}, A[i]? = some w → i < n0 → old[i]? = some w := fun {i w} hw hi => by
    rw [← old_at pre (by omega)]; exact hw
  have kid : ∀ {c i : Nat}, c < i → i < n0 → ρx A n0 E ρ φ fv flv c = ρ c :=
    fun hc hi => ρx_old (lt_trans hc hi)
  refine ⟨fun fl p q hw => ?_, fun fl p q hw => ?_, fun fl p q hw => ?_, fun i k ci fl c cond hw hk hci hc11 hcond => ?_⟩
  · have hc := wf fl _ hw
    by_cases hi : fl < n0
    · rw [φx_old hi, kid hc.1 hi, kid hc.2 hi]; exact fvl.sub fl p q (oldN hw hi)
    · unfold φx phiOf; rw [if_neg hi, hw]
  · have hc := wf fl _ hw
    by_cases hi : fl < n0
    · rw [φx_old hi, kid hc.1 hi, kid hc.2 hi]; exact fvl.add fl p q (oldN hw hi)
    · unfold φx phiOf; rw [if_neg hi, hw]
  · have hc := wf fl _ hw
    by_cases hi : fl < n0
    · rw [φx_old hi, kid hc.1 hi, kid hc.2 hi]; exact fvl.mul fl p q (oldN hw hi)
    · unfold φx phiOf; rw [if_neg hi, hw]
  · have hc := wf i _ hw
    by_cases hi : i < n0
    · rw [ρx_old hi, φx_old (lt_trans hc.2 hi)]
      exact fvl.cond i k ci fl c cond (oldN hw hi) hk (oldN hci (lt_trans hc.1 hi)) hc11 hcond
    · rw [ρx_new wf (by omega), hw]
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

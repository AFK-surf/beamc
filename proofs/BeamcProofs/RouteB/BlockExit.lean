import BeamcProofs.RouteB.BlockPair
import BeamcProofs.Opt.FullPassSound.Gvn.VerifierDefinitions
import BeamcProofs.Opt.Preserve.DefSite
import BeamcProofs.RouteB.Dominance

/-!
# Route B: the registers at a side exit

When both sides of a VALID block leave segment `j` through the same side exit (`seg_exit_eq`),
`f` leaves at its first failing row `kf` and `g` at its own first failing row `kg`; the two rows
differ in general, and so do the values each side has defined by then.

* **Environments along the block.** Single assignment within the block (`UniqRows`, from the
  function's `Nodup` definitions) makes the validator's environment monotone: a row defining `v`
  fixes its symbol for the rest of the block (`env_float_def`, `env_keep`, `env_none`).
* **Both sides agree at segment boundaries** on old values (`seg_start_agree`): within a segment
  `f` and `g` define the same old values with the same symbols (`segDefs`, `segNew`), and
  barriers define the same values with the same fresh symbols (`barPair`).
* **Both sides agree at the exit rows** on an old value whose definitions in the block come
  before each side's exit row (`exit_env_eq`), hence on its register, given the invariants at the
  exit rows (`seg_run_exit`) and agreement at the block's entry (`exit_regs_agree_of_before`).
* **Which values that covers.** A value live-in at the exit block on both sides is defined in a
  reachable block only before the exit row (`exit_live_before`, from `RouteB/Dominance.lean`),
  so its registers agree at the exit (`exit_live_regs_agree`). A floating row leaving through
  its side exit is the verifier's edge (`float_sideExit`).
-/

namespace BeamcProofs.RouteB

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)

variable {ar : Arena} {f : ssa.SsaFunction} {rows : List ssa.SsaInstr} {term : ssa.SsaTerm}

open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierDestinations_eq)

/-! ## The block-local environment along the rows -/

theorem setEnv_other {e : Nat → Option Nat} {d : ssa.ValId} {s v : Nat} (h : d.val ≠ v) :
    setEnv f e d s v = e v := by
  unfold setEnv
  split
  · exact Function.update_of_ne (Ne.symm h) _ _
  · rfl

theorem setEnv_self {e : Nat → Option Nat} {d : ssa.ValId} {s : Nat}
    (h : d.val < f.val_types.val.length) : setEnv f e d s d.val = some s := by
  simp only [setEnv, if_pos h, Function.update_self]

theorem setEnv_ne_none {e : Nat → Option Nat} {d : ssa.ValId} {s v : Nat} (h : e v ≠ none) :
    setEnv f e d s v ≠ none := by
  unfold setEnv
  split
  · by_cases hv : v = d.val
    · subst hv; simp
    · rw [Function.update_of_ne hv]; exact h
  · exact h

theorem foldl_setEnv_other (F : Nat → Nat) {v : Nat} :
    ∀ (L : List (ssa.ValId × Nat)) (e : Nat → Option Nat), (∀ p ∈ L, p.1.val ≠ v) →
      (L.foldl (fun e p => setEnv f e p.1 (F p.2)) e) v = e v
  | [], _, _ => rfl
  | p :: L, e, h => by
    rw [List.foldl_cons, foldl_setEnv_other F L _ (fun q m => h q (List.mem_cons_of_mem _ m)),
      setEnv_other (h p List.mem_cons_self)]

theorem foldl_setEnv_ne_none (F : Nat → Nat) {v : Nat} :
    ∀ (L : List (ssa.ValId × Nat)) (e : Nat → Option Nat), e v ≠ none →
      (L.foldl (fun e p => setEnv f e p.1 (F p.2)) e) v ≠ none
  | [], _, h => h
  | _ :: L, _, h => foldl_setEnv_ne_none F L _ (setEnv_ne_none h)

theorem foldl_setEnv_mem (F : Nat → Nat) {v : Nat} (hv : v < f.val_types.val.length) :
    ∀ (L : List (ssa.ValId × Nat)) (e : Nat → Option Nat), (∃ p ∈ L, p.1.val = v) →
      (L.foldl (fun e p => setEnv f e p.1 (F p.2)) e) v ≠ none
  | [], _, ⟨_, m, _⟩ => absurd m List.not_mem_nil
  | p :: L, e, ⟨q, m, hq⟩ => by
    rw [List.foldl_cons]
    by_cases hp : p.1.val = v
    · apply foldl_setEnv_ne_none
      subst hp
      rw [setEnv_self hv]; simp
    · rcases List.mem_cons.mp m with rfl | m'
      · exact absurd hq hp
      · exact foldl_setEnv_mem F hv L _ ⟨q, m', hq⟩

theorem mem_zipIdx_fst {l : List ssa.ValId} {p : ssa.ValId × Nat} (h : p ∈ l.zipIdx) : p.1 ∈ l := by
  obtain ⟨a, i⟩ := p
  exact List.fst_mem_of_mem_zipIdx h

/-- Every value `instrSym` defines is a destination of the row, and when it defines any, it
defines all of them. -/
theorem instrSym_defs_fst (ar : Arena) (f : ssa.SsaFunction) (ins : ssa.SsaInstr) (args : List Nat) :
    (instrSym ar f ins args).2.defs = [] ∨
      (instrSym ar f ins args).2.defs.map Prod.fst = verifierDestinations ins := by
  cases ins
  case CallDirect dsts callee cargs exc =>
    simp only [instrSym, InstrSym.other]
    split
    · exact Or.inl rfl
    · right; simp [verifierDestinations, List.map_map, Function.comp_def]
  all_goals simp only [instrSym, pureDef, InstrSym.other]
  all_goals (repeat' split)
  all_goals simp [verifierDestinations]

/-- A floating row defines exactly the value of its symbolic result. -/
theorem float_defs (run : SideRun ar f rows term) {k : Nat} (hk : k < rows.length)
    (hfl : isFloating f rows[k] = true) {d : ssa.ValId} {s : Nat} (hd : (run.res k).defs = [(d, s)]) :
    run.defs k = [d] := by
  obtain ⟨call, -, -⟩ := run.float k hk hfl
  obtain ⟨pre, -, -, -, hr⟩ := call
  obtain ⟨ds, hds, hval⟩ := run.defsOk k hk
  rw [← hval, ← verifierDestinations_eq hds]
  rcases instrSym_defs_fst pre f rows[k] (run.args k) with h | h
  · rw [hr, hd] at h; cases h
  · rw [← h, hr, hd]; rfl

/-- No row before `k` defines `v`: the environment has nothing for it. -/
theorem env_none (run : SideRun ar f rows term) {v : Nat} :
    ∀ k, k ≤ rows.length → (∀ k', k' < k → ∀ d ∈ run.defs k', d.val ≠ v) → run.env k v = none
  | 0, _, _ => run.envStart v
  | k + 1, hk, h => by
    have ih := env_none run k (by omega) (fun k' lt => h k' (by omega))
    have hk' : k < rows.length := by omega
    cases hfl : isFloating f rows[k] with
    | true =>
      obtain ⟨-, -, d, s, hd, -, henv⟩ := run.float k hk' hfl
      rw [henv, setEnv_other ?_, ih]
      exact h k (by omega) d (by rw [float_defs run hk' hfl hd]; exact List.mem_singleton_self _)
    | false =>
      have hbar : k ∈ run.bars := (run.barsIff k hk').mpr hfl
      rw [run.barEnv k hbar, foldl_setEnv_other _ _ _ (fun p m => h k (by omega) p.1 (mem_zipIdx_fst m)), ih]

/-- Once the environment has `v`, rows that do not define it keep its symbol. -/
theorem env_keep (run : SideRun ar f rows term) {v : Nat} {k₀ : Nat} :
    ∀ n, k₀ + n ≤ rows.length → (∀ k', k₀ ≤ k' → k' < k₀ + n → ∀ d ∈ run.defs k', d.val ≠ v) →
      run.env (k₀ + n) v = run.env k₀ v
  | 0, _, _ => rfl
  | n + 1, hk, h => by
    have ih := env_keep run n (by omega) (fun k' lo hi => h k' lo (by omega))
    have hk' : k₀ + n < rows.length := by omega
    rw [show k₀ + (n + 1) = (k₀ + n) + 1 by omega]
    cases hfl : isFloating f rows[k₀ + n] with
    | true =>
      obtain ⟨-, -, d, s, hd, -, henv⟩ := run.float _ hk' hfl
      rw [henv, setEnv_other ?_, ih]
      exact h (k₀ + n) (by omega) (by omega) d (by rw [float_defs run hk' hfl hd]; exact List.mem_singleton_self _)
    | false =>
      have hbar : k₀ + n ∈ run.bars := (run.barsIff _ hk').mpr hfl
      rw [run.barEnv _ hbar,
        foldl_setEnv_other _ _ _ (fun p m => h (k₀ + n) (by omega) (by omega) p.1 (mem_zipIdx_fst m)), ih]

/-- The row defining an old value puts it in the environment. -/
theorem env_def (run : SideRun ar f rows term) {k : Nat} (hk : k < rows.length)
    {v : ssa.ValId} (hv : v.val < f.val_types.val.length) (mem : v ∈ run.defs k) :
    run.env (k + 1) v.val ≠ none := by
  cases hfl : isFloating f rows[k] with
  | true =>
    obtain ⟨-, -, d, s, hd, -, henv⟩ := run.float k hk hfl
    rw [float_defs run hk hfl hd, List.mem_singleton] at mem
    subst mem
    rw [henv, setEnv_self hv]; simp
  | false =>
    have hbar : k ∈ run.bars := (run.barsIff k hk).mpr hfl
    rw [run.barEnv k hbar]
    obtain ⟨i, hi⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨hlt, he⟩ := hi
    exact foldl_setEnv_mem _ hv _ _ ⟨(v, i), List.mk_mem_zipIdx_iff_getElem?.mpr (by
      rw [List.getElem?_eq_getElem hlt, he]), rfl⟩

/-- Single assignment within the block: no value is a destination of two rows. -/
def UniqRows (run : SideRun ar f rows term) : Prop :=
  ∀ k k' (v : ssa.ValId), k < rows.length → k' < rows.length → v ∈ run.defs k → v ∈ run.defs k' → k = k'

/-- A floating row that defines `v` with symbol `s` leaves it there for the rest of the block. -/
theorem env_float_def (run : SideRun ar f rows term) (uniq : UniqRows run) {i : Nat}
    (hi : i < rows.length) (hfl : isFloating f rows[i] = true) {v : ssa.ValId} {s : Nat}
    (hd : (run.res i).defs = [(v, s)]) (hv : v.val < f.val_types.val.length)
    {k : Nat} (lo : i < k) (hk : k ≤ rows.length) : run.env k v.val = some s := by
  obtain ⟨-, -, d, s', hd', -, henv⟩ := run.float i hi hfl
  rw [hd] at hd'
  obtain ⟨rfl, rfl⟩ : v = d ∧ s = s' := by simpa using hd'
  have h1 : run.env (i + 1) v.val = some s := by rw [henv, setEnv_self hv]
  have mem : v ∈ run.defs i := by rw [float_defs run hi hfl hd]; exact List.mem_singleton_self _
  have := env_keep run (k₀ := i + 1) (v := v.val) (k - (i + 1)) (by omega) (by
    intro k' a b d hdk hdv
    have : d = v := UScalar.eq_of_val_eq hdv
    subst this
    have := uniq k' i d (by omega) hi hdk mem
    omega)
  rw [show i + 1 + (k - (i + 1)) = k by omega] at this
  rw [this, h1]

/-- The two sides' environments agree on old values at the start of segment `j`. -/
def SegStartAgree {g : ssa.SsaFunction} {zero : Slice ssa.ValId} {fb gb : ssa.SsaBlock}
    (c : BlockCert f g zero fb gb) (j : Nat) : Prop :=
  ∀ v, v < f.val_types.val.length → c.F.env (segStart c.F.bars j) v = c.G.env (segStart c.G.bars j) v

/-- A row of segment `j` defining an old value on the `g` side: `f` defines it in segment `j`. -/
theorem g_seg_def_in_f {g : ssa.SsaFunction} {zero : Slice ssa.ValId} {fb gb : ssa.SsaBlock}
    (c : BlockCert f g zero fb gb) {j : Nat} (hj : j ≤ c.F.bars.length) {i : Nat}
    (lo : segStart c.G.bars j ≤ i) (hi : i < c.G.segEnd j) (hig : i < gb.instrs.val.length)
    {v : ssa.ValId} (hv : v.val < f.val_types.val.length) (mem : v ∈ c.G.defs i) :
    ∃ k s, segStart c.F.bars j ≤ k ∧ k < c.F.segEnd j ∧ ∃ hk : k < fb.instrs.val.length,
      isFloating f fb.instrs.val[k] = true ∧ (c.F.res k).defs = [(v, s)] := by
  have hjG : j ≤ c.G.bars.length := c.barCount ▸ hj
  have hfl := seg_floating c.G hjG lo hi hig
  obtain ⟨-, -, d, s, hd, -, -⟩ := c.G.float i hig hfl
  have hdv : d = v := by
    have := float_defs c.G hig hfl hd
    rw [this, List.mem_singleton] at mem; exact mem.symm
  subst hdv
  have memSeg : i ∈ c.G.seg j := by
    unfold SideRun.seg segRows; rw [List.mem_range'_1]; exact ⟨lo, by unfold SideRun.segEnd at hi; omega⟩
  rcases c.segNew j hjG i memSeg hig d s hd with ⟨-, s', hs'⟩ | ⟨hge, -⟩
  · unfold SideRun.segDefs SideRun.seg segRows at hs'
    obtain ⟨k, hk, hks⟩ := List.mem_flatMap.mp hs'
    rw [List.mem_range'_1] at hk
    have hle := segEnd_le c.F j
    have hkl : k < fb.instrs.val.length := by unfold SideRun.segEnd at hle; omega
    have hflF := seg_floating c.F hj hk.1 (by unfold SideRun.segEnd; omega) hkl
    obtain ⟨-, -, d', s'', hd', -, -⟩ := c.F.float k hkl hflF
    rw [hd', List.mem_singleton] at hks
    obtain ⟨rfl, rfl⟩ : d = d' ∧ s' = s'' := by simpa using hks
    exact ⟨k, s', hk.1, by unfold SideRun.segEnd; omega, hkl, hflF, hd'⟩
  · omega

/-- **The environments agree on old values at the end of segment `j`** when they agree at its
start (single assignment on both sides). -/
theorem seg_end_agree {g : ssa.SsaFunction} {zero : Slice ssa.ValId} {fb gb : ssa.SsaBlock}
    (c : BlockCert f g zero fb gb) (uniqF : UniqRows c.F) {j : Nat} (hj : j ≤ c.F.bars.length)
    (start : SegStartAgree c j) :
    ∀ v, v < f.val_types.val.length → c.F.env (c.F.segEnd j) v = c.G.env (c.G.segEnd j) v := by
  intro v hv
  have hjG : j ≤ c.G.bars.length := c.barCount ▸ hj
  have hleF := segStart_le c.F hj
  have hleG := segStart_le c.G hjG
  have hendF := segEnd_le c.F j
  have hendG := segEnd_le c.G j
  by_cases defF : ∃ k, segStart c.F.bars j ≤ k ∧ k < c.F.segEnd j ∧ ∃ hk : k < fb.instrs.val.length,
      ∃ d ∈ c.F.defs k, d.val = v
  · obtain ⟨k, lo, hi, hk, d, hdm, hdv⟩ := defF
    have hfl := seg_floating c.F hj lo hi hk
    obtain ⟨-, -, d', s, hd, -, -⟩ := c.F.float k hk hfl
    rw [float_defs c.F hk hfl hd, List.mem_singleton] at hdm
    subst hdm
    have hdR : d.val < f.val_types.val.length := hdv ▸ hv
    rw [← hdv, env_float_def c.F uniqF hk hfl hd hdR (by omega) hendF]
    have memDefs : (d, s) ∈ c.F.segDefs j := by
      unfold SideRun.segDefs SideRun.seg segRows
      refine List.mem_flatMap.mpr ⟨k, ?_, by rw [hd]; exact List.mem_singleton_self _⟩
      rw [List.mem_range'_1]; exact ⟨lo, by unfold SideRun.segEnd at hi; omega⟩
    exact ((c.segDefs j hj d s memDefs).2).symm
  · have keepF := env_keep c.F (k₀ := segStart c.F.bars j) (v := v)
      (c.F.segEnd j - segStart c.F.bars j) (by omega) (by
        intro k' a b d hd hdv
        exact defF ⟨k', a, by omega, by omega, d, hd, hdv⟩)
    rw [show segStart c.F.bars j + (c.F.segEnd j - segStart c.F.bars j) = c.F.segEnd j by omega] at keepF
    have keepG := env_keep c.G (k₀ := segStart c.G.bars j) (v := v)
      (c.G.segEnd j - segStart c.G.bars j) (by omega) (by
        intro k' a b d hd hdv
        have hdR : d.val < f.val_types.val.length := hdv ▸ hv
        obtain ⟨k, s, lo, hi, hk, hfl, hds⟩ :=
          g_seg_def_in_f c hj a (by omega) (by omega) hdR hd
        exact defF ⟨k, lo, hi, hk, d, by rw [float_defs c.F hk hfl hds]; exact List.mem_singleton_self _, hdv⟩)
    rw [show segStart c.G.bars j + (c.G.segEnd j - segStart c.G.bars j) = c.G.segEnd j by omega] at keepG
    rw [keepF, keepG, start v hv]

/-- Two folds of `setEnv` over the same definitions with the same symbols agree on old values. -/
theorem foldl_setEnv_agree {g : ssa.SsaFunction} (lenLe : f.val_types.val.length ≤ g.val_types.val.length)
    (F F' : Nat → Nat) (hF : ∀ i, F i = F' i) {v : Nat} (hv : v < f.val_types.val.length) :
    ∀ (L : List (ssa.ValId × Nat)) (e e' : Nat → Option Nat), e v = e' v →
      (L.foldl (fun e p => setEnv f e p.1 (F p.2)) e) v = (L.foldl (fun e p => setEnv g e p.1 (F' p.2)) e') v
  | [], _, _, h => h
  | p :: L, e, e', h => by
    rw [List.foldl_cons, List.foldl_cons]
    apply foldl_setEnv_agree lenLe F F' hF hv L
    by_cases hp : p.1.val = v
    · rw [← hp, setEnv_self (by omega), setEnv_self (f := g) (by omega), hF]
    · rw [setEnv_other hp, setEnv_other hp, h]

/-- **Barrier `j` keeps the agreement**: from the end of segment `j` to the start of `j + 1`. -/
theorem bar_agree {g : ssa.SsaFunction} {zero : Slice ssa.ValId} {fb gb : ssa.SsaBlock}
    (c : BlockCert f g zero fb gb) (lenLe : f.val_types.val.length ≤ g.val_types.val.length)
    {j : Nat} (hj : j < c.F.bars.length)
    (endAgree : ∀ v, v < f.val_types.val.length → c.F.env (c.F.segEnd j) v = c.G.env (c.G.segEnd j) v) :
    SegStartAgree c (j + 1) := by
  intro v hv
  have hjG : j < c.G.bars.length := c.barCount ▸ hj
  have kf := c.F.barsLt _ (List.getElem_mem hj)
  have kg := c.G.barsLt _ (List.getElem_mem hjG)
  obtain ⟨-, hdefs, -, hfresh⟩ := c.barPair j hj hjG kf kg
  have sF : segStart c.F.bars (j + 1) = c.F.bars[j] + 1 := by
    simp [segStart, List.getElem?_eq_getElem hj]
  have sG : segStart c.G.bars (j + 1) = c.G.bars[j] + 1 := by
    simp [segStart, List.getElem?_eq_getElem hjG]
  have eF : c.F.segEnd j = c.F.bars[j] := by
    simp [SideRun.segEnd, RouteB.segEnd, List.getElem?_eq_getElem hj]
  have eG : c.G.segEnd j = c.G.bars[j] := by
    simp [SideRun.segEnd, RouteB.segEnd, List.getElem?_eq_getElem hjG]
  rw [sF, sG, c.F.barEnv _ (List.getElem_mem hj), c.G.barEnv _ (List.getElem_mem hjG), hdefs]
  apply foldl_setEnv_agree lenLe _ _ (fun i => (hfresh i).2) hv
  rw [← eF, ← eG]; exact endAgree v hv

/-- **The environments agree on old values at the start of every segment.** -/
theorem seg_start_agree {g : ssa.SsaFunction} {zero : Slice ssa.ValId} {fb gb : ssa.SsaBlock}
    (c : BlockCert f g zero fb gb) (lenLe : f.val_types.val.length ≤ g.val_types.val.length)
    (uniqF : UniqRows c.F) :
    ∀ j, j ≤ c.F.bars.length → SegStartAgree c j
  | 0, _ => by
    intro v _
    simp [segStart, c.F.envStart, c.G.envStart]
  | j + 1, hj =>
    bar_agree c lenLe (by omega)
      (seg_end_agree c uniqF (by omega) (seg_start_agree c lenLe uniqF j (by omega)))

/-- Rows `a, …, k - 1` do not define `v`: the environment keeps it. -/
theorem env_keep_range (run : SideRun ar f rows term) {v : Nat} {a k : Nat} (hak : a ≤ k)
    (hk : k ≤ rows.length) (none_ : ∀ i, a ≤ i → i < k → ∀ d ∈ run.defs i, d.val ≠ v) :
    run.env k v = run.env a v := by
  have := env_keep run (k₀ := a) (v := v) (k - a) (by omega) (fun i lo hi => none_ i lo (by omega))
  rwa [show a + (k - a) = k by omega] at this

/-- An environment entry comes from some earlier row defining the value. -/
theorem env_some_def (run : SideRun ar f rows term) {v : Nat} {k : Nat} (hk : k ≤ rows.length)
    (h : run.env k v ≠ none) : ∃ i, i < k ∧ ∃ d ∈ run.defs i, d.val = v := by
  by_contra hne
  exact h (env_none run k hk (fun i lt d hd hdv => hne ⟨i, lt, d, hd, hdv⟩))

/-- **The environments agree on an old value at the two exit rows** of segment `j`, provided
every row defining it on either side comes before that side's exit row (the dominance step,
`avail_same_block_before`). -/
theorem exit_env_eq {g : ssa.SsaFunction} {zero : Slice ssa.ValId} {fb gb : ssa.SsaBlock}
    (c : BlockCert f g zero fb gb) (lenLe : f.val_types.val.length ≤ g.val_types.val.length)
    (uniqF : UniqRows c.F) (uniqG : UniqRows c.G) {j : Nat} (hj : j ≤ c.F.bars.length)
    {kf kg : Nat} (loF : segStart c.F.bars j ≤ kf) (hiF : kf ≤ c.F.segEnd j)
    (loG : segStart c.G.bars j ≤ kg) (hiG : kg ≤ c.G.segEnd j)
    {v : ssa.ValId} (hv : v.val < f.val_types.val.length)
    (availF : ∀ i, i < fb.instrs.val.length → v ∈ c.F.defs i → i < kf)
    (availG : ∀ i, i < gb.instrs.val.length → v ∈ c.G.defs i → i < kg) :
    c.F.env kf v.val = c.G.env kg v.val := by
  have hjG : j ≤ c.G.bars.length := c.barCount ▸ hj
  have hendF := segEnd_le c.F j
  have hendG := segEnd_le c.G j
  have hleF := segStart_le c.F hj
  have hleG := segStart_le c.G hjG
  by_cases defF : ∃ i, segStart c.F.bars j ≤ i ∧ i < c.F.segEnd j ∧ ∃ hi : i < fb.instrs.val.length,
      v ∈ c.F.defs i
  · obtain ⟨i, lo, hi, hil, mem⟩ := defF
    have hfl := seg_floating c.F hj lo hi hil
    obtain ⟨-, -, d, s, hd, -, -⟩ := c.F.float i hil hfl
    have hdv : d = v := by
      rw [float_defs c.F hil hfl hd, List.mem_singleton] at mem; exact mem.symm
    subst hdv
    have hik := availF i hil mem
    rw [env_float_def c.F uniqF hil hfl hd hv hik (by omega)]
    have memDefs : (d, s) ∈ c.F.segDefs j := by
      unfold SideRun.segDefs SideRun.seg segRows
      refine List.mem_flatMap.mpr ⟨i, ?_, by rw [hd]; exact List.mem_singleton_self _⟩
      rw [List.mem_range'_1]; exact ⟨lo, by unfold SideRun.segEnd at hi; omega⟩
    have hG := (c.segDefs j hj d s memDefs).2
    obtain ⟨ig, igLt, d', hd', hdv'⟩ := env_some_def c.G hendG (by rw [hG]; simp)
    have hdd : d' = d := UScalar.eq_of_val_eq hdv'
    subst hdd
    have igk := availG ig (by omega) hd'
    rw [← hG, env_keep_range c.G (v := d'.val) (a := kg) (k := c.G.segEnd j) hiG hendG (fun i lo hi e he hev => by
      have : e = d' := UScalar.eq_of_val_eq hev
      subst this
      have := uniqG i ig e (by omega) (by omega) he hd'
      omega)]
  · have keepF := env_keep_range c.F (v := v.val) loF (by omega) (fun i lo hi e he hev => by
      have : e = v := UScalar.eq_of_val_eq hev
      subst this
      exact defF ⟨i, lo, by omega, by omega, he⟩)
    have keepG := env_keep_range c.G (v := v.val) loG (by omega) (fun i lo hi e he hev => by
      have : e = v := UScalar.eq_of_val_eq hev
      subst this
      obtain ⟨k, s, klo, khi, hk, hfl, hds⟩ := g_seg_def_in_f c hj lo (by omega) (by omega) hv he
      exact defF ⟨k, klo, khi, hk, by rw [float_defs c.F hk hfl hds]; exact List.mem_singleton_self _⟩)
    rw [keepF, keepG, seg_start_agree c lenLe uniqF j hj v.val hv]

open BeamcProofs.Opt.Preserve (DefLoc DefinedAt definedAt_unique) in
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions) in
/-- A destination of row `k` of block `b` is defined there (`DefinedAt`). -/
theorem defs_definedAt {b : Nat} (hb : b < f.blocks.val.length)
    (run : SideRun ar f f.blocks.val[b].instrs.val term) {k : Nat}
    (hk : k < f.blocks.val[b].instrs.val.length) {v : ssa.ValId} (mem : v ∈ run.defs k) :
    DefinedAt f v.val (.instr b k) := by
  obtain ⟨ds, hds, hval⟩ := run.defsOk k hk
  rw [← hval, ← verifierDestinations_eq hds] at mem
  exact ⟨hb, hk, v, mem, rfl⟩

open BeamcProofs.Opt.Preserve (DefLoc DefinedAt definedAt_unique) in
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions) in
/-- Single assignment in the function gives single assignment in each block. -/
theorem uniqRows_of_nodup {b : Nat} (hb : b < f.blocks.val.length)
    (run : SideRun ar f f.blocks.val[b].instrs.val term)
    (nodup : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup) : UniqRows run := by
  intro k k' v hk hk' m m'
  have := definedAt_unique nodup (defs_definedAt hb run hk m) (defs_definedAt hb run hk' m')
  cases this; rfl

/-- How the two environments stand on an old value at the two exit rows: defined on both sides
with the same symbol, or on neither side. -/
def EnvAgree {f g : ssa.SsaFunction} {fr gr : List ssa.SsaInstr} {ft gt : ssa.SsaTerm}
    (F : SideRun ar f fr ft) (G : SideRun ar g gr gt) (kf kg v : Nat) : Prop :=
  (∃ s, F.env kf v = some s ∧ G.env kg v = some s) ∨ (F.env kf v = none ∧ G.env kg v = none)

/-- **The registers of an old value agree at the exit rows** when the environments agree on it
there and, if neither side has defined it, it agreed at the block's entry. -/
theorem exit_regs_agree {g : ssa.SsaFunction} {zero : Slice ssa.ValId} {fb gb : ssa.SsaBlock}
    (c : BlockCert f g zero fb gb) {entry : List ssa.ValId} {E : Env}
    {regs₀F regs₀G regsF regsG : RegFile} {kf kg : Nat}
    (lenLe : f.val_types.val.length ≤ g.val_types.val.length)
    (invF : SymInv c.F entry E regs₀F regsF kf) (invG : SymInv c.G entry E regs₀G regsG kg)
    {v : ssa.ValId} (inRange : v.val < f.val_types.val.length)
    (agree : EnvAgree c.F c.G kf kg v.val)
    (entryAgree : c.F.env kf v.val = none → regs₀F (slot entry v) = regs₀G (slot entry v)) :
    regsF (slot entry v) = regsG (slot entry v) := by
  rcases agree with ⟨s, hF, hG⟩ | ⟨hF, hG⟩
  · rw [invF.defined v s inRange hF, invG.defined v s (by omega) hG]
  · rw [invF.carried v inRange hF, invG.carried v (by omega) hG, entryAgree hF]


open BeamcProofs.Opt.Preserve (DefinedAt) in
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions) in
/-- **The registers at a common side exit.** Both sides of block `b` leave segment `j`, `f` at row
`kf` and `g` at row `kg`, with their symbolic invariants. An old value whose definitions in block
`b` come before the exit row on each side (what `avail_same_block_before` gives for a value
live-in at the exit block, on each side) holds the same register on both sides, provided it
agreed at the block's entry. -/
theorem exit_regs_agree_of_before {g : ssa.SsaFunction} {zero : Slice ssa.ValId} {b : Nat}
    (hbf : b < f.blocks.val.length) (hbg : b < g.blocks.val.length)
    (c : BlockCert f g zero f.blocks.val[b] g.blocks.val[b])
    (lenLe : f.val_types.val.length ≤ g.val_types.val.length)
    (nodupF : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (nodupG : (g.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    {j : Nat} (hj : j ≤ c.F.bars.length) {kf kg : Nat}
    (loF : segStart c.F.bars j ≤ kf) (hiF : kf ≤ c.F.segEnd j)
    (loG : segStart c.G.bars j ≤ kg) (hiG : kg ≤ c.G.segEnd j)
    {entry : List ssa.ValId} {E : Env} {regs₀F regs₀G regsF regsG : RegFile}
    (invF : SymInv c.F entry E regs₀F regsF kf) (invG : SymInv c.G entry E regs₀G regsG kg)
    {v : ssa.ValId} (hv : v.val < f.val_types.val.length)
    (beforeF : ∀ i, DefinedAt f v.val (.instr b i) → i < kf)
    (beforeG : ∀ i, DefinedAt g v.val (.instr b i) → i < kg)
    (entryAgree : regs₀F (slot entry v) = regs₀G (slot entry v)) :
    regsF (slot entry v) = regsG (slot entry v) := by
  have henv := exit_env_eq c lenLe (uniqRows_of_nodup hbf c.F nodupF) (uniqRows_of_nodup hbg c.G nodupG)
    hj loF hiF loG hiG hv
    (fun i hi m => beforeF i (defs_definedAt hbf c.F hi m))
    (fun i hi m => beforeG i (defs_definedAt hbg c.G hi m))
  apply exit_regs_agree c lenLe invF invG hv _ (fun _ => entryAgree)
  cases h : c.F.env kf v.val with
  | none => exact Or.inr ⟨h, by rw [← henv, h]⟩
  | some s => exact Or.inl ⟨s, h, by rw [← henv, h]⟩


/-! ## From liveness at the exit block to row order (`RouteB/Dominance.lean`) -/

section Live

open BeamcProofs.Ssa BeamcProofs.Opt.Preserve

/-- `instrSym`'s exit is the row's verifier edge. -/
theorem instrSym_exit_edge (ar : Arena) (f : ssa.SsaFunction) (ins : ssa.SsaInstr) (args : List Nat)
    {t : ssa.BlockId} (h : (instrSym ar f ins args).2.exit = some t) : edgeOf ins = some t := by
  cases ins <;> simp only [instrSym, pureDef, InstrSym.other] at h
  all_goals (repeat' split at h)
  all_goals simp_all [edgeOf]

/-- A floating row that leaves through its side exit is a verifier `SideExit`. -/
theorem float_sideExit {b : Nat} (hb : b < f.blocks.val.length)
    (run : SideRun ar f f.blocks.val[b].instrs.val term) {k : Nat}
    (hk : k < f.blocks.val[b].instrs.val.length) (hfl : isFloating f f.blocks.val[b].instrs.val[k] = true)
    {t : ssa.BlockId} (hexit : (run.res k).exit = some t) : SideExit f b k t.val := by
  obtain ⟨⟨pre, -, -, -, hr⟩, -, -⟩ := run.float k hk hfl
  exact ⟨hb, hk, t, instrSym_exit_edge pre f _ _ (by rw [hr]; exact hexit), rfl⟩

/-- **A value live-in at the exit block is defined in block `b` only before the exit row**
(for a reachable block `b`). -/
theorem exit_live_before (h : VerifiedFacts f) {G : ssa.verify.SegGraph}
    (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val) {b r E : Nat}
    {v : ssa.ValId} (ex : ExitAt f b r E) (reach : ∃ w, SegmentWalk G (blockBase f b) w)
    (live : LiveIn f G E v) : ∀ i, DefinedAt f v.val (.instr b i) → i < r := by
  have hb : b < f.blocks.val.length := by rcases ex with ⟨hb, _⟩ | ⟨_, hb, _⟩ <;> exact hb
  have hr : r ≤ (blockRows f b).length := by
    rcases ex with ⟨_, hr, _⟩ | ⟨hr, _⟩
    · rw [blockRows_eq hb]; omega
    · omega
  intro i d
  exact avail_same_block_before h run rows hb hr reach (exit_reads_available h run rows ex live) d

/-- **The registers at a common exit, for values live-in at the exit block.** Both sides of a
reachable block `b` leave segment `j` to the same block `E`, `f` at row `kf`, `g` at row `kg`.
Every old value live-in at `E` on both sides that agreed at `b`'s entry holds the same register
on both sides at the exit. -/
theorem exit_live_regs_agree {g : ssa.SsaFunction} {zero : Slice ssa.ValId} {b : Nat}
    (hbf : b < f.blocks.val.length) (hbg : b < g.blocks.val.length)
    (c : BlockCert f g zero f.blocks.val[b] g.blocks.val[b])
    (lenLe : f.val_types.val.length ≤ g.val_types.val.length)
    (hf : VerifiedFacts f) (hg : VerifiedFacts g) {Gf Gg : ssa.verify.SegGraph}
    (runF : ssa.verify.build_segments f = ok Gf) (runG : ssa.verify.build_segments g = ok Gg)
    (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val)
    (reachF : ∃ w, SegmentWalk Gf (blockBase f b) w) (reachG : ∃ w, SegmentWalk Gg (blockBase g b) w)
    {j : Nat} (hj : j ≤ c.F.bars.length) {kf kg E : Nat}
    (loF : segStart c.F.bars j ≤ kf) (hiF : kf ≤ c.F.segEnd j)
    (loG : segStart c.G.bars j ≤ kg) (hiG : kg ≤ c.G.segEnd j)
    (exF : ExitAt f b kf E) (exG : ExitAt g b kg E)
    {entry : List ssa.ValId} {Env' : Env} {regs₀F regs₀G regsF regsG : RegFile}
    (invF : SymInv c.F entry Env' regs₀F regsF kf) (invG : SymInv c.G entry Env' regs₀G regsG kg)
    {v : ssa.ValId} (hv : v.val < f.val_types.val.length)
    (liveF : LiveIn f Gf E v) (liveG : LiveIn g Gg E v)
    (entryAgree : regs₀F (Opt.Extracted.CoreToFullSsa.slot entry v) = regs₀G (Opt.Extracted.CoreToFullSsa.slot entry v)) :
    regsF (Opt.Extracted.CoreToFullSsa.slot entry v) = regsG (Opt.Extracted.CoreToFullSsa.slot entry v) :=
  exit_regs_agree_of_before hbf hbg c lenLe (nodup_of_verified hf rowsF) (nodup_of_verified hg rowsG)
    hj loF hiF loG hiG invF invG hv
    (exit_live_before hf runF rowsF exF reachF liveF) (exit_live_before hg runG rowsG exG reachG liveG)
    entryAgree

end Live

end BeamcProofs.RouteB

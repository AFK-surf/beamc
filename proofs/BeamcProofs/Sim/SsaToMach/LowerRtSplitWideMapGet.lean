/-
L1: the two-pass chain of a wide `MapGetElements` (`split_map_get_elements`) satisfies
`Chain.Contract`.

With `C` key chunks and `L = C - 1` leading ones, the rows are
1. the leading chunks `j < L`, each reading the map and its keys into fresh temporaries;
2. the last chunk, into its own destinations: the last row that can fail (`w = L`);
3. the leading chunks again, now into their destinations.

No row writes a slot that a row reads (the temporaries are fresh, the destinations are not
operands: `wide_map_gets_unaliased`), so every row computes its chunk's lookup on the values the
wide row reads. A lookup chunk either returns one value per key or fails with `badarg`, keeping the
process and emitting nothing; the wide row's lookup is the chunks' lookups concatenated
(`getMapElements_chunks`), so it fails exactly at the first failing chunk, and once every chunk
has succeeded the rows of pass 3 succeed too and leave each destination with the wide row's value.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideKinds

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.MapGet

open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Sim.SsaToMach.StackMapCheck.LiveStep (Agree)
open Chain

open private evalIndependent mapGetMany mapGet from BeamcProofs.Spec.FullPrim

variable {World : Type}

/-! ### Lists -/

theorem mapM_len {α β : Type _} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length
  | [], r, h => by simp at h; subst h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp [ha, hl] at h
        subst h
        simp [mapM_len hl]

theorem lookup_none_of {α : Type _} {x : Nat} : ∀ {l : List (Nat × α)}, (∀ p ∈ l, p.1 ≠ x) →
    l.lookup x = none
  | [], _ => rfl
  | (a, b) :: l, h => by
    have ne : (x == a) = false := by
      have := h (a, b) List.mem_cons_self
      simp only [beq_eq_false_iff_ne]
      exact fun e => this e.symm
    simp only [List.lookup_cons, ne]
    exact lookup_none_of fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- Writing pairs with distinct slots: a slot holds its pair's value, any other slot is kept. -/
theorem foldl_write : ∀ (ps : List (Nat × FullVal)) (regs : RegFile) (x : Nat),
    (ps.map Prod.fst).Nodup →
    (ps.foldl (fun v (p : Nat × FullVal) => v.write p.1 p.2) regs) x =
      match ps.lookup x with
      | some v => some v
      | none => regs x
  | [], regs, x, _ => by simp
  | (s, a) :: rest, regs, x, nd => by
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [List.foldl_cons]
    rw [foldl_write rest (regs.write s a) x nd.2]
    simp only [List.lookup_cons]
    by_cases hx : x = s
    · subst hx
      have : rest.lookup x = none :=
        lookup_none_of fun p hp e => nd.1 (List.mem_map.mpr ⟨p, hp, e⟩)
      simp [this, RegFile.write]
    · have hne : (x == s) = false := by simpa using hx
      simp only [hne]
      cases rest.lookup x <;> simp [RegFile.write, Ne.symm hx]

theorem bindResults_eq {regs : RegFile} {ds : List Nat} {vs : List FullVal}
    (len : ds.length = vs.length) :
    bindResults regs ds vs = some ((ds.zip vs).foldl (fun v (p : Nat × FullVal) => v.write p.1 p.2) regs) := by
  simp [bindResults, len]

/-! ### The lookup of one chunk -/

/-- A lookup chunk returns one value per key or fails, keeping the process and the trace. -/
theorem mg_eval (runtime : Runtime World) (m : Nat) (p : Process World) (mv : FullVal)
    (ks : List FullVal) :
    (∃ vs, Prim.eval runtime m p .getMapElements (mv :: ks) = .values vs p [] ∧
      vs.length = ks.length) ∨
    (∃ e, Prim.eval runtime m p .getMapElements (mv :: ks) = .failed e p []) := by
  cases mv
  case map entries =>
    simp only [Prim.eval, evalIndependent, mapGetMany]
    cases h : ks.mapM (mapGet entries) with
    | none =>
      cases ks.find? (fun k => (mapGet entries k).isNone) <;> exact .inr ⟨_, rfl⟩
    | some vs => exact .inl ⟨vs, rfl, mapM_len h⟩
  all_goals exact .inr ⟨_, by simp [Prim.eval, evalIndependent, mapGetMany]; rfl⟩

/-! ### The chain -/

/-- The two-pass split of a wide lookup: key chunk `j` with destinations `dsts j`, the leading
chunks with temporaries `temps j`. -/
structure MGChain where
  map : Operand
  keys : List (List Operand)
  dsts : List (List Nat)
  temps : List (List Nat)
  fb : Option Nat

namespace MGChain

variable (c : MGChain)

def C : Nat := c.keys.length
def L : Nat := c.C - 1
def key (j : Nat) : List Operand := c.keys.getD j []
def dst (j : Nat) : List Nat := c.dsts.getD j []
def tmp (j : Nat) : List Nat := c.temps.getD j []
def row (ks : List Operand) (ds : List Nat) : PrimBlock := ⟨.getMapElements, c.map :: ks, ds, c.fb⟩

/-- Pass 1, the last chunk, pass 2. -/
def rows : List PrimBlock :=
  (List.range c.L).map (fun j => c.row (c.key j) (c.tmp j)) ++ [c.row (c.key c.L) (c.dst c.L)] ++
    (List.range c.L).map (fun j => c.row (c.key j) (c.dst j))

def wide : PrimBlock := ⟨.getMapElements, c.map :: c.keys.flatten, c.dsts.flatten, c.fb⟩

def fresh (r : Nat) : Prop := r ∈ c.temps.flatten

/-- The chunk a row looks up (`rows[i]` reads chunk `chunkOf i`). -/
def chunkOf (i : Nat) : Nat := if i ≤ c.L then i else i - c.L - 1

/-- The slots row `i` writes. -/
def outOf (i : Nat) : List Nat := if i < c.L then c.tmp i else c.dst (c.chunkOf i)

structure WF : Prop where
  pos : 0 < c.C
  dsts_len : c.dsts.length = c.C
  temps_len : c.temps.length = c.L
  dst_len : ∀ j < c.C, (c.dst j).length = (c.key j).length
  tmp_len : ∀ j < c.L, (c.tmp j).length = (c.key j).length
  dsts_nodup : c.dsts.flatten.Nodup
  temps_nodup : c.temps.flatten.Nodup
  dst_fresh : ∀ r ∈ c.dsts.flatten, r ∉ c.temps.flatten
  /-- No operand reads a temporary or a destination. -/
  reads : ∀ o ∈ c.map :: c.keys.flatten, ∀ s, o = .param (s + 1) → s ∉ c.temps.flatten ∧ s ∉ c.dsts.flatten

variable {c}

theorem rows_length : c.rows.length = 2 * c.L + 1 := by simp [rows]; omega

theorem rows_getElem {i : Nat} (h : i < c.rows.length) :
    c.rows[i] = c.row (c.key (c.chunkOf i)) (c.outOf i) := by
  simp only [rows, chunkOf, outOf]
  rw [rows_length] at h
  by_cases h1 : i < c.L
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp [h1, Nat.le_of_lt h1]
  · by_cases h2 : i = c.L
    · subst h2
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      have : ¬ i ≤ c.L := by omega
      simp [h1, this]
      congr 2 <;> omega

/-- The keys of chunk `j` are among the wide row's operands. -/
theorem key_sub {j : Nat} (hj : j < c.C) {o : Operand} (ho : o ∈ c.key j) :
    o ∈ c.map :: c.keys.flatten := by
  refine List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨c.key j, ?_, ho⟩)
  simp only [key]
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem _

theorem chunkOf_lt (wf : c.WF) {i : Nat} (hi : i < 2 * c.L + 1) : c.chunkOf i < c.C := by
  have := wf.pos
  unfold chunkOf L at *
  by_cases h : i ≤ c.C - 1
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem outOf_sub (wf : c.WF) {i : Nat} (hi : i < 2 * c.L + 1) {x : Nat} (hx : x ∈ c.outOf i) :
    (i < c.L ∧ c.fresh x) ∨ (c.L ≤ i ∧ x ∈ c.dsts.flatten) := by
  simp only [outOf] at hx
  split at hx
  · rename_i h
    refine .inl ⟨h, List.mem_flatten.mpr ⟨c.tmp i, ?_, hx⟩⟩
    simp only [tmp]
    rw [List.getD_eq_getElem _ _ (by rw [wf.temps_len]; exact h)]
    exact List.getElem_mem _
  · rename_i h
    refine .inr ⟨by omega, List.mem_flatten.mpr ⟨c.dst (c.chunkOf i), ?_, hx⟩⟩
    simp only [dst]
    rw [List.getD_eq_getElem _ _ (by rw [wf.dsts_len]; exact chunkOf_lt wf hi)]
    exact List.getElem_mem _

/-- An operand of the wide row reads the same from any file that agrees on every slot that is
neither a temporary nor a destination. -/
theorem read_same (wf : c.WF) {r1 r2 : RegFile}
    (agree : Agree (fun r => r ∉ c.temps.flatten ∧ r ∉ c.dsts.flatten) r1 r2)
    {o : Operand} (ho : o ∈ c.map :: c.keys.flatten) : o.read r1 = o.read r2 := by
  cases o with
  | param n =>
    cases n with
    | zero => rfl
    | succ s => exact agree s (wf.reads _ ho s rfl)
  | constant => rfl

/-! ### Running the rows -/

/-- The values chunk `j` reads, the map's value `mv` and what its lookup returns. -/
structure Reads (runtime : Runtime World) (m : Nat) (process : Process World) (regs : RegFile) where
  mv : FullVal
  kv : Nat → List FullVal
  hmv : c.map.read regs = some mv
  hkv : ∀ j < c.C, (c.key j).mapM (Operand.read regs) = some (kv j)

/-- A row on a file that agrees with `regs` off temporaries and destinations. -/
theorem row_step (wf : c.WF) {runtime : Runtime World} {m : Nat} {process : Process World}
    {regs regs' : RegFile} (rd : Reads (c := c) runtime m process regs)
    (agree : Agree (fun r => r ∉ c.temps.flatten ∧ r ∉ c.dsts.flatten) regs' regs)
    {i : Nat} (hi : i < 2 * c.L + 1) :
    primStep runtime m (c.row (c.key (c.chunkOf i)) (c.outOf i)) regs' process =
      match Prim.eval runtime m process .getMapElements (rd.mv :: rd.kv (c.chunkOf i)) with
      | .values vs p tr =>
        match bindResults regs' (c.outOf i) vs with
        | some r => .ok r p tr
        | none => .stuck
      | .failed e p tr => .fail e p tr
      | .malformed => .stuck := by
  have hj := chunkOf_lt wf hi
  have reads : (c.map :: c.key (c.chunkOf i)).mapM (Operand.read regs') =
      some (rd.mv :: rd.kv (c.chunkOf i)) := by
    have hm : c.map.read regs' = some rd.mv := by
      rw [read_same wf agree List.mem_cons_self]; exact rd.hmv
    have hk : (c.key (c.chunkOf i)).mapM (Operand.read regs') = some (rd.kv (c.chunkOf i)) := by
      rw [← rd.hkv _ hj]
      exact Kinds.Chain1.mapM_congr' fun o ho => read_same wf agree (key_sub hj ho)
    simp [List.mapM_cons, hm, hk]
  unfold primStep
  simp only [row]
  rw [reads]
  dsimp only
  cases Prim.eval runtime m process .getMapElements (rd.mv :: rd.kv (c.chunkOf i)) <;> rfl

/-- The result of row `i`: its chunk's lookup, bound to the row's slots (whose count is the
chunk's key count). -/
theorem row_result (wf : c.WF) {runtime : Runtime World} {m : Nat} {process : Process World}
    {regs regs' : RegFile} (rd : Reads (c := c) runtime m process regs)
    (agree : Agree (fun r => r ∉ c.temps.flatten ∧ r ∉ c.dsts.flatten) regs' regs)
    {i : Nat} (hi : i < c.rows.length) :
    (∃ vs, Prim.eval runtime m process .getMapElements (rd.mv :: rd.kv (c.chunkOf i)) =
        .values vs process [] ∧
      primStep runtime m c.rows[i] regs' process =
        .ok ((c.outOf i).zip vs |>.foldl (fun v (p : Nat × FullVal) => v.write p.1 p.2) regs')
          process []) ∨
    (∃ e, Prim.eval runtime m process .getMapElements (rd.mv :: rd.kv (c.chunkOf i)) =
        .failed e process [] ∧
      primStep runtime m c.rows[i] regs' process = .fail e process []) := by
  rw [rows_length] at hi
  rw [rows_getElem (by rw [rows_length]; exact hi), row_step wf rd agree hi]
  have hj := chunkOf_lt wf hi
  have klen : (rd.kv (c.chunkOf i)).length = (c.key (c.chunkOf i)).length := mapM_len (rd.hkv _ hj)
  have olen : (c.outOf i).length = (c.key (c.chunkOf i)).length := by
    simp only [outOf]
    split
    · rename_i h
      have : c.chunkOf i = i := by simp [chunkOf]; omega
      rw [this]; exact wf.tmp_len i h
    · exact wf.dst_len _ hj
  rcases mg_eval runtime m process rd.mv (rd.kv (c.chunkOf i)) with ⟨vs, h, vlen⟩ | ⟨e, h⟩
  · refine .inl ⟨vs, h, ?_⟩
    rw [h]
    simp only
    rw [bindResults_eq (by rw [olen, vlen, klen])]
  · refine .inr ⟨e, h, ?_⟩
    rw [h]

/-! ### Lookups -/

theorem lookup_of_mem {ds : List Nat} {vs : List FullVal} (len : ds.length = vs.length) {x : Nat}
    (hx : x ∈ ds) : ∃ v, (ds.zip vs).lookup x = some v := by
  induction ds generalizing vs with
  | nil => cases hx
  | cons d ds ih =>
    match vs, len with
    | v :: vs, len =>
      simp only [List.zip_cons_cons, List.lookup_cons]
      by_cases h : x = d
      · subst h; exact ⟨v, by simp⟩
      · have hne : (x == d) = false := by simpa using h
        simp only [hne]
        exact ih (by simpa using len) (by simpa [h] using hx)

theorem lookup_none {ds : List Nat} {vs : List FullVal} {x : Nat} (hx : x ∉ ds) :
    (ds.zip vs).lookup x = none := by
  exact lookup_none_of fun p hp e => hx (e ▸ (List.of_mem_zip hp).1)

theorem zip_map_fst {ds : List Nat} {vs : List FullVal} (len : ds.length = vs.length) :
    (ds.zip vs).map Prod.fst = ds := by
  rw [List.map_fst_zip]; omega

/-- A write of `ds` and `vs` (equal lengths, distinct slots), read back. -/
theorem write_read {regs : RegFile} {ds : List Nat} {vs : List FullVal} (len : ds.length = vs.length)
    (nd : ds.Nodup) (x : Nat) :
    ((ds.zip vs).foldl (fun v (p : Nat × FullVal) => v.write p.1 p.2) regs) x =
      if x ∈ ds then (ds.zip vs).lookup x else regs x := by
  rw [foldl_write _ _ _ (by rw [zip_map_fst len]; exact nd)]
  by_cases hx : x ∈ ds
  · obtain ⟨v, hv⟩ := lookup_of_mem len hx
    simp [hx, hv]
  · simp [hx, lookup_none hx]

/-- Lookup in concatenated chunks with distinct slots reads the chunk holding the slot. -/
theorem lookup_flatten : ∀ (dss : List (List Nat)) (vss : List (List FullVal)),
    dss.length = vss.length → (∀ j (h1 : j < dss.length) (h2 : j < vss.length), dss[j].length = vss[j].length) →
    dss.flatten.Nodup → ∀ j (h1 : j < dss.length) (h2 : j < vss.length) x, x ∈ dss[j] →
    (dss.flatten.zip vss.flatten).lookup x = (dss[j].zip vss[j]).lookup x
  | [], _, _, _, _, j, h1, _, _, _ => absurd h1 (by simp)
  | ds :: dss, [], len, _, _, _, _, _, _, _ => by simp at len
  | ds :: dss, vs :: vss, len, lens, nd, j, h1, h2, x, hx => by
    have l0 : ds.length = vs.length := lens 0 (by simp) (by simp)
    simp only [List.flatten_cons]
    rw [List.zip_append l0, List.lookup_append]
    rw [List.flatten_cons, List.nodup_append] at nd
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hx ⊢
      obtain ⟨v, hv⟩ := lookup_of_mem l0 hx
      rw [hv]; rfl
    | succ j =>
      simp only [List.getElem_cons_succ] at hx ⊢
      have notIn : x ∉ ds := by
        intro h
        exact nd.2.2 x h x (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hx⟩) rfl
      rw [lookup_none notIn]
      exact lookup_flatten dss vss (by simpa using len)
        (fun k a b => by
          have := lens (k + 1) (by simpa using a) (by simpa using b)
          simpa only [List.getElem_cons_succ] using this)
        nd.2.1 j (by simpa using h1) (by simpa using h2) x hx

/-! ### Lookups of chunks -/

theorem concatAll_values (runtime : Runtime World) (m : Nat) (process : Process World) (mv : FullVal) :
    ∀ (ks : List (List FullVal)) (vss : List (List FullVal)), ks.length = vss.length → 0 < ks.length →
      (∀ j (h1 : j < ks.length) (h2 : j < vss.length),
        Prim.eval runtime m process .getMapElements (mv :: ks[j]) = .values vss[j] process []) →
      concatAll runtime m process mv ks = .values vss.flatten process []
  | [], _, _, pos, _ => absurd pos (by simp)
  | [k], [vs], _, _, h => by
    have h0 := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    have bare : Prim.eval runtime m process .getMapElements (mv :: []) = .values [] process [] := by
      cases mv
      case map entries => simp [Prim.eval, evalIndependent, mapGetMany]
      all_goals simp [Prim.eval, evalIndependent, mapGetMany] at h0
    simp [concatAll, h0, bare, concat2]
  | k :: k2 :: ks, vs :: vss, len, _, h => by
    have h0 := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    have rest := concatAll_values runtime m process mv (k2 :: ks) vss (by simpa using len) (by simp)
      (fun j a b => by
        have := h (j + 1) (by simpa using a) (by simpa using b)
        simpa only [List.getElem_cons_succ] using this)
    simp only [concatAll] at rest ⊢
    rw [h0, rest]
    simp [concat2]
  | _ :: _ :: _, [], len, _, _ => by simp at len

theorem concatAll_fail (runtime : Runtime World) (m : Nat) (process : Process World) (mv : FullVal)
    (e : Exception) :
    ∀ (ks : List (List FullVal)) (i : Nat) (hi : i < ks.length),
      (∀ j (h : j < i), ∃ vs, Prim.eval runtime m process .getMapElements (mv :: ks[j]) = .values vs process []) →
      Prim.eval runtime m process .getMapElements (mv :: ks[i]) = .failed e process [] →
      concatAll runtime m process mv ks = .failed e process []
  | [], _, hi, _, _ => absurd hi (by simp)
  | k :: ks, 0, _, _, hf => by
    simp only [List.getElem_cons_zero] at hf
    simp only [concatAll, hf, concat2]
  | k :: ks, i + 1, hi, ok, hf => by
    obtain ⟨vs, h0⟩ := ok 0 (by omega)
    simp only [List.getElem_cons_zero] at h0
    simp only [List.getElem_cons_succ] at hf
    have rest := concatAll_fail runtime m process mv e ks i (by simpa using hi)
      (fun j h => by simpa using ok (j + 1) (by omega)) hf
    simp only [concatAll, h0, rest, concat2]

/-- A lookup on any operand list returns values or fails keeping the process and the trace, or
is malformed. -/
theorem mg_eval' (runtime : Runtime World) (m : Nat) (p : Process World) :
    ∀ args : List FullVal,
      (∃ vs, Prim.eval runtime m p .getMapElements args = .values vs p []) ∨
      (∃ e, Prim.eval runtime m p .getMapElements args = .failed e p []) ∨
      Prim.eval runtime m p .getMapElements args = .malformed
  | [] => .inr (.inr (by simp [Prim.eval, evalIndependent, mapGetMany]))
  | mv :: ks => by
    rcases mg_eval runtime m p mv ks with ⟨vs, h, _⟩ | ⟨e, h⟩
    · exact .inl ⟨vs, h⟩
    · exact .inr (.inl ⟨e, h⟩)

/-- Every lookup row's success is pure. -/
theorem row_trace {runtime : Runtime World} {m : Nat} {b : PrimBlock} (hop : b.op = .getMapElements)
    {regs regs' : RegFile} {process process' : Process World} {tr : Trace}
    (h : primStep runtime m b regs process = .ok regs' process' tr) :
    tr = [] ∧ process' = process := by
  unfold primStep at h
  rw [hop] at h
  cases hr : b.args.mapM (Operand.read regs) with
  | none => rw [hr] at h; cases h
  | some args =>
    rw [hr] at h
    simp only at h
    rcases mg_eval' runtime m process args with ⟨vs, he⟩ | ⟨e, he⟩ | he
    · rw [he] at h
      simp only at h
      split at h
      · cases h; exact ⟨rfl, rfl⟩
      · cases h
    · rw [he] at h; cases h
    · rw [he] at h; cases h

/-! ### Prefixes of the rows -/

theorem outOf_nodup (wf : c.WF) {i : Nat} (hi : i < 2 * c.L + 1) : (c.outOf i).Nodup := by
  simp only [outOf]
  split
  · rename_i h
    refine List.Sublist.nodup ?_ wf.temps_nodup
    simp only [tmp]
    rw [List.getD_eq_getElem _ _ (by rw [wf.temps_len]; exact h)]
    exact List.sublist_flatten_of_mem (List.getElem_mem _)
  · refine List.Sublist.nodup ?_ wf.dsts_nodup
    simp only [dst]
    rw [List.getD_eq_getElem _ _ (by rw [wf.dsts_len]; exact chunkOf_lt wf hi)]
    exact List.sublist_flatten_of_mem (List.getElem_mem _)

theorem outOf_len (wf : c.WF) {i : Nat} (hi : i < 2 * c.L + 1) :
    (c.outOf i).length = (c.key (c.chunkOf i)).length := by
  simp only [outOf]
  split
  · rename_i h
    have : c.chunkOf i = i := by simp [chunkOf]; omega
    rw [this]; exact wf.tmp_len i h
  · exact wf.dst_len _ (chunkOf_lt wf hi)

/-- After the first `i` rows: the process is kept, slots no row has written keep their value,
and a slot written last by row `j` holds row `j`'s chunk value. -/
theorem prefix_shape (wf : c.WF) {runtime : Runtime World} {m : Nat} {process : Process World}
    {regs : RegFile} (rd : Reads (c := c) runtime m process regs) :
    ∀ i ≤ 2 * c.L + 1, ∀ regs' process', Prefix runtime m c.rows i regs process regs' process' →
      process' = process ∧
      (∀ x, (∀ j < i, x ∉ c.outOf j) → regs' x = regs x) ∧
      (∀ j < i, ∃ vs, Prim.eval runtime m process .getMapElements (rd.mv :: rd.kv (c.chunkOf j)) =
          .values vs process [] ∧ vs.length = (c.outOf j).length ∧
        ∀ x ∈ c.outOf j, (∀ j', j < j' → j' < i → x ∉ c.outOf j') →
          regs' x = ((c.outOf j).zip vs).lookup x)
  | 0, _, regs', process', pre => by
    obtain ⟨h1, h2⟩ := pre.deterministic (Prefix.zero runtime m c.rows regs process)
    subst regs' process'
    exact ⟨rfl, fun _ _ => rfl, fun j h => absurd h (by omega)⟩
  | i + 1, hi, regs', process', pre => by
    have hlen : i < c.rows.length := by rw [rows_length]; omega
    obtain ⟨r1, p1, tr, pre1, step⟩ := pre.inv hlen
    obtain ⟨hp, keep, vals⟩ := prefix_shape wf rd i (by omega) r1 p1 pre1
    subst p1
    have agree : Agree (fun r => r ∉ c.temps.flatten ∧ r ∉ c.dsts.flatten) r1 regs := by
      intro x ⟨ht, hd⟩
      refine keep x fun j hj hx => ?_
      rcases outOf_sub wf (by omega) hx with ⟨_, hf⟩ | ⟨_, hd'⟩
      · exact ht hf
      · exact hd hd'
    rcases row_result wf rd agree hlen with ⟨vs, he, hs⟩ | ⟨e, _, hs⟩
    · rw [step] at hs
      simp only [RowResult.ok.injEq] at hs
      obtain ⟨h1, h2, h3⟩ := hs
      subst regs' process' tr
      have vlen : vs.length = (c.outOf i).length := by
        rcases mg_eval runtime m process rd.mv (rd.kv (c.chunkOf i)) with ⟨vs', he', l'⟩ | ⟨e', he'⟩
        · rw [he] at he'; cases he'
          rw [l', mapM_len (rd.hkv _ (chunkOf_lt wf (by omega))), outOf_len wf (by omega)]
        · rw [he] at he'; cases he'
      have rd' := write_read (regs := r1) vlen.symm (outOf_nodup wf (by omega))
      refine ⟨rfl, fun x hx => ?_, fun j hj => ?_⟩
      · rw [rd', if_neg (hx i (by omega))]
        exact keep x fun j hj => hx j (by omega)
      · by_cases hji : j = i
        · subst hji
          refine ⟨vs, he, vlen, fun x hx _ => ?_⟩
          rw [rd', if_pos hx]
        · obtain ⟨vs', he', l', later⟩ := vals j (by omega)
          refine ⟨vs', he', l', fun x hx notLater => ?_⟩
          rw [rd', if_neg (notLater i (by omega) (by omega))]
          exact later x hx fun j' a b => notLater j' a (by omega)
    · rw [step] at hs; cases hs

/-! ### The contract -/

theorem mapM_flatten {f : Operand → Option FullVal} :
    ∀ (L : List (List Operand)) (r : List FullVal), L.flatten.mapM f = some r →
      ∃ rs : List (List FullVal), rs.length = L.length ∧
        (∀ j (h1 : j < L.length) (h2 : j < rs.length), L[j].mapM f = some rs[j]) ∧ r = rs.flatten
  | [], r, h => by simp at h; subst h; exact ⟨[], rfl, fun j h1 => absurd h1 (by simp), rfl⟩
  | l :: L, r, h => by
    simp only [List.flatten_cons, List.mapM_append] at h
    cases hl : l.mapM f with
    | none => simp [hl] at h
    | some a =>
      cases hL : L.flatten.mapM f with
      | none => simp [hl, hL] at h
      | some b =>
        simp [hl, hL] at h
        subst h
        obtain ⟨rs, len, each, rfl⟩ := mapM_flatten L b hL
        refine ⟨a :: rs, by simp [len], fun j h1 h2 => ?_, rfl⟩
        cases j with
        | zero => simpa using hl
        | succ j => simpa using each j (by simpa using h1) (by simpa using h2)

/-- The chunk values of the keys of the wide row. -/
theorem wide_reads (wf : c.WF) {regs : RegFile} {mv : FullVal} {all : List FullVal}
    (h : (c.map :: c.keys.flatten).mapM (Operand.read regs) = some (mv :: all)) :
    ∃ kv : Nat → List FullVal, c.map.read regs = some mv ∧
      (∀ j < c.C, (c.key j).mapM (Operand.read regs) = some (kv j)) ∧
      all = ((List.range c.C).map kv).flatten := by
  simp only [List.mapM_cons] at h
  cases hm : c.map.read regs with
  | none => simp [hm] at h
  | some mv' =>
    cases hk : c.keys.flatten.mapM (Operand.read regs) with
    | none => simp [hm, hk] at h
    | some all' =>
      simp [hm, hk] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rs, len, each, rfl⟩ := mapM_flatten c.keys _ hk
      refine ⟨fun j => rs.getD j [], rfl, fun j hj => ?_, ?_⟩
      · simp only [key, C] at hj ⊢
        rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
        exact each j hj (by omega)
      · congr 1
        apply List.ext_getElem
        · simp [C, len]
        · intro j h1 h2
          simp only [List.getElem_map, List.getElem_range]
          rw [List.getD_eq_getElem _ _ h1]

/-- Slots no row up to `i` writes keep their value (no reads needed). -/
theorem prefix_keep (wf : c.WF) {runtime : Runtime World} {m : Nat} {process : Process World}
    {regs : RegFile} :
    ∀ i ≤ 2 * c.L + 1, ∀ regs' process', Prefix runtime m c.rows i regs process regs' process' →
      ∀ x, (∀ j < i, x ∉ c.outOf j) → regs' x = regs x
  | 0, _, regs', process', pre, x, _ => by
    obtain ⟨h1, _⟩ := pre.deterministic (Prefix.zero runtime m c.rows regs process)
    rw [h1]
  | i + 1, hi, regs', process', pre, x, hx => by
    have hlen : i < c.rows.length := by rw [rows_length]; omega
    obtain ⟨r1, p1, tr, pre1, step⟩ := pre.inv hlen
    have ih := prefix_keep wf i (by omega) r1 p1 pre1 x fun j hj => hx j (by omega)
    rw [rows_getElem hlen] at step
    unfold primStep at step
    simp only [row] at step
    split at step
    · cases step
    · split at step
      · cases step
      · rename_i defs _ _ _
        split at step
        · rename_i r hb
          cases step
          unfold bindResults at hb
          split at hb
          · rename_i len
            cases hb
            rw [foldl_write _ _ _ (by rw [List.map_fst_zip (by omega)]; exact outOf_nodup wf (by omega)),
              lookup_none (hx i (by omega))]
            exact ih
          · cases hb
        · cases step
      · cases step

/-- Rows up to `L` succeeding read every chunk's keys. -/
theorem reads_of_prefix (wf : c.WF) {runtime : Runtime World} {m : Nat} {process : Process World}
    {regs regsW : RegFile} {processW : Process World}
    (pre : Prefix runtime m c.rows (c.L + 1) regs process regsW processW) :
    Nonempty (Reads (c := c) runtime m process regs) := by
  have each : ∀ j < c.C, ∃ mv kv, c.map.read regs = some mv ∧ (c.key j).mapM (Operand.read regs) = some kv := by
    intro j hj
    have hL : c.L + 1 = c.C := by have := wf.pos; simp [L]; omega
    obtain ⟨r2, p2, prej⟩ := pre.le (j := j + 1) (by omega)
    have hlen : j < c.rows.length := by rw [rows_length]; simp [L] at *; omega
    obtain ⟨r1, p1, tr, pre1, step⟩ := prej.inv hlen
    have keep := prefix_keep wf j (by simp [L] at *; omega) r1 p1 pre1
    have agree : ∀ o ∈ c.map :: c.key j, o.read r1 = o.read regs := by
      intro o ho
      cases o with
      | param n =>
        cases n with
        | zero => rfl
        | succ s =>
          refine keep s fun j' hj' hs => ?_
          have := wf.reads (.param (s + 1)) (by
            rcases List.mem_cons.mp ho with h | h
            · rw [h]; exact List.mem_cons_self
            · exact key_sub hj h) s rfl
          rcases outOf_sub wf (by simp [L] at *; omega) hs with ⟨_, hf⟩ | ⟨_, hd⟩
          · exact this.1 hf
          · exact this.2 hd
      | constant => rfl
    rw [rows_getElem hlen] at step
    have cj : c.chunkOf j = j := by unfold chunkOf L; rw [if_pos (by omega)]
    rw [cj] at step
    unfold primStep at step
    simp only [row] at step
    cases hr : (c.map :: c.key j).mapM (Operand.read r1) with
    | none => rw [hr] at step; cases step
    | some args =>
      have hr' : (c.map :: c.key j).mapM (Operand.read regs) = some args := by
        rw [← hr]; exact (Kinds.Chain1.mapM_congr' agree).symm
      simp only [List.mapM_cons] at hr'
      cases hm : c.map.read regs with
      | none => simp [hm] at hr'
      | some mv =>
        cases hk : (c.key j).mapM (Operand.read regs) with
        | none => simp [hm, hk] at hr'
        | some kv => exact ⟨mv, kv, rfl, rfl⟩
  have hC := wf.pos
  obtain ⟨mv, kv0, hmv, _⟩ := each 0 hC
  refine ⟨⟨mv, fun j => if h : j < c.C then Classical.choose (Classical.choose_spec (each j h)) else [], hmv,
    fun j hj => ?_⟩⟩
  simp only [hj, dite_true]
  obtain ⟨hm', hk'⟩ := Classical.choose_spec (Classical.choose_spec (each j hj))
  exact hk'

/-- The wide row on a file whose operands read as `rd` says: the concatenated chunk lookups. -/
theorem wide_eval (wf : c.WF) {runtime : Runtime World} {m : Nat} {process : Process World}
    {regs wideRegs : RegFile} (rd : Reads (c := c) runtime m process regs)
    (reads : ∀ o ∈ c.wide.args, o.read regs = o.read wideRegs) :
    primStep runtime m c.wide wideRegs process =
      match concatAll runtime m process rd.mv ((List.range c.C).map rd.kv) with
      | .values defs p tr =>
        match bindResults wideRegs c.dsts.flatten defs with
        | some r => .ok r p tr
        | none => .stuck
      | .failed e p tr => .fail e p tr
      | .malformed => .stuck := by
  have hr : (c.map :: c.keys.flatten).mapM (Operand.read wideRegs) =
      some (rd.mv :: ((List.range c.C).map rd.kv).flatten) := by
    have e : (c.map :: c.keys.flatten).mapM (Operand.read regs) =
        (c.map :: c.keys.flatten).mapM (Operand.read wideRegs) := Kinds.Chain1.mapM_congr' reads
    rw [← e]
    simp only [List.mapM_cons, rd.hmv]
    have : c.keys.flatten.mapM (Operand.read regs) = some ((List.range c.C).map rd.kv).flatten := by
      have eq : c.keys = (List.range c.C).map c.key := by
        apply List.ext_getElem
        · simp [C]
        · intro j h1 h2
          simp only [List.getElem_map, List.getElem_range, key]
          rw [List.getD_eq_getElem _ _ h1]
      rw [eq]
      clear eq
      have go : ∀ (js : List Nat), (∀ j ∈ js, j < c.C) →
          ((js.map c.key).flatten).mapM (Operand.read regs) = some (js.map rd.kv).flatten := by
        intro js hjs
        induction js with
        | nil => rfl
        | cons j js ih =>
          simp only [List.map_cons, List.flatten_cons, List.mapM_append,
            rd.hkv j (hjs j List.mem_cons_self), ih fun k hk => hjs k (List.mem_cons_of_mem _ hk)]
          rfl
      exact go _ fun j hj => List.mem_range.mp hj
    rw [this]
    rfl
  unfold primStep
  simp only [wide]
  rw [hr]
  dsimp only
  rw [getMapElements_chunks]
  cases concatAll runtime m process rd.mv ((List.range c.C).map rd.kv) <;> rfl

theorem chunkOf_le {i : Nat} (hi : i ≤ c.L) : c.chunkOf i = i := by
  unfold chunkOf; rw [if_pos hi]

/-- **The two-pass lookup chain satisfies the chain contract.** -/
theorem contract (wf : c.WF) {runtime : Runtime World} {m : Nat} :
    Contract runtime m c.rows c.L c.wide c.fresh where
  w_lt := by rw [rows_length]; omega
  rowTrace := by
    intro i h regs process regs' process' tr hok
    rw [rows_getElem h] at hok
    rw [(row_trace rfl hok).1]; rfl
  wideTrace := by
    intro regs process regs' process' tr hok
    rw [(row_trace rfl hok).1]; rfl
  before := by
    intro regs wideRegs process reads notStuck i hi regs' process' pre
    -- the wide row reads its operands, so the rows read theirs
    have hr : ∃ args, c.wide.args.mapM (Operand.read wideRegs) = some args := by
      unfold primStep at notStuck
      cases h : c.wide.args.mapM (Operand.read wideRegs) with
      | none => rw [h] at notStuck; exact absurd rfl notStuck
      | some args => exact ⟨args, rfl⟩
    obtain ⟨args, hargs⟩ := hr
    have hargs' : (c.map :: c.keys.flatten).mapM (Operand.read regs) = some args := by
      rw [← hargs]; exact Kinds.Chain1.mapM_congr' reads
    obtain ⟨mv, all, rfl⟩ : ∃ mv all, args = mv :: all := by
      simp only [List.mapM_cons] at hargs'
      cases hm : c.map.read regs with
      | none => simp [hm] at hargs'
      | some mv =>
        cases hk : c.keys.flatten.mapM (Operand.read regs) with
        | none => simp [hm, hk] at hargs'
        | some all => simp [hm, hk] at hargs'; exact ⟨mv, all, hargs'.symm⟩
    obtain ⟨kv, hmv, hkv, _⟩ := wide_reads wf hargs'
    let rd : Reads (c := c) runtime m process regs := ⟨mv, kv, hmv, hkv⟩
    obtain ⟨hp, keep, vals⟩ := prefix_shape wf rd i (by omega) regs' process' pre
    subst hp
    have agree : Agree (fun r => r ∉ c.temps.flatten ∧ r ∉ c.dsts.flatten) regs' regs := by
      intro x ⟨ht, hd⟩
      refine keep x fun j hj hx => ?_
      rcases outOf_sub wf (by omega) hx with ⟨_, hf⟩ | ⟨_, hd'⟩
      · exact ht hf
      · exact hd hd'
    refine ⟨rfl, fun x hx => keep x fun j hj hxj => ?_, fun h e p tr hfail => ?_, fun h hstuck => ?_⟩
    · rcases outOf_sub wf (by omega) hxj with ⟨_, hf⟩ | ⟨hL, _⟩
      · exact hx hf
      · omega
    · rcases row_result wf rd agree h with ⟨vs, _, hs⟩ | ⟨e', he', hs⟩
      · rw [hs] at hfail; cases hfail
      · rw [hs] at hfail
        simp only [RowResult.fail.injEq] at hfail
        obtain ⟨h1, h2, h3⟩ := hfail
        subst h1 h2 h3
        rw [wide_eval wf rd reads]
        have hC : c.chunkOf i = i := chunkOf_le hi
        rw [hC] at he'
        have hlen : i < c.C := by have := wf.pos; unfold L at hi; omega
        rw [concatAll_fail runtime m _ mv e' ((List.range c.C).map kv) i (by simpa using hlen) (fun j hj => by
          obtain ⟨vs, hv, _⟩ := vals j hj
          rw [chunkOf_le (by omega)] at hv
          exact ⟨vs, by simpa using hv⟩) (by simpa using he')]
    · rcases row_result wf rd agree h with ⟨vs, _, hs⟩ | ⟨e', _, hs⟩ <;> rw [hs] at hstuck <;> cases hstuck
  after := by
    intro regs wideRegs process reads regsW processW preW
    obtain ⟨rd⟩ := reads_of_prefix wf preW
    have hC : c.L + 1 = c.C := by have := wf.pos; unfold L; omega
    obtain ⟨hpW, _, valsW⟩ := prefix_shape wf rd (c.L + 1) (by omega) regsW processW preW
    -- each chunk's lookup succeeded
    have ok : ∀ j < c.C, ∃ vs, Prim.eval runtime m process .getMapElements (rd.mv :: rd.kv j) =
        .values vs process [] ∧ vs.length = (c.dst j).length := by
      intro j hj
      obtain ⟨vs, hv, l, _⟩ := valsW j (by omega)
      rw [chunkOf_le (by omega)] at hv
      refine ⟨vs, hv, ?_⟩
      rw [l]
      simp only [outOf]
      split
      · rename_i h
        rw [wf.tmp_len j h, wf.dst_len j hj]
      · rw [chunkOf_le (by omega)]
    let vsf : Nat → List FullVal := fun j => if h : j < c.C then Classical.choose (ok j h) else []
    have vsf_spec : ∀ j (h : j < c.C), Prim.eval runtime m process .getMapElements (rd.mv :: rd.kv j) =
        .values (vsf j) process [] ∧ (vsf j).length = (c.dst j).length := by
      intro j h
      simp only [vsf, h, dite_true]
      exact Classical.choose_spec (ok j h)
    let vss := (List.range c.C).map vsf
    have concat := concatAll_values runtime m process rd.mv ((List.range c.C).map rd.kv) vss
      (by simp [vss]) (by simp; exact wf.pos)
      (fun j h1 h2 => by
        simp only [List.getElem_map, List.getElem_range, vss]
        exact (vsf_spec j (by simpa using h1)).1)
    have dlen : c.dsts.flatten.length = vss.flatten.length := by
      rw [List.length_flatten, List.length_flatten]
      congr 1
      apply List.ext_getElem
      · simp [vss, wf.dsts_len]
      · intro j h1 h2
        have hj : j < c.dsts.length := by simpa using h1
        simp only [vss, List.getElem_map, List.getElem_range]
        rw [(vsf_spec j (by rw [← wf.dsts_len]; exact hj)).2]
        simp only [dst]
        rw [List.getD_eq_getElem _ _ hj]
    have wideOk : primStep runtime m c.wide wideRegs process =
        .ok ((c.dsts.flatten.zip vss.flatten).foldl (fun v (p : Nat × FullVal) => v.write p.1 p.2) wideRegs)
          process [] := by
      rw [wide_eval wf rd reads, concat]
      dsimp only
      rw [bindResults_eq dlen]
    refine ⟨_, process, [], wideOk, ?_, ?_⟩
    · intro j h hj regs' process' pre
      rw [rows_length] at h
      obtain ⟨_, keep, _⟩ := prefix_shape wf rd j (by omega) regs' process' pre
      have agree : Agree (fun r => r ∉ c.temps.flatten ∧ r ∉ c.dsts.flatten) regs' regs := by
        intro x ⟨ht, hd⟩
        refine keep x fun k hk hx => ?_
        rcases outOf_sub wf (by omega) hx with ⟨_, hf⟩ | ⟨_, hd'⟩
        · exact ht hf
        · exact hd hd'
      obtain ⟨hp, _, _⟩ := prefix_shape wf rd j (by omega) regs' process' pre
      subst hp
      rcases row_result wf rd agree (by rw [rows_length]; exact h) with ⟨vs, _, hs⟩ | ⟨e, he, _⟩
      · exact ⟨_, _, _, hs⟩
      · have hjC := chunkOf_lt wf h
        rw [(vsf_spec _ hjC).1] at he
        cases he
    · intro regsN processN preN
      rw [rows_length] at preN
      obtain ⟨hpN, keepN, valsN⟩ := prefix_shape wf rd (2 * c.L + 1) (le_refl _) regsN processN preN
      refine ⟨hpN, fun r hr => ⟨fun hd => ?_, fun hd => ?_⟩⟩
      · -- `r` is a destination of chunk `q`; the row writing it last is the one of pass 2 or 3
        obtain ⟨l, hl, hrl⟩ := List.mem_flatten.mp (show r ∈ c.dsts.flatten from hd)
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hl
        have hqC : q < c.C := by rw [← wf.dsts_len]; exact hq
        have dq : c.dst q = c.dsts[q] := by simp only [dst]; rw [List.getD_eq_getElem _ _ hq]
        have disj : ∀ k < c.C, k ≠ q → r ∉ c.dst k := by
          intro k hk hkq hrk
          have nd := wf.dsts_nodup
          rw [List.nodup_flatten, List.pairwise_iff_getElem] at nd
          have hk' : k < c.dsts.length := by rw [wf.dsts_len]; exact hk
          simp only [dst] at hrk
          rw [List.getD_eq_getElem _ _ hk'] at hrk
          rcases Nat.lt_or_gt_of_ne hkq with h | h
          · exact nd.2 k q hk' hq h hrk hrl
          · exact nd.2 q k hq hk' h hrl hrk
        let jr := if q = c.L then c.L else c.L + 1 + q
        have hjr : jr < 2 * c.L + 1 := by simp only [jr]; split <;> omega
        have cjr : c.chunkOf jr = q := by
          simp only [jr]; split
          · rename_i h; rw [chunkOf_le (le_refl _), h]
          · unfold chunkOf; rw [if_neg (by omega)]; omega
        have ojr : c.outOf jr = c.dst q := by
          simp only [outOf]; rw [if_neg (by simp only [jr]; split <;> omega), cjr]
        obtain ⟨vs, hv, _, last⟩ := valsN jr hjr
        rw [cjr, (vsf_spec q hqC).1] at hv
        simp only [PrimOutcome.values.injEq] at hv
        obtain ⟨hvs, _, _⟩ := hv
        rw [last r (by rw [ojr, dq]; exact hrl) (fun j' a b hx => by
          have hjL : c.L < j' := by simp only [jr] at a; split at a <;> omega
          have notLt : ¬ j' < c.L := by omega
          simp only [outOf, notLt, if_false] at hx
          refine disj (c.chunkOf j') (chunkOf_lt wf b) ?_ hx
          unfold chunkOf; rw [if_neg (by omega)]
          simp only [jr] at a; split at a <;> omega)]
        rw [write_read dlen wf.dsts_nodup, if_pos (show r ∈ c.dsts.flatten from hd), ojr, dq, ← hvs]
        have lens : ∀ j (h1 : j < c.dsts.length) (h2 : j < vss.length), c.dsts[j].length = vss[j].length := by
          intro j h1 h2
          simp only [vss, List.getElem_map, List.getElem_range]
          rw [(vsf_spec j (by rw [← wf.dsts_len]; exact h1)).2]
          simp only [dst]; rw [List.getD_eq_getElem _ _ h1]
        rw [lookup_flatten c.dsts vss (by simp [vss, wf.dsts_len]) lens wf.dsts_nodup q hq
          (by simp [vss]; exact hqC) r hrl]
        simp [vss]
      · have notOut : ∀ j < 2 * c.L + 1, r ∉ c.outOf j := by
          intro j hj hx
          rcases outOf_sub wf hj hx with ⟨_, hf⟩ | ⟨_, hd'⟩
          · exact hr hf
          · exact (show r ∉ c.dsts.flatten from hd) hd'
        refine ⟨keepN r notOut, ?_⟩
        rw [write_read dlen wf.dsts_nodup, if_neg (show r ∉ c.dsts.flatten from hd)]

end MGChain

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.MapGet

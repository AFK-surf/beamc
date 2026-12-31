/- Parallel copies between machine locations. Source words are captured before any destination is written. -/
import BeamcProofs.Spec.MachSpec

namespace BeamcProofs.Sim.SsaToMach

open BeamcProofs.Spec

abbrev Bank (α : Type) := α → Option Val

def readMany {α : Type} (mem : Bank α) : List α → Option (List Val)
  | [] => some []
  | a :: as => (mem a).bind fun v => (readMany mem as).map (v :: ·)

def writeOne {α : Type} [DecidableEq α] (mem : Bank α) (d : α) (v : Val) : Bank α :=
  fun a => if a = d then some v else mem a

def writeMany {α : Type} [DecidableEq α] (mem : Bank α) : List α → List Val → Option (Bank α)
  | [], [] => some mem
  | d :: ds, v :: vs => writeMany (writeOne mem d v) ds vs
  | _, _ => none

/-- The reference schedule uses temporary storage for the input vector of a parallel move.
On a cycle, every original word has already been saved when the first destination is written.
The same schedule handles moves between two stack slots. -/
def parallelMove {α : Type} [DecidableEq α] (src dst : Bank α) (as ds : List α) : Option (Bank α) :=
  (readMany src as).bind (writeMany dst ds)

theorem readMany_ssa (m : Ssa.Env) (as : List Nat) : readMany m as = Ssa.getVs m as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [readMany, Ssa.getVs, ih]
    cases m a <;> cases Ssa.getVs m as <;> rfl

theorem writeMany_ssa (m : Ssa.Env) (ds : List Nat) (vs : List Val) :
    writeMany m ds vs = Ssa.setVs m ds vs := by
  induction ds generalizing m vs with
  | nil => cases vs <;> rfl
  | cons d ds ih =>
    cases vs with
    | nil => rfl
    | cons v vs => exact ih (writeOne m d v) vs

theorem readMany_map {α β : Type} (l : α → β) {s : Bank α} {m : Bank β} (as : List α)
    (h : ∀ a ∈ as, m (l a) = s a) : readMany m (as.map l) = readMany s as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, readMany, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem writeMany_keep {α : Type} [DecidableEq α] {m m' : Bank α} {ds : List α}
    {vs : List Val} (h : writeMany m ds vs = some m') {a : α} (ha : a ∉ ds) : m' a = m a := by
  induction ds generalizing m vs with
  | nil =>
    cases vs with
    | nil => cases h; rfl
    | cons => cases h
  | cons d ds ih =>
    cases vs with
    | nil => cases h
    | cons v vs =>
      rw [ih h (fun hm => ha (List.mem_cons_of_mem _ hm))]
      have hne : a ≠ d := fun he => ha (by simp [he])
      simp [writeOne, hne]

/-- Writes preserve agreement on a requested set when each target location avoids clobbering
the other requested values. A definition may replace a prior value of the same SSA id. -/
theorem writeMany_map {α β : Type} [DecidableEq α] [DecidableEq β] (l : α → β)
    {s s' : Bank α} {m : Bank β} {ds : List α} {vs : List Val} {want : α → Prop}
    (h : writeMany s ds vs = some s')
    (hold : ∀ x, want x → x ∉ ds → m (l x) = s x)
    (safe : ∀ x, want x → ∀ d ∈ ds, l x = l d → x = d) :
    ∃ m', writeMany m (ds.map l) vs = some m' ∧ ∀ x, want x → m' (l x) = s' x := by
  induction ds generalizing s m vs with
  | nil =>
    cases vs with
    | nil => cases h; exact ⟨m, rfl, fun x hx => hold x hx (by simp)⟩
    | cons => cases h
  | cons d ds ih =>
    cases vs with
    | nil => cases h
    | cons v vs =>
      refine ih (s := writeOne s d v) (m := writeOne m (l d) v) h (fun x hx hnot => ?_)
        (fun x hx e he => safe x hx e (List.mem_cons_of_mem _ he))
      by_cases he : x = d
      · simp [writeOne, he]
      · have hne : l x ≠ l d := fun hld => he (safe x hx d (by simp) hld)
        simp [writeOne, he, hne, hold x hx (by simp [he, hnot])]

theorem parallelMove_writes {α : Type} [DecidableEq α] {src dst out : Bank α}
    {as ds : List α} {vs : List Val} (h : readMany src as = some vs) :
    parallelMove src dst as ds = some out ↔ writeMany dst ds vs = some out := by
  simp [parallelMove, h]

theorem writeMany_result {α : Type} [DecidableEq α] {m m' : Bank α} {ds : List α}
    {vs : List Val} (h : writeMany m ds vs = some m') (hd : ds.Nodup) :
    ∀ d v, (d, v) ∈ ds.zip vs → m' d = some v := by
  induction ds generalizing m vs with
  | nil =>
    intro d v hm
    simp at hm
  | cons a as ih =>
    cases vs with
    | nil => cases h
    | cons w ws =>
      change writeMany (writeOne m a w) as ws = some m' at h
      intro d v hm
      simp only [List.zip_cons_cons, List.mem_cons] at hm
      rcases hm with he | ht
      · cases he
        rw [writeMany_keep h (List.nodup_cons.mp hd).1]
        simp [writeOne]
      · exact ih h (List.nodup_cons.mp hd).2 d v ht

/-- Every distinct destination gets its original source value, and untouched locations keep
their contents. There is no restriction on overlap between source and destination lists. -/
theorem parallelMove_spec {α : Type} [DecidableEq α] {src dst out : Bank α}
    {as ds : List α} {vs : List Val} (h : parallelMove src dst as ds = some out)
    (hread : readMany src as = some vs) (hd : ds.Nodup) :
    (∀ d v, (d, v) ∈ ds.zip vs → out d = some v) ∧ (∀ d, d ∉ ds → out d = dst d) := by
  have hw := (parallelMove_writes hread).mp h
  exact ⟨writeMany_result hw hd, fun _ hn => writeMany_keep hw hn⟩

/-- In particular, a two-cycle reads both source values before either destination changes. -/
theorem parallelMove_swap {α : Type} [DecidableEq α] {m : Bank α} {a b : α} {u v : Val}
    (hab : a ≠ b) (ha : m a = some u) (hb : m b = some v) :
    ∃ m', parallelMove m m [a, b] [b, a] = some m' ∧ m' a = some v ∧ m' b = some u := by
  refine ⟨writeOne (writeOne m b u) a v, ?_, ?_, ?_⟩
  · simp [parallelMove, readMany, writeMany, ha, hb]
  · simp [writeOne]
  · simp [writeOne, Ne.symm hab]

end BeamcProofs.Sim.SsaToMach

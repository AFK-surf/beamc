import BeamcProofs.Opt.FullPassSound.Shared.FunctionEdit
import BeamcProofs.Opt.Extracted.CoreToFullSsaLink
import BeamcProofs.Opt.FullPassSound.Gvn.LoweringSubstitution
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtRelocate
import BeamcProofs.Opt.Extracted.RelocatedCodeRows

/-!
# `CERT-OPT`: where the functions land after a certified optimization (LV, 12-12)

`optimize_certified` may rewrite any number of functions, each keeping its header. The reference
linker places the functions of a module one after another (`moduleLayout`), so a function that
changes size moves every later function of its module. This file pairs the two placements and
builds the program-wide PC map `certLayout`:

* the entry PC of every function (changed or not) goes to the entry PC of its counterpart
  (`certLayout_entry`): calls into certified functions land on related entries;
* inside an unchanged function the map is the translation of its code interval
  (`certLayout_inside`): `FunSim.refl` simulates it.

Changed functions' bodies are not mapped meaningfully; their simulation is their certificate's.
The premise is that every function has a block (the linker then gives disjoint intervals).
-/

namespace BeamcProofs.RouteB.Checker.Placement

open Aeneas Aeneas.Std
open BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound (PcLayout SameFunctionHeader LinkedCallee)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc blockPc_pos)

open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (placeFunctions moduleLayout findEntry)

/-- The end of a placed function's code interval. -/
def fend (x : ssa.SsaFunction × Nat) : Nat := blockPc x.1 x.2 x.1.blocks.val.length

theorem blockPc_add_base (f : ssa.SsaFunction) (base row : Nat) :
    blockPc f base row = base + blockPc f 0 row :=
  BeamcProofs.Opt.FullPassSound.reference_blockPc_add_base f base row

/-- The PC map between two placements of one module, whose remaining functions start at `s`
(input) and `s'` (output). A PC in a function's interval keeps its offset from the function's
base, clamped to the counterpart's last row; past every function it keeps its offset from the
end. The map is monotone (`relocPc_mono`), and a translation on unchanged functions. -/
def relocPc : List (ssa.SsaFunction × Nat) → List (ssa.SsaFunction × Nat) → Nat → Nat → Nat → Nat
  | x :: xs, y :: ys, s, s', pc =>
    if pc < fend x then y.2 + min (pc - x.2) (fend y - y.2 - 1)
    else relocPc xs ys (fend x) (fend y) pc
  | _, _, s, s', pc => s' + (pc - s)

theorem place_cons (f : ssa.SsaFunction) (rest : List ssa.SsaFunction) (pc : Nat) :
    placeFunctions (f :: rest) pc = (f, pc) :: placeFunctions rest (blockPc f pc f.blocks.val.length) :=
  rfl

theorem place_nil (pc : Nat) : placeFunctions [] pc = [] := rfl

theorem place_ge {functions : List ssa.SsaFunction} {start : Nat} {x : ssa.SsaFunction × Nat}
    (member : x ∈ placeFunctions functions start) : start ≤ x.2 := by
  induction functions generalizing start with
  | nil => simp [place_nil] at member
  | cons f rest ih =>
    rw [place_cons] at member
    rcases List.mem_cons.mp member with rfl | later
    · exact le_rfl
    · have := ih later
      rw [blockPc_add_base] at this
      omega

theorem place_origin {functions : List ssa.SsaFunction} {start : Nat} {x : ssa.SsaFunction × Nat}
    (member : x ∈ placeFunctions functions start) : x.1 ∈ functions := by
  induction functions generalizing start with
  | nil => simp [place_nil] at member
  | cons f rest ih =>
    rw [place_cons] at member
    rcases List.mem_cons.mp member with rfl | later
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih later)

/-- Placements of header-paired lists are header-paired, whatever their starts. -/
theorem place_forall₂ {l l' : List ssa.SsaFunction} (paired : List.Forall₂ SameFunctionHeader l l')
    (b b' : Nat) :
    List.Forall₂ (fun x y => SameFunctionHeader x.1 y.1) (placeFunctions l b) (placeFunctions l' b') := by
  induction paired generalizing b b' with
  | nil => exact .nil
  | cons head _ ih =>
    rw [place_cons, place_cons]
    exact .cons head (ih _ _)

theorem fend_cons (f : ssa.SsaFunction) (s : Nat) : fend (f, s) = blockPc f s f.blocks.val.length := rfl

/-- **The map at a paired placement.** For a positionally paired `(x, y)` whose interval holds
`pc`, the map keeps `pc`'s offset, clamped to `y`'s last row. -/
theorem relocPc_place {l l' : List ssa.SsaFunction} (paired : List.Forall₂ SameFunctionHeader l l')
    (s s' pc : Nat)
    {x y : ssa.SsaFunction × Nat} (pair : (x, y) ∈ (placeFunctions l s).zip (placeFunctions l' s'))
    (low : x.2 ≤ pc) (high : pc < fend x) :
    relocPc (placeFunctions l s) (placeFunctions l' s') s s' pc =
      y.2 + min (pc - x.2) (fend y - y.2 - 1) := by
  induction paired generalizing s s' with
  | nil => simp [place_nil] at pair
  | @cons f g rest rest' head tail ih =>
    rw [place_cons, place_cons] at pair ⊢
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at pair
    unfold relocPc
    rcases pair with ⟨rfl, rfl⟩ | later
    · rw [if_pos high]
    · have xLow := place_ge (List.of_mem_zip later).1
      have notHere : ¬ pc < fend (f, s) := by rw [fend_cons]; omega
      rw [if_neg notHere]
      exact ih _ _ later

/-- The map never goes below the output start. -/
theorem relocPc_lower {l l' : List ssa.SsaFunction} (paired : List.Forall₂ SameFunctionHeader l l') :
    ∀ (s s' pc : Nat), s' ≤ relocPc (placeFunctions l s) (placeFunctions l' s') s s' pc := by
  induction paired with
  | nil => intro s s' pc; rw [place_nil, place_nil]; unfold relocPc; omega
  | @cons f g rest rest' head tail ih =>
    intro s s' pc
    rw [place_cons, place_cons]
    unfold relocPc
    split
    · dsimp only; omega
    · have := ih (fend (f, s)) (fend (g, s')) pc
      have grow : s' ≤ fend (g, s') := by rw [fend_cons, blockPc_add_base]; omega
      exact grow.trans this

/-- **The map is monotone.** -/
theorem relocPc_mono {l l' : List ssa.SsaFunction} (paired : List.Forall₂ SameFunctionHeader l l') :
    ∀ (s s' p q : Nat), p ≤ q →
      relocPc (placeFunctions l s) (placeFunctions l' s') s s' p ≤
        relocPc (placeFunctions l s) (placeFunctions l' s') s s' q := by
  induction paired with
  | nil => intro s s' p q le; rw [place_nil, place_nil]; unfold relocPc; omega
  | @cons f g rest rest' head tail ih =>
    intro s s' p q le
    rw [place_cons, place_cons]
    unfold relocPc
    have lower := relocPc_lower tail (fend (f, s)) (fend (g, s')) q
    have gEnd : s' ≤ fend (g, s') := by rw [fend_cons, blockPc_add_base]; omega
    by_cases hp : p < fend (f, s) <;> by_cases hq : q < fend (f, s)
    · rw [if_pos hp, if_pos hq]; simp only [fend] at *; omega
    · rw [if_pos hp, if_neg hq]; simp only [fend] at *; omega
    · omega
    · rw [if_neg hp, if_neg hq]; exact ih _ _ _ _ le

/-- At the start of nonempty placements the map gives the output start. -/
theorem relocPc_start {l l' : List ssa.SsaFunction} (paired : List.Forall₂ SameFunctionHeader l l')
    (nonempty : ∀ f ∈ l, 0 < f.blocks.val.length) (s s' : Nat) :
    relocPc (placeFunctions l s) (placeFunctions l' s') s s' s = s' := by
  cases paired with
  | nil => rw [place_nil, place_nil]; unfold relocPc; omega
  | @cons f g rest rest' head tail =>
    rw [place_cons, place_cons]
    unfold relocPc
    have grows : s < fend (f, s) := blockPc_pos (nonempty f List.mem_cons_self) le_rfl
    rw [if_pos grows]
    dsimp only
    omega

/-- **Inside an unchanged function the map steps by one**: the next PC, in the function or at
its end, maps to the next PC. -/
theorem relocPc_succ {l l' : List ssa.SsaFunction} (paired : List.Forall₂ SameFunctionHeader l l')
    (nonempty : ∀ f ∈ l, 0 < f.blocks.val.length) (s s' pc : Nat)
    {f : ssa.SsaFunction} {b b' : Nat}
    (pair : ((f, b), (f, b')) ∈ (placeFunctions l s).zip (placeFunctions l' s'))
    (low : b ≤ pc) (high : pc < fend (f, b)) :
    relocPc (placeFunctions l s) (placeFunctions l' s') s s' (pc + 1) =
      relocPc (placeFunctions l s) (placeFunctions l' s') s s' pc + 1 := by
  induction paired generalizing s s' with
  | nil => simp [place_nil] at pair
  | @cons g g' rest rest' head tail ih =>
    have tailNonempty : ∀ f ∈ rest, 0 < f.blocks.val.length :=
      fun h m => nonempty h (List.mem_cons_of_mem _ m)
    rw [place_cons, place_cons] at pair ⊢
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at pair
    unfold relocPc
    rcases pair with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | later
    · subst h1 h2 h3 h4
      have sameEnd : fend (f, b') - b' = fend (f, b) - b := by
        rw [fend_cons, fend_cons, blockPc_add_base f b', blockPc_add_base f b]; omega
      rw [if_pos high]
      by_cases next : pc + 1 < fend (f, b)
      · rw [if_pos next]; simp only [fend] at *; omega
      · rw [if_neg next]
        have atEnd : pc + 1 = fend (f, b) := by omega
        rw [atEnd]
        have st := relocPc_start tail tailNonempty (blockPc f b f.blocks.val.length)
          (blockPc f b' f.blocks.val.length)
        simp only [fend] at *
        rw [st]
        omega
    · have xLow := place_ge (List.of_mem_zip later).1
      dsimp only at xLow
      have notHere : ¬ pc < fend (g, s) := by rw [fend_cons]; omega
      have notNext : ¬ pc + 1 < fend (g, s) := by rw [fend_cons] at notHere ⊢; omega
      rw [if_neg notHere, if_neg notNext]
      exact ih tailNonempty _ _ later

theorem filter_forall₂ {l l' : List ssa.SsaFunction} (paired : List.Forall₂ SameFunctionHeader l l')
    (modAtom : Nat) :
    List.Forall₂ SameFunctionHeader (l.filter fun f => f.mod_atom.val == modAtom)
      (l'.filter fun f => f.mod_atom.val == modAtom) := by
  induction paired with
  | nil => exact .nil
  | @cons f g rest rest' head _ ih =>
    have same : (g.mod_atom.val == modAtom) = (f.mod_atom.val == modAtom) := by rw [head.modAtom]
    simp only [List.filter_cons, same]
    split
    · exact .cons head ih
    · exact ih

/-- The module placements of two programs whose functions are paired by header. -/
theorem located {input optimized : ssa.SsaProgram}
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    (modAtom : Nat) :
    ∃ l l', List.Forall₂ SameFunctionHeader l l' ∧ (∀ f ∈ l, f ∈ input.functions.val) ∧
      moduleLayout input modAtom = placeFunctions l 0 ∧
      moduleLayout optimized modAtom = placeFunctions l' 0 :=
  ⟨_, _, filter_forall₂ paired modAtom, fun _ m => (List.mem_filter.mp m).1, rfl, rfl⟩

/-- **The PC map of a certified optimization**: module by module, the map of the paired
placements. -/
def certLayout (input optimized : ssa.SsaProgram) : PcLayout :=
  fun modAtom => relocPc (moduleLayout input modAtom) (moduleLayout optimized modAtom) 0 0

/-- Two placed functions at the same position of a module's placements. -/
def PlacedPair (input optimized : ssa.SsaProgram) (modAtom : Nat) (x y : ssa.SsaFunction × Nat) :
    Prop :=
  (x, y) ∈ (moduleLayout input modAtom).zip (moduleLayout optimized modAtom)

theorem certLayout_place {input optimized : ssa.SsaProgram}
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    {modAtom pc : Nat} {x y : ssa.SsaFunction × Nat} (pair : PlacedPair input optimized modAtom x y)
    (low : x.2 ≤ pc) (high : pc < fend x) :
    certLayout input optimized modAtom pc = y.2 + min (pc - x.2) (fend y - y.2 - 1) := by
  obtain ⟨l, l', pl, -, hi, ho⟩ := located paired modAtom
  unfold PlacedPair at pair
  unfold certLayout
  rw [hi, ho] at pair ⊢
  exact relocPc_place pl 0 0 pc pair low high

/-- **Entries go to entries**: the entry PC of every placed function, changed or not, maps to
its counterpart's. -/
theorem certLayout_entry {input optimized : ssa.SsaProgram}
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    (nonempty : ∀ f ∈ input.functions.val, 0 < f.blocks.val.length)
    {modAtom : Nat} {x y : ssa.SsaFunction × Nat} (pair : PlacedPair input optimized modAtom x y) :
    certLayout input optimized modAtom x.2 = y.2 := by
  have member := (List.of_mem_zip pair).1
  have grows : x.2 < fend x := blockPc_pos
    (nonempty _ (List.mem_filter.mp (place_origin (start := 0) member)).1) le_rfl
  rw [certLayout_place paired pair le_rfl grows]
  omega

/-- **Inside an unchanged function** the map is the translation of its interval. -/
theorem certLayout_inside {input optimized : ssa.SsaProgram}
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    {modAtom pc : Nat} {f : ssa.SsaFunction} {b b' : Nat}
    (pair : PlacedPair input optimized modAtom (f, b) (f, b'))
    (low : b ≤ pc) (high : pc < fend (f, b)) :
    certLayout input optimized modAtom pc = b' + (pc - b) := by
  rw [certLayout_place paired pair low high]
  have sameEnd : fend (f, b') - b' = fend (f, b) - b := by
    rw [fend_cons, fend_cons, blockPc_add_base f b', blockPc_add_base f b]; omega
  dsimp only
  omega

theorem certLayout_mono {input optimized : ssa.SsaProgram}
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    (modAtom : Nat) {p q : Nat} (le : p ≤ q) :
    certLayout input optimized modAtom p ≤ certLayout input optimized modAtom q := by
  obtain ⟨l, l', pl, -, hi, ho⟩ := located paired modAtom
  unfold certLayout
  rw [hi, ho]
  exact relocPc_mono pl 0 0 p q le

theorem certLayout_succ {input optimized : ssa.SsaProgram}
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    (nonempty : ∀ f ∈ input.functions.val, 0 < f.blocks.val.length)
    {modAtom pc : Nat} {f : ssa.SsaFunction} {b b' : Nat}
    (pair : PlacedPair input optimized modAtom (f, b) (f, b'))
    (low : b ≤ pc) (high : pc < fend (f, b)) :
    certLayout input optimized modAtom (pc + 1) = certLayout input optimized modAtom pc + 1 := by
  obtain ⟨l, l', pl, sub, hi, ho⟩ := located paired modAtom
  unfold PlacedPair at pair
  unfold certLayout
  rw [hi, ho] at pair ⊢
  exact relocPc_succ pl (fun f m => nonempty f (sub f m)) 0 0 pc pair low high

/-- Block entries of an unchanged function move with it (`ReferenceRelocation.blockLocation`). -/
theorem certLayout_block {input optimized : ssa.SsaProgram}
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    {modAtom : Nat} {f : ssa.SsaFunction} {base relocated : Nat}
    (pair : PlacedPair input optimized modAtom (f, base) (f, relocated))
    {row : Nat} (within : row < f.blocks.val.length) :
    blockPc f relocated row = certLayout input optimized modAtom (blockPc f base row) := by
  have low : base ≤ blockPc f base row := by rw [blockPc_add_base]; exact Nat.le_add_right _ _
  have high : blockPc f base row < fend (f, base) := by
    obtain ⟨block, read⟩ : ∃ b, f.blocks.val[row]? = some b :=
      ⟨_, List.getElem?_eq_getElem within⟩
    have := BeamcProofs.Opt.Extracted.CoreToFullSsa.terminator_before_end (base := base) read
    unfold fend
    dsimp only
    omega
  rw [certLayout_inside paired pair low high, blockPc_add_base f relocated,
    blockPc_add_base f base]
  omega

/-! ## Linking: callee entries -/

theorem findEntry_pairs (L : Nat → Nat) :
    ∀ {A B : List (ssa.SsaFunction × Nat)},
      List.Forall₂ (fun x y => SameFunctionHeader x.1 y.1) A B →
      (∀ x y, (x, y) ∈ A.zip B → y.2 = L x.2) → ∀ id : ssa.FuncId,
      findEntry B id = (findEntry A id).map L
  | [], [], .nil, _, _ => rfl
  | x :: xs, y :: ys, .cons head tail, moves, id => by
    let lookup : ssa.SsaFunction × Nat → Option Nat := fun (f, pc) =>
      if f.id.val = id.val then some pc else none
    change List.findSome? lookup (y :: ys) = (List.findSome? lookup (x :: xs)).map L
    have here : y.2 = L x.2 := moves x y (by simp)
    have rest := findEntry_pairs L tail (fun a b m => moves a b (by simp [m])) id
    obtain ⟨f, b⟩ := x
    obtain ⟨g, b'⟩ := y
    dsimp only at here head
    by_cases named : f.id.val = id.val
    · have gNamed : g.id.val = id.val := by rw [head.id, named]
      simp only [List.findSome?_cons, lookup, named, gNamed, ite_true, Option.map_some, here]
    · have gNamed : ¬ g.id.val = id.val := by rw [head.id]; exact named
      simp only [List.findSome?_cons, lookup, named, gNamed, ite_false]
      exact rest

/-- The linker finds every function at its counterpart's entry. -/
theorem certLayout_findEntry {input optimized : ssa.SsaProgram}
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    (nonempty : ∀ f ∈ input.functions.val, 0 < f.blocks.val.length) (modAtom : Nat) (id : ssa.FuncId) :
    findEntry (moduleLayout optimized modAtom) id =
      (findEntry (moduleLayout input modAtom) id).map (certLayout input optimized modAtom) := by
  obtain ⟨l, l', pl, -, hi, ho⟩ := located paired modAtom
  apply findEntry_pairs _ (by rw [hi, ho]; exact place_forall₂ pl 0 0)
  intro x y m
  exact (certLayout_entry paired nonempty m).symm

theorem paired_lookup {l l' : List ssa.SsaFunction} (paired : List.Forall₂ SameFunctionHeader l l')
    (index : Nat) :
    Option.Rel SameFunctionHeader l[index]? l'[index]? := by
  induction paired generalizing index with
  | nil => exact .none
  | cons head _ ih =>
    cases index with
    | zero => exact .some head
    | succ n => exact ih n

/-- **Call sites relink**: the same callee ABI, at its counterpart's entry. -/
theorem certLayout_callee {input optimized : ssa.SsaProgram}
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    (nonempty : ∀ f ∈ input.functions.val, 0 < f.blocks.val.length) (idFn : ssa.FuncId) :
    LinkedCallee (certLayout input optimized)
      ((BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) input).callee idFn)
      ((BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) optimized).callee idFn) := by
  change LinkedCallee _ (BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.callee input idFn) (BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.callee optimized idFn)
  let resolve (p : ssa.SsaProgram) (f : ssa.SsaFunction) : Option (ssa.SsaFunction × Nat) := do
    if f.id.val ≠ idFn.val then none else
    let pc ← findEntry (moduleLayout p f.mod_atom.val) idFn
    return (f, pc)
  change LinkedCallee _
    (do let f ← input.functions.val[idFn.val]?; resolve input f)
    (do let f ← optimized.functions.val[idFn.val]?; resolve optimized f)
  have rel := paired_lookup paired idFn.val
  revert rel
  generalize input.functions.val[idFn.val]? = a
  generalize optimized.functions.val[idFn.val]? = b
  intro rel
  cases rel with
  | none => exact .absent
  | @some source target header =>
    change LinkedCallee _ (resolve input source) (resolve optimized target)
    unfold resolve
    rw [header.id, header.modAtom]
    split
    · exact .absent
    · rw [certLayout_findEntry paired nonempty source.mod_atom.val idFn]
      cases findEntry (moduleLayout input source.mod_atom.val) idFn with
      | none => exact .absent
      | some pc => exact .present header.modAtom header.funAtom header.conv header.params header.results rfl

/-! ## The relocation of an unchanged function -/

open BeamcProofs.Opt.Extracted.CoreToFullSsa (programLink)
open BeamcProofs.Opt.FullPassSound (referenceCaptureCounts reference_closures_of_preserved_counts)
open BeamcProofs.Opt.FullPassSound.Gvn (ReferenceRelocation)

/-- What a certified optimization keeps of its input (proved for `optimize_certified` from
`optimize_certified_keeps` and the stages' header lemmas). -/
structure CertParts (input optimized : ssa.SsaProgram) : Prop where
  paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val
  nonempty : ∀ f ∈ input.functions.val, 0 < f.blocks.val.length
  shape : optimized = { input with functions := optimized.functions }
  captures : ∀ (index : Nat) f, input.functions.val[index]? = some f → f.id.val = index →
    f.conv = .Boxed →
    (referenceCaptureCounts optimized).lookup index = (referenceCaptureCounts input).lookup index

variable {input optimized : ssa.SsaProgram}

theorem CertParts.closures (parts : CertParts input optimized) :
    (programLink (funIndex := none) optimized).funs = (certLayout input optimized).closures (programLink (funIndex := none) input).funs := by
  apply reference_closures_of_preserved_counts (certLayout input optimized)
  · intro index f found
    have rel := paired_lookup parts.paired index
    rw [found] at rel
    cases h : optimized.functions.val[index]? with
    | none => rw [h] at rel; cases rel
    | some g => rw [h] at rel; cases rel with | some hd => exact ⟨g, rfl, hd⟩
  · intro index absent
    have rel := paired_lookup parts.paired index
    rw [absent] at rel
    cases h : optimized.functions.val[index]? with
    | none => rfl
    | some g => rw [h] at rel; cases rel
  · exact certLayout_findEntry parts.paired parts.nonempty
  · exact parts.captures

theorem CertParts.exportIds (parts : CertParts input optimized) :
    (programLink (funIndex := none) optimized).exportId = (programLink (funIndex := none) input).exportId := by
  rw [parts.shape]
  rfl

theorem CertParts.literals (parts : CertParts input optimized) :
    (programLink (funIndex := none) optimized).literal = (programLink (funIndex := none) input).literal := by
  rw [parts.shape]
  rfl

/-- **An unchanged function relocates** (`ReferenceRelocation`, the premise of the row-level
relocation lemmas of `programExt`). -/
theorem CertParts.relocation (parts : CertParts input optimized) {g : ssa.SsaFunction}
    {base relocated : Nat} (pair : PlacedPair input optimized g.mod_atom.val (g, base) (g, relocated)) :
    ReferenceRelocation (certLayout input optimized) g g base relocated (programLink (funIndex := none) input)
      (programLink (funIndex := none) optimized) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ within => certLayout_block parts.paired pair within,
    certLayout_callee parts.paired parts.nonempty, parts.exportIds,
    by rw [parts.closures]; exact BeamcProofs.Opt.FullPassSound.PcLayout.closure_signatures _ _,
    parts.literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩

/-! ## The rows of an unchanged function -/

open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (rewriteBlock)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt programExt_pc_origin programExt_function_code
  resumeAt resumeEdge_relocated instrExt_relocated termBlockExt_relocated blockPc_next_iff
  terminator_before_end functionExt_position)

theorem placed_member {p : ssa.SsaProgram} {m : Nat} {x : ssa.SsaFunction × Nat}
    (h : x ∈ moduleLayout p m) : x.1 ∈ p.functions.val ∧ x.1.mod_atom.val = m := by
  have inFilter := List.mem_filter.mp (place_origin (functions := p.functions.val.filter
    fun f => f.mod_atom.val == m) (start := 0) h)
  exact ⟨inFilter.1, beq_iff_eq.mp inFilter.2⟩

theorem resumeAt_relocated {L : PcLayout} {g : ssa.SsaFunction} {base base' : Nat}
    {link link' : BeamcProofs.Opt.Extracted.CoreToFullSsa.Link}
    (moved : ReferenceRelocation L g g base base' link link') (entry : List ssa.ValId)
    (b : ssa.SsaBlock) (index : Nat) :
    resumeAt g base' entry b index =
      (resumeAt g base entry b index).map (FullSsa.Edge.relocate (L g.mod_atom.val) id) := by
  unfold resumeAt
  split
  · exact resumeEdge_relocated moved entry b.term
  · rfl

/-- **Every row of an unchanged function reads, moved, at its new address** (`RelocParts.rows`). -/
theorem CertParts.read (parts : CertParts input optimized) {external external' : Exports}
    {source target : FullSsa.Program}
    (before : programExt (funIndex := none) input external = some source)
    (after : programExt (funIndex := none) optimized external' = some target)
    {m pc : Nat} {block : FullSsa.Block} (read : (source.blocks m)[pc]? = some block)
    (unchanged : ∀ g base, (g, base) ∈ moduleLayout input m → base ≤ pc → pc < fend (g, base) →
      ∃ base', PlacedPair input optimized m (g, base) (g, base')) :
    (target.blocks m)[certLayout input optimized m pc]? =
      some (rewriteBlock (certLayout input optimized m) id block) := by
  obtain ⟨g, base, old, -, moduleEq, location, oldLink, oldNames, low, cell⟩ :=
    programExt_pc_origin before read
  subst moduleEq
  obtain ⟨n, b, index, rowAt, atPc, origin⟩ :=
    functionExt_position old.entryRead old.lowered (offset := pc - base) cell
  have pcAt : pc = blockPc g base n + index := by omega
  have ends := terminator_before_end (base := base) rowAt
  have high : pc < fend (g, base) := by
    unfold fend
    dsimp only
    rcases origin with ⟨i, instrAt, -⟩ | ⟨last, -⟩
    · have := (List.getElem?_eq_some_iff.mp instrAt).1
      omega
    · omega
  obtain ⟨base', pair⟩ := unchanged g base location low high
  have move := parts.relocation pair
  have targetLocation : (g, base') ∈ moduleLayout optimized g.mod_atom.val := (List.of_mem_zip pair).2
  obtain ⟨new, newLink, newNames⟩ :=
    programExt_function_code after (placed_member targetLocation).1 targetLocation
  have params : new.entry = old.entry := Option.some.inj (new.entryRead.symm.trans old.entryRead)
  have names : new.names = old.names := by
    rw [newNames, oldNames, parts.shape]
    rfl
  have layoutPc : certLayout input optimized g.mod_atom.val pc = blockPc g base' n + index := by
    rw [certLayout_inside parts.paired pair low high]
    have e1 := blockPc_add_base g base n
    have e2 := blockPc_add_base g base' n
    omega
  rcases origin with ⟨i, instrAt, translated⟩ | ⟨last, translated⟩
  · obtain ⟨actual, arrived, lowered⟩ := new.instruction_at rowAt instrAt
    rw [names, newLink, params] at lowered
    rw [oldLink] at translated
    rw [resumeAt_relocated move, instrExt_relocated move (fun _ => rfl) (fun _ => rfl), translated,
      Option.map_some] at lowered
    rw [layoutPc, Option.some.inj lowered]
    exact arrived
  · obtain ⟨actual, arrived, lowered⟩ := new.terminator_at rowAt
    rw [newLink, params] at lowered
    rw [oldLink] at translated
    have hp : base + (pc - base) = blockPc g base n + b.instrs.val.length := by omega
    have next : ∀ r < g.blocks.val.length,
        blockPc g base' r = blockPc g base' n + b.instrs.val.length + 1 ↔
          blockPc g base r = base + (pc - base) + 1 := by
      intro r inside
      rw [hp, blockPc_next_iff rowAt inside.le, blockPc_next_iff rowAt inside.le]
    have relocated := termBlockExt_relocated move old.entry.params.val b.term (base + (pc - base))
      (blockPc g base' n + b.instrs.val.length) next
    rw [relocated, translated, Option.map_some] at lowered
    rw [layoutPc, last, Option.some.inj lowered]
    exact arrived

/-! ## The row checks of an unchanged function -/

open BeamcProofs.Opt.Extracted.RelocatedCodeRegion (RowLayout)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (termBlockExt)
open BeamcProofs.Spec.FullSsa

/-- A terminator row is not a wait row (as `LowerRtReductionLink.termBlockExt_not_wait`). -/
theorem termBlockExt_not_wait {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {control : ssa.SsaTerm} {link : BeamcProofs.Opt.Extracted.CoreToFullSsa.Link} {pc : Nat}
    {body : ExtBlock}
    (run : termBlockExt f base entry control link pc = some (.ext body)) : ¬ body.waits := by
  unfold termBlockExt at run
  split at run
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
    obtain ⟨_, _, _, _, run⟩ := run
    unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerSelect at run
    repeat' split at run
    all_goals
      (try simp only [Block.ext.injEq] at run)
      (try subst run)
      simp_all [ExtBlock.waits]
  · simp [Option.map_eq_some_iff] at run

/-- **Every row of an unchanged function passes the row check of the map** (`RelocParts.checked`):
the map steps by one inside the function and is monotone, so fallthroughs stay adjacent and
every jump keeps its direction. -/
theorem CertParts.checked (parts : CertParts input optimized) {external : Exports}
    {source : FullSsa.Program} (before : programExt (funIndex := none) input external = some source)
    {point : Point} {row : FullSsa.Block}
    (read : (source.blocks point.modAtom)[point.pc]? = some row)
    (unchanged : ∀ g base, (g, base) ∈ moduleLayout input point.modAtom → base ≤ point.pc →
      point.pc < fend (g, base) →
      ∃ base', PlacedPair input optimized point.modAtom (g, base) (g, base')) :
    RowLayout (certLayout input optimized) point row := by
  obtain ⟨g, base, old, -, moduleEq, location, -, -, low, cell⟩ := programExt_pc_origin before read
  obtain ⟨n, b, index, rowAt, atPc, origin⟩ :=
    functionExt_position old.entryRead old.lowered (offset := point.pc - base) cell
  have ends := terminator_before_end (base := base) rowAt
  have high : point.pc < fend (g, base) := by
    unfold fend
    dsimp only
    rcases origin with ⟨i, instrAt, -⟩ | ⟨last, -⟩
    · have := (List.getElem?_eq_some_iff.mp instrAt).1
      omega
    · omega
  have location' : (g, base) ∈ moduleLayout input point.modAtom := by rw [← moduleEq]; exact location
  obtain ⟨base', pair⟩ := unchanged g base location' low high
  have step := certLayout_succ parts.paired parts.nonempty pair low high
  have mono := fun {p q : Nat} (le : p ≤ q) => certLayout_mono parts.paired point.modAtom
    (input := input) (optimized := optimized) le
  refine ⟨fun _ => step, fun dest _ => ⟨fun h => ?_, fun h => mono h⟩, ?_⟩
  · by_contra over
    have := mono (show point.pc + 1 ≤ dest by omega)
    omega
  · intro body isExt waits dest
    -- a wait row translates an instruction, so the next row is still in the function
    have inside : point.pc + 1 < fend (g, base) := by
      rcases origin with ⟨i, instrAt, -⟩ | ⟨last, translated⟩
      · have := (List.getElem?_eq_some_iff.mp instrAt).1
        unfold fend
        dsimp only
        omega
      · exfalso
        have rowEq : row = .ext body := isExt
        rw [rowEq] at translated
        exact termBlockExt_not_wait translated waits
    have step' := certLayout_succ parts.paired parts.nonempty pair (by omega) inside
    refine ⟨fun h => ?_, fun h => mono h⟩
    by_contra over
    have := mono (show point.pc + 1 + 1 ≤ dest by omega)
    omega

/-! ## Which function a PC belongs to -/

/-- The end of a placement starting at `s`. -/
def pend : List ssa.SsaFunction → Nat → Nat
  | [], s => s
  | f :: rest, s => pend rest (fend (f, s))

theorem pend_ge : ∀ (l : List ssa.SsaFunction) (s : Nat), s ≤ pend l s
  | [], s => le_rfl
  | f :: rest, s => by
    have := pend_ge rest (fend (f, s))
    have grow : s ≤ fend (f, s) := by rw [fend_cons, blockPc_add_base]; omega
    exact grow.trans this

/-- Every PC from the start of a placement lies in one of its intervals, or past its end. -/
theorem place_cover {l : List ssa.SsaFunction} :
    ∀ {s p : Nat}, s ≤ p → (∃ x ∈ placeFunctions l s, x.2 ≤ p ∧ p < fend x) ∨ pend l s ≤ p := by
  induction l with
  | nil => intro s p _; exact .inr (by simpa [pend] using ‹s ≤ p›)
  | cons f rest ih =>
    intro s p low
    rw [place_cons]
    by_cases here : p < fend (f, s)
    · exact .inl ⟨(f, s), List.mem_cons_self, low, here⟩
    · rcases ih (s := fend (f, s)) (p := p) (by omega) with ⟨x, mem, hx⟩ | beyond
      · exact .inl ⟨x, List.mem_cons_of_mem _ mem, hx⟩
      · exact .inr beyond

/-- The function that owns a PC of a placement (its id), or `none` past every interval. -/
def ownerIn : List (ssa.SsaFunction × Nat) → Nat → Option Nat
  | [], _ => none
  | y :: ys, q => if y.2 ≤ q ∧ q < fend y then some y.1.id.val else ownerIn ys q

theorem ownerIn_place {l : List ssa.SsaFunction} :
    ∀ {s q : Nat} {y : ssa.SsaFunction × Nat}, y ∈ placeFunctions l s → y.2 ≤ q → q < fend y →
      ownerIn (placeFunctions l s) q = some y.1.id.val := by
  induction l with
  | nil => intro s q y mem; simp [place_nil] at mem
  | cons f rest ih =>
    intro s q y mem low high
    rw [place_cons] at mem ⊢
    unfold ownerIn
    rcases List.mem_cons.mp mem with rfl | later
    · rw [if_pos ⟨low, high⟩]
    · have yLow := place_ge later
      have notHere : ¬ ((f, s).2 ≤ q ∧ q < fend (f, s)) := by
        rw [fend_cons]; dsimp only; omega
      rw [if_neg notHere]
      exact ih later low high

theorem ownerIn_beyond {l : List ssa.SsaFunction} :
    ∀ {s q : Nat}, pend l s ≤ q → ownerIn (placeFunctions l s) q = none := by
  induction l with
  | nil => intro s q _; rfl
  | cons f rest ih =>
    intro s q beyond
    rw [place_cons]
    unfold ownerIn
    have := pend_ge rest (fend (f, s))
    have notHere : ¬ ((f, s).2 ≤ q ∧ q < fend (f, s)) := by
      simp only [pend] at beyond; dsimp only; omega
    rw [if_neg notHere]
    exact ih beyond

/-- Past the end of the input placement the map stays past the end of the output one. -/
theorem relocPc_beyond {l l' : List ssa.SsaFunction} (paired : List.Forall₂ SameFunctionHeader l l') :
    ∀ {s s' p : Nat}, pend l s ≤ p →
      pend l' s' ≤ relocPc (placeFunctions l s) (placeFunctions l' s') s s' p := by
  induction paired with
  | nil => intro s s' p _; rw [place_nil, place_nil]; unfold relocPc; simp [pend]
  | @cons f g rest rest' head tail ih =>
    intro s s' p beyond
    rw [place_cons, place_cons]
    unfold relocPc
    have := pend_ge rest (fend (f, s))
    simp only [pend] at beyond ⊢
    have notHere : ¬ p < fend (f, s) := by omega
    rw [if_neg notHere]
    exact ih beyond

theorem forall₂_zip {α β : Type} {R : α → β → Prop} :
    ∀ {A : List α} {B : List β}, List.Forall₂ R A B → ∀ {x}, x ∈ A → ∃ y, (x, y) ∈ A.zip B ∧ R x y
  | [], [], .nil, _, h => by cases h
  | a :: aa, b :: bb, .cons hab rest, x, h => by
    rcases List.mem_cons.mp h with rfl | later
    · exact ⟨b, by simp, hab⟩
    · obtain ⟨y, mem, r⟩ := forall₂_zip rest later
      exact ⟨y, by simp [mem], r⟩

/-- **The owner of a target PC**: the id of the optimized function whose interval holds it, or
the number of functions (no function) past every interval. -/
def certOwner (input optimized : ssa.SsaProgram) (pt : BeamcProofs.Spec.FullMachine.Point) : Nat :=
  (ownerIn (moduleLayout optimized pt.modAtom) pt.pc).getD optimized.functions.val.length

/-- A PC inside an input function maps into its counterpart's interval, which owns it. -/
theorem certOwner_inside {input optimized : ssa.SsaProgram}
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    (nonempty' : ∀ g ∈ optimized.functions.val, 0 < g.blocks.val.length)
    {m p : Nat} {x y : ssa.SsaFunction × Nat} (pair : PlacedPair input optimized m x y)
    (low : x.2 ≤ p) (high : p < fend x) :
    certOwner input optimized ⟨m, certLayout input optimized m p⟩ = y.1.id.val := by
  have yMem : y ∈ moduleLayout optimized m := (List.of_mem_zip pair).2
  have yGrows : y.2 < fend y := blockPc_pos
    (nonempty' _ (List.mem_filter.mp (place_origin (start := 0) yMem)).1) le_rfl
  rw [certLayout_place paired pair low high]
  unfold certOwner
  obtain ⟨l, l', -, -, -, ho⟩ := located paired m
  dsimp only
  rw [ho] at yMem ⊢
  rw [ownerIn_place yMem (by omega) (by omega)]
  rfl

/-- A PC past every input function of its module maps past every output function. -/
theorem certOwner_beyond {input optimized : ssa.SsaProgram}
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    {m p : Nat} (beyond : ∀ x ∈ moduleLayout input m, ¬ (x.2 ≤ p ∧ p < fend x)) :
    certOwner input optimized ⟨m, certLayout input optimized m p⟩ = optimized.functions.val.length := by
  obtain ⟨l, l', pl, -, hi, ho⟩ := located paired m
  rw [hi] at beyond
  have past : pend l 0 ≤ p := by
    rcases place_cover (l := l) (s := 0) (p := p) (Nat.zero_le _) with ⟨x, mem, hx⟩ | h
    · exact (beyond x mem hx).elim
    · exact h
  unfold certOwner certLayout
  dsimp only
  rw [hi, ho, ownerIn_beyond (relocPc_beyond pl past)]
  rfl

theorem place_end_le {l : List ssa.SsaFunction} :
    ∀ {s : Nat} {x : ssa.SsaFunction × Nat}, x ∈ placeFunctions l s → fend x ≤ pend l s := by
  induction l with
  | nil => intro s x h; simp [place_nil] at h
  | cons f rest ih =>
    intro s x h
    rw [place_cons] at h
    rcases List.mem_cons.mp h with rfl | later
    · exact pend_ge rest _
    · exact ih later

theorem placed_member' {p : ssa.SsaProgram} {m : Nat} {x : ssa.SsaFunction × Nat}
    (h : x ∈ moduleLayout p m) : x.1 ∈ p.functions.val ∧ x.1.mod_atom.val = m := by
  have inFilter := List.mem_filter.mp (place_origin (functions := p.functions.val.filter
    fun f => f.mod_atom.val == m) (start := 0) h)
  exact ⟨inFilter.1, beq_iff_eq.mp inFilter.2⟩

/-- Function ids are distinct and below the number of functions (`f.id = index`, checked by
`wf::check_program`). -/
structure CertIds (p : ssa.SsaProgram) : Prop where
  distinct : p.functions.val.Pairwise (fun a b => a.id.val ≠ b.id.val)
  bounded : ∀ f ∈ p.functions.val, f.id.val < p.functions.val.length

theorem place_unique {l : List ssa.SsaFunction} (distinct : l.Pairwise (fun a b => a.id.val ≠ b.id.val)) :
    ∀ {s : Nat} {x x' : ssa.SsaFunction × Nat}, x ∈ placeFunctions l s → x' ∈ placeFunctions l s →
      x.1.id.val = x'.1.id.val → x = x' := by
  induction l with
  | nil => intro s x x' h; simp [place_nil] at h
  | cons f rest ih =>
    intro s x x' hx hx' same
    rw [place_cons] at hx hx'
    have restDistinct := (List.pairwise_cons.mp distinct).2
    have headFresh := (List.pairwise_cons.mp distinct).1
    rcases List.mem_cons.mp hx with rfl | later <;> rcases List.mem_cons.mp hx' with rfl | later'
    · rfl
    · exact absurd same (headFresh _ (place_origin later'))
    · exact absurd same.symm (headFresh _ (place_origin later))
    · exact ih restDistinct later later' same

/-- **The inverse of the owner**: a PC whose image is owned by an input function lies in it. -/
theorem certOwner_inv {input optimized : ssa.SsaProgram}
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    (nonempty' : ∀ g ∈ optimized.functions.val, 0 < g.blocks.val.length) (ids : CertIds input)
    {m p : Nat} {g : ssa.SsaFunction} {base : Nat} (placed : (g, base) ∈ moduleLayout input m)
    (owned : certOwner input optimized ⟨m, certLayout input optimized m p⟩ = g.id.val) :
    base ≤ p ∧ p < fend (g, base) := by
  have hi : moduleLayout input m =
      placeFunctions (input.functions.val.filter fun f => f.mod_atom.val == m) 0 := rfl
  have ho : moduleLayout optimized m =
      placeFunctions (optimized.functions.val.filter fun f => f.mod_atom.val == m) 0 := rfl
  have pl := filter_forall₂ paired m
  have distinct := List.Pairwise.sublist (List.filter_sublist (p := fun f => f.mod_atom.val == m))
    ids.distinct
  generalize input.functions.val.filter (fun f => f.mod_atom.val == m) = l at hi pl distinct
  generalize optimized.functions.val.filter (fun f => f.mod_atom.val == m) = l' at ho pl
  rcases place_cover (l := l) (s := 0) (p := p) (Nat.zero_le _) with ⟨x, mem, low, high⟩ | past
  · have xMem : x ∈ moduleLayout input m := by rw [hi]; exact mem
    obtain ⟨y, pair, header⟩ := forall₂_zip (place_forall₂ pl 0 0) mem
    rw [← hi, ← ho] at pair
    rw [certOwner_inside paired nonempty' pair low high, header.id] at owned
    rw [hi] at placed
    have := place_unique distinct mem placed owned
    subst this
    exact ⟨low, high⟩
  · exfalso
    have beyond : ∀ x ∈ moduleLayout input m, ¬ (x.2 ≤ p ∧ p < fend x) := by
      intro x mem ⟨_, high⟩
      rw [hi] at mem
      have := place_end_le mem
      omega
    rw [certOwner_beyond paired beyond] at owned
    have gIn : g ∈ input.functions.val := (placed_member' placed).1
    have bound := ids.bounded g gIn
    rw [← paired.length_eq] at owned
    omega

theorem certOwner_at {input optimized : ssa.SsaProgram} {m q : Nat} {y : ssa.SsaFunction × Nat}
    (mem : y ∈ moduleLayout optimized m) (low : y.2 ≤ q) (high : q < fend y) :
    certOwner input optimized ⟨m, q⟩ = y.1.id.val := by
  unfold certOwner
  dsimp only
  have found := ownerIn_place (l := optimized.functions.val.filter fun f => f.mod_atom.val == m)
    (s := 0) mem low high
  rw [show ownerIn (moduleLayout optimized m) q = some y.1.id.val from found]
  rfl

theorem layout_cover (p : ssa.SsaProgram) (m pc : Nat) :
    (∃ x ∈ moduleLayout p m, x.2 ≤ pc ∧ pc < fend x) ∨
      ∀ x ∈ moduleLayout p m, ¬ (x.2 ≤ pc ∧ pc < fend x) := by
  rcases place_cover (l := p.functions.val.filter fun f => f.mod_atom.val == m) (s := 0) (p := pc)
      (Nat.zero_le _) with h | past
  · exact .inl h
  · refine .inr fun x mem ⟨_, high⟩ => ?_
    have := place_end_le (l := p.functions.val.filter fun f => f.mod_atom.val == m) (s := 0) mem
    omega

end BeamcProofs.RouteB.Checker.Placement

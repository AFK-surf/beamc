import BeamcProofs.Opt.FullPassSound.Shared.FunctionEdit
import BeamcProofs.Opt.Extracted.CoreToFullSsaLink
import BeamcProofs.Opt.FullPassSound.Gvn.LoweringSubstitution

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

local elab "linkHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private abbrev placeFunctions := linkHelper% placeFunctions
private abbrev moduleLayout := linkHelper% moduleLayout
private abbrev findEntry := linkHelper% findEntry
private abbrev calleeImpl := linkHelper% callee

/-- The end of a placed function's code interval. -/
def fend (x : ssa.SsaFunction × Nat) : Nat := blockPc x.1 x.2 x.1.blocks.val.length

theorem blockPc_add_base (f : ssa.SsaFunction) (base row : Nat) :
    blockPc f base row = base + blockPc f 0 row :=
  BeamcProofs.Opt.FullPassSound.reference_blockPc_add_base f base row

/-- `pc` is in the placed function's interval, or is its entry. -/
def Covers (x : ssa.SsaFunction × Nat) (pc : Nat) : Prop := x.2 ≤ pc ∧ (pc < fend x ∨ pc = x.2)

instance (x : ssa.SsaFunction × Nat) (pc : Nat) : Decidable (Covers x pc) := by
  unfold Covers; infer_instance

/-- The PC map between two placements of one module: the first function whose interval (or
entry) covers `pc` translates it to its counterpart. -/
def relocPc : List (ssa.SsaFunction × Nat) → List (ssa.SsaFunction × Nat) → Nat → Nat
  | x :: xs, y :: ys, pc => if Covers x pc then y.2 + (pc - x.2) else relocPc xs ys pc
  | _, _, pc => pc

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

/-- **The translation of a paired placement.** For a positionally paired `(x, y)` whose interval
(or entry) covers `pc`, the map sends `pc` to the same offset from `y`'s base. -/
theorem relocPc_place {l l' : List ssa.SsaFunction} (paired : List.Forall₂ SameFunctionHeader l l')
    (nonempty : ∀ f ∈ l, 0 < f.blocks.val.length) (b b' pc : Nat)
    {x y : ssa.SsaFunction × Nat} (pair : (x, y) ∈ (placeFunctions l b).zip (placeFunctions l' b'))
    (covers : Covers x pc) :
    relocPc (placeFunctions l b) (placeFunctions l' b') pc = y.2 + (pc - x.2) := by
  induction paired generalizing b b' with
  | nil => simp [place_nil] at pair
  | @cons f g rest rest' head tail ih =>
    rw [place_cons, place_cons] at pair ⊢
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at pair
    unfold relocPc
    rcases pair with ⟨rfl, rfl⟩ | later
    · rw [if_pos covers]
    · have tailNonempty : ∀ f ∈ rest, 0 < f.blocks.val.length :=
        fun h m => nonempty h (List.mem_cons_of_mem _ m)
      have notHere : ¬ Covers (f, b) pc := by
        have xMember : x ∈ placeFunctions rest (blockPc f b f.blocks.val.length) :=
          (List.of_mem_zip later).1
        have xLow := place_ge xMember
        have grows : b < blockPc f b f.blocks.val.length :=
          blockPc_pos (nonempty f List.mem_cons_self) le_rfl
        obtain ⟨low, -⟩ := covers
        unfold Covers fend
        dsimp only
        omega
      rw [if_neg notHere]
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

/-- **The PC map of a certified optimization**: module by module, the translation of the paired
placements. -/
def certLayout (input optimized : ssa.SsaProgram) : PcLayout :=
  fun modAtom => relocPc (moduleLayout input modAtom) (moduleLayout optimized modAtom)

/-- Two placed functions at the same position of a module's placements. -/
def PlacedPair (input optimized : ssa.SsaProgram) (modAtom : Nat) (x y : ssa.SsaFunction × Nat) :
    Prop :=
  (x, y) ∈ (moduleLayout input modAtom).zip (moduleLayout optimized modAtom)

theorem certLayout_covers {input optimized : ssa.SsaProgram}
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    (nonempty : ∀ f ∈ input.functions.val, 0 < f.blocks.val.length)
    {modAtom pc : Nat} {x y : ssa.SsaFunction × Nat} (pair : PlacedPair input optimized modAtom x y)
    (covers : Covers x pc) :
    certLayout input optimized modAtom pc = y.2 + (pc - x.2) := by
  obtain ⟨l, l', pl, sub, hi, ho⟩ := located paired modAtom
  unfold PlacedPair at pair
  unfold certLayout
  rw [hi, ho] at pair ⊢
  exact relocPc_place pl (fun f m => nonempty f (sub f m)) 0 0 pc pair covers

/-- **Entries go to entries**: the entry PC of every placed function, changed or not, maps to
its counterpart's. -/
theorem certLayout_entry {input optimized : ssa.SsaProgram}
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    (nonempty : ∀ f ∈ input.functions.val, 0 < f.blocks.val.length)
    {modAtom : Nat} {x y : ssa.SsaFunction × Nat} (pair : PlacedPair input optimized modAtom x y) :
    certLayout input optimized modAtom x.2 = y.2 := by
  rw [certLayout_covers paired nonempty pair ⟨le_rfl, .inr rfl⟩, Nat.sub_self, Nat.add_zero]

/-- **Inside an unchanged function** the map is the translation of its interval. -/
theorem certLayout_inside {input optimized : ssa.SsaProgram}
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    (nonempty : ∀ f ∈ input.functions.val, 0 < f.blocks.val.length)
    {modAtom pc : Nat} {x y : ssa.SsaFunction × Nat} (pair : PlacedPair input optimized modAtom x y)
    (low : x.2 ≤ pc) (high : pc < fend x) :
    certLayout input optimized modAtom pc = y.2 + (pc - x.2) :=
  certLayout_covers paired nonempty pair ⟨low, .inl high⟩

/-- Block entries of an unchanged function move with it (`ReferenceRelocation.blockLocation`). -/
theorem certLayout_block {input optimized : ssa.SsaProgram}
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    (nonempty : ∀ f ∈ input.functions.val, 0 < f.blocks.val.length)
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
  rw [certLayout_inside paired nonempty pair low high, blockPc_add_base f relocated,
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
      ((BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink input).callee idFn)
      ((BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink optimized).callee idFn) := by
  change LinkedCallee _ (calleeImpl input idFn) (calleeImpl optimized idFn)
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
    (programLink optimized).funs = (certLayout input optimized).closures (programLink input).funs := by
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
    (programLink optimized).exportId = (programLink input).exportId := by
  rw [parts.shape]
  rfl

theorem CertParts.literals (parts : CertParts input optimized) :
    (programLink optimized).literal = (programLink input).literal := by
  rw [parts.shape]
  rfl

/-- **An unchanged function relocates** (`ReferenceRelocation`, the premise of the row-level
relocation lemmas of `programExt`). -/
theorem CertParts.relocation (parts : CertParts input optimized) {g : ssa.SsaFunction}
    {base relocated : Nat} (pair : PlacedPair input optimized g.mod_atom.val (g, base) (g, relocated)) :
    ReferenceRelocation (certLayout input optimized) g g base relocated (programLink input)
      (programLink optimized) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ within => certLayout_block parts.paired parts.nonempty pair within,
    certLayout_callee parts.paired parts.nonempty, parts.exportIds,
    by rw [parts.closures]; exact BeamcProofs.Opt.FullPassSound.PcLayout.closure_signatures _ _,
    parts.literals⟩

end BeamcProofs.RouteB.Checker.Placement

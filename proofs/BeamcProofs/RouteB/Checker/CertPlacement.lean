import BeamcProofs.Opt.FullPassSound.Shared.FunctionEdit
import BeamcProofs.Opt.Extracted.CoreToFullSsaLink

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
open BeamcProofs.Opt.FullPassSound (PcLayout SameFunctionHeader)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc blockPc_pos)

local elab "linkHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private abbrev placeFunctions := linkHelper% placeFunctions
private abbrev moduleLayout := linkHelper% moduleLayout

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

end BeamcProofs.RouteB.Checker.Placement

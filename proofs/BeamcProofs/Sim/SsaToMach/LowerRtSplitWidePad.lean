/-
L1 (stage 101, Route B): the padded reference function `U`.

`U` is `f` with each split instruction padded by zero-word heap checks to the length of its
chunk rows, the original instruction at the chain's last fallible row `w` (the last row for an
update chain, the middle row for the two-pass lookup). `U` has the layout of the split function
`T` (same row counts per block), and differs from `f` only in heap checks, so `f`'s program refines
into `U`'s by `LowerRtResumable.erased_stage .heap`.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideOuter
import BeamcProofs.Sim.SsaToMach.LowerRtPlacement

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Pad

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open Outer
open BeamcProofs.Sim.SsaToMach.LowerRtPlacement (RuntimeCheck)

/-- The zero-word heap check `U` pads with. -/
def hc : ssa.SsaInstr := .HeapCheck 0#u32

/-- The chain's last fallible row: the middle row for a lookup, else the last. -/
def wideAt (i : ssa.SsaInstr) (n : Nat) : Nat :=
  match i with
  | .Prim _ .MapGetElements _ _ => n / 2
  | _ => n - 1

/-- The padding of one split instruction with `n` chunk rows. -/
def padOf (i : ssa.SsaInstr) (n : Nat) : List ssa.SsaInstr :=
  List.replicate (wideAt i n) hc ++ [i] ++ List.replicate (n - 1 - wideAt i n) hc

/-- `old` (the rows of `f`), `new` (of the split function) and `pad` (of `U`) side by side. -/
inductive PadRows : List ssa.SsaInstr → List ssa.SsaInstr → List ssa.SsaInstr → Prop
  | nil : PadRows [] [] []
  | keep {old new pad : List ssa.SsaInstr} (i : ssa.SsaInstr) :
      PadRows old new pad → PadRows (old ++ [i]) (new ++ [i]) (pad ++ [i])
  | split {old new pad : List ssa.SsaInstr} (i : ssa.SsaInstr) (rows : List ssa.SsaInstr) :
      PadRows old new pad → 0 < rows.length →
      PadRows (old ++ [i]) (new ++ rows) (pad ++ padOf i rows.length)

theorem wideAt_lt (i : ssa.SsaInstr) {n : Nat} (h : 0 < n) : wideAt i n < n := by
  unfold wideAt; split <;> omega

theorem padOf_length (i : ssa.SsaInstr) {n : Nat} (h : 0 < n) : (padOf i n).length = n := by
  have := wideAt_lt i h
  simp [padOf]; omega

theorem PadRows.length {old new pad : List ssa.SsaInstr} (r : PadRows old new pad) :
    pad.length = new.length := by
  induction r with
  | nil => rfl
  | keep _ _ ih => simp [ih]
  | split i rows _ pos ih => simp [ih, padOf_length i pos]

theorem filter_hc (n : Nat) : (List.replicate n hc).filter RuntimeCheck.heap.keepInstruction = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, List.filter_cons, hc, RuntimeCheck.keepInstruction, ih]

theorem PadRows.filter {old new pad : List ssa.SsaInstr} (r : PadRows old new pad) :
    pad.filter RuntimeCheck.heap.keepInstruction = old.filter RuntimeCheck.heap.keepInstruction := by
  induction r with
  | nil => rfl
  | keep _ _ ih => simp [List.filter_append, ih]
  | split i rows _ _ ih =>
    simp only [List.filter_append, ih, padOf, filter_hc, List.nil_append, List.append_assoc,
      List.singleton_append]
    rw [List.filter_cons, List.filter_cons, filter_hc, List.filter_nil]

/-- A split rows relation has a padding. -/
theorem SplitRows.pad {V : List ssa.ValType} {t0 t : Nat} {old new : List ssa.SsaInstr}
    (r : SplitRows V t0 old new t) : ∃ pad, PadRows old new pad := by
  induction r with
  | nil => exact ⟨[], .nil⟩
  | keep i _ ih =>
    obtain ⟨pad, hp⟩ := ih
    exact ⟨_, .keep i hp⟩
  | split i chunk types n0 _ _ _ _ ok ih =>
    obtain ⟨pad, hp⟩ := ih
    have pos : 0 < chunk.val.length := by
      have := Check.split_chunks_ok_pos ok
      simpa using this
    exact ⟨_, .split i chunk.val hp pos⟩

/-- A block of `g` with its rows replaced by `rows` when they fit a vector (always, below). -/
def withRows (blk : ssa.SsaBlock) (rows : List ssa.SsaInstr) : ssa.SsaBlock :=
  if h : rows.length ≤ Usize.max then { blk with instrs := alloc.vec.Vec.from rows h } else blk

/-- **The padded function `U`.** From the split function `g` of `f`, each block's rows are
replaced by their padding; `U` is `f` with these blocks (`f`'s header and value types), so it
differs from `f` only in heap checks. -/
theorem exists_padded {f g : ssa.SsaFunction} {all : U32}
    (h : lower_rt.split_wide_ops_checked f all = ok (g, true)) :
    ∃ u : ssa.SsaFunction, u = { f with blocks := u.blocks } ∧
      u.blocks.val.length = g.blocks.val.length ∧
      ∀ b (h1 : b < f.blocks.val.length) (h2 : b < g.blocks.val.length) (h3 : b < u.blocks.val.length),
        SameShell g.blocks.val[b] u.blocks.val[b] ∧
        PadRows f.blocks.val[b].instrs.val g.blocks.val[b].instrs.val u.blocks.val[b].instrs.val := by
  obtain ⟨-, -, -, -, -, -, -, -, glen, T, -, -, rows⟩ := split_checked_spec h
  have choice : ∀ b, ∃ pad : List ssa.SsaInstr, ∀ (h1 : b < f.blocks.val.length) (h2 : b < g.blocks.val.length),
      PadRows f.blocks.val[b].instrs.val g.blocks.val[b].instrs.val pad := by
    intro b
    by_cases h1 : b < f.blocks.val.length
    · have h2 : b < g.blocks.val.length := by omega
      obtain ⟨pad, hp⟩ := SplitRows.pad (rows b h1 h2).2
      exact ⟨pad, fun _ _ => hp⟩
    · exact ⟨[], fun h1' => absurd h1' h1⟩
  choose P hP using choice
  let L := g.blocks.val.mapIdx fun b blk => withRows blk (P b)
  have hL : L.length ≤ Usize.max := by simp only [L, List.length_mapIdx]; exact g.blocks.property
  refine ⟨{ f with blocks := alloc.vec.Vec.from L hL }, rfl, by simp [L], ?_⟩
  intro b h1 h2 h3
  have pr := hP b h1 h2
  have fits : (P b).length ≤ Usize.max := by
    rw [pr.length]; exact g.blocks.val[b].instrs.property
  simp only [alloc.vec.Vec.from_val, L, List.getElem_mapIdx, withRows, dif_pos fits]
  exact ⟨⟨rfl, rfl, rfl⟩, pr⟩

/-- **`U` is `f` up to heap checks**: the shape `LowerRtResumable.erased_stage .heap` takes. -/
theorem padded_shape {f g u : ssa.SsaFunction} {all : U32}
    (h : lower_rt.split_wide_ops_checked f all = ok (g, true))
    (hu : u = { f with blocks := u.blocks }) (ulen : u.blocks.val.length = g.blocks.val.length)
    (each : ∀ b (h1 : b < f.blocks.val.length) (h2 : b < g.blocks.val.length) (h3 : b < u.blocks.val.length),
      SameShell g.blocks.val[b] u.blocks.val[b] ∧
      PadRows f.blocks.val[b].instrs.val g.blocks.val[b].instrs.val u.blocks.val[b].instrs.val) :
    LowerRtPlacement.functionHeader u = LowerRtPlacement.functionHeader f ∧
      u.blocks.val.map (LowerRtPlacement.blockWithoutChecks .heap) =
        f.blocks.val.map (LowerRtPlacement.blockWithoutChecks .heap) := by
  obtain ⟨-, -, -, -, -, -, -, -, glen, T, -, -, rows⟩ := split_checked_spec h
  refine ⟨?_, ?_⟩
  · calc LowerRtPlacement.functionHeader u = LowerRtPlacement.functionHeader { f with blocks := u.blocks } :=
          congrArg _ hu
      _ = LowerRtPlacement.functionHeader f := rfl
  · apply List.ext_getElem (by simp; omega)
    intro b h1 h2
    simp only [List.getElem_map, LowerRtPlacement.blockWithoutChecks]
    have hf : b < f.blocks.val.length := by simpa using h2
    have hg : b < g.blocks.val.length := by omega
    have hu' : b < u.blocks.val.length := by simpa using h1
    obtain ⟨⟨i1, p1, t1⟩, pad⟩ := each b hf hg hu'
    obtain ⟨⟨i2, p2, t2⟩, -⟩ := rows b hf hg
    rw [i1, i2, p1, p2, t1, t2, pad.filter]

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Pad

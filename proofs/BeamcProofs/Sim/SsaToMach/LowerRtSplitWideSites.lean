/-
L1 (stage 101, Route B): the padded function with its split sites, and rows of a translated
function by block and row.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideTri
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideTwin
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideDispatch

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Sites

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open Outer Pad Rows3 Congr

/-- **The padded function with its sites.** -/
theorem exists_padded3 {f g : ssa.SsaFunction} {all : U32}
    (h : lower_rt.split_wide_ops_checked f all = ok (g, true)) :
    ∃ u : ssa.SsaFunction, u = { f with blocks := u.blocks } ∧
      u.blocks.val.length = g.blocks.val.length ∧ g.blocks.val.length = f.blocks.val.length ∧
      ∃ T : Nat → Nat, T 0 = f.val_types.val.length ∧
      ∀ b (h1 : b < f.blocks.val.length) (h2 : b < g.blocks.val.length) (h3 : b < u.blocks.val.length),
        SameShell f.blocks.val[b] g.blocks.val[b] ∧ SameShell g.blocks.val[b] u.blocks.val[b] ∧
        ∃ sites, Tri g.val_types.val (T b) f.blocks.val[b].instrs.val g.blocks.val[b].instrs.val
          u.blocks.val[b].instrs.val (T (b + 1)) sites := by
  obtain ⟨-, -, -, -, -, -, -, -, glen, T, T0, -, rows⟩ := split_checked_spec h
  have choice : ∀ b, ∃ pad : List ssa.SsaInstr, ∃ sites, ∀ (h1 : b < f.blocks.val.length)
      (h2 : b < g.blocks.val.length),
      Tri g.val_types.val (T b) f.blocks.val[b].instrs.val g.blocks.val[b].instrs.val pad (T (b + 1)) sites := by
    intro b
    by_cases h1 : b < f.blocks.val.length
    · have h2 : b < g.blocks.val.length := by omega
      obtain ⟨pad, sites, hp⟩ := SplitRows.tri (rows b h1 h2).2
      exact ⟨pad, sites, fun _ _ => hp⟩
    · exact ⟨[], [], fun h1' => absurd h1' h1⟩
  choose P S hP using choice
  let L := g.blocks.val.mapIdx fun b blk => withRows blk (P b)
  have hL : L.length ≤ Usize.max := by simp only [L, List.length_mapIdx]; exact g.blocks.property
  refine ⟨{ f with blocks := alloc.vec.Vec.from L hL }, rfl, by simp [L], glen, T, T0, ?_⟩
  intro b h1 h2 h3
  have pr := hP b h1 h2
  have fits : (P b).length ≤ Usize.max := by
    rw [pr.length]; exact g.blocks.val[b].instrs.property
  refine ⟨(rows b h1 h2).1, ?_⟩
  simp only [alloc.vec.Vec.from_val, L, List.getElem_mapIdx, withRows, dif_pos fits]
  exact ⟨⟨rfl, rfl, rfl⟩, S b, pr⟩

/-- **A PC inside a translated function is a row of one block.** -/
theorem pc_decompose (f : ssa.SsaFunction) (base pc : Nat) (lo : base ≤ pc)
    (hi : pc < blockPc f base f.blocks.val.length) :
    ∃ b blk k, f.blocks.val[b]? = some blk ∧ k ≤ blk.instrs.val.length ∧ pc = blockPc f base b + k := by
  classical
  have ex : ∃ n, pc < blockPc f base n := ⟨_, hi⟩
  let n := Nat.find ex
  have hn : pc < blockPc f base n := Nat.find_spec ex
  have b0 : blockPc f base 0 = base := by simp [blockPc]
  have npos : 0 < n := by
    by_contra z
    have : n = 0 := by omega
    rw [this, b0] at hn; omega
  have below : ¬ pc < blockPc f base (n - 1) := Nat.find_min ex (by omega)
  have nle : n ≤ f.blocks.val.length := by
    by_contra gt
    have := Nat.find_min' ex hi
    omega
  obtain ⟨blk, hblk⟩ : ∃ blk, f.blocks.val[n - 1]? = some blk :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have succ := blockPc_succ (base := base) hblk
  rw [show n - 1 + 1 = n by omega] at succ
  exact ⟨n - 1, blk, pc - blockPc f base (n - 1), hblk, by omega, by omega⟩

/-- The rows a split instruction is checked against are primitive rows. -/
theorem split_chunks_prim {ins : ssa.SsaInstr} {rows : Slice ssa.SsaInstr} {n0 : Usize}
    {types : Slice ssa.ValType} (h : lower_rt.split_chunks_ok ins rows n0 types = ok true) :
    ∀ r ∈ rows.val, ∃ rd op ra fl, r = .Prim rd op ra fl := by
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨dsts, op, args, fail, rfl, kinds⟩ := Check.split_chunks_ok_cases h
  rcases kinds with ⟨kind, hk, nz, hc⟩ | ⟨size, idxs, inplace, rfl, hc⟩ | ⟨rfl, hc⟩
  · obtain ⟨_, _, _, _, ⟨P, _, _, each⟩, _, _⟩ := Check.map_put_chain_ok_spec hk nz hc
    obtain ⟨⟨rd, ra, hrow, -⟩, -⟩ := each j hj
    exact ⟨rd, op, ra, fail, hrow⟩
  · obtain ⟨_, _, _, _, ⟨P, _, _, each⟩, _, _⟩ := Check.update_record_chain_ok_spec hc
    obtain ⟨rd, ri, ip, ra, hrow, -⟩ := each j hj
    exact ⟨rd, _, ra, fail, hrow⟩
  · obtain ⟨odd, _, _, Q, _, lead, hL, lastRow, _, _, _, _⟩ := Check.map_get_chunks_ok_spec hc
    set L := rows.val.length / 2
    by_cases j1 : j < L
    · obtain ⟨⟨h1, h2, r1, -, -, -⟩, -⟩ := lead j j1
      obtain ⟨rd, ra, hrow, -⟩ := r1
      exact ⟨rd, _, ra, fail, hrow⟩
    · by_cases j2 : j = L
      · subst j2
        obtain ⟨rd, ra, hrow, -⟩ := lastRow
        exact ⟨rd, _, ra, fail, hrow⟩
      · obtain ⟨c, rfl⟩ : ∃ c, j = L + 1 + c := ⟨j - L - 1, by omega⟩
        obtain ⟨⟨h1, h2, -, r2, -, -⟩, -⟩ := lead c (by omega)
        obtain ⟨rd, ra, hrow, -⟩ := r2
        exact ⟨rd, _, ra, fail, hrow⟩

/-- The checked rows are primitive rows with the original's failure target and a non-BIF operation. -/
theorem split_chunks_shape {ins : ssa.SsaInstr} {rows : Slice ssa.SsaInstr} {n0 : Usize}
    {types : Slice ssa.ValType} (h : lower_rt.split_chunks_ok ins rows n0 types = ok true) :
    ∃ dsts op args fail, ins = .Prim dsts op args fail ∧ (∀ a b c, op ≠ .Bif a b c) ∧
      ∀ r ∈ rows.val, ∃ rd op' ra, r = .Prim rd op' ra fail ∧ ∀ a b c, op' ≠ .Bif a b c := by
  obtain ⟨dsts, op, args, fail, rfl, kinds⟩ := Check.split_chunks_ok_cases h
  refine ⟨dsts, op, args, fail, rfl, ?_, ?_⟩
  · rcases kinds with ⟨kind, hk, nz, -⟩ | ⟨size, idxs, inplace, rfl, -⟩ | ⟨rfl, -⟩
    · rcases Check.map_put_kind_ok hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | z
      · simp
      · simp
      · omega
    · simp
    · simp
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  rcases kinds with ⟨kind, hk, nz, hc⟩ | ⟨size, idxs, inplace, rfl, hc⟩ | ⟨rfl, hc⟩
  · obtain ⟨_, _, _, _, ⟨P, _, _, each⟩, _, _⟩ := Check.map_put_chain_ok_spec hk nz hc
    obtain ⟨⟨rd, ra, hrow, -⟩, -⟩ := each j hj
    refine ⟨rd, op, ra, hrow, ?_⟩
    rcases Check.map_put_kind_ok hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | z
    · simp
    · simp
    · omega
  · obtain ⟨_, _, _, _, ⟨P, _, _, each⟩, _, _⟩ := Check.update_record_chain_ok_spec hc
    obtain ⟨rd, ri, ip, ra, hrow, -⟩ := each j hj
    exact ⟨rd, _, ra, hrow, by simp⟩
  · obtain ⟨odd, _, _, Q, _, lead, hL, lastRow, _, _, _, _⟩ := Check.map_get_chunks_ok_spec hc
    set L := rows.val.length / 2
    by_cases j1 : j < L
    · obtain ⟨⟨h1, h2, r1, -, -, -⟩, -⟩ := lead j j1
      obtain ⟨rd, ra, hrow, -⟩ := r1
      exact ⟨rd, _, ra, hrow, by simp⟩
    · by_cases j2 : j = L
      · subst j2
        obtain ⟨rd, ra, hrow, -⟩ := lastRow
        exact ⟨rd, _, ra, hrow, by simp⟩
      · obtain ⟨c, rfl⟩ : ∃ c, j = L + 1 + c := ⟨j - L - 1, by omega⟩
        obtain ⟨⟨h1, h2, -, r2, -, -⟩, -⟩ := lead c (by omega)
        obtain ⟨rd, ra, hrow, -⟩ := r2
        exact ⟨rd, _, ra, hrow, by simp⟩

/-- A translated non-BIF primitive row has a translated failure target. -/
theorem continuation_of_instr {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {rd ra : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {fail : Option ssa.BlockId} {x : Block}
    (notBif : ∀ a b c, op ≠ .Bif a b c) (h : instr f base entry (.Prim rd op ra fail) link = some x) :
    ∃ fb, continuation f base fail = some fb := by
  cases hc : continuation f base fail with
  | some fb => exact ⟨fb, rfl⟩
  | none =>
    exfalso
    cases op
    case Bif a b c => exact notBif a b c rfl
    all_goals simp [instr, hc] at h

/-- The closures a row list creates. -/
def makeFuns (rows : List ssa.SsaInstr) : List (Nat × Nat) :=
  rows.filterMap fun
    | .MakeFun _ id free => some (id.val, free.val.length)
    | _ => none

theorem makeFuns_prim {rows : List ssa.SsaInstr} (h : ∀ r ∈ rows, ∃ rd op ra fl, r = .Prim rd op ra fl) :
    makeFuns rows = [] := by
  unfold makeFuns
  rw [List.filterMap_eq_nil_iff]
  intro r hr
  obtain ⟨rd, op, ra, fl, rfl⟩ := h r hr
  rfl

theorem makeFuns_padOf (i : ssa.SsaInstr) (prim : ∃ rd op ra fl, i = .Prim rd op ra fl) (n : Nat) :
    makeFuns (padOf i n) = [] := by
  unfold makeFuns
  rw [List.filterMap_eq_nil_iff]
  intro r hr
  simp only [padOf, List.mem_append, List.mem_replicate, List.mem_singleton] at hr
  rcases hr with (⟨-, rfl⟩ | rfl) | ⟨-, rfl⟩
  · rfl
  · obtain ⟨rd, op, ra, fl, rfl⟩ := prim; rfl
  · rfl

/-- **Splitting and padding create no closures.** -/
theorem Tri.makeFuns_eq {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) :
    Sites.makeFuns new = Sites.makeFuns old ∧ Sites.makeFuns pad = Sites.makeFuns old := by
  induction r with
  | nil => exact ⟨rfl, rfl⟩
  | keep i _ ih =>
    simp only [Sites.makeFuns, List.filterMap_append] at ih ⊢
    rw [ih.1, ih.2]; exact ⟨rfl, rfl⟩
  | split i chunk types n0 _ _ _ _ ok ih =>
    obtain ⟨dsts, op, args, fail, rfl, -⟩ := Check.split_chunks_ok_cases ok
    have c0 : Sites.makeFuns chunk.val = [] :=
      makeFuns_prim (fun r hr => split_chunks_prim ok r (by simpa [alloc.vec.Vec.deref] using hr))
    have p0 := makeFuns_padOf (.Prim dsts op args fail) ⟨_, _, _, _, rfl⟩ chunk.val.length
    simp only [Sites.makeFuns, List.filterMap_append] at ih c0 p0 ⊢
    refine ⟨?_, ?_⟩
    · rw [ih.1, c0]; rfl
    · rw [ih.2, p0]; rfl

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Sites

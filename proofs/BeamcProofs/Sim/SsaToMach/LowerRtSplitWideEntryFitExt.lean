/-
L1 Ext port: `SplitCodeExt.ef` / `ff` — every export and closure entry into the placement of `u`
takes no more arguments than the first fresh slot.

An entry into the placement enters `u` at its base (placements do not overlap), with as many values
as `u` has entry parameters; the entry parameters are values below `f`'s value count, so a fresh
slot (a value at or above that count) sits past them.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWidePointsExt
import BeamcProofs.Opt.FullPassSound.Gvn.EntryLowering
import BeamcProofs.Ssa.VerifyWF

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.EntryFitExt

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open Outer Pad Rows3 Congr Twin Sites LinkCongr ProgramLevel Dispatch Step Chain Chains Code PointsExt
open private closureEntries from BeamcProofs.Opt.Extracted.CoreToFullSsa

variable {p : ssa.SsaProgram} {sl : Usize} {f g u : ssa.SsaFunction}

theorem layout_nonempty {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {q : ssa.SsaProgram} {external : FullMachine.Exports} {P : FullSsa.Program}
    (run : programExt q external funIndex = some P) {m : Nat} {h : ssa.SsaFunction} {b : Nat}
    (located : (h, b) ∈ moduleLayout q m) : h.blocks.val ≠ [] := by
  obtain ⟨member, moduleH⟩ := BeamcProofs.Opt.FullPassSound.Gvn.layout_member located
  subst moduleH
  rw [programExt_eq_with] at run
  obtain ⟨rows, lowered, -⟩ := programWith_function_at extMember_sized run member located
  obtain ⟨eb, heb⟩ := SharedExt.head_of_functionExt lowered
  intro e
  rw [e] at heb
  cases heb

theorem base_lt {h : ssa.SsaFunction} (ne : h.blocks.val ≠ []) (b : Nat) :
    b < blockPc h b h.blocks.val.length := by
  have pos := List.length_pos_iff.mpr ne
  have e := BeamcProofs.Opt.Extracted.CoreToFullSsa.terminator_before_end (f := h) (base := b)
    (List.getElem?_eq_getElem pos)
  have b0 : blockPc h b 0 = b := by simp [blockPc]
  omega

/-- A placement that starts inside `u`'s placement is `u`'s. -/
theorem at_u {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {q : ssa.SsaProgram} {external : FullMachine.Exports} {P : FullSsa.Program}
    (run : programExt q external funIndex = some P) {m : Nat} {h : ssa.SsaFunction} {pc base : Nat}
    (placed : (h, pc) ∈ moduleLayout q m) (placedU : (u, base) ∈ moduleLayout q m)
    (lo : base ≤ pc) (hi : pc < blockPc u base u.blocks.val.length) : h = u ∧ pc = base := by
  have ne := layout_nonempty run placed
  have hp : (h, pc) ∈ placeFunctions (q.functions.val.filter fun f => f.mod_atom.val == m) 0 := placed
  have up : (u, base) ∈ placeFunctions (q.functions.val.filter fun f => f.mod_atom.val == m) 0 := placedU
  exact placed_unique hp up (Nat.le_refl _) (base_lt ne pc) lo hi

theorem slot_out {E : List ssa.ValId} {v : ssa.ValId} (h : v ∉ E) :
    BeamcProofs.Opt.Extracted.CoreToFullSsa.slot E v = E.length + v.val := by
  unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.slot
  rw [List.idxOf?_eq_none_iff.mpr h]

/-- **A fresh slot sits past the entry parameters.** -/
theorem fresh_ge (s : Setup p sl f g u) (hd : BeamcProofs.Ssa.HeaderOK f) {r : Nat} (hF : F f g r) :
    f.param_types.val.length ≤ r := by
  obtain ⟨eb, heb, v, rfl, hv⟩ := hF
  obtain ⟨h0, -, pl, tl, below⟩ := hd
  have g0 : 0 < g.blocks.val.length := by rw [s.glen]; exact h0
  have u0 : 0 < u.blocks.val.length := by rw [s.ulen]; exact g0
  have ebe : eb = g.blocks.val[0] := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem g0] at heb
    exact (Option.some.inj heb).symm
  obtain ⟨⟨-, hpar, -⟩, -, -⟩ := s.blocks 0 h0 g0 u0
  have pe : eb.params = f.blocks.val[0].params := by rw [ebe, hpar]
  have notIn : v ∉ eb.params.val := by
    intro m
    rw [pe] at m
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem m
    obtain ⟨lt, -⟩ := below k hk (by rw [tl, ← pl]; exact hk)
    rw [e] at lt
    omega
  rw [slot_out notIn, pe, pl, ← tl]
  omega

section
variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (s : Setup p sl f g u) {external : FullMachine.Exports} {UU : FullSsa.Program}
  (hU : programExt (replaceFunction p sl u) external funIndex = some UU)
  (hd : BeamcProofs.Ssa.HeaderOK f)

include s hU hd in
/-- **`ExportsFit`**: an export into the placement enters `u`, with `u`'s parameter count. -/
theorem ef (exportArity : ∀ m n a id, (programLink (funIndex := none) (replaceFunction p sl u)).exportId m n a = some id →
      id.val = u.id.val → a = f.param_types.val.length)
    (extNone : ∀ n a pc, external u.mod_atom.val n a = .function pc → False) :
    Scrub.ExportsFit (In := In p sl u) (F := F f g) UU.exports := by
  intro m n a pc found r hin hF
  obtain ⟨baseU, plU, lo, hi⟩ := hin
  try simp only at plU lo hi
  have umod := (BeamcProofs.Opt.FullPassSound.Gvn.layout_member plU).2
  have run := hU
  rw [programExt_eq_with] at run
  rw [(programWith_tables run).2.2] at found
  simp only at found
  split at found
  · rename_i id named
    cases address : findEntry (moduleLayout (replaceFunction p sl u) m) id with
    | none => simp [address] at found
    | some loc =>
      have same : loc = pc := FullMachine.Export.function.inj (by simpa [address] using found)
      subst same
      obtain ⟨h, placed, sameId⟩ := findEntry_some_mem address
      obtain ⟨rfl, -⟩ := at_u hU placed plU lo hi
      have := exportArity m n a id named sameId.symm
      have := fresh_ge s hd hF
      omega
  · rw [← umod] at found
    exact (extNone _ _ _ found).elim

include s hU hd in
/-- **`FunsFit`**: a closure entry into the placement enters `u`, with `u`'s parameter count. -/
theorem ff (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds (replaceFunction p sl u)) :
    Scrub.FunsFit (In := In p sl u) (F := F f g) UU.funs := by
  intro m index entry found r hin hF
  obtain ⟨baseU, plU, lo, hi⟩ := hin
  try simp only at plU lo hi
  have run := hU
  rw [programExt_eq_with] at run
  rw [(programWith_tables run).2.1] at found
  have hpt : u.param_types = f.param_types := by rw [s.uShape]
  have uIn := (BeamcProofs.Opt.FullPassSound.Gvn.layout_member plU).1
  have uRow : (replaceFunction p sl u).functions.val[u.id.val]? = some u := by
    obtain ⟨j, inside, at_⟩ := List.mem_iff_getElem.mp uIn
    have row : (replaceFunction p sl u).functions.val[j]? = some u := by
      rw [List.getElem?_eq_getElem inside, at_]
    rw [ids j u row]
    exact row
  have fr := fresh_ge s hd hF
  have hlink : (programLink (replaceFunction p sl u) funIndex).funs =
      closureEntries (replaceFunction p sl u) funIndex := rfl
  rw [hlink] at found
  cases funIndex with
  | none => change (none : Option FullMachine.LocalFunEntry) = some entry at found; cases found
  | some table =>
  generalize hidx : closureFunction (replaceFunction p sl u) (some table) m index = idx
  let resolve (g' : ssa.SsaFunction) : Option FullMachine.LocalFunEntry := do
    if g'.id.val ≠ idx ∨ g'.mod_atom.val ≠ m then none else
      let (_, n) ← table m idx
      if n > g'.param_types.val.length then none else
        match g'.conv with
        | .UnboxedWorker => none
        | .Boxed => do
          let pc ← findEntry (moduleLayout (replaceFunction p sl u) m) g'.id
          some ⟨pc, ⟨g'.param_types.val.length - n, n⟩⟩
  unfold closureEntries at found
  dsimp only at found
  rw [hidx] at found
  change (do let g' ← (replaceFunction p sl u).functions.val[idx]?; resolve g' :
    Option FullMachine.LocalFunEntry) = some entry at found
  cases row : (replaceFunction p sl u).functions.val[idx]? with
  | none => rw [row] at found; cases found
  | some g' =>
    rw [row] at found
    change resolve g' = some entry at found
    unfold resolve at found
    split at found
    · cases found
    · rename_i named
      have sameId : g'.id.val = idx := by
        by_contra differs
        exact named (.inl differs)
      cases number : table m idx with
      | none => rw [number] at found; cases found
      | some pr =>
        obtain ⟨_, count⟩ := pr
        rw [number] at found
        change (if count > g'.param_types.val.length then none else _) = some entry at found
        split at found
        · cases found
        · rename_i fits
          cases conv : g'.conv with
          | UnboxedWorker => rw [conv] at found; cases found
          | Boxed =>
            rw [conv] at found
            cases address : findEntry (moduleLayout (replaceFunction p sl u) m) g'.id with
            | none => rw [address] at found; cases found
            | some pc =>
              rw [address] at found
              have same : (⟨pc, ⟨g'.param_types.val.length - count, count⟩⟩ : FullMachine.LocalFunEntry) =
                  entry := Option.some.inj found
              subst same
              try dsimp only at lo hi ⊢
              obtain ⟨h, placed, hid⟩ := findEntry_some_mem address
              obtain ⟨hu, -⟩ := at_u hU placed plU lo hi
              have gu : g' = u := by
                have r1 : (replaceFunction p sl u).functions.val[u.id.val]? = some g' := by
                  have ui : u.id.val = idx := by rw [← hu, hid, sameId]
                  rw [ui]; exact row
                rw [uRow] at r1
                exact (Option.some.inj r1).symm
              subst gu
              rw [hpt] at fits ⊢
              omega
end

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.EntryFitExt

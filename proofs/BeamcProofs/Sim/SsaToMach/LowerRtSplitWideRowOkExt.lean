/-
L1 Ext port: `SplitCodeExt.rowOk` — every row of `U = programExt p[u]` satisfies `Scrub.BlockOk`
for the placement of `u` and the fresh slots of `f`.

A row of `U` belongs to one placed function `h` (`programExt_pc_origin`); a point of `h`'s rows is
in the placement exactly when `h = u` (`in_range_iff`). So:
* reads / writes: outside the placement nothing is fresh; inside, every slot a row of `u` reads or
  writes is the slot of a value below `f`'s value count (`u`'s instructions are `f`'s and
  parameterless heap checks, and `f` is verified), below every fresh slot;
* local successors stay in `h`'s rows, so on the same side;
* a local call into the placement enters `u` with `u`'s parameter count, which is at most the first
  fresh slot (`EntryFitExt.fresh_ge`).
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideEntryFitExt
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideWritesExt
import BeamcProofs.Opt.Extracted.VerifyValueBounds

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.RowOkExt

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierInstructionUses verifierTerminatorUses)
open Outer Pad Rows3 Congr Twin Sites LinkCongr ProgramLevel Dispatch Step Chain Chains Code PointsExt
open BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Rows (functionExt_targets size_end)
open BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Reads (functionUses functionExt_slots functionUses_lt slot_lt)
open BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.WritesExt
open BeamcProofs.Opt.FullPassSound (operandSlots)
open BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.BlockOkOf
open BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.EntryFitExt (at_u fresh_ge slot_out)

variable {p : ssa.SsaProgram} {sl : Usize} {f g u : ssa.SsaFunction}

theorem PadRows.mem {old new pad : List ssa.SsaInstr} (r : PadRows old new pad) :
    ∀ i ∈ pad, i ∈ old ∨ i = hc := by
  induction r with
  | nil => intro i hi; cases hi
  | keep j _ ih =>
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · rcases ih i hi with h | h
      · exact .inl (List.mem_append_left _ h)
      · exact .inr h
    · simp only [List.mem_singleton] at hi
      exact .inl (by simp [hi])
  | split j rows _ _ ih =>
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · rcases ih i hi with h | h
      · exact .inl (List.mem_append_left _ h)
      · exact .inr h
    · simp only [padOf, List.mem_append, List.mem_replicate, List.mem_singleton] at hi
      rcases hi with (⟨-, h⟩ | h) | ⟨-, h⟩
      · exact .inr h
      · exact .inl (by simp [h])
      · exact .inr h

/-- A block of `u`: `f`'s parameters and terminator, and `f`'s instructions or heap checks. -/
theorem u_block (s : Setup p sl f g u) {b : Nat} {ub : ssa.SsaBlock} (hb : u.blocks.val[b]? = some ub) :
    ∃ fb, f.blocks.val[b]? = some fb ∧ ub.params = fb.params ∧ ub.term = fb.term ∧
      ∀ i ∈ ub.instrs.val, i ∈ fb.instrs.val ∨ i = hc := by
  obtain ⟨h3, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  have h2 : b < g.blocks.val.length := by rw [← s.ulen]; exact h3
  have h1 : b < f.blocks.val.length := by rw [← s.glen]; exact h2
  obtain ⟨⟨-, p1, t1⟩, ⟨-, p2, t2⟩, sites, tri⟩ := s.blocks b h1 h2 h3
  exact ⟨_, List.getElem?_eq_getElem h1, p2.trans p1, t2.trans t1, PadRows.mem tri.padRows⟩

section
variable (s : Setup p sl f g u) (hverify : ssa.verify.verify_code f = ok 0#u8)

include s hverify in
theorem u_uses_lt : ∀ v ∈ functionUses u, v.val < f.val_types.val.length := by
  intro v hv
  obtain ⟨ub, hub, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hub
  obtain ⟨fb, hfb, -, ht, hi⟩ := u_block s (List.getElem?_eq_getElem hb)
  have fIn : fb ∈ f.blocks.val := List.mem_of_getElem? hfb
  apply functionUses_lt hverify
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨i, hii, hv⟩ := List.mem_flatMap.mp hv
    rcases hi i hii with hi | hhc
    · exact List.mem_flatMap.mpr ⟨fb, fIn, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hi, hv⟩)⟩
    · rw [hhc] at hv; simp [hc, verifierInstructionUses] at hv
  · rw [ht] at hv
    exact List.mem_flatMap.mpr ⟨fb, fIn, List.mem_append_right _ hv⟩

include s hverify in
theorem u_defs_lt : ∀ v ∈ functionDefs u, v.val < f.val_types.val.length := by
  have bounds := BeamcProofs.Opt.Extracted.VerifyBounds.verify_code_value_bounds hverify
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨ub, hub, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hub
    obtain ⟨fb, hfb, hp, -, -⟩ := u_block s (List.getElem?_eq_getElem hb)
    rw [hp] at hv
    exact (bounds fb (List.mem_of_getElem? hfb)).1 v hv
  · obtain ⟨ub, hub, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hub
    obtain ⟨fb, hfb, -, -, hi⟩ := u_block s (List.getElem?_eq_getElem hb)
    obtain ⟨i, hii, hv⟩ := List.mem_flatMap.mp hv
    rcases hi i hii with hi | hhc
    · exact ((bounds fb (List.mem_of_getElem? hfb)).2.1 i hi).1 v hv
    · rw [hhc] at hv; simp [hc, instrDests] at hv

include s hverify in
/-- `u`'s entry parameters are values below `f`'s value count, and `g` has the same entry. -/
theorem u_entry {eu : ssa.SsaBlock} (heu : u.blocks.val.head? = some eu) :
    (∀ v ∈ eu.params.val, v.val < f.val_types.val.length) ∧
      ∃ eb, g.blocks.val.head? = some eb ∧ eb.params = eu.params := by
  have bounds := BeamcProofs.Opt.Extracted.VerifyBounds.verify_code_value_bounds hverify
  rw [List.head?_eq_getElem?] at heu
  obtain ⟨fb, hfb, hp, -, -⟩ := u_block s heu
  obtain ⟨u0, rfl⟩ := List.getElem?_eq_some_iff.mp heu
  have g0 : 0 < g.blocks.val.length := by rw [← s.ulen]; exact u0
  have f0 : 0 < f.blocks.val.length := by rw [← s.glen]; exact g0
  obtain ⟨-, ⟨-, p2, -⟩, -⟩ := s.blocks 0 f0 g0 u0
  refine ⟨fun v hv => ?_, ⟨_, by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem g0], p2.symm⟩⟩
  rw [hp] at hv
  exact (bounds fb (List.mem_of_getElem? hfb)).1 v hv

include s hverify in
/-- **Every fresh slot sits at or above `|entry| + n0`.** -/
theorem fresh_above {eu : ssa.SsaBlock} (heu : u.blocks.val.head? = some eu) {r : Nat}
    (hF : F f g r) : eu.params.val.length + f.val_types.val.length ≤ r := by
  obtain ⟨below, eb, heb, hp⟩ := u_entry s hverify heu
  obtain ⟨eb', heb', v, rfl, hv⟩ := hF
  obtain rfl : eb = eb' := Option.some.inj (heb.symm.trans heb')
  have notIn : v ∉ eb.params.val := by
    intro m
    rw [hp] at m
    have := below v m
    omega
  rw [slot_out notIn, hp]
  omega
end

/-- A point of a placed function's rows is in the placement exactly when the function is `u`. -/
theorem in_range_iff {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {external : FullMachine.Exports} {UU : FullSsa.Program}
    (hU : programExt (replaceFunction p sl u) external funIndex = some UU) {m : Nat} {h : ssa.SsaFunction}
    {c x : Nat} (placed : (h, c) ∈ moduleLayout (replaceFunction p sl u) m) (lo : c ≤ x)
    (hi : x < blockPc h c h.blocks.val.length) :
    In p sl u ⟨m, x⟩ ↔ (h = u ∧ (u, c) ∈ moduleLayout (replaceFunction p sl u) m) := by
  constructor
  · rintro ⟨baseU, plU, lo', hi'⟩
    obtain ⟨rfl, -⟩ := placed_unique
      (show (h, c) ∈ placeFunctions ((replaceFunction p sl u).functions.val.filter
        fun f => f.mod_atom.val == m) 0 from placed)
      (show (u, baseU) ∈ placeFunctions ((replaceFunction p sl u).functions.val.filter
        fun f => f.mod_atom.val == m) 0 from plU) lo hi lo' hi'
    exact ⟨rfl, placed⟩
  · rintro ⟨rfl, -⟩
    exact ⟨c, placed, lo, hi⟩

section
variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (s : Setup p sl f g u) (hverify : ssa.verify.verify_code f = ok 0#u8)
  (hd : BeamcProofs.Ssa.HeaderOK f)
  (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds (replaceFunction p sl u))
  {external : FullMachine.Exports} {UU : FullSsa.Program}
  (hU : programExt (replaceFunction p sl u) external funIndex = some UU)
  {World : Type}

include s hverify hd ids hU in
/-- **`rowOk`**: every row of `U` satisfies `BlockOk` (at any state at its point). -/
theorem rowOk (st : FullMachine.State World) (b : FullSsa.Block)
    (read : (UU.blocks st.currentModule)[st.frame.point.pc]? = some b) :
    Scrub.BlockOk (In := In p sl u) (F := F f g) st b := by
  obtain ⟨h, c, code, -, hm, placed, link, -, lo, atOffset⟩ := programExt_pc_origin hU read
  have placedM : (h, c) ∈ moduleLayout (replaceFunction p sl u) st.currentModule := by
    have := placed; unfold ModuleFunctionAt at this; rw [hm] at this; exact this
  have within : st.frame.point.pc - c < code.compiled.size := (Array.getElem?_eq_some_iff.mp atOffset).1
  have endH := size_end code.entryRead code.lowered
  have offset : c + (st.frame.point.pc - c) = st.frame.point.pc := by omega
  have iffAt : ∀ x, c ≤ x → x < c + code.compiled.size →
      (In p sl u ⟨st.currentModule, x⟩ ↔ (h = u ∧ (u, c) ∈ moduleLayout (replaceFunction p sl u) st.currentModule)) :=
    fun x l r => in_range_iff hU placedM l (by rw [endH]; exact r)
  have inPt : In p sl u st.frame.point → h = u := by
    intro hin
    exact ((iffAt _ lo (by omega)).mp hin).1
  have facts := functionExt_facts code.entryRead code.lowered atOffset
  have slots := functionExt_slots code.entryRead code.lowered atOffset
  have tg := functionExt_targets code.entryRead code.lowered atOffset
  rw [offset] at tg
  apply blockOk_of
  · -- reads
    intro o ho k hk ⟨hin, hF⟩
    obtain rfl := inPt hin
    obtain ⟨v, hv, rfl⟩ := slots k (List.mem_flatMap.mpr ⟨o, ho, by subst hk; simp [operandSlots]⟩)
    have bound : v.val < f.val_types.val.length := by
      rcases List.mem_append.mp hv with hv | hv
      · exact u_uses_lt s hverify v hv
      · exact (u_entry s hverify code.entryRead).1 v hv
    have := slot_lt code.entry.params.val bound
    have := fresh_above s hverify code.entryRead hF
    omega
  · -- writes
    intro d hdw ⟨hin, hF⟩
    obtain rfl := inPt hin
    obtain ⟨v, hv, rfl⟩ := facts.1 d hdw
    have := slot_lt code.entry.params.val (u_defs_lt s hverify v hv)
    have := fresh_above s hverify code.entryRead hF
    omega
  · -- targets
    intro x hx
    obtain ⟨l, r⟩ := tg x hx
    exact (iffAt _ lo (by omega)).trans (iffAt x l r).symm
  · -- local calls
    intro e he r hin hF
    obtain ⟨id, callee, found, calleeMod, arity⟩ := facts.2 e he
    rw [link] at found
    obtain ⟨baseU, plU, loU, hiU⟩ := hin
    try simp only at plU loU hiU
    change (do
      let candidate ← (replaceFunction p sl u).functions.val[id.val]?
      if candidate.id.val ≠ id.val then none else
        let address ← findEntry (moduleLayout (replaceFunction p sl u) candidate.mod_atom.val) id
        some (candidate, address)) = some (callee, e.1) at found
    cases row : (replaceFunction p sl u).functions.val[id.val]? with
    | none => rw [row] at found; cases found
    | some candidate =>
      rw [row] at found
      by_cases same : candidate.id.val = id.val
      · cases address : findEntry (moduleLayout (replaceFunction p sl u) candidate.mod_atom.val) id with
        | none => simp [same, address] at found
        | some loc =>
          have equal : (candidate, loc) = (callee, e.1) := by simpa [same, address] using found
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
          obtain ⟨h', placed', hid⟩ := findEntry_some_mem address
          have modEq : candidate.mod_atom.val = st.currentModule := calleeMod.trans hm
          rw [modEq] at placed'
          obtain ⟨hh, -⟩ := at_u hU placed' plU loU hiU
          subst h'
          -- `candidate` sits at row `id` = `u.id`, so it is `u`
          have uIn := (BeamcProofs.Opt.FullPassSound.Gvn.layout_member plU).1
          obtain ⟨j, inside, at_⟩ := List.mem_iff_getElem.mp uIn
          have rowJ : (replaceFunction p sl u).functions.val[j]? = some u := by
            rw [List.getElem?_eq_getElem inside, at_]
          have jEq := ids j u rowJ
          have rowU : (replaceFunction p sl u).functions.val[id.val]? = some u := by
            rw [← hid, jEq]; exact rowJ
          rw [row] at rowU
          have hcu : candidate = u := Option.some.inj rowU
          have hpt : candidate.param_types = f.param_types := by rw [hcu, s.uShape]
          rw [arity, hpt]
          exact fresh_ge s hd hF
      · simp [same] at found
end

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.RowOkExt

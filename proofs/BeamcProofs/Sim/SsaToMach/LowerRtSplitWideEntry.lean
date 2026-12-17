/-
L1 (stage 101, Route B): `SplitCode.entry` — `U` enters a chain's interior only from inside it.

Every jump target, call target, export and closure entry of the reference program `U` is a
block start of a placed function; a block start lies in no chain's interior (the chain rows sit
strictly inside one block of `u`). A kept call resumes at the row after a control row, and the
row before an interior point is a chain row of `U`, a primitive. So by `EntryMachine.moved`, a
reachable step into an interior point falls through from the row before it, inside the chain.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideEntryMachine
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideLive
import BeamcProofs.Opt.FullPassSound.Gvn.EntryLowering
import BeamcProofs.Opt.FullPassSound.Gvn.Coordinates

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Entry

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open Outer Pad Rows3 Congr Twin Sites LinkCongr ProgramLevel Dispatch Step Chain RowsAt Chains Code Shared
open EntryMachine

open private placeFunctions findEntry from BeamcProofs.Opt.Extracted.CoreToFullSsa

variable {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}

/-- **A block start of a placed function lies in no chain's interior.** -/
theorem start_safe (s : Setup p slot f g u) {external : FullMachine.Exports} {TT : FullSsa.Program}
    (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT) (ff : FFacts f)
    {World : Type} {runtime : Runtime World} {c : ChainSite} (hc : chainsOf s hT ff runtime c)
    {m : Nat} {h : ssa.SsaFunction} {bh tb : Nat}
    (placed : (h, bh) ∈ moduleLayout (replaceFunction p slot u) m) (ht : tb < h.blocks.val.length) :
    ¬ c.Interior ⟨m, blockPc h bh tb⟩ := by
  intro hint
  obtain ⟨base, b, hb, site, hs, _, placedU, hm, ha, hlen⟩ := chain_shape s hT ff hc
  obtain ⟨im, lo, hi⟩ := hint
  simp only at im lo hi
  rw [ha] at lo hi
  rw [hlen] at hi
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  obtain ⟨fit, pos⟩ := site_fits s hb hs
  simp only [Site.len] at fit pos hi
  have sl := s.sameLayout
  have umod : u.mod_atom.val = m := by rw [sl.mod, im, hm]
  -- `P` is inside `u`'s placement and inside `h`'s placement
  have bz : ∀ (k : ssa.SsaFunction) bs, blockPc k bs 0 = bs := fun _ _ => by simp [blockPc]
  have mU := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc_mono (f := g) (base := base) (Nat.zero_le b)
  have eU := BeamcProofs.Opt.Extracted.CoreToFullSsa.terminator_before_end (f := g) (base := base)
    (List.getElem?_eq_getElem hg)
  have mH := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc_mono (f := h) (base := bh) (Nat.zero_le tb)
  have eH := BeamcProofs.Opt.Extracted.CoreToFullSsa.terminator_before_end (f := h) (base := bh)
    (List.getElem?_eq_getElem ht)
  rw [bz] at mU mH
  have uEnd : blockPc u base u.blocks.val.length = blockPc g base g.blocks.val.length := by
    rw [sl.blockPc, s.ulen]
  have hpl : (u, base) ∈ placeFunctions ((replaceFunction p slot u).functions.val.filter
      fun f => f.mod_atom.val == m) 0 := by rw [← umod]; exact placedU
  have hph : (h, bh) ∈ placeFunctions ((replaceFunction p slot u).functions.val.filter
      fun f => f.mod_atom.val == m) 0 := placed
  obtain ⟨rfl, rfl⟩ := placed_unique hpl hph (pc := blockPc h bh tb) (by omega) (by omega)
    (by omega) (by omega)
  rw [sl.blockPc] at lo hi
  have htg : tb < g.blocks.val.length := by rw [← s.ulen]; exact ht
  obtain ⟨-, hrow⟩ := BeamcProofs.Opt.Extracted.Bsm.blockPc_row_inj (f := g) (base := base)
    (List.getElem?_eq_getElem htg) (Nat.zero_le _) (List.getElem?_eq_getElem hg)
    (show blockPc g base tb - blockPc g base b ≤ _ by omega) (by omega)
  omega

/-- A function base of a placed function lies in no chain's interior. -/
theorem base_safe (s : Setup p slot f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}
    (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT)
    (hU : program (funIndex := none) (replaceFunction p slot u) external = some UU) (ff : FFacts f)
    {World : Type} {runtime : Runtime World} {c : ChainSite} (hc : chainsOf s hT ff runtime c)
    {m : Nat} {h : ssa.SsaFunction} {bh : Nat}
    (placed : (h, bh) ∈ moduleLayout (replaceFunction p slot u) m) :
    ¬ c.Interior ⟨m, bh⟩ := by
  have ne := BeamcProofs.Opt.FullPassSound.Gvn.layout_nonempty hU placed
  have := start_safe s hT ff hc placed (tb := 0) (List.length_pos_iff.mpr ne)
  simpa [blockPc] using this

section

variable (s : Setup p slot f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}
  (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT)
  (hU : program (funIndex := none) (replaceFunction p slot u) external = some UU) (ff : FFacts f)
  {World : Type} (runtime : Runtime World)

/-- The chain interiors. -/
def Bad (pt : FullMachine.Point) : Prop := ∃ c, chainsOf s hT ff runtime c ∧ c.Interior pt

include hU in
theorem exports_ok (extNone : ∀ n a pc, external u.mod_atom.val n a = .function pc → False) :
    ExportsOk (Bad s hT ff runtime) UU.exports := by
  intro m n count pc found ⟨c, hc, hint⟩
  rw [BeamcProofs.Opt.FullPassSound.reference_export_table hU] at found
  simp only at found
  split at found
  · have key : ∀ (o : Option Nat), (o.map FullMachine.Export.function).getD .undefined =
        FullMachine.Export.function pc → o = some pc := by
      intro o h; cases o <;> simp_all
    have address := key _ found
    obtain ⟨h, mem, -⟩ := findEntry_some_mem address
    exact base_safe s hT hU ff hc mem hint
  · obtain ⟨_, _, _, _, _, _, _, hm, -, -⟩ := chain_shape s hT ff hc
    have im := hint.1
    simp only at im
    rw [im, hm, ← s.sameLayout.mod] at found
    exact extNone _ _ _ found

include hU in
theorem closures_ok : ClosuresOk (Bad s hT ff runtime) UU.funs := by
  intro m index entry found ⟨c, hc, hint⟩
  rw [(program_tables hU).2] at found
  obtain ⟨h, mem⟩ := BeamcProofs.Opt.FullPassSound.Gvn.linked_reference_closure_location found
  exact base_safe s hT hU ff hc mem hint

include hU in
theorem code_ok {m pc : Nat} {block : Block} (read : (UU.blocks m)[pc]? = some block) :
    CodeOk (Bad s hT ff runtime) m pc block := by
  obtain ⟨h, bh, code, _, hmod, located, resolve, link, low, atOffset⟩ :=
    BeamcProofs.Opt.FullPassSound.Gvn.linked_reference_pc_origin hU read
  refine ⟨fun next writes takes => ?_, fun term hterm => ?_, fun {target args mode} call => ?_⟩
  · obtain ⟨before, after, blk, index, layout, _, here⟩ :=
      BeamcProofs.Opt.FullPassSound.Gvn.lowered_function_position code.entryRead code.lowered atOffset
    rcases here with ⟨ins, _, lowered⟩ | ⟨term, _, rfl, lowered⟩
    · rcases BeamcProofs.Opt.FullPassSound.Gvn.lowered_instruction_successor lowered takes with
        fall | ⟨target, _, inside, rfl⟩
      · exact .inl fall
      · exact .inr fun ⟨c, hc, hint⟩ => start_safe s hT ff hc located inside hint
    · obtain ⟨target, _, inside, rfl⟩ :=
        BeamcProofs.Opt.FullPassSound.Gvn.lowered_terminator_successor lowered takes
      exact .inr fun ⟨c, hc, hint⟩ => start_safe s hT ff hc located inside hint
  · rintro ⟨c, hc, im, lo, hi⟩
    simp only at im lo hi
    have row := chain_uRow s hT hU ff hc (pc - c.a) (by omega)
    rw [show c.a + (pc - c.a) = pc by omega, ← im, read, hterm] at row
    cases row
  · rintro ⟨c, hc, hint⟩
    have inside : code.cfg.contains pc := by
      change bh ≤ pc ∧ pc < bh + code.compiled.size
      have := (Array.getElem?_eq_some_iff.mp atOffset).1
      omega
    obtain ⟨blk, read', located'⟩ := code.instruction_location inside
    rw [hmod, read] at read'
    cases Option.some.inj read'
    have direct := located'.direct_arity link resolve
    rcases call with rfl | ⟨params, rfl⟩ <;>
    · obtain ⟨id, callee, found, calleeModule, -⟩ := direct
      obtain ⟨placedC, memC⟩ := BeamcProofs.Opt.FullPassSound.Gvn.linked_reference_callee_location found
      rw [calleeModule, hmod] at memC
      exact base_safe s hT hU ff hc memC hint

end

/-- **`SplitCode.entry`.** -/
theorem entry (s : Setup p slot f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}
    (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT)
    (hU : program (funIndex := none) (replaceFunction p slot u) external = some UU) (ff : FFacts f)
    (extNone : ∀ n a pc, external u.mod_atom.val n a = .function pc → False)
    {World : Type} {runtime : Runtime World} :
    ∀ u0 u' tr, BeamcProofs.Opt.FullPassSound.ProgramReachable runtime UU u0 →
      (FullSsa.step runtime UU u0 = .next tr u' ∨ FullSsa.step runtime UU u0 = .blocked tr u') →
      ∀ c, chainsOf s hT ff runtime c → c.Interior u'.frame.point → c.InRange u0.frame.point := by
  intro u0 u' tr reach taken c hc hint
  have mv := moved (exports_ok s hT hU ff runtime extNone) (closures_ok s hT hU ff runtime)
    (fun _ _ _ read => code_ok s hT hU ff runtime read)
    (fun _ _ _ read => BeamcProofs.Opt.FullPassSound.Gvn.reference_code_shape hU read)
    (fun _ reached => BeamcProofs.Opt.FullPassSound.Gvn.empty_reference_handlers hU reached) reach taken
  rcases mv with same | outside
  · rw [same] at hint
    obtain ⟨im, lo, hi⟩ := hint
    simp only [FullMachine.State.advance, FullMachine.State.atPc] at im lo hi
    exact ⟨im, by omega, by omega⟩
  · exact (outside ⟨c, hc, hint⟩).elim

/-- **`splitHop`'s `entryOk`.** An exported entry of `U` lies in no chain's interior. -/
theorem entry_ok (s : Setup p slot f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}
    (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT)
    (hU : program (funIndex := none) (replaceFunction p slot u) external = some UU) (ff : FFacts f)
    (extNone : ∀ n a pc, external u.mod_atom.val n a = .function pc → False)
    {World : Type} {runtime : Runtime World} :
    ∀ c, chainsOf s hT ff runtime c → ∀ (call : BeamcProofs.Opt.FullPassSound.ExportedCall) pt,
      call.entry UU = some pt → ¬ c.Interior pt := by
  intro c hc call pt found hint
  unfold BeamcProofs.Opt.FullPassSound.ExportedCall.entry at found
  split at found
  · split at found
    · rename_i pc resolved
      cases Option.some.inj found
      exact exports_ok s hT hU ff runtime extNone _ _ _ _ resolved ⟨c, hc, hint⟩
    · cases found
  · cases found

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Entry

import BeamcProofs.Top.LiftMapPutSite
import BeamcProofs.Top.LiftB0MapSite
import BeamcProofs.Top.LiftTestOpcodes
import BeamcProofs.Top.LiftOpcodeStops
import BeamcProofs.Top.LiftHop.BsMatchDispatch

/-! # The maps, by opcode (G4 and G5 `map`)

`put_map_assoc` (154), `put_map_exact` (155), `is_map` (156), `has_map_fields` (157) and `get_map_elements` (158),
for any operand the front end accepts. The lifter refuses a zero failure label on 157 and 158
(`test_fail_nonzero`, `trampoline_nonzero`); 154 and 155 raise on it.
-/

namespace BeamcProofs.Top.LiftMapFamily

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftOpcodeStops
open BeamcProofs.Top.LiftMapDecode
open BeamcProofs.Top.LiftTestOpcodes (labelOf)
open BeamcProofs.Top.LiftRecordFamilySites (arg_at failTarget_cases argInRange_of_item read_one dstRegs dstReg_spec
  mapM_get pairs_index trampoline_nonzero)

set_option maxHeartbeats 2000000

/-- A read operand list, by its head and tail. -/
theorem head_reads {regs : RegFile} {src : FullBeam.Src} {srcs : List FullBeam.Src} {values : List FullVal}
    (reads : (src :: srcs).mapM (FullBeam.Src.read regs) = some values) :
    ∃ x xs, src.read regs = some x ∧ srcs.mapM (FullBeam.Src.read regs) = some xs := by
  rw [List.mapM_cons] at reads
  obtain ⟨x, headRead, reads⟩ := Option.bind_eq_some_iff.mp reads
  obtain ⟨xs, listRead, _⟩ := Option.bind_eq_some_iff.mp reads
  exact ⟨x, xs, headRead, listRead⟩

/-- A nonzero failure label is the decoded continuation. -/
theorem fail_continues {ctx : Frontend.Context} {label : U32} {fl : Option Nat} (nonzero : label ≠ 0#u32)
    (failCase : (label = 0#u32 ∧ fl = none) ∨ (label ≠ 0#u32 ∧ ∃ pc, fl = some pc ∧ ctx.pc label.val = some pc)) :
    ∃ pc, fl = some pc ∧ ctx.pc label.val = some pc := by
  rcases failCase with ⟨zero, _⟩ | ⟨_, found⟩
  · exact absurd zero nonzero
  · exact found

/-- **`is_map`** (156). -/
theorem is_map_opcode : OpcodeRuns .map 156 := by
  intro World runtime core _ real lifted folded entry s t instruction p family notStuck
  obtain ⟨f, l, rfl, low, restEq, _⟩ := map_lowered p.lowered family
  obtain ⟨fail, mapArg, sm, pc, args, mapDec, target, single⟩ := lower_is_map p.opcode low
  obtain ⟨rfl, rfl⟩ := List.cons.inj single
  obtain ⟨label, rfl, failCase⟩ := failTarget_cases target
  have failPc : p.site.context.pc label.val = some pc := by
    rcases failCase with ⟨_, missing⟩ | ⟨_, _, same, found⟩
    · cases missing
    · exact found.trans same.symm
  obtain ⟨x, value⟩ := read_one p.fetched notStuck
  exact LiftB0TypeTests.is_map_site p.site p.setting.links (uniqueIds core real) p.site.lifted.rows p.stopAt p.within
    p.found (UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)) args p.linked (p.inRange (by simp [args])) mapDec value
    p.fetched (p.next restEq) edgeArgsRead p.setting p.shape.codeFits (labelOf label) failPc

/-- **`has_map_fields`** (157). -/
theorem map_fields_opcode : OpcodeRuns .map 157 := by
  intro World runtime core _ real lifted folded entry s t instruction p family notStuck
  obtain ⟨f, l, rfl, low, restEq, _⟩ := map_lowered p.lowered family
  obtain ⟨fail, mapArg, keys, sm, srcs, fl, args, mapDec, keysDec, target, single⟩ := lower_map_fields p.opcode low
  obtain ⟨rfl, rfl⟩ := List.cons.inj single
  have opcode : p.ins.opcode = 157#u16 := UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)
  obtain ⟨label, rfl, failCase⟩ := failTarget_cases target
  have nonzero : label ≠ 0#u32 := by
    obtain ⟨_, _, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
    obtain ⟨-, _, _, _, _, _, _, _, _, failArg, label', _, _, _, _, _, _, failAt, labelAt, tested⟩ :=
      LiftB0Test.map_fields_dispatch p.found opcode dispatch
    obtain rfl := Result.ok_injective
      ((arg_at (ins := p.ins) (k := 0#usize) (x := .Label label) (by simp [args])).symm.trans failAt)
    obtain rfl := Result.ok_injective ((labelOf label).symm.trans labelAt)
    exact test_fail_nonzero tested
  obtain ⟨pc, rfl, failPc⟩ := fail_continues nonzero failCase
  obtain ⟨_, srcsRead⟩ := exec_reads_run p.fetched notStuck
  obtain ⟨x, xs, headRead, listRead⟩ := head_reads srcsRead
  have keysVal : (alloc.vec.Vec.deref keys).val = keys.val := LiftB0Tuple.deref_val keys
  exact LiftB0TypeTests.map_fields_site p.site p.setting.links (uniqueIds core real) p.site.lifted.rows p.stopAt
    p.within p.found opcode args (LiftB0Tuple.list_of_list keys) (p.inRange (by simp [args])) p.linked
    (by
      rw [keysVal]
      intro a member
      exact argInRange_of_item (p.below (.List keys) (by simp [args]) a member))
    (by rw [keysVal]; exact keysDec) mapDec headRead listRead p.fetched (p.next restEq) edgeArgsRead p.setting
    p.shape.codeFits (labelOf label) failPc

/-- **`get_map_elements`** (158). -/
theorem get_map_opcode : OpcodeRuns .map 158 := by
  intro World runtime core _ real lifted folded entry s t instruction p family notStuck
  obtain ⟨f, l, rfl, low, restEq, _⟩ := map_lowered p.lowered family
  obtain ⟨fail, mapArg, fields, ps, sm, srcs, ds, fl, args, paired, mapDec, keysDec, dstsDec, target, single⟩ :=
    lower_get_map p.opcode low
  obtain ⟨rfl, rfl⟩ := List.cons.inj single
  have opcode : p.ins.opcode = 158#u16 := UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)
  obtain ⟨label, rfl, failCase⟩ := failTarget_cases target
  have nonzero : label ≠ 0#u32 := by
    obtain ⟨_, _, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
    obtain ⟨_, run⟩ := LiftB0Map.get_map_dispatch p.found opcode dispatch
    obtain ⟨_, _, failArg, _, _, _, _, _, _, _, _, label', _, _, _, _, _, _, failAt, labelAt, tramp, _, _⟩ :=
      LiftB0Map.get_map_stages run
    obtain rfl := Result.ok_injective
      ((arg_at (ins := p.ins) (k := 0#usize) (x := .Label label) (by simp [args])).symm.trans failAt)
    obtain rfl := Result.ok_injective ((labelOf label).symm.trans labelAt)
    exact trampoline_nonzero tramp
  obtain ⟨pc, rfl, failPc⟩ := fail_continues nonzero failCase
  obtain ⟨_, srcsRead⟩ := exec_reads_run p.fetched notStuck
  obtain ⟨x, xs, headRead, listRead⟩ := head_reads srcsRead
  obtain ⟨-, xNarrow, -⟩ := LiftCleanEntry.placed_layout p.setting p.shape.toPlainBytecode p.site
  have fieldsVal : (alloc.vec.Vec.deref fields).val = fields.val := LiftB0Tuple.deref_val fields
  have itemsBelow : ∀ b ∈ fields.val, RegisterItemBelow p.site.state.lay b := p.below (.List fields) (by simp [args])
  obtain ⟨regs, regsDec, slots⟩ := dstRegs dstsDec
  subst slots
  obtain ⟨regsLen, regsAt⟩ := mapM_get regsDec
  obtain ⟨keysLen, _⟩ := mapM_get keysDec
  obtain ⟨evenLen, keysAt⟩ := LiftRecordDecode.pairs_fst_get p.site.context.src (p.site.context.src ∘ Prod.fst)
    (fun _ _ => rfl) fields.val paired keysDec
  have destRanges : ∀ r ∈ regs, r.inRange p.site.state ∧ r.unaliased p.site.state := by
    intro r member
    obtain ⟨j, rAt⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨pair, pairAt, reg⟩ := regsAt j r rAt
    obtain ⟨names, small⟩ := dstReg_spec reg
    refine ⟨names.inRange (itemsBelow pair.2 (List.mem_of_getElem? (pairs_index paired j pair pairAt).2)), ?_⟩
    cases r <;> simp only [LiftFrame.Register.unaliased, LiftB0Frame.Small] at small ⊢ <;> omega
  exact ⟨_, .placed p.site (LiftB0MapSite.getMap_local_step edgeArgsRead p.setting p.shape.codeFits p.site p.found
    opcode p.stopAt p.within (p.next restEq) args (LiftB0Tuple.list_of_list fields) (labelOf label) regs p.fetched
    failPc mapDec headRead listRead
    (by
      rw [fieldsVal]
      intro j arg found _
      exact keysAt j arg found)
    (by rw [fieldsVal]; omega)
    (by
      rw [fieldsVal]
      intro j r rAt
      obtain ⟨pair, pairAt, reg⟩ := regsAt j r rAt
      exact ⟨pair.2, (pairs_index paired j pair pairAt).2, (dstReg_spec reg).1⟩)
    (by rw [fieldsVal]; omega) destRanges (p.inRange (by simp [args]))
    (by
      rw [fieldsVal]
      intro a member
      exact argInRange_of_item (itemsBelow a member))
    p.linked
    (LabelNotTryBlock.site_label_not_try p.setting p.shape.codeFits p.shape.tries p.site p.found
      (by rw [p.opcode]; decide) (by rw [p.opcode]; decide) (by simp [args]))
    p.agree.process)⟩

/-- **Every map instruction** (154–158). -/
theorem map_opcodes {op : Nat} : OpcodeRuns .map op := by
  intro World runtime core _ real lifted folded entry s t instruction p family notStuck
  obtain ⟨_, _, _, _, _, range⟩ := map_lowered p.lowered family
  rw [p.opcode] at range
  rcases range with rfl | rfl | rfl | rfl | rfl
  · exact LiftMapPutSite.put_map_opcode false runtime core real lifted folded entry s t instruction p family notStuck
  · exact LiftMapPutSite.put_map_opcode true runtime core real lifted folded entry s t instruction p family notStuck
  · exact is_map_opcode runtime core real lifted folded entry s t instruction p family notStuck
  · exact map_fields_opcode runtime core real lifted folded entry s t instruction p family notStuck
  · exact get_map_opcode runtime core real lifted folded entry s t instruction p family notStuck

/-! ## The family -/

/-- **G4 for the `map` family.** -/
theorem map_family : FamilySites .map := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ fetched family agree moves
  rcases placed_or_piece setting shape bifs clean exported safe reached agree fetched
      (.inr (.inr (.inl family))) with ⟨op, ⟨placed⟩⟩ | ⟨isBinary, -⟩
  · exact map_opcodes.sites runtime core real lifted folded entry s t s' events instruction placed family moves
  · rw [family] at isBinary
    cases isBinary

/-- **G5 for the `map` family.** -/
theorem map_stops : FamilyStops .map := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t
    instruction reached _ fetched family agree noNext
  rcases placed_or_piece setting shape bifs clean exported safe reached agree fetched
      (.inr (.inr (.inl family))) with ⟨op, ⟨placed⟩⟩ | ⟨isBinary, -⟩
  · exact map_opcodes.stops (.inr (.inr (.inl rfl))) runtime core real lifted folded entry s t instruction placed
      family noNext
  · rw [family] at isBinary
    cases isBinary

/-- **G4 for the `map` family**, generalized to `ReachableDrain` + `notStuck`. -/
theorem map_family_drain : FamilySitesDrain .map := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ notStuck fetched family agree moves
  rcases placed_or_piece_drain setting shape bifs clean exported safe reached notStuck agree fetched
      (.inr (.inr (.inl family))) with ⟨op, ⟨placed⟩⟩ | ⟨isBinary, -⟩
  · exact map_opcodes.sites runtime core real lifted folded entry s t s' events instruction placed family moves
  · rw [family] at isBinary
    cases isBinary

/-- **G5 for the `map` family**, generalized to `ReachableDrain` + `notStuck`. -/
theorem map_stops_drain : FamilyStopsDrain .map := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t
    instruction reached _ notStuck fetched family agree noNext
  rcases placed_or_piece_drain setting shape bifs clean exported safe reached notStuck agree fetched
      (.inr (.inr (.inl family))) with ⟨op, ⟨placed⟩⟩ | ⟨isBinary, -⟩
  · exact map_opcodes.stops (.inr (.inr (.inl rfl))) runtime core real lifted folded entry s t instruction placed
      family noNext
  · rw [family] at isBinary
    cases isBinary

end BeamcProofs.Top.LiftMapFamily

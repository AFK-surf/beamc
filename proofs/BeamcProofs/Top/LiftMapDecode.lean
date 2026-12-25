import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftOpcodeSites

/-! # How the map instructions decode

`put_map_assoc` (154), `put_map_exact` (155), `is_map` (156), `has_map_fields` (157) and `get_map_elements` (158).
`lower_map_group`: these opcodes reach only the structured group of the reference front end. One lemma for each
instruction gives its operand shapes. The decoded failure label may be `0`, except for `is_map`.
`map_lowered`: a source instruction of the family `map` comes from one of the five.
-/

namespace BeamcProofs.Top.LiftMapDecode

open Aeneas Aeneas.Std beamc_core Spec
open BeamcProofs.Spec.FullMachine hiding callExt callLocal
open BeamcProofs
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric (instrFamily)
open BeamcProofs.Top.LiftFloatFamilySites (float_lowered)
open BeamcProofs.Top.LiftOpcodeOrigin (InstrOrigin Origin lowered_origin)

set_option maxHeartbeats 2000000

open private lowerBits lowerStructured lowerFrameAndTypes lowerFloat lowerBitsExtra lowerRecords lowerComparison
  lowerSingle pairs from BeamcProofs.Frontend.DecodeInstructions

/-- The primitive of a map update: `put_map_exact`, or `put_map_assoc`. -/
def putPrim : Bool → Prim
  | true => .putMapExact
  | false => .putMapAssoc

/-- The opcodes of the map instructions. -/
def MapOpcode (op : Nat) : Prop := op = 154 ∨ op = 155 ∨ op = 156 ∨ op = 157 ∨ op = 158

/-- **A source instruction of the family `map`** is the first, and comes from one map opcode. -/
theorem map_lowered {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {first : LiftGuard.SourceInstruction} {rest : List LiftGuard.SourceInstruction}
    (lowered : LiftGuard.lowerSource ctx pc ins = some (first :: rest)) (family : instrFamily first = .map) :
    ∃ f l, first = .reference f ∧ Frontend.lowerInstruction ctx pc ins = some (f :: l) ∧
      rest = l.map .reference ∧ MapOpcode ins.opcode.val := by
  cases first with
  | reference f =>
    obtain ⟨l, low, rfl⟩ := float_lowered lowered
    refine ⟨f, l, rfl, low, rfl, ?_⟩
    have origin := lowered_origin low (first := f) rfl
    cases f with
    | exec op a w fl =>
      cases op
      all_goals first
        | (exfalso; cases family; done)
        | (simp only [InstrOrigin, Origin] at origin
           unfold MapOpcode
           omega)
    | _ => cases family
  | _ => cases family

/-- These opcodes reach only their own group. -/
theorem lower_map_group {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (range : MapOpcode ins.opcode.val) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ i, lowerStructured ctx ins.opcode.val ins.args.val = some i ∧ l = [i] := by
  unfold MapOpcode at range
  generalize hop : ins.opcode.val = op at range low ⊢
  generalize hargs : ins.args.val = args at low ⊢
  have single : Frontend.lowerInstruction ctx pc ins = (lowerStructured ctx op args).map fun i => [i] := by
    have none_right : ∀ x : Option FullBeam.Instr, (x <|> none) = x := fun x => by cases x <;> rfl
    have none_left : ∀ x : Option FullBeam.Instr, (none <|> x) = x := fun x => rfl
    have cmp : lowerComparison ctx op args = none := by
      unfold lowerComparison
      split
      · rcases range with rfl | rfl | rfl | rfl | rfl <;> rfl
      · rfl
    have bits : lowerBits ctx op args = none := by
      unfold lowerBits
      rcases range with rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have float : lowerFloat ctx op args = none := by
      unfold lowerFloat
      rcases range with rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have extra : lowerBitsExtra ctx op args = none := by
      unfold lowerBitsExtra
      dsimp only
      rcases range with rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have records : lowerRecords ctx op args = none := by
      unfold lowerRecords
      rcases range with rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have frame : lowerFrameAndTypes ctx op args = none := by
      unfold lowerFrameAndTypes
      rcases range with rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have chain : lowerSingle ctx pc op args = lowerStructured ctx op args := by
      have groups : lowerSingle ctx pc op args = (lowerComparison ctx op args <|> lowerBits ctx op args <|>
          lowerStructured ctx op args <|> lowerFloat ctx op args <|> lowerBitsExtra ctx op args <|>
          lowerRecords ctx op args <|> lowerFrameAndTypes ctx op args) := by
        rcases range with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [groups, cmp, bits, float, extra, records, frame, none_left, none_left]
      simp only [none_right]
    unfold Frontend.lowerInstruction
    rw [hop, hargs]
    rcases range with rfl | rfl | rfl | rfl | rfl <;> split <;> first | omega | (rw [← chain])
  rw [single] at low
  obtain ⟨i, at_, rfl⟩ := Option.map_eq_some_iff.mp low
  exact ⟨i, at_, rfl⟩

/-- **`put_map_assoc` (154) and `put_map_exact` (155).** -/
theorem lower_put_map {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    {exact : Bool} (op : ins.opcode.val = if exact then 155 else 154)
    (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (fail map dst : beam.BeamArg) (live : U64) (changes : alloc.vec.Vec beam.BeamArg) (sm : FullBeam.Src)
      (srcs : List FullBeam.Src) (d : Nat) (fl : Option Nat),
      ins.args.val = [fail, map, dst, .Unsigned live, .List changes] ∧ ctx.src map = some sm ∧
      changes.val.mapM ctx.src = some srcs ∧ Frontend.register dst = some d ∧ ctx.failTarget fail = some fl ∧
      l = [.exec (putPrim exact) (sm :: srcs) [d] fl] := by
  have range : MapOpcode ins.opcode.val := by
    unfold MapOpcode
    split at op <;> omega
  obtain ⟨i, group, rfl⟩ := lower_map_group range low
  cases exact
  all_goals
    simp only [Bool.false_eq_true, ite_true, ite_false] at op
    rw [op] at group
    generalize ins.args.val = args at group ⊢
    unfold lowerStructured at group
    split at group
    all_goals first
      | omega
      | cases group
      | skip
    rename_i fail map dst live changes _
    obtain ⟨_, _, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨sm, hm, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨srcs, hs, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨d, hd, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨fl, hf, e⟩ := Option.bind_eq_some_iff.mp group
    obtain rfl := Option.some.inj e
    exact ⟨fail, map, dst, live, changes, sm, srcs, d, fl, rfl, hm, hs, hd, hf, by
      first | rfl | simp [putPrim]⟩

/-- **`is_map` (156)**: its label is a real one. -/
theorem lower_is_map {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (op : ins.opcode.val = 156) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (fail map : beam.BeamArg) (sm : FullBeam.Src) (target : Nat),
      ins.args.val = [fail, map] ∧ ctx.src map = some sm ∧ ctx.failTarget fail = some (some target) ∧
      l = [.exec .hasMapFields [sm] [] (some target)] := by
  obtain ⟨i, group, rfl⟩ := lower_map_group (by unfold MapOpcode; omega) low
  rw [op] at group
  generalize ins.args.val = args at group ⊢
  unfold lowerStructured at group
  split at group
  all_goals first
    | omega
    | cases group
    | skip
  rename_i fail map _
  obtain ⟨fl, hf, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨target, ht, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨sm, hm, e⟩ := Option.bind_eq_some_iff.mp group
  obtain rfl := Option.some.inj e
  exact ⟨fail, map, sm, target, rfl, hm, hf.trans (congrArg some ht), rfl⟩

/-- **`has_map_fields` (157).** -/
theorem lower_map_fields {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (op : ins.opcode.val = 157) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (fail map : beam.BeamArg) (keys : alloc.vec.Vec beam.BeamArg) (sm : FullBeam.Src)
      (srcs : List FullBeam.Src) (fl : Option Nat),
      ins.args.val = [fail, map, .List keys] ∧ ctx.src map = some sm ∧ keys.val.mapM ctx.src = some srcs ∧
      ctx.failTarget fail = some fl ∧ l = [.exec .hasMapFields (sm :: srcs) [] fl] := by
  obtain ⟨i, group, rfl⟩ := lower_map_group (by unfold MapOpcode; omega) low
  rw [op] at group
  generalize ins.args.val = args at group ⊢
  unfold lowerStructured at group
  split at group
  all_goals first
    | omega
    | cases group
    | skip
  rename_i fail map keys _
  obtain ⟨sm, hm, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨srcs, hs, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨fl, hf, e⟩ := Option.bind_eq_some_iff.mp group
  obtain rfl := Option.some.inj e
  exact ⟨fail, map, keys, sm, srcs, fl, rfl, hm, hs, hf, rfl⟩

/-- **`get_map_elements` (158)**: the pairs are a key and a destination register. -/
theorem lower_get_map {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (op : ins.opcode.val = 158) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (fail map : beam.BeamArg) (fields : alloc.vec.Vec beam.BeamArg) (ps : List (beam.BeamArg × beam.BeamArg))
      (sm : FullBeam.Src) (srcs : List FullBeam.Src) (ds : List Nat) (fl : Option Nat),
      ins.args.val = [fail, map, .List fields] ∧ pairs fields.val = some ps ∧ ctx.src map = some sm ∧
      ps.mapM (ctx.src ∘ Prod.fst) = some srcs ∧ ps.mapM (Frontend.register ∘ Prod.snd) = some ds ∧
      ctx.failTarget fail = some fl ∧ l = [.exec .getMapElements (sm :: srcs) ds fl] := by
  obtain ⟨i, group, rfl⟩ := lower_map_group (by unfold MapOpcode; omega) low
  rw [op] at group
  generalize ins.args.val = args at group ⊢
  unfold lowerStructured at group
  split at group
  all_goals first
    | omega
    | cases group
    | skip
  rename_i fail map fields _
  obtain ⟨ps, hp, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨sm, hm, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨srcs, hs, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨ds, hd, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨fl, hf, e⟩ := Option.bind_eq_some_iff.mp group
  obtain rfl := Option.some.inj e
  exact ⟨fail, map, fields, ps, sm, srcs, ds, fl, rfl, hp, hm, hs, hd, hf, rfl⟩

end BeamcProofs.Top.LiftMapDecode

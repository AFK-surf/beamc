import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftFloatSites
import BeamcProofs.Top.LiftOpcodeOrigin

/-! # Float instructions, from the reference front end (F3)

* `float_opcode`: the only bytecode instructions whose lowering starts with a float primitive
  (`FloatInstr`) are the opcodes 96–102 (`fmove`, `fconv`, `fadd`, `fsub`, `fmul`, `fdiv`,
  `fnegate`);
* `lower_fmove`, `lower_fconv`, `lower_float_binary`, `lower_fnegate`: how each of them decodes. The
  operand shapes are results, not premises: the front end refuses every other shape.
-/

namespace BeamcProofs.Top.LiftFloatDecode

open Aeneas Aeneas.Std beamc_core Spec
open BeamcProofs.Spec.FullMachine hiding callExt callLocal
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs

set_option maxHeartbeats 2000000

/-- The float primitives of the reference semantics that the opcodes 96–102 run. -/
def FloatPrim : Prim → Prop
  | .floatBox | .floatLoad | .floatFromTerm | .floatNegate | .floatArith _ => True
  | _ => False

/-- A reference instruction that runs a float primitive. -/
def FloatInstr : FullBeam.Instr → Prop
  | .exec op _ _ _ => FloatPrim op
  | _ => False

open private lowerBits lowerStructured lowerFrameAndTypes noFail floatOp lowerFloat lowerBitsExtra lowerRecords
  lowerComparison lowerSingle from BeamcProofs.Frontend.DecodeInstructions

/-- **Only the opcodes 96–102 start with a float primitive** (`LiftOpcodeOrigin.lowered_origin`). -/
theorem float_opcode {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (low : Frontend.lowerInstruction ctx pc ins = some l) {first : FullBeam.Instr} (head : l.head? = some first)
    (float : FloatInstr first) : 96 ≤ ins.opcode.val ∧ ins.opcode.val ≤ 102 := by
  have origin := LiftOpcodeOrigin.lowered_origin low head
  cases first with
  | exec op _ _ _ => cases op <;> first | exact False.elim float | exact origin
  | _ => exact False.elim float

/-! ## How each opcode decodes -/

/-- A decoded float register. -/
theorem floatRegister_some {a : beam.BeamArg} {n : Nat} (h : Frontend.floatRegister a = some n) :
    ∃ r : U32, a = .FReg r ∧ n = 2049 + r.val := by
  cases a with
  | FReg r =>
    simp only [Frontend.floatRegister] at h
    split at h
    · exact ⟨r, rfl, (Option.some.inj h).symm⟩
    · cases h
  | _ => cases h

/-- The opcodes 96–102 reach only the float group. -/
theorem lower_float_group {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (range : 96 ≤ ins.opcode.val ∧ ins.opcode.val ≤ 102)
    (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ i, lowerFloat ctx ins.opcode.val ins.args.val = some i ∧ l = [i] := by
  generalize hop : ins.opcode.val = op at range low ⊢
  generalize hargs : ins.args.val = args at low ⊢
  obtain ⟨lo, hi⟩ := range
  have cases7 : op = 96 ∨ op = 97 ∨ op = 98 ∨ op = 99 ∨ op = 100 ∨ op = 101 ∨ op = 102 := by omega
  have single : Frontend.lowerInstruction ctx pc ins = (lowerFloat ctx op args).map fun i => [i] := by
    have none_right : ∀ x : Option FullBeam.Instr, (x <|> none) = x := fun x => by cases x <;> rfl
    have none_left : ∀ x : Option FullBeam.Instr, (none <|> x) = x := fun x => rfl
    have cmp : lowerComparison ctx op args = none := by
      unfold lowerComparison
      split
      · rcases cases7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · rfl
    have bits : lowerBits ctx op args = none := by
      unfold lowerBits
      rcases cases7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have structured : lowerStructured ctx op args = none := by
      unfold lowerStructured
      rcases cases7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have extra : lowerBitsExtra ctx op args = none := by
      unfold lowerBitsExtra
      dsimp only
      rcases cases7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have records : lowerRecords ctx op args = none := by
      unfold lowerRecords
      rcases cases7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have frame : lowerFrameAndTypes ctx op args = none := by
      unfold lowerFrameAndTypes
      rcases cases7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have chain : lowerSingle ctx pc op args = lowerFloat ctx op args := by
      have groups : lowerSingle ctx pc op args = (lowerComparison ctx op args <|> lowerBits ctx op args <|>
          lowerStructured ctx op args <|> lowerFloat ctx op args <|> lowerBitsExtra ctx op args <|>
          lowerRecords ctx op args <|> lowerFrameAndTypes ctx op args) := by
        rcases cases7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [groups, cmp, bits, structured, extra, records, frame, none_left, none_left, none_left, none_right,
        none_right, none_right]
    unfold Frontend.lowerInstruction
    rw [hop, hargs]
    rcases cases7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;>
      first | omega | (rw [← chain])
  rw [single] at low
  obtain ⟨i, at_, rfl⟩ := Option.map_eq_some_iff.mp low
  exact ⟨i, at_, rfl⟩

/-- **`fmove` (96).** A store boxes a float register into an X or Y register; a load unboxes an X or Y
register or a module literal into a float register. -/
theorem lower_fmove {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (op : ins.opcode.val = 96) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    (∃ (r : U32) (dst : beam.BeamArg) (d : Nat), ins.args.val = [.FReg r, dst] ∧
      Frontend.register dst = some d ∧ l = [.exec .floatBox [.reg (2049 + r.val)] [d] none]) ∨
    (∃ (src : beam.BeamArg) (r : U32) (sv : FullBeam.Src), ins.args.val = [src, .FReg r] ∧
      (((∃ x, src = .XReg x) ∨ (∃ y, src = .YReg y) ∨ (∃ x y ty, src = .TypedReg x y ty)) ∨
        ∃ i, src = .LiteralRef i) ∧
      ctx.src src = some sv ∧ l = [.exec .floatLoad [sv] [2049 + r.val] none]) := by
  obtain ⟨i, group, rfl⟩ := lower_float_group (by omega) low
  rw [op] at group
  generalize ins.args.val = args at group ⊢
  unfold lowerFloat at group
  split at group
  case h_1 src dst _ =>
    split at group
    · rename_i fr hsrc hdst
      obtain ⟨d, hd, e⟩ := Option.bind_eq_some_iff.mp group
      obtain rfl := Option.some.inj e
      obtain ⟨r, rfl, rfl⟩ := floatRegister_some hsrc
      exact .inl ⟨r, dst, d, rfl, hd, rfl⟩
    · rename_i fr hsrc hdst
      obtain ⟨r, rfl, rfl⟩ := floatRegister_some hdst
      cases src with
      | XReg x =>
        obtain ⟨sv, hs, e⟩ := Option.bind_eq_some_iff.mp (show (ctx.src _).bind
          (fun sv => some (FullBeam.Instr.exec .floatLoad [sv] [2049 + r.val] none)) = some i from group)
        obtain rfl := Option.some.inj e
        exact .inr ⟨_, r, sv, rfl, .inl (.inl ⟨x, rfl⟩), hs, rfl⟩
      | YReg y =>
        obtain ⟨sv, hs, e⟩ := Option.bind_eq_some_iff.mp (show (ctx.src _).bind
          (fun sv => some (FullBeam.Instr.exec .floatLoad [sv] [2049 + r.val] none)) = some i from group)
        obtain rfl := Option.some.inj e
        exact .inr ⟨_, r, sv, rfl, .inl (.inr (.inl ⟨y, rfl⟩)), hs, rfl⟩
      | TypedReg x y ty =>
        obtain ⟨sv, hs, e⟩ := Option.bind_eq_some_iff.mp (show (ctx.src _).bind
          (fun sv => some (FullBeam.Instr.exec .floatLoad [sv] [2049 + r.val] none)) = some i from group)
        obtain rfl := Option.some.inj e
        exact .inr ⟨_, r, sv, rfl, .inl (.inr (.inr ⟨x, y, ty, rfl⟩)), hs, rfl⟩
      | LiteralRef k =>
        obtain ⟨sv, hs, e⟩ := Option.bind_eq_some_iff.mp (show (ctx.src _).bind
          (fun sv => some (FullBeam.Instr.exec .floatLoad [sv] [2049 + r.val] none)) = some i from group)
        obtain rfl := Option.some.inj e
        exact .inr ⟨_, r, sv, rfl, .inr ⟨k, rfl⟩, hs, rfl⟩
      | _ => simp at group
    · cases group
  all_goals first
    | omega
    | (obtain ⟨_, kind, _⟩ := Option.bind_eq_some_iff.mp group; cases kind)
    | cases group

/-- **`fconv` (97).** -/
theorem lower_fconv {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (op : ins.opcode.val = 97) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (src : beam.BeamArg) (r : U32) (sv : FullBeam.Src), ins.args.val = [src, .FReg r] ∧
      ctx.src src = some sv ∧ l = [.exec .floatFromTerm [sv] [2049 + r.val] none] := by
  obtain ⟨i, group, rfl⟩ := lower_float_group (by omega) low
  rw [op] at group
  generalize ins.args.val = args at group ⊢
  unfold lowerFloat at group
  split at group
  case h_2 src dst _ =>
    obtain ⟨fr, hd, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨r, rfl, rfl⟩ := floatRegister_some hd
    have bound : (ctx.src src).bind (fun sv => some (FullBeam.Instr.exec .floatFromTerm [sv] [2049 + r.val] none)) =
        some i := by
      cases src <;> first | exact group | (exfalso; simp at group; done)
    obtain ⟨sv, hs, e⟩ := Option.bind_eq_some_iff.mp bound
    obtain rfl := Option.some.inj e
    exact ⟨src, r, sv, rfl, hs, rfl⟩
  all_goals first
    | omega
    | (obtain ⟨_, kind, _⟩ := Option.bind_eq_some_iff.mp group; cases kind)
    | cases group

/-- **`fnegate` (102).** -/
theorem lower_fnegate {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (op : ins.opcode.val = 102) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (fail : beam.BeamArg) (a r : U32), ins.args.val = [fail, .FReg a, .FReg r] ∧
      l = [.exec .floatNegate [.reg (2049 + a.val)] [2049 + r.val] none] := by
  obtain ⟨i, group, rfl⟩ := lower_float_group (by omega) low
  rw [op] at group
  generalize ins.args.val = args at group ⊢
  unfold lowerFloat at group
  split at group
  case h_3 fail x dst _ =>
    split at group
    · cases group
    · obtain ⟨n, hn, group⟩ := Option.bind_eq_some_iff.mp group
      obtain ⟨d, hd, e⟩ := Option.bind_eq_some_iff.mp group
      obtain rfl := Option.some.inj e
      obtain ⟨a, rfl, rfl⟩ := floatRegister_some hn
      obtain ⟨r, rfl, rfl⟩ := floatRegister_some hd
      exact ⟨fail, a, r, rfl, rfl⟩
  all_goals first
    | omega
    | (obtain ⟨_, kind, _⟩ := Option.bind_eq_some_iff.mp group; cases kind)
    | cases group

/-- The source operation of a binary float opcode. -/
def sourceOp : LiftLiteral.BinaryFloatOpcode → FloatOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div

/-- The opcodes 98–101 name their binary operation. -/
theorem binary_kind {op : Nat} (lo : 98 ≤ op) (hi : op ≤ 101) :
    ∃ kind : LiftLiteral.BinaryFloatOpcode, op = (LiftLiteral.floatOpcode (.binary kind)).val ∧
      floatOp op = some (sourceOp kind) := by
  have : op = 98 ∨ op = 99 ∨ op = 100 ∨ op = 101 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact ⟨.add, rfl, rfl⟩
  · exact ⟨.sub, rfl, rfl⟩
  · exact ⟨.mul, rfl, rfl⟩
  · exact ⟨.div, rfl, rfl⟩

/-- **`fadd` / `fsub` / `fmul` / `fdiv` (98–101).** -/
theorem lower_float_binary {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (lo : 98 ≤ ins.opcode.val) (hi : ins.opcode.val ≤ 101)
    (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (kind : LiftLiteral.BinaryFloatOpcode) (fail : beam.BeamArg) (a b r : U32),
      ins.opcode.val = (LiftLiteral.floatOpcode (.binary kind)).val ∧
      ins.args.val = [fail, .FReg a, .FReg b, .FReg r] ∧
      l = [.exec (.floatArith (sourceOp kind)) [.reg (2049 + a.val), .reg (2049 + b.val)] [2049 + r.val] none] := by
  obtain ⟨i, group, rfl⟩ := lower_float_group (by omega) low
  obtain ⟨kind, opEq, opKind⟩ := binary_kind lo hi
  generalize ins.args.val = args at group ⊢
  generalize ins.opcode.val = op at *
  unfold lowerFloat at group
  split at group
  case h_4 fail x y dst =>
    rw [opKind] at group
    obtain ⟨k, hk, group⟩ := Option.bind_eq_some_iff.mp group
    obtain rfl := Option.some.inj hk
    split at group
    · cases group
    · obtain ⟨n, hn, group⟩ := Option.bind_eq_some_iff.mp group
      obtain ⟨m, hm, group⟩ := Option.bind_eq_some_iff.mp group
      obtain ⟨d, hd, e⟩ := Option.bind_eq_some_iff.mp group
      obtain rfl := Option.some.inj e
      obtain ⟨a, rfl, rfl⟩ := floatRegister_some hn
      obtain ⟨b, rfl, rfl⟩ := floatRegister_some hm
      obtain ⟨r, rfl, rfl⟩ := floatRegister_some hd
      exact ⟨kind, fail, a, b, r, opEq, rfl, rfl⟩
  all_goals first
    | omega
    | cases group

end BeamcProofs.Top.LiftFloatDecode

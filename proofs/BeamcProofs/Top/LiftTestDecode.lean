import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftRecordFamilySites
import BeamcProofs.Top.LiftB0TypeTests

/-! # The reference front end on type tests, type guards and comparisons

The inversions the sites of these opcodes need: the operand list, the decoded operands, the failure label and
the source instruction.
-/

namespace BeamcProofs.Top.LiftTestDecode

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Spec
open BeamcProofs.Spec.FullMachine hiding callExt callLocal
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs

open private decodeTypeGuardKind from BeamcProofs.Sim.BeamToSsa.LiftGuard
open private lowerBits lowerStructured lowerFrameAndTypes lowerFloat lowerBitsExtra lowerRecords lowerComparison
  comparison lowerSingle typeTest registerOperand atomName from BeamcProofs.Frontend.DecodeInstructions

set_option maxHeartbeats 3000000

/-! ## Operands -/

/-- A jump target is a label with a source PC. -/
theorem jumpTarget_label {ctx : Frontend.Context} {fail : beam.BeamArg} {pc : Nat}
    (decoded : ctx.jumpTarget fail = some pc) :
    ∃ label : U32, fail = .Label label ∧ ctx.pc label.val = some pc := by
  cases fail with
  | Label v =>
    simp only [Frontend.Context.jumpTarget] at decoded
    split at decoded
    · cases decoded
    · exact ⟨v, rfl, decoded⟩
  | _ => cases decoded

theorem one_src {ctx : Frontend.Context} {a : beam.BeamArg} {srcs : List FullBeam.Src}
    (h : [a].mapM ctx.src = some srcs) : ∃ sv, ctx.src a = some sv ∧ srcs = [sv] := by
  cases hs : ctx.src a with
  | none => simp [hs] at h
  | some sv =>
    simp [hs] at h
    exact ⟨sv, rfl, h.symm⟩

theorem two_srcs {ctx : Frontend.Context} {a b : beam.BeamArg} {srcs : List FullBeam.Src}
    (h : [a, b].mapM ctx.src = some srcs) :
    ∃ sa sb, ctx.src a = some sa ∧ ctx.src b = some sb ∧ srcs = [sa, sb] := by
  cases ha : ctx.src a with
  | none => simp [ha] at h
  | some sa =>
    cases hb : ctx.src b with
    | none => simp [ha, hb] at h
    | some sb =>
      simp [ha, hb] at h
      exact ⟨sa, sb, rfl, rfl, h.symm⟩

theorem typeTest_parts {ctx : Frontend.Context} {test : BeamcProofs.Spec.TypeTest} {fail : beam.BeamArg}
    {args : List beam.BeamArg} {i : FullBeam.Instr} (h : typeTest ctx test fail args = some i) :
    ∃ srcs pc, args.mapM ctx.src = some srcs ∧ ctx.jumpTarget fail = some pc ∧
      i = .exec (.typeTest test) srcs [] (some pc) := by
  unfold typeTest at h
  obtain ⟨srcs, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pc, hp, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨srcs, pc, hs, hp, (Option.some.inj h).symm⟩

theorem registerOperand_same {a b : beam.BeamArg} (h : registerOperand a = some b) : b = a := by
  unfold registerOperand at h
  obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h
  exact e.symm

/-! ## Type tests -/

/-- The opcodes of the reference type tests. -/
def TypeTestOpcode (op : Nat) : Prop :=
  op = 45 ∨ op = 46 ∨ op = 47 ∨ op = 49 ∨ op = 50 ∨ op = 51 ∨ op = 53 ∨ op = 55 ∨ op = 77 ∨ op = 114 ∨
    op = 115 ∨ op = 129 ∨ op = 159 ∨ op = 186 ∨ op = 187 ∨ op = 190

set_option hygiene false in
/-- One goal per type-test opcode. -/
local macro "each_test " h:ident : tactic =>
  `(tactic| rcases $h:ident with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl)

/-- These opcodes reach only the frame and type-test group. -/
theorem lower_type_group {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (tests : TypeTestOpcode ins.opcode.val) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ i, lowerFrameAndTypes ctx ins.opcode.val ins.args.val = some i ∧ l = [i] := by
  generalize hop : ins.opcode.val = op at tests low ⊢
  generalize hargs : ins.args.val = args at low ⊢
  have single : Frontend.lowerInstruction ctx pc ins = (lowerFrameAndTypes ctx op args).map fun i => [i] := by
    have none_left : ∀ x : Option FullBeam.Instr, (none <|> x) = x := fun x => rfl
    have cmp : lowerComparison ctx op args = none := by
      unfold lowerComparison
      split
      · each_test tests <;> rfl
      · rfl
    have bits : lowerBits ctx op args = none := by
      unfold lowerBits
      each_test tests <;>
        split <;> first | rfl | omega | simp_all
    have structured : lowerStructured ctx op args = none := by
      unfold lowerStructured
      each_test tests <;>
        split <;> first | rfl | omega | simp_all
    have float : lowerFloat ctx op args = none := by
      unfold lowerFloat
      each_test tests <;>
        split <;> first | rfl | omega | simp_all
    have extra : lowerBitsExtra ctx op args = none := by
      unfold lowerBitsExtra
      dsimp only
      each_test tests <;>
        split <;> first | rfl | omega | simp_all
    have records : lowerRecords ctx op args = none := by
      unfold lowerRecords
      each_test tests <;>
        split <;> first | rfl | omega | simp_all
    have chain : lowerSingle ctx pc op args = lowerFrameAndTypes ctx op args := by
      have groups : lowerSingle ctx pc op args = (lowerComparison ctx op args <|> lowerBits ctx op args <|>
          lowerStructured ctx op args <|> lowerFloat ctx op args <|> lowerBitsExtra ctx op args <|>
          lowerRecords ctx op args <|> lowerFrameAndTypes ctx op args) := by
        each_test tests <;> rfl
      rw [groups, cmp, bits, structured, float, extra, records, none_left, none_left, none_left, none_left,
        none_left, none_left]
    unfold Frontend.lowerInstruction
    rw [hop, hargs]
    each_test tests <;>
      split <;> first | omega | (rw [← chain])
  rw [single] at low
  obtain ⟨i, at_, rfl⟩ := Option.map_eq_some_iff.mp low
  exact ⟨i, at_, rfl⟩

/-- A unary type test: the lifter's test `X`, the reference test `T` and the decoded operands. -/
structure UnaryTest (ctx : Frontend.Context) (op : Nat) (args : List beam.BeamArg) (i : FullBeam.Instr)
    (X : ssa.TypeTest) (T : BeamcProofs.Spec.TypeTest) (fail src : beam.BeamArg) (sv : FullBeam.Src) (pc : Nat) :
    Prop where
  opcode : (LiftLiteral.unaryGuardOpcode (some X)).val = op
  tested : LiftSsaExt.testPrim (.TypeTest X) = some (.typeTest T)
  args : args = [fail, src]
  source : ctx.src src = some sv
  target : ctx.jumpTarget fail = some pc
  lowered : i = .exec (.typeTest T) [sv] [] (some pc)

theorem unary_of {ctx : Frontend.Context} {op : Nat} {i : FullBeam.Instr} {X : ssa.TypeTest}
    {T : BeamcProofs.Spec.TypeTest} {fail src : beam.BeamArg} (h : typeTest ctx T fail [src] = some i)
    (tested : LiftSsaExt.testPrim (.TypeTest X) = some (.typeTest T))
    (opcode : (LiftLiteral.unaryGuardOpcode (some X)).val = op) :
    ∃ X T fail' src' sv pc, UnaryTest ctx op [fail, src] i X T fail' src' sv pc := by
  obtain ⟨srcs, pc, hs, target, e⟩ := typeTest_parts h
  obtain ⟨sv, source, rfl⟩ := one_src hs
  exact ⟨X, T, fail, src, sv, pc, ⟨opcode, tested, rfl, source, target, e⟩⟩

/-- **The unary type tests** `is_integer`, `is_number`, `is_pid`, `is_reference`, `is_port`, `is_binary`,
`is_list`, `is_function`, `is_boolean`, `is_bitstring` and `is_any_native_record`. -/
theorem lower_unary {ctx : Frontend.Context} {op : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (unary : op = 45 ∨ op = 47 ∨ op = 49 ∨ op = 50 ∨ op = 51 ∨ op = 53 ∨ op = 55 ∨ op = 77 ∨ op = 114 ∨
      op = 129 ∨ op = 186) (low : lowerFrameAndTypes ctx op args = some i) :
    ∃ X T fail src sv pc, UnaryTest ctx op args i X T fail src sv pc := by
  unfold lowerFrameAndTypes at low
  split at low
  all_goals first
    | (exfalso; omega)
    | (cases low; done)
    | exact unary_of (X := .Integer) low rfl rfl
    | exact unary_of (X := .Number) low rfl rfl
    | exact unary_of (X := .Pid) low rfl rfl
    | exact unary_of (X := .Reference) low rfl rfl
    | exact unary_of (X := .Port) low rfl rfl
    | exact unary_of (X := .Binary) low rfl rfl
    | exact unary_of (X := .List) low rfl rfl
    | exact unary_of (X := .Function) low rfl rfl
    | exact unary_of (X := .Boolean) low rfl rfl
    | exact unary_of (X := .Bitstring) low rfl rfl
    | (obtain ⟨arg, operand, low⟩ := Option.bind_eq_some_iff.mp low
       rw [registerOperand_same operand] at low
       exact unary_of (X := .AnyNativeRecord) low rfl rfl)

/-- **`is_float` (46).** -/
theorem lower_float_test {ctx : Frontend.Context} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (low : lowerFrameAndTypes ctx 46 args = some i) :
    ∃ fail src sv pc, args = [fail, src] ∧ ctx.src src = some sv ∧ ctx.jumpTarget fail = some pc ∧
      i = .exec (.typeTest .float) [sv] [] (some pc) := by
  unfold lowerFrameAndTypes at low
  split at low <;> first | omega | (cases low; done) | skip
  obtain ⟨srcs, pc, hs, target, e⟩ := typeTest_parts low
  obtain ⟨sv, source, rfl⟩ := one_src hs
  exact ⟨_, _, sv, pc, rfl, source, target, e⟩

/-- **`is_function2` (115).** -/
theorem lower_function_arity {ctx : Frontend.Context} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (low : lowerFrameAndTypes ctx 115 args = some i) :
    ∃ fail f n sf sn pc, args = [fail, f, n] ∧ ctx.src f = some sf ∧ ctx.src n = some sn ∧
      ctx.jumpTarget fail = some pc ∧ i = .exec (.typeTest .functionArity) [sf, sn] [] (some pc) := by
  unfold lowerFrameAndTypes at low
  split at low <;> first | omega | (cases low; done) | skip
  obtain ⟨srcs, pc, hs, target, e⟩ := typeTest_parts low
  obtain ⟨sf, sn, hf, hn, rfl⟩ := two_srcs hs
  exact ⟨_, _, _, sf, sn, pc, rfl, hf, hn, target, e⟩

/-- **`is_tagged_tuple` (159).** -/
theorem lower_tagged_tuple {ctx : Frontend.Context} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (low : lowerFrameAndTypes ctx 159 args = some i) :
    ∃ fail src arity tag atom sv pc, args = [fail, src, .Unsigned arity, .Atom tag] ∧ ctx.src src = some sv ∧
      ctx.atom (.Atom tag) = some atom ∧ ctx.jumpTarget fail = some pc ∧
      i = .exec (.typeTest (.taggedTuple arity.val atom)) [sv] [] (some pc) := by
  unfold lowerFrameAndTypes at low
  split at low <;> first | omega | (cases low; done) | skip
  split at low
  · cases low
  · obtain ⟨atom, tagged, low⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨srcs, pc, hs, target, e⟩ := typeTest_parts low
    obtain ⟨sv, source, rfl⟩ := one_src hs
    exact ⟨_, _, _, _, atom, sv, pc, rfl, source, tagged, target, e⟩

/-- **`is_native_record` (187).** -/
theorem lower_native_record {ctx : Frontend.Context} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (low : lowerFrameAndTypes ctx 187 args = some i) :
    ∃ fail src modArg nameArg modAtom nameAtom sv pc, args = [fail, src, modArg, nameArg] ∧
      ctx.src src = some sv ∧ ctx.atom modArg = some modAtom ∧ ctx.atom nameArg = some nameAtom ∧
      ctx.jumpTarget fail = some pc ∧
      i = .exec (.typeTest (.nativeRecord modAtom nameAtom)) [sv] [] (some pc) := by
  unfold lowerFrameAndTypes at low
  split at low <;> first | omega | (cases low; done) | skip
  obtain ⟨modAtom, modDec, low⟩ := Option.bind_eq_some_iff.mp low
  obtain ⟨nameAtom, nameDec, low⟩ := Option.bind_eq_some_iff.mp low
  obtain ⟨arg, operand, low⟩ := Option.bind_eq_some_iff.mp low
  rw [registerOperand_same operand] at low
  obtain ⟨srcs, pc, hs, target, e⟩ := typeTest_parts low
  obtain ⟨sv, source, rfl⟩ := one_src hs
  exact ⟨_, _, _, _, modAtom, nameAtom, sv, pc, rfl, source, modDec, nameDec, target, e⟩

/-- **`is_record_accessible` (190).** -/
theorem lower_record_accessible {ctx : Frontend.Context} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (low : lowerFrameAndTypes ctx 190 args = some i) :
    ∃ fail src scope scopeName sv pc, args = [fail, src, .Atom scope] ∧ ctx.src src = some sv ∧
      ctx.module.atoms.val[scope.val]? = some scopeName ∧ ctx.jumpTarget fail = some pc ∧
      i = .exec (.typeTest (.recordAccessible (if scopeName = "external" then none else some ctx.modAtom)))
        [sv] [] (some pc) := by
  unfold lowerFrameAndTypes at low
  split at low <;> first | omega | (cases low; done) | skip
  rename_i fail src scope _
  obtain ⟨scopeName, named, low⟩ := Option.bind_eq_some_iff.mp low
  obtain ⟨arg, operand, low⟩ := Option.bind_eq_some_iff.mp low
  rw [registerOperand_same operand] at low
  obtain ⟨srcs, pc, hs, target, e⟩ := typeTest_parts low
  obtain ⟨sv, source, rfl⟩ := one_src hs
  cases scope with
  | Atom a => exact ⟨_, _, a, scopeName, sv, pc, rfl, source, named, target, e⟩
  | _ => cases named

/-! ## Type guards -/

/-- **A decoded type guard** (48, 52, 56, 57, 58): its opcode, operands and failure label. -/
theorem guard_decoded {ctx : Frontend.Context} {ins : beam.BeamInstr} {g : LiftGuard.SourceGuard}
    (decoded : LiftGuard.decodeTypeGuard ctx ins = some g) :
    ins.opcode = g.guard.opcode ∧ ∃ fail subject rest, ins.args.val = fail :: subject :: rest ∧
      (∀ a, g.guard = .tupleArity a → rest = [.Unsigned a]) ∧ ctx.src subject = some g.subject ∧
      ctx.failTarget fail = some (some g.failure) := by
  unfold LiftGuard.decodeTypeGuard at decoded
  obtain ⟨⟨kind, count⟩, op, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  dsimp only at decoded
  split at decoded
  · cases decoded
  rename_i sameLength
  have length : ins.args.val.length = count := by simpa using sameLength
  obtain ⟨subject, at1, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨sv, source, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨fail, at0, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨target, failed, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨failure, targeted, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  obtain rfl := Option.some.inj decoded
  subst targeted
  obtain ⟨rest, args⟩ : ∃ rest, ins.args.val = fail :: subject :: rest := by
    cases h : ins.args.val with
    | nil => rw [h] at at0; cases at0
    | cons x xs =>
      cases xs with
      | nil => rw [h] at at1; cases at1
      | cons y ys =>
        rw [h] at at0 at1
        obtain rfl := Option.some.inj at0
        obtain rfl := Option.some.inj at1
        exact ⟨ys, rfl⟩
  unfold decodeTypeGuardKind at op
  split at op
  case h_5 opcode =>
    obtain ⟨arity, at2, op⟩ := Option.bind_eq_some_iff.mp op
    cases arity <;> try (cases op; done)
    rename_i arity
    dsimp only at op
    split at op
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj op)
      refine ⟨UScalar.eq_of_val_eq (by rw [opcode]; rfl), fail, subject, rest, args, ?_, source, failed⟩
      intro a same
      cases same
      rw [args] at at2 length
      match rest, at2, length with
      | [b], at2, _ => rw [Option.some.inj at2]
    · cases op
  all_goals first
    | (cases op; done)
    | (rename_i opcode
       obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj op)
       exact ⟨UScalar.eq_of_val_eq (by rw [opcode]; rfl), fail, subject, rest, args,
         fun a same => (by cases same), source, failed⟩)

/-! ## Comparisons -/

/-- The term comparisons but `is_eq_exact` reach only the comparison group. -/
theorem lower_comparison_group {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {l : List FullBeam.Instr} (tests : ins.opcode.val = 39 ∨ ins.opcode.val = 40 ∨ ins.opcode.val = 41 ∨
      ins.opcode.val = 42 ∨ ins.opcode.val = 44) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ i, lowerComparison ctx ins.opcode.val ins.args.val = some i ∧ l = [i] := by
  generalize hop : ins.opcode.val = op at tests low ⊢
  generalize hargs : ins.args.val = args at low ⊢
  have single : Frontend.lowerInstruction ctx pc ins = (lowerComparison ctx op args).map fun i => [i] := by
    have none_right : ∀ x : Option FullBeam.Instr, (x <|> none) = x := fun x => by cases x <;> rfl
    have bits : lowerBits ctx op args = none := by
      unfold lowerBits
      rcases tests with rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have structured : lowerStructured ctx op args = none := by
      unfold lowerStructured
      rcases tests with rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have float : lowerFloat ctx op args = none := by
      unfold lowerFloat
      rcases tests with rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have extra : lowerBitsExtra ctx op args = none := by
      unfold lowerBitsExtra
      dsimp only
      rcases tests with rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have records : lowerRecords ctx op args = none := by
      unfold lowerRecords
      rcases tests with rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have frame : lowerFrameAndTypes ctx op args = none := by
      unfold lowerFrameAndTypes
      rcases tests with rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have chain : lowerSingle ctx pc op args = lowerComparison ctx op args := by
      have groups : lowerSingle ctx pc op args = (lowerComparison ctx op args <|> lowerBits ctx op args <|>
          lowerStructured ctx op args <|> lowerFloat ctx op args <|> lowerBitsExtra ctx op args <|>
          lowerRecords ctx op args <|> lowerFrameAndTypes ctx op args) := by
        rcases tests with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [groups, bits, structured, float, extra, records, frame]
      simp only [none_right]
    unfold Frontend.lowerInstruction
    rw [hop, hargs]
    rcases tests with rfl | rfl | rfl | rfl | rfl <;> split <;> first | omega | (rw [← chain])
  rw [single] at low
  obtain ⟨i, at_, rfl⟩ := Option.map_eq_some_iff.mp low
  exact ⟨i, at_, rfl⟩

/-- **A decoded term comparison** (39–44). -/
theorem comparison_decoded {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (tests : 39 ≤ ins.opcode.val ∧ ins.opcode.val ≤ 44) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ kind fail a b sa sb fl, ins.opcode.val = LiftCompare.comparisonOpcode kind ∧
      ins.args.val = [fail, a, b] ∧ ctx.src a = some sa ∧ ctx.src b = some sb ∧ ctx.failTarget fail = some fl ∧
      l = [.exec (LiftCompare.comparisonPrim ctx.link.names kind) [sa, sb] [] fl] := by
  by_cases exact43 : ins.opcode.val = 43
  · generalize hargs : ins.args.val = args
    have single : Frontend.lowerInstruction ctx pc ins = (lowerSingle ctx pc 43 args).map fun i => [i] := by
      unfold Frontend.lowerInstruction
      rw [exact43, hargs]
      split <;> first | omega | rfl
    rw [single] at low
    obtain ⟨i, at_, rfl⟩ := Option.map_eq_some_iff.mp low
    match args, at_ with
    | [fail, a, b], at_ =>
      obtain ⟨sa, ha, at_⟩ := Option.bind_eq_some_iff.mp (show (ctx.src a).bind (fun sa =>
        (ctx.src b).bind fun sb => (ctx.failTarget fail).bind fun fl =>
          some (FullBeam.Instr.exec .requireExact [sa, sb] [] fl)) = some i from at_)
      obtain ⟨sb, hb, at_⟩ := Option.bind_eq_some_iff.mp at_
      obtain ⟨fl, hf, at_⟩ := Option.bind_eq_some_iff.mp at_
      obtain rfl := Option.some.inj at_
      exact ⟨.EqExact, fail, a, b, sa, sb, fl, exact43, rfl, ha, hb, hf, rfl⟩
    | [], at_ => cases at_
    | [_], at_ => cases at_
    | [_, _], at_ => cases at_
    | _ :: _ :: _ :: _ :: _, at_ => cases at_
  · have others : ins.opcode.val = 39 ∨ ins.opcode.val = 40 ∨ ins.opcode.val = 41 ∨ ins.opcode.val = 42 ∨
        ins.opcode.val = 44 := by omega
    obtain ⟨i, at_, rfl⟩ := lower_comparison_group others low
    unfold lowerComparison at at_
    split at at_
    case h_2 => cases at_
    rename_i fail a b args
    obtain ⟨k, kind, at_⟩ := Option.bind_eq_some_iff.mp at_
    obtain ⟨sa, ha, at_⟩ := Option.bind_eq_some_iff.mp at_
    obtain ⟨sb, hb, at_⟩ := Option.bind_eq_some_iff.mp at_
    obtain ⟨fl, hf, at_⟩ := Option.bind_eq_some_iff.mp at_
    obtain rfl := Option.some.inj at_
    rcases others with h | h | h | h | h <;> rw [h] at kind <;> obtain rfl := Option.some.inj kind
    · exact ⟨.Lt, fail, a, b, sa, sb, fl, h, args, ha, hb, hf, rfl⟩
    · exact ⟨.Ge, fail, a, b, sa, sb, fl, h, args, ha, hb, hf, rfl⟩
    · exact ⟨.Eq, fail, a, b, sa, sb, fl, h, args, ha, hb, hf, rfl⟩
    · exact ⟨.Ne, fail, a, b, sa, sb, fl, h, args, ha, hb, hf, rfl⟩
    · exact ⟨.NeExact, fail, a, b, sa, sb, fl, h, args, ha, hb, hf, rfl⟩

end BeamcProofs.Top.LiftTestDecode

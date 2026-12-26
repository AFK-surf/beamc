/-
The decode projection (`DecodeProj.ProjOk`, the `projects` field of the admission table) of the
opcodes that build and read tuples and lists and test types: `put_list`, `get_list`, `put_tuple2`,
`get_tuple_element`, `get_hd`, `get_tl`, the type tests, `test_arity` and `is_tagged_tuple`. They are
the certified build's data and test opcodes (`LiftAdmit.wideOps`), beside the admission table
(`LiftAdmit.admittedSpecs`, `projects_all`): `projects_wide`. Together they give `DECODE-PROJ` in the
certified build (`CompileSpec.sourceProjects`).

Each spec has the weakest shape `lowerSource` needs once `beam::decode_module` has accepted the
module (`Operands`: operand kinds, ranges and labels), so any stricter shape an admission entry
picks follows by `ProjOk.mono`. Two opcode groups need a premise the decoder does not check:
* `put_tuple2`: `operand_kind_ok` only checks that the second operand is a list, so the elements are
  required to be sources;
* `is_atom`, `is_nil`, `is_nonempty_list`, `is_tuple`, `test_arity`: `validate::is_type_test` does
  not list them, so their fail label is required to be nonzero.

`testArityShape` also asks that the arity fits `u32` (the production cast,
`LiftGuard.decoded_tuple_arity`). The decoder checks that one (`validate::narrowed_positions`), so it
follows from `DecoderFacts.checked_fits` for a decoded module.
-/
import BeamcProofs.Top.DecodeProj
import BeamcProofs.Top.FragmentShapes

namespace BeamcProofs.Top.DecodeProj

open Aeneas Aeneas.Std Result beamc_core beam
open BeamcProofs.Spec FullMachine
open BeamcProofs.Frontend
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftAdmit (anyShape failShape testArityShape putTupleShape Certified wideOps
  wideOpcodes wideShape wide_val)
open private lookupOp from BeamcProofs.Frontend.DecodeShapeOps
open private shape_LS shape_LSUA is_type_test_of from BeamcProofs.Top.LoaderShapeDecode
open private decodeTypeGuardKind from BeamcProofs.Sim.BeamToSsa.LiftGuard
open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions

/-- A spec with a stricter shape projects too. -/
theorem ProjOk.mono {n : Nat} {weak strict : BeamInstr → Prop} (h : ProjOk ⟨n, weak⟩)
    (sub : ∀ ins, strict ins → weak ins) : ProjOk ⟨n, strict⟩ := by
  intro link m d bytes hd hm atomsIn narrow lits litsTotal ctx hctx i ins insAt op shape pc hpc
  exact h hd hm atomsIn narrow litsTotal hctx insAt op (sub ins shape) hpc

/-! ### The table entries -/

set_option maxRecDepth 4096 in
theorem opInfo_48 : beam.opcodes.op_info 48#u32 = ok (some
    { «name» := toStr "is_atom", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 48#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_52 : beam.opcodes.op_info 52#u32 = ok (some
    { «name» := toStr "is_nil", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 52#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_56 : beam.opcodes.op_info 56#u32 = ok (some
    { «name» := toStr "is_nonempty_list", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 56#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_57 : beam.opcodes.op_info 57#u32 = ok (some
    { «name» := toStr "is_tuple", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 57#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_58 : beam.opcodes.op_info 58#u32 = ok (some
    { «name» := toStr "test_arity", arity := 3#u8, spec := toStr "LSU", obsolete := false }) := by
  apply lookupOp _ 58#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_65 : beam.opcodes.op_info 65#u32 = ok (some
    { «name» := toStr "get_list", arity := 3#u8, spec := toStr "SDD", obsolete := false }) := by
  apply lookupOp _ 65#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_66 : beam.opcodes.op_info 66#u32 = ok (some
    { «name» := toStr "get_tuple_element", arity := 3#u8, spec := toStr "SUD", obsolete := false }) := by
  apply lookupOp _ 66#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_69 : beam.opcodes.op_info 69#u32 = ok (some
    { «name» := toStr "put_list", arity := 3#u8, spec := toStr "SSD", obsolete := false }) := by
  apply lookupOp _ 69#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_162 : beam.opcodes.op_info 162#u32 = ok (some
    { «name» := toStr "get_hd", arity := 2#u8, spec := toStr "SD", obsolete := false }) := by
  apply lookupOp _ 162#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_163 : beam.opcodes.op_info 163#u32 = ok (some
    { «name» := toStr "get_tl", arity := 2#u8, spec := toStr "SD", obsolete := false }) := by
  apply lookupOp _ 163#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_164 : beam.opcodes.op_info 164#u32 = ok (some
    { «name» := toStr "put_tuple2", arity := 2#u8, spec := toStr "Dl", obsolete := false }) := by
  apply lookupOp _ 164#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

theorem spec_LSU : (toStr "LSU").val = [76#u8, 83#u8, 85#u8] := by
  decide +kernel

theorem spec_SDD : (toStr "SDD").val = [83#u8, 68#u8, 68#u8] := by
  decide +kernel

theorem spec_SUD : (toStr "SUD").val = [83#u8, 85#u8, 68#u8] := by
  decide +kernel

theorem spec_SSD : (toStr "SSD").val = [83#u8, 83#u8, 68#u8] := by
  decide +kernel

theorem spec_Dl : (toStr "Dl").val = [68#u8, 108#u8] := by
  decide +kernel

/-! ### Decoded operands -/

/-- What decoding establishes about an instruction `ins` of the decoded module `d`: every operand
resolves in `ctx`, and `ins` has its opcode's operand count and kinds and a loader shape. -/
structure Operands (ctx : Context) (d : BeamModule) (ins : BeamInstr) : Prop where
  source : ∀ a ∈ ins.args.val, IsSource a → Loader.SrcOk ctx a
  item : ∀ l, .List l ∈ ins.args.val → ∀ a ∈ l.val, IsSource a → Loader.SrcOk ctx a
  dest : ∀ a ∈ ins.args.val, IsReg a → Loader.RegOk a
  label : ∀ l, .Label l ∈ ins.args.val → l.val ≠ 0 → Loader.LabelOk ctx (.Label l)
  atom : ∀ i, .Atom i ∈ ins.args.val → Loader.AtomOk ctx (.Atom i)
  info : ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 ins.opcode) = ok (some oi) ∧
    ins.args.val.length = oi.arity.val ∧ Loader.Kinds d ins oi.spec
  loader : beam.validate.check_loader_shape d ins = ok (.Ok ())

/-- A source operand in range resolves. `Loader.srcOk_of` asks for exactly one converted literal per
module literal; `ProjWith` only gives a converted literal at every module literal's index. -/
private theorem srcOk {link : Linkage} {m d : BeamModule} {lits : List (Option FullVal)}
    {ctx : Context}
    (hctx : moduleContext link m lits = some ctx) (hm : m = stripReflection d)
    (atomsIn : ∀ a ∈ m.atoms.val, a ∈ link.names)
    (litsTotal : ∀ i, i < m.literals.val.length → ∃ v, lits[i]? = some (some v))
    {defined : Slice Bool} {a : BeamArg} (src : IsSource a) (rng : ArgInRange d defined a) :
    Loader.SrcOk ctx a := by
  obtain ⟨hlink, hmod, hlit, _⟩ := Loader.context_eq hctx
  subst hm
  unfold Loader.SrcOk Context.src
  rw [hlink, hmod, hlit]
  cases a with
  | LiteralInt _ => simp [source, register, immediate]
  | BigInt b =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (signedBytes_isSome (bytes := b.val) rng)
    simp [source, register, immediate, hv]
  | Atom i =>
    have hi : i.val < (stripReflection d).atoms.val.length := rng
    obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp (atomId_isSome atomsIn hi)
    simp [source, register, immediate, hid]
  | XReg r => simp [source, register, show r.val < 1024 from rng]
  | YReg r => simp [source, register, show r.val < 1024 from rng]
  | TypedReg r isY t => cases isY <;> simp [source, register, show r.val < 1024 from rng]
  | LiteralRef i =>
    have hi : i.val < (stripReflection d).literals.val.length := rng
    obtain ⟨v, hv⟩ := litsTotal i.val hi
    simp [source, register, immediate, hv]
  | FloatBits _ => simp [source, register, immediate]
  | Nil => simp [source, register, immediate]
  | Char _ => simp [source, register, immediate]
  | _ => exact False.elim src

/-- The items of an operand list the validator accepted are in range. -/
private theorem items_in_range {d : BeamModule} {defined : Slice Bool} {ins : BeamInstr} {r : Unit}
    (h : beam.validate.check_args_ranges d defined (alloc.vec.Vec.deref ins.args) 0#u32 = ok (.Ok r))
    {l : alloc.vec.Vec BeamArg} (mem : .List l ∈ ins.args.val) :
    ∀ a ∈ l.val, ArgInRange d defined a := by
  unfold beam.validate.check_args_ranges at h
  obtain ⟨err, run, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  cases err with
  | some ce => simp at h
  | none =>
    have mem' : .List l ∈ (alloc.vec.Vec.deref ins.args).val := by simpa using mem
    obtain ⟨j, hj, found⟩ := List.getElem_of_mem mem'
    have accepted := check_args_ranges_loop_none _ none 0#usize rfl run j hj (by simp)
    rw [found] at accepted
    exact check_arg_ranges_list_items accepted

/-- The operand facts of an instruction of a decoded module. -/
theorem operands_of_decoded {link : Linkage} {m d : BeamModule} {bytes : Slice U8}
    (hd : beam.decode_module bytes = ok (.Ok d)) (hm : m = stripReflection d)
    (atomsIn : ∀ a ∈ m.atoms.val, a ∈ link.names) {lits : List (Option FullVal)}
    (litsTotal : ∀ i, i < m.literals.val.length → ∃ v, lits[i]? = some (some v)) {ctx : Context}
    (hctx : moduleContext link m lits = some ctx) {ins : BeamInstr} (mem : ins ∈ m.code.val) :
    Operands ctx d ins := by
  have code : m.code = d.code := by rw [hm]; rfl
  have atoms : m.atoms = d.atoms := by rw [hm]; rfl
  obtain ⟨dv, hl, ops⟩ := decode_module_operands hd
  have hops := ops ins (by rw [← code]; exact mem)
  obtain ⟨⟨r, hr⟩, loader⟩ := check_instr_operands_parts hops
  have rng : ∀ a ∈ ins.args.val, ArgInRange d (alloc.vec.Vec.deref dv) a := by
    intro a am; exact check_args_ranges_all hr a (by simpa using am)
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts hops
  refine ⟨fun a am src => srcOk hctx hm atomsIn litsTotal src (rng a am),
    fun l lm a am src => srcOk hctx hm atomsIn litsTotal src (items_in_range hr lm a am),
    fun a am reg => Loader.regOk_of reg (rng a am),
    fun l lm nz => Loader.labelOk_of hctx code hl
      (fun i im => check_instr_operands_arity (ops i im)) nz (rng _ lm),
    fun i im => Loader.atomOk_of hctx atoms (by rw [← atoms]; exact atomsIn) (rng _ im),
    ⟨oi, hoi, len, ?_⟩, loader⟩
  intro j hj
  obtain ⟨ha, k⟩ := kinds j hj
  exact ⟨by simpa using ha, by simpa using k⟩

namespace Operands

variable {ctx : Context} {d : BeamModule} {ins : BeamInstr}

/-- The operand count and kinds of an opcode whose table entry is known. -/
theorem entry (o : Operands ctx d ins) {X : U32} {oi : beam.opcodes.OpInfo}
    (hX : ins.opcode.val = X.val) (h0 : beam.opcodes.op_info X = ok (some oi)) :
    ins.args.val.length = oi.arity.val ∧ Loader.Kinds d ins oi.spec := by
  obtain ⟨oi', hoi, len, kinds⟩ := o.info
  cases Loader.entry_of hoi hX h0
  exact ⟨len, kinds⟩

/-- The operands `[fail, src]` of a one-source test. -/
theorem ls (o : Operands ctx d ins) {X : U32} {nm : Str} (hX : ins.opcode.val = X.val)
    (h0 : beam.opcodes.op_info X =
      ok (some { «name» := nm, arity := 2#u8, spec := toStr "LS", obsolete := false })) :
    ∃ l s, ins.args.val = [.Label l, s] ∧ IsSource s := by
  obtain ⟨len, kinds⟩ := o.entry hX h0
  exact shape_LS (by simpa using len) kinds

/-- The fail label of a type test the validator lists is nonzero and resolves. -/
theorem testLabel (o : Operands ctx d ins) (mem : ins.opcode.val ∈ Fragment.typeTestOps) {l : U32}
    {rest : List BeamArg} (args : ins.args.val = .Label l :: rest) : Loader.LabelOk ctx (.Label l) := by
  obtain ⟨_, _, _, _, ptt, _⟩ := check_loader_shape_parts o.loader
  exact o.label l (by simp [args])
    (type_test_fail_label_ok_true ptt (is_type_test_of mem) l (by simp [args]))

end Operands

/-! ### `lowerSource` on the extended decoders -/

theorem lowerSource_of_guard {ctx : Context} {pc : Nat} {ins : BeamInstr}
    (h : (LiftGuard.decodeTypeGuard ctx ins).isSome) : (LiftGuard.lowerSource ctx pc ins).isSome := by
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp h
  cases hl : lowerInstruction ctx pc ins <;> simp [LiftGuard.lowerSource, hl, hg]

theorem lowerSource_of_data {ctx : Context} {pc : Nat} {ins : BeamInstr}
    (h : (LiftGuard.decodeData ctx ins).isSome) : (LiftGuard.lowerSource ctx pc ins).isSome := by
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp h
  cases hl : lowerInstruction ctx pc ins with
  | some _ => simp [LiftGuard.lowerSource, hl]
  | none => cases ht : LiftGuard.decodeTypeGuard ctx ins <;> simp [LiftGuard.lowerSource, hl, ht, hg]

/-! ### Tuples and lists -/

/-- `put_list` 69 `Head Tail Dst`. -/
theorem proj_putList : ProjOk ⟨69, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  have op69 : ins.opcode.val = 69 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 69#u32) (by rw [op69]; rfl) opInfo_69
  obtain ⟨a, b, c, args⟩ := Loader.len3 (by simpa using len)
  have ka := kind_source (Loader.kindAt spec_SSD kinds 0 (by simp) _ rfl a (by simp [args]))
  have kb := kind_source (Loader.kindAt spec_SSD kinds 1 (by simp) _ rfl b (by simp [args]))
  have kc := Loader.kind_dest (Loader.kindAt spec_SSD kinds 2 (by simp) _ rfl c (by simp [args]))
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source a (by simp [args]) ka)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (o.source b (by simp [args]) kb)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (o.dest c (by simp [args]) kc)
  exact lowerSource_of_data (by simp [LiftGuard.decodeData, op69, args, hx, hy, hz])

/-- `get_list` 65 `Src Head Tail`. -/
theorem proj_getList : ProjOk ⟨65, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  have op65 : ins.opcode.val = 65 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 65#u32) (by rw [op65]; rfl) opInfo_65
  obtain ⟨a, b, c, args⟩ := Loader.len3 (by simpa using len)
  have ka := kind_source (Loader.kindAt spec_SDD kinds 0 (by simp) _ rfl a (by simp [args]))
  have kb := Loader.kind_dest (Loader.kindAt spec_SDD kinds 1 (by simp) _ rfl b (by simp [args]))
  have kc := Loader.kind_dest (Loader.kindAt spec_SDD kinds 2 (by simp) _ rfl c (by simp [args]))
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source a (by simp [args]) ka)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (o.dest b (by simp [args]) kb)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (o.dest c (by simp [args]) kc)
  exact lowerSource_of_data (by simp [LiftGuard.decodeData, op65, args, hx, hy, hz])

/-- `get_tuple_element` 66 `Src Index Dst`. -/
theorem proj_getTupleElement : ProjOk ⟨66, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  have op66 : ins.opcode.val = 66 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 66#u32) (by rw [op66]; rfl) opInfo_66
  obtain ⟨a, b, c, args⟩ := Loader.len3 (by simpa using len)
  have ka := kind_source (Loader.kindAt spec_SUD kinds 0 (by simp) _ rfl a (by simp [args]))
  obtain ⟨n, rfl⟩ := kind_unsigned (Loader.kindAt spec_SUD kinds 1 (by simp) _ rfl b (by simp [args]))
  have kc := Loader.kind_dest (Loader.kindAt spec_SUD kinds 2 (by simp) _ rfl c (by simp [args]))
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source a (by simp [args]) ka)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (o.dest c (by simp [args]) kc)
  exact Loader.lowerSource_of_lowerInstruction (by simp [lowerInstruction, op66, args, lowerSingle, hx, hz])

/-- `get_hd` 162 and `get_tl` 163 `Src Dst`. -/
theorem proj_getHdTl {n : Nat} (which : n = 162 ∨ n = 163) : ProjOk ⟨n, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  have opn : ins.opcode.val = n := op
  obtain ⟨len, kinds⟩ : ins.args.val.length = 2 ∧ Loader.Kinds d ins (toStr "SD") := by
    rcases which with rfl | rfl
    · obtain ⟨len, kinds⟩ := o.entry (X := 162#u32) (by rw [opn]; rfl) opInfo_162
      exact ⟨by simpa using len, kinds⟩
    · obtain ⟨len, kinds⟩ := o.entry (X := 163#u32) (by rw [opn]; rfl) opInfo_163
      exact ⟨by simpa using len, kinds⟩
  obtain ⟨a, b, args⟩ := Loader.len2 len
  have ka := kind_source (Loader.kindAt spec_SD kinds 0 (by simp) _ rfl a (by simp [args]))
  have kb := Loader.kind_dest (Loader.kindAt spec_SD kinds 1 (by simp) _ rfl b (by simp [args]))
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source a (by simp [args]) ka)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (o.dest b (by simp [args]) kb)
  apply Loader.lowerSource_of_lowerInstruction
  rcases which with rfl | rfl <;> simp [lowerInstruction, opn, args, lowerSingle, hx, hz]

private theorem mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → ∃ ys, l.mapM f = some ys
  | [], _ => ⟨[], by simp⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (by simp))
    obtain ⟨ys, hys⟩ := mapM_some (l := xs) fun a m => h a (by simp [m])
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

/-- `put_tuple2` 164 `Dst Elements`. -/
theorem proj_putTuple2 : ProjOk ⟨164, putTupleShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  have op164 : ins.opcode.val = 164 := op
  obtain ⟨len, kinds⟩ := o.entry (X := 164#u32) (by rw [op164]; rfl) opInfo_164
  obtain ⟨a, b, args⟩ := Loader.len2 (by simpa using len)
  have ka := Loader.kind_dest (Loader.kindAt spec_Dl kinds 0 (by simp) _ rfl a (by simp [args]))
  obtain ⟨values, rfl⟩ := kind_list (Loader.kindAt spec_Dl kinds 1 (by simp) _ rfl b (by simp [args]))
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (o.dest a (by simp [args]) ka)
  obtain ⟨vs, hvs⟩ := mapM_some (f := ctx.src) (l := values.val) fun v vm =>
    o.item values (by simp [args]) v vm (shape a values args v vm)
  exact Loader.lowerSource_of_lowerInstruction (by simp [lowerInstruction, op164, args, lowerSingle, hz, hvs])

/-! ### Type tests -/

/-- The type tests with one source operand: `is_integer`, `is_float`, `is_number`, `is_pid`,
`is_reference`, `is_port`, `is_binary`, `is_list`, `is_function`, `is_boolean`, `is_bitstr`. -/
def typeTestOpcodes : List Nat := [45, 46, 47, 49, 50, 51, 53, 55, 77, 114, 129]

theorem proj_typeTest {n : Nat} (mem : n ∈ typeTestOpcodes) : ProjOk ⟨n, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = n := op
  simp only [typeTestOpcodes, List.mem_cons, List.not_mem_nil, or_false] at mem
  have listed : ins.opcode.val ∈ Fragment.typeTestOps := by
    rw [op]
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Fragment.typeTestOps]
  refine Loader.typeTest_lowers ?_ listed
  have finish : ∀ {l s}, ins.args.val = [.Label l, s] → IsSource s →
      Loader.LabelOk ctx (.Label l) ∧ Loader.SrcOk ctx s := fun args src =>
    ⟨o.testLabel listed args, o.source _ (by simp [args]) src⟩
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨l, s, args, src⟩ := o.ls (X := 45#u32) (by rw [op]; rfl) opInfo_45
    simp only [Loader.typeTestShape, op, args]; exact finish args src
  · obtain ⟨l, s, args, src⟩ := o.ls (X := 46#u32) (by rw [op]; rfl) opInfo_46
    simp only [Loader.typeTestShape, op, args]; exact finish args src
  · obtain ⟨l, s, args, src⟩ := o.ls (X := 47#u32) (by rw [op]; rfl) opInfo_47
    simp only [Loader.typeTestShape, op, args]; exact finish args src
  · obtain ⟨l, s, args, src⟩ := o.ls (X := 49#u32) (by rw [op]; rfl) opInfo_49
    simp only [Loader.typeTestShape, op, args]; exact finish args src
  · obtain ⟨l, s, args, src⟩ := o.ls (X := 50#u32) (by rw [op]; rfl) opInfo_50
    simp only [Loader.typeTestShape, op, args]; exact finish args src
  · obtain ⟨l, s, args, src⟩ := o.ls (X := 51#u32) (by rw [op]; rfl) opInfo_51
    simp only [Loader.typeTestShape, op, args]; exact finish args src
  · obtain ⟨l, s, args, src⟩ := o.ls (X := 53#u32) (by rw [op]; rfl) opInfo_53
    simp only [Loader.typeTestShape, op, args]; exact finish args src
  · obtain ⟨l, s, args, src⟩ := o.ls (X := 55#u32) (by rw [op]; rfl) opInfo_55
    simp only [Loader.typeTestShape, op, args]; exact finish args src
  · obtain ⟨l, s, args, src⟩ := o.ls (X := 77#u32) (by rw [op]; rfl) opInfo_77
    simp only [Loader.typeTestShape, op, args]; exact finish args src
  · obtain ⟨l, s, args, src⟩ := o.ls (X := 114#u32) (by rw [op]; rfl) opInfo_114
    simp only [Loader.typeTestShape, op, args]; exact finish args src
  · obtain ⟨l, s, args, src⟩ := o.ls (X := 129#u32) (by rw [op]; rfl) opInfo_129
    simp only [Loader.typeTestShape, op, args]; exact finish args src

/-- `is_tagged_tuple` 159 `Fail Src Arity Atom`. -/
theorem proj_isTaggedTuple : ProjOk ⟨159, anyShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op _ pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  have op159 : ins.opcode.val = 159 := op
  have listed : ins.opcode.val ∈ Fragment.typeTestOps := by simp [op159, Fragment.typeTestOps]
  obtain ⟨len, kinds⟩ := o.entry (X := 159#u32) (by rw [op159]; rfl) opInfo_159
  obtain ⟨l, s, v, tag, args, src⟩ := shape_LSUA (by simpa using len) kinds
  obtain ⟨p159, _⟩ := check_loader_shape_parts o.loader
  refine Loader.typeTest_lowers ?_ listed
  simp only [Loader.typeTestShape, op159, args]
  exact ⟨o.testLabel listed args, o.source s (by simp [args]) src,
    tagged_tuple_arity_ok_true p159 op159 v (by simp [args]), o.atom tag (by simp [args])⟩

/-- A resolved nonzero label is a fail target. -/
private theorem failTarget_of {ctx : Context} {l : U32} (nz : l.val ≠ 0)
    (h : Loader.LabelOk ctx (.Label l)) : ∃ t, ctx.failTarget (.Label l) = some (some t) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
  simp only [Context.jumpTarget, nz, ↓reduceIte] at ht
  exact ⟨t, by simp [Context.failTarget, nz, ht]⟩

/-- `is_atom` 48, `is_nil` 52, `is_nonempty_list` 56 and `is_tuple` 57 `Fail Src`, which the extended
guard decoder lowers. -/
theorem proj_guard {n : Nat} (which : n = 48 ∨ n = 52 ∨ n = 56 ∨ n = 57) : ProjOk ⟨n, failShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  replace op : ins.opcode.val = n := op
  replace shape : failShape ins := shape
  obtain ⟨l, s, args, src⟩ : ∃ l s, ins.args.val = [.Label l, s] ∧ IsSource s := by
    rcases which with rfl | rfl | rfl | rfl
    · exact o.ls (X := 48#u32) (by rw [op]; rfl) opInfo_48
    · exact o.ls (X := 52#u32) (by rw [op]; rfl) opInfo_52
    · exact o.ls (X := 56#u32) (by rw [op]; rfl) opInfo_56
    · exact o.ls (X := 57#u32) (by rw [op]; rfl) opInfo_57
  have nz := shape l (by simp [args])
  obtain ⟨t, ht⟩ := failTarget_of nz (o.label l (by simp [args]) nz)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source s (by simp [args]) src)
  apply lowerSource_of_guard
  rcases which with rfl | rfl | rfl | rfl <;>
    simp [LiftGuard.decodeTypeGuard, decodeTypeGuardKind, op, args, ht, hx]

theorem proj_testArity : ProjOk ⟨58, testArityShape⟩ := by
  intro link m d bytes hd hm atomsIn _ lits litsTotal ctx hctx i ins insAt op shape pc _
  have o := operands_of_decoded hd hm atomsIn litsTotal hctx (List.mem_of_getElem? insAt)
  have op58 : ins.opcode.val = 58 := op
  replace shape : testArityShape ins := shape
  obtain ⟨len, kinds⟩ := o.entry (X := 58#u32) (by rw [op58]; rfl) opInfo_58
  obtain ⟨a, s, c, args⟩ := Loader.len3 (by simpa using len)
  obtain ⟨l, rfl⟩ := kind_label (Loader.kindAt spec_LSU kinds 0 (by simp) _ rfl a (by simp [args]))
  have src := kind_source (Loader.kindAt spec_LSU kinds 1 (by simp) _ rfl s (by simp [args]))
  obtain ⟨n, rfl⟩ := kind_unsigned (Loader.kindAt spec_LSU kinds 2 (by simp) _ rfl c (by simp [args]))
  have nz := shape.1 l (by simp [args])
  have fits := shape.2 n (by simp [args])
  obtain ⟨t, ht⟩ := failTarget_of nz (o.label l (by simp [args]) nz)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (o.source s (by simp [args]) src)
  apply lowerSource_of_guard
  simp [LiftGuard.decodeTypeGuard, decodeTypeGuardKind, op58, args, fits, ht, hx]

/-! ### The certified build -/

/-- **The projection of every data and test opcode.** -/
theorem projects_wide : ∀ n ∈ wideOpcodes, ProjOk ⟨n, wideShape n⟩ := by
  intro n mem
  simp only [wideOpcodes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_guard (.inl rfl)
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_guard (.inr (.inl rfl))
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_guard (.inr (.inr (.inl rfl)))
  · exact proj_guard (.inr (.inr (.inr rfl)))
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_typeTest (by simp [typeTestOpcodes])
  · exact proj_testArity
  · exact proj_isTaggedTuple
  · exact proj_getList
  · exact proj_getTupleElement
  · exact proj_putList
  · exact proj_getHdTl (.inl rfl)
  · exact proj_getHdTl (.inr rfl)
  · exact proj_putTuple2

/-- Every instruction the certified build accepts has a proved projection. -/
theorem projects_certified {ins : BeamInstr} (h : Certified ins) : Projects ins := by
  rcases h with ⟨spec, mem, op, shape, _⟩ | ⟨mem, shape⟩
  · exact ⟨spec, projects_all spec mem, op, shape⟩
  · exact ⟨⟨ins.opcode.val, wideShape ins.opcode.val⟩, projects_wide _ (wide_val mem), rfl, shape⟩

/-- **`DECODE-PROJ` in the certified build**: `check_narrow` (`first_wide_module`,
`first_untabled_module`) gives the narrow check's table facts, so the reference front end projects
every program the certified build compiles. -/
theorem CompileSpec.sourceProjects {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st)
    {link : Linkage} (linked : link.names = st.core.atom_table.val)
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    (prepared : BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan))
    (inFragment : ∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment link m (moduleLiterals link st.beam.modules.val i))
    (litsTotal : ∀ k m, st.beam.modules.val[k]? = some m → ∀ i, i < m.literals.val.length →
      ∃ v, (moduleLiterals link st.beam.modules.val k)[i]? = some (some v)) :
    ∃ raw names, LiftSourceNames.projectModules link plan
      (moduleLiterals link st.beam.modules.val) = some (raw, names) := by
  have h := compiled.narrow
  rw [(CertMode.certified (mode := bm))] at h
  obtain ⟨⟨narrow, _, _, _⟩, _, t, ht, tge, -⟩ := Narrow.check_narrow_ok' h
  have untabled := first_untabled_module_ok ht tge
  refine sourceProjects_narrow compiled linked prepared inFragment
    (fun m mem => ?_)
    (fun m mem ins inside => projects_certified (Narrow.CompileSpec.f0Instr compiled m mem ins inside)) litsTotal (fun i j m m' hm hm' same => ?_)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    exact (untabled i hi).1
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hm
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hm'
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact absurd same.symm ((untabled i hi).2 j hj lt)
    · exact eq
    · exact absurd same ((untabled j hj).2 i hi gt)

end BeamcProofs.Top.DecodeProj

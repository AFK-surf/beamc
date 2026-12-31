/-
`FRAGMENT-DECIDE`, second batch: in the certified build, `validate::check_fragment` also checks
the operand shapes of the groups `F3` floats, `F4` tuples and records, `F5` bit syntax,
`S2` `bs_start_match4`, `S3` bit-syntax flags, `S4` `bs_create_bin` and `S5` `bs_match`
(`fragment_shape_ok`, `crates/beamc-core/src/beam/validate.rs`). With the operand kinds and
ranges `validate_module` checks, an accepted instruction of these groups lowers under the
reference front end (`GroupLowers`).
-/
import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LoaderShapeDecode
import BeamcProofs.Frontend.FragmentCheck
import BeamcProofs.Top.FragmentFlags

namespace BeamcProofs.Top.Loader

open Aeneas Aeneas.Std Result beamc_core beam
open BeamcProofs.Spec FullMachine
open BeamcProofs.Frontend
open BeamcProofs.Sim.BeamToSsa
open private lowerSingle lowerFloat noFail floatOp lowerComparison lowerBits lowerStructured
  lowerBitsExtra lowerRecords lowerFrameAndTypes from BeamcProofs.Frontend.DecodeInstructions

/-! ### Operand kinds -/

theorem kind_freg {m : BeamModule} {op : U16} {a : BeamArg}
    (h : beam.validate.operand_kind_ok m op 70#u8 a = ok true) : ∃ r, a = .FReg r := by
  unfold beam.validate.operand_kind_ok at h
  cases a
  all_goals first
    | exact ⟨_, rfl⟩
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)

theorem kind_general {m : BeamModule} {op : U16} {a : BeamArg}
    (h : beam.validate.operand_kind_ok m op 71#u8 a = ok true) :
    (∃ r, a = .FReg r) ∨ IsSource a := by
  unfold beam.validate.operand_kind_ok at h
  cases a
  all_goals first
    | exact .inl ⟨_, rfl⟩
    | exact .inr trivial
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)
    | (exfalso
       change (do let b ← ok false; if b then ok true else beam.validate.is_source _) = ok true at h
       simp [beam.validate.is_source, beam.is_source_arg] at h)
    | (exfalso; simp [beam.validate.is_source, beam.is_source_arg] at h; done)

/-! ### The table entries -/

private theorem lookupOp (op : U32) (index : Usize) (info : beam.opcodes.OpInfo)
    (nonzero : op ≠ 0#u32) (supported : ¬op > beam.opcodes.MAX_GENERIC_OPCODE)
    (cast : UScalar.cast .Usize op = index)
    (read : Array.index_usize beam.opcodes.OPCODES index = ok info) :
    beam.opcodes.op_info op = ok (some info) := by
  rw [beam.opcodes.op_info, ite_eq_right nonzero, ite_eq_right supported, cast]
  change Aeneas.Std.bind (ok index) _ = _
  rw [bind_ok, read, bind_ok]

set_option maxRecDepth 4096 in
theorem opInfo_96 : beam.opcodes.op_info 96#u32 = ok (some
    { «name» := toStr "fmove", arity := 2#u8, spec := toStr "GG", obsolete := false }) := by
  apply lookupOp _ 96#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_97 : beam.opcodes.op_info 97#u32 = ok (some
    { «name» := toStr "fconv", arity := 2#u8, spec := toStr "SF", obsolete := false }) := by
  apply lookupOp _ 97#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_98 : beam.opcodes.op_info 98#u32 = ok (some
    { «name» := toStr "fadd", arity := 4#u8, spec := toStr "LFFF", obsolete := false }) := by
  apply lookupOp _ 98#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_99 : beam.opcodes.op_info 99#u32 = ok (some
    { «name» := toStr "fsub", arity := 4#u8, spec := toStr "LFFF", obsolete := false }) := by
  apply lookupOp _ 99#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_100 : beam.opcodes.op_info 100#u32 = ok (some
    { «name» := toStr "fmul", arity := 4#u8, spec := toStr "LFFF", obsolete := false }) := by
  apply lookupOp _ 100#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_101 : beam.opcodes.op_info 101#u32 = ok (some
    { «name» := toStr "fdiv", arity := 4#u8, spec := toStr "LFFF", obsolete := false }) := by
  apply lookupOp _ 101#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_102 : beam.opcodes.op_info 102#u32 = ok (some
    { «name» := toStr "fnegate", arity := 3#u8, spec := toStr "LFF", obsolete := false }) := by
  apply lookupOp _ 102#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

theorem spec_GG : (toStr "GG").val = [71#u8, 71#u8] := by first | rfl | decide +kernel
theorem spec_SF : (toStr "SF").val = [83#u8, 70#u8] := by first | rfl | decide +kernel
theorem spec_LFFF : (toStr "LFFF").val = [76#u8, 70#u8, 70#u8, 70#u8] := by
  first | rfl | decide +kernel
theorem spec_LFF : (toStr "LFF").val = [76#u8, 70#u8, 70#u8] := by first | rfl | decide +kernel

/-! ### What `fragment_shape_ok` says of one instruction -/

private theorem vec_some {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨hi, rfl⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok h
  exact List.getElem?_eq_getElem hi

/-- `fragment_shape_ok` on an instruction of opcode `op` runs `k` on its operands. The opcode
tests before `op`'s are false (`decide`). -/
private theorem shape_step {m : BeamModule} {ins : BeamInstr} {op : U16}
    (hop : ins.opcode = op) (h : beam.validate.fragment_shape_ok m ins = ok true) :
    beam.validate.fragment_shape_ok m { ins with opcode := op } = ok true := by
  cases ins; cases hop; exact h

theorem no_fail_true {a : BeamArg} (h : beam.validate.no_fail a = ok true) :
    ∃ l : U32, a = .Label l ∧ l.val = 0 := by
  unfold beam.validate.no_fail at h
  split at h
  all_goals first
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)
    | (split at h
       · exact ⟨_, rfl, by first | rfl | simp_all | decide⟩
       · exfalso; have h2 : false = true := Result.ok_injective h; cases h2)

theorem fmove_ok_true {s d : BeamArg} (h : beam.validate.fmove_ok s d = ok true) :
    (∃ r, s = .FReg r ∧ IsReg d) ∨ (∃ r, d = .FReg r ∧ (IsReg s ∨ ∃ i, s = .LiteralRef i)) := by
  cases s <;> cases d <;>
    (try simp only [beam.validate.fmove_ok, beam.validate.is_reg, bind_ok,
      Bool.false_eq_true, ↓reduceIte] at h)
  all_goals first
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)
    | (left; refine ⟨_, rfl, ?_⟩; first | exact True.intro | (simp [Frontend.IsReg]; done) | trivial)
    | (right; refine ⟨_, rfl, Or.inl ?_⟩; first | exact True.intro | (simp [Frontend.IsReg]; done) | trivial)
    | (right; exact ⟨_, rfl, .inr ⟨_, rfl⟩⟩)
    | (exfalso
       simp only [beam.validate.is_reg, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
       have h2 : false = true := Result.ok_injective h
       cases h2)

/-- The operand list at index `j` of an instruction whose operands are known. -/
private theorem arg_eq {ins : BeamInstr} {args : List BeamArg} (hargs : ins.args.val = args)
    {i : Usize} {x : BeamArg}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamArg) ins.args i = ok x) :
    args[i.val]? = some x := by
  rw [← hargs]; exact vec_some h

/-- `fragment_shape_ok` of `fmove`. -/
theorem shape_fmove {m : BeamModule} {ins : BeamInstr} {s d : BeamArg}
    (hop : ins.opcode.val = 96) (hargs : ins.args.val = [s, d])
    (h : beam.validate.fragment_shape_ok m ins = ok true) :
    beam.validate.fmove_ok s d = ok true := by
  have e : ins.opcode = 96#u16 := UScalar.eq_of_val_eq hop
  unfold beam.validate.fragment_shape_ok at h
  simp only [e, beam.opcodes.OP_FMOVE, ↓reduceIte] at h
  obtain ⟨a, ha, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
  have ea := arg_eq hargs ha
  have eb := arg_eq hargs hb
  simp at ea eb
  subst ea; subst eb
  exact h

/-- `fragment_shape_ok` of the float arithmetic: no failure label. -/
theorem shape_farith {m : BeamModule} {ins : BeamInstr} {f : BeamArg} {rest : List BeamArg}
    (hop : ins.opcode.val = 98 ∨ ins.opcode.val = 99 ∨ ins.opcode.val = 100 ∨
      ins.opcode.val = 101 ∨ ins.opcode.val = 102)
    (hargs : ins.args.val = f :: rest)
    (h : beam.validate.fragment_shape_ok m ins = ok true) :
    beam.validate.no_fail f = ok true := by
  unfold beam.validate.fragment_shape_ok at h
  rcases hop with e | e | e | e | e
  all_goals
    first
      | rw [show ins.opcode = 98#u16 from UScalar.eq_of_val_eq e] at h
      | rw [show ins.opcode = 99#u16 from UScalar.eq_of_val_eq e] at h
      | rw [show ins.opcode = 100#u16 from UScalar.eq_of_val_eq e] at h
      | rw [show ins.opcode = 101#u16 from UScalar.eq_of_val_eq e] at h
      | rw [show ins.opcode = 102#u16 from UScalar.eq_of_val_eq e] at h
    simp (config := { decide := true }) only [beam.opcodes.OP_FMOVE, beam.opcodes.OP_FADD,
      beam.opcodes.OP_FSUB, beam.opcodes.OP_FMUL, beam.opcodes.OP_FDIV,
      beam.opcodes.OP_FNEGATE, ↓reduceIte] at h
    obtain ⟨a, ha, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
    have ea := arg_eq hargs ha
    simp at ea
    subst ea
    exact h

/-! ### `F3` floats -/

private theorem reg_some {d : BeamModule} {dv : Slice Bool} {a : BeamArg} (h : IsReg a)
    (hr : ArgInRange d dv a) : ∃ n, Frontend.register a = some n := by
  cases a <;> simp_all [IsReg, ArgInRange, Frontend.register]

private theorem freg_none {a : BeamArg} (h : IsReg a) : Frontend.floatRegister a = none := by
  cases a <;> simp_all [IsReg, Frontend.floatRegister]

private theorem src_isSome_of {ctx : Frontend.Context} {a : BeamArg} (h : SrcOk ctx a) :
    ∃ v, ctx.src a = some v := Option.isSome_iff_exists.mp h

set_option maxHeartbeats 800000 in
theorem float_lowers {link : Frontend.Linkage} {m d : BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context} {pc : Nat} {ins : BeamInstr}
    {dv : alloc.vec.Vec Bool}
    (hctx : Frontend.moduleContext link m literals = some ctx)
    (hatoms : m.atoms = d.atoms) (hlits : m.literals = d.literals)
    (atomsIn : ∀ a ∈ d.atoms.val, a ∈ link.names)
    (litLen : literals.length = d.literals.val.length) (litSome : ∀ x ∈ literals, x.isSome)
    (hops : beam.validate.check_instr_operands d (alloc.vec.Vec.deref dv) ins = ok (.Ok ()))
    (hshape : beam.validate.fragment_shape_ok m ins = ok true)
    (mem : ins.opcode.val ∈ Fragment.floatOps) :
    (LiftGuard.lowerSource ctx pc ins).isSome := by
  apply lowerSource_of_lowerInstruction
  obtain ⟨⟨r, hr⟩, _⟩ := check_instr_operands_parts hops
  have rng : ∀ a ∈ ins.args.val, ArgInRange d (alloc.vec.Vec.deref dv) a := by
    intro a am; exact check_args_ranges_all hr a (by simpa using am)
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts hops
  have kinds' : Kinds d ins oi.spec := by
    intro j hj
    obtain ⟨ha, k⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using k⟩
  have src := fun {a : BeamArg} (s : IsSource a) (am : a ∈ ins.args.val) =>
    srcOk_of hctx hatoms hlits atomsIn litLen litSome s (rng a am)
  have freg : ∀ r, BeamArg.FReg r ∈ ins.args.val → r.val < 1024 := fun r am => rng _ am
  simp only [Fragment.floatOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases ins with ⟨opcode, args⟩
  simp only at *
  rcases mem with op | op | op | op | op | op | op
  · -- `fmove` 96
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 96#u32) (by rw [op]; rfl) opInfo_96
    obtain ⟨a0, a1, hargs⟩ := len2 (by simpa using len)
    have fm := shape_fmove (ins := ⟨opcode, args⟩) op hargs hshape
    rw [hargs] at freg rng src
    rcases fmove_ok_true fm with ⟨fr, rfl, dreg⟩ | ⟨fr, rfl, sreg | ⟨i, rfl⟩⟩
    · have hf := freg fr (by simp)
      obtain ⟨n, hn⟩ := reg_some dreg (rng a1 (by simp))
      have hnone := freg_none dreg
      cases a1 <;> (try exact (dreg : False).elim) <;>
        simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
          lowerStructured, lowerFloat, Frontend.floatRegister, hf, hn]
    · have hf := freg fr (by simp)
      have hs := rng a0 (by simp)
      obtain ⟨v, hv⟩ := src_isSome_of (src (a := a0) (by cases a0 <;> simp_all [IsReg, IsSource]) (by simp))
      cases a0 <;> (try exact (sreg : False).elim) <;>
        simp_all [Frontend.lowerInstruction, lowerSingle, lowerComparison, lowerBits,
          lowerStructured, lowerFloat, Frontend.floatRegister, Frontend.register]
    · have hf := freg fr (by simp)
      obtain ⟨v, hv⟩ := src_isSome_of (src (a := .LiteralRef i) trivial (by simp))
      simp_all [Frontend.lowerInstruction, lowerSingle, lowerComparison, lowerBits,
        lowerStructured, lowerFloat, Frontend.floatRegister, Frontend.register]
  · -- `fconv` 97
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 97#u32) (by rw [op]; rfl) opInfo_97
    obtain ⟨a0, a1, hargs⟩ := len2 (by simpa using len)
    have s0 := kind_source (kindAt spec_SF kinds' 0 (by simp) _ rfl a0 (by simp [hargs]))
    obtain ⟨fr, rfl⟩ := kind_freg (kindAt spec_SF kinds' 1 (by simp) _ rfl a1 (by simp [hargs]))
    rw [hargs] at freg src
    have hf := freg fr (by simp)
    obtain ⟨v, hv⟩ := src_isSome_of (src s0 (by simp))
    cases a0 <;> (try exact (s0 : False).elim) <;>
      simp [Frontend.lowerInstruction, op, lowerSingle, lowerComparison, lowerBits,
        lowerStructured, lowerFloat, Frontend.floatRegister, hargs, hf, hv]
  · -- float arithmetic 98
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 98#u32) (by rw [op]; rfl) opInfo_98
    obtain ⟨a0, a1, a2, a3, hargs⟩ := len4 (by simpa using len)
    obtain ⟨l, rfl, hl⟩ := no_fail_true (shape_farith (ins := ⟨opcode, args⟩) (.inl op) hargs hshape)
    obtain ⟨f1, rfl⟩ := kind_freg (kindAt spec_LFFF kinds' 1 (by simp) _ rfl a1 (by simp [hargs]))
    obtain ⟨f2, rfl⟩ := kind_freg (kindAt spec_LFFF kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
    obtain ⟨f3, rfl⟩ := kind_freg (kindAt spec_LFFF kinds' 3 (by simp) _ rfl a3 (by simp [hargs]))
    rw [hargs] at freg
    have h1 := freg f1 (by simp)
    have h2 := freg f2 (by simp)
    have h3 := freg f3 (by simp)
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, Frontend.floatRegister, floatOp, noFail, hl, h1, h2, h3]
  · -- float arithmetic 99
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 99#u32) (by rw [op]; rfl) opInfo_99
    obtain ⟨a0, a1, a2, a3, hargs⟩ := len4 (by simpa using len)
    obtain ⟨l, rfl, hl⟩ := no_fail_true (shape_farith (ins := ⟨opcode, args⟩) (.inr (.inl op)) hargs hshape)
    obtain ⟨f1, rfl⟩ := kind_freg (kindAt spec_LFFF kinds' 1 (by simp) _ rfl a1 (by simp [hargs]))
    obtain ⟨f2, rfl⟩ := kind_freg (kindAt spec_LFFF kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
    obtain ⟨f3, rfl⟩ := kind_freg (kindAt spec_LFFF kinds' 3 (by simp) _ rfl a3 (by simp [hargs]))
    rw [hargs] at freg
    have h1 := freg f1 (by simp)
    have h2 := freg f2 (by simp)
    have h3 := freg f3 (by simp)
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, Frontend.floatRegister, floatOp, noFail, hl, h1, h2, h3]
  · -- float arithmetic 100
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 100#u32) (by rw [op]; rfl) opInfo_100
    obtain ⟨a0, a1, a2, a3, hargs⟩ := len4 (by simpa using len)
    obtain ⟨l, rfl, hl⟩ := no_fail_true (shape_farith (ins := ⟨opcode, args⟩) (.inr (.inr (.inl op))) hargs hshape)
    obtain ⟨f1, rfl⟩ := kind_freg (kindAt spec_LFFF kinds' 1 (by simp) _ rfl a1 (by simp [hargs]))
    obtain ⟨f2, rfl⟩ := kind_freg (kindAt spec_LFFF kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
    obtain ⟨f3, rfl⟩ := kind_freg (kindAt spec_LFFF kinds' 3 (by simp) _ rfl a3 (by simp [hargs]))
    rw [hargs] at freg
    have h1 := freg f1 (by simp)
    have h2 := freg f2 (by simp)
    have h3 := freg f3 (by simp)
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, Frontend.floatRegister, floatOp, noFail, hl, h1, h2, h3]
  · -- float arithmetic 101
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 101#u32) (by rw [op]; rfl) opInfo_101
    obtain ⟨a0, a1, a2, a3, hargs⟩ := len4 (by simpa using len)
    obtain ⟨l, rfl, hl⟩ := no_fail_true (shape_farith (ins := ⟨opcode, args⟩) (.inr (.inr (.inr (.inl op)))) hargs hshape)
    obtain ⟨f1, rfl⟩ := kind_freg (kindAt spec_LFFF kinds' 1 (by simp) _ rfl a1 (by simp [hargs]))
    obtain ⟨f2, rfl⟩ := kind_freg (kindAt spec_LFFF kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
    obtain ⟨f3, rfl⟩ := kind_freg (kindAt spec_LFFF kinds' 3 (by simp) _ rfl a3 (by simp [hargs]))
    rw [hargs] at freg
    have h1 := freg f1 (by simp)
    have h2 := freg f2 (by simp)
    have h3 := freg f3 (by simp)
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, Frontend.floatRegister, floatOp, noFail, hl, h1, h2, h3]
  · -- fnegate 102
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 102#u32) (by rw [op]; rfl) opInfo_102
    obtain ⟨a0, a1, a2, hargs⟩ := len3 (by simpa using len)
    obtain ⟨l, rfl, hl⟩ := no_fail_true (shape_farith (ins := ⟨opcode, args⟩) (.inr (.inr (.inr (.inr op)))) hargs hshape)
    obtain ⟨f1, rfl⟩ := kind_freg (kindAt spec_LFF kinds' 1 (by simp) _ rfl a1 (by simp [hargs]))
    obtain ⟨f2, rfl⟩ := kind_freg (kindAt spec_LFF kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
    rw [hargs] at freg
    have h1 := freg f1 (by simp)
    have h2 := freg f2 (by simp)
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, Frontend.floatRegister, floatOp, noFail, hl, h1, h2]


/-! ### `F4` tuples and records -/

theorem kind_dest {m : BeamModule} {op : U16} {a : BeamArg}
    (h : beam.validate.operand_kind_ok m op 68#u8 a = ok true) : IsReg a := by
  unfold beam.validate.operand_kind_ok at h
  exact is_reg_true h

set_option maxRecDepth 4096 in
theorem opInfo_67 : beam.opcodes.op_info 67#u32 = ok (some
    { «name» := toStr "set_tuple_element", arity := 3#u8, spec := toStr "SSU",
      obsolete := false }) := by
  apply lookupOp _ 67#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_191 : beam.opcodes.op_info 191#u32 = ok (some
    { «name» := toStr "get_record_field", arity := 5#u8, spec := toStr "LSSSD",
      obsolete := false }) := by
  apply lookupOp _ 191#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

theorem spec_SSU : (toStr "SSU").val = [83#u8, 83#u8, 85#u8] := by first | rfl | decide +kernel
theorem spec_LSSSD : (toStr "LSSSD").val = [76#u8, 83#u8, 83#u8, 83#u8, 68#u8] := by
  first | rfl | decide +kernel

theorem len5 {α} {l : List α} (h : l.length = 5) : ∃ a b c e f, l = [a, b, c, e, f] := by
  match l, h with
  | [a, b, c, e, f], _ => exact ⟨a, b, c, e, f, rfl⟩

/-- `fragment_shape_ok` of `set_tuple_element`: the tuple is a register. -/
theorem shape_set_tuple_element {m : BeamModule} {ins : BeamInstr} {a0 a1 a2 : BeamArg}
    (hop : ins.opcode.val = 67) (hargs : ins.args.val = [a0, a1, a2])
    (h : beam.validate.fragment_shape_ok m ins = ok true) : IsReg a1 := by
  have e : ins.opcode = 67#u16 := UScalar.eq_of_val_eq hop
  unfold beam.validate.fragment_shape_ok at h
  simp (config := { decide := true }) only [e, beam.opcodes.OP_FMOVE, beam.opcodes.OP_FADD,
    beam.opcodes.OP_FSUB, beam.opcodes.OP_FMUL, beam.opcodes.OP_FDIV, beam.opcodes.OP_FNEGATE,
    beam.opcodes.OP_SET_TUPLE_ELEMENT, ↓reduceIte] at h
  obtain ⟨a, ha, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
  have ea := arg_eq hargs ha
  simp at ea
  subst ea
  exact is_reg_true h

theorem record_field_ok_true {id field : BeamArg}
    (h : beam.validate.record_field_ok id field = ok true) :
    (∃ i, id = .Atom i) ∧ ∃ j, field = .Atom j := by
  cases id <;> cases field <;>
    simp_all [beam.validate.record_field_ok]

/-- `fragment_shape_ok` of `get_record_field`: the record id and the field are atoms. -/
theorem shape_get_record_field {m : BeamModule} {ins : BeamInstr} {a0 a1 a2 a3 a4 : BeamArg}
    (hop : ins.opcode.val = 191) (hargs : ins.args.val = [a0, a1, a2, a3, a4])
    (h : beam.validate.fragment_shape_ok m ins = ok true) :
    (∃ i, a2 = .Atom i) ∧ ∃ j, a3 = .Atom j := by
  have e : ins.opcode = 191#u16 := UScalar.eq_of_val_eq hop
  unfold beam.validate.fragment_shape_ok at h
  simp (config := { decide := true }) only [e, beam.opcodes.OP_FMOVE, beam.opcodes.OP_FADD,
    beam.opcodes.OP_FSUB, beam.opcodes.OP_FMUL, beam.opcodes.OP_FDIV, beam.opcodes.OP_FNEGATE,
    beam.opcodes.OP_SET_TUPLE_ELEMENT, beam.opcodes.OP_GET_RECORD_FIELD, ↓reduceIte] at h
  obtain ⟨a, ha, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
  have ea := arg_eq hargs ha
  have eb := arg_eq hargs hb
  simp at ea eb
  subst ea; subst eb
  exact record_field_ok_true h

/-- A fail label the validator accepted resolves: label 0 is "no failure", any other label is
defined. -/
theorem failTarget_some {link : Frontend.Linkage} {m d : BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context}
    (hctx : Frontend.moduleContext link m literals = some ctx) (hcode : m.code = d.code)
    {dv : alloc.vec.Vec Bool} (hl : beam.validate.check_labels d = ok (.Ok dv))
    (arity : ∀ ins ∈ d.code.val, ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 ins.opcode) =
      ok (some oi) ∧ ins.args.val.length = oi.arity.val)
    {l : U32} (rng : ArgInRange d (alloc.vec.Vec.deref dv) (.Label l)) :
    (ctx.failTarget (.Label l)).isSome := by
  by_cases z : l.val = 0
  · simp [Frontend.Context.failTarget, z]
  · have ok := labelOk_of hctx hcode hl arity z rng
    unfold LabelOk Frontend.Context.jumpTarget at ok
    simp only [z, ↓reduceIte] at ok
    simp only [Frontend.Context.failTarget, z, ↓reduceIte, Option.isSome_map]
    exact ok

set_option maxHeartbeats 800000 in
theorem tupleRecord_lowers {link : Frontend.Linkage} {m d : BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context} {pc : Nat} {ins : BeamInstr}
    {dv : alloc.vec.Vec Bool}
    (hctx : Frontend.moduleContext link m literals = some ctx)
    (hcode : m.code = d.code) (hatoms : m.atoms = d.atoms) (hlits : m.literals = d.literals)
    (hl : beam.validate.check_labels d = ok (.Ok dv))
    (arity : ∀ ins ∈ d.code.val, ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 ins.opcode) =
      ok (some oi) ∧ ins.args.val.length = oi.arity.val)
    (atomsIn : ∀ a ∈ d.atoms.val, a ∈ link.names)
    (litLen : literals.length = d.literals.val.length) (litSome : ∀ x ∈ literals, x.isSome)
    (hops : beam.validate.check_instr_operands d (alloc.vec.Vec.deref dv) ins = ok (.Ok ()))
    (hshape : beam.validate.fragment_shape_ok m ins = ok true)
    (mem : ins.opcode.val ∈ Fragment.tupleRecordOps) :
    (LiftGuard.lowerSource ctx pc ins).isSome := by
  apply lowerSource_of_lowerInstruction
  obtain ⟨⟨r, hr⟩, _⟩ := check_instr_operands_parts hops
  have rng : ∀ a ∈ ins.args.val, ArgInRange d (alloc.vec.Vec.deref dv) a := by
    intro a am; exact check_args_ranges_all hr a (by simpa using am)
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts hops
  have kinds' : Kinds d ins oi.spec := by
    intro j hj
    obtain ⟨ha, k⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using k⟩
  have src := fun {a : BeamArg} (s : IsSource a) (am : a ∈ ins.args.val) =>
    srcOk_of hctx hatoms hlits atomsIn litLen litSome s (rng a am)
  have atm := fun {i : U32} (am : BeamArg.Atom i ∈ ins.args.val) =>
    atomOk_of hctx hatoms atomsIn (rng _ am)
  simp only [Fragment.tupleRecordOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases ins with ⟨opcode, args⟩
  simp only at *
  rcases mem with op | op
  · -- `set_tuple_element` 67
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 67#u32) (by rw [op]; rfl) opInfo_67
    obtain ⟨a0, a1, a2, hargs⟩ := len3 (by simpa using len)
    have treg := shape_set_tuple_element (ins := ⟨opcode, args⟩) op hargs hshape
    have s0 := kind_source (kindAt spec_SSU kinds' 0 (by simp) _ rfl a0 (by simp [hargs]))
    obtain ⟨u, rfl⟩ := kind_unsigned (kindAt spec_SSU kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
    rw [hargs] at rng src
    obtain ⟨n, hn⟩ := reg_some treg (rng a1 (by simp))
    obtain ⟨v, hv⟩ := src_isSome_of (src s0 (by simp))
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, lowerBitsExtra, lowerRecords, hn, hv]
  · -- `get_record_field` 191
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 191#u32) (by rw [op]; rfl) opInfo_191
    obtain ⟨a0, a1, a2, a3, a4, hargs⟩ := len5 (by simpa using len)
    obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := shape_get_record_field (ins := ⟨opcode, args⟩) op hargs hshape
    obtain ⟨l, rfl⟩ := kind_label (kindAt spec_LSSSD kinds' 0 (by simp) _ rfl a0 (by simp [hargs]))
    have s1 := kind_source (kindAt spec_LSSSD kinds' 1 (by simp) _ rfl a1 (by simp [hargs]))
    have dreg := kind_dest (kindAt spec_LSSSD kinds' 4 (by simp) _ rfl a4 (by simp [hargs]))
    rw [hargs] at rng src atm
    obtain ⟨n, hn⟩ := reg_some dreg (rng a4 (by simp))
    obtain ⟨v, hv⟩ := src_isSome_of (src s1 (by simp))
    obtain ⟨fi, hfi⟩ := Option.isSome_iff_exists.mp (atm (i := j) (by simp))
    obtain ⟨ii, hii⟩ := Option.isSome_iff_exists.mp (atm (i := i) (by simp))
    obtain ⟨ft, hft⟩ := Option.isSome_iff_exists.mp
      (failTarget_some hctx hcode hl arity (rng (.Label l) (by simp)))
    by_cases any : ctx.module.atoms.val[i.val]? = some "_"
    · simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
        lowerStructured, lowerFloat, lowerBitsExtra, lowerRecords, hn, hv, hfi, hft, any]
    · simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
        lowerStructured, lowerFloat, lowerBitsExtra, lowerRecords, hn, hv, hfi, hii, hft, any]


/-! ### `F5` bit syntax -/

set_option maxRecDepth 4096 in
theorem opInfo_118 : beam.opcodes.op_info 118#u32 = ok (some
    { «name» := toStr "bs_get_float2", arity := 7#u8, spec := toStr "LSUSUUD",
      obsolete := false }) := by
  apply lookupOp _ 118#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_133 : beam.opcodes.op_info 133#u32 = ok (some
    { «name» := toStr "bs_init_writable", arity := 0#u8, spec := toStr "",
      obsolete := false }) := by
  apply lookupOp _ 133#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_138 : beam.opcodes.op_info 138#u32 = ok (some
    { «name» := toStr "bs_get_utf8", arity := 5#u8, spec := toStr "LSUUD",
      obsolete := false }) := by
  apply lookupOp _ 138#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_139 : beam.opcodes.op_info 139#u32 = ok (some
    { «name» := toStr "bs_skip_utf8", arity := 4#u8, spec := toStr "LSUU",
      obsolete := false }) := by
  apply lookupOp _ 139#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_140 : beam.opcodes.op_info 140#u32 = ok (some
    { «name» := toStr "bs_get_utf16", arity := 5#u8, spec := toStr "LSUUD",
      obsolete := false }) := by
  apply lookupOp _ 140#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_141 : beam.opcodes.op_info 141#u32 = ok (some
    { «name» := toStr "bs_skip_utf16", arity := 4#u8, spec := toStr "LSUU",
      obsolete := false }) := by
  apply lookupOp _ 141#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_142 : beam.opcodes.op_info 142#u32 = ok (some
    { «name» := toStr "bs_get_utf32", arity := 5#u8, spec := toStr "LSUUD",
      obsolete := false }) := by
  apply lookupOp _ 142#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_143 : beam.opcodes.op_info 143#u32 = ok (some
    { «name» := toStr "bs_skip_utf32", arity := 4#u8, spec := toStr "LSUU",
      obsolete := false }) := by
  apply lookupOp _ 143#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

theorem and_true {x k : Result Bool}
    (h : (do let b ← x; if b then k else ok false) = ok true) : x = ok true ∧ k = ok true := by
  obtain ⟨b, hb, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    have h2 : false = true := Result.ok_injective h
    cases h2
  · simp only [↓reduceIte] at h
    exact ⟨hb, h⟩

theorem vidx {ins : BeamInstr} {args : List BeamArg} (hargs : ins.args.val = args) {i : Usize}
    (hi : i.val < args.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamArg) ins.args i =
      ok (args[i.val]'hi) := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  have e : ins.args[i.val]? = ins.args.val[i.val]? := rfl
  rw [e, hargs, List.getElem?_eq_getElem hi]
  try rfl

theorem real_fail_true {a : BeamArg} (h : beam.validate.real_fail a = ok true) :
    ∃ l : U32, a = .Label l ∧ l.val ≠ 0 := by
  cases a
  all_goals first
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)
    | skip
  rename_i l
  refine ⟨l, rfl, fun z => ?_⟩
  have e : l = 0#u32 := UScalar.eq_of_val_eq (by simpa using z)
  subst e
  have h2 : false = true := Result.ok_injective h
  cases h2

theorem spec_LSUSUUD : (toStr "LSUSUUD").val = [76#u8, 83#u8, 85#u8, 83#u8, 85#u8, 85#u8, 68#u8] := by
  first | rfl | decide +kernel
theorem spec_LSUUD : (toStr "LSUUD").val = [76#u8, 83#u8, 85#u8, 85#u8, 68#u8] := by
  first | rfl | decide +kernel
theorem spec_LSUU : (toStr "LSUU").val = [76#u8, 83#u8, 85#u8, 85#u8] := by
  first | rfl | decide +kernel

theorem len7 {α} {l : List α} (h : l.length = 7) : ∃ a b c e f g k, l = [a, b, c, e, f, g, k] := by
  match l, h with
  | [a, b, c, e, f, g, k], _ => exact ⟨a, b, c, e, f, g, k, rfl⟩

theorem len0 {α} {l : List α} (h : l.length = 0) : l = [] := List.eq_nil_of_length_eq_zero h

/-- `fragment_shape_ok` of a bit-syntax read: a real fail label, a register match context, and
(for the reads with a flags operand at `k`) flags `flags_ok` accepts. -/
theorem shape_bits {m : BeamModule} {ins : BeamInstr} {args : List BeamArg}
    (hargs : ins.args.val = args)
    (h : beam.validate.fragment_shape_ok m ins = ok true) :
    (ins.opcode.val = 118 → ∀ (hl : 6 < args.length),
      (∃ l : U32, args[0] = .Label l ∧ l.val ≠ 0) ∧ IsReg args[1] ∧
        beam.validate.flags_ok m (args[5]'(by omega)) = ok true) ∧
    ((ins.opcode.val = 138 ∨ ins.opcode.val = 139) → ∀ (hl : 1 < args.length),
      (∃ l : U32, args[0] = .Label l ∧ l.val ≠ 0) ∧ IsReg args[1]) ∧
    ((ins.opcode.val = 140 ∨ ins.opcode.val = 141 ∨ ins.opcode.val = 142 ∨
        ins.opcode.val = 143) → ∀ (hl : 3 < args.length),
      (∃ l : U32, args[0] = .Label l ∧ l.val ≠ 0) ∧ IsReg args[1] ∧
        beam.validate.flags_ok m (args[3]'hl) = ok true) := by
  refine ⟨fun op hl => ?_, fun op hl => ?_, fun op hl => ?_⟩
  · have e : ins.opcode = 118#u16 := UScalar.eq_of_val_eq op
    unfold beam.validate.fragment_shape_ok at h
    simp (config := { decide := true }) only [e, beam.opcodes.OP_FMOVE, beam.opcodes.OP_FADD, beam.opcodes.OP_FSUB, beam.opcodes.OP_FMUL, beam.opcodes.OP_FDIV, beam.opcodes.OP_FNEGATE, beam.opcodes.OP_SET_TUPLE_ELEMENT, beam.opcodes.OP_GET_RECORD_FIELD, beam.opcodes.OP_BS_GET_FLOAT2, beam.opcodes.OP_BS_GET_UTF8, beam.opcodes.OP_BS_SKIP_UTF8, beam.opcodes.OP_BS_GET_UTF16, beam.opcodes.OP_BS_SKIP_UTF16, beam.opcodes.OP_BS_GET_UTF32, beam.opcodes.OP_BS_SKIP_UTF32, ↓reduceIte] at h
    rw [vidx hargs (i := 0#usize) (by simp; omega), bind_ok] at h
    obtain ⟨f, h⟩ := and_true h
    rw [vidx hargs (i := 1#usize) (by simp; omega), bind_ok] at h
    obtain ⟨r, h⟩ := and_true h
    rw [vidx hargs (i := 5#usize) (by simp; omega), bind_ok] at h
    exact ⟨real_fail_true f, is_reg_true r, h⟩
  · rcases op with op | op
    · have e : ins.opcode = 138#u16 := UScalar.eq_of_val_eq op
      unfold beam.validate.fragment_shape_ok at h
      simp (config := { decide := true }) only [e, beam.opcodes.OP_FMOVE, beam.opcodes.OP_FADD, beam.opcodes.OP_FSUB, beam.opcodes.OP_FMUL, beam.opcodes.OP_FDIV, beam.opcodes.OP_FNEGATE, beam.opcodes.OP_SET_TUPLE_ELEMENT, beam.opcodes.OP_GET_RECORD_FIELD, beam.opcodes.OP_BS_GET_FLOAT2, beam.opcodes.OP_BS_GET_UTF8, beam.opcodes.OP_BS_SKIP_UTF8, beam.opcodes.OP_BS_GET_UTF16, beam.opcodes.OP_BS_SKIP_UTF16, beam.opcodes.OP_BS_GET_UTF32, beam.opcodes.OP_BS_SKIP_UTF32, ↓reduceIte] at h
      rw [vidx hargs (i := 0#usize) (by simp; omega), bind_ok] at h
      obtain ⟨f, h⟩ := and_true h
      rw [vidx hargs (i := 1#usize) (by simp; omega), bind_ok] at h
      exact ⟨real_fail_true f, is_reg_true h⟩
    · have e : ins.opcode = 139#u16 := UScalar.eq_of_val_eq op
      unfold beam.validate.fragment_shape_ok at h
      simp (config := { decide := true }) only [e, beam.opcodes.OP_FMOVE, beam.opcodes.OP_FADD, beam.opcodes.OP_FSUB, beam.opcodes.OP_FMUL, beam.opcodes.OP_FDIV, beam.opcodes.OP_FNEGATE, beam.opcodes.OP_SET_TUPLE_ELEMENT, beam.opcodes.OP_GET_RECORD_FIELD, beam.opcodes.OP_BS_GET_FLOAT2, beam.opcodes.OP_BS_GET_UTF8, beam.opcodes.OP_BS_SKIP_UTF8, beam.opcodes.OP_BS_GET_UTF16, beam.opcodes.OP_BS_SKIP_UTF16, beam.opcodes.OP_BS_GET_UTF32, beam.opcodes.OP_BS_SKIP_UTF32, ↓reduceIte] at h
      rw [vidx hargs (i := 0#usize) (by simp; omega), bind_ok] at h
      obtain ⟨f, h⟩ := and_true h
      rw [vidx hargs (i := 1#usize) (by simp; omega), bind_ok] at h
      exact ⟨real_fail_true f, is_reg_true h⟩
  · have e : ins.opcode = 140#u16 ∨ ins.opcode = 141#u16 ∨ ins.opcode = 142#u16 ∨
        ins.opcode = 143#u16 := by
      rcases op with op | op | op | op
      · exact .inl (UScalar.eq_of_val_eq op)
      · exact .inr (.inl (UScalar.eq_of_val_eq op))
      · exact .inr (.inr (.inl (UScalar.eq_of_val_eq op)))
      · exact .inr (.inr (.inr (UScalar.eq_of_val_eq op)))
    unfold beam.validate.fragment_shape_ok at h
    rcases e with e | e | e | e
    all_goals
      simp (config := { decide := true }) only [e, beam.opcodes.OP_FMOVE, beam.opcodes.OP_FADD, beam.opcodes.OP_FSUB, beam.opcodes.OP_FMUL, beam.opcodes.OP_FDIV, beam.opcodes.OP_FNEGATE, beam.opcodes.OP_SET_TUPLE_ELEMENT, beam.opcodes.OP_GET_RECORD_FIELD, beam.opcodes.OP_BS_GET_FLOAT2, beam.opcodes.OP_BS_GET_UTF8, beam.opcodes.OP_BS_SKIP_UTF8, beam.opcodes.OP_BS_GET_UTF16, beam.opcodes.OP_BS_SKIP_UTF16, beam.opcodes.OP_BS_GET_UTF32, beam.opcodes.OP_BS_SKIP_UTF32, ↓reduceIte] at h
      rw [vidx hargs (i := 0#usize) (by simp; omega), bind_ok] at h
      obtain ⟨f, h⟩ := and_true h
      rw [vidx hargs (i := 1#usize) (by simp; omega), bind_ok] at h
      obtain ⟨r, h⟩ := and_true h
      rw [vidx hargs (i := 3#usize) (by simp; omega), bind_ok] at h
      exact ⟨real_fail_true f, is_reg_true r, h⟩

/-- A real fail label resolves to a jump target. -/
theorem realFail_some {link : Frontend.Linkage} {m d : BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context}
    (hctx : Frontend.moduleContext link m literals = some ctx) (hcode : m.code = d.code)
    {dv : alloc.vec.Vec Bool} (hl : beam.validate.check_labels d = ok (.Ok dv))
    (arity : ∀ ins ∈ d.code.val, ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 ins.opcode) =
      ok (some oi) ∧ ins.args.val.length = oi.arity.val)
    {l : U32} (nz : l.val ≠ 0) (rng : ArgInRange d (alloc.vec.Vec.deref dv) (.Label l)) :
    ∃ pc, ctx.jumpTarget (.Label l) = some pc :=
  Option.isSome_iff_exists.mp (labelOk_of hctx hcode hl arity nz rng)

set_option maxHeartbeats 1600000 in
theorem bits_lowers {link : Frontend.Linkage} {m d : BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context} {pc : Nat} {ins : BeamInstr}
    {dv : alloc.vec.Vec Bool}
    (hctx : Frontend.moduleContext link m literals = some ctx)
    (hcode : m.code = d.code) (hatoms : m.atoms = d.atoms) (hlits : m.literals = d.literals)
    (hl : beam.validate.check_labels d = ok (.Ok dv))
    (arity : ∀ ins ∈ d.code.val, ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 ins.opcode) =
      ok (some oi) ∧ ins.args.val.length = oi.arity.val)
    (atomsIn : ∀ a ∈ d.atoms.val, a ∈ link.names)
    (litLen : literals.length = d.literals.val.length) (litSome : ∀ x ∈ literals, x.isSome)
    (hvals : Frontend.literalValues link m.literals.val = ok literals)
    (hops : beam.validate.check_instr_operands d (alloc.vec.Vec.deref dv) ins = ok (.Ok ()))
    (hshape : beam.validate.fragment_shape_ok m ins = ok true)
    (mem : ins.opcode.val ∈ Fragment.bitOps) :
    (LiftGuard.lowerSource ctx pc ins).isSome := by
  apply lowerSource_of_lowerInstruction
  obtain ⟨⟨r, hr⟩, _⟩ := check_instr_operands_parts hops
  have rng : ∀ a ∈ ins.args.val, ArgInRange d (alloc.vec.Vec.deref dv) a := by
    intro a am; exact check_args_ranges_all hr a (by simpa using am)
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts hops
  have kinds' : Kinds d ins oi.spec := by
    intro j hj
    obtain ⟨ha, k⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using k⟩
  have src := fun {a : BeamArg} (s : IsSource a) (am : a ∈ ins.args.val) =>
    srcOk_of hctx hatoms hlits atomsIn litLen litSome s (rng a am)
  have fl := fun {a : BeamArg} (h : beam.validate.flags_ok m a = ok true) =>
    Option.isSome_iff_exists.mp (flags_some hctx hvals litSome h)
  simp only [Fragment.bitOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases ins with ⟨opcode, args⟩
  simp only at *
  have shp := shape_bits (ins := ⟨opcode, args⟩) rfl hshape
  simp only at shp
  rcases mem with op | op | op | op | op | op | op | op
  · -- `bs_get_float2` 118
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 118#u32) (by rw [op]; rfl) opInfo_118
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, hargs⟩ := len7 (by simpa using len)
    obtain ⟨⟨l, h0, nz⟩, r1, f5⟩ := shp.1 op (by simp [hargs])
    simp only [hargs, List.getElem_cons_zero, List.getElem_cons_succ] at h0 r1 f5
    subst h0
    obtain ⟨u2, rfl⟩ := kind_unsigned (kindAt spec_LSUSUUD kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
    have s3 := kind_source (kindAt spec_LSUSUUD kinds' 3 (by simp) _ rfl a3 (by simp [hargs]))
    obtain ⟨u4, rfl⟩ := kind_unsigned (kindAt spec_LSUSUUD kinds' 4 (by simp) _ rfl a4 (by simp [hargs]))
    have d6 := kind_dest (kindAt spec_LSUSUUD kinds' 6 (by simp) _ rfl a6 (by simp [hargs]))
    rw [hargs] at rng src
    obtain ⟨n1, hn1⟩ := reg_some r1 (rng a1 (by simp))
    obtain ⟨n6, hn6⟩ := reg_some d6 (rng a6 (by simp))
    obtain ⟨v3, hv3⟩ := src_isSome_of (src s3 (by simp))
    obtain ⟨jt, hjt⟩ := realFail_some hctx hcode hl arity nz (rng _ (by simp))
    obtain ⟨⟨e, sg⟩, hf⟩ := fl f5
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, lowerBitsExtra, hn1, hn6, hv3, hjt, hf]
  · -- `bs_init_writable` 133
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 133#u32) (by rw [op]; rfl) opInfo_133
    have hargs := len0 (by simpa using len)
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, lowerBitsExtra]
  · -- 138
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 138#u32) (by rw [op]; rfl) opInfo_138
    obtain ⟨a0, a1, a2, a3, a4, hargs⟩ := len5 (by simpa using len)
    obtain ⟨⟨l, h0, nz⟩, r1⟩ := shp.2.1 (.inl op) (by simp [hargs])
    simp only [hargs, List.getElem_cons_zero, List.getElem_cons_succ] at h0 r1
    subst h0
    obtain ⟨u2, rfl⟩ := kind_unsigned (kindAt spec_LSUUD kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
    obtain ⟨u3, rfl⟩ := kind_unsigned (kindAt spec_LSUUD kinds' 3 (by simp) _ rfl a3 (by simp [hargs]))
    have d4 := kind_dest (kindAt spec_LSUUD kinds' 4 (by simp) _ rfl a4 (by simp [hargs]))
    rw [hargs] at rng
    obtain ⟨n1, hn1⟩ := reg_some r1 (rng a1 (by simp))
    obtain ⟨n4, hn4⟩ := reg_some d4 (rng a4 (by simp))
    obtain ⟨jt, hjt⟩ := realFail_some hctx hcode hl arity nz (rng _ (by simp))
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, lowerBitsExtra, hn1, hjt, hn4]
  · -- 139
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 139#u32) (by rw [op]; rfl) opInfo_139
    obtain ⟨a0, a1, a2, a3, hargs⟩ := len4 (by simpa using len)
    obtain ⟨⟨l, h0, nz⟩, r1⟩ := shp.2.1 (.inr op) (by simp [hargs])
    simp only [hargs, List.getElem_cons_zero, List.getElem_cons_succ] at h0 r1
    subst h0
    obtain ⟨u2, rfl⟩ := kind_unsigned (kindAt spec_LSUU kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
    obtain ⟨u3, rfl⟩ := kind_unsigned (kindAt spec_LSUU kinds' 3 (by simp) _ rfl a3 (by simp [hargs]))
    rw [hargs] at rng
    obtain ⟨n1, hn1⟩ := reg_some r1 (rng a1 (by simp))
    obtain ⟨jt, hjt⟩ := realFail_some hctx hcode hl arity nz (rng _ (by simp))
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, lowerBitsExtra, hn1, hjt]
  · -- 140
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 140#u32) (by rw [op]; rfl) opInfo_140
    obtain ⟨a0, a1, a2, a3, a4, hargs⟩ := len5 (by simpa using len)
    obtain ⟨⟨l, h0, nz⟩, r1, f3⟩ := shp.2.2 (.inl op) (by simp [hargs])
    simp only [hargs, List.getElem_cons_zero, List.getElem_cons_succ] at h0 r1 f3
    subst h0
    obtain ⟨u2, rfl⟩ := kind_unsigned (kindAt spec_LSUUD kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
    have d4 := kind_dest (kindAt spec_LSUUD kinds' 4 (by simp) _ rfl a4 (by simp [hargs]))
    rw [hargs] at rng
    obtain ⟨n1, hn1⟩ := reg_some r1 (rng a1 (by simp))
    obtain ⟨n4, hn4⟩ := reg_some d4 (rng a4 (by simp))
    obtain ⟨jt, hjt⟩ := realFail_some hctx hcode hl arity nz (rng _ (by simp))
    obtain ⟨⟨e, sg⟩, hf⟩ := fl f3
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, lowerBitsExtra, hn1, hjt, hn4, hf]
  · -- 141
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 141#u32) (by rw [op]; rfl) opInfo_141
    obtain ⟨a0, a1, a2, a3, hargs⟩ := len4 (by simpa using len)
    obtain ⟨⟨l, h0, nz⟩, r1, f3⟩ := shp.2.2 (.inr (.inl op)) (by simp [hargs])
    simp only [hargs, List.getElem_cons_zero, List.getElem_cons_succ] at h0 r1 f3
    subst h0
    obtain ⟨u2, rfl⟩ := kind_unsigned (kindAt spec_LSUU kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
    rw [hargs] at rng
    obtain ⟨n1, hn1⟩ := reg_some r1 (rng a1 (by simp))
    obtain ⟨jt, hjt⟩ := realFail_some hctx hcode hl arity nz (rng _ (by simp))
    obtain ⟨⟨e, sg⟩, hf⟩ := fl f3
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, lowerBitsExtra, hn1, hjt, hf]
  · -- 142
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 142#u32) (by rw [op]; rfl) opInfo_142
    obtain ⟨a0, a1, a2, a3, a4, hargs⟩ := len5 (by simpa using len)
    obtain ⟨⟨l, h0, nz⟩, r1, f3⟩ := shp.2.2 (.inr (.inr (.inl op))) (by simp [hargs])
    simp only [hargs, List.getElem_cons_zero, List.getElem_cons_succ] at h0 r1 f3
    subst h0
    obtain ⟨u2, rfl⟩ := kind_unsigned (kindAt spec_LSUUD kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
    have d4 := kind_dest (kindAt spec_LSUUD kinds' 4 (by simp) _ rfl a4 (by simp [hargs]))
    rw [hargs] at rng
    obtain ⟨n1, hn1⟩ := reg_some r1 (rng a1 (by simp))
    obtain ⟨n4, hn4⟩ := reg_some d4 (rng a4 (by simp))
    obtain ⟨jt, hjt⟩ := realFail_some hctx hcode hl arity nz (rng _ (by simp))
    obtain ⟨⟨e, sg⟩, hf⟩ := fl f3
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, lowerBitsExtra, hn1, hjt, hn4, hf]
  · -- 143
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 143#u32) (by rw [op]; rfl) opInfo_143
    obtain ⟨a0, a1, a2, a3, hargs⟩ := len4 (by simpa using len)
    obtain ⟨⟨l, h0, nz⟩, r1, f3⟩ := shp.2.2 (.inr (.inr (.inr op))) (by simp [hargs])
    simp only [hargs, List.getElem_cons_zero, List.getElem_cons_succ] at h0 r1 f3
    subst h0
    obtain ⟨u2, rfl⟩ := kind_unsigned (kindAt spec_LSUU kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
    rw [hargs] at rng
    obtain ⟨n1, hn1⟩ := reg_some r1 (rng a1 (by simp))
    obtain ⟨jt, hjt⟩ := realFail_some hctx hcode hl arity nz (rng _ (by simp))
    obtain ⟨⟨e, sg⟩, hf⟩ := fl f3
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, lowerBitsExtra, hn1, hjt, hf]


/-! ### `S2` `bs_start_match4` and `S3` bit-syntax flags -/

set_option maxRecDepth 4096 in
theorem opInfo_170 : beam.opcodes.op_info 170#u32 = ok (some
    { «name» := toStr "bs_start_match4", arity := 4#u8, spec := toStr "BUSD",
      obsolete := false }) := by
  apply lookupOp _ 170#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_117 : beam.opcodes.op_info 117#u32 = ok (some
    { «name» := toStr "bs_get_integer2", arity := 7#u8, spec := toStr "LSUSUUD",
      obsolete := false }) := by
  apply lookupOp _ 117#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_119 : beam.opcodes.op_info 119#u32 = ok (some
    { «name» := toStr "bs_get_binary2", arity := 7#u8, spec := toStr "LSUSUUD",
      obsolete := false }) := by
  apply lookupOp _ 119#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_120 : beam.opcodes.op_info 120#u32 = ok (some
    { «name» := toStr "bs_skip_bits2", arity := 5#u8, spec := toStr "LSSUU",
      obsolete := false }) := by
  apply lookupOp _ 120#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

theorem spec_BUSD : (toStr "BUSD").val = [66#u8, 85#u8, 83#u8, 68#u8] := by
  first | rfl | decide +kernel
theorem spec_LSSUU : (toStr "LSSUU").val = [76#u8, 83#u8, 83#u8, 85#u8, 85#u8] := by
  first | rfl | decide +kernel

theorem kind_fail_or_atom {m : BeamModule} {op : U16} {a : BeamArg}
    (h : beam.validate.operand_kind_ok m op 66#u8 a = ok true) :
    (∃ l, a = .Label l) ∨ ∃ i, a = .Atom i := by
  unfold beam.validate.operand_kind_ok at h
  cases a
  all_goals first
    | exact .inl ⟨_, rfl⟩
    | exact .inr ⟨_, rfl⟩
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)

theorem atom_is_true {m : BeamModule} {a : BeamArg} (lit : String) {t : Str}
    (e : beamc_core.utf8Bytes lit = t.val) (h : beam.validate.atom_is m a t = ok true) :
    ∃ i : U32, a = .Atom i ∧ m.atoms.val[i.val]? = some lit := by
  cases a
  all_goals first
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)
    | skip
  rename_i i
  refine ⟨i, rfl, ?_⟩
  unfold beam.validate.atom_is at h
  simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨s, hs, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
    obtain ⟨hi, rfl⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hs
    have same := str_eq_true lit h e rfl
    have hv := BeamcProofs.Lift.AtomTable.cast_u32_usize i
    rw [← hv, List.getElem?_eq_getElem hi, same]
  · have h2 : false = true := Result.ok_injective h
    cases h2

theorem start_match_fail_ok_true {m : BeamModule} {a : BeamArg}
    (h : beam.validate.start_match_fail_ok m a = ok true) :
    (∃ l, a = .Label l) ∨ (∃ i : U32, a = .Atom i ∧ m.atoms.val[i.val]? = some "no_fail") ∨
      ∃ i : U32, a = .Atom i ∧ m.atoms.val[i.val]? = some "resume" := by
  cases a
  case Label l => exact .inl ⟨l, rfl⟩
  all_goals
    unfold beam.validate.start_match_fail_ok at h
    obtain ⟨b, hb, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact .inr (.inr (atom_is_true "resume" (by first | rfl | decide +kernel) h))
    · exact .inr (.inl (atom_is_true "no_fail" (by first | rfl | decide +kernel) hb))

theorem shape_start_match {m : BeamModule} {ins : BeamInstr} {args : List BeamArg}
    (hargs : ins.args.val = args) (hl : 0 < args.length) (op : ins.opcode.val = 170)
    (h : beam.validate.fragment_shape_ok m ins = ok true) :
    beam.validate.start_match_fail_ok m args[0] = ok true := by
  have e : ins.opcode = 170#u16 := UScalar.eq_of_val_eq op
  unfold beam.validate.fragment_shape_ok at h
  simp (config := { decide := true }) only [e, beam.opcodes.OP_FMOVE, beam.opcodes.OP_FADD, beam.opcodes.OP_FSUB, beam.opcodes.OP_FMUL, beam.opcodes.OP_FDIV, beam.opcodes.OP_FNEGATE, beam.opcodes.OP_SET_TUPLE_ELEMENT, beam.opcodes.OP_GET_RECORD_FIELD, beam.opcodes.OP_BS_GET_FLOAT2, beam.opcodes.OP_BS_GET_UTF8, beam.opcodes.OP_BS_SKIP_UTF8, beam.opcodes.OP_BS_GET_UTF16, beam.opcodes.OP_BS_SKIP_UTF16, beam.opcodes.OP_BS_GET_UTF32, beam.opcodes.OP_BS_SKIP_UTF32, beam.opcodes.OP_BS_START_MATCH4, beam.opcodes.OP_BS_GET_INTEGER2, beam.opcodes.OP_BS_GET_BINARY2, beam.opcodes.OP_BS_SKIP_BITS2, ↓reduceIte] at h
  rw [vidx hargs (i := 0#usize) (by simp; omega), bind_ok] at h
  exact h

theorem shape_flags {m : BeamModule} {ins : BeamInstr} {args : List BeamArg}
    (hargs : ins.args.val = args)
    (h : beam.validate.fragment_shape_ok m ins = ok true) :
    ((ins.opcode.val = 117 ∨ ins.opcode.val = 119) → ∀ (hl : 5 < args.length),
      beam.validate.flags_ok m (args[5]'hl) = ok true) ∧
    (ins.opcode.val = 120 → ∀ (hl : 4 < args.length),
      beam.validate.flags_ok m (args[4]'hl) = ok true) := by
  refine ⟨fun op hl => ?_, fun op hl => ?_⟩
  · have e : ins.opcode = 117#u16 ∨ ins.opcode = 119#u16 := by
      rcases op with op | op
      · exact .inl (UScalar.eq_of_val_eq op)
      · exact .inr (UScalar.eq_of_val_eq op)
    unfold beam.validate.fragment_shape_ok at h
    rcases e with e | e
    all_goals
      simp (config := { decide := true }) only [e, beam.opcodes.OP_FMOVE, beam.opcodes.OP_FADD, beam.opcodes.OP_FSUB, beam.opcodes.OP_FMUL, beam.opcodes.OP_FDIV, beam.opcodes.OP_FNEGATE, beam.opcodes.OP_SET_TUPLE_ELEMENT, beam.opcodes.OP_GET_RECORD_FIELD, beam.opcodes.OP_BS_GET_FLOAT2, beam.opcodes.OP_BS_GET_UTF8, beam.opcodes.OP_BS_SKIP_UTF8, beam.opcodes.OP_BS_GET_UTF16, beam.opcodes.OP_BS_SKIP_UTF16, beam.opcodes.OP_BS_GET_UTF32, beam.opcodes.OP_BS_SKIP_UTF32, beam.opcodes.OP_BS_START_MATCH4, beam.opcodes.OP_BS_GET_INTEGER2, beam.opcodes.OP_BS_GET_BINARY2, beam.opcodes.OP_BS_SKIP_BITS2, ↓reduceIte] at h
      rw [vidx hargs (i := 5#usize) (by simp; omega), bind_ok] at h
      exact h
  · have e : ins.opcode = 120#u16 := UScalar.eq_of_val_eq op
    unfold beam.validate.fragment_shape_ok at h
    simp (config := { decide := true }) only [e, beam.opcodes.OP_FMOVE, beam.opcodes.OP_FADD, beam.opcodes.OP_FSUB, beam.opcodes.OP_FMUL, beam.opcodes.OP_FDIV, beam.opcodes.OP_FNEGATE, beam.opcodes.OP_SET_TUPLE_ELEMENT, beam.opcodes.OP_GET_RECORD_FIELD, beam.opcodes.OP_BS_GET_FLOAT2, beam.opcodes.OP_BS_GET_UTF8, beam.opcodes.OP_BS_SKIP_UTF8, beam.opcodes.OP_BS_GET_UTF16, beam.opcodes.OP_BS_SKIP_UTF16, beam.opcodes.OP_BS_GET_UTF32, beam.opcodes.OP_BS_SKIP_UTF32, beam.opcodes.OP_BS_START_MATCH4, beam.opcodes.OP_BS_GET_INTEGER2, beam.opcodes.OP_BS_GET_BINARY2, beam.opcodes.OP_BS_SKIP_BITS2, ↓reduceIte] at h
    rw [vidx hargs (i := 4#usize) (by simp; omega), bind_ok] at h
    exact h

set_option maxHeartbeats 1600000 in
theorem startMatch_lowers {link : Frontend.Linkage} {m d : BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context} {pc : Nat} {ins : BeamInstr}
    {dv : alloc.vec.Vec Bool}
    (hctx : Frontend.moduleContext link m literals = some ctx)
    (hcode : m.code = d.code) (hatoms : m.atoms = d.atoms) (hlits : m.literals = d.literals)
    (hl : beam.validate.check_labels d = ok (.Ok dv))
    (arity : ∀ ins ∈ d.code.val, ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 ins.opcode) =
      ok (some oi) ∧ ins.args.val.length = oi.arity.val)
    (atomsIn : ∀ a ∈ d.atoms.val, a ∈ link.names)
    (litLen : literals.length = d.literals.val.length) (litSome : ∀ x ∈ literals, x.isSome)
    (hops : beam.validate.check_instr_operands d (alloc.vec.Vec.deref dv) ins = ok (.Ok ()))
    (hshape : beam.validate.fragment_shape_ok m ins = ok true)
    (mem : ins.opcode.val ∈ Fragment.startMatchOps) :
    (LiftGuard.lowerSource ctx pc ins).isSome := by
  apply lowerSource_of_lowerInstruction
  obtain ⟨_, hm, _, _⟩ := context_eq hctx
  obtain ⟨⟨r, hr⟩, _⟩ := check_instr_operands_parts hops
  have rng : ∀ a ∈ ins.args.val, ArgInRange d (alloc.vec.Vec.deref dv) a := by
    intro a am; exact check_args_ranges_all hr a (by simpa using am)
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts hops
  have kinds' : Kinds d ins oi.spec := by
    intro j hj
    obtain ⟨ha, k⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using k⟩
  have src := fun {a : BeamArg} (s : IsSource a) (am : a ∈ ins.args.val) =>
    srcOk_of hctx hatoms hlits atomsIn litLen litSome s (rng a am)
  simp only [Fragment.startMatchOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases ins with ⟨opcode, args⟩
  simp only at *
  have op := mem
  cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 170#u32) (by rw [op]; rfl) opInfo_170
  obtain ⟨a0, a1, a2, a3, hargs⟩ := len4 (by simpa using len)
  have fk := shape_start_match (ins := ⟨opcode, args⟩) hargs (by simp) op hshape
  simp only [List.getElem_cons_zero] at fk
  obtain ⟨u1, rfl⟩ := kind_unsigned (kindAt spec_BUSD kinds' 1 (by simp) _ rfl a1 (by simp [hargs]))
  have s2 := kind_source (kindAt spec_BUSD kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
  have d3 := kind_dest (kindAt spec_BUSD kinds' 3 (by simp) _ rfl a3 (by simp [hargs]))
  rw [hargs] at rng src
  obtain ⟨n3, hn3⟩ := reg_some d3 (rng a3 (by simp))
  obtain ⟨v2, hv2⟩ := src_isSome_of (src s2 (by simp))
  rcases start_match_fail_ok_true fk with ⟨l, rfl⟩ | ⟨i, rfl, nf⟩ | ⟨i, rfl, rs⟩
  · obtain ⟨ft, hft⟩ := Option.isSome_iff_exists.mp
      (failTarget_some hctx hcode hl arity (rng (.Label l) (by simp)))
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, lowerBitsExtra, hn3, hv2, hft]
  · simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, lowerBitsExtra, hn3, hv2, hm, nf]
  · simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, lowerBitsExtra, hn3, hv2, hm, rs]

set_option maxHeartbeats 1600000 in
theorem bitFlags_lowers {link : Frontend.Linkage} {m d : BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context} {pc : Nat} {ins : BeamInstr}
    {dv : alloc.vec.Vec Bool}
    (hctx : Frontend.moduleContext link m literals = some ctx)
    (hcode : m.code = d.code) (hatoms : m.atoms = d.atoms) (hlits : m.literals = d.literals)
    (hl : beam.validate.check_labels d = ok (.Ok dv))
    (arity : ∀ ins ∈ d.code.val, ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 ins.opcode) =
      ok (some oi) ∧ ins.args.val.length = oi.arity.val)
    (atomsIn : ∀ a ∈ d.atoms.val, a ∈ link.names)
    (litLen : literals.length = d.literals.val.length) (litSome : ∀ x ∈ literals, x.isSome)
    (hvals : Frontend.literalValues link m.literals.val = ok literals)
    (hops : beam.validate.check_instr_operands d (alloc.vec.Vec.deref dv) ins = ok (.Ok ()))
    (hshape : beam.validate.fragment_shape_ok m ins = ok true)
    (mem : ins.opcode.val ∈ Fragment.bitFlagsOps) :
    (LiftGuard.lowerSource ctx pc ins).isSome := by
  apply lowerSource_of_lowerInstruction
  obtain ⟨⟨r, hr⟩, _⟩ := check_instr_operands_parts hops
  have rng : ∀ a ∈ ins.args.val, ArgInRange d (alloc.vec.Vec.deref dv) a := by
    intro a am; exact check_args_ranges_all hr a (by simpa using am)
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts hops
  have kinds' : Kinds d ins oi.spec := by
    intro j hj
    obtain ⟨ha, k⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using k⟩
  have src := fun {a : BeamArg} (s : IsSource a) (am : a ∈ ins.args.val) =>
    srcOk_of hctx hatoms hlits atomsIn litLen litSome s (rng a am)
  have fl := fun {a : BeamArg} (h : beam.validate.flags_ok m a = ok true) =>
    Option.isSome_iff_exists.mp (flags_some hctx hvals litSome h)
  simp only [Fragment.bitFlagsOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases ins with ⟨opcode, args⟩
  simp only at *
  have shp := shape_flags (ins := ⟨opcode, args⟩) rfl hshape
  simp only at shp
  rcases mem with op | op | op
  · -- `bs_get_integer2` 117
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 117#u32) (by rw [op]; rfl) opInfo_117
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, hargs⟩ := len7 (by simpa using len)
    have f5 := shp.1 (.inl op) (by simp [hargs])
    simp only [hargs, List.getElem_cons_succ, List.getElem_cons_zero] at f5
    obtain ⟨l, rfl⟩ := kind_label (kindAt spec_LSUSUUD kinds' 0 (by simp) _ rfl a0 (by simp [hargs]))
    have s1 := kind_source (kindAt spec_LSUSUUD kinds' 1 (by simp) _ rfl a1 (by simp [hargs]))
    obtain ⟨u2, rfl⟩ := kind_unsigned (kindAt spec_LSUSUUD kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
    have s3 := kind_source (kindAt spec_LSUSUUD kinds' 3 (by simp) _ rfl a3 (by simp [hargs]))
    obtain ⟨u4, rfl⟩ := kind_unsigned (kindAt spec_LSUSUUD kinds' 4 (by simp) _ rfl a4 (by simp [hargs]))
    have d6 := kind_dest (kindAt spec_LSUSUUD kinds' 6 (by simp) _ rfl a6 (by simp [hargs]))
    rw [hargs] at rng src
    obtain ⟨n6, hn6⟩ := reg_some d6 (rng a6 (by simp))
    obtain ⟨v1, hv1⟩ := src_isSome_of (src s1 (by simp))
    obtain ⟨v3, hv3⟩ := src_isSome_of (src s3 (by simp))
    obtain ⟨ft, hft⟩ := Option.isSome_iff_exists.mp
      (failTarget_some hctx hcode hl arity (rng (.Label l) (by simp)))
    obtain ⟨⟨e, sg⟩, hf⟩ := fl f5
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, lowerBitsExtra, hn6, hv1, hv3, hft, hf]
  · -- `bs_get_binary2` 119
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 119#u32) (by rw [op]; rfl) opInfo_119
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, hargs⟩ := len7 (by simpa using len)
    have f5 := shp.1 (.inr op) (by simp [hargs])
    simp only [hargs, List.getElem_cons_succ, List.getElem_cons_zero] at f5
    obtain ⟨l, rfl⟩ := kind_label (kindAt spec_LSUSUUD kinds' 0 (by simp) _ rfl a0 (by simp [hargs]))
    have s1 := kind_source (kindAt spec_LSUSUUD kinds' 1 (by simp) _ rfl a1 (by simp [hargs]))
    obtain ⟨u2, rfl⟩ := kind_unsigned (kindAt spec_LSUSUUD kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
    have s3 := kind_source (kindAt spec_LSUSUUD kinds' 3 (by simp) _ rfl a3 (by simp [hargs]))
    obtain ⟨u4, rfl⟩ := kind_unsigned (kindAt spec_LSUSUUD kinds' 4 (by simp) _ rfl a4 (by simp [hargs]))
    have d6 := kind_dest (kindAt spec_LSUSUUD kinds' 6 (by simp) _ rfl a6 (by simp [hargs]))
    rw [hargs] at rng src
    obtain ⟨n6, hn6⟩ := reg_some d6 (rng a6 (by simp))
    obtain ⟨v1, hv1⟩ := src_isSome_of (src s1 (by simp))
    obtain ⟨v3, hv3⟩ := src_isSome_of (src s3 (by simp))
    obtain ⟨ft, hft⟩ := Option.isSome_iff_exists.mp
      (failTarget_some hctx hcode hl arity (rng (.Label l) (by simp)))
    obtain ⟨⟨e, sg⟩, hf⟩ := fl f5
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, lowerBitsExtra, hn6, hv1, hv3, hft, hf]
    all_goals (split <;> simp)
  · -- `bs_skip_bits2` 120
    cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 120#u32) (by rw [op]; rfl) opInfo_120
    obtain ⟨a0, a1, a2, a3, a4, hargs⟩ := len5 (by simpa using len)
    have f4 := shp.2 op (by simp [hargs])
    simp only [hargs, List.getElem_cons_succ, List.getElem_cons_zero] at f4
    obtain ⟨l, rfl⟩ := kind_label (kindAt spec_LSSUU kinds' 0 (by simp) _ rfl a0 (by simp [hargs]))
    have s1 := kind_source (kindAt spec_LSSUU kinds' 1 (by simp) _ rfl a1 (by simp [hargs]))
    have s2 := kind_source (kindAt spec_LSSUU kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
    obtain ⟨u3, rfl⟩ := kind_unsigned (kindAt spec_LSSUU kinds' 3 (by simp) _ rfl a3 (by simp [hargs]))
    rw [hargs] at rng src
    obtain ⟨v1, hv1⟩ := src_isSome_of (src s1 (by simp))
    obtain ⟨v2, hv2⟩ := src_isSome_of (src s2 (by simp))
    obtain ⟨ft, hft⟩ := Option.isSome_iff_exists.mp
      (failTarget_some hctx hcode hl arity (rng (.Label l) (by simp)))
    obtain ⟨⟨e, sg⟩, hf⟩ := fl f4
    simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
      lowerStructured, lowerFloat, lowerBitsExtra, hv1, hv2, hft, hf]


/-! ### A decoded module -/

/-- **The second batch's groups lower** in a module `decode_module` returns (`d`; `m` shares its
code, atoms and literals, as `Top.stripReflection` does) whose instructions all have a shape
`fragment_shape_ok` accepts, when its atoms are names of `link` and its literals are the values
`literalValues` gives and all convert. -/
theorem batch2_of_decoded {bytes : Slice U8} {d m : BeamModule} {link : Frontend.Linkage}
    {literals : List (Option FullVal)} (h : beam.decode_module bytes = ok (.Ok d))
    (hcode : m.code = d.code) (hatoms : m.atoms = d.atoms) (hlits : m.literals = d.literals)
    (atomsIn : ∀ a ∈ d.atoms.val, a ∈ link.names)
    (litLen : literals.length = d.literals.val.length) (litSome : ∀ x ∈ literals, x.isSome)
    (hvals : Frontend.literalValues link m.literals.val = ok literals)
    (shaped : Frontend.FragmentCheck.ShapedAll m) :
    Fragment.GroupLowers link m literals Fragment.floatOps ∧
    Fragment.GroupLowers link m literals Fragment.tupleRecordOps ∧
    Fragment.GroupLowers link m literals Fragment.bitOps ∧
    Fragment.GroupLowers link m literals Fragment.startMatchOps ∧
    Fragment.GroupLowers link m literals Fragment.bitFlagsOps := by
  obtain ⟨dv, hl, ops⟩ := decode_module_operands h
  have arity := fun ins mem => check_instr_operands_arity (ops ins mem)
  have facts : ∀ (index : Nat) (ins : BeamInstr), m.code.val[index]? = some ins →
      beam.validate.check_instr_operands d (alloc.vec.Vec.deref dv) ins = ok (.Ok ()) ∧
        beam.validate.fragment_shape_ok m ins = ok true := by
    intro index ins hins
    have mem : ins ∈ d.code.val := by rw [← hcode]; exact List.mem_of_getElem? hins
    exact ⟨ops ins mem, shaped index ins hins⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ctx hctx index ins hins op pc _
    obtain ⟨hops, hshape⟩ := facts index ins hins
    exact float_lowers hctx hatoms hlits atomsIn litLen litSome hops hshape op
  · intro ctx hctx index ins hins op pc _
    obtain ⟨hops, hshape⟩ := facts index ins hins
    exact tupleRecord_lowers hctx hcode hatoms hlits hl arity atomsIn litLen litSome hops hshape op
  · intro ctx hctx index ins hins op pc _
    obtain ⟨hops, hshape⟩ := facts index ins hins
    exact bits_lowers hctx hcode hatoms hlits hl arity atomsIn litLen litSome hvals hops hshape op
  · intro ctx hctx index ins hins op pc _
    obtain ⟨hops, hshape⟩ := facts index ins hins
    exact startMatch_lowers hctx hcode hatoms hlits hl arity atomsIn litLen litSome hops hshape op
  · intro ctx hctx index ins hins op pc _
    obtain ⟨hops, hshape⟩ := facts index ins hins
    exact bitFlags_lowers hctx hcode hatoms hlits hl arity atomsIn litLen litSome hvals hops
      hshape op


/-! ### `MOVE-DST-PLAIN` -/

/-- **`fragment_shape_ok` of `move`**: the destination is a plain X or Y register, never a typed
register. -/
theorem shape_move_dst {m : BeamModule} {ins : BeamInstr} {a b : BeamArg}
    (hop : ins.opcode.val = 64) (hargs : ins.args.val = [a, b])
    (h : beam.validate.fragment_shape_ok m ins = ok true) :
    ∀ r isY ty, b ≠ .TypedReg r isY ty := by
  have e : ins.opcode = 64#u16 := UScalar.eq_of_val_eq hop
  unfold beam.validate.fragment_shape_ok at h
  simp (config := { decide := true }) only [e, beam.opcodes.OP_FMOVE, beam.opcodes.OP_FADD, beam.opcodes.OP_FSUB, beam.opcodes.OP_FMUL, beam.opcodes.OP_FDIV, beam.opcodes.OP_FNEGATE, beam.opcodes.OP_SET_TUPLE_ELEMENT, beam.opcodes.OP_GET_RECORD_FIELD, beam.opcodes.OP_BS_GET_FLOAT2, beam.opcodes.OP_BS_GET_UTF8, beam.opcodes.OP_BS_SKIP_UTF8, beam.opcodes.OP_BS_GET_UTF16, beam.opcodes.OP_BS_SKIP_UTF16, beam.opcodes.OP_BS_GET_UTF32, beam.opcodes.OP_BS_SKIP_UTF32, beam.opcodes.OP_BS_START_MATCH4, beam.opcodes.OP_BS_GET_INTEGER2, beam.opcodes.OP_BS_GET_BINARY2, beam.opcodes.OP_BS_SKIP_BITS2, beam.opcodes.OP_BS_CREATE_BIN, beam.opcodes.OP_BS_MATCH, beam.opcodes.OP_MOVE, ↓reduceIte] at h
  rw [vidx hargs (i := 1#usize) (by simp), bind_ok] at h
  intro r isY ty hb
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, hb] at h
  have h2 : false = true := Result.ok_injective h
  cases h2

/-- A module that passed the certified build's fragment check moves only into plain registers. -/
theorem move_dst_plain {m : BeamModule} (shaped : Frontend.FragmentCheck.ShapedAll m)
    {j : Nat} {ins : BeamInstr} (hins : m.code.val[j]? = some ins) (hop : ins.opcode.val = 64)
    {a b : BeamArg} (hargs : ins.args.val = [a, b]) : ∀ r isY ty, b ≠ .TypedReg r isY ty :=
  shape_move_dst hop hargs (shaped j ins hins)

end BeamcProofs.Top.Loader

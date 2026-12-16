import BeamcProofs.Top.DecodeProj
import BeamcProofs.Top.LiftAdmitPlacedSelect

/-! **`select_val` (59) projects** (tests family, F-B): on a decoded narrow module, a `select_val`
on an x register, with a nonzero fail label and key/label pairs whose keys are table keys and whose
labels are nonzero, lowers under `LiftGuard.lowerSource` (the extended source's `decodeSelect`):
the subject is a register, every key a source (an atom of the module's linked atom table, a small
or unsigned integer), and every label a defined label the module's offsets resolve. -/

namespace BeamcProofs.Top.DecodeProj

open Aeneas Aeneas.Std Result beamc_core beam
open BeamcProofs.Spec FullMachine
open BeamcProofs.Frontend
open BeamcProofs.Sim.BeamToSsa
open private decodeTypeGuardKind from BeamcProofs.Sim.BeamToSsa.LiftGuard

/-- **The `projects` case of `select_val`.** -/
theorem proj_select_core {link : Linkage} {m d : BeamModule} {bytes : Slice U8}
    (hd : beam.decode_module bytes = ok (.Ok d)) (hm : m = stripReflection d)
    (atomsIn : ∀ a ∈ m.atoms.val, a ∈ link.names) (narrow : TablesNarrow m)
    {lits : List (Option FullVal)} {ctx : Context} (hctx : moduleContext link m lits = some ctx)
    {ins : BeamInstr} (mem : ins ∈ m.code.val) (op : ins.opcode.val = 59)
    {r f : U32} {entries : alloc.vec.Vec BeamArg}
    (args : ins.args.val = [.XReg r, .Label f, .List entries]) (failNonzero : f.val ≠ 0)
    (keys : LiftB0Select.SwitchKeys entries.val)
    (labels : ∀ (j : Nat) (a : BeamArg), j % 2 = 1 → entries.val[j]? = some a →
      ∃ g : U32, a = .Label g ∧ g.val ≠ 0)
    (pc : Nat) : (LiftGuard.lowerSource ctx pc ins).isSome := by
  subst hm
  set m := stripReflection d with hmDef
  obtain ⟨dv, hl, ops⟩ := decode_module_operands hd
  have hops := ops ins mem
  obtain ⟨⟨rr, hr⟩, _⟩ := check_instr_operands_parts hops
  have rng : ∀ a ∈ ins.args.val, ArgInRange d (alloc.vec.Vec.deref dv) a := by
    intro a am; exact check_args_ranges_all hr a (by simpa using am)
  obtain ⟨hlink, hmod, hlit, hoff⟩ := Loader.context_eq hctx
  -- the list items are in range
  have itemsIn : ∀ a ∈ entries.val, ArgInRange d (alloc.vec.Vec.deref dv) a := by
    unfold beam.validate.check_args_ranges at hr
    obtain ⟨err, run, hr'⟩ := (bind_tc_ok_iff _ _ _).mp hr
    cases err with
    | some ce => simp at hr'
    | none =>
      have dv' : (alloc.vec.Vec.deref ins.args).val = ins.args.val := by
        show (Slice.from ins.args.val ins.args.property).val = ins.args.val
        rw [Slice.from_val]
      have j2 : 2 < (alloc.vec.Vec.deref ins.args).val.length := by rw [dv', args]; simp
      have this := check_args_ranges_loop_none _ none 0#usize rfl run 2 j2 (by simp)
      have at2 : (alloc.vec.Vec.deref ins.args).val[2] = .List entries := by
        simp only [dv', args]; rfl
      rw [at2] at this
      exact check_arg_ranges_list_items this
  -- a nonzero label in range resolves
  have arityAll : ∀ i ∈ d.code.val, ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 i.opcode) =
      ok (some oi) ∧ i.args.val.length = oi.arity.val := fun i im => by
    obtain ⟨oi, hoi, len, _⟩ := check_instr_operands_facts (ops i im)
    exact ⟨oi, hoi, len⟩
  have resolves : ∀ l : U32, l.val ≠ 0 → ArgInRange d (alloc.vec.Vec.deref dv) (.Label l) →
      (ctx.jumpTarget (.Label l)).isSome := by
    intro l nz inRange
    have defined : LabelDefined d l.val := by
      rcases inRange with zero | ⟨lt, set⟩
      · exact absurd zero nz
      · apply check_labels_defined hl
        have e : (alloc.vec.Vec.deref dv).val = dv.val := BeamcProofs.Ssa.deref_val dv
        have got : (alloc.vec.Vec.deref dv).val[l.val]? = some true := by
          rw [List.getElem?_eq_getElem lt]
          exact congrArg some set
        rwa [e] at got
    obtain ⟨index, tgt, inside⟩ := labelDefined_target arityAll defined
    have off : index < ctx.offsets.size := by
      rw [hoff]
      simp [hmDef, instructionOffsets, List.length_scanl, stripReflection]
      omega
    have tgtM : target ctx.module l.val = some index := by rw [hmod]; exact tgt
    simp [Context.jumpTarget, nz, Context.pc, tgtM, off]
  -- the subject
  have subject : (ctx.src (.XReg r)).isSome := by
    have small : r.val < 1024 := rng (.XReg r) (by simp [args])
    simp [Context.src, source, register, small]
  -- the keys and the labels
  have keySrc : ∀ (j : Nat) (a : BeamArg), j % 2 = 0 → j + 1 < entries.val.length →
      entries.val[j]? = some a → (ctx.src a).isSome := by
    intro j a even inside at'
    have shape := keys j a even inside at'
    have inRange := itemsIn a (List.mem_of_getElem? at')
    unfold Context.src
    rw [hlink, hmod, hlit]
    cases a with
    | Atom i =>
      have hi : i.val < m.atoms.val.length := inRange
      obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp (atomId_isSome atomsIn hi)
      simp [source, register, immediate, hid]
    | LiteralInt x => simp [source, register, immediate]
    | Unsigned n =>
      have small : n.val < 9223372036854775808 := by
        have : n.val < 2 ^ 59 := shape
        omega
      simp [source, register, immediate]
      exact small
    | _ => exact shape.elim
  have labelTarget : ∀ (j : Nat) (a : BeamArg), j % 2 = 1 → entries.val[j]? = some a →
      (ctx.jumpTarget a).isSome := by
    intro j a odd at'
    obtain ⟨g, rfl, nz⟩ := labels j a odd at'
    exact resolves g nz (itemsIn _ (List.mem_of_getElem? at'))
  have cases := LiftGuard.selectCases_isSome ctx entries.val keySrc labelTarget
  have fail := resolves f failNonzero (rng (.Label f) (by simp [args]))
  -- the decoder
  obtain ⟨s0, hs0⟩ := Option.isSome_iff_exists.mp subject
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp cases
  obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.mp fail
  have decoded : (LiftGuard.decodeSelect ctx ins).isSome := by
    unfold LiftGuard.decodeSelect
    simp [op, args, hs0, hcs, hfp]
  obtain ⟨select, hsel⟩ := Option.isSome_iff_exists.mp decoded
  have g : LiftGuard.decodeTypeGuard ctx ins = none := by
    simp [LiftGuard.decodeTypeGuard, decodeTypeGuardKind, op]
  have dd : LiftGuard.decodeData ctx ins = none := by simp [LiftGuard.decodeData, op]
  simp [LiftGuard.lowerSource, LiftF0Sites.lower_select_val_none op args, g, dd, hsel]

end BeamcProofs.Top.DecodeProj

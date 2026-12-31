import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftHop.BsMatchStep

/-!
G4-bsmatch: what `lift_bs_match_command` emits for one command, read through the production
factoring `runCommand` (`LiftRelocBitLoops.run_command_eq`). The command's tag is a module atom
whose spelling the reference decoder knows (`Frontend.BsCommandArgs`), so the lifter's string tests
on it are closed computations.
-/

set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftLiteral

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

open BeamcProofs.Ssa (bind_eq_ok)

open private runCommand run_command_eq commandAction runEnsure ensureBits runEqual runGet commandWrite
  advanceCommand offsetArg
  from BeamcProofs.Sim.BeamToSsa.LiftRelocBitLoops
open private CommandKind CommandKind.ensureLeast CommandKind.ensureExactly CommandKind.integer
  CommandKind.binary CommandKind.skip CommandKind.tail CommandKind.equal commandKind
  from BeamcProofs.Sim.BeamToSsa.LiftRelocBitLoops

/-- A tag atom's spelling, as the lifter reads it. -/
theorem atom_name_atom {state : FnLift} {input : LiftInput} {i : U32} {nm : String}
    (named : input.m.atoms.val[i.val]? = some nm) :
    FnLift.atom_name state input (.Atom i) = alloc.string.String.Insts.CoreOpsDerefDerefStr.deref nm := by
  have indexed := BeamcProofs.Sim.BeamToSsa.LiftRegisters.indexed_of_getElem? input.m.atoms
    (UScalar.cast .Usize i) nm (by simpa using named)
  simp only [FnLift.atom_name, lift, bind_ok, indexed]

/-- A string short enough for `usize` dereferences to its UTF-8 bytes. -/
theorem deref_small {s : String} (h : (utf8Bytes s).length ≤ 4294967295) :
    ∃ t : Str, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok t ∧ t.val = utf8Bytes s := by
  have fits : (utf8Bytes s).length ≤ Usize.max := by scalar_tac
  refine ⟨Slice.from (utf8Bytes s) fits, ?_, Slice.from_val _ _⟩
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
  rw [dif_pos fits]

/-! The lifter's string tests between the seven command spellings, as closed facts. -/

theorem spell_0_0 : (utf8Bytes "ensure_at_least" == (toStr "ensure_at_least").val) = true := by decide +kernel
theorem spell_0_1 : (utf8Bytes "ensure_at_least" == (toStr "ensure_exactly").val) = false := by decide +kernel
theorem spell_0_2 : (utf8Bytes "ensure_at_least" == (toStr "integer").val) = false := by decide +kernel
theorem spell_0_3 : (utf8Bytes "ensure_at_least" == (toStr "binary").val) = false := by decide +kernel
theorem spell_0_4 : (utf8Bytes "ensure_at_least" == (toStr "skip").val) = false := by decide +kernel
theorem spell_0_5 : (utf8Bytes "ensure_at_least" == (toStr "get_tail").val) = false := by decide +kernel
theorem spell_0_6 : (utf8Bytes "ensure_at_least" == (toStr "=:=").val) = false := by decide +kernel
theorem spell_1_0 : (utf8Bytes "ensure_exactly" == (toStr "ensure_at_least").val) = false := by decide +kernel
theorem spell_1_1 : (utf8Bytes "ensure_exactly" == (toStr "ensure_exactly").val) = true := by decide +kernel
theorem spell_1_2 : (utf8Bytes "ensure_exactly" == (toStr "integer").val) = false := by decide +kernel
theorem spell_1_3 : (utf8Bytes "ensure_exactly" == (toStr "binary").val) = false := by decide +kernel
theorem spell_1_4 : (utf8Bytes "ensure_exactly" == (toStr "skip").val) = false := by decide +kernel
theorem spell_1_5 : (utf8Bytes "ensure_exactly" == (toStr "get_tail").val) = false := by decide +kernel
theorem spell_1_6 : (utf8Bytes "ensure_exactly" == (toStr "=:=").val) = false := by decide +kernel
theorem spell_2_0 : (utf8Bytes "integer" == (toStr "ensure_at_least").val) = false := by decide +kernel
theorem spell_2_1 : (utf8Bytes "integer" == (toStr "ensure_exactly").val) = false := by decide +kernel
theorem spell_2_2 : (utf8Bytes "integer" == (toStr "integer").val) = true := by decide +kernel
theorem spell_2_3 : (utf8Bytes "integer" == (toStr "binary").val) = false := by decide +kernel
theorem spell_2_4 : (utf8Bytes "integer" == (toStr "skip").val) = false := by decide +kernel
theorem spell_2_5 : (utf8Bytes "integer" == (toStr "get_tail").val) = false := by decide +kernel
theorem spell_2_6 : (utf8Bytes "integer" == (toStr "=:=").val) = false := by decide +kernel
theorem spell_3_0 : (utf8Bytes "binary" == (toStr "ensure_at_least").val) = false := by decide +kernel
theorem spell_3_1 : (utf8Bytes "binary" == (toStr "ensure_exactly").val) = false := by decide +kernel
theorem spell_3_2 : (utf8Bytes "binary" == (toStr "integer").val) = false := by decide +kernel
theorem spell_3_3 : (utf8Bytes "binary" == (toStr "binary").val) = true := by decide +kernel
theorem spell_3_4 : (utf8Bytes "binary" == (toStr "skip").val) = false := by decide +kernel
theorem spell_3_5 : (utf8Bytes "binary" == (toStr "get_tail").val) = false := by decide +kernel
theorem spell_3_6 : (utf8Bytes "binary" == (toStr "=:=").val) = false := by decide +kernel
theorem spell_4_0 : (utf8Bytes "skip" == (toStr "ensure_at_least").val) = false := by decide +kernel
theorem spell_4_1 : (utf8Bytes "skip" == (toStr "ensure_exactly").val) = false := by decide +kernel
theorem spell_4_2 : (utf8Bytes "skip" == (toStr "integer").val) = false := by decide +kernel
theorem spell_4_3 : (utf8Bytes "skip" == (toStr "binary").val) = false := by decide +kernel
theorem spell_4_4 : (utf8Bytes "skip" == (toStr "skip").val) = true := by decide +kernel
theorem spell_4_5 : (utf8Bytes "skip" == (toStr "get_tail").val) = false := by decide +kernel
theorem spell_4_6 : (utf8Bytes "skip" == (toStr "=:=").val) = false := by decide +kernel
theorem spell_5_0 : (utf8Bytes "get_tail" == (toStr "ensure_at_least").val) = false := by decide +kernel
theorem spell_5_1 : (utf8Bytes "get_tail" == (toStr "ensure_exactly").val) = false := by decide +kernel
theorem spell_5_2 : (utf8Bytes "get_tail" == (toStr "integer").val) = false := by decide +kernel
theorem spell_5_3 : (utf8Bytes "get_tail" == (toStr "binary").val) = false := by decide +kernel
theorem spell_5_4 : (utf8Bytes "get_tail" == (toStr "skip").val) = false := by decide +kernel
theorem spell_5_5 : (utf8Bytes "get_tail" == (toStr "get_tail").val) = true := by decide +kernel
theorem spell_5_6 : (utf8Bytes "get_tail" == (toStr "=:=").val) = false := by decide +kernel
theorem spell_6_0 : (utf8Bytes "=:=" == (toStr "ensure_at_least").val) = false := by decide +kernel
theorem spell_6_1 : (utf8Bytes "=:=" == (toStr "ensure_exactly").val) = false := by decide +kernel
theorem spell_6_2 : (utf8Bytes "=:=" == (toStr "integer").val) = false := by decide +kernel
theorem spell_6_3 : (utf8Bytes "=:=" == (toStr "binary").val) = false := by decide +kernel
theorem spell_6_4 : (utf8Bytes "=:=" == (toStr "skip").val) = false := by decide +kernel
theorem spell_6_5 : (utf8Bytes "=:=" == (toStr "get_tail").val) = false := by decide +kernel
theorem spell_6_6 : (utf8Bytes "=:=" == (toStr "=:=").val) = true := by decide +kernel

theorem kind_ensure_least {t : Str} (spelled : t.val = utf8Bytes "ensure_at_least") :
    commandKind t = ok CommandKind.ensureLeast := by
  simp only [spelled, bind_ok, commandKind, Str.Insts.CoreCmpPartialEqStr.eq, Slice.from_val, ite_true, ite_false,
    Bool.false_eq_true, spell_0_0, spell_0_1, spell_0_2, spell_0_3, spell_0_4, spell_0_5, spell_0_6, spell_1_0, spell_1_1, spell_1_2, spell_1_3, spell_1_4, spell_1_5, spell_1_6, spell_2_0, spell_2_1, spell_2_2, spell_2_3, spell_2_4, spell_2_5, spell_2_6, spell_3_0, spell_3_1, spell_3_2, spell_3_3, spell_3_4, spell_3_5, spell_3_6, spell_4_0, spell_4_1, spell_4_2, spell_4_3, spell_4_4, spell_4_5, spell_4_6, spell_5_0, spell_5_1, spell_5_2, spell_5_3, spell_5_4, spell_5_5, spell_5_6, spell_6_0, spell_6_1, spell_6_2, spell_6_3, spell_6_4, spell_6_5, spell_6_6]

theorem kind_ensure_exactly {t : Str} (spelled : t.val = utf8Bytes "ensure_exactly") :
    commandKind t = ok CommandKind.ensureExactly := by
  simp only [spelled, bind_ok, commandKind, Str.Insts.CoreCmpPartialEqStr.eq, Slice.from_val, ite_true, ite_false,
    Bool.false_eq_true, spell_0_0, spell_0_1, spell_0_2, spell_0_3, spell_0_4, spell_0_5, spell_0_6, spell_1_0, spell_1_1, spell_1_2, spell_1_3, spell_1_4, spell_1_5, spell_1_6, spell_2_0, spell_2_1, spell_2_2, spell_2_3, spell_2_4, spell_2_5, spell_2_6, spell_3_0, spell_3_1, spell_3_2, spell_3_3, spell_3_4, spell_3_5, spell_3_6, spell_4_0, spell_4_1, spell_4_2, spell_4_3, spell_4_4, spell_4_5, spell_4_6, spell_5_0, spell_5_1, spell_5_2, spell_5_3, spell_5_4, spell_5_5, spell_5_6, spell_6_0, spell_6_1, spell_6_2, spell_6_3, spell_6_4, spell_6_5, spell_6_6]

theorem kind_equal {t : Str} (spelled : t.val = utf8Bytes "=:=") :
    commandKind t = ok CommandKind.equal := by
  simp only [spelled, bind_ok, commandKind, Str.Insts.CoreCmpPartialEqStr.eq, Slice.from_val, ite_true, ite_false,
    Bool.false_eq_true, spell_0_0, spell_0_1, spell_0_2, spell_0_3, spell_0_4, spell_0_5, spell_0_6, spell_1_0, spell_1_1, spell_1_2, spell_1_3, spell_1_4, spell_1_5, spell_1_6, spell_2_0, spell_2_1, spell_2_2, spell_2_3, spell_2_4, spell_2_5, spell_2_6, spell_3_0, spell_3_1, spell_3_2, spell_3_3, spell_3_4, spell_3_5, spell_3_6, spell_4_0, spell_4_1, spell_4_2, spell_4_3, spell_4_4, spell_4_5, spell_4_6, spell_5_0, spell_5_1, spell_5_2, spell_5_3, spell_5_4, spell_5_5, spell_5_6, spell_6_0, spell_6_1, spell_6_2, spell_6_3, spell_6_4, spell_6_5, spell_6_6]

theorem kind_integer {t : Str} (spelled : t.val = utf8Bytes "integer") :
    commandKind t = ok CommandKind.integer := by
  simp only [spelled, bind_ok, commandKind, Str.Insts.CoreCmpPartialEqStr.eq, Slice.from_val, ite_true, ite_false,
    Bool.false_eq_true, spell_0_0, spell_0_1, spell_0_2, spell_0_3, spell_0_4, spell_0_5, spell_0_6, spell_1_0, spell_1_1, spell_1_2, spell_1_3, spell_1_4, spell_1_5, spell_1_6, spell_2_0, spell_2_1, spell_2_2, spell_2_3, spell_2_4, spell_2_5, spell_2_6, spell_3_0, spell_3_1, spell_3_2, spell_3_3, spell_3_4, spell_3_5, spell_3_6, spell_4_0, spell_4_1, spell_4_2, spell_4_3, spell_4_4, spell_4_5, spell_4_6, spell_5_0, spell_5_1, spell_5_2, spell_5_3, spell_5_4, spell_5_5, spell_5_6, spell_6_0, spell_6_1, spell_6_2, spell_6_3, spell_6_4, spell_6_5, spell_6_6]

theorem kind_binary {t : Str} (spelled : t.val = utf8Bytes "binary") :
    commandKind t = ok CommandKind.binary := by
  simp only [spelled, bind_ok, commandKind, Str.Insts.CoreCmpPartialEqStr.eq, Slice.from_val, ite_true, ite_false,
    Bool.false_eq_true, spell_0_0, spell_0_1, spell_0_2, spell_0_3, spell_0_4, spell_0_5, spell_0_6, spell_1_0, spell_1_1, spell_1_2, spell_1_3, spell_1_4, spell_1_5, spell_1_6, spell_2_0, spell_2_1, spell_2_2, spell_2_3, spell_2_4, spell_2_5, spell_2_6, spell_3_0, spell_3_1, spell_3_2, spell_3_3, spell_3_4, spell_3_5, spell_3_6, spell_4_0, spell_4_1, spell_4_2, spell_4_3, spell_4_4, spell_4_5, spell_4_6, spell_5_0, spell_5_1, spell_5_2, spell_5_3, spell_5_4, spell_5_5, spell_5_6, spell_6_0, spell_6_1, spell_6_2, spell_6_3, spell_6_4, spell_6_5, spell_6_6]

theorem kind_skip {t : Str} (spelled : t.val = utf8Bytes "skip") :
    commandKind t = ok CommandKind.skip := by
  simp only [spelled, bind_ok, commandKind, Str.Insts.CoreCmpPartialEqStr.eq, Slice.from_val, ite_true, ite_false,
    Bool.false_eq_true, spell_0_0, spell_0_1, spell_0_2, spell_0_3, spell_0_4, spell_0_5, spell_0_6, spell_1_0, spell_1_1, spell_1_2, spell_1_3, spell_1_4, spell_1_5, spell_1_6, spell_2_0, spell_2_1, spell_2_2, spell_2_3, spell_2_4, spell_2_5, spell_2_6, spell_3_0, spell_3_1, spell_3_2, spell_3_3, spell_3_4, spell_3_5, spell_3_6, spell_4_0, spell_4_1, spell_4_2, spell_4_3, spell_4_4, spell_4_5, spell_4_6, spell_5_0, spell_5_1, spell_5_2, spell_5_3, spell_5_4, spell_5_5, spell_5_6, spell_6_0, spell_6_1, spell_6_2, spell_6_3, spell_6_4, spell_6_5, spell_6_6]

theorem kind_tail {t : Str} (spelled : t.val = utf8Bytes "get_tail") :
    commandKind t = ok CommandKind.tail := by
  simp only [spelled, bind_ok, commandKind, Str.Insts.CoreCmpPartialEqStr.eq, Slice.from_val, ite_true, ite_false,
    Bool.false_eq_true, spell_0_0, spell_0_1, spell_0_2, spell_0_3, spell_0_4, spell_0_5, spell_0_6, spell_1_0, spell_1_1, spell_1_2, spell_1_3, spell_1_4, spell_1_5, spell_1_6, spell_2_0, spell_2_1, spell_2_2, spell_2_3, spell_2_4, spell_2_5, spell_2_6, spell_3_0, spell_3_1, spell_3_2, spell_3_3, spell_3_4, spell_3_5, spell_3_6, spell_4_0, spell_4_1, spell_4_2, spell_4_3, spell_4_4, spell_4_5, spell_4_6, spell_5_0, spell_5_1, spell_5_2, spell_5_3, spell_5_4, spell_5_5, spell_5_6, spell_6_0, spell_6_1, spell_6_2, spell_6_3, spell_6_4, spell_6_5, spell_6_6]

theorem cmd_len_least {state : FnLift} {input : LiftInput} {i : U32} {idx : Usize}
    (named : input.m.atoms.val[i.val]? = some "ensure_at_least") :
    FnLift.bs_cmd_len state input (.Atom i) idx = ok (.Ok 2#usize) := by
  obtain ⟨_, eq, spelled⟩ := deref_small (s := "ensure_at_least") (by decide +kernel)
  simp only [FnLift.bs_cmd_len, atom_name_atom named, eq, spelled, bind_ok, Str.Insts.CoreCmpPartialEqStr.eq,
    Slice.from_val, ite_true, ite_false, Bool.false_eq_true, spell_0_0, spell_0_1, spell_0_2, spell_0_3, spell_0_4, spell_0_5, spell_0_6, spell_1_0, spell_1_1, spell_1_2, spell_1_3, spell_1_4, spell_1_5, spell_1_6, spell_2_0, spell_2_1, spell_2_2, spell_2_3, spell_2_4, spell_2_5, spell_2_6, spell_3_0, spell_3_1, spell_3_2, spell_3_3, spell_3_4, spell_3_5, spell_3_6, spell_4_0, spell_4_1, spell_4_2, spell_4_3, spell_4_4, spell_4_5, spell_4_6, spell_5_0, spell_5_1, spell_5_2, spell_5_3, spell_5_4, spell_5_5, spell_5_6, spell_6_0, spell_6_1, spell_6_2, spell_6_3, spell_6_4, spell_6_5, spell_6_6]

theorem cmd_len_exactly {state : FnLift} {input : LiftInput} {i : U32} {idx : Usize}
    (named : input.m.atoms.val[i.val]? = some "ensure_exactly") :
    FnLift.bs_cmd_len state input (.Atom i) idx = ok (.Ok 1#usize) := by
  obtain ⟨_, eq, spelled⟩ := deref_small (s := "ensure_exactly") (by decide +kernel)
  simp only [FnLift.bs_cmd_len, atom_name_atom named, eq, spelled, bind_ok, Str.Insts.CoreCmpPartialEqStr.eq,
    Slice.from_val, ite_true, ite_false, Bool.false_eq_true, spell_0_0, spell_0_1, spell_0_2, spell_0_3, spell_0_4, spell_0_5, spell_0_6, spell_1_0, spell_1_1, spell_1_2, spell_1_3, spell_1_4, spell_1_5, spell_1_6, spell_2_0, spell_2_1, spell_2_2, spell_2_3, spell_2_4, spell_2_5, spell_2_6, spell_3_0, spell_3_1, spell_3_2, spell_3_3, spell_3_4, spell_3_5, spell_3_6, spell_4_0, spell_4_1, spell_4_2, spell_4_3, spell_4_4, spell_4_5, spell_4_6, spell_5_0, spell_5_1, spell_5_2, spell_5_3, spell_5_4, spell_5_5, spell_5_6, spell_6_0, spell_6_1, spell_6_2, spell_6_3, spell_6_4, spell_6_5, spell_6_6]

theorem cmd_len_integer {state : FnLift} {input : LiftInput} {i : U32} {idx : Usize}
    (named : input.m.atoms.val[i.val]? = some "integer") :
    FnLift.bs_cmd_len state input (.Atom i) idx = ok (.Ok 5#usize) := by
  obtain ⟨_, eq, spelled⟩ := deref_small (s := "integer") (by decide +kernel)
  simp only [FnLift.bs_cmd_len, atom_name_atom named, eq, spelled, bind_ok, Str.Insts.CoreCmpPartialEqStr.eq,
    Slice.from_val, ite_true, ite_false, Bool.false_eq_true, spell_0_0, spell_0_1, spell_0_2, spell_0_3, spell_0_4, spell_0_5, spell_0_6, spell_1_0, spell_1_1, spell_1_2, spell_1_3, spell_1_4, spell_1_5, spell_1_6, spell_2_0, spell_2_1, spell_2_2, spell_2_3, spell_2_4, spell_2_5, spell_2_6, spell_3_0, spell_3_1, spell_3_2, spell_3_3, spell_3_4, spell_3_5, spell_3_6, spell_4_0, spell_4_1, spell_4_2, spell_4_3, spell_4_4, spell_4_5, spell_4_6, spell_5_0, spell_5_1, spell_5_2, spell_5_3, spell_5_4, spell_5_5, spell_5_6, spell_6_0, spell_6_1, spell_6_2, spell_6_3, spell_6_4, spell_6_5, spell_6_6]

theorem cmd_len_binary {state : FnLift} {input : LiftInput} {i : U32} {idx : Usize}
    (named : input.m.atoms.val[i.val]? = some "binary") :
    FnLift.bs_cmd_len state input (.Atom i) idx = ok (.Ok 5#usize) := by
  obtain ⟨_, eq, spelled⟩ := deref_small (s := "binary") (by decide +kernel)
  simp only [FnLift.bs_cmd_len, atom_name_atom named, eq, spelled, bind_ok, Str.Insts.CoreCmpPartialEqStr.eq,
    Slice.from_val, ite_true, ite_false, Bool.false_eq_true, spell_0_0, spell_0_1, spell_0_2, spell_0_3, spell_0_4, spell_0_5, spell_0_6, spell_1_0, spell_1_1, spell_1_2, spell_1_3, spell_1_4, spell_1_5, spell_1_6, spell_2_0, spell_2_1, spell_2_2, spell_2_3, spell_2_4, spell_2_5, spell_2_6, spell_3_0, spell_3_1, spell_3_2, spell_3_3, spell_3_4, spell_3_5, spell_3_6, spell_4_0, spell_4_1, spell_4_2, spell_4_3, spell_4_4, spell_4_5, spell_4_6, spell_5_0, spell_5_1, spell_5_2, spell_5_3, spell_5_4, spell_5_5, spell_5_6, spell_6_0, spell_6_1, spell_6_2, spell_6_3, spell_6_4, spell_6_5, spell_6_6]

theorem cmd_len_skip {state : FnLift} {input : LiftInput} {i : U32} {idx : Usize}
    (named : input.m.atoms.val[i.val]? = some "skip") :
    FnLift.bs_cmd_len state input (.Atom i) idx = ok (.Ok 1#usize) := by
  obtain ⟨_, eq, spelled⟩ := deref_small (s := "skip") (by decide +kernel)
  simp only [FnLift.bs_cmd_len, atom_name_atom named, eq, spelled, bind_ok, Str.Insts.CoreCmpPartialEqStr.eq,
    Slice.from_val, ite_true, ite_false, Bool.false_eq_true, spell_0_0, spell_0_1, spell_0_2, spell_0_3, spell_0_4, spell_0_5, spell_0_6, spell_1_0, spell_1_1, spell_1_2, spell_1_3, spell_1_4, spell_1_5, spell_1_6, spell_2_0, spell_2_1, spell_2_2, spell_2_3, spell_2_4, spell_2_5, spell_2_6, spell_3_0, spell_3_1, spell_3_2, spell_3_3, spell_3_4, spell_3_5, spell_3_6, spell_4_0, spell_4_1, spell_4_2, spell_4_3, spell_4_4, spell_4_5, spell_4_6, spell_5_0, spell_5_1, spell_5_2, spell_5_3, spell_5_4, spell_5_5, spell_5_6, spell_6_0, spell_6_1, spell_6_2, spell_6_3, spell_6_4, spell_6_5, spell_6_6]

theorem cmd_len_tail {state : FnLift} {input : LiftInput} {i : U32} {idx : Usize}
    (named : input.m.atoms.val[i.val]? = some "get_tail") :
    FnLift.bs_cmd_len state input (.Atom i) idx = ok (.Ok 3#usize) := by
  obtain ⟨_, eq, spelled⟩ := deref_small (s := "get_tail") (by decide +kernel)
  simp only [FnLift.bs_cmd_len, atom_name_atom named, eq, spelled, bind_ok, Str.Insts.CoreCmpPartialEqStr.eq,
    Slice.from_val, ite_true, ite_false, Bool.false_eq_true, spell_0_0, spell_0_1, spell_0_2, spell_0_3, spell_0_4, spell_0_5, spell_0_6, spell_1_0, spell_1_1, spell_1_2, spell_1_3, spell_1_4, spell_1_5, spell_1_6, spell_2_0, spell_2_1, spell_2_2, spell_2_3, spell_2_4, spell_2_5, spell_2_6, spell_3_0, spell_3_1, spell_3_2, spell_3_3, spell_3_4, spell_3_5, spell_3_6, spell_4_0, spell_4_1, spell_4_2, spell_4_3, spell_4_4, spell_4_5, spell_4_6, spell_5_0, spell_5_1, spell_5_2, spell_5_3, spell_5_4, spell_5_5, spell_5_6, spell_6_0, spell_6_1, spell_6_2, spell_6_3, spell_6_4, spell_6_5, spell_6_6]

theorem cmd_len_equal {state : FnLift} {input : LiftInput} {i : U32} {idx : Usize}
    (named : input.m.atoms.val[i.val]? = some "=:=") :
    FnLift.bs_cmd_len state input (.Atom i) idx = ok (.Ok 3#usize) := by
  obtain ⟨_, eq, spelled⟩ := deref_small (s := "=:=") (by decide +kernel)
  simp only [FnLift.bs_cmd_len, atom_name_atom named, eq, spelled, bind_ok, Str.Insts.CoreCmpPartialEqStr.eq,
    Slice.from_val, ite_true, ite_false, Bool.false_eq_true, spell_0_0, spell_0_1, spell_0_2, spell_0_3, spell_0_4, spell_0_5, spell_0_6, spell_1_0, spell_1_1, spell_1_2, spell_1_3, spell_1_4, spell_1_5, spell_1_6, spell_2_0, spell_2_1, spell_2_2, spell_2_3, spell_2_4, spell_2_5, spell_2_6, spell_3_0, spell_3_1, spell_3_2, spell_3_3, spell_3_4, spell_3_5, spell_3_6, spell_4_0, spell_4_1, spell_4_2, spell_4_3, spell_4_4, spell_4_5, spell_4_6, spell_5_0, spell_5_1, spell_5_2, spell_5_3, spell_5_4, spell_5_5, spell_5_6, spell_6_0, spell_6_1, spell_6_2, spell_6_3, spell_6_4, spell_6_5, spell_6_6]

/-- A `usize` sum that succeeded has the sum's value. -/
theorem usize_add_val {a b c : Usize} (h : a + b = ok c) : c.val = a.val + b.val := by
  have arithmetic := UScalar.add_equiv a b
  rw [h] at arithmetic
  simpa using arithmetic.2.1

/-- An in-range slice read. -/
theorem slice_read {α} {s : Slice α} {i : Usize} {x : α} (h : s.val[i.val]? = some x) :
    Slice.index_usize s i = ok x := by
  simp [Slice.index_usize, h]

/-- A slice read at `k + offset`. -/
theorem offset_read {args : Slice beam.BeamArg} {k offset : Usize} {x : beam.BeamArg}
    (run : offsetArg args k offset = ok x) :
    ∃ slot : Usize, slot.val = k.val + offset.val ∧ args.val[slot.val]? = some x := by
  unfold offsetArg at run
  obtain ⟨slot, slotRun, read⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, value⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
  exact ⟨slot, usize_add_val slotRun, by rw [List.getElem?_eq_getElem inside, value]⟩

/-- The lifter's 32-bit unit read of an immediate succeeds exactly when the value fits, and is then
that value. -/
theorem uarg32_unsigned {state ready : FnLift} {input : LiftInput} {idx : Usize} {u : U64} {unit : U32}
    (step : checkedStep (FnLift.uarg32 state input (.Unsigned u) idx) state = ok (.Ok unit, ready)) :
    ready = state ∧ unit = UScalar.cast .U32 u ∧ u.val < 2 ^ 32 := by
  unfold checkedStep at step
  obtain ⟨status, read, done⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨statusEq, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  subst statusEq
  unfold FnLift.uarg32 at read
  simp only [FnLift.uarg, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift] at read
  split at read
  · obtain ⟨_, _, bad⟩ := (bind_eq_ok _ _ _).mp read
    cases Result.ok_injective bad
  · rename_i small
    cases Result.ok_injective read
    refine ⟨rfl, rfl, ?_⟩
    have bound : (UScalar.cast .U64 core.num.U32.MAX : U64).val = 4294967295 := by
      first | rfl | decide | simp [UScalar.cast_val_eq, core.num.U32.MAX]
    have : ¬ (UScalar.cast .U64 core.num.U32.MAX : U64).val < u.val := small
    omega

/-- With no enclosing handler, `exc_edge` gives no edge and keeps the state. -/
theorem exc_edge_none {state after : FnLift} {input : LiftInput} {idx : Usize} {exc : Option ssa.BlockId}
    (empty : state.hstack.val = []) (run : FnLift.exc_edge state input idx = ok (.Ok exc, after)) :
    exc = none ∧ after = state := by
  unfold FnLift.exc_edge at run
  have isEmpty : alloc.vec.Vec.is_empty state.hstack = ok true := by
    simp [alloc.vec.Vec.is_empty, empty]
  rw [isEmpty, bind_ok, if_pos rfl] at run
  obtain ⟨found, kept⟩ := Prod.mk.inj (Result.ok_injective run)
  cases found
  exact ⟨rfl, kept.symm⟩

/-- **`ensure_at_least` with a small size.** The lifter emits the test
`BsEnsureAtLeast size unit` on the context and moves the cursor past the command's two operands. -/
theorem ensure_least_test {state next : FnLift} {input : LiftInput} {commands : Slice beam.BeamArg}
    {k k' : Usize} {ctx : ssa.ValId} {fail : U32} {idx : Usize} {i : U32} {w u : U64}
    (tagAt : commands.val[k.val]? = some (.Atom i))
    (named : input.m.atoms.val[i.val]? = some "ensure_at_least")
    (sizeAt : commands.val[k.val + 1]? = some (.Unsigned w))
    (unitAt : commands.val[k.val + 2]? = some (.Unsigned u))
    (run : FnLift.lift_bs_match_command state input commands k ctx fail idx = ok (.Ok k', next)) :
    FnLift.test state input (.BsEnsureAtLeast w (UScalar.cast .U32 u)) (oneValue ctx) fail idx =
      ok (.Ok (), next) ∧ k'.val = k.val + 3 ∧ u.val < 2 ^ 32 := by
  rw [run_command_eq] at run
  unfold runCommand at run
  rw [slice_read tagAt, bind_ok] at run
  obtain ⟨len, ready, lenRun, run⟩ := lift_continue_success run
  rw [checkedStep, cmd_len_least named, bind_ok] at lenRun
  obtain ⟨lenEq, rfl⟩ := Prod.mk.inj (Result.ok_injective lenRun)
  cases lenEq
  obtain ⟨limit, limitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  by_cases truncated : limit ≥ commands.len
  · rw [if_pos truncated] at run
    obtain ⟨_, _, bad⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective bad)).1
  rw [if_neg truncated] at run
  obtain ⟨_, eq, spelled⟩ := deref_small (s := "ensure_at_least") (by decide +kernel)
  rw [atom_name_atom named, eq, bind_ok, kind_ensure_least spelled, bind_ok] at run
  simp only [commandAction, runEnsure] at run
  obtain ⟨size, sizeRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨sizeSlot, sizeSlotVal, sizeRead⟩ := offset_read sizeRun
  have sizeSlotEq : sizeSlot.val = k.val + 1 := by rw [sizeSlotVal]; rfl
  rw [sizeSlotEq] at sizeRead
  rw [sizeAt] at sizeRead
  cases sizeRead
  simp only [↓reduceIte] at run
  obtain ⟨unitArg, unitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨unitSlot, unitSlotVal, unitRead⟩ := offset_read unitRun
  have unitSlotEq : unitSlot.val = k.val + 2 := by rw [unitSlotVal]; rfl
  rw [unitSlotEq] at unitRead
  rw [unitAt] at unitRead
  cases unitRead
  obtain ⟨unit, ready, unitStep, run⟩ := lift_continue_success run
  obtain ⟨rfl, rfl, unitFits⟩ := uarg32_unsigned unitStep
  simp only [ensureBits] at run
  rw [show BeamcCore.Lift.ssa.lift.unsigned_overflow (.Unsigned w) = ok false from rfl, bind_ok] at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨bits, ready, bitsStep, run⟩ := lift_continue_success run
  simp only [checkedStep, FnLift.uarg, bind_ok] at bitsStep
  obtain ⟨bitsEq, rfl⟩ := Prod.mk.inj (Result.ok_injective bitsStep)
  cases bitsEq
  obtain ⟨_, after, testRun, run⟩ := lift_continue_success run
  unfold advanceCommand at run
  obtain ⟨width, widthRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cursor, cursorRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  cases sameCursor
  refine ⟨testRun, ?_, unitFits⟩
  rw [usize_add_val cursorRun, usize_add_val widthRun]
  rfl

/-- **`ensure_exactly` with a small size.** The lifter emits the test `BsEnsureExactly size` on the
context and moves the cursor past the command's operand. -/
theorem ensure_exactly_test {state next : FnLift} {input : LiftInput} {commands : Slice beam.BeamArg}
    {k k' : Usize} {ctx : ssa.ValId} {fail : U32} {idx : Usize} {i : U32} {w : U64}
    (tagAt : commands.val[k.val]? = some (.Atom i))
    (named : input.m.atoms.val[i.val]? = some "ensure_exactly")
    (sizeAt : commands.val[k.val + 1]? = some (.Unsigned w))
    (run : FnLift.lift_bs_match_command state input commands k ctx fail idx = ok (.Ok k', next)) :
    FnLift.test state input (.BsEnsureExactly w) (oneValue ctx) fail idx = ok (.Ok (), next) ∧
      k'.val = k.val + 2 := by
  rw [run_command_eq] at run
  unfold runCommand at run
  rw [slice_read tagAt, bind_ok] at run
  obtain ⟨len, ready, lenRun, run⟩ := lift_continue_success run
  rw [checkedStep, cmd_len_exactly named, bind_ok] at lenRun
  obtain ⟨lenEq, rfl⟩ := Prod.mk.inj (Result.ok_injective lenRun)
  cases lenEq
  obtain ⟨limit, limitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  by_cases truncated : limit ≥ commands.len
  · rw [if_pos truncated] at run
    obtain ⟨_, _, bad⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective bad)).1
  rw [if_neg truncated] at run
  obtain ⟨_, eq, spelled⟩ := deref_small (s := "ensure_exactly") (by decide +kernel)
  rw [atom_name_atom named, eq, bind_ok, kind_ensure_exactly spelled, bind_ok] at run
  simp only [commandAction, runEnsure] at run
  obtain ⟨sizeArg, sizeRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨sizeSlot, sizeSlotVal, sizeRead⟩ := offset_read sizeRun
  have sizeSlotEq : sizeSlot.val = k.val + 1 := by rw [sizeSlotVal]; rfl
  rw [sizeSlotEq, sizeAt] at sizeRead
  cases sizeRead
  simp only [Bool.false_eq_true, ↓reduceIte, ensureBits] at run
  rw [show BeamcCore.Lift.ssa.lift.unsigned_overflow (.Unsigned w) = ok false from rfl, bind_ok] at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨bits, ready, bitsStep, run⟩ := lift_continue_success run
  simp only [checkedStep, FnLift.uarg, bind_ok] at bitsStep
  obtain ⟨bitsEq, rfl⟩ := Prod.mk.inj (Result.ok_injective bitsStep)
  cases bitsEq
  obtain ⟨_, after, testRun, run⟩ := lift_continue_success run
  unfold advanceCommand at run
  obtain ⟨width, widthRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cursor, cursorRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  cases sameCursor
  refine ⟨testRun, ?_⟩
  rw [usize_add_val cursorRun, usize_add_val widthRun]
  rfl

/-- **`=:=` of at most 64 bits.** The lifter emits the test `BsEqual bits value` on the context and
moves the cursor past the command's three operands. -/
theorem equal_test {state next : FnLift} {input : LiftInput} {commands : Slice beam.BeamArg}
    {k k' : Usize} {ctx : ssa.ValId} {fail : U32} {idx : Usize} {i : U32} {w v : U64}
    (tagAt : commands.val[k.val]? = some (.Atom i))
    (named : input.m.atoms.val[i.val]? = some "=:=")
    (bitsAt : commands.val[k.val + 2]? = some (.Unsigned w))
    (valueAt : commands.val[k.val + 3]? = some (.Unsigned v)) (small : w.val ≤ 64)
    (run : FnLift.lift_bs_match_command state input commands k ctx fail idx = ok (.Ok k', next)) :
    FnLift.test state input (.BsEqual (UScalar.cast .U32 w) v) (oneValue ctx) fail idx =
      ok (.Ok (), next) ∧ k'.val = k.val + 4 := by
  rw [run_command_eq] at run
  unfold runCommand at run
  rw [slice_read tagAt, bind_ok] at run
  obtain ⟨len, ready, lenRun, run⟩ := lift_continue_success run
  rw [checkedStep, cmd_len_equal named, bind_ok] at lenRun
  obtain ⟨lenEq, rfl⟩ := Prod.mk.inj (Result.ok_injective lenRun)
  cases lenEq
  obtain ⟨limit, limitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  by_cases truncated : limit ≥ commands.len
  · rw [if_pos truncated] at run
    obtain ⟨_, _, bad⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective bad)).1
  rw [if_neg truncated] at run
  obtain ⟨_, eq, spelled⟩ := deref_small (s := "=:=") (by decide +kernel)
  rw [atom_name_atom named, eq, bind_ok, kind_equal spelled, bind_ok] at run
  simp only [commandAction, runEqual] at run
  obtain ⟨bitsArg, bitsRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨bitsSlot, bitsSlotVal, bitsRead⟩ := offset_read bitsRun
  have bitsSlotEq : bitsSlot.val = k.val + 2 := by rw [bitsSlotVal]; rfl
  rw [bitsSlotEq, bitsAt] at bitsRead
  cases bitsRead
  obtain ⟨bits, ready, bitsStep, run⟩ := lift_continue_success run
  simp only [checkedStep, FnLift.uarg, bind_ok] at bitsStep
  obtain ⟨bitsEq, rfl⟩ := Prod.mk.inj (Result.ok_injective bitsStep)
  cases bitsEq
  have narrow : ¬ w > 64#u64 := by scalar_tac
  rw [if_neg narrow] at run
  obtain ⟨valueArg, valueRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨valueSlot, valueSlotVal, valueRead⟩ := offset_read valueRun
  have valueSlotEq : valueSlot.val = k.val + 3 := by rw [valueSlotVal]; rfl
  rw [valueSlotEq, valueAt] at valueRead
  cases valueRead
  obtain ⟨value, ready, valueStep, run⟩ := lift_continue_success run
  simp only [checkedStep, FnLift.uarg, bind_ok] at valueStep
  obtain ⟨valueEq, rfl⟩ := Prod.mk.inj (Result.ok_injective valueStep)
  cases valueEq
  obtain ⟨_, after, testRun, run⟩ := lift_continue_success run
  unfold advanceCommand at run
  obtain ⟨width, widthRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cursor, cursorRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  cases sameCursor
  refine ⟨testRun, ?_⟩
  rw [usize_add_val cursorRun, usize_add_val widthRun]
  rfl

/-- **`integer`.** The lifter decodes the flags, reads the size operand, emits
`BsGet Integer unit flags` on the context and the size, and writes the result to the destination. -/
theorem integer_parts {state next : FnLift} {input : LiftInput} {commands : Slice beam.BeamArg}
    {k k' : Usize} {ctx : ssa.ValId} {fail : U32} {idx : Usize} {i : U32} {u : U64}
    {flagsArg sizeArg dstArg : beam.BeamArg}
    (tagAt : commands.val[k.val]? = some (.Atom i))
    (named : input.m.atoms.val[i.val]? = some "integer")
    (flagsAt : commands.val[k.val + 2]? = some flagsArg)
    (sizeAt : commands.val[k.val + 3]? = some sizeArg)
    (unitAt : commands.val[k.val + 4]? = some (.Unsigned u))
    (dstAt : commands.val[k.val + 5]? = some dstArg)
    (run : FnLift.lift_bs_match_command state input commands k ctx fail idx = ok (.Ok k', next)) :
    ∃ (flags sizeFlag : U32) (size dst : ssa.ValId) (afterRead afterExc afterPrim : FnLift) (exc : Option ssa.BlockId),
      FnLift.bs_flags state input flagsArg idx = ok (.Ok flags) ∧
      FnLift.bs_default_size_flag state input sizeArg none idx = ok (.Ok sizeFlag) ∧
      FnLift.read state input sizeArg idx = ok (.Ok size, afterRead) ∧
      FnLift.exc_edge afterRead input idx = ok (.Ok exc, afterExc) ∧
      FnLift.prim1 afterExc (.BsGet .Integer (UScalar.cast .U32 u) (flags ||| sizeFlag)) (twoValues ctx size)
        .Term exc = ok (dst, afterPrim) ∧
      FnLift.write afterPrim input dstArg dst idx = ok (.Ok (), next) ∧ k'.val = k.val + 6 ∧ u.val < 2 ^ 32 := by
  rw [run_command_eq] at run
  unfold runCommand at run
  rw [slice_read tagAt, bind_ok] at run
  obtain ⟨len, ready, lenRun, run⟩ := lift_continue_success run
  rw [checkedStep, cmd_len_integer named, bind_ok] at lenRun
  obtain ⟨lenEq, rfl⟩ := Prod.mk.inj (Result.ok_injective lenRun)
  cases lenEq
  obtain ⟨limit, limitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  by_cases truncated : limit ≥ commands.len
  · rw [if_pos truncated] at run
    obtain ⟨_, _, bad⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective bad)).1
  rw [if_neg truncated] at run
  obtain ⟨_, eq, spelled⟩ := deref_small (s := "integer") (by decide +kernel)
  rw [atom_name_atom named, eq, bind_ok, kind_integer spelled, bind_ok] at run
  simp only [commandAction, runGet] at run
  obtain ⟨sizeSlot, sizeSlotRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have sizeSlotEq : sizeSlot.val = k.val + 3 := by rw [usize_add_val sizeSlotRun]; rfl
  rw [slice_read (by rw [sizeSlotEq]; exact sizeAt), bind_ok] at run
  obtain ⟨sizeFlag, sizeState, sizeStep, run⟩ := lift_continue_success run
  simp only [checkedStep] at sizeStep
  obtain ⟨sizeStatus, sizeFlagRun, sizeDone⟩ := (bind_eq_ok _ _ _).mp sizeStep
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective sizeDone)
  obtain ⟨flagsArg, flagsRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨flagsSlot, flagsSlotVal, flagsRead⟩ := offset_read flagsRun
  have flagsSlotEq : flagsSlot.val = k.val + 2 := by rw [flagsSlotVal]; rfl
  rw [flagsSlotEq, flagsAt] at flagsRead
  cases flagsRead
  obtain ⟨flags, flagsState, flagsStep, run⟩ := lift_continue_success run
  simp only [checkedStep] at flagsStep
  obtain ⟨flagsStatus, flagsRun, flagsDone⟩ := (bind_eq_ok _ _ _).mp flagsStep
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective flagsDone)
  rw [bind_ok] at run
  obtain ⟨size, afterRead, readRun, run⟩ := lift_continue_success run
  obtain ⟨unitArg, unitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨unitSlot, unitSlotVal, unitRead⟩ := offset_read unitRun
  have unitSlotEq : unitSlot.val = k.val + 4 := by rw [unitSlotVal]; rfl
  rw [unitSlotEq, unitAt] at unitRead
  cases unitRead
  obtain ⟨unit, ready, unitStep, run⟩ := lift_continue_success run
  obtain ⟨rfl, rfl, unitFits⟩ := uarg32_unsigned unitStep
  unfold commandWrite at run
  obtain ⟨exc, afterExc, excRun, run⟩ := lift_continue_success run
  obtain ⟨⟨dst, afterPrim⟩, primRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dstArg, dstRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dstSlot, dstSlotVal, dstRead⟩ := offset_read dstRun
  have dstSlotEq : dstSlot.val = k.val + 5 := by rw [dstSlotVal]; rfl
  rw [dstSlotEq, dstAt] at dstRead
  cases dstRead
  obtain ⟨_, after, writeRun, run⟩ := lift_continue_success run
  unfold advanceCommand at run
  obtain ⟨width, widthRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cursor, cursorRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  cases sameCursor
  refine ⟨flags, sizeFlag, size, dst, _, afterExc, afterPrim, exc, flagsRun, sizeFlagRun, readRun, excRun,
    primRun, writeRun, ?_, unitFits⟩
  rw [usize_add_val cursorRun, usize_add_val widthRun]
  rfl

/-- **`binary`.** The lifter decodes the flags, reads the size operand, emits
`BsGet Binary unit flags` on the context and the size, and writes the result to the destination. -/
theorem binary_parts {state next : FnLift} {input : LiftInput} {commands : Slice beam.BeamArg}
    {k k' : Usize} {ctx : ssa.ValId} {fail : U32} {idx : Usize} {i : U32} {u : U64}
    {flagsArg sizeArg dstArg : beam.BeamArg}
    (tagAt : commands.val[k.val]? = some (.Atom i))
    (named : input.m.atoms.val[i.val]? = some "binary")
    (flagsAt : commands.val[k.val + 2]? = some flagsArg)
    (sizeAt : commands.val[k.val + 3]? = some sizeArg)
    (unitAt : commands.val[k.val + 4]? = some (.Unsigned u))
    (dstAt : commands.val[k.val + 5]? = some dstArg)
    (run : FnLift.lift_bs_match_command state input commands k ctx fail idx = ok (.Ok k', next)) :
    ∃ (flags sizeFlag : U32) (size dst : ssa.ValId) (afterRead afterExc afterPrim : FnLift) (exc : Option ssa.BlockId),
      FnLift.bs_flags state input flagsArg idx = ok (.Ok flags) ∧
      FnLift.bs_default_size_flag state input sizeArg none idx = ok (.Ok sizeFlag) ∧
      FnLift.read state input sizeArg idx = ok (.Ok size, afterRead) ∧
      FnLift.exc_edge afterRead input idx = ok (.Ok exc, afterExc) ∧
      FnLift.prim1 afterExc (.BsGet .Binary (UScalar.cast .U32 u) (flags ||| sizeFlag)) (twoValues ctx size)
        .Term exc = ok (dst, afterPrim) ∧
      FnLift.write afterPrim input dstArg dst idx = ok (.Ok (), next) ∧ k'.val = k.val + 6 ∧ u.val < 2 ^ 32 := by
  rw [run_command_eq] at run
  unfold runCommand at run
  rw [slice_read tagAt, bind_ok] at run
  obtain ⟨len, ready, lenRun, run⟩ := lift_continue_success run
  rw [checkedStep, cmd_len_binary named, bind_ok] at lenRun
  obtain ⟨lenEq, rfl⟩ := Prod.mk.inj (Result.ok_injective lenRun)
  cases lenEq
  obtain ⟨limit, limitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  by_cases truncated : limit ≥ commands.len
  · rw [if_pos truncated] at run
    obtain ⟨_, _, bad⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective bad)).1
  rw [if_neg truncated] at run
  obtain ⟨_, eq, spelled⟩ := deref_small (s := "binary") (by decide +kernel)
  rw [atom_name_atom named, eq, bind_ok, kind_binary spelled, bind_ok] at run
  simp only [commandAction, runGet] at run
  obtain ⟨sizeSlot, sizeSlotRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have sizeSlotEq : sizeSlot.val = k.val + 3 := by rw [usize_add_val sizeSlotRun]; rfl
  rw [slice_read (by rw [sizeSlotEq]; exact sizeAt), bind_ok] at run
  obtain ⟨sizeFlag, sizeState, sizeStep, run⟩ := lift_continue_success run
  simp only [checkedStep] at sizeStep
  obtain ⟨sizeStatus, sizeFlagRun, sizeDone⟩ := (bind_eq_ok _ _ _).mp sizeStep
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective sizeDone)
  obtain ⟨flagsArg, flagsRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨flagsSlot, flagsSlotVal, flagsRead⟩ := offset_read flagsRun
  have flagsSlotEq : flagsSlot.val = k.val + 2 := by rw [flagsSlotVal]; rfl
  rw [flagsSlotEq, flagsAt] at flagsRead
  cases flagsRead
  obtain ⟨flags, flagsState, flagsStep, run⟩ := lift_continue_success run
  simp only [checkedStep] at flagsStep
  obtain ⟨flagsStatus, flagsRun, flagsDone⟩ := (bind_eq_ok _ _ _).mp flagsStep
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective flagsDone)
  rw [bind_ok] at run
  obtain ⟨size, afterRead, readRun, run⟩ := lift_continue_success run
  obtain ⟨unitArg, unitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨unitSlot, unitSlotVal, unitRead⟩ := offset_read unitRun
  have unitSlotEq : unitSlot.val = k.val + 4 := by rw [unitSlotVal]; rfl
  rw [unitSlotEq, unitAt] at unitRead
  cases unitRead
  obtain ⟨unit, ready, unitStep, run⟩ := lift_continue_success run
  obtain ⟨rfl, rfl, unitFits⟩ := uarg32_unsigned unitStep
  unfold commandWrite at run
  obtain ⟨exc, afterExc, excRun, run⟩ := lift_continue_success run
  obtain ⟨⟨dst, afterPrim⟩, primRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dstArg, dstRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dstSlot, dstSlotVal, dstRead⟩ := offset_read dstRun
  have dstSlotEq : dstSlot.val = k.val + 5 := by rw [dstSlotVal]; rfl
  rw [dstSlotEq, dstAt] at dstRead
  cases dstRead
  obtain ⟨_, after, writeRun, run⟩ := lift_continue_success run
  unfold advanceCommand at run
  obtain ⟨width, widthRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cursor, cursorRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  cases sameCursor
  refine ⟨flags, sizeFlag, size, dst, _, afterExc, afterPrim, exc, flagsRun, sizeFlagRun, readRun, excRun,
    primRun, writeRun, ?_, unitFits⟩
  rw [usize_add_val cursorRun, usize_add_val widthRun]
  rfl

/-- **`skip`.** The lifter reads the size operand and emits `BsSkip Integer 1 flag` on the context
and the size; nothing is written. -/
theorem skip_parts {state next : FnLift} {input : LiftInput} {commands : Slice beam.BeamArg}
    {k k' : Usize} {ctx : ssa.ValId} {fail : U32} {idx : Usize} {i : U32} {sizeArg : beam.BeamArg}
    (tagAt : commands.val[k.val]? = some (.Atom i))
    (named : input.m.atoms.val[i.val]? = some "skip")
    (sizeAt : commands.val[k.val + 1]? = some sizeArg)
    (run : FnLift.lift_bs_match_command state input commands k ctx fail idx = ok (.Ok k', next)) :
    ∃ (size : ssa.ValId) (afterRead afterExc : FnLift) (exc : Option ssa.BlockId) (sizeFlag : U32),
      FnLift.read state input sizeArg idx = ok (.Ok size, afterRead) ∧
      FnLift.exc_edge afterRead input idx = ok (.Ok exc, afterExc) ∧
      FnLift.bs_default_size_flag state input sizeArg none idx = ok (.Ok sizeFlag) ∧
      FnLift.prim0 afterExc (.BsSkip .Integer 1#u32 sizeFlag) (twoValues ctx size) exc = ok next ∧
      k'.val = k.val + 2 := by
  rw [run_command_eq] at run
  unfold runCommand at run
  rw [slice_read tagAt, bind_ok] at run
  obtain ⟨len, ready, lenRun, run⟩ := lift_continue_success run
  rw [checkedStep, cmd_len_skip named, bind_ok] at lenRun
  obtain ⟨lenEq, rfl⟩ := Prod.mk.inj (Result.ok_injective lenRun)
  cases lenEq
  obtain ⟨limit, limitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  by_cases truncated : limit ≥ commands.len
  · rw [if_pos truncated] at run
    obtain ⟨_, _, bad⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective bad)).1
  rw [if_neg truncated] at run
  obtain ⟨_, eq, spelled⟩ := deref_small (s := "skip") (by decide +kernel)
  rw [atom_name_atom named, eq, bind_ok, kind_skip spelled, bind_ok] at run
  simp only [commandAction] at run
  obtain ⟨sizeSlot, sizeSlotRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have sizeSlotEq : sizeSlot.val = k.val + 1 := by rw [usize_add_val sizeSlotRun]; rfl
  rw [slice_read (by rw [sizeSlotEq]; exact sizeAt), bind_ok] at run
  obtain ⟨sizeFlag, sizeState, sizeStep, run⟩ := lift_continue_success run
  simp only [checkedStep] at sizeStep
  obtain ⟨sizeStatus, sizeFlagRun, sizeDone⟩ := (bind_eq_ok _ _ _).mp sizeStep
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective sizeDone)
  rw [bind_ok] at run
  obtain ⟨size, afterRead, readRun, run⟩ := lift_continue_success run
  obtain ⟨exc, afterExc, excRun, run⟩ := lift_continue_success run
  obtain ⟨after, primRun, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold advanceCommand at run
  obtain ⟨width, widthRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cursor, cursorRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  cases sameCursor
  refine ⟨size, afterRead, afterExc, exc, sizeFlag, readRun, excRun, sizeFlagRun, primRun, ?_⟩
  rw [usize_add_val cursorRun, usize_add_val widthRun]
  rfl

/-- **`get_tail`.** The lifter emits `BsGetTail` on the context and writes the result to the
destination. -/
theorem tail_parts {state next : FnLift} {input : LiftInput} {commands : Slice beam.BeamArg}
    {k k' : Usize} {ctx : ssa.ValId} {fail : U32} {idx : Usize} {i : U32} {dstArg : beam.BeamArg}
    (tagAt : commands.val[k.val]? = some (.Atom i))
    (named : input.m.atoms.val[i.val]? = some "get_tail")
    (dstAt : commands.val[k.val + 3]? = some dstArg)
    (run : FnLift.lift_bs_match_command state input commands k ctx fail idx = ok (.Ok k', next)) :
    ∃ (dst : ssa.ValId) (afterExc afterPrim : FnLift) (exc : Option ssa.BlockId),
      FnLift.exc_edge state input idx = ok (.Ok exc, afterExc) ∧
      FnLift.prim1 afterExc .BsGetTail (oneValue ctx) .Term exc = ok (dst, afterPrim) ∧
      FnLift.write afterPrim input dstArg dst idx = ok (.Ok (), next) ∧ k'.val = k.val + 4 := by
  rw [run_command_eq] at run
  unfold runCommand at run
  rw [slice_read tagAt, bind_ok] at run
  obtain ⟨len, ready, lenRun, run⟩ := lift_continue_success run
  rw [checkedStep, cmd_len_tail named, bind_ok] at lenRun
  obtain ⟨lenEq, rfl⟩ := Prod.mk.inj (Result.ok_injective lenRun)
  cases lenEq
  obtain ⟨limit, limitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  by_cases truncated : limit ≥ commands.len
  · rw [if_pos truncated] at run
    obtain ⟨_, _, bad⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective bad)).1
  rw [if_neg truncated] at run
  obtain ⟨_, eq, spelled⟩ := deref_small (s := "get_tail") (by decide +kernel)
  rw [atom_name_atom named, eq, bind_ok, kind_tail spelled, bind_ok] at run
  simp only [commandAction] at run
  unfold commandWrite at run
  obtain ⟨exc, afterExc, excRun, run⟩ := lift_continue_success run
  obtain ⟨⟨dst, afterPrim⟩, primRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dstArg, dstRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dstSlot, dstSlotVal, dstRead⟩ := offset_read dstRun
  have dstSlotEq : dstSlot.val = k.val + 3 := by rw [dstSlotVal]; rfl
  rw [dstSlotEq, dstAt] at dstRead
  cases dstRead
  obtain ⟨_, after, writeRun, run⟩ := lift_continue_success run
  unfold advanceCommand at run
  obtain ⟨width, widthRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cursor, cursorRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  cases sameCursor
  refine ⟨dst, afterExc, afterPrim, exc, excRun, primRun, writeRun, ?_⟩
  rw [usize_add_val cursorRun, usize_add_val widthRun]
  rfl

end BeamcProofs.Sim.BeamToSsa.LiftLiteral

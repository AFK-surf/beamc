import BeamcProofs.Sim.BeamToSsa.LiftBifSearch
import BeamcProofs.Sim.BeamToSsa.LiftFixtureCompilation
import BeamcProofs.Top.Rt.Shape

/-!
# The lift hop's witness: tables, function ranges and exports

The clauses `tabled`, `ranges` and `overrides` of `ProgramShape` for `rt.beam`. The scan of the module is evaluated in
the kernel; the rest is read off the tables and the opcodes.
-/

namespace BeamcProofs.Top.Rt.Tables

open Aeneas Aeneas.Std Result
open beamc_core (utf8Bytes)
open beamc_core.beam (BeamArg BeamInstr BeamModule ImportEntry)
open BeamcProofs.Frontend
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture (vec)
open BeamcProofs.Top.Rt BeamcProofs.Top.Rt.Data
open BeamcProofs.Top.Rt.Shape (module_eq absent ops ops_eq op_at)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-! ## The function ranges -/

/-- The function rows: the first instruction and the `func_info` of each. -/
def rows : alloc.vec.Vec (Usize × Usize) :=
  vec [(0#usize, 2#usize), (24#usize, 26#usize), (31#usize, 33#usize), (37#usize, 39#usize)]

private theorem scanned32 (bits : System.Platform.numBits = 32) :
    BeamcCore.Lift.ssa.program.scan_functions beamModule = ok (.Ok rows) := by
  check_fixture_stage

private theorem scanned64 (bits : System.Platform.numBits = 64) :
    BeamcCore.Lift.ssa.program.scan_functions beamModule = ok (.Ok rows) := by
  check_fixture_stage

theorem scanned : BeamcCore.Lift.ssa.program.scan_functions beamModule = ok (.Ok rows) :=
  System.Platform.numBits_eq.elim scanned32 scanned64

/-- The conditions of `RangeOk` on the opcodes alone. -/
def rangeOk (start info stop : Nat) : Bool :=
  ops[info + 1]? == some 1 && (List.range 45).all fun k =>
    !(decide (start ≤ k) && decide (k < stop)) ||
      ((ops[k]? != some 2 || k == info) && (!(decide (start < k) && decide (k ≤ info)) || ops[k]? != some 1) &&
        (!(decide (start < k) && decide (k < info)) || ops[k]? == some 153))

theorem length : beamModule.code.val.length = 45 := by rfl

theorem range_of {start info stop : Nat} (first : start < info) (inside : info + 1 < stop) (last : stop ≤ 45)
    (ok_ : rangeOk start info stop = true) : LiftFuncRows.RangeOk beamModule start info stop := by
  obtain ⟨entry, all⟩ := (Bool.and_eq_true _ _).mp ok_
  refine ⟨first, inside, by omega, ?_, fun k hk lo hi => ?_⟩
  · have found : beamModule.code.val[info + 1]? = some (beamModule.code.val[info + 1]'(by rw [length]; omega)) :=
      List.getElem?_eq_getElem _
    have one := op_at found
    rw [eq_of_beq entry] at one
    unfold LiftF0Split.opAt
    rw [found, Option.map_some]
    refine congrArg some (UScalar.eq_of_val_eq ?_)
    rw [← Option.some.inj one]
    simp [beamc_core.beam.opcodes.OP_LABEL]
  · have row := List.all_eq_true.mp all k (List.mem_range.mpr (by rw [length] at hk; exact hk))
    have here := op_at (List.getElem?_eq_getElem hk)
    rw [here] at row
    simp only [lo, hi, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at row
    obtain ⟨⟨info_, label_⟩, line_⟩ := row
    refine ⟨fun op => ?_, fun lo' hi' op => ?_, fun lo' hi' => .inl (UScalar.eq_of_val_eq ?_)⟩
    · rw [op] at info_
      simpa using info_
    · rw [op] at label_
      simp [lo', hi', beamc_core.beam.opcodes.OP_LABEL] at label_
    · simp only [lo', hi', decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at line_
      rw [Option.some.inj (eq_of_beq line_)]
      simp [beamc_core.beam.opcodes.OP_LINE]

theorem ranges : ∀ m ∈ beamProgram.modules.val, LiftFuncRows.FunctionRanges m := by
  intro m member
  obtain rfl := module_eq member
  refine ⟨rows, scanned, ?_⟩
  have rowsList : rows.val = [(0#usize, 2#usize), (24#usize, 26#usize), (31#usize, 33#usize), (37#usize, 39#usize)] :=
    by rfl
  intro f hf
  have four : f < 4 := by rw [rowsList] at hf; exact hf
  have all : ∀ (l : List (Usize × Usize)) (e : l = [(0#usize, 2#usize), (24#usize, 26#usize), (31#usize, 33#usize),
      (37#usize, 39#usize)]) (h : f < l.length),
      LiftFuncRows.RangeOk beamModule l[f].1.val l[f].2.val (LiftFuncRows.rowEnd beamModule l f) := by
    rintro _ rfl h
    unfold LiftFuncRows.rowEnd
    rw [length]
    have cases_ : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
    rcases cases_ with rfl | rfl | rfl | rfl
    · exact range_of (start := 0) (info := 2) (stop := 24) (by omega) (by omega) (by omega) (by decide)
    · exact range_of (start := 24) (info := 26) (stop := 31) (by omega) (by omega) (by omega) (by decide)
    · exact range_of (start := 31) (info := 33) (stop := 37) (by omega) (by omega) (by omega) (by decide)
    · exact range_of (start := 37) (info := 39) (stop := 44) (by omega) (by omega) (by omega) (by decide)
  exact all rows.val rowsList hf

/-! ## The tables -/

theorem funs : beamModule.funs.val = [] := by rfl

theorem records : beamModule.records.val = [] := by rfl

theorem imports : beamModule.imports.val = [⟨6#u32, 7#u32, 1#u32⟩, ⟨6#u32, 7#u32, 2#u32⟩] := by rfl

theorem exports : beamModule.exports.val =
    [⟨5#u32, 1#u32, 11#u32⟩, ⟨5#u32, 0#u32, 9#u32⟩, ⟨1#u32, 1#u32, 2#u32⟩] := by
  rfl

theorem atoms : beamModule.atoms.val =
    ["rt", "f", "ok", "g", "a", "module_info", "erlang", "get_module_info"] := by rfl

/-- A remote tail call names one of the two imports with that import's arity. -/
def callFits (ins : BeamInstr) : Bool :=
  ins.opcode.val != 78 || match ins.args.val with
    | [.Unsigned a, .Unsigned i] => (a.val == 1 && i.val == 0) || (a.val == 2 && i.val == 1)
    | _ => false

theorem calls_fit : (beamModule.code.val.all callFits) = true := by decide

theorem label_at {j l : Nat} {ins : BeamInstr} {v : U64} (found : beamModule.code.val[j]? = some ins)
    (op : ins.opcode = 1#u16) (args : ins.args.val = [.Unsigned v]) (is : v.val = l) : LabelDefined beamModule l :=
  ⟨ins, List.mem_of_getElem? found, by rw [op, beamc_core.beam.opcodes.OP_LABEL], v, by rw [args]; rfl, is⟩

theorem narrow : DecodeProj.TablesNarrow beamModule where
  funAtoms := by rw [funs]; simp
  funLabels := by rw [funs]; simp
  funFree := by rw [funs]; simp
  records := by rw [records]; simp
  moduleAtom := by rfl
  imports := by
    rw [imports, atoms]
    intro e member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide
  callArity := by
    intro ins inside op a i args
    have fits := List.all_eq_true.mp calls_fit ins inside
    unfold callFits at fits
    rw [args, op] at fits
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at fits
    rw [imports]
    rcases fits with ⟨ha, hi⟩ | ⟨ha, hi⟩
    · exact ⟨⟨6#u32, 7#u32, 1#u32⟩, by rw [hi]; rfl, by rw [ha]; rfl⟩
    · exact ⟨⟨6#u32, 7#u32, 2#u32⟩, by rw [hi]; rfl, by rw [ha]; rfl⟩
  bif0 := fun ins inside op => absurd op (absent (n := 9) (by rw [ops_eq]; decide) inside)
  makeFunFits := fun ins inside op => absurd op (absent (n := 171) (by rw [ops_eq]; decide) inside)
  exportAtoms := by
    rw [exports, atoms]
    intro e member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> decide
  exportLabels := by
    rw [exports]
    intro e member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact label_at (j := 40) (v := 11#u64) rfl rfl rfl rfl
    · exact label_at (j := 34) (v := 9#u64) rfl rfl rfl rfl
    · exact label_at (j := 3) (v := 2#u64) rfl rfl rfl rfl
  labelsUnique := by
    have h : (labels beamModule).map Prod.fst = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by rfl
    rw [h]
    decide

theorem tabled : RecordTable.Tabled beamProgram := by
  have one : beamProgram.modules.val.length = 1 := by rfl
  intro i hi
  have zero : i = 0 := by omega
  subst zero
  exact ⟨narrow, fun k hk above => by omega⟩

/-! ## The exports -/

/-- No module named `rt` has a closed-world override. -/
theorem no_override (m f : Str) (a : U32) (named : m.val = utf8Bytes "rt") :
    BeamcCore.Lift.ssa.program.override_unshadowed m f a = ok false := by
  have isNot : ∀ s : Str, (utf8Bytes "rt" == s.val) = false → Str.Insts.CoreCmpPartialEqStr.eq m s = ok false := by
    intro s h
    unfold Str.Insts.CoreCmpPartialEqStr.eq
    rw [named, h]
  have h1 := isNot (toStr "code") (by decide +kernel)
  have h2 := isNot (toStr "erlang") (by decide +kernel)
  have h3 := isNot (toStr "init") (by decide +kernel)
  have h4 := isNot (toStr "prim_tty") (by decide +kernel)
  have h5 := isNot (toStr "counters") (by decide +kernel)
  have h6 := isNot (toStr "prim_inet") (by decide +kernel)
  unfold BeamcCore.Lift.ssa.program.override_unshadowed BeamcCore.Lift.abi_names.is_closed_world_override
  simp only [h1, h2, h3, h4, h5, h6, bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]

theorem overrides : ∀ m ∈ beamProgram.modules.val, ∀ e ∈ m.exports.val, ∀ (mn fn : String) (s1 s3 : Str),
    m.atoms.val[0]? = some mn → m.atoms.val[e.fun_atom.val]? = some fn →
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref mn = ok s1 →
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref fn = ok s3 →
    BeamcCore.Lift.ssa.program.override_unshadowed s1 s3 e.arity = ok false := by
  intro m member e _ mn fn s1 s3 title _ run _
  obtain rfl := module_eq member
  have small : (utf8Bytes "rt").length ≤ 4294967295 := by decide +kernel
  obtain rfl : "rt" = mn := Option.some.inj (show some "rt" = _ from title)
  rw [LiftBifSearch.deref_ok "rt" small] at run
  obtain rfl := Result.ok_injective run
  exact no_override _ s3 e.arity (by rw [Slice.from_val])

end BeamcProofs.Top.Rt.Tables

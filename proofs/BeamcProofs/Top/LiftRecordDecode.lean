import BeamcProofs.Top.LiftRecordFamily

/-! # Native record operations: the decoded names are the lifter's

The record sites (`LiftRecordSites`, `LiftRecordFamily`) take the link between the names the
reference front end decodes and the ones the lifter computes as site facts (`named`, `keyOf`,
`scopeOf`). Here they follow from `ImmediatesLinked.atoms` (the lifter's atom map gives the
linked atom of each module atom) and `FramePlacement.sameModule`:

* `global_atom_decoded`: an operand the lifter names with `global_atom` decodes (`Context.atom`) to
  the same atom;
* `record_ref_decoded`: a record id atom: `_` is any record, any other atom the module's local record
  of that name, on both sides;
* `atom_name_external`: the scope atom of `is_record_accessible` names `external` on both sides or on
  neither.
-/

namespace BeamcProofs.Top.LiftRecordDecode

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)

/-- `global_atom` succeeds only on an atom operand, with the atom map's entry. -/
theorem global_atom_atom {st : FnLift} {input : LiftInput} {arg : beam.BeamArg} {index : Usize} {g : U32}
    (run : FnLift.global_atom st input arg index = ok (.Ok g)) :
    ∃ i : U32, arg = .Atom i ∧ input.mc.atom_map.val[i.val]? = some g := by
  cases arg
  case Atom i =>
    simp only [FnLift.global_atom, lift, bind_ok] at run
    obtain ⟨g', at', run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ at'
    obtain rfl := (Aeneas.Std.core.result.Result.Ok.inj (Result.ok_injective run)).symm
    refine ⟨i, rfl, ?_⟩
    have cast : (UScalar.cast .Usize i).val = i.val := by
      have := i.hBounds
      rw [UScalar.cast_val_eq]
      rcases System.Platform.numBits_eq with bits | bits <;>
        simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U32_numBits_eq, bits] at * <;> omega
    rw [← cast]
    exact List.getElem?_eq_getElem inside
  all_goals
    simp only [FnLift.global_atom] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run

/-- **An atom the lifter names decodes to the same atom.** -/
theorem global_atom_decoded {core : ssa.SsaProgram} {ctx : Frontend.Context} {input : LiftInput}
    {final : FnLift} (linked : LiftReadPrefix.ImmediatesLinked core ctx input final)
    {st : FnLift} {arg : beam.BeamArg} {index : Usize} {g : U32}
    (run : FnLift.global_atom st input arg index = ok (.Ok g)) :
    ctx.atom arg = some g.val := by
  obtain ⟨i, rfl, at'⟩ := global_atom_atom run
  exact linked.atoms _ _ at'

private theorem cast_u32_usize (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  have := x.hBounds
  rw [UScalar.cast_val_eq]
  rcases System.Platform.numBits_eq with bits | bits <;>
    simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U32_numBits_eq, bits] at * <;> omega

private theorem underscore_bytes : beamc_core.utf8Bytes "_" = (toStr "_").val := by
  first | rfl | decide +kernel

private theorem external_bytes : beamc_core.utf8Bytes "external" = (toStr "external").val := by
  first | rfl | decide +kernel

/-- The decoder's record id of `get_record_field` and `put_record` on an atom: `_` is any record,
another atom the local record of that name (`Frontend.DecodeInstructions`, opcodes 189 and 191). -/
def decodedRef (ctx : Frontend.Context) : beam.BeamArg → Option RecordRef
  | .Atom i => if ctx.module.atoms.val[i.val]? = some "_" then some .any else (ctx.atom (.Atom i)).map .local
  | _ => none

/-- **A record id atom names the same record on both sides.** -/
theorem record_ref_decoded {core : ssa.SsaProgram} {ctx : Frontend.Context} {input : LiftInput}
    {final : FnLift} (linked : LiftReadPrefix.ImmediatesLinked core ctx input final)
    (sameModule : ctx.module = input.m)
    {st : FnLift} {i : U32} {index : Usize} {r : ssa.RecordRef}
    (run : FnLift.record_ref st input (.Atom i) index = ok (.Ok r)) :
    decodedRef ctx (.Atom i) = some (CoreToFullSsa.recordRef r) := by
  simp only [FnLift.record_ref, lift, bind_ok] at run
  obtain ⟨atomStr, nameAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ nameAt
  obtain ⟨b, hb, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq at hb
  have atI : ctx.module.atoms.val[i.val]? = some input.m.atoms.val[(UScalar.cast .Usize i).val] := by
    rw [sameModule, ← cast_u32_usize i]; exact List.getElem?_eq_getElem inside
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨g, gAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside', rfl⟩ := vidx_ok _ _ _ gAt
    obtain rfl := (Aeneas.Std.core.result.Result.Ok.inj (Result.ok_injective run)).symm
    have ne : input.m.atoms.val[(UScalar.cast .Usize i).val] ≠ "_" := by
      intro same
      rw [same, underscore_bytes] at hb
      simp at hb
    have linkedAt := linked.atoms i.val _ (by rw [← cast_u32_usize i]; exact List.getElem?_eq_getElem inside')
    simp [decodedRef, atI, Frontend.Context.atom, linkedAt, CoreToFullSsa.recordRef] <;> simpa using ne
  · simp only [↓reduceIte] at run
    obtain rfl := (Aeneas.Std.core.result.Result.Ok.inj (Result.ok_injective run)).symm
    have same : input.m.atoms.val[(UScalar.cast .Usize i).val] = "_" := by
      have h' := Result.ok_injective hb
      rw [← underscore_bytes] at h'
      exact BeamcProofs.Lift.AtomTable.utf8Bytes_inj (by simpa using h')
    simp [decodedRef, atI, CoreToFullSsa.recordRef] <;> simpa using same

/-- **The scope atom of `is_record_accessible` names `external` on both sides or on neither.** -/
theorem atom_name_external {ctx : Frontend.Context} {input : LiftInput} (sameModule : ctx.module = input.m)
    {st : FnLift} {i : U32} {nm : Str} {b : Bool}
    (named : FnLift.atom_name st input (.Atom i) = ok nm)
    (compared : Str.Insts.CoreCmpPartialEqStr.eq nm (toStr "external") = ok b) :
    ∃ atomStr, ctx.module.atoms.val[i.val]? = some atomStr ∧ (b = true ↔ atomStr = "external") := by
  simp only [FnLift.atom_name, lift, bind_ok] at named
  obtain ⟨str, sAt, named⟩ := (bind_eq_ok _ _ _).mp named
  obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ sAt
  have at' : ctx.module.atoms.val[i.val]? = some input.m.atoms.val[(UScalar.cast .Usize i).val] := by
    rw [sameModule, ← cast_u32_usize i]; exact List.getElem?_eq_getElem inside
  refine ⟨_, at', ?_⟩
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at named
  unfold Str.Insts.CoreCmpPartialEqStr.eq at compared
  split at named
  · obtain rfl := (Result.ok_injective named).symm
    rw [← Result.ok_injective compared]
    rw [Slice.from_val]
    simp only [beq_iff_eq]
    rw [← external_bytes]
    exact ⟨fun h => BeamcProofs.Lift.AtomTable.utf8Bytes_inj h, fun h => congrArg beamc_core.utf8Bytes h⟩
  · simp at named

open private lowerSingle lowerComparison lowerBits lowerStructured lowerFloat lowerBitsExtra lowerRecords
  lowerFrameAndTypes from BeamcProofs.Frontend.DecodeInstructions in
/-- **How `get_record_field` (191) with an atom id decodes.** -/
theorem lower_get_record_field {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {fail src : beam.BeamArg} {i : U32} {field dst : beam.BeamArg}
    (op : ins.opcode.val = 191) (args : ins.args.val = [fail, src, .Atom i, field, dst])
    {l : List FullBeam.Instr} (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ ref f s d fl, l = [.exec (.getRecordField ref f) [s] [d] fl] ∧
      decodedRef ctx (.Atom i) = some ref ∧ ctx.atom field = some f ∧ ctx.src src = some s ∧
      Frontend.register dst = some d ∧ ctx.failTarget fail = some fl := by
  simp only [Frontend.lowerInstruction, op, args, lowerSingle, lowerComparison, lowerBits, lowerStructured,
    lowerFloat, lowerBitsExtra, lowerRecords, HOrElse.hOrElse, OrElse.orElse,
    Option.orElse] at low
  split at low
  · rename_i a heq
    simp only [Option.map_some, Option.some.injEq] at low
    subst low
    split_ifs at heq with under
    · cases hf : ctx.atom field <;> cases hs : ctx.src src <;> cases hd : Frontend.register dst <;>
        cases hfl : ctx.failTarget fail <;> simp [hf, hs, hd, hfl] at heq
      subst heq
      exact ⟨_, _, _, _, _, rfl, by simp [decodedRef, under], rfl, rfl, rfl, rfl⟩
    · cases hr : ctx.atom (.Atom i) <;> cases hf : ctx.atom field <;> cases hs : ctx.src src <;>
        cases hd : Frontend.register dst <;> cases hfl : ctx.failTarget fail <;>
        simp [hr, hf, hs, hd, hfl] at heq
      subst heq
      exact ⟨_, _, _, _, _, rfl, by simp [decodedRef, under, hr], rfl, rfl, rfl, rfl⟩
  · simp [lowerFrameAndTypes] at low

open private pairs from BeamcProofs.Frontend.DecodeInstructions in
/-- A decoded pair list by position: the pair `j` is the entries `2 * j` and `2 * j + 1`, mapped to
the `j`-th result. -/
theorem pairs_get {α β : Type} (f : α × α → Option β) : ∀ (xs : List α) {ps : List (α × α)} {ys : List β},
    pairs xs = some ps → ps.mapM f = some ys →
    xs.length = 2 * ys.length ∧
    ∀ (j : Nat) (key value : α), xs[2 * j]? = some key → xs[2 * j + 1]? = some value →
      ∃ v, f (key, value) = some v ∧ ys[j]? = some v
  | [], _, _, h, m => by
    simp only [pairs, Option.some.injEq] at h; subst h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at m; subst m
    exact ⟨rfl, fun j _ _ at_ => by simp at at_⟩
  | [_], _, _, h, _ => by simp [pairs] at h
  | key :: value :: rest, ps, ys, h, m => by
    simp only [pairs, Option.map_eq_some_iff] at h
    obtain ⟨rest', hr, rfl⟩ := h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at m
    obtain ⟨v, hv, vs, hvs, rfl⟩ := m
    obtain ⟨len, ih⟩ := pairs_get f rest hr hvs
    refine ⟨by simp [len]; omega, ?_⟩
    intro j k w kAt wAt
    cases j with
    | zero =>
      simp at kAt wAt; subst kAt; subst wAt; exact ⟨v, hv, rfl⟩
    | succ j =>
      have k' : rest[2 * j]? = some k := by
        have : 2 * (j + 1) = 2 * j + 2 := by omega
        simpa [this] using kAt
      have w' : rest[2 * j + 1]? = some w := by
        have : 2 * (j + 1) + 1 = 2 * j + 1 + 2 := by omega
        simpa [this] using wAt
      obtain ⟨u, hu, uAt⟩ := ih j k w k' w'
      exact ⟨u, hu, by simpa using uAt⟩

open private pairs from BeamcProofs.Frontend.DecodeInstructions in
/-- A decoded pair list's keys (`f` reads the key only). -/
theorem pairs_fst_get {α β : Type} (g : α → Option β) (f : α × α → Option β) (hf : ∀ k v, f (k, v) = g k)
    (xs : List α) {ps : List (α × α)} {ys : List β} (h : pairs xs = some ps) (m : ps.mapM f = some ys) :
    xs.length = 2 * ys.length ∧
    ∀ (j : Nat) (key : α), xs[2 * j]? = some key → ∃ v, g key = some v ∧ ys[j]? = some v := by
  obtain ⟨len, at_⟩ := pairs_get f xs h m
  refine ⟨len, fun j key kAt => ?_⟩
  have inside : 2 * j + 1 < xs.length := by
    have := (List.getElem?_eq_some_iff.mp kAt).1
    omega
  obtain ⟨v, hv, vAt⟩ := at_ j key xs[2 * j + 1] kAt (List.getElem?_eq_getElem inside)
  exact ⟨v, (hf _ _).symm.trans hv, vAt⟩

open private pairs from BeamcProofs.Frontend.DecodeInstructions in
/-- A decoded pair list's values (`f` reads the value only). -/
theorem pairs_snd_get {α β : Type} (g : α → Option β) (f : α × α → Option β) (hf : ∀ k v, f (k, v) = g v)
    (xs : List α) {ps : List (α × α)} {ys : List β} (h : pairs xs = some ps) (m : ps.mapM f = some ys) :
    ∀ (j : Nat) (value : α), xs[2 * j + 1]? = some value → ∃ v, g value = some v ∧ ys[j]? = some v := by
  obtain ⟨len, at_⟩ := pairs_get f xs h m
  intro j value wAt
  have inside : 2 * j < xs.length := by
    have := (List.getElem?_eq_some_iff.mp wAt).1
    omega
  obtain ⟨v, hv, vAt⟩ := at_ j xs[2 * j] value (List.getElem?_eq_getElem inside) wAt
  exact ⟨v, (hf _ _).symm.trans hv, vAt⟩

/-- **`named` of the `get_record_field` (191) sites from the decoded row**: the lifter's record
reference and field atom are the decoded ones (`record_ref_decoded`, `global_atom_decoded`). -/
theorem record_field_named {core : ssa.SsaProgram} {ctx : Frontend.Context} {input : LiftInput}
    {final : FnLift} (linked : LiftReadPrefix.ImmediatesLinked core ctx input final)
    (sameModule : ctx.module = input.m) {ins : beam.BeamInstr} {i : U32} {fieldArg0 : beam.BeamArg}
    {ref : RecordRef} {field : Nat} {index : Usize}
    (argR : Slice.index_usize ins.args.deref 2#usize = ok (.Atom i))
    (argK : Slice.index_usize ins.args.deref 3#usize = ok fieldArg0)
    (refDec : decodedRef ctx (.Atom i) = some ref) (fieldDec : ctx.atom fieldArg0 = some field) :
    ∀ (st : FnLift) (recordArg fieldArg : beam.BeamArg) (r : ssa.RecordRef) (f : U32),
      Slice.index_usize ins.args.deref 2#usize = ok recordArg →
      Slice.index_usize ins.args.deref 3#usize = ok fieldArg →
      FnLift.record_ref st input recordArg index = ok (.Ok r) →
      FnLift.global_atom st input fieldArg index = ok (.Ok f) →
      CoreToFullSsa.recordRef r = ref ∧ f.val = field := by
  intro st recordArg fieldArg r f hR hK run frun
  obtain rfl := Result.ok_injective (hR.symm.trans argR)
  obtain rfl := Result.ok_injective (hK.symm.trans argK)
  exact ⟨Option.some.inj ((record_ref_decoded linked sameModule run).symm.trans refDec),
    Option.some.inj ((global_atom_decoded linked frun).symm.trans fieldDec)⟩

/-- **`named` of `native_record_site` (187) from the decoded test**: the module and name atoms. -/
theorem native_record_named {core : ssa.SsaProgram} {ctx : Frontend.Context} {input : LiftInput}
    {final : FnLift} (linked : LiftReadPrefix.ImmediatesLinked core ctx input final)
    {modArg nameArg : beam.BeamArg} {modAtom nameAtom : Nat} {index : Usize}
    (modDec : ctx.atom modArg = some modAtom) (nameDec : ctx.atom nameArg = some nameAtom) :
    ∀ (st : FnLift) (m n : U32), FnLift.global_atom st input modArg index = ok (.Ok m) →
      FnLift.global_atom st input nameArg index = ok (.Ok n) → m.val = modAtom ∧ n.val = nameAtom :=
  fun _ _ _ mRun nRun => ⟨Option.some.inj ((global_atom_decoded linked mRun).symm.trans modDec),
    Option.some.inj ((global_atom_decoded linked nRun).symm.trans nameDec)⟩

/-- **`scopeOf` of `record_accessible_site` (190) from the decoded test**: the scope atom is
`external` on both sides or on neither, and the module atom is the lifter's. -/
theorem record_accessible_scope {ctx : Frontend.Context} {input : LiftInput}
    (sameModule : ctx.module = input.m) (modAtom : ctx.modAtom = input.mc.mod_atom.val)
    {scopeAtom : U32} {scopeName : String}
    (nameAt : ctx.module.atoms.val[scopeAtom.val]? = some scopeName) :
    ∀ (st : FnLift) (nm : Str) (isExternal : Bool),
      FnLift.atom_name st input (.Atom scopeAtom) = ok nm →
      Str.Insts.CoreCmpPartialEqStr.eq nm (toStr "external") = ok isExternal →
      (if scopeName = "external" then none else some ctx.modAtom) =
        if isExternal then none else some input.mc.mod_atom.val := by
  intro st nm b named compared
  obtain ⟨atomStr, at', iff⟩ := atom_name_external sameModule named compared
  obtain rfl := Option.some.inj (nameAt.symm.trans at')
  rw [modAtom]
  by_cases h : scopeName = "external"
  · simp [h, iff.mpr h]
  · have : b = false := by cases b <;> simp_all
    simp [h, this]

/-- **`keyOf` of the field-key sites (188, 189) from the decoded keys**: each key at `2 * j` is an
atom the module's map covers (`covered`), so the lifter's `global_atom` succeeds there with the
decoded index. -/
theorem keys_global_atom {core : ssa.SsaProgram} {ctx : Frontend.Context} {input : LiftInput}
    {final : FnLift} (linked : LiftReadPrefix.ImmediatesLinked core ctx input final)
    (sameModule : ctx.module = input.m)
    (covered : input.m.atoms.val.length ≤ input.mc.atom_map.val.length)
    {entries : List beam.BeamArg} {idxs : List Nat}
    (decoded : ∀ (j : Nat) (key : beam.BeamArg), entries[2 * j]? = some key →
      ∃ v, ctx.atom key = some v ∧ idxs[j]? = some v) {index : Usize} :
    ∀ (j : Nat) (key : beam.BeamArg), entries[2 * j]? = some key → ∀ st : FnLift,
      ∃ kv : U32, FnLift.global_atom st input key index = ok (.Ok kv) ∧ idxs[j]? = some kv.val := by
  intro j key at_ st
  obtain ⟨v, hv, vAt⟩ := decoded j key at_
  cases key with
  | Atom i =>
    have inAtoms : i.val < input.m.atoms.val.length := by
      obtain ⟨text, tAt, _⟩ := Frontend.atomId_resolves hv
      rw [sameModule] at tAt
      exact (List.getElem?_eq_some_iff.mp tAt).1
    have inside : (UScalar.cast .Usize i).val < input.mc.atom_map.val.length := by
      rw [cast_u32_usize]; omega
    have mapped : input.mc.atom_map.val[i.val]? = some input.mc.atom_map.val[(UScalar.cast .Usize i).val] := by
      rw [← cast_u32_usize i]; exact List.getElem?_eq_getElem inside
    refine ⟨input.mc.atom_map.val[(UScalar.cast .Usize i).val], ?_, ?_⟩
    · simp only [FnLift.global_atom, lift, bind_ok]
      rw [alloc.vec.Vec.index_slice_index]
      have h : i.val < input.mc.atom_map.val.length := by omega
      simp [alloc.vec.Vec.index_usize, List.getElem?_eq_getElem h]
    · rw [vAt]; congr 1
      exact Option.some.inj (hv.symm.trans (linked.atoms _ _ mapped))
  | _ => simp [Frontend.Context.atom] at hv

open private pairs comparison lowerSingle lowerComparison lowerBits lowerStructured lowerFloat lowerBitsExtra
  lowerRecords lowerFrameAndTypes from BeamcProofs.Frontend.DecodeInstructions in
/-- **How `get_record_elements` (188) decodes.** -/
theorem lower_get_record_elements {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {fail record : beam.BeamArg} {fields : alloc.vec.Vec beam.BeamArg}
    (op : ins.opcode.val = 188) (args : ins.args.val = [fail, record, .List fields])
    {l : List FullBeam.Instr} (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ ps keys s ds fl, pairs fields.val = some ps ∧ ps.mapM (ctx.atom ∘ Prod.fst) = some keys ∧
      ctx.src record = some s ∧ ps.mapM (Frontend.register ∘ Prod.snd) = some ds ∧
      ctx.failTarget fail = some fl ∧ l = [.exec (.getRecordElements keys) [s] ds fl] := by
  simp only [Frontend.lowerInstruction, op, args, lowerSingle, lowerComparison, lowerBits, lowerStructured,
    comparison, lowerFloat, lowerBitsExtra, lowerRecords, lowerFrameAndTypes, HOrElse.hOrElse,
    OrElse.orElse, Option.orElse] at low
  cases hp : pairs fields.val with
  | none => simp [hp] at low
  | some ps =>
    cases hk : ps.mapM (ctx.atom ∘ Prod.fst) <;> cases hs : ctx.src record <;>
      cases hd : ps.mapM (Frontend.register ∘ Prod.snd) <;> cases hfl : ctx.failTarget fail <;>
      simp [hp, hk, hs, hd, hfl] at low
    exact ⟨ps, _, _, _, _, rfl, by first | exact hk | rfl, by first | exact hs | rfl,
      by first | exact hd | rfl, by first | exact hfl | rfl, by first | exact low.symm | exact low⟩

open private pairs comparison lowerSingle lowerComparison lowerBits lowerStructured lowerFloat lowerBitsExtra
  lowerRecords lowerFrameAndTypes from BeamcProofs.Frontend.DecodeInstructions in
/-- **How a local `put_record` (189) creation decodes**: an atom id, no source record. -/
theorem lower_put_record_create {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {fail dst : beam.BeamArg} {i : U32} {hint : U64} {fields : alloc.vec.Vec beam.BeamArg}
    (op : ins.opcode.val = 189)
    (args : ins.args.val = [fail, .Atom i, .Nil, dst, .Unsigned hint, .List fields])
    {l : List FullBeam.Instr} (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ ps keys values d fl layout, pairs fields.val = some ps ∧ ps.mapM (ctx.atom ∘ Prod.fst) = some keys ∧
      ps.mapM (ctx.src ∘ Prod.snd) = some values ∧ Frontend.register dst = some d ∧
      ctx.failTarget fail = some fl ∧ ctx.recordLayout (.Atom i) = some layout ∧
      l = [.exec (.putRecord layout true keys) values [d] fl] := by
  simp only [Frontend.lowerInstruction, op, args, lowerSingle, lowerComparison, lowerBits, lowerStructured,
    comparison, lowerFloat, lowerBitsExtra, lowerRecords, lowerFrameAndTypes, HOrElse.hOrElse,
    OrElse.orElse, Option.orElse] at low
  cases hp : pairs fields.val with
  | none => simp [hp] at low
  | some ps =>
    cases hk : ps.mapM (ctx.atom ∘ Prod.fst) <;> cases hv : ps.mapM (ctx.src ∘ Prod.snd) <;>
      cases hd : Frontend.register dst <;> cases hfl : ctx.failTarget fail <;>
      cases hl : ctx.recordLayout (.Atom i) <;>
      simp [hp, hk, hv, hd, hfl, hl] at low
    exact ⟨ps, _, _, _, _, _, rfl, by first | exact hk | rfl, by first | exact hv | rfl,
      by first | exact hd | rfl, by first | exact hfl | rfl, by first | exact hl | rfl,
      by first | exact low.symm | exact low⟩

open private pairs comparison lowerSingle lowerComparison lowerBits lowerStructured lowerFloat lowerBitsExtra
  lowerRecords lowerFrameAndTypes from BeamcProofs.Frontend.DecodeInstructions in
/-- **How a `put_record` (189) update decodes**: a register source record; the id is ignored. -/
theorem lower_put_record_update {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {fail id record dst : beam.BeamArg} {hint : U64} {fields : alloc.vec.Vec beam.BeamArg}
    (op : ins.opcode.val = 189)
    (args : ins.args.val = [fail, id, record, dst, .Unsigned hint, .List fields])
    (notNil : record ≠ .Nil)
    {l : List FullBeam.Instr} (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ ps keys values r d fl, pairs fields.val = some ps ∧ ps.mapM (ctx.atom ∘ Prod.fst) = some keys ∧
      ps.mapM (ctx.src ∘ Prod.snd) = some values ∧ Frontend.register record = some r ∧
      Frontend.register dst = some d ∧ ctx.failTarget fail = some fl ∧
      l = [.exec (.updateNativeRecord keys) (.reg r :: values) [d] fl] := by
  simp only [Frontend.lowerInstruction, op, args, lowerSingle, lowerComparison, lowerBits, lowerStructured,
    comparison, lowerFloat, lowerBitsExtra, lowerRecords, lowerFrameAndTypes, HOrElse.hOrElse,
    OrElse.orElse, Option.orElse] at low
  cases record with
  | Nil => exact absurd rfl notNil
  | _ =>
    all_goals
      cases hp : pairs fields.val with
      | none => simp [hp] at low
      | some ps =>
        cases hk : ps.mapM (ctx.atom ∘ Prod.fst) <;> cases hv : ps.mapM (ctx.src ∘ Prod.snd) <;>
          cases hd : Frontend.register dst <;> cases hfl : ctx.failTarget fail <;>
          simp [hp, hk, hv, hd, hfl] at low
        all_goals
          obtain ⟨a, ha, rfl⟩ := low
          split at ha
          · rename_i a' heq
            obtain rfl := Option.some.inj ha
            simp only [Option.bind_eq_some_iff, Option.some.injEq] at heq
            obtain ⟨r, hr, rfl⟩ := heq
            exact ⟨ps, _, _, r, _, _, rfl, hk, hv, by simpa [Frontend.register] using hr, rfl, rfl, rfl⟩
          · simp at ha

open private pairs comparison lowerSingle lowerComparison lowerBits lowerStructured lowerFloat lowerBitsExtra
  lowerRecords lowerFrameAndTypes from BeamcProofs.Frontend.DecodeInstructions in
/-- **How `update_record` (181) decodes**: each update index is a position `1 ..= size`. -/
theorem lower_update_record {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {i : U32} {size : U64} {record dst : beam.BeamArg} {updates : alloc.vec.Vec beam.BeamArg}
    (op : ins.opcode.val = 181)
    (args : ins.args.val = [.Atom i, .Unsigned size, record, dst, .List updates])
    {l : List FullBeam.Instr} (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ ps indices s values d, pairs updates.val = some ps ∧
      updates.val.length = 2 * indices.length ∧
      (∀ (j : Nat) (key : beam.BeamArg), updates.val[2 * j]? = some key →
        ∃ v : U64, key = .Unsigned v ∧ 0 < v.val ∧ v.val ≤ size.val ∧ indices[j]? = some (v.val - 1)) ∧
      ctx.src record = some s ∧ ps.mapM (ctx.src ∘ Prod.snd) = some values ∧ Frontend.register dst = some d ∧
      l = [.exec (.updateRecord size.val indices) (s :: values) [d]] := by
  simp only [Frontend.lowerInstruction, op, args, lowerSingle, lowerComparison, lowerBits, lowerStructured,
    comparison, lowerFloat, lowerBitsExtra, lowerRecords, lowerFrameAndTypes, HOrElse.hOrElse,
    OrElse.orElse, Option.orElse] at low
  cases hp : pairs updates.val with
  | none => simp [hp] at low
  | some ps =>
    cases hs : ctx.src record <;> cases hv : ps.mapM (ctx.src ∘ Prod.snd) <;>
      cases hd : Frontend.register dst <;> simp [hp, hs, hv, hd] at low
    obtain ⟨a, ha, rfl⟩ := low
    split at ha
    · rename_i a' heq
      obtain rfl := Option.some.inj ha
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at heq
      obtain ⟨indices, hk, rfl⟩ := heq
      obtain ⟨len, keys⟩ := pairs_fst_get (fun index : beam.BeamArg => match index with
          | .Unsigned i => if 0 < i.val ∧ i.val ≤ size.val then some (i.val - 1) else none
          | _ => none) _ (fun k _ => by cases k <;> rfl) updates.val hp hk
      refine ⟨ps, indices, _, _, _, rfl, len, ?_, by first | exact hs | rfl, by first | exact hv | rfl,
        by first | exact hd | rfl, rfl⟩
      intro j key kAt
      obtain ⟨v, hv', vAt⟩ := keys j key kAt
      cases key with
      | Unsigned u =>
        simp only at hv'
        split_ifs at hv' with bound
        obtain rfl := Option.some.inj hv'
        exact ⟨u, rfl, bound.1, bound.2, vAt⟩
      | _ => simp at hv'
    · simp at ha

end BeamcProofs.Top.LiftRecordDecode

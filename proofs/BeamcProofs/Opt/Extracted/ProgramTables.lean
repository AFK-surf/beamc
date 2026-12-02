import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.Extracted.ProgramTables

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok add1_ok push_ok sidx_ok vidx_ok)

/-- The row at an input position uses the module and function atoms of the
selected function and the arity byte of the original export key. -/
def ExportAt (funcs : Slice ssa.program.FuncInfo) (mods : Slice ssa.program.ModCtx)
    (input : Slice (U64 × U32)) (i : Nat) (row : Option (U32 × U32 × U32 × ssa.FuncId)) :
    Prop :=
  ∃ key fid f mc, input.val[i]? = some (key, fid) ∧
    funcs.val[fid.val]? = some f ∧ mods.val[f.module.val]? = some mc ∧
    row = some (mc.mod_atom, f.fun_atom, UScalar.cast .U32 (key &&& 255#u64), fid)

/-- Production emits exactly one row per input export at the same position. -/
theorem export_rows_in_order {funcs : Slice ssa.program.FuncInfo} {mods : Slice ssa.program.ModCtx}
    {input : Slice (U64 × U32)} {out : alloc.vec.Vec (U32 × U32 × U32 × ssa.FuncId)}
    (built : ssa.program.export_rows funcs mods input = ok out) :
    out.val.length = input.val.length ∧
      ∀ i < input.val.length, ExportAt funcs mods input i out.val[i]? := by
  let inv (state : alloc.vec.Vec (U32 × U32 × U32 × ssa.FuncId) × Usize) : Prop :=
    state.1.val.length = state.2.val ∧ state.2.val ≤ input.val.length ∧
      ∀ i < state.2.val, ExportAt funcs mods input i state.1.val[i]?
  unfold ssa.program.export_rows ssa.program.export_rows_loop at built
  have start : inv (alloc.vec.Vec.with_capacity _ input.len, 0#usize) := by
    simp [inv, alloc.vec.Vec.with_capacity]
  refine loop_partial _ inv
    (fun rows => rows.val.length = input.val.length ∧
      ∀ i < input.val.length, ExportAt funcs mods input i rows.val[i]?) ?_ _ start out built
  rintro ⟨rows, pos⟩ ⟨len, bound, priorRows⟩
  change rows.val.length = pos.val at len
  change pos.val ≤ input.val.length at bound
  change ∀ i < pos.val, ExportAt funcs mods input i rows.val[i]? at priorRows
  constructor
  · intro final step
    simp only [ssa.program.export_rows_loop.body] at step
    split at step
    · simp [lift, bind_ok, bind_eq_ok] at step
    · rename_i endOfInput
      have equal := Result.ok_injective step
      cases equal
      have doneAt : pos.val = input.val.length := by
        change ¬pos.val < input.val.length at endOfInput
        omega
      exact ⟨len.trans doneAt, doneAt ▸ priorRows⟩
  · rintro ⟨next, index⟩ step
    simp only [ssa.program.export_rows_loop.body] at step
    split at step
    · rename_i more
      simp only [lift, bind_ok, bind_eq_ok] at step
      obtain ⟨⟨key, fid⟩, inputRead, step⟩ := step
      change Std.bind (Slice.index_usize funcs (UScalar.cast .Usize fid)) (fun f =>
        Std.bind (Slice.index_usize mods (UScalar.cast .Usize f.module)) (fun mc =>
          Std.bind (alloc.vec.Vec.push rows
            (mc.mod_atom, f.fun_atom, UScalar.cast .U32 (key &&& 255#u64), fid)) (fun pushed =>
              Std.bind (pos + 1#usize) (fun j => ok (cont (pushed, j)))))) = _ at step
      simp only [bind_eq_ok] at step
      obtain ⟨f, functionRead, mc, moduleRead, pushed, push, j, bump, result⟩ := step
      have equal := Result.ok_injective result
      cases equal
      have added := push_ok _ _ _ push
      have incremented := add1_ok _ _ bump
      change pos.val < input.val.length at more
      change next.val.length = index.val ∧ index.val ≤ input.val.length ∧
        ∀ i < index.val, ExportAt funcs mods input i next.val[i]?
      refine ⟨by simp [added, len, incremented], by omega, ?_⟩
      intro i hi
      by_cases earlier : i < pos.val
      · rw [added, List.getElem?_append_left (by omega)]
        exact priorRows i earlier
      · have atPosition : i = pos.val := by omega
        subst i
        obtain ⟨ip, source⟩ := sidx_ok _ _ _ inputRead
        obtain ⟨fp, functionAt⟩ := sidx_ok _ _ _ functionRead
        obtain ⟨mp, moduleAt⟩ := sidx_ok _ _ _ moduleRead
        refine ⟨key, fid, f, mc, ?_, ?_, ?_, ?_⟩
        · simp only [List.getElem?_eq_getElem ip, ← source]
        · simpa [List.getElem?_eq_getElem (by simpa using fp : fid.val < funcs.val.length)]
            using congrArg some functionAt.symm
        · simpa [List.getElem?_eq_getElem (by simpa using mp : f.module.val < mods.val.length)]
            using congrArg some moduleAt.symm
        · simp [added, len]
    · have impossible := Result.ok_injective step
      cases impossible

/-- The semantic resolver consumes the ordered table emitted by the production
builder, retaining first-match lookup even when an export occurs twice. -/
theorem export_rows_programLink {p : ssa.SsaProgram} {funcs : Slice ssa.program.FuncInfo}
    {mods : Slice ssa.program.ModCtx} {input : Slice (U64 × U32)}
    (built : ssa.program.export_rows funcs mods input = ok p.exports) (m n a : Nat) :
    (p.exports.val.length = input.val.length ∧
      ∀ i < input.val.length, ExportAt funcs mods input i p.exports.val[i]?) ∧
    (CoreToFullSsa.programLink p).exportId m n a =
      p.exports.val.findSome? (fun (modAtom, funAtom, arity, id) =>
        if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) :=
  ⟨export_rows_in_order built, CoreToFullSsa.programLink_exportId p m n a⟩

/-- Any export selected by the semantic resolver comes from a production
input row for the requested module, function and arity. -/
theorem programLink_export_source {p : ssa.SsaProgram} {funcs : Slice ssa.program.FuncInfo}
    {mods : Slice ssa.program.ModCtx} {input : Slice (U64 × U32)} {m n a : Nat}
    {id : ssa.FuncId} (built : ssa.program.export_rows funcs mods input = ok p.exports)
    (selected : (CoreToFullSsa.programLink p).exportId m n a = some id) :
    ∃ (i : Nat) (key : U64) (f : ssa.program.FuncInfo) (mc : ssa.program.ModCtx),
      input.val[i]? = some (key, id) ∧ funcs.val[id.val]? = some f ∧
      mods.val[f.module.val]? = some mc ∧ mc.mod_atom.val = m ∧ f.fun_atom.val = n ∧
      (UScalar.cast .U32 (key &&& 255#u64)).val = a := by
  obtain ⟨⟨len, ordered⟩, lookup⟩ := export_rows_programLink built m n a
  rw [lookup] at selected
  obtain ⟨⟨moduleAtom, functionAtom, arity, fid⟩, member, selectedRow⟩ :=
    List.exists_of_findSome?_eq_some selected
  change (if moduleAtom.val = m ∧ functionAtom.val = n ∧ arity.val = a
    then some fid else none) = some id at selectedRow
  split at selectedRow
  · rename_i requested
    have equal := Option.some.inj selectedRow
    subst fid
    obtain ⟨i, inside, atRow⟩ := List.getElem_of_mem member
    have original : i < input.val.length := len ▸ inside
    obtain ⟨key, fid, f, mc, source, fAt, mAt, row⟩ := ordered i original
    rw [List.getElem?_eq_getElem inside, atRow] at row
    cases Option.some.inj row
    exact ⟨i, key, f, mc, source, fAt, mAt, requested⟩
  · simp at selectedRow

private theorem find_pair_row {keys : Slice (U64 × U32)} {key : U64} {id : U32}
    (found : ssa.atoms.find_pair keys key = ok (some id)) : (key, id) ∈ keys.val := by
  simp only [ssa.atoms.find_pair, bind_eq_ok] at found
  obtain ⟨pos, _, found⟩ := found
  split at found
  · rw [bind_eq_ok] at found
    obtain ⟨⟨candidate, row⟩, read, found⟩ := found
    change (if candidate = key then ok (some row) else ok none) = ok (some id) at found
    split at found
    · rename_i sameKey
      have sameRow := Option.some.inj (Result.ok_injective found)
      subst candidate
      subst row
      obtain ⟨inside, atPos⟩ := sidx_ok _ _ _ read
      rw [atPos]
      exact List.getElem_mem inside
    · simp at found
  · simp at found

/-- Successful production resolution identifies the remapped function atom
and its exact packed row in the function table. -/
theorem resolve_on_load_row {fa ar : U32} {mc : ssa.program.ModCtx}
    {keys : Slice (U64 × U32)} {id : ssa.FuncId}
    (resolved : ssa.program.resolve_on_load (some (fa, ar)) mc keys =
      ok (.Ok (some id))) :
    ∃ globalAtom key, mc.atom_map.val[fa.val]? = some globalAtom ∧
      ssa.program.packed_mfa mc.mod_atom globalAtom ar = ok (some key) ∧ (key, id) ∈ keys.val := by
  simp only [ssa.program.resolve_on_load, lift, bind_ok] at resolved
  change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32)
      mc.atom_map (UScalar.cast .Usize fa)) (fun globalAtom =>
    Std.bind (ssa.program.packed_mfa mc.mod_atom globalAtom ar) (fun packed =>
      match packed with
      | none => ok (core.result.Result.Err ssa.program.OnLoadError.PackingLimit)
      | some key => Std.bind (ssa.atoms.find_pair keys key) (fun found =>
        match found with
        | none => ok (core.result.Result.Err ssa.program.OnLoadError.MissingFunction)
        | some fid => ok (core.result.Result.Ok (some fid))))) =
    ok (core.result.Result.Ok (some id)) at resolved
  rw [bind_eq_ok] at resolved
  obtain ⟨globalAtom, nameRead, resolved⟩ := resolved
  rw [bind_eq_ok] at resolved
  obtain ⟨packed, pack, resolved⟩ := resolved
  cases packed with
  | none =>
    have impossible := Result.ok_injective resolved
    cases impossible
  | some key =>
    rw [bind_eq_ok] at resolved
    obtain ⟨found, lookup, resolved⟩ := resolved
    cases found with
    | none =>
      have impossible := Result.ok_injective resolved
      cases impossible
    | some fid =>
      have equal := Result.ok_injective resolved
      cases equal
      obtain ⟨inside, atAtom⟩ := vidx_ok _ _ _ nameRead
      refine ⟨globalAtom, key, ?_, pack, find_pair_row lookup⟩
      simpa [List.getElem?_eq_getElem (by simpa using inside : fa.val < mc.atom_map.val.length)]
        using congrArg some atAtom.symm

/-- Function-table coherence is sufficient to turn a production module
initializer into the same local callee in the semantic program link. -/
theorem resolve_on_load_programLink {p : ssa.SsaProgram} {fa ar : U32}
    {mc : ssa.program.ModCtx} {keys : Slice (U64 × U32)} {id : ssa.FuncId}
    (resolved : ssa.program.resolve_on_load (some (fa, ar)) mc keys = ok (.Ok (some id)))
    (layout : ∀ globalAtom key fid, ssa.program.packed_mfa mc.mod_atom globalAtom ar = ok (some key) →
      (key, fid) ∈ keys.val → ∃ f, p.functions.val[fid.val]? = some f ∧ f.id = fid ∧
        f.mod_atom = mc.mod_atom ∧ f.fun_atom = globalAtom ∧ f.arity.val = ar.val) :
    ∃ f pc, (CoreToFullSsa.programLink p).callee id = some (f, pc) ∧
      f.mod_atom = mc.mod_atom ∧ f.arity.val = ar.val ∧
        mc.atom_map.val[fa.val]? = some f.fun_atom := by
  obtain ⟨globalAtom, key, mapped, packed, found⟩ := resolve_on_load_row resolved
  obtain ⟨f, row, same, moduleAt, functionAt, arity⟩ := layout globalAtom key id packed found
  obtain ⟨pc, callee⟩ := CoreToFullSsa.programLink_callee_of_function row same
  exact ⟨f, pc, callee, moduleAt, arity, functionAt.symm ▸ mapped⟩

end BeamcProofs.Opt.Extracted.ProgramTables

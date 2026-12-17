import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Opt.Extracted.Dce
import BeamcProofs.Opt.Extracted.LiftAssembly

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
    (CoreToFullSsa.programLink (funIndex := none) p).exportId m n a =
      p.exports.val.findSome? (fun (modAtom, funAtom, arity, id) =>
        if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) :=
  ⟨export_rows_in_order built, CoreToFullSsa.programLink_exportId p m n a⟩

/-- Any export selected by the semantic resolver comes from a production
input row for the requested module, function and arity. -/
theorem programLink_export_source {p : ssa.SsaProgram} {funcs : Slice ssa.program.FuncInfo}
    {mods : Slice ssa.program.ModCtx} {input : Slice (U64 × U32)} {m n a : Nat}
    {id : ssa.FuncId} (built : ssa.program.export_rows funcs mods input = ok p.exports)
    (selected : (CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = some id) :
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

/-- The linked export lookup is the first matching input key, interpreted
  through that row's function and module metadata. -/
theorem export_rows_lookup {p : ssa.SsaProgram} {funcs : Slice ssa.program.FuncInfo}
    {mods : Slice ssa.program.ModCtx} {input : Slice (U64 × U32)}
    (built : ssa.program.export_rows funcs mods input = ok p.exports) (m n a : Nat) :
    (CoreToFullSsa.programLink (funIndex := none) p).exportId m n a =
      input.val.findSome? (fun (key, id) => do
        let info ← funcs.val[id.val]?
        let mc ← mods.val[info.module.val]?
        if mc.mod_atom.val = m ∧ info.fun_atom.val = n ∧
          (UScalar.cast .U32 (key &&& 255#u64)).val = a then some id else none) := by
  let row (item : U64 × U32) : Option (U32 × U32 × U32 × ssa.FuncId) := do
    let (key, id) := item
    let info ← funcs.val[id.val]?
    let mc ← mods.val[info.module.val]?
    some (mc.mod_atom, info.fun_atom, UScalar.cast .U32 (key &&& 255#u64), id)
  obtain ⟨length, ordered⟩ := export_rows_in_order built
  have allRows : p.exports.val.map some = input.val.map row := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map]
    cases atInput : input.val[i]? with
    | none =>
      have beyond := List.getElem?_eq_none_iff.mp atInput
      rw [List.getElem?_eq_none (by simpa only [length] using beyond)]
      rfl
    | some item =>
      have inside := (List.getElem?_eq_some_iff.mp atInput).1
      obtain ⟨key, id, info, mc, original, functionAt, moduleAt, output⟩ := ordered i inside
      cases Option.some.inj (atInput.symm.trans original)
      simp [row, output, functionAt, moduleAt]
  let selectRow (entry : U32 × U32 × U32 × ssa.FuncId) : Option ssa.FuncId :=
    let (modAtom, funAtom, arity, id) := entry
    if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none
  rw [CoreToFullSsa.programLink_exportId]
  change p.exports.val.findSome? selectRow = _
  have pushOption : (p.exports.val.map some).findSome? (·.bind selectRow) =
      p.exports.val.findSome? selectRow := by
    rw [List.findSome?_map]
    rfl
  rw [← pushOption, allRows, List.findSome?_map]
  apply congrArg (fun select => input.val.findSome? select)
  funext item
  rcases item with ⟨key, id⟩
  cases infoAt : funcs.val[id.val]? with
  | none => simp [row, infoAt]
  | some info =>
    cases mcAt : mods.val[info.module.val]? <;>
      simp [row, selectRow, infoAt, mcAt]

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
    ∃ f pc, (CoreToFullSsa.programLink (funIndex := none) p).callee id = some (f, pc) ∧
      f.mod_atom = mc.mod_atom ∧ f.arity.val = ar.val ∧
        mc.atom_map.val[fa.val]? = some f.fun_atom := by
  obtain ⟨globalAtom, key, mapped, packed, found⟩ := resolve_on_load_row resolved
  obtain ⟨f, row, same, moduleAt, functionAt, arity⟩ := layout globalAtom key id packed found
  obtain ⟨pc, callee⟩ := CoreToFullSsa.programLink_callee_of_function row same
  exact ⟨f, pc, callee, moduleAt, arity, functionAt.symm ▸ mapped⟩

/-- The metadata of a stitched row comes from the input at that index, and its
  body is the production result of relocating that input's local literals. -/
theorem stitched_function_at {expected : Usize} {functions stitched : alloc.vec.Vec ssa.SsaFunction}
    {initial pool : alloc.vec.Vec ssa.LitNode} {newLits : Slice (alloc.vec.Vec ssa.LitNode)}
    {i : Nat} {original : ssa.SsaFunction}
    (run : ssa.program.stitch_lifted_functions expected functions initial newLits =
      ok (.Ok (stitched, pool)))
    (present : functions.val[i]? = some original) :
    ∃ updated, stitched.val[i]? = some updated ∧ updated.id.val = i ∧
      updated = { original with blocks := updated.blocks } ∧
      LiftAssembly.StitchedRow initial newLits (UScalar.cast .U32 (alloc.vec.Vec.len initial))
        i original updated := by
  obtain ⟨updated, atIndex, row⟩ := (LiftAssembly.stitch_lifted_functions_spec run).2.2
    i original present
  obtain ⟨_, _, _, _, rebase⟩ := row.2
  have shape := (RebaseLiterals.rebase_literals_spec rebase).1
  exact ⟨updated, atIndex, (congrArg (fun f : ssa.SsaFunction => f.id.val) shape).trans row.1,
    shape, row⟩

/-- A selected production export identifies a callee in the assembled
  function table when the input row has a lifted function. -/
theorem assembled_export_callee {expected : Usize}
    {functions stitched : alloc.vec.Vec ssa.SsaFunction}
    {initial pool : alloc.vec.Vec ssa.LitNode} {newLits : Slice (alloc.vec.Vec ssa.LitNode)}
    {funcs : Slice ssa.program.FuncInfo} {mods : Slice ssa.program.ModCtx}
    {input : Slice (U64 × U32)} {exports : alloc.vec.Vec (U32 × U32 × U32 × ssa.FuncId)}
    {atoms : alloc.vec.Vec String} {onLoad : alloc.vec.Vec ssa.FuncId}
    {records : alloc.vec.Vec ssa.SsaRecordDef} {program : ssa.SsaProgram}
    (stitch : ssa.program.stitch_lifted_functions expected functions initial newLits =
      ok (.Ok (stitched, pool)))
    (exported : ssa.program.export_rows funcs mods input = ok exports)
    (assembled : ssa.program.assemble_program atoms stitched exports pool onLoad records = ok program)
    (bodies : ∀ (id : Nat) info, funcs.val[id]? = some info → ∃ f, functions.val[id]? = some f)
    {m n a : Nat} {id : ssa.FuncId}
    (selected : (CoreToFullSsa.programLink (funIndex := none) program).exportId m n a = some id) :
    ∃ (i : Nat) (key : U64) (original updated : ssa.SsaFunction) (pc : Nat),
      input.val[i]? = some (key, id) ∧ functions.val[id.val]? = some original ∧
      (CoreToFullSsa.programLink (funIndex := none) program).callee id = some (updated, pc) ∧
      updated = { original with blocks := updated.blocks } := by
  rw [LiftAssembly.assemble_program_fields] at assembled
  cases Result.ok_injective assembled
  obtain ⟨i, key, info, _, source, atInfo, _, _, _, _⟩ := programLink_export_source exported selected
  obtain ⟨original, originalAt⟩ := bodies id.val info atInfo
  obtain ⟨updated, atIndex, idVal, shape, _⟩ := stitched_function_at stitch originalAt
  have idEq : updated.id = id := UScalar.eq_of_val_eq idVal
  obtain ⟨pc, linked⟩ := CoreToFullSsa.programLink_callee_of_function
    (p := ⟨atoms, stitched, exports, pool, onLoad, records⟩) atIndex idEq
  exact ⟨i, key, original, updated, pc, source, originalAt, linked, shape⟩

/-- The resolved on-load key selects the same lifted body after stitching.
  Coherence of the packed keys is a fact about the original function plan. -/
theorem stitched_on_load_callee {expected : Usize}
    {functions stitched : alloc.vec.Vec ssa.SsaFunction}
    {initial pool : alloc.vec.Vec ssa.LitNode} {newLits : Slice (alloc.vec.Vec ssa.LitNode)}
    {p : ssa.SsaProgram} {fa ar : U32} {mc : ssa.program.ModCtx}
    {keys : Slice (U64 × U32)} {id : ssa.FuncId}
    (stitch : ssa.program.stitch_lifted_functions expected functions initial newLits =
      ok (.Ok (stitched, pool)))
    (installed : p.functions = stitched)
    (resolved : ssa.program.resolve_on_load (some (fa, ar)) mc keys = ok (.Ok (some id)))
    (layout : ∀ globalAtom key fid, ssa.program.packed_mfa mc.mod_atom globalAtom ar = ok (some key) →
      (key, fid) ∈ keys.val → ∃ f, functions.val[fid.val]? = some f ∧
        f.mod_atom = mc.mod_atom ∧ f.fun_atom = globalAtom ∧ f.arity.val = ar.val) :
    ∃ f pc, (CoreToFullSsa.programLink (funIndex := none) p).callee id = some (f, pc) ∧
      f.mod_atom = mc.mod_atom ∧ f.arity.val = ar.val ∧
        mc.atom_map.val[fa.val]? = some f.fun_atom := by
  apply resolve_on_load_programLink resolved
  intro globalAtom key fid packed found
  obtain ⟨original, atIndex, moduleAt, functionAt, arity⟩ := layout globalAtom key fid packed found
  obtain ⟨updated, updatedAt, idVal, shape, _⟩ := stitched_function_at stitch atIndex
  refine ⟨updated, by rwa [installed], UScalar.eq_of_val_eq idVal, ?_, ?_, ?_⟩
  · exact (congrArg ssa.SsaFunction.mod_atom shape).trans moduleAt
  · exact (congrArg ssa.SsaFunction.fun_atom shape).trans functionAt
  · exact (congrArg (fun f : ssa.SsaFunction => f.arity.val) shape).trans arity

/-- A relocated instruction selects its own node directly in the final
  stitched pool, after the prepared prefix and all earlier function pools. -/
theorem stitched_owned_literal {expected : Usize}
    {functions stitched : alloc.vec.Vec ssa.SsaFunction}
    {initial pool : alloc.vec.Vec ssa.LitNode} {newLits : Slice (alloc.vec.Vec ssa.LitNode)}
    (stitch : ssa.program.stitch_lifted_functions expected functions initial newLits =
      ok (.Ok (stitched, pool)))
    {i b j : Nat} {original : ssa.SsaFunction} {block : ssa.SsaBlock}
    {dst : ssa.ValId} {literal : U32} {localPool : alloc.vec.Vec ssa.LitNode} {node : ssa.LitNode}
    (functionAt : functions.val[i]? = some original)
    (blockAt : original.blocks.val[b]? = some block)
    (instructionAt : block.instrs.val[j]? = some (.ConstLiteral dst literal))
    (localAt : newLits.val[i]? = some localPool)
    (owned : initial.val.length ≤ literal.val)
    (nodeAt : localPool.val[literal.val - initial.val.length]? = some node)
    (fits : (LiftAssembly.poolPrefix initial newLits i).length < 2 ^ 32) :
    ∃ updated newBlock shifted, stitched.val[i]? = some updated ∧
      updated.blocks.val[b]? = some newBlock ∧
      newBlock.instrs.val[j]? = some (.ConstLiteral dst shifted) ∧
      shifted.val = literal.val + ((newLits.val.take i).flatMap (·.val)).length ∧
      pool.val[shifted.val]? = some node := by
  obtain ⟨updated, atIndex, _, _, row⟩ := stitched_function_at stitch functionAt
  obtain ⟨delta, offset, rebase⟩ := LiftAssembly.stitched_offset row fits
  obtain ⟨newBlock, shifted, newAt, newInstr, index⟩ :=
    RebaseLiterals.rebase_literals_index rebase blockAt instructionAt
  have initFits : initial.val.length < 2 ^ 32 := by
    simp only [LiftAssembly.poolPrefix, List.length_append] at fits
    omega
  have baseVal : (UScalar.cast .U32 (alloc.vec.Vec.len initial)).val = initial.val.length := by
    simpa [UScalar.cast_val_eq] using initFits
  rw [baseVal, ite_eq_right (Nat.not_lt.mpr owned), offset] at index
  refine ⟨updated, newBlock, shifted, atIndex, newAt, newInstr, index, ?_⟩
  have inLocal := (List.getElem?_eq_some_iff.mp localAt).1
  have splitRow : newLits.val =
      (newLits.val.take i ++ [localPool]) ++ newLits.val.drop (i + 1) := by
    have head := List.take_succ_eq_append_getElem inLocal
    rw [(List.getElem?_eq_some_iff.mp localAt).2] at head
    exact (List.take_append_drop (i + 1) newLits.val).symm.trans
      (congrArg (· ++ newLits.val.drop (i + 1)) head)
  let prior := (newLits.val.take i).flatMap (·.val)
  have finalPool := (LiftAssembly.stitch_lifted_functions_spec stitch).2.1
  have contents : pool.val = (initial.val ++ prior) ++
      (localPool.val ++ (newLits.val.drop (i + 1)).flatMap (·.val)) := by
    simp only [LiftAssembly.poolPrefix, List.take_length] at finalPool
    have flat := congrArg (List.flatMap fun l : alloc.vec.Vec ssa.LitNode => l.val) splitRow
    rw [finalPool, flat]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, prior]
  have afterPrefix : (initial.val ++ prior).length ≤ shifted.val := by
    simpa only [prior, List.length_append, index] using Nat.add_le_add_right owned prior.length
  have relative : shifted.val - (initial.val ++ prior).length = literal.val - initial.val.length := by
    simpa only [List.length_append, prior, index] using
      Nat.add_sub_add_right literal.val prior.length initial.val.length
  rw [contents, List.getElem?_append_right afterPrefix, relative,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp nodeAt).1]
  exact nodeAt

end BeamcProofs.Opt.Extracted.ProgramTables

import BeamcProofs.Sim.BeamToSsa.LiftPreparedLabels

/-! **The export rows `lift_prepare` builds (Front C, `EXPORT-ENTRY-F0`).** Each row
`(key, id)` of `exports_in_order` comes from an export `e` of a module `k`: the module's label
table maps `e.label` to `id`, the key's low byte is `e.arity`, and every function a label table
names was registered from the `func_info` before that label (`EntryShape`). -/

namespace BeamcProofs.Top.PrepareExports

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Ssa (bind_eq_ok push_ok vidx_ok sidx_ok add1_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post post_loop flow)

/-- The function row `info` was registered from the `func_info` at `info.info_idx`: its name atom
(through the module's atom map `atoms`), its arity, and the label number `l` read from the
instruction after it. -/
def EntryShape (m : beam.BeamModule) (atoms : List U32) (l : Nat) (info : ssa.program.FuncInfo) : Prop :=
  ∃ (ins : beam.BeamInstr) (x : U32) (w : U64) (ins1 : beam.BeamInstr) (a0 : beam.BeamArg) (lab : U32),
    m.code.val[info.info_idx.val]? = some ins ∧ ins.opcode = beam.opcodes.OP_FUNC_INFO ∧
    ins.args.val[1]? = some (.Atom x) ∧ atoms[x.val]? = some info.fun_atom ∧
    ins.args.val[2]? = some (.Unsigned w) ∧ info.arity = UScalar.cast .U32 w ∧
    m.code.val[info.info_idx.val + 1]? = some ins1 ∧ ins1.args.val[0]? = some a0 ∧
    ssa.program.label_num a0 = ok lab ∧ lab.val = l

/-- Every function the label table of module `k` names is a row registered for module `k` from
the `func_info` before that label. -/
def Shaped (k : Nat) (m : beam.BeamModule) (atoms labels : List U32) (funcs : List ssa.program.FuncInfo) :
    Prop :=
  ∀ (l : Nat) (id : U32), labels[l]? = some id → id ≠ ssa.program.NONE →
    ∃ j info, funcs[j]? = some info ∧ j % 2 ^ 32 = id.val ∧ info.module.val = k % 2 ^ 32 ∧
      EntryShape m atoms l info

theorem Shaped.extend {k : Nat} {m : beam.BeamModule} {atoms labels : List U32}
    {funcs rest : List ssa.program.FuncInfo}
    (held : Shaped k m atoms labels funcs) : Shaped k m atoms labels (funcs ++ rest) := by
  intro l id found named
  obtain ⟨j, info, row, wrap, module, shape⟩ := held l id found named
  exact ⟨j, info, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp row).1).trans row, wrap,
    module, shape⟩

private theorem shaped_none (k : Nat) (m : beam.BeamModule) (atoms : List U32) (n : Nat)
    (funcs : List ssa.program.FuncInfo) :
    Shaped k m atoms (List.replicate n ssa.program.NONE) funcs := by
  intro l id found named
  rw [List.getElem?_replicate] at found
  split at found
  · exact (named (Option.some.inj found).symm).elim
  · cases found

/-- Kill a branch whose result is `ok (Err _)` against an expected `ok (Ok _)`. -/
local macro "err_branch" h:ident : tactic =>
  `(tactic| (repeat (rw [bind_eq_ok] at $h:ident; obtain ⟨_, _, $h:ident⟩ := $h:ident)
             have hh := Result.ok_injective $h:ident
             cases hh))

theorem func_info_operands_ok {m : beam.BeamModule} {idx : Usize} {x ar : U32}
    (h : ssa.program.func_info_operands m idx = ok (.Ok (x, ar))) :
    ∃ ins w, m.code.val[idx.val]? = some ins ∧ ins.args.val[1]? = some (.Atom x) ∧
      ins.args.val[2]? = some (.Unsigned w) ∧ ar = UScalar.cast .U32 w := by
  unfold ssa.program.func_info_operands at h
  obtain ⟨bi, hbi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨biIn, biEq⟩ := vidx_ok _ _ _ hbi
  obtain ⟨ba, hba, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨baIn, baEq⟩ := vidx_ok _ _ _ hba
  have codeAt : m.code.val[idx.val]? = some bi := by rw [biEq]; exact List.getElem?_eq_getElem biIn
  have arg1 : bi.args.val[1]? = some ba := by rw [baEq]; exact List.getElem?_eq_getElem baIn
  cases ba
  case Atom x0 =>
    dsimp only at h
    obtain ⟨ba1, hba1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ba1In, ba1Eq⟩ := vidx_ok _ _ _ hba1
    have arg2 : bi.args.val[2]? = some ba1 := by rw [ba1Eq]; exact List.getElem?_eq_getElem ba1In
    cases ba1
    case Unsigned w =>
      dsimp only at h
      simp only [lift, bind_ok] at h
      have e := core.result.Result.Ok.inj (Result.ok_injective h)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨bi, w, codeAt, arg1, arg2, rfl⟩
    all_goals (dsimp only at h; err_branch h)
  all_goals (dsimp only at h; err_branch h)

theorem export_function_ok {m : beam.BeamModule} {labels : Slice U32} {l fid : U32}
    (h : ssa.program.export_function m labels l = ok (.Ok fid)) :
    labels.val[l.val]? = some fid ∧ fid ≠ ssa.program.NONE := by
  unfold ssa.program.export_function at h
  simp only [lift, bind_ok] at h
  obtain ⟨f, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨fIn, fEq⟩ := sidx_ok _ _ _ hf
  split at h
  · err_branch h
  · rename_i ne
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective h)
    refine ⟨?_, ne⟩
    rw [fEq]
    have := List.getElem?_eq_getElem fIn
    simpa [BeamcProofs.Ssa.cast_usize] using this

theorem packed_low {m f a : U32} {key : U64}
    (h : ssa.program.packed_mfa m f a = ok (some key)) : (key &&& 255#u64).val = a.val := by
  unfold ssa.program.packed_mfa at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  rename_i small
  simp only [lift, bind_ok] at h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Option.some.inj (Result.ok_injective h)
  have s2 := U64.ShiftLeft_IScalar_spec (UScalar.cast .U64 m) 36#i32 (by decide) (by decide)
  rw [hi2, WP.spec_ok] at s2
  have s4 := U64.ShiftLeft_IScalar_spec (UScalar.cast .U64 f) 8#i32 (by decide) (by decide)
  rw [hi4, WP.spec_ok] at s4
  have aLe : a.bv.toNat ≤ 255 := by
    have : ¬ a.val > 255 := small
    have : a.val = a.bv.toNat := rfl
    omega
  have bv2 : i2.bv = (UScalar.cast .U64 m).bv <<< 36 := s2.2
  have bv4 : i4.bv = (UScalar.cast .U64 f).bv <<< 8 := s4.2
  have bits : ∀ (M F : BitVec 64) (A : BitVec 32), A.toNat ≤ 255 →
      ((M <<< 36 ||| F <<< 8) ||| A.setWidth 64) &&& 255#64 = A.setWidth 64 := by
    intro M F A h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    show _ &&& 255 = _
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow,
      Nat.or_mod_two_pow]
    have h1 : M.toNat * 2 ^ 36 % 2 ^ 64 % 2 ^ 8 = 0 := by omega
    have h2 : F.toNat * 2 ^ 8 % 2 ^ 64 % 2 ^ 8 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 8 ≤ 64))]; exact Nat.mul_mod_left _ _
    have h3 : A.toNat % 2 ^ 64 % 2 ^ 8 = A.toNat % 2 ^ 64 := by omega
    rw [h1, h2, h3, Nat.zero_or, Nat.zero_or]
  have key : ((i2 ||| i4) ||| UScalar.cast .U64 a) &&& 255#u64 = UScalar.cast .U64 a := by
    apply UScalar.eq_of_val_eq
    show (((i2 ||| i4) ||| UScalar.cast .U64 a) &&& 255#u64).bv.toNat = (UScalar.cast .U64 a).bv.toNat
    congr 1
    show ((i2.bv ||| i4.bv) ||| (UScalar.cast .U64 a).bv) &&& (255#u64).bv = (UScalar.cast .U64 a).bv
    rw [bv2, bv4, UScalar.cast_bv_eq]
    exact bits _ _ a.bv aLe
  rw [key, UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by have := a.hBounds; simp at this ⊢; omega)

theorem pack_low {m f a : U32} {key : U64}
    (h : ssa.program.pack_mfa m f a = ok (.Ok key)) : (key &&& 255#u64).val = a.val := by
  unfold ssa.program.pack_mfa at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => dsimp only at h; err_branch h
  | some k =>
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective h)
    exact packed_low ho

/-- Registering a function writes its new row number at its entry label, appends a row for this
module registered from its `func_info`, and keeps the export rows. -/
theorem register_shaped {m : beam.BeamModule} {mi start header stop : Usize}
    {modAtom : U32} {atoms labels updatedLabels : Slice U32}
    {tables updated : ssa.program.Tables}
    (run : ssa.program.register_function mi m modAtom atoms labels
      tables (start, header, stop) = ok (.Ok (), updatedLabels, updated))
    (marker : LiftScan.opcodeAt m.code header.val = some beam.opcodes.OP_FUNC_INFO)
    (held : Shaped mi.val m atoms.val labels.val tables.funcs.val) :
    Shaped mi.val m atoms.val updatedLabels.val updated.funcs.val ∧
      (∃ rest, updated.funcs.val = tables.funcs.val ++ rest) ∧ updated.exp_keys = tables.exp_keys := by
  unfold ssa.program.register_function at run
  simp only [lift, bind_ok] at run
  obtain ⟨operands, hops, run⟩ := (bind_eq_ok _ _ _).mp run
  cases operands with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok pair =>
    obtain ⟨x, ar⟩ := pair
    obtain ⟨ins, w, insAt, arg1, arg2, arEq⟩ := func_info_operands_ok hops
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨checked, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases checked with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ =>
      simp only [bind_ok] at run
      obtain ⟨counted, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases counted
      case Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      simp only [bind_ok] at run
      obtain ⟨i1, hi1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨bi, hbi, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨ba, hba, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨entry, hentry, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, back⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨fa, hfa, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨packed, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases packed with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        simp at run
        obtain ⟨rfl, rfl⟩ := run
        unfold Slice.index_mut_usize at opened
        obtain ⟨_, _, opened⟩ := (bind_eq_ok _ _ _).mp opened
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective opened)
        have grown := push_ok _ _ _ pushed
        have i1v := add1_ok _ _ hi1
        obtain ⟨biIn, biEq⟩ := vidx_ok _ _ _ hbi
        obtain ⟨baIn, baEq⟩ := vidx_ok _ _ _ hba
        obtain ⟨faIn, faEq⟩ := sidx_ok _ _ _ hfa
        have opcode : ins.opcode = beam.opcodes.OP_FUNC_INFO := by
          simp only [LiftScan.opcodeAt, insAt, Option.map_some] at marker
          exact Option.some.inj marker
        have funAt : atoms.val[x.val]? = some fa := by
          rw [faEq]; simpa [BeamcProofs.Ssa.cast_usize] using List.getElem?_eq_getElem faIn
        have nextAt : m.code.val[header.val + 1]? = some bi := by
          rw [← i1v, biEq]; exact List.getElem?_eq_getElem biIn
        have argAt : bi.args.val[0]? = some ba := by
          rw [baEq]; exact List.getElem?_eq_getElem baIn
        refine ⟨?_, ⟨_, grown⟩, rfl⟩
        intro l id found named
        rw [Slice.set_val_eq] at found
        rw [grown]
        by_cases here : (UScalar.cast .Usize entry : Usize).val = l
        · subst here
          rw [List.getElem?_set_self'] at found
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
          refine ⟨tables.funcs.val.length, _, List.getElem?_concat_length .., ?_, ?_,
            ins, x, w, bi, ba, entry, insAt, opcode, arg1, funAt, arg2, arEq, nextAt, argAt, hentry,
            (BeamcProofs.Ssa.cast_usize entry).symm⟩
          · simp [UScalar.cast_val_eq]
          · simp [UScalar.cast_val_eq]
        · rw [List.getElem?_set_ne here] at found
          obtain ⟨j, info, row, wrap, module, shape⟩ := held l id found named
          exact ⟨j, info, List.getElem?_append_left (List.getElem?_eq_some_iff.mp row).1 ▸ row, wrap,
            module, shape⟩

/-- The label table a module's function scan returns, with the rows it appended. -/
def BuiltShaped (k : Nat) (m : beam.BeamModule) (atoms : List U32) (tab : ssa.program.Tables)
    (out : core.result.Result (alloc.vec.Vec U32) CompileError × ssa.program.Tables) : Prop :=
  match out.1 with
  | .Ok labels => Shaped k m atoms labels.val out.2.funcs.val ∧
      (∃ rest, out.2.funcs.val = tab.funcs.val ++ rest) ∧ out.2.exp_keys = tab.exp_keys
  | .Err _ => True

theorem module_functions_shaped {mi : Usize} {m : beam.BeamModule} {modAtom : U32}
    {atoms : Slice U32} {tab : ssa.program.Tables} :
    Post (ssa.program.module_functions mi m modAtom atoms tab) (BuiltShaped mi.val m atoms.val tab) := by
  intro out run
  unfold ssa.program.module_functions at run
  simp only [lift, bind_ok] at run
  obtain ⟨initial, resized, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨scanned, scanRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases scanned with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨failed, residual, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    cases failed with
    | Ok _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at residual
    | Err _ => trivial
  | Ok ranges =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    have empty : ∃ n, initial.val = List.replicate n ssa.program.NONE := by
      have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
        (UScalar.cast .Usize m.label_count) ssa.program.NONE rfl
      obtain ⟨made, madeAt, value⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp spec
      obtain rfl := Result.ok_injective (madeAt.symm.trans resized)
      exact ⟨_, by simpa [List.resize] using value⟩
    obtain ⟨_, empty⟩ := empty
    refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec U32 × Usize) =>
        Shaped mi.val m atoms.val state.2.1.val state.1.funcs.val ∧
          (∃ rest, state.1.funcs.val = tab.funcs.val ++ rest) ∧ state.1.exp_keys = tab.exp_keys)
      ⟨by rw [empty]; exact shaped_none _ _ _ _ _, ⟨[], by simp⟩, rfl⟩ ?_ out run
    rintro ⟨current, labels, f⟩ ⟨held, ⟨rest, grown⟩, keys⟩ step stepped
    dsimp only at stepped
    unfold ssa.program.module_functions_loop.body at stepped
    dsimp only at stepped
    split at stepped
    · obtain rfl := Result.ok_injective stepped
      exact ⟨held, ⟨rest, grown⟩, keys⟩
    · obtain ⟨⟨start, header⟩, hrow, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨rowIn, rowEq⟩ := vidx_ok _ _ _ hrow
      have marker : LiftScan.opcodeAt m.code header.val = some beam.opcodes.OP_FUNC_INFO :=
        LiftScan.scanned_function_marker scanRun (row := (start, header))
          (by rw [rowEq]; exact List.getElem_mem rowIn)
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨stop, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      simp only [lift, bind_ok] at stepped
      obtain ⟨⟨result, written, updated⟩, registered, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      cases result with
      | Ok _ =>
        obtain rfl := Result.ok_injective stepped
        obtain ⟨kept, ⟨extra, appended⟩, keys'⟩ := register_shaped registered marker held
        exact ⟨kept, ⟨rest ++ extra, by rw [appended, grown, List.append_assoc]⟩, keys'.trans keys⟩
      | Err _ =>
        obtain rfl := Result.ok_injective stepped
        trivial

/-- An export row of module `m`: an export whose label the module's label table maps to the row's
function, the key's low byte being the export's arity. -/
def RowFrom (m : beam.BeamModule) (labels : List U32) (row : U64 × U32) : Prop :=
  ∃ e ∈ m.exports.val, labels[e.label.val]? = some row.2 ∧ row.2 ≠ ssa.program.NONE ∧
    (row.1 &&& 255#u64).val = e.arity.val

theorem module_exports_rows {m : beam.BeamModule} {modAtom : U32} {atoms labels : Slice U32}
    {exports : alloc.vec.Vec (U64 × U32)} :
    Post (ssa.program.module_exports m modAtom atoms labels exports) (fun out =>
      out.1 = .Ok () → ∀ row ∈ out.2.val, row ∈ exports.val ∨ RowFrom m labels.val row) := by
  intro out run
  unfold ssa.program.module_exports ssa.program.module_exports_loop at run
  refine post_loop (invariant := fun (state : alloc.vec.Vec (U64 × U32) × Usize) =>
      ∀ row ∈ state.1.val, row ∈ exports.val ∨ RowFrom m labels.val row)
    (property := fun out => out.1 = .Ok () → ∀ row ∈ out.2.val, row ∈ exports.val ∨ RowFrom m labels.val row)
    (fun row mem => .inl mem) ?_ out run
  rintro ⟨current, e⟩ held step stepped
  change ∀ row ∈ current.val, row ∈ exports.val ∨ RowFrom m labels.val row at held
  unfold ssa.program.module_exports_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain rfl := Result.ok_injective stepped
    exact fun _ => held
  · obtain ⟨ex, hex, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨r, hr, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    cases r with
    | Err _ =>
      obtain rfl := Result.ok_injective stepped
      intro bad; cases bad
    | Ok fid =>
      dsimp only at stepped
      simp only [lift, bind_ok] at stepped
      obtain ⟨g, hg, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨r1, hr1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      cases r1 with
      | Err _ =>
        obtain rfl := Result.ok_injective stepped
        intro bad; cases bad
      | Ok key =>
        dsimp only at stepped
        obtain ⟨pushedV, pushed, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain rfl := Result.ok_injective stepped
        intro row mem
        change row ∈ pushedV.val at mem
        rw [push_ok _ _ _ pushed] at mem
        rcases List.mem_append.mp mem with old | new
        · exact held row old
        · obtain rfl := List.mem_singleton.mp new
          obtain ⟨exIn, exEq⟩ := vidx_ok _ _ _ hex
          obtain ⟨at', ne⟩ := export_function_ok hr
          right
          exact ⟨ex, by rw [exEq]; exact List.getElem_mem exIn, at', ne, pack_low hr1⟩

private theorem branch_ok {α E : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok value : core.result.Result α E) =
      ok (.Continue value) := rfl

/-- A built module context: its label table is `Shaped` over the rows after it, and the export
rows it added are its own. -/
theorem build_module_shaped {mi : Usize} {m : beam.BeamModule} {atoms : ssa.atoms.AtomTable}
    {base : Usize} {decoded : Slice beam.etf.EtfTerm} {tab after : ssa.program.Tables} {mc : ssa.program.ModCtx}
    (run : ssa.program.build_module mi m atoms base decoded tab = ok (.Ok mc, after)) :
    Shaped mi.val m mc.atom_map.val mc.label_func.val after.funcs.val ∧
      (∃ rest, after.funcs.val = tab.funcs.val ++ rest) ∧
      ∀ row ∈ after.exp_keys.val, row ∈ tab.exp_keys.val ∨ RowFrom m mc.label_func.val row := by
  unfold ssa.program.build_module at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨literals, pool⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases literals with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
    simp only [uncurry_apply_pair] at run
    rw [branch_ok, bind_ok] at run
    obtain ⟨⟨functions, tables⟩, built, run⟩ := (bind_eq_ok _ _ _).mp run
    have shaped := module_functions_shaped _ built
    cases functions with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok labels =>
      obtain ⟨sh, grown, keys⟩ := shaped
      simp only [uncurry_apply_pair] at run
      rw [branch_ok, bind_ok] at run
      obtain ⟨⟨exported, rows⟩, exRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have fromRows := module_exports_rows _ exRun
      cases exported with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [uncurry_apply_pair] at run
        rw [branch_ok, bind_ok] at run
        obtain ⟨made, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        obtain rfl := core.result.Result.Ok.inj made
        refine ⟨by simpa only [BeamcProofs.Ssa.deref_val] using sh, grown, fun row mem => ?_⟩
        rcases fromRows rfl row mem with old | new
        · have k2 : tables.exp_keys = tab.exp_keys := keys
          left; rw [← k2]; exact old
        · exact .inr (by simpa only [BeamcProofs.Ssa.deref_val] using new)

/-- The module loop's state: every context built so far is `Shaped` over the current rows, and every
export row comes from one of them (or was there at the start). -/
abbrev TablesState (prog : beam.BeamProgram) (start : List (U64 × U32)) (funcs : List ssa.program.FuncInfo)
    (keys : List (U64 × U32)) (mods : List ssa.program.ModCtx) : Prop :=
  (∀ (k : Nat) (mc : ssa.program.ModCtx), mods[k]? = some mc → ∃ m, prog.modules.val[k]? = some m ∧
      Shaped k m mc.atom_map.val mc.label_func.val funcs) ∧
    ∀ row ∈ keys, row ∈ start ∨ ∃ (k : Nat) (m : beam.BeamModule) (mc : ssa.program.ModCtx),
      prog.modules.val[k]? = some m ∧ mods[k]? = some mc ∧ RowFrom m mc.label_func.val row

theorem module_tables_rows {prog : beam.BeamProgram} {atoms : ssa.atoms.AtomTable}
    {base : Slice U32} {decoded : Slice (alloc.vec.Vec beam.etf.EtfTerm)} {tab : ssa.program.Tables} :
    Post (ssa.program.build_module_tables prog atoms base decoded tab) (fun out =>
      match out.1 with
      | .Ok (mods, _) => TablesState prog tab.exp_keys.val out.2.funcs.val out.2.exp_keys.val mods.val
      | .Err _ => True) := by
  intro out run
  unfold ssa.program.build_module_tables at run
  refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec ssa.program.ModCtx ×
        alloc.vec.Vec (U64 × U32) × Usize) =>
      state.2.1.val.length = state.2.2.2.val ∧
        TablesState prog tab.exp_keys.val state.1.funcs.val state.1.exp_keys.val state.2.1.val)
    (property := fun out =>
      match out.1 with
      | .Ok (mods, _) => TablesState prog tab.exp_keys.val out.2.funcs.val out.2.exp_keys.val mods.val
      | .Err _ => True)
    ?_ ?_ out run
  · refine ⟨rfl, fun _ _ found => ?_, fun row mem => Or.inl mem⟩
    simp [alloc.vec.Vec.with_capacity] at found
  rintro ⟨current, mods, keys, mi⟩ ⟨size, held, rows⟩ step stepped
  change mods.val.length = mi.val at size
  change ∀ (k : Nat) (mc : ssa.program.ModCtx), mods.val[k]? = some mc → ∃ m, prog.modules.val[k]? = some m ∧
      Shaped k m mc.atom_map.val mc.label_func.val current.funcs.val at held
  change ∀ row ∈ current.exp_keys.val, row ∈ tab.exp_keys.val ∨ ∃ (k : Nat) (m : beam.BeamModule)
      (mc : ssa.program.ModCtx), prog.modules.val[k]? = some m ∧ mods.val[k]? = some mc ∧ RowFrom m mc.label_func.val row at rows
  dsimp only at stepped
  unfold ssa.program.build_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain rfl := Result.ok_injective stepped
    exact ⟨held, rows⟩
  · obtain ⟨bm, hbm, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    simp only [lift, bind_ok] at stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨result, updated⟩, built, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    cases result with
    | Err _ =>
      obtain rfl := Result.ok_injective stepped
      trivial
    | Ok mc =>
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨added, pushed, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨next, advanced, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      obtain ⟨fresh, ⟨rest, grown⟩, newRows⟩ := build_module_shaped built
      obtain ⟨bmIn, bmEq⟩ := vidx_ok _ _ _ hbm
      have bmAt : prog.modules.val[mi.val]? = some bm := by
        rw [bmEq]; exact List.getElem?_eq_getElem bmIn
      have appended := push_ok _ _ _ pushed
      have counted := add1_ok _ _ advanced
      have old : ∀ k mc', mods.val[k]? = some mc' → added.val[k]? = some mc' := fun k mc' f => by
        rw [appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp f).1]; exact f
      have newAt : added.val[mi.val]? = some mc := by
        rw [appended, List.getElem?_append_right (by omega)]; simp [size]
      refine ⟨by simp [appended, size, counted], ?_, ?_⟩
      · intro k module found
        change added.val[k]? = some module at found
        rw [appended] at found
        by_cases lt : k < mods.val.length
        · rw [List.getElem?_append_left lt] at found
          obtain ⟨m, mAt, sh⟩ := held k module found
          exact ⟨m, mAt, by rw [grown]; exact sh.extend⟩
        · rw [List.getElem?_append_right (by omega)] at found
          obtain ⟨zero, rfl⟩ : k - mods.val.length = 0 ∧ module = mc := by
            rcases h : k - mods.val.length with _ | n
            · rw [h] at found
              exact ⟨rfl, (Option.some.inj found).symm⟩
            · rw [h] at found
              cases found
          have : k = mi.val := by omega
          subst this
          exact ⟨bm, bmAt, fresh⟩
      · intro row mem
        rcases newRows row mem with prev | own
        · rcases rows row prev with start | ⟨k, m, mc', mAt, mcAt, from'⟩
          · exact .inl start
          · exact .inr ⟨k, m, mc', mAt, old k mc' mcAt, from'⟩
        · exact .inr ⟨mi.val, bm, mc, bmAt, newAt, own⟩

/-- Resolution keeps each context's label table and atom map. -/
def SameCtx (before after : List ssa.program.ModCtx) : Prop :=
  after.length = before.length ∧ ∀ (k : Nat) changed, after[k]? = some changed →
    ∃ mc, before[k]? = some mc ∧ changed.label_func = mc.label_func ∧ changed.atom_map = mc.atom_map

private theorem resolve_row_same {module : beam.BeamModule} {keys deferred : Slice (U64 × U32)}
    {ctx after : ssa.program.ModCtx} {literals literals' : alloc.vec.Vec ssa.LitNode}
    {records records' : alloc.vec.Vec ssa.SsaRecordDef} {r : core.result.Result Unit CompileError}
    (run : ssa.program.resolve_module_tables_row module keys deferred ctx literals records =
      ok (r, after, literals', records')) :
    after.label_func = ctx.label_func ∧ after.atom_map = ctx.atom_map := by
  unfold ssa.program.resolve_module_tables_row at run
  obtain ⟨resolved, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases resolved with
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [← (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1]
    exact ⟨rfl, rfl⟩
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [← (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1]
    exact ⟨rfl, rfl⟩

private theorem resolve_tables_same {prog : beam.BeamProgram} {keys deferred : Slice (U64 × U32)}
    {mods : Slice ssa.program.ModCtx} {literals : alloc.vec.Vec ssa.LitNode} :
    Post (ssa.program.resolve_module_tables prog keys deferred mods literals)
      (fun out => SameCtx mods.val out.2.1.val) := by
  intro out run
  unfold ssa.program.resolve_module_tables ssa.program.resolve_module_tables_loop at run
  refine post_loop (invariant := fun (state : Slice ssa.program.ModCtx × alloc.vec.Vec ssa.LitNode ×
        alloc.vec.Vec ssa.SsaRecordDef × Usize) => SameCtx mods.val state.1.val)
    (property := fun out => SameCtx mods.val out.2.1.val)
    ⟨rfl, fun k changed found => ⟨changed, found, rfl, rfl⟩⟩ ?_ out run
  rintro ⟨current, pool, records, mi⟩ held step stepped
  change SameCtx mods.val current.val at held
  dsimp only at stepped
  unfold ssa.program.resolve_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain rfl := Result.ok_injective stepped
    exact held
  · obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨mc, back⟩, opened, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨result, changed, pool', records'⟩, row, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨keptL, keptA⟩ := resolve_row_same row
    unfold Slice.index_mut_usize at opened
    obtain ⟨_, read, opened⟩ := (bind_eq_ok _ _ _).mp opened
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective opened)
    obtain ⟨_, value⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
    have updated : SameCtx mods.val (current.set mi changed).val := by
      refine ⟨by rw [Slice.set_val_eq, List.length_set]; exact held.1, ?_⟩
      intro k entry found
      rw [Slice.set_val_eq] at found
      by_cases here : mi.val = k
      · subst here
        rw [List.getElem?_set_self'] at found
        obtain ⟨_, inside, rfl⟩ := Option.map_eq_some_iff.mp found
        obtain ⟨original, atOriginal, sameL, sameA⟩ := held.2 mi.val _ inside
        refine ⟨original, atOriginal, ?_, ?_⟩
        · change changed.label_func = _
          obtain ⟨_, entry⟩ := List.getElem?_eq_some_iff.mp inside
          rw [keptL, ← sameL, value]
          simp [entry]
        · change changed.atom_map = _
          obtain ⟨_, entry⟩ := List.getElem?_eq_some_iff.mp inside
          rw [keptA, ← sameA, value]
          simp [entry]
      · rw [List.getElem?_set_ne here] at found
        exact held.2 k entry found
    cases result with
    | Ok _ =>
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      exact updated
    | Err _ =>
      obtain rfl := Result.ok_injective stepped
      exact updated

private theorem clone_keys (es : alloc.vec.Vec (U64 × U32)) :
    alloc.vec.CloneVec.clone (BuiltinClone (U64 × U32)) es = ok es := by
  obtain ⟨slice, copied, same⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := es.slice) (clone := (BuiltinClone (U64 × U32)).clone) (fun _ _ => rfl))
  subst slice
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone (BuiltinClone (U64 × U32)).clone es.slice) _ = _
  rw [copied, bind_ok]

/-- **The export rows of the production preparation.** Each module context is `Shaped` over the
final rows, and each row of `exports_in_order` comes from an export of some module. -/
theorem prepared_export_rows {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan}
    {d : Bool} (prepared : ssa.program.lift_prepare_with_on_load prog d = ok (.Ok plan)) :
    (∀ (k : Nat) (mc : ssa.program.ModCtx), plan.ctx.mods.val[k]? = some mc → ∃ m, prog.modules.val[k]? = some m ∧
      Shaped k m mc.atom_map.val mc.label_func.val plan.ctx.funcs.val) ∧
    ∀ row ∈ plan.exports_in_order.val, ∃ (k : Nat) (m : beam.BeamModule) (mc : ssa.program.ModCtx),
      prog.modules.val[k]? = some m ∧
      plan.ctx.mods.val[k]? = some mc ∧ RowFrom m mc.label_func.val row := by
  unfold ssa.program.lift_prepare_with_on_load at prepared
  simp only [lift, bind_ok] at prepared
  obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨_, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨collected, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  cases collected with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
  | Ok result =>
    obtain ⟨bases, decoded⟩ := result
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (bases, decoded))) _ = _ at prepared
    rw [bind_ok] at prepared
    obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨_, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨built, tab⟩, tables, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    have state := module_tables_rows _ tables
    cases built with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
    | Ok result =>
      obtain ⟨mods, modKeys⟩ := result
      obtain ⟨shaped, rows⟩ := state
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (mods, modKeys))) _ = _ at prepared
      rw [bind_ok] at prepared
      obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      obtain ⟨unique, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      cases unique with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
      | Ok checked =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue checked)) _ = _ at prepared
        rw [bind_ok] at prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨inOrder, cloned, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        rw [clone_keys] at cloned
        obtain rfl := Result.ok_injective cloned
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        -- both modes: the deferred modules only reach `resolve_module_tables` (their imports resolve
        -- to `Apply`); every other step is the same
        split at prepared
        all_goals
          repeat (first
            | (obtain ⟨⟨resolved, changed, _⟩, resolving, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
               have same := resolve_tables_same _ resolving
               cases resolved with
               | Err _ =>
                 simp [core.result.Result.Insts.CoreOpsTry.branch,
                   core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
               | Ok records =>
                 change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
                 rw [bind_ok] at prepared
                 simp at prepared
                 subst plan
                 obtain ⟨sameLen, sameAt⟩ := same
                 have carry : ∀ (k : Nat) (mc : ssa.program.ModCtx), mods.val[k]? = some mc →
                     ∃ mc' : ssa.program.ModCtx, changed.val[k]? = some mc' ∧
                     mc'.label_func = mc.label_func ∧ mc'.atom_map = mc.atom_map := by
                   intro k mc found
                   have inside : k < changed.val.length := by
                     change changed.val.length = mods.val.length at sameLen
                     rw [sameLen]; exact (List.getElem?_eq_some_iff.mp found).1
                   obtain ⟨mc0, at0, sL, sA⟩ := sameAt k _ (List.getElem?_eq_getElem inside)
                   change mods.val[k]? = some mc0 at at0
                   rw [found] at at0
                   obtain rfl := Option.some.inj at0
                   exact ⟨_, List.getElem?_eq_getElem inside, sL, sA⟩
                 refine ⟨fun k mc found => ?_, fun row mem => ?_⟩
                 · obtain ⟨mc0, at0, sL, sA⟩ := sameAt k mc found
                   obtain ⟨m, mAt, sh⟩ := shaped k mc0 at0
                   exact ⟨m, mAt, by rw [sL, sA]; exact sh⟩
                 · rcases rows row mem with start | ⟨k, m, mc, mAt, mcAt, from'⟩
                   · first | cases start | simp [alloc.vec.Vec.new] at start
                   · obtain ⟨mc', at', sL, -⟩ := carry k mc mcAt
                     exact ⟨k, m, mc', mAt, at', by rw [sL]; exact from'⟩)
            | obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared)

/-! ### Every export has a row (BOOT-ENTRY, C2) -/

/-- The row `lift_prepare` collects for export `e` of a module with label table `labels`: the
function the label table gives `e.label`, and a key whose low byte is `e.arity`. -/
def RowOf (labels : List U32) (e : beam.ExportEntry) (row : U64 × U32) : Prop :=
  labels[e.label.val]? = some row.2 ∧ row.2 ≠ ssa.program.NONE ∧ (row.1 &&& 255#u64).val = e.arity.val

/-- `module_exports` keeps the rows it is given and, when it succeeds, adds a row for every export. -/
theorem module_exports_complete {m : beam.BeamModule} {modAtom : U32} {atoms labels : Slice U32}
    {exports : alloc.vec.Vec (U64 × U32)} :
    Post (ssa.program.module_exports m modAtom atoms labels exports) (fun out =>
      out.1 = .Ok () → (∀ row ∈ exports.val, row ∈ out.2.val) ∧
        ∀ e ∈ m.exports.val, ∃ row ∈ out.2.val, RowOf labels.val e row) := by
  intro out run
  unfold ssa.program.module_exports ssa.program.module_exports_loop at run
  refine post_loop (invariant := fun (state : alloc.vec.Vec (U64 × U32) × Usize) =>
      (∀ row ∈ exports.val, row ∈ state.1.val) ∧
        ∀ j < state.2.val, ∀ e, m.exports.val[j]? = some e → ∃ row ∈ state.1.val, RowOf labels.val e row)
    (property := fun out => out.1 = .Ok () → (∀ row ∈ exports.val, row ∈ out.2.val) ∧
        ∀ e ∈ m.exports.val, ∃ row ∈ out.2.val, RowOf labels.val e row)
    ⟨fun _ mem => mem, fun j small => by simp at small⟩ ?_ out run
  rintro ⟨current, idx⟩ ⟨kept, covered⟩ step stepped
  change ∀ row ∈ exports.val, row ∈ current.val at kept
  change ∀ j < idx.val, ∀ e, m.exports.val[j]? = some e → ∃ row ∈ current.val, RowOf labels.val e row at covered
  unfold ssa.program.module_exports_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · rename_i ended
    obtain rfl := Result.ok_injective stepped
    intro _
    refine ⟨kept, fun e mem => ?_⟩
    obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem mem
    have size : idx.val = m.exports.val.length := by
      have := congrArg UScalar.val ended
      simpa using this
    exact covered j (by omega) _ (List.getElem?_eq_getElem inside)
  · obtain ⟨ex, hex, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨r, hr, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    cases r with
    | Err _ =>
      obtain rfl := Result.ok_injective stepped
      intro bad; cases bad
    | Ok fid =>
      dsimp only at stepped
      simp only [lift, bind_ok] at stepped
      obtain ⟨g, hg, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨r1, hr1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      cases r1 with
      | Err _ =>
        obtain rfl := Result.ok_injective stepped
        intro bad; cases bad
      | Ok key =>
        dsimp only at stepped
        obtain ⟨pushedV, pushed, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨next, advanced, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain rfl := Result.ok_injective stepped
        have appended := push_ok _ _ _ pushed
        have counted := add1_ok _ _ advanced
        obtain ⟨exIn, exEq⟩ := vidx_ok _ _ _ hex
        obtain ⟨at', ne⟩ := export_function_ok hr
        have grown : ∀ row ∈ current.val, row ∈ pushedV.val := fun row mem => by
          rw [appended]; exact List.mem_append_left _ mem
        refine ⟨fun row mem => grown row (kept row mem), fun j small e found => ?_⟩
        change j < next.val at small
        by_cases old : j < idx.val
        · obtain ⟨row, mem, rowOf⟩ := covered j old e found
          exact ⟨row, grown row mem, rowOf⟩
        · have same : j = idx.val := by omega
          subst same
          have : e = ex := by
            rw [exEq]
            exact (Option.some.inj ((List.getElem?_eq_getElem exIn).symm.trans found)).symm
          subst this
          refine ⟨(key, fid), by rw [appended]; simp, at', ne, pack_low hr1⟩

/-- A built module context: the rows before it are kept, and every export of the module has a row
over the context's label table. -/
theorem build_module_complete {mi : Usize} {m : beam.BeamModule} {atoms : ssa.atoms.AtomTable}
    {base : Usize} {decoded : Slice beam.etf.EtfTerm} {tab after : ssa.program.Tables} {mc : ssa.program.ModCtx}
    (run : ssa.program.build_module mi m atoms base decoded tab = ok (.Ok mc, after)) :
    (∀ row ∈ tab.exp_keys.val, row ∈ after.exp_keys.val) ∧
      ∀ e ∈ m.exports.val, ∃ row ∈ after.exp_keys.val, RowOf mc.label_func.val e row := by
  unfold ssa.program.build_module at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨literals, pool⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases literals with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
    simp only [uncurry_apply_pair] at run
    rw [branch_ok, bind_ok] at run
    obtain ⟨⟨functions, tables⟩, built, run⟩ := (bind_eq_ok _ _ _).mp run
    have shaped := module_functions_shaped _ built
    cases functions with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok labels =>
      obtain ⟨_, _, keys⟩ := shaped
      simp only [uncurry_apply_pair] at run
      rw [branch_ok, bind_ok] at run
      obtain ⟨⟨exported, rows⟩, exRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have complete := module_exports_complete _ exRun
      cases exported with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [uncurry_apply_pair] at run
        rw [branch_ok, bind_ok] at run
        obtain ⟨made, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        obtain rfl := core.result.Result.Ok.inj made
        obtain ⟨kept, every⟩ := complete rfl
        have k2 : tables.exp_keys = tab.exp_keys := keys
        refine ⟨fun row mem => kept row (by rw [k2]; exact mem), fun e mem => ?_⟩
        obtain ⟨row, rowMem, rowOf⟩ := every e mem
        exact ⟨row, rowMem, by simpa only [BeamcProofs.Ssa.deref_val] using rowOf⟩

/-- The module loop: every built context has a row for every export of its module, and earlier rows
stay. -/
theorem module_tables_complete {prog : beam.BeamProgram} {atoms : ssa.atoms.AtomTable}
    {base : Slice U32} {decoded : Slice (alloc.vec.Vec beam.etf.EtfTerm)} {tab : ssa.program.Tables} :
    Post (ssa.program.build_module_tables prog atoms base decoded tab) (fun out =>
      match out.1 with
      | .Ok (mods, _) => ∀ (k : Nat) (mc : ssa.program.ModCtx) (m : beam.BeamModule),
          mods.val[k]? = some mc → prog.modules.val[k]? = some m →
          ∀ e ∈ m.exports.val, ∃ row ∈ out.2.exp_keys.val, RowOf mc.label_func.val e row
      | .Err _ => True) := by
  intro out run
  unfold ssa.program.build_module_tables at run
  refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec ssa.program.ModCtx ×
        alloc.vec.Vec (U64 × U32) × Usize) =>
      state.2.1.val.length = state.2.2.2.val ∧
        ∀ (k : Nat) (mc : ssa.program.ModCtx) (m : beam.BeamModule),
          state.2.1.val[k]? = some mc → prog.modules.val[k]? = some m →
          ∀ e ∈ m.exports.val, ∃ row ∈ state.1.exp_keys.val, RowOf mc.label_func.val e row)
    (property := fun out =>
      match out.1 with
      | .Ok (mods, _) => ∀ (k : Nat) (mc : ssa.program.ModCtx) (m : beam.BeamModule),
          mods.val[k]? = some mc → prog.modules.val[k]? = some m →
          ∀ e ∈ m.exports.val, ∃ row ∈ out.2.exp_keys.val, RowOf mc.label_func.val e row
      | .Err _ => True)
    ?_ ?_ out run
  · refine ⟨rfl, fun _ _ _ found => ?_⟩
    simp [alloc.vec.Vec.with_capacity] at found
  rintro ⟨current, mods, keys, mi⟩ ⟨size, held⟩ step stepped
  change mods.val.length = mi.val at size
  change ∀ (k : Nat) (mc : ssa.program.ModCtx) (m : beam.BeamModule),
      mods.val[k]? = some mc → prog.modules.val[k]? = some m →
      ∀ e ∈ m.exports.val, ∃ row ∈ current.exp_keys.val, RowOf mc.label_func.val e row at held
  dsimp only at stepped
  unfold ssa.program.build_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain rfl := Result.ok_injective stepped
    exact held
  · obtain ⟨bm, hbm, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    simp only [lift, bind_ok] at stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨result, updated⟩, built, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    cases result with
    | Err _ =>
      obtain rfl := Result.ok_injective stepped
      trivial
    | Ok mc =>
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨added, pushed, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨next, advanced, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      obtain ⟨kept, own⟩ := build_module_complete built
      obtain ⟨bmIn, bmEq⟩ := vidx_ok _ _ _ hbm
      have bmAt : prog.modules.val[mi.val]? = some bm := by
        rw [bmEq]; exact List.getElem?_eq_getElem bmIn
      have appended := push_ok _ _ _ pushed
      have counted := add1_ok _ _ advanced
      refine ⟨by simp [appended, size, counted], ?_⟩
      intro k module m found mAt e eMem
      change added.val[k]? = some module at found
      rw [appended] at found
      by_cases lt : k < mods.val.length
      · rw [List.getElem?_append_left lt] at found
        obtain ⟨row, rowMem, rowOf⟩ := held k module m found mAt e eMem
        exact ⟨row, kept row rowMem, rowOf⟩
      · rw [List.getElem?_append_right (by omega)] at found
        obtain ⟨zero, rfl⟩ : k - mods.val.length = 0 ∧ module = mc := by
          rcases h : k - mods.val.length with _ | n
          · rw [h] at found
            exact ⟨rfl, (Option.some.inj found).symm⟩
          · rw [h] at found
            cases found
        have : k = mi.val := by omega
        subst this
        rw [bmAt] at mAt
        obtain rfl := Option.some.inj mAt
        exact own e eMem

/-- **Every export of every module has a row of `exports_in_order`** over its (final) module
context's label table. -/
theorem prepared_export_complete {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan}
    {d : Bool} (prepared : ssa.program.lift_prepare_with_on_load prog d = ok (.Ok plan)) :
    ∀ (k : Nat) (mc : ssa.program.ModCtx) (m : beam.BeamModule), plan.ctx.mods.val[k]? = some mc →
      prog.modules.val[k]? = some m →
      ∀ e ∈ m.exports.val, ∃ row ∈ plan.exports_in_order.val, RowOf mc.label_func.val e row := by
  unfold ssa.program.lift_prepare_with_on_load at prepared
  simp only [lift, bind_ok] at prepared
  obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨_, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨collected, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  cases collected with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
  | Ok result =>
    obtain ⟨bases, decoded⟩ := result
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (bases, decoded))) _ = _ at prepared
    rw [bind_ok] at prepared
    obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨_, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨built, tab⟩, tables, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    have state := module_tables_complete _ tables
    cases built with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
    | Ok result =>
      obtain ⟨mods, modKeys⟩ := result
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (mods, modKeys))) _ = _ at prepared
      rw [bind_ok] at prepared
      obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      obtain ⟨unique, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      cases unique with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
      | Ok checked =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue checked)) _ = _ at prepared
        rw [bind_ok] at prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨inOrder, cloned, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        rw [clone_keys] at cloned
        obtain rfl := Result.ok_injective cloned
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        -- both modes: the deferred modules only reach `resolve_module_tables` (their imports resolve
        -- to `Apply`); every other step is the same
        split at prepared
        all_goals
          repeat (first
            | (obtain ⟨⟨resolved, changed, _⟩, resolving, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
               have same := resolve_tables_same _ resolving
               cases resolved with
               | Err _ =>
                 simp [core.result.Result.Insts.CoreOpsTry.branch,
                   core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
               | Ok records =>
                 change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
                 rw [bind_ok] at prepared
                 simp at prepared
                 subst plan
                 obtain ⟨_, sameAt⟩ := same
                 intro k mc m found mAt e eMem
                 obtain ⟨mc0, at0, sL, -⟩ := sameAt k mc found
                 obtain ⟨row, rowMem, rowOf⟩ := state k mc0 m at0 mAt e eMem
                 exact ⟨row, rowMem, by rw [sL]; exact rowOf⟩)
            | obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared)

/-! ### Every function's entry label names a function (FunT switch, `MAKE-FUN-LINK`)

`module_functions` writes, for every `func_info` its scan finds, a row number other than `NONE` at
the label number read from the instruction after it, and later writes only put other row numbers
there. So after a successful preparation every `func_info`'s entry label names some function. -/

/-- The label number read after the `func_info` at `i` names a function in `labels`. -/
def EntryNamed (m : beam.BeamModule) (labels : List U32) (i : Nat) : Prop :=
  ∀ (ins1 : beam.BeamInstr) (a0 : beam.BeamArg) (lab : U32),
    m.code.val[i + 1]? = some ins1 → ins1.args.val[0]? = some a0 → ssa.program.label_num a0 = ok lab →
    ∃ id, labels[lab.val]? = some id ∧ id ≠ ssa.program.NONE

theorem EntryNamed.set {m : beam.BeamModule} {labels : List U32} {i e : Nat} {v : U32}
    (held : EntryNamed m labels i) (named : v ≠ ssa.program.NONE) : EntryNamed m (labels.set e v) i := by
  intro ins1 a0 lab next arg read
  obtain ⟨id, found, ne⟩ := held ins1 a0 lab next arg read
  by_cases here : e = lab.val
  · subst here
    refine ⟨v, ?_, named⟩
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1]
  · exact ⟨id, by rw [List.getElem?_set_ne here]; exact found, ne⟩

/-- Registering the function of the `func_info` at `header` names it from its entry label, and keeps
every entry already named. -/
theorem register_named {m : beam.BeamModule} {mi start header stop : Usize}
    {modAtom : U32} {atoms labels updatedLabels : Slice U32}
    {tables updated : ssa.program.Tables}
    (run : ssa.program.register_function mi m modAtom atoms labels
      tables (start, header, stop) = ok (.Ok (), updatedLabels, updated)) :
    EntryNamed m updatedLabels.val header.val ∧
      ∀ i, EntryNamed m labels.val i → EntryNamed m updatedLabels.val i := by
  unfold ssa.program.register_function at run
  simp only [lift, bind_ok] at run
  obtain ⟨operands, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases operands with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok pair =>
    obtain ⟨_, _⟩ := pair
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨checked, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases checked with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ =>
      simp only [bind_ok] at run
      obtain ⟨counted, countRun, run⟩ := (bind_eq_ok _ _ _).mp run
      cases counted
      case Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      have small := LiftProgram.check_function_count_ok countRun
      simp only [bind_ok] at run
      obtain ⟨i1, hi1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨bi, hbi, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨ba, hba, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨entry, hentry, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, back⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨packed, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases packed with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        simp at run
        obtain ⟨rfl, rfl⟩ := run
        unfold Slice.index_mut_usize at opened
        obtain ⟨old, hold, opened⟩ := (bind_eq_ok _ _ _).mp opened
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective opened)
        obtain ⟨inBounds, _⟩ := sidx_ok _ _ _ hold
        have i1v := add1_ok _ _ hi1
        obtain ⟨biIn, biEq⟩ := vidx_ok _ _ _ hbi
        obtain ⟨baIn, baEq⟩ := vidx_ok _ _ _ hba
        have nextAt : m.code.val[header.val + 1]? = some bi := by
          rw [← i1v, biEq]; exact List.getElem?_eq_getElem biIn
        have argAt : bi.args.val[0]? = some ba := by
          rw [baEq]; exact List.getElem?_eq_getElem baIn
        have fresh : (UScalar.cast .U32 (alloc.vec.Vec.len tables.funcs) : U32) ≠ ssa.program.NONE := by
          intro same
          have value := congrArg UScalar.val same
          have noneVal : ssa.program.NONE.val = 2 ^ 32 - 1 := by
            unfold ssa.program.NONE core.num.U32.MAX; rfl
          have small' : tables.funcs.val.length < 2 ^ 32 - 1 := by simpa using small
          rw [noneVal] at value
          simp [UScalar.cast_val_eq] at value
          omega
        rw [Slice.set_val_eq]
        refine ⟨fun ins1 a0 lab next arg read => ?_, fun i held => held.set fresh⟩
        rw [nextAt] at next
        obtain rfl := Option.some.inj next
        rw [argAt] at arg
        obtain rfl := Option.some.inj arg
        obtain rfl := Result.ok_injective (hentry.symm.trans read)
        have castv : (UScalar.cast .Usize entry : Usize).val = entry.val := BeamcProofs.Ssa.cast_usize entry
        refine ⟨_, ?_, fresh⟩
        rw [← castv, List.getElem?_set_self inBounds]

/-- A module's function scan names every `func_info`'s entry label in the label table it returns. -/
theorem module_functions_named {mi : Usize} {m : beam.BeamModule} {modAtom : U32}
    {atoms : Slice U32} {tab : ssa.program.Tables} :
    Post (ssa.program.module_functions mi m modAtom atoms tab) (fun out =>
      match out.1 with
      | .Ok labels => ∀ i, LiftScan.opcodeAt m.code i = some beam.opcodes.OP_FUNC_INFO →
          EntryNamed m labels.val i
      | .Err _ => True) := by
  intro out run
  unfold ssa.program.module_functions at run
  simp only [lift, bind_ok] at run
  obtain ⟨initial, resized, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨scanned, scanRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases scanned with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨failed, residual, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    cases failed with
    | Ok _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at residual
    | Err _ => trivial
  | Ok ranges =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    have markers := (LiftScan.scan_functions_sound scanRun).1
    refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec U32 × Usize) =>
        ∀ p < state.2.2.val, ∀ row, ranges.val[p]? = some row → EntryNamed m state.2.1.val row.2.val)
      (property := fun out =>
        match out.1 with
        | .Ok labels => ∀ i, LiftScan.opcodeAt m.code i = some beam.opcodes.OP_FUNC_INFO →
            EntryNamed m labels.val i
        | .Err _ => True)
      (fun p small => by simp at small) ?_ out run
    rintro ⟨current, labels, f⟩ held step stepped
    change ∀ p < f.val, ∀ row, ranges.val[p]? = some row → EntryNamed m labels.val row.2.val at held
    dsimp only at stepped
    unfold ssa.program.module_functions_loop.body at stepped
    dsimp only at stepped
    split at stepped
    · rename_i ended
      obtain rfl := Result.ok_injective stepped
      intro i marker
      have size : f.val = ranges.val.length := by
        have := congrArg UScalar.val ended
        simpa using this
      have inside : i < m.code.val.length := by
        simp only [LiftScan.opcodeAt] at marker
        exact (List.getElem?_eq_some_iff.mp (Option.map_eq_some_iff.mp marker).choose_spec.1).1
      have mem : i ∈ LiftScan.functionMarkers m.code m.code.val.length := by
        simp [LiftScan.functionMarkers, inside, marker]
      rw [← markers] at mem
      obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp mem
      obtain ⟨p, pIn, rfl⟩ := List.getElem_of_mem rowMem
      exact held p (by omega) _ (List.getElem?_eq_getElem pIn)
    · obtain ⟨⟨start, header⟩, hrow, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨rowIn, rowEq⟩ := vidx_ok _ _ _ hrow
      obtain ⟨f1, hf1, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      have f1v := add1_ok _ _ hf1
      obtain ⟨stop, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      simp only [lift, bind_ok] at stepped
      obtain ⟨⟨result, written, updated⟩, registered, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      cases result with
      | Ok _ =>
        obtain rfl := Result.ok_injective stepped
        obtain ⟨here, kept⟩ := register_named registered
        intro p small row found
        change p < f1.val at small
        by_cases old : p < f.val
        · exact kept _ (held p old row found)
        · have same : p = f.val := by omega
          subst same
          rw [List.getElem?_eq_getElem rowIn, ← rowEq] at found
          obtain rfl := Option.some.inj found
          exact here
      | Err _ =>
        obtain rfl := Result.ok_injective stepped
        trivial

/-- A built module context names every `func_info`'s entry label of its module. -/
theorem build_module_named {mi : Usize} {m : beam.BeamModule} {atoms : ssa.atoms.AtomTable}
    {base : Usize} {decoded : Slice beam.etf.EtfTerm} {tab after : ssa.program.Tables} {mc : ssa.program.ModCtx}
    (run : ssa.program.build_module mi m atoms base decoded tab = ok (.Ok mc, after)) :
    ∀ i, LiftScan.opcodeAt m.code i = some beam.opcodes.OP_FUNC_INFO → EntryNamed m mc.label_func.val i := by
  unfold ssa.program.build_module at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨literals, pool⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases literals with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
    simp only [uncurry_apply_pair] at run
    rw [branch_ok, bind_ok] at run
    obtain ⟨⟨functions, tables⟩, built, run⟩ := (bind_eq_ok _ _ _).mp run
    have named := module_functions_named _ built
    cases functions with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok labels =>
      simp only [uncurry_apply_pair] at run
      rw [branch_ok, bind_ok] at run
      obtain ⟨⟨exported, rows⟩, exRun, run⟩ := (bind_eq_ok _ _ _).mp run
      cases exported with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [uncurry_apply_pair] at run
        rw [branch_ok, bind_ok] at run
        obtain ⟨made, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        obtain rfl := core.result.Result.Ok.inj made
        exact named

/-- The module loop: every built context names every `func_info`'s entry label of its module. -/
theorem module_tables_named {prog : beam.BeamProgram} {atoms : ssa.atoms.AtomTable}
    {base : Slice U32} {decoded : Slice (alloc.vec.Vec beam.etf.EtfTerm)} {tab : ssa.program.Tables} :
    Post (ssa.program.build_module_tables prog atoms base decoded tab) (fun out =>
      match out.1 with
      | .Ok (mods, _) => ∀ (k : Nat) (mc : ssa.program.ModCtx) (m : beam.BeamModule),
          mods.val[k]? = some mc → prog.modules.val[k]? = some m →
          ∀ i, LiftScan.opcodeAt m.code i = some beam.opcodes.OP_FUNC_INFO → EntryNamed m mc.label_func.val i
      | .Err _ => True) := by
  intro out run
  unfold ssa.program.build_module_tables at run
  refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec ssa.program.ModCtx ×
        alloc.vec.Vec (U64 × U32) × Usize) =>
      state.2.1.val.length = state.2.2.2.val ∧
        ∀ (k : Nat) (mc : ssa.program.ModCtx) (m : beam.BeamModule),
          state.2.1.val[k]? = some mc → prog.modules.val[k]? = some m →
          ∀ i, LiftScan.opcodeAt m.code i = some beam.opcodes.OP_FUNC_INFO → EntryNamed m mc.label_func.val i)
    (property := fun out =>
      match out.1 with
      | .Ok (mods, _) => ∀ (k : Nat) (mc : ssa.program.ModCtx) (m : beam.BeamModule),
          mods.val[k]? = some mc → prog.modules.val[k]? = some m →
          ∀ i, LiftScan.opcodeAt m.code i = some beam.opcodes.OP_FUNC_INFO → EntryNamed m mc.label_func.val i
      | .Err _ => True)
    ?_ ?_ out run
  · refine ⟨rfl, fun _ _ _ found =>  ?_⟩
    simp [alloc.vec.Vec.with_capacity] at found
  rintro ⟨current, mods, keys, mi⟩ ⟨size, held⟩ step stepped
  change mods.val.length = mi.val at size
  change ∀ (k : Nat) (mc : ssa.program.ModCtx) (m : beam.BeamModule),
      mods.val[k]? = some mc → prog.modules.val[k]? = some m →
      ∀ i, LiftScan.opcodeAt m.code i = some beam.opcodes.OP_FUNC_INFO → EntryNamed m mc.label_func.val i at held
  dsimp only at stepped
  unfold ssa.program.build_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain rfl := Result.ok_injective stepped
    exact held
  · obtain ⟨bm, hbm, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    simp only [lift, bind_ok] at stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨result, updated⟩, built, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    cases result with
    | Err _ =>
      obtain rfl := Result.ok_injective stepped
      trivial
    | Ok mc =>
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨added, pushed, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨next, advanced, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      have own := build_module_named built
      obtain ⟨bmIn, bmEq⟩ := vidx_ok _ _ _ hbm
      have bmAt : prog.modules.val[mi.val]? = some bm := by
        rw [bmEq]; exact List.getElem?_eq_getElem bmIn
      have appended := push_ok _ _ _ pushed
      have counted := add1_ok _ _ advanced
      refine ⟨by simp [appended, size, counted], ?_⟩
      intro k module m found mAt
      change added.val[k]? = some module at found
      rw [appended] at found
      by_cases lt : k < mods.val.length
      · rw [List.getElem?_append_left lt] at found
        exact held k module m found mAt
      · rw [List.getElem?_append_right (by omega)] at found
        obtain ⟨zero, rfl⟩ : k - mods.val.length = 0 ∧ module = mc := by
          rcases h : k - mods.val.length with _ | n
          · rw [h] at found
            exact ⟨rfl, (Option.some.inj found).symm⟩
          · rw [h] at found
            cases found
        have : k = mi.val := by omega
        subst this
        rw [bmAt] at mAt
        obtain rfl := Option.some.inj mAt
        exact own

/-- **Every `func_info`'s entry label names a function** in the final module context of the
production preparation. -/
theorem prepared_entry_named {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan}
    {d : Bool} (prepared : ssa.program.lift_prepare_with_on_load prog d = ok (.Ok plan)) :
    ∀ (k : Nat) (mc : ssa.program.ModCtx) (m : beam.BeamModule), plan.ctx.mods.val[k]? = some mc →
      prog.modules.val[k]? = some m →
      ∀ i, LiftScan.opcodeAt m.code i = some beam.opcodes.OP_FUNC_INFO → EntryNamed m mc.label_func.val i := by
  unfold ssa.program.lift_prepare_with_on_load at prepared
  simp only [lift, bind_ok] at prepared
  obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨_, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨collected, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  cases collected with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
  | Ok result =>
    obtain ⟨bases, decoded⟩ := result
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (bases, decoded))) _ = _ at prepared
    rw [bind_ok] at prepared
    obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨_, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨built, tab⟩, tables, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    have state := module_tables_named _ tables
    cases built with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
    | Ok result =>
      obtain ⟨mods, modKeys⟩ := result
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (mods, modKeys))) _ = _ at prepared
      rw [bind_ok] at prepared
      obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      obtain ⟨unique, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      cases unique with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
      | Ok checked =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue checked)) _ = _ at prepared
        rw [bind_ok] at prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨inOrder, cloned, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        rw [clone_keys] at cloned
        obtain rfl := Result.ok_injective cloned
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        split at prepared
        all_goals
          repeat (first
            | (obtain ⟨⟨resolved, changed, _⟩, resolving, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
               have same := resolve_tables_same _ resolving
               cases resolved with
               | Err _ =>
                 simp [core.result.Result.Insts.CoreOpsTry.branch,
                   core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
               | Ok records =>
                 change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
                 rw [bind_ok] at prepared
                 simp at prepared
                 subst plan
                 obtain ⟨_, sameAt⟩ := same
                 intro k mc m found mAt
                 obtain ⟨mc0, at0, sL, -⟩ := sameAt k mc found
                 rw [sL]
                 exact state k mc0 m at0 mAt)
            | obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared)

end BeamcProofs.Top.PrepareExports

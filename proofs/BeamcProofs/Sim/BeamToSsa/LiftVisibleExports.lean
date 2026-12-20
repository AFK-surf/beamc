import BeamcProofs.Opt.Extracted.ProgramTables
import BeamcCore.Lift.Funs
import BeamcProofs.Sim.BeamToSsa.LiftExportShadowed
import BeamcProofs.Opt.Extracted.CoreToFullSsaExt
import BeamcProofs.Top.F0.External

/-!
# The program's exports leave out the names calls resolve BIF first (`visible_exports`)

`ssa::program::program_tables` installs `visible_exports(names, export_rows(..))`: the export rows
of the modules, without a row whose module and function name `ssa::bifs::export_shadowed` accepts:
a name the compiler's BIF-first predicate `ssa::bifs::resolves_to_bif` accepts, an OTP BIF
(`is_otp_bif`) or a direct-BIF override of an OTP library wrapper (`is_direct_fast_bif`,
`maps:get/3`, ...), or one of the closed-world overrides beamrt never resolves to the export
(`abi_names::is_override_shadowed`: `erlang:garbage_collect/1,2`, `erlang:hibernate/0`, `prim_tty:isatty/1`). OTP's
loader replaces a module's stub for an OTP BIF name (`erlang:get_module_info/1,2`, ...) with the
BIF, and calls resolve every such name BIF first (`resolve_import` in the lifter, `lookup_target_miss`
in beamrt through `bif_first`), so the stub is never a call target.

* `visible_exports_filter`: the result is the input rows filtered by `¬ Shadowed`.
* `not_exported_of_shadowed`: a shadowed name is no export of the program (`exportId = none`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftVisibleExports

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok add1_ok push_ok sidx_ok)
open BeamcProofs.Opt.Extracted (loop_partial)

abbrev Row := U32 × U32 × U32 × ssa.FuncId

/-- A row whose module and function names (`names`) the lifter shadows (`export_shadowed`: a
BIF-first name, `resolves_to_bif`, or one of the closed-world overrides beamrt never resolves
to the export, `is_override_shadowed`). -/
def ShadowedAt (mode : Std.U64) (names : Slice String) (r : Row) : Prop :=
  ∃ sm sf dm df, names.val[r.1.val]? = some sm ∧ names.val[r.2.1.val]? = some sf ∧
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm ∧
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df ∧
    BeamcCore.Lift.ssa.bifs.export_shadowed_mode mode dm df r.2.2.1 = ok true

/-- `ShadowedAt` in the certified build, the mode the top theorems speak about
(`export_shadowed_mode`'s larger set: also `prim_inet:send/2,3`, `code:ensure_loaded/1`). -/
abbrev Shadowed (names : Slice String) (r : Row) : Prop :=
  ShadowedAt BeamcCore.Lift.build_mode.CERTIFIED_BUILD names r

open Classical in
/-- **`visible_exports` is a filter**: the rows it keeps are exactly the input rows that are not
shadowed, in order. -/
theorem visible_exports_filter {names : Slice String} {rows : Slice Row} {mode : Std.U64}
    {out : alloc.vec.Vec Row}
    (built : BeamcCore.Lift.ssa.program.visible_exports names rows mode = ok out) :
    out.val = rows.val.filter (fun r => decide (¬ ShadowedAt mode names r)) := by
  let inv (state : alloc.vec.Vec Row × Usize) : Prop :=
    state.2.val ≤ rows.val.length ∧
      state.1.val = (rows.val.take state.2.val).filter (fun r => decide (¬ ShadowedAt mode names r))
  unfold BeamcCore.Lift.ssa.program.visible_exports BeamcCore.Lift.ssa.program.visible_exports_loop
    at built
  have start : inv (alloc.vec.Vec.with_capacity _ rows.len, 0#usize) := by
    simp [inv, alloc.vec.Vec.with_capacity]
  refine loop_partial _ inv
    (fun res => res.val = rows.val.filter (fun r => decide (¬ ShadowedAt mode names r))) ?_ _ start out
    built
  rintro ⟨acc, pos⟩ ⟨bound, sofar⟩
  change pos.val ≤ rows.val.length at bound
  change acc.val = (rows.val.take pos.val).filter _ at sofar
  constructor
  · intro final step
    simp only [BeamcCore.Lift.ssa.program.visible_exports_loop.body] at step
    split at step
    · simp [lift, bind_ok, bind_eq_ok] at step
    · rename_i endOfInput
      have equal := Result.ok_injective step
      cases equal
      have doneAt : pos.val = rows.val.length := by
        change ¬pos.val < rows.val.length at endOfInput
        omega
      rw [sofar, doneAt, List.take_length]
  · rintro ⟨next, index⟩ step
    simp only [BeamcCore.Lift.ssa.program.visible_exports_loop.body] at step
    split at step
    · rename_i more
      change pos.val < rows.val.length at more
      obtain ⟨t, tRead, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨tp, tAt⟩ := sidx_ok _ _ _ tRead
      obtain ⟨m, f, a, id⟩ := t
      simp only [lift, bind_ok] at step
      obtain ⟨sm, smRead, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨dm, dmRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨sf, sfRead, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨df, dfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, bRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨acc1, accRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j, bump, result⟩ := (bind_eq_ok _ _ _).mp step
      have equal := Result.ok_injective result
      cases equal
      have incremented := add1_ok _ _ bump
      obtain ⟨mp, mAt⟩ := sidx_ok _ _ _ smRead
      obtain ⟨fp, fAt⟩ := sidx_ok _ _ _ sfRead
      have mIdx : (UScalar.cast .Usize m).val = m.val := U32.cast_Usize_val_eq m
      have fIdx : (UScalar.cast .Usize f).val = f.val := U32.cast_Usize_val_eq f
      have rowAt : rows.val[pos.val]? = some (m, f, a, id) := by
        rw [List.getElem?_eq_getElem tp, ← tAt]
      have shadowIff : ShadowedAt mode names (m, f, a, id) ↔ b = true := by
        constructor
        · rintro ⟨sm', sf', dm', df', hm, hf, hdm, hdf, hb⟩
          have e1 : sm' = sm := by
            rw [List.getElem?_eq_getElem (by rw [← mIdx]; exact mp)] at hm
            simp only [Option.some.injEq] at hm
            rw [← hm, mAt]; simp [mIdx]
          have e2 : sf' = sf := by
            rw [List.getElem?_eq_getElem (by rw [← fIdx]; exact fp)] at hf
            simp only [Option.some.injEq] at hf
            rw [← hf, fAt]; simp [fIdx]
          subst e1 e2
          rw [hdm] at dmRun; cases Result.ok_injective dmRun
          rw [hdf] at dfRun; cases Result.ok_injective dfRun
          rw [hb] at bRun
          exact (Result.ok_injective bRun).symm
        · intro hb
          subst hb
          refine ⟨sm, sf, dm, df, ?_, ?_, dmRun, dfRun, bRun⟩
          · rw [← mIdx, List.getElem?_eq_getElem mp, mAt]
          · rw [← fIdx, List.getElem?_eq_getElem fp, fAt]
      refine ⟨by simp only [incremented]; omega, ?_⟩
      change next.val = (rows.val.take index.val).filter _
      rw [incremented, List.take_succ, rowAt, Option.toList_some, List.filter_append, ← sofar]
      cases b with
      | true =>
        have := Result.ok_injective accRun
        subst this
        have hs : ShadowedAt mode names (m, f, a, id) := shadowIff.mpr rfl
        simp [hs]
      | false =>
        have added := push_ok _ _ _ accRun
        have hs : ¬ ShadowedAt mode names (m, f, a, id) := fun q => by simpa using shadowIff.mp q
        rw [added]
        simp [hs]
    · have impossible := Result.ok_injective step
      cases impossible

/-- **A shadowed name is not exported** by a program whose export table holds no shadowed row:
the semantic linker's lookup (`programLink.exportId`) finds no row for it. -/
theorem exportId_none_of_shadowed {mode : Std.U64} {p : ssa.SsaProgram} {m n a : Nat}
    (noShadow : ∀ r ∈ p.exports.val, ¬ ShadowedAt mode (alloc.vec.Vec.deref p.atom_table) r)
    (shadowed : ∀ r : Row, r.1.val = m → r.2.1.val = n → r.2.2.1.val = a →
      ShadowedAt mode (alloc.vec.Vec.deref p.atom_table) r) :
    (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = none := by
  rw [BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink_exportId]
  rw [List.findSome?_eq_none_iff]
  intro row mem
  obtain ⟨mm, ff, aa, id⟩ := row
  show (if mm.val = m ∧ ff.val = n ∧ aa.val = a then some id else none) = none
  split
  · rename_i req
    exact absurd (shadowed _ req.1 req.2.1 req.2.2) (noShadow _ mem)
  · rfl

/-- A name the program does not export takes the imports' entry in `programExt`. -/
theorem programExt_exports_of_none
    {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {p : ssa.SsaProgram} {e : BeamcProofs.Spec.FullMachine.Exports}
    {c : BeamcProofs.Spec.FullSsa.Program} {m n a : Nat}
    (built : BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt p e funIndex = some c)
    (none : (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = none) :
    c.exports m n a = e m n a := by
  -- The export lookup does not read the FunT table (`programLink_exportId_table`).
  have noneT : (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink p funIndex).exportId m n a =
      Option.none := none
  unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt at built
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at built
  obtain ⟨code, -, built⟩ := built
  cases built
  simp [noneT]

/-- `erlang:apply/2,3` (by the program's atom names): BIF-first names the runtime does not take
from its BIF registry; its resolver unwraps them before the registry and the exports
(`beamrt` `exports.rs` `resolve_call`, `is_apply`), and the reference semantics applies them
through `RowSem.applyMfa` rather than as a builtin. -/
def ApplyName (names : Slice String) (r : Row) : Prop :=
  names.val[r.1.val]? = some "erlang" ∧ names.val[r.2.1.val]? = some "apply" ∧
    (r.2.2.1.val = 2 ∨ r.2.2.1.val = 3)

/-- **The dependency on the BIF table, as a named fact.** The runtime registers as a builtin every
name the lifter shadows (`export_shadowed`, over the program's atom names): the union of the OTP
BIFs (`is_otp_bif`, table `BIFS`), the direct-BIF overrides of OTP library wrappers
(`is_direct_fast_bif`, table `DIRECT_FAST_BIFS`) and the `OVERRIDE_SHADOWED` overrides, what
beamrt's `bif::lookup` resolves BIF first, except `erlang:apply/2,3` (`ApplyName`), which the
resolver unwraps itself. A runtime assumption (README `R-RT-BIFTABLE`), checked for every row of
both tables, with the same exception, by `crates/beamrt/tests/bif_registry.rs`, and for the
overrides by beamrt's `override_shadowed_never_fall_back`; it follows from `BifFirstExactN`
(`otpBifTableN_of_exact`). -/
def OtpBifTable (link : Frontend.Linkage) (names : Slice String) : Prop :=
  ∀ r : Row, Shadowed names r → ¬ ApplyName names r →
    link.builtin r.1.val r.2.1.val r.2.2.1.val = true

/-- The names at atom indices `m` / `f` of the table `names` (Nat indices, no bound on the table),
with arity `a`, as the `Str`s and `U32` the compiler's predicates read. -/
def NamesAt (names : List String) (m f a : Nat) (dm df : Str) (ua : U32) : Prop :=
  ∃ sm sf, ua.val = a ∧ names[m]? = some sm ∧ names[f]? = some sf ∧
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm ∧
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df

/-- `Shadowed` over Nat indices: `export_shadowed` accepts the names at `m` / `f`, arity `a`. -/
def ShadowedN (names : List String) (m f a : Nat) : Prop :=
  ∃ dm df ua, NamesAt names m f a dm df ua ∧
    BeamcCore.Lift.ssa.bifs.export_shadowed_mode BeamcCore.Lift.build_mode.CERTIFIED_BUILD dm df ua = ok true

/-- `ApplyName` over Nat indices (`erlang:apply/2,3`). -/
def ApplyNameN (names : List String) (m f a : Nat) : Prop :=
  names[m]? = some "erlang" ∧ names[f]? = some "apply" ∧ (a = 2 ∨ a = 3)

/-- **`OtpBifTable` over Nat indices** (the same runtime assumption, `R-RT-BIFTABLE`): no bound on
the atom table is needed to state or use it. -/
def OtpBifTableN (link : Frontend.Linkage) (names : List String) : Prop :=
  ∀ m f a : Nat, ShadowedN names m f a → ¬ ApplyNameN names m f a → link.builtin m f a = true

/-- The Row form follows from the Nat form. -/
theorem otpBifTable_of_n {link : Frontend.Linkage} {names : Slice String}
    (table : OtpBifTableN link names.val) : OtpBifTable link names := by
  rintro r ⟨sm, sf, dm, df, hm, hf, hdm, hdf, hb⟩ notApply
  exact table _ _ _ ⟨dm, df, r.2.2.1, ⟨sm, sf, rfl, hm, hf, hdm, hdf⟩, hb⟩ notApply

/-- beamrt's BIF-first names (`ssa::bifs::bif_first`, `bif::lookup`'s resolver since #1415): the
compiler's `resolves_to_bif` or a closed-world override (`abi_names::is_closed_world_override`). -/
def BifFirstN (names : List String) (m f a : Nat) : Prop :=
  ∃ dm df ua, NamesAt names m f a dm df ua ∧
    (BeamcCore.Lift.ssa.bifs.resolves_to_bif dm df ua = ok true ∨
      BeamcCore.Lift.abi_names.is_closed_world_override dm df ua = ok true)

/-- The OTP boot's export-first names (`abi_names::BOOT_EXPORT_FIRST`, by the extracted
`is_boot_export_first`): `init:get_argument/1`, `init:get_arguments/0`,
`init:get_plain_arguments/0`, `code:get_mode/0`. -/
def BootFirstN (names : List String) (m f a : Nat) : Prop :=
  ∃ dm df ua, NamesAt names m f a dm df ua ∧
    BeamcCore.Lift.abi_names.is_boot_export_first dm df ua = ok true

/-- **`R-RT-BIFTABLE`, both ways** (beamrt `2139d82f`): the linkage resolves `m:f/a` to a builtin
exactly when its names are BIF first, not `erlang:apply/2,3` and not an OTP boot export-first name
(`BootFirstN`). The last clause is the certified image's OTP boot (`META-LOAD` / `ASSUMED_DRIVER`
`otp_boot::mark_otp_boot_empty`): while its `on_load` gate is enabled beamrt's `resolve_call` runs
the program's export of such a name before the BIF index (`boot_export_first`). A program that does
not export one reaches the builtin there, which the certified gate stops (`R-RT-BIF-GATE`: none of
them is admitted); the linkage reads it as no builtin (TCB `R-RT-BIFTABLE`). Over the link's own
atom table (`names := link.names`) it reads only the linkage: the same for every program. -/
def BifFirstExactN (link : Frontend.Linkage) (names : List String) : Prop :=
  ∀ m f a : Nat, link.builtin m f a = true ↔
    BifFirstN names m f a ∧ ¬ ApplyNameN names m f a ∧ ¬ BootFirstN names m f a

/-- A shadowed name is no OTP boot export-first name (`export_shadowed_false_of_boot`). -/
theorem not_bootFirstN_of_shadowedN {names : List String} {m f a : Nat}
    (h : ShadowedN names m f a) : ¬ BootFirstN names m f a := by
  rintro ⟨dm', df', ua', ⟨sm', sf', ua'Eq, smAt', sfAt', dmRun', dfRun'⟩, boot⟩
  obtain ⟨dm, df, ua, ⟨sm, sf, uaEq, smAt, sfAt, dmRun, dfRun⟩, hb⟩ := h
  rw [smAt, Option.some.injEq] at smAt'
  rw [sfAt, Option.some.injEq] at sfAt'
  subst smAt' sfAt'
  rw [dmRun, ok.injEq] at dmRun'
  rw [dfRun, ok.injEq] at dfRun'
  subst dmRun' dfRun'
  have : ua' = ua := UScalar.eq_of_val_eq (by rw [ua'Eq, uaEq])
  subst this
  rw [LiftExportShadowed.export_shadowed_mode_false_of_boot boot] at hb
  cases Result.ok_injective hb

/-- The exact table gives the one-way table. -/
theorem otpBifTableN_of_exact {link : Frontend.Linkage} {names : List String}
    (hx : BifFirstExactN link names) : OtpBifTableN link names := by
  rintro m f a ⟨dm, df, ua, at_, hb⟩ notApply
  exact (hx m f a).2 ⟨⟨dm, df, ua, at_, LiftExportShadowed.bifFirst_of_export_shadowed_mode hb⟩, notApply,
    not_bootFirstN_of_shadowedN ⟨dm, df, ua, at_, hb⟩⟩

/-- **A shadowed name resolves to the builtin** in the full-form translation linked against the
runtime's builtins (`linkExternal`), given that the program exports no shadowed row (the lifter's
`visible_exports`) and the BIF table fact; `erlang:apply/2,3` excepted (`notApply`). -/
theorem programExt_exports_builtin_of_shadowed {p : ssa.SsaProgram}
    {link : Frontend.Linkage} {c : BeamcProofs.Spec.FullSsa.Program} {r : Row}
    (built : BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt (funIndex := none) p (Top.linkExternal link) = some c)
    (noShadow : ∀ q ∈ p.exports.val, ¬ Shadowed (alloc.vec.Vec.deref p.atom_table) q)
    (table : OtpBifTable link (alloc.vec.Vec.deref p.atom_table))
    (shadowed : ∀ q : Row, q.1.val = r.1.val → q.2.1.val = r.2.1.val → q.2.2.1.val = r.2.2.1.val →
      Shadowed (alloc.vec.Vec.deref p.atom_table) q)
    (notApply : ¬ ApplyName (alloc.vec.Vec.deref p.atom_table) r) :
    c.exports r.1.val r.2.1.val r.2.2.1.val = .builtin := by
  rw [programExt_exports_of_none built (exportId_none_of_shadowed noShadow shadowed)]
  exact Top.linkExternal_builtin (table r (shadowed r rfl rfl rfl) notApply)

/-- **`ProgramTables.programLink_export_source` through `visible_exports`.** An export the linked
resolver selects in a program whose table is the visible part of the production rows comes from a
production input row for the requested module, function and arity. -/
theorem programLink_export_source_visible {p : ssa.SsaProgram} {funcs : Slice ssa.program.FuncInfo}
    {mods : Slice ssa.program.ModCtx} {input : Slice (U64 × U32)} {names : Slice String}
    {rows : alloc.vec.Vec Row} {m n a : Nat} {id : ssa.FuncId}
    (built : ssa.program.export_rows funcs mods input = ok rows)
    {mode : Std.U64}
    (visible : BeamcCore.Lift.ssa.program.visible_exports names (alloc.vec.Vec.deref rows) mode = ok p.exports)
    (selected : (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = some id) :
    ∃ (i : Nat) (key : U64) (f : ssa.program.FuncInfo) (mc : ssa.program.ModCtx),
      input.val[i]? = some (key, id) ∧ funcs.val[id.val]? = some f ∧
      mods.val[f.module.val]? = some mc ∧ mc.mod_atom.val = m ∧ f.fun_atom.val = n ∧
      (UScalar.cast .U32 (key &&& 255#u64)).val = a := by
  obtain ⟨len, ordered⟩ := BeamcProofs.Opt.Extracted.ProgramTables.export_rows_in_order built
  rw [BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink_exportId] at selected
  obtain ⟨⟨moduleAtom, functionAtom, arity, fid⟩, member, selectedRow⟩ :=
    List.exists_of_findSome?_eq_some selected
  rw [visible_exports_filter visible] at member
  have inRows : (moduleAtom, functionAtom, arity, fid) ∈ rows.val := by
    simpa only [BeamcProofs.Ssa.deref_val] using (List.mem_filter.mp member).1
  change (if moduleAtom.val = m ∧ functionAtom.val = n ∧ arity.val = a
    then some fid else none) = some id at selectedRow
  split at selectedRow
  · rename_i requested
    have equal := Option.some.inj selectedRow
    subst fid
    obtain ⟨i, inside, atRow⟩ := List.getElem_of_mem inRows
    have original : i < input.val.length := len ▸ inside
    obtain ⟨key, fid, f, mc, source, fAt, mAt, row⟩ := ordered i original
    rw [List.getElem?_eq_getElem inside, atRow] at row
    cases Option.some.inj row
    exact ⟨i, key, f, mc, source, fAt, mAt, requested⟩
  · simp at selectedRow

end BeamcProofs.Sim.BeamToSsa.LiftVisibleExports

import BeamcProofs.Sim.F0.CertBridgeAssemble
import BeamcProofs.Sim.SsaToMach.LowerRtProgram
import BeamcProofs.Top.General
import BeamcProofs.Top.ProgCheckedStrict

/-!
# `noApplyBif` from the certified check (P1; `SwitchPending.noApplyBif`, #1604)

`Narrow.SwitchPending.noApplyBif` (no block of the lifted program ends in a builtin tail call of
`erlang:apply/2,3`) is no longer a consequence of the narrow build (`APPLY-SWITCH`). It is one of
the certified check: the strict linear checker accepts a `TailCallBif m f args` only through
`tail_mfa_row`, whose first test is `f0_builtin(atoms[m], atoms[f], |args|)` (`isF0Builtin`,
`mach_verify/cert.rs`), and `erlang:apply/2,3` is not an F0 builtin (`f0Builtins`, by `decide`).

The chain, each link an existing fact of the certified pipeline:
* the certified build does not optimize (`OptimizeStep`): the lowered program's input is the core;
* certified lowering only moves reduction and heap checks (`insert_cycle_reductions_layout`,
  `rebuild_heap_checks_layout`): the lowered function `i` has the core function `i`'s blocks, terms
  unchanged, and the same atom table (`lower_program_atoms`);
* the strict checker accepted every Mach function `i` against lowered function `i`
  (`check_program_strict_ok`, `check_func_cert_ok`): `checkFunc` of that function holds;
* `checkFunc` checks every block's terminator row (`checkFunc_tailBif`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CertifiedNoApplyBif

open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec
open BeamcProofs.Sim.F0.CertCheck
open BeamcProofs.Sim.F0.CertBridge
open BeamcProofs.Top.General

/-- **A checked function's builtin tail calls are F0 builtins** (the Lean mirror: `checkFunc` checks
the terminator row of every block, and the row of a `TailCallBif` starts with `isF0Builtin`). -/
theorem checkFunc_tailBif {fx : Fx} {atoms : List String} {fns : List ssa.SsaFunction}
    (h : checkFunc fx atoms fns = true) {b : Nat} {blk : ssa.SsaBlock}
    (hb : fx.f.blocks.val[b]? = some blk) {m f : U32} {args : alloc.vec.Vec ssa.ValId}
    (ht : blk.term = .TailCallBif m f args) :
    isF0Builtin atoms m.val f.val args.val.length = true := by
  have hall : (List.range fx.f.blocks.val.length).all (checkBlock fx atoms fns) = true := by
    simp only [checkFunc, Bool.and_eq_true] at h
    exact h.1.2
  have hlt : b < fx.f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
  have hblk : checkBlock fx atoms fns b = true :=
    List.all_eq_true.mp hall b (List.mem_range.mpr hlt)
  unfold checkBlock at hblk
  rw [hb] at hblk
  have hrow := List.all_eq_true.mp hblk blk.instrs.val.length
    (List.mem_range.mpr (Nat.lt_succ_self _))
  unfold checkRow at hrow
  rw [hb] at hrow
  split at hrow
  · rename_i blk' _ hs _
    have e : blk = blk' := Option.some.inj hs
    subst e
    simp only [Bool.and_eq_true] at hrow
    have hnone : blk.instrs.val[blk.instrs.val.length]? = none := List.getElem?_eq_none (le_refl _)
    obtain ⟨-, hrow⟩ := hrow
    rw [hnone] at hrow
    simp only [Bool.and_eq_true] at hrow
    obtain ⟨-, hrow⟩ := hrow
    rw [ht] at hrow
    simp only [tailMfaRow, Bool.and_eq_true] at hrow
    exact hrow.1
  · simp at hrow

/-- `erlang:apply/2,3` is not an F0 builtin. -/
theorem isF0Builtin_apply {atoms : List String} {m f n : Nat}
    (hm : atoms[m]? = some "erlang") (hf : atoms[f]? = some "apply") (hn : n = 2 ∨ n = 3) :
    isF0Builtin atoms m f n = false := by
  unfold isF0Builtin
  rw [hm, hf]
  rcases hn with rfl | rfl <;> decide

/-- The lowered function at row `i` of a certified build ends each block `j` as the core function `i`
does: certified lowering only moves reduction and heap checks. -/
theorem lowered_term {f : ssa.SsaFunction} {all : U32} {lf : lower_rt.LowFunction}
    (run : lower_rt.lower_function_with_atom_mode f all certifiedMode = ok (.Ok lf))
    {j : Nat} {b : ssa.SsaBlock} (hb : f.blocks.val[j]? = some b) :
    ∃ b', lf.ssa.blocks.val[j]? = some b' ∧ b'.term = b.term := by
  obtain ⟨-, withReds, inserted, rebuilt, -⟩ :=
    Sim.SsaToMach.LowerRtProgram.lower_function_certified certifiedMode_lowerRt run
  have reds := (Sim.SsaToMach.LowerRtPlacement.insert_cycle_reductions_layout inserted).2
  have heap := (Sim.SsaToMach.LowerRtPlacement.rebuild_heap_checks_layout rebuilt).2
  have h1 := congrArg (fun l => l[j]?) reds
  have h2 := congrArg (fun l => l[j]?) heap
  simp only [List.getElem?_map, hb, Option.map_some] at h1
  cases hw : withReds.blocks.val[j]? with
  | none => rw [hw] at h1; cases h1
  | some wb =>
    rw [hw, Option.map_some, Option.some.injEq] at h1
    simp only [List.getElem?_map, hw, Option.map_some] at h2
    cases hl : lf.ssa.blocks.val[j]? with
    | none => rw [hl] at h2; cases h2
    | some lb =>
      rw [hl, Option.map_some, Option.some.injEq] at h2
      refine ⟨lb, rfl, ?_⟩
      have e2 := congrArg (fun t => t.2.2.1) h2
      have e1 := congrArg (fun t => t.2.2.1) h1
      simp only [Sim.SsaToMach.LowerRtPlacement.blockWithoutChecks] at e1 e2
      rw [e2, e1]

/-- **The certified build's builtin tail calls are F0 builtins**: every `TailCallBif m f args` of
the lifted program of a certified run names an F0 builtin through its atom table. -/
theorem certified_tailBif_f0 {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {st : Stages} {img : Image}
    (run : CertifiedRun prod raw target witness st img) :
    ∀ f ∈ st.core.functions.val, ∀ b ∈ f.blocks.val, ∀ m fn args, b.term = .TailCallBif m fn args →
      isF0Builtin st.core.atom_table.val m.val fn.val args.val.length = true := by
  intro f fMem b bMem m fn args ht
  obtain ⟨_, _, _, spec, -, -⟩ := run
  have opt := spec.optimized
  simp only [OptimizeStep, certified_certifiedMode, ↓reduceIte] at opt
  have atoms : st.low.atom_table = st.core.atom_table := by
    rw [lower_program_atoms spec.lowered, opt.2]
  obtain ⟨_, -, hlen, each⟩ := Sim.SsaToMach.LowerRtProgram.lower_program_functions spec.lowered
  obtain ⟨i, hfi⟩ := List.mem_iff_getElem?.mp fMem
  obtain ⟨j, hbj⟩ := List.mem_iff_getElem?.mp bMem
  have hfo' : st.optimized.functions.val[i]? = some f := by rw [opt.2]; exact hfi
  obtain ⟨hio, hfo⟩ := List.getElem?_eq_some_iff.mp hfo'
  have hil : i < st.low.functions.val.length := by rw [hlen]; exact hio
  have lowered := each i hil hio
  rw [hfo] at lowered
  obtain ⟨b', hb', hterm⟩ := lowered_term lowered hbj
  obtain ⟨mc, -, strict⟩ := spec.strictChecked certified_certifiedMode
  obtain ⟨-, hml, -, acc⟩ := check_program_strict_ok strict
  have him : i < st.mach.functions.val.length := by rw [hml]; exact hil
  obtain ⟨iu, hiu⟩ := usize_of_lt him
  subst hiu
  obtain ⟨_, c, -, hc⟩ := acc iu him
  obtain ⟨lf, x, hlf, hxf, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcheck⟩ := check_func_cert_ok hc
  have hlf' : lf = st.low.functions.val[iu.val] := by
    rw [List.getElem?_eq_getElem hil] at hlf; exact (Option.some.inj hlf).symm
  subst hlf'
  have hb'' : (absFx x (archOfTarget target)).f.blocks.val[j]? = some b' := by
    rw [absFx_f, hxf]; exact hb'
  have r := checkFunc_tailBif hcheck hb'' (by rw [hterm, ht])
  rwa [atoms] at r

/-- **`SwitchPending.noApplyBif` for every certified run**: no block of the lifted program ends in a
builtin tail call of `erlang:apply/2,3`. -/
theorem noApplyBif_of_certified {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {st : Stages} {img : Image}
    (run : CertifiedRun prod raw target witness st img) :
    ∀ f ∈ st.core.functions.val, ∀ b ∈ f.blocks.val, Narrow.NoApplyBif st.core b := by
  intro f fMem b bMem m fn args ht ⟨hm, hf, hn⟩
  have t := certified_tailBif_f0 run f fMem b bMem m fn args ht
  rw [BeamcProofs.Ssa.deref_val] at hm hf
  rw [isF0Builtin_apply hm hf hn] at t
  cases t

end BeamcProofs.Top.CertifiedNoApplyBif

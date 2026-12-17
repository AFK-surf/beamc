import BeamcProofs.Top.MachSimNarrow
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Lowering
import BeamcProofs.Opt.Extracted.SinkPrograms

/-!
# ENTRY-LINK: an export's lowered entry is the certified function's base (G4-try)

The general version of `Top/F0/BootEntry.lean`'s `f0_entry_cert`, for any certified build:
a call whose lowered entry is `point` and whose export the selected program resolves to function
`g` (`machFuncOfExport`, K2) starts `g`'s certificate (`certOf`, P1 #1404) at its base, with as
many arguments as `g` has entry parameters.

* `select_exports` / `lower_exports`: selection and `lower_rt` copy the export table
  (`exports := prog.exports.clone()`), so the selected program's exports are the lowered
  program's (`lowOf st`'s are the optimizer output's).
* `programExt_export_callee`: an export the program resolves to `.function pc` names a function of
  the program placed at `pc` in its module, the one `callee` resolves its id to.
* `exportId_of_find`: the selected program's export lookup (`find?`) and `programLink`'s
  (`findSome?`) take the same first row of the same table.
* `entryLink_of`: the statement (V2's `entryLink`, `Sim/F0/NarrowAhead.lean` `guardAhead_of_call`).

Named premises, each with its source:
* `selId` — a selected function has its lowered function's id: the strict check
  (`mach_verify/linear/mod.rs:254`, `mf.id != f.id`), next to `selHeader`'s `mod_atom` half (the
  Bridge, P2);
* `exportArity` — an export's arity is its function's entry-block parameter count: E1's
  fail-closed check (code 68, `exportArity_of_strict`), verbatim.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.General

open Result ControlFlow
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.MachRel
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programLink programExt programLink_exportId)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Top

/-- Cloning an export table returns it. -/
theorem clone_exports (v : alloc.vec.Vec (U32 × U32 × U32 × ssa.FuncId)) :
    alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32 × U32 × ssa.FuncId)) v = ok v := by
  obtain ⟨s, copied, same⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := (BuiltinClone (U32 × U32 × U32 × ssa.FuncId)).clone)
      (fun _ _ => rfl))
  subst s
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone (BuiltinClone (U32 × U32 × U32 × ssa.FuncId)).clone v.slice) _ = _
  rw [copied, bind_ok]

/-- **Selection copies the export table.** -/
theorem select_exports {p : lower_rt.LowProgram} {t : Target}
    {ws : Slice witness.FuncRegAllocWitness} {extra : Slice ssa.FuncId} {flag : Bool}
    {output : mach.PhysMachProgram}
    (run : mach.select_and_validate_mode p t ws extra flag = ok (.Ok output)) :
    output.exports = p.exports := by
  unfold mach.select_and_validate_mode at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨functions, failure⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases failure with
  | some err => cases Result.ok_injective run
  | none =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨v1, h1, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [clone_exports] at h1
    cases Result.ok_injective h1
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    rfl

/-- **`lower_rt` copies the export table.** -/
theorem lower_exports {prog : ssa.SsaProgram} {target : Target} {mode : U64}
    {low : lower_rt.LowProgram} (run : lower_rt.lower_program_mode prog target mode = ok (.Ok low)) :
    low.exports = prog.exports := by
  unfold lower_rt.lower_program_mode lower_rt.lower_program_mode_loop at run
  obtain ⟨fit, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases fit
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  try simp only [↓reduceIte] at run
  obtain ⟨all, _, run⟩ := (bind_eq_ok _ _ _).mp run
  let I : alloc.vec.Vec lower_rt.LowFunction × Usize → Prop := fun _ => True
  let Q : core.result.Result lower_rt.LowProgram CompileError → Prop := fun r =>
    ∀ low', r = .Ok low' → low'.exports = prog.exports
  refine BeamcProofs.Opt.Escape.loop_success _ I Q ?_ ?_ _ _ ?_ run low rfl
  · intros; trivial
  · rintro ⟨fs, k⟩ r _ step
    simp only [lower_rt.lower_program_mode_loop.body, lift, bind_ok] at step
    split at step
    · obtain ⟨sf, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        intro low' h; cases h
      · obtain ⟨r, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨cf, hcf, step⟩ := (bind_eq_ok _ _ _).mp step
        rcases BeamcProofs.Sim.SsaToMach.StackMapCheck.try_branch_ok hcf with
          ⟨one, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          simp at step
        · obtain ⟨res, hres, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          intro low' h
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hres
          rw [← hres] at h
          cases h
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨v7, h7, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro low' h
      cases h
      rw [clone_exports] at h7
      exact (Result.ok_injective h7).symm
  · trivial

/-- **An export resolved to `.function pc`** names the program's function `id`, of module `m`,
placed at `pc`: the one `callee` resolves `id` to (ids are indices). -/
theorem programExt_export_callee {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {p : ssa.SsaProgram} {e : Exports} {q : FullSsa.Program}
    (built : programExt p e funIndex = some q) (ids : Opt.FullPassSound.Gvn.FunctionIds p)
    {m n a : Nat} {id : ssa.FuncId} {pc : Nat}
    (hid : (programLink (funIndex := none) p).exportId m n a = some id) (hexp : q.exports m n a = .function pc) :
    ∃ f, p.functions.val[id.val]? = some f ∧ (programLink (funIndex := none) p).callee id = some (f, pc) ∧
      f.mod_atom.val = m := by
  unfold programExt at built
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at built
  obtain ⟨code, -, rfl⟩ := built
  -- The export lookup does not read the FunT table (`programLink_exportId_table`).
  have hidT : (programLink p funIndex).exportId m n a = some id := hid
  simp only [hidT] at hexp
  cases hf : findEntry (moduleLayout p m) id with
  | none => simp [hf] at hexp
  | some pc' =>
    simp only [hf, Option.map_some, Option.getD_some, Export.function.injEq] at hexp
    subst hexp
    obtain ⟨f, placed, fid⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.findEntry_some_mem hf
    obtain ⟨mem, hmod⟩ := BeamcProofs.Opt.Extracted.SinkLayout.moduleLayout_member placed
    obtain ⟨k, row⟩ := List.getElem?_of_mem mem
    have hk : k = id.val := by rw [← ids k f row, fid]
    subst hk
    refine ⟨f, row, ?_, hmod⟩
    change (do
      let candidate ← p.functions.val[id.val]?
      if candidate.id.val ≠ id.val then none else
        let address ← findEntry (moduleLayout p candidate.mod_atom.val) id
        some (candidate, address)) = some (f, pc')
    rw [row]
    simp [fid, hmod, hf]

/-- The first row `find?` takes is the one `findSome?` takes, for the same key. -/
theorem exportId_of_find {rows : List (U32 × U32 × U32 × ssa.FuncId)} {m n a : Nat}
    {row : U32 × U32 × U32 × ssa.FuncId}
    (found : rows.find? (fun e => e.1.val == m && e.2.1.val == n && e.2.2.1.val == a) = some row) :
    rows.findSome? (fun (modAtom, funAtom, arity, id) =>
        if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) =
      some row.2.2.2 ∧ row.1.val = m ∧ row.2.1.val = n ∧ row.2.2.1.val = a ∧ row ∈ rows := by
  induction rows with
  | nil => cases found
  | cons r rest ih =>
    obtain ⟨rm, rn, ra, rid⟩ := r
    by_cases hit : rm.val = m ∧ rn.val = n ∧ ra.val = a
    · simp only [List.find?_cons, hit, beq_self_eq_true, Bool.and_self, Option.some.injEq] at found
      subst found
      simp [hit]
    · have miss : (rm.val == m && rn.val == n && ra.val == a) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        omega
      simp only [List.find?_cons, miss] at found
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih found
      refine ⟨?_, h2, h3, h4, List.mem_cons_of_mem _ h5⟩
      simp only [List.findSome?_cons, hit, ite_false]
      exact h1

/-- **ENTRY-LINK** (V2's `entryLink`): a call whose lowered entry is `point` and whose export the
selected program resolves to function `g` starts `g`'s certificate at its base, with as many
arguments as `g` has entry parameters. -/
theorem entryLink_of {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {target : Target} {st : Stages} {i : MachEvInst}
    (mirror : StrictMirror target st i)
    (ids : Opt.FullPassSound.Gvn.FunctionIds (lowOf st))
    (selId : ∀ (g : Nat) (mf : mach.PhysMachFunction) (lf : lower_rt.LowFunction),
      st.mach.functions.val[g]? = some mf → st.low.functions.val[g]? = some lf → mf.id = lf.ssa.id)
    (lowExports : st.low.exports = st.optimized.exports)
    (machExports : st.mach.exports = st.low.exports)
    (exportArity : ∀ e ∈ st.low.exports.val, ∀ (g : Nat) (lf : lower_rt.LowFunction) (b0 : ssa.SsaBlock),
      st.low.functions.val[g]? = some lf →
      lf.ssa.id = e.2.2.2 → lf.ssa.blocks.val[0]? = some b0 → e.2.2.1.val = b0.params.val.length)
    {lowered : FullSsa.Program} (hlow : ∃ e, programExt (lowOf st) e funIndex = some lowered)
    {call : ExportedCall} {point : Point} (entered : call.entry lowered = some point)
    {g : Nat} (hg : machFuncOfExport st.mach call.modAtom call.funAtom call.args.length = some g)
    {fc : FuncCert} (hfc : (certOf mirror (lowOf st)).funcs g = some fc) :
    point = ⟨fc.modAtom, fc.base⟩ ∧ call.args.length = fc.entry.length := by
  obtain ⟨e, built⟩ := hlow
  -- the lowered entry
  unfold ExportedCall.entry at entered
  split at entered
  · split at entered
    · rename_i pc exported
      cases entered
      -- the selected program's export row and function
      simp only [machFuncOfExport, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
      obtain ⟨row, hfind, hidx⟩ := hg
      obtain ⟨hid, hm, hn, ha, hmem⟩ := exportId_of_find hfind
      have exportsEq : st.mach.exports.val = (lowOf st).exports.val := by
        rw [machExports, lowExports]; rfl
      rw [exportsEq] at hid
      have hid' : (programLink (funIndex := none) (lowOf st)).exportId call.modAtom call.funAtom call.args.length =
          some row.2.2.2 := by rw [programLink_exportId]; exact hid
      obtain ⟨f, frow, hcallee, hmod⟩ := programExt_export_callee built ids hid' exported
      obtain ⟨hgLen, hgId, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
      simp only [beq_iff_eq] at hgId
      -- the certificate of `g`
      rw [certOf_at mirror (lowOf st) hgLen] at hfc
      cases hfc
      obtain ⟨-, -, -, fxRow, -⟩ := fxOf_spec mirror hgLen
      set fx := fxOf mirror g hgLen
      have lowRow : (lowOf st).functions.val[g]? = some fx.f := by rw [lowOf_functions]; exact fxRow
      obtain ⟨lf, hlf, hlfssa⟩ : ∃ lf, st.low.functions.val[g]? = some lf ∧ lf.ssa = fx.f := by
        simp only [fnsOf, List.getElem?_map, Option.map_eq_some_iff] at fxRow
        exact fxRow
      have hmf := List.getElem?_eq_getElem hgLen
      have sameId := selId g _ lf hmf hlf
      -- `g` is the exported id
      have gIs : g = row.2.2.2.val := by
        rw [← ids g fx.f lowRow, ← hlfssa, ← sameId]; exact hgId
      rw [← gIs] at frow
      rw [lowRow] at frow
      cases frow
      have fxId : fx.f.id = row.2.2.2 := UScalar.eq_of_val_eq (by rw [ids g fx.f lowRow, gIs])
      -- the base
      have base := (baseOf_spec ids lowRow).1
      rw [fxId, hcallee] at base
      have pcIs : pc = baseOf (lowOf st) fx.f := (Prod.mk.inj (Option.some.inj base)).2
      refine ⟨?_, ?_⟩
      · simp only [toFuncCert, Point.mk.injEq]
        exact ⟨hmod.symm, pcIs⟩
      · -- the arity
        obtain ⟨b0, hb0⟩ : ∃ b0, fx.f.blocks.val[0]? = some b0 := by
          obtain ⟨-, -, -, -, ne⟩ := fxOf_spec mirror hgLen
          cases hbl : fx.f.blocks.val with
          | nil => exact absurd hbl ne
          | cons b bs => exact ⟨b, rfl⟩
        have arity := exportArity row (by rw [← machExports]; exact hmem)
          g lf b0 hlf (by rw [hlfssa]; exact fxId) (by rw [hlfssa]; exact hb0)
        simp only [toFuncCert, entryOf, hb0, Option.map_some, Option.getD_some]
        rw [← ha]; exact arity
    · cases entered
  · cases entered

/-- **ENTRY-LINK for a certified run**: the export tables from the run (`lower_exports`,
`select_exports`); `selId` (P2, `selId_of_compileSpec`) and `exportArity` (E1, code 68) named. -/
theorem entryLink_of_compileSpec {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {mode : U64} {raw : List (Slice U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages} {i : MachEvInst}
    (compiled : CompileSpec mode raw target witness extra st)
    (mirror : StrictMirror target st i)
    (ids : Opt.FullPassSound.Gvn.FunctionIds (lowOf st))
    (selId : ∀ (g : Nat) (mf : mach.PhysMachFunction) (lf : lower_rt.LowFunction),
      st.mach.functions.val[g]? = some mf → st.low.functions.val[g]? = some lf → mf.id = lf.ssa.id)
    (exportArity : ∀ e ∈ st.low.exports.val, ∀ (g : Nat) (lf : lower_rt.LowFunction) (b0 : ssa.SsaBlock),
      st.low.functions.val[g]? = some lf →
      lf.ssa.id = e.2.2.2 → lf.ssa.blocks.val[0]? = some b0 → e.2.2.1.val = b0.params.val.length)
    {lowered : FullSsa.Program} (hlow : ∃ e, programExt (lowOf st) e funIndex = some lowered)
    {call : ExportedCall} {point : Point} (entered : call.entry lowered = some point)
    {g : Nat} (hg : machFuncOfExport st.mach call.modAtom call.funAtom call.args.length = some g)
    {fc : FuncCert} (hfc : (certOf mirror (lowOf st)).funcs g = some fc) :
    point = ⟨fc.modAtom, fc.base⟩ ∧ call.args.length = fc.entry.length :=
  entryLink_of mirror ids selId (lower_exports compiled.lowered) (select_exports compiled.selected)
    exportArity hlow entered hg hfc

end BeamcProofs.Top.General

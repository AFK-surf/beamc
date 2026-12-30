/-
# `ProgChecked` from a certified build: the strict check's facts (owner P2)

`Top/MachSimNarrow.lean` (`progChecked_of_run`) assembles `ProgChecked` for a certified run from
named facts about the run. This file proves the ones the strict linear checker and the pipeline
give, from `CompileSpec` in a certified build mode:

* `selHeader_of_compileSpec`: a selected function has its lowered SSA function's module
  (`check_func_cert`, reason 59, `mach_verify/cert.rs`);
* `atomsEq_of_compileSpec`: the selected, lowered, optimized and lifted programs share one atom
  table (the orchestration's fail-closed `atom_table` check, `CompileSpec.atoms`; `lower_program`
  copies its input's table, `lower_rt.rs` `lower_program_mode`; the certified build does not
  optimize);
* `strictMirror_of_compileSpec`: the Bridge in the shape `progChecked_of_run` reads.
-/
import BeamcProofs.Sim.F0.CertBridgeSpec
import BeamcProofs.Top.MachSimNarrow
import BeamcProofs.Opt.FullPassSound.Fold.Cloning

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.General

open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Top
open BeamcProofs.Sim.F0.CertBridge
open BeamcProofs.Ssa (bind_eq_ok)

/-- In a certified build the optimized program is the lifted one (`OptimizeStep`). -/
private theorem optimized_eq_core_of_certified {mode : Std.U64} {raw : List (Slice Std.U8)}
    {target : Target} {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true) :
    st.optimized = st.core := by
  have step := compiled.optimized
  unfold OptimizeStep at step
  rw [if_pos cert] at step
  exact step.2

/-- **`lower_program` keeps its input's atom table** (`lower_rt.rs` `lower_program_mode`:
`atom_table: prog.atom_table.clone()`; the loop passes the table through unchanged). -/
theorem lower_program_atoms {prog : ssa.SsaProgram} {target : Target} {mode : U64}
    {low : lower_rt.LowProgram} (run : lower_rt.lower_program_mode prog target mode = ok (.Ok low)) :
    low.atom_table = prog.atom_table := by
  unfold lower_rt.lower_program_mode lower_rt.lower_program_mode_loop at run
  obtain ⟨fit, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases fit
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  try simp only [↓reduceIte] at run
  obtain ⟨all, -, run⟩ := (bind_eq_ok _ _ _).mp run
  let I : alloc.vec.Vec lower_rt.LowFunction × Usize → Prop := fun _ => True
  let Q : core.result.Result lower_rt.LowProgram CompileError → Prop := fun r =>
    ∀ low', r = .Ok low' → low'.atom_table = prog.atom_table
  refine BeamcProofs.Opt.Escape.loop_success _ I Q ?_ ?_ _ _ trivial run low rfl
  · intro _ _ _ _
    trivial
  · rintro ⟨fs, k⟩ r - step
    simp only [lower_rt.lower_program_mode_loop.body, lift, bind_ok] at step
    split at step
    · obtain ⟨sf, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        intro low' h; cases h
      · obtain ⟨r, _, step⟩ := (bind_eq_ok _ _ _).mp step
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
    · rw [BeamcProofs.Opt.FullPassSound.Fold.clone_vector _ (fun _ => rfl), bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro low' h
      cases h
      rfl

private theorem clone_literal (literal : ssa.LitNode) :
    ssa.LitNode.Insts.CoreCloneClone.clone literal = ok literal := by
  have bytes := BeamcProofs.Opt.FullPassSound.Fold.clone_vector core.clone.CloneU8 (fun _ => rfl)
  have indices := BeamcProofs.Opt.FullPassSound.Fold.clone_vector core.clone.CloneU32 (fun _ => rfl)
  cases literal <;>
    simp only [ssa.LitNode.Insts.CoreCloneClone.clone, bytes, indices, lift, bind_ok]

/-- **`lower_program` keeps its input's literal arena** (`lower_rt.rs` `lower_program_mode`:
`literals: prog.literals.clone()`). -/
theorem lower_program_literals {prog : ssa.SsaProgram} {target : Target} {mode : U64}
    {low : lower_rt.LowProgram} (run : lower_rt.lower_program_mode prog target mode = ok (.Ok low)) :
    low.literals = prog.literals := by
  unfold lower_rt.lower_program_mode lower_rt.lower_program_mode_loop at run
  obtain ⟨fit, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases fit
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  try simp only [↓reduceIte] at run
  obtain ⟨all, -, run⟩ := (bind_eq_ok _ _ _).mp run
  let I : alloc.vec.Vec lower_rt.LowFunction × Usize → Prop := fun _ => True
  let Q : core.result.Result lower_rt.LowProgram CompileError → Prop := fun r =>
    ∀ low', r = .Ok low' → low'.literals = prog.literals
  refine BeamcProofs.Opt.Escape.loop_success _ I Q ?_ ?_ _ _ trivial run low rfl
  · intro _ _ _ _
    trivial
  · rintro ⟨fs, k⟩ r - step
    simp only [lower_rt.lower_program_mode_loop.body, lift, bind_ok] at step
    split at step
    · obtain ⟨sf, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        intro low' h; cases h
      · obtain ⟨r, _, step⟩ := (bind_eq_ok _ _ _).mp step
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
    · rw [BeamcProofs.Opt.FullPassSound.Fold.clone_vector _ (fun _ => rfl), bind_ok] at step
      obtain ⟨c1, h1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨c2, h2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨c3, h3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨c4, h4, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro low' h
      cases h
      rw [BeamcProofs.Opt.FullPassSound.Fold.clone_vector _ clone_literal] at h2
      cases Result.ok_injective h2
      rfl

/-- **One atom table along the certified pipeline**: the selected program's (the orchestration
checks it against the lifted one, fail closed: `CompileSpec.atoms`), the lowered one's
(`lower_program_atoms`), the optimized one's (the certified build does not optimize). -/
theorem atomsEq_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true) :
    st.mach.atom_table.val = st.low.atom_table.val ∧
      st.low.atom_table.val = st.optimized.atom_table.val ∧
      st.optimized.atom_table.val = st.core.atom_table.val := by
  have opt := optimized_eq_core_of_certified compiled cert
  have low : st.low.atom_table.val = st.optimized.atom_table.val := by
    rw [lower_program_atoms compiled.lowered]
  refine ⟨?_, low, by rw [opt]⟩
  rw [compiled.atoms, low, opt]

/-- **`selHeader`**: a certified build's selected function `g` has the module atom of the lowered
SSA function `g` (`check_func_cert` refuses another module's Mach function, reason 59). -/
theorem selHeader_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    (linear : cutSwitch mode = false) :
    ∀ (g : Nat) (mf : mach.PhysMachFunction) (lf : lower_rt.LowFunction),
      st.mach.functions.val[g]? = some mf → st.low.functions.val[g]? = some lf →
      mf.mod_atom = lf.ssa.mod_atom := by
  intro g mf lf hmf hlf
  obtain ⟨mc, -, strict⟩ := compiled.strictChecked cert linear
  obtain ⟨-, -, -, acc⟩ := check_program_strict_ok strict
  have hg : g < st.mach.functions.val.length := (List.getElem?_eq_some_iff.mp hmf).1
  obtain ⟨i, hi⟩ := usize_of_lt hg
  subst hi
  obtain ⟨_, c, -, hc⟩ := acc i hg
  obtain ⟨lf', x, hlf', -, -, -, -, -, -, -, -, -, -, hmod, -⟩ := check_func_cert_ok hc
  rw [hlf] at hlf'
  cases hlf'
  rw [List.getElem?_eq_getElem hg] at hmf
  cases hmf
  exact hmod

/-- `check_func_cert` accepting `mf` for function `fi` gives the lowered function's id
(`mach_verify/cert.rs` `check_func_cert`, reason 52: `mf.id != f.id` refuses). -/
theorem check_func_cert_id {prog : lower_rt.LowProgram} {fi : Usize} {target : Target}
    {mf : mach.PhysMachFunction} {cert : BeamcCore.MachVerify.mach_verify.cert.FuncCert}
    (h : BeamcCore.MachVerify.mach_verify.cert.check_func_cert prog fi target mf cert =
      .ok (.Ok ())) :
    ∃ lf, prog.functions.val[fi.val]? = some lf ∧ mf.id = lf.ssa.id := by
  unfold BeamcCore.MachVerify.mach_verify.cert.check_func_cert at h
  dsimp only at h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  obtain ⟨lf, hlf, h⟩ := bind_ok_iff.mp h
  obtain ⟨hfil, hlf'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hlf
  refine ⟨lf, by rw [List.getElem?_eq_getElem hfil, hlf'], ?_⟩
  obtain ⟨bne, hbne, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨hb, -⟩
  · simp at h
  by_contra hne
  apply hb
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    BeamcCore.MachVerify.ssa.FuncId.Insts.CoreCmpPartialEqFuncId.eq, hne] at hbne
  first | exact hbne.symm | exact hbne | (cases bne <;> simp_all)

/-- **`selId`**: a certified build's selected function `g` has the id of the lowered SSA function
`g` (`check_func_cert`, reason 52). -/
theorem selId_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    (linear : cutSwitch mode = false) :
    ∀ (g : Nat) (mf : mach.PhysMachFunction) (lf : lower_rt.LowFunction),
      st.mach.functions.val[g]? = some mf → st.low.functions.val[g]? = some lf →
      mf.id = lf.ssa.id := by
  intro g mf lf hmf hlf
  obtain ⟨mc, -, strict⟩ := compiled.strictChecked cert linear
  obtain ⟨-, -, -, acc⟩ := check_program_strict_ok strict
  have hg : g < st.mach.functions.val.length := (List.getElem?_eq_some_iff.mp hmf).1
  obtain ⟨i, hi⟩ := usize_of_lt hg
  subst hi
  obtain ⟨_, c, -, hc⟩ := acc i hg
  obtain ⟨lf', hlf', hid⟩ := check_func_cert_id hc
  rw [hlf] at hlf'
  cases hlf'
  rw [List.getElem?_eq_getElem hg] at hmf
  cases hmf
  exact hid

/-- `flocOf` (K2's instance, `Top/MachEvInst.lean`) is the Bridge's `rootAbs`: a `PhysReg` root
holds a CSR index. -/
theorem flocOf_eq_rootAbs (csrs : List Nat) : flocOf csrs = rootAbs csrs := by
  funext r
  unfold flocOf rootAbs rootRaw
  by_cases h : 0 ≤ r.reg_or_slot.val
  · cases r.loc_kind <;> simp [h]
  · simp [h]

/-- A selected function sits in a Lean program whose ops, frame sizes, saved-CSR masks and
StackMap rows are the selected program's (K2's instance values, `InstVals`). -/
theorem mfIn_of_fields {csrs : List Nat} {P : BeamcProofs.Sim.MachEv.Prog} {mp : mach.PhysMachProgram}
    (hfuncs : P.funcs = mp.functions.val.map (·.ops.val))
    (hframe : ∀ g, P.frameSize g = ((mp.functions.val[g]?).map (·.frame_size.val)).getD 0)
    (hmask : ∀ g, P.savedCsrMask g = ((mp.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0)
    (hroots : ∀ g k, P.stackRoots g k = machStackRoots csrs mp g k)
    {g : Nat} (hg : g < mp.functions.val.length) :
    MfIn csrs P g mp.functions.val[g] where
  hops := by rw [hfuncs, List.getElem?_map, List.getElem?_eq_getElem hg]; rfl
  frame := by rw [hframe, List.getElem?_eq_getElem hg]; rfl
  mask := by rw [hmask, List.getElem?_eq_getElem hg]; rfl
  roots := by
    intro k rs h
    rw [hroots]
    unfold rootsAfterMf at h
    split at h
    · cases h
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h
    unfold machStackRoots
    rw [List.getElem?_eq_getElem hg]
    cases hop : (mp.functions.val[g]).ops.val[k']? with
    | none => simp [hop] at h
    | some op =>
      cases op <;> simp [hop, callSafepoint, List.getElem?_map, flocOf_eq_rootAbs] at h ⊢ <;>
        first
          | simpa [Option.bind_eq_some_iff] using h
          | simpa [Option.bind_eq_some_iff] using h.2
  rootsFrom := by
    intro k rs h
    rw [hroots] at h
    unfold machStackRoots at h
    rw [List.getElem?_eq_getElem hg] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨sp, -, h⟩ := h
    by_cases hmax : sp.val = 2 ^ 32 - 1
    · simp [hmax] at h
    simp only [hmax, if_false, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨row, hrow, hrs⟩ := h
    subst hrs
    exact List.mem_map.mpr ⟨row, List.mem_of_getElem? hrow, by rw [flocOf_eq_rootAbs]⟩

/-- **The Bridge in `progChecked_of_run`'s shape** (`StrictMirror`): in a certified build, every
selected function has a check context of the instance's program (`InstVals`) that the mirror
accepts over the lowered SSA function of the same index, with a non-empty block list. -/
theorem strictMirror_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages} {i : MachEvInst}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    (linear : cutSwitch mode = false)
    (inst : InstVals target st i) :
    StrictMirror target st i := by
  intro g hg
  have hin : ∀ g (hg : g < st.mach.functions.val.length),
      MfIn (archOfTarget target).csrs i.prog g st.mach.functions.val[g] := fun g hg => by
    rw [← archOf_eq_archOfTarget]
    exact mfIn_of_fields inst.funcs inst.frameSize inst.savedCsrMask inst.stackRoots hg
  obtain ⟨mc, -, strict⟩ := compiled.strictChecked cert linear
  obtain ⟨-, -, -, acc⟩ := check_program_strict_ok strict
  obtain ⟨j, hj⟩ := usize_of_lt hg
  subst hj
  obtain ⟨_, c, -, hc⟩ := acc j hg
  obtain ⟨lf, x, hlf, hf, -, -, hfits, hcheck⟩ := fits_of_check hc (hin _ hg)
  obtain ⟨lf', x', hlf', -, -, -, -, -, -, -, -, -, -, -, ⟨b0, hb0, -⟩, -⟩ := check_func_cert_ok hc
  rw [hlf] at hlf'
  cases hlf'
  refine ⟨absFx x (archOfTarget target), by rw [absFx_arch, archOf_eq_archOfTarget], hfits,
    ?_, ?_, ?_⟩
  · rw [(atomsEq_of_compileSpec compiled cert).1]
    exact hcheck
  · simp [fnsOf, List.getElem?_map, hlf, hf]
  · rw [absFx_f, hf]
    intro hnil
    rw [hnil] at hb0
    simp at hb0

end BeamcProofs.Top.General

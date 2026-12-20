import BeamcProofs.Top.Pipeline
import BeamcProofs.EncodeVerifyLits

/-!
# The selected program's literal table is the lowered program's (`litSees_of_run`)

`lower_program_mode` and `select_and_validate_mode` copy the literal table unchanged (each clones
`prog.literals` into its output), so the Mach program's literals are the optimized program's, which
are `loweredProgram`'s (`loweredProgram` keeps the optimizer output's tables).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.LitTables

open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok)

private theorem clone_lits (v : alloc.vec.Vec ssa.LitNode) :
    alloc.vec.CloneVec.clone ssa.LitNode.Insts.CoreCloneClone v = ok v :=
  BeamcProofs.Opt.FullPassSound.Fold.clone_vector _ BeamcProofs.EncodeVerify.Lits.clone_literal v

/-- `select_and_validate_mode` keeps the literal table. -/
theorem select_literals {low : lower_rt.LowProgram} {t : Target}
    {ws : Slice witness.FuncRegAllocWitness} {extra : Slice ssa.FuncId} {flag : Bool}
    {mp : mach.PhysMachProgram}
    (h : mach.select_and_validate_mode low t ws extra flag = ok (.Ok mp)) :
    mp.literals = low.literals := by
  unfold mach.select_and_validate_mode at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨fs, failure⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases failure with
  | some e => cases Result.ok_injective h
  | none =>
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v2, hv2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [clone_lits] at hv2
  cases Result.ok_injective hv2
  have := Result.ok_injective h
  simp only [core.result.Result.Ok.injEq] at this
  rw [← this]

/-- `lower_program_mode` keeps the literal table. -/
theorem lower_literals {q : ssa.SsaProgram} {t : Target} {mode : Std.U64} {low : lower_rt.LowProgram}
    (h : lower_rt.lower_program_mode q t mode = ok (.Ok low)) : low.literals = q.literals := by
  unfold lower_rt.lower_program_mode at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold lower_rt.lower_program_mode_loop at h
  refine BeamcProofs.Opt.Escape.loop_success (I := fun _ => True)
    (Q := fun y : core.result.Result lower_rt.LowProgram CompileError =>
      ∀ lp, y = .Ok lp → lp.literals = q.literals)
    _ (fun _ _ _ _ => trivial) ?_ _ _ trivial h low rfl
  rintro ⟨fs, i⟩ y - hb
  try dsimp only at hb
  unfold lower_rt.lower_program_mode_loop.body at hb
  try simp only [] at hb
  split at hb
  · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    split at hb
    · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
      intro lp hlp; cases hlp
    · obtain ⟨r, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨cf, hcf, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases r with
      | Ok v =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        cases Result.ok_injective hcf
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases Result.ok_injective hb
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        cases Result.ok_injective hcf
        obtain ⟨r1, hr1, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases Result.ok_injective hb
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
        intro lp hlp
        first | (rw [← hr1] at hlp; cases hlp) | (subst hr1; cases hlp) | (rw [hr1] at hlp; cases hlp)
  · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨v8, hv8, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    rw [clone_lits] at hv8
    cases Result.ok_injective hv8
    cases Result.ok_injective hb
    intro lp hlp
    cases hlp
    rfl

/-- **The Mach program's literals are `loweredProgram`'s** at a compiled run. -/
theorem mach_literals {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (spec : CompileSpec mode raw target witness extra st) :
    st.mach.literals = (loweredProgram st.optimized st.low).literals := by
  rw [select_literals spec.selected, lower_literals spec.lowered]
  rfl

end BeamcProofs.Top.LitTables

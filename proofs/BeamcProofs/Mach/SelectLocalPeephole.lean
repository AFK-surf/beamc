import BeamcProofs.Mach.SelectFunctionCfg

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState MachStep)
open BeamcProofs.Spec.Mach (Star)

/-- The production step consumes one input row and leaves the complete
    peephole state unchanged when the actual dead-write test succeeds. -/
theorem local_step_drops_dead_write {state : mach.peephole.LocalPeephole}
    {input : Slice mach.MachOp} {i : Usize} {ri : mach.peephole.PeepholeRegs} {target : Target}
    (dead : mach.peephole.dead_pure_write input i ri state.label_pos.deref = ok true) :
    mach.peephole.peephole_local_step state input i ri target = ok (1#usize, state) := by
  simp only [mach.peephole.peephole_local_step, dead, bind_ok, ite_true]

private theorem noTerminalStep {target sp code} {m next : MState} {op : mach.MachOp}
    (boundary : CfgExit op) (found : code[m.pc]? = some op)
    (step : FunctionStep target sp code m next) : False := by
  cases boundary <;> cases step
  all_goals try solve | simp_all
  all_goals rename_i localRun; cases localRun <;> simp_all

private theorem movAt {target sp code} {m next : MState} {dst : U8} {word : U64}
    (found : code[m.pc]? = some (.MovRI dst word))
    (step : FunctionStep target sp code m next) :
    next = (m.set dst.val word.bv).adv := by
  cases step with
  | localStep run => cases run <;> simp_all
  | enterFrame _ found' | exitFrame _ found' => simp_all

/-- A final immediate write to a dead register can stutter at a return or
    trap. Earlier reads must be justified before using this terminal rule. -/
theorem terminal_dead_write_refines (target : Target) (sp dst : U8) (word : U64)
    {op : mach.MachOp} (boundary : CfgExit op)
    (dead : ¬ AbiExitRegister target sp dst.val) :
    CfgRefines target sp [.MovRI dst word, op] [op] := by
  let rel := fun m n : MState =>
    n.pc = 0 ∧ ((m.pc = 0 ∧ n = m) ∨ (m.pc = 1 ∧ CfgExitAgreement target sp m n))
  refine ⟨rel, fun m entry => ⟨entry, .inl ⟨entry, rfl⟩⟩, ?_, ?_⟩
  · rintro m n next ⟨atN, ⟨atM, same⟩ | ⟨atM, _⟩⟩ step
    · subst n
      have opcode : ([.MovRI dst word, op] : List mach.MachOp)[m.pc]? = some (.MovRI dst word) := by
        rw [atM]
        rfl
      rw [movAt opcode step]
      refine ⟨m, .refl _, atN, .inr ⟨?_, ?_⟩⟩
      · simp [MState.adv, MState.set, atM]
      · refine ⟨rfl, fun r live => ?_⟩
        have distinct : r ≠ dst.val := by
          rintro rfl
          exact dead live
        simp [MState.adv, MState.set, Function.update_of_ne distinct]
    · exact (noTerminalStep boundary (by rw [atM]; rfl) step).elim
  · rintro m n stop ⟨atN, ⟨atM, _⟩ | ⟨atM, agreement⟩⟩ terminal opcode
    · rw [atM] at opcode
      have : mach.MachOp.MovRI dst word = stop := Option.some.inj opcode
      rw [← this] at terminal
      cases terminal
    · rw [atM] at opcode
      have same : op = stop := Option.some.inj opcode
      refine ⟨n, .refl _, ?_, agreement⟩
      rw [atN, ← same]
      rfl

/-- Apply the terminal rule to the result of the actual local pass. The
    two row receipts identify the covered fragment of the larger optimizer. -/
theorem peephole_local_terminal_write_refines {target : Target} {ri : mach.RegInfo}
    {input : Slice mach.MachOp} {tables : Slice mach.JumpTable} {labels : U32}
    {out : alloc.vec.Vec mach.MachOp} {dst : U8} {word : U64} {op : mach.MachOp}
    (run : mach.peephole.peephole_local input tables labels ri target = ok out)
    (rows : input.val = [.MovRI dst word, op])
    (emitted : (mach.peephole.peephole_local input tables labels ri target >>= fun v => ok v.val) = ok [op])
    (boundary : CfgExit op) (dead : ¬ AbiExitRegister target ri.sp dst.val) :
    CfgRefines target ri.sp input.val out.val := by
  rw [run, bind_tc_eq, bind_ok] at emitted
  rw [rows, Result.ok_injective emitted]
  exact terminal_dead_write_refines target ri.sp dst word boundary dead

end BeamcProofs.Mach.SelectRefinement

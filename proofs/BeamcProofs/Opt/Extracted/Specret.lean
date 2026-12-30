import BeamcCore.Opt.Funs

namespace BeamcProofs.Opt.Extracted.Specret

open Aeneas Aeneas.Std Result BeamcCore.Opt

/-- A speculative recursive call has exactly one result and no exception
edge, and targets the worker being rewritten. -/
theorem self_call_sound {instr : ssa.SsaInstr} {worker : ssa.FuncId}
    (accepted : opt.specret.self_call instr worker = ok true) :
    ∃ dsts args, instr = .CallDirect dsts worker args none ∧ alloc.vec.Vec.len dsts = 1#usize := by
  cases instr <;> simp [opt.specret.self_call] at accepted
  rename_i dsts callee args handler
  cases handler with
  | some _ => simp at accepted
  | none =>
    simp only [ssa.FuncId.Insts.CoreCmpPartialEqFuncId.eq, bind_ok] at accepted
    split at accepted
    · rename_i sameCallee
      have same : callee = worker := of_decide_eq_true sameCallee
      subst callee
      exact ⟨dsts, args, rfl, by simpa using accepted⟩
    · simp at accepted

/-- The production pass leaves both program and facts unchanged when its
candidate check rejects the worker. -/
theorem spec_return_rejected {p : ssa.SsaProgram} {fx : opt.facts.Facts} {worker : Usize}
    (st : opt.OptStats) (rejected : opt.specret.candidate p worker = ok false) :
    opt.specret.spec_return p fx worker st = ok (none, p, fx, st) := by
  simp [opt.specret.spec_return, rejected, bind_ok]

end BeamcProofs.Opt.Extracted.Specret

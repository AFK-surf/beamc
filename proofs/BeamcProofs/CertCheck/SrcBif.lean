import BeamcProofs.Spec.FullSsaSpec

/-!
# What a builtin's call does to the source's process (CUT-WORLD-AHEAD; LV)

At a call row of a builtin that returns, the source's step is one `bifStep` on its own world: the world moves to
that call's, the mailbox and the pid stay (`callBif` changes the world only, `State.charge` the reductions only).
It is `EffectAhead`'s second case (`WorldAheadRow`, Front C) on the source side:

* `callImport_returned`: `CallBif` (`Term.callImport`);
* `callApply_returned`: `CallApply` of two atoms (`Term.callApply`).

Neither covers a call of `erlang:apply/2,3` itself (`notApply`: it is unwrapped first), which the checker accepts at
no barrier (`B_CALL_BIF`'s key, `bif_first`), nor a raise, which leaves the compiled frames for good.

`plain`: the arguments hold no match context, so the call is `bifStep` on them as they are
(`Runtime.bifCall_of_no_ctx`). Words that represent the arguments give it (`argsRepr_no_ctx`).
-/

namespace BeamcProofs.CertCheck.SrcBif

open BeamcProofs.Spec FullMachine FullSsa

variable {World : Type}

/-- **The process after one builtin call**: the call's world, the rest as it was. -/
structure Called (runtime : Runtime World) (s t : State World) (modAtom funAtom : Nat) (args : List FullVal) : Prop where
  world : t.process.world = (runtime.bifStep s.process.world s.currentModule modAtom funAtom args).2.1
  mailbox : t.process.mailbox = s.process.mailbox
  pid : t.process.pid = s.process.pid

/-- Charging keeps the world, the mailbox, the pid, the module and the registers. -/
theorem charge_keeps (s : State World) (runtime : Runtime World) (cost : Nat) :
    (s.charge runtime cost).2.process.world = s.process.world ∧
      (s.charge runtime cost).2.process.mailbox = s.process.mailbox ∧
      (s.charge runtime cost).2.process.pid = s.process.pid ∧
      (s.charge runtime cost).2.currentModule = s.currentModule := by
  unfold State.charge
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `prepend` changes no landing state. -/
theorem prepend_next {tr tr' : Trace} {x : TracedStep (State World)} {t : State World}
    (h : x.prepend tr = .next tr' t) : ∃ tr₁, x = .next tr₁ t := by
  cases x <;> simp only [TracedStep.prepend] at h
  · cases h; exact ⟨_, rfl⟩
  all_goals cases h

/-- **A builtin call that returns to its row's destination.** -/
theorem invokeResolved_returned {runtime : Runtime World} {exports : Exports} {s t : State World}
    {modAtom funAtom dst : Nat} {args : List FullVal} {v : FullVal} {tr : Trace}
    (builtin : exports modAtom funAtom args.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ args)
    (ret : (runtime.bifStep s.process.world s.currentModule modAtom funAtom args).1 = .returned v)
    (h : invokeResolved runtime exports s modAtom funAtom args (.keep dst) = .next tr t) :
    Called runtime s t modAtom funAtom args := by
  unfold invokeResolved at h
  rw [builtin] at h
  simp only [Runtime.callBif, Runtime.bifCall_of_no_ctx plain] at h
  rcases hb : runtime.bifStep s.process.world s.currentModule modAtom funAtom args with ⟨o, w, tb⟩
  rw [hb] at ret h
  simp only at ret h
  subst ret
  obtain ⟨tr₁, h⟩ := prepend_next h
  simp only [returnCall, TracedStep.next.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨by rw [hb]; rfl, rfl, rfl⟩

/-- `Called` read back over a charge. -/
theorem Called.uncharge {runtime : Runtime World} {s t : State World} {cost modAtom funAtom : Nat}
    {args : List FullVal} (h : Called runtime (s.charge runtime cost).2 t modAtom funAtom args) :
    Called runtime s t modAtom funAtom args := by
  obtain ⟨c1, c2, c3, c4⟩ := charge_keeps s runtime cost
  exact ⟨by rw [h.world, c1, c4], h.mailbox.trans c2, h.pid.trans c3⟩

/-- **`CallBif`'s row.** -/
theorem callImport_returned {runtime : Runtime World} {p : Program} {s t : State World}
    {modAtom funAtom dst : Nat} {ops : List Operand} {args : List FullVal} {v : FullVal} {tr : Trace}
    (reads : ops.mapM (Operand.read s.frame.regs) = some args)
    (notApply : runtime.isApply modAtom funAtom args.length = false)
    (builtin : p.exports modAtom funAtom args.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ args)
    (ret : (runtime.bifStep s.process.world s.currentModule modAtom funAtom args).1 = .returned v)
    (h : execTerm runtime p s (.callImport modAtom funAtom ops (.keep dst)) = .next tr t) :
    Called runtime s t modAtom funAtom args := by
  simp only [execTerm, reads, callExt] at h
  obtain ⟨tr₁, h⟩ := prepend_next h
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply] at h
  obtain ⟨c1, -, -, c4⟩ := charge_keeps s runtime 1
  exact (invokeResolved_returned builtin plain (by rw [c1, c4]; exact ret) h).uncharge

/-- **`CallApply`'s row**, of two atoms. -/
theorem callApply_returned {runtime : Runtime World} {p : Program} {s t : State World}
    {modOp funOp : Operand} {modAtom funAtom dst : Nat} {ops : List Operand} {args : List FullVal} {v : FullVal}
    {tr : Trace} (hm : modOp.read s.frame.regs = some (.atom modAtom))
    (hf : funOp.read s.frame.regs = some (.atom funAtom))
    (reads : ops.mapM (Operand.read s.frame.regs) = some args)
    (notApply : runtime.isApply modAtom funAtom args.length = false)
    (builtin : p.exports modAtom funAtom args.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ args)
    (ret : (runtime.bifStep s.process.world s.currentModule modAtom funAtom args).1 = .returned v)
    (h : execTerm runtime p s (.callApply modOp funOp ops (.keep dst)) = .next tr t) :
    Called runtime s t modAtom funAtom args := by
  simp only [execTerm, hm, hf, reads, FullMachine.apply] at h
  obtain ⟨tr₁, h⟩ := prepend_next h
  obtain ⟨tr₂, h⟩ := prepend_next h
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply] at h
  obtain ⟨c1, -, -, c4⟩ := charge_keeps s runtime 1
  exact (invokeResolved_returned builtin plain (by rw [c1, c4]; exact ret) h).uncharge

end BeamcProofs.CertCheck.SrcBif

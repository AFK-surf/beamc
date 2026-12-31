import BeamcProofs.Top.MarksRuntime
import BeamcProofs.Top.NativeFirstHopX86
import BeamcProofs.Refine.Strip

/-!
# `MarksRuntime` gives the first hop's runtime premises on x86-64 (owner K2)

V5's `NativeModel.MarksRuntime` (META-RT, Q1 / Q2) at `x86View` gives the engine's
`CodeQuietX86` (`codeQuietX86_of`) and `ReturnLandingX86` (`returnLandingX86_of`): the
engine's sub-view at the landing, with the memory and `ctx` facts its return block keeps, is
Marks' `GhostSub`; `ExcOf` gives `ExcHead`; `landingNormal` is `normalReason`.
-/

namespace BeamcProofs.Top

open BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type}

/-- `CodeQuietX86` from Q1, and from Q5 (the environment ends the process only at a thunk entry
`externPc off`, past every text address below `2 ^ 64`, or at the landing, past the text) that none
is marked in the text. -/
theorem codeQuietX86_of {code : List Aeneas.Std.U8} {abi : EventABI X86St W}
    {runtime : Runtime W} {reloc : Nat → String → Prop}
    {ret : Nat} (Q : CodeQuiet x86View abi code.length)
    (E : EnvEndScope x86View abi runtime reloc ret) (outside : code.length ≤ ret)
    (hlen : code.length ≤ 2 ^ 64) : CodeQuietX86 code abi := fun s hs => by
  obtain ⟨a, b, c, d, e, f⟩ := Q s hs
  refine ⟨a, b, c, d, e, f, fun w x h => ?_⟩
  have hs' : s.pc < code.length := hs
  obtain ⟨hpc, -⟩ | ⟨off, hpc, -⟩ := E s w x h
  · have : s.pc = ret := hpc
    omega
  have : s.pc = 2 ^ 64 + off := hpc
  have : s.pc < code.length := hs
  omega

theorem returnLandingX86_of {code : List Aeneas.Std.U8} {abi : EventABI X86St W} {mabi : Abi}
    {prog : Prog} {literals : ConstArea} {ret : Nat} {runtime : Runtime W}
    (L : ReturnLanding x86View abi runtime Arch.x86 mabi literals code.length ret)
    (lits : prog.literals = literals) : ReturnLandingX86 code abi mabi prog ret where
  outside := L.outside
  notThunk := L.notThunk
  noBif := fun s h => (L.quiet s h).1
  noGc := fun s h => (L.quiet s h).2.1
  noOther := fun s h => (L.quiet s h).2.2.1
  done := fun s w h => L.done s w h
  nonValue := fun s v h => L.nonValue s v h
  repr := by
    intro ms s value hret gsub bins mem ctx returned v' hv'
    have hv : heapView Arch.x86 prog ms = landingView Arch.x86 literals ms := by
      rw [heapView_eq_landingView, lits]
    have gs : GhostSub x86View Arch.x86 mabi literals ms s :=
      ⟨mem, ctx.symm, fun a x h => gsub a x (by rw [hv]; exact h), fun rc bs h => by
        obtain ⟨d, hd, hb⟩ := bins rc bs h
        rw [← mem] at hd hb
        exact ⟨d, hd, hb⟩⟩
    exact L.repr ms s value hret gs (s.r 0) returned rfl v' (by rw [← hv]; exact hv')
  exitSound := by
    intro ms s e hexit gsub bins mem ctx returned pending
    have hv : heapView Arch.x86 prog ms = landingView Arch.x86 literals ms := by
      rw [heapView_eq_landingView, lits]
    have gs : GhostSub x86View Arch.x86 mabi literals ms s :=
      ⟨mem, ctx.symm, fun a x h => gsub a x (by rw [hv]; exact h), fun rc bs h => by
        obtain ⟨d, hd, hb⟩ := bins rc bs h
        rw [← mem] at hd hb
        exact ⟨d, hd, hb⟩⟩
    obtain ⟨nv, h⟩ := L.exitSound ms s e hexit gs returned pending
    refine ⟨nv, ?_⟩
    rcases h with ⟨hc, hh⟩ | ⟨hz, he⟩
    · refine Or.inl ⟨hc, fun e' exc' => ?_⟩
      obtain ⟨c1, r1⟩ := hh e'.cls e'.reason ⟨exc'.1, by rw [← hv]; exact exc'.2.1⟩
      obtain ⟨ec, er, et⟩ := e
      obtain ⟨ec', er', et'⟩ := e'
      simp only at c1 r1
      subst c1 r1
      rfl
    · exact Or.inr ⟨hz, he⟩

end BeamcProofs.Top

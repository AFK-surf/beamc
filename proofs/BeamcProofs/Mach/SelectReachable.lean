import BeamcProofs.Mach.SelectFinal

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState MachStep LabelAt cmpCond)
open BeamcProofs.Spec.Mach (Star)

/-- Returns and traps are boundaries of the local function semantics. -/
inductive CfgExit : mach.MachOp → Prop where
  | ret : CfgExit .Ret
  | trap : CfgExit .Trap

/-- Registers visible at a local return or trap boundary. Memory covers
    stack and context return slots. The AArch64 link register is restored
    by frame exit. The same conservative observation is used at traps. -/
def AbiExitRegister (target : Target) (sp : U8) (r : Nat) : Prop :=
  let ri := match target with
    | .LinuxX86_64 => mach.X86_REGS
    | .LinuxAArch64 | .MacOSAArch64 => mach.A64_REGS
  r = sp.val ∨ r = ri.ctx.val ∨ r = ri.heap.val ∨ r = ri.reds.val ∨
    r = ri.cret.val ∨ (∃ reg ∈ ri.rets.val, reg.val = r) ∨
    match target with
    | .LinuxX86_64 => r = 3 ∨ r = 5 ∨ r = 12
    | .LinuxAArch64 | .MacOSAArch64 =>
        19 ≤ r ∧ r ≤ 25 ∨ r = 18 ∨ r = 29 ∨ r = 30 ∨ (40 ≤ r ∧ r ≤ 47)

/-- The local boundary observes memory and the ABI registers. Flags,
    overflow bookkeeping, and scratch register values may differ. -/
def CfgExitAgreement (target : Target) (sp : U8) (source final : MState) : Prop :=
  final.mem = source.mem ∧ ∀ r, AbiExitRegister target sp r → final.regs r = source.regs r

theorem CfgExitAgreement.refl (target : Target) (sp : U8) (m : MState) :
    CfgExitAgreement target sp m m := ⟨rfl, fun _ _ => rfl⟩

theorem CfgExitAgreement.trans {target sp source mid final}
    (first : CfgExitAgreement target sp source mid) (second : CfgExitAgreement target sp mid final) :
    CfgExitAgreement target sp source final :=
  ⟨second.1.trans first.1, fun r live => (second.2 r live).trans (first.2 r live)⟩

theorem AbiExitRegister.firstReturn (target : Target) (sp : U8) :
    AbiExitRegister target sp 0 := by
  cases target <;> refine .inr (.inr (.inr (.inr (.inl ?_))))
  · simp [mach.X86_REGS]
  · simp [mach.A64_REGS]
  · simp [mach.A64_REGS]

/-- A simulation from the function entry. Only paired PCs must simulate:
    an edge may take several steps, and an intermediate source PC may
    already be paired with the destination of a shortened target edge. -/
structure CfgSimulation (target : Target) (sp : U8)
    (source final : List mach.MachOp) (rel : MState → MState → Prop) : Prop where
  entry : ∀ m, m.pc = 0 → rel m m
  step : ∀ m n next, rel m n → FunctionStep target sp source m next →
    ∃ finish, Star (functionLTS target sp final) n [] finish ∧ rel next finish
  exit : ∀ m n op, rel m n → CfgExit op → source[m.pc]? = some op →
    ∃ finish, Star (functionLTS target sp final) n [] finish ∧
      final[finish.pc]? = some op ∧ CfgExitAgreement target sp m finish

/-- Existence of a simulation through all finite paths from PC zero. -/
def CfgRefines (target : Target) (sp : U8) (source final : List mach.MachOp) : Prop :=
  ∃ rel, CfgSimulation target sp source final rel

theorem CfgSimulation.trace {target sp source final rel}
    (sim : CfgSimulation target sp source final rel)
    {m n next : MState} {events}
    (run : Star (functionLTS target sp source) m events next) (paired : rel m n) :
    ∃ finish, Star (functionLTS target sp final) n events finish ∧ rel next finish := by
  apply Spec.Mach.Star.rec (L := functionLTS target sp source)
    (motive := fun a events b _ => ∀ n, rel a n →
      ∃ finish, Star (functionLTS target sp final) n events finish ∧ rel b finish) ?_ ?_ run n paired
  · exact fun _ n paired => ⟨n, .refl _, paired⟩
  · intro a b _ _ _ hs _ ih n paired
    obtain ⟨rfl, step⟩ := hs
    obtain ⟨mid, first, link⟩ := sim.step a n b paired step
    obtain ⟨finish, rest, last⟩ := ih mid link
    exact ⟨finish, first.trans rest, last⟩

theorem CfgRefines.refl (target : Target) (sp : U8) (code : List mach.MachOp) :
    CfgRefines target sp code code := by
  refine ⟨Eq, fun _ _ => rfl, ?_, ?_⟩
  · rintro _ _ next rfl step
    exact ⟨next, .single (e := none) ⟨rfl, step⟩, rfl⟩
  · intro m n _ paired _ atOp
    change m = n at paired
    subst n
    exact ⟨m, .refl _, atOp, .refl _ _ _⟩

theorem CfgRefines.trans {target sp source middle final}
    (first : CfgRefines target sp source middle) (second : CfgRefines target sp middle final) :
    CfgRefines target sp source final := by
  obtain ⟨r, first⟩ := first
  obtain ⟨s, second⟩ := second
  refine ⟨fun m n => ∃ k, r m k ∧ s k n, fun m entry =>
    ⟨m, first.entry m entry, second.entry m entry⟩, ?_, ?_⟩
  · rintro m n next ⟨k, left, right⟩ step
    obtain ⟨mid, run, link⟩ := first.step m k next left step
    obtain ⟨finish, replay, last⟩ := second.trace run right
    exact ⟨finish, replay, mid, link, last⟩
  · rintro m n op ⟨k, left, right⟩ exit atOp
    obtain ⟨mid, run, atMid, same⟩ := first.exit m k op left exit atOp
    obtain ⟨last, replay, link⟩ := second.trace run right
    obtain ⟨finish, close, atFinal, finishState⟩ := second.exit mid last op link exit atMid
    exact ⟨finish, replay.trans close, atFinal, same.trans finishState⟩

/-- Finite entry executions preserve the terminal opcode and the ABI
    observations at that boundary. -/
theorem CfgRefines.run {target sp source final}
    (refines : CfgRefines target sp source final) {m last : MState} {op : mach.MachOp}
    (entry : m.pc = 0) (path : Star (functionLTS target sp source) m [] last)
    (exit : CfgExit op) (atExit : source[last.pc]? = some op) :
    ∃ finish, Star (functionLTS target sp final) m [] finish ∧
      final[finish.pc]? = some op ∧ CfgExitAgreement target sp last finish := by
  obtain ⟨_, sim⟩ := refines
  obtain ⟨mid, steps, link⟩ := sim.trace path (sim.entry m entry)
  obtain ⟨finish, stop, opcode, same⟩ := sim.exit last mid op link exit atExit
  exact ⟨finish, steps.trans stop, opcode, same⟩

/-- One-row layouts are the special case with a fixed map on every PC. -/
theorem FinalLayout.toCfgRefines {source final map} {target : Target} {sp : U8}
    (layout : FinalLayout source final map) : CfgRefines target sp source final := by
  refine ⟨fun m n => n = m.goto (map m.pc), ?_, ?_, ?_⟩
  · intro m entry
    rw [entry, layout.entry, ← entry]
    cases m
    rfl
  · rintro m _ next rfl step
    exact ⟨next.goto (map next.pc), final_layout_trace layout
      (.single (e := none) ⟨rfl, step⟩), rfl⟩
  · rintro m _ op rfl exit atOp
    have instruction := layout.instruction m.pc op atOp
    refine ⟨m.goto (map m.pc), .refl _, ?_, ⟨rfl, fun _ _ => rfl⟩⟩
    cases exit with
    | ret => cases instruction with
      | keep found _ | stop found => exact found
    | trap => cases instruction with
      | keep found _ => exact found

/-- For every modeled invertible condition, the production negation
    flips a defined branch test (compare operands or a flag source). -/
theorem condition_negated {m : MState} {cc neg : mach.Cond} {b : Bool}
    (allowed : mach.peephole.cond_invertible cc = ok true)
    (negated : mach.negate_cond cc = ok neg) (test : m.condition cc = some b) :
    (m.condition neg) = some (!b) := by
  cases cc <;> simp [mach.peephole.cond_invertible, mach.negate_cond, bind_ok] at allowed negated
  all_goals subst neg
  all_goals cases flags : m.flags with
  | none =>
    cases hx : m.xflags with
    | none => simp [MState.condition, flags, hx] at test
    | some src =>
      simp only [MState.condition, flags, hx, Option.bind_some] at test ⊢
      cases src with
      | fcmp o =>
        cases o <;> simp only [BeamcProofs.Sim.FlagSrc.condition, BeamcProofs.Sim.F64.Comparison.condition] at test ⊢ <;>
          first | contradiction | (rw [← Option.some.inj test]; simp) | simp_all
      | _ =>
        simp only [BeamcProofs.Sim.FlagSrc.condition] at test ⊢
        first | contradiction | (rw [← Option.some.inj test]; simp)
  | some p =>
    rcases p with ⟨a, c⟩
    simp only [MState.condition, flags, Option.bind_some, cmpCond] at test ⊢
    first
    | contradiction
    | rw [← Option.some.inj test]
      simp [BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule, not_lt, not_le]

end BeamcProofs.Mach.SelectRefinement

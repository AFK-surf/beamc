import BeamcProofs.Sim.EndToEnd.ChargedReturnPaths
import BeamcProofs.Sim.EndToEnd.OptimizerEmittedCharged
import BeamcProofs.Sim.EndToEnd.OptimizerWitness

/-!
The folded BEAM program supplies the verified source run. The Mach fragment
and its selection are specified for this example. Both byte buffers come from
the extracted emitters. Termination is observed through the return ABI at the
selected boundary, and the rank covers quiet runs from the emitted entry.
-/

namespace BeamcProofs.Sim.EndToEnd.OptimizerChargedWitness

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Spec FullMachine
open Opt.FullPassSound (MachOpSelection)
open Opt.FullPassSound.ProductionDriverStages
open OptimizerWitness (arithVerified optimizerEntry sourceEntry foldedLayout returnAbi)

private abbrev referenceStep := SsaToMach.FullTrace.step arithConstRuntime arithFoldAfterFullSsa foldedLayout

private def returnsFrom : State Unit :=
  (optimizerEntry.withRegs (optimizerEntry.frame.regs.write 6 (.int 27))).advance

private def entryCPU (reg : U8) : MState := exampleMachine.set reg.val 2
private def valueCPU (reg : U8) : MState := ((entryCPU reg).set 0 27).adv
private def returnCPU (reg : U8) : MState := (machDebit reg 1#i32 (valueCPU reg)).adv

private def entryState (m : MState) : Prop := m.pc = 0 ∧ m.regs 0 = 0
private def returnState (m : MState) : Prop := m.pc = 3 ∧ m.regs 0 = 27

private theorem at_entry {reg : U8} (nonzero : reg.val ≠ 0) : entryState (entryCPU reg) := by
  exact ⟨rfl, by simp [entryCPU, exampleMachine, MState.set, Function.update, Ne.symm nonzero]⟩

private theorem at_return {reg : U8} (nonzero : reg.val ≠ 0) : returnState (returnCPU reg) := by
  exact ⟨rfl, by simp [returnCPU, valueCPU, machDebit, effOp, effAluRI, effAluRI3, MState.setFlags,
    MState.adv, MState.set, Function.update, Ne.symm nonzero]⟩

private theorem moved (reg : U8) :
    (machLTS (chargedReturnOps reg).val).step (entryCPU reg) none (valueCPU reg) :=
  ⟨rfl, .movRI (d := 0#u8) (imm := 27#u64) rfl (by unfold IsGpr; decide)⟩

private theorem debit_check {reg : U8} (nonzero : reg.val ≠ 0) :
    MachReduction (chargedReturnOps reg).val reg 1#i32 (valueCPU reg) false (returnCPU reg) := by
  refine ⟨by decide, by decide, rfl, ⟨0#u32, rfl, rfl⟩, ?_⟩
  have counter : (valueCPU reg).regs reg.val = 2 := by
    simp [valueCPU, entryCPU, MState.adv, MState.set, Function.update, nonzero]
  change cmpCond .Le ((valueCPU reg).regs reg.val) ((1#i32).bv.signExtend 64) = some false
  rw [counter]
  rfl

private theorem return_run {reg : U8} (tracked : IsGpr reg) (nonzero : reg.val ≠ 0) :
    Mach.Star (machLTS (chargedReturnOps reg).val) (entryCPU reg) [] (returnCPU reg) := by
  have sub : (machLTS (chargedReturnOps reg).val).step (valueCPU reg) none
      (machDebit reg 1#i32 (valueCPU reg)) := ⟨rfl, .aluRI (op := .Sub) rfl tracked⟩
  have branch : (machLTS (chargedReturnOps reg).val).step (machDebit reg 1#i32 (valueCPU reg)) none
      (returnCPU reg) := ⟨rfl, .jccNot (c := .Le) (l := 0#u32) rfl (debit_check nonzero).condition⟩
  exact .step (moved reg) (.step sub (.step branch (.refl _)))

private def returnSelection (reg : U8) (tracked : IsGpr reg) (nonzero : reg.val ≠ 0) :
    MachOpSelection (chargedReturnOps reg).val arithConstRuntime referenceStep where
  represents s m := (s = optimizerEntry ∧ entryState m.1) ∨ (s = returnsFrom ∧ returnState m.1)
  group m trace n := m.1 = entryCPU reg ∧ n.1 = returnCPU reg ∧ trace = []
  stops m trace final := returnState m.1 ∧ trace = [.evReturn (.int 27)] ∧ final = .returned (.int 27)
  groupPath m _ n group := by
    obtain ⟨first, last, rfl⟩ := group
    exact ⟨rfl, Subsingleton.elim _ _, first.symm ▸ last.symm ▸ return_run tracked nonzero⟩
  stopFinal _ _ _ stopped := by
    obtain ⟨_, rfl, rfl⟩ := stopped
    exact .inl ⟨.int 27, rfl, rfl⟩
  step _ _ _ _ related group := by
    obtain ⟨first, last, rfl⟩ := group
    rcases related with ⟨rfl, _⟩ | ⟨_, ready⟩
    · exact ⟨returnsFrom, [], by rw [referenceStep, SsaToMach.FullTrace.step_correct]; rfl,
        .inr ⟨rfl, last.symm ▸ at_return nonzero⟩, rfl⟩
    · rw [first] at ready
      exact ((by decide : (0 : Nat) ≠ 3) ready.1).elim
  finish _ _ _ _ related stopped := by
    obtain ⟨ready, rfl, rfl⟩ := stopped
    rcases related with ⟨_, entry⟩ | ⟨rfl, _⟩
    · exact ((by decide : (0 : Nat) ≠ 3) (entry.1.symm.trans ready.1)).elim
    · exact ⟨[.evReturn (.int 27)], by rw [referenceStep, SsaToMach.FullTrace.step_correct]; rfl, rfl⟩

private def returnGroups (reg : U8) (tracked : IsGpr reg) (nonzero : reg.val ≠ 0) :
    MachReductionGroups (returnSelection reg tracked nonzero) reg where
  index := 1
  cost := 1#i32
  positive := by decide
  split := by
    intro m n _ _ _ group
    have first : m = entryCPU reg := group.1
    have last : n = returnCPU reg := group.2.1
    refine ⟨valueCPU reg, ?_, ?_⟩
    · rw [first]
      exact star_one (moved reg)
    · rw [last]
      exact .check rfl (debit_check nonzero)

private theorem selectionLinks {S : Type} (value : S → BitVec 64) {agrees : MState → S → Prop}
    {reg : U8} {tracked : IsGpr reg} {nonzero : reg.val ≠ 0}
    (register : ∀ {m cpu}, agrees m cpu → (m.pc = 0 ∨ m.pc = 3) → value cpu = m.regs 0) :
    SelectionABI (returnSelection reg tracked nonzero) (returnAbi value) agrees := by
  have sameReg {a b : MState} {cpu : S} (left : agrees a cpu) (right : agrees b cpu)
      (atLeft : a.pc = 0 ∨ a.pc = 3) (atRight : b.pc = 0 ∨ b.pc = 3) : a.regs 0 = b.regs 0 :=
    (register left atLeft).symm.trans (register right atRight)
  constructor
  · intro a b _ _ _ _ _ before after group _ related
    have first : b = entryCPU reg := group.1
    have entry : entryState b := first.symm ▸ at_entry nonzero
    rcases related with ⟨source, _⟩ | ⟨_, stopped⟩
    · exact .inl ⟨source, entry⟩
    · have zero := stopped.2.symm.trans ((sameReg before after (.inr stopped.1) (.inl entry.1)).trans entry.2)
      exact ((by decide : (27#64 : BitVec 64) ≠ 0) zero).elim
  · intro a b _ _ _ _ before after stopped _ related
    have done : returnState b := stopped.1
    rcases related with ⟨_, entry⟩ | ⟨returns, _⟩
    · have zero := entry.2.symm.trans ((sameReg before after (.inl entry.1) (.inr done.1)).trans done.2)
      exact ((by decide : (0#64 : BitVec 64) ≠ 27) zero).elim
    · exact .inr ⟨returns, done⟩
  · intro _ _ _ _ matching stopped
    obtain ⟨done, _, result⟩ := stopped
    cases result
    exact ⟨(register matching (.inr done.1)).trans done.2, rfl⟩
  · intro _ _ _ _ _ stopped
    cases stopped.2.2

private theorem op_index {reg : U8} {i : Nat} {op : mach.MachOp}
    (found : (chargedReturnOps reg).val[i]? = some op) :
    (i = 0 ∧ op = .MovRI 0#u8 27#u64) ∨ (i = 1 ∧ op = .AluRI .Sub reg 1#i32) ∨
    (i = 2 ∧ op = .Jcc .Le 0#u32) ∨ (i = 3 ∧ op = .Jmp 0#u32) ∨ (i = 4 ∧ op = .Label 0#u32) := by
  have inside : i < 5 := getSome_lt found
  interval_cases i <;> simpa [chargedReturnOps] using found.symm

private theorem label_index {reg : U8} {i : Nat} {label : U32}
    (found : LabelAt (chargedReturnOps reg).val label i) : i = 4 ∧ label = 0#u32 := by
  rcases op_index found with ⟨_, absurd⟩ | ⟨_, absurd⟩ | ⟨_, absurd⟩ | ⟨_, absurd⟩ | ⟨rfl, placed⟩
  all_goals first | cases absurd | exact ⟨rfl, mach.MachOp.Label.inj placed⟩

private theorem returnLabels (reg : U8) : LocalLabels (chargedReturnOps reg).val 1 := by
  constructor
  · intro _ _ located
    rw [(label_index located).2]
    decide
  · intro _ _ _ a b
    exact (label_index a).1.trans (label_index b).1.symm
  · intro _ condition _ located
    cases condition <;>
      rcases op_index located with ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, eq⟩ <;>
      first | cases eq; exact ⟨4, rfl⟩ | cases eq

private theorem fragmentsX86 (i : Nat) (op : mach.MachOp)
    (found : (chargedReturnOps 14#u8).val[i]? = some op) : FragX86 op := by
  rcases op_index found with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · change 0 < 16; decide
  · change 14 < 16; decide
  · exact .inr (fun _ _ => rfl)
  · trivial
  · trivial

private theorem fragmentsA64 (i : Nat) (op : mach.MachOp)
    (found : (chargedReturnOps 27#u8).val[i]? = some op) : FragA64 op := by
  rcases op_index found with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · unfold FragA64 A64Reg; decide
  · unfold FragA64 A64Reg; decide
  · exact .inr (fun _ _ => rfl)
  · trivial
  · trivial

private theorem a64_after_phase {code address pending}
    (layout : A64Layout (chargedReturnOps 27#u8).val code address pending) : pending 3 = none := by
  have branch : (chargedReturnOps 27#u8).val[2]? = some (.Jcc .Le 0#u32) := rfl
  exact (layout.jcc 2 .Le 0#u32 branch).2.1

private theorem termination {I : Mach.LTS} {reds : RedsBackend I.St} {costs : Nat → Option Nat}
    {reg : U8} {tracked : IsGpr reg} {nonzero : reg.val ≠ 0} {abi : EventABI I.St Unit}
    {agrees : MState → I.St → Prop} {native : TraceSelection I abi arithConstRuntime reds costs referenceStep}
    (coverage : EmitsChargedSelection (returnSelection reg tracked nonzero) agrees native)
    {initial : I.St} (matched : agrees (entryCPU reg) initial) :
    ∃ events, SelectedTermination native.group native.stops ⟨initial, ()⟩ events (.returned (.int 27)) := by
  obtain ⟨last, trace, group, matching⟩ := coverage.group (m := entryCPU reg) (n := returnCPU reg)
    (w := ()) (w' := ()) (trace := []) ⟨rfl, rfl, rfl⟩ matched
  have stop := coverage.stop (w := ()) (trace := [.evReturn (.int 27)]) (final := .returned (.int 27))
    ⟨at_return nonzero, rfl, rfl⟩ matching
  exact ⟨trace ++ [.evReturn (.int 27)], .step group (.finish stop)⟩

private theorem x86_exact_return {out e}
    (emitted : encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (chargedReturnOps 14#u8) 1#u32 0#usize 0#u32 =
      ok (out, e)) : e.buf.val = x86ReturnCode := by
  have projected : (do
      let (o, r) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (chargedReturnOps 14#u8) 1#u32 0#usize 0#u32
      ok (o.bad, r.buf.val)) = ok (out.bad, e.buf.val) := by rw [emitted, bind_ok]; rfl
  exact (Prod.mk.inj (ok_injective (projected.symm.trans x86_emits_return))).2

private theorem a64_exact_return {out e}
    (emitted : encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (chargedReturnOps 27#u8) 1#u32 0#usize 0#u32 =
      ok (out, e)) : e.buf.val = a64ReturnCode := by
  have projected : (do
      let (o, r) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (chargedReturnOps 27#u8) 1#u32 0#usize 0#u32
      ok (o.bad, r.buf.val)) = ok (out.bad, e.buf.val) := by rw [emitted, bind_ok]; rfl
  exact (Prod.mk.inj (ok_injective (projected.symm.trans a64_emits_return))).2

private theorem decoded : BeamToSsa.ByteProgram arithConstLinkage arithConstBytes arithConstFullBeam :=
  ⟨arithConstBeamModule, arithConstBytes_decode, arithConstBeamModule_representable⟩

private abbrev x86ReturnSelection := returnSelection 14#u8 (by unfold IsGpr; decide) (by decide)
private abbrev a64ReturnSelection := returnSelection 27#u8 (by unfold IsGpr; decide) (by decide)
private def x86Groups := returnGroups 14#u8 (by unfold IsGpr; decide) (by decide)
private def a64Groups := returnGroups 27#u8 (by unfold IsGpr; decide) (by decide)

private theorem x86_prefix {out e address}
    (emitted : encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (chargedReturnOps 14#u8) 1#u32 0#usize 0#u32 =
      ok (out, e))
    (layout : X86Layout (chargedReturnOps 14#u8).val e.buf.val address) (origin : address 0 = 0) :
    x86Groups.prefixesQuiet (I := x86LTS e.buf.val) (x86RedsBackend e.buf.val) address (X86Match address) := by
  have bytes := x86_exact_return emitted
  rw [bytes] at layout ⊢
  have charged := x86_return_debit_address layout
  intro m _ _ _ _ first last group initial ready
  have entry : m = entryCPU 14#u8 := group.1
  have start : first.pc = 0 := initial.1.trans (by rw [entry]; exact origin)
  have arrive : last.pc = 5 := (show last.pc = address 1 from ready.1).trans charged
  change QuietPrefix X86St.pc (fun pc => if pc = address 1 then some 1 else none) first last
  rw [charged]
  exact charged_return_prefix_quiet (I := x86LTS x86ReturnCode) (inside := x86ReturnPCs)
    X86St.pc x86_return_advances (start.symm ▸ (by decide : x86ReturnPCs 0)) 5 arrive

private theorem a64_prefix {out e address pending}
    (emitted : encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (chargedReturnOps 27#u8) 1#u32 0#usize 0#u32 =
      ok (out, e))
    (layout : A64Layout (chargedReturnOps 27#u8).val e.buf.val address pending) (origin : address 0 = 0) :
    a64Groups.prefixesQuiet (I := a64LTS e.buf.val) (a64RedsBackend e.buf.val) address (A64FusedMatch address pending) := by
  have bytes := a64_exact_return emitted
  rw [bytes] at layout ⊢
  have charged := a64_return_debit_address layout
  intro m _ _ _ _ first last group initial ready
  have entry : m = entryCPU 27#u8 := group.1
  have start : first.pc = 0 := initial.1.trans (by rw [entry]; exact origin)
  have arrive : last.pc = 4 := (show last.pc = address 1 from ready.1).trans charged
  change QuietPrefix A64St.pc (fun pc => if pc = address 1 then some 1 else none) first last
  rw [charged]
  exact charged_return_prefix_quiet (I := a64LTS a64ReturnCode) (inside := a64ReturnPCs)
    A64St.pc a64_return_advances (start.symm ▸ (by decide : a64ReturnPCs 0)) 4 arrive

/-- The real x86-64 emitter produces a path that writes 27 and debits `r14`.
The native return is replayed by the source, and the reachable bytes give
an unconditional quiet-step bound for runs from this entry. -/
theorem x86_charged_return :
    ∃ out e address, ∃ native : TraceSelection (x86LTS e.buf.val) (returnAbi (·.r 0)) arithConstRuntime
        (x86RedsBackend e.buf.val) (x86Groups.costs address) referenceStep,
      encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (chargedReturnOps 14#u8) 1#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧ e.buf.val = x86ReturnCode ∧ address 1 = 5 ∧
      SelectedBeamRefinement native ⟨x86Init address (entryCPU 14#u8), ()⟩
        arithConstLinkage arithConstBytes arithConstFullBeam sourceEntry ∧
      (∃ events, SelectedTermination native.group native.stops ⟨x86Init address (entryCPU 14#u8), ()⟩
        events (.returned (.int 27))) ∧
      ∀ {n trace last}, EventReductionRun (x86RedsBackend e.buf.val) (x86Groups.costs address)
        n (x86Init address (entryCPU 14#u8)) trace last → Event.evYield ∉ trace →
        n ≤ 62 ∧ ∃ instructions, instructions ≤ 2 * n ∧
          InstructionRun (x86LTS e.buf.val) instructions (x86Init address (entryCPU 14#u8)) last := by
  have nonzero : (14#u8).val ≠ 0 := by decide
  obtain ⟨out, e, address, native, emitted, valid, origin, layout, covers, sound, _⟩ :=
    beam_opt_to_x86_emitted_charged_refines decoded arithVerified ⟨alloc.vec.Vec.new _⟩ (chargedReturnOps 14#u8)
      1#u32 0#usize 0#u32 fragmentsX86 (returnLabels _) (by change 50 < U32.max; scalar_tac) (by decide)
      (returnAbi (·.r 0)) foldedLayout x86ReturnSelection x86Groups (entryCPU 14#u8) rfl rfl (.inl ⟨rfl, at_entry nonzero⟩)
      (fun address => selectionLinks (fun s : X86St => s.r 0) (agrees := X86Match address)
        (fun h _ => h.2.1 0 (.inl (by decide)))) (fun _ _ _ => x86_prefix)
  have bytes := x86_exact_return emitted
  have site : address 1 = 5 := x86_return_debit_address (bytes ▸ layout)
  have startIn : x86ReturnPCs (x86Init address (entryCPU 14#u8)).pc := by rw [origin]; decide
  refine ⟨out, e, address, native, emitted, valid, bytes, site, sound,
    termination covers (x86Init_match _ _ rfl), ?_⟩
  intro n trace last run quiet
  rw [bytes] at run ⊢
  exact advancing_code_preemption (I := x86LTS x86ReturnCode) (reds := x86RedsBackend x86ReturnCode)
    (inside := x86ReturnPCs) (limit := 20) (by intro p hp; simp [x86ReturnPCs] at hp; omega)
    x86_return_advances (x86Groups.costs_pos address)
    (by rintro _ _ ⟨bs, op, fetched, decoded, _, executed⟩; exact x86_step fetched decoded executed)
    (fun _ _ _ => x86_reduction_steps) run startIn quiet

/-- The AArch64 counterpart executes the actual `x27` debit and returns 27.
Its bounded run refers to the local graph of the actual emitted bytes. -/
theorem a64_charged_return :
    ∃ out e address, ∃ native : TraceSelection (a64LTS e.buf.val) (returnAbi (·.x 0)) arithConstRuntime
        (a64RedsBackend e.buf.val) (a64Groups.costs address) referenceStep,
      encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (chargedReturnOps 27#u8) 1#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧ e.buf.val = a64ReturnCode ∧ address 1 = 4 ∧
      SelectedBeamRefinement native ⟨a64Init address (entryCPU 27#u8), ()⟩
        arithConstLinkage arithConstBytes arithConstFullBeam sourceEntry ∧
      (∃ events, SelectedTermination native.group native.stops ⟨a64Init address (entryCPU 27#u8), ()⟩
        events (.returned (.int 27))) ∧
      ∀ {n trace last}, EventReductionRun (a64RedsBackend e.buf.val) (a64Groups.costs address)
        n (a64Init address (entryCPU 27#u8)) trace last → Event.evYield ∉ trace →
        n ≤ 50 ∧ ∃ instructions, instructions ≤ 2 * n ∧
          InstructionRun (a64LTS e.buf.val) instructions (a64Init address (entryCPU 27#u8)) last := by
  have nonzero : (27#u8).val ≠ 0 := by decide
  have links : ∀ code address pending, A64Layout (chargedReturnOps 27#u8).val code address pending →
      pending 0 = none → pending (chargedReturnOps 27#u8).val.length = none →
      SelectionABI a64ReturnSelection (returnAbi (·.x 0)) (A64FusedMatch address pending) := by
    intro _ _ pending placed before _
    apply selectionLinks (fun s : A64St => s.x 0)
    intro m _ matched here
    have noMove : pending m.pc = none := here.elim (fun atPc => atPc.symm ▸ before)
      (fun atPc => atPc.symm ▸ a64_after_phase placed)
    exact ((a64_fused_match_boundary noMove).mp matched).2.1 0 (.inl (by unfold A64Reg; decide))
  obtain ⟨out, e, address, pending, native, emitted, valid, origin, pendingStart, _, layout, covers, sound, _⟩ :=
    beam_opt_to_a64_emitted_charged_refines decoded arithVerified ⟨alloc.vec.Vec.new _⟩ (chargedReturnOps 27#u8)
      1#u32 0#usize 0#u32 fragmentsA64 (returnLabels _) (by change 100 < U32.max; scalar_tac) (by decide)
      (returnAbi (·.x 0)) foldedLayout a64ReturnSelection a64Groups (entryCPU 27#u8) rfl rfl (.inl ⟨rfl, at_entry nonzero⟩) links
      (fun _ _ _ => a64_return_phase) (fun _ _ _ _ => a64_prefix)
  have bytes := a64_exact_return emitted
  have site : address 1 = 4 := a64_return_debit_address (bytes ▸ layout)
  have startIn : a64ReturnPCs (a64Init address (entryCPU 27#u8)).pc := by rw [origin]; decide
  refine ⟨out, e, address, native, emitted, valid, bytes, site, sound,
    termination covers ((a64_fused_match_boundary pendingStart).mpr (a64Init_match _ _ rfl)), ?_⟩
  intro n trace last run quiet
  rw [bytes] at run ⊢
  exact advancing_code_preemption (I := a64LTS a64ReturnCode) (reds := a64RedsBackend a64ReturnCode)
    (inside := a64ReturnPCs) (limit := 16) (by intro p hp; simp [a64ReturnPCs] at hp; omega)
    a64_return_advances (a64Groups.costs_pos address)
    (by rintro _ _ ⟨word, op, fetched, decoded, _, executed⟩; exact a64_step fetched decoded executed)
    (fun _ _ _ => a64_reduction_steps) run startIn quiet

end BeamcProofs.Sim.EndToEnd.OptimizerChargedWitness

import BeamcProofs.Sim.F0.Witness

/-!
# F0: the hop over a runtime where messages arrive (`F0-ARRIVAL-WITNESS`)

The `module_info/0` witness (`Witness.lean`) instantiates `f0_hop` under `Runtime.OneProcess`
(nothing ever arrives). Since F2 step 5 the hop's premise is only `Runtime.ArrivalsOk` (fetch
locality of the admitted BIF requests), and `MachRel.ahead` lets the machine fetch messages ahead
of the source. Here the same boot state `s0` is related to the same source state under
`runtimeArrive`, a runtime whose every fetch delivers one message: the hop is instantiated over a
run in which a message does arrive.

The run takes the reduction check's cold path at once: `s0`'s reductions register is `0`
(`s0_reds`), so `RedsCheck 1` branches to the `cold_yield` fragment, whose `CallRt Yield` row
fetches (`RowSat`'s signal clause, `Runtime.Fetches`), and `runtimeArrive` delivers a message
there (`runtimeArrive_delivers`): the arrival lands in the machine mailbox and in `MachRel.ahead`'s
pending list, the path `RedsCold` proves.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.Witness

open beamc_core BeamcProofs.Spec FullMachine BeamcProofs.Top BeamcCore.Opt
open MachEv MachRel BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.AbiWitness
open BeamcProofs.Opt.FullPassSound (Segment)

/-- A runtime of one process in a world that does not change, where every fetch delivers one
ordinary message (`nil`); BIFs answer `[]` without reading the world. -/
def runtimeArrive : Runtime Unit where
  atoms := ⟨0, 0⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif w _ := (.returned .nil, w)
  send w _ _ _ := (.returned .nil, w)
  fetch w _ := ({ messages := [(false, .nil)] }, w)

/-- Every fetch delivers a message. -/
theorem runtimeArrive_delivers (pid : EntityId) :
    (runtimeArrive.fetch () pid).1.messages = [(false, .nil)] := rfl

/-- So `runtimeArrive` is not a one-process runtime. -/
theorem runtimeArrive_not_oneProcess : ¬ runtimeArrive.OneProcess := fun one => by
  have h := congrArg (fun r => r.1.messages) (one.1 () ⟨0, 0, 0, 0⟩)
  simp [runtimeArrive] at h

/-- The hop's premise holds of it, for every admission set. -/
theorem runtimeArrive_arrivalsOk {admitted : Nat → Nat → Nat → Prop} :
    runtimeArrive.ArrivalsOk admitted where
  exitFetched _ _ _ h := by cases h
  exitKept _ _ := rfl
  bifKeepsExit _ _ _ _ _ _ := rfl
  sendKeepsExit _ _ _ _ := rfl
  fetchLocal := by
    intro pid w w' msgs callerMod modAtom funAtom args _ _
    unfold Runtime.bifStep
    cases hp : pureOutcome runtimeArrive.atomNames modAtom funAtom args <;> rfl

/-- `s0` starts with no reductions left: the first `RedsCheck` takes the `cold_yield` path. -/
theorem s0_reds : s0.m.regs Arch.x86.redsReg = 0 := rfl

/-- `runtimeArrive` names no atom (`atomNames = []`), so no request is `erlang:apply/2,3` to it. -/
theorem runtimeArrive_applyFree : F0ApplyFree runtimeArrive prog0 := fun _ _ _ _ => rfl

theorem runtimeArrive_exportsFree : ExportsApplyFree runtimeArrive code0 := fun _ _ _ _ _ => rfl

/-- **The hop for `module_info/0` over a runtime where messages arrive**: the same relation as
`f0_hop_module_info0`, under `runtimeArrive` (`ArrivalsOk`, not `OneProcess`). -/
theorem f0_hop_module_info0_arrive (hv : HeapViewWriteOutside) (functional : FullReprFunctional)
    (notNonValue : FullReprNotNonValue) :
    ∃ hop : RankedSimulationRel (MachEvStep Arch.x86 abi0 prog0 (tbl0 Unit) runtimeArrive)
        (MachEv.Ends Arch.x86 abi0 prog0 (tbl0 Unit))
        (stepEdge (resumeStep (FullSsa.step runtimeArrive code0)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtimeArrive code0)))),
      hop.related s0 (State.initial ⟨fc0.modAtom, fc0.base⟩ process0 []) [] ∧
      ∀ {m s owed}, hop.related m s owed → MachEv.Guard Arch.x86 abi0 prog0 (tbl0 Unit) m :=
  f0_hop (hopOk0 hv functional notNonValue) runtimeArrive_applyFree runtimeArrive_exportsFree (frameEnterTotal_x86 frameFits0)
    (init0 (runtime := runtimeArrive)).1 (init0 (runtime := runtimeArrive)).2.2
    (init0 (runtime := runtimeArrive)).2.1 runtimeArrive_arrivalsOk (safe0 runtimeArrive)

/-! ## The yield row with one arrival -/

section YieldArrive
variable {W : Type}

/-- The word of `nil` (`termNil`), the message `runtimeArrive` delivers. -/
abbrev nilW : BitVec 64 := BitVec.ofNat 64 termNil.toNat

/-- The yield's successor with one arrival: the call's next op, the registers and memory as they
were, and the fetched message's word appended to the mailbox on the ordinary lane. -/
def yieldArrive (prog : Prog) (s : MachEv.State W) : MachEv.State W :=
  { s with
    m := { s.m with pc := s.m.pc + 1, flags := none, mulOverflow := none, xflags := none,
                    env := prog.consts s.func }
    proc := { s.proc with mbox := s.proc.mbox.arrive [nilW] [false] } }

theorem yieldArrive_mailbox (prog : Prog) (s : MachEv.State W) :
    (yieldArrive prog s).proc.mailbox = s.proc.mailbox ++ [nilW] := by
  simp [yieldArrive, MailboxW.arrive, MailboxW.enqueue, MailboxW.words]

/-- **The `Yield` row admits a successor where a message arrives**: whenever the runtime's fetch
from the calling state's world delivers one `nil` and keeps the world, `yieldArrive` is a `RowSat`
successor of the call under `CallRt Yield`'s row, with the trace `[evYield]`: the row's signal
clause is that one fetch, its message lands in the mailbox, nothing else moves. -/
theorem yield_arrive_rowSat {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (s : MachEv.State W)
    (running : s.outcome = .running)
    (hf : runtime.Drains s.proc.pid s.proc.world { messages := [(false, .nil)] } s.proc.world)
    (live : ∀ ms, runtime.expired s.proc.world s.proc.pid ms = false) :
    RowSat arch abi prog runtime (abiTable (W := W) arch thunkOf unpack exportOf).signals
      ((abiTable (W := W) arch thunkOf unpack exportOf).row (.rt .Yield)) s [.evYield]
      (yieldArrive prog s) := by
  have hmail := yieldArrive_mailbox prog s
  have wk : ∀ (h : HeapView) (ws : List (BitVec 64)), WordsKeep h h ws ws :=
    fun _ _ => ⟨le_refl _, fun _ w _ hi hv => ⟨w, hi, hv⟩⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, running, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun _ h => absurd h List.not_mem_nil, ?_⟩
  refine ⟨fun _ _ _ => Or.inl rfl, ?_⟩
  refine ⟨fun _ _ _ _ => Or.inr (Or.inl rfl), ?_, ?_⟩
  · rw [if_pos (show ((abiTable (W := W) arch thunkOf unpack exportOf).row (.rt .Yield)).collects = true from rfl)]
    refine ⟨fun _ => ⟨fun _ _ _ h => h, ?_, wk _ _, wk _ _, wk _ _, fun _ _ _ h => h⟩,
      fun _ => ⟨id, fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
    refine ⟨by rw [hmail]; simp, fun i w v hi hv => ⟨w, ?_, hv⟩⟩
    rw [hmail, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
    exact hi
  refine ⟨s.proc.world, ⟨rfl, rfl⟩, ?_, ⟨rfl, Or.inl rfl, fun _ h => h⟩, id, fun _ => id, fun _ => id,
    fun _ _ _ _ => Or.inl rfl, fun h => h.1, id, id⟩
  · rw [if_pos ⟨rfl, rfl⟩]
    refine ⟨_, _, .fetch hf live (.done _), ?_, ?_, ?_, ?_⟩
    · rw [hmail, List.drop_left]
      exact List.Forall₂.cons fullRepr_nil List.Forall₂.nil
    · rw [hmail]; simp
    · rw [hmail, List.drop_left]; rfl
    · show s.proc.pendingExit = _
      cases s.proc.pendingExit <;> rfl

end YieldArrive

/-! ## The receive rows have successors: a message found, a wait that times out

Both in `Runtime.expiryWitness`, the runtime whose world counts its requests. -/

/-- From world 5 the row's fetch brings a message (world 6) and the look finds it (world 7). -/
theorem recvPeek_finds (arch : Arch) (abi : Abi) (prog : Prog) {s : MachEv.State Nat}
    (world : s.proc.world = 5) (empty : s.proc.mbox = {}) (alive : s.proc.pendingExit = none) :
    ∃ s', RowSem.holds arch abi prog Runtime.expiryWitness .recvPeek s [] 7 s' ∧
      s'.m.regs arch.retReg = nilW := by
  let found := s.proc.mbox.arrive [nilW] [false]
  refine ⟨{ s with
    m := { s.m with regs := Function.update s.m.regs arch.retReg nilW }
    proc := { s.proc with mbox := found.setPeeked found.peek } }, ?_, Function.update_self ..⟩
  refine ⟨[(false, .nil)], none, [nilW], 6, ?_, rfl, .cons fullRepr_nil .nil, rfl, ?_, ?_, rfl, ?_⟩
  · rw [world]
    exact .fetch (f := { messages := [(false, .nil)] }) (msgs := []) (exit := none) (w₁ := 6)
      ⟨rfl, rfl⟩ (fun _ => rfl) (.done 6)
  · show s.proc.pendingExit = _
    rw [alive]; rfl
  · intro _; rw [alive]; rfl
  · refine (Function.update_self ..).trans ?_
    rw [empty]; rfl

/-- From world 3 the poll's own fetch leaves world 4, where a timeout of 5 ms has run out. -/
theorem recvWait_timesOut (arch : Arch) (abi : Abi) (prog : Prog) {s : MachEv.State Nat}
    (world : s.proc.world = 3) (empty : s.proc.mbox = {}) (alive : s.proc.pendingExit = none)
    (timeout : FullRepr (heapView arch prog s) (arch.arg s.m 1) (.int 5)) :
    ∃ s', RowSem.holds arch abi prog Runtime.expiryWitness .recvWait s [.evYield] 4 s' ∧
      s'.m.regs arch.retReg = 1 := by
  refine ⟨{ s with
    m := { s.m with pc := s.m.pc + 1, regs := Function.update s.m.regs arch.retReg 1 }
    proc := { s.proc with mbox := s.proc.mbox.reset } }, ?_, Function.update_self ..⟩
  refine ⟨some 5, .inr (.inl ⟨.int 5, timeout, .inl rfl⟩), [], 3, {}, [], ?_, ⟨rfl, rfl⟩, .nil, ?_,
    rfl, ?_⟩
  · rw [world]; exact .done 3
  · rw [alive]; rfl
  · dsimp only
    rw [if_neg (by decide), if_neg (by
      intro h
      have some_ := h.2
      simp [empty, MailboxW.peek] at some_)]
    exact ⟨rfl, .inl ⟨5, rfl, rfl, rfl, rfl, Function.update_self ..⟩⟩

/-! ## The run: from `s0` to the yield, and a message arrives there -/

/-- After `FrameEnter 8`: SP down by 8, nothing else (no saved CSR, `saved_csr_mask = 0`). -/
def am1 : MState :=
  { s0.m with pc := 1, regs := Function.update s0.m.regs 4 (s0.m.regs 4 - BitVec.ofNat 64 8) }
def as1 : MachEv.State Unit := { s0 with m := am1, entered := true }
/-- After `AluRI Sub r14 1`. -/
def am2 : MState := (am1.alu .Sub 14 (am1.regs 14) ((1#i32).bv.signExtend 64)).adv
def as2 : MachEv.State Unit := { as1 with m := am2 }
/-- After `Jcc Le 5`, taken (reductions exhausted): the cold label at op 13. -/
def am3 : MState := am2.goto 13
def as3 : MachEv.State Unit := { as1 with m := am3 }
/-- After the cold `Label 5`. -/
def am4 : MState := am3.adv
def as4 : MachEv.State Unit := { as1 with m := am4 }
/-- After `MovRR r7 r15` (the yield thunk's `ctx` argument). -/
def am5 : MState := (am4.set 7 (am4.regs 15)).adv
def as5 : MachEv.State Unit := { as1 with m := am5 }

theorem hops0 : prog0.funcs[0]? = some ops0 := rfl

/-- **`F0-ARRIVAL-WITNESS`**: under `runtimeArrive`, the run from `s0` takes `FrameEnter`, the
reduction check's taken branch (no reductions left), the cold label and the `ctx` move, and reaches
`CallRt Yield`, whose row fetches and a message arrives: the successor's mailbox is `s0`'s with the
fetched `nil` appended. Every edge is a `MachEvStep` of the table `f0_hop_module_info0_arrive`
simulates. -/
theorem arrive_run :
    MachEvStep Arch.x86 abi0 prog0 (tbl0 Unit) runtimeArrive s0 [] as1 ∧
    MachEvStep Arch.x86 abi0 prog0 (tbl0 Unit) runtimeArrive as1 [] as2 ∧
    MachEvStep Arch.x86 abi0 prog0 (tbl0 Unit) runtimeArrive as2 [] as3 ∧
    MachEvStep Arch.x86 abi0 prog0 (tbl0 Unit) runtimeArrive as3 [] as4 ∧
    MachEvStep Arch.x86 abi0 prog0 (tbl0 Unit) runtimeArrive as4 [] as5 ∧
    MachEvStep Arch.x86 abi0 prog0 (tbl0 Unit) runtimeArrive as5 [.evYield]
      (yieldArrive prog0 as5) ∧
    (yieldArrive prog0 as5).proc.mailbox = s0.proc.mailbox ++ [nilW] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, yieldArrive_mailbox prog0 as5⟩
  · refine .frameEnter (frame := 8#u32) rfl rfl (by decide) (by decide) ?_
    have hsv : (prog0.saved Arch.x86 s0.func).length = 0 := rfl
    refine ⟨rfl, fun r hr => Function.update_of_ne hr _ _, fun k hk => ?_, fun _ _ h => ?_,
      fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
    · omega
    · cases h
  · exact .localOp rfl hops0 (.aluRI (op := .Sub) (d := 14#u8) (imm := 1#i32) rfl (by unfold IsGpr; decide)) rfl
  · exact .localOp rfl hops0 (.jccTaken (c := .Le) (l := 5#u32) (k := 13) rfl (by decide) rfl) rfl
  · exact .localOp rfl hops0 (.label (l := 5#u32) rfl) rfl
  · exact .localOp rfl hops0 (.movRR (d := 7#u8) (s := 15#u8) rfl (by unfold IsGpr; decide) (by unfold IsGpr; decide)) rfl
  · refine .rtCall rfl rfl ?_ (yield_arrive_rowSat as5 rfl ⟨rfl, rfl⟩ fun _ => rfl)
    refine ⟨by decide, by decide, by decide, rfl, .inl rfl, fun _ => ⟨rfl, ?_⟩⟩
    intro fr hfr
    cases hfr

/-- **The hop exercised over the arrival** (Fable's P2 on #2002): replaying
`f0_hop_module_info0_arrive`'s relation along `arrive_run` reaches a state related to the yield's
successor `yieldArrive prog0 as5`, whose mailbox holds the fetched message. The relation holds at a
machine state with a message the source has not seen (`MachRel.ahead`'s pending path), as a stated
theorem rather than an inference from the simulation. -/
theorem arrive_related (hv : HeapViewWriteOutside) (functional : FullReprFunctional)
    (notNonValue : FullReprNotNonValue) :
    ∃ hop : RankedSimulationRel (MachEvStep Arch.x86 abi0 prog0 (tbl0 Unit) runtimeArrive)
        (MachEv.Ends Arch.x86 abi0 prog0 (tbl0 Unit))
        (stepEdge (resumeStep (FullSsa.step runtimeArrive code0)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtimeArrive code0)))),
      hop.related s0 (State.initial ⟨fc0.modAtom, fc0.base⟩ process0 []) [] ∧
      ∃ x owed, hop.related (yieldArrive prog0 as5) x owed ∧
        (yieldArrive prog0 as5).proc.mailbox = s0.proc.mailbox ++ [nilW] := by
  obtain ⟨hop, h0, -⟩ := f0_hop_module_info0_arrive hv functional notNonValue
  obtain ⟨e1, e2, e3, e4, e5, e6, hm⟩ := arrive_run
  obtain ⟨_, _, x, owed, -, rel, -⟩ :=
    hop.replay (.cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 (.nil _))))))) h0
  exact ⟨hop, h0, x, owed, rel, hm⟩

end BeamcProofs.Sim.F0.Witness

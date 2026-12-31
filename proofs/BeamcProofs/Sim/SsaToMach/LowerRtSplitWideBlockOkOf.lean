/-
L1 Ext port: `Scrub.BlockOk` from three uniform facts about a row: every operand it reads is clean,
every slot it writes (results, return slots, edge parameters) is clean, every local successor is on
the same side of the placement, and every local call into the placement passes no more values than
the first fresh slot.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideScrub
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideTargets
import BeamcProofs.Opt.FullPassSound.Layout

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.BlockOkOf

open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.FullPassSound (controlOperands extOperands)
open BeamcProofs.Opt.FullPassSound.Compaction (blockOperands)
open BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Targets (termTargets localTargets)
open BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Scrub

/-- Every slot a terminator writes: return slots of a call, edge parameters, the landing slots. -/
def termAllWrites : Term → List Nat
  | .condBr _ yes no => (yes.arguments ++ no.arguments).map Prod.fst
  | .landingPad _ | .finishCatch _ => [0, 1, 2]
  | .callDirect _ _ mode | .callWorker _ _ _ mode | .callImport _ _ _ mode
  | .callClosure _ _ mode | .callApply _ _ _ mode => mode.writes
  | _ => []

/-- Every slot a row writes on any of its exits. -/
def allWrites : Block → List Nat
  | .prim b => b.replacements
  | .control t => termAllWrites t
  | .ext (.primitive _ _ writes _) | .ext (.landing _ writes) | .ext (.caughtPrimitive _ _ writes _)
  | .ext (.nifStart _ _ _ _ writes _) => writes
  | .ext (.caughtCall call _) => termAllWrites call
  | .ext (.select _ _ cases fallback) =>
      (fallback :: cases.map Prod.snd).flatMap fun edge => edge.arguments.map Prod.fst
  | .ext (.recvPeek message flag) => [message, flag]
  | .ext (.recvWait _ _ resume) | .ext (.recvWaitForever resume) => resume.arguments.map Prod.fst

/-- Local calls of a terminator: entry row and number of values passed. -/
def termCalls : Term → List (Nat × Nat)
  | .callDirect t args _ | .callWorker t _ args _ | .reenterLocal t args => [(t, args.length)]
  | _ => []

def blockCalls : Block → List (Nat × Nat)
  | .control t => termCalls t
  | .ext (.caughtCall call _) => termCalls call
  | _ => []

variable {World : Type} {In : FullMachine.Point → Prop} {F : Nat → Prop}

theorem termOk_of {s : State World} {t : Term}
    (reads : ∀ o ∈ controlOperands t, CleanOp (In := In) (F := F) s.frame.point o)
    (writes : ∀ d ∈ termAllWrites t, Clean (In := In) (F := F) s.frame.point d)
    (targets : ∀ x ∈ termTargets s.frame.point.pc t,
      Same (In := In) s.frame.point { s.frame.point with pc := x })
    (calls : ∀ e ∈ termCalls t, ∀ r, In ⟨s.currentModule, e.1⟩ → F r → e.2 ≤ r) :
    TermOk (In := In) (F := F) s t := by
  have callOk : ∀ mode : CallMode, (mode ≠ .tail → s.frame.point.pc + 1 ∈ termTargets s.frame.point.pc t) →
      (∀ d ∈ mode.writes, d ∈ termAllWrites t) → CallOk (In := In) (F := F) s mode :=
    fun mode adv dsts => ⟨fun nt => targets _ (adv nt), fun d hd => writes d (dsts d hd)⟩
  cases t with
  | branch x => exact targets x (by simp [termTargets])
  | condBr c y n =>
    refine ⟨reads c (by simp [controlOperands]), ⟨fun a ha => ⟨writes a.1 ?_, reads a.2 ?_⟩,
      targets y.target (by simp [termTargets])⟩, ⟨fun a ha => ⟨writes a.1 ?_, reads a.2 ?_⟩,
      targets n.target (by simp [termTargets])⟩⟩
    · simp only [termAllWrites, List.map_append, List.mem_append, List.mem_map]
      exact .inl ⟨a, ha, rfl⟩
    · simp only [controlOperands, List.mem_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append, List.mem_map]
      exact .inr (.inl ⟨a, ha, rfl⟩)
    · simp only [termAllWrites, List.map_append, List.mem_append, List.mem_map]
      exact .inr ⟨a, ha, rfl⟩
    · simp only [controlOperands, List.mem_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append, List.mem_map]
      exact .inr (.inr ⟨a, ha, rfl⟩)
  | installHandler _ _ _ => exact targets _ (by simp [termTargets])
  | removeTry _ => exact targets _ (by simp [termTargets])
  | checkReductions _ => exact targets _ (by simp [termTargets])
  | landingPad _ =>
    refine ⟨targets _ (by simp [termTargets]), fun d hd => writes d ?_⟩
    simp only [termAllWrites, List.mem_cons, List.not_mem_nil, or_false]
    omega
  | finishCatch _ =>
    refine ⟨targets _ (by simp [termTargets]), fun d hd => writes d ?_⟩
    simp only [termAllWrites, List.mem_cons, List.not_mem_nil, or_false]
    omega
  | raiseTryClause o => exact reads o (by simp [controlOperands])
  | throwException _ r st => exact ⟨reads r (by simp [controlOperands]), reads st (by simp [controlOperands])⟩
  | callDirect x args mode =>
    exact ⟨fun o ho => reads o (by simpa [controlOperands] using ho),
      callOk mode (fun nt => by cases mode <;> simp_all [termTargets]) (fun d hd => by simpa [termAllWrites] using hd),
      fun r => calls (x, args.length) (by simp [termCalls]) r⟩
  | reenterLocal x args =>
    exact ⟨fun o ho => reads o (by simpa [controlOperands] using ho),
      fun r => calls (x, args.length) (by simp [termCalls]) r⟩
  | callWorker x _ args mode =>
    exact ⟨fun o ho => reads o (by simpa [controlOperands] using ho),
      callOk mode (fun nt => by cases mode <;> simp_all [termTargets]) (fun d hd => by simpa [termAllWrites] using hd),
      fun r => calls (x, args.length) (by simp [termCalls]) r⟩
  | callImport _ _ args mode =>
    exact ⟨fun o ho => reads o (by simpa [controlOperands] using ho),
      callOk mode (fun nt => by cases mode <;> simp_all [termTargets]) (fun d hd => by simpa [termAllWrites] using hd)⟩
  | callClosure c args mode =>
    exact ⟨reads c (by simp [controlOperands]), fun o ho => reads o (by simp [controlOperands, ho]),
      callOk mode (fun nt => by cases mode <;> simp_all [termTargets]) (fun d hd => by simpa [termAllWrites] using hd)⟩
  | callApply m c args mode =>
    exact ⟨reads m (by simp [controlOperands]), reads c (by simp [controlOperands]),
      fun o ho => reads o (by simp [controlOperands, ho]),
      callOk mode (fun nt => by cases mode <;> simp_all [termTargets]) (fun d hd => by simpa [termAllWrites] using hd)⟩
  | recvWait resume timeout =>
    exact ⟨reads timeout (by simp [controlOperands]), targets _ (by simp [termTargets]),
      targets _ (by simp [termTargets])⟩
  | recvWaitForever resume => exact ⟨targets _ (by simp [termTargets]), targets _ (by simp [termTargets])⟩
  | ret o => exact reads o (by simp [controlOperands])
  | retMany os => exact fun o ho => reads o (by simpa [controlOperands] using ho)

theorem edgeOk_of {pt : FullMachine.Point} {e : Edge}
    (writes : ∀ a ∈ e.arguments, Clean (In := In) (F := F) pt a.1)
    (reads : ∀ a ∈ e.arguments, CleanOp (In := In) (F := F) pt a.2)
    (target : Same (In := In) pt { pt with pc := e.target }) : EdgeOk (In := In) (F := F) pt e :=
  ⟨fun a ha => ⟨writes a ha, reads a ha⟩, target⟩

/-- **`BlockOk` from the uniform row facts.** -/
theorem blockOk_of {s : State World} {blk : Block}
    (reads : ∀ o ∈ blockOperands blk, CleanOp (In := In) (F := F) s.frame.point o)
    (writes : ∀ d ∈ allWrites blk, Clean (In := In) (F := F) s.frame.point d)
    (targets : ∀ x ∈ localTargets s.frame.point.pc blk,
      Same (In := In) s.frame.point { s.frame.point with pc := x })
    (calls : ∀ e ∈ blockCalls blk, ∀ r, In ⟨s.currentModule, e.1⟩ → F r → e.2 ≤ r) :
    BlockOk (In := In) (F := F) s blk := by
  cases blk with
  | prim b =>
    exact ⟨reads, writes, targets _ (by simp [localTargets]),
      fun x hx => targets x (by simp [localTargets, hx])⟩
  | control t => exact termOk_of reads writes targets calls
  | ext b =>
    cases b with
    | primitive _ args ws failure =>
      exact ⟨reads, writes, targets _ (by simp [localTargets, ExtBlock.targets]),
        fun x hx => targets x (by simp [localTargets, ExtBlock.targets, hx])⟩
    | landing _ ws => exact ⟨writes, targets _ (by simp [localTargets, ExtBlock.targets])⟩
    | caughtPrimitive _ args ws h =>
      exact ⟨reads, writes, targets _ (by simp [localTargets, ExtBlock.targets]),
        targets _ (by simp [localTargets, ExtBlock.targets])⟩
    | caughtCall call h =>
      refine ⟨termOk_of (s := { s with frame := { s.frame with handlers := [h.handler] }, stack := [] })
        reads writes (fun x hx => targets x ?_) calls, targets _ (by simp [localTargets, ExtBlock.targets])⟩
      simp only [localTargets, List.mem_append]
      exact .inr hx
    | select _ v cases fb =>
      have rd : ∀ e ∈ fb :: cases.map Prod.snd, ∀ a ∈ e.arguments,
          CleanOp (In := In) (F := F) s.frame.point a.2 := by
        intro e he a ha
        apply reads
        simp only [blockOperands, extOperands, ExtBlock.operands, List.mem_cons, List.mem_flatMap,
          List.mem_map]
        exact .inr ⟨e, by simpa using he, a, ha, rfl⟩
      have wr : ∀ e ∈ fb :: cases.map Prod.snd, ∀ a ∈ e.arguments,
          Clean (In := In) (F := F) s.frame.point a.1 := by
        intro e he a ha
        apply writes
        simp only [allWrites, List.mem_flatMap, List.mem_map]
        exact ⟨e, by simpa using he, a, ha, rfl⟩
      refine ⟨reads v (by simp [blockOperands, extOperands, ExtBlock.operands]),
        edgeOk_of (wr fb (by simp)) (rd fb (by simp))
          (targets _ (by simp [localTargets, ExtBlock.targets])), fun c hc => ?_⟩
      have hm : c.2 ∈ fb :: cases.map Prod.snd := List.mem_cons_of_mem _ (List.mem_map_of_mem hc)
      exact edgeOk_of (wr c.2 hm) (rd c.2 hm)
        (targets _ (by simp only [localTargets, ExtBlock.targets, List.mem_append, List.mem_cons,
          List.mem_map]; exact .inl (.inr ⟨c, hc, rfl⟩)))
    | recvPeek m fl =>
      exact ⟨writes m (by simp [allWrites]), writes fl (by simp [allWrites]),
        targets _ (by simp [localTargets, ExtBlock.targets])⟩
    | recvWait d tmo resume =>
      refine ⟨reads d (by simp [blockOperands, extOperands, ExtBlock.operands]),
        targets _ (by simp [localTargets, ExtBlock.targets]),
        targets _ (by simp [localTargets, ExtBlock.targets]),
        edgeOk_of (fun a ha => writes a.1 ?_) (fun a ha => reads a.2 ?_)
          (targets _ (by simp [localTargets, ExtBlock.targets]))⟩
      · simp only [allWrites, List.mem_map]; exact ⟨a, ha, rfl⟩
      · simp only [blockOperands, extOperands, ExtBlock.operands, List.mem_cons, List.mem_map]
        exact .inr ⟨a, ha, rfl⟩
    | recvWaitForever resume =>
      refine ⟨targets _ (by simp [localTargets, ExtBlock.targets]),
        edgeOk_of (fun a ha => writes a.1 ?_) (fun a ha => reads a.2 ?_)
          (targets _ (by simp [localTargets, ExtBlock.targets]))⟩
      · simp only [allWrites, List.mem_map]; exact ⟨a, ha, rfl⟩
      · simp only [blockOperands, extOperands, ExtBlock.operands, List.mem_map]
        exact ⟨a, ha, rfl⟩
    | nifStart mo fo ao args ws _ =>
      exact ⟨reads mo (by simp [blockOperands, extOperands, ExtBlock.operands]),
        reads fo (by simp [blockOperands, extOperands, ExtBlock.operands]),
        reads ao (by simp [blockOperands, extOperands, ExtBlock.operands]),
        fun o ho => reads o (by simp [blockOperands, extOperands, ExtBlock.operands, ho]),
        writes, targets _ (by simp [localTargets, ExtBlock.targets])⟩

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.BlockOkOf

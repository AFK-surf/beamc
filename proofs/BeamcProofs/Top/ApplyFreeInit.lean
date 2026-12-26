import BeamcProofs.Top.ApplyFreeLiterals
import BeamcProofs.Top.ApplyFreeProgram
import BeamcProofs.Top.Boot

/-!
# The start of a certified run is `ApplyFree` (APPLY-VIA-CALLFUN-MACH step 4)

* `programExt_applyFree`: the lowered program of a narrow core meets `Program.ApplyFree` over the
  core's atom table (its literals: `ApplyFreeLiterals.literal_applyFree`; its other operands:
  `ApplyFreeProgram.programExt_applyFree_of`).
* `bootArgs_applyFree`: the boot arguments hold no fun (`BootArgs`: legacy terms `LegacyArg`
  admits, integers, floats, atoms, `[]`, pids, conses and tuples of them, or top-level
  bitstrings; SCOPE BOOT-ARGS, "no fun in BootArgs", basis (3)).
* `initial_applyFree`: the boot state of `SourceBoot` (`State.initial`) meets `State.ApplyFree`
  for such arguments and a fresh mailbox (no message, none peeked).
-/

namespace BeamcProofs.Top.ApplyFreeInit

open BeamcCore.Opt BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Sim.ApplyFree
open BeamcProofs.Top.ApplyFreeLiterals
open BeamcProofs.Top.ApplyFreeProgram

theorem programExt_applyFree {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = Aeneas.Std.Result.ok (.Ok ()))
    {external : FullMachine.Exports} {funIndex : Option FunIndexTable} {lowered : FullSsa.Program}
    (h : programExt core external funIndex = some lowered) :
    Program.ApplyFree (coreNames core) lowered :=
  programExt_applyFree_of (literal_applyFree narrow) h

variable {names : Nat → String}

private theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ a ∈ l1, ∃ b ∈ l2, R a b
  | _, _, .nil, _, ha => by cases ha
  | _, _, .cons hr rest, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., hr⟩
    · obtain ⟨b, hb, r⟩ := forall₂_mem_left rest a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, r⟩

theorem legacyArg_applyFree : ∀ {v : Val}, BootArgsHeap.LegacyArg v → (FullVal.ofVal v).ApplyFree names
  | _, .int n => .int n
  | _, .floatBits b => .floatBits b
  | _, .atom _ => .atom _
  | _, .nil => .nil
  | _, .pid _ => .pid _
  | _, .cons hh ht => .cons (legacyArg_applyFree hh) (legacyArg_applyFree ht)
  | .tuple es, .tuple hes => by
    simp only [FullVal.ofVal]
    refine .tuple ?_
    exact ofVals_applyFree es (fun e he => legacyArg_applyFree (hes e he))
where
  ofVals_applyFree : ∀ (es : List Val), (∀ e ∈ es, (FullVal.ofVal e).ApplyFree names) →
      ∀ x ∈ FullVal.ofVals es, x.ApplyFree names
    | [], _, x, hx => by simp [FullVal.ofVals] at hx
    | e :: rest, h, x, hx => by
      simp only [FullVal.ofVals, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h e (List.mem_cons_self ..)
      · exact ofVals_applyFree rest (fun e' he' => h e' (List.mem_cons_of_mem _ he')) x hx

theorem argFits_applyFree {v : FullVal} {n : Nat} (h : BootArgsHeap.ArgFits v n) :
    v.ApplyFree names := by
  cases h with
  | legacy hl => exact legacyArg_applyFree hl
  | bitstring s => exact .bitstring s

/-- **No fun in `BootArgs`** (SCOPE BOOT-ARGS, APPLY-VIA-CALLFUN-MACH basis (3)). -/
theorem bootArgs_applyFree {World : Type} {funs : FunSignatures} {args : List FullVal}
    {process : Process World} (h : BootArgs funs args process) : ∀ a ∈ args, a.ApplyFree names := by
  obtain ⟨-, -, ⟨sizes, fits, -⟩, -⟩ := h
  intro a ha
  obtain ⟨n, -, hn⟩ := forall₂_mem_left fits a ha
  exact argFits_applyFree hn

/-- **The boot state is `ApplyFree`**: `State.initial` on `ApplyFree` arguments with an
`ApplyFree` mailbox, none peeked. -/
theorem initial_applyFree {World : Type} {ok : World → Prop} (point : Point) {process : Process World}
    {args : List FullVal} (ha : ∀ a ∈ args, a.ApplyFree names)
    (hm : ∀ m ∈ process.mailbox.messages, m.value.ApplyFree names)
    (unpeeked : process.mailbox.peeked = none) (hok : ok process.world) :
    State.ApplyFree names ok (State.initial point process args) := by
  refine ⟨⟨regs_ofList ha, (fun _ _ hc => by cases hc)⟩, (fun _ hc => by cases hc), ⟨hm, ?_⟩, hok⟩
  intro m hp
  simp [State.initial, unpeeked] at hp

/-- **A booted process starts `ApplyFree`** (META-LOAD `entered_fresh`) when its arguments and
mailbox are. For a `BootArgs` call (the root process's argv) that is proved
(`bootArgs_start_applyFree`); for a spawned or user-I/O start it is the closed-world
multi-process premise, of one origin with `StartsApplyFree` (what another process hands over): no process of a certified image can build such a
value (no literal: the narrow build refuses `fun erlang:apply/2,3`, `pool_no_apply_of_narrow`,
and no `.legacy` fun; no admitted builtin: `erlang:make_fun/3` and the external-term decoders are
outside `ADMITTED`, R-RT-BIF-GATE, the admitted ones are R-RT-BIF-APPLYFREE; every step keeps
it, `Sim.ApplyFree.step_ok`). -/
theorem boot_applyFree {St World : Type} {ok : World → Prop} {pc : St → Nat} {ret : St → BitVec 64}
    {funs : FunSignatures} {bootRet : BitVec 64} {isa : Nat → List FullVal → Process World → St → Prop}
    (b : ExportBoot St World pc ret funs bootRet isa) {entry : Nat} {args : List FullVal}
    {process : Process World} {s : St} (hent : b.entered entry args process s) (point : Point)
    (ha : ∀ a ∈ args, a.ApplyFree names) (hm : ∀ m ∈ process.mailbox.messages, m.value.ApplyFree names)
    (hok : ok process.world) : State.ApplyFree names ok (State.initial point process args) :=
  initial_applyFree point ha hm (b.entered_fresh hent).1 hok

/-- **A `BootArgs` call starts `ApplyFree`**: argv terms hold no fun, the mailbox is empty and
unpeeked. The one premise left is on the world it starts in (`StartsApplyFree`). -/
theorem bootArgs_start_applyFree {World : Type} {ok : World → Prop} {funs : FunSignatures} {args : List FullVal}
    {process : Process World} (h : BootArgs funs args process) (point : Point)
    (hok : ok process.world) : State.ApplyFree names ok (State.initial point process args) := by
  obtain ⟨ha, hm⟩ := h.noForeignFun
  exact initial_applyFree point (fun a h' => (ha a h').applyFree) (fun m h' => (hm m h').applyFree)
    h.2.2.2.2.1 hok

end BeamcProofs.Top.ApplyFreeInit

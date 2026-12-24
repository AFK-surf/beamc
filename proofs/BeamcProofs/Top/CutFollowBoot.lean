import BeamcProofs.RouteB.Checker.FollowRun
import BeamcProofs.Top.CutMachBoot

/-!
# The boot split point is a followed run's boot (CUT-HEAP-BUMP, CUT-P-GUARD; P3)

`HeapAheadX86` and `GuardRunsX86` ask their conclusions at a `MachBoot` state; Route B's theorems of every run start at
`FollowRun.Boot`. `boot_of_machBoot` takes the first to the second, with what `CutMachBoot.machBoot_wiring_cut` gives of
the call (`Init`, the function's certificate, `BootOk`, the entry point):

* `ahead` (CUT-WORLD-AHEAD at the boot, `ahead_of_machBoot`): the ghost process has the source's pid and its mailbox's
  bookkeeping (`MachBoot.pid`, `mbox`), and nothing is fetched yet;
* `al8`: `MachBoot.heapAlign`.

Named premise: `ret`, the function booted returns one term (`CutRetTypes.wprog_ret`, V5: every function of an accepted
certified build; not yet applied).
-/

namespace BeamcProofs.Top.CutFollowBoot

open BeamcProofs.CertCheck.WorldAhead (Ahead MboxRepr)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.FollowRun (Boot)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top

variable {W : Type}

/-- The mailbox over the words of `mb`'s messages decodes to `mb`. -/
theorem mboxRepr_ofWords {h : HeapView} {mb : Mailbox} {ws : List (BitVec 64)}
    (repr : ArgsRepr h ws (mb.messages.map (·.value))) : MboxRepr h (MailboxW.ofWords mb ws) mb :=
  ⟨MailboxW.ofWords_messages repr, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **CUT-WORLD-AHEAD at the boot split point**: one pid, one world, the mailboxes related, nothing fetched. -/
theorem ahead_of_machBoot {i : MachEvInst} {st : Stages} {call : Opt.FullPassSound.ExportedCall}
    {process : Process W} {s0 : MachEv.State W} (mb : MachBoot i st call process s0) (runtime : Runtime W)
    (point : Point) : Ahead runtime i.arch i.prog (State.initial point process call.args) s0 :=
  Ahead.start mb.pid.symm mb.world.symm (by
    rw [mb.mbox]
    exact mboxRepr_ofWords mb.mailbox)

/-- **`FollowRun.Boot` at a boot split point** of an instance the whole program is about. `wired` is what
`machBoot_wiring_cut` gives of the call. -/
theorem boot_of_machBoot {P : WProg W} {i : MachEvInst} {st : Stages} {call : Opt.FullPassSound.ExportedCall}
    {process : Process W} {s0 : MachEv.State W} {cert : MachRel.Cert} {point : Point}
    (arch : P.arch = i.arch) (prog : P.prog = i.prog) (mb : MachBoot i st call process s0)
    (wired : ∃ f fc, Init i.arch i.abi i.prog f s0 ∧ cert.funcs s0.func = some fc ∧
      Sim.F0.BootOk i.arch i.abi i.prog P.runtime s0 fc process call.args ∧ point = ⟨fc.modAtom, fc.base⟩)
    (safe : SafeFrom (FullSsa.step P.runtime P.code) (State.initial point process call.args))
    (ret : (P.X s0.func).f.ret_types.val = [.Term]) :
    Boot P i.abi cert s0 (State.initial point process call.args) := by
  obtain ⟨f, fc, init, hfc, ok, rfl⟩ := wired
  refine ⟨⟨f, fc, process, call.args, ?_, hfc, ?_, rfl, safe⟩, ?_, ret, ?_⟩
  · rw [arch, prog]
    exact init
  · rw [arch, prog]
    exact ok
  · rw [arch, prog]
    exact ahead_of_machBoot mb P.runtime _
  · rw [arch]
    exact mb.heapAlign

end BeamcProofs.Top.CutFollowBoot

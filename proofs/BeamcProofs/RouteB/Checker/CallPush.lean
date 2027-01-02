import BeamcProofs.RouteB.Checker.RetMach

/-!
# A call edge pushes the stack relation (`CUT-P-CALLEE`'s `call`; P1)

`CalleeRun.stackK_push` asks three facts of the frames at a call: the callee's entry has kept its caller
(`entry`), the calling state is a site (`SiteOk`), and it lies one frame below its own pending caller
(`AtCall`). Here they are proved at a `CallFunc` edge from what the machine's run says of its frames there
(`RunSite`), as `CalleeKept.stackK_return` does for the return edge.

* `RunSite`: the activation chain, the frame up, and the place below any pending caller. On x86-64 each
  field is a conclusion of `RunFrames.FrInv` (`RunSites.chainUp_of_run`, `frameUp_of_run`, `atCall_of_run`);
* `stackK_call`: the push. Left to the walk: the source's push (`hs`), `ResumeOk`, and the machine
  separated at the call (`sep`).
-/

namespace BeamcProofs.RouteB.Checker.CalleeRun

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Trace)
open BeamcProofs.RouteB.Checker.Callee
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.MidState (movePc)

variable {World : Type}

/-- **What the run says of the frames at a state that calls**: the activation chain, the frame up, and,
against any pending caller `s` on the same stack, one frame and one return address below its SP. -/
structure RunSite (arch : MachEv.Arch) (prog : MachEv.Prog) (t : MachEv.State World) : Prop where
  chain : ChainUp arch prog t
  up : FrameUp arch prog t
  at_ : ∀ s : MachEv.State World, t.frames = frameOf arch s :: s.frames → t.stackTop = s.stackTop →
    AtCall arch prog s t

/-- The site of a call edge, its SP above `stackLo` by the edge's own room check. -/
theorem RunSite.siteOk {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
    {tbl : MachEv.AbiTable World} {runtime : BeamcProofs.Spec.Runtime World} {t t' : MachEv.State World}
    {tr : Trace} (rs : RunSite arch prog t) (sep : Separated arch abi t) (site : CallSite prog tbl t)
    (e : MachEvStep arch abi prog tbl runtime t tr t') : SiteOk arch abi prog t :=
  ⟨rs.chain, rs.up, sep, by have := callSite_lo site e; omega⟩

variable {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi} {row : MachEv.AbiRow}
  {σs σs' : BeamcProofs.Spec.FullMachine.State World}

/-- **A call edge pushes the stack relation.** `σt` is the walk's state, `k.call` the machine at the
`CallFunc` (the same with its pc moved), `σt'` the callee's entry. -/
theorem stackK_call (lay : SaveLayout P.arch) (c : FrameCert P.arch P.prog) (ck : CallKeeps P.arch)
    (push : P.arch.raReg = none → P.arch.raPush = 8) {k : Kont World} {ks : List (Kont World)}
    {σt σt' : MachEv.State World} {q : Nat} {tr : Trace}
    (h : StackK P mabi R row (SiteOk P.arch mabi P.prog) (AtCall P.arch P.prog) ks σs σt)
    (hk : k.call = movePc σt q) (hs : σs'.stack = k.cont :: σs.stack) (resume : ResumeOk P mabi R row k)
    {f n : Aeneas.Std.U32} (hop : P.prog.opAt k.call.func k.call.m.pc = some (.CallFunc f n))
    (hth : P.tbl.thunkOf f.val = none)
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime k.call tr σt')
    (rs : RunSite P.arch P.prog k.call) (sep : Separated P.arch mabi k.call)
    (hno : k.cont.callHandler.isSome = true → MacroBounds.LocalCheck P k.call.func k.call.m.pc := by intro h; cases h)
    (hnlc : k.cont.callHandler = none → ¬ MacroBounds.LocalCheckOrLabel P k.call.func k.call.m.pc) :
    StackK P mabi R row (SiteOk P.arch mabi P.prog) (AtCall P.arch P.prog) (k :: ks) σs' σt' := by
  have site := rs.siteOk sep (.inl ⟨f, n, hop, hth⟩) e
  have h' : StackK P mabi R row (SiteOk P.arch mabi P.prog) (AtCall P.arch P.prog) ks σs k.call := by
    rw [hk]
    exact stackK_keep h rfl rfl fun _ _ kp => AheadStay.kept_move kp
  exact stackK_push h' rfl hs resume (kept_entry lay c ck push site hop hth e) site
    (fun s _ kp => rs.at_ s kp.frames kp.lims.1) ⟨fun h => .inl (hno h), hnlc⟩

end BeamcProofs.RouteB.Checker.CalleeRun

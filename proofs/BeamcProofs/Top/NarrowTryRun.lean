import BeamcProofs.Top.NarrowTryAll
import BeamcProofs.Top.NarrowTryLabelRow
import BeamcProofs.Top.Narrow

/-!
# `GoodE` across `lift_instr`, `lift_block`, `lift_all`, and `handlerEdgesOk_of_run` (`NarrowTryRun`)

Combines the green `NarrowTry*` stack (`NarrowTryData`, `NarrowTryBitstring`, `NarrowTryBase`,
`NarrowTryWorkers`, `NarrowTryCallSites`, `NarrowTryRuntimeSites`, `NarrowTryOtherSites`,
`NarrowTryRecordBifSites`, `NarrowTryBsMatch`, `NarrowTryAll`) with `NarrowRowsAll`'s
`certified_not_recv_or_float` to walk `lift_instr`, `lift_block`, `lift_all`, and discharge
`NarrowHandlerEdge.HandlerEdgesOk` for every function lifted in a certified run.
-/

namespace BeamcProofs.Top.NarrowTryRun

set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val vidx_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin (PushedRow RowsOk)
open BeamcProofs.Top.NarrowRawTryEdges (GoodE)
open BeamcProofs.Top.NarrowTryBase
open BeamcProofs.Top.NarrowTryWorkers
open BeamcProofs.Top.NarrowTryAll (EffsPushed)
open BeamcProofs.Top.NarrowRowsAll (certified_not_recv_or_float)

private theorem branch_continue_eq_ok {α E : Type} {r : core.result.Result α E} {v : α}
    (hb : core.result.Result.Insts.CoreOpsTry.branch r =
      ok (core.ops.control_flow.ControlFlow.Continue v)) : r = .Ok v := by
  cases r with
  | Ok x =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hb
    exact congrArg core.result.Result.Ok
      (core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective hb))
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hb

private theorem admitted_not_bif {s : LiftAdmit.OpSpec} (hs : s ∈ LiftAdmit.admittedSpecs) :
    s.opcode ≠ 10 ∧ s.opcode ≠ 11 ∧ s.opcode ≠ 185 ∧
    s.opcode ≠ 124 ∧ s.opcode ≠ 125 ∧ s.opcode ≠ 152 := by
  exact LiftAdmit.forall_spec
    (P := fun s => s.opcode ≠ 10 ∧ s.opcode ≠ 11 ∧ s.opcode ≠ 185 ∧
      s.opcode ≠ 124 ∧ s.opcode ≠ 125 ∧ s.opcode ≠ 152)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    s hs

private theorem bif_fail_zero {ins : beam.BeamInstr} (hcert : LiftAdmit.Certified ins)
    (hbif : ins.opcode = 10#u16 ∨ ins.opcode = 11#u16 ∨ ins.opcode = 185#u16 ∨
            ins.opcode = 124#u16 ∨ ins.opcode = 125#u16 ∨ ins.opcode = 152#u16) :
    ∀ l, ins.args.deref.val[0]? = some (.Label l) → l = 0#u32 := by
  intro l hl
  rw [deref_val] at hl
  have hshape : LiftAdmit.noFailShape ins := by
    rcases hcert with hadm | ⟨_, hwide⟩
    · obtain ⟨s, hs, hop, _, _⟩ := hadm
      have hnb := admitted_not_bif hs
      rcases hbif with h | h | h | h | h | h <;> rw [h] at hop <;>
        first
        | exact absurd hop.symm hnb.1
        | exact absurd hop.symm hnb.2.1
        | exact absurd hop.symm hnb.2.2.1
        | exact absurd hop.symm hnb.2.2.2.1
        | exact absurd hop.symm hnb.2.2.2.2.1
        | exact absurd hop.symm hnb.2.2.2.2.2
    · rcases hbif with h | h | h | h | h | h <;>
        simpa [h, LiftAdmit.wideShape, LiftAdmit.noFailShape, LiftAdmit.bifOpcodes] using hwide
  unfold LiftAdmit.noFailShape at hshape
  rw [hshape] at hl
  have := Option.some.inj hl
  exact (beam.BeamArg.Label.inj this).symm

private theorem close_res_ok {P : Prop} {α E : Type}
    {r : core.result.Result Never E} {u : α}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame E) r = ok (.Ok u)) : P := by
  cases r with
  | Ok x => exact nomatch x
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h

private theorem holdsG_dite_simple {α : Type} {p : Prop} [Decidable p]
    {t : p → Result α} {e : ¬p → Result α} {post : α → Prop} {pre : Prop}
    (ht : ∀ hp, HoldsG (t hp) post pre)
    (he : ∀ hnp, HoldsG (e hnp) post pre) :
    HoldsG (if h : p then t h else e h) post pre := by
  by_cases hp : p
  · simpa [hp] using ht hp
  · simpa [hp] using he hp

private theorem holdsG_transport_sort {α : Sort _} {β : Type} {x y : α} {eq : y = x}
    {motive : α → Result β} {post : β → Prop} {pre : Prop} (h : HoldsG (motive x) post pre) :
    HoldsG (eq.ndrec_symm (motive := fun _z => Result β) (motive x)) post pre := by
  subst eq; exact h

private theorem holdsG_ndrec {α : Sort _} {β : Type} {x y : α} {eq : x = y}
    {motive : α → Result β} {post : β → Prop} {pre : Prop} (h : HoldsG (motive x) post pre) :
    HoldsG (eq.ndrec (motive := fun _z => Result β) (motive x)) post pre := by
  subst eq; exact h

private theorem holdsG_rec_const {α : Sort _} {β : Type} {x y : α} {eq : x = y}
    {act : Result β} {post : β → Prop} {pre : Prop} (h : HoldsG act post pre) :
    HoldsG (@Eq.rec α x (fun _ _ => Result β) act y eq) post pre := by
  subst eq; exact h

private theorem eq_rec_const {α : Sort _} {τ : Sort _} {a b : α} (h : a = b) (x : τ) :
    @Eq.rec α a (fun _ _ => τ) x b h = x := by
  subst h; rfl

private theorem eq_ndrec_const {α : Sort _} {τ : Sort _} {a b : α} (h : a = b) (x : τ) :
    @Eq.ndrec α a (fun _ => τ) x b h = x := by
  subst h; rfl

private theorem eq_ndrec_symm_const {α : Sort _} {τ : Sort _} {a b : α} (h : b = a) (x : τ) :
    @Eq.ndrec_symm α a (fun _ => τ) x b h = x := by
  subst h; rfl

private theorem slice_eq_deref {α : Type} (v : alloc.vec.Vec α) : v.slice = v.deref := by
  rw [Slice.eq_iff, alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val]

private theorem lift_named_call_cert_goodE {state after : FnLift} {input : LiftInput}
    {ins : beam.BeamInstr} {idx : Usize}
    (code : ∀ i ∈ input.m.code.val, LiftAdmit.Certified i)
    (insMem : ins ∈ input.m.code.val)
    (fits : state.blocks.val.length < 2 ^ 32)
    (hg : GoodE input.m state)
    (run : FnLift.lift_named_call state input ins.args.deref ins.opcode idx =
      ok (core.result.Result.Ok (), after)) :
    GoodE input.m after :=
  NarrowTryRecordBifSites.lift_named_call_goodE code fits
    (fun hbif l hl => bif_fail_zero (code ins insMem) hbif l hl) hg run

/-- `FnLift.lift_receive` for `send` (`20`) preserves `GoodE` when the output block count fits in `U32`. -/
private theorem lift_receive_send_goodE {self after : FnLift} {input : LiftInput}
    {a : Slice beam.BeamArg} {idx : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (hg : GoodE input.m self)
    (afits : after.blocks.val.length < 2 ^ 32)
    (run : FnLift.lift_receive self input a 20#u16 idx = ok (.Ok (), after)) :
    GoodE input.m after := by
  unfold FnLift.lift_receive at run
  dsimp only at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
  cases cf with
  | Break _ =>
    obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
    exact close_res_ok (heq ▸ hr1)
  | Continue val =>
    obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf1, hcf1, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf1 with
    | Break _ =>
      obtain ⟨r2, hr2, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact close_res_ok (heq ▸ hr2)
    | Continue val1 =>
      obtain ⟨⟨r2, s1⟩, hexc, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf2, hcf2, run⟩ := (bind_eq_ok _ _ _).mp run
      cases cf2 with
      | Break _ =>
        obtain ⟨r3, hr3, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
        exact close_res_ok (heq ▸ hr3)
      | Continue val2 =>
        have hexc' := (branch_continue_eq_ok hcf2) ▸ hexc
        obtain ⟨⟨d, s2⟩, hnv, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨s3, hemit, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨s4, hclob, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨_, back⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        have hlen4 : s4.blocks.val.length = ({ s4 with regs := back (some d) } : FnLift).blocks.val.length := rfl
        have hclobFields := (LiftFrame.clobber_x_fields hclob).1
        have hlen3 : s3.blocks.val.length = s4.blocks.val.length := by rw [hclobFields]
        have hlen2 : s2.blocks.val.length = s3.blocks.val.length := by
          cases val2 with
          | none =>
            obtain ⟨si, hsi, he⟩ := (bind_eq_ok _ _ _).mp hemit
            exact (NarrowTryOtherSites.emit_blocks_len s2 s3 si he).symm
          | some e =>
            obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
            obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
            simp only [lift, bind_ok] at hemit
            exact (NarrowTryOtherSites.emit_blocks_len s2 s3 _ hemit).symm
        have hlen1 : s1.blocks.val.length = s2.blocks.val.length := by
          unfold FnLift.new_val at hnv
          obtain ⟨_, _, hnv⟩ := (bind_eq_ok _ _ _).mp hnv
          obtain ⟨_, _, hnv⟩ := (bind_eq_ok _ _ _).mp hnv
          simp only [lift, bind_ok] at hnv
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hnv)
          rfl
        have hs1Fits : s1.blocks.val.length < 2 ^ 32 := by omega
        obtain ⟨hg1, hEdge1⟩ := (NarrowTryBsMatch.exc_edge_goodE_len code hexc').2 hs1Fits hg
        obtain ⟨hg2, hEdge2⟩ := NarrowTryCallEdges.new_val_goodE_edgeOk s1 _ val2 d s2 hg1 hEdge1 hnv
        have hg3 : GoodE input.m s3 := by
          cases val2 with
          | none =>
            obtain ⟨si, hsi, he⟩ := (bind_eq_ok _ _ _).mp hemit
            unfold ssa.lift.send_instr at hsi
            obtain rfl := Result.ok_injective hsi
            exact NarrowRawTryEdges.emit_goodE hg2 (fun _ h => by simp [ssa.verify.instr_edge] at h) he
          | some e =>
            obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
            obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
            simp only [lift, bind_ok] at hemit
            exact NarrowRawTryEdges.emit_goodE hg2 (fun raw hraw => by
              simp only [ssa.verify.instr_edge] at hraw
              exact hEdge2 raw (Result.ok_injective hraw)) hemit
        have hg4 : GoodE input.m s4 := NarrowTryCallEdges.clobber_x_goodE s3 hg3 s4 hclob
        exact NarrowTryCallEdges.goodE_of_fields hg4 rfl rfl rfl rfl

private theorem lift_receive_send_goodE_at {self after : FnLift} {input : LiftInput}
    {a : Slice beam.BeamArg} {op : U16} {idx : Usize}
    (hop : op = 20#u16)
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (hg : GoodE input.m self)
    (afits : after.blocks.val.length < 2 ^ 32)
    (run : FnLift.lift_receive self input a op idx = ok (.Ok (), after)) :
    GoodE input.m after := by
  subst hop
  exact lift_receive_send_goodE code hg afits run

section
open Lean Meta Elab Tactic
/-- Unfold `FnLift.lift_instr`'s generated `U16` matcher into a linear `if`-chain (mirroring
`NarrowRowsBase.lean:816`), avoiding `split`'s quadratic `simp` blowup on 130 arms. -/
elab "expand_lift_instr_match" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  unless target.isAppOf ``HoldsG do throwError "expected HoldsG goal"
  let #[_, action, _, _] := target.getAppArgs | throwError "bad HoldsG arity"
  let action ← whnfCore action
  let some matcher := action.getAppFn.constName? | throwError "expected matcher app"
  unless (``FnLift.lift_instr).isPrefixOf matcher && (← getMatcherInfo? matcher).isSome do
    throwError "expected lift_instr matcher, got {matcher}"
  let info ← getConstInfo matcher
  let some value := info.value? | throwError "missing opcode matcher value"
  let expanded := mkAppN
    (value.instantiateLevelParams info.levelParams action.getAppFn.constLevels!) action.getAppArgs
  let expanded ← whnfCore expanded
  let normalized ← goal.replaceTargetDefEq
    (mkAppN target.getAppFn (target.getAppArgs.set! 1 expanded))
  replaceMainGoal [normalized]
/-- Split `HoldsG` across the linear `dite` / `Eq.ndrec_symm` opcode chain without backtracking. -/
elab "split_lift_instr_dite" : tactic => withMainContext do
  let mut pending := #[← getMainGoal]
  let mut leaves : Array MVarId := #[]
  while !pending.isEmpty do
    let g := pending.back!
    pending := pending.pop
    let target := (← instantiateMVars (← g.getType)).consumeMData.headBeta
    if !target.isAppOf ``HoldsG then
      leaves := leaves.push g
      continue
    let action := (← whnfCore target.getAppArgs[1]!)
    if action.isAppOf ``dite then
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``holdsG_dite_simple)
      match gs with
      | [gt, ge] =>
        let (_, gt) ← gt.intro1
        let (_, ge) ← ge.intro1
        pending := pending.push ge |>.push gt
      | _ => leaves := leaves.push g
    else if action.isAppOf ``Eq.ndrec_symm then
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``holdsG_transport_sort)
      for sub in gs do pending := pending.push sub
    else if action.isAppOf ``Eq.ndrec then
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``holdsG_ndrec)
      for sub in gs do pending := pending.push sub
    else if action.isAppOf ``Eq.rec then
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``holdsG_rec_const)
      for sub in gs do pending := pending.push sub
    else
      leaves := leaves.push g
  replaceMainGoal leaves.toList

/-- Peel a single `do { let (r, s1) ← call; ... }` wrapper, returning `call`'s head constant. -/
elab "dispatch_lift_instr_leaf" : tactic => withMainContext do
  let g ← getMainGoal
  let target := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  unless target.isAppOf ``HoldsG do return
  let action := (← whnfCore target.getAppArgs[1]!).consumeMData.headBeta
  if action.isAppOf ``Eq.ndrec_symm || action.isAppOf ``Eq.ndrec || action.isAppOf ``Eq.rec then
    throwError "unstripped transport at leaf: {action.getAppFn} ({action.getAppNumArgs} args)"
  let s := toString action
  let has (sub : String) : Bool := (s.splitOn sub).length > 1
  if has "lift_metadata" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact (NarrowTryData.lift_metadata _ _ _ _ _ (core.result.Result.Ok _, _s1) trivial h).2 hfa hg0
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_data" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact (NarrowTryData.lift_data _ _ _ _ _ (core.result.Result.Ok _, _s1) hg0 h).2 hfa hg0
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_stack" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact (NarrowTryAll.lift_stack_goodELen _ _ _ _ _ (by assumption)
          (core.result.Result.Ok _, _s1) trivial h _ rfl).2 hfa hg0
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_guard" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact (NarrowTryBitstring.lift_guard _ _ _ _ _ (by assumption)
          (core.result.Result.Ok _, _s1) trivial h _ rfl).2 hfa hg0
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_exception" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact (NarrowTryAll.lift_exception_goodELen _ _ _ _ _ (by assumption) (by assumption)
          (core.result.Result.Ok _, _s1) trivial h _ rfl).2 hfa hg0
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_runtime" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact NarrowTryRuntimeSites.lift_runtime_goodE (by assumption) (by assumption) hg0 h
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_bitstring" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact (NarrowTryBitstring.lift_bitstring _ _ _ _ _ (by assumption)
          (core.result.Result.Ok _, _s1) trivial h _ rfl).2 hfa hg0
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_map_or_record" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact NarrowTryAll.lift_map_or_record_goodE' _ _ _ _ _ (by assumption) (by assumption) hg0 _s1 hfa h
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_apply_or_make_fun" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact NarrowTryOtherSites.lift_apply_or_make_fun_goodE (by assumption) (by assumption) hg0 h
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_named_call" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact lift_named_call_cert_goodE (by assumption) (by assumption) (by assumption) hg0 h
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_fun_call" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      exact NarrowTryCallSites.lift_fun_call_goodE (by assumption) (by assumption) hg0 hr)))
  else if has "lift_receive" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      first
        | exact absurd (LiftHandlerOrigin.op_of_bv (by assumption)) (by assumption)
        | (cases out with | mk out1 out2 =>
           try dsimp only at hs hfa hr
           subst hs
           try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
           try dsimp only at hr
           obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
           obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
           cases _cf with
           | Continue _val =>
             obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
             subst _hs1
             have h := (branch_continue_eq_ok _hcf) ▸ _hcall
             exact lift_receive_send_goodE_at (LiftHandlerOrigin.op_of_bv (by assumption))
               (by assumption) hg0 hfa h
           | Break _residual =>
             obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
             obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
             exact close_res_ok (_heq ▸ _hr1)))))
  else if has "lift_float" then
    evalTactic (← `(tactic| (
      intro out _ _ _ _ _
      first
        | exact absurd (LiftHandlerOrigin.op_of_bv (by assumption)) (by assumption))))
  else if has "finish_raise" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨_b1, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      split at hr
      · obtain ⟨⟨r, s1⟩, hca, hr⟩ := (bind_eq_ok _ _ _).mp hr
        simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at hr
        obtain ⟨⟨b', o'⟩, hfr, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_, heq2⟩ := Prod.mk.inj (Result.ok_injective hr)
        have hfr' := slice_eq_deref _ ▸ hfr
        have g := (goodELen_trans (WorkerE.const_atom_g _ _ (r, s1) trivial hca)
          (FinishE.finish_raise s1 _ _ (b', o') hfr')).2 (by simpa [← heq2] using hfa) hg0
        dsimp only; rwa [← heq2]
      · obtain ⟨_, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
        cases Result.ok_injective hr)))
  else if has "finish_jump" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨_ba, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_i, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_r, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue val =>
        obtain ⟨t, args⟩ := val
        simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at hr
        obtain ⟨⟨b', o'⟩, hfr, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_, heq2⟩ := Prod.mk.inj (Result.ok_injective hr)
        have g := (FinishE.finish_jump _ _ _ _ (slice_eq_deref _ ▸ hfr)).2
          (by simpa [← heq2] using hfa) hg0
        dsimp only; rwa [← heq2]
      | Break res =>
        obtain ⟨r1, hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (heq ▸ hr1))))
  else if has "finish_return" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨r, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨cf, hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases cf with
      | Continue val =>
        simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at hr
        obtain ⟨⟨b', o'⟩, hfr, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_, heq2⟩ := Prod.mk.inj (Result.ok_injective hr)
        have g := (FinishE.finish_return _ _ (b', o') (slice_eq_deref _ ▸ hfr)).2
          (by simpa [← heq2] using hfa) hg0
        dsimp only; rwa [← heq2]
      | Break res =>
        obtain ⟨r1, hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (heq ▸ hr1))))
  else if has "FnLift.write" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨ba, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨⟨r, s1⟩, hread, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨cf, hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases cf with
      | Continue val =>
        obtain ⟨ba1, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨⟨r1, s2⟩, hw, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨cf1, hcf1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        cases cf1 with
        | Continue _ =>
          obtain ⟨_, heq2⟩ := Prod.mk.inj (Result.ok_injective hr)
          have g1 := WorkerE.read _ _ ba _ rfl (r, s1) trivial hread
          have g2 := WorkerE.write s1 _ ba1 val _ rfl (r1, s2) trivial hw
          have g := (goodELen_trans g1 g2).2 (by simpa [heq2] using hfa) hg0
          dsimp only; rwa [← heq2]
        | Break res =>
          obtain ⟨r2, hr2, hr⟩ := (bind_eq_ok _ _ _).mp hr
          obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
          exact close_res_ok (heq ▸ hr2)
      | Break res =>
        obtain ⟨r1, hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (heq ▸ hr1))))
  else
    evalTactic (← `(tactic| (
      intro out _ hr s hs _
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      obtain ⟨_, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
      cases (heq.trans hs))))
end

/-- `FnLift.lift_instr` preserves `GoodE` on any `Certified` module when `self.effs` satisfies
`EffsPushed` and both the input and output block counts fit in `U32`. -/
theorem lift_instr_goodE {self after : FnLift} {input : LiftInput} {idx b step : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (heffs : EffsPushed input.m self)
    (fits : self.blocks.val.length < 2 ^ 32)
    (afits : after.blocks.val.length < 2 ^ 32)
    (hg : GoodE input.m self)
    (run : FnLift.lift_instr self input idx b = ok (.Ok step, after)) :
    GoodE input.m after := by
  refine (show HoldsG (FnLift.lift_instr self input idx b)
      (fun out => ∀ s, out.1 = .Ok s → out.2.blocks.val.length < 2 ^ 32 → GoodE input.m out.2)
      (GoodE input.m self) from ?_) (.Ok step, after) hg run step rfl afits
  unfold FnLift.lift_instr
  refine holdsG_bind fun ins insAt => ?_
  have insMem : ins ∈ input.m.code.val := by
    obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ insAt
    exact List.getElem_mem inside
  obtain ⟨⟨nr21, nr22, nr23, nr24, nr25, nr26⟩,
          ⟨nf96, nf97, nf98, nf99, nf100, nf101, nf102⟩⟩ :=
    certified_not_recv_or_float (code ins insMem)
  expand_lift_instr_match
  split_lift_instr_dite
  all_goals dispatch_lift_instr_leaf

end BeamcProofs.Top.NarrowTryRun

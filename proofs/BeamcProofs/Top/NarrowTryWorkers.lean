import BeamcProofs.Top.NarrowTryBase

/-!
# `try_effects` tactic and `GoodELen` workers (`NarrowTryWorkers`)

Adds `WorkerE.read_list`, `WorkerE.read_record_fields`, the `try_effects` tactic (adapted from
`NarrowRowsBase.narrow_effects`), and `GoodELen` proofs for the small non-`exc_edge` helpers
plus `FnLift.lift_bs_match`.
-/

namespace BeamcProofs.Top.NarrowTryWorkers

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val vidx_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.NarrowRawTryEdges (GoodE)
open BeamcProofs.Top.NarrowTryOtherSites (read_list_goodE read_record_fields_goodE)
open BeamcProofs.Top.NarrowTryBase

namespace WorkerE

theorem read_list {m : beam.BeamModule} (self : FnLift) (input : LiftInput)
    (l : Slice beam.BeamArg) (idx : Usize) (hm : input.m = m) :
    HoldsG (FnLift.read_list self input l idx) (fun out => GoodELen m self out.2) (GoodE m self) := by
  intro ⟨r, after⟩ hg run
  have ⟨hg', hlen⟩ := read_list_goodE self input l idx hm hg (r, after) run
  exact ⟨by omega, fun _ _ => hg'⟩

theorem read_record_fields {m : beam.BeamModule} (self : FnLift) (input : LiftInput)
    (entries : Slice beam.BeamArg) (size : Option U32) (args : alloc.vec.Vec ssa.ValId)
    (idx : Usize) (hm : input.m = m) :
    HoldsG (FnLift.read_record_fields self input entries size args idx)
      (fun out => GoodELen m self out.2.1) (GoodE m self) := by
  intro ⟨r, after, args'⟩ hg run
  have ⟨hg', hlen⟩ := read_record_fields_goodE self input entries size args idx hm hg
    (r, after, args') run
  exact ⟨by omega, fun _ _ => hg'⟩

theorem trampoline {m : beam.BeamModule} (self : FnLift) (input : LiftInput) (lab : U32)
    (idx : Usize) :
    HoldsG (FnLift.trampoline self input lab idx) (fun out => GoodELen m self out.2) True := by
  intro ⟨res, after⟩ _ run
  unfold FnLift.trampoline at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Bind.bind, bind_ok] at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact goodELen_refl _ _
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨t, s1⟩, blkRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have g1 := WorkerE.new_block (m := m) self (t, s1) trivial blkRun
    have ht_fresh : ∀ (hb_len : self.blocks.val.length < 2 ^ 32), t.val = self.blocks.val.length ∧
        s1.cur = self.cur ∧ s1.blocks.val.length = self.blocks.val.length + 1 := by
      intro hb_len
      unfold FnLift.new_block at blkRun
      simp only [lift, bind_ok] at blkRun
      obtain ⟨eb, pushed, blkRun⟩ := (bind_eq_ok _ _ _).mp blkRun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective blkRun)
      have hval := BeamcProofs.Ssa.push_ok _ _ _ pushed
      have h1 : (UScalar.cast UScalarTy.U32 self.blocks.len).val = self.blocks.len.val % 2 ^ 32 := by
        simp [UScalar.cast_val_eq]
      refine ⟨by rw [h1]; exact Nat.mod_eq_of_lt hb_len, rfl, by rw [hval, List.length_append]; simp⟩
    obtain ⟨w, hw, run⟩ := (bind_eq_ok _ _ _).mp run
    have hw_val : w.val = t.val := by
      simp only [lift] at hw
      obtain rfl := Result.ok_injective hw
      rw [UScalar.cast_val_eq]
      have hlt : t.val < 2 ^ 32 := by
        have := t.hBounds; simp only [UScalarTy.U32_numBits_eq] at this; omega
      have hge : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
        cases System.Platform.numBits_eq with
        | inl h => simp [UScalarTy.numBits, h]
        | inr h => simp [UScalarTy.numBits, h]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hge)
    obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨found, stored⟩ := LiftEmissionGrowth.index_mut_post _ _ _ idxRun
    dsimp only at found stored; subst stored
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    refine ⟨?_, fun hfits hg => ?_⟩
    · have hlen := g1.1
      change self.blocks.val.length ≤ (s1.blocks.set _ _).val.length
      rw [alloc.vec.Vec.set_val_eq, List.length_set]
      exact hlen
    · have hfits' : s1.blocks.val.length < 2 ^ 32 := by
        change (s1.blocks.set _ _).val.length < 2 ^ 32 at hfits
        rw [alloc.vec.Vec.set_val_eq, List.length_set] at hfits
        exact hfits
      have hlen1 : self.blocks.val.length ≤ s1.blocks.val.length := g1.1
      have ⟨ht_val, hs1_cur, hs1_len⟩ := ht_fresh (Nat.lt_of_le_of_lt hlen1 hfits')
      have hfresh_blk : s1.blocks.val[w.val]? =
          some (ssa.SsaBlock.mk (UScalar.cast UScalarTy.U32 self.blocks.len)
            (alloc.vec.Vec.new ssa.ValId) (alloc.vec.Vec.new ssa.SsaInstr)
            ssa.SsaTerm.Unreachable) := by
        unfold FnLift.new_block at blkRun
        simp only [lift, bind_ok] at blkRun
        obtain ⟨eb, pushed, blkRun⟩ := (bind_eq_ok _ _ _).mp blkRun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective blkRun)
        have hval := BeamcProofs.Ssa.push_ok _ _ _ pushed
        change eb.val[w.val]? = _
        rw [hval, hw_val, ht_val, List.getElem?_append_right (Nat.le_refl _)]
        simp
      have hsb_eq : sb = ssa.SsaBlock.mk (UScalar.cast UScalarTy.U32 self.blocks.len)
          (alloc.vec.Vec.new ssa.ValId) (alloc.vec.Vec.new ssa.SsaInstr)
          ssa.SsaTerm.Unreachable := by
        exact Option.some.inj (found.symm.trans hfresh_blk)
      have hg1 := g1.2 hfits' hg
      change GoodE m { s1 with blocks := s1.blocks.set _ _ }
      refine ⟨?_, ?_, hg1.2.2⟩
      · intro k blk atK ins hins raw htry hraw
        rw [alloc.vec.Vec.set_val_eq] at atK
        by_cases heq : k = w.val
        · exfalso
          rw [heq, List.getElem?_set_self (by rw [hs1_len, ← ht_val, ← hw_val]; omega)] at atK
          obtain rfl := Option.some.inj atK
          dsimp only at hins
          rw [hsb_eq] at hins
          simp [alloc.vec.Vec.new] at hins
        · rw [List.getElem?_set_ne (Ne.symm heq)] at atK
          have ⟨tr, dst, args, b, lab', hpush, hlb, hdst, hne, ht, hpar, hinsT, hterm⟩ :=
            hg1.1 k blk atK ins hins raw htry hraw
          refine ⟨tr, dst, args, b, lab', hpush, hlb, hdst, hne, ?_, hpar, hinsT, hterm⟩
          rw [alloc.vec.Vec.set_val_eq]
          by_cases htr : raw.val = w.val
          · exfalso
            rw [htr, hfresh_blk] at ht
            have htw := congrArg ssa.SsaBlock.term (Option.some.inj ht)
            cases htw.trans hterm
          · rw [List.getElem?_set_ne (Ne.symm htr)]; exact ht
      · intro c hc
        have hself_c : ∃ blk, self.blocks.val[c.val]? = some blk ∧ blk.term = .Unreachable :=
          hg.2.1 c (hs1_cur ▸ hc)
        obtain ⟨blk, hb, hu⟩ := hself_c
        have hlt_c := (List.getElem?_eq_some_iff.mp hb).1
        obtain ⟨blk1, hb1, hu1⟩ := hg1.2.1 c hc
        refine ⟨blk1, ?_, hu1⟩
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega)]
        exact hb1

theorem fail_edge {m : beam.BeamModule} (self : FnLift) (input : LiftInput) (a : beam.BeamArg)
    (idx : Usize) (hm : m = input.m) (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins) :
    HoldsG (FnLift.fail_edge self input a idx)
      (fun out => ∀ e, out.1 = .Ok e → GoodELen m self out.2) True := by
  intro ⟨res, after⟩ _ run e he
  subst he
  unfold FnLift.fail_edge at run
  cases a with
  | Label l =>
    by_cases hl : l = 0#uscalar
    · subst hl
      exact WorkerE.exc_edge self input idx hm code (.Ok _, after) trivial run _ rfl
    · have hbranch : (do
        let (r, self1) ← FnLift.trampoline self input l idx
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (some val), self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option ssa.BlockId) (core.convert.FromSame beamc_core.CompileError) residual
          ok (r1, self1)) = ok (.Ok e, after) := by
        change (match l with
          | 0#uscalar => FnLift.exc_edge self input idx
          | _ => do
            let (r, self1) ← FnLift.trampoline self input l idx
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              ok (core.result.Result.Ok (some val), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  (Option ssa.BlockId) (core.convert.FromSame beamc_core.CompileError) residual
              ok (r1, self1)) = ok (.Ok e, after) at run
        split at run
        · exact absurd rfl hl
        · exact run
      obtain ⟨p, trRun, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
      have g1 := trampoline (m := m) self input l idx p trivial trRun
      obtain ⟨cf, cfRun, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
      cases hp1 : p.1 with
      | Ok v =>
        simp only [hp1, core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hbranch)
        exact g1
      | Err err =>
        simp only [hp1, core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Bind.bind, bind_ok] at hbranch
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective hbranch)
        cases heq
  | _ => exact WorkerE.exc_edge self input idx hm code (.Ok _, after) trivial run _ rfl

end WorkerE

open BeamcProofs.Top.NarrowHandlerEdge (IsTryEdgeInstr)

private theorem from_residual_eq_err {α E : Type}
    {r : core.result.Result Never E} {v : core.result.Result α E}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame E) r = ok v) :
    ∃ e, v = .Err e := by
  cases r with
  | Ok x => exact nomatch x
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Bind.bind, bind_ok] at h
    exact ⟨e, (Result.ok_injective h).symm⟩

private theorem from_residual_ne_ok {α E : Type}
    {r : core.result.Result Never E} {u : α}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame E) r = ok (.Ok u)) : False := by
  obtain ⟨_, he⟩ := from_residual_eq_err h
  cases he

open Lean Meta Elab Tactic in
scoped elab "try_residual_ok_absurd" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).consumeMData.headBeta
      if ty.isAppOf ``Eq && ty.getAppNumArgs == 3 then
        let lhs := ty.getAppArgs[1]!.consumeMData.headBeta
        let rhs := ty.getAppArgs[2]!.consumeMData.headBeta
        if lhs.isAppOf ``core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual &&
           (rhs.getAppFn.constName?.any (·.getString! == "ok")) then
          let inner := rhs.getAppArgs[rhs.getAppNumArgs - 1]!.consumeMData.headBeta
          if inner.getAppFn.constName?.any (·.getString! == "Ok") then
            let hFalse ← mkAppM ``from_residual_ne_ok #[decl.toExpr]
            let pf ← mkAppOptM ``False.elim #[← goal.getType, hFalse]
            goal.assign pf
            replaceMainGoal []
            return
    throwError "no from_residual = ok (Ok _) hypothesis"

/-- `FnLift.emit` with a non-`try`-edge instruction preserves `GoodELen` unconditionally. -/
theorem WorkerE.emit_non_try {m : beam.BeamModule} (self : FnLift) (ins : ssa.SsaInstr)
    (notTry : ¬ IsTryEdgeInstr ins) :
    HoldsG (FnLift.emit self ins) (fun after => GoodELen m self after) True := by
  intro after _ run
  have hlen : self.blocks.val.length ≤ after.blocks.val.length := by
    unfold FnLift.emit at run
    cases hc : self.cur with
    | none => simp [hc] at run; subst run; exact le_refl _
    | some c =>
      simp only [hc, lift, bind_ok] at run
      obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ idxRun
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      rw [alloc.vec.Vec.set_val_eq, List.length_set]
  exact ⟨hlen, fun _ hg =>
    BeamcProofs.Top.NarrowTryEdgesOk.emit_non_try_goodE self ins notTry hg after run⟩

/-- `FnLift.prim0` with `op ≠ .ReRaise` preserves `GoodELen` unconditionally. -/
theorem WorkerE.prim0_non_try {m : beam.BeamModule} (self : FnLift) (op : ssa.PrimOp)
    (args : alloc.vec.Vec ssa.ValId) (fail1 : Option ssa.BlockId) (h : op ≠ .ReRaise) :
    HoldsG (FnLift.prim0 self op args fail1) (fun after => GoodELen m self after) True := by
  intro after _ run
  unfold FnLift.prim0 ssa.lift.effect_primitive at run
  obtain ⟨ins, hins, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective hins
  exact WorkerE.emit_non_try self _ (by intro ht; cases op <;> simp_all [IsTryEdgeInstr]) after trivial run

/-- `FnLift.prim1` with `op ≠ .ReRaise` preserves `GoodELen` unconditionally. -/
theorem WorkerE.prim1_non_try {m : beam.BeamModule} (self : FnLift) (op : ssa.PrimOp)
    (args : alloc.vec.Vec ssa.ValId) (t : ssa.ValType) (fail1 : Option ssa.BlockId)
    (h : op ≠ .ReRaise) :
    HoldsG (FnLift.prim1 self op args t fail1) (fun out => GoodELen m self out.2) True := by
  intro ⟨d, after⟩ _ run
  unfold FnLift.prim1 at run
  obtain ⟨⟨d0, s1⟩, hnv, run⟩ := (bind_eq_ok _ _ _).mp run
  have g1 : GoodELen m self s1 := WorkerE.new_val self t (d0, s1) trivial hnv
  obtain ⟨ins, hins, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold ssa.lift.result_primitive at hins
  obtain ⟨_, _, hins⟩ := (bind_eq_ok _ _ _).mp hins
  obtain rfl := Result.ok_injective hins
  obtain ⟨s2, hemit, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have g2 : GoodELen m s1 s2 :=
    WorkerE.emit_non_try s1 _ (by intro ht; cases op <;> simp_all [IsTryEdgeInstr]) s2 trivial hemit
  exact goodELen_trans g1 g2

private theorem holdsG_bind_mid_keep {α β : Type} {first : Result α} {next : α → Result β}
    {mid : α → Prop} {post : β → Prop} {pre : Prop}
    (hfirst : HoldsG first mid pre)
    (hnext : ∀ val, first = ok val → HoldsG (next val) post (pre ∧ mid val)) :
    HoldsG (first >>= next) post pre := by
  intro out hp run
  obtain ⟨val, h1, h2⟩ := (bind_eq_ok _ _ _).mp run
  exact hnext val h1 out ⟨hp, hfirst val hp h1⟩ h2

private theorem holdsG_tail_trans {α : Type} {m : beam.BeamModule} {s1 s2 : FnLift}
    {action : Result α} {proj : α → FnLift} {pre : Prop}
    (h1 : HoldsG action (fun out => GoodELen m s2 (proj out)) True)
    (hlink : pre → GoodELen m s1 s2) :
    HoldsG action (fun out => GoodELen m s1 (proj out)) pre :=
  fun out hp run => goodELen_trans (hlink hp) (h1 out trivial run)

private theorem branch_continue_eq_ok {α E : Type} {r : core.result.Result α E} {v : α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : r = .Ok v := by
  cases r with
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    have := core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective h)
    subst this; rfl
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at h

open Lean Meta Elab Tactic in
/-- O(N) BFS over local `GoodELen m a b` hypotheses to close `GoodELen m src dst`. -/
private def closeGoodELen (goal : MVarId) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  unless target.isAppOf ``GoodELen && target.getAppNumArgs == 3 do return false
  let #[m, src, dst] := target.getAppArgs | return false
  if ← isDefEq src dst then
    let pf ← mkAppM ``goodELen_refl #[m, src]
    goal.assign pf
    return true
  let lctx ← getLCtx
  let mut branchOks : Array (Expr × Expr × Expr) := #[]
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty := (← instantiateMVars decl.type).consumeMData.headBeta
    if ty.isAppOf ``Eq && ty.getAppNumArgs == 3 then
      let lhs := ty.getAppArgs[1]!.consumeMData.headBeta
      let rhs := ty.getAppArgs[2]!.consumeMData.headBeta
      if lhs.isAppOf ``core.result.Result.Insts.CoreOpsTry.branch && rhs.isAppOf ``Result.ok then
        let okVal := rhs.getAppArgs[rhs.getAppNumArgs - 1]!.consumeMData.headBeta
        if okVal.isAppOf ``core.ops.control_flow.ControlFlow.Continue then
          let r := lhs.getAppArgs[lhs.getAppNumArgs - 1]!
          let v := okVal.getAppArgs[okVal.getAppNumArgs - 1]!
          branchOks := branchOks.push (r, v, decl.toExpr)
  let mut edges : Array (Expr × Expr × Expr) := #[]
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty := (← instantiateMVars decl.type).consumeMData.headBeta
    if ty.isAppOf ``GoodELen && ty.getAppNumArgs == 3 then
      let #[m', a, b] := ty.getAppArgs | continue
      if (← isDefEq m' m) then
        edges := edges.push (a, b, decl.toExpr)
    else if let .forallE _ _ (.forallE _ eqTy body _) _ := ty then
      if body.isAppOf ``GoodELen && body.getAppNumArgs == 3 &&
         eqTy.isAppOf ``Eq && eqTy.getAppNumArgs == 3 then
        let #[m', a, b] := body.getAppArgs | continue
        if (← isDefEq m' m) then
          let lhs := eqTy.getAppArgs[1]!.consumeMData.headBeta
          for (r, v, bPf) in branchOks do
            if (← isDefEq lhs r) then
              let eqOk ← mkAppM ``branch_continue_eq_ok #[bPf]
              edges := edges.push (a, b, mkApp2 decl.toExpr v eqOk)
              break
  let mut visited : Array Expr := #[src]
  let mut queue : Array (Expr × Expr) := #[]
  for (a, b, e) in edges do
    if (← isDefEq src a) then
      if (← isDefEq b dst) then
        goal.assign e
        return true
      visited := visited.push b
      queue := queue.push (b, e)
  let mut head := 0
  while head < queue.size do
    let (cur, pf) := queue[head]!
    head := head + 1
    for (a, b, e) in edges do
      if (← isDefEq cur a) then
        let mut seen := false
        for v in visited do
          if (← isDefEq v b) then seen := true; break
        if seen then continue
        let pf' ← mkAppM ``goodELen_trans #[pf, e]
        if (← isDefEq b dst) then
          goal.assign pf'
          return true
        visited := visited.push b
        queue := queue.push (b, pf')
  return false

open Lean Meta Elab Tactic in
scoped elab "try_close_goodE" : tactic => do
  let goal ← getMainGoal
  if ← closeGoodELen goal then
    replaceMainGoal []
  else
    throwError "could not close GoodELen goal"

open Lean Meta Elab Tactic in
/-- Split a product or conjunction hypothesis recursively so `try_effects` sees individual components. -/
private partial def splitProds (goal : MVarId) (fvar : FVarId) : MetaM MVarId := goal.withContext do
  let ty ← whnfR (← fvar.getType)
  if ty.isAppOf ``Prod || ty.isAppOf ``And then
    let sgs ← goal.cases fvar
    if let #[sub] := sgs then
      let mut cur := sub.mvarId
      for f in sub.fields do
        if let .fvar id := f then
          cur ← splitProds cur id
      return cur
  return goal

scoped syntax "try_side" : tactic

open Lean Meta Elab Tactic in
/-- Find the `beam.BeamModule` argument of `GoodELen` inside a `HoldsG` postcondition. -/
private partial def findGoodEModule? (e : Expr) : Option Expr :=
  if e.isAppOf ``GoodELen && e.getAppNumArgs >= 1 then
    some e.getAppArgs[0]!
  else match e with
    | .lam _ _ b _ => findGoodEModule? b
    | .forallE _ d b _ => findGoodEModule? d <|> findGoodEModule? b
    | .app f a => findGoodEModule? f <|> findGoodEModule? a
    | .letE _ _ v b _ => findGoodEModule? v <|> findGoodEModule? b
    | _ => none

open Lean Meta Elab Tactic in
def tryWorkerProof (action : Expr) (targetMod? : Option Expr := none) : TacticM (Option Expr) := do
  let some operation := action.getAppFn.constName? | return none
  let candidates? :=
    if (``FnLift).isPrefixOf operation then
      let s := operation.getString!
      let wNames :=
        if s == "prim0" then
          [``NarrowTryWorkers.WorkerE.prim0_non_try, ``NarrowTryBase.WorkerE.prim0_none]
        else if s == "prim1" then
          [``NarrowTryWorkers.WorkerE.prim1_non_try, ``NarrowTryBase.WorkerE.prim1_none]
        else if s == "emit" then
          [``NarrowTryWorkers.WorkerE.emit_non_try, ``NarrowTryBase.WorkerE.emit]
        else [Name.str `BeamcProofs.Top.NarrowTryBase.WorkerE s]
      let w2Name := Name.str `BeamcProofs.Top.NarrowTryWorkers.WorkerE s
      let dName := Name.str `BeamcProofs.Top.NarrowTryData s
      let bName := Name.str `BeamcProofs.Top.NarrowTryBitstring s
      some (wNames ++ [w2Name, dName, bName])
    else
      let fName := Name.str `BeamcProofs.Top.NarrowTryBase.FinishE operation.getString!
      some [fName]
  let some candidates := candidates? | return none
  let env ← getEnv
  let appArgs := action.getAppArgs
  for proofName in candidates do
    if !env.contains proofName then continue
    let savedTry ← saveState
    let ok? ← (do
      let proof ← mkConstWithFreshMVarLevels proofName
      let mut res := proof
      let mut idx := 0
      repeat
        let type ← inferType res
        if type.isAppOf ``HoldsG then break
        let type ← whnfR type
        let .forallE _ dom _ bi := type | break
        if bi == .implicit || bi == .strictImplicit then
          if let (some m, true) := (targetMod?, dom.isConstOf ``beam.BeamModule) then
            res := mkApp res m
          else
            let mv ← mkFreshExprMVar dom
            res := mkApp res mv
        else if (← isProp dom) then
          let goal ← mkFreshExprMVar dom
          let saved ← getGoals
          setGoals [goal.mvarId!]
          let ok ← try
              evalTactic (← `(tactic| try_side))
              pure (← getGoals).isEmpty
            catch _ => pure false
          setGoals saved
          unless ok do return none
          res := mkApp res (← instantiateMVars goal)
        else if idx < appArgs.size then
          let arg := appArgs[idx]!
          if (← isDefEq (← inferType arg) dom) then
            res := mkApp res arg
            idx := idx + 1
          else
            return none
        else return none
      return some res)
    if let some res := ok? then
      return some res
    savedTry.restore
  return none

open Lean Meta Elab Tactic in
scoped elab "try_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  unless target.isAppOf ``HoldsG do throwError "expected a HoldsG goal, got {target}"
  let #[_, action, post, pre] := target.getAppArgs | throwError "bad HoldsG arity"
  let targetMod? := findGoodEModule? post
  let written := action.consumeMData.headBeta
  if written.isLet then
    evalTactic (← `(tactic| dsimp only))
    return
  let isBind (e : Expr) := e.isAppOf ``Bind.bind || e.isAppOf ``Aeneas.Std.bind || e.isAppOf ``Std.bind
  let action ← if written.isAppOf ``Eq.ndrec_symm || isBind written then pure written else whnfCore written
  if action.isLet then
    evalTactic (← `(tactic| dsimp only))
    return
  if action.isAppOf ``dite then
    let branches ← goal.apply (← mkConstWithFreshMVarLevels ``holdsG_dite)
    let mut kept := #[]
    for b in branches do
      let (_, b) ← b.intro `branchCond
      kept := kept.push b
    replaceMainGoal kept.toList
    return
  if action.isAppOf ``ite then
    let branches ← goal.apply (← mkConstWithFreshMVarLevels ``holdsG_ite)
    replaceMainGoal branches
    return
  if action.isAppOf ``Result.ok then
    let [sub] ← goal.apply (← mkConstWithFreshMVarLevels ``holdsG_ok)
      | throwError "expected ok subgoal"
    let (hp, sub) ← sub.intro `hp
    let sub ← splitProds sub hp
    replaceMainGoal [sub]
    evalTactic (← `(tactic| (
      first
      | exact goodELen_refl _ _
      | assumption
      | trivial
      | try_close_goodE
      | try_residual_ok_absurd
      | (refine goodELen_trans ?_ (goodELen_of_fields rfl rfl rfl rfl); try_close_goodE)
      | (intro _ hok; first | cases hok | try_residual_ok_absurd)
      | (intro _ _; first | exact goodELen_refl _ _ | try_close_goodE | try_residual_ok_absurd))))
    return
  if isBind action then
    let first := action.getAppArgs[action.getAppNumArgs - 2]!.consumeMData.headBeta
    if let some proof ← tryWorkerProof first targetMod? then
      let proofTy ← inferType proof
      if proofTy.isAppOf ``HoldsG then
        let #[_, _, _, pPre] := proofTy.getAppArgs | throwError "bad worker HoldsG"
        let mono ← mkFreshExprSyntheticOpaqueMVar (← mkArrow pre pPre)
        let saved ← getGoals
        setGoals [mono.mvarId!]
        let monoOk ← try
            let (hp, mSub) ← mono.mvarId!.intro `hp
            let mSub ← splitProds mSub hp
            setGoals [mSub]
            evalTactic (← `(tactic| first | trivial | assumption | try_close_goodE))
            pure (← getGoals).isEmpty
          catch _ => pure false
        setGoals saved
        if monoOk then
          let pMono ← mkAppM ``holdsG_mono #[proof, ← instantiateMVars mono]
          let savedApply ← saveState
          let gs ← goal.apply (← mkConstWithFreshMVarLevels ``holdsG_bind_mid_keep)
          let pair? := match gs with
            | [h1, sub] => some (h1, sub)
            | [h1, sub, _] => some (h1, sub)
            | _ => none
          if let some (h1, sub) := pair? then
            if (← isDefEq (← h1.getType) (← inferType pMono)) then
              h1.assign pMono
              let (value, sub) ← sub.intro1
              let (_, sub) ← sub.intro1
              replaceMainGoal [← splitProds sub value]
              return
          savedApply.restore
    let [sub] ← goal.apply (← mkConstWithFreshMVarLevels ``holdsG_bind)
      | throwError "expected bind continuation"
    let (value, sub) ← sub.intro1
    let (_, sub) ← sub.intro1
    replaceMainGoal [← splitProds sub value]
    return
  if action.isAppOf ``Prod.casesOn && action.getAppNumArgs >= 4 then
    let scrut := action.getAppArgs[3]!
    if scrut.isFVar then
      if let #[sub] := (← goal.cases scrut.fvarId!) then
        replaceMainGoal [sub.mvarId]
        return
  if action.isAppOf ``Prod.rec && action.getAppNumArgs >= 5 then
    let scrut := action.getAppArgs[4]!
    if scrut.isFVar then
      if let #[sub] := (← goal.cases scrut.fvarId!) then
        replaceMainGoal [sub.mvarId]
        return
  if written.isAppOf ``Prod.casesOn && written.getAppNumArgs >= 4 then
    let scrut := written.getAppArgs[3]!
    if scrut.isFVar then
      if let #[sub] := (← goal.cases scrut.fvarId!) then
        replaceMainGoal [sub.mvarId]
        return
  if action.isAppOf ``Function.uncurry && action.getAppNumArgs >= 5 then
    let scrut := action.getAppArgs[4]!
    if scrut.isFVar then
      if let #[sub] := (← goal.cases scrut.fvarId!) then
        replaceMainGoal [sub.mvarId]
        return
  -- Handle `let (a, b) := p; ...` regardless of whether elaborated via `match_*`, `Prod.casesOn`,
  -- `Prod.rec`, or `Function.uncurry`: split any `Prod` fvar argument directly on `action`.
  if !isBind action && !action.isAppOf ``Result.ok then
    for a in action.getAppArgs do
      if a.isFVar then
        let aTy ← whnfR (← a.fvarId!.getType)
        if aTy.isAppOf ``Prod then
          if let #[sub] := (← goal.cases a.fvarId!) then
            replaceMainGoal [sub.mvarId]
            return
  if let some proof ← tryWorkerProof action targetMod? then
    let proofTy ← inferType proof
    if proofTy.isAppOf ``HoldsG then
      let #[_, _, pPost, pPre] := proofTy.getAppArgs | throwError "bad worker HoldsG"
      let mono ← mkFreshExprSyntheticOpaqueMVar (← mkArrow pre pPre)
      let saved ← getGoals
      setGoals [mono.mvarId!]
      let monoOk ← try
          let (hp, mSub) ← mono.mvarId!.intro `hp
          let mSub ← splitProds mSub hp
          setGoals [mSub]
          evalTactic (← `(tactic| first | trivial | assumption | try_close_goodE))
          pure (← getGoals).isEmpty
        catch _ => pure false
      setGoals saved
      if monoOk then
        let pMono ← mkAppM ``holdsG_mono #[proof, ← instantiateMVars mono]
        if (← isDefEq (← goal.getType) (← inferType pMono)) then
          goal.assign pMono
          replaceMainGoal []
          return
      -- Fallback for tail-position `GoodELen m cur (proj out)` → `GoodELen m self (proj out)`
      if let (some m, true) := (targetMod?, pPost.isLambda && post.isLambda) then
        if pPost.bindingBody!.isAppOf ``GoodELen && post.bindingBody!.isAppOf ``GoodELen then
          let s2 := pPost.bindingBody!.getAppArgs[1]!
          let s1 := post.bindingBody!.getAppArgs[1]!
          let linkTy ← mkArrow pre (← mkAppM ``GoodELen #[m, s1, s2])
          let linkMv ← mkFreshExprSyntheticOpaqueMVar linkTy
          let saved2 ← getGoals
          setGoals [linkMv.mvarId!]
          let linkOk ← try
              let (hp, lSub) ← linkMv.mvarId!.intro `hp
              let lSub ← splitProds lSub hp
              setGoals [lSub]
              evalTactic (← `(tactic| first | exact goodELen_refl _ _ | try_close_goodE))
              pure (← getGoals).isEmpty
            catch _ => pure false
          setGoals saved2
          if linkOk then
            let pf ← mkAppM ``holdsG_tail_trans #[proof, ← instantiateMVars linkMv]
            if (← isDefEq (← goal.getType) (← inferType pf)) then
              goal.assign pf
              replaceMainGoal []
              return
  let normalized ← goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 1 action))
  replaceMainGoal [normalized]
  evalTactic (← `(tactic| first
    | exact holdsG_fail
    | split
    | simp only [uncurry_apply_pair, alloc.vec.Vec.deref_mut, lift, bind_ok]
    | simp only [core.result.Result.Insts.CoreOpsTry.branch]
    | simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | dsimp only
    | (exfalso; apply (fun (n : Aeneas.Std.Never) => nomatch n); assumption)))

scoped macro "try_effects" : tactic =>
  `(tactic| repeat' try_step)

private theorem cons_element_no_edge {dst list : ssa.ValId} {head : Bool} {ins : ssa.SsaInstr}
    (h : ssa.lift.cons_element_instr dst list head = ok ins) :
    ssa.verify.instr_edge ins = ok none := by
  unfold ssa.lift.cons_element_instr at h
  split at h <;> (obtain rfl := Result.ok_injective h; rfl)

private theorem make_tuple_no_edge {dst : ssa.ValId} {elems : alloc.vec.Vec ssa.ValId} {ins : ssa.SsaInstr}
    (h : ssa.lift.make_tuple_instr dst elems = ok ins) :
    ssa.verify.instr_edge ins = ok none := by
  obtain rfl := Result.ok_injective h; rfl

private theorem tuple_element_no_edge {dst tuple : ssa.ValId} {idx : U32} {ins : ssa.SsaInstr}
    (h : ssa.lift.tuple_element_instr dst tuple idx = ok ins) :
    ssa.verify.instr_edge ins = ok none := by
  obtain rfl := Result.ok_injective h; rfl

private theorem constant_no_edge {dst : ssa.ValId} {c : ssa.lift.TermConstant} {ins : ssa.SsaInstr}
    (h : ssa.lift.constant_instr dst c = ok ins) :
    ssa.verify.instr_edge ins = ok none := by
  unfold ssa.lift.constant_instr at h
  cases c <;> (obtain rfl := Result.ok_injective h; rfl)

private theorem comparison_no_edge {dst lhs rhs : ssa.ValId} {op : ssa.CmpOp} {ins : ssa.SsaInstr}
    (h : ssa.lift.comparison_instr dst op lhs rhs = ok ins) :
    ssa.verify.instr_edge ins = ok none := by
  unfold ssa.lift.comparison_instr at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h; rfl

private theorem effect_primitive_no_edge {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {fail1 : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (hf : fail1 = none) (h : ssa.lift.effect_primitive op args fail1 = ok ins) :
    ssa.verify.instr_edge ins = ok none := by
  subst hf; obtain rfl := Result.ok_injective h; simp [ssa.verify.instr_edge]

private theorem map_put_no_edge {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {fail1 : Option ssa.BlockId} {exact : Bool} {ins : ssa.SsaInstr}
    (hf : fail1 = none) (h : ssa.lift.map_put_instr dst args fail1 exact = ok ins) :
    ssa.verify.instr_edge ins = ok none := by
  subst hf
  unfold ssa.lift.map_put_instr ssa.lift.result_primitive at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h; simp [ssa.verify.instr_edge]

private theorem bitstring_create_no_edge {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {unit : U32} {fail1 : Option ssa.BlockId} {segs : alloc.vec.Vec ssa.BsSegment}
    {ins : ssa.SsaInstr}
    (hf : fail1 = none) (h : ssa.lift.bitstring_create_instr dst args fail1 unit segs = ok ins) :
    ssa.verify.instr_edge ins = ok none := by
  subst hf
  unfold ssa.lift.bitstring_create_instr ssa.lift.result_primitive at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h; simp [ssa.verify.instr_edge]

private theorem bitstring_create_not_try {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {unit : U32} {fail1 : Option ssa.BlockId} {segs : alloc.vec.Vec ssa.BsSegment}
    {ins : ssa.SsaInstr}
    (h : ssa.lift.bitstring_create_instr dst args fail1 unit segs = ok ins) :
    ¬ IsTryEdgeInstr ins := by
  unfold ssa.lift.bitstring_create_instr ssa.lift.result_primitive at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h
  simp [IsTryEdgeInstr]

macro_rules
  | `(tactic| try_side) => `(tactic| first
    | assumption
    | trivial
    | rfl
    | (exact cons_element_no_edge (by assumption))
    | (exact make_tuple_no_edge (by assumption))
    | (exact tuple_element_no_edge (by assumption))
    | (exact constant_no_edge (by assumption))
    | (exact comparison_no_edge (by assumption))
    | (exact effect_primitive_no_edge rfl (by assumption))
    | (exact map_put_no_edge rfl (by assumption))
    | (exact bitstring_create_no_edge rfl (by assumption))
    | (exact bitstring_create_not_try (by assumption))
    | (intro h; cases h)
    | (simp [IsTryEdgeInstr])
    | (simp [ssa.verify.instr_edge]))

/-- `FnLift.lift_bs_match_loop.body` preserves `GoodELen`. -/
theorem lift_bs_match_loop_body_goodELen
    (s : Slice String) (a : Array U32 7#usize) (s1 : String)
    (v : alloc.vec.Vec String) (v1 : alloc.vec.Vec beam.ExportEntry)
    (v2 : alloc.vec.Vec beam.ImportEntry) (v3 : alloc.vec.Vec beam.FunEntry)
    (v4 : alloc.vec.Vec (alloc.vec.Vec U8)) (v5 : alloc.vec.Vec beam.NativeRecordDef)
    (v6 : alloc.vec.Vec beam.LineEntry) (v7 : alloc.vec.Vec U8)
    (v8 : alloc.vec.Vec beam.BeamInstr) (i i1 i2 : U32)
    (v9 : alloc.vec.Vec beam.ExportEntry) (v10 : alloc.vec.Vec U8)
    (v11 : alloc.vec.Vec String) (v12 v13 v14 : alloc.vec.Vec U8)
    (o : Option (U32 × U32)) (v15 : alloc.vec.Vec (U32 × U32)) (i3 : U32)
    (mc : ssa.program.ModCtx) (s2 : Slice ssa.LitNode) (idx : Usize)
    (fail_lab : U32) (ctx_v : ssa.ValId) (l : Slice beam.BeamArg)
    (code : ∀ ins ∈ v8.val, LiftAdmit.Certified ins)
    (self : FnLift) (k : Usize) :
    HoldsG
      (FnLift.lift_bs_match_loop.body s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2
        v9 v10 v11 v12 v13 v14 o v15 i3 mc s2 idx fail_lab ctx_v l self k)
      (flowGoodG (fun c => GoodELen
        { «name» := s1, atoms := v, exports := v1, imports := v2, funs := v3,
          literals := v4, records := v5, lines := v6, type_chunk := v7, code := v8,
          max_opcode := i, label_count := i1, function_count := i2, locals := v9,
          strings := v10, line_files := v11, meta_chunk := v12, attr_chunk := v13,
          cinf_chunk := v14, on_load := o, nifs := v15, code_format := i3 } self c.1)
        (fun out => ∀ u, out.1 = .Ok u → GoodELen
          { «name» := s1, atoms := v, exports := v1, imports := v2, funs := v3,
            literals := v4, records := v5, lines := v6, type_chunk := v7, code := v8,
            max_opcode := i, label_count := i1, function_count := i2, locals := v9,
            strings := v10, line_files := v11, meta_chunk := v12, attr_chunk := v13,
            cinf_chunk := v14, on_load := o, nifs := v15, code_format := i3 } self out.2))
      True := by
  intro out _ run
  unfold FnLift.lift_bs_match_loop.body at run
  dsimp only at run
  split at run
  · obtain ⟨⟨r, s'⟩, cmdRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      obtain rfl := Result.ok_injective run
      exact BeamcProofs.Top.NarrowTryBsMatchCmd.lift_bs_match_command_holdsOk
        self _ l k ctx_v fail_lab idx code val s' cmdRun
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      obtain ⟨r1, h1, run⟩ := (bind_eq_ok _ _ _).mp run
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h1
      simp only [core.convert.FromSame.from, Bind.bind, bind_ok] at h1
      obtain rfl := Result.ok_injective h1
      obtain rfl := Result.ok_injective run
      intro _ heq; cases heq
  · obtain rfl := Result.ok_injective run
    intro _ _; exact goodELen_refl _ _

/-- `FnLift.lift_bs_match` preserves `GoodELen` on a `Certified` module. -/
theorem lift_bs_match_goodELen (self : FnLift) (input : LiftInput) (idx : Usize)
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins) :
    HoldsG (FnLift.lift_bs_match self input idx)
      (fun out => ∀ u, out.1 = .Ok u → GoodELen input.m self out.2) True := by
  intro ⟨res, after⟩ _ run u hres
  subst hres
  unfold FnLift.lift_bs_match at run
  obtain ⟨bi, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ba, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨fail_lab, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ba1, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have h1 := WorkerE.read self input ba1 idx rfl (r, s1) trivial readRun
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    obtain ⟨r1, h1', run⟩ := (bind_eq_ok _ _ _).mp run
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h1'
    simp only [core.convert.FromSame.from, Bind.bind, bind_ok] at h1'
    obtain rfl := Result.ok_injective h1'
    obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
    cases heq
  | Ok ctx_v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    obtain ⟨ba2, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨l, _, run⟩ := (bind_eq_ok _ _ _).mp run
    unfold FnLift.lift_bs_match_loop at run
    have h2 : GoodELen input.m s1 after :=
      BeamcProofs.Opt.Escape.loop_success
        (fun (cs, ck) => FnLift.lift_bs_match_loop.body input.atoms input.extra
          input.m.name input.m.atoms input.m.exports input.m.imports input.m.funs
          input.m.literals input.m.records input.m.lines input.m.type_chunk
          input.m.code input.m.max_opcode input.m.label_count input.m.function_count
          input.m.locals input.m.strings input.m.line_files input.m.meta_chunk
          input.m.attr_chunk input.m.cinf_chunk input.m.on_load input.m.nifs
          input.m.code_format input.mc input.lits idx fail_lab ctx_v l cs ck)
        (fun c : FnLift × Usize => GoodELen input.m s1 c.1)
        (fun out => ∀ u, out.1 = .Ok u → GoodELen input.m s1 out.2)
        (fun ⟨cs, ck⟩ ⟨cs', ck'⟩ hinv stepRun =>
          goodELen_trans hinv (lift_bs_match_loop_body_goodELen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ code cs ck (cont (cs', ck')) trivial stepRun))
        (fun ⟨cs, ck⟩ out hinv doneRun u' hu' =>
          goodELen_trans hinv (lift_bs_match_loop_body_goodELen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ code cs ck (done out) trivial doneRun u' hu'))
        (s1, 0#usize) (.Ok u, after) (goodELen_refl _ _) run u rfl
    exact goodELen_trans h1 h2

end BeamcProofs.Top.NarrowTryWorkers
/-
Workflow E (Front B, d): the walk's pending branch fields only grow. Every walk function
`x86_step` and `check_x86_entries` reach leaves `pend.branches` as it was, except
`check_x86_branch`, which appends one field.
-/
import BeamcProofs.Sim.MachToIsa.VerifyX86Kind0
import BeamcProofs.Opt.EscapeLoop

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyBranchKeep

open beamc_core BeamcProofs
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Mach BeamcCore.Verify

open Lean Meta Elab Tactic in
/-- Succeeds when the left side of `h` (after `let`/`have` and beta) has the head asked for:
`bind`, `ok`, `split` (an `if` or a `match`) or `matcher` (a `match`, pattern `let`s included).
Cheap: no unfolding, so the walk tactics below never unfold a callee by unification. -/
elab "vbk_h_head" k:ident : tactic => withMainContext do
  let some ld := (← getLCtx).findFromUserName? `h | throwError "no h"
  let ty ← instantiateMVars ld.type
  let some (_, lhs, _) := ty.eq? | throwError "h: not an equation"
  let lhs := (← zetaReduce lhs.cleanupAnnotations).cleanupAnnotations.headBeta.cleanupAnnotations
  let f := lhs.getAppFn.cleanupAnnotations
  match k.getId.toString with
  | "bind" => unless f.isConstOf ``Aeneas.Std.bind do throwError "not bind"
  | "ok" => unless f.isConstOf ``Aeneas.Std.Result.ok do throwError m!"not ok: {f.constName?} {(← isMatcherApp lhs)} {lhs}"
  | "split" =>
    unless f.isConstOf ``ite || f.isConstOf ``dite || (← isMatcherApp lhs) do
      throwError m!"not split: head {f} {f.constName?}"
  | "uncurry" =>
    unless (match f.constName? with | some n => n.toString.endsWith "uncurry" | none => false) do
      throwError m!"not uncurry: head {f} {f.constName?}"
  | "matcher" =>
    let curried := match f.constName? with
      | some n => n.toString.endsWith "uncurry"
      | none => false
    unless curried || (← isMatcherApp lhs) do throwError m!"not matcher: head {f} {f.constName?}"
  | _ => throwError "vbk_h_head: unknown kind"

open Lean Meta Elab Tactic in
set_option hygiene false in
/-- `h` is `uncurry f x = _` with `x` a variable: case `x` into its pair and apply `f`. -/
elab "vbk_unc" : tactic => do
  let step : TacticM Bool := withMainContext do
    let some ld := (← getLCtx).findFromUserName? `h | throwError "no h"
    let ty ← instantiateMVars ld.type
    let some (_, lhs, _) := ty.eq? | throwError "h: not an equation"
    let lhs := (← zetaReduce lhs.cleanupAnnotations).cleanupAnnotations.headBeta.cleanupAnnotations
    unless lhs.getAppFn.cleanupAnnotations.isConstOf ``Aeneas.Std.uncurry do return false
    let x := lhs.appArg!.cleanupAnnotations
    let xs ← Term.exprToSyntax x
    evalTactic (← `(tactic| rw [← Prod.mk.eta (p := $xs)] at h))
    evalTactic (← `(tactic| simp only [Aeneas.Std.uncurry_apply_pair] at h))
    return true
  unless (← step) do throwError "not uncurry"
  for _ in [0:8] do
    unless (← step) do break

open Lean Meta Elab Tactic in
set_option hygiene false in
/-- `h`'s head is an `if c` (after `have`s): case on `c` and take the branch, so the split is the
head one, never an inner `if`. -/
elab "vbk_isplit" : tactic => withMainContext do
  try evalTactic (← `(tactic| dsimp (config := { zeta := true }) only at h)) catch _ => pure ()
  withMainContext do
    let some ld := (← getLCtx).findFromUserName? `h | throwError "no h"
    let ty ← instantiateMVars ld.type
    let some (_, lhs, _) := ty.eq? | throwError "h: not an equation"
    let lhs := lhs.cleanupAnnotations.headBeta.cleanupAnnotations
    unless lhs.getAppFn.cleanupAnnotations.isConstOf ``ite do throwError "not ite"
    let c := lhs.getAppArgs[1]!
    if c.hasLooseBVars then throwError "ite condition under a binder"
    let cs ← Term.exprToSyntax c
    evalTactic (← `(tactic| by_cases hc : $cs))
    evalTactic (← `(tactic| all_goals first | rw [if_pos hc] at h | rw [if_neg hc] at h))

set_option hygiene false in
/-- Take the head bind of `h` (seeing through a pattern `let` first). -/
macro "vbk_bnd" : tactic => `(tactic| first
  | (vbk_unc; vbk_h_head bind; obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
  | (vbk_h_head bind; obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
  | (vbk_h_head matcher; change (Std.bind _ _) = _ at h; obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h))

set_option hygiene false in
/-- Take the head bind of `h`, naming its value `x` and equation `hx`. -/
macro "vbk_bndx" x:ident hx:ident : tactic => `(tactic| first
  | (vbk_unc; vbk_h_head bind; obtain ⟨$x, $hx, h⟩ := (bind_eq_ok _ _ _).mp h)
  | (vbk_h_head bind; obtain ⟨$x, $hx, h⟩ := (bind_eq_ok _ _ _).mp h)
  | (vbk_h_head matcher; change (Std.bind _ _) = _ at h; obtain ⟨$x, $hx, h⟩ := (bind_eq_ok _ _ _).mp h))

set_option hygiene false in
/-- Split the head `if` / `match` of `h` (seeing through `have` and a pattern `let`). -/
macro "vbk_spl" : tactic => `(tactic| first
  | vbk_isplit
  | (vbk_unc; vbk_isplit)
  | (vbk_unc; vbk_h_head split; split at h)
  | (vbk_unc; dsimp (config := { zeta := true }) only at h; vbk_h_head split; split at h)
  | (dsimp (config := { zeta := true }) only at h; vbk_h_head split; split at h)
  | (vbk_h_head split; split at h)
  | (vbk_h_head matcher; change (if _ then _ else _) = _ at h; split at h))

set_option hygiene false in
/-- Make `h` an `ok _ = ok _` leaf. -/
macro "vbk_okh" : tactic => `(tactic| first
  | vbk_h_head ok
  | (vbk_unc; vbk_h_head ok)
  | (vbk_h_head matcher; change ok _ = _ at h))

set_option hygiene false in
/-- A leaf `ok (r, w') = ok res`: `res.2` is `w'`, closed by `t`. -/
macro "vbk_kfin" t:term : tactic => `(tactic| (
  vbk_okh
  simp only [Result.ok.injEq] at h
  subst h
  exact $t))

set_option hygiene false in
/-- A leaf that leaves the walk as it came in. -/
macro "vbk_rfin" : tactic => `(tactic| (
  vbk_okh
  simp only [Result.ok.injEq] at h
  subst h
  rfl))

set_option hygiene false in
/-- An error leaf: `verr`, then `ok (Err ce, w)`. -/
macro "vbk_efin" : tactic => `(tactic| (vbk_bnd; vbk_rfin))

set_option maxHeartbeats 100000

theorem kb_cover {prog out prims w s l v res}
    (h : encode.verify.cover prog out prims w s l v = ok res) :
    res.2.pend.branches = w.pend.branches := by
  unfold encode.verify.cover at h
  iterate 4 vbk_bnd
  vbk_spl
  · vbk_rfin
  · vbk_bnd; vbk_rfin

theorem kb_check_ret {prog out prims w pc res}
    (h : encode.verify.check_ret prog out prims w pc = ok res) :
    res.2.pend.branches = w.pend.branches := by
  unfold encode.verify.check_ret at h
  vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_bnd
    vbk_spl
    · vbk_bndx x hx
      vbk_kfin kb_cover hx
    · vbk_efin
  · vbk_efin

theorem kb_field_table {prog out prims w fi pc field res}
    (h : encode.verify.field_table prog out prims w fi pc field = ok res) :
    res.2.pend.branches = w.pend.branches := by
  unfold encode.verify.field_table at h
  iterate 5 vbk_bnd
  vbk_rfin


set_option hygiene false in
/-- A loop body's leaf `ok (cont …) / ok (done …) = ok y`: a mismatch closes, a match is `t`. -/
macro "vbk_lleaf" t:term : tactic => `(tactic| (
  vbk_okh
  simp only [Result.ok.injEq] at h
  first
    | (cases h; done)
    | (simp only [ControlFlow.cont.injEq, ControlFlow.done.injEq] at h; subst h; exact $t)))

theorem kb_claim_reloc {prog out prims w pos sym kind addend zf res}
    (h : encode.verify.claim_reloc prog out prims w pos sym kind addend zf = ok res) :
    res.2.pend.branches = w.pend.branches := by
  unfold encode.verify.claim_reloc at h
  vbk_bnd
  vbk_spl
  · vbk_efin
  · vbk_bnd
    vbk_spl
    · vbk_efin
    · vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_rfin
      · vbk_efin

theorem kb_check_prim {prog out prims w fi loc id res}
    (h : encode.verify.check_prim prog out prims w fi loc id = ok res) :
    res.2.pend.branches = w.pend.branches := by
  unfold encode.verify.check_prim at h
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_spl
  · vbk_efin
  vbk_spl
  · vbk_efin
  repeat vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_spl
  · vbk_efin
  vbk_spl
  · vbk_efin
  repeat vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd
  vbk_spl
  · repeat vbk_bnd
    vbk_rfin
  · vbk_efin

theorem kb_stub_mark {w t sym addend res}
    (h : encode.verify.stub_mark w t sym addend = ok res) :
    res.pend.branches = w.pend.branches := by
  unfold encode.verify.stub_mark at h
  vbk_bnd; vbk_bnd
  vbk_spl
  · repeat vbk_bnd
    vbk_rfin
  · repeat vbk_bnd
    vbk_rfin

theorem kb_claim_stub_relocs_loop {prog out prims w t relocs zf ok1 r res}
    (h : encode.verify.claim_stub_relocs_loop prog out prims w t relocs zf ok1 r = ok res) :
    res.1.pend.branches = w.pend.branches := by
  unfold encode.verify.claim_stub_relocs_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => x.1.pend.branches = w.pend.branches)
    (fun r => r.1.pend.branches = w.pend.branches) ?_ ?_ _ _ rfl h
  all_goals
    intro x y hx h
    change encode.verify.claim_stub_relocs_loop.body _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.claim_stub_relocs_loop.body at h
    vbk_spl
    · vbk_bnd; vbk_bnd
      vbk_bndx c hc
      vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
      vbk_lleaf ((kb_cover hc).trans hx)
    · vbk_lleaf hx

theorem kb_claim_stub_relocs {prog out prims w t relocs zf res}
    (h : encode.verify.claim_stub_relocs prog out prims w t relocs zf = ok res) :
    res.2.pend.branches = w.pend.branches := by
  unfold encode.verify.claim_stub_relocs at h
  vbk_bndx x hx
  vbk_spl
  · vbk_kfin (kb_claim_stub_relocs_loop hx)
  · vbk_bnd; vbk_kfin (kb_claim_stub_relocs_loop hx)

theorem kb_cover_stub_code {prog out prims w t n relocs res}
    (h : encode.verify.cover_stub_code prog out prims w t n relocs = ok res) :
    res.pend.branches = w.pend.branches := by
  unfold encode.verify.cover_stub_code encode.verify.cover_stub_code_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => x.1.pend.branches = w.pend.branches)
    (fun r => r.pend.branches = w.pend.branches) ?_ ?_ _ _ rfl h
  · rintro ⟨x, k⟩ ⟨x', k'⟩ hx hb
    try dsimp only at *
    change encode.verify.cover_stub_code_loop.body _ _ _ _ _ _ _ _ = _ at hb
    unfold encode.verify.cover_stub_code_loop.body at hb
    split at hb
    swap
    · simp at hb
    simp only [lift, bind_ok] at hb
    obtain ⟨b, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨x1, hx1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    split at hx1
    · cases Result.ok_injective hx1; exact hx
    · obtain ⟨_, _, hx1⟩ := (bind_eq_ok _ _ _).mp hx1
      obtain ⟨⟨_, wc⟩, hc, hx1⟩ := (bind_eq_ok _ _ _).mp hx1
      cases Result.ok_injective hx1
      exact (kb_cover hc).trans hx
  · rintro ⟨x, k⟩ y hx hb
    try dsimp only at *
    change encode.verify.cover_stub_code_loop.body _ _ _ _ _ _ _ _ = _ at hb
    unfold encode.verify.cover_stub_code_loop.body at hb
    split at hb
    · simp only [lift, bind_ok] at hb
      have h := hb
      clear hb
      repeat vbk_bnd
      cases Result.ok_injective h
    · simp only [ok.injEq, done.injEq] at hb
      subst hb; exact hx

theorem kb_check_x86_stub {prog out prims w t want relocs res}
    (h : encode.verify.check_x86_stub prog out prims w t want relocs = ok res) :
    res.2.pend.branches = w.pend.branches := by
  unfold encode.verify.check_x86_stub at h
  vbk_spl
  · vbk_efin
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd
    vbk_bndx x hx
    vbk_bndx y hy
    vbk_bnd
    vbk_spl
    · repeat vbk_bnd
      vbk_kfin ((kb_claim_stub_relocs hy).trans (kb_cover_stub_code hx))
    · vbk_bnd; vbk_kfin ((kb_claim_stub_relocs hy).trans (kb_cover_stub_code hx))
  · vbk_efin

theorem kb_field_func {prog out prims w fi pc field res}
    (h : encode.verify.field_func prog out prims w fi pc field = ok res) :
    res.2.pend.branches = w.pend.branches := by
  unfold encode.verify.field_func at h
  vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd; exact kb_claim_reloc h
  · vbk_bnd
    vbk_spl
    · vbk_efin
    vbk_bnd; vbk_bnd; vbk_bnd
    vbk_spl
    · vbk_efin
    vbk_bnd
    vbk_spl
    · vbk_efin
    · vbk_rfin

theorem kb_field_prim {prog out prims w fi pc field res}
    (h : encode.verify.field_prim prog out prims w fi pc field = ok res) :
    res.2.pend.branches = w.pend.branches := by
  unfold encode.verify.field_prim at h
  vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  · exact kb_check_prim h

theorem kb_field_reloc {prog out prims w fi pc field res}
    (h : encode.verify.field_reloc prog out prims w fi pc field = ok res) :
    res.2.pend.branches = w.pend.branches := by
  unfold encode.verify.field_reloc at h
  vbk_spl
  · vbk_efin
  · vbk_bnd; vbk_bnd; exact kb_claim_reloc h
  all_goals vbk_efin

theorem kb_field_stub {prog out prims w fi pc field res}
    (h : encode.verify.field_stub prog out prims w fi pc field = ok res) :
    res.2.pend.branches = w.pend.branches := by
  unfold encode.verify.field_stub at h
  vbk_spl
  · vbk_efin
  · vbk_efin
  · vbk_efin
  · vbk_efin
  · vbk_bnd; vbk_bnd
    vbk_spl
    · vbk_efin
    vbk_bnd
    vbk_spl
    · vbk_efin
    vbk_bnd; vbk_bnd
    vbk_spl
    · vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bndx x hx
        vbk_bnd
        vbk_spl
        · vbk_bndx y hy
          have k1 := kb_check_x86_stub hx
          have k2 := kb_stub_mark hy
          vbk_kfin (k2.trans k1)
        · have k1 := kb_check_x86_stub hx
          vbk_bnd; vbk_kfin k1
      · vbk_efin
    · vbk_spl
      · repeat vbk_bnd
        vbk_rfin
      · vbk_efin
  · vbk_efin

theorem kb_field_sym {prog out prims w fi pc field res}
    (h : encode.verify.field_sym prog out prims w fi pc field = ok res) :
    res.2.pend.branches = w.pend.branches := by
  unfold encode.verify.field_sym at h
  vbk_bnd; vbk_bnd
  vbk_bndx x hx
  have hx1 : x.1.pend.branches = w.pend.branches := by
    clear h
    have h := hx
    clear hx
    vbk_spl
    · vbk_rfin
    · vbk_bnd; vbk_bnd; vbk_rfin
    · vbk_rfin
  vbk_spl
  · vbk_bnd; vbk_kfin hx1
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin hx1
  vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin hx1
  · vbk_kfin hx1

theorem kb_check_field {prog out prims w fi pc field res}
    (h : encode.verify.check_field prog out prims w fi pc field = ok res) :
    res.2.pend.branches = w.pend.branches := by
  unfold encode.verify.check_field at h
  split at h
  next => exact kb_field_func h
  next => exact kb_field_reloc h
  next => exact kb_field_sym h
  next => exact kb_field_prim h
  next => exact kb_field_stub h
  next => exact kb_field_table h

theorem kb_check_bytes_loop0 {prog t v text v1 v2 v3 v4 i v5 v6 v7 v8 v9 v10 v11 v12 prims w pc
    v13 v14 n ok1 p res}
    (h : encode.verify.check_bytes_loop0 prog t v text v1 v2 v3 v4 i v5 v6 v7 v8 v9 v10 v11 v12 prims
      w pc v13 v14 n ok1 p = ok res) :
    res.1.pend.branches = w.pend.branches := by
  unfold encode.verify.check_bytes_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => x.1.pend.branches = w.pend.branches)
    (fun r => r.1.pend.branches = w.pend.branches) ?_ ?_ _ _ rfl h
  all_goals
    intro x y hx h
    change encode.verify.check_bytes_loop0.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.check_bytes_loop0.body at h
    vbk_spl
    · vbk_spl
      · vbk_bnd
        vbk_spl
        · vbk_bnd
          vbk_bndx c hc
          vbk_bnd; vbk_bnd
          vbk_lleaf ((kb_cover hc).trans hx)
        · repeat vbk_bnd
          vbk_lleaf hx
      · vbk_lleaf hx
    · vbk_lleaf hx

theorem kb_check_bytes_loop2 {prog t v text v1 v2 v3 v4 i v5 v6 v7 v8 v9 v10 v11 v12 prims w pc
    v13 v14 n ok1 p res}
    (h : encode.verify.check_bytes_loop2 prog t v text v1 v2 v3 v4 i v5 v6 v7 v8 v9 v10 v11 v12 prims
      w pc v13 v14 n ok1 p = ok res) :
    res.1.pend.branches = w.pend.branches := by
  unfold encode.verify.check_bytes_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => x.1.pend.branches = w.pend.branches)
    (fun r => r.1.pend.branches = w.pend.branches) ?_ ?_ _ _ rfl h
  all_goals
    intro x y hx h
    change encode.verify.check_bytes_loop2.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.check_bytes_loop2.body at h
    vbk_spl
    · vbk_spl
      · vbk_bnd
        vbk_spl
        · vbk_bnd
          vbk_bndx c hc
          vbk_bnd; vbk_bnd
          vbk_lleaf ((kb_cover hc).trans hx)
        · repeat vbk_bnd
          vbk_lleaf hx
      · vbk_lleaf hx
    · vbk_lleaf hx

theorem kb_check_bytes_loop1 {prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 prims w fi pc
    v14 run_ok s s1 k res}
    (h : encode.verify.check_bytes_loop1 prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 prims
      w fi pc v14 run_ok s s1 k = ok res) :
    res.1.pend.branches = w.pend.branches := by
  unfold encode.verify.check_bytes_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => x.1.pend.branches = w.pend.branches)
    (fun r => r.1.pend.branches = w.pend.branches) ?_ ?_ _ _ rfl h
  all_goals
    intro x y hx h
    change encode.verify.check_bytes_loop1.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.check_bytes_loop1.body at h
    vbk_spl
    · vbk_spl
      · vbk_bnd
        vbk_bndx c hc
        vbk_bnd; vbk_bnd
        vbk_lleaf ((kb_check_field hc).trans hx)
      · vbk_lleaf hx
    · vbk_lleaf hx

theorem kb_check_bytes_loop3 {prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 prims w fi pc
    v14 run_ok s s1 k res}
    (h : encode.verify.check_bytes_loop3 prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 prims
      w fi pc v14 run_ok s s1 k = ok res) :
    res.1.pend.branches = w.pend.branches := by
  unfold encode.verify.check_bytes_loop3 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => x.1.pend.branches = w.pend.branches)
    (fun r => r.1.pend.branches = w.pend.branches) ?_ ?_ _ _ rfl h
  all_goals
    intro x y hx h
    change encode.verify.check_bytes_loop3.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.check_bytes_loop3.body at h
    vbk_spl
    · vbk_spl
      · vbk_bnd
        vbk_bndx c hc
        vbk_bnd; vbk_bnd
        vbk_lleaf ((kb_check_field hc).trans hx)
      · vbk_lleaf hx
    · vbk_lleaf hx

theorem kb_check_bytes {prog out prims w fi pc ex res}
    (h : encode.verify.check_bytes prog out prims w fi pc ex = ok res) :
    res.2.pend.branches = w.pend.branches := by
  unfold encode.verify.check_bytes at h
  vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd
  vbk_spl
  · vbk_bnd
    vbk_spl
    · repeat vbk_bnd
      vbk_spl
      · vbk_efin
      · vbk_bndx c hc
        vbk_kfin (kb_cover hc)
    · vbk_bndx x hx
      vbk_spl
      · vbk_bnd
        vbk_bndx y hy
        vbk_spl
        · vbk_kfin ((kb_check_bytes_loop1 hy).trans (kb_check_bytes_loop0 hx))
        · vbk_kfin ((kb_check_bytes_loop1 hy).trans (kb_check_bytes_loop0 hx))
      · vbk_bnd; vbk_kfin (kb_check_bytes_loop0 hx)
  · vbk_bndx x hx
    vbk_spl
    · vbk_bnd
      vbk_bndx y hy
      vbk_spl
      · vbk_kfin ((kb_check_bytes_loop3 hy).trans (kb_check_bytes_loop2 hx))
      · vbk_kfin ((kb_check_bytes_loop3 hy).trans (kb_check_bytes_loop2 hx))
    · vbk_bnd; vbk_kfin (kb_check_bytes_loop2 hx)

theorem kb_x86_straight_len {prog out prims w fi s pc outlined ex res}
    (h : encode.verify.x86_straight_len prog out prims w fi s pc outlined ex = ok res) :
    res.2.pend.branches = w.pend.branches := by
  unfold encode.verify.x86_straight_len at h
  iterate 6 vbk_bnd
  have k := kb_check_bytes h
  exact k

theorem kb_x86_place {prog out prims w s c res}
    (h : encode.verify.x86_place prog out prims w s c = ok res) :
    res.2.1.pend.branches = w.pend.branches := by
  unfold encode.verify.x86_place at h
  have r0 : w.pend.branches = w.pend.branches := rfl
  vbk_spl
  · vbk_spl
    · vbk_bndx x hx
      have k := kb_check_ret hx
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bndx c1 hc1
        vbk_bndx c2 hc2
        vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
        vbk_kfin ((kb_cover hc2).trans ((kb_cover hc1).trans k))
      · vbk_bnd; vbk_kfin k
    · vbk_bnd; vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bndx c1 hc1
      vbk_bndx c2 hc2
      vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
      vbk_kfin ((kb_cover hc2).trans ((kb_cover hc1).trans r0))
  vbk_spl
  · vbk_spl
    · vbk_bndx x hx
      have k := kb_check_ret hx
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bndx c1 hc1
        vbk_bndx c2 hc2
        vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
        vbk_kfin ((kb_cover hc2).trans ((kb_cover hc1).trans k))
      · vbk_bnd; vbk_kfin k
    · vbk_bnd; vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bndx c1 hc1
      vbk_bndx c2 hc2
      vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
      vbk_kfin ((kb_cover hc2).trans ((kb_cover hc1).trans r0))
  vbk_spl
  · vbk_spl
    · vbk_bndx x hx
      have k := kb_check_ret hx
      vbk_bnd
      vbk_spl
      · vbk_kfin k
      · vbk_bnd; vbk_kfin k
    · repeat' (first | vbk_rfin | vbk_efin | vbk_spl)
  · repeat' (first | vbk_rfin | vbk_efin | vbk_spl)

theorem kb_check_entry_bytes_loop {prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 prims w pc
    fixups ok1 fx res}
    (h : encode.verify.check_entry_bytes_loop prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13
      prims w pc fixups ok1 fx = ok res) :
    res.1.pend.branches = w.pend.branches := by
  unfold encode.verify.check_entry_bytes_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => x.1.pend.branches = w.pend.branches)
    (fun r => r.1.pend.branches = w.pend.branches) ?_ ?_ _ _ rfl h
  all_goals
    intro x y hx h
    change encode.verify.check_entry_bytes_loop.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.check_entry_bytes_loop.body at h
    vbk_spl
    · vbk_bnd; vbk_bnd; vbk_bnd
      vbk_bndx c hc
      vbk_bndx z hz
      have hz1 : z.1.pend.branches = c.2.pend.branches := by
        clear h
        have h := hz
        clear hz
        vbk_spl
        · vbk_rfin
        · vbk_bnd; vbk_bnd; vbk_bnd
          vbk_spl
          · vbk_rfin
          · vbk_bnd; vbk_bnd; vbk_rfin
      vbk_bnd
      vbk_lleaf (hz1.trans ((kb_cover hc).trans hx))
    · vbk_lleaf hx

theorem kb_check_entry_bytes {prog out prims w pc bytes fixups res}
    (h : encode.verify.check_entry_bytes prog out prims w pc bytes fixups = ok res) :
    res.2.pend.branches = w.pend.branches := by
  unfold encode.verify.check_entry_bytes at h
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd
    vbk_bndx x hx
    vbk_bndx y hy
    have k := (kb_check_entry_bytes_loop hy).trans (kb_cover hx)
    vbk_spl
    · vbk_kfin k
    · vbk_bnd; vbk_kfin k
  · vbk_efin

theorem kb_x86_entry {prog out prims w fi exp si en res}
    (h : encode.verify.x86_entry prog out prims w fi exp si en = ok res) :
    res.2.1.pend.branches = w.pend.branches := by
  unfold encode.verify.x86_entry at h
  vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_spl
    · vbk_bnd
      vbk_bndx x hx
      have k := kb_check_entry_bytes hx
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_bnd; vbk_kfin k
      · vbk_bnd; vbk_kfin k
    · vbk_rfin
  · vbk_spl
    · vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_efin
      vbk_bnd; vbk_bnd
      vbk_bndx x hx
      have k := kb_check_entry_bytes hx
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd
          vbk_bndx y hy
          have k2 := (kb_check_entry_bytes hy).trans k
          vbk_bnd
          vbk_spl
          · vbk_bnd; vbk_bnd; vbk_kfin k2
          · vbk_bnd; vbk_kfin k2
        · vbk_kfin k
      · vbk_bnd; vbk_kfin k
    · vbk_efin

theorem kb_check_x86_entries_loop {v v1 v2 v3 v4 v5 out prims w hi exp en si run_ok s s1 fi res}
    (h : encode.verify.check_x86_entries_loop v v1 v2 v3 v4 v5 out prims w hi exp en si run_ok s s1 fi
      = ok res) :
    res.1.pend.branches = w.pend.branches := by
  unfold encode.verify.check_x86_entries_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => x.1.pend.branches = w.pend.branches)
    (fun r => r.1.pend.branches = w.pend.branches) ?_ ?_ _ _ rfl h
  all_goals
    intro x y hx h
    change encode.verify.check_x86_entries_loop.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.check_x86_entries_loop.body at h
    vbk_spl
    · vbk_spl
      · vbk_bndx e he
        have k := (kb_x86_entry he).trans hx
        vbk_bnd; vbk_bnd
        vbk_lleaf k
      · vbk_lleaf hx
    · vbk_lleaf hx

theorem kb_check_x86_entries {prog out prims w lo hi res}
    (h : encode.verify.check_x86_entries prog out prims w lo hi = ok res) :
    res.2.pend.branches = w.pend.branches := by
  unfold encode.verify.check_x86_entries at h
  vbk_bnd; vbk_bnd
  vbk_bndx x hx
  have k := kb_check_x86_entries_loop hx
  vbk_spl
  · vbk_kfin k
  · vbk_kfin k

/-! ## The walk's pending branch fields only grow -/

/-- `b`'s pending branch fields extend `a`'s. -/
def Pre (a b : encode.verify.Walk) : Prop :=
  ∃ suf, b.pend.branches.val = a.pend.branches.val ++ suf

theorem Pre.refl (a : encode.verify.Walk) : Pre a a := ⟨[], by simp⟩

theorem Pre.of_keep {a b : encode.verify.Walk} (h : b.pend.branches = a.pend.branches) : Pre a b :=
  ⟨[], by rw [h]; simp⟩

theorem Pre.trans {a b c : encode.verify.Walk} (h1 : Pre a b) (h2 : Pre b c) : Pre a c := by
  obtain ⟨s1, e1⟩ := h1
  obtain ⟨s2, e2⟩ := h2
  exact ⟨s1 ++ s2, by rw [e2, e1, List.append_assoc]⟩

theorem pre_check_x86_branch {prog out prims w fi pc op res}
    (h : encode.verify.check_x86_branch prog out prims w fi pc op = ok res) : Pre w res.2 := by
  unfold encode.verify.check_x86_branch at h
  vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin (Pre.refl _)
  vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin (Pre.refl _)
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin (Pre.refl _)
  vbk_bnd
  vbk_bndx c1 hc1
  vbk_bndx c2 hc2
  vbk_bndx w3 hw3
  have k3 : w3.pend.branches = c2.2.pend.branches := by
    clear h
    have h := hw3
    clear hw3
    vbk_spl
    · repeat vbk_bnd
      vbk_rfin
    · vbk_rfin
  vbk_bnd; vbk_bnd
  vbk_bndx v hv
  vbk_okh
  simp only [Result.ok.injEq] at h
  subst h
  exact ⟨_, by
    show v.val = _
    rw [BeamcProofs.Sim.VerifyX86.vpush_ok hv, k3, kb_cover hc2, kb_cover hc1]⟩

theorem pre_x86_branch_len {prog out prims w fi s pc outlined res}
    (h : encode.verify.x86_branch_len prog out prims w fi s pc outlined = ok res) : Pre w res.2 := by
  unfold encode.verify.x86_branch_len at h
  vbk_spl
  · vbk_bnd; vbk_kfin (Pre.refl _)
  vbk_spl
  · vbk_bnd; vbk_kfin (Pre.refl _)
  iterate 7 vbk_bnd
  have k := pre_check_x86_branch h
  exact k

/-- **`x86_step` only appends pending branch fields.** -/
theorem pre_x86_step {prog out prims w o fi s c ex res}
    (h : encode.verify.x86_step prog out prims w o fi s c ex = ok res) : Pre w res.2.1 := by
  unfold encode.verify.x86_step at h
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin (Pre.refl _)
  vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin (Pre.refl _)
  vbk_bnd; vbk_bnd
  vbk_bndx p hp
  have k1 := Pre.of_keep (kb_x86_place hp)
  vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_bnd; vbk_bnd
    vbk_spl
    · vbk_bnd; vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_spl
          · vbk_bndx z hz
            have k2 := k1.trans (pre_x86_branch_len hz)
            vbk_bnd
            vbk_spl
            · repeat vbk_bnd
              vbk_kfin k2
            · vbk_bnd; vbk_kfin k2
          · vbk_bnd; vbk_kfin k1
        · vbk_spl
          · vbk_bnd; vbk_kfin k1
          · vbk_bndx z hz
            have k2 := k1.trans (Pre.of_keep (kb_x86_straight_len hz))
            vbk_bnd
            vbk_spl
            · vbk_bnd; vbk_bnd
              vbk_spl
              · repeat vbk_bnd
                vbk_kfin k2
              · vbk_bnd; vbk_kfin k2
            · vbk_bnd; vbk_kfin k2
      · vbk_bnd; vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_spl
          · vbk_bndx z hz
            have k2 := k1.trans (pre_x86_branch_len hz)
            vbk_bnd
            vbk_spl
            · repeat vbk_bnd
              vbk_kfin k2
            · vbk_bnd; vbk_kfin k2
          · vbk_bnd; vbk_kfin k1
        · vbk_spl
          · vbk_bnd; vbk_kfin k1
          · vbk_bndx z hz
            have k2 := k1.trans (Pre.of_keep (kb_x86_straight_len hz))
            vbk_bnd
            vbk_spl
            · vbk_bnd; vbk_bnd
              vbk_spl
              · repeat vbk_bnd
                vbk_kfin k2
              · vbk_bnd; vbk_kfin k2
            · vbk_bnd; vbk_kfin k2
    · vbk_bnd; vbk_kfin k1
  · vbk_bnd; vbk_kfin k1

end BeamcProofs.Sim.VerifyBranchKeep

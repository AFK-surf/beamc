/-
The entry and return boundaries of a CoreSSA direct-call splice. A fresh renaming
embeds the callee's environment in the caller's larger environment. Entering the
copy uses a jump; returning from it binds the original destinations in the
continuation block.
-/
import BeamcProofs.Opt.PassSound.Execute

namespace BeamcProofs.Opt.PassSound.Inline

open Spec

/-- Every initialized source value has the same value at its renamed address. -/
def RenamedEnv (rename : Ssa.ValId → Ssa.ValId) (src dst : Ssa.Env) : Prop :=
  ∀ x v, src x = some v → dst (rename x) = some v

theorem RenamedEnv.read {rename src dst} (h : RenamedEnv rename src dst)
    {args vals} (hr : Ssa.getVs src args = some vals) :
    Ssa.getVs dst (args.map rename) = some vals := by
  induction args generalizing vals with
  | nil => exact hr
  | cons a args ih =>
    cases ha : src a with
    | none => simp [Ssa.getVs, ha] at hr
    | some v =>
      cases ht : Ssa.getVs src args with
      | none => simp [Ssa.getVs, ha, ht] at hr
      | some rest =>
        have hv := h a v ha
        have hr' := ih ht
        simpa [Ssa.getVs, hv, hr'] using (show some (v :: rest) = some vals by
          simpa [Ssa.getVs, ha, ht] using hr)

theorem RenamedEnv.write {rename src dst} (h : RenamedEnv rename src dst)
    (inj : Function.Injective rename) (d : Ssa.ValId) (v : Val) :
    RenamedEnv rename (Ssa.setV src d v) (Ssa.setV dst (rename d) v) := by
  intro x val hv
  by_cases hx : x = d
  · simpa [Ssa.setV, hx] using hv
  · have hne : rename x ≠ rename d := fun he => hx (inj he)
    simpa [Ssa.setV, hne] using h x val (by simpa [Ssa.setV, hx] using hv)

theorem RenamedEnv.bind {rename : Ssa.ValId → Ssa.ValId} (inj : Function.Injective rename)
    {ps vals src dst src'} (h : RenamedEnv rename src dst)
    (hs : Ssa.setVs src ps vals = some src') :
    ∃ dst', Ssa.setVs dst (ps.map rename) vals = some dst' ∧ RenamedEnv rename src' dst' := by
  induction ps generalizing vals src dst with
  | nil =>
    cases vals with
    | nil => cases hs; exact ⟨_, rfl, h⟩
    | cons => cases hs
  | cons d ds ih =>
    cases vals with
    | nil => cases hs
    | cons v vs => exact ih (h.write inj d v) hs

/-- The call entry and the jump into the copied entry block bind the same values under
the renaming. The original call would push a frame, while the target jump stays in the
caller. Both transitions leave reductions unchanged. -/
theorem inline_entry {p q : Ssa.Program} {src dst : Ssa.State} {callee base : Nat}
    {dsts args : List Ssa.ValId} {rename : Ssa.ValId → Ssa.ValId}
    (inj : Function.Injective rename) {entry mappedEntry : Ssa.Block}
    (hp : Ssa.blockOf p callee 0 = some entry)
    (hq : Ssa.blockOf q dst.func base = some mappedEntry)
    (hparams : mappedEntry.params = entry.params.map rename)
    (hargs : RenamedEnv id src.env dst.env)
    {s' : Ssa.State} (hs : Ssa.stepInstr p src (.callDirect dsts callee args none) = .next none s') :
    ∃ t', Ssa.stepTerm q dst (.jump base args) = .next none t' ∧
      s'.func = callee ∧ s'.block = 0 ∧ s'.ip = 0 ∧ s'.reds = src.reds ∧
      t'.func = dst.func ∧ t'.block = base ∧ t'.ip = 0 ∧ t'.reds = dst.reds ∧
      RenamedEnv rename s'.env t'.env := by
  cases hread : Ssa.getVs src.env args with
  | none => simp [Ssa.stepInstr, hp, hread] at hs
  | some vals =>
    have htread : Ssa.getVs dst.env args = some vals := by simpa using hargs.read hread
    cases hbind : Ssa.setVs (fun _ => none) entry.params vals with
    | none => simp [Ssa.stepInstr, hp, hread, hbind] at hs
    | some env =>
      have hinit : RenamedEnv rename (fun _ => none) dst.env := by simp [RenamedEnv]
      obtain ⟨mappedEnv, hmap, henv⟩ := RenamedEnv.bind inj hinit hbind
      simp only [Ssa.stepInstr, hp, hread, hbind, Ssa.StepRes.next.injEq] at hs
      obtain ⟨_, rfl⟩ := hs
      refine ⟨{ dst with block := base, ip := 0, env := mappedEnv }, ?_, by exact
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, henv⟩⟩
      simp [Ssa.stepTerm, Ssa.gotoEdge, Ssa.enterBlock, htread, hq, hparams, hmap]

/-- A copied return becomes a jump with renamed operands. The source returns to its saved
caller environment, and the continuation receives the same results in the caller's
environment. This continues to hold if the target still contains dead callee temporaries. -/
theorem inline_return {p q : Ssa.Program} {src dst : Ssa.State} {r : List Ssa.ValId}
    {cont : Nat} {rename : Ssa.ValId → Ssa.ValId} {frame : Ssa.Frame} {stack : List Ssa.Frame}
    (hstack : src.stack = frame :: stack)
    (hcallee : RenamedEnv rename src.env dst.env) (hcaller : RenamedEnv id frame.env dst.env)
    {continuation : Ssa.Block} (hq : Ssa.blockOf q dst.func cont = some continuation)
    (hparams : continuation.params = frame.dsts)
    {s' : Ssa.State} (hs : Ssa.stepTerm p src (.ret r) = .next none s') :
    ∃ t', Ssa.stepTerm q dst (.jump cont (r.map rename)) = .next none t' ∧
      s'.func = frame.func ∧ s'.block = frame.block ∧ s'.ip = frame.ip ∧ s'.reds = src.reds ∧
      t'.func = dst.func ∧ t'.block = cont ∧ t'.ip = 0 ∧ t'.reds = dst.reds ∧
      RenamedEnv id s'.env t'.env := by
  cases hread : Ssa.getVs src.env r with
  | none => simp [Ssa.stepTerm, hread] at hs
  | some vals =>
    have htread := hcallee.read hread
    cases hret : Ssa.setVs frame.env frame.dsts vals with
    | none => simp [Ssa.stepTerm, hread, hstack, hret] at hs
    | some env =>
      obtain ⟨mappedEnv, hmap, henv⟩ := RenamedEnv.bind (rename := id) (fun _ _ h => h) hcaller hret
      simp only [Ssa.stepTerm, hread, hstack, hret, Ssa.StepRes.next.injEq] at hs
      obtain ⟨_, rfl⟩ := hs
      refine ⟨{ dst with block := cont, ip := 0, env := mappedEnv }, ?_, by exact
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, henv⟩⟩
      rw [List.map_id] at hmap
      simp [Ssa.stepTerm, Ssa.gotoEdge, Ssa.enterBlock, htread, hq, hparams, hmap]

private def forwardingCallee : Ssa.Func :=
  ⟨#[⟨[0], [], .ret [0]⟩]⟩

private def forwardingCaller : Ssa.Program :=
  ⟨#[⟨#[⟨[], [.callDirect [1] 1 [0] none], .ret [1]⟩]⟩, forwardingCallee],
    fun _ _ => none⟩

private def splicedCaller : Ssa.Program :=
  ⟨#[⟨#[⟨[], [], .jump 2 [0]⟩, ⟨[1], [], .ret [1]⟩, ⟨[2], [], .jump 1 [2]⟩]⟩,
      forwardingCallee], fun _ _ => none⟩

/-- A complete direct-call splice in the reference CFG. The copied entry
parameter is renamed to a fresh caller-local value and the callee return binds
the result of the call in the continuation. -/
theorem forwarding_call_splice (value : Val) (reds : Nat) :
    let env := Ssa.setV (fun _ => none) 0 value
    let entry : Ssa.State := ⟨0, 0, 0, env, [], reds⟩
    Ssa.runSsa forwardingCaller 3 entry = ([], some (.inl (.val value))) ∧
    Ssa.runSsa splicedCaller 3 entry = ([], some (.inl (.val value))) :=
  ⟨rfl, rfl⟩

end BeamcProofs.Opt.PassSound.Inline

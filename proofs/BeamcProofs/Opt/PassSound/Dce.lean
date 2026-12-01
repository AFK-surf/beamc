/- Remove dead writes with a checked purity condition and retained-operand liveness. -/
import BeamcProofs.Opt.PassSound.Execute

namespace BeamcProofs.Opt.PassSound

open Spec
open Spec.Mach (ForwardSim Star ssaLTS)
open Sim.SsaToMach (Point SsaPoint codeAt eval operands ofInstr ofTerm sourceExecute instr_exec term_exec)

def eraseDead (p : Ssa.Program) (erase : Point → Bool) : Ssa.Program :=
  applyRewrite p ⟨fun pt i => if erase pt then .heapCheck 0 else i, fun _ t => t⟩

/-- A removable effect must write only dead destinations and have no control,
exception, or scheduler effect. Stuck instructions have no outgoing behavior. -/
def DeadEffect (keep : Nat → Prop) (p : Ssa.Program) (i : Ssa.Instr) : Prop :=
  ∀ env, eval env (.run (ofInstr p.primSem i)) = .ok .stuck ∨
    ∃ ds vs, eval env (.run (ofInstr p.primSem i)) = .ok (.write ds vs) ∧
      ∀ d ∈ ds, ¬ keep d

structure DcePlan (p : Ssa.Program) (keep : Keep) (erase : Point → Bool) : Prop where
  uses : ∀ pt c, codeAt p pt = some c → ∀ x ∈ operands c, keep pt.func x
  dead : ∀ f b ip blk i, Ssa.blockOf p f b = some blk → blk.instrs[ip]? = some i →
    erase ⟨f, b, ip⟩ = true → DeadEffect (keep f) p i

theorem constSmall_dead {p keep d n} (hd : ¬ keep d) : DeadEffect keep p (.constSmall d n) := by
  intro env
  exact .inr ⟨[d], [.int n], rfl, by simpa⟩

theorem constAtom_dead {p keep d id} (hd : ¬ keep d) : DeadEffect keep p (.constAtom d id) := by
  intro env
  exact .inr ⟨[d], [.atom id], rfl, by simpa⟩

theorem constNil_dead {p keep d} (hd : ¬ keep d) : DeadEffect keep p (.constNil d) := by
  intro env
  exact .inr ⟨[d], [.nil], rfl, by simpa⟩

private theorem execute_kept {p q : Ssa.Program} {keep s t c}
    (hp : SameParams p q) (h : StateRefines keep true s t)
    (hu : ∀ x ∈ operands c, keep s.func x) :
    ResultRefines keep true (sourceExecute p s (eval s.env c)) (sourceExecute q t (eval t.env c)) := by
  by_cases he : eval s.env c = .ok .stuck
  · rw [he]
    exact .stuck _
  · rw [eval_refines h.env hu he]
    exact execute_refines hp h _

private theorem execute_dead {p q : Ssa.Program} {keep s t i}
    (h : StateRefines keep true s t) (hd : DeadEffect (keep s.func) p i) :
    ResultRefines keep true (sourceExecute p s (eval s.env (.run (ofInstr p.primSem i))))
      (sourceExecute q t (.ok (.write [] []))) := by
  rcases hd s.env with he | ⟨ds, vs, he, hw⟩
  · rw [he]
    exact .stuck _
  · rw [he]
    simp only [sourceExecute]
    cases hs : Ssa.setVs s.env ds vs with
    | none => exact .stuck _
    | some env =>
      exact .next rfl ⟨by simp [h.func_eq, h.block_eq, h.ip_eq], h.env.ignoreWrites (src' := env) hs hw, h.stack, h.reds⟩

theorem dce_step {p keep erase s t} (plan : DcePlan p keep erase)
    (h : StateRefines keep true s t) :
    ResultRefines keep true (Ssa.stepSsa p s) (Ssa.stepSsa (eraseDead p erase) t) := by
  let r : Rewrite := ⟨fun pt i => if erase pt then .heapCheck 0 else i, fun _ t => t⟩
  let q := applyRewrite p r
  change ResultRefines keep true (Ssa.stepSsa p s) (Ssa.stepSsa q t)
  have hp : SameParams p q := rewrite_sameParams p r
  rw [Ssa.stepSsa, Ssa.stepSsa, h.func_eq, h.block_eq, h.ip_eq, rewrite_blockOf]
  cases hb : Ssa.blockOf p s.func s.block with
  | none => exact .stuck _
  | some b =>
    simp only [Option.map_some, rewriteBlock, List.getElem?_mapIdx, List.length_mapIdx]
    cases hi : b.instrs[s.ip]? with
    | some i =>
      simp only [Option.map_some]
      change ResultRefines keep true (Ssa.stepInstr p s i) (Ssa.stepInstr q t (r.instr (SsaPoint s) i))
      change ResultRefines keep true (Ssa.stepInstr p s i)
        (Ssa.stepInstr q t (if erase (SsaPoint s) then .heapCheck 0 else i))
      by_cases hd : erase (SsaPoint s) = true
      · rw [ite_eq_left hd, ← instr_exec, ← instr_exec]
        exact execute_dead h (plan.dead _ _ _ _ _ hb hi hd)
      · rw [ite_eq_right hd, ← instr_exec, ← instr_exec]
        apply execute_kept hp h
        apply plan.uses (SsaPoint s)
        simp [codeAt, SsaPoint, hb, hi]
    | none =>
      simp only [Option.map_none]
      by_cases hl : s.ip = b.instrs.length
      · simp only [hl, ↓reduceIte]
        change ResultRefines keep true (Ssa.stepTerm p s b.term) (Ssa.stepTerm q t b.term)
        rw [← term_exec, ← term_exec]
        apply execute_kept hp h
        apply plan.uses (SsaPoint s)
        simp [codeAt, SsaPoint, hb, hl]
      · simp only [hl, ↓reduceIte]
        exact .stuck _

theorem dce_sim {p keep erase} (plan : DcePlan p keep erase) :
    ForwardSim (ssaLTS p) (ssaLTS (eraseDead p erase)) (StateRefines keep true) := by
  constructor
  · rintro s t h _ s' ⟨e, he, rfl⟩
    obtain ⟨t', ht, hr⟩ := (dce_step plan h).step he
    exact ⟨t', Star.single ht, hr⟩
  · intro s t o h ho
    exact ⟨t, Star.refl _, (dce_step plan h).final ho⟩

end BeamcProofs.Opt.PassSound

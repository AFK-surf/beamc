/- The normalized terminal packets and the source step function agree. -/
import BeamcProofs.Sim.SsaToMach.SourceOps

namespace BeamcProofs.Sim.SsaToMach

open BeamcProofs.Spec

private theorem takeEdge_exec (p : Ssa.Program) (s : Ssa.State) (b : Nat) (as : List Nat) :
    sourceExecute p s (.ok (takeEdge s.env b as)) = Ssa.gotoEdge p s b as := by
  unfold takeEdge
  rw [readMany_ssa]
  cases h : Ssa.getVs s.env as <;> simp [Ssa.gotoEdge, h, sourceExecute]

theorem term_exec (p : Ssa.Program) (s : Ssa.State) (t : Ssa.Term) :
    sourceExecute p s (eval s.env (ofTerm t)) = Ssa.stepTerm p s t := by
  cases t with
  | ret vs =>
    simp only [eval, ofTerm, readMany_ssa, Ssa.stepTerm]
    cases h : Ssa.getVs s.env vs with
    | none => rfl
    | some vals =>
      simp only [Option.elim_some, sourceExecute, sourceLeave]
      cases hstack : s.stack with
      | nil => cases vals <;> rfl
      | cons f fs => cases he : Ssa.setVs f.env f.dsts vals <;> simp [he]
  | jump b as => exact takeEdge_exec p s b as
  | branch c b as d bs =>
    simp only [ofTerm, eval, Ssa.stepTerm]
    cases hc : s.env c with
    | none => rfl
    | some v =>
      cases v <;> try rfl
      case atom a =>
        by_cases htrue : a = atomTrue
        · simpa [branchEdge, htrue] using takeEdge_exec p s b as
        · by_cases hfalse : a = atomFalse
          · simpa [branchEdge, atomFalse, atomTrue, htrue, hfalse] using takeEdge_exec p s d bs
          · simp [branchEdge, htrue, hfalse, sourceExecute]
  | switch c cs d bs =>
    simp only [ofTerm, eval, Ssa.stepTerm]
    cases hc : s.env c with
    | none => rfl
    | some v =>
      simp only [switchEdge, Option.map_some]
      cases cs.find? (fun k => valEqExact k.1.toVal v) with
      | none => exact takeEdge_exec p s d bs
      | some k =>
        obtain ⟨_, b, as⟩ := k
        exact takeEdge_exec p s b as
  | tailCallDirect f as =>
    simp only [ofTerm, eval, readMany_ssa, Ssa.stepTerm]
    cases ha : Ssa.getVs s.env as <;> cases hb : Ssa.blockOf p f 0 <;>
      simp [sourceExecute, sourceEnter, hb]
    all_goals split <;> simp_all
  | raise cls r =>
    cases hr : s.env r <;> simp [ofTerm, eval, readMany, hr, sourceExecute, Ssa.stepTerm]
  | unreachable => rfl

theorem sourceStep_eq (p : Ssa.Program) (s : Ssa.State) :
    Ssa.stepSsa p s = (codeAt p (SsaPoint s)).elim .stuck (fun c => sourceExecute p s (eval s.env c)) := by
  cases hb : Ssa.blockOf p s.func s.block with
  | none => simp [Ssa.stepSsa, codeAt, SsaPoint, hb]
  | some b =>
    cases hi : b.instrs[s.ip]? with
    | none =>
      by_cases h : s.ip = b.instrs.length
      · simpa [Ssa.stepSsa, codeAt, SsaPoint, hb, hi, h] using (term_exec p s b.term).symm
      · simp [Ssa.stepSsa, codeAt, SsaPoint, hb, hi, h]
    | some i => simpa [Ssa.stepSsa, codeAt, SsaPoint, hb, hi] using (instr_exec p s i).symm

end BeamcProofs.Sim.SsaToMach

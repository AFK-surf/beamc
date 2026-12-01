/- The normalized operator packets have precisely the reference instruction semantics. -/
import BeamcProofs.Sim.SsaToMach.Source

namespace BeamcProofs.Sim.SsaToMach

open BeamcProofs.Spec

private theorem failed_exec (p : Ssa.Program) (s : Ssa.State) (fb : Option Ssa.BlockId) (r : Val) :
    sourceExecute p s (.ok (failed fb r)) =
      match fb with | some b => Ssa.enterBlock p s b [] | none => Ssa.propagate p s .error r := by
  cases fb <;> rfl

private theorem arith_eval (p : Ssa.Program) (s : Ssa.State) (d a b : Nat)
    (ov : Option Ssa.BlockId) (f : Int → Int → Int) (x y : Int)
    (ha : s.env a = some (.int x)) (hb : s.env b = some (.int y)) :
    sourceExecute p s (eval s.env (.run (alu d a b ov f))) = Ssa.arith p s d a b ov f := by
  by_cases h : Ssa.fixnum? (f x y) = true
  · simp [alu, eval, readMany, ha, hb, Ssa.arith, h, put, sourceExecute, Ssa.setVs]
  · simp [alu, eval, readMany, ha, hb, Ssa.arith, h, failed_exec]
    cases ov <;> rfl

private theorem arith_exec (p : Ssa.Program) (s : Ssa.State) (d a b : Nat)
    (ov : Option Ssa.BlockId) (f : Int → Int → Int) :
    sourceExecute p s (eval s.env (.run (alu d a b ov f))) = Ssa.arith p s d a b ov f := by
  cases ha : s.env a with
  | none => simp [alu, eval, readMany, Ssa.arith, ha, sourceExecute]
  | some u =>
    cases hb : s.env b with
    | none => cases u <;> simp [alu, eval, readMany, Ssa.arith, ha, hb, sourceExecute]
    | some v =>
      cases u with
      | int x =>
        cases v with
        | int y => exact arith_eval p s d a b ov f x y ha hb
        | _ => simp [alu, eval, readMany, Ssa.arith, ha, hb, failed_exec] <;> cases ov <;> rfl
      | _ => simp [alu, eval, readMany, Ssa.arith, ha, hb, failed_exec] <;> cases ov <;> rfl

theorem instr_exec (p : Ssa.Program) (s : Ssa.State) (i : Ssa.Instr) :
    sourceExecute p s (eval s.env (.run (ofInstr p.primSem i))) = Ssa.stepInstr p s i := by
  cases i with
  | constSmall | constAtom | constNil | constFloatBits | heapCheck | redsCheck => rfl
  | boxI64 d a =>
    cases ha : s.env a with
    | none => simp [ofInstr, eval, readMany, ha, sourceExecute, Ssa.stepInstr]
    | some u =>
      cases u <;> try simp [ofInstr, eval, readMany, ha, sourceExecute, Ssa.stepInstr]
      case int n =>
        by_cases h : Ssa.fixnum? n = true <;>
          simp [h, put, Ssa.setVs, Ssa.setDst]
  | unboxI64 d a fb =>
    cases ha : s.env a with
    | none => simp [ofInstr, eval, readMany, ha, sourceExecute, Ssa.stepInstr]
    | some u => cases u <;> simp [ofInstr, eval, readMany, ha, sourceExecute, Ssa.stepInstr, put,
        Ssa.setVs, Ssa.setDst]
  | add d a b ov => exact arith_exec p s d a b ov _
  | sub d a b ov => exact arith_exec p s d a b ov _
  | mul d a b ov => exact arith_exec p s d a b ov _
  | cmpEq d a b =>
    cases ha : s.env a <;> cases hb : s.env b <;>
      simp [ofInstr, eval, readMany, ha, hb, sourceExecute, Ssa.stepInstr, put, Ssa.setVs, Ssa.setDst]
  | cmpLt d a b =>
    cases ha : s.env a with
    | none => simp [ofInstr, eval, readMany, ha, sourceExecute, Ssa.stepInstr]
    | some u =>
      cases hb : s.env b with
      | none => cases u <;> simp [ofInstr, eval, readMany, ha, hb, sourceExecute, Ssa.stepInstr]
      | some v =>
        cases u <;> cases v <;>
          simp [ofInstr, eval, readMany, ha, hb, sourceExecute, Ssa.stepInstr, put, Ssa.setVs, Ssa.setDst]
  | makeTuple d as =>
    simp only [ofInstr, eval, readMany_ssa, Ssa.stepInstr]
    cases ha : Ssa.getVs s.env as <;> rfl
  | tupleGet d a i =>
    cases ha : s.env a with
    | none => simp [ofInstr, eval, readMany, ha, sourceExecute, Ssa.stepInstr]
    | some u =>
      cases u <;> simp [ofInstr, eval, readMany, ha, sourceExecute, Ssa.stepInstr]
      case tuple es => cases es[i]? <;> rfl
  | makeCons d a b =>
    cases ha : s.env a <;> cases hb : s.env b <;>
      simp [ofInstr, eval, readMany, ha, hb, sourceExecute, Ssa.stepInstr, put, Ssa.setVs, Ssa.setDst]
  | consHead d a =>
    cases ha : s.env a with
    | none => simp [ofInstr, eval, readMany, ha, sourceExecute, Ssa.stepInstr]
    | some u => cases u <;>
        simp [ofInstr, eval, readMany, ha, sourceExecute, Ssa.stepInstr, put, Ssa.setVs, Ssa.setDst]
  | consTail d a =>
    cases ha : s.env a with
    | none => simp [ofInstr, eval, readMany, ha, sourceExecute, Ssa.stepInstr]
    | some u => cases u <;>
        simp [ofInstr, eval, readMany, ha, sourceExecute, Ssa.stepInstr, put, Ssa.setVs, Ssa.setDst]
  | callDirect ds f as exc =>
    simp only [ofInstr, eval, readMany_ssa, Ssa.stepInstr]
    cases ha : Ssa.getVs s.env as <;> cases hb : Ssa.blockOf p f 0 <;>
      simp [sourceExecute, sourceEnter, hb]
    all_goals split <;> simp_all
  | prim ds op as fb =>
    simp only [ofInstr, eval, readMany_ssa, Ssa.stepInstr]
    cases ha : Ssa.getVs s.env as with
    | none => rfl
    | some vs =>
      simp only [Option.elim_some]
      cases p.primSem op vs with
      | none => cases fb <;> simp [failed, sourceExecute]
      | some rs =>
        cases rs with
        | error reason => cases fb <;> simp [failed, sourceExecute]
        | ok vs => simp [sourceExecute]; cases Ssa.setVs s.env ds vs <;> rfl

end BeamcProofs.Sim.SsaToMach

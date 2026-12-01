/- Constant arithmetic, compare and branch folding on CoreSSA. -/
import BeamcProofs.Opt.PassSound.Rewrite

namespace BeamcProofs.Opt.PassSound

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (ForwardSim ssaLTS)
open BeamcProofs.Sim.SsaToMach (Point SsaPoint)

abbrev Constants := Point → Ssa.ValId → Option Val

def Knows (facts : Constants) (s : Ssa.State) : Prop :=
  ∀ r v, facts (SsaPoint s) r = some v → s.env r = some v

private def foldArith (known : Ssa.Env) (i : Ssa.Instr) (d x y : Nat) (op : Int → Int → Int) : Ssa.Instr :=
  match known x, known y with
  | some (.int a), some (.int b) =>
    if Ssa.fixnum? (op a b) then .constSmall d (op a b) else i
  | _, _ => i

private def foldCompare (known : Ssa.Env) (i : Ssa.Instr) (d x y : Nat)
    (op : Val → Val → Option Bool) : Ssa.Instr :=
  match known x, known y with
  | some a, some b =>
    match op a b with
    | some b => .constAtom d (if b then atomTrue else atomFalse)
    | none => i
  | _, _ => i

private def ltValue : Val → Val → Option Bool
  | .int a, .int b => some (decide (a < b))
  | _, _ => none

def foldInstr (known : Ssa.Env) (i : Ssa.Instr) : Ssa.Instr :=
  match i with
  | .add d x y _ => foldArith known i d x y (· + ·)
  | .sub d x y _ => foldArith known i d x y (· - ·)
  | .mul d x y _ => foldArith known i d x y (· * ·)
  | .cmpEq d x y => foldCompare known i d x y (fun a b => some (valEqExact a b))
  | .cmpLt d x y => foldCompare known i d x y ltValue
  | _ => i

def foldTerm (known : Ssa.Env) (t : Ssa.Term) : Ssa.Term :=
  match t with
  | .branch c tb as eb bs =>
    match known c with
    | some (.atom id) =>
      if id = atomTrue then .jump tb as
      else if id = atomFalse then .jump eb bs
      else t
    | _ => t
  | _ => t

private theorem foldArith_exec (p : Ssa.Program) (s : Ssa.State) (known : Ssa.Env)
    (h : ∀ r v, known r = some v → s.env r = some v)
    (i : Ssa.Instr) (d x y : Nat) (ov : Option Ssa.BlockId) (op : Int → Int → Int)
    (hi : Ssa.stepInstr p s i = Ssa.arith p s d x y ov op) :
    Ssa.stepInstr p s (foldArith known i d x y op) = Ssa.stepInstr p s i := by
  unfold foldArith
  split
  · rename_i a b ha hb
    by_cases hf : Ssa.fixnum? (op a b) = true
    · rw [hi]
      simp [hf, Ssa.stepInstr, Ssa.arith, h x _ ha, h y _ hb, Ssa.setDst]
    · simp [hf]
  · rfl

private theorem foldEq_exec (p : Ssa.Program) (s : Ssa.State) (known : Ssa.Env)
    (h : ∀ r v, known r = some v → s.env r = some v) (d x y : Nat) :
    Ssa.stepInstr p s (foldCompare known (.cmpEq d x y) d x y (fun a b => some (valEqExact a b))) =
      Ssa.stepInstr p s (.cmpEq d x y) := by
  unfold foldCompare
  split
  · rename_i a b ha hb
    simp [Ssa.stepInstr, h x _ ha, h y _ hb, Val.ofBool]
  · rfl

private theorem foldLt_exec (p : Ssa.Program) (s : Ssa.State) (known : Ssa.Env)
    (h : ∀ r v, known r = some v → s.env r = some v) (d x y : Nat) :
    Ssa.stepInstr p s (foldCompare known (.cmpLt d x y) d x y ltValue) =
      Ssa.stepInstr p s (.cmpLt d x y) := by
  unfold foldCompare
  split
  · rename_i a b ha hb
    cases a with
    | int a => cases b <;> simp [ltValue, Ssa.stepInstr, h x _ ha, h y _ hb, Val.ofBool]
    | _ => rfl
  · rfl

theorem foldInstr_exec (p : Ssa.Program) (s : Ssa.State) (known : Ssa.Env)
    (h : ∀ r v, known r = some v → s.env r = some v) (i : Ssa.Instr) :
    Ssa.stepInstr p s (foldInstr known i) = Ssa.stepInstr p s i := by
  cases i with
  | add d x y ov => exact foldArith_exec p s known h _ d x y ov (· + ·) rfl
  | sub d x y ov => exact foldArith_exec p s known h _ d x y ov (· - ·) rfl
  | mul d x y ov => exact foldArith_exec p s known h _ d x y ov (· * ·) rfl
  | cmpEq d x y => exact foldEq_exec p s known h d x y
  | cmpLt d x y => exact foldLt_exec p s known h d x y
  | _ => rfl

theorem foldTerm_exec (p : Ssa.Program) (s : Ssa.State) (known : Ssa.Env)
    (h : ∀ r v, known r = some v → s.env r = some v) (t : Ssa.Term) :
    Ssa.stepTerm p s (foldTerm known t) = Ssa.stepTerm p s t := by
  cases t with
  | branch c tb as eb bs =>
    simp only [foldTerm]
    split
    · rename_i id hh
      by_cases ht : id = atomTrue
      · simp [ht, Ssa.stepTerm, h c _ hh]
      · by_cases hf : id = atomFalse
        · simp [ht, hf, atomTrue, atomFalse, Ssa.stepTerm, h c _ hh]
        · simp [ht, hf]
    · rfl
  | _ => rfl

def fold (known : Constants) (p : Ssa.Program) : Ssa.Program :=
  applyRewrite p ⟨fun pt => foldInstr (known pt), fun pt => foldTerm (known pt)⟩

theorem fold_sim (known : Constants) (p : Ssa.Program) (h : InductiveInv p (Knows known)) :
    ForwardSim (ssaLTS p) (ssaLTS (fold known p)) (SameState (Knows known)) :=
  rewrite_sim ⟨fun s hs _ i _ _ => foldInstr_exec p s _ hs i,
    fun s hs b _ _ => foldTerm_exec p s _ hs b.term⟩ h

end BeamcProofs.Opt.PassSound

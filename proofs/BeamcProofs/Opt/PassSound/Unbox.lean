/- Remove representation changes and proved-dead fixnum overflow edges. -/
import BeamcProofs.Opt.PassSound.Rewrite

namespace BeamcProofs.Opt.PassSound

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (ForwardSim ssaLTS)
open BeamcProofs.Sim.SsaToMach (Point SsaPoint)

abbrev Ranges := Point → Ssa.ValId → Ssa.Fact

def RangesHold (facts : Ranges) (s : Ssa.State) : Prop :=
  ∀ r lo hi, facts (SsaPoint s) r = .smallInt lo hi →
    ∃ n, s.env r = some (.int n) ∧ lo ≤ n ∧ n ≤ hi

/-- At the value level, replacing a box or unbox with its input is a pure copy.
The reference instruction set expresses that copy as a reserved identity primitive. -/
def CopyPrimitive (p : Ssa.Program) (copy : Nat) : Prop :=
  ∀ v, p.primSem copy [v] = some (.ok [v])

def unboxInstr (facts : Ssa.ValId → Ssa.Fact) (copy : Nat) (i : Ssa.Instr) : Ssa.Instr :=
  match i with
  | .boxI64 d x =>
    match facts x with
    | .smallInt lo hi =>
      if fixMin ≤ lo ∧ hi ≤ fixMax then .prim [d] copy [x] none else i
    | _ => i
  | .unboxI64 d x _ =>
    match facts x with
    | .smallInt _ _ => .prim [d] copy [x] none
    | _ => i
  | _ => i

theorem copy_exec {p : Ssa.Program} {s : Ssa.State} {copy d x : Nat} {v : Val}
    (hc : CopyPrimitive p copy) (hx : s.env x = some v) :
    Ssa.stepInstr p s (.prim [d] copy [x] none) = Ssa.setDst s d v := by
  simp [Ssa.stepInstr, Ssa.getVs, hx, hc v, Ssa.setVs, Ssa.setDst]

theorem unboxInstr_exec (p : Ssa.Program) (s : Ssa.State) (facts : Ranges) (copy : Nat)
    (hs : RangesHold facts s) (hc : CopyPrimitive p copy) (i : Ssa.Instr) :
    Ssa.stepInstr p s (unboxInstr (facts (SsaPoint s)) copy i) = Ssa.stepInstr p s i := by
  cases i with
  | boxI64 d x =>
    simp only [unboxInstr]
    split
    · rename_i lo hi hf
      by_cases h : fixMin ≤ lo ∧ hi ≤ fixMax
      · obtain ⟨n, he, h1, h2⟩ := hs x lo hi hf
        have hs' : Ssa.fixnum? n = true := by simp [Ssa.fixnum?, show fixMin ≤ n by omega, show n ≤ fixMax by omega]
        simp only [ite_eq_left h]
        rw [copy_exec hc he]
        simp [Ssa.stepInstr, he, hs']
      · simp [h]
    · rfl
  | unboxI64 d x fb =>
    simp only [unboxInstr]
    split
    · rename_i lo hi hf
      obtain ⟨n, he, _, _⟩ := hs x lo hi hf
      rw [copy_exec hc he]
      simp [Ssa.stepInstr, he]
    · rfl
  | _ => rfl

def unbox (p : Ssa.Program) (facts : Ranges) (copy : Nat) : Ssa.Program :=
  applyRewrite p ⟨fun pt => unboxInstr (facts pt) copy, fun _ t => t⟩

theorem unbox_sim (p : Ssa.Program) (facts : Ranges) (copy : Nat)
    (hc : CopyPrimitive p copy) (hi : InductiveInv p (RangesHold facts)) :
    ForwardSim (ssaLTS p) (ssaLTS (unbox p facts copy)) (SameState (RangesHold facts)) :=
  rewrite_sim ⟨fun s hs _ i _ _ => unboxInstr_exec p s facts copy hs hc i, fun _ _ _ _ _ => rfl⟩ hi

def dropOverflow : Ssa.Instr → Ssa.Instr
  | .add d a b _ => .add d a b none
  | .sub d a b _ => .sub d a b none
  | .mul d a b _ => .mul d a b none
  | i => i

def OverflowDead (s : Ssa.State) : Ssa.Instr → Prop
  | .add _ a b _ => ∃ x y, s.env a = some (.int x) ∧ s.env b = some (.int y) ∧ Ssa.fixnum? (x + y) = true
  | .sub _ a b _ => ∃ x y, s.env a = some (.int x) ∧ s.env b = some (.int y) ∧ Ssa.fixnum? (x - y) = true
  | .mul _ a b _ => ∃ x y, s.env a = some (.int x) ∧ s.env b = some (.int y) ∧ Ssa.fixnum? (x * y) = true
  | _ => True

theorem dropOverflow_exec (p : Ssa.Program) (s : Ssa.State) (i : Ssa.Instr) (h : OverflowDead s i) :
    Ssa.stepInstr p s (dropOverflow i) = Ssa.stepInstr p s i := by
  cases i with
  | add | sub | mul =>
    obtain ⟨x, y, hx, hy, hfit⟩ := h
    simp [dropOverflow, Ssa.stepInstr, Ssa.arith, hx, hy, hfit]
  | _ => rfl

def dropCheckedOverflow (p : Ssa.Program) (checked : Point → Bool) : Ssa.Program :=
  applyRewrite p ⟨fun pt i => if checked pt then dropOverflow i else i, fun _ t => t⟩

theorem dropOverflow_sim (p : Ssa.Program) (checked : Point → Bool) (inv : Ssa.State → Prop)
    (hc : ∀ s, inv s → checked (SsaPoint s) = true → ∀ b i,
      Ssa.blockOf p s.func s.block = some b → b.instrs[s.ip]? = some i → OverflowDead s i)
    (hi : InductiveInv p inv) :
    ForwardSim (ssaLTS p) (ssaLTS (dropCheckedOverflow p checked)) (SameState inv) := by
  apply rewrite_sim _ hi
  constructor
  · intro s hs b i hb hget
    by_cases h : checked (SsaPoint s) = true
    · simpa only [h, ↓reduceIte] using dropOverflow_exec p s i (hc s hs h b i hb hget)
    · simp [h]
  · intros; rfl

end BeamcProofs.Opt.PassSound

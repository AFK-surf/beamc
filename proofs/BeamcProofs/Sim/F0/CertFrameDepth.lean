/-
# `FRAME-DEPTH` of a program the strict checker accepts

Every function's check 61 (`frameDepthB`, `CertLocal.lean`) gives the `FrameDepth` fields for its
own table `depth fx`. Here the tables are put together into one `dep f k` for the program.

`FrameDepthOf` repeats the fields of `FrameDepth` (`Top/NativeFrameDepth.lean` on
`feat/k2-native-engine` @ b498a1e8, :28–48) word for word, so `⟨h.entry, h.enter, …⟩` gives K2's
structure where both are in scope.
-/
import BeamcProofs.Sim.F0.CertLocal

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertCheck

open beamc_core BeamcProofs.Sim BeamcProofs.Sim.F0 MachEv

/-- `FrameDepth prog dep` (`Top/NativeFrameDepth.lean`), field for field. -/
structure FrameDepthOf (prog : Prog) (dep : Nat → Nat → Bool) : Prop where
  entry : ∀ f, dep f 0 = false
  enter : ∀ f k fr, prog.opAt f k = some (.FrameEnter fr) → dep f k = false ∧ dep f (k + 1) = true
  exit : ∀ f k fr, prog.opAt f k = some (.FrameExit fr) → dep f k = true ∧ dep f (k + 1) = false
  next : ∀ f k op, prog.opAt f k = some op → DepthKeeping op → dep f (k + 1) = dep f k
  jmp : ∀ f k l j ops, prog.funcs[f]? = some ops → ops[k]? = some (.Jmp l) → LabelAt ops l j →
    dep f j = dep f k
  jcc : ∀ f k c l j ops, prog.funcs[f]? = some ops → ops[k]? = some (.Jcc c l) →
    LabelAt ops l j → dep f j = dep f k
  ret : ∀ f k, prog.opAt f k = some .Ret → dep f k = false
  tailFunc : ∀ f k g, prog.opAt f k = some (.TailJmpFunc g) → dep f k = false
  tailInd : ∀ f k r, prog.opAt f k = some (.TailJmpInd r) → dep f k = false
  callFunc : ∀ f k g n, prog.opAt f k = some (.CallFunc g n) → dep f k = true
  callInd : ∀ f k r n, prog.opAt f k = some (.CallInd r n) → dep f k = true

/-- What check 61 gives of function `f`: its `Fx` (the ops, the label table, `small`) passed
`frameDepthB`. -/
def FrameChecked (prog : Prog) (f : Nat) (fx : Fx) : Prop :=
  prog.funcs[f]? = some fx.ops ∧ LabelsOf fx.ops fx.labels ∧ fx.ops.length + 3 ≤ NONE ∧
    frameDepthB fx = true

open Classical in
/-- The program's table: function `f`'s `depth` (`false` outside the program). -/
noncomputable def progDepth (prog : Prog) (f k : Nat) : Bool :=
  if h : ∃ fx, FrameChecked prog f fx then depth (Classical.choose h) k else false

theorem opAt_ops {prog : Prog} {f k : Nat} {op : mach.MachOp} (h : prog.opAt f k = some op) :
    ∃ ops, prog.funcs[f]? = some ops ∧ ops[k]? = some op := by
  unfold Prog.opAt at h
  cases hf : prog.funcs[f]? with
  | none => rw [hf] at h; cases h
  | some ops => rw [hf] at h; exact ⟨ops, rfl, h⟩

/-- **`FRAME-DEPTH`** from check 61 of every function of the program. -/
theorem frameDepthOf_progDepth {prog : Prog}
    (hall : ∀ f ops, prog.funcs[f]? = some ops → ∃ fx, FrameChecked prog f fx) :
    FrameDepthOf prog (progDepth prog) := by
  -- At a function of the program, `progDepth` is the chosen `Fx`'s `depth`, with its facts.
  have pick : ∀ f ops, prog.funcs[f]? = some ops → ∃ fx, FrameChecked prog f fx ∧ fx.ops = ops ∧
      ∀ k, progDepth prog f k = depth fx k := by
    intro f ops hf
    have h := hall f ops hf
    refine ⟨Classical.choose h, Classical.choose_spec h, ?_, fun k => ?_⟩
    · have := (Classical.choose_spec h).1
      rw [hf] at this
      exact (Option.some.inj this).symm
    · simp only [progDepth, dif_pos h]
  have at_op : ∀ f k op, prog.opAt f k = some op → ∃ fx, FrameChecked prog f fx ∧
      fx.ops[k]? = some op ∧ ∀ k, progDepth prog f k = depth fx k := by
    intro f k op h
    obtain ⟨ops, hf, hk⟩ := opAt_ops h
    obtain ⟨fx, hc, he, hd⟩ := pick f ops hf
    exact ⟨fx, hc, he ▸ hk, hd⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    unfold progDepth
    split
    · exact depth_zero
    · rfl
  · intro f k fr h
    obtain ⟨fx, hc, hk, hd⟩ := at_op f k _ h
    obtain ⟨-, h1, h2⟩ := frameDepth_enter hc.2.2.2 hk
    rw [hd, hd]; exact ⟨h1, h2⟩
  · intro f k fr h
    obtain ⟨fx, hc, hk, hd⟩ := at_op f k _ h
    obtain ⟨-, h1, h2⟩ := frameDepth_exit hc.2.2.2 hk
    rw [hd, hd]; exact ⟨h1, h2⟩
  · intro f k op h hkeep
    obtain ⟨fx, hc, hk, hd⟩ := at_op f k _ h
    rw [hd, hd]; exact frameDepth_next hc.2.2.2 hk hkeep
  · intro f k l j ops hf hk hl
    obtain ⟨fx, hc, he, hd⟩ := pick f ops hf
    subst he
    rw [hd, hd]; exact frameDepth_jmp hc.2.2.2 hc.2.1 hc.2.2.1 hk hl
  · intro f k c l j ops hf hk hl
    obtain ⟨fx, hc, he, hd⟩ := pick f ops hf
    subst he
    rw [hd, hd]; exact frameDepth_jcc hc.2.2.2 hc.2.1 hc.2.2.1 hk hl
  · intro f k h
    obtain ⟨fx, hc, hk, hd⟩ := at_op f k _ h
    rw [hd]; exact frameDepth_ret hc.2.2.2 hk
  · intro f k g h
    obtain ⟨fx, hc, hk, hd⟩ := at_op f k _ h
    rw [hd]; exact frameDepth_tailFunc hc.2.2.2 hk
  · intro f k r h
    obtain ⟨fx, hc, hk, hd⟩ := at_op f k _ h
    rw [hd]; exact frameDepth_tailInd hc.2.2.2 hk
  · intro f k g n h
    obtain ⟨fx, hc, hk, hd⟩ := at_op f k _ h
    rw [hd]; exact frameDepth_callFunc hc.2.2.2 hk
  · intro f k r n h
    obtain ⟨fx, hc, hk, hd⟩ := at_op f k _ h
    rw [hd]; exact frameDepth_callInd hc.2.2.2 hk

theorem exists_frameDepthOf {prog : Prog}
    (hall : ∀ f ops, prog.funcs[f]? = some ops → ∃ fx, FrameChecked prog f fx) :
    ∃ dep, FrameDepthOf prog dep :=
  ⟨_, frameDepthOf_progDepth hall⟩

end BeamcProofs.Sim.F0.CertCheck

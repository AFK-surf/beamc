/-
# The mirror of `check_func_cert`'s local checks (reasons 61–63)

Once every row has passed, `cert.rs` checks three facts of every op of the function:

* 61 `frame_depth_ok`: the frame-depth table `depth` (a fixed formula, `depthB` here word for
  word) satisfies the local conditions of `FrameDepth` (`Top/NativeFrameDepth.lean`) at every op;
* 62 `pinned_safe_ok`: no local op writes a pinned register (`pinned arch`), and there is no
  `DivRem` / `FloatNeg` (they write configuration registers);
* 63 `jump_distance_ok`: a backward `Jmp` / `Jcc` has a non-`Label` op between its target
  `Label` and itself.

`checkFuncLocal` is `check_func_cert` after building `Fx`. The theorems read the facts off the
Booleans: the `FrameDepth` fields of one function for `dep = depthB`, the pinned destinations, and
the program side of `MovesJump`.
-/
import BeamcProofs.Sim.F0.CertCheck

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertCheck

open beamc_core
open BeamcCore.Opt
open BeamcProofs.Sim BeamcProofs.Sim.F0 MachEv MachRel

noncomputable section

/-! ## 61: the frame-depth table -/

/-- `DepthKeeping op` (`Top/NativeFrameDepth.lean`), as a Boolean (`depth_keeping`). -/
def depthKeepingB : mach.MachOp → Bool
  | .FrameEnter _ | .FrameExit _ | .Ret | .Trap | .Jmp _ | .TailJmpFunc _ | .TailJmpInd _ => false
  | _ => true

/-- `DepthKeeping op` (`Top/NativeFrameDepth.lean`), verbatim. -/
def DepthKeeping (op : mach.MachOp) : Prop :=
  (∀ fr, op ≠ .FrameEnter fr) ∧ (∀ fr, op ≠ .FrameExit fr) ∧ op ≠ .Ret ∧ op ≠ .Trap ∧
    (∀ l, op ≠ .Jmp l) ∧ (∀ g, op ≠ .TailJmpFunc g) ∧ (∀ r, op ≠ .TailJmpInd r)

theorem depthKeepingB_of {op : mach.MachOp} (h : DepthKeeping op) : depthKeepingB op = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases op with
  | FrameEnter fr => exact absurd rfl (h1 fr)
  | FrameExit fr => exact absurd rfl (h2 fr)
  | Ret => exact absurd rfl h3
  | Trap => exact absurd rfl h4
  | Jmp l => exact absurd rfl (h5 l)
  | TailJmpFunc g => exact absurd rfl (h6 g)
  | TailJmpInd r => exact absurd rfl (h7 r)
  | _ => rfl

/-- `matches!(op, FrameEnter { .. })`. -/
def isFrameEnter : mach.MachOp → Bool
  | .FrameEnter _ => true
  | _ => false

/-- `matches!(op, FrameExit { .. })`. -/
def isFrameExit : mach.MachOp → Bool
  | .FrameExit _ => true
  | _ => false

/-- `first_frame_enter`: the first `FrameEnter` (`NONE`: none). -/
def firstFrameEnter (ops : List mach.MachOp) : Nat := (ops.findIdx? isFrameEnter).getD NONE

/-- `grow_label`: the label of op 3's `Jcc Ult` (the stack check's `cold_grow`; `NONE`: none). -/
def growLabel (fx : Fx) : Nat :=
  match fx.ops[3]? with
  | some (mach.MachOp.Jcc .Ult l) => labelPos fx.labels l.val
  | _ => NONE

/-- `depth`: the frame is up at op `k` iff it is nonzero, `k` is past the first `FrameEnter`
(`q`), outside `cold_grow` (`kc..kc+3`), and not right after a `FrameExit`. -/
def depthB (fx : Fx) (q kc k : Nat) : Bool :=
  decide (fx.frame ≠ 0) && decide (q ≠ NONE) && decide (q < k) &&
    !decide (kc ≠ NONE ∧ kc ≤ k ∧ k < kc + 3) &&
    !(decide (0 < k) && (match fx.ops[k - 1]? with
      | some op => isFrameExit op
      | none => false))

/-- The table of `fx`. -/
def depth (fx : Fx) (k : Nat) : Bool := depthB fx (firstFrameEnter fx.ops) (growLabel fx) k

/-- The label a `Jmp` / `Jcc` jumps to. -/
def jumpLabel : mach.MachOp → Option Nat
  | .Jmp l | .Jcc _ l => some l.val
  | _ => none

/-- `depth_here`: the conditions on op `op` itself (`frame` the function's frame, `d` / `d1` the
depth at it and after it). -/
def depthHereB (op : mach.MachOp) (frame : Nat) (d d1 : Bool) : Bool :=
  match op with
  | .FrameEnter fr => decide (fr.val = frame) && !d && d1
  | .FrameExit fr => decide (fr.val = frame) && d && !d1
  | .Ret | .TailJmpFunc _ | .TailJmpInd _ => !d
  | .CallFunc _ _ | .CallInd _ _ => d
  | _ => true

/-- The conditions at one op (`frame_depth_ok`'s loop body). -/
def frameDepthAt (fx : Fx) (q kc k : Nat) (op : mach.MachOp) : Bool :=
  depthHereB op fx.frame (depthB fx q kc k) (depthB fx q kc (k + 1)) &&
  (!depthKeepingB op || depthB fx q kc (k + 1) == depthB fx q kc k) &&
  (match jumpLabel op with
    | some l => decide (l = NONE) || decide (labelPos fx.labels l = NONE) ||
        depthB fx q kc (labelPos fx.labels l) == depthB fx q kc k
    | none => true)

/-- `frame_depth_ok`. -/
def frameDepthB (fx : Fx) (q kc : Nat) : Bool :=
  (List.range fx.ops.length).all (fun k => match fx.ops[k]? with
    | some op => frameDepthAt fx q kc k op
    | none => true)

/-! ## 62: pinned destinations -/

/-- `local_dst`: the register a local op writes from its operands. -/
def localDst : mach.MachOp → Option Nat
  | .MovRR d _ | .MovRI d _ | .Load d _ _ | .Lea d _ _ | .AluRR _ d _ | .AluRI _ d _
  | .MulOvf d _ | .Shift _ d _ | .SetCC _ d | .LeaSym d _ | .PrimDesc d _ | .LoadIdx d _ _ _
  | .Bswap d _ | .RorRI d _ | .FloatBin _ d _ _ | .FloatSqrt d _ | .IntToFloat d _
  | .FloatToInt d _ => some d.val
  | _ => none

/-- `matches!(op, DivRem { .. } | FloatNeg { .. })`. -/
def writesConfig : mach.MachOp → Bool
  | .DivRem _ | .FloatNeg _ _ => true
  | _ => false

/-- `pinned_safe_ok`. -/
def pinnedSafeB (fx : Fx) : Bool :=
  (List.range fx.ops.length).all (fun k => match fx.ops[k]? with
    | some op => !writesConfig op && (match localDst op with
      | some d => !pinnedB fx.arch d
      | none => true)
    | none => true)

/-! ## 63: jump distances -/

/-- `matches!(op, Label(_))`. -/
def isLabel : mach.MachOp → Bool
  | .Label _ => true
  | _ => false

/-- `nl[i]`: the non-`Label` ops before `i`. -/
def nonLabels (ops : List mach.MachOp) (i : Nat) : Nat := ((ops.take i).filter (fun op => !isLabel op)).length

/-- `jump_distance_ok`. -/
def jumpDistanceB (fx : Fx) : Bool :=
  (List.range fx.ops.length).all (fun k => match fx.ops[k]? with
    | some op => match jumpLabel op with
      | some l => decide (l = NONE) || decide (labelPos fx.labels l = NONE) ||
          decide (k ≤ labelPos fx.labels l) ||
          decide (nonLabels fx.ops (labelPos fx.labels l + 1) < nonLabels fx.ops k)
      | none => true
    | none => true)

/-! ## 71: the saved-CSR mask of the StackMap rows -/

/-- The StackMap row a call names (`CallFunc` / `CallRt` / `CallInd`; `NONE`: none). -/
def callSafepoint : mach.MachOp → Option Nat
  | .CallFunc _ sp | .CallRt _ sp | .CallInd _ sp => some sp.val
  | _ => none

/-- `csr_mask_roots_ok`, the part a Lean statement reads (`q`, `kc`: the checker's first
`FrameEnter` and `cold_grow` label, as for 61): with a nonzero mask every call naming a StackMap
row is made with the frame up (`depthB`), so the save area the collector reads the callers' CSR
roots from exists (`MachEv.youngerFrames` counts the current activation once `entered`).

The other part of reason 71, each row's `SavedCsrMask` entry equal to the function's mask, is a
fact of the emitted table for the runtime (the collector finds the save slots through the row's
mask; `MachEv.frameLoc` uses `Prog.saved`, the function's mask): it is not part of this mirror
(`Fx` does not carry the rows' entries) but proved of the extracted checker directly
(`CertBridgeLocal.csr_mask_rows_ok`, `CertBridgeAssemble.csr_mask_rows_of_check`); `R-GC-CSR` (c)
in `proofs/README.md` (runtime TCB) states that the runtime reads the row's mask. -/
def csrMaskRootsB (fx : Fx) (q kc : Nat) : Bool :=
  decide (fx.csrMask = 0) || (List.range fx.ops.length).all (fun k => match fx.ops[k]? with
    | some op => match callSafepoint op with
      | some sp => decide (sp = NONE) || depthB fx q kc k
      | none => true
    | none => true)

/-- **71, what a call gives**: with a nonzero mask, a call naming a StackMap row runs with the frame
up. -/
theorem csrMaskRoots_depth {fx : Fx} {q kc : Nat} (h : csrMaskRootsB fx q kc = true)
    (nz : fx.csrMask ≠ 0) {k : Nat} {op : mach.MachOp} (hk : fx.ops[k]? = some op) {sp : Nat}
    (hsp : callSafepoint op = some sp) (named : sp ≠ NONE) : depthB fx q kc k = true := by
  simp only [csrMaskRootsB, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at h
  rcases h with z | h
  · exact absurd z nz
  have := h k (List.getElem?_eq_some_iff.mp hk).1
  simp only [hk, hsp] at this
  simpa [named] using this

/-- `check_func_cert` after building `Fx`: `checkFunc`, then 61, 62, 63. -/
def checkFuncLocal (fx : Fx) (atoms : List String) (fns : List ssa.SsaFunction) : Bool :=
  checkFunc fx atoms fns && frameDepthB fx (firstFrameEnter fx.ops) (growLabel fx) && pinnedSafeB fx && jumpDistanceB fx

/-! ## What the checks give -/

section facts

variable {fx : Fx} {q kc : Nat}

theorem frameDepthB_at (h : frameDepthB fx q kc = true) {k : Nat} {op : mach.MachOp}
    (hk : fx.ops[k]? = some op) : frameDepthAt fx q kc k op = true := by
  have hl : k < fx.ops.length := (List.getElem?_eq_some_iff.mp hk).1
  simp only [frameDepthB, List.all_eq_true, List.mem_range] at h
  have := h k hl
  rwa [hk] at this

theorem depth_zero : depthB fx q kc 0 = false := by
  simp [depthB]

/-- The `FrameDepth` fields of one function, for `dep = depthB fx q kc` (`labels` the ops' table). -/
theorem frameDepth_enter (h : frameDepthB fx q kc = true) {k : Nat} {fr : Std.U32}
    (hk : fx.ops[k]? = some (.FrameEnter fr)) :
    fr.val = fx.frame ∧ depthB fx q kc k = false ∧ depthB fx q kc (k + 1) = true := by
  have := frameDepthB_at h hk
  simp only [frameDepthAt, depthHereB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_true_eq] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2⟩

theorem frameDepth_exit (h : frameDepthB fx q kc = true) {k : Nat} {fr : Std.U32}
    (hk : fx.ops[k]? = some (.FrameExit fr)) :
    fr.val = fx.frame ∧ depthB fx q kc k = true ∧ depthB fx q kc (k + 1) = false := by
  have := frameDepthB_at h hk
  simp only [frameDepthAt, depthHereB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_true_eq] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2⟩

theorem frameDepth_next (h : frameDepthB fx q kc = true) {k : Nat} {op : mach.MachOp}
    (hk : fx.ops[k]? = some op) (hd : DepthKeeping op) : depthB fx q kc (k + 1) = depthB fx q kc k := by
  have := frameDepthB_at h hk
  simp only [frameDepthAt, depthHereB, Bool.and_eq_true] at this
  have h2 := this.1.2
  rw [depthKeepingB_of hd] at h2
  simpa using h2

theorem label_ne_none {labels : List Nat} (hlabs : labels.length ≤ NONE) {l j : Nat}
    (hpos : labelPos labels l = j) (hj : j ≠ NONE) : l ≠ NONE := by
  intro c
  subst c
  unfold labelPos at hpos
  rw [List.getElem?_eq_none (by omega)] at hpos
  exact hj hpos.symm

theorem frameDepth_label (h : frameDepthB fx q kc = true) (labels : LabelsOf fx.ops fx.labels)
    (small : fx.ops.length + 3 ≤ NONE) (hlabs : fx.labels.length ≤ NONE)
    {k j : Nat} {op : mach.MachOp} {l : Std.U32} (hk : fx.ops[k]? = some op)
    (hl : jumpLabel op = some l.val) (hj : fx.ops[j]? = some (.Label l)) :
    depthB fx q kc j = depthB fx q kc k := by
  have := frameDepthB_at h hk
  have hpos := labels.complete l j hj
  have hjl : j < fx.ops.length := (List.getElem?_eq_some_iff.mp hj).1
  have hne : j ≠ NONE := by omega
  have hlne := label_ne_none hlabs hpos hne
  simp only [frameDepthAt, depthHereB, Bool.and_eq_true] at this
  have h3 := this.2
  simp only [hl, hpos, hne, hlne, decide_false, Bool.false_or, beq_iff_eq] at h3
  exact h3

theorem frameDepth_jmp (h : frameDepthB fx q kc = true) (labels : LabelsOf fx.ops fx.labels)
    (small : fx.ops.length + 3 ≤ NONE) (hlabs : fx.labels.length ≤ NONE) {k j : Nat} {l : Std.U32} (hk : fx.ops[k]? = some (.Jmp l))
    (hj : fx.ops[j]? = some (.Label l)) : depthB fx q kc j = depthB fx q kc k :=
  frameDepth_label h labels small hlabs hk rfl hj

theorem frameDepth_jcc (h : frameDepthB fx q kc = true) (labels : LabelsOf fx.ops fx.labels)
    (small : fx.ops.length + 3 ≤ NONE) (hlabs : fx.labels.length ≤ NONE) {k j : Nat} {c : mach.Cond}
    {l : Std.U32} (hk : fx.ops[k]? = some (.Jcc c l))
    (hj : fx.ops[j]? = some (.Label l)) : depthB fx q kc j = depthB fx q kc k :=
  frameDepth_label h labels small hlabs hk rfl hj

theorem frameDepth_ret (h : frameDepthB fx q kc = true) {k : Nat} (hk : fx.ops[k]? = some .Ret) :
    depthB fx q kc k = false := by
  have := frameDepthB_at h hk
  simp only [frameDepthAt, depthHereB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
  exact this.1.1

theorem frameDepth_tailFunc (h : frameDepthB fx q kc = true) {k : Nat} {g : Std.U32}
    (hk : fx.ops[k]? = some (.TailJmpFunc g)) : depthB fx q kc k = false := by
  have := frameDepthB_at h hk
  simp only [frameDepthAt, depthHereB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
  exact this.1.1

theorem frameDepth_tailInd (h : frameDepthB fx q kc = true) {k : Nat} {r : Std.U8}
    (hk : fx.ops[k]? = some (.TailJmpInd r)) : depthB fx q kc k = false := by
  have := frameDepthB_at h hk
  simp only [frameDepthAt, depthHereB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
  exact this.1.1

theorem frameDepth_callFunc (h : frameDepthB fx q kc = true) {k : Nat} {g : Std.U32} {n : Std.U32}
    (hk : fx.ops[k]? = some (.CallFunc g n)) : depthB fx q kc k = true := by
  have := frameDepthB_at h hk
  simp only [frameDepthAt, depthHereB, Bool.and_eq_true] at this
  exact this.1.1

theorem frameDepth_callInd (h : frameDepthB fx q kc = true) {k : Nat} {r : Std.U8} {n : Std.U32}
    (hk : fx.ops[k]? = some (.CallInd r n)) : depthB fx q kc k = true := by
  have := frameDepthB_at h hk
  simp only [frameDepthAt, depthHereB, Bool.and_eq_true] at this
  exact this.1.1

/-- 62: a local op's destination is not pinned, and no op writes a configuration register. -/
theorem pinnedSafe_at (h : pinnedSafeB fx = true) {k : Nat} {op : mach.MachOp}
    (hk : fx.ops[k]? = some op) :
    writesConfig op = false ∧ ∀ d, localDst op = some d → d ∉ pinned fx.arch := by
  have hl : k < fx.ops.length := (List.getElem?_eq_some_iff.mp hk).1
  simp only [pinnedSafeB, List.all_eq_true, List.mem_range] at h
  have := h k hl
  rw [hk] at this
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
  refine ⟨this.1, fun d hd => ?_⟩
  have h2 := this.2
  rw [hd] at h2
  exact not_pinned (by simpa using h2)

/-- The table is up only in a function with a frame. -/
theorem frame_of_depth {k : Nat} (h : depthB fx q kc k = true) : fx.frame ≠ 0 := by
  simp only [depthB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

/-- **`FrameOk`'s static part** at a `FrameEnter fr` / `FrameExit fr` (`NativeDispatchX86.lean`
`FrameOk`, but the CSR count, which is `save ≤ fr` here): the frame op carries the function's
frame (61), which is nonzero (61), below `2^31` and holds the save area (57 `FrameFits`), and is a
multiple of 8 (55 parity). -/
theorem frameOk_of {atoms : List String} {fns : List ssa.SsaFunction}
    (hc : checkFunc fx atoms fns = true) (real : fx.arch = Arch.x86 ∨ fx.arch = Arch.a64)
    (h : frameDepthB fx q kc = true) {k : Nat} {fr : Std.U32}
    (hk : fx.ops[k]? = some (.FrameEnter fr) ∨ fx.ops[k]? = some (.FrameExit fr)) :
    fr.val ≠ 0 ∧ fr.val < 2 ^ 31 ∧ fx.save ≤ fr.val ∧ fr.val = fx.frame ∧ fr.val % 8 = 0 := by
  have ⟨hfr, hnz⟩ : fr.val = fx.frame ∧ fx.frame ≠ 0 := by
    rcases hk with hk | hk
    · obtain ⟨e, -, h1⟩ := frameDepth_enter h hk
      exact ⟨e, frame_of_depth h1⟩
    · obtain ⟨e, h1, -⟩ := frameDepth_exit h hk
      exact ⟨e, frame_of_depth h1⟩
  simp only [checkFunc, Bool.and_eq_true, decide_eq_true_eq] at hc; replace hc := hc.1
  have par := hc.1.1.1.2
  have fits := hc.1.1.2
  rcases par with p | p
  · exact absurd p hnz
  rcases fits with q | q
  · exact absurd q hnz
  refine ⟨hfr ▸ hnz, hfr ▸ q.2, hfr ▸ q.1, hfr, ?_⟩
  rw [hfr]
  rcases real with r | r <;> rw [r] at p <;> simp [Arch.x86, Arch.a64] at p <;> omega

theorem nonLabels_succ {ops : List mach.MachOp} {m : Nat} (hm : m < ops.length) :
    nonLabels ops (m + 1) = nonLabels ops m + (if isLabel ops[m] then 0 else 1) := by
  simp only [nonLabels, List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some,
    List.filter_append, List.length_append]
  cases hb : isLabel ops[m] <;> simp [hb]

/-- 63: a backward jump has a non-`Label` op between its target `Label` and itself. -/
theorem jumpDistance_at (h : jumpDistanceB fx = true) (labels : LabelsOf fx.ops fx.labels)
    (small : fx.ops.length + 3 ≤ NONE) (hlabs : fx.labels.length ≤ NONE)
    {k j : Nat} {op : mach.MachOp} {l : Std.U32} (hk : fx.ops[k]? = some op)
    (hl : jumpLabel op = some l.val) (hj : fx.ops[j]? = some (.Label l)) (hjk : j < k) :
    ∃ i op', j < i ∧ i < k ∧ fx.ops[i]? = some op' ∧ isLabel op' = false := by
  have hkl : k < fx.ops.length := (List.getElem?_eq_some_iff.mp hk).1
  simp only [jumpDistanceB, List.all_eq_true, List.mem_range] at h
  have := h k hkl
  rw [hk] at this
  have hpos := labels.complete l j hj
  have hjne : j ≠ NONE := by omega
  have hlne := label_ne_none hlabs hpos hjne
  simp only [hl, hpos, Bool.or_eq_true, decide_eq_true_eq] at this
  have hnl : nonLabels fx.ops (j + 1) < nonLabels fx.ops k := by
    rcases this with ((c | c) | c) | c
    · exact absurd c hlne
    · exact absurd c hjne
    · omega
    · exact c
  by_contra hno
  push_neg at hno
  have key : ∀ m, j + 1 ≤ m → m ≤ k → nonLabels fx.ops m = nonLabels fx.ops (j + 1) := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hm1 with e | e
      · rw [e]
      · rw [nonLabels_succ (by omega), ih (by omega) (by omega)]
        have := hno m fx.ops[m] (by omega) (by omega) (List.getElem?_eq_getElem (by omega))
        simp only [ne_eq, Bool.not_eq_false] at this
        simp [this]
  have := key k (by omega) le_rfl
  omega

end facts

end

end BeamcProofs.Sim.F0.CertCheck

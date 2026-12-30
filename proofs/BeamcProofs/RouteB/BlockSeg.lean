import BeamcProofs.RouteB.BlockFloat

/-!
# Route B: one side's symbolic invariant along a block

`SymInv run entry E regs₀ regs k` says the registers `regs` before row `k` of a block hold what
the validator's environment says: a value the block has defined so far holds the denotation
of its symbol, and every other value still holds what it held at the block's entry (`regs₀`).
What the entry registers must give the values the block reads before defining them is the
block's entry obligation `CarriedOk` (discharged at the function level, from the agreement of
the two sides and the constant invariant).

Under the invariant, the operand registers of every row are denoted by its operand symbols
(`SymInv.argsDenote`), and a floating row that succeeds keeps the invariant
(`SymInv.write`).
-/

namespace BeamcProofs.RouteB

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot slot_injective)

variable {ar : Arena} {f : ssa.SsaFunction} {rows : List ssa.SsaInstr} {term : ssa.SsaTerm}

/-- One side's symbolic invariant before row `k` of its block. -/
structure SymInv (run : SideRun ar f rows term) (entry : List ssa.ValId) (E : Env)
    (regs₀ regs : RegFile) (k : Nat) : Prop where
  defined : ∀ (v : ssa.ValId) sy, v.val < f.val_types.val.length → run.env k v.val = some sy →
    regs (slot entry v) = denote ar E sy
  carried : ∀ (v : ssa.ValId), v.val < f.val_types.val.length → run.env k v.val = none →
    regs (slot entry v) = regs₀ (slot entry v)

/-- The block's entry obligation: every operand the block reads before defining it is denoted
by its symbol in the entry registers. -/
def CarriedOk (run : SideRun ar f rows term) (entry : List ssa.ValId) (E : Env)
    (regs₀ : RegFile) : Prop :=
  ∀ k (_ : k < rows.length), List.Forall₂
    (fun u a => run.env k u.val = none → denote ar E a = regs₀ (slot entry u)) (run.uses k) (run.args k)

theorem forall₂_combine {α β : Type} {R S T : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ S l₁ l₂ →
      (∀ a b, R a b → S a b → T a b) → List.Forall₂ T l₁ l₂
  | [], [], .nil, .nil, _ => .nil
  | _ :: _, _ :: _, .cons r rs, .cons s ss, h => .cons (h _ _ r s) (forall₂_combine rs ss h)

/-- At the entry of the block the invariant holds for the entry registers. -/
theorem SymInv.start (run : SideRun ar f rows term) (entry : List ssa.ValId) (E : Env)
    (regs₀ : RegFile) : SymInv run entry E regs₀ regs₀ 0 where
  defined v sy _ h := by rw [run.envStart] at h; cases h
  carried _ _ _ := rfl

/-- Under the invariant, the row's operand symbols denote its operand registers. -/
theorem SymInv.argsDenote {run : SideRun ar f rows term} {entry : List ssa.ValId} {E : Env}
    {regs₀ regs : RegFile} {k : Nat} (inv : SymInv run entry E regs₀ regs k)
    (carried : CarriedOk run entry E regs₀) (hk : k < rows.length) :
    ArgsDenote ar E entry regs (run.uses k) (run.args k) := by
  refine forall₂_combine (run.argsSym k hk) (carried k hk) ?_
  intro u a sym entryOk
  obtain ⟨inRange, rest⟩ := sym
  cases henv : run.env k u.val with
  | some sy =>
    rw [henv] at rest
    simp only at rest
    rw [rest, inv.defined u sy inRange henv]
  | none =>
    rw [entryOk henv, inv.carried u inRange henv]

/-- A floating row that succeeds keeps the invariant. -/
theorem SymInv.write {run : SideRun ar f rows term} {entry : List ssa.ValId} {E : Env}
    {regs₀ regs : RegFile} {k : Nat} (inv : SymInv run entry E regs₀ regs k)
    {d : ssa.ValId} {sy : Nat} {v : FullVal} (henv : run.env (k + 1) = setEnv f (run.env k) d sy)
    (hv : denote ar E sy = some v) :
    SymInv run entry E regs₀ (regs.write (slot entry d) v) (k + 1) := by
  have other : ∀ w : ssa.ValId, w ≠ d → (regs.write (slot entry d) v) (slot entry w) = regs (slot entry w) := by
    intro w hw
    simp only [RegFile.write]
    rw [if_neg (fun h => hw (slot_injective entry h).symm)]
  constructor
  · intro w sw inRange hw
    rw [henv] at hw
    unfold setEnv at hw
    split at hw
    · by_cases same : w.val = d.val
      · have wd : w = d := UScalar.eq_of_val_eq same
        subst wd
        rw [Function.update_self] at hw
        cases hw
        simp [RegFile.write, hv]
      · rw [Function.update_of_ne same] at hw
        have wd : w ≠ d := fun h => same (by rw [h])
        rw [other w wd, inv.defined w sw inRange hw]
    · rename_i notIn
      have wd : w ≠ d := by
        rintro rfl
        exact notIn inRange
      rw [other w wd, inv.defined w sw inRange hw]
  · intro w inRange hw
    rw [henv] at hw
    unfold setEnv at hw
    split at hw
    · by_cases same : w.val = d.val
      · rw [same, Function.update_self] at hw
        cases hw
      · rw [Function.update_of_ne same] at hw
        have wd : w ≠ d := fun h => same (by rw [h])
        rw [other w wd, inv.carried w inRange hw]
    · rename_i notIn
      have wd : w ≠ d := by
        rintro rfl
        exact notIn inRange
      rw [other w wd, inv.carried w inRange hw]

/-! ## Running a floating segment -/

/-- Row `k` does not fail: if it is fallible, its failure predicate denotes `false`. -/
def NoFail (run : SideRun ar f rows term) (E : Env) (k : Nat) : Prop :=
  (run.res k).kind = .fallible → denoteFails ar E (run.res k).fails = some false

/-- Row `k` fails: it is fallible and its failure predicate denotes `true`. -/
def Fails (run : SideRun ar f rows term) (E : Env) (k : Nat) : Prop :=
  (run.res k).kind = .fallible ∧ denoteFails ar E (run.res k).fails = some true

/-- The row is not stuck: a pure row's symbol denotes, a fallible row's failure predicate
denotes and, when it is `false`, so does its symbol. This is the semantic premise `Settled`
(register typing) seen through the symbols; it is carried as an explicit hypothesis, and only
for rows reached with no earlier row of the segment failing (`seg_run`). LV2 discharges it from
the i64 register-typing invariant of the source run through `settled_checked`. -/
def SettledSym (run : SideRun ar f rows term) (E : Env) (k : Nat) : Prop :=
  ∀ d sy, (run.res k).defs = [(d, sy)] →
    ((run.res k).kind = .pure → (denote ar E sy).isSome) ∧
      ((run.res k).kind = .fallible → (denoteFails ar E (run.res k).fails).isSome ∧
        (denoteFails ar E (run.res k).fails = some false → (denote ar E sy).isSome))

/-- The rows of one side's block are placed at consecutive program points from `pc0`. -/
def Placed (code : Program) (m pc0 : Nat) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (link : Opt.Extracted.CoreToFullSsa.Link)
    (rows : List ssa.SsaInstr) : Prop :=
  ∀ k (hk : k < rows.length), ∃ row, Opt.Extracted.CoreToFullSsa.instr f base entry rows[k] link = some row ∧
    (code.blocks m)[pc0 + k]? = some row

theorem state_eta (s : State World) {pc : Nat} (h : s.frame.point.pc = pc) :
    (s.atPc pc).withRegs s.frame.regs = s := by
  obtain ⟨⟨⟨m, p⟩, regs, hs, c⟩, stack, process⟩ := s
  simp only at h
  subst h
  rfl

open Opt.FullPassSound (Segment) in
/-- **Running a floating segment on one side.** From row `k` with the invariant, the rows
`k, …, k + n - 1` (all floating) either all succeed, reaching row `k + n` with the invariant
after `n` silent steps, or the first failing row `k*` is reached after `k* - k` silent steps,
with the invariant, and jumps to its exit block. A row needs `SettledSym` only when no earlier
row from `k` fails: rows after a failure are never run, and may not denote at all (a checked
overflow makes every later row reading its result undefined). -/
theorem seg_run (runtime : Runtime World) (code : Program)
    {run : SideRun ar f rows term} {entry : List ssa.ValId} {E : Env} {regs₀ : RegFile}
    {base : Nat} {link : Opt.Extracted.CoreToFullSsa.Link} {m pc0 : Nat}
    (wf : ar.WF) (bound : ar.length < NONE) (literals : E.literal = link.literal)
    (placed : Placed code m pc0 f base entry link rows) (carried : CarriedOk run entry E regs₀) :
    ∀ n k (s : State World), k + n ≤ rows.length →
      (∀ k', k ≤ k' → k' < k + n → ∀ h : k' < rows.length, isFloating f rows[k'] = true) →
      (∀ k', k ≤ k' → k' < k + n → (∀ k'', k ≤ k'' → k'' < k' → NoFail run E k'') →
        SettledSym run E k') →
      s.currentModule = m → s.frame.point.pc = pc0 + k →
      SymInv run entry E regs₀ s.frame.regs k →
      (∃ regs', Segment (step runtime code) s n [] ((s.atPc (pc0 + (k + n))).withRegs regs') ∧
          SymInv run entry E regs₀ regs' (k + n) ∧ ∀ k', k ≤ k' → k' < k + n → NoFail run E k') ∨
        (∃ kf target regs', k ≤ kf ∧ kf < k + n ∧ (∀ k', k ≤ k' → k' < kf → NoFail run E k') ∧
          Fails run E kf ∧ (run.res kf).exit = some target ∧ SymInv run entry E regs₀ regs' kf ∧
          Segment (step runtime code) s (kf - k) [] ((s.atPc (pc0 + kf)).withRegs regs') ∧
          step runtime code ((s.atPc (pc0 + kf)).withRegs regs') =
            jump runtime ((s.atPc (pc0 + kf)).withRegs regs')
              (Opt.Extracted.CoreToFullSsa.blockPc f base target.val)) := by
  intro n
  induction n with
  | zero =>
    intro k s _ _ _ _ hpc _
    left
    refine ⟨s.frame.regs, ?_, ?_, fun k' h1 h2 => absurd h2 (by omega)⟩
    · rw [Nat.add_zero, state_eta s hpc]
      exact .nil s
    · simpa using ‹SymInv run entry E regs₀ s.frame.regs k›
  | succ n ih =>
    intro k s hlen floating settled hm hpc inv
    have hk : k < rows.length := by omega
    have fl := floating k (le_refl k) (by omega) hk
    obtain ⟨row, lowered, at_pc⟩ := placed k hk
    have placedHere : (code.blocks s.currentModule)[s.frame.point.pc]? = some row := by
      rw [hm, hpc]; exact at_pc
    have ops := inv.argsDenote carried hk
    obtain ⟨us, usOk, usEq⟩ := run.usesOk k hk
    rw [← usEq, floating_operands fl usOk] at ops
    obtain ⟨d, sy, hdefs, outcome⟩ :=
      float_step runtime code s run wf bound k hk fl lowered placedHere ops literals
    obtain ⟨_, _, d', sy', hdefs', _, henv⟩ := run.float k hk fl
    rw [hdefs] at hdefs'
    obtain ⟨rfl, rfl⟩ : d = d' ∧ sy = sy' := by simpa using hdefs'
    have sett := settled k (le_refl k) (by omega) (fun k'' a b => absurd b (by omega)) d sy hdefs
    -- the row succeeds with value `v`: continue from row `k + 1`
    have continue_ : ∀ v, denote ar E sy = some v → NoFail run E k →
        step runtime code s = .next [] (s.advance.withRegs (s.frame.regs.write (slot entry d) v)) →
        (∃ regs', Segment (step runtime code) s (n + 1) []
            ((s.atPc (pc0 + (k + (n + 1)))).withRegs regs') ∧
            SymInv run entry E regs₀ regs' (k + (n + 1)) ∧
            ∀ k', k ≤ k' → k' < k + (n + 1) → NoFail run E k') ∨
          (∃ kf target regs', k ≤ kf ∧ kf < k + (n + 1) ∧ (∀ k', k ≤ k' → k' < kf → NoFail run E k') ∧
            Fails run E kf ∧ (run.res kf).exit = some target ∧ SymInv run entry E regs₀ regs' kf ∧
            Segment (step runtime code) s (kf - k) [] ((s.atPc (pc0 + kf)).withRegs regs') ∧
            step runtime code ((s.atPc (pc0 + kf)).withRegs regs') =
              jump runtime ((s.atPc (pc0 + kf)).withRegs regs')
                (Opt.Extracted.CoreToFullSsa.blockPc f base target.val)) := by
      intro v hv noFail hstep
      let s1 := s.advance.withRegs (s.frame.regs.write (slot entry d) v)
      have inv1 : SymInv run entry E regs₀ s1.frame.regs (k + 1) := inv.write henv hv
      have hpc1 : s1.frame.point.pc = pc0 + (k + 1) := by
        simp only [s1, State.withRegs, State.advance, State.atPc, hpc]; omega
      have hm1 : s1.currentModule = m := by
        simpa only [s1, State.currentModule, State.withRegs, State.advance, State.atPc] using hm
      rcases ih (k + 1) s1 (by omega)
          (fun k' a b => floating k' (by omega) (by omega))
          (fun k' a b prior => settled k' (by omega) (by omega) (fun k'' a' b' => by
            rcases Nat.eq_or_lt_of_le a' with rfl | a'
            · exact noFail
            · exact prior k'' (by omega) b')) hm1 hpc1 inv1 with
        ⟨regs', seg, inv', nf⟩ | ⟨kf, target, regs', lo, hi, nf, fails, hexit, invf, seg, hjump⟩
      · left
        refine ⟨regs', ?_, by simpa [Nat.add_assoc, Nat.add_comm 1 n] using inv', ?_⟩
        · have eq : (s1.atPc (pc0 + (k + 1 + n))).withRegs regs' =
              (s.atPc (pc0 + (k + (n + 1)))).withRegs regs' := by
            simp only [s1, State.withRegs, State.advance, State.atPc]
            congr 3 <;> omega
          rw [← eq]
          simpa using Segment.cons hstep seg
        · intro k' a b
          rcases Nat.eq_or_lt_of_le a with rfl | a
          · exact noFail
          · exact nf k' (by omega) (by omega)
      · right
        refine ⟨kf, target, regs', by omega, by omega, ?_, fails, hexit, invf, ?_, ?_⟩
        · intro k' a b
          rcases Nat.eq_or_lt_of_le a with rfl | a
          · exact noFail
          · exact nf k' (by omega) b
        · have eq : (s1.atPc (pc0 + kf)).withRegs regs' = (s.atPc (pc0 + kf)).withRegs regs' := by
            simp only [s1, State.withRegs, State.advance, State.atPc]
          have count : kf - k = (kf - (k + 1)) + 1 := by omega
          rw [count, ← eq]
          simpa using Segment.cons hstep seg
        · have eq : (s1.atPc (pc0 + kf)).withRegs regs' = (s.atPc (pc0 + kf)).withRegs regs' := by
            simp only [s1, State.withRegs, State.advance, State.atPc]
          rw [← eq]; exact hjump
    rcases outcome with ⟨hpure, hstep⟩ | ⟨hfall, target, hexit, hstep⟩
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((sett.1) hpure)
      apply continue_ v hv
      · intro hf; rw [hpure] at hf; cases hf
      · rw [hstep, hv]
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((sett.2 hfall).1)
      cases b with
      | false =>
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((sett.2 hfall).2 hb)
        apply continue_ v hv (fun _ => hb)
        rw [hstep, hb, hv]
      | true =>
        right
        refine ⟨k, target, s.frame.regs, le_refl k, by omega, fun k' a b => absurd b (by omega),
          ⟨hfall, hb⟩, hexit, inv, ?_, ?_⟩
        · rw [Nat.sub_self, ← hpc, state_eta s rfl]
          exact .nil s
        · rw [← hpc, state_eta s rfl, hstep, hb]

/-! ## The exit a segment leaves through -/

/-- The truth valuation of failure predicates under `E`. -/
def failsTrue (ar : Arena) (E : Env) (fl : Nat) : Bool := decide (denoteFails ar E fl = some true)

/-- The side exit a row contributes to `SideRun.segExits`. -/
def exitOf (run : SideRun ar f rows term) (k : Nat) : Option (Nat × Nat) :=
  if (run.res k).kind = .fallible then (run.res k).exit.map fun e => ((run.res k).fails, e.val)
  else none

theorem segExits_eq (run : SideRun ar f rows term) (j : Nat) :
    run.segExits j = (run.seg j).filterMap (exitOf run) := rfl

theorem exitOf_some {run : SideRun ar f rows term} {k : Nat} {x : Nat × Nat}
    (h : exitOf run k = some x) : (run.res k).kind = .fallible ∧ x.1 = (run.res k).fails := by
  unfold exitOf at h
  split at h
  · rename_i hk
    cases he : (run.res k).exit with
    | none => rw [he] at h; cases h
    | some e => rw [he] at h; cases h; exact ⟨hk, rfl⟩
  · cases h

/-- A row that does not fail contributes no taken side exit. -/
theorem firstExit_cons_noFail (run : SideRun ar f rows term) (E : Env) {k : Nat}
    (nf : NoFail run E k) (L : List Nat) :
    firstExit (failsTrue ar E) ((k :: L).filterMap (exitOf run)) =
      firstExit (failsTrue ar E) (L.filterMap (exitOf run)) := by
  rw [List.filterMap_cons]
  cases hx : exitOf run k with
  | none => rfl
  | some x =>
    obtain ⟨hk, h1⟩ := exitOf_some hx
    have hf : failsTrue ar E x.1 = false := by
      simp only [failsTrue, h1, nf hk]; decide
    simp only [firstExit, List.find?_cons, hf]

/-- No row fails: no side exit is taken. -/
theorem firstExit_none (run : SideRun ar f rows term) (E : Env) :
    ∀ L : List Nat, (∀ k ∈ L, NoFail run E k) →
      firstExit (failsTrue ar E) (L.filterMap (exitOf run)) = none
  | [], _ => rfl
  | k :: L, h => by
    rw [firstExit_cons_noFail run E (h k List.mem_cons_self) L]
    exact firstExit_none run E L (fun k' m => h k' (List.mem_cons_of_mem _ m))

/-- The first failing row's exit is the first side exit taken. -/
theorem firstExit_some (run : SideRun ar f rows term) (E : Env) {kf : Nat} {target : ssa.BlockId}
    (fails : Fails run E kf) (hexit : (run.res kf).exit = some target) :
    ∀ pre post : List Nat, (∀ k ∈ pre, NoFail run E k) →
      firstExit (failsTrue ar E) ((pre ++ kf :: post).filterMap (exitOf run)) = some target.val
  | [], post, _ => by
    have hx : exitOf run kf = some ((run.res kf).fails, target.val) := by
      simp only [exitOf, if_pos fails.1, hexit, Option.map_some]
    have hf : failsTrue ar E (run.res kf).fails = true := by
      simp only [failsTrue, fails.2]; decide
    rw [List.nil_append, List.filterMap_cons, hx]
    simp only [firstExit, List.find?_cons, hf, Option.map_some]
  | k :: pre, post, h => by
    rw [List.cons_append, firstExit_cons_noFail run E (h k List.mem_cons_self)]
    exact firstExit_some run E fails hexit pre post (fun k' m => h k' (List.mem_cons_of_mem _ m))

end BeamcProofs.RouteB

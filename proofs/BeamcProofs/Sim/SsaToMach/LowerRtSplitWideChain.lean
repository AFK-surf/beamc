/-
L1 part 2: a chain of primitive rows against one padded wide row (`split_wide_ops`).

The target program `T` replaces one wide primitive row by a chain of `n` rows; the padded source
`U` keeps the wide row at the chain's last failure point `w` and fills the other `n - 1` rows with
zero-word heap checks (`gcSafepoint 0`, a pure runtime event), so `T` and `U` have the same code
layout. This file states what a chain must satisfy (`Contract`: before row `w` its rows write only
fresh slots and fail exactly where the wide row fails; from row `w` on they cannot fail and end
with the wide row's results) and runs the rows of one activation on register files (`primStep`).
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideSim
import BeamcProofs.Sim.SsaToMach.StackMapCheck.LiveStep

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Chain

open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

variable {World : Type}

/-- The result of one primitive row on a register file and a process. -/
inductive RowResult (World : Type) where
  | ok (regs : RegFile) (process : Process World) (trace : Trace)
  | fail (exception : Exception) (process : Process World) (trace : Trace)
  | stuck

/-- One primitive row of module `m` (`execPrim` without the code point). -/
def primStep (runtime : Runtime World) (m : Nat) (b : PrimBlock) (regs : RegFile)
    (process : Process World) : RowResult World :=
  match b.args.mapM (Operand.read regs) with
  | none => .stuck
  | some args =>
    match b.op.eval runtime m process args with
    | .malformed => .stuck
    | .values defs process' tr =>
      match bindResults regs b.replacements defs with
      | some regs' => .ok regs' process' tr
      | none => .stuck
    | .failed e process' tr => .fail e process' tr

/-- The control transfer of a failing row. -/
def failTransition (runtime : Runtime World) (s : State World) (b : PrimBlock) (e : Exception) :
    TracedStep (State World) :=
  match b.failBlock with
  | some target => jump runtime s target
  | none => s.raise e

theorem execPrim_eq (runtime : Runtime World) (s : State World) (b : PrimBlock) :
    execPrim runtime s b =
      match primStep runtime s.currentModule b s.frame.regs s.process with
      | .ok regs p tr => .next tr ({ s with process := p }.advance.withRegs regs)
      | .fail e p tr => (failTransition runtime { s with process := p } b e).prepend tr
      | .stuck => .stuck := by
  unfold execPrim primStep failTransition
  cases b.args.mapM (Operand.read s.frame.regs) with
  | none => rfl
  | some args =>
    simp only
    cases b.op.eval runtime s.currentModule s.process args with
    | malformed => rfl
    | values defs p tr =>
      simp only
      cases bindResults s.frame.regs b.replacements defs <;> rfl
    | failed e p tr => rfl

/-- The padding row of `U`: a zero-word heap check. -/
def hc0 : PrimBlock := ⟨.gcSafepoint 0, [], [], none⟩

theorem hc0_step (runtime : Runtime World) (m : Nat) (regs : RegFile) (process : Process World) :
    primStep runtime m hc0 regs process = .ok regs process [.evGcSafepoint 0] := by
  simp [primStep, hc0, Prim.eval, bindResults]

/-- Prepend a trace to a row result. -/
def RowResult.prepend (tr : Trace) : RowResult World → RowResult World
  | .ok regs p tr' => .ok regs p (tr ++ tr')
  | .fail e p tr' => .fail e p (tr ++ tr')
  | .stuck => .stuck

/-- Run rows in order until one does not succeed. -/
def runRows (runtime : Runtime World) (m : Nat) : List PrimBlock → RegFile → Process World →
    RowResult World
  | [], regs, process => .ok regs process []
  | b :: bs, regs, process =>
    match primStep runtime m b regs process with
    | .ok regs' process' tr => (runRows runtime m bs regs' process').prepend tr
    | other => other

theorem RowResult.prepend_prepend (a b : Trace) (r : RowResult World) :
    (r.prepend b).prepend a = r.prepend (a ++ b) := by
  cases r <;> simp [RowResult.prepend]

theorem runRows_append (runtime : Runtime World) (m : Nat) :
    ∀ (rows : List PrimBlock) (b : PrimBlock) (regs : RegFile) (process : Process World),
    runRows runtime m (rows ++ [b]) regs process =
      match runRows runtime m rows regs process with
      | .ok regs' process' tr => (primStep runtime m b regs' process').prepend tr
      | other => other
  | [], b, regs, process => by
    simp only [List.nil_append, runRows]
    cases primStep runtime m b regs process <;> simp [runRows, RowResult.prepend]
  | c :: rows, b, regs, process => by
    simp only [List.cons_append, runRows]
    cases primStep runtime m c regs process with
    | ok regs' process' tr =>
      simp only
      rw [runRows_append runtime m rows b regs' process']
      cases runRows runtime m rows regs' process' with
      | ok r p t =>
        simp only
        cases h : primStep runtime m b r p <;> simp [RowResult.prepend, h]
      | fail => rfl
      | stuck => rfl
    | fail => rfl
    | stuck => rfl

/-- `(regs', process')` after the first `i` rows, all successful. -/
def Prefix (runtime : Runtime World) (m : Nat) (rows : List PrimBlock) (i : Nat) (regs : RegFile)
    (process : Process World) (regs' : RegFile) (process' : Process World) : Prop :=
  ∃ tr, runRows runtime m (rows.take i) regs process = .ok regs' process' tr

theorem Prefix.zero (runtime : Runtime World) (m : Nat) (rows : List PrimBlock) (regs : RegFile)
    (process : Process World) : Prefix runtime m rows 0 regs process regs process :=
  ⟨[], by simp [runRows]⟩

theorem Prefix.succ {runtime : Runtime World} {m : Nat} {rows : List PrimBlock} {i : Nat}
    {r0 r1 r2 : RegFile} {p0 p1 p2 : Process World} {tr : Trace}
    (pre : Prefix runtime m rows i r0 p0 r1 p1) (h : i < rows.length)
    (step : primStep runtime m rows[i] r1 p1 = .ok r2 p2 tr) :
    Prefix runtime m rows (i + 1) r0 p0 r2 p2 := by
  obtain ⟨tr0, run⟩ := pre
  refine ⟨tr0 ++ tr, ?_⟩
  rw [List.take_succ, List.getElem?_eq_getElem h, Option.toList_some, runRows_append, run]
  simp [step, RowResult.prepend]

theorem Prefix.deterministic {runtime : Runtime World} {m : Nat} {rows : List PrimBlock} {i : Nat}
    {r0 r1 r2 : RegFile} {p0 p1 p2 : Process World}
    (h1 : Prefix runtime m rows i r0 p0 r1 p1) (h2 : Prefix runtime m rows i r0 p0 r2 p2) :
    r1 = r2 ∧ p1 = p2 := by
  obtain ⟨_, a⟩ := h1
  obtain ⟨_, b⟩ := h2
  rw [a] at b
  cases b
  exact ⟨rfl, rfl⟩

theorem runRows_append_ok (runtime : Runtime World) (m : Nat) :
    ∀ (l1 l2 : List PrimBlock) (regs : RegFile) (process : Process World) regs' process' tr,
    runRows runtime m (l1 ++ l2) regs process = .ok regs' process' tr →
    ∃ regs1 process1 tr1, runRows runtime m l1 regs process = .ok regs1 process1 tr1
  | [], _, regs, process, _, _, _, _ => ⟨regs, process, [], rfl⟩
  | b :: l1, l2, regs, process, regs', process', tr, h => by
    simp only [List.cons_append, runRows] at h ⊢
    cases hb : primStep runtime m b regs process with
    | ok r p t =>
      rw [hb] at h
      simp only at h ⊢
      cases hr : runRows runtime m (l1 ++ l2) r p with
      | ok r2 p2 t2 =>
        obtain ⟨r1, p1, t1, h1⟩ := runRows_append_ok runtime m l1 l2 r p r2 p2 t2 hr
        rw [h1]
        exact ⟨r1, p1, t ++ t1, rfl⟩
      | fail => rw [hr] at h; cases h
      | stuck => rw [hr] at h; cases h
    | fail => rw [hb] at h; cases h
    | stuck => rw [hb] at h; cases h

theorem Prefix.le {runtime : Runtime World} {m : Nat} {rows : List PrimBlock} {i j : Nat}
    {r0 r1 : RegFile} {p0 p1 : Process World} (pre : Prefix runtime m rows i r0 p0 r1 p1)
    (le : j ≤ i) : ∃ r2 p2, Prefix runtime m rows j r0 p0 r2 p2 := by
  obtain ⟨tr, run⟩ := pre
  have split : rows.take i = rows.take j ++ (rows.take i).drop j := by
    have h := (List.take_append_drop j (rows.take i)).symm
    rwa [List.take_take, Nat.min_eq_left le] at h
  rw [split] at run
  obtain ⟨r2, p2, t2, h⟩ := runRows_append_ok runtime m _ _ r0 p0 r1 p1 tr run
  exact ⟨r2, p2, t2, h⟩

theorem Prefix.inv {runtime : Runtime World} {m : Nat} {rows : List PrimBlock} {i : Nat}
    {r0 r2 : RegFile} {p0 p2 : Process World} (pre : Prefix runtime m rows (i + 1) r0 p0 r2 p2)
    (h : i < rows.length) :
    ∃ r1 p1 tr, Prefix runtime m rows i r0 p0 r1 p1 ∧ primStep runtime m rows[i] r1 p1 = .ok r2 p2 tr := by
  obtain ⟨tr, run⟩ := pre
  rw [List.take_succ, List.getElem?_eq_getElem h, Option.toList_some, runRows_append] at run
  cases h1 : runRows runtime m (rows.take i) r0 p0 with
  | ok r1 p1 t =>
    rw [h1] at run
    simp only at run
    cases h2 : primStep runtime m rows[i] r1 p1 with
    | ok r p t' =>
      rw [h2] at run
      simp only [RowResult.prepend, RowResult.ok.injEq] at run
      obtain ⟨rfl, rfl, _⟩ := run
      exact ⟨r1, p1, t', ⟨t, h1⟩, h2⟩
    | fail => rw [h2] at run; cases run
    | stuck => rw [h2] at run; cases run
  | fail => rw [h1] at run; cases run
  | stuck => rw [h1] at run; cases run

theorem primStep_ok_eval {runtime : Runtime World} {m : Nat} {b : PrimBlock} {regs regs' : RegFile}
    {process process' : Process World} {tr : Trace}
    (h : primStep runtime m b regs process = .ok regs' process' tr) :
    ∃ args defs, b.args.mapM (Operand.read regs) = some args ∧
      Prim.eval runtime m process b.op args = .values defs process' tr ∧
      bindResults regs b.replacements defs = some regs' := by
  unfold primStep at h
  cases ha : b.args.mapM (Operand.read regs) with
  | none => rw [ha] at h; cases h
  | some args =>
    rw [ha] at h
    simp only at h
    cases he : Prim.eval runtime m process b.op args with
    | malformed => rw [he] at h; cases h
    | failed => rw [he] at h; cases h
    | values defs p t =>
      rw [he] at h
      simp only at h
      cases hb : bindResults regs b.replacements defs with
      | none => rw [hb] at h; cases h
      | some r =>
        rw [hb] at h
        simp only [RowResult.ok.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨args, defs, rfl, he, hb⟩

/-- The rows of a chain against its wide row: the operand values of the wide row determine
every chain row's outcome. `w` is the last row that can fail. -/
structure Contract (runtime : Runtime World) (m : Nat) (rows : List PrimBlock) (w : Nat)
    (wide : PrimBlock) (fresh : Nat → Prop) : Prop where
  w_lt : w < rows.length
  /-- A successful chain row emits no language-level event. -/
  rowTrace : ∀ i (h : i < rows.length) regs process regs' process' tr,
    primStep runtime m rows[i] regs process = .ok regs' process' tr → eraseInternalEvents tr = []
  wideTrace : ∀ regs process regs' process' tr,
    primStep runtime m wide regs process = .ok regs' process' tr → eraseInternalEvents tr = []
  /-- Up to `w`: the rows keep the process, write only fresh slots, and fail (or get stuck)
  exactly as the wide row does on the agreeing file `wideRegs`, which does not get stuck (the
  source run is safe). -/
  before : ∀ regs wideRegs process, (∀ o ∈ wide.args, o.read regs = o.read wideRegs) →
    primStep runtime m wide wideRegs process ≠ .stuck → ∀ i ≤ w, ∀ regs' process', Prefix runtime m rows i regs process regs' process' →
      process' = process ∧ StackMapCheck.LiveStep.Agree (fun r => ¬ fresh r) regs' regs ∧
      (∀ (h : i < rows.length) e p tr, primStep runtime m rows[i] regs' process' = .fail e p tr →
        primStep runtime m wide wideRegs process = .fail e p tr) ∧
      (∀ (h : i < rows.length), primStep runtime m rows[i] regs' process' = .stuck →
        primStep runtime m wide wideRegs process = .stuck)
  /-- Past `w`: the wide row succeeded, every later row succeeds, and the chain ends with the wide
  row's results on its destinations and the original file elsewhere (fresh slots aside). -/
  after : ∀ regs wideRegs process, (∀ o ∈ wide.args, o.read regs = o.read wideRegs) →
    ∀ regsW processW, Prefix runtime m rows (w + 1) regs process regsW processW →
      ∃ regsU processU trU, primStep runtime m wide wideRegs process = .ok regsU processU trU ∧
        (∀ j (h : j < rows.length), w < j → ∀ regs' process',
          Prefix runtime m rows j regs process regs' process' →
          ∃ regs'' process'' tr, primStep runtime m rows[j] regs' process' = .ok regs'' process'' tr) ∧
        ∀ regsN processN, Prefix runtime m rows rows.length regs process regsN processN →
          processN = processU ∧ ∀ r, ¬ fresh r →
            (r ∈ wide.replacements → regsN r = regsU r) ∧
            (r ∉ wide.replacements → regsN r = regs r ∧ regsU r = wideRegs r)

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Chain

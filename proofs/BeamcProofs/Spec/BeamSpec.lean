/-
  Reference semantics of decoded OTP 29 BEAM code: a small-step **specification
  interpreter** (Lean only — `beamc` itself never interprets BEAM code; this is the
  meaning the compiled code must preserve).

  * Machine state: `x` / `y` register files, call-stack frames with continuation pointers
    and active `try` handlers, the reduction counter `reds`, the observable trace.
  * Reductions: every function call and every backward jump (the only ways BEAM code can
    loop) costs one reduction; at `reds = 0` the step emits `Event.yield`, the scheduler
    refills the budget (`contextReds` = `abi::CONTEXT_REDS` = 4000) and the step proceeds.
  * Exceptions unwind frames to the innermost active `try` handler (`x0` = class atom,
    `x1` = reason, `x2` = stack trace), or end the process with `Outcome.exc`.

  Proven here: `stepBeam` is deterministic (`StepBeam.deterministic`, `runBeam_deterministic`),
  reductions never increase except when yielding (`stepBeam_reds_le`), every reduction point
  either consumes a reduction or yields (`stepBeam_redPoint`), and over any run the number of
  reduction points executed without a yield is bounded by the initial budget
  (`runBeam_bounded_preemption`).
-/
import BeamcProofs.Spec.Value

namespace BeamcProofs.Spec.Beam

open BeamcProofs.Spec

/-- `abi::CONTEXT_REDS`: reductions per scheduler time slice. -/
def contextReds : Nat := 4000

/-- Register operands. -/
inductive Reg where
  | x : Nat → Reg
  | y : Nat → Reg
  deriving Repr, DecidableEq

/-- Source operands (registers or immediates/literals). -/
inductive Src where
  | reg : Reg → Src
  | int : Int → Src
  | atom : Nat → Src
  | nil : Src
  | lit : Val → Src
  deriving Repr

/-- The decoded generic instructions covered by the reference semantics (labels are label
numbers, resolved through `findLabel`; label 0 = "no fail label"). -/
inductive Instr where
  | label : Nat → Instr
  | funcInfo : Nat → Nat → Nat → Instr
  | intCodeEnd : Instr
  | move : Src → Reg → Instr
  /-- `call Arity Label`. -/
  | call : Nat → Nat → Instr
  /-- `call_only Arity Label` (tail call, no frame). -/
  | callOnly : Nat → Nat → Instr
  /-- `call_last Arity Label Dealloc` (drop the frame, then tail call). -/
  | callLast : Nat → Nat → Nat → Instr
  | ret : Instr
  /-- `allocate StackNeed Live`: push a frame of `StackNeed` y registers. -/
  | allocate : Nat → Nat → Instr
  | deallocate : Nat → Instr
  | jump : Nat → Instr
  | isEqExact : Nat → Src → Src → Instr
  | isNeExact : Nat → Src → Src → Instr
  | isLt : Nat → Src → Src → Instr
  | isGe : Nat → Src → Src → Instr
  | isInteger : Nat → Src → Instr
  | isAtom : Nat → Src → Instr
  | isNil : Nat → Src → Instr
  | isTuple : Nat → Src → Instr
  | isNonemptyList : Nat → Src → Instr
  | testArity : Nat → Src → Nat → Instr
  /-- `select_val Src Fail [Value, Label, ...]`. -/
  | selectVal : Src → Nat → List (Val × Nat) → Instr
  | getTupleElement : Src → Nat → Reg → Instr
  | putTuple2 : Reg → List Src → Instr
  | getList : Src → Reg → Reg → Instr
  | getHd : Src → Reg → Instr
  | getTl : Src → Reg → Instr
  | putList : Src → Src → Reg → Instr
  /-- `gc_bif '+'/2`, `gc_bif '-'/2`, `gc_bif '*'/2`: fail label, operands, destination. -/
  | add : Nat → Src → Src → Reg → Instr
  | sub : Nat → Src → Src → Reg → Instr
  | mul : Nat → Src → Src → Reg → Instr
  | badmatch : Src → Instr
  | caseEnd : Src → Instr
  /-- `raise Class Reason` with the class already decoded. -/
  | raise : ExcClass → Src → Instr
  /-- `try Y Label`: install a handler (in y slot `Y`). -/
  | tryEnter : Nat → Nat → Instr
  | tryEnd : Nat → Instr
  /-- `try_case Y`: the handler is entered; drop it. -/
  | tryCase : Nat → Instr
  deriving Repr

abbrev Code := Array Instr

/-- Position of the `label l` instruction. -/
def findLabel (code : Code) (l : Nat) : Option Nat :=
  code.findIdx? (fun i => match i with | .label m => m == l | _ => false)

/-- A stack frame: its y registers, the continuation (return pc) of the call that created
the frame's activation, and the active `try` handlers (innermost first, as label numbers). -/
structure Frame where
  ys : List (Option Val)
  handlers : List Nat
  deriving Repr

/-- An activation return point: the pc to continue at after `return`. -/
structure Cont where
  pc : Nat
  deriving Repr

/-- Observable events. -/
inductive Event where
  | yield : Event
  deriving Repr, DecidableEq

structure State where
  pc : Nat
  xs : Nat → Option Val
  /-- Frames of the current activation chain (innermost first). -/
  frames : List Frame
  /-- Return points (innermost first). -/
  conts : List Cont
  reds : Nat

/-- Result of one step. -/
inductive StepRes where
  | next : Option Event → State → StepRes
  | done : Outcome → StepRes
  /-- Undefined behaviour of malformed code (rejected by `beam::validate` / the lifter). -/
  | stuck : StepRes

def setX (xs : Nat → Option Val) (n : Nat) (v : Val) : Nat → Option Val :=
  fun k => if k = n then some v else xs k

def getY (fs : List Frame) (n : Nat) : Option Val :=
  match fs with
  | f :: _ => (f.ys[n]?).bind id
  | [] => none

def setY (fs : List Frame) (n : Nat) (v : Val) : Option (List Frame) :=
  match fs with
  | f :: rest => if n < f.ys.length then some ({ f with ys := f.ys.set n (some v) } :: rest)
                 else none
  | [] => none

def readReg (s : State) : Reg → Option Val
  | .x n => s.xs n
  | .y n => getY s.frames n

def readSrc (s : State) : Src → Option Val
  | .reg r => readReg s r
  | .int n => some (.int n)
  | .atom a => some (.atom a)
  | .nil => some .nil
  | .lit v => some v

def writeReg (s : State) (r : Reg) (v : Val) : Option State :=
  match r with
  | .x n => some { s with xs := setX s.xs n v }
  | .y n => (setY s.frames n v).map fun fs => { s with frames := fs }

def readSrcs (s : State) : List Src → Option (List Val)
  | [] => some []
  | a :: as => do
    let v ← readSrc s a
    let vs ← readSrcs s as
    pure (v :: vs)

/-- Class atom placed in `x0` when an exception is caught (`throw`/`error`/`exit`). -/
def classAtom : ExcClass → Nat
  | .throw => 22
  | .error => 3
  | .exit => 21

/-- Unwind to the innermost active handler: drop frames without handlers (and their return
points); `none` if no handler is active (the process dies with the exception). -/
def unwind : List Frame → List Cont → Option (Nat × List Frame × List Cont)
  | [], _ => none
  | f :: fs, cs =>
    match f.handlers with
    | h :: hs => some (h, { f with handlers := hs } :: fs, cs)
    | [] => unwind fs cs.tail

/-- Raise `cls`/`reason` from state `s`. -/
def raiseExc (code : Code) (s : State) (cls : ExcClass) (reason : Val) : StepRes :=
  match unwind s.frames s.conts with
  | none => .done (.exc cls reason)
  | some (h, fs, cs) =>
    match findLabel code h with
    | none => .stuck
    | some pc =>
      .next none { s with pc := pc, frames := fs, conts := cs,
                          xs := setX (setX (setX s.xs 0 (.atom (classAtom cls))) 1 reason) 2 .nil }

/-- Take one reduction at a call or backward jump: `(event, new budget)`. At `reds = 0` the
process yields and resumes with a fresh time slice (minus this reduction). -/
def takeRed (reds : Nat) : Option Event × Nat :=
  if reds = 0 then (some .yield, contextReds - 1) else (none, reds - 1)

/-- Jump to label `l` (`pc` = position of this instruction, for back-edge detection). -/
def jumpTo (code : Code) (s : State) (l : Nat) : StepRes :=
  match findLabel code l with
  | none => .stuck
  | some t =>
    if t ≤ s.pc then
      let (ev, r) := takeRed s.reds
      .next ev { s with pc := t, reds := r }
    else .next none { s with pc := t }

/-- Conditional test: continue on success, jump to `fail` otherwise (`fail = 0` is stuck:
tests always carry a fail label). -/
def test (code : Code) (s : State) (fail : Nat) (ok : Bool) : StepRes :=
  if ok then .next none { s with pc := s.pc + 1 } else jumpTo code s fail

/-- Guard BIF failure: jump to `fail`, or raise `error:badarith` when `fail = 0`. -/
def arithFail (code : Code) (s : State) (fail : Nat) : StepRes :=
  if fail = 0 then raiseExc code s .error (.atom atomBadarith) else jumpTo code s fail

def arith (code : Code) (s : State) (fail : Nat) (a b : Src) (d : Reg)
    (op : Int → Int → Int) : StepRes :=
  match readSrc s a, readSrc s b with
  | some (.int m), some (.int n) =>
    match writeReg s d (.int (op m n)) with
    | some s' => .next none { s' with pc := s.pc + 1 }
    | none => .stuck
  | some _, some _ => arithFail code s fail
  | _, _ => .stuck

def isTupleVal : Val → Bool
  | .tuple _ => true
  | _ => false

def intLt : Val → Val → Option Bool
  | .int m, .int n => some (decide (m < n))
  | _, _ => none

/-- One step of the reference interpreter. -/
def stepBeam (code : Code) (s : State) : StepRes :=
  match code[s.pc]? with
  | none => .stuck
  | some ins =>
    match ins with
    | .label _ => .next none { s with pc := s.pc + 1 }
    | .funcInfo _ _ _ => raiseExc code s .error (.atom atomFunctionClause)
    | .intCodeEnd => .stuck
    | .move src d =>
      match readSrc s src with
      | none => .stuck
      | some v =>
        match writeReg s d v with
        | some s' => .next none { s' with pc := s.pc + 1 }
        | none => .stuck
    | .call _ l =>
      match findLabel code l with
      | none => .stuck
      | some t =>
        let (ev, r) := takeRed s.reds
        .next ev { s with pc := t, conts := ⟨s.pc + 1⟩ :: s.conts, reds := r }
    | .callOnly _ l =>
      match findLabel code l with
      | none => .stuck
      | some t =>
        let (ev, r) := takeRed s.reds
        .next ev { s with pc := t, reds := r }
    | .callLast _ l _ =>
      match findLabel code l, s.frames with
      | some t, _ :: fs =>
        let (ev, r) := takeRed s.reds
        .next ev { s with pc := t, frames := fs, reds := r }
      | _, _ => .stuck
    | .ret =>
      match s.conts with
      | c :: cs => .next none { s with pc := c.pc, conts := cs }
      | [] =>
        match s.xs 0 with
        | some v => .done (.val v)
        | none => .stuck
    | .allocate need _ =>
      .next none { s with pc := s.pc + 1,
                          frames := ⟨List.replicate need none, []⟩ :: s.frames }
    | .deallocate _ =>
      match s.frames with
      | _ :: fs => .next none { s with pc := s.pc + 1, frames := fs }
      | [] => .stuck
    | .jump l => jumpTo code s l
    | .isEqExact f a b =>
      match readSrc s a, readSrc s b with
      | some u, some v => test code s f (valEqExact u v)
      | _, _ => .stuck
    | .isNeExact f a b =>
      match readSrc s a, readSrc s b with
      | some u, some v => test code s f (!valEqExact u v)
      | _, _ => .stuck
    | .isLt f a b =>
      match readSrc s a, readSrc s b with
      | some u, some v =>
        match intLt u v with
        | some r => test code s f r
        | none => .stuck
      | _, _ => .stuck
    | .isGe f a b =>
      match readSrc s a, readSrc s b with
      | some u, some v =>
        match intLt u v with
        | some r => test code s f (!r)
        | none => .stuck
      | _, _ => .stuck
    | .isInteger f a =>
      match readSrc s a with
      | some (.int _) => test code s f true
      | some _ => test code s f false
      | none => .stuck
    | .isAtom f a =>
      match readSrc s a with
      | some (.atom _) => test code s f true
      | some _ => test code s f false
      | none => .stuck
    | .isNil f a =>
      match readSrc s a with
      | some .nil => test code s f true
      | some _ => test code s f false
      | none => .stuck
    | .isTuple f a =>
      match readSrc s a with
      | some v => test code s f (isTupleVal v)
      | none => .stuck
    | .isNonemptyList f a =>
      match readSrc s a with
      | some (.cons _ _) => test code s f true
      | some _ => test code s f false
      | none => .stuck
    | .testArity f a n =>
      match readSrc s a with
      | some (.tuple es) => test code s f (es.length == n)
      | _ => .stuck
    | .selectVal a f cases =>
      match readSrc s a with
      | none => .stuck
      | some v =>
        match cases.find? (fun c => valEqExact c.1 v) with
        | some (_, l) => jumpTo code s l
        | none => jumpTo code s f
    | .getTupleElement a i d =>
      match readSrc s a with
      | some (.tuple es) =>
        match es[i]? with
        | some v =>
          match writeReg s d v with
          | some s' => .next none { s' with pc := s.pc + 1 }
          | none => .stuck
        | none => .stuck
      | _ => .stuck
    | .putTuple2 d elems =>
      match readSrcs s elems with
      | some vs =>
        match writeReg s d (.tuple vs) with
        | some s' => .next none { s' with pc := s.pc + 1 }
        | none => .stuck
      | none => .stuck
    | .getList a h t =>
      match readSrc s a with
      | some (.cons hv tv) =>
        match writeReg s h hv with
        | some s1 =>
          match writeReg s1 t tv with
          | some s2 => .next none { s2 with pc := s.pc + 1 }
          | none => .stuck
        | none => .stuck
      | _ => .stuck
    | .getHd a d =>
      match readSrc s a with
      | some (.cons hv _) =>
        match writeReg s d hv with
        | some s' => .next none { s' with pc := s.pc + 1 }
        | none => .stuck
      | _ => .stuck
    | .getTl a d =>
      match readSrc s a with
      | some (.cons _ tv) =>
        match writeReg s d tv with
        | some s' => .next none { s' with pc := s.pc + 1 }
        | none => .stuck
      | _ => .stuck
    | .putList h t d =>
      match readSrc s h, readSrc s t with
      | some hv, some tv =>
        match writeReg s d (.cons hv tv) with
        | some s' => .next none { s' with pc := s.pc + 1 }
        | none => .stuck
      | _, _ => .stuck
    | .add f a b d => arith code s f a b d (· + ·)
    | .sub f a b d => arith code s f a b d (· - ·)
    | .mul f a b d => arith code s f a b d (· * ·)
    | .badmatch a =>
      match readSrc s a with
      | some v => raiseExc code s .error (.tuple [.atom atomBadmatch, v])
      | none => .stuck
    | .caseEnd a =>
      match readSrc s a with
      | some v => raiseExc code s .error (.tuple [.atom atomCaseClause, v])
      | none => .stuck
    | .raise cls a =>
      match readSrc s a with
      | some v => raiseExc code s cls v
      | none => .stuck
    | .tryEnter _ l =>
      match s.frames with
      | f :: fs => .next none { s with pc := s.pc + 1,
                                       frames := { f with handlers := l :: f.handlers } :: fs }
      | [] => .stuck
    | .tryEnd _ =>
      match s.frames with
      | f :: fs =>
        match f.handlers with
        | _ :: hs => .next none { s with pc := s.pc + 1, frames := { f with handlers := hs } :: fs }
        | [] => .stuck
      | [] => .stuck
    | .tryCase _ => .next none { s with pc := s.pc + 1 }

/-! ## Determinism -/

/-- Small-step relation (`stepBeam` viewed as a relation). -/
def StepBeam (code : Code) (s : State) (ev : Option Event) (s' : State) : Prop :=
  stepBeam code s = .next ev s'

theorem StepBeam.deterministic {code : Code} {s s1 s2 : State} {e1 e2 : Option Event}
    (h1 : StepBeam code s e1 s1) (h2 : StepBeam code s e2 s2) : e1 = e2 ∧ s1 = s2 := by
  unfold StepBeam at h1 h2
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl⟩

/-- Bounded-step execution: at most `fuel` steps; returns the trace (events in order), and
either the final outcome or the state reached when the fuel ran out (`none` = stuck). -/
def runBeam (code : Code) : Nat → State → List Event × Option (Outcome ⊕ State)
  | 0, s => ([], some (.inr s))
  | fuel + 1, s =>
    match stepBeam code s with
    | .stuck => ([], none)
    | .done o => ([], some (.inl o))
    | .next ev s' =>
      let (tr, r) := runBeam code fuel s'
      (ev.toList ++ tr, r)

theorem runBeam_deterministic (code : Code) (fuel : Nat) (s : State)
    (r1 r2 : List Event × Option (Outcome ⊕ State))
    (h1 : runBeam code fuel s = r1) (h2 : runBeam code fuel s = r2) : r1 = r2 :=
  h1.symm.trans h2

/-! ## Reduction counting and bounded preemption -/

/-- Reduction points: calls and backward jumps (to a label at or before the current pc). -/
def isRedPoint (code : Code) (s : State) : Bool :=
  match code[s.pc]? with
  | some (.call _ _) | some (.callOnly _ _) | some (.callLast _ _ _) => true
  | some (.jump l) => match findLabel code l with
    | some t => decide (t ≤ s.pc)
    | none => false
  | some (.selectVal a f cases) =>
    match readSrc s a with
    | some v =>
      let l := match cases.find? (fun c => valEqExact c.1 v) with
        | some (_, l) => l
        | none => f
      match findLabel code l with
      | some t => decide (t ≤ s.pc)
      | none => false
    | none => false
  | _ => false

theorem takeRed_spec (r : Nat) :
    (takeRed r = (some .yield, contextReds - 1) ∧ r = 0) ∨
    (takeRed r = (none, r - 1) ∧ r ≠ 0) := by
  unfold takeRed
  by_cases h : r = 0
  · left; simp [h]
  · right; simp [h]

/-- Outside a yield, a step never increases the reduction budget. -/
theorem stepBeam_reds_le_aux_jump (code : Code) (s s' : State) (l : Nat)
    (ev : Option Event) (h : jumpTo code s l = .next ev s') :
    ev = some .yield ∨ s'.reds ≤ s.reds := by
  unfold jumpTo at h
  split at h
  · cases h
  · split at h
    · rcases takeRed_spec s.reds with ⟨ht, _⟩ | ⟨ht, _⟩
      · rw [ht] at h; cases h; left; rfl
      · rw [ht] at h; cases h; right; dsimp only; omega
    · cases h; right; exact Nat.le_refl _

theorem raiseExc_reds (code : Code) (s s' : State) (c : ExcClass) (v : Val)
    (ev : Option Event) (h : raiseExc code s c v = .next ev s') :
    ev = none ∧ s'.reds = s.reds := by
  unfold raiseExc at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩

theorem writeReg_reds (s s' : State) (r : Reg) (v : Val) (h : writeReg s r v = some s') :
    s'.reds = s.reds := by
  cases r with
  | x n => simp [writeReg] at h; subst h; rfl
  | y n =>
    simp only [writeReg, Option.map_eq_some_iff] at h
    obtain ⟨fs, _, hfs⟩ := h
    subst hfs; rfl

theorem test_reds (code : Code) (s s' : State) (f : Nat) (b : Bool) (ev : Option Event)
    (h : test code s f b = .next ev s') : ev = some .yield ∨ s'.reds ≤ s.reds := by
  unfold test at h
  split at h
  · cases h; right; exact Nat.le_refl _
  · exact stepBeam_reds_le_aux_jump code s s' f ev h

theorem arith_reds (code : Code) (s s' : State) (f : Nat) (a b : Src) (d : Reg)
    (op : Int → Int → Int) (ev : Option Event) (h : arith code s f a b d op = .next ev s') :
    ev = some .yield ∨ s'.reds ≤ s.reds := by
  unfold arith at h
  split at h
  · split at h
    · rename_i s1 hw
      cases h; right; simp [writeReg_reds s s1 _ _ hw]
    · cases h
  · unfold arithFail at h
    split at h
    · right; rw [(raiseExc_reds code s s' _ _ ev h).2]; exact Nat.le_refl _
    · exact stepBeam_reds_le_aux_jump code s s' f ev h
  · cases h

/-- **Reductions never increase** except across a yield (where the scheduler refills them). -/
theorem stepBeam_reds_le (code : Code) (s s' : State) (ev : Option Event)
    (h : stepBeam code s = .next ev s') : ev = some .yield ∨ s'.reds ≤ s.reds := by
  unfold stepBeam at h
  split at h
  · cases h
  · rename_i ins _
    cases ins with
    | label _ => cases h; right; exact Nat.le_refl _
    | funcInfo _ _ _ => right; rw [(raiseExc_reds code s s' _ _ ev h).2]; exact Nat.le_refl _
    | intCodeEnd => cases h
    | move src d =>
      simp only at h
      split at h
      · cases h
      · split at h
        · rename_i s1 hw; cases h; right; simp [writeReg_reds s s1 _ _ hw]
        · cases h
    | call _ l =>
      simp only at h
      split at h
      · cases h
      · rcases takeRed_spec s.reds with ⟨ht, _⟩ | ⟨ht, _⟩
        · rw [ht] at h; cases h; left; rfl
        · rw [ht] at h; cases h; right; dsimp only; omega
    | callOnly _ l =>
      simp only at h
      split at h
      · cases h
      · rcases takeRed_spec s.reds with ⟨ht, _⟩ | ⟨ht, _⟩
        · rw [ht] at h; cases h; left; rfl
        · rw [ht] at h; cases h; right; dsimp only; omega
    | callLast _ l _ =>
      simp only at h
      split at h
      · rcases takeRed_spec s.reds with ⟨ht, _⟩ | ⟨ht, _⟩
        · rw [ht] at h; cases h; left; rfl
        · rw [ht] at h; cases h; right; dsimp only; omega
      · cases h
    | ret =>
      simp only at h
      split at h
      · cases h; right; exact Nat.le_refl _
      · split at h <;> cases h
    | allocate _ _ => cases h; right; exact Nat.le_refl _
    | deallocate _ =>
      simp only at h
      split at h
      · cases h; right; exact Nat.le_refl _
      · cases h
    | jump l => exact stepBeam_reds_le_aux_jump code s s' l ev h
    | isEqExact f a b =>
      simp only at h; split at h
      · exact test_reds code s s' f _ ev h
      · cases h
    | isNeExact f a b =>
      simp only at h; split at h
      · exact test_reds code s s' f _ ev h
      · cases h
    | isLt f a b =>
      simp only at h; split at h
      · split at h
        · exact test_reds code s s' f _ ev h
        · cases h
      · cases h
    | isGe f a b =>
      simp only at h; split at h
      · split at h
        · exact test_reds code s s' f _ ev h
        · cases h
      · cases h
    | isInteger f a =>
      simp only at h; split at h
      · exact test_reds code s s' f _ ev h
      · exact test_reds code s s' f _ ev h
      · cases h
    | isAtom f a =>
      simp only at h; split at h
      · exact test_reds code s s' f _ ev h
      · exact test_reds code s s' f _ ev h
      · cases h
    | isNil f a =>
      simp only at h; split at h
      · exact test_reds code s s' f _ ev h
      · exact test_reds code s s' f _ ev h
      · cases h
    | isTuple f a =>
      simp only at h; split at h
      · exact test_reds code s s' f _ ev h
      · cases h
    | isNonemptyList f a =>
      simp only at h; split at h
      · exact test_reds code s s' f _ ev h
      · exact test_reds code s s' f _ ev h
      · cases h
    | testArity f a n =>
      simp only at h; split at h
      · exact test_reds code s s' f _ ev h
      · cases h
    | selectVal a f cases =>
      simp only at h; split at h
      · cases h
      · split at h
        · exact stepBeam_reds_le_aux_jump code s s' _ ev h
        · exact stepBeam_reds_le_aux_jump code s s' f ev h
    | getTupleElement a i d =>
      simp only at h; split at h
      · split at h
        · split at h
          · rename_i s1 hw; cases h; right; simp [writeReg_reds s s1 _ _ hw]
          · cases h
        · cases h
      · cases h
    | putTuple2 d elems =>
      simp only at h; split at h
      · split at h
        · rename_i s1 hw; cases h; right; simp [writeReg_reds s s1 _ _ hw]
        · cases h
      · cases h
    | getList a hd tl =>
      simp only at h; split at h
      · split at h
        · rename_i s1 hw1
          split at h
          · rename_i s2 hw2
            cases h; right; simp [writeReg_reds s1 s2 _ _ hw2, writeReg_reds s s1 _ _ hw1]
          · cases h
        · cases h
      · cases h
    | getHd a d =>
      simp only at h; split at h
      · split at h
        · rename_i s1 hw; cases h; right; simp [writeReg_reds s s1 _ _ hw]
        · cases h
      · cases h
    | getTl a d =>
      simp only at h; split at h
      · split at h
        · rename_i s1 hw; cases h; right; simp [writeReg_reds s s1 _ _ hw]
        · cases h
      · cases h
    | putList hd tl d =>
      simp only at h; split at h
      · split at h
        · rename_i s1 hw; cases h; right; simp [writeReg_reds s s1 _ _ hw]
        · cases h
      · cases h
    | add f a b d => exact arith_reds code s s' f a b d _ ev h
    | sub f a b d => exact arith_reds code s s' f a b d _ ev h
    | mul f a b d => exact arith_reds code s s' f a b d _ ev h
    | badmatch a =>
      simp only at h; split at h
      · right; rw [(raiseExc_reds code s s' _ _ ev h).2]; exact Nat.le_refl _
      · cases h
    | caseEnd a =>
      simp only at h; split at h
      · right; rw [(raiseExc_reds code s s' _ _ ev h).2]; exact Nat.le_refl _
      · cases h
    | raise c a =>
      simp only at h; split at h
      · right; rw [(raiseExc_reds code s s' _ _ ev h).2]; exact Nat.le_refl _
      · cases h
    | tryEnter _ l =>
      simp only at h; split at h
      · cases h; right; exact Nat.le_refl _
      · cases h
    | tryEnd _ =>
      simp only at h; split at h
      · split at h
        · cases h; right; exact Nat.le_refl _
        · cases h
      · cases h
    | tryCase _ => cases h; right; exact Nat.le_refl _

theorem jumpTo_redPoint (code : Code) (s s' : State) (l t : Nat) (ev : Option Event)
    (ht : findLabel code l = some t) (hle : t ≤ s.pc) (h : jumpTo code s l = .next ev s') :
    ev = some .yield ∨ s'.reds + 1 = s.reds := by
  unfold jumpTo at h
  rw [ht] at h
  simp only [hle, ↓reduceIte] at h
  rcases takeRed_spec s.reds with ⟨htr, _⟩ | ⟨htr, hne⟩
  · rw [htr] at h; cases h; left; rfl
  · rw [htr] at h; cases h; right; dsimp only; omega

/-- Every reduction point either **consumes one reduction** or **yields**. -/
theorem stepBeam_redPoint (code : Code) (s s' : State) (ev : Option Event)
    (h : stepBeam code s = .next ev s') (hr : isRedPoint code s = true) :
    ev = some .yield ∨ s'.reds + 1 = s.reds := by
  unfold isRedPoint at hr
  unfold stepBeam at h
  cases hc : code[s.pc]? with
  | none => rw [hc] at hr; cases hr
  | some ins =>
    rw [hc] at hr h
    cases ins
    case call a l =>
      simp only at h
      cases hf : findLabel code l with
      | none => rw [hf] at h; cases h
      | some t =>
        rw [hf] at h
        rcases takeRed_spec s.reds with ⟨htr, _⟩ | ⟨htr, hne⟩
        · rw [htr] at h; cases h; left; rfl
        · rw [htr] at h; cases h; right; dsimp only; omega
    case callOnly a l =>
      simp only at h
      cases hf : findLabel code l with
      | none => rw [hf] at h; cases h
      | some t =>
        rw [hf] at h
        rcases takeRed_spec s.reds with ⟨htr, _⟩ | ⟨htr, hne⟩
        · rw [htr] at h; cases h; left; rfl
        · rw [htr] at h; cases h; right; dsimp only; omega
    case callLast a l d =>
      simp only at h
      cases hf : findLabel code l with
      | none => rw [hf] at h; cases h
      | some t =>
        rw [hf] at h
        cases hfs : s.frames with
        | nil => rw [hfs] at h; cases h
        | cons f0 fs =>
          rw [hfs] at h
          rcases takeRed_spec s.reds with ⟨htr, _⟩ | ⟨htr, hne⟩
          · rw [htr] at h; cases h; left; rfl
          · rw [htr] at h; cases h; right; dsimp only; omega
    case jump l =>
      simp only at h hr
      cases hf : findLabel code l with
      | none => rw [hf] at hr; cases hr
      | some t =>
        rw [hf] at hr
        exact jumpTo_redPoint code s s' l t ev hf (by simpa using hr) h
    case selectVal a f cs =>
      simp only at h hr
      cases hv : readSrc s a with
      | none => rw [hv] at hr; cases hr
      | some v =>
        rw [hv] at hr h
        simp only at hr h
        cases hfind : cs.find? (fun c => valEqExact c.1 v) with
        | none =>
          rw [hfind] at hr h
          simp only at hr h
          cases hf : findLabel code f with
          | none => rw [hf] at hr; cases hr
          | some t =>
            rw [hf] at hr
            exact jumpTo_redPoint code s s' f t ev hf (by simpa using hr) h
        | some p =>
          obtain ⟨k, l⟩ := p
          rw [hfind] at hr h
          simp only at hr h
          cases hf : findLabel code l with
          | none => rw [hf] at hr; cases hr
          | some t =>
            rw [hf] at hr
            exact jumpTo_redPoint code s s' l t ev hf (by simpa using hr) h
    all_goals simp at hr

/-- Number of reduction points executed by a run of `fuel` steps from `s`. -/
def redPoints (code : Code) : Nat → State → Nat
  | 0, _ => 0
  | fuel + 1, s =>
    match stepBeam code s with
    | .next _ s' => (if isRedPoint code s then 1 else 0) + redPoints code fuel s'
    | _ => 0

/-- **Bounded preemption (BEAM level).** In any run whose trace contains no `yield`, the
number of reduction points executed (calls and backward jumps — every loop of BEAM code goes
through one) is at most the initial reduction budget. Hence a process that loops forever
yields at least once every `contextReds` reduction points. -/
theorem runBeam_bounded_preemption (code : Code) :
    ∀ (fuel : Nat) (s : State), (runBeam code fuel s).1 = [] →
      redPoints code fuel s ≤ s.reds
  | 0, s, _ => by simp [redPoints]
  | fuel + 1, s, htr => by
    unfold runBeam at htr
    unfold redPoints
    split
    · rename_i ev s' hs
      rw [hs] at htr
      simp only at htr
      have hev : ev = none := by
        cases ev with
        | none => rfl
        | some e => simp at htr
      have htr' : (runBeam code fuel s').1 = [] := by
        subst hev; simpa using htr
      have ih := runBeam_bounded_preemption code fuel s' htr'
      subst hev
      split
      · rename_i hr
        rcases stepBeam_redPoint code s s' none hs hr with h | h
        · cases h
        · omega
      · rcases stepBeam_reds_le code s s' none hs with h | h
        · cases h
        · omega
    · exact Nat.zero_le _

end BeamcProofs.Spec.Beam

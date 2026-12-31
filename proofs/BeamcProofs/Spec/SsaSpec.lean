/-
  Reference semantics of `CoreSSA` (`beamc_core::ssa`): a small-step **specification
  interpreter** over SSA blocks with block parameters (Lean only).

  * Instructions mirror `ssa::SsaInstr` (constants, box/unbox, `Add`/`Sub`/`Mul` with an
    optional overflow edge, `CmpEq`/`CmpLt`, tuples, conses, `CallDirect` with an optional
    exception edge, `RedsCheck`, `HeapCheck`, `Prim`), terminators mirror `ssa::SsaTerm`
    (`Return`, `Jump`, `Branch`, `Switch`, `TailCallDirect`, `Raise`).
  * Values live in an SSA environment `ValId → Option Val`; integers in `I64`-typed values
    are mathematical integers constrained to the fixnum range by `BoxI64`.
  * `RedsCheck cost` is the only place reductions are consumed (the lifter puts one on every
    function entry and loop header): `reds < cost` yields and refills the budget.
  * `Prim` operations are given by an abstract total semantics `primSem` (the runtime BIF
    library), so the spec is parametric in it.

  Also the **value-fact lattice** (`witness::ValFact`, `opt::facts::{leq, join}`) with its
  semantic denotation `satFact`, and the proofs that the lattice operations are sound.
-/
import BeamcProofs.Spec.Value

namespace BeamcProofs.Spec.Ssa

open BeamcProofs.Spec

abbrev ValId := Nat
abbrev BlockId := Nat
abbrev FuncId := Nat

/-! ## Value facts (`witness::ValFact`) and their soundness -/

/-- `witness::ValFact` (integer bounds as mathematical integers). -/
inductive Fact where
  | any
  | smallInt (lo hi : Int)
  | atom (id : Nat)
  | boolean
  | nil
  | tuple (arity : Nat)
  | float
  deriving Repr, DecidableEq

/-- Semantic denotation of a fact: the set of values it describes. -/
def satFact : Fact → Val → Prop
  | .any, _ => True
  | .smallInt lo hi, v => ∃ n, v = .int n ∧ lo ≤ n ∧ n ≤ hi
  | .atom id, v => v = .atom id
  | .boolean, v => v = .atom atomTrue ∨ v = .atom atomFalse
  | .nil, v => v = .nil
  | .tuple k, v => ∃ es, v = .tuple es ∧ es.length = k
  | .float, v => ∃ b, v = .floatBits b

def isBoolAtom (id : Nat) : Bool := id == atomTrue || id == atomFalse

/-- `opt::facts::leq` (the lattice order, `Any` on top). -/
def leq : Fact → Fact → Bool
  | _, .any => true
  | .smallInt l1 h1, .smallInt l2 h2 => decide (l2 ≤ l1) && decide (h1 ≤ h2)
  | .atom x, .atom y => x == y
  | .atom id, .boolean => isBoolAtom id
  | .boolean, .boolean => true
  | .nil, .nil => true
  | .float, .float => true
  | .tuple x, .tuple y => x == y
  | _, _ => false

/-- `opt::facts::join` (least upper bound). -/
def join (a b : Fact) : Fact :=
  if leq a b then b
  else if leq b a then a
  else
    match a, b with
    | .smallInt l1 h1, .smallInt l2 h2 => .smallInt (min l1 l2) (max h1 h2)
    | .atom x, .atom y => if isBoolAtom x && isBoolAtom y then .boolean else .any
    | _, _ => .any

theorem leq_refl (a : Fact) : leq a a = true := by
  cases a <;> simp [leq]

theorem leq_any (a : Fact) : leq a .any = true := by
  cases a <;> rfl

theorem satFact_any (v : Val) : satFact .any v := trivial

theorem leq_trans (a b c : Fact) (h1 : leq a b = true) (h2 : leq b c = true) :
    leq a c = true := by
  cases c with
  | any => exact leq_any a
  | smallInt l3 h3 =>
    cases b <;> cases a <;> simp_all [leq] <;> omega
  | atom z =>
    cases b <;> cases a <;> simp_all [leq]
  | boolean =>
    cases b <;> cases a <;> simp_all [leq]
  | nil => cases b <;> cases a <;> simp_all [leq]
  | tuple k => cases b <;> cases a <;> simp_all [leq]
  | float => cases b <;> cases a <;> simp_all [leq]

/-- **Order soundness**: `a ⊑ b` implies every value satisfying `a` satisfies `b`. -/
theorem leq_sound (a b : Fact) (v : Val) (h : leq a b = true) (hv : satFact a v) :
    satFact b v := by
  cases b with
  | any => trivial
  | smallInt l2 h2 =>
    cases a <;> simp [leq] at h
    obtain ⟨n, rfl, h1, h3⟩ := hv
    exact ⟨n, rfl, by omega, by omega⟩
  | atom y =>
    cases a <;> simp [leq] at h
    subst h; exact hv
  | boolean =>
    cases a <;> simp [leq] at h
    · -- atom id with id ∈ {true, false}
      rename_i id
      simp [satFact] at hv
      subst hv
      simp [isBoolAtom] at h
      rcases h with h | h <;> simp [satFact, h]
    · exact hv
  | nil => cases a <;> simp [leq] at h; exact hv
  | tuple k =>
    cases a <;> simp [leq] at h
    subst h; exact hv
  | float => cases a <;> simp [leq] at h; exact hv

/-- **Join soundness (left)**. -/
theorem join_sound_left (a b : Fact) (v : Val) (hv : satFact a v) : satFact (join a b) v := by
  unfold join
  by_cases hab : leq a b = true
  · simp only [hab, ↓reduceIte]; exact leq_sound a b v hab hv
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    by_cases hba : leq b a = true
    · simp only [hba, ↓reduceIte]; exact hv
    · simp only [hba, Bool.false_eq_true, ↓reduceIte]
      cases a <;> cases b <;> simp only [satFact] <;> try trivial
      · -- smallInt / smallInt
        obtain ⟨n, rfl, h1, h2⟩ := hv
        exact ⟨n, rfl, Int.le_trans (Int.min_le_left _ _) h1, Int.le_trans h2 (Int.le_max_left _ _)⟩
      · -- atom / atom
        rename_i x y
        by_cases hb : (isBoolAtom x && isBoolAtom y) = true
        · simp only [hb, ↓reduceIte]
          simp only [satFact] at hv
          simp only [Bool.and_eq_true, isBoolAtom, Bool.or_eq_true, beq_iff_eq] at hb
          rcases hb.1 with h | h
          · left; rw [hv, h]
          · right; rw [hv, h]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]

theorem join_comm_sound (a b : Fact) (v : Val) (hv : satFact b v) :
    satFact (join b a) v := join_sound_left b a v hv

/-- **Join soundness (right)**. -/
theorem join_sound_right (a b : Fact) (v : Val) (hv : satFact b v) : satFact (join a b) v := by
  unfold join
  by_cases hab : leq a b = true
  · simp only [hab, ↓reduceIte]; exact hv
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    by_cases hba : leq b a = true
    · simp only [hba, ↓reduceIte]; exact leq_sound b a v hba hv
    · simp only [hba, Bool.false_eq_true, ↓reduceIte]
      cases a <;> cases b <;> simp only [satFact] <;> try trivial
      · obtain ⟨n, rfl, h1, h2⟩ := hv
        exact ⟨n, rfl, Int.le_trans (Int.min_le_right _ _) h1, Int.le_trans h2 (Int.le_max_right _ _)⟩
      · -- atom / atom
        rename_i x y
        by_cases hb : (isBoolAtom x && isBoolAtom y) = true
        · simp only [hb, ↓reduceIte]
          simp only [satFact] at hv
          simp only [Bool.and_eq_true, isBoolAtom, Bool.or_eq_true, beq_iff_eq] at hb
          rcases hb.2 with h | h
          · left; rw [hv, h]
          · right; rw [hv, h]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]

/-- `join` is an upper bound in the lattice order. -/
theorem join_upper_left (a b : Fact) (v : Val) (hv : satFact a v) :
    satFact (join a b) v ∧ satFact (join b a) v :=
  ⟨join_sound_left a b v hv, join_sound_right b a v hv⟩

/-! ## CoreSSA syntax -/

/-- `ssa::SwitchKey`. -/
inductive SwitchKey where
  | small : Int → SwitchKey
  | atom : Nat → SwitchKey
  deriving Repr, DecidableEq

def SwitchKey.toVal : SwitchKey → Val
  | .small n => .int n
  | .atom a => .atom a

inductive Instr where
  | constSmall (dst : ValId) (n : Int)
  | constAtom (dst : ValId) (id : Nat)
  | constNil (dst : ValId)
  | constFloatBits (dst : ValId) (bits : UInt64)
  | boxI64 (dst src : ValId)
  | unboxI64 (dst src : ValId) (fail : BlockId)
  | add (dst lhs rhs : ValId) (overflow : Option BlockId)
  | sub (dst lhs rhs : ValId) (overflow : Option BlockId)
  | mul (dst lhs rhs : ValId) (overflow : Option BlockId)
  | cmpEq (dst lhs rhs : ValId)
  | cmpLt (dst lhs rhs : ValId)
  | makeTuple (dst : ValId) (elems : List ValId)
  /-- 0-based element index. -/
  | tupleGet (dst tuple : ValId) (idx : Nat)
  | makeCons (dst head tail : ValId)
  | consHead (dst list : ValId)
  | consTail (dst list : ValId)
  | callDirect (dsts : List ValId) (callee : FuncId) (args : List ValId) (exc : Option BlockId)
  | redsCheck (cost : Nat)
  | heapCheck (words : Nat)
  /-- `Prim { dsts, op, args, fail }` with an abstract operation number. -/
  | prim (dsts : List ValId) (op : Nat) (args : List ValId) (fail : Option BlockId)
  deriving Repr

inductive Term where
  | ret (vals : List ValId)
  | jump (target : BlockId) (args : List ValId)
  | branch (cond : ValId) (thenBb : BlockId) (thenArgs : List ValId)
      (elseBb : BlockId) (elseArgs : List ValId)
  | switch (v : ValId) (cases : List (SwitchKey × BlockId × List ValId))
      (default : BlockId) (defaultArgs : List ValId)
  | tailCallDirect (callee : FuncId) (args : List ValId)
  | raise (cls : ExcClass) (reason : ValId)
  | unreachable
  deriving Repr

structure Block where
  params : List ValId
  instrs : List Instr
  term : Term
  deriving Repr

structure Func where
  /-- Parameters of the entry block (block 0) are the function parameters. -/
  blocks : Array Block
  deriving Repr

/-- Abstract semantics of `Prim` operations: `some (ok results)` / `some (error reason)` /
`none` (guard failure, goes to the fail edge). -/
abbrev PrimSem := Nat → List Val → Option (Except Val (List Val))

structure Program where
  funcs : Array Func
  primSem : PrimSem

/-! ## Machine state -/

abbrev Env := ValId → Option Val

/-- A suspended caller: where to continue, which values receive the results, and the
exception edge of the call. -/
structure Frame where
  func : FuncId
  block : BlockId
  ip : Nat
  env : Env
  dsts : List ValId
  exc : Option BlockId

structure State where
  func : FuncId
  block : BlockId
  /-- Index of the next instruction in the block (`instrs.length` = the terminator). -/
  ip : Nat
  env : Env
  stack : List Frame
  reds : Nat

inductive Event where
  | yield : Event
  deriving Repr, DecidableEq

inductive StepRes where
  | next : Option Event → State → StepRes
  | done : Outcome → StepRes
  | stuck : StepRes

def setV (env : Env) (d : ValId) (v : Val) : Env := fun k => if k = d then some v else env k

def setVs (env : Env) : List ValId → List Val → Option Env
  | [], [] => some env
  | d :: ds, v :: vs => setVs (setV env d v) ds vs
  | _, _ => none

def getVs (env : Env) : List ValId → Option (List Val)
  | [] => some []
  | a :: as => do
    let v ← env a
    let vs ← getVs env as
    pure (v :: vs)

def blockOf (p : Program) (f : FuncId) (b : BlockId) : Option Block := do
  let fn ← p.funcs[f]?
  fn.blocks[b]?

/-- Enter block `b` of the current function, binding its parameters to `args`. -/
def enterBlock (p : Program) (s : State) (b : BlockId) (args : List Val) : StepRes :=
  match blockOf p s.func b with
  | none => .stuck
  | some blk =>
    match setVs s.env blk.params args with
    | none => .stuck
    | some env => .next none { s with block := b, ip := 0, env := env }

def gotoEdge (p : Program) (s : State) (b : BlockId) (args : List ValId) : StepRes :=
  match getVs s.env args with
  | none => .stuck
  | some vs => enterBlock p s b vs

/-- Exception propagation out of the current activation: resume at the exception edge of
the innermost caller frame that has one (binding `[class atom, reason]`), skipping frames
without; with no such frame the process ends with the exception. -/
def propagate (p : Program) (s : State) (cls : ExcClass) (reason : Val) : StepRes :=
  let rec go : List Frame → StepRes
    | [] => .done (.exc cls reason)
    | fr :: rest =>
      match fr.exc with
      | none => go rest
      | some eb =>
        enterBlock p { s with func := fr.func, block := fr.block, ip := fr.ip, env := fr.env,
                              stack := rest } eb [.atom cls.code, reason]
  go s.stack

def fixnum? (n : Int) : Bool := decide (fixMin ≤ n) && decide (n ≤ fixMax)

/-- Checked fixnum arithmetic: in range → result; out of range → the overflow edge, or
`error:badarith` without one. -/
def arith (p : Program) (s : State) (dst lhs rhs : ValId) (ov : Option BlockId)
    (op : Int → Int → Int) : StepRes :=
  match s.env lhs, s.env rhs with
  | some (.int a), some (.int b) =>
    let r := op a b
    if fixnum? r then .next none { s with env := setV s.env dst (.int r), ip := s.ip + 1 }
    else match ov with
      | some ob => enterBlock p s ob []
      | none => propagate p s .error (.atom atomBadarith)
  | some _, some _ =>
    match ov with
    | some ob => enterBlock p s ob []
    | none => propagate p s .error (.atom atomBadarith)
  | _, _ => .stuck

def setDst (s : State) (dst : ValId) (v : Val) : StepRes :=
  .next none { s with env := setV s.env dst v, ip := s.ip + 1 }

def stepInstr (p : Program) (s : State) : Instr → StepRes
  | .constSmall d n => setDst s d (.int n)
  | .constAtom d a => setDst s d (.atom a)
  | .constNil d => setDst s d .nil
  | .constFloatBits d b => setDst s d (.floatBits b)
  | .boxI64 d x =>
    match s.env x with
    | some (.int n) => if fixnum? n then setDst s d (.int n) else .stuck
    | _ => .stuck
  | .unboxI64 d x fb =>
    match s.env x with
    | some (.int n) => setDst s d (.int n)
    | some _ => enterBlock p s fb []
    | none => .stuck
  | .add d a b ov => arith p s d a b ov (· + ·)
  | .sub d a b ov => arith p s d a b ov (· - ·)
  | .mul d a b ov => arith p s d a b ov (· * ·)
  | .cmpEq d a b =>
    match s.env a, s.env b with
    | some u, some v => setDst s d (Val.ofBool (valEqExact u v))
    | _, _ => .stuck
  | .cmpLt d a b =>
    match s.env a, s.env b with
    | some (.int m), some (.int n) => setDst s d (Val.ofBool (decide (m < n)))
    | _, _ => .stuck
  | .makeTuple d es =>
    match getVs s.env es with
    | some vs => setDst s d (.tuple vs)
    | none => .stuck
  | .tupleGet d t i =>
    match s.env t with
    | some (.tuple es) => match es[i]? with
      | some v => setDst s d v
      | none => .stuck
    | _ => .stuck
  | .makeCons d h t =>
    match s.env h, s.env t with
    | some hv, some tv => setDst s d (.cons hv tv)
    | _, _ => .stuck
  | .consHead d l =>
    match s.env l with
    | some (.cons hv _) => setDst s d hv
    | _ => .stuck
  | .consTail d l =>
    match s.env l with
    | some (.cons _ tv) => setDst s d tv
    | _ => .stuck
  | .callDirect dsts callee args exc =>
    match getVs s.env args, blockOf p callee 0 with
    | some vs, some entry =>
      match setVs (fun _ => none) entry.params vs with
      | some env =>
        .next none { func := callee, block := 0, ip := 0, env := env, reds := s.reds,
                     stack := ⟨s.func, s.block, s.ip + 1, s.env, dsts, exc⟩ :: s.stack }
      | none => .stuck
    | _, _ => .stuck
  | .redsCheck cost =>
    if s.reds < cost then .next (some .yield) { s with reds := contextRedsSsa - cost, ip := s.ip + 1 }
    else .next none { s with reds := s.reds - cost, ip := s.ip + 1 }
  | .heapCheck _ => .next none { s with ip := s.ip + 1 }
  | .prim dsts op args fail =>
    match getVs s.env args with
    | none => .stuck
    | some vs =>
      match p.primSem op vs with
      | some (.ok rs) =>
        match setVs s.env dsts rs with
        | some env => .next none { s with env := env, ip := s.ip + 1 }
        | none => .stuck
      | some (.error reason) =>
        match fail with
        | some fb => enterBlock p s fb []
        | none => propagate p s .error reason
      | none =>
        match fail with
        | some fb => enterBlock p s fb []
        | none => propagate p s .error (.atom atomBadarg)
where
  /-- `abi::CONTEXT_REDS`. -/
  contextRedsSsa : Nat := 4000

def stepTerm (p : Program) (s : State) : Term → StepRes
  | .ret vals =>
    match getVs s.env vals with
    | none => .stuck
    | some vs =>
      match s.stack with
      | [] => match vs with
        | [v] => .done (.val v)
        | _ => .stuck
      | fr :: rest =>
        match setVs fr.env fr.dsts vs with
        | some env => .next none { func := fr.func, block := fr.block, ip := fr.ip, env := env,
                                   stack := rest, reds := s.reds }
        | none => .stuck
  | .jump t args => gotoEdge p s t args
  | .branch c tb ta eb ea =>
    match s.env c with
    | some (.atom a) =>
      if a = atomTrue then gotoEdge p s tb ta
      else if a = atomFalse then gotoEdge p s eb ea
      else .stuck
    | _ => .stuck
  | .switch v cases dflt dargs =>
    match s.env v with
    | none => .stuck
    | some x =>
      match cases.find? (fun c => valEqExact c.1.toVal x) with
      | some (_, b, args) => gotoEdge p s b args
      | none => gotoEdge p s dflt dargs
  | .tailCallDirect callee args =>
    match getVs s.env args, blockOf p callee 0 with
    | some vs, some entry =>
      match setVs (fun _ => none) entry.params vs with
      | some env => .next none { s with func := callee, block := 0, ip := 0, env := env }
      | none => .stuck
    | _, _ => .stuck
  | .raise cls r =>
    match s.env r with
    | some v => propagate p s cls v
    | none => .stuck
  | .unreachable => .stuck

/-- One step of the CoreSSA reference interpreter. -/
def stepSsa (p : Program) (s : State) : StepRes :=
  match blockOf p s.func s.block with
  | none => .stuck
  | some blk =>
    match blk.instrs[s.ip]? with
    | some ins => stepInstr p s ins
    | none => if s.ip = blk.instrs.length then stepTerm p s blk.term else .stuck

/-! ## Determinism and reduction accounting -/

def StepSsa (p : Program) (s : State) (ev : Option Event) (s' : State) : Prop :=
  stepSsa p s = .next ev s'

theorem StepSsa.deterministic {p : Program} {s s1 s2 : State} {e1 e2 : Option Event}
    (h1 : StepSsa p s e1 s1) (h2 : StepSsa p s e2 s2) : e1 = e2 ∧ s1 = s2 := by
  unfold StepSsa at h1 h2
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl⟩

def runSsa (p : Program) : Nat → State → List Event × Option (Outcome ⊕ State)
  | 0, s => ([], some (.inr s))
  | fuel + 1, s =>
    match stepSsa p s with
    | .stuck => ([], none)
    | .done o => ([], some (.inl o))
    | .next ev s' =>
      let (tr, r) := runSsa p fuel s'
      (ev.toList ++ tr, r)

theorem runSsa_deterministic (p : Program) (fuel : Nat) (s : State)
    (r1 r2 : List Event × Option (Outcome ⊕ State))
    (h1 : runSsa p fuel s = r1) (h2 : runSsa p fuel s = r2) : r1 = r2 :=
  h1.symm.trans h2

theorem enterBlock_reds (p : Program) (s s' : State) (b : BlockId) (args : List Val)
    (ev : Option Event) (h : enterBlock p s b args = .next ev s') :
    ev = none ∧ s'.reds = s.reds := by
  unfold enterBlock at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩

theorem gotoEdge_reds (p : Program) (s s' : State) (b : BlockId) (args : List ValId)
    (ev : Option Event) (h : gotoEdge p s b args = .next ev s') :
    ev = none ∧ s'.reds = s.reds := by
  unfold gotoEdge at h
  split at h
  · cases h
  · exact enterBlock_reds p s s' b _ ev h

theorem propagate_go_reds (p : Program) (s s' : State) (cls : ExcClass) (reason : Val)
    (ev : Option Event) :
    ∀ (fs : List Frame), propagate.go p s cls reason fs = .next ev s' →
      ev = none ∧ s'.reds = s.reds
  | [], h => by simp [propagate.go] at h
  | fr :: rest, h => by
    unfold propagate.go at h
    split at h
    · exact propagate_go_reds p s s' cls reason ev rest h
    · have := enterBlock_reds p _ s' _ _ ev h
      exact ⟨this.1, this.2⟩

theorem propagate_reds (p : Program) (s s' : State) (cls : ExcClass) (reason : Val)
    (ev : Option Event) (h : propagate p s cls reason = .next ev s') :
    ev = none ∧ s'.reds = s.reds :=
  propagate_go_reds p s s' cls reason ev s.stack h

theorem arith_reds (p : Program) (s s' : State) (d a b : ValId) (ov : Option BlockId)
    (op : Int → Int → Int) (ev : Option Event) (h : arith p s d a b ov op = .next ev s') :
    ev = none ∧ s'.reds = s.reds := by
  unfold arith at h
  split at h
  · simp only at h
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · split at h
      · exact enterBlock_reds p s s' _ _ ev h
      · exact propagate_reds p s s' _ _ ev h
  · split at h
    · exact enterBlock_reds p s s' _ _ ev h
    · exact propagate_reds p s s' _ _ ev h
  · cases h

/-- The reduction budget consumed by a step: `cost` for `RedsCheck cost`, else 0. -/
def stepCost (p : Program) (s : State) : Nat :=
  match blockOf p s.func s.block with
  | some blk =>
    match blk.instrs[s.ip]? with
    | some (.redsCheck c) => c
    | _ => 0
  | none => 0

/-- **Reduction accounting** for one step: outside a yield, the budget decreases by exactly
the step's `RedsCheck` cost (and is unchanged by every other step). -/
theorem stepSsa_reds (p : Program) (s s' : State) (ev : Option Event)
    (h : stepSsa p s = .next ev s') :
    ev = some .yield ∨ s'.reds + stepCost p s = s.reds := by
  unfold stepSsa at h
  unfold stepCost
  split at h
  · cases h
  · rename_i blk hblk
    rw [hblk]; simp only
    split at h
    · rename_i ins hins
      rw [hins]
      cases ins with
      | redsCheck c =>
        simp only [stepInstr] at h
        split at h
        · cases h; left; rfl
        · rename_i hlt; cases h; right; dsimp only; omega
      | constSmall => cases h; right; rfl
      | constAtom => cases h; right; rfl
      | constNil => cases h; right; rfl
      | constFloatBits => cases h; right; rfl
      | boxI64 d x =>
        simp only [stepInstr] at h
        split at h
        · split at h
          · cases h; right; rfl
          · cases h
        · cases h
      | unboxI64 d x fb =>
        simp only [stepInstr] at h
        split at h
        · cases h; right; rfl
        · right; simp [(enterBlock_reds p s s' _ _ ev h).2]
        · cases h
      | add d a b ov => right; simp [(arith_reds p s s' d a b ov _ ev h).2]
      | sub d a b ov => right; simp [(arith_reds p s s' d a b ov _ ev h).2]
      | mul d a b ov => right; simp [(arith_reds p s s' d a b ov _ ev h).2]
      | cmpEq d a b =>
        simp only [stepInstr] at h
        split at h
        · cases h; right; rfl
        · cases h
      | cmpLt d a b =>
        simp only [stepInstr] at h
        split at h
        · cases h; right; rfl
        · cases h
      | makeTuple d es =>
        simp only [stepInstr] at h
        split at h
        · cases h; right; rfl
        · cases h
      | tupleGet d t i =>
        simp only [stepInstr] at h
        split at h
        · split at h
          · cases h; right; rfl
          · cases h
        · cases h
      | makeCons d hd tl =>
        simp only [stepInstr] at h
        split at h
        · cases h; right; rfl
        · cases h
      | consHead d l =>
        simp only [stepInstr] at h
        split at h
        · cases h; right; rfl
        · cases h
      | consTail d l =>
        simp only [stepInstr] at h
        split at h
        · cases h; right; rfl
        · cases h
      | callDirect dsts callee args exc =>
        simp only [stepInstr] at h
        split at h
        · split at h
          · cases h; right; rfl
          · cases h
        · cases h
      | heapCheck _ => cases h; right; rfl
      | prim dsts op args fail =>
        simp only [stepInstr] at h
        split at h
        · cases h
        · split at h
          · split at h
            · cases h; right; rfl
            · cases h
          · split at h
            · right; simp [(enterBlock_reds p s s' _ _ ev h).2]
            · right; simp [(propagate_reds p s s' _ _ ev h).2]
          · split at h
            · right; simp [(enterBlock_reds p s s' _ _ ev h).2]
            · right; simp [(propagate_reds p s s' _ _ ev h).2]
    · rename_i hnone
      rw [hnone]; simp only [Nat.add_zero]
      split at h
      · right
        rename_i hip
        cases hterm : blk.term with
        | ret vals =>
          rw [hterm] at h
          simp only [stepTerm] at h
          split at h
          · cases h
          · split at h
            · split at h <;> cases h
            · split at h
              · cases h; rfl
              · cases h
        | jump t args => rw [hterm] at h; exact (gotoEdge_reds p s s' _ _ ev h).2
        | branch c tb ta eb ea =>
          rw [hterm] at h
          simp only [stepTerm] at h
          split at h
          · split at h
            · exact (gotoEdge_reds p s s' _ _ ev h).2
            · split at h
              · exact (gotoEdge_reds p s s' _ _ ev h).2
              · cases h
          · cases h
        | switch v cs dflt dargs =>
          rw [hterm] at h
          simp only [stepTerm] at h
          split at h
          · cases h
          · split at h
            · exact (gotoEdge_reds p s s' _ _ ev h).2
            · exact (gotoEdge_reds p s s' _ _ ev h).2
        | tailCallDirect callee args =>
          rw [hterm] at h
          simp only [stepTerm] at h
          split at h
          · split at h
            · cases h; rfl
            · cases h
          · cases h
        | raise cls r =>
          rw [hterm] at h
          simp only [stepTerm] at h
          split at h
          · exact (propagate_reds p s s' _ _ ev h).2
          · cases h
        | unreachable => rw [hterm] at h; simp [stepTerm] at h
      · cases h

/-- Total `RedsCheck` cost executed by a run of `fuel` steps. -/
def runCost (p : Program) : Nat → State → Nat
  | 0, _ => 0
  | fuel + 1, s =>
    match stepSsa p s with
    | .next _ s' => stepCost p s + runCost p fuel s'
    | _ => 0

/-- **Bounded preemption (CoreSSA level).** Over any run whose trace has no `yield`, the
total `RedsCheck` cost executed is at most the initial budget. `ssa::verify` checks that
every CFG cycle *within a function* passes a `RedsCheck` of cost ≥ 1
(`BeamcProofs.Ssa.verify_reduction_certificate`); it deliberately does not require one at
function entry. The lifter emits a separate entry `RedsCheck` when it builds a function.
Preemption of cycles through multiple functions relies on reduction checks along those call
cycles in addition to the verifier's intraprocedural certificate. -/
theorem runSsa_bounded_preemption (p : Program) :
    ∀ (fuel : Nat) (s : State), (runSsa p fuel s).1 = [] → runCost p fuel s ≤ s.reds
  | 0, s, _ => by simp [runCost]
  | fuel + 1, s, htr => by
    unfold runSsa at htr
    unfold runCost
    split
    · rename_i ev s' hs
      rw [hs] at htr
      simp only at htr
      have hev : ev = none := by
        cases ev with
        | none => rfl
        | some e => simp at htr
      subst hev
      have htr' : (runSsa p fuel s').1 = [] := by simpa using htr
      have ih := runSsa_bounded_preemption p fuel s' htr'
      rcases stepSsa_reds p s s' none hs with h | h
      · cases h
      · omega
    · exact Nat.zero_le _

end BeamcProofs.Spec.Ssa

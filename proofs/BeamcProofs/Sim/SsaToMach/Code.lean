/- Reference machine code with explicit location operands, grouped by SSA program point. -/
import BeamcProofs.Sim.SsaToMach.Moves

namespace BeamcProofs.Sim.SsaToMach

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Loc)

structure Point where
  func : Ssa.FuncId
  block : Ssa.BlockId
  ip : Nat
  deriving Repr, DecidableEq

def Point.next (p : Point) : Point := { p with ip := p.ip + 1 }

def SsaPoint (s : Ssa.State) : Point := ⟨s.func, s.block, s.ip⟩

abbrev Placement := Ssa.FuncId → Ssa.ValId → Loc

/-- The effect of an instruction after its operands have been captured. -/
inductive Action (α : Type) where
  | write (dsts : List α) (values : List Val)
  | jump (target : Ssa.BlockId) (values : List Val)
  | call (callee : Ssa.FuncId) (args : List Val) (resume : Option (List α × Option Ssa.BlockId))
  | ret (values : List Val)
  | raise (cls : ExcClass) (reason : Val)
  | stuck

def Action.map {α β : Type} (f : α → β) : Action α → Action β
  | .write ds vs => .write (ds.map f) vs
  | .jump t vs => .jump t vs
  | .call c vs r => .call c vs (r.map fun (ds, exc) => (ds.map f, exc))
  | .ret vs => .ret vs
  | .raise cls v => .raise cls v
  | .stuck => .stuck

/-- Each local group reads its typed operands in parallel. The callback implements the
value-level ALU or runtime operation. A pinned-register reduction check is a separate group. -/
inductive Packet (α : Type) where
  | run (reads : List α) (op : List Val → Action α)
  | charge (cost : Nat)

def Packet.map {α β : Type} (f : α → β) : Packet α → Packet β
  | .run args op => .run (args.map f) (fun vs => (op vs).map f)
  | .charge k => .charge k

def put (d : Nat) (v : Val) : Action Nat := .write [d] [v]

def failed (fb : Option Ssa.BlockId) (reason : Val) : Action Nat :=
  match fb with
  | some b => .jump b []
  | none => .raise .error reason

def alu (d a b : Nat) (ov : Option Ssa.BlockId) (f : Int → Int → Int) : Packet Nat :=
  .run [a, b] fun
    | [.int x, .int y] =>
      let n := f x y
      if Ssa.fixnum? n then put d (.int n) else failed ov (.atom atomBadarith)
    | _ => failed ov (.atom atomBadarith)

def ofInstr (prim : Ssa.PrimSem) : Ssa.Instr → Packet Nat
  | .constSmall d n => .run [] (fun _ => put d (.int n))
  | .constAtom d id => .run [] (fun _ => put d (.atom id))
  | .constNil d => .run [] (fun _ => put d .nil)
  | .constFloatBits d bits => .run [] (fun _ => put d (.floatBits bits))
  | .boxI64 d a => .run [a] fun
    | [.int n] => if Ssa.fixnum? n then put d (.int n) else .stuck
    | _ => .stuck
  | .unboxI64 d a fb => .run [a] fun
    | [.int n] => put d (.int n)
    | _ => .jump fb []
  | .add d a b ov => alu d a b ov (· + ·)
  | .sub d a b ov => alu d a b ov (· - ·)
  | .mul d a b ov => alu d a b ov (· * ·)
  | .cmpEq d a b => .run [a, b] fun
    | [x, y] => put d (Val.ofBool (valEqExact x y))
    | _ => .stuck
  | .cmpLt d a b => .run [a, b] fun
    | [.int x, .int y] => put d (Val.ofBool (decide (x < y)))
    | _ => .stuck
  | .makeTuple d es => .run es (fun vs => put d (.tuple vs))
  | .tupleGet d a i => .run [a] fun
    | [.tuple es] => (es[i]?).elim .stuck (put d)
    | _ => .stuck
  | .makeCons d a b => .run [a, b] fun
    | [x, y] => put d (.cons x y)
    | _ => .stuck
  | .consHead d a => .run [a] fun
    | [.cons h _] => put d h
    | _ => .stuck
  | .consTail d a => .run [a] fun
    | [.cons _ t] => put d t
    | _ => .stuck
  | .callDirect ds f as hx => .run as (fun vs => .call f vs (some (ds, hx)))
  | .redsCheck k => .charge k
  | .heapCheck _ => .run [] (fun _ => .write [] [])
  | .prim ds op args fb => .run args fun vs =>
    match prim op vs with
    | some (.ok rs) => .write ds rs
    | some (.error reason) => failed fb reason
    | none => failed fb (.atom atomBadarg)

/-- Terminators retain edge-specific operand lists. Only the selected edge's arguments are read. -/
inductive Control (α : Type) where
  | jump (target : Ssa.BlockId) (args : List α)
  | branch (cond : α) (yes : Ssa.BlockId × List α) (no : Ssa.BlockId × List α)
  | switch (cond : α) (cases : List (Ssa.SwitchKey × Ssa.BlockId × List α)) (fallback : Ssa.BlockId × List α)
  | run (packet : Packet α)

def Control.map {α β : Type} (f : α → β) : Control α → Control β
  | .jump t as => .jump t (as.map f)
  | .branch c (t, as) (e, bs) => .branch (f c) (t, as.map f) (e, bs.map f)
  | .switch c cs (e, bs) => .switch (f c) (cs.map fun (k, t, as) => (k, t, as.map f)) (e, bs.map f)
  | .run i => .run (i.map f)

def ofTerm : Ssa.Term → Control Nat
  | .ret vs => .run (.run vs Action.ret)
  | .jump t as => .jump t as
  | .branch c t as e bs => .branch c (t, as) (e, bs)
  | .switch c cs t as => .switch c cs (t, as)
  | .tailCallDirect c as => .run (.run as (fun vs => .call c vs none))
  | .raise cls r => .run (.run [r] (fun vs => match vs with | [v] => .raise cls v | _ => .stuck))
  | .unreachable => .run (.run [] (fun _ => .stuck))

def codeAt (p : Ssa.Program) (at' : Point) : Option (Control Nat) := do
  let b ← Ssa.blockOf p at'.func at'.block
  match b.instrs[at'.ip]? with
  | some i => some (.run (ofInstr p.primSem i))
  | none => if at'.ip = b.instrs.length then some (ofTerm b.term) else none

/-- Reference groups that may call the runtime or allocate. One group may contain several
implementation safepoints whose root maps must cover this group's live terms. -/
def safepointAt (p : Ssa.Program) (pt : Point) : Bool :=
  match Ssa.blockOf p pt.func pt.block with
  | none => false
  | some blk =>
    match blk.instrs[pt.ip]? with
    | some (.constFloatBits _ _) | some (.makeTuple _ _) | some (.makeCons _ _ _)
    | some (.callDirect _ _ _ _) | some (.prim _ _ _ _) | some (.heapCheck _)
    | some (.redsCheck _) => true
    | some _ => false
    | none =>
      if pt.ip = blk.instrs.length then
        match blk.term with
        | .tailCallDirect _ _ | .raise _ _ => true
        | _ => false
      else false

structure Program where
  code : Point → Option (Control Loc)
  safepoint : Point → Bool
  params : Ssa.FuncId → Ssa.BlockId → Option (List Loc)

def lower (p : Ssa.Program) (l : Placement) : Program where
  code pt := (codeAt p pt).map (Control.map (l pt.func))
  safepoint := safepointAt p
  params f b := (Ssa.blockOf p f b).map (fun blk => blk.params.map (l f))

end BeamcProofs.Sim.SsaToMach

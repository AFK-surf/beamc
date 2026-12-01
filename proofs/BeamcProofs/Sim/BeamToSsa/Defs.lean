/-
  BEAM → CoreSSA: a reference translation of **every** `Spec.Beam.Instr` and the simulation
  relation (`BeamcProofs.Sim.BeamToSsa`).

  The translation `prog nx code` turns decoded BEAM code (x registers `0 .. nx-1`) into a
  CoreSSA program in block-parameter form:

  * every BEAM instruction `pc` becomes a main block `mainIdx pc` and eight parameterless side
    blocks `auxIdx pc j`; the main block's parameters are the **state vector** of `pc`: one
    value per x register and one value `F` holding the BEAM frame stack (y registers and
    `try` handlers, `encF`);
  * the frame stack is a runtime object: y-register reads/writes, `allocate`/`deallocate`,
    `try`/`try_end`, exception unwinding, `select_val` lookup, `test_arity` and literal loads
    are `Prim` operations whose semantics (`opSem`) are the reference functions
    (`Beam.getY`, `Beam.setY`, `Beam.unwind`, …) on the decoded stack;
  * fixnum arithmetic is `Add`/`Sub`/`Mul` with an overflow edge to a bignum `Prim`, whose
    failure edge raises `error:badarith` or jumps to the BEAM fail label;
  * every reduction point (call, tail call, backward jump / branch / `select_val`) executes
    `RedsCheck 1`;
  * BEAM `call` is `CallDirect` of function 1; its entry (block 0) dispatches on the target pc
    and, for a call (not an exception resumption), charges the reduction first. Function 1
    returns `x0 .. x(nx-1), F, mode, r, t`: `mode = 0` is a normal return; `mode = 1` means
    an exception is unwinding `r` more activations before resuming at handler pc `t`.
    Function 0 is the root activation: it returns `x0`, or re-enters function 1 at the
    handler when unwinding dropped every return point.

  `Supported nx code`: every x register operand is below `nx`, and `3 ≤ nx` (a caught
  exception writes `x0 .. x2`).
-/
import BeamcProofs.Spec.MachSpec
import Mathlib.Data.Nat.Pairing

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec

/-! ## Value ids (`Nat.pair pc slot`) -/

def rid (pc i : Nat) : Nat := Nat.pair pc i
/-- The frame-stack value of `pc`. -/
def fid (nx pc : Nat) : Nat := rid pc nx
/-- Temporary `k < 32`. -/
def tmp (nx pc k : Nat) : Nat := rid pc (nx + 1 + k)
/-- Result `i < nx + 4` of the call at `pc`. -/
def retId (nx pc i : Nat) : Nat := rid pc (nx + 33 + i)
/-- Element `j` of a `put_tuple2`. -/
def eltId (nx pc j : Nat) : Nat := rid pc (2 * nx + 40 + j)

def regs (nx pc : Nat) : List Nat := (List.range nx).map (rid pc)
def rets (nx pc : Nat) : List Nat := (List.range (nx + 4)).map (retId nx pc)

/-- A state vector: value id of each x register and of the frame stack. -/
structure SV where
  r : Nat → Nat
  f : Nat

def SV.args (nx : Nat) (v : SV) : List Nat := (List.range nx).map v.r ++ [v.f]
def svOf (nx pc : Nat) : SV := ⟨rid pc, fid nx pc⟩
def SV.setR (v : SV) (n d : Nat) : SV := ⟨fun i => if i = n then d else v.r i, v.f⟩
def SV.setF (v : SV) (d : Nat) : SV := ⟨v.r, d⟩

/-- The state vector of the call results at `pc`. -/
def svRet (nx pc : Nat) : SV := ⟨retId nx pc, retId nx pc nx⟩

/-! ## Block layout of function 1 -/

def mainIdx (pc : Nat) : Nat := 9 * pc + 1
def auxIdx (pc j : Nat) : Nat := 9 * pc + 2 + j

/-- Pseudo pc of the entry block's value ids. -/
def entryPc (code : Beam.Code) : Nat := code.size + 1

/-! ## Encoding of the frame stack -/

def encList : List Val → Val
  | [] => .nil
  | v :: vs => .cons v (encList vs)

def decList : Val → Option (List Val)
  | .nil => some []
  | .cons v vs => (decList vs).map (v :: ·)
  | _ => none

def encOpt : Option Val → Val
  | none => .tuple []
  | some v => .tuple [v]

def decOpt : Val → Option (Option Val)
  | .tuple [] => some none
  | .tuple [v] => some (some v)
  | _ => none

def encFrame (fr : Beam.Frame) : Val :=
  .tuple [encList (fr.ys.map encOpt), encList (fr.handlers.map fun (h : Nat) => Val.int (h : Int))]

def decNat : Val → Option Nat
  | .int n => if 0 ≤ n then some n.toNat else none
  | _ => none

def decFrame : Val → Option Beam.Frame
  | .tuple [ys, hs] => do
    let ys ← decList ys
    let ys ← ys.mapM decOpt
    let hs ← decList hs
    let hs ← hs.mapM decNat
    pure ⟨ys, hs⟩
  | _ => none

def encF (fs : List Beam.Frame) : Val := encList (fs.map encFrame)

def decF (v : Val) : Option (List Beam.Frame) := do
  let l ← decList v
  l.mapM decFrame

/-- `Beam.unwind` without the return points: handler label, new frames, frames dropped. -/
def unwindK : List Beam.Frame → Option (Nat × List Beam.Frame × Nat)
  | [] => none
  | f :: fs =>
    match f.handlers with
    | h :: hs => some (h, { f with handlers := hs } :: fs, 0)
    | [] => (unwindK fs).map fun (h, fs', k) => (h, fs', k + 1)

/-! ## Primitive operations -/

inductive Op where
  | big (k : Nat)
  | ttest (k : Nat)
  | src (pc j : Nat)
  | setY (n : Nat)
  | alloc (need : Nat)
  | dealloc
  | tryEnter (l : Nat)
  | tryEnd
  | unwind
  | select (pc : Nat)
  | arity (n : Nat)
  | dec

def Op.code : Op → Nat
  | .big k => Nat.pair 0 k
  | .ttest k => Nat.pair 1 k
  | .src pc j => Nat.pair 2 (Nat.pair pc j)
  | .setY n => Nat.pair 3 n
  | .alloc n => Nat.pair 4 n
  | .dealloc => Nat.pair 5 0
  | .tryEnter l => Nat.pair 6 l
  | .tryEnd => Nat.pair 7 0
  | .unwind => Nat.pair 8 0
  | .select pc => Nat.pair 9 pc
  | .arity n => Nat.pair 10 n
  | .dec => Nat.pair 11 0

def Op.decode (m : Nat) : Option Op :=
  let p := m.unpair
  match p.1 with
  | 0 => some (.big p.2)
  | 1 => some (.ttest p.2)
  | 2 => some (.src p.2.unpair.1 p.2.unpair.2)
  | 3 => some (.setY p.2)
  | 4 => some (.alloc p.2)
  | 5 => some .dealloc
  | 6 => some (.tryEnter p.2)
  | 7 => some .tryEnd
  | 8 => some .unwind
  | 9 => some (.select p.2)
  | 10 => some (.arity p.2)
  | 11 => some .dec
  | _ => none

theorem Op.decode_code (o : Op) : Op.decode o.code = some o := by
  cases o <;> simp [Op.code, Op.decode, Nat.unpair_pair]

def isIntV : Val → Bool
  | .int _ => true
  | _ => false
def isAtomV : Val → Bool
  | .atom _ => true
  | _ => false
def isNilV : Val → Bool
  | .nil => true
  | _ => false
def isConsV : Val → Bool
  | .cons _ _ => true
  | _ => false

def typeTest : Nat → Val → Bool
  | 0 => isIntV
  | 1 => isAtomV
  | 2 => isNilV
  | 3 => Beam.isTupleVal
  | _ => isConsV

/-- The `j`-th source operand of the instruction at `pc`. -/
def srcAt (code : Beam.Code) (pc j : Nat) : Option Beam.Src :=
  match code[pc]? with
  | some (.move s _) | some (.isInteger _ s) | some (.isAtom _ s) | some (.isNil _ s)
  | some (.isTuple _ s) | some (.isNonemptyList _ s) | some (.testArity _ s _)
  | some (.selectVal s _ _) | some (.getTupleElement s _ _) | some (.getList s _ _)
  | some (.getHd s _) | some (.getTl s _) | some (.badmatch s) | some (.caseEnd s)
  | some (.raise _ s) => if j = 0 then some s else none
  | some (.isEqExact _ a b) | some (.isNeExact _ a b) | some (.isLt _ a b)
  | some (.isGe _ a b) | some (.putList a b _) | some (.add _ a b _) | some (.sub _ a b _)
  | some (.mul _ a b _) => if j = 0 then some a else if j = 1 then some b else none
  | some (.putTuple2 _ es) => es[j]?
  | _ => none

/-- A non-x-register operand, given the frame stack. -/
def evalSrc (fs : List Beam.Frame) : Beam.Src → Option Val
  | .reg (.y n) => Beam.getY fs n
  | .int n => some (.int n)
  | .atom a => some (.atom a)
  | .nil => some .nil
  | .lit v => some v
  | .reg (.x _) => none

/-- The label chosen by `select_val` at `pc` for value `v`. -/
def selectLabel (code : Beam.Code) (pc : Nat) (v : Val) : Option Nat :=
  match code[pc]? with
  | some (.selectVal _ f cases) =>
    some (match cases.find? (fun c => valEqExact c.1 v) with
      | some (_, l) => l
      | none => f)
  | _ => none

def opSem (code : Beam.Code) : Op → List Val → Option (Except Val (List Val))
  | .big 0, [.int a, .int b] => some (.ok [.int (a + b)])
  | .big 1, [.int a, .int b] => some (.ok [.int (a - b)])
  | .big 2, [.int a, .int b] => some (.ok [.int (a * b)])
  | .ttest k, [v] => some (.ok [Val.ofBool (typeTest k v)])
  | .src pc j, [f] => do
    let s ← srcAt code pc j
    let fs ← decF f
    let v ← evalSrc fs s
    pure (.ok [v])
  | .setY n, [f, v] => do
    let fs ← decF f
    let fs' ← Beam.setY fs n v
    pure (.ok [encF fs'])
  | .alloc need, [f] => do
    let fs ← decF f
    pure (.ok [encF (⟨List.replicate need none, []⟩ :: fs)])
  | .dealloc, [f] => do
    match ← decF f with
    | _ :: fs => pure (.ok [encF fs])
    | [] => none
  | .tryEnter l, [f] => do
    match ← decF f with
    | fr :: fs => pure (.ok [encF ({ fr with handlers := l :: fr.handlers } :: fs)])
    | [] => none
  | .tryEnd, [f] => do
    match ← decF f with
    | fr :: fs =>
      match fr.handlers with
      | _ :: hs => pure (.ok [encF ({ fr with handlers := hs } :: fs)])
      | [] => none
    | [] => none
  | .unwind, [f] => do
    let fs ← decF f
    let (h, fs', k) ← unwindK fs
    let t ← Beam.findLabel code h
    pure (.ok [.int t, encF fs', .int k])
  | .select pc, [v] => do
    let l ← selectLabel code pc v
    let t ← Beam.findLabel code l
    pure (.ok [.int t, Val.ofBool (decide (t ≤ pc))])
  | .arity n, [.tuple es] => some (.ok [Val.ofBool (es.length == n)])
  | .dec, [.int k] => some (.ok [.int (k - 1)])
  | _, _ => none

def primSem (code : Beam.Code) : Ssa.PrimSem := fun n args =>
  match Op.decode n with
  | some o => opSem code o args
  | none => none

/-! ## Instruction pieces -/

def prim (dsts : List Nat) (o : Op) (args : List Nat) (fail : Option Nat) : Ssa.Instr :=
  .prim dsts o.code args fail

/-- Materialise operand `j` of `pc` into temporary `k` (a no-op for an x register). -/
def srcIns (nx pc k j : Nat) : Beam.Src → Ssa.Instr
  | .reg (.x _) => .heapCheck 0
  | _ => prim [tmp nx pc k] (.src pc j) [fid nx pc] none

/-- The value id holding operand `j` after `srcIns nx pc k j`. -/
def srcId (nx pc k : Nat) : Beam.Src → Nat
  | .reg (.x i) => rid pc i
  | _ => tmp nx pc k

/-- Write value id `v` to register `d` of state vector `sv` (temporary `k` for a new frame
stack when `d` is a y register). -/
def dstIns (nx pc k : Nat) (sv : SV) (v : Nat) : Beam.Reg → Ssa.Instr
  | .x _ => .heapCheck 0
  | .y n => prim [tmp nx pc k] (.setY n) [sv.f, v] none

def dstSV (nx pc k : Nat) (sv : SV) (v : Nat) : Beam.Reg → SV
  | .x n => sv.setR n v
  | .y _ => sv.setF (tmp nx pc k)

def gotoIns (pc t : Nat) : Ssa.Instr := if t ≤ pc then .redsCheck 1 else .heapCheck 0

def nextJ (nx pc : Nat) (sv : SV) : Ssa.Term := .jump (mainIdx (pc + 1)) (sv.args nx)

/-- Dynamic jump to the main block of the pc held in `t` (all pcs of the code). -/
def dispatch (code : Beam.Code) (nx t : Nat) (sv : SV) : Ssa.Term :=
  .switch t ((List.range code.size).map fun (c : Nat) => (Ssa.SwitchKey.small (c : Int), mainIdx c, sv.args nx))
    (mainIdx 0) (sv.args nx)

def stuckBlk (nx pc : Nat) : Ssa.Block := ⟨(svOf nx pc).args nx, [], .unreachable⟩
def nopBlk : Ssa.Block := ⟨[], [], .unreachable⟩

/-- A jump from `pc` to label `l` with the registers of `pc` (`RedsCheck 1` if backward). -/
def jumpBlk (nx : Nat) (code : Beam.Code) (pc l : Nat) (ps : List Nat) : Ssa.Block :=
  match Beam.findLabel code l with
  | some t => ⟨ps, [gotoIns pc t], .jump (mainIdx t) ((svOf nx pc).args nx)⟩
  | none => ⟨ps, [], .unreachable⟩

/-! ## Raising (side blocks 4 .. 7 of `pc`) -/

/-- The x registers after a caught exception (`x0 = class`, `x1 = reason`, `x2 = []`). -/
def svCaught (nx pc r : Nat) : SV :=
  (((svOf nx pc).setR 0 (tmp nx pc 12)).setR 1 r).setR 2 (tmp nx pc 13) |>.setF (tmp nx pc 9)

/-- Block 4: unwind. Uncaught → block 5; caught here (`k = 0`) → block 6; else → block 7. -/
def raiseBlk (code : Beam.Code) (nx pc : Nat) (cls : ExcClass) : Ssa.Block :=
  ⟨[], [prim [tmp nx pc 8, tmp nx pc 9, tmp nx pc 10] .unwind [fid nx pc] (some (auxIdx pc 5)),
      .constAtom (tmp nx pc 12) (Beam.classAtom cls), .constNil (tmp nx pc 13)],
    .switch (tmp nx pc 10) [(.small 0, auxIdx pc 6, [])] (auxIdx pc 7) []⟩
def uncaughtBlk (nx pc : Nat) (cls : ExcClass) (r : Nat) : Ssa.Block := ⟨[], [], .raise cls r⟩
def localBlk (code : Beam.Code) (nx pc r : Nat) : Ssa.Block :=
  ⟨[], [], dispatch code nx (tmp nx pc 8) (svCaught nx pc r)⟩
def upBlk (nx pc r : Nat) : Ssa.Block :=
  ⟨[], [prim [tmp nx pc 11] .dec [tmp nx pc 10] none, .constSmall (tmp nx pc 14) 1],
    .ret ((svCaught nx pc r).args nx ++ [tmp nx pc 14, tmp nx pc 11, tmp nx pc 8])⟩

/-- The exception raised at `pc`: class and reason value id (`none` if it raises nothing). -/
def raiseInfo (nx : Nat) (code : Beam.Code) (pc : Nat) : Option (ExcClass × Nat) :=
  match code[pc]? with
  | some (.funcInfo _ _ _) => some (.error, tmp nx pc 2)
  | some (.badmatch _) | some (.caseEnd _) => some (.error, tmp nx pc 2)
  | some (.raise c a) => some (c, srcId nx pc 0 a)
  | some (.add f _ _ _) | some (.sub f _ _ _) | some (.mul f _ _ _) =>
    if f = 0 then some (.error, tmp nx pc 6) else none
  | _ => none

/-! ## Blocks -/

def testBlk (nx pc : Nat) (ins : List Ssa.Instr) (neg : Bool) : Ssa.Block :=
  if neg then ⟨(svOf nx pc).args nx, ins, .branch (tmp nx pc 2) (auxIdx pc 0) [] (mainIdx (pc + 1)) ((svOf nx pc).args nx)⟩
  else ⟨(svOf nx pc).args nx, ins, .branch (tmp nx pc 2) (mainIdx (pc + 1)) ((svOf nx pc).args nx) (auxIdx pc 0) []⟩

def arithMain (nx pc : Nat) (a b : Beam.Src) (d : Beam.Reg)
    (mk : Nat → Nat → Nat → Option Nat → Ssa.Instr) : Ssa.Block :=
  ⟨(svOf nx pc).args nx, [srcIns nx pc 0 0 a, srcIns nx pc 1 1 b,
      mk (tmp nx pc 2) (srcId nx pc 0 a) (srcId nx pc 1 b) (some (auxIdx pc 0)),
      dstIns nx pc 4 (svOf nx pc) (tmp nx pc 2) d],
    nextJ nx pc (dstSV nx pc 4 (svOf nx pc) (tmp nx pc 2) d)⟩

def arithSlow (nx pc : Nat) (a b : Beam.Src) (d : Beam.Reg) (k : Nat) : Ssa.Block :=
  ⟨[], [prim [tmp nx pc 2] (.big k) [srcId nx pc 0 a, srcId nx pc 1 b] (some (auxIdx pc 1)),
      dstIns nx pc 4 (svOf nx pc) (tmp nx pc 2) d],
    nextJ nx pc (dstSV nx pc 4 (svOf nx pc) (tmp nx pc 2) d)⟩

def arithFailBlk (nx : Nat) (code : Beam.Code) (pc f : Nat) : Ssa.Block :=
  if f = 0 then ⟨[], [.constAtom (tmp nx pc 6) atomBadarith], .jump (auxIdx pc 4) []⟩
  else jumpBlk nx code pc f []

def raiseTagBlk (nx pc : Nat) (a : Beam.Src) (tag : Nat) : Ssa.Block :=
  ⟨(svOf nx pc).args nx, [srcIns nx pc 0 0 a, .constAtom (tmp nx pc 1) tag,
      .makeTuple (tmp nx pc 2) [tmp nx pc 1, srcId nx pc 0 a]], .jump (auxIdx pc 4) []⟩

/-- Single-prim frame operations (`allocate`, `deallocate`, `try`, `try_end`). -/
def frameOpBlk (nx pc : Nat) (o : Op) : Ssa.Block :=
  ⟨(svOf nx pc).args nx, [prim [tmp nx pc 2] o [fid nx pc] none],
    nextJ nx pc ((svOf nx pc).setF (tmp nx pc 2))⟩

/-- `put_tuple2`: materialise each element, build the tuple, write it. -/
def eltIns (nx pc j : Nat) : Beam.Src → Ssa.Instr
  | .reg (.x _) => .heapCheck 0
  | _ => prim [eltId nx pc j] (.src pc j) [fid nx pc] none

def eltVid (nx pc j : Nat) : Beam.Src → Nat
  | .reg (.x i) => rid pc i
  | _ => eltId nx pc j

/-- The call sequence: constant target, call/resume flag, then `CallDirect` / `TailCallDirect`. -/
def callArgs (nx pc : Nat) (sv : SV) : List Nat := sv.args nx ++ [tmp nx pc 16, tmp nx pc 17]

/-- The main block of `pc`. -/
def mainBlk (nx : Nat) (code : Beam.Code) (pc : Nat) : Ssa.Block :=
  let sv := svOf nx pc
  let ps := sv.args nx
  match code[pc]? with
  | some (.label _) | some (.tryCase _) => ⟨ps, [], nextJ nx pc sv⟩
  | some (.funcInfo _ _ _) =>
    ⟨ps, [.constAtom (tmp nx pc 2) atomFunctionClause], .jump (auxIdx pc 4) []⟩
  | some (.move s d) =>
    ⟨ps, [srcIns nx pc 0 0 s, dstIns nx pc 4 sv (srcId nx pc 0 s) d],
      nextJ nx pc (dstSV nx pc 4 sv (srcId nx pc 0 s) d)⟩
  | some (.jump l) => jumpBlk nx code pc l ps
  | some (.call _ l) =>
    match Beam.findLabel code l with
    | some t =>
      ⟨ps, [.constSmall (tmp nx pc 16) t, .constAtom (tmp nx pc 17) atomTrue,
          .callDirect (rets nx pc) 1 (callArgs nx pc sv) none],
        .switch (retId nx pc (nx + 1)) [(.small 0, mainIdx (pc + 1), (svRet nx pc).args nx)]
          (auxIdx pc 0) []⟩
    | none => stuckBlk nx pc
  | some (.callOnly _ l) =>
    match Beam.findLabel code l with
    | some t =>
      ⟨ps, [.constSmall (tmp nx pc 16) t, .constAtom (tmp nx pc 17) atomTrue],
        .tailCallDirect 1 (callArgs nx pc sv)⟩
    | none => stuckBlk nx pc
  | some (.callLast _ l _) =>
    match Beam.findLabel code l with
    | some t =>
      ⟨ps, [prim [tmp nx pc 18] .dealloc [fid nx pc] none, .constSmall (tmp nx pc 16) t,
          .constAtom (tmp nx pc 17) atomTrue],
        .tailCallDirect 1 (callArgs nx pc (sv.setF (tmp nx pc 18)))⟩
    | none => stuckBlk nx pc
  | some .ret =>
    ⟨ps, [.constSmall (tmp nx pc 15) 0],
      .ret (ps ++ [tmp nx pc 15, tmp nx pc 15, tmp nx pc 15])⟩
  | some (.allocate need _) => frameOpBlk nx pc (.alloc need)
  | some (.deallocate _) => frameOpBlk nx pc .dealloc
  | some (.tryEnter _ l) => frameOpBlk nx pc (.tryEnter l)
  | some (.tryEnd _) => frameOpBlk nx pc .tryEnd
  | some (.isEqExact _ a b) =>
    testBlk nx pc [srcIns nx pc 0 0 a, srcIns nx pc 1 1 b,
      .cmpEq (tmp nx pc 2) (srcId nx pc 0 a) (srcId nx pc 1 b)] false
  | some (.isNeExact _ a b) =>
    testBlk nx pc [srcIns nx pc 0 0 a, srcIns nx pc 1 1 b,
      .cmpEq (tmp nx pc 2) (srcId nx pc 0 a) (srcId nx pc 1 b)] true
  | some (.isLt _ a b) =>
    testBlk nx pc [srcIns nx pc 0 0 a, srcIns nx pc 1 1 b,
      .cmpLt (tmp nx pc 2) (srcId nx pc 0 a) (srcId nx pc 1 b)] false
  | some (.isGe _ a b) =>
    testBlk nx pc [srcIns nx pc 0 0 a, srcIns nx pc 1 1 b,
      .cmpLt (tmp nx pc 2) (srcId nx pc 0 a) (srcId nx pc 1 b)] true
  | some (.isInteger _ a) =>
    testBlk nx pc [srcIns nx pc 0 0 a, prim [tmp nx pc 2] (.ttest 0) [srcId nx pc 0 a] none] false
  | some (.isAtom _ a) =>
    testBlk nx pc [srcIns nx pc 0 0 a, prim [tmp nx pc 2] (.ttest 1) [srcId nx pc 0 a] none] false
  | some (.isNil _ a) =>
    testBlk nx pc [srcIns nx pc 0 0 a, prim [tmp nx pc 2] (.ttest 2) [srcId nx pc 0 a] none] false
  | some (.isTuple _ a) =>
    testBlk nx pc [srcIns nx pc 0 0 a, prim [tmp nx pc 2] (.ttest 3) [srcId nx pc 0 a] none] false
  | some (.isNonemptyList _ a) =>
    testBlk nx pc [srcIns nx pc 0 0 a, prim [tmp nx pc 2] (.ttest 4) [srcId nx pc 0 a] none] false
  | some (.testArity _ a n) =>
    testBlk nx pc [srcIns nx pc 0 0 a, prim [tmp nx pc 2] (.arity n) [srcId nx pc 0 a] none] false
  | some (.selectVal a _ _) =>
    ⟨ps, [srcIns nx pc 0 0 a, prim [tmp nx pc 19, tmp nx pc 20] (.select pc) [srcId nx pc 0 a] none],
      .branch (tmp nx pc 20) (auxIdx pc 2) [] (auxIdx pc 3) []⟩
  | some (.getTupleElement a i d) =>
    ⟨ps, [srcIns nx pc 0 0 a, .tupleGet (tmp nx pc 2) (srcId nx pc 0 a) i,
        dstIns nx pc 4 sv (tmp nx pc 2) d],
      nextJ nx pc (dstSV nx pc 4 sv (tmp nx pc 2) d)⟩
  | some (.putTuple2 d es) =>
    ⟨ps, (es.mapIdx fun j e => eltIns nx pc j e) ++
        [.makeTuple (tmp nx pc 2) (es.mapIdx fun j e => eltVid nx pc j e),
         dstIns nx pc 4 sv (tmp nx pc 2) d],
      nextJ nx pc (dstSV nx pc 4 sv (tmp nx pc 2) d)⟩
  | some (.getList a h t) =>
    ⟨ps, [srcIns nx pc 0 0 a, .consHead (tmp nx pc 2) (srcId nx pc 0 a),
        .consTail (tmp nx pc 3) (srcId nx pc 0 a), dstIns nx pc 4 sv (tmp nx pc 2) h,
        dstIns nx pc 5 (dstSV nx pc 4 sv (tmp nx pc 2) h) (tmp nx pc 3) t],
      nextJ nx pc (dstSV nx pc 5 (dstSV nx pc 4 sv (tmp nx pc 2) h) (tmp nx pc 3) t)⟩
  | some (.getHd a d) =>
    ⟨ps, [srcIns nx pc 0 0 a, .consHead (tmp nx pc 2) (srcId nx pc 0 a),
        dstIns nx pc 4 sv (tmp nx pc 2) d],
      nextJ nx pc (dstSV nx pc 4 sv (tmp nx pc 2) d)⟩
  | some (.getTl a d) =>
    ⟨ps, [srcIns nx pc 0 0 a, .consTail (tmp nx pc 2) (srcId nx pc 0 a),
        dstIns nx pc 4 sv (tmp nx pc 2) d],
      nextJ nx pc (dstSV nx pc 4 sv (tmp nx pc 2) d)⟩
  | some (.putList a b d) =>
    ⟨ps, [srcIns nx pc 0 0 a, srcIns nx pc 1 1 b,
        .makeCons (tmp nx pc 2) (srcId nx pc 0 a) (srcId nx pc 1 b),
        dstIns nx pc 4 sv (tmp nx pc 2) d],
      nextJ nx pc (dstSV nx pc 4 sv (tmp nx pc 2) d)⟩
  | some (.add _ a b d) => arithMain nx pc a b d .add
  | some (.sub _ a b d) => arithMain nx pc a b d .sub
  | some (.mul _ a b d) => arithMain nx pc a b d .mul
  | some (.badmatch a) => raiseTagBlk nx pc a atomBadmatch
  | some (.caseEnd a) => raiseTagBlk nx pc a atomCaseClause
  | some (.raise _ a) => ⟨ps, [srcIns nx pc 0 0 a], .jump (auxIdx pc 4) []⟩
  | _ => stuckBlk nx pc

/-- Side block `j` of `pc`. -/
def auxBlk (nx : Nat) (code : Beam.Code) (pc j : Nat) : Ssa.Block :=
  if 4 ≤ j then
    match raiseInfo nx code pc with
    | some (cls, r) =>
      if j = 4 then raiseBlk code nx pc cls
      else if j = 5 then uncaughtBlk nx pc cls r
      else if j = 6 then localBlk code nx pc r
      else upBlk nx pc r
    | none => nopBlk
  else
  match code[pc]? with
  | some (.add f a b d) => if j = 0 then arithSlow nx pc a b d 0 else if j = 1 then arithFailBlk nx code pc f else nopBlk
  | some (.sub f a b d) => if j = 0 then arithSlow nx pc a b d 1 else if j = 1 then arithFailBlk nx code pc f else nopBlk
  | some (.mul f a b d) => if j = 0 then arithSlow nx pc a b d 2 else if j = 1 then arithFailBlk nx code pc f else nopBlk
  | some (.isEqExact f _ _) | some (.isNeExact f _ _) | some (.isLt f _ _)
  | some (.isGe f _ _) | some (.isInteger f _) | some (.isAtom f _) | some (.isNil f _)
  | some (.isTuple f _) | some (.isNonemptyList f _) | some (.testArity f _ _) =>
    if j = 0 then jumpBlk nx code pc f [] else nopBlk
  | some (.selectVal _ _ _) =>
    if j = 2 then ⟨[], [.redsCheck 1], dispatch code nx (tmp nx pc 19) (svOf nx pc)⟩
    else if j = 3 then ⟨[], [], dispatch code nx (tmp nx pc 19) (svOf nx pc)⟩
    else nopBlk
  | some (.call _ _) =>
    -- the callee is unwinding: resume here (`r = 0`) or keep returning
    if j = 0 then ⟨[], [], .switch (retId nx pc (nx + 2)) [(.small 0, auxIdx pc 1, [])] (auxIdx pc 2) []⟩
    else if j = 1 then ⟨[], [], dispatch code nx (retId nx pc (nx + 3)) (svRet nx pc)⟩
    else if j = 2 then
      ⟨[], [prim [tmp nx pc 11] .dec [retId nx pc (nx + 2)] none],
        .ret ((svRet nx pc).args nx ++ [retId nx pc (nx + 1), tmp nx pc 11, retId nx pc (nx + 3)])⟩
    else nopBlk
  | _ => nopBlk

/-- Entry of function 1 (block 0): call (charges a reduction) or exception resumption. -/
def entryBlk (nx : Nat) (code : Beam.Code) : Ssa.Block :=
  let e := entryPc code
  ⟨(svOf nx e).args nx ++ [tmp nx e 16, tmp nx e 17], [],
    .branch (tmp nx e 17) (auxIdx e 0) [] (auxIdx e 1) []⟩

def entryAux (nx : Nat) (code : Beam.Code) (j : Nat) : Ssa.Block :=
  let e := entryPc code
  if j = 0 then ⟨[], [.redsCheck 1], dispatch code nx (tmp nx e 16) (svOf nx e)⟩
  else ⟨[], [], dispatch code nx (tmp nx e 16) (svOf nx e)⟩

def blockAt (nx : Nat) (code : Beam.Code) (i : Nat) : Ssa.Block :=
  if i = 0 then entryBlk nx code
  else if (i - 1) % 9 = 0 then mainBlk nx code ((i - 1) / 9)
  else if (i - 1) / 9 = entryPc code then entryAux nx code ((i - 1) % 9 - 1)
  else auxBlk nx code ((i - 1) / 9) ((i - 1) % 9 - 1)

def nBlocks (code : Beam.Code) : Nat := 9 * code.size + 20

def bodyFunc (nx : Nat) (code : Beam.Code) : Ssa.Func :=
  ⟨Array.ofFn (n := nBlocks code) fun i => blockAt nx code i.val⟩

/-! ## Root activation (function 0; value ids `0 .. nx+3` are the results, `nx+4` a flag) -/

def rootRets (nx : Nat) : List Nat := List.range (nx + 4)
def rootSwitch (nx : Nat) : Ssa.Term := .switch (nx + 1) [(.small 0, 1, [])] 2 []
def rootCallArgs (nx : Nat) : List Nat := List.range (nx + 1) ++ [nx + 3, nx + 4]

def rootFunc (nx : Nat) : Ssa.Func :=
  ⟨#[⟨[], [.callDirect (rootRets nx) 1 [] none], rootSwitch nx⟩,
     ⟨[], [], .ret [0]⟩,
     ⟨[], [.constAtom (nx + 4) atomFalse, .callDirect (rootRets nx) 1 (rootCallArgs nx) none],
       rootSwitch nx⟩]⟩

/-- **The translated program.** -/
def prog (nx : Nat) (code : Beam.Code) : Ssa.Program :=
  { funcs := #[rootFunc nx, bodyFunc nx code], primSem := primSem code }

/-! ## Supported code -/

def xOk (nx : Nat) : Beam.Reg → Bool
  | .x d => decide (d < nx)
  | .y _ => true

def srcOk (nx : Nat) : Beam.Src → Bool
  | .reg r => xOk nx r
  | _ => true

def instrOk (nx : Nat) : Beam.Instr → Bool
  | .move s d => srcOk nx s && xOk nx d
  | .isEqExact _ a b | .isNeExact _ a b | .isLt _ a b | .isGe _ a b => srcOk nx a && srcOk nx b
  | .isInteger _ a | .isAtom _ a | .isNil _ a | .isTuple _ a | .isNonemptyList _ a
  | .testArity _ a _ | .selectVal a _ _ | .badmatch a | .caseEnd a | .raise _ a => srcOk nx a
  | .getTupleElement a _ d | .getHd a d | .getTl a d => srcOk nx a && xOk nx d
  | .putTuple2 d es => xOk nx d && es.all (srcOk nx)
  | .getList a h t => srcOk nx a && xOk nx h && xOk nx t
  | .putList a b d | .add _ a b d | .sub _ a b d | .mul _ a b d =>
    srcOk nx a && srcOk nx b && xOk nx d
  | _ => true

/-- Every instruction is covered; x register operands are below `nx`. -/
def Supported (nx : Nat) (code : Beam.Code) : Prop :=
  3 ≤ nx ∧ ∀ (pc : Nat) ins, code[pc]? = some ins → instrOk nx ins = true

/-! ## Simulation relation -/

/-- SSA call stack ↔ BEAM return points. -/
inductive StackRel (nx : Nat) (code : Beam.Code) : List Beam.Cont → List Ssa.Frame → Prop where
  | root (fr : Ssa.Frame) : fr.func = 0 → (fr.block = 0 ∧ fr.ip = 1 ∨ fr.block = 2 ∧ fr.ip = 2) →
      fr.dsts = rootRets nx → fr.exc = none → StackRel nx code [] [fr]
  | call (c : Beam.Cont) (cs : List Beam.Cont) (fr : Ssa.Frame) (frs : List Ssa.Frame)
      (p a l t : Nat) : c.pc = p + 1 → code[p]? = some (.call a l) →
      Beam.findLabel code l = some t → fr.func = 1 → fr.block = mainIdx p → fr.ip = 3 →
      fr.dsts = rets nx p → fr.exc = none → StackRel nx code cs frs →
      StackRel nx code (c :: cs) (fr :: frs)

/-- `Rel nx code s q`: `q` is at the start of the main block of `s.pc`, its x registers hold
every defined BEAM x register, its frame value encodes the BEAM frames, same reductions,
matching call stacks. -/
structure Rel (nx : Nat) (code : Beam.Code) (s : Beam.State) (q : Ssa.State) : Prop where
  func : q.func = 1
  block : q.block = mainIdx s.pc
  ip : q.ip = 0
  vals : ∃ f : Nat → Val, (∀ i < nx, q.env (rid s.pc i) = some (f i)) ∧
    (∀ i < nx, ∀ w, s.xs i = some w → w = f i)
  frames : q.env (fid nx s.pc) = some (encF s.frames)
  reds : q.reds = s.reds
  stack : StackRel nx code s.conts q.stack

end BeamcProofs.Sim.BeamToSsa

/-
  BEAM → CoreSSA: a reference translation of an executable BEAM subset and the simulation
  relation (`BeamcProofs.Sim.BeamToSsa`).

  The translation `prog nx code` turns decoded BEAM code (`Spec.Beam.Code`, x registers
  `0 .. nx-1`) into a CoreSSA program (`Spec.Ssa.Program`) in block-parameter form:

  * every BEAM instruction `pc` becomes three blocks of function 1: the main block
    `mainIdx pc` (parameters = the x registers live at `pc`, one fresh `ValId` per register
    and pc) and two parameterless side blocks `aux1Idx pc` / `aux2Idx pc` (overflow slow path,
    failure / guard-failure edges);
  * operands are materialised by one instruction each (`srcIns`: a constant, or the no-op
    `HeapCheck 0` for a register), so every block has a fixed shape;
  * fixnum arithmetic is `Add`/`Sub`/`Mul` with an overflow edge to a `Prim` bignum slow
    path, whose failure edge (non-integer operand) raises `error:badarith` or jumps to the
    BEAM fail label;
  * every BEAM reduction point (call, tail call, backward jump / branch) executes
    `RedsCheck 1`: the callee entry (`dispatch`, block 0 of function 1) and every backward
    edge (`gotoIns`);
  * BEAM `call` is `CallDirect` of function 1 (whose entry dispatches on the target pc with a
    `Switch`) returning all registers; function 0 is the root activation that returns `x0`.

  Covered BEAM instructions (`supInstr`): `label`, `func_info`, `int_code_end`, `move`,
  `jump`, `call`, `call_only`, `return`, `is_eq_exact`, `is_ne_exact`, `is_lt`, `is_ge`,
  `is_integer`, `is_atom`, `is_nil`, `is_tuple`, `is_nonempty_list`, `get_tuple_element`,
  `put_tuple2`, `get_list`, `get_hd`, `get_tl`, `put_list`, `gc_bif '+'/'-'/'*'`,
  `badmatch`, `case_end`, `raise`; x registers and immediate operands only.
-/
import BeamcProofs.Spec.MachSpec

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec

/-! ## Value ids -/

/-- Value ids per BEAM pc: `nx` registers, 4 temporaries, `nx` call results. -/
def W (nx : Nat) : Nat := 2 * nx + 4

/-- Value id of slot `i` at pc `pc`. -/
def rid (nx pc i : Nat) : Nat := pc * W nx + i

/-- Temporary `k < 4` at `pc`. -/
def tmp (nx pc k : Nat) : Nat := rid nx pc (nx + k)

/-- The register parameters of the block of `pc`. -/
def regs (nx pc : Nat) : List Nat := (List.range nx).map (rid nx pc)

/-- The call-result values of the call at `pc`. -/
def rets (nx pc : Nat) : List Nat := (List.range nx).map (fun i => rid nx pc (nx + 4 + i))

/-- The registers of `pc` with register `d` replaced by value `v`. -/
def regsWith (nx pc d v : Nat) : List Nat :=
  (List.range nx).map (fun i => if i = d then v else rid nx pc i)

/-- Two writes (`d1` first, then `d2`). -/
def regsWith2 (nx pc d1 v1 d2 v2 : Nat) : List Nat :=
  (List.range nx).map (fun i => if i = d2 then v2 else if i = d1 then v1 else rid nx pc i)

/-! ## Block layout of function 1 -/

def mainIdx (pc : Nat) : Nat := 3 * pc + 1
def aux1Idx (pc : Nat) : Nat := 3 * pc + 2
def aux2Idx (pc : Nat) : Nat := 3 * pc + 3

/-! ## Supported subset -/

def supSrc (nx : Nat) : Beam.Src → Bool
  | .reg (.x i) => decide (i < nx)
  | .int _ => true
  | .atom _ => true
  | .nil => true
  | _ => false

def supX (nx : Nat) : Beam.Reg → Bool
  | .x d => decide (d < nx)
  | .y _ => false

def isX (nx : Nat) : Beam.Src → Bool
  | .reg (.x i) => decide (i < nx)
  | _ => false

def supInstr (nx : Nat) : Beam.Instr → Bool
  | .label _ => true
  | .funcInfo _ _ _ => true
  | .intCodeEnd => true
  | .move s d => supSrc nx s && supX nx d
  | .jump _ => true
  | .call _ _ => true
  | .callOnly _ _ => true
  | .ret => true
  | .isEqExact _ a b => supSrc nx a && supSrc nx b
  | .isNeExact _ a b => supSrc nx a && supSrc nx b
  | .isLt _ a b => supSrc nx a && supSrc nx b
  | .isGe _ a b => supSrc nx a && supSrc nx b
  | .isInteger _ a => supSrc nx a
  | .isAtom _ a => supSrc nx a
  | .isNil _ a => supSrc nx a
  | .isTuple _ a => supSrc nx a
  | .isNonemptyList _ a => supSrc nx a
  | .getTupleElement a _ d => supSrc nx a && supX nx d
  | .putTuple2 d es => supX nx d && es.all (isX nx)
  | .getList a h t => supSrc nx a && supX nx h && supX nx t
  | .getHd a d => supSrc nx a && supX nx d
  | .getTl a d => supSrc nx a && supX nx d
  | .putList h t d => supSrc nx h && supSrc nx t && supX nx d
  | .add _ a b d => supSrc nx a && supSrc nx b && supX nx d
  | .sub _ a b d => supSrc nx a && supSrc nx b && supX nx d
  | .mul _ a b d => supSrc nx a && supSrc nx b && supX nx d
  | .badmatch a => supSrc nx a
  | .caseEnd a => supSrc nx a
  | .raise _ a => supSrc nx a
  | _ => false

/-- The code only uses the covered instructions (x registers below `nx`). -/
def Supported (nx : Nat) (code : Beam.Code) : Prop :=
  ∀ (pc : Nat) ins, code[pc]? = some ins → supInstr nx ins = true

/-! ## Operands -/

/-- The instruction materialising operand `s` in temporary `k` (a no-op for a register). -/
def srcIns (nx pc k : Nat) : Beam.Src → Ssa.Instr
  | .int n => .constSmall (tmp nx pc k) n
  | .atom a => .constAtom (tmp nx pc k) a
  | .nil => .constNil (tmp nx pc k)
  | _ => .heapCheck 0

/-- The value id holding operand `s` after `srcIns nx pc k s`. -/
def srcId (nx pc k : Nat) : Beam.Src → Nat
  | .reg (.x i) => rid nx pc i
  | _ => tmp nx pc k

/-! ## Primitive operations (the runtime BIF library used by the translation) -/

def opAdd : Nat := 0
def opSub : Nat := 1
def opMul : Nat := 2

/-- Type tests `is_integer`, `is_atom`, `is_nil`, `is_tuple`, `is_nonempty_list`. -/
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

/-- Bignum `+ - *` (any integers; anything else fails) and the type tests 3 .. 7. -/
def primSem : Ssa.PrimSem
  | 0, [.int a, .int b] => some (.ok [.int (a + b)])
  | 1, [.int a, .int b] => some (.ok [.int (a - b)])
  | 2, [.int a, .int b] => some (.ok [.int (a * b)])
  | 3, [v] => some (.ok [Val.ofBool (isIntV v)])
  | 4, [v] => some (.ok [Val.ofBool (isAtomV v)])
  | 5, [v] => some (.ok [Val.ofBool (isNilV v)])
  | 6, [v] => some (.ok [Val.ofBool (Beam.isTupleVal v)])
  | 7, [v] => some (.ok [Val.ofBool (isConsV v)])
  | _, _ => none

/-! ## Blocks -/

/-- Reduction point of an edge from `pc` to `t`: `RedsCheck 1` on a backward edge. -/
def gotoIns (pc t : Nat) : Ssa.Instr := if t ≤ pc then .redsCheck 1 else .heapCheck 0

/-- A block that takes the BEAM jump from `pc` to label `l` (registers read from the
environment of `pc`'s block). -/
def jumpBlk (nx : Nat) (code : Beam.Code) (pc l : Nat) (ps : List Nat) : Ssa.Block :=
  match Beam.findLabel code l with
  | some t => ⟨ps, [gotoIns pc t], .jump (mainIdx t) (regs nx pc)⟩
  | none => ⟨ps, [], .unreachable⟩

/-- `gc_bif` failure: `error:badarith` without a fail label, else the jump. -/
def arithFailBlk (nx : Nat) (code : Beam.Code) (pc f : Nat) : Ssa.Block :=
  if f = 0 then ⟨[], [.constAtom (tmp nx pc 3) atomBadarith], .raise .error (tmp nx pc 3)⟩
  else jumpBlk nx code pc f []

def stuckBlk (nx pc : Nat) : Ssa.Block := ⟨regs nx pc, [], .unreachable⟩

/-- Conditional test: `cond` computes the boolean in `tmp 2`; success continues at `pc+1`. -/
def testBlk (nx pc : Nat) (ins : List Ssa.Instr) (neg : Bool) : Ssa.Block :=
  if neg then ⟨regs nx pc, ins, .branch (tmp nx pc 2) (aux1Idx pc) [] (mainIdx (pc + 1)) (regs nx pc)⟩
  else ⟨regs nx pc, ins, .branch (tmp nx pc 2) (mainIdx (pc + 1)) (regs nx pc) (aux1Idx pc) []⟩

/-- Fixnum arithmetic with the overflow edge to `aux1`. -/
def arithMain (nx pc : Nat) (a b : Beam.Src) (d : Nat)
    (mk : Nat → Nat → Nat → Option Nat → Ssa.Instr) : Ssa.Block :=
  ⟨regs nx pc, [srcIns nx pc 0 a, srcIns nx pc 1 b,
      mk (tmp nx pc 2) (srcId nx pc 0 a) (srcId nx pc 1 b) (some (aux1Idx pc))],
    .jump (mainIdx (pc + 1)) (regsWith nx pc d (tmp nx pc 2))⟩

/-- The bignum slow path (`aux1`), failing to `aux2`. -/
def arithSlow (nx pc : Nat) (a b : Beam.Src) (d op : Nat) : Ssa.Block :=
  ⟨[], [.prim [tmp nx pc 2] op [srcId nx pc 0 a, srcId nx pc 1 b] (some (aux2Idx pc))],
    .jump (mainIdx (pc + 1)) (regsWith nx pc d (tmp nx pc 2))⟩

/-- Raise `error:{tag, a}`. -/
def raiseTagBlk (nx pc : Nat) (a : Beam.Src) (tag : Nat) : Ssa.Block :=
  ⟨regs nx pc, [srcIns nx pc 0 a, .constAtom (tmp nx pc 1) tag,
      .makeTuple (tmp nx pc 2) [tmp nx pc 1, srcId nx pc 0 a]],
    .raise .error (tmp nx pc 2)⟩

def tmpOf (nx pc : Nat) : Nat → Nat := tmp nx pc

/-- Pseudo pc of the entry dispatch block (its value ids). -/
def entryPc (code : Beam.Code) : Nat := code.size + 1

/-- The main block of `pc`. -/
def mainBlk (nx : Nat) (code : Beam.Code) (pc : Nat) : Ssa.Block :=
  match code[pc]? with
  | some (.label _) => ⟨regs nx pc, [], .jump (mainIdx (pc + 1)) (regs nx pc)⟩
  | some (.funcInfo _ _ _) =>
    ⟨regs nx pc, [.constAtom (tmp nx pc 2) atomFunctionClause], .raise .error (tmp nx pc 2)⟩
  | some (.move s (.x d)) =>
    ⟨regs nx pc, [srcIns nx pc 0 s], .jump (mainIdx (pc + 1)) (regsWith nx pc d (srcId nx pc 0 s))⟩
  | some (.jump l) => jumpBlk nx code pc l (regs nx pc)
  | some (.call _ l) =>
    match Beam.findLabel code l with
    | some t =>
      ⟨regs nx pc, [.constSmall (tmp nx pc 0) t,
          .callDirect (rets nx pc) 1 (regs nx pc ++ [tmp nx pc 0]) none],
        .jump (mainIdx (pc + 1)) (rets nx pc)⟩
    | none => stuckBlk nx pc
  | some (.callOnly _ l) =>
    match Beam.findLabel code l with
    | some t =>
      ⟨regs nx pc, [.constSmall (tmp nx pc 0) t], .tailCallDirect 1 (regs nx pc ++ [tmp nx pc 0])⟩
    | none => stuckBlk nx pc
  | some .ret => ⟨regs nx pc, [], .ret (regs nx pc)⟩
  | some (.isEqExact _ a b) =>
    testBlk nx pc [srcIns nx pc 0 a, srcIns nx pc 1 b,
      .cmpEq (tmp nx pc 2) (srcId nx pc 0 a) (srcId nx pc 1 b)] false
  | some (.isNeExact _ a b) =>
    testBlk nx pc [srcIns nx pc 0 a, srcIns nx pc 1 b,
      .cmpEq (tmp nx pc 2) (srcId nx pc 0 a) (srcId nx pc 1 b)] true
  | some (.isLt _ a b) =>
    testBlk nx pc [srcIns nx pc 0 a, srcIns nx pc 1 b,
      .cmpLt (tmp nx pc 2) (srcId nx pc 0 a) (srcId nx pc 1 b)] false
  | some (.isGe _ a b) =>
    testBlk nx pc [srcIns nx pc 0 a, srcIns nx pc 1 b,
      .cmpLt (tmp nx pc 2) (srcId nx pc 0 a) (srcId nx pc 1 b)] true
  | some (.isInteger _ a) =>
    testBlk nx pc [srcIns nx pc 0 a, .prim [tmp nx pc 2] 3 [srcId nx pc 0 a] none] false
  | some (.isAtom _ a) =>
    testBlk nx pc [srcIns nx pc 0 a, .prim [tmp nx pc 2] 4 [srcId nx pc 0 a] none] false
  | some (.isNil _ a) =>
    testBlk nx pc [srcIns nx pc 0 a, .prim [tmp nx pc 2] 5 [srcId nx pc 0 a] none] false
  | some (.isTuple _ a) =>
    testBlk nx pc [srcIns nx pc 0 a, .prim [tmp nx pc 2] 6 [srcId nx pc 0 a] none] false
  | some (.isNonemptyList _ a) =>
    testBlk nx pc [srcIns nx pc 0 a, .prim [tmp nx pc 2] 7 [srcId nx pc 0 a] none] false
  | some (.getTupleElement a i (.x d)) =>
    ⟨regs nx pc, [srcIns nx pc 0 a, .tupleGet (tmp nx pc 2) (srcId nx pc 0 a) i],
      .jump (mainIdx (pc + 1)) (regsWith nx pc d (tmp nx pc 2))⟩
  | some (.putTuple2 (.x d) es) =>
    ⟨regs nx pc, [.makeTuple (tmp nx pc 2) (es.map (srcId nx pc 0))],
      .jump (mainIdx (pc + 1)) (regsWith nx pc d (tmp nx pc 2))⟩
  | some (.getList a (.x h) (.x t)) =>
    ⟨regs nx pc, [srcIns nx pc 0 a, .consHead (tmp nx pc 1) (srcId nx pc 0 a),
        .consTail (tmp nx pc 2) (srcId nx pc 0 a)],
      .jump (mainIdx (pc + 1)) (regsWith2 nx pc h (tmp nx pc 1) t (tmp nx pc 2))⟩
  | some (.getHd a (.x d)) =>
    ⟨regs nx pc, [srcIns nx pc 0 a, .consHead (tmp nx pc 2) (srcId nx pc 0 a)],
      .jump (mainIdx (pc + 1)) (regsWith nx pc d (tmp nx pc 2))⟩
  | some (.getTl a (.x d)) =>
    ⟨regs nx pc, [srcIns nx pc 0 a, .consTail (tmp nx pc 2) (srcId nx pc 0 a)],
      .jump (mainIdx (pc + 1)) (regsWith nx pc d (tmp nx pc 2))⟩
  | some (.putList h t (.x d)) =>
    ⟨regs nx pc, [srcIns nx pc 0 h, srcIns nx pc 1 t,
        .makeCons (tmp nx pc 2) (srcId nx pc 0 h) (srcId nx pc 1 t)],
      .jump (mainIdx (pc + 1)) (regsWith nx pc d (tmp nx pc 2))⟩
  | some (.add _ a b (.x d)) => arithMain nx pc a b d .add
  | some (.sub _ a b (.x d)) => arithMain nx pc a b d .sub
  | some (.mul _ a b (.x d)) => arithMain nx pc a b d .mul
  | some (.badmatch a) => raiseTagBlk nx pc a atomBadmatch
  | some (.caseEnd a) => raiseTagBlk nx pc a atomCaseClause
  | some (.raise c a) => ⟨regs nx pc, [srcIns nx pc 0 a], .raise c (srcId nx pc 0 a)⟩
  | _ => stuckBlk nx pc

/-- The first side block of `pc`: bignum slow path or test failure edge. -/
def aux1Blk (nx : Nat) (code : Beam.Code) (pc : Nat) : Ssa.Block :=
  match code[pc]? with
  | some (.add _ a b (.x d)) => arithSlow nx pc a b d opAdd
  | some (.sub _ a b (.x d)) => arithSlow nx pc a b d opSub
  | some (.mul _ a b (.x d)) => arithSlow nx pc a b d opMul
  | some (.isEqExact f _ _) | some (.isNeExact f _ _) | some (.isLt f _ _)
  | some (.isGe f _ _) | some (.isInteger f _) | some (.isAtom f _) | some (.isNil f _)
  | some (.isTuple f _) | some (.isNonemptyList f _) => jumpBlk nx code pc f []
  | _ => ⟨[], [], .unreachable⟩

/-- The second side block of `pc`: `gc_bif` failure. -/
def aux2Blk (nx : Nat) (code : Beam.Code) (pc : Nat) : Ssa.Block :=
  match code[pc]? with
  | some (.add f _ _ _) | some (.sub f _ _ _) | some (.mul f _ _ _) => arithFailBlk nx code pc f
  | _ => ⟨[], [], .unreachable⟩

/-- Entry of function 1: charge the call's reduction, then dispatch on the target pc. -/
def dispatchBlk (nx : Nat) (code : Beam.Code) : Ssa.Block :=
  let e := entryPc code
  ⟨regs nx e ++ [tmp nx e 0], [.redsCheck 1],
    .switch (tmp nx e 0)
      ((List.range code.size).map fun (t : Nat) => (Ssa.SwitchKey.small (t : Int), mainIdx t, regs nx e))
      (mainIdx 0) (regs nx e)⟩

/-- Block `i` of function 1. -/
def blockAt (nx : Nat) (code : Beam.Code) (i : Nat) : Ssa.Block :=
  if i = 0 then dispatchBlk nx code
  else if (i - 1) % 3 = 0 then mainBlk nx code ((i - 1) / 3)
  else if (i - 1) % 3 = 1 then aux1Blk nx code ((i - 1) / 3)
  else aux2Blk nx code ((i - 1) / 3)

/-- Number of blocks of function 1 (blocks for pcs `0 .. code.size`). -/
def nBlocks (code : Beam.Code) : Nat := 3 * code.size + 4

def bodyFunc (nx : Nat) (code : Beam.Code) : Ssa.Func :=
  ⟨Array.ofFn (n := nBlocks code) fun i => blockAt nx code i.val⟩

/-- Root activation: calls function 1 and returns its `x0`. -/
def rootBlk (nx : Nat) : Ssa.Block := ⟨[], [.callDirect (List.range nx) 1 [] none], .ret [0]⟩

def rootFunc (nx : Nat) : Ssa.Func := ⟨#[rootBlk nx]⟩

/-- **The translated program.** -/
def prog (nx : Nat) (code : Beam.Code) : Ssa.Program :=
  { funcs := #[rootFunc nx, bodyFunc nx code], primSem := primSem }

/-! ## Simulation relation -/

/-- SSA call stack ↔ BEAM return points: one `CallDirect` frame per BEAM continuation, then
the root frame. -/
inductive StackRel (nx : Nat) (code : Beam.Code) : List Beam.Cont → List Ssa.Frame → Prop where
  | root (fr : Ssa.Frame) : fr.func = 0 → fr.block = 0 → fr.ip = 1 → fr.dsts = List.range nx →
      fr.exc = none → StackRel nx code [] [fr]
  | call (c : Beam.Cont) (cs : List Beam.Cont) (fr : Ssa.Frame) (frs : List Ssa.Frame)
      (p a l t : Nat) : c.pc = p + 1 → code[p]? = some (.call a l) →
      Beam.findLabel code l = some t → fr.func = 1 → fr.block = mainIdx p → fr.ip = 2 →
      fr.dsts = rets nx p → fr.exc = none → StackRel nx code cs frs →
      StackRel nx code (c :: cs) (fr :: frs)

/-- `Rel nx code s q`: the BEAM state `s` is at the start of the main block of its pc, with
the same reductions, every defined x register equal to the SSA value of its block parameter,
and matching call stacks (y-register frames are outside the subset). -/
structure Rel (nx : Nat) (code : Beam.Code) (s : Beam.State) (q : Ssa.State) : Prop where
  frames : s.frames = []
  func : q.func = 1
  block : q.block = mainIdx s.pc
  ip : q.ip = 0
  vals : ∃ f : Nat → Val, (∀ i < nx, q.env (rid nx s.pc i) = some (f i)) ∧
    (∀ i < nx, ∀ w, s.xs i = some w → w = f i)
  reds : q.reds = s.reds
  stack : StackRel nx code s.conts q.stack

end BeamcProofs.Sim.BeamToSsa

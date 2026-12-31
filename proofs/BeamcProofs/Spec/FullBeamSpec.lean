import BeamcProofs.Spec.FullMachine

namespace BeamcProofs.Spec.FullBeam

open FullMachine

inductive Src where
  | reg (slot : Nat)
  | lit (value : FullVal)
  deriving Repr

def Src.read (regs : RegFile) : Src → Option FullVal
  | .reg slot => regs slot
  | .lit value => some value

/-- Decoded instructions after resolving labels and lifting encoded size operands.
Primitive failure either branches to an instruction offset or raises an exception. -/
inductive Instr where
  | exec (op : Prim) (args : List Src) (dsts : List Nat) (fail : Option Nat := none)
  | jump (target : Nat)
  | tryEnter (slot target : Nat)
  | tryEnd (slot : Nat)
  | tryCase (slot : Nat)
  | tryCaseEnd (arg : Src)
  | catchEnter (slot target : Nat)
  | catchEnd (slot : Nat)
  | raise (cls : ExcClass) (reason stacktrace : Src)
  | callLocal (target : Nat) (args : List Src) (mode : CallMode)
  | callExt (modAtom funAtom : Nat) (args : List Src) (mode : CallMode)
  | callFun (funArg : Src) (args : List Src) (mode : CallMode)
  | apply (modArg funArg : Src) (args : List Src) (mode : CallMode)
  | waitTimeout (resume : Nat) (timeout : Src)
  /-- `wait` 25: wait without a timeout (`infinity`). It has no timeout operand, so it does not
  name the `infinity` atom of the program's atom table; the runtime's own one is meant. -/
  | wait (resume : Nat)
  | redsCheck (cost : Nat)
  | ret (val : Src)
  /-- `nif_start` of the `-nifs` stub `M:F/A` (opcode 179), with the stub's arguments
  `x0 .. x(A-1)`: the loaded NIF's call if one is loaded (`nifCall`), else inert. -/
  | nifStart (modAtom funAtom : Nat) (args : List Src)
  deriving Repr

structure Program where
  code : Nat → Array Instr
  exports : Exports
  atomTable : List String := []
  funs : FunEntries := fun _ _ => none

def exec (runtime : Runtime World) (p : Program) (s : State World) :
    Instr → TracedStep (State World)
  | .exec op args dsts fail =>
    match args.mapM (Src.read s.frame.regs) with
    | none => .stuck
    | some values =>
      match op.eval runtime s.currentModule s.process values with
      | .malformed => .stuck
      | .values results process tr =>
        match s.frame.regs.writeMany dsts results with
        | none => .stuck
        | some regs => .next tr { s.advance.withRegs regs with process }
      | .failed exc process tr =>
        let next := { s with process }
        TracedStep.prepend tr <| match fail with
        | some pc => jump runtime next pc
        | none => next.raise exc
  | .jump pc => jump runtime s pc
  | .tryEnter slot target => pushHandler s slot target .tryHandler
  | .tryEnd slot => tryEnd s slot
  | .tryCase slot => tryCase s slot
  | .tryCaseEnd arg =>
    match arg.read s.frame.regs with
    | some value => tryCaseEnd runtime s value
    | none => .stuck
  | .catchEnter slot target => pushHandler s slot target .catchHandler
  | .catchEnd slot => catchEnd runtime s slot
  | .raise cls reason stacktrace =>
    match reason.read s.frame.regs, stacktrace.read s.frame.regs with
    | some reason, some stacktrace => s.raise ⟨cls, reason, stacktrace⟩
    | _, _ => .stuck
  | .callLocal target args mode =>
    match args.mapM (Src.read s.frame.regs) with
    | some values => FullMachine.callLocal runtime s target values mode
    | none => .stuck
  | .callExt modAtom funAtom args mode =>
    match args.mapM (Src.read s.frame.regs) with
    | some values => callExt runtime p.exports p.funs s modAtom funAtom values mode
    | none => .stuck
  | .callFun funArg args mode =>
    match funArg.read s.frame.regs, args.mapM (Src.read s.frame.regs) with
    | some funVal, some values => callFun runtime p.exports p.funs s funVal values mode
    | _, _ => .stuck
  | .apply modArg funArg args mode =>
    match modArg.read s.frame.regs, funArg.read s.frame.regs, args.mapM (Src.read s.frame.regs) with
    | some modVal, some funVal, some values => apply runtime p.exports p.funs s modVal funVal values mode
    | _, _, _ => .stuck
  | .waitTimeout resume timeout =>
    match timeout.read s.frame.regs with
    | some val => waitTimeout runtime s resume val
    | none => .stuck
  | .wait resume => waitTimeout runtime s resume (.atom runtime.infinityAtom)
  | .redsCheck cost =>
    let (tr, next) := s.charge runtime cost
    .next tr next.advance
  | .ret arg =>
    match arg.read s.frame.regs with
    | some val => returnValue s val
    | none => .stuck
  | .nifStart modAtom funAtom args =>
    if nifLoadedAt runtime s.process.world (.atom modAtom) (.atom funAtom) (.int args.length) then
      -- A stub's `nif_start` opens its function: no handler is installed in the frame yet.
      if s.frame.handlers.isEmpty then
        match nifTarget (.atom modAtom) (.atom funAtom), args.mapM (Src.read s.frame.regs) with
        | some (modAtom, funAtom), some values => nifCall runtime s modAtom funAtom values
        | _, _ => .stuck
      else .stuck
    else .next [] s.advance

def step (runtime : Runtime World) (p : Program) (s : State World) : TracedStep (State World) :=
  match (p.code s.currentModule)[s.frame.point.pc]? with
  | none => .stuck
  | some ins => exec runtime p s ins

end BeamcProofs.Spec.FullBeam

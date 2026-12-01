import BeamcProofs.Spec.FullMachine

namespace BeamcProofs.Spec.FullSsa

open FullMachine

/-- The reference blocks use block parameters for all register slots. Value id zero
is reserved; ids starting at one are parameters. The values produced by the
primitive are separate local definitions, ordered by their result index. -/
inductive Operand where
  | param (id : Nat)
  | constant (value : FullVal)
  deriving Repr

def Operand.read (params : RegFile) : Operand → Option FullVal
  | .param 0 => none
  | .param (slot + 1) => params slot
  | .constant value => some value

/-- On a success edge the primitive results replace selected slots in the target
block parameter vector. All other parameters are forwarded. -/
structure PrimBlock where
  op : Prim
  args : List Operand
  replacements : List Nat
  failBlock : Option Nat
  deriving Repr

/-- The operands of an edge are read together before its parameter
replacements are installed. -/
structure Edge where
  target : Nat
  arguments : List (Nat × Operand) := []
  deriving Repr

inductive Term where
  | branch (target : Nat)
  | condBr (condition : Operand) (yes no : Edge)
  | installHandler (slot target : Nat) (kind : HandlerKind)
  | removeTry (slot : Nat)
  | landingPad (slot : Nat)
  | raiseTryClause (operand : Operand)
  | finishCatch (slot : Nat)
  | throwException (cls : ExcClass) (reason stacktrace : Operand)
  | callDirect (target : Nat) (args : List Operand) (mode : CallMode)
  | reenterLocal (target : Nat) (args : List Operand)
  | callWorker (target : Nat) (params : List CallRep) (args : List Operand) (mode : CallMode)
  | callImport (modAtom funAtom : Nat) (args : List Operand) (mode : CallMode)
  | callClosure (funOperand : Operand) (args : List Operand) (mode : CallMode)
  | callApply (modOperand funOperand : Operand) (args : List Operand) (mode : CallMode)
  | recvWait (resume : Nat) (timeout : Operand)
  | checkReductions (cost : Nat)
  | ret (operand : Operand)
  | retMany (operands : List Operand)
  deriving Repr

inductive Block where
  | prim (body : PrimBlock)
  | control (term : Term)
  deriving Repr

structure Program where
  blocks : Nat → Array Block
  exports : Exports
  atomTable : List String := []
  funs : FunEntries := fun _ _ => none

/-- Caller-sensitive runtime dispatch must use the loader names from the
same linked atom namespace as the compiler. -/
def Program.LoaderAtomsAgree (p : Program) (atoms : CallerSensitiveAtoms) : Prop :=
  p.atomTable[atoms.erlang]? = some "erlang" ∧
    p.atomTable[atoms.loadNif]? = some "load_nif"

/-- A linked program and its oracle agree on the caller-sensitive builtin.
A reference fragment without names can still run, with cross-module copying
of BIF operations disabled. -/
def Program.RuntimeLinked (p : Program) (runtime : Runtime World) : Prop :=
  p.atomTable = [] ∨ p.LoaderAtomsAgree runtime.atoms

theorem Program.runtimeLinked_of_atoms {p q : Program} {runtime : Runtime World}
    (atoms : q.atomTable = p.atomTable) (linked : p.RuntimeLinked runtime) :
    q.RuntimeLinked runtime := by
  simpa only [Program.RuntimeLinked, Program.LoaderAtomsAgree, atoms] using linked

/-- Bind fresh local definitions to the next block's parameter slots. RHS values
were all evaluated in the previous block; updating the parameter vector can't
change any operand that this primitive reads. -/
def bindResults (params : RegFile) (replacements : List Nat) (defs : List FullVal) :
    Option RegFile :=
  if replacements.length = defs.length then
    some ((replacements.zip defs).foldl (fun vector (slot, value) => vector.write slot value) params)
  else none

def execPrim (runtime : Runtime World) (s : State World) (block : PrimBlock) :
    TracedStep (State World) :=
  match block.args.mapM (Operand.read s.frame.regs) with
  | none => .stuck
  | some args =>
    match block.op.eval runtime s.currentModule s.process args with
    | .malformed => .stuck
    | .values defs process tr =>
      let next := { s with process }
      match bindResults next.frame.regs block.replacements defs with
      | some params => .next tr (next.advance.withRegs params)
      | none => .stuck
    | .failed exception process tr =>
      let next := { s with process }
      let transition := match block.failBlock with
        | some target => jump runtime next target
        | none => next.raise exception
      transition.prepend tr

def execEdge (runtime : Runtime World) (s : State World) (edge : Edge) :
    TracedStep (State World) :=
  match edge.arguments.mapM (fun (dst, operand) =>
      (operand.read s.frame.regs).map (dst, ·)) with
  | none => .stuck
  | some args =>
    let regs := args.foldl (fun regs (dst, value) => regs.write dst value) s.frame.regs
    jump runtime (s.withRegs regs) edge.target

def execTerm (runtime : Runtime World) (p : Program) (s : State World) :
    Term → TracedStep (State World)
  | .branch target => jump runtime s target
  | .condBr condition yes no =>
    match condition.read s.frame.regs with
    | some (.bool value) => execEdge runtime s (if value then yes else no)
    | _ => .stuck
  | .installHandler slot target kind => pushHandler s slot target kind
  | .removeTry slot => tryEnd s slot
  | .landingPad slot => tryCase s slot
  | .raiseTryClause operand =>
    match operand.read s.frame.regs with
    | some value => tryCaseEnd runtime s value
    | none => .stuck
  | .finishCatch slot => catchEnd runtime s slot
  | .throwException cls reason stacktrace =>
    match reason.read s.frame.regs, stacktrace.read s.frame.regs with
    | some reason, some stacktrace => s.raise ⟨cls, reason, stacktrace⟩
    | _, _ => .stuck
  | .callDirect target args mode =>
    match args.mapM (Operand.read s.frame.regs) with
    | some values => callLocal runtime s target values mode
    | none => .stuck
  | .reenterLocal target args =>
    match args.mapM (Operand.read s.frame.regs) with
    | none => .stuck
    | some values =>
      let (trace, next) := s.charge runtime 1
      let frame : Frame := ⟨⟨s.currentModule, target⟩, fun slot => values[slot]?, [], none⟩
      .next trace { next with frame }
  | .callWorker target params args mode =>
    match args.mapM (Operand.read s.frame.regs) with
    | some values =>
      if CallRep.acceptsAll params values then callLocal runtime s target values mode else .stuck
    | none => .stuck
  | .callImport modAtom funAtom args mode =>
    match args.mapM (Operand.read s.frame.regs) with
    | some values => callExt runtime p.exports s modAtom funAtom values mode
    | none => .stuck
  | .callClosure funOperand args mode =>
    match funOperand.read s.frame.regs, args.mapM (Operand.read s.frame.regs) with
    | some funVal, some values => callFun runtime p.exports p.funs s funVal values mode
    | _, _ => .stuck
  | .callApply modOperand funOperand args mode =>
    match modOperand.read s.frame.regs, funOperand.read s.frame.regs,
          args.mapM (Operand.read s.frame.regs) with
    | some modVal, some funVal, some values => apply runtime p.exports s modVal funVal values mode
    | _, _, _ => .stuck
  | .recvWait resume timeout =>
    match timeout.read s.frame.regs with
    | some val => waitTimeout runtime s resume val
    | none => .stuck
  | .checkReductions cost =>
    let (tr, next) := s.charge runtime cost
    .next tr next.advance
  | .ret operand =>
    match operand.read s.frame.regs with
    | some val => returnValue s val
    | none => .stuck
  | .retMany operands =>
    match operands.mapM (Operand.read s.frame.regs) with
    | some values => returnValues s values
    | none => .stuck

def exec (runtime : Runtime World) (p : Program) (s : State World) :
    Block → TracedStep (State World)
  | .prim block => execPrim runtime s block
  | .control term => execTerm runtime p s term

def step (runtime : Runtime World) (p : Program) (s : State World) : TracedStep (State World) :=
  match (p.blocks s.currentModule)[s.frame.point.pc]? with
  | none => .stuck
  | some block => exec runtime p s block

end BeamcProofs.Spec.FullSsa

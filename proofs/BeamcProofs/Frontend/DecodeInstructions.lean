import BeamcProofs.Frontend.DecodeValues

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std beamc_core beam
open Spec FullMachine

set_option maxHeartbeats 2500000

structure Context where
  link : Linkage
  module : BeamModule
  modAtom : Nat
  literals : List (Option FullVal)
  offsets : Array Nat

def Context.src (ctx : Context) := source ctx.link ctx.module ctx.literals

def Context.atom (ctx : Context) : BeamArg → Option Nat
  | .Atom i => atomId ctx.link ctx.module i.val
  | _ => none

def Context.pc (ctx : Context) (label : Nat) : Option Nat := do
  let index ← target ctx.module label
  ctx.offsets[index]?

def Context.jumpTarget (ctx : Context) : BeamArg → Option Nat
  | .Label v => if v.val = 0 then none else ctx.pc v.val
  | _ => none

def Context.failTarget (ctx : Context) : BeamArg → Option (Option Nat)
  | .Label v => if v.val = 0 then some none else (ctx.pc v.val).map some
  | _ => none

private def arguments (arity : Nat) : Option (List FullBeam.Src) :=
  if arity ≤ 255 then some ((List.range arity).map FullBeam.Src.reg) else none

def Context.import (ctx : Context) (i : Nat) : Option (Nat × Nat × Nat) := do
  let e ← ctx.module.imports.val[i]?
  return (← atomId ctx.link ctx.module e.mod_atom.val,
    ← atomId ctx.link ctx.module e.fun_atom.val, e.arity.val)

private def arithmetic (modName funName : String) : Option Prim :=
  if modName != "erlang" then none
  else match funName with
    | "+" => some .add
    | "-" => some .sub
    | "*" => some .mul
    | _ => none

def lowerBif (ctx : Context) (fail : Option Nat) (i : U64)
    (args : List BeamArg) (dst : BeamArg) : Option FullBeam.Instr := do
  let (modAtom, funAtom, arity) ← ctx.import i.val
  if args.length ≠ arity then none else
    let modName ← ctx.link.names[modAtom]?
    let funName ← ctx.link.names[funAtom]?
    let op := if arity = 2 then (arithmetic modName funName).getD (.callBif modAtom funAtom)
              else .callBif modAtom funAtom
    return .exec op (← args.mapM ctx.src) [← register dst] fail

private def callExt (ctx : Context) (arity index : U64) (mode : CallMode) :
    Option FullBeam.Instr := do
  let (modAtom, funAtom, expected) ← ctx.import index.val
  if arity.val ≠ expected then none else
    return .callExt modAtom funAtom (← arguments expected) mode

private def pairs : List α → Option (List (α × α))
  | [] => some []
  | key :: value :: rest => (pairs rest).map ((key, value) :: ·)
  | [_] => none

private def inert (pc : Nat) : FullBeam.Instr := .jump (pc + 1)

private def bitsFlags (ctx : Context) : BeamArg → Option (Endian × Bool)
  | .Unsigned flags =>
    if flags.val &&& 6 = flags.val then
      some (if flags.val.testBit 1 then .little else .big, flags.val.testBit 2)
    else none
  | .Nil => some (.big, false)
  | .LiteralRef i => do
    let flags ← ctx.literals[i.val]?.join
    let rec go : FullVal → Option (Endian × Bool)
      | .nil => some (.big, false)
      | .cons (.atom a) rest => do
        let (endian, signed) ← go rest
        match ctx.link.names[a]? with
        | some "little" => some (.little, signed)
        | some "signed" => some (endian, true)
        | some "big" | some "unsigned" => some (endian, signed)
        | _ => none
      | _ => none
    go flags
  | _ => none

private def lowerBits (ctx : Context) (op : Nat) (args : List BeamArg) : Option FullBeam.Instr :=
  match op, args with
  | 166, [fail, src, .Unsigned _, dst] => do
    return .exec .bsStartMatch [← ctx.src src] [← register dst] (← ctx.failTarget fail)
  | 170, [fail, .Unsigned _, src, dst] => do
    let fail ← match fail with
      | .Atom i => if ctx.module.atoms.val[i.val]? = some "no_fail" then some none else none
      | _ => ctx.failTarget fail
    return .exec .bsStartMatch [← ctx.src src] [← register dst] fail
  | 117, [fail, ctxArg, .Unsigned _, size, .Unsigned unit, flags, dst] => do
    let (endian, signed) ← bitsFlags ctx flags
    return .exec (.bsGetInteger unit.val endian signed)
      [← ctx.src ctxArg, ← ctx.src size] [← register dst] (← ctx.failTarget fail)
  | 119, [fail, ctxArg, .Unsigned _, size, .Unsigned unit, flags, dst] => do
    let _ ← bitsFlags ctx flags
    return .exec (.bsGetBinary unit.val)
      [← ctx.src ctxArg, ← ctx.src size] [← register dst] (← ctx.failTarget fail)
  | 120, [fail, ctxArg, size, .Unsigned unit, flags] => do
    let _ ← bitsFlags ctx flags
    return .exec (.bsSkip unit.val) [← ctx.src ctxArg, ← ctx.src size] [] (← ctx.failTarget fail)
  | 121, [fail, ctxArg, .Unsigned width] => do
    return .exec (.bsEnsure width.val none) [← ctx.src ctxArg] [] (← ctx.failTarget fail)
  | 131, [fail, ctxArg, .Unsigned unit] => do
    return .exec (.bsEnsure 0 (some unit.val)) [← ctx.src ctxArg] [] (← ctx.failTarget fail)
  | 167, [ctxArg, dst, .Unsigned _] => do
    return .exec .bsGetPosition [← ctx.src ctxArg] [← register dst]
  | 168, [ctxArg, pos] => do
    return .exec .bsSetPosition [← ctx.src ctxArg, ← ctx.src pos] []
  | _, _ => none

def Context.recordLayout (ctx : Context) (arg : BeamArg) : Option RecordLayout := do
  let nameAtom ← match arg with
    | .Atom i =>
      if ctx.module.atoms.val[i.val]? = some "_" then none else ctx.atom arg
    | .LiteralRef i => do
      let .tuple [.atom owner, .atom recordAtom] ← ctx.literals[i.val]?.join | none
      if owner = ctx.modAtom then some recordAtom else none
    | _ => none
  let record ← ctx.module.records.val.find? fun r =>
    atomId ctx.link ctx.module r.name_atom.val == some nameAtom
  let defaults ← (record.field_atoms.val.zip record.field_defaults.val).mapM
    fun (key, value) => do
      let field ← atomId ctx.link ctx.module key.val
      let value ← match value with
        | none => some (.atom atomUndefined)
        | some value => immediate ctx.link ctx.module ctx.literals value
      return (field, value)
  return ⟨ctx.modAtom, nameAtom, if record.exported then .exportedFields else .privateFields,
    defaults⟩

private def lowerStructured (ctx : Context) (op : Nat) (args : List BeamArg) :
    Option FullBeam.Instr :=
  match op, args with
  | 154, [fail, map, dst, .Unsigned _, .List changes]
  | 155, [fail, map, dst, .Unsigned _, .List changes] => do
    let _ ← pairs changes.val
    return .exec (if op = 154 then .putMapAssoc else .putMapExact)
      ((← ctx.src map) :: (← changes.val.mapM ctx.src)) [← register dst] (← ctx.failTarget fail)
  | 157, [fail, map, .List keys] => do
    return .exec .hasMapFields ((← ctx.src map) :: (← keys.val.mapM ctx.src))
      [] (← ctx.failTarget fail)
  | 158, [fail, map, .List fields] => do
    let fields ← pairs fields.val
    return .exec .getMapElements ((← ctx.src map) :: (← fields.mapM (ctx.src ∘ Prod.fst)))
      (← fields.mapM (register ∘ Prod.snd)) (← ctx.failTarget fail)
  | 188, [fail, record, .List fields] => do
    let fields ← pairs fields.val
    return .exec (.getRecordElements (← fields.mapM (ctx.atom ∘ Prod.fst)))
      [← ctx.src record] (← fields.mapM (register ∘ Prod.snd)) (← ctx.failTarget fail)
  | 189, [fail, id, record, dst, .Unsigned _, .List fields] => do
    let layout ← ctx.recordLayout id
    let fields ← pairs fields.val
    let keys ← fields.mapM (ctx.atom ∘ Prod.fst)
    let values ← fields.mapM (ctx.src ∘ Prod.snd)
    let dst ← register dst
    let fail ← ctx.failTarget fail
    match record with
    | .Nil => pure (.exec (.putRecord layout true keys) values [dst] fail)
    | _ => pure (.exec (.putRecord layout false keys) ((← ctx.src record) :: values) [dst] fail)
  | 181, [.Atom _, .Unsigned size, record, dst, .List updates] => do
    let updates ← pairs updates.val
    let indices ← updates.mapM fun (index, _) =>
      match index with
      | .Unsigned i => if 0 < i.val ∧ i.val ≤ size.val then some (i.val - 1) else none
      | _ => none
    return .exec (.updateRecord size.val indices)
      ((← ctx.src record) :: (← updates.mapM (ctx.src ∘ Prod.snd))) [← register dst]
  | _, _ => none

private def lowerSingle (ctx : Context) (pc op : Nat) (args : List BeamArg) :
    Option FullBeam.Instr :=
  match op, args with
  | 1, [.Unsigned _] => some (inert pc)
  -- The reference machine stores Y slots in its frame. Frame management is
  -- implicit in calls and returns, while instructions still use separate Y slots.
  | 12, [.Unsigned _, .Unsigned _] | 18, [.Unsigned _] => some (inert pc)
  | 153, [_] | 183, [_, _] | 184, [_, _, _, _] => some (inert pc)
  | 2, [.Atom _, .Atom _, .Unsigned _] =>             -- func_info
    some (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil))
  | 3, [] => some (inert pc)                          -- int_code_end, beyond final instruction
  | 7, [.Unsigned n, .Unsigned i] => callExt ctx n i (.keep 0)
  | 8, [.Unsigned n, .Unsigned i, .Unsigned _] => callExt ctx n i .tail
  | 78, [.Unsigned n, .Unsigned i] => callExt ctx n i .tail
  | 9, [.Unsigned i, dst] => lowerBif ctx none i [] dst
  | 10, [fail, .Unsigned i, a, dst] => do
    lowerBif ctx (← ctx.failTarget fail) i [a] dst
  | 11, [fail, .Unsigned i, a, b, dst] => do
    lowerBif ctx (← ctx.failTarget fail) i [a, b] dst
  | 185, [fail, .Unsigned i, a, b, c, dst] => do
    lowerBif ctx (← ctx.failTarget fail) i [a, b, c] dst
  | 124, [fail, .Unsigned _, .Unsigned i, a, dst] => do
    lowerBif ctx (← ctx.failTarget fail) i [a] dst
  | 125, [fail, .Unsigned _, .Unsigned i, a, b, dst] => do
    lowerBif ctx (← ctx.failTarget fail) i [a, b] dst
  | 152, [fail, .Unsigned _, .Unsigned i, a, b, c, dst] => do
    lowerBif ctx (← ctx.failTarget fail) i [a, b, c] dst
  | 16, [.Unsigned words, .Unsigned _] =>
    some (.exec (.gcSafepoint words.val) [] [])
  | 17, [dst] => do
    return .exec .move [.lit .nil] [← register dst]
  | 19, [] => some (.ret (.reg 0))
  | 20, [] => some (.exec .send [.reg 0, .reg 1] [0])
  | 21, [] => some (.exec .removeMessage [] [])
  | 23, [fail, dst] => do
    return .exec .loopRec [] [← register dst] (some (← ctx.jumpTarget fail))
  | 25, [resume] => do
    return .waitTimeout (← ctx.jumpTarget resume) (.lit (.atom (← ctx.link.names.idxOf? "infinity")))
  | 26, [resume, duration] => do
    return .waitTimeout (← ctx.jumpTarget resume) (← ctx.src duration)
  | 43, [fail, a, b] => do
    return .exec .requireExact [← ctx.src a, ← ctx.src b] [] (← ctx.failTarget fail)
  | 61, [target] => return .jump (← ctx.jumpTarget target)
  | 62, [slot, target] => return .catchEnter (← register slot) (← ctx.jumpTarget target)
  | 63, [slot] => return .catchEnd (← register slot)
  | 64, [src, dst] => return .exec .move [← ctx.src src] [← register dst]
  | 75, [.Unsigned n] => return .callFun (.reg n.val) (← arguments n.val) (.keep 0)
  | 104, [slot, target] => return .tryEnter (← register slot) (← ctx.jumpTarget target)
  | 105, [slot] => return .tryEnd (← register slot)
  | 106, [slot] => return .tryCase (← register slot)
  | 107, [arg] => return .tryCaseEnd (← ctx.src arg)
  | 112, [.Unsigned n] =>
    return .apply (.reg n.val) (.reg (n.val + 1)) (← arguments n.val) (.keep 0)
  | 113, [.Unsigned n, .Unsigned _] =>
    return .apply (.reg n.val) (.reg (n.val + 1)) (← arguments n.val) .tail
  | 171, [.Unsigned index, dst, .List captured] => do
    let f ← ctx.module.funs.val[index.val]?
    if captured.length ≠ f.num_free.val then none else
      let entry ← ctx.pc f.label.val
      let funRef := FunRef.local ctx.modAtom entry (f.arity.val - f.num_free.val)
      return .exec (.makeFun funRef) (← captured.val.mapM ctx.src) [← register dst]
  | 173, [marker, reference] => do
    return .exec .recvMarkerBind [← ctx.src marker, ← ctx.src reference] []
  | 174, [reference] => return .exec .recvMarkerClear [← ctx.src reference] []
  | 175, [dst] => return .exec .recvMarkerReserve [] [← register dst]
  | 176, [reference] => return .exec .recvMarkerUse [← ctx.src reference] []
  | 178, [_, .Unsigned n, f] => return .callFun (← ctx.src f) (← arguments n.val) (.keep 0)
  | _, _ => lowerBits ctx op args <|> lowerStructured ctx op args

/-- `loop_rec_end` advances the mailbox cursor and then jumps. Its two
operations occupy consecutive points in the reference program. -/
def instructionWidth (ins : BeamInstr) : Nat := if ins.opcode.val = 24 then 2 else 1

def lowerInstruction (ctx : Context) (pc : Nat) (ins : BeamInstr) :
    Option (List FullBeam.Instr) :=
  match ins.opcode.val, ins.args.val with
  | 24, [target] => return [.exec .recvNext [] [], .jump (← ctx.jumpTarget target)]
  | op, args => (lowerSingle ctx pc op args).map fun i => [i]

theorem lower_move (ctx : Context) (pc : Nat) (ins : BeamInstr) (src dst : BeamArg)
    (op : ins.opcode.val = 64) (args : ins.args.val = [src, dst]) :
    lowerInstruction ctx pc ins = ((do return .exec .move [← ctx.src src] [← register dst]) :
        Option FullBeam.Instr).map (· :: []) := by
  simp only [lowerInstruction, op, args, lowerSingle]

theorem lower_gc_bif2 (ctx : Context) (pc : Nat) (ins : BeamInstr)
    (label : BeamArg) (live index : U64) (src₁ src₂ dst : BeamArg)
    (op : ins.opcode.val = 125)
    (args : ins.args.val = [label, .Unsigned live, .Unsigned index, src₁, src₂, dst]) :
    lowerInstruction ctx pc ins =
      ((ctx.failTarget label).bind fun fail => lowerBif ctx fail index [src₁, src₂] dst).map
        (· :: []) := by
  simp only [lowerInstruction, op, args, lowerSingle]
  rfl

theorem lower_loop_rec_end (ctx : Context) (pc : Nat) (ins : BeamInstr) (label : BeamArg)
    (op : ins.opcode.val = 24) (args : ins.args.val = [label]) :
    lowerInstruction ctx pc ins = (do return [.exec .recvNext [] [],
      .jump (← ctx.jumpTarget label)]) := by
  simp [lowerInstruction, op, args]

end BeamcProofs.Frontend

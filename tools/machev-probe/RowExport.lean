import BeamcProofs.Sim.MachEv
import BeamcProofs.Sim.MachToIsa.AbiReal
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.F0.AbiWitness

/-! Export of the concrete `abiTable` rows and `abiReal` for the MachEv ↔ beamrt probe
checker: of x86-64, or of AArch64 with `MACHEV_ARCH=a64` in the environment. Measurement only. -/

def sfFields (abi : Abi) : List (String × CtxField) :=
  [("savedPc", .savedPc), ("savedSp", .savedSp), ("heapTop", .heapTop), ("heapLimit", .heapLimit),
   ("stackLimit", .stackLimit), ("redsLeft", .redsLeft), ("excClass", .excClass),
   ("excReason", .excReason), ("excTrace", .excTrace)] ++
  (List.range abi.xRegs).map (fun i => (s!"x{i}", CtxField.xReg i))

/-- The packed-MFA unpacking: the bit layout of beamrt `bif_fast::apply_mfa_packed` (`asm_ctx.rs`:
mod bits 0..15, fun bits 16..31, arity bits 32..47). `abiTable` takes `unpack` as a parameter, so
this layout is the runtime's, written here by hand (and in `check.py`), not the model's. It is
only used to evaluate a row's `liveX` on a sample state. -/
def sfUnpack (v : BitVec 64) : Option (Nat × Nat × Nat) :=
  some (v.toNat % 65536, v.toNat / 65536 % 65536, v.toNat / 4294967296 % 65536)

def sfTbl (arch : Arch) : AbiTable Unit :=
  abiTable arch (fun _ => none) sfUnpack (fun _ _ _ => none)

/-- A sample state whose argument 1 packs arity 3: `liveX` evaluated on it tells whether
a row's x roots follow the packed arity (3) or not (0). -/
def sfSample (arch : Arch) : MState :=
  { pc := 0, regs := fun r => if arch.cArgs[1]? = some r then BitVec.ofNat 64 (3 * 4294967296) else 0, flags := none }

def sfSem : RowSem → String
  | .yield => "yield" | .raise => "raise" | .bifDirect => "bifDirect"
  | .applyMfa _ _ => "applyMfa" | .grow => "grow" | .makeFun => "makeFun" | .applyFun _ => "applyFun"
  | .gcAlloc => "gcAlloc" | .termCmp => "termCmp" | .arith _ => "arith"
  | .recvPeek => "recvPeek" | .recvNext => "recvNext" | .recvRemove => "recvRemove"
  | .recvWait => "recvWait" | .send => "send" | .prim => "prim"
  | .bsStartMatch => "bsStartMatch" | .bsMatch => "bsMatch"
  | .unmodeled => "unmodeled"

def sfRes : Resume → String | .next => "next" | .restart => "restart" | .poll => "poll"

/-- The `ctx.exc_class` word `abiReal.excClassOf` reads as `.error` (the class of the `badarity` /
`badfun` rows, C17); none when no small word reads as `.error`, and then `consts` has no
`excError` (C17's class check fails closed). -/
def sfExcError : Option Nat :=
  (List.range 8).find? (fun n => abiReal.excClassOf (BitVec.ofNat 64 n) = some .error)

def sfQ (s : String) : String := "\"" ++ s ++ "\""

def sfRow (arch : Arch) (nm : String) (r : AbiRow) : String :=
  let w := ((sfFields abiReal).filter (fun p => r.ctxWrites p.2)).map (fun p => sfQ p.1)
  sfQ nm ++ ": {\"regsKept\": " ++ toString r.regsKept ++ ", \"collects\": " ++ toString r.collects ++
    ", \"ctxWrites\": [" ++ String.intercalate ", " w ++ "], \"mayExit\": " ++ toString r.mayExit ++
    ", \"mayExhaust\": " ++ toString r.mayExhaust ++ ", \"resumes\": " ++ sfQ (sfRes r.resumes) ++
    ", \"sem\": " ++ sfQ (sfSem r.sem) ++ ", \"liveXAtArity3\": " ++ toString (r.liveX (sfSample arch)) ++ "}"

def sfJson (arch : Arch) (rmw : Bool) (fr : String) : String :=
  let rows := [("rt.Yield", (sfTbl arch).row (.rt .Yield)), ("rt.Raise", (sfTbl arch).row (.rt .Raise)),
    ("thunk.bifDirect", (sfTbl arch).row (.thunk .bifDirect)),
    ("thunk.applyMfaPacked", (sfTbl arch).row (.thunk .applyMfaPacked)), ("grow", (sfTbl arch).row .grow),
    ("rt.MakeFun", (sfTbl arch).row (.rt .MakeFun)), ("rt.ApplyFun", (sfTbl arch).row (.rt .ApplyFun)),
    ("rt.GcAlloc", (sfTbl arch).row (.rt .GcAlloc)), ("rt.BifCmp", (sfTbl arch).row (.rt .BifCmp))]
  -- the entries check.py holds to C1 / C2 / C4 / C5 only (their own clauses are C26 and C34)
  -- `rt.Prim` on x86-64 only: aprobe.py does not tell the primitives apart
  let others := (if arch.raPush = 0 then [] else [("rt.Prim", (sfTbl arch).row (.rt .Prim))]) ++
    [("rt.ApplyMfa", (sfTbl arch).row (.rt .ApplyMfa)), ("rt.Send", (sfTbl arch).row (.rt .Send)),
    ("rt.RecvPeek", (sfTbl arch).row (.rt .RecvPeek)), ("rt.RecvNext", (sfTbl arch).row (.thunk .recvNext)),
    ("rt.RecvRemove", (sfTbl arch).row (.rt .RecvRemove)), ("rt.RecvWait", (sfTbl arch).row (.rt .RecvWait))]
  let offs := (sfFields abiReal).map (fun p => sfQ p.1 ++ ": " ++ toString (abiReal.ctxOff p.2))
  "{\"arch\": {\"spReg\": " ++ toString arch.spReg ++ ", \"retReg\": " ++ toString arch.retReg ++
    ", \"ctxReg\": " ++ toString arch.ctxReg ++ ", \"heapReg\": " ++ toString arch.heapReg ++ ", \"csrs\": " ++ toString arch.csrs ++
    ", \"cArgs\": " ++ toString arch.cArgs ++ ", \"raPush\": " ++ toString arch.raPush ++
    "}, \"consts\": {\"theNonValue\": \"" ++ toString theNonValue.toNat ++ "\", \"termNil\": \"" ++ toString BeamcProofs.Spec.termNil.toNat ++ "\"" ++ (match sfExcError with | some n => ", \"excError\": \"" ++ toString n ++ "\"" | none => "") ++ "}, \"abi\": {\"xRegs\": " ++ toString abiReal.xRegs ++ ", \"stackGuard\": " ++
    toString abiReal.stackGuard ++ ", \"ctxOff\": {" ++ String.intercalate ", " offs ++ "}}, \"rows\": {" ++
    String.intercalate ", " (rows.map (fun p => sfRow arch p.1 p.2)) ++ "}, \"others\": {" ++
    String.intercalate ", " (others.map (fun p => sfRow arch p.1 p.2)) ++ "}, \"machRootsMinusWrites\": " ++
    toString rmw ++ ", \"fullRepr\": " ++ fr ++ "}"

/-- Whether `machRoots` drops the `ctx` fields a row writes: its type has the `written` binder of
the RELOCATED-WRITTEN-ROOTS fix. -/
def sfRootsMinusWrites : Lean.Meta.MetaM Bool := do
  let ci ← Lean.getConstInfo ``BeamcProofs.Sim.MachEv.machRoots
  return ci.type.getForallBinderNames.contains `written

/-- The constructor names of an inductive (`FullRepr`, `RefinesVal`, `EntityAt`): which term shapes `FullRepr`
covers, read by `check.py`'s C9 (a result word must be a `FullRepr` of the row's result). -/
def sfCtors (n : Lean.Name) : Lean.Meta.MetaM String := do
  let ci ← Lean.getConstInfoInduct n
  return "[" ++ String.intercalate ", " (ci.ctors.map (fun c => sfQ c.getString!)) ++ "]"

#eval show Lean.Meta.MetaM Unit from do
  let arch ← match ← IO.getEnv "MACHEV_ARCH" with
    | none | some "x86" => pure Arch.x86
    | some "a64" => pure Arch.a64
    | some a => throwError "MACHEV_ARCH={a}: neither x86 nor a64"
  let rmw ← sfRootsMinusWrites
  let fr ← sfCtors ``BeamcProofs.Sim.FullRepr
  let rv ← sfCtors ``BeamcProofs.Spec.RefinesVal
  let ea ← sfCtors ``BeamcProofs.Sim.EntityAt
  IO.println (sfJson arch rmw ("{\"fullRepr\": " ++ fr ++ ", \"refinesVal\": " ++ rv ++
    ", \"entityAt\": " ++ ea ++ "}"))

/-
The encoder functions the extracted encoding validator calls but Lean only declares (`opaque`,
`BeamcCore/Verify/FunsExternal.lean`), in a form that runs, and `clone_with`, which copies an extracted
function with them in their place: for the runners `DiffFuzzMain/OrchRunner.lean` and
`DiffFuzzMain/StageRunner.lean`. Executable only: nothing here is a proof.
-/
import BeamcProofs.DiffFuzz.F0Stages

open Lean Elab Command Aeneas Aeneas.Std Aeneas.Std.Result

/-! ## The encoder's functions the validator calls -/

namespace BeamcProofs.DiffFuzz.RunEncoder.Encoder

/-- The cold-copy state: threaded through the steps, read only by `emit_checked`, which no step kind of
the certified build calls (`certified_kind`). -/
def Sites : Type := Unit

def with_tables (_ : Std.U32) (_ : Std.U8) (_ : Std.U32) (_ : Slice BeamcCore.Mach.mach.JumpTable) :
    Result Sites := ok ()

def sync (s : Sites) (_ : Slice beamc_core.mach.MachOp) (_ : Std.Usize) : Result Sites := ok s

def emit_checked (_ : Sites) (_ : beamc_core.encode.x86_64.X86Emitter) (_ : alloc.vec.Vec BeamcCore.Verify.encode.Relocation)
    (_ : alloc.vec.Vec BeamcCore.Verify.encode.prim_table.PrimFixup) (_ : Slice Std.U32)
    (_ : Slice beamc_core.mach.MachOp) (_ : Std.Usize) (_ : Slice BeamcCore.Opt.ssa.PrimOp) :
    Result (Std.Usize × Sites × beamc_core.encode.x86_64.X86Emitter × (alloc.vec.Vec BeamcCore.Verify.encode.Relocation) ×
      (alloc.vec.Vec BeamcCore.Verify.encode.prim_table.PrimFixup) × (Slice Std.U32)) := .fail .panic

/-- `encode::sym_ref_name`, without the x-entries' names. -/
def sym_ref_name (_ : BeamcCore.Mach.mach.PhysMachProgram) : beamc_core.mach.SymRef → Result String
  | .Literal n => ok s!"beamc_lit_{n.val}"
  | .XRet => ok "beamc_xret"
  | .XEntry _ => .fail .panic

/-- `encode::native::stub_kind` of a name that is no shared stub's (those all start with `$beamc.`). -/
def stub_kind (s : Str) : Result Std.U8 :=
  if "$beamc.".toList.map Char.toNat <+: s.val.map (·.val) then .fail .panic else ok 0#u8

end BeamcProofs.DiffFuzz.RunEncoder.Encoder

namespace BeamcProofs.DiffFuzz.RunEncoder

/-- Whether `n` is one of `subst` or an extracted definition that calls one, and those definitions,
callees first. -/
partial def callers (env : Environment) (subst : NameMap Name) (n : Name) :
    StateM (NameMap Bool × Array Name) Bool := do
  if subst.contains n then return true
  if let some r := (← get).1.find? n then return r
  modify fun (m, out) => (m.insert n false, out)
  let some i := env.getModuleIdxFor? n | return false
  unless (env.header.moduleNames[i.toNat]!).getRoot == `BeamcCore do return false
  let some (.defnInfo d) := env.find? n | return false
  let mut calls := false
  for c in d.type.getUsedConstants ++ d.value.getUsedConstants do
    if ← callers env subst c then calls := true
  if calls then modify fun (m, out) => (m.insert n true, out.push n)
  return calls

/-- `clone_with f a₁ b₁ … aₙ bₙ`: `Ran.f`, a copy of `f` with each `aᵢ` replaced by `bᵢ`, and so for every
definition between `f` and the `aᵢ`. The kernel checks each copy. -/
elab "clone_with " root:ident pairs:ident* : command => do
  let resolve (id : Ident) := liftCoreM (realizeGlobalConstNoOverload id)
  let mut subst : NameMap Name := {}
  for k in [0:pairs.size / 2] do
    subst := subst.insert (← resolve pairs[2 * k]!) (← resolve pairs[2 * k + 1]!)
  let (_, _, order) := (callers (← getEnv) subst (← resolve root)).run ({}, #[])
  for n in order do
    let some (.defnInfo d) := (← getEnv).find? n | continue
    let new := subst
    let copy (e : Expr) := e.replace fun
      | .const c ls => (new.find? c).map (.const · ls)
      | _ => none
    let n' := `Ran ++ n
    let base : ConstantVal := ConstantVal.mk n' d.levelParams (copy d.type)
    let val : DefinitionVal := { d with toConstantVal := base, value := copy d.value, all := [n'] }
    liftCoreM <| addAndCompile (.defnDecl val)
    subst := subst.insert n n'
  logInfo m!"{order.size} definitions copied"

end BeamcProofs.DiffFuzz.RunEncoder

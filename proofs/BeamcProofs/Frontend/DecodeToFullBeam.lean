import BeamcProofs.Frontend.DecodeInstructions

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam
open Spec FullMachine

/-- The starts of decoded instructions, followed by the end of the program.
A resolved branch always lands on the first step of its encoded target. -/
def instructionOffsets (m : BeamModule) : Array Nat :=
  (m.code.val.scanl (fun pc ins => pc + instructionWidth m ins) 0).toArray

def moduleContext (link : Linkage) (m : BeamModule) (literals : List (Option FullVal)) :
    Option Context := do
  let modAtom ← atomId link m 0
  return { link, module := m, modAtom, literals, offsets := instructionOffsets m }

def instructionPieces (ctx : Context) : Option (List (List FullBeam.Instr)) :=
  ctx.module.code.val.zipIdx.mapM fun (ins, i) => do
    let pc ← ctx.offsets[i]?
    lowerInstruction ctx pc ins

private def exportEntries (ctx : Context) : Option (List ((Nat × Nat) × Nat)) :=
  ctx.module.exports.val.mapM fun e => do
    let atom ← atomId ctx.link ctx.module e.fun_atom.val
    let pc ← ctx.pc e.label.val
    return ((atom, e.arity.val), pc)

private def localFunEntries (ctx : Context) : Option (List (Nat × FullMachine.LocalFunEntry)) :=
  ctx.module.funs.val.mapM fun f => do
    let pc ← ctx.pc f.label.val
    return (f.index.val, ⟨pc, ⟨f.arity.val - f.num_free.val, f.num_free.val⟩⟩)

def projectModule (link : Linkage) (m : BeamModule) (literals : List (Option FullVal)) :
    Option FullBeam.Program := do
  if !tablesAccepted m then none else
    let ctx ← moduleContext link m literals
    let pieces ← instructionPieces ctx
    let entries ← exportEntries ctx
    let funs ← localFunEntries ctx
    if ¬ (entries.map Prod.fst).Nodup then none else
      let code := pieces.flatten.toArray
      let entries := entries.toArray
      return {
        code := fun atom => if atom = ctx.modAtom then code else #[]
        atomTable := link.names
        funs := fun modAtom index => if modAtom = ctx.modAtom then funs.lookup index else none
        -- A builtin before the module's own export of the name: OTP's loader replaces the
        -- stub a module exports for a BIF (`erlang:get_module_info/1,2`, ...) with the BIF, as
        -- beamc's `resolve_import` (`ssa/program.rs`) and beamrt's `lookup_target_miss` do.
        exports := fun modAtom funAtom arity =>
          if link.builtin modAtom funAtom arity then .builtin
          else if modAtom = ctx.modAtom then
            match entries.findSome? (fun (key, pc) =>
              if key = (funAtom, arity) then some pc else none) with
            | some pc => .function pc
            | none => .undefined
          else .undefined
      }

/-- Bridge representability is decided over the extracted module: checked
tables, resolvable names and a supported lowering for every instruction. -/
def moduleToFullBeam (link : Linkage) (m : BeamModule) : Result (Option FullBeam.Program) := do
  let literals ← literalValues link m.literals.val
  ok (projectModule link m literals)

/-- Rust decoding errors are retained. A decoded module that the reference
machine cannot represent produces `Ok none`. -/
def decodeToFullBeam (link : Linkage) (bytes : Slice U8) :
    Result (core.result.Result (Option FullBeam.Program) CompileError) := do
  let decoded ← beam.decode_module bytes
  match decoded with
  | .Err err => ok (.Err err)
  | .Ok m =>
    let projected ← moduleToFullBeam link m
    ok (.Ok projected)

def DecodedModuleRefines (link : Linkage) (m : BeamModule) (program : FullBeam.Program) : Prop :=
  moduleToFullBeam link m = ok (some program)

def Representable (link : Linkage) (m : BeamModule) : Prop :=
  ∃ program, DecodedModuleRefines link m program

theorem decodeToFullBeam_of_decoded {link : Linkage} {bytes : Slice U8} {m : BeamModule}
    {program : FullBeam.Program} (decoded : beam.decode_module bytes = ok (.Ok m))
    (refines : DecodedModuleRefines link m program) :
    decodeToFullBeam link bytes = ok (.Ok (some program)) := by
  simp only [decodeToFullBeam, decoded, bind_ok, DecodedModuleRefines] at *
  rw [refines, bind_ok]

theorem projection_tables {link : Linkage} {m : BeamModule} {ls : List (Option FullVal)}
    {program : FullBeam.Program} (h : projectModule link m ls = some program) :
    TablesInBounds m := by
  apply tablesAccepted_sound
  cases checked : tablesAccepted m
  · simp [projectModule, checked] at h
  · rfl

theorem decodedModuleRefines_unique {link : Linkage} {m : BeamModule} {p q : FullBeam.Program}
    (hp : DecodedModuleRefines link m p) (hq : DecodedModuleRefines link m q) : p = q :=
  Option.some.inj (Result.ok_injective (hp.symm.trans hq))

end BeamcProofs.Frontend

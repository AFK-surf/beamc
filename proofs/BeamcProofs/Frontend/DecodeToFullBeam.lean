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

/-- **The tables half of `projectModule_isSome`**: the export and local fun entries resolve and the
linked export keys are distinct. Shared with the source projection (`LiftGuard.projectSource_isSome`),
which lowers the code differently but builds its tables the same way. -/
theorem projectModule_tables {link : Linkage} {m : BeamModule} {literals : List (Option FullVal)}
    {ctx : Context} (hctx : moduleContext link m literals = some ctx)
    (exports : ∀ e ∈ m.exports.val, ∃ atom pc, atomId link m e.fun_atom.val = some atom ∧
      ctx.pc e.label.val = some pc)
    (funsPc : ∀ f ∈ m.funs.val, (ctx.pc f.label.val).isSome)
    (keysUnique : (m.exports.val.map fun e => (e.fun_atom.val, e.arity.val)).Nodup)
    (atomsUnique : m.atoms.val.Nodup) :
    ∃ entries fs, exportEntries ctx = some entries ∧ localFunEntries ctx = some fs ∧
      (entries.map Prod.fst).Nodup := by
  have hm : ctx.module = m ∧ ctx.link = link := by
    unfold moduleContext at hctx
    cases ha : atomId link m 0 with
    | none => simp [ha] at hctx
    | some a =>
      simp only [ha] at hctx
      have e := Option.some.inj hctx
      subst e
      exact ⟨rfl, rfl⟩
  obtain ⟨hmod, hlink⟩ := hm
  -- the export entries, one per export
  have entriesOf : ∀ (l : List ExportEntry), (∀ e ∈ l, ∃ atom pc,
      atomId link m e.fun_atom.val = some atom ∧ ctx.pc e.label.val = some pc) →
      ∃ out, l.mapM (fun e => do
        let atom ← atomId ctx.link ctx.module e.fun_atom.val
        let pc ← ctx.pc e.label.val
        return ((atom, e.arity.val), pc)) = some out ∧
        out.map Prod.fst = l.map (fun e => ((atomId link m e.fun_atom.val).getD 0, e.arity.val)) := by
    intro l hl
    induction l with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons e rest ih =>
      obtain ⟨atom, pc, ha, hp⟩ := hl e (by simp)
      obtain ⟨out, hout, hmap⟩ := ih (fun x xm => hl x (by simp [xm]))
      refine ⟨((atom, e.arity.val), pc) :: out, ?_, ?_⟩
      · rw [List.mapM_cons, hout]
        simp [hmod, hlink, ha, hp]
      · simp [hmap, ha]
  obtain ⟨entries, hentries, hkeys⟩ := entriesOf m.exports.val exports
  have hentries' : exportEntries ctx = some entries := by
    unfold exportEntries
    rw [show ctx.module.exports = m.exports by rw [hmod]]
    exact hentries
  have hfuns : ∃ fs, localFunEntries ctx = some fs := by
    unfold localFunEntries
    rw [hmod]
    have gen : ∀ (l : List FunEntry), (∀ f ∈ l, (ctx.pc f.label.val).isSome) →
        ∃ fs, l.mapM (fun f => do
          let pc ← ctx.pc f.label.val
          return (f.index.val, (⟨pc, ⟨f.arity.val - f.num_free.val, f.num_free.val⟩⟩ :
            FullMachine.LocalFunEntry))) = some fs := by
      intro l hl
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons f rest ih =>
        obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.mp (hl f (by simp))
        obtain ⟨fs, hfs⟩ := ih (fun x xm => hl x (by simp [xm]))
        refine ⟨(f.index.val, (⟨pc, ⟨f.arity.val - f.num_free.val, f.num_free.val⟩⟩ :
          FullMachine.LocalFunEntry)) :: fs, ?_⟩
        rw [List.mapM_cons, hfs]
        simp [hpc]
    exact gen _ funsPc
  obtain ⟨fs, hfuns⟩ := hfuns
  -- distinct export keys name distinct linked keys
  have nodup : (entries.map Prod.fst).Nodup := by
    rw [hkeys]
    have eq : m.exports.val.map (fun e => ((atomId link m e.fun_atom.val).getD 0, e.arity.val)) =
        (m.exports.val.map fun e => (e.fun_atom.val, e.arity.val)).map
          (fun p => ((atomId link m p.1).getD 0, p.2)) := by
      simp [List.map_map, Function.comp_def]
    rw [eq]
    refine List.Nodup.map_on ?_ keysUnique
    intro x xm y ym same
    obtain ⟨e, em, rfl⟩ := List.mem_map.mp xm
    obtain ⟨e', em', rfl⟩ := List.mem_map.mp ym
    obtain ⟨a, _, ha, _⟩ := exports e em
    obtain ⟨a', _, ha', _⟩ := exports e' em'
    simp only [ha, ha', Option.getD_some, Prod.mk.injEq] at same
    obtain ⟨sa, sar⟩ := same
    subst sa
    obtain ⟨t, at1, n1⟩ := atomId_resolves ha
    obtain ⟨t', at2, n2⟩ := atomId_resolves ha'
    have tt : t = t' := Option.some.inj (n1.symm.trans n2)
    subst tt
    obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp at1
    obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.mp at2
    have same := (List.Nodup.getElem_inj_iff atomsUnique).mp (e1.trans e2.symm)
    simp [same, sar]
  exact ⟨entries, fs, hentries', hfuns, nodup⟩

/-- **When `projectModule` accepts** (`DECODE-PROJ`): the tables pass, the context and every
instruction resolve, every export resolves its atom and label, there is no lambda, and the
module's export keys and atom texts are distinct. -/
theorem projectModule_isSome {link : Linkage} {m : BeamModule} {literals : List (Option FullVal)}
    {ctx : Context} (accepted : tablesAccepted m = true)
    (hctx : moduleContext link m literals = some ctx) (pieces : (instructionPieces ctx).isSome)
    (exports : ∀ e ∈ m.exports.val, ∃ atom pc, atomId link m e.fun_atom.val = some atom ∧
      ctx.pc e.label.val = some pc)
    (funsPc : ∀ f ∈ m.funs.val, (ctx.pc f.label.val).isSome)
    (keysUnique : (m.exports.val.map fun e => (e.fun_atom.val, e.arity.val)).Nodup)
    (atomsUnique : m.atoms.val.Nodup) :
    (projectModule link m literals).isSome := by
  obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp pieces
  obtain ⟨entries, fs, hentries', hfuns, nodup⟩ :=
    projectModule_tables hctx exports funsPc keysUnique atomsUnique
  simp [projectModule, accepted, hctx, hps, hentries', hfuns, nodup]

private theorem lookup_of_mapM {α : Type} {f : α → Option (Nat × LocalFunEntry)} :
    ∀ {l : List α} {r : List (Nat × LocalFunEntry)}, l.mapM f = some r →
      ∀ {i : Nat} {e : LocalFunEntry}, r.lookup i = some e → ∃ x ∈ l, f x = some (i, e)
  | [], r, h, i, e, hl => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp at hl
  | x :: xs, r, h, i, e, hl => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    rw [List.lookup_cons] at hl
    split at hl
    · rename_i hi
      obtain rfl := Option.some.inj hl
      have : i = y.1 := by simpa using hi
      subst this
      exact ⟨x, List.mem_cons_self .., hy⟩
    · obtain ⟨x', inside, hx'⟩ := lookup_of_mapM hys hl
      exact ⟨x', List.mem_cons_of_mem _ inside, hx'⟩

/-- **The projected closure table is the FunT** (`CALL-RESOLVES`, source side): an entry of the
projected module's closure table is a FunT entry's, at its index, with signature
`(arity - num_free, num_free)`. -/
theorem projectModule_funs {link : Linkage} {m : BeamModule} {ls : List (Option FullVal)}
    {program : FullBeam.Program} (h : projectModule link m ls = some program)
    {a index : Nat} {e : LocalFunEntry} (found : program.funs a index = some e) :
    atomId link m 0 = some a ∧ ∃ fe ∈ m.funs.val, fe.index.val = index ∧
      e.signature = ⟨fe.arity.val - fe.num_free.val, fe.num_free.val⟩ := by
  unfold projectModule at h
  split at h
  · cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ctx, hctx, pieces, _, entries, _, funs, hfuns, rest⟩ := h
  split at rest
  · cases rest
  simp only [Option.pure_def, Option.some.injEq] at rest
  subst rest
  simp only at found
  split at found
  · rename_i atHere
    have hm : ctx.module = m ∧ atomId link m 0 = some ctx.modAtom := by
      unfold moduleContext at hctx
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hctx
      obtain ⟨_, atom, rfl⟩ := hctx
      exact ⟨rfl, atom⟩
    unfold localFunEntries at hfuns
    obtain ⟨fe, inside, made⟩ := lookup_of_mapM hfuns found
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at made
    obtain ⟨_, _, rfl, rfl⟩ := made
    rw [hm.1] at inside
    exact ⟨atHere ▸ hm.2, fe, inside, rfl, rfl⟩
  · cases found

end BeamcProofs.Frontend

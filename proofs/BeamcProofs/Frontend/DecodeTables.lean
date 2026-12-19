import BeamcProofs.Frontend
import BeamcProofs.Spec.FullBeamSpec

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam
open Spec FullMachine

/-- The linked atom namespace and BIF registry. The runtime and all initial
values use IDs from this namespace. An atom ID is its index in `names`. -/
structure Linkage where
  names : List String
  builtin : Nat → Nat → Nat → Bool
  /-- The linked address of each data symbol (ISA-DATA-RELOC): the linker places data symbol `S`
  at `dataAddr S`; `none` where unlinked. The headline ties it to the object's own symbol table
  (`LoadsImage.linkData`, `TCB-LINK` `LINK-DATA`): section base plus the symbol's offset. -/
  dataAddr : String → Option (BitVec 64) := fun _ => none
  /-- The load address of each data section of this object, by section index (`Image.secIdx`:
  `.rodata` 1, `.data.rel.ro` 2, `.bss` 3; `TCB-LINK` `LINK-DATA`): where the linker puts the object's
  input section, not the output section it is merged into (beamrt's and libc's sections surround it).
  One input section per kind, never split (`--gc-sections` drops whole sections only). -/
  dataBase : Nat → BitVec 64 := fun _ => 0

/-- Resolve a zero-based module-local position through the actual AtU8 table. -/
def atomId (link : Linkage) (m : BeamModule) (i : Nat) : Option Nat :=
  m.atoms.val[i]?.bind link.names.idxOf?

theorem atomId_resolves {link : Linkage} {m : BeamModule} {i id : Nat}
    (h : atomId link m i = some id) :
    ∃ atomText, m.atoms.val[i]? = some atomText ∧ link.names[id]? = some atomText := by
  simp only [atomId, Option.bind_eq_some_iff] at h
  obtain ⟨atomText, localAtom, globalAtom⟩ := h
  obtain ⟨hi, hn, _⟩ := List.idxOf?_eq_some_iff.mp globalAtom
  exact ⟨atomText, localAtom, by rw [List.getElem?_eq_getElem hi, hn]⟩

/-- A parsed label denotes its position in the original decoded instruction
stream. The bridge keeps source offsets even when an opcode needs two steps. -/
def labelAt (ins : BeamInstr) : Option Nat :=
  match ins.opcode.val, ins.args.val with
  | 1, [.Unsigned label] => some label.val
  | _, _ => none

def labels (m : BeamModule) : List (Nat × Nat) :=
  (m.code.val.zipIdx).filterMap fun (ins, pc) => (labelAt ins).map (·, pc)

def target (m : BeamModule) (label : Nat) : Option Nat :=
  (labels m).lookup label

private def referenceInBounds (m : BeamModule) (entries : List (Nat × Nat)) : BeamArg → Bool
  | .Atom i => i.val < m.atoms.length
  | .LiteralRef i => i.val < m.literals.length
  | .Label i => i.val == 0 || (entries.lookup i.val).isSome
  | _ => true

/-- Conditions for the projection's table lookups. Positional tables can carry
repeated values. Atom names, labels, export keys, lambda IDs and record
keys must be unambiguous when used to resolve references. -/
structure TablesInBounds (m : BeamModule) : Prop where
  moduleAtom : m.atoms.val[0]? = some m.«name»
  atomNamesUnique : m.atoms.val.Nodup
  labelsUnique : ((labels m).map Prod.fst).Nodup
  exportsUnique : (m.exports.val.map fun e => (e.fun_atom.val, e.arity.val)).Nodup
  funIdsUnique : (m.funs.val.map fun f => f.index.val).Nodup
  /-- Two lambdas never share a label (the OTP 29 loader's "lambda already defined for label";
  `validate.rs` `first_shared_fun_label`), so the FunT index of a lambda function is unique. -/
  funLabelsUnique : (m.funs.val.map fun f => f.label.val).Nodup
  recordNamesUnique : (m.records.val.map fun r => r.name_atom.val).Nodup
  imports : ∀ entry ∈ m.imports.val,
    entry.mod_atom.val < m.atoms.length ∧ entry.fun_atom.val < m.atoms.length
  exports : ∀ entry ∈ m.exports.val,
    entry.fun_atom.val < m.atoms.length ∧ (target m entry.label.val).isSome
  funs : ∀ entry ∈ m.funs.val,
    entry.fun_atom.val < m.atoms.length ∧ (target m entry.label.val).isSome ∧
    entry.num_free.val ≤ entry.arity.val
  records : ∀ entry ∈ m.records.val,
    entry.name_atom.val < m.atoms.length ∧
    entry.field_atoms.length = entry.field_defaults.length ∧
    (entry.field_atoms.val.map (·.val)).Nodup ∧
    (∀ key ∈ entry.field_atoms.val, key.val < m.atoms.length) ∧
    (∀ d ∈ entry.field_defaults.val,
      (d.map (referenceInBounds m (labels m))).getD true = true)

def tablesAccepted (m : BeamModule) : Bool :=
  let entries := labels m
  decide (m.atoms.val[0]? = some m.«name») &&
    decide m.atoms.val.Nodup &&
    decide ((entries.map Prod.fst).Nodup) &&
    decide ((m.exports.val.map fun e => (e.fun_atom.val, e.arity.val)).Nodup) &&
    decide ((m.funs.val.map fun f => f.index.val).Nodup) &&
    decide ((m.funs.val.map fun f => f.label.val).Nodup) &&
    decide ((m.records.val.map fun r => r.name_atom.val).Nodup) &&
    m.imports.val.all (fun e => e.mod_atom.val < m.atoms.length && e.fun_atom.val < m.atoms.length) &&
    m.exports.val.all (fun e => e.fun_atom.val < m.atoms.length && (target m e.label.val).isSome) &&
    m.funs.val.all (fun e => e.fun_atom.val < m.atoms.length && (target m e.label.val).isSome &&
      e.num_free.val ≤ e.arity.val) &&
    m.records.val.all (fun e => e.name_atom.val < m.atoms.length &&
      e.field_atoms.length == e.field_defaults.length &&
      decide ((e.field_atoms.val.map (·.val)).Nodup) &&
      e.field_atoms.val.all (fun key => key.val < m.atoms.length) &&
      e.field_defaults.val.all (fun d => (d.map (referenceInBounds m entries)).getD true))

theorem tablesAccepted_sound {m : BeamModule} (h : tablesAccepted m = true) :
    TablesInBounds m := by
  simp only [tablesAccepted, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, han⟩, hl⟩, he⟩, hf⟩, hfl⟩, hr⟩, hi⟩, hx⟩, hg⟩, hy⟩ := h
  exact ⟨ha, han, hl, he, hf, hfl, hr, hi, hx, fun e em => by
    obtain ⟨⟨a, l⟩, ar⟩ := hg e em
    exact ⟨a, l, ar⟩, fun e em => by
    obtain ⟨⟨⟨⟨a, n⟩, unique⟩, ks⟩, ds⟩ := hy e em
    exact ⟨a, n, unique, ks, ds⟩⟩

/-- The actual ImpT/ExpT/FunT parser's shared conversion from a one-based
file atom index. Every successful result preserves the exact position. -/
theorem atom_ref_exact (raw : U32) (atoms : Slice String) :
    beam.atom_ref raw atoms ⦃ (r : core.result.Result U32 CompileError) =>
      ∀ i, r = .Ok i → i.val < atoms.length ∧ i.val + 1 = raw.val ⦄ := by
  unfold beam.atom_ref
  split
  · step*
  · step*

/-- Positional access to any of AtU8, ImpT, ExpT, LitT, FunT or Recs
witnesses both the index bound and uniqueness of the selected entry. -/
theorem positionalLookup {α : Type} {xs : alloc.vec.Vec α} {i : Nat} {entry : α}
    (h : xs.val[i]? = some entry) :
    i < xs.length ∧ ∀ other, xs.val[i]? = some other → entry = other := by
  exact ⟨(List.getElem?_eq_some_iff.mp h).choose, fun _ eq => Option.some.inj (h.symm.trans eq)⟩

theorem decode_module_unique {bytes : Slice U8} {m₁ m₂ : BeamModule}
    (h₁ : beam.decode_module bytes = ok (.Ok m₁))
    (h₂ : beam.decode_module bytes = ok (.Ok m₂)) : m₁ = m₂ := by
  cases Result.ok_injective (h₁.symm.trans h₂)
  rfl

end BeamcProofs.Frontend

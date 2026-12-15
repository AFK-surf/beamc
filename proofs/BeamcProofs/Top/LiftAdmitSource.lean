/-
**Admitted source kinds (F0 admission table, Level 1; C3 design 12-15, implementer B).**

The lift hop is proved once per *source-instruction kind*, not per opcode. `AdmittedSource` lists
the kinds an admitted opcode may lower to (Level 0 `OpSpec`s in `Sim/BeamToSsa/LiftAdmit.lean`
produce them through `lowers_all`). Every source-side consumer that used to case-split the
opcode-indexed lowering disjunction (`f0_lowered`, removed) uses one lemma here, proved by one
`cases` on the kind:

* `image_eq` / `sourceImage` — record resolution, name canonicalization and the closure-tail fold
                    fix it;
* `fetchShape`    — the coarse reference shape of a fetched instruction (`LiftHopF0Fetch.f0_fetch`);
* `neverSuspends` — no kind suspends (`LiftHopF0Fetch.neverBlocksF0`, proved there).

Per-opcode facts (which kind an opcode lowers to, its site and frame effect, its stop site) are
Level 0 (`OpSpec`, `placed_all`); nothing here mentions an opcode. Adding an opcode that lowers to
an existing kind changes nothing in this file; a new kind adds one constructor and one case per
lemma.
-/
import BeamcProofs.Top.LiftHopGeneric
import BeamcProofs.Sim.BeamToSsa.LiftAdmitKinds

/-! The kinds themselves (`AdmittedSource`, `AdmittedPrim`, `FailOk`) are defined in
`Sim/BeamToSsa/LiftAdmitKinds.lean` (Level 0's bottom layer); the lemmas live in their namespace so
consumers use dot notation (`adm.sourceImage`, `adm.fetchShape`, ...). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftAdmitKinds

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric

namespace AdmittedPrim

/-- Closure-name canonicalization leaves an admitted primitive unchanged. -/
theorem canonical {p : Prim} (h : AdmittedPrim p) (names : LiftSourceNames.ModuleNames) :
    LiftSourceNames.canonicalPrimitive names p = some p := by
  cases h <;> rfl

end AdmittedPrim

namespace AdmittedSource

/-- **The source image of an admitted kind is itself**: record resolution, closure-name
canonicalization and the closure tail fold leave it unchanged. -/
theorem image_eq {si : LiftGuard.SourceInstruction} (h : AdmittedSource si)
    (source : LiftGuard.SourceProgram) (selected : Point → Bool) (point : Point)
    (names : LiftSourceNames.ModuleNames) (table : Nat → Nat → Option RecordLayout) :
    LiftIndirect.foldInstruction source selected point
      (LiftSourceNames.canonicalInstruction names (LiftSourceNames.resolveRecords table si)) = si := by
  cases h with
  | exec p srcs dsts fail hp hf =>
    cases hp <;> rfl
  | callLocal spc args mode hm =>
    rcases hm with rfl | rfl <;> rfl
  | _ => rfl

/-- `SourceImage` form of `image_eq`. -/
theorem sourceImage {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {point : Point} {si instruction : LiftGuard.SourceInstruction} (h : AdmittedSource si)
    (image : SourceImage real point si instruction) : instruction = si := by
  rw [image]
  exact h.image_eq _ _ _ _ _

/-- **`fetchShape`**: an admitted kind is one of six reference shapes. -/
theorem fetchShape {si : LiftGuard.SourceInstruction} (h : AdmittedSource si) :
    (∃ pc, si = .reference (.jump pc)) ∨
    (∃ cls reason trace, si = .reference (.raise cls reason trace)) ∨
    (∃ arg, si = .reference (.ret arg)) ∨
    (∃ op args dsts fail, si = .reference (.exec op args dsts fail)) ∨
    (∃ m f args, si = .reference (.callExt m f args .tail)) ∨
    (∃ target args mode, si = .reference (.callLocal target args mode)) := by
  cases h with
  | jump pc => exact .inl ⟨_, rfl⟩
  | raiseFunctionClause => exact .inr (.inl ⟨_, _, _, rfl⟩)
  | ret r => exact .inr (.inr (.inl ⟨_, rfl⟩))
  | exec p srcs dsts fail => exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))
  | callExtTail m f args => exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩))))
  | callLocal spc args mode => exact .inr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩))))

/-- An admitted kind is a reference instruction. -/
theorem reference {si : LiftGuard.SourceInstruction} (h : AdmittedSource si) :
    ∃ ins, si = .reference ins := by
  cases h <;> exact ⟨_, rfl⟩

end AdmittedSource

end BeamcProofs.Sim.BeamToSsa.LiftAdmitKinds

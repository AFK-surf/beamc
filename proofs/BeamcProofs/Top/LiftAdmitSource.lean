/-
**Admitted source kinds (F0 admission table, Level 1; C3 design 12-15, implementer B).**

The lift hop is proved once per *source-instruction kind*, not per opcode. `AdmittedSource` lists
the kinds an admitted opcode may lower to (Level 0 `OpSpec`s in `Sim/BeamToSsa/LiftAdmit.lean`
produce them through `lowers_all`). Every source-side consumer that used to case-split the
opcode-indexed lowering disjunction (`f0_lowered`, removed) uses one lemma here, proved by one
`cases` on the kind:

* `image_fetched` / `sourceImage` — record resolution, name canonicalization and the closure-tail
                    fold map it to an `AdmittedFetched` (itself, a renamed `makeFun`, `tailClosure`
                    or `missingClosure`);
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

/-- **The source image of an admitted kind is fetched as an admitted kind**: record resolution
leaves it unchanged; closure-name canonicalization renames a `makeFun`'s id (or leaves
`missingClosure`); the closure tail fold may turn a `callFun` into `tailClosure`. -/
theorem image_fetched {si : LiftGuard.SourceInstruction} (h : AdmittedSource si)
    (source : LiftGuard.SourceProgram) (selected : Point → Bool) (point : Point)
    (names : LiftSourceNames.ModuleNames) (table : Nat → Nat → Option RecordLayout) :
    AdmittedFetched (LiftIndirect.foldInstruction source selected point
      (LiftSourceNames.canonicalInstruction names (LiftSourceNames.resolveRecords table si))) := by
  cases h with
  | exec p srcs dsts fail hp hf =>
    cases hp with
    | move => exact .source (.exec _ _ _ _ .move hf)
    | gcSafepoint w => exact .source (.exec _ _ _ _ (.gcSafepoint w) hf)
    | nilFill n => exact .source (.exec _ _ _ _ (.nilFill n) hf)
    | consHead => exact .source (.exec _ _ _ _ .consHead hf)
  | callLocal spc args mode hm =>
    rcases hm with rfl | rfl
    · exact .source (.callLocal _ _ _ (.inl rfl))
    · exact .source (.callLocal _ _ _ (.inr rfl))
  | makeFun r srcs dsts =>
    cases r with
    | «local» m index arity =>
      simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction,
        LiftSourceNames.canonicalPrimitive]
      cases (names m).lookup index with
      | none => exact .missingClosure
      | some id => exact .source (.makeFun _ _ _)
    | _ => exact .source (.makeFun _ _ _)
  | typeTest t srcs pc => exact .source (.typeTest _ _ _)
  | requireExact srcs pc => exact .source (.requireExact _ _)
  | callFun fn args =>
    simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction,
      LiftIndirect.foldInstruction]
    split
    · exact .tailClosure _ _
    · exact .source (.callFun _ _)
  | jump pc => exact .source (.jump _)
  | raiseFunctionClause => exact .source .raiseFunctionClause
  | ret r => exact .source (.ret _)
  | callExtTail m f args => exact .source (.callExtTail _ _ _)
  | data d hd => exact .source (.data d hd)
  | nifStart m f args => exact .source (.nifStart _ _ _)
  | select sel => exact .source (.select _)

/-- `SourceImage` form of `image_fetched`. -/
theorem sourceImage {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {point : Point} {si instruction : LiftGuard.SourceInstruction} (h : AdmittedSource si)
    (image : SourceImage real point si instruction) : AdmittedFetched instruction := by
  rw [image]
  exact h.image_fetched _ _ _ _ _

/-- **`fetchShape`**: an admitted kind is one of eight reference shapes, or a data instruction. -/
theorem fetchShape {si : LiftGuard.SourceInstruction} (h : AdmittedSource si) :
    (∃ pc, si = .reference (.jump pc)) ∨
    (∃ cls reason trace, si = .reference (.raise cls reason trace)) ∨
    (∃ arg, si = .reference (.ret arg)) ∨
    (∃ op args dsts fail, si = .reference (.exec op args dsts fail)) ∨
    (∃ m f args, si = .reference (.callExt m f args .tail)) ∨
    (∃ target args mode, si = .reference (.callLocal target args mode)) ∨
    (∃ fn args, si = .reference (.callFun fn args (.keep 0))) ∨
    (∃ m f args, si = .reference (.nifStart m f args)) ∨
    (∃ d, si = .data d ∧ AdmittedDataOp d.op) ∨ (∃ sel, si = .select sel) := by
  cases h with
  | jump pc => exact .inl ⟨_, rfl⟩
  | raiseFunctionClause => exact .inr (.inl ⟨_, _, _, rfl⟩)
  | ret r => exact .inr (.inr (.inl ⟨_, rfl⟩))
  | exec p srcs dsts fail => exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))
  | makeFun r srcs dsts => exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))
  | typeTest t srcs pc => exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))
  | requireExact srcs pc => exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))
  | callExtTail m f args => exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩))))
  | callLocal spc args mode => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))))
  | callFun fn args => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))))
  | nifStart m f args => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))))))
  | data d hd => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, rfl, hd⟩))))))))
  | select sel => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))))))

/-- An admitted kind is a reference instruction or an admitted data instruction. -/
theorem reference_or_data {si : LiftGuard.SourceInstruction} (h : AdmittedSource si) :
    (∃ ins, si = .reference ins) ∨ (∃ d, si = .data d ∧ AdmittedDataOp d.op) ∨ ∃ sel, si = .select sel := by
  cases h with
  | data d hd => exact .inr (.inl ⟨d, rfl, hd⟩)
  | select sel => exact .inr (.inr ⟨_, rfl⟩)
  | _ => exact .inl ⟨_, rfl⟩

end AdmittedSource

end BeamcProofs.Sim.BeamToSsa.LiftAdmitKinds

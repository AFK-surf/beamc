/-
**Admitted source kinds (F0 admission table, Level 1; C3 design 12-15, implementer B).**

The lift hop is proved once per *source-instruction kind*, not per opcode. `AdmittedSource` lists
the kinds an admitted opcode may lower to (Level 0 `OpSpec`s in `Sim/BeamToSsa/LiftAdmit.lean`
produce them through `lowers_all`). Every source-side consumer that used to case-split the
opcode-indexed `f0_lowered` disjunction proves one lemma here by one `cases` on the kind:

* `image`         — record resolution, name canonicalization and the closure-tail fold fix it;
* `fetchShape`    — the coarse reference shape of a fetched instruction (`LiftHopF0Fetch.f0_fetch`);
* `neverSuspends` — no kind suspends (`LiftHopF0Fetch.neverBlocksF0`, proved there);
* `family`        — its `instrFamily`, and which kinds are the `jump` / `try` families
                    (`LiftHopF0Jump`, `LiftHopF0Try`);
* `notTry`        — the only `try`-family kind is the `function_clause` raise;
* `stops`         — stop kinds (`raise`, `ret`, `callExt … .tail`) versus continuing kinds, which
                    never finish or suspend (`LiftHopF0Stops`).

Per-opcode facts (which kind an opcode lowers to, its site and frame effect, its stop site) are
Level 0 (`OpSpec`, `placed_all`); nothing here mentions an opcode. Adding an opcode that lowers to
an existing kind changes nothing in this file; a new kind adds one constructor and one case per
lemma.
-/
import BeamcProofs.Top.LiftHopGeneric
import BeamcProofs.Sim.BeamToSsa.LiftAdmitKinds

/-! The kinds themselves (`AdmittedSource`, `AdmittedPrim`, `FailOk`) are defined in
`Sim/BeamToSsa/LiftAdmitKinds.lean` (Level 0's bottom layer); the lemmas live in their namespace so
consumers use dot notation (`adm.image_eq`, `adm.stops`, ...). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftAdmitKinds

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric

namespace AdmittedPrim

/-- Closure-name canonicalization leaves an admitted primitive unchanged. -/
theorem canonical {p : Prim} (h : AdmittedPrim p) (names : LiftSourceNames.ModuleNames) :
    LiftSourceNames.canonicalPrimitive names p = some p := by
  cases h <;> rfl

/-- An admitted primitive is not a `jump`-family primitive. -/
theorem family_ne_jump {p : Prim} (h : AdmittedPrim p) : primFamily p ≠ .jump := by
  cases h <;> simp [primFamily]

/-- An admitted primitive is not a `try`-family primitive. -/
theorem family_ne_try {p : Prim} (h : AdmittedPrim p) : primFamily p ≠ .try := by
  cases h <;> simp [primFamily]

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

/-- **`family`**: the families admitted kinds reach. -/
theorem family {si : LiftGuard.SourceInstruction} (h : AdmittedSource si) :
    instrFamily si = .jump ∨ instrFamily si = .try ∨ instrFamily si = .call ∨
      instrFamily si = .arith ∨ instrFamily si = .frame := by
  cases h with
  | exec p srcs dsts fail hp hf => cases hp <;> simp [instrFamily, primFamily]
  | _ => simp [instrFamily]

/-- The only `jump`-family admitted kind is `jump`. -/
theorem family_jump {si : LiftGuard.SourceInstruction} (h : AdmittedSource si)
    (fam : instrFamily si = .jump) : ∃ pc, si = .reference (.jump pc) := by
  cases h with
  | jump pc => exact ⟨pc, rfl⟩
  | exec p srcs dsts fail hp hf => exact (hp.family_ne_jump fam).elim
  | _ => simp [instrFamily] at fam

/-- **`notTry`**: the only `try`-family admitted kind is the `function_clause` raise. -/
theorem notTry {si : LiftGuard.SourceInstruction} (h : AdmittedSource si)
    (fam : instrFamily si = .try) :
    si = .reference (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)) := by
  cases h with
  | raiseFunctionClause => rfl
  | exec p srcs dsts fail hp hf => exact (hp.family_ne_try fam).elim
  | _ => simp [instrFamily] at fam

/-- The kinds whose source step may end the run (finish or raise out): only these need a stop
site, which Level 0 (`placed_all`) supplies per opcode. -/
inductive Stop : LiftGuard.SourceInstruction → Prop
  | raiseFunctionClause :
      Stop (.reference (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)))
  | ret (r : Nat) : Stop (.reference (.ret (.reg r)))
  | callExtTail (m f : Nat) (args : List FullBeam.Src) : Stop (.reference (.callExt m f args .tail))

/-- A source step that neither finishes nor suspends. -/
structure Continues {α : Type} (x : TracedStep α) : Prop where
  notDone : ∀ e fin, x ≠ .done e fin
  notBlocked : ∀ e s', x ≠ .blocked e s'

/-- **`stops`**: an admitted kind is a stop kind, or its source step never finishes nor suspends
(it continues or is stuck). -/
theorem stops {World : Type} (runtime : Runtime World) (p : FullBeam.Program) (s : State World)
    {ins : FullBeam.Instr} (h : AdmittedSource (.reference ins)) :
    Stop (.reference ins) ∨ Continues (FullBeam.exec runtime p s ins) := by
  generalize hsi : LiftGuard.SourceInstruction.reference ins = si at h
  cases h with
  | raiseFunctionClause => cases hsi; exact .inl .raiseFunctionClause
  | ret r => cases hsi; exact .inl (.ret r)
  | callExtTail m f args => cases hsi; exact .inl (.callExtTail m f args)
  | jump pc =>
    cases hsi
    refine .inr ⟨fun e fin hstep => ?_, fun e s' hstep => ?_⟩ <;>
      simp [FullBeam.exec, FullMachine.jump] at hstep <;> (try split at hstep) <;> simp_all
  | exec op srcs dsts fail hp hf =>
    cases hsi
    cases hf
    refine .inr ⟨fun e fin hstep => ?_, fun e s' hstep => ?_⟩
    all_goals
      cases hp
      all_goals
        simp [FullBeam.exec] at hstep <;> (repeat' split at hstep) <;> simp_all [Prim.eval]
  | callLocal spc args mode hm =>
    cases hsi
    refine .inr ⟨fun e fin hstep => ?_, fun e s' hstep => ?_⟩
    all_goals
      simp only [FullBeam.exec] at hstep
      split at hstep <;> simp [FullMachine.callLocal, FullMachine.enterCall, TracedStep.prepend] at hstep

/-- A continuing step at a fetched reference instruction, under "never next" and "never stuck",
is absurd. -/
theorem continues_absurd {World : Type} {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {s : State World} {ins : FullBeam.Instr} (fetched : folded.fetch s.frame.point = some (.reference ins))
    (cont : Continues (FullBeam.exec runtime folded.tables s ins))
    (noNext : ∀ e s', LiftGuard.sourceStep runtime folded s ≠ .next e s')
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) : False := by
  rw [LiftGuard.source_fetch_reference runtime folded s fetched] at noNext notStuck
  cases hstep : FullBeam.exec runtime folded.tables s ins with
  | next e s' => exact noNext e s' hstep
  | stuck => exact notStuck hstep
  | done e fin => exact cont.notDone e fin hstep
  | blocked e s' => exact cont.notBlocked e s' hstep

end AdmittedSource

end BeamcProofs.Sim.BeamToSsa.LiftAdmitKinds

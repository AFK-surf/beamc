import BeamcProofs.Top.LiftTypedRun

/-! # The source machine keeps its registers typed

`typed_reachable`: from a clean entry at a function of the tables, every state the folded source reaches holds
registers of the analysed types (`LiftTypedRun.Held`), in the running frame and in every saved caller. Two premises
are left, and `LiftMarkedBif.typed_of_shape` proves both: `Fits` (the program is plain bytecode and its functions
have good ranges) and `MarkedReturns` (a BIF call that the analysis marks returns on operands of the analysed type).
-/

set_option maxHeartbeats 3000000

namespace BeamcProofs.Top.LiftTypedStep

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftHeldRegs
open BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames (GuardEffect)
open BeamcProofs.Sim.BeamToSsa.LiftSourceEnds
open BeamcProofs.Sim.BeamToSsa.LiftSourceWrites
open BeamcProofs.Top.LiftHopGeneric (RealLift RegisterBelow)
open BeamcProofs.Top.LiftTypedModule
open BeamcProofs.Top.LiftTypedRegs
open BeamcProofs.Top.LiftTypedRun

variable {World : Type} {program : BeamcCore.Opt.ssa.SsaProgram} {real : RealLift program}

/-! ## The source tables change little of a piece -/

/-- What the machine fetches for a piece: the piece itself, a missing closure, the folded tail call of a closure,
or the same primitive instruction with its names resolved. -/
theorem image_cases (point : Point) (p : LiftGuard.SourceInstruction) :
    image real point p = p ∨ image real point p = .missingClosure ∨
      (∃ f a, p = .reference (.callFun f a (.keep 0)) ∧ image real point p = .tailClosure f a) ∨
      ∃ op op' srcs dsts fail, p = .reference (.exec op srcs dsts fail) ∧
        image real point p = .reference (.exec op' srcs dsts fail) ∧ (Kept op → op' = op) := by
  cases p with
  | reference x =>
    cases x with
    | exec op srcs dsts fail =>
      obtain ⟨op₀, resolved, kept₀⟩ : ∃ op₀, LiftSourceNames.resolveRecords real.records
          (.reference (.exec op srcs dsts fail)) = .reference (.exec op₀ srcs dsts fail) ∧ (Kept op → op₀ = op) := by
        cases op <;> first
          | exact ⟨_, rfl, fun _ => rfl⟩
          | exact ⟨_, rfl, fun kept => by rcases kept with ⟨_, h⟩ | h | h | h <;> cases h⟩
      have value : image real point (.reference (.exec op srcs dsts fail)) =
          LiftIndirect.foldInstruction real.canonical real.tailSites point
            (((LiftSourceNames.canonicalPrimitive real.names op₀).map fun mapped =>
              LiftGuard.SourceInstruction.reference (.exec mapped srcs dsts fail)).getD .missingClosure) := by
        unfold image
        rw [resolved]
        rfl
      cases named : LiftSourceNames.canonicalPrimitive real.names op₀ with
      | none =>
        rw [named] at value
        exact .inr (.inl value)
      | some q =>
        rw [named] at value
        refine .inr (.inr (.inr ⟨op, q, srcs, dsts, fail, rfl, value, fun kept => ?_⟩))
        have same := kept₀ kept
        rw [same] at named
        rcases kept with ⟨T, is⟩ | is | is | is
        all_goals
          rw [is] at named ⊢
          exact (Option.some.inj named).symm
    | callFun f a mode =>
      cases mode with
      | keep d =>
        cases d with
        | zero =>
          have value : image real point (.reference (.callFun f a (.keep 0))) =
              if (real.tailSites point && LiftIndirect.forwardingReturn real.canonical
                { point with pc := point.pc + 1 }) = true then .tailClosure f a
              else .reference (.callFun f a (.keep 0)) := rfl
          split at value
          · exact .inr (.inr (.inl ⟨f, a, rfl, value⟩))
          · exact .inl value
        | succ d => exact .inl rfl
      | keepMany ds => exact .inl rfl
      | tail => exact .inl rfl
    | _ => exact .inl rfl
  | _ => exact .inl rfl

/-- A fetched instruction that is no primitive is the piece itself. -/
theorem image_plain {point : Point} {p : LiftGuard.SourceInstruction} {x : FullBeam.Instr}
    (same : image real point p = .reference x) (plain : ∀ a b c d, x ≠ .exec a b c d) : p = .reference x := by
  rcases image_cases (real := real) point p with h | h | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h, _⟩ <;> rw [h] at same
  · exact same
  · cases same
  · cases same
  · cases same
    exact (plain _ _ _ _ rfl).elim

theorem image_exec {point : Point} {p : LiftGuard.SourceInstruction} {q : Prim} {srcs : List FullBeam.Src}
    {dsts : List Nat} {fail : Option Nat} (same : image real point p = .reference (.exec q srcs dsts fail)) :
    ∃ op, p = .reference (.exec op srcs dsts fail) ∧ (Kept op → q = op) := by
  rcases image_cases (real := real) point p with h | h | ⟨_, _, _, h⟩ | ⟨op, _, _, _, _, is, h, kept⟩ <;>
    rw [h] at same
  · exact ⟨q, same, fun _ => rfl⟩
  · cases same
  · cases same
  · cases same
    exact ⟨op, is, kept⟩

/-- A fetched instruction outside the reference machine is the piece itself. -/
theorem image_other {point : Point} {p ins : LiftGuard.SourceInstruction} (same : image real point p = ins)
    (reference : ∀ x, ins ≠ .reference x) (missing : ins ≠ .missingClosure)
    (tail : ∀ f a, ins ≠ .tailClosure f a) : p = ins := by
  rcases image_cases (real := real) point p with h | h | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h, _⟩ <;> rw [h] at same
  · exact same
  · exact absurd same.symm missing
  · exact absurd same.symm (tail _ _)
  · exact absurd same.symm (reference _)

theorem image_tail {point : Point} {p : LiftGuard.SourceInstruction} {f : FullBeam.Src} {a : List FullBeam.Src}
    (same : image real point p = .tailClosure f a) :
    p = .reference (.callFun f a (.keep 0)) ∨ p = .tailClosure f a := by
  rcases image_cases (real := real) point p with h | h | ⟨_, _, is, h⟩ | ⟨_, _, _, _, _, _, h, _⟩ <;> rw [h] at same
  · exact .inr same
  · cases same
  · cases same
    exact .inl is
  · cases same

/-! ## Pieces that are no primitive -/

section
variable {point : Point} {P : Place} {regs regs' : RegFile}

/-- What the decoder says of the piece at the point. -/
theorem piece_lies (spot : Spot real point P) {p : LiftGuard.SourceInstruction} (found : P.row[P.k]? = some p) :
    SourceLies P.ctx (P.base + P.k) P.ins.opcode.val P.ins.args.val p :=
  lowerSource_lies spot.row.lowered P.k p found

theorem piece_shape (spot : Spot real point P) {p : LiftGuard.SourceInstruction} (found : P.row[P.k]? = some p)
    (last : P.k + 1 = P.row.length) : SourceShape P.ctx P.base P.ins.opcode.val P.ins.args.val p :=
  lowerSource_shape spot.row.lowered P.k p found last

/-- The row of a BIF call is one primitive instruction. -/
theorem no_bif (spot : Spot real point P) {p : LiftGuard.SourceInstruction} (found : P.row[P.k]? = some p)
    (plain : ∀ a b c d, p ≠ .reference (.exec a b c d)) : P.ins.opcode.val ∉ bifs := by
  intro member
  have loop : P.ins.opcode.val ≠ 24 := fun same => absurd (by rw [same] at member; exact member) (by decide : 24 ∉ bifs)
  have match' : P.ins.opcode.val ≠ 182 := fun same =>
    absurd (by rw [same] at member; exact member) (by decide : 182 ∉ bifs)
  have single := row_single spot.row loop match'
  have inside := spot.inside
  have shape := piece_shape spot found (by omega)
  have lies := piece_lies spot found
  cases p with
  | reference x =>
    obtain ⟨_, _, _, _, is⟩ := Shape.call shape member
    exact plain _ _ _ _ (by rw [is])
  | guard g => exact (show Quiet P.ins.opcode.val from shape).2.2.1 member
  | data d => exact (show Quiet P.ins.opcode.val from shape).2.2.1 member
  | select x => exact (show P.ins.opcode.val ≠ 64 ∧ P.ins.opcode.val ∉ bifs from shape).2 member
  | raise x => exact (show P.ins.opcode.val ≠ 64 ∧ P.ins.opcode.val ∉ bifs from shape).2 member
  | trim x => exact (show P.ins.opcode.val ≠ 64 ∧ P.ins.opcode.val ∉ bifs from shape).2 member
  | missingClosure => exact lies
  | tailClosure f a => exact lies

/-- `fall` for a piece that is neither a primitive nor a guard: it tests and moves nothing. -/
theorem fall_plain (fits : Fits real) (spot : Spot real point P) (good : Last P ∨ Good real P regs)
    {p : LiftGuard.SourceInstruction} (found : P.row[P.k]? = some p)
    (plain : ∀ a b c d, p ≠ .reference (.exec a b c d)) (noGuard : ∀ g, p ≠ .guard g) {ds : List Nat}
    {vs : List FullVal} (written : regs.writeMany ds vs = some regs')
    (listed : ∀ w ∈ ds, WriteListed P.ctx P.ins.opcode.val P.ins.args.val w)
    (quiet : P.k + 1 = P.row.length → P.ins.opcode.val ∉ enders ∧ P.ins.opcode.val ≠ 136) :
    Held real ⟨point.modAtom, point.pc + 1⟩ regs' := by
  refine fall fits spot good written listed quiet (fun last k bit => ?_) (fun last op => ?_)
  · exfalso
    obtain ⟨x, single, tests⟩ := lowered_tests spot.row.lowered bit
    have first : P.k = 0 := by
      have := congrArg List.length single
      rw [List.length_singleton] at this
      omega
    rw [single, first] at found
    obtain rfl := Option.some.inj found
    obtain ⟨_, _, _, _, ⟨_, _, is, _⟩ | ⟨g, is, _⟩⟩ := tests.operand
    · exact plain _ _ _ _ is
    · exact noGuard g is
  · exfalso
    have shape := piece_shape spot found last
    have lies := piece_lies spot found
    cases p with
    | reference x =>
      obtain ⟨_, _, _, _, _, _, _, is⟩ := Shape.move shape op
      exact plain _ _ _ _ (by rw [is])
    | guard g => exact noGuard g rfl
    | data d => exact (show Quiet P.ins.opcode.val from shape).2.2.2.1 op
    | select x => exact (show P.ins.opcode.val ≠ 64 ∧ P.ins.opcode.val ∉ bifs from shape).1 op
    | raise x => exact (show P.ins.opcode.val ≠ 64 ∧ P.ins.opcode.val ∉ bifs from shape).1 op
    | trim x => exact (show P.ins.opcode.val ≠ 64 ∧ P.ins.opcode.val ∉ bifs from shape).1 op
    | missingClosure => exact lies
    | tailClosure f a => exact lies

/-- To the next point from an instruction of the reference machine that does not end its block. -/
theorem fall_reference (fits : Fits real) (spot : Spot real point P) (good : Last P ∨ Good real P regs)
    {x : FullBeam.Instr} (found : P.row[P.k]? = some (.reference x)) (plain : ∀ a b c d, x ≠ .exec a b c d)
    (falls : ¬ Stops P.ctx P.ins.opcode.val P.ins.args.val x) {vs : List FullVal}
    (written : regs.writeMany (writesOf x) vs = some regs') : Held real ⟨point.modAtom, point.pc + 1⟩ regs' := by
  have lies : Lies P.ctx (P.base + P.k) P.ins.opcode.val P.ins.args.val x := piece_lies spot found
  refine fall_plain fits spot good found (fun a b c d same => ?_) (fun g same => ?_) written lies.writes fun last => ?_
  · cases same
    exact plain _ _ _ _ rfl
  · cases same
  · have shape : Shape P.ctx P.base P.ins.opcode.val P.ins.args.val x := piece_shape spot found last
    exact ⟨fun member => falls (shape.ends member), shape.trim⟩

end

section
variable {point : Point} {regs regs' : RegFile}

/-- A point whose registers have their types, when it is fetched. -/
theorem held_place (held : Held real point regs) {ins : LiftGuard.SourceInstruction}
    (fetched : real.folded.fetch point = some ins) : ∃ P p, Spot real point P ∧ (Last P ∨ Good real P regs) ∧
      P.row[P.k]? = some p ∧ image real point p = ins := by
  obtain ⟨P, spot, good⟩ := held (by rw [fetched]; exact Option.some_ne_none _)
  obtain ⟨p, found, same⟩ := spot.seen fetched
  exact ⟨P, p, spot, good, found, same⟩

/-- **To the next point**, from the fetched instruction. -/
theorem next_plain (fits : Fits real) (held : Held real point regs) {x : FullBeam.Instr}
    (fetched : real.folded.fetch point = some (.reference x)) (plain : ∀ a b c d, x ≠ .exec a b c d)
    (falls : ∀ ctx op args, ¬ Stops ctx op args x) {vs : List FullVal}
    (written : regs.writeMany (writesOf x) vs = some regs') : Held real ⟨point.modAtom, point.pc + 1⟩ regs' := by
  obtain ⟨P, p, spot, good, found, same⟩ := held_place held fetched
  rw [image_plain same plain] at found
  exact fall_reference fits spot good found plain (falls _ _ _) written

/-- **To the target of a jump or a wait.** -/
theorem jump_plain (fits : Fits real) (held : Held real point regs) {x : FullBeam.Instr}
    (fetched : real.folded.fetch point = some (.reference x)) (plain : ∀ a b c d, x ≠ .exec a b c d) {t : Nat}
    (target : t ∈ targetsOf x) (ends : ∀ ctx op args, Stops ctx op args x → BranchListed ctx op args t) :
    Held real ⟨point.modAtom, t⟩ regs := by
  obtain ⟨P, p, spot, good, found, same⟩ := held_place held fetched
  rw [image_plain same plain] at found
  have lies : Lies P.ctx (P.base + P.k) P.ins.opcode.val P.ins.args.val x := piece_lies spot found
  have plain' : ∀ a b c d, (.reference x : LiftGuard.SourceInstruction) ≠ .reference (.exec a b c d) := by
    intro a b c d same
    cases same
    exact plain _ _ _ _ rfl
  have total : Unmarked real P regs := unmarked_quiet spot (no_bif spot found plain')
  by_cases stops : P.k + 1 = P.row.length ∧ P.ins.opcode.val ∈ enders
  · have shape : Shape P.ctx P.base P.ins.opcode.val P.ins.args.val x := piece_shape spot found stops.1
    exact branch fits spot good (ends _ _ _ (shape.ends stops.2)) total
  · rcases lies.branches t target with ⟨next, _⟩ | listed
    · rw [next, ← spot.pc]
      refine fall_plain fits spot good found plain' (fun g same => by cases same)
        (show regs.writeMany [] [] = some regs from rfl) (fun _ member => absurd member List.not_mem_nil)
        fun last => ?_
      have shape : Shape P.ctx P.base P.ins.opcode.val P.ins.args.val x := piece_shape spot found last
      exact ⟨fun member => stops ⟨last, member⟩, shape.trim⟩
    · exact branch fits spot good listed total

/-- **To a pushed handler.** -/
theorem handler_plain (fits : Fits real) (held : Held real point regs) {slot t : Nat} {x : FullBeam.Instr}
    (is : x = .tryEnter slot t ∨ x = .catchEnter slot t) (fetched : real.folded.fetch point = some (.reference x)) :
    Free (Held real) ⟨point.modAtom, t⟩ := by
  obtain ⟨P, p, spot, good, found, same⟩ := held_place held fetched
  rw [image_plain same (by rcases is with rfl | rfl <;> exact fun _ _ _ _ same => by cases same)] at found
  have pushes := lowerSource_pushes spot.row.lowered P.k x found
  obtain ⟨op, b, atB, goes⟩ : (P.ins.opcode.val = 104 ∨ P.ins.opcode.val = 62) ∧
      ∃ b, P.ins.args.val[1]? = some b ∧ P.ctx.jumpTarget b = some t := by
    rcases is with rfl | rfl <;> exact pushes
  exact push_free fits spot good op atB goes

end

/-! ## One instruction -/

/-- **A marked BIF call returns.** Where the analysis marks a call as one that cannot fail, it does not fail on
operands whose marked register has the recorded type. It rests on the specification of these BIFs: an operand that is
no term (`oversized`) makes the call stuck, not failed. `LiftMarkedBif.marked_returns` proves it. -/
def MarkedReturns (runtime : Runtime World) (real : RealLift program) : Prop :=
  ∀ (point : Point) (P : Place) (F : Analyses) (u : Usize) (e e0 : GuardEffect) (r : U32) (ty : U16) (prim : Prim)
    (srcs : List FullBeam.Src) (dsts : List Nat) (fail : Option Nat),
    Spot real point P → FnAt real P.mi P.m F → Covers F P.i → u.val = P.i → FnLift.eff F.pruned u = ok e →
    FnLift.effect_of F.layout F.input u = ok (.Ok e0) → e.bif_total = true → e0.bif_type = some (r, ty) →
    real.folded.fetch point = some (.reference (.exec prim srcs dsts fail)) →
    ∀ (process : Process World) (regs : RegFile) (values : List FullVal),
      srcs.mapM (FullBeam.Src.read regs) = some values →
      (∀ k slot v, ty.bv.getLsbD k = true → slotOf F.base.lay r.val = some slot → regs slot = some v → Kind k v) →
      ∀ exc process' trace, prim.eval runtime point.modAtom process values ≠ .failed exc process' trace

section
variable {runtime : Runtime World} {s : State World}

theorem single_read {src : FullBeam.Src} {regs : RegFile} {values : List FullVal}
    (read : [src].mapM (FullBeam.Src.read regs) = some values) :
    ∃ v, FullBeam.Src.read regs src = some v ∧ values = [v] := by
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at read
  obtain ⟨v, one, _, rfl, same⟩ := read
  exact ⟨v, one, same.symm⟩

/-- **A primitive instruction.** -/
theorem exec_owes (fits : Fits real) (marked : MarkedReturns runtime real)
    (held : Held real s.frame.point s.frame.regs) {q : Prim} {srcs : List FullBeam.Src} {dsts : List Nat}
    {fail : Option Nat} (fetched : real.folded.fetch s.frame.point = some (.reference (.exec q srcs dsts fail))) :
    Owes (Held real) runtime s (.exec q srcs dsts fail) := by
  obtain ⟨P, p, spot, good, found, same⟩ := held_place held fetched
  obtain ⟨op, pIs, kept⟩ := image_exec same
  rw [pIs] at found
  have lies : Lies P.ctx (P.base + P.k) P.ins.opcode.val P.ins.args.val (.exec op srcs dsts fail) :=
    piece_lies spot found
  refine ⟨fun values results process trace regs read ran written => ?_,
    fun values exc process trace target read ran failIs => ?_⟩
  · refine fall fits spot good written lies.writes (fun last => ?_) (fun last k bit => ?_) (fun last opcode => ?_)
    · have shape : Shape P.ctx P.base P.ins.opcode.val P.ins.args.val (.exec op srcs dsts fail) :=
        piece_shape spot found last
      refine ⟨fun member => ?_, shape.trim⟩
      obtain ⟨opIs, _⟩ := shape.ends member
      have qIs : q = .reRaise := (kept (.inr (.inr (.inr opIs)))).trans opIs
      rw [qIs] at ran
      exact reRaise_fails ran
    · obtain ⟨x, single, tests⟩ := lowered_tests spot.row.lowered bit
      have first : P.k = 0 := by
        have := congrArg List.length single
        rw [List.length_singleton] at this
        omega
      rw [single, first] at found
      have xIs : x = .reference (.exec op srcs dsts fail) := Option.some.inj found
      obtain ⟨b, src, atB, source, ⟨prim, fail', is, keeps, proves⟩ | ⟨g, is, _⟩⟩ := tests.operand
      · have parts := is.symm.trans xIs
        injection parts with parts
        injection parts with primIs srcsIs dstsIs _
        have qIs : q = prim := by
          rw [primIs]
          exact kept (by rw [← primIs]; exact keeps)
        rw [← srcsIs] at read
        obtain ⟨v, readV, valuesIs⟩ := single_read read
        rw [qIs, valuesIs] at ran
        rw [← dstsIs] at written
        have regsIs : regs = s.frame.regs := by
          cases results with
          | nil => exact (Option.some.inj written).symm
          | cons _ _ => cases written
        refine ⟨b, src, atB, source, fun w readW => ?_⟩
        rw [regsIs, readV] at readW
        rw [← Option.some.inj readW]
        exact proves runtime _ _ _ v results trace ran k bit
      · rw [xIs] at is
        cases is
    · have shape : Shape P.ctx P.base P.ins.opcode.val P.ins.args.val (.exec op srcs dsts fail) :=
        piece_shape spot found last
      obtain ⟨a, b, src, d, args, source, slot, is⟩ := shape.move opcode
      injection is with opIs srcsIs dstsIs _
      have qIs : q = .move := (kept (.inr (.inr (.inl opIs)))).trans opIs
      rw [srcsIs] at read
      obtain ⟨v, readV, valuesIs⟩ := single_read read
      rw [qIs, valuesIs] at ran
      rw [dstsIs, move_result ran] at written
      have regsIs : regs = s.frame.regs.write d v := (Option.some.inj written).symm
      refine ⟨a, b, src, d, args, source, slot, fun w readW => ?_⟩
      have atD : s.frame.regs.write d v d = some v := if_pos rfl
      rw [regsIs, atD] at readW
      rw [← readW]
      exact readV
  · have member : target ∈ targetsOf (.exec op srcs dsts fail) := Option.mem_toList.mpr failIs
    have listed : BranchListed P.ctx P.ins.opcode.val P.ins.args.val target := by
      rcases lies.branches target member with ⟨_, is⟩ | listed
      · cases is
      · exact listed
    by_cases isBif : P.ins.opcode.val ∈ bifs
    · have loop : P.ins.opcode.val ≠ 24 := fun same =>
        absurd (by rw [same] at isBif; exact isBif) (by decide : 24 ∉ bifs)
      have match' : P.ins.opcode.val ≠ 182 := fun same =>
        absurd (by rw [same] at isBif; exact isBif) (by decide : 182 ∉ bifs)
      have single := row_single spot.row loop match'
      have inside := spot.inside
      refine branch fits spot good listed fun F fn covers u e e0 r ty here read' run mark typeIs kinds => ?_
      exact marked s.frame.point P F u e e0 r ty q srcs dsts fail spot fn covers here read' run mark typeIs fetched
        s.process s.frame.regs values read (kinds (by omega)) exc process trace ran
    · exact branch fits spot good listed (unmarked_quiet spot isBif)

theorem returns_plain (fits : Fits real) (held : Held real s.frame.point s.frame.regs) {x : FullBeam.Instr}
    (fetched : real.folded.fetch s.frame.point = some (.reference x)) (plain : ∀ a b c d, x ≠ .exec a b c d)
    {mode : CallMode} (writes : writesOf x = mode.writes) (stops : ∀ ctx op args, Stops ctx op args x → mode = .tail) :
    Returns (Held real) s mode := by
  by_cases tail : mode = .tail
  · exact .inl tail
  · exact .inr fun values regs written =>
      next_plain fits held fetched plain (fun ctx op args stop => tail (stops ctx op args stop))
        (by rw [writes]; exact written)

/-- **What every instruction owes** at its own points. -/
theorem source_owes (fits : Fits real) (marked : MarkedReturns runtime real)
    (held : Held real s.frame.point s.frame.regs)
    (caught : s.frame.caught ≠ none → Free (Held real) s.frame.point) {ins : LiftGuard.SourceInstruction}
    (fetched : real.folded.fetch s.frame.point = some ins) : SourceOwes (Held real) runtime s ins := by
  have here : ∀ regs : RegFile, regs.writeMany [] [] = some regs := fun _ => rfl
  cases ins with
  | reference x =>
    cases x with
    | exec q srcs dsts fail => exact exec_owes fits marked held fetched
    | jump t =>
      exact jump_plain fits held fetched (fun _ _ _ _ same => by cases same) (List.mem_singleton.mpr rfl)
        fun _ _ _ stops => stops
    | wait t =>
      exact jump_plain fits held fetched (fun _ _ _ _ same => by cases same) (List.mem_singleton.mpr rfl)
        fun _ _ _ stops => stops
    | waitTimeout t timeout =>
      exact ⟨next_plain fits held fetched (fun _ _ _ _ same => by cases same) (fun _ _ _ stops => stops) (here _),
        jump_plain fits held fetched (fun _ _ _ _ same => by cases same) (List.mem_singleton.mpr rfl)
          fun _ _ _ stops => False.elim stops⟩
    | tryEnter slot t =>
      exact ⟨handler_plain fits held (.inl rfl) fetched,
        next_plain fits held fetched (fun _ _ _ _ same => by cases same) (fun _ _ _ stops => stops) (here _)⟩
    | catchEnter slot t =>
      exact ⟨handler_plain fits held (.inr rfl) fetched,
        next_plain fits held fetched (fun _ _ _ _ same => by cases same) (fun _ _ _ stops => stops) (here _)⟩
    | tryEnd slot =>
      exact next_plain fits held fetched (fun _ _ _ _ same => by cases same) (fun _ _ _ stops => stops) (here _)
    | redsCheck cost =>
      exact next_plain fits held fetched (fun _ _ _ _ same => by cases same) (fun _ _ _ stops => stops) (here _)
    | nifStart m f args =>
      exact next_plain fits held fetched (fun _ _ _ _ same => by cases same) (fun _ _ _ stops => stops) (here _)
    | tryCase slot =>
      intro a b c
      exact next_plain fits held fetched (fun _ _ _ _ same => by cases same) (fun _ _ _ stops => stops)
        (vs := [a, b, c]) rfl
    | catchEnd slot =>
      have next : ∀ regs, Held real s.frame.point regs → Held real (nextPoint s) regs := fun regs held =>
        next_plain fits held fetched (fun _ _ _ _ same => by cases same) (fun _ _ _ stops => stops) (here _)
      exact ⟨next _ held, fun pending a => next _ (caught pending _)⟩
    | tryCaseEnd arg => exact trivial
    | raise cls reason trace => exact trivial
    | ret value => exact trivial
    | callLocal t srcs mode =>
      refine ⟨?_, returns_plain fits held fetched (fun _ _ _ _ same => by cases same) rfl fun _ _ _ stops => stops⟩
      obtain ⟨P, p, spot, good, found, same⟩ := held_place held fetched
      rw [image_plain same (fun _ _ _ _ same => by cases same)] at found
      have lies : Lies P.ctx (P.base + P.k) P.ins.opcode.val P.ins.args.val (.callLocal t srcs mode) :=
        piece_lies spot found
      rw [← spot.atom]
      exact entry_free fits spot.module (lies.calls t (List.mem_singleton.mpr rfl))
    | callExt m f srcs mode =>
      exact returns_plain fits held fetched (fun _ _ _ _ same => by cases same) rfl fun _ _ _ stops => stops
    | callFun f srcs mode =>
      exact returns_plain fits held fetched (fun _ _ _ _ same => by cases same) rfl fun _ _ _ stops => stops
    | apply m f srcs mode =>
      exact returns_plain fits held fetched (fun _ _ _ _ same => by cases same) rfl fun _ _ _ stops => stops
  | guard g =>
    obtain ⟨P, p, spot, good, found, same⟩ := held_place held fetched
    rw [image_other same (fun _ same => by cases same) (fun same => by cases same)
      (fun _ _ same => by cases same)] at found
    have listed : BranchListed P.ctx P.ins.opcode.val P.ins.args.val g.failure := piece_lies spot found
    refine ⟨fun value read passed => ?_, ?_⟩
    · refine fall fits spot good (here _) (fun _ member => absurd member List.not_mem_nil) (fun last => ?_)
        (fun last k bit => ?_) (fun last opcode => ?_)
      · have quiet : Quiet P.ins.opcode.val := piece_shape spot found last
        exact ⟨quiet.1, quiet.2.1⟩
      · obtain ⟨x, single, tests⟩ := lowered_tests spot.row.lowered bit
        have first : P.k = 0 := by
          have := congrArg List.length single
          rw [List.length_singleton] at this
          omega
        rw [single, first] at found
        have xIs : x = .guard g := Option.some.inj found
        obtain ⟨b, src, atB, source, ⟨_, _, is, _⟩ | ⟨g', is, subject, proves⟩⟩ := tests.operand
        · rw [xIs] at is
          cases is
        · rw [xIs] at is
          cases is
          refine ⟨b, src, atB, source, fun w readW => ?_⟩
          rw [← subject, read] at readW
          rw [← Option.some.inj readW]
          exact proves value passed k bit
      · have quiet : Quiet P.ins.opcode.val := piece_shape spot found last
        exact absurd opcode quiet.2.2.2.1
    · exact branch fits spot good listed
        (unmarked_quiet spot (no_bif spot found (fun _ _ _ _ same => by cases same)))
  | data d =>
    obtain ⟨P, p, spot, good, found, same⟩ := held_place held fetched
    rw [image_other same (fun _ same => by cases same) (fun same => by cases same)
      (fun _ _ same => by cases same)] at found
    intro results regs written
    refine fall_plain fits spot good found (fun _ _ _ _ same => by cases same) (fun _ same => by cases same) written
      (piece_lies spot found) fun last => ?_
    have quiet : Quiet P.ins.opcode.val := piece_shape spot found last
    exact ⟨quiet.1, quiet.2.1⟩
  | select x =>
    obtain ⟨P, p, spot, good, found, same⟩ := held_place held fetched
    rw [image_other same (fun _ same => by cases same) (fun same => by cases same)
      (fun _ _ same => by cases same)] at found
    intro value cases' read
    exact select_held fits spot good (piece_lies spot found) value read
  | raise x => exact trivial
  | missingClosure => exact trivial
  | tailClosure f a =>
    obtain ⟨P, p, spot, good, found, same⟩ := held_place held fetched
    show Returns (Held real) s (if s.frame.handlers.isEmpty then .tail else .keep 0)
    split
    · exact .inl rfl
    · refine .inr fun values regs written => ?_
      rcases image_tail same with is | is <;> rw [is] at found
      · exact fall_reference fits spot good found (fun _ _ _ _ same => by cases same)
          (fun stops => by cases (show CallMode.keep 0 = .tail from stops)) written
      · exact (piece_lies spot found).elim
  | trim x =>
    obtain ⟨P, p, spot, good, found, same⟩ := held_place held fetched
    rw [image_other same (fun _ same => by cases same) (fun same => by cases same)
      (fun _ _ same => by cases same)] at found
    obtain ⟨op, few, count, remaining, args, countIs⟩ := piece_lies spot found
    exact trim_held fits spot good op few args countIs

end

/-! ## The tables -/

/-- The label after a `func_info` is a free point. -/
theorem label_free (fits : Fits real) {mi : Nat} {m : beam.BeamModule} {ctx : Frontend.Context}
    {pieces : List (List LiftGuard.SourceInstruction)} (here : ModuleAt real mi m ctx pieces) {i i1 : Usize}
    {ins : beam.BeamInstr} {l label : U32} (code : m.code.val[i.val]? = some ins)
    (op : ins.opcode = beam.opcodes.OP_FUNC_INFO) (next : i1.val = i.val + 1)
    (labelled : ∃ ins' w, m.code.val[i1.val]? = some ins' ∧ ins'.opcode = beam.opcodes.OP_LABEL ∧
      ins'.args.val[0]? = some (.Unsigned w) ∧ l = UScalar.cast .U32 w) (same : l.val = label.val) {t : Nat}
    (goes : ctx.pc label.val = some t) : Free (Held real) ⟨ctx.modAtom, t⟩ := by
  obtain ⟨q, starts, offset⟩ := target_starts goes
  rw [here.module] at starts
  obtain ⟨ins', w, code', op', arg, lIs⟩ := labelled
  have labels := real_labels real here.member
  obtain ⟨w', arg', small⟩ := labels.1 i1.val ins' code' op'
  have wIs : w' = w := by
    rw [arg] at arg'
    injection arg' with arg'
    injection arg' with arg'
    exact arg'.symm
  rw [wIs] at small
  have value : w.val = label.val := by
    rw [← same, lIs, UScalar.cast_val_eq]
    have count : m.label_count.val < 2 ^ 32 := by scalar_tac
    exact (Nat.mod_eq_of_lt (lt_trans small count)).symm
  have qIs : q = i.val + 1 := by
    rw [← next]
    exact starts_unique labels starts (starts_of code' op' arg value)
  rw [qIs] at offset
  refine entry_free fits here ⟨i.val + 1, ins, Nat.succ_ne_zero _, ?_, ?_, offset⟩
  · rw [here.module]
    exact code
  · rw [op]
    simp [beam.opcodes.OP_FUNC_INFO]

/-- **Every function the tables name is entered free.** -/
theorem tables_free (fits : Fits real) :
    TablesFree (Held real) real.folded.tables.exports real.folded.tables.funs := by
  refine ⟨fun a f n pc exported => ?_, fun a i entry found => ?_⟩
  · have exported : real.raw.tables.exports a f n = .function pc := exported
    obtain ⟨k, mod, mc, modAt, mcAt, atomIs, e, member, named, arity⟩ :=
      BootEntryNarrow.source_export_origin real.projects exported
    rw [plan_program real] at modAt
    obtain ⟨m, mc', ctx, pieces, src, here, mcAt', ctxAtom, projected, _, exports⟩ :=
      module_at real (List.getElem?_eq_some_iff.mp modAt).1
    have modIs : mod = m := Option.some.inj (modAt.symm.trans here.at')
    have mcIs : mc' = mc := Option.some.inj (mcAt'.symm.trans mcAt)
    rw [modIs] at member named
    have atom : ctx.modAtom = a := by rw [ctxAtom, mcIs, atomIs]
    rw [← atom] at exported ⊢
    rw [exports] at exported
    split at exported
    · split at exported <;> cases exported
    · have goes := LiftHopGeneric.projectSource_export projected here.context exported member named arity
      obtain ⟨bytes, decoded, run, mIs⟩ := real.decoded m here.member
      have valid := Frontend.decode_module_validated run
      have unique : ∀ (i j : Usize) (l : U32), beam.validate.label_of decoded i = ok (some l) →
          beam.validate.label_of decoded j = ok (some l) → i = j := by
        obtain ⟨_, checked⟩ := Frontend.validate_module_code valid
        obtain ⟨dv, labels, _⟩ := Frontend.check_code_instrs checked
        exact BootExportNarrow.labelsUniqueF0 decoded dv labels
      have member' : e ∈ decoded.exports.val := by
        rw [mIs] at member
        exact member
      obtain ⟨i, ins, _, i1, l, code, op, _, next, labelled, same, _⟩ :=
        Frontend.validated_export_entry valid unique member'
      refine label_free fits here (i := i) (i1 := i1) ?_ op next (l := l) ?_ same goes
      · rw [mIs]
        exact code
      · rw [mIs]
        exact LiftHopGeneric.label_of_some labelled
  · have found : ((((real.names a).map Prod.swap).lookup i).bind (real.raw.tables.funs a)) = some entry := found
    obtain ⟨id, _, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨k, inside, src', table, prep⟩ := LiftClosureTables.raw_funs_internal real.projects found
    obtain ⟨_, mc, _, mcAt, atomIs, _⟩ := LiftClosureTables.prepared_unfold prep
    rw [plan_program real] at inside
    obtain ⟨m, mc', ctx, pieces, src, here, mcAt', ctxAtom, projected, funs, _⟩ := module_at real inside
    have mcIs : mc' = mc := Option.some.inj (mcAt'.symm.trans mcAt)
    have atom : ctx.modAtom = a := by rw [ctxAtom, mcIs, atomIs]
    rw [← atom] at found ⊢
    rw [funs] at found
    obtain ⟨fe, member, _, goes, _⟩ := LiftHopGeneric.projectSource_fun projected here.context found
    obtain ⟨bytes, decoded, run, mIs⟩ := real.decoded m here.member
    have member' : fe ∈ decoded.funs.val := by
      rw [mIs] at member
      exact member
    obtain ⟨j, ins, _, j1, l, code, op, _, next, labelled, same, _⟩ :=
      DecodeProj.funs_func_info_of_decoded run member'
    refine label_free fits here (i := j) (i1 := j1) ?_ op next (l := l) ?_ same goes
    · rw [mIs]
      exact code
    · rw [mIs]
      exact LiftHopGeneric.label_of_some labelled

/-! ## Every reachable state -/

section
variable {runtime : Runtime World}

/-- **One step of the folded source keeps the registers typed.** -/
theorem typed_step (fits : Fits real) (marked : MarkedReturns runtime real) {s : State World}
    (held : StateHeld (Held real) s) (inv : LiftCaughtAtHead.CaughtInv real.folded s) :
    ResultHeld (Held real) (LiftGuard.sourceStep runtime real.folded s) := by
  refine held_step held runtime real.folded (tables_free fits)
    (fun ins fetched => source_owes fits marked held.regs held.caught fetched) fun pending ins fetched => ?_
  obtain ⟨⟨handler, exc⟩, caughtIs⟩ := Option.ne_none_iff_exists'.mp pending
  obtain ⟨at', label, slot, landing⟩ := inv.caught handler exc caughtIs
  have pointIs : ∀ t, s.frame.point.pc = t → s.frame.point = ⟨s.frame.point.modAtom, t⟩ := fun t same => by
    rw [← same]
  rcases at' with onLabel | after
  · rw [pointIs _ onLabel, label] at fetched
    obtain rfl := Option.some.inj fetched
    refine .inr ⟨_, rfl, fun regs => ?_⟩
    have fetched : real.folded.fetch s.frame.point = some (.reference (.jump (handler.target + 1))) := by
      rw [pointIs _ onLabel]
      exact label
    exact jump_plain fits (held.caught pending regs) fetched (fun _ _ _ _ same => by cases same)
      (List.mem_singleton.mpr rfl) fun _ _ _ stops => stops
  · rw [pointIs _ after] at fetched
    refine .inl ⟨slot, ?_⟩
    rcases landing with landing | landing
    · exact .inl (Option.some.inj (fetched.symm.trans landing))
    · exact .inr (Option.some.inj (fetched.symm.trans landing))

/-- The registers are typed in a clean entry at a function of the tables. -/
theorem typed_entry (fits : Fits real) {entry : State World} (clean : LiftCleanEntry.CleanEntry entry)
    (tabled : LiftCleanEntry.TabledEntry real.folded entry) : StateHeld (Held real) entry := by
  have free : Free (Held real) entry.frame.point := by
    rcases tabled with ⟨f, a, exported⟩ | ⟨i, e, found, starts⟩
    · exact (tables_free fits).exported _ _ _ _ exported
    · have there := (tables_free fits).closures _ _ _ found
      rw [starts] at there
      exact there
  refine ⟨⟨fun h member => ?_, fun saved member => ?_⟩, free _, fun _ => free⟩
  · rw [clean.handlers] at member
    cases member
  · rw [clean.stack] at member
    cases member

theorem typed_steps (fits : Fits real) (marked : MarkedReturns runtime real) {s t : State World} {trace : Trace}
    (run : BeamcProofs.Opt.Extracted.ProgramSimulation.Steps
      (resumeStep (LiftGuard.sourceStep runtime real.folded)) s trace t) :
    LiftCaughtAtHead.CaughtInv real.folded s → StateHeld (Held real) s → StateHeld (Held real) t := by
  induction run with
  | refl => exact fun _ held => held
  | next step _ ih =>
    intro inv held
    have kept := LiftCaughtAtHead.step_inv runtime (LiftHopGeneric.pushesHeaded_real real) _ inv
    have typed := typed_step fits marked held inv
    rcases resumeStep_cases step with ⟨_, _, same, raw | raw⟩ | ⟨_, _, same, _⟩ | ⟨same, _⟩
    · cases same
      rw [raw] at kept typed
      exact ih kept typed
    · cases same
      rw [raw] at kept typed
      exact ih kept typed
    · cases same
    · cases same

/-- **Every state the folded source reaches from a clean entry at a function of the tables has typed registers**,
across suspensions too. -/
theorem typed_reachable (fits : Fits real) (marked : MarkedReturns runtime real) {entry s : State World}
    (clean : LiftCleanEntry.CleanEntry entry) (tabled : LiftCleanEntry.TabledEntry real.folded entry)
    (reached : BeamcProofs.Opt.Extracted.ProgramSimulation.Reachable
      (resumeStep (LiftGuard.sourceStep runtime real.folded)) entry s) : StateHeld (Held real) s := by
  obtain ⟨_, run⟩ := reached
  exact typed_steps fits marked run (clean.caughtInv real.folded) (typed_entry fits clean tabled)

/-- **Every `ReachableDrain` state has typed registers** (`drainState` changes only `world`/`mailbox`). -/
theorem typed_reachableDrain (fits : Fits real) (marked : MarkedReturns runtime real) {entry s : State World}
    (clean : LiftCleanEntry.CleanEntry entry) (tabled : LiftCleanEntry.TabledEntry real.folded entry)
    (reached : LiftCleanEntry.ReachableDrain
      (resumeStep (LiftGuard.sourceStep runtime real.folded)) entry s) : StateHeld (Held real) s := by
  have go : LiftCaughtAtHead.CaughtInv real.folded s ∧ StateHeld (Held real) s := by
    induction reached with
    | refl => exact ⟨clean.caughtInv real.folded, typed_entry fits clean tabled⟩
    | @step x y tr _ hstep ih =>
      obtain ⟨inv, held⟩ := ih
      have kept := LiftCaughtAtHead.step_inv runtime (LiftHopGeneric.pushesHeaded_real real) _ inv
      have typed := typed_step fits marked held inv
      rcases resumeStep_cases hstep with ⟨_, _, same, raw | raw⟩ | ⟨_, _, same, _⟩ | ⟨same, _⟩
      · cases same; rw [raw] at kept typed; exact ⟨kept, typed⟩
      · cases same; rw [raw] at kept typed; exact ⟨kept, typed⟩
      · cases same
      · cases same
    | @drain x pending w' _ ih =>
      exact ⟨⟨ih.1.1, ih.1.2, ih.1.3⟩, ⟨⟨ih.2.handlers, ih.2.stack⟩, ih.2.regs, ih.2.caught⟩⟩
  exact go.2

end

end BeamcProofs.Top.LiftTypedStep

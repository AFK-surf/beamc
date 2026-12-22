import BeamcProofs.Sim.BeamToSsa.LiftHeldRegs
import BeamcProofs.Sim.BeamToSsa.LiftPushEdges
import BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
import BeamcProofs.Sim.BeamToSsa.LiftSourceEnds
import BeamcProofs.Sim.BeamToSsa.LiftTerminatorFields
import BeamcProofs.Top.LiftTypedModule

/-! # Where the source machine's registers have their analysed types

`Held real point regs`: at a point of the folded source, the registers hold what the type analysis of every
function that covers the point says there. This file proves the moves of that fact: to the next point after a write
(`fall`), along a branch (`branch`), into a handler and into a function (`Free`). -/

set_option maxHeartbeats 3000000

namespace BeamcProofs.Top.LiftTypedRun

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftHeldRegs (Free)
open BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames (GuardEffect)
open BeamcProofs.Sim.BeamToSsa.LiftSourceEnds
open BeamcProofs.Sim.BeamToSsa.LiftSourceWrites
open BeamcProofs.Sim.BeamToSsa.LiftTypeWrites (effectTable effect_covers pair_dests opcode_is)
open BeamcProofs.Top.LiftHopGeneric (RealLift RegisterBelow)
open BeamcProofs.Top.LiftTypedFunction (StartsLabel Flow Bare bare_nil)
open BeamcProofs.Top.LiftTypedModule
open BeamcProofs.Top.LiftTypedRegs

variable {program : BeamcCore.Opt.ssa.SsaProgram} {real : RealLift program}

/-! ## The fact -/

/-- A row of a module and a piece in it. -/
structure Place where
  mi : Nat
  m : beam.BeamModule
  ctx : Frontend.Context
  pieces : List (List LiftGuard.SourceInstruction)
  i : Nat
  ins : beam.BeamInstr
  base : Nat
  row : List LiftGuard.SourceInstruction
  k : Nat

/-- `point` is piece `P.k` of row `P.i`. -/
structure Spot (real : RealLift program) (point : Point) (P : Place) : Prop where
  module : ModuleAt real P.mi P.m P.ctx P.pieces
  atom : P.ctx.modAtom = point.modAtom
  row : RowAt P.ctx P.pieces P.i P.ins P.base P.row
  pc : point.pc = P.base + P.k
  inside : P.k < P.row.length

/-- The analyses `F` reach the row, and the registers hold their facts: all of them before the first piece, and
those of the registers the row leaves alone before a later one. -/
def Typing (P : Place) (regs : RegFile) (F : Analyses) : Prop :=
  ∃ types, Flow F.input F.base F.pruned F.fin P.i types ∧
    (∃ (u : Usize) (e0 : GuardEffect), u.val = P.i ∧ FnLift.effect_of F.layout F.input u = ok (.Ok e0) ∧
      TypedExcept F.base.lay (Written e0) types regs) ∧
    (P.k = 0 → Typed F.base.lay types regs)

/-- A function covers the row, and the registers have the types of every one that does. -/
def Good (real : RealLift program) (P : Place) (regs : RegFile) : Prop :=
  (∃ F, FnAt real P.mi P.m F ∧ Covers F P.i) ∧
    ∀ F, FnAt real P.mi P.m F → Covers F P.i → Typing P regs F

/-- The module's last instruction, which no function covers. -/
def Last (P : Place) : Prop := P.i + 1 = P.m.code.val.length ∧ (P.ins.opcode.val = 1 ∨ P.ins.opcode.val = 3)

/-- **The registers have their analysed types at the point.** Nothing is said where nothing is fetched. -/
def Held (real : RealLift program) (point : Point) (regs : RegFile) : Prop :=
  real.folded.fetch point ≠ none → ∃ P, Spot real point P ∧ (Last P ∨ Good real P regs)

section
variable {point : Point} {P : Place}

theorem Spot.point_is (spot : Spot real point P) : point = ⟨P.ctx.modAtom, P.base + P.k⟩ :=
  congr (congrArg Point.mk spot.atom.symm) spot.pc

theorem Spot.code (spot : Spot real point P) : P.m.code.val[P.i]? = some P.ins := by
  have found := spot.row.code
  rw [spot.module.module] at found
  exact found

theorem Spot.code_in (spot : Spot real point P) {F : Analyses} (fn : FnAt real P.mi P.m F) {u : Usize}
    (here : u.val = P.i) : F.input.m.code.val[u.val]? = some P.ins := by
  rw [fn.same, here]
  exact spot.code

theorem Spot.module_in (spot : Spot real point P) {F : Analyses} (fn : FnAt real P.mi P.m F) :
    P.ctx.module = F.input.m := spot.module.module.trans fn.same.symm

/-- The piece the machine fetches at the point. -/
theorem Spot.seen (spot : Spot real point P) {ins : LiftGuard.SourceInstruction}
    (fetched : real.folded.fetch point = some ins) : ∃ p, P.row[P.k]? = some p ∧ image real point p = ins := by
  rw [spot.point_is, spot.module.fetch, spot.row.flat P.k spot.inside] at fetched
  obtain ⟨p, found, made⟩ := Option.map_eq_some_iff.mp fetched
  exact ⟨p, found, by rw [spot.point_is]; exact made⟩

end

theorem row_single {ctx : Frontend.Context} {pieces : List (List LiftGuard.SourceInstruction)} {i base : Nat}
    {ins : beam.BeamInstr} {row : List LiftGuard.SourceInstruction} (placed : RowAt ctx pieces i ins base row)
    (loop : ins.opcode.val ≠ 24) (match' : ins.opcode.val ≠ 182) : row.length = 1 := by
  rw [LiftHopGeneric.lowerSource_width placed.lowered]
  unfold Frontend.instructionWidth
  split
  · rename_i op _
    exact absurd op loop
  · rename_i op _
    exact absurd op match'
  · rfl

theorem typed_bare {lay : ssa.lift.Layout} {types : List U16} (bare : Bare types) (regs : RegFile) :
    Typed lay types regs := typed_free (fun id k _ _ => bare id k) regs

/-! ## At the start of a row -/

section
variable {mi : Nat} {m : beam.BeamModule} {ctx : Frontend.Context}
  {pieces : List (List LiftGuard.SourceInstruction)}

theorem held_at (here : ModuleAt real mi m ctx pieces) {i t : Nat} (start : ctx.offsets[i]? = some t)
    {regs : RegFile}
    (covered : i < m.code.val.length → (∃ F, FnAt real mi m F ∧ Covers F i) ∨
      (i + 1 = m.code.val.length ∧ ∃ ins, m.code.val[i]? = some ins ∧ (ins.opcode.val = 1 ∨ ins.opcode.val = 3)))
    (typed : ∀ F, FnAt real mi m F → Covers F i →
      ∃ types, Flow F.input F.base F.pruned F.fin i types ∧ Typed F.base.lay types regs) :
    Held real ⟨ctx.modAtom, t⟩ regs := by
  intro some'
  have bound : i ≤ m.code.val.length := by
    have inside := (Array.getElem?_eq_some_iff.mp start).1
    rw [here.offsets, here.module] at inside
    simp only [Frontend.instructionOffsets, List.size_toArray, List.length_scanl] at inside
    omega
  rcases Nat.lt_or_eq_of_le bound with inside | same
  · have found : m.code.val[i]? = some m.code.val[i] := List.getElem?_eq_getElem inside
    have code : ctx.module.code.val[i]? = some m.code.val[i] := by
      rw [here.module]
      exact found
    obtain ⟨base, row, placed⟩ := row_at here.run here.offsets code
    have startIs : base = t := Option.some.inj (placed.start.symm.trans start)
    refine ⟨⟨mi, m, ctx, pieces, i, m.code.val[i], base, row, 0⟩,
      ⟨here, rfl, placed, startIs.symm, placed.filled⟩, ?_⟩
    rcases covered inside with cov | ⟨stop, ins, at', op⟩
    · refine .inr ⟨cov, fun F fn covers => ?_⟩
      obtain ⟨types, flow, holds⟩ := typed F fn covers
      obtain ⟨u, _, e0, index, _, run, _⟩ := fn.passes.visit flow
      exact ⟨types, flow, ⟨u, e0, index, run, holds.except⟩, fun _ => holds⟩
    · have insIs : m.code.val[i] = ins := Option.some.inj (found.symm.trans at')
      refine .inl ⟨stop, ?_⟩
      show m.code.val[i].opcode.val = 1 ∨ m.code.val[i].opcode.val = 3
      rw [insIs]
      exact op
  · rw [same] at start
    exact (some' (here.fetch_end start)).elim

theorem next_covered (fits : Fits real) (at' : real.beam.modules.val[mi]? = some m) {F : Analyses}
    (fn : FnAt real mi m F) {i : Nat} (covers : Covers F i) :
    (∃ G, FnAt real mi m G ∧ Covers G (i + 1)) ∨ (i + 1 + 1 = m.code.val.length ∧
      ∃ ins, m.code.val[i + 1]? = some ins ∧ (ins.opcode.val = 1 ∨ ins.opcode.val = 3)) := by
  obtain ⟨low, high⟩ := covers
  by_cases more : i + 1 < F.info.end.val
  · exact .inl ⟨F, fn, by omega, more⟩
  · have stop : F.info.end.val = i + 1 := by omega
    have after := fn.after fits at'
    rw [stop] at after
    exact after

/-- The point after a `func_info` is entered with no facts. -/
theorem entry_free (fits : Fits real) (here : ModuleAt real mi m ctx pieces) {t : Nat} (entry : EntryTarget ctx t) :
    Free (Held real) ⟨ctx.modAtom, t⟩ := by
  obtain ⟨index, info, nonzero, code, op, offset⟩ := entry
  rw [here.module] at code
  obtain ⟨j, rfl⟩ : ∃ j, index = j + 1 := ⟨index - 1, by omega⟩
  have code : m.code.val[j]? = some info := code
  intro regs
  refine held_at here offset (fun _ => .inl (entry_covered fits here.at' code op)) fun F fn covers => ?_
  obtain ⟨types, flow, bare⟩ := fn.entry_flow fits here.at' code op covers
  exact ⟨types, flow, typed_bare bare regs⟩

/-- **At a label**, from the facts every covering function has there. -/
theorem held_label (fits : Fits real) (here : ModuleAt real mi m ctx pieces) {i t : Nat} {v : U32}
    (goes : ctx.pc v.val = some t) {regs : RegFile} (cov : ∃ F, FnAt real mi m F ∧ Covers F i)
    (each : ∀ F, FnAt real mi m F → Covers F i → ∃ p facts, StartsLabel F.input.m p v ∧
      Flow F.input F.base F.pruned F.fin p facts ∧ Typed F.base.lay facts regs) :
    Held real ⟨ctx.modAtom, t⟩ regs := by
  obtain ⟨q, starts, offset⟩ := target_starts goes
  rw [here.module] at starts
  have labels := real_labels real here.member
  have there : ∀ F, FnAt real mi m F → Covers F i →
      ∃ facts, Flow F.input F.base F.pruned F.fin q facts ∧ Typed F.base.lay facts regs := by
    intro F fn covers
    obtain ⟨p, facts, startsP, flow, typed⟩ := each F fn covers
    rw [fn.same] at startsP
    have same : p = q := starts_unique labels startsP starts
    rw [same] at flow
    exact ⟨facts, flow, typed⟩
  obtain ⟨F, fn, covers⟩ := cov
  obtain ⟨facts, flow, _⟩ := there F fn covers
  have inside : Covers F q := fn.passes.reached_range flow.reached
  refine held_at here offset (fun _ => .inl ⟨F, fn, inside⟩) fun G fnG inG => ?_
  obtain ⟨start, stop⟩ := covers_same fits here.at' fn fnG inside inG
  obtain ⟨low, high⟩ := covers
  exact there G fnG ⟨by omega, by omega⟩

end

/-! ## To the next point -/

section
variable {point : Point} {P : Place} {regs regs' : RegFile}

/-- After a row's last piece, from what each function's transfer gives. -/
theorem next_held (fits : Fits real) (spot : Spot real point P) (last : P.k + 1 = P.row.length)
    (good : Last P ∨ Good real P regs) (notEnd : P.ins.opcode.val ∉ enders)
    (step : ∀ G, FnAt real P.mi P.m G → Covers G P.i → ∀ (u : Usize) (e0 : GuardEffect) (slice out : Slice U16),
      u.val = P.i → FnLift.effect_of G.layout G.input u = ok (.Ok e0) →
      TypedExcept G.base.lay (Written e0) slice.val regs → (P.k = 0 → Typed G.base.lay slice.val regs) →
      FnLift.transfer_types G.base G.input u e0 slice = ok out → Typed G.base.lay out.val regs') :
    Held real ⟨point.modAtom, point.pc + 1⟩ regs' := by
  rw [← spot.atom, spot.pc]
  have next : P.ctx.offsets[P.i + 1]? = some (P.base + P.k + 1) := by
    rw [spot.row.next, ← last, Nat.add_assoc]
  rcases good with ⟨stop, _⟩ | ⟨⟨F, fn, covers⟩, all⟩
  · intro some'
    rw [stop] at next
    exact (some' (spot.module.fetch_end next)).elim
  · refine held_at spot.module next (fun _ => next_covered fits spot.module.at' fn covers) fun G fnG inNext => ?_
    by_cases inG : Covers G P.i
    · obtain ⟨types, flow, ⟨u, e0, here, run, typed⟩, whole⟩ := all G fnG inG
      obtain ⟨u', _, e0', here', _, run', next', _⟩ := fnG.passes.visit flow
      have sameU : u' = u := UScalar.eq_of_val_eq (here'.trans here.symm)
      rw [sameU] at run' next'
      have sameE : e0' = e0 := core.result.Result.Ok.inj (Result.ok_injective (run'.symm.trans run))
      rw [sameE] at next'
      have indexed := LiftRegisters.indexed_of_getElem? G.input.m.code u P.ins (spot.code_in fnG here)
      have ends : e0.terminator = false :=
        LiftTerminatorFields.Worker.effect_of G.layout G.input u indexed (not_terminator notEnd) _ run
      obtain ⟨types', flow', after⟩ := next' ends (by obtain ⟨_, high⟩ := inNext; exact high)
      refine ⟨types', flow', ?_⟩
      rcases after with none' | ⟨slice, out, typesIs, transfer, fewer⟩
      · rw [none']
        exact typed_bare bare_nil regs'
      · rw [typesIs] at typed whole
        exact Typed.fewer (step G fnG inG u e0 slice out here run typed whole transfer) fewer
    · obtain ⟨low, high⟩ := inNext
      have start : G.info.start.val = P.i + 1 := by
        by_contra other
        exact inG ⟨by omega, by omega⟩
      obtain ⟨types, flow, bare⟩ := fnG.passes.flow_start (by omega)
      rw [start] at flow
      exact ⟨types, flow, typed_bare bare regs'⟩

/-- **To the next point after a write.** A type test proves the tested register's kinds, and a move carries them;
both only matter after the row's last piece. -/
theorem fall (fits : Fits real) (spot : Spot real point P) (good : Last P ∨ Good real P regs) {ds : List Nat}
    {vs : List FullVal} (written : regs.writeMany ds vs = some regs')
    (listed : ∀ w ∈ ds, WriteListed P.ctx P.ins.opcode.val P.ins.args.val w)
    (quiet : P.k + 1 = P.row.length → P.ins.opcode.val ∉ enders ∧ P.ins.opcode.val ≠ 136)
    (tested : P.k + 1 = P.row.length → ∀ k, TestBit P.ins.opcode.val k →
      ∃ b src, P.ins.args.val[1]? = some b ∧ P.ctx.src b = some src ∧
        ∀ v, FullBeam.Src.read regs' src = some v → Kind k v)
    (moved : P.k + 1 = P.row.length → P.ins.opcode.val = 64 → ∃ a b src d, P.ins.args.val = [a, b] ∧
      P.ctx.src a = some src ∧ Frontend.register b = some d ∧
        ∀ v, regs' d = some v → FullBeam.Src.read regs src = some v) :
    Held real ⟨point.modAtom, point.pc + 1⟩ regs' := by
  have carried : ∀ G, FnAt real P.mi P.m G → ∀ (u : Usize) (e0 : GuardEffect) (types : List U16), u.val = P.i →
      FnLift.effect_of G.layout G.input u = ok (.Ok e0) → TypedExcept G.base.lay (Written e0) types regs →
      TypedExcept G.base.lay (Written e0) types regs' := by
    intro G fnG u e0 types here run typed
    have lay : G.layout.lay = G.base.lay := fnG.passes.lay
    refine typed.write (fun w member id at' => ?_) written
    exact listed_written (by rw [lay]; exact fnG.small) (spot.code_in fnG here) run (spot.module_in fnG)
      (listed w member) (by rw [lay]; exact at')
  by_cases last : P.k + 1 = P.row.length
  · obtain ⟨notEnd, notTrim⟩ := quiet last
    refine next_held fits spot last good notEnd fun G fnG inG u e0 slice out here run typed whole transfer => ?_
    obtain ⟨low, high⟩ := inG
    have atIndex := spot.code_in fnG here
    have below : ∀ c ∈ P.ins.args.val, RegisterBelow G.base.lay c := fnG.inside P.i P.ins low high spot.code
    refine typed_next atIndex transfer (trim_zero atIndex notTrim run) (carried G fnG u e0 _ here run typed) ?_ ?_
    · intro r t test k on slot at' v read
      obtain ⟨testedRun, b, found, named⟩ := tested_parts test
      obtain ⟨b', src, found', source, holds⟩ := tested last k (tested_bit testedRun on)
      have bIs : b' = b := Option.some.inj (found'.symm.trans found)
      rw [bIs] at source
      obtain ⟨w, _, srcIs, slotIs⟩ := slot_of_rid named source (below b (List.mem_of_getElem? found))
      have wIs : w = slot := Option.some.inj (slotIs.symm.trans at')
      rw [srcIs, wIs] at holds
      exact holds v read
    · intro d m dest source k on slot at' v read
      by_cases op : P.ins.opcode.val = 64
      · obtain ⟨a, b, src, w, args, sourceA, regB, carry⟩ := moved last op
        obtain ⟨namedB, origin⟩ := move_parts op args dest source
        obtain ⟨r, namedA, bit⟩ := origin k on
        have inA : RegisterBelow G.base.lay a := below a (by rw [args]; exact List.mem_cons_self)
        have inB : RegisterBelow G.base.lay b :=
          below b (by rw [args]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        have sourceB : P.ctx.src b = some (.reg w) := by
          show ((Frontend.register b).map FullBeam.Src.reg <|>
            (Frontend.immediate P.ctx.link P.ctx.module P.ctx.literals b).map FullBeam.Src.lit) = _
          rw [regB]
          rfl
        obtain ⟨w', regB', _, slotB⟩ := slot_of_rid namedB sourceB inB
        have wIs : w' = w := Option.some.inj (regB'.symm.trans regB)
        have slotIs : slot = w := by
          rw [wIs] at slotB
          exact Option.some.inj (at'.symm.trans slotB)
        rw [slotIs] at read
        obtain ⟨wa, _, srcIs, slotA⟩ := slot_of_rid namedA sourceA inA
        have old := carry v read
        rw [srcIs] at old
        have single := row_single spot.row (by omega) (by omega)
        exact whole (by omega) r.val k bit (fun none' => none') wa slotA v old
      · exact absurd dest (no_move op d)
  · have more : P.k + 1 < P.row.length := by
      have := spot.inside
      omega
    rcases good with ⟨_, op⟩ | ⟨cov, all⟩
    · have single := row_single spot.row (by omega) (by omega)
      omega
    · rw [← spot.atom, spot.pc]
      intro _
      refine ⟨{ P with k := P.k + 1 }, ⟨spot.module, rfl, spot.row, rfl, more⟩, .inr ⟨cov, fun G fnG inG => ?_⟩⟩
      obtain ⟨types, flow, ⟨u, e0, here, run, typed⟩, _⟩ := all G fnG inG
      exact ⟨types, flow, ⟨u, e0, here, run, carried G fnG u e0 types here run typed⟩,
        fun zero => absurd zero (Nat.succ_ne_zero _)⟩

/-! ## Along a branch -/

/-- No covering function marks the instruction as one that cannot fail, for these registers. -/
def Unmarked (real : RealLift program) (P : Place) (regs : RegFile) : Prop :=
  ∀ F, FnAt real P.mi P.m F → Covers F P.i → ∀ (u : Usize) (e e0 : GuardEffect) (r : U32) (ty : U16),
    u.val = P.i → FnLift.eff F.pruned u = ok e → FnLift.effect_of F.layout F.input u = ok (.Ok e0) →
    e.bif_total = true → e0.bif_type = some (r, ty) →
    (P.k = 0 → ∀ k slot v, ty.bv.getLsbD k = true → slotOf F.base.lay r.val = some slot → regs slot = some v →
      Kind k v) → False

/-- Only the BIF calls are ever marked. -/
theorem unmarked_quiet (spot : Spot real point P) (quiet : P.ins.opcode.val ∉ bifs) : Unmarked real P regs := by
  intro F fn _ u _ e0 r ty here _ run _ typeIs _
  have indexed := LiftRegisters.indexed_of_getElem? F.input.m.code u P.ins (spot.code_in fn here)
  have fields := LiftBifFields.Worker.effect_of F.layout F.input u indexed (not_bif quiet) _ run
  have none' : e0.bif_type = none := (Prod.mk.inj fields).1
  rw [none'] at typeIs
  cases typeIs

/-- **To a label the row lists as an edge.** -/
theorem edge_held (fits : Fits real) (spot : Spot real point P) (good : Good real P regs) {t : Nat} {label : U32}
    (goes : P.ctx.pc label.val = some t) (total : Unmarked real P regs)
    (edge : ∀ F, FnAt real P.mi P.m F → ∀ (u : Usize) (e0 : GuardEffect), u.val = P.i →
      FnLift.effect_of F.layout F.input u = ok (.Ok e0) → label ∈ e0.edges.val) :
    Held real ⟨point.modAtom, t⟩ regs := by
  rw [← spot.atom]
  refine held_label fits spot.module goes good.1 fun F fn covers => ?_
  obtain ⟨types, flow, ⟨u, e0, here, run, typed⟩, whole⟩ := good.2 F fn covers
  obtain ⟨u', e, e0', here', read, run', _, edges, _, marked⟩ := fn.passes.visit flow
  have sameU : u' = u := UScalar.eq_of_val_eq (here'.trans here.symm)
  rw [sameU] at run' read
  have sameE : e0' = e0 := core.result.Result.Ok.inj (Result.ok_injective (run'.symm.trans run))
  rw [sameE] at edges marked
  have unmarked : e.bif_total = false := by
    rcases Bool.eq_false_or_eq_true e.bif_total with mark | mark
    · obtain ⟨r, ty, x, typeIs, xAt, has⟩ := marked mark
      exact (total F fn covers u e e0 r ty here read run mark typeIs fun first k slot v on at' readV =>
        whole first r.val k ⟨x, xAt, has k on⟩ (fun none' => none') slot at' v readV).elim
    · exact mark
  obtain ⟨p, facts, starts, flow', failed⟩ := edges unmarked label (edge F fn u e0 here run)
  refine ⟨p, facts, starts, flow', ?_⟩
  rcases failed with none' | ⟨slice, more, typesIs, failure, fewer⟩
  · rw [none']
    exact typed_bare bare_nil regs
  · rw [typesIs] at typed
    exact Typed.fewer (typed_failure typed failure) fewer

/-- **Along the branch of a decoded instruction.** -/
theorem branch (fits : Fits real) (spot : Spot real point P) (good : Last P ∨ Good real P regs) {t : Nat}
    (listed : BranchListed P.ctx P.ins.opcode.val P.ins.args.val t) (total : Unmarked real P regs) :
    Held real ⟨point.modAtom, t⟩ regs := by
  obtain ⟨b, found, goes, which⟩ := listed
  rcases good with ⟨_, op⟩ | good
  · exfalso
    rcases op with op | op
    all_goals
      rw [op] at which
      rcases which with inTable | other | other | other
      · exact absurd inTable List.not_mem_nil
      all_goals omega
  · obtain ⟨label, bIs, nonzero, target⟩ := jump_label goes
    rw [bIs] at found
    refine edge_held fits spot good target total fun F fn u e0 here run => ?_
    have atIndex := spot.code_in fn here
    rcases which with inTable | op | op | op
    · exact (effect_covers atIndex run).labels 0 inTable label found nonzero
    · exact (pair_dests atIndex (.inl op) run).1 label found
    · exact (pair_dests atIndex (.inr op) run).1 label found
    · exact (LiftBsMatchWrites.match_dests atIndex op run).1 label found

theorem label_of_label (label : U32) : ssa.lift.label_of (.Label label) = ok label := by
  simp [ssa.lift.label_of]

/-- **Into a pushed handler**, with no facts. -/
theorem push_free (fits : Fits real) (spot : Spot real point P) (good : Last P ∨ Good real P regs) {t : Nat}
    (op : P.ins.opcode.val = 104 ∨ P.ins.opcode.val = 62) {b : beam.BeamArg} (found : P.ins.args.val[1]? = some b)
    (goes : P.ctx.jumpTarget b = some t) : Free (Held real) ⟨point.modAtom, t⟩ := by
  intro any
  rcases good with ⟨_, last⟩ | good
  · omega
  · obtain ⟨label, bIs, _, target⟩ := jump_label goes
    rw [bIs] at found
    rw [← spot.atom]
    refine held_label fits spot.module target good.1 fun F fn covers => ?_
    obtain ⟨types, flow, _⟩ := good.2 F fn covers
    obtain ⟨u, _, e0, here, _, run, _, _, handler, _⟩ := fn.passes.visit flow
    have isPush : P.ins.opcode = 104#u16 ∨ P.ins.opcode = 62#u16 :=
      op.imp (opcode_is (op := 104#u16)) (opcode_is (op := 62#u16))
    obtain ⟨y, isCatch, pushed⟩ :=
      LiftPushEdges.push_label (spot.code_in fn here) isPush run found (label_of_label label)
    obtain ⟨p, facts, starts, flow', bare⟩ := handler y label isCatch pushed
    exact ⟨p, facts, starts, flow', typed_bare bare any⟩

theorem destination_among {α : Type} (kind : ssa.SwitchKind) (value : FullVal) (cases : List (FullVal × α))
    (fallback : α) : LiftSsaExt.selectDestination kind value cases fallback = fallback ∨
      ∃ c ∈ cases, LiftSsaExt.selectDestination kind value cases fallback = c.2 := by
  cases found : cases.find? fun (key, _) => LiftSsaExt.selectMatches kind value key with
  | none => exact .inl (by simp only [LiftSsaExt.selectDestination, found, Option.map_none, Option.getD_none])
  | some c =>
    exact .inr ⟨c, List.mem_of_find?_eq_some found,
      by simp only [LiftSsaExt.selectDestination, found, Option.map_some, Option.getD_some]⟩

/-- **To the destination of a `select`.** -/
theorem select_held (fits : Fits real) (spot : Spot real point P) (good : Last P ∨ Good real P regs)
    {x : LiftGuard.SourceSelect} (listed : SelectListed P.ctx P.ins.opcode.val P.ins.args.val x) (value : FullVal)
    {read : List (FullVal × Nat)} (run : x.readCases regs = some read) :
    Held real ⟨point.modAtom, LiftSsaExt.selectDestination x.kind value read x.fallback⟩ regs := by
  have opcode := listed.opcode
  rcases good with ⟨_, last⟩ | good
  · omega
  · have total : Unmarked real P regs :=
      unmarked_quiet spot (by rcases opcode with op | op <;> (rw [op]; decide))
    have isSelect : P.ins.opcode = 59#u16 ∨ P.ins.opcode = 60#u16 :=
      opcode.imp (opcode_is (op := 59#u16)) (opcode_is (op := 60#u16))
    rcases destination_among x.kind value read x.fallback with same | ⟨c, member, same⟩
    · rw [same]
      obtain ⟨b, found, goes⟩ := listed.fallback
      obtain ⟨label, bIs, _, target⟩ := jump_label goes
      rw [bIs] at found
      exact edge_held fits spot good target total fun F fn u e0 here run =>
        (LiftSelectEdges.select_edges (spot.code_in fn here) isSelect run).1 _ label found (label_of_label label)
    · rw [same]
      obtain ⟨l, found, targets⟩ := listed.cases
      obtain ⟨q, inCases, made⟩ := BeamcProofs.Frontend.mapM_mem run member
      obtain ⟨w, _, cIs⟩ := Option.map_eq_some_iff.mp made
      have second : c.2 = q.2 := by rw [← cIs]
      rw [second]
      obtain ⟨n, b, odd, inList, goes⟩ := targets q inCases
      obtain ⟨label, bIs, _, target⟩ := jump_label goes
      rw [bIs] at inList
      exact edge_held fits spot good target total fun F fn u e0 here run =>
        (LiftSelectEdges.select_edges (spot.code_in fn here) isSelect run).2 _ (alloc.vec.Vec.deref l) n _ label
          found rfl odd (by rw [BeamcProofs.Ssa.deref_val]; exact inList) (label_of_label label)

/-- **After `trim`.** -/
theorem trim_held (fits : Fits real) (spot : Spot real point P) (good : Last P ∨ Good real P regs)
    {x : LiftGuard.SourceTrim} (op : P.ins.opcode.val = 136) (few : x.count ≤ 1024) {count remaining : U64}
    (args : P.ins.args.val = [.Unsigned count, .Unsigned remaining]) (countIs : x.count = count.val) :
    Held real ⟨point.modAtom, point.pc + 1⟩ (x.regs regs) := by
  have single := row_single spot.row (by omega) (by omega)
  have inside := spot.inside
  refine next_held fits spot (by omega) good (by rw [op]; decide)
    fun G fnG _ u e0 slice out here run _ whole transfer => ?_
  have atIndex := spot.code_in fnG here
  have opcode : P.ins.opcode = 136#u16 := opcode_is (op := 136#u16) op
  obtain ⟨_, _, trim⟩ := LiftFrame.trim_effect_fields atIndex opcode args run
  refine typed_trim atIndex opcode transfer fnG.small ?_ (whole (by omega))
  rw [trim, UScalar.cast_val_eq, countIs]
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)

end

end BeamcProofs.Top.LiftTypedRun

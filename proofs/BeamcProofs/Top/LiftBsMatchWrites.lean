import BeamcProofs.Sim.BeamToSsa.LiftBsMatchDecode
import BeamcProofs.Sim.BeamToSsa.LiftSourceWrites
import BeamcProofs.Top.LiftHop.BsMatchCommand

/-! # The effect row of `bs_match` lists the destination of every command

The lifter walks the command list by the length of each command and records the last operand of a read. The front
end decodes the same list into commands (`Frontend.matchCommands`); `match_dests` says that the destination of every
decoded command is in the row, and that the row branches to the failure label. -/

set_option maxHeartbeats 3000000

namespace BeamcProofs.Top.LiftBsMatchWrites

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Frontend
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftLiteral
open BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames (GuardEffect)
open BeamcProofs.Sim.BeamToSsa.LiftTypeFlow (vec_read vec_push loop_relates)
open BeamcProofs.Sim.BeamToSsa.LiftTypeWrites (use_same def_adds opcode_is)
open BeamcProofs.Sim.BeamToSsa.LiftSourceWrites (commandDst)
open scoped BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

open private MatchCommand MatchCommand.ensure MatchCommand.get MatchCommand.skip MatchCommand.tail
  MatchCommand.equal from BeamcProofs.Frontend.DecodeInstructions

section
variable {s : FnLift} {input : LiftInput} {i : U32}

theorem defines_integer (named : input.m.atoms.val[i.val]? = some "integer") :
    FnLift.bs_cmd_defines s input (.Atom i) = ok true := by
  obtain ⟨_, eq, spelled⟩ := deref_small (s := "integer") (by decide +kernel)
  simp only [FnLift.bs_cmd_defines, atom_name_atom named, eq, spelled, bind_ok, Str.Insts.CoreCmpPartialEqStr.eq,
    Slice.from_val, ite_true, spell_2_2]

theorem defines_binary (named : input.m.atoms.val[i.val]? = some "binary") :
    FnLift.bs_cmd_defines s input (.Atom i) = ok true := by
  obtain ⟨_, eq, spelled⟩ := deref_small (s := "binary") (by decide +kernel)
  simp only [FnLift.bs_cmd_defines, atom_name_atom named, eq, spelled, bind_ok, Str.Insts.CoreCmpPartialEqStr.eq,
    Slice.from_val, ite_true, ite_false, Bool.false_eq_true, spell_3_2, spell_3_3]

theorem defines_tail (named : input.m.atoms.val[i.val]? = some "get_tail") :
    FnLift.bs_cmd_defines s input (.Atom i) = ok true := by
  obtain ⟨_, eq, spelled⟩ := deref_small (s := "get_tail") (by decide +kernel)
  simp only [FnLift.bs_cmd_defines, atom_name_atom named, eq, spelled, bind_ok, Str.Insts.CoreCmpPartialEqStr.eq,
    Slice.from_val, ite_true, ite_false, Bool.false_eq_true, spell_5_2, spell_5_3, spell_5_5]

/-- One decoded command: the lifter takes the same operands, and records its destination, the last of them. -/
theorem command_shape {nm : String} {rest : List beam.BeamArg} {c : BsMatchCommand} {idx : Usize}
    (named : input.m.atoms.val[i.val]? = some nm) (shape : BsCommandArgs nm rest c) :
    ∃ n : Usize, FnLift.bs_cmd_len s input (.Atom i) idx = ok (.Ok n) ∧ n.val = bsCmdWidth nm ∧
      ∀ b, commandDst c = some b →
        FnLift.bs_cmd_defines s input (.Atom i) = ok true ∧ 0 < n.val ∧ rest[n.val - 1]? = some b := by
  cases c with
  | ensure width unit =>
    cases unit with
    | none =>
      obtain ⟨rfl, -⟩ := shape
      exact ⟨1#usize, cmd_len_exactly named, by simp [bsCmdWidth], fun b dst => by cases dst⟩
    | some unit =>
      obtain ⟨rfl, -⟩ := shape
      exact ⟨2#usize, cmd_len_least named, by simp [bsCmdWidth], fun b dst => by cases dst⟩
  | get binary flags size unit dst =>
    obtain ⟨rfl, x, u, tail, rfl, -⟩ := shape
    cases binary with
    | false =>
      exact ⟨5#usize, cmd_len_integer named, by simp [bsCmdWidth], fun b dst => by
        cases dst
        exact ⟨defines_integer named, by decide, rfl⟩⟩
    | true =>
      exact ⟨5#usize, cmd_len_binary named, by simp [bsCmdWidth], fun b dst => by
        cases dst
        exact ⟨defines_binary named, by decide, rfl⟩⟩
  | skip size =>
    obtain ⟨rfl, -⟩ := shape
    exact ⟨1#usize, cmd_len_skip named, by simp [bsCmdWidth], fun b dst => by cases dst⟩
  | tail dst =>
    obtain ⟨rfl, x, y, tail, rfl⟩ := shape
    exact ⟨3#usize, cmd_len_tail named, by simp [bsCmdWidth], fun b dst => by
      cases dst
      exact ⟨defines_tail named, by decide, rfl⟩⟩
  | equal width value =>
    obtain ⟨rfl, -⟩ := shape
    exact ⟨3#usize, cmd_len_equal named, by simp [bsCmdWidth], fun b dst => by cases dst⟩

/-- What the walk over the commands from position `k` leaves. -/
def Commands (s : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) (c : GuardEffect × Usize)
    (out : core.result.Result GuardEffect beamc_core.CompileError) : Prop :=
  ∀ e', out = .Ok e' → (∀ r ∈ c.1.defs.val, r ∈ e'.defs.val) ∧ c.1.edges = e'.edges ∧
    ∀ cs, bsMatchCommands input.m (l.val.drop c.2.val) = some cs → ∀ command ∈ cs, ∀ b, commandDst command = some b →
      ∀ r, FnLift.rid s b = ok (some r) → r ∈ e'.defs.val

theorem command_loop {idx k : Usize} {l : Slice beam.BeamArg} {e : GuardEffect}
    {out : core.result.Result GuardEffect beamc_core.CompileError}
    (run : FnLift.effect_of_loop51 s input.atoms input.extra input.m.name input.m.atoms input.m.exports
      input.m.imports input.m.funs input.m.literals input.m.records input.m.lines input.m.type_chunk input.m.code
      input.m.max_opcode input.m.label_count input.m.function_count input.m.locals input.m.strings
      input.m.line_files input.m.meta_chunk input.m.attr_chunk input.m.cinf_chunk input.m.on_load input.m.nifs
      input.m.code_format input.mc input.lits idx e l k = ok out) : Commands s input l (e, k) out := by
  unfold FnLift.effect_of_loop51 at run
  refine loop_relates _ (Commands s input l) ?_ ?_ (x := (e, k)) run
  · rintro ⟨e, k⟩ ⟨e', k'⟩ out step later final finalIs
    obtain ⟨grown, edges, listed⟩ := later final finalIs
    simp only [FnLift.effect_of_loop51.body] at step
    split at step
    · obtain ⟨a, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨status, lengthRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have lengthRun : FnLift.bs_cmd_len s input a idx = ok status := lengthRun
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      | Ok n =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨last, sum, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · obtain ⟨defines, definesRun, step⟩ := (bind_eq_ok _ _ _).mp step
          have definesRun : FnLift.bs_cmd_defines s input a = ok defines := definesRun
          obtain ⟨e1, added, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨width, widthRun, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨next, nextRun, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
          have lastVal := LiftF0Rows.usize_add_val sum
          have widthVal := LiftF0Rows.usize_add_val widthRun
          have nextVal := LiftF0Rows.usize_add_val nextRun
          have one : (1#usize).val = 1 := rfl
          have at' := LiftTypeFlow.slice_read read
          have inside := (List.getElem?_eq_some_iff.mp at').1
          have here := (List.getElem?_eq_some_iff.mp at').2
          have opened : l.val.drop k.val = a :: l.val.drop (k.val + 1) := by
            rw [List.drop_eq_getElem_cons inside, here]
          have kept : e1.edges = e.edges ∧ (∀ r ∈ e.defs.val, r ∈ e1.defs.val) := by
            cases defines with
            | true =>
              simp only [ite_true] at added
              obtain ⟨_, _, added⟩ := (bind_eq_ok _ _ _).mp added
              exact ⟨(def_adds added).1, (def_adds added).2.1⟩
            | false =>
              simp only [Bool.false_eq_true, ite_false] at added
              obtain rfl := Result.ok_injective added
              exact ⟨rfl, fun _ member => member⟩
          dsimp only at grown edges listed
          refine ⟨fun r member => grown r (kept.2 r member), kept.1.symm.trans edges, ?_⟩
          intro cs decoded command member b dst r named
          dsimp only at decoded
          rw [opened] at decoded
          cases cs with
          | nil => cases member
          | cons c cs =>
            obtain ⟨tag, nm, rest, same, spelled, _, _, rest', shape⟩ := bsMatchCommands_cons decoded
            obtain ⟨rfl, rfl⟩ := List.cons.inj same
            obtain ⟨n', lengthIs, widthIs, dests⟩ := command_shape (s := s) (idx := idx) spelled shape
            have sameLength : n' = n :=
              (core.result.Result.Ok.inj (Result.ok_injective (lengthRun.symm.trans lengthIs))).symm
            rw [sameLength] at widthIs dests
            rcases List.mem_cons.mp member with rfl | later
            · obtain ⟨definesIs, positive, found⟩ := dests b dst
              obtain rfl := Result.ok_injective (definesRun.symm.trans definesIs)
              simp only [ite_true] at added
              obtain ⟨operand, readLast, added⟩ := (bind_eq_ok _ _ _).mp added
              have atLast := LiftTypeFlow.slice_read readLast
              rw [List.getElem?_drop] at found
              have position : k.val + 1 + (n.val - 1) = last.val := by omega
              rw [position, atLast] at found
              obtain rfl := Option.some.inj found
              exact grown r ((def_adds added).2.2 r named)
            · refine listed cs ?_ command later b dst r named
              rw [List.drop_drop] at rest'
              have position : k.val + 1 + bsCmdWidth nm = next.val := by omega
              rw [position] at rest'
              exact rest'
    · cases Result.ok_injective step
  · rintro ⟨e, k⟩ out step final finalIs
    subst finalIs
    simp only [FnLift.effect_of_loop51.body] at step
    split at step
    · obtain ⟨a, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨status, lengthRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      | Ok n =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨last, sum, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases ControlFlow.done.inj (Result.ok_injective step)
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
    · rename_i past
      obtain rfl := core.result.Result.Ok.inj (ControlFlow.done.inj (Result.ok_injective step))
      refine ⟨fun _ member => member, rfl, ?_⟩
      intro cs decoded command member
      have past' : ¬ k.val < l.val.length := by simpa [Slice.len] using past
      dsimp only at decoded
      rw [List.drop_eq_nil_of_le (by omega), bsMatchCommands_nil] at decoded
      cases Option.some.inj decoded
      cases member

/-- **The row of `bs_match`** branches to the failure label and lists every destination of its commands. -/
theorem match_dests {j : Usize} {ins : beam.BeamInstr} {e : GuardEffect}
    (atIndex : input.m.code.val[j.val]? = some ins) (op : ins.opcode.val = 182)
    (run : FnLift.effect_of s input j = ok (.Ok e)) :
    (∀ label, ins.args.val[0]? = some (.Label label) → label ∈ e.edges.val) ∧
    ∀ (a : beam.BeamArg) (l : Slice beam.BeamArg) (cs : List BsMatchCommand), ins.args.val[2]? = some a →
      ssa.lift.list_of a = ok l → bsMatchCommands input.m l.val = some cs → ∀ command ∈ cs, ∀ b,
        commandDst command = some b → ∀ r, FnLift.rid s b = ok (some r) → r ∈ e.defs.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  have op := opcode_is (op := 182#u16) op
  rw [op] at run
  reduce_at run
  obtain ⟨a0, read0, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨label, labelOf, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1, used, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨a', read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨l', listed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨-, edges, dests⟩ := command_loop (s := s) (input := input) run e rfl
  refine ⟨fun l failArg => ?_, fun a l cs listArg listOf decoded => ?_⟩
  · obtain rfl := Option.some.inj (failArg.symm.trans (vec_read read0))
    obtain rfl := Result.ok_injective labelOf
    have listed0 : l ∈ v.val := by
      rw [vec_push pushed]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have usedEdges : e1.edges = v := (use_same used).2
    have edges : e1.edges = e.edges := edges
    rw [← edges, usedEdges]
    exact listed0
  · obtain rfl := Option.some.inj (listArg.symm.trans (vec_read read))
    obtain rfl := Result.ok_injective (listOf.symm.trans listed)
    exact dests cs (by simpa using decoded)

end

end BeamcProofs.Top.LiftBsMatchWrites

import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftBsMatchSource

/-!
**The `bs_match` command list, as the reference front end decodes it (G4-bsmatch).**
`Frontend.matchCommands` reads one command as its name atom followed by a fixed number of operands
(`cmdWidth`, the same count as the lifter's `bs_cmd_len`). `matchCommands_cons` inverts one decoded
command: the name, the operands it took and the decode of the rest.
-/

set_option maxHeartbeats 2000000

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std beamc_core beam

open private MatchCommand MatchCommand.ensure MatchCommand.get MatchCommand.skip MatchCommand.tail
  MatchCommand.equal from BeamcProofs.Frontend.DecodeInstructions
open private matchCommands from BeamcProofs.Frontend.DecodeInstructions
open private atomName from BeamcProofs.Frontend.DecodeInstructions

/-- The operands a `bs_match` command takes after its name (the lifter's `bs_cmd_len`). -/
def bsCmdWidth (nm : String) : Nat :=
  if nm = "ensure_at_least" then 2
  else if nm = "ensure_exactly" then 1
  else if nm = "skip" then 1
  else if nm = "integer" then 5
  else if nm = "binary" then 5
  else if nm = "get_tail" then 3
  else if nm = "=:=" then 3
  else 0

/-- What one decoded command says about its name and the operands after it. -/
def BsCommandArgs (nm : String) (rest : List BeamArg) : BsMatchCommand → Prop
  | MatchCommand.ensure width (some unit) => nm = "ensure_at_least" ∧
      ∃ (w u : U64) (tail : List BeamArg), rest = .Unsigned w :: .Unsigned u :: tail ∧
        width = w.val ∧ unit = u.val
  | MatchCommand.ensure width none => nm = "ensure_exactly" ∧
      ∃ (w : U64) (tail : List BeamArg), rest = .Unsigned w :: tail ∧ width = w.val
  | MatchCommand.get binary flags size unit dst => nm = (if binary then "binary" else "integer") ∧
      ∃ (x u : U64) (tail : List BeamArg), rest = .Unsigned x :: flags :: size :: .Unsigned u :: dst :: tail ∧
        unit = u.val
  | MatchCommand.skip size => nm = "skip" ∧ ∃ tail : List BeamArg, rest = size :: tail
  | MatchCommand.tail dst => nm = "get_tail" ∧ ∃ (a b : BeamArg) (tail : List BeamArg), rest = a :: b :: dst :: tail
  | MatchCommand.equal width value => nm = "=:=" ∧
      ∃ (a : BeamArg) (w v : U64) (tail : List BeamArg), rest = a :: .Unsigned w :: .Unsigned v :: tail ∧
        width = w.val ∧ value = v.val ∧ w.val ≤ 64

private theorem atomName_some {m : BeamModule} {cmd : BeamArg} {s : String}
    (h : atomName m cmd = some s) : ∃ i : U32, cmd = .Atom i ∧ m.atoms.val[i.val]? = some s := by
  cases cmd <;> simp_all [atomName]

/-- **One decoded command.** A decoded nonempty command list starts with a name atom; the command
took `bsCmdWidth nm` operands after it (`BsCommandArgs`), and the rest decodes to the other
commands. -/
theorem bsMatchCommands_cons {m : BeamModule} {l : List BeamArg} {c : BsMatchCommand}
    {cs : List BsMatchCommand} (decoded : bsMatchCommands m l = some (c :: cs)) :
    ∃ (i : U32) (nm : String) (rest : List BeamArg), l = .Atom i :: rest ∧
      m.atoms.val[i.val]? = some nm ∧ 0 < bsCmdWidth nm ∧ bsCmdWidth nm ≤ rest.length ∧
      bsMatchCommands m (rest.drop (bsCmdWidth nm)) = some cs ∧ BsCommandArgs nm rest c := by
  unfold bsMatchCommands at decoded ⊢
  cases l with
  | nil => simp [matchCommands.eq_def] at decoded
  | cons cmd rest =>
    rw [matchCommands.eq_def] at decoded
    dsimp only at decoded
    split at decoded
    next _ _ w u tail _ =>
      obtain ⟨i, rfl, named⟩ := atomName_some (by assumption)
      simp only [Option.map_eq_some_iff, List.cons.injEq] at decoded
      obtain ⟨_, more, rfl, rfl⟩ := decoded
      exact ⟨i, _, _, rfl, named, by simp [bsCmdWidth], by simp [bsCmdWidth],
        by simpa [bsCmdWidth] using more, rfl, w, u, tail, rfl, rfl, rfl⟩
    next _ _ w tail _ =>
      obtain ⟨i, rfl, named⟩ := atomName_some (by assumption)
      simp only [Option.map_eq_some_iff, List.cons.injEq] at decoded
      obtain ⟨_, more, rfl, rfl⟩ := decoded
      exact ⟨i, _, _, rfl, named, by simp [bsCmdWidth], by simp [bsCmdWidth],
        by simpa [bsCmdWidth] using more, rfl, w, tail, rfl, rfl⟩
    next _ _ x flags size u dst tail _ =>
      obtain ⟨i, rfl, named⟩ := atomName_some (by assumption)
      simp only [Option.map_eq_some_iff, List.cons.injEq] at decoded
      obtain ⟨_, more, rfl, rfl⟩ := decoded
      exact ⟨i, _, _, rfl, named, by simp [bsCmdWidth], by simp [bsCmdWidth],
        by simpa [bsCmdWidth] using more, rfl, x, u, tail, rfl, rfl⟩
    next _ _ x flags size u dst tail _ =>
      obtain ⟨i, rfl, named⟩ := atomName_some (by assumption)
      simp only [Option.map_eq_some_iff, List.cons.injEq] at decoded
      obtain ⟨_, more, rfl, rfl⟩ := decoded
      exact ⟨i, _, _, rfl, named, by simp [bsCmdWidth], by simp [bsCmdWidth],
        by simpa [bsCmdWidth] using more, rfl, x, u, tail, rfl, rfl⟩
    next _ _ size tail _ =>
      obtain ⟨i, rfl, named⟩ := atomName_some (by assumption)
      simp only [Option.map_eq_some_iff, List.cons.injEq] at decoded
      obtain ⟨_, more, rfl, rfl⟩ := decoded
      exact ⟨i, _, _, rfl, named, by simp [bsCmdWidth], by simp [bsCmdWidth],
        by simpa [bsCmdWidth] using more, rfl, tail, rfl⟩
    next _ _ a b dst tail _ =>
      obtain ⟨i, rfl, named⟩ := atomName_some (by assumption)
      simp only [Option.map_eq_some_iff, List.cons.injEq] at decoded
      obtain ⟨_, more, rfl, rfl⟩ := decoded
      exact ⟨i, _, _, rfl, named, by simp [bsCmdWidth], by simp [bsCmdWidth],
        by simpa [bsCmdWidth] using more, rfl, a, b, tail, rfl⟩
    next _ _ a w v tail _ =>
      obtain ⟨i, rfl, named⟩ := atomName_some (by assumption)
      split at decoded
      next small =>
        simp only [Option.map_eq_some_iff, List.cons.injEq] at decoded
        obtain ⟨_, more, rfl, rfl⟩ := decoded
        exact ⟨i, _, _, rfl, named, by simp [bsCmdWidth], by simp [bsCmdWidth],
          by simpa [bsCmdWidth] using more, rfl, a, w, v, tail, rfl, rfl, rfl, small.1⟩
      next => simp at decoded
    next => simp at decoded

/-- A decoded list with no command is empty. -/
theorem bsMatchCommands_eq_nil {m : BeamModule} {l : List BeamArg}
    (decoded : bsMatchCommands m l = some []) : l = [] := by
  unfold bsMatchCommands at decoded
  cases l with
  | nil => rfl
  | cons cmd rest =>
    rw [matchCommands.eq_def] at decoded
    dsimp only at decoded
    split at decoded <;> (try split at decoded) <;> simp at decoded

end BeamcProofs.Frontend

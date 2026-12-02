import BeamcProofs.Opt.FullPassSound.Licm.BlockIntervals
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceWalk

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open BeamcProofs.Ssa (cast_usize)
open Gvn

private theorem dominance_self (graph : opt.cfg.Cfg) (node : U32) :
    BlockDominates graph node node := by
  by_cases entry : node = 0#u32
  · exact .inl entry
  · refine .inr (fun path => ?_)
    cases path with
    | refl => exact entry rfl
    | tail _ last => exact last.2 rfl

private theorem dominance_predecessor {graph : opt.cfg.Cfg} {header node pred : U32}
    (valid : BlockDominates graph header node) (other : node ≠ header)
    (incoming : BlockSuccessor graph.succs.deref pred node) :
    BlockDominates graph header pred := by
  rcases valid with entry | every
  · exact .inl entry
  · exact .inr (fun avoids => every (avoids.tail ⟨incoming, other⟩))

/-- Any successful LICM round uses a loop header other than the entry.
Every reachable predecessor of the entry is already on a root backedge. -/
theorem HoistRound.header_ne_entry {fi : Usize} {p q : ssa.SsaProgram} {fx fx' : opt.facts.Facts}
    (round : HoistRound fi p q fx fx')
    (nonempty : 0 < round.graph.succs.val.length)
    (fits : round.graph.succs.val.length ≤ opt.cfg.NONE.val) :
    round.header ≠ 0#usize := by
  intro root
  obtain ⟨outside, scanned, prepared⟩ := round.preheader_origin
  cases prepared with
  | append created =>
    obtain ⟨fresh⟩ := created
    exact fresh.notEntry root
  | reuse pred block f singleton listed position found blockAt direct same sameFacts =>
    have member := List.mem_of_getElem? listed
    obtain ⟨incoming, unmarked, reached⟩ :=
      (production_preheader_predecessors scanned pred).mp member
    have dominates := production_entry_dominates round.built nonempty fits reached
    rw [← root] at dominates
    have marked := round.closedBody.backedge pred incoming reached round.header rfl dominates
    rw [contains_eq, cast_usize, marked] at unmarked
    cases Result.ok_injective unmarked

/-- The actual loop body used by a successful LICM round excludes the
function entry. -/
theorem HoistRound.entry_outside {fi : Usize} {p q : ssa.SsaProgram} {fx fx' : opt.facts.Facts}
    (round : HoistRound fi p q fx fx')
    (nonempty : 0 < round.graph.succs.val.length)
    (fits : round.graph.succs.val.length ≤ opt.cfg.NONE.val) :
    bmem round.body 0 = false := by
  let valid (h n : Nat) : Prop := ∀ header : U32, header.val = h →
    ∃ node : U32, node.val = n ∧ BlockDominates round.graph header node
  have atHeader (h : Nat) : valid h h := by
    intro head atHead
    exact ⟨head, atHead, dominance_self _ _⟩
  have atSeed (h : Usize) (pred : U32) (_reachable : cfgReachable round.graph pred)
      (tested : opt.cfg.Cfg.dominates round.graph h (UScalar.cast .Usize pred) = ok true) :
      valid h.val pred.val := by
    intro head atHead
    have castH : UScalar.cast .Usize head = h := UScalar.eq_of_val_eq (by rwa [cast_usize])
    exact ⟨pred, rfl, production_block_dominates_paths round.built nonempty fits (castH.symm ▸ tested)⟩
  have atPredecessor (h n : Nat) (different : n ≠ h) (dominated : valid h n) (pred : U32)
      (incoming : hasPredecessor round.graph n pred) (_reachable : cfgReachable round.graph pred) :
      valid h pred.val := by
    intro head atHead
    obtain ⟨target, atTarget, known⟩ := dominated head atHead
    have other : target ≠ head := by
      intro same
      exact different (atTarget.symm.trans ((congrArg UScalar.val same).trans atHead))
    have edge := (block_predecessor_iff round.built fits pred target).mp (atTarget.symm ▸ incoming)
    exact ⟨pred, rfl, dominance_predecessor known other edge⟩
  have marks := (natural_loop_marks (valid := valid) atHeader atSeed atPredecessor
    round.natural round.headerAt round.bodyAt).2
  have sameBody := Result.ok_injective ((clone_members round.originalBody).symm.trans round.copied)
  cases mark : bmem round.body 0
  · rfl
  · have original : bmem round.originalBody 0 = true := sameBody.symm ▸ mark
    obtain ⟨node, entry, atEntry⟩ := marks 0 original round.rawHeader rfl
    have rootNode : node = 0#u32 := UScalar.eq_of_val_eq (by simpa only [UScalar.ofNatCore_val_eq] using entry)
    subst node
    obtain root | avoids := atEntry
    · apply False.elim
      apply round.header_ne_entry nonempty fits
      rw [← round.headerValue, root]
      apply UScalar.eq_of_val_eq
      simp only [cast_usize, UScalar.ofNatCore_val_eq]
    · exact (avoids .refl).elim

end BeamcProofs.Opt.FullPassSound.Licm

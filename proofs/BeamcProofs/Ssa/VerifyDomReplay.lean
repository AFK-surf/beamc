import BeamcProofs.Ssa.VerifyDomEventCheck
import BeamcProofs.Opt.EscapeLoop

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Ssa
open BeamcCore.Opt
open BeamcProofs.Opt.Escape (loop_success)

def EulerPrefix (s : EulerLayout) (t : Nat) (top : Option Nat) : Prop :=
  ∃ tops : Nat → Option Nat, tops 0 = none ∧ tops t = top ∧
    ∀ k, k < t → EulerStep s k (tops k) (tops (k + 1))

theorem replay_one {s : EulerLayout} {t : Nat} {top next : Option Nat}
    (hp : EulerPrefix s t top) (h : EulerStep s t top next) : EulerPrefix s (t + 1) next := by
  obtain ⟨tops, hzero, htop, hprev⟩ := hp
  let tops' := fun k => if k = t + 1 then next else tops k
  refine ⟨tops', by simp [tops', hzero], by simp [tops'], fun k hk => ?_⟩
  by_cases he : k = t
  · subst k
    simpa [tops', htop] using h
  · have hlt : k < t := by omega
    have ha : k ≠ t + 1 := by omega
    have hb : k + 1 ≠ t + 1 := by omega
    simpa only [tops', ite_eq_right ha, ite_eq_right hb] using hprev k hlt

theorem dom_replay_sound (idom pre post : Slice Std.U32) (events : alloc.vec.Vec Std.U32)
    (hd : DomEvents pre.val post.val events.val pre.val.length) (hroot : slot pre.val 0 = 0#u32)
    (hbound : post.val.length ≤ ssa.verify.NONE.val) (final : Std.U32)
    (h : ssa.verify.check_dom_tree_loop1 idom pre post events true ssa.verify.NONE 0#usize = ok (true, final)) :
    Nonempty (EulerReplay (recordedLayout idom.val pre.val post.val events.val hd hroot) events.val.length) := by
  let s := recordedLayout idom.val pre.val post.val events.val hd hroot
  have hreplay : EulerPrefix s events.val.length (decodedTop final) := by
    unfold ssa.verify.check_dom_tree_loop1 at h
    refine loop_success _ (fun (z : Bool × Std.U32 × Std.Usize) =>
        z.2.2.val ≤ events.val.length ∧ (z.1 = true → EulerPrefix s z.2.2.val (decodedTop z.2.1)))
      (fun (y : Bool × Std.U32) => y.1 = true → EulerPrefix s events.val.length (decodedTop y.2))
      ?_ ?_ _ _ ⟨by simp, fun _ => ⟨fun _ => none, rfl, decoded_empty.symm, by simp⟩⟩ h rfl
    · rintro ⟨good, top, time⟩ next ⟨_, hr⟩ hstep
      simp only [ssa.verify.check_dom_tree_loop1.body] at hstep
      split at hstep
      · rw [bind_eq_ok] at hstep; obtain ⟨node, hn, hstep⟩ := hstep
        obtain ⟨ht, he⟩ := vidx_ok _ _ _ hn
        have hnode := he.trans (slot_of_lt ht).symm
        rw [bind_eq_ok] at hstep; obtain ⟨⟨top', accepted⟩, hcheck, hstep⟩ := hstep
        change Std.bind (time + 1#usize) _ = ok (cont next) at hstep
        rw [bind_eq_ok] at hstep; obtain ⟨time', htime, hstep⟩ := hstep
        simp at hstep
        subst next
        have hnext := add1_ok _ _ htime
        refine ⟨by simp only [hnext]; omega, fun hflag => ?_⟩
        have hflags : good = true ∧ accepted = true := by simpa using hflag
        rw [hflags.2] at hcheck
        have hstep' := check_dom_event_sound idom pre post events.val hd hroot hbound top node top' time hnode hcheck
        simpa only [hnext] using replay_one (hr hflags.1) hstep'
      · simp at hstep
    · rintro ⟨good, top, time⟩ output ⟨ht, hr⟩ hdone
      simp only [ssa.verify.check_dom_tree_loop1.body] at hdone
      split at hdone
      · simp [bind_eq_ok] at hdone
      · rename_i hge
        simp at hdone
        subst output
        have hge' : events.val.length ≤ time.val := by simpa using hge
        have heq : time.val = events.val.length := by simp only at ht; omega
        simpa only [heq] using hr
  obtain ⟨tops, hz, _, hs⟩ := hreplay
  exact ⟨⟨tops, hz, fun v hv => (hd.registered v (marked_in_range hv) hv).2.1, hs⟩⟩

end BeamcProofs.Ssa

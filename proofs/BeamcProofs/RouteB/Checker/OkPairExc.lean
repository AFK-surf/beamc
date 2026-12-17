import BeamcProofs.RouteB.Checker.U1Frame
import BeamcProofs.RouteB.Checker.GrowWords

/-!
# Rule 6's `Ok` part at a raised BIF barrier: `ok_pair_exc` (LV, on B3's `Ok.growWords`)

Replaces the false `GrowOk` (B3 12-17 03:29). `Ok` on the arena before the pairing carries to the
arena and walk state after the exception check decided `raised`:

* `pair_barrier` and `exc_decide`'s own interns append **non-value word nodes only**
  (`WordGrow ar2 ar'`: **named premise, OPEN, owner B3**, the crawler extension of
  `JustifiesFrame`), so B3's `Ok.growWords` carries `Ok` to the arena `justifies` starts from,
  given `KidsIn` / `ArenaWF` of that arena (prefixes of the end arena's, from `arena_facts_ok`);
* `justifies` keeps `Ok` (`justOk`, rule 9, B3).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.U1Frame

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.RouteB.Cut.Word (WordGrow Ok)

/-- `KidsIn` holds of a prefix of the arena. -/
theorem KidsIn.prefix {a b : Arena} (h : a.nodes.val <+: b.nodes.val)
    (k : BeamcProofs.RouteB.Cut.Word.KidsIn b) : BeamcProofs.RouteB.Cut.Word.KidsIn a := by
  intro x w hx
  exact k x w (BeamcProofs.RouteB.Cut.Word.prefix_get
    (BeamcProofs.CertCheck.Coh.wArena_prefix h) hx)

/-- A word-only growth stops being one at no intermediate arena. -/
theorem WordGrow.mid {a b c : Arena} (g : WordGrow a c) (h1 : a.nodes.val <+: b.nodes.val)
    (h2 : b.nodes.val <+: c.nodes.val) : WordGrow a b := by
  exact ⟨h1, fun j n hj hn => g.words j n hj (BeamcProofs.RouteB.Cut.Word.prefix_get h2 hn)⟩

/-- **`ok_src_taken`'s `u1`** (P2's shape, 12-16 02:27), on B3's `Ok.growWords`. -/
theorem ok_pair_exc {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {px : certfmt.PathExt} {ps ps1 ps' : certcheck_mach.path_check.P}
    {key : U32 × alloc.vec.Vec U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {w w1 w' : U64}
    {ar2 ar3 ar' : Arena} {r : alloc.vec.Vec U32} {t : U32}
    (ok2 : Ok f V ar2 ps)
    (hp : certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1))
    (hex : certcheck_mach.path_check.exc_decide ar3 ps1 px r.deref t true w1 =
      ok (certcheck_mach.path_check.EXC_RAISED, ar', ps', w'))
    (bound : (absArena ar').length + 4 < BeamcProofs.SsaSym.NONE) (wfEnd : (absArena ar').WF)
    (kidsEnd : BeamcProofs.RouteB.Cut.Word.KidsIn ar')
    -- OPEN (B3, crawler extension): the two calls append non-value word nodes only
    (wg : WordGrow ar2 ar')
    (jpre : ∀ (ar : Arena) ps px d (node : U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < BeamcProofs.SsaSym.NONE → absArena ar <+: absArena ar')
    (justOk : ∀ (ar : Arena) ps px d (node : U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → Ok f V ar ps → Ok f V ar' ps) :
    Ok f V ar' ps' := by
  obtain ⟨arm, d, node, g, novm, hnd, hj, nov'⟩ := exc_decide_raised hex
  have pj := jpre _ _ _ _ _ _ _ _ _ hj nov' (by omega)
  have bdm : (absArena arm).length < BeamcProofs.SsaSym.NONE := Nat.lt_of_le_of_lt pj.length_le (by omega)
  have p3m : absArena ar3 <+: absArena arm := (Fr.of_grows g).2 novm bdm
  have nov3 : ar3.overflow = false := by
    cases ho : ar3.overflow
    · rfl
    · rw [g.2 ho] at novm; cases novm
  have p23 := (gt_pair_barrier _ hp).2 nov3 (Nat.lt_of_le_of_lt p3m.length_le bdm)
  have n2m : ar2.nodes.val <+: arm.nodes.val :=
    BeamcProofs.SsaSym.Ext.ext_prefix (p23.trans p3m)
  have nmE : arm.nodes.val <+: ar'.nodes.val := BeamcProofs.SsaSym.Ext.ext_prefix pj
  have okm : Ok f V arm ps :=
    BeamcProofs.RouteB.Cut.Word.Ok.growWords (WordGrow.mid wg n2m nmE)
      (KidsIn.prefix nmE kidsEnd)
      ⟨wf_pre pj wfEnd, by
        have := bdm
        simp only [absArena, List.length_map] at this
        simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE] at this
        omega⟩ ok2
  obtain ⟨nb, np, rfl⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hp
  obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
  exact justOk _ _ _ _ _ _ _ _ _ hj nov' (BeamcProofs.RouteB.Cut.Word.Ok.lits rfl rfl rfl okm)

end BeamcProofs.RouteB.Checker.U1Frame

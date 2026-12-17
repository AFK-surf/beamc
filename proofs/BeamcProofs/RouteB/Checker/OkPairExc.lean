import BeamcProofs.RouteB.Checker.U1Frame
import BeamcProofs.RouteB.Checker.GrowWords

/-!
# Rule 6's `Ok` part at a raised BIF barrier: `ok_pair_exc` (LV, on B3's `Ok.growTyped`)

Replaces the false `GrowOk` (B3 12-17 03:29). `Ok` on the arena before the pairing carries to the
arena and walk state after the exception check decided `raised`:

* `pair_barrier` and `exc_decide`'s own interns may append value and constant nodes too
  (`src_val`, `const_node`; B3 12-17 08:04), so the growth is not word-only. B3's `Ok.growTyped`
  carries `Ok` over any growth whose arena stays typed: its premise `TypedOps` of the arena
  `justifies` starts from is the end arena's (`typedEnd`, supplied by the src walk's `OkStep` /
  `SGrow` typing) restricted to that prefix (`typedOps_prefix`), with `KidsIn` / `ArenaWF` of that
  arena (prefixes of the end arena's, from `arena_facts_ok`) and `EnvTyped`;
* `justifies` keeps `Ok` (`justOk`, rule 9, B3).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.U1Frame

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.RouteB.Cut.Word (Ok)

/-- `KidsIn` holds of a prefix of the arena. -/
theorem KidsIn.prefix {a b : Arena} (h : a.nodes.val <+: b.nodes.val)
    (k : BeamcProofs.RouteB.Cut.Word.KidsIn b) : BeamcProofs.RouteB.Cut.Word.KidsIn a := by
  intro x w hx
  exact k x w (BeamcProofs.RouteB.Cut.Word.prefix_get
    (BeamcProofs.CertCheck.Coh.wArena_prefix h) hx)

/-- `TypedOps` holds of a prefix of a well-formed typed arena: a prefix node's operands are earlier
nodes, whose lanes the prefix agrees on. -/
theorem typedOps_prefix {f : BeamcCore.Opt.ssa.SsaFunction} {A A' : BeamcProofs.SsaSym.Arena}
    (pre : A <+: A') (ty : BeamcProofs.SsaSym.TypedOps f A') (wf : A'.WF)
    (bd : A'.length ≤ BeamcProofs.SsaSym.NONE) : BeamcProofs.SsaSym.TypedOps f A := by
  rw [BeamcProofs.SsaSym.Ext.typedOps_iff] at ty ⊢
  intro j o a b hj
  have jl : j < A.length := by
    rcases hj with hj | hj <;> exact (List.getElem?_eq_some_iff.mp hj).1
  have hj' : A'[j]? = some (BeamcProofs.SsaSym.Node.op o a b) ∨
      A'[j]? = some (BeamcProofs.SsaSym.Node.fails o a b) := by
    rwa [BeamcProofs.SsaSym.getElem?_of_prefix pre jl]
  obtain ⟨al, bl⟩ := wf j o a b hj'
  refine (ty j o a b hj').congr (BeamcProofs.SsaSym.Ext.laneOf_prefix pre (by omega)) ?_ Iff.rfl
  rcases bl with rfl | bl
  · by_cases hn : BeamcProofs.SsaSym.NONE < A.length
    · exact BeamcProofs.SsaSym.Ext.laneOf_prefix pre hn
    · rw [BeamcProofs.SsaSym.Ext.laneOf_none (A := A) (by omega),
        BeamcProofs.SsaSym.Ext.laneOf_none (A := A') bd]
  · exact BeamcProofs.SsaSym.Ext.laneOf_prefix pre (by omega)

/-- **`ok_src_taken`'s `u1`** (P2's shape, 12-16 02:27), on B3's `Ok.growTyped`. -/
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
    (typedEnd : BeamcProofs.SsaSym.TypedOps f (absArena ar')) (envT : BeamcProofs.SsaSym.EnvTyped f V)
    (jpre : ∀ (ar : Arena) ps px d (node : U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < BeamcProofs.SsaSym.NONE → absArena ar <+: absArena ar')
    (justOk : ∀ (ar : Arena) ps px d (node : U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → BeamcProofs.RouteB.Cut.Word.KidsIn ar' →
        BeamcProofs.RouteB.Cut.Word.ArenaWF ar' → Ok f V ar ps → Ok f V ar' ps) :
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
    BeamcProofs.RouteB.Cut.Word.Ok.growTyped n2m
      (KidsIn.prefix nmE kidsEnd)
      ⟨wf_pre pj wfEnd, by
        have := bdm
        simp only [absArena, List.length_map] at this
        simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE] at this
        omega⟩ (typedOps_prefix pj typedEnd wfEnd (by omega)) envT ok2
  obtain ⟨nb, np, rfl⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hp
  obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
  exact justOk _ _ _ _ _ _ _ _ _ hj nov' kidsEnd
    ⟨wfEnd, by
      have := bound
      simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE] at this
      omega⟩ (BeamcProofs.RouteB.Cut.Word.Ok.lits rfl rfl rfl okm)

end BeamcProofs.RouteB.Checker.U1Frame

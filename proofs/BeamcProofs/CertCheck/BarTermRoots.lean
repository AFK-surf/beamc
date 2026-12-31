import BeamcProofs.CertCheck.GcMachBarrier
import BeamcProofs.CertCheck.GcTgtWalk

/-!
# TERM-ROOTS at a collecting barrier (V2)

`gc_boundary` keeps a root register's node, or carries a root slot's word, only for a term value (`TermVal`), and a term
value's meaning is of the `Term` lane (`GcTgtWalk.termVal_lane`). So what a collecting barrier's boundary keeps holds
`Term` values (`TermLane`), as `GcTgtWalk.termLane_of_out` has it at a `Gc` step.

* `termLane_of_boundary`: over one boundary, from the lanes of its term values;
* `termLane_barrier`: at the walk's own value map (`ValOf`);
* `termRoots_of_lane`: the form `GcMachBarrier.gcMach_of_barrier` asks for (`termRoots`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BarTermRoots

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.AddSound (prefix_getElem?)
open BeamcProofs.CertCheck.ApplyGc (TermVal)
open BeamcProofs.CertCheck.ApplyGcSpec (BoundaryOut)
open BeamcProofs.CertCheck.Coh (wArena_prefix)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.Extend (NoNewVal)
open BeamcProofs.CertCheck.GcTgtWalk (Arena termVal_lane termVal_back)
open BeamcProofs.CertCheck.HeapZoneOf (TermLane)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **`TermLane` of what the boundary keeps**, when every term value has a `Term` meaning. -/
theorem termLane_of_boundary {R : Reads} {lits : certcheck_word.Lits} {ar ar1 ar2 : Arena}
    {st st1 stA : certcheck_mach.MState} {roots saved : Slice opt_verify.seg.Loc} {en : Bool}
    {carry : alloc.vec.Vec (U32 × U8 × U32)} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    (out : BoundaryOut R lits ar st roots saved en carry true ar1 st1 ar2 stA) (no2 : ar2.overflow = false)
    (term : ∀ x, TermVal ar2 st1.terms.val x → ((wArena ar2)[x.val]?.any isValueNode) = true →
      ∀ t v, vn x.val = some (t, v) → t = .Term) :
    TermLane ar2 roots stA.regs.val carry.val vn := by
  obtain ⟨v, T, G, Z, Mv, Pa, C, rfl, -, -, -, -, hcar, g12, hlen, hreg, -⟩ := out
  have no1 := BeamcProofs.CertCheck.WalkGcStep.no_back g12.2.1 no2
  have nov : ∀ {i : Nat} {w : WNode} {G : Prop}, (wArena ar2)[i]? = some w → isValueNode w = false →
      ((wArena ar2)[i]?.any isValueNode) = true → G := by
    intro i w G hw h0 hv
    rw [hw, Option.any_some, h0] at hv
    cases hv
  refine ⟨fun e he hr hv t x hx => ?_, fun e he hv t x hx => ?_⟩
  · obtain ⟨e0, -, -, ⟨-, hk⟩ | hf⟩ := BeamcProofs.CertCheck.WalkGcStep.regOK_of_mem hlen hreg he
    · rcases hk with ⟨k, hk, -⟩ | ⟨-, _, -, -, ht⟩ | ⟨-, c, hc, -⟩ | ⟨-, hn, -⟩
      · exact nov hk rfl hv
      · exact term _ ht hv t x hx
      · exact nov hc rfl hv
      · exact absurd (Result.ok_injective (hn.symm.trans hr)) (by decide)
    · obtain ⟨-, k, hk⟩ := hf no2
      exact nov (BeamcProofs.CertCheck.Rebuild.w_plain hk rfl) rfl hv
  · rcases hcar rfl e he with ⟨-, -, -, ad, -, -, w, -, -, ht⟩ | ⟨-, -, ⟨r, -, -, hn⟩, -⟩ | ⟨-, -, -, -, -, -, -, hvs⟩ | ⟨-, -, -, -, hfr⟩
    · exact term _ (ht.mono g12.1) hv t x hx
    · exact nov (prefix_getElem? (wArena_prefix g12.1) (hn no1)) rfl hv
    · rcases hvs no1 with ⟨-, htv⟩ | ⟨hst, hnf⟩
      · exact term _ (htv.mono g12.1) hv t x hx
      · obtain ⟨w, hw, -⟩ := hst _ .refl
        have hnv : isValueNode w = false := by rw [hw] at hnf; simpa using hnf
        exact nov (prefix_getElem? (wArena_prefix g12.1) hw) hnv hv
    · obtain ⟨-, -, f, hf⟩ := hfr no2
      exact nov (BeamcProofs.CertCheck.Rebuild.w_plain hf rfl) rfl hv

/-- **TERM-ROOTS at a collecting barrier of an accepted path**: the boundary starts at `(ar, st)`, which names the terms
of the walk's state `y`, over an arena that grew from `y`'s by no value node. `vn'`: any value map that agrees with the
walk's on the term values kept (`CutWalk.excVn`). -/
theorem termLane_barrier (gcG : GcGrows) {X : CutCtx World} {c : Nat} {σs : State World}
    {hv : BeamcProofs.Sim.HeapView} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {i : Nat} {y : WState}
    {psT : certcheck_mach.path_check.P} {litsT : certcheck_word.Lits} (hA : Accepted X pi ci ar0 w0)
    (ht : TgtAt X pi ci ar0 w0 i y psT litsT) (hy : y.2.2.2.2 = true)
    {pw : BeamcProofs.CertCheck.PendPin.Rets} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {npin : Nat → Option (BitVec 64)} (vo : ValOf X c σs hv pi ci ar0 w0 pw y psT vn npin)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {view : BeamcProofs.Sim.HeapView}
    (known : ViewFacts X.f Zn npin y.1 y.2.1 view) {ar ar1 ar2 : Arena} {st st1 stA : certcheck_mach.MState}
    (hterms : st.terms = y.2.1.terms) (pre : y.1.nodes.val <+: ar.nodes.val) {R : Reads} {lits : certcheck_word.Lits}
    {roots saved : Slice opt_verify.seg.Loc} {en : Bool} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    (out : BoundaryOut R lits ar st roots saved en carry true ar1 st1 ar2 stA)
    (nnv : NoNewVal (wArena y.1) (wArena ar2)) (no2 : ar2.overflow = false)
    {vn' : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    (same : ∀ x : U32, TermVal ar2 st1.terms.val x → vn' x.val = vn x.val) :
    TermLane ar2 roots stA.regs.val carry.val vn' := by
  obtain ⟨arS, Es, preS, typed, envT, link, hnd⟩ := BranchFactsOf.vals_linked_dead R gcG hA ht hy vo.1
  have leaf : ∀ b ∈ y.2.1.terms.val, (∃ u, y.1.nodes.val[b.val]? = some (.Val u) ∧
      X.f.val_types.val[u.val]? = some .Term) ∨ WordNode y.1 b.val := by
    intro b hm
    rcases known.2 b hm with h | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
  have grow : y.1.nodes.val <+: ar2.nodes.val ∧ st1.terms = y.2.1.terms := by
    obtain ⟨_, _, _, _, _, _, _, -, -, ch, -, -, -, g12, -⟩ := out
    exact ⟨pre.trans (ch.1.1.1.trans g12.1), ch.1.2.2.2.2.2.2.2.1.trans hterms⟩
  exact termLane_of_boundary out no2 fun x hx hv t v hvn =>
    termVal_lane envT typed link vo.2.2.2.1 preS leaf
      (termVal_back nnv grow.1 List.prefix_rfl (grow.2 ▸ hx)) ((same x hx).symm.trans hvn)
      (fun hdr => by
        rcases hdr.2.2 with ⟨u, hu, -⟩ | ⟨k, hk, -⟩
        · exact hnd x.val t v hdr ((same x hx).symm.trans hvn) u hu
        · rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?] at hv
          obtain ⟨nd, hnd', hval⟩ := (by simpa [Option.any_eq_true, Option.map_eq_some_iff] using hv :
            ∃ nd, ar2.nodes.val[x.val]? = some nd ∧ isValueNode (ofExtractedLeaf nd) = true)
          have hlt : x.val < y.1.nodes.val.length := by
            by_contra hge
            have h0 := nnv x.val (ofExtractedLeaf nd) (by simpa [wArena] using Nat.le_of_not_lt hge) (by
              rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hnd']; rfl)
            rw [hval] at h0; cases h0
          have hy_nd : y.1.nodes.val[x.val]? = some nd := by
            have := prefix_getElem? grow.1 (List.getElem?_eq_getElem hlt)
            rw [this] at hnd'; exact Option.some.inj hnd' ▸ List.getElem?_eq_getElem hlt
          have hS := prefix_getElem? preS hy_nd
          rw [hS] at hk
          obtain rfl := Option.some.inj hk
          simp [ofExtractedLeaf, decodeLeaf, ofExtracted, isValueNode] at hval)

/-- **`gcMach_of_barrier`'s `termRoots`** from `TermLane` at the pinned value map. -/
theorem termRoots_of_lane {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {arB arA : Arena}
    {stB stA : certcheck_mach.MState} {roots : Slice opt_verify.seg.Loc} {c : alloc.vec.Vec (U32 × U8 × U32)}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {P : WEnv → Prop}
    (lane : ∀ E, P E → E.valNode = vn → TermLane arA roots stA.regs.val c.val vn) :
    ∀ E ρ φ, BeamcProofs.CertCheck.Coh.Coh Zn R arB stB E ρ φ → P E → E.valNode = vn →
      (∀ e ∈ stA.regs.val, certcheck_mach.loc_in roots (.Reg e.1) = ok true →
        ((wArena arA)[e.2.val]?.any isValueNode) = true → ∀ t v, E.valNode e.2.val = some (t, v) → t = .Term) ∧
      (∀ e ∈ c.val, ((wArena arA)[e.2.2.val]?.any isValueNode) = true →
        ∀ t v, E.valNode e.2.2.val = some (t, v) → t = .Term) := by
  intro E _ _ _ hP evn
  rw [evn]
  exact lane E hP evn

end BeamcProofs.CertCheck.BarTermRoots

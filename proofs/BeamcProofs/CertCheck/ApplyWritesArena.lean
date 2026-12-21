import BeamcProofs.CertCheck.Walk

/-!
# `STATE-IN-ARENA` across an accepted `apply_writes` (P1, 12-21)

`InArena` (every node the state names is in the arena; the region's bases too) is kept by an
accepted `apply_writes` whose arena did not overflow: loop 0 only adds substitutions and fresh
nodes (`ApplyWrites.loop0_spec`, `SStep`), and loop 1 writes into registers, memory and flags only
the nodes loop 0 returned (`WOk`'s last conjunct: arena
nodes, by the fail-closed check in `write_val` / `write_addr`), keeping the
region (`Inv1`, `RegionSame`).

* `applyWrites_inArena`: the lemma.
* Used for `BifCmpWalk.cohAt_bifcmp`'s `siaW` (the state after the call's register writes,
  before the new epoch).
-/

namespace BeamcProofs.CertCheck.ApplyWritesArena

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.ApplyWrites
open BeamcProofs.CertCheck.SegStep
open BeamcProofs.CertCheck.Walk

/-- An entry of `memList` comes from a memory write `k`. -/
theorem memList_mem {ws : List SegWrite} {vs ads : List U32} {e : U32 × U8 × U32}
    (he : e ∈ memList ws vs ads) :
    ∃ k, ∃ (hw : k < ws.length) (hv : k < vs.length) (ha : k < ads.length),
      ∃ an wd, ws[k].loc = .Mem an wd ∧ e = (ads[k], wd, vs[k]) := by
  unfold memList at he
  obtain ⟨p, hp, hpe⟩ := List.mem_filterMap.mp he
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  simp only [List.length_zip, Nat.lt_min] at hk
  obtain ⟨hw, hv, ha⟩ := hk
  refine ⟨k, hw, hv, ha, ?_⟩
  simp only [List.getElem_zip] at hpe
  split at hpe
  · rename_i an wd hl
    exact ⟨an, wd, hl, (Option.some.inj hpe).symm⟩
  · cases hpe

set_option maxHeartbeats 3000000 in
/-- **`STATE-IN-ARENA` after `apply_writes`**: an accepted `apply_writes` keeps `InArena` when its
arena did not overflow. -/
theorem applyWrites_inArena (R : Reads) {ar ar' : Arena} {st st' : MState} {ws : Slice SegWrite}
    (ia : InArena (ar, st)) (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st'))
    (noOvf : ar'.overflow = false) : InArena (ar', st') := by
  obtain ⟨ba, bm, rb⟩ := ia
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st2, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  subst ok1 ar1 st2
  obtain ⟨s01, hpost⟩ := loop0_spec R ba h0
  dsimp only at s01 hpost
  obtain ⟨hlv, hla, wok, -⟩ := hpost rfl
  have b1 : Below (ar', st1) := below_of ba s01 noOvf
  obtain ⟨-, hep, hsort, hmem2, hreg2, hfl2⟩ := loop1_spec b1.1 hlv hla h1
  have pre : ar.nodes.val <+: ar'.nodes.val := s01.1.1.1
  have stmem : st1.mem = st.mem := s01.1.2.2.2.1
  have rs : BeamcProofs.CertCheck.Region.RegionSame st st' := s01.1.2.2.2.2.2.trans hep.2
  -- the value loop 0 returned for write `k` is a node of `ar'` (STATE-IN-ARENA, `WOk`)
  have valLt : ∀ k (hk : k < ws.val.length) (hv : k < vals.val.length) (ha : k < addrs.val.length),
      vals.val[k].val < ar'.nodes.val.length := fun k hk hv ha => (wok k hv ha hk).2.2.2.1
  refine ⟨⟨hsort, fun r x hx => ?_, ?_⟩, fun en hen => ?_, ?_⟩
  · rcases hreg2 r x hx with ⟨k, hv, ⟨hki, hk, rr, hr, -, -⟩, rfl⟩ | ⟨-, h1⟩
    · exact valLt k hk hv (by rw [hla, ← hlv]; exact hv)
    · exact b1.2.1 r x h1
  · rcases hfl2 with ⟨k, hv, ⟨-, hk, hf, -⟩, hfl⟩ | ⟨-, hfl⟩
    · right
      rw [hfl]
      exact valLt k hk hv (by rw [hla, ← hlv]; exact hv)
    · rw [hfl]; exact b1.2.2
  · rw [hmem2] at hen
    rcases List.mem_append.mp hen with h0' | hl
    · rw [stmem] at h0'
      have := bm en h0'
      exact ⟨lt_of_lt_of_le this.1 pre.length_le, lt_of_lt_of_le this.2 pre.length_le⟩
    · have t0 : ws.val.take ws.val.length = ws.val := List.take_of_length_le (Nat.le_refl _)
      have t1 : vals.val.take ws.val.length = vals.val := List.take_of_length_le (le_of_eq hlv)
      have t2 : addrs.val.take ws.val.length = addrs.val := List.take_of_length_le (le_of_eq hla)
      rw [t0, t1, t2] at hl
      obtain ⟨k, hk, hv, ha, an, wd, hl', rfl⟩ := memList_mem hl
      exact ⟨(wok k hv ha hk).2.2.2.2 an wd hl', valLt k hk hv ha⟩
  · obtain ⟨-, -, e3, -, -, e6, e7, -⟩ := rs
    refine ⟨fun hr => ?_, fun t ht => ?_⟩
    · rw [e7] at hr; rw [e6]; exact lt_of_lt_of_le (rb.1 hr) pre.length_le
    · rw [e3] at ht; exact lt_of_lt_of_le (rb.2 t ht) pre.length_le

end BeamcProofs.CertCheck.ApplyWritesArena

import BeamcProofs.CertCheck.StartNodes

/-!
# The walk starts with the lanes `unboxed_lanes` marks (`UNBOXED-LANE`; P1)

The preamble sets `MState.unboxed` to `unboxed_lanes f`; the contract's locations and the heap register's
read keep it. With `RegsIn.unboxed_run` it is the marks of every state along the walk, the `hub` / `hst` of
`UnboxedLane.unbLane_of`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.StartUnboxed

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.RegFile (Sorted reg_get_spec)
open BeamcProofs.CertCheck.CutWalk (StartRun)
open BeamcProofs.CertCheck.StartNodes

/-- **The start state's `unboxed` is `unboxed_lanes f`.** -/
theorem startRun_unboxed {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {bifs : Slice (U32 × U32 × Usize)} {c : Nat}
    {ar0 : Arena} {work work1 : U64} {ar : Arena} {st : MState} {env : alloc.vec.Vec U32}
    {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits}
    (h : StartRun f cert abi bifs c ar0 work work1 ar st env rd lits) :
    certcheck_mach.path_check.unboxed_lanes f = ok st.unboxed := by
  obtain ⟨_, _, st0, st1, st2, ar1, ar2, ar3, vub, homes, v11, v14, l0, bf,
    hnew, hub, -, ⟨_, _, -, _, -, hloop⟩, hheap, -, hst, -⟩ := h
  unfold certcheck_mach.MState.new at hnew
  obtain rfl := Result.ok_injective hnew
  obtain ⟨-, frm, nm⟩ := path_loop0_named (by
    refine ⟨by simp [Sorted, alloc.vec.Vec.new], fun r x hx => ?_, fun t ht => ?_, fun e he => ?_⟩
    · obtain ⟨e, he, -⟩ := hx; simp [alloc.vec.Vec.new] at he
    · simp [alloc.vec.Vec.new] at ht
    · simp [alloc.vec.Vec.new] at he) hloop
  dsimp only at frm nm
  have e1 : st1.unboxed = vub := by rw [frm]
  have e2 : st2.unboxed = st1.unboxed := by
    split at hheap
    · obtain ⟨⟨x, a, s⟩, hg, hheap⟩ := (bind_eq_ok _ _ _).mp hheap
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hheap)
      obtain ⟨-, hc⟩ := reg_get_spec (st := { st1 with mem_facts := alloc.vec.Vec.len st1.mem })
        nm.1 hg
      rcases hc with ⟨rfl, rfl, -⟩ | ⟨-, -, frm2, -⟩
      · rfl
      · rw [frm2]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hheap)
      rfl
  subst hst
  show _ = ok st2.unboxed
  rw [e2, e1]
  exact hub

/-- **The start state's `raw` is `raw_vals f`.** -/
theorem startRun_raw {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {bifs : Slice (U32 × U32 × Usize)} {c : Nat}
    {ar0 : Arena} {work work1 : U64} {ar : Arena} {st : MState} {env : alloc.vec.Vec U32}
    {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits}
    (h : StartRun f cert abi bifs c ar0 work work1 ar st env rd lits) :
    certcheck_mach.raw_vals f = ok st.raw := by
  obtain ⟨_, _, st0, st1, st2, ar1, ar2, ar3, vub, homes, v11, v14, l0, bf,
    hnew, -, -, ⟨_, _, -, vraw, hraw, hloop⟩, hheap, -, hst, -⟩ := h
  unfold certcheck_mach.MState.new at hnew
  obtain rfl := Result.ok_injective hnew
  obtain ⟨-, frm, nm⟩ := path_loop0_named (by
    refine ⟨by simp [Sorted, alloc.vec.Vec.new], fun r x hx => ?_, fun t ht => ?_, fun e he => ?_⟩
    · obtain ⟨e, he, -⟩ := hx; simp [alloc.vec.Vec.new] at he
    · simp [alloc.vec.Vec.new] at ht
    · simp [alloc.vec.Vec.new] at he) hloop
  dsimp only at frm nm
  have e1 : st1.raw = vraw := by rw [frm]
  have e2 : st2.raw = st1.raw := by
    split at hheap
    · obtain ⟨⟨x, a, s⟩, hg, hheap⟩ := (bind_eq_ok _ _ _).mp hheap
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hheap)
      obtain ⟨-, hc⟩ := reg_get_spec (st := { st1 with mem_facts := alloc.vec.Vec.len st1.mem })
        nm.1 hg
      rcases hc with ⟨rfl, rfl, -⟩ | ⟨-, -, frm2, -⟩
      · rfl
      · rw [frm2]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hheap)
      rfl
  subst hst
  show _ = ok st2.raw
  rw [e2, e1]
  exact hraw

end BeamcProofs.CertCheck.StartUnboxed

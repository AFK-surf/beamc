/- Materialize each element of a tuple and store the constructed value. -/
import BeamcProofs.Sim.BeamToSsa.Common

namespace BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS)

private theorem step_elt {nx code pc j q blk a s v}
    (hb : Ssa.blockOf (prog nx code) q.func q.block = some blk)
    (hi : blk.instrs[q.ip]? = some (eltIns nx pc j a)) (ha : srcAt code pc j = some a)
    (hs : srcOk nx a = true) (hv : Beam.readSrc s a = some v)
    (hh : Holds nx q.env (svOf nx pc) s.xs s.frames) :
    ∃ env', Ssa.stepSsa (prog nx code) q = .next none (st q (q.ip + 1) env') ∧
      env' (eltVid nx pc j a) = some v ∧ Holds nx env' (svOf nx pc) s.xs s.frames ∧
      (∀ i, i ≠ eltId nx pc j → env' i = q.env i) := by
  by_cases hx : ∃ i, a = .reg (.x i)
  · obtain ⟨i, rfl⟩ := hx
    have hir : i < nx := srcOk_x hs rfl
    obtain ⟨⟨f, henv, hxs⟩, hF⟩ := hh
    exact ⟨q.env, step_nop hb hi, (henv i hir).trans (congrArg some (hxs i hir v hv).symm), ⟨⟨f, henv, hxs⟩, hF⟩,
      fun _ _ => rfl⟩
  · have hnot : ∀ i, a ≠ .reg (.x i) := fun i he => hx ⟨i, he⟩
    have he := evalSrc_of_read hv hnot
    have hins : eltIns nx pc j a = prim [eltId nx pc j] (.src pc j) [fid nx pc] none := by
      cases a with
      | reg r =>
        cases r with
        | x i => exact absurd rfl (hnot i)
        | y _ => rfl
      | _ => rfl
    have hid : eltVid nx pc j a = eltId nx pc j := by
      cases a with
      | reg r =>
        cases r with
        | x i => exact absurd rfl (hnot i)
        | y _ => rfl
      | _ => rfl
    rw [hins] at hi
    refine ⟨Ssa.setV q.env (eltId nx pc j) v, step_prim1 (vs := [encF s.frames]) hb hi ?_ ?_, ?_, ?_,
      fun i hi => setV_ne _ _ hi⟩
    · have hF : q.env (fid nx pc) = some (encF s.frames) := hh.2
      simp [Ssa.getVs, hF]
    · simp [prog, opSem, ha, he]
    · rw [hid]; exact setV_same _ _ _
    · exact hh.setV (d := eltId nx pc j) v (fun i hi => by simp only [svOf]; ids)
        (by simp only [svOf]; ids)

private theorem eltVid_ne {nx pc j k : Nat} {a : Beam.Src} (ha : srcOk nx a = true) (h : j ≠ k) :
    eltVid nx pc j a ≠ eltId nx pc k := by
  cases a with
  | reg r =>
    cases r with
    | x i =>
      have hi := srcOk_x ha (i := i) rfl
      simp only [eltVid]; ids
    | y _ => simp only [eltVid]; ids
  | _ => simp only [eltVid]; ids

private theorem step_elts {nx pc : Nat} {code : Beam.Code} {blk : Ssa.Block} {s : Beam.State}
    (es : List Beam.Src) (j : Nat) (q : Ssa.State) (vs : List Val)
    (hb : Ssa.blockOf (prog nx code) q.func q.block = some blk)
    (hi : ∀ i a, es[i]? = some a → blk.instrs[q.ip + i]? = some (eltIns nx pc (j + i) a))
    (ha : ∀ i a, es[i]? = some a → srcAt code pc (j + i) = some a)
    (hs : es.all (srcOk nx) = true) (hv : Beam.readSrcs s es = some vs)
    (hh : Holds nx q.env (svOf nx pc) s.xs s.frames) :
    ∃ env', Star (ssaLTS (prog nx code)) q [] (st q (q.ip + es.length) env') ∧
      Ssa.getVs env' (es.mapIdx (fun i a => eltVid nx pc (j + i) a)) = some vs ∧
      Holds nx env' (svOf nx pc) s.xs s.frames ∧
      (∀ k, (∀ i < es.length, k ≠ eltId nx pc (j + i)) → env' k = q.env k) := by
  induction es generalizing j q vs with
  | nil =>
    simp [Beam.readSrcs] at hv
    subst vs
    exact ⟨q.env, by simpa [st] using (Star.refl (L := ssaLTS (prog nx code)) q),
      rfl, hh, fun _ _ => rfl⟩
  | cons a es ih =>
    cases hread : Beam.readSrc s a with
    | none => simp [Beam.readSrcs, hread] at hv
    | some v =>
      cases hrest : Beam.readSrcs s es with
      | none => simp [Beam.readSrcs, hread, hrest] at hv
      | some ws =>
        simp [Beam.readSrcs, hread, hrest] at hv
        subst vs
        obtain ⟨hsa, hses⟩ := Bool.and_eq_true_iff.mp (show (srcOk nx a && es.all (srcOk nx)) = true from hs)
        obtain ⟨env1, h1, hvalue, hh1, hk1⟩ := step_elt (j := j) hb
          (by simpa using hi 0 a rfl) (by simpa using ha 0 a rfl) hsa hread hh
        let q1 := st q (q.ip + 1) env1
        obtain ⟨env', hstar, hvals, hh', hkeep⟩ := ih (j + 1) q1 ws hb
          (fun i a h => by simpa [q1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi (i + 1) a h)
          (fun i a h => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ha (i + 1) a h)
          hses hrest hh1
        refine ⟨env', ?_, ?_, hh', fun k hk => ?_⟩
        · have h := star_cons h1 hstar
          simpa [q1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
        · rw [List.mapIdx_cons, Nat.add_zero]
          apply getVs_cons
          · exact (hkeep _ (fun i _ => eltVid_ne hsa (by omega))).trans hvalue
          · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hvals
        · exact (hkeep k (fun i h => by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk (i + 1) (by simp; omega))).trans
            (hk1 k (by simpa using hk 0 (by simp)))

theorem sim_putTuple2 {nx code s q d es} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.putTuple2 d es)) (hs : es.all (srcOk nx) = true) : SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  cases hv : Beam.readSrcs s es with
  | none => exact SimResult.stuck
  | some vs =>
    have hb := rel_block hR hc
    simp only [mainBlk, hc] at hb
    obtain ⟨env', hpre, hvals, hh, -⟩ := step_elts es 0 q vs hb
      (fun i a h => by
        have hi : i < es.length := List.getElem?_eq_some_iff.mp h |>.1
        simp only [hR.ip, Nat.zero_add]
        rw [List.getElem?_append_left (by simpa using hi), List.getElem?_mapIdx, h]
        simp)
      (fun i a h => by simpa [srcAt, hc] using h)
      hs hv (rel_holds hR)
    let q1 := st q (q.ip + es.length) env'
    let q2 := st q1 (q1.ip + 1) (Ssa.setV env' (tmp nx s.pc 2) (.tuple vs))
    have h1 : Ssa.stepSsa (prog nx code) q1 = .next none q2 :=
      step_set (q := q1) (ins := .makeTuple (tmp nx s.pc 2) (es.mapIdx (eltVid nx s.pc))) hb
        (by simp [q1, hR.ip, List.getElem?_append_right]) (by
          simp [Ssa.stepInstr, show Ssa.getVs q1.env (es.mapIdx (eltVid nx s.pc)) = some vs from by
            simpa [q1] using hvals])
    have hh' := hh.setV (d := tmp nx s.pc 2) (.tuple vs)
      (fun i hi => by simp only [svOf]; ids) (by simp only [svOf]; ids)
    exact ((sim_writeNext (q := q2) (s := s) hb (by simp [q2, q1, hR.ip, List.getElem?_append_right])
      (by simp [q2, q1, hR.ip, Nat.add_assoc]) rfl hR.func (pc_lt_of_get hc) hh' (setV_same _ _ _)
      hR.reds hR.stack).silent h1).pre hpre

end BeamcProofs.Sim.BeamToSsa

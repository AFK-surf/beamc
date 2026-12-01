/- Tuple and cons reads and cons construction. -/
import BeamcProofs.Sim.BeamToSsa.Common

namespace BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS)

private theorem sim_extract {nx code s q ins a d} {extract : Val → Option Val}
    {mk : Nat → Nat → Ssa.Instr} (hR : Rel nx code s q) (hc : code[s.pc]? = some ins)
    (hs : srcOk nx a = true) (hat : srcAt code s.pc 0 = some a)
    (hb : mainBlk nx code s.pc =
      ⟨(svOf nx s.pc).args nx, [srcIns nx s.pc 0 0 a, mk (tmp nx s.pc 2) (srcId nx s.pc 0 a),
        dstIns nx s.pc 4 (svOf nx s.pc) (tmp nx s.pc 2) d],
        nextJ nx s.pc (dstSV nx s.pc 4 (svOf nx s.pc) (tmp nx s.pc 2) d)⟩)
    (hstep : Beam.stepBeam code s = match (Beam.readSrc s a).bind extract with
      | none => .stuck
      | some v => match Beam.writeReg s d v with
        | none => .stuck
        | some s' => .next none { s' with pc := s.pc + 1 })
    (hop : ∀ u v (r : Ssa.State), extract u = some v → r.env (srcId nx s.pc 0 a) = some u →
      Ssa.stepInstr (prog nx code) r (mk (tmp nx s.pc 2) (srcId nx s.pc 0 a)) =
        Ssa.setDst r (tmp nx s.pc 2) v) : SimStep nx code s q := by
  unfold SimStep
  rw [hstep]
  cases hu : Beam.readSrc s a with
  | none => exact SimResult.stuck
  | some u =>
    simp only [Option.bind_some]
    cases hv : extract u with
    | none => exact SimResult.stuck
    | some v =>
      simp only
      have hblk := rel_block hR hc
      rw [hb] at hblk
      let q1 := st q (q.ip + 1) (srcEnv nx s.pc 0 a u q.env)
      have h1 := step_src (k := 0) (j := 0) hblk (by simp [hR.ip]) hat hR.frames hu
      have hd := read_src (k := 0) (q := q) (pc := s.pc) (rel_holds hR) hs hu
      let q2 := st q1 (q1.ip + 1) (Ssa.setV q1.env (tmp nx s.pc 2) v)
      have h2 : Ssa.stepSsa (prog nx code) q1 = .next none q2 :=
        step_set (q := q1) hblk (by simp [q1, hR.ip]) (hop u v q1 hv hd.val)
      have hh := hd.holds.setV (d := tmp nx s.pc 2) v
        (fun i hi => by simp only [svOf]; ids) (by simp only [svOf]; ids)
      have hwrite := (sim_writeNext (q := q2) (s := s) hblk (by simp [q2, q1, hR.ip])
        (by simp [q2, q1, hR.ip]) rfl hR.func (pc_lt_of_get hc) hh
        (setV_same _ _ _) hR.reds hR.stack).silent h2 |>.silent h1
      cases hw : Beam.writeReg s d v <;> simpa only [hw] using hwrite

theorem sim_getTupleElement {nx code s q a i d} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.getTupleElement a i d)) (hs : srcOk nx a = true) : SimStep nx code s q := by
  refine sim_extract (d := d) (mk := fun dst src => .tupleGet dst src i)
    (extract := fun | .tuple es => es[i]? | _ => none) hR hc hs
    (by simp [srcAt, hc]) (by simp [mainBlk, hc]) ?_ ?_
  · simp only [Beam.stepBeam, hc]
    cases Beam.readSrc s a with
    | none => rfl
    | some v =>
      cases v <;> try rfl
      case tuple es =>
        cases he : es[i]? with
        | none => simp [he]
        | some w => cases hw : Beam.writeReg s d w <;> simp [he, hw]
  · intro u v r he hu
    cases u <;> simp_all [Ssa.stepInstr]

theorem sim_getHd {nx code s q a d} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.getHd a d)) (hs : srcOk nx a = true) : SimStep nx code s q := by
  refine sim_extract (d := d) (mk := Ssa.Instr.consHead)
    (extract := fun | .cons h _ => some h | _ => none) hR hc hs
    (by simp [srcAt, hc]) (by simp [mainBlk, hc]) ?_ ?_
  · simp only [Beam.stepBeam, hc]
    cases Beam.readSrc s a with
    | none => rfl
    | some v =>
      cases v <;> try rfl
      case cons h t => cases hw : Beam.writeReg s d h <;> simp [hw]
  · intro u v r he hu
    cases u <;> simp_all [Ssa.stepInstr]

theorem sim_getTl {nx code s q a d} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.getTl a d)) (hs : srcOk nx a = true) : SimStep nx code s q := by
  refine sim_extract (d := d) (mk := Ssa.Instr.consTail)
    (extract := fun | .cons _ t => some t | _ => none) hR hc hs
    (by simp [srcAt, hc]) (by simp [mainBlk, hc]) ?_ ?_
  · simp only [Beam.stepBeam, hc]
    cases Beam.readSrc s a with
    | none => rfl
    | some v =>
      cases v <;> try rfl
      case cons h t => cases hw : Beam.writeReg s d t <;> simp [hw]
  · intro u v r he hu
    cases u <;> simp_all [Ssa.stepInstr]

theorem sim_putList {nx code s q a b d} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.putList a b d)) (ha : srcOk nx a = true) (hb : srcOk nx b = true) :
    SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  cases hu : Beam.readSrc s a with
  | none => exact SimResult.stuck
  | some u =>
    cases hv : Beam.readSrc s b with
    | none => exact SimResult.stuck
    | some v =>
      have hblk := rel_block hR hc
      simp only [mainBlk, hc] at hblk
      let q2 := st q (q.ip + 1 + 1) (srcEnv nx s.pc 1 b v (srcEnv nx s.pc 0 a u q.env))
      have hread : Star (ssaLTS (prog nx code)) q [] q2 ∧
          q2.env (srcId nx s.pc 0 a) = some u ∧ q2.env (srcId nx s.pc 1 b) = some v ∧
          Holds nx q2.env (svOf nx s.pc) s.xs s.frames :=
        step_src2 hblk (by simp [hR.ip]) (by simp [hR.ip]) (by simp [srcAt, hc]) (by simp [srcAt, hc])
          ha hb hu hv (rel_holds hR)
      obtain ⟨hpre, h1, h2, hh⟩ := hread
      let q3 := st q2 (q2.ip + 1) (Ssa.setV q2.env (tmp nx s.pc 2) (.cons u v))
      have h3 : Ssa.stepSsa (prog nx code) q2 = .next none q3 :=
        step_set (q := q2) (ins := .makeCons (tmp nx s.pc 2) (srcId nx s.pc 0 a) (srcId nx s.pc 1 b))
          hblk (by simp [q2, hR.ip]) (by simp [Ssa.stepInstr, h1, h2])
      have hh' := hh.setV (d := tmp nx s.pc 2) (.cons u v)
        (fun i hi => by simp only [svOf]; ids) (by simp only [svOf]; ids)
      exact ((sim_writeNext (q := q3) (s := s) hblk (by simp [q3, q2, hR.ip]) (by simp [q3, q2, hR.ip])
        rfl hR.func (pc_lt_of_get hc) hh' (setV_same _ _ _) hR.reds hR.stack).silent h3).pre hpre

theorem sim_getList {nx code s q a h t} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.getList a h t)) (ha : srcOk nx a = true) : SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  cases hu : Beam.readSrc s a with
  | none => exact SimResult.stuck
  | some u =>
    cases u <;> try exact SimResult.stuck
    case cons hv tv =>
      simp only
      cases hw1 : Beam.writeReg s h hv with
      | none => exact SimResult.stuck
      | some s1 =>
        simp only
        cases hw2 : Beam.writeReg s1 t tv with
        | none => exact SimResult.stuck
        | some s2 =>
          have hb := rel_block hR hc
          simp only [mainBlk, hc] at hb
          let pc := s.pc
          let sv := svOf nx pc
          let dh := tmp nx pc 2
          let dt := tmp nx pc 3
          let sa := srcId nx pc 0 a
          let q1 := st q (q.ip + 1) (srcEnv nx pc 0 a (.cons hv tv) q.env)
          let q2 := st q1 (q1.ip + 1) (Ssa.setV q1.env dh hv)
          let q3 := st q2 (q2.ip + 1) (Ssa.setV q2.env dt tv)
          have h1 : Ssa.stepSsa (prog nx code) q = .next none q1 :=
            step_src (pc := pc) (k := 0) (j := 0) hb (by simp [pc, hR.ip]) (by simp [pc, srcAt, hc]) hR.frames hu
          have hread := read_src (k := 0) (q := q) (pc := pc) (rel_holds hR) ha hu
          have h2 : Ssa.stepSsa (prog nx code) q1 = .next none q2 :=
            step_set (q := q1) (ins := .consHead dh sa) hb (by simp [q1, pc, dh, sa, hR.ip])
              (by simp [Ssa.stepInstr, show q1.env sa = some (.cons hv tv) from hread.val])
          have hsrc : q2.env sa = some (.cons hv tv) :=
            (setV_ne _ _ (srcId_ne ha (by decide))).trans hread.val
          have h3 : Ssa.stepSsa (prog nx code) q2 = .next none q3 :=
            step_set (q := q2) (ins := .consTail dt sa) hb (by simp [q2, q1, pc, dt, sa, hR.ip])
              (by simp [Ssa.stepInstr, hsrc])
          have hh := (hread.holds.setV (d := dh) hv (fun i hi => by simp only [svOf, dh]; ids)
            (by simp only [svOf, dh]; ids)).setV (d := dt) tv
              (fun i hi => by simp only [svOf, dt]; ids) (by simp only [svOf, dt]; ids)
          have hhv : q3.env dh = some hv :=
            (setV_ne _ _ (by dsimp [dh, dt]; ids)).trans (setV_same _ _ _)
          obtain ⟨e4, h4, hh4, hkeep⟩ := step_dst (q := q3) (pc := pc) (k := 4) (sv := sv)
            hb (by simp [q3, q2, q1, pc, sv, dh, hR.ip]) hh hhv hw1
            (fun i hi => by simp only [sv, svOf]; ids)
          let q4 := st q3 (q3.ip + 1) e4
          have htv : q4.env dt = some tv :=
            (hkeep dt (by dsimp [dt]; ids)).trans (setV_same _ _ _)
          obtain ⟨e5, h5, hh5, -⟩ := step_dst (q := q4) (pc := pc) (k := 5)
            hb (by simp [q4, q3, q2, q1, pc, sv, dh, dt, hR.ip]) hh4 htv hw2
            (fun i hi => by
              cases h <;> simp only [dstSV, SV.setR, SV.setF, sv, svOf, dh]
              · split <;> ids
              · ids)
          obtain ⟨hr1, hs1⟩ := writeReg_reds_stack hw1
          obtain ⟨hr2, hs2⟩ := writeReg_reds_stack hw2
          exact (sim_nextJ (q := st q4 (q4.ip + 1) e5) (s := s2) hb
            (by simp [q4, q3, q2, q1, hR.ip]) rfl hR.func (pc_lt_of_get hc) hh5
            (hR.reds.trans (hr2.trans hr1).symm) ((hs2.trans hs1) ▸ hR.stack)).silent h5 |>.silent h4
              |>.silent h3 |>.silent h2 |>.silent h1

end BeamcProofs.Sim.BeamToSsa

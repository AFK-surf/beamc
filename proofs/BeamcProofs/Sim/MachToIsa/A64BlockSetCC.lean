import BeamcProofs.Sim.MachToIsa.A64Cond

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach
open encode.aarch64 (A64Emitter)

theorem a64_setcc_block (e : A64Emitter) (c : mach.Cond) (d : Std.U8)
    (hd : A64Reg d.val) (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, (do let i ← encode.aarch64.cset d c; e.w i) = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w ∧ BlockA64 [w] (effOp (.SetCC c d)) (EffPre (.SetCC c d)) := by
  obtain ⟨w, hw, hdec⟩ := cset_spec d c
  obtain ⟨e', he, hb⟩ := w_spec e w h
  refine ⟨e', w.bv, by simp only [hw, he, bind_ok], hb, ?_⟩
  intro code p s m hc hp hr hen
  have hex : ∃ r, m.condition c = some r := by
    cases hcond : m.condition c with
    | none => simp [EffPre, hcond] at hen
    | some r => exact ⟨r, rfl⟩
  obtain ⟨r, hcond⟩ := hex
  let s' := (s.wz (d.bv.setWidth 5) (boolWord r)).adv
  have hflags := a64_condition hr hcond
  have hzero : s.rz 31 = 0 := by simp [A64St.rz]
  have hstep : ExecA64 s (.csinc (d.bv.setWidth 5) 31 31 (condBits c ^^^ 1)) s' := by
    have hv : (if condHolds s.nzcv (condBits c ^^^ 1) then s.rz 31 else s.rz 31 + 1) =
        boolWord r := by
      rw [a64_condition_flip, hflags, hzero]
      cases r <;> decide
    dsimp only [s']
    rw [← hv]
    exact ExecA64.csinc
  refine ⟨s', star_one (a64_step (hp ▸ codeAt_head hc) hdec hstep), ?_, ?_⟩
  · simp [s', A64St.adv, wz_r5 s d hd.1, hp]
  · simp only [s', effOp, hcond, Option.elim, A64St.adv, wz_r5 s d hd.1]
    exact rel_write_keep hr (.inl hd) _

end BeamcProofs.Sim

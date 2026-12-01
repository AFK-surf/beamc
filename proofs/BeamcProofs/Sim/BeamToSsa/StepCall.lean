/- Calls, tail calls (including deallocation) and normal returns. -/
import BeamcProofs.Sim.BeamToSsa.Returns

namespace BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS)

private theorem call_args {nx pc t : Nat} {env : Ssa.Env} {sv : SV} {f : Nat → Val} {F : Val}
    (hr : ∀ i < nx, env (sv.r i) = some (f i)) (hf : env sv.f = some F)
    (ht : env (tmp nx pc 16) = some (.int (t : Int)))
    (hflag : env (tmp nx pc 17) = some (.atom atomTrue)) :
    Ssa.getVs env (callArgs nx pc sv) = some (svVals nx f F ++ [.int (t : Int), .atom atomTrue]) :=
  getVs_append _ _ _ _ _ (getVs_sv _ _ _ _ _ hr hf) (by simp [Ssa.getVs, ht, hflag])

private theorem sim_enterCall {nx code q t} {s : Beam.State} {f : Nat → Val} {cs fs}
    (h : EntryOK nx code q f fs t (.atom atomTrue))
    (ht : t < code.size) (hr : q.reds = s.reds) (hs : StackRel nx code cs q.stack)
    (hx : ∀ i < nx, ∀ v, s.xs i = some v → v = f i) :
    SimResult nx code q (let (ev, r) := Beam.takeRed s.reds
      .next ev { s with pc := t, reds := r, conts := cs, frames := fs }) := by
  obtain ⟨q', hrun, hf, hb, hi, hh, hred, hstack⟩ := entry_call h ht
  rw [hr] at hrun hred
  cases htred : Beam.takeRed s.reds with
  | mk ev r =>
    rw [htred] at hrun hred
    obtain ⟨⟨f', hregs, hagree⟩, hframes⟩ := hh
    exact SimResult.next hrun (rel_of hf hb hi
      ⟨⟨f', hregs, fun i hi v hv => (hx i hi v hv).trans (hagree i hi _ rfl)⟩, hframes⟩
      hred (hstack ▸ hs))

private theorem materializeCall {nx code blk} {q : Ssa.State} {s : Beam.State} {t : Nat} {sv : SV} {fs}
    (hb : Ssa.blockOf (prog nx code) q.func q.block = some blk)
    (h1 : blk.instrs[q.ip]? = some (.constSmall (tmp nx s.pc 16) t))
    (h2 : blk.instrs[q.ip + 1]? = some (.constAtom (tmp nx s.pc 17) atomTrue))
    (hh : Holds nx q.env sv s.xs fs)
    (hr : ∀ i < nx, sv.r i ≠ tmp nx s.pc 16 ∧ sv.r i ≠ tmp nx s.pc 17)
    (hf : sv.f ≠ tmp nx s.pc 16 ∧ sv.f ≠ tmp nx s.pc 17) :
    ∃ (f : Nat → Val) (q' : Ssa.State),
      Star (ssaLTS (prog nx code)) q [] q' ∧ q'.func = q.func ∧ q'.block = q.block ∧ q'.ip = q.ip + 1 + 1 ∧
      q'.stack = q.stack ∧ q'.reds = q.reds ∧
      Ssa.getVs q'.env (callArgs nx s.pc sv) = some (svVals nx f (encF fs) ++ [.int (t : Int), .atom atomTrue]) ∧
      (∀ i < nx, ∀ v, s.xs i = some v → v = f i) := by
  let e1 := Ssa.setV q.env (tmp nx s.pc 16) (.int (t : Int))
  let e2 := Ssa.setV e1 (tmp nx s.pc 17) (.atom atomTrue)
  have s1 := step_set (q := q) hb h1 rfl
  have s2 := step_set (q := st q (q.ip + 1) e1) hb h2 rfl
  obtain ⟨⟨f, hreg, hx⟩, hframes⟩ := hh
  refine ⟨f, st q (q.ip + 1 + 1) e2, star_cons s1 (star1 s2), rfl, rfl, rfl, rfl, rfl, ?_, hx⟩
  exact call_args (fun i hi => by dsimp [st, e2, e1]; rw [setV_ne _ _ (hr i hi).2, setV_ne _ _ (hr i hi).1]; exact hreg i hi)
    (by dsimp [st, e2, e1]; rw [setV_ne _ _ hf.2, setV_ne _ _ hf.1]; exact hframes)
    (by dsimp [st, e2, e1]; rw [setV_ne _ _ (by ids), setV_same])
    (setV_same _ _ _)

theorem sim_call {nx code s q a l} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.call a l)) : SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  cases hl : Beam.findLabel code l with
  | none => exact SimResult.stuck
  | some t =>
    have hb := rel_block hR hc
    simp only [mainBlk, hc, hl] at hb
    obtain ⟨f, q', hpre, hfunc, hblock, hip, hstack, hred, hargs, hx⟩ :=
      materializeCall (s := s) (t := t) hb (by simp [hR.ip]) (by simp [hR.ip]) (rel_holds hR)
        (fun i hi => by simp only [svOf]; constructor <;> ids) (by simp only [svOf]; constructor <;> ids)
    have hb' := hb
    rw [← hfunc, ← hblock] at hb'
    let fr : Ssa.Frame := ⟨q'.func, q'.block, q'.ip + 1, q'.env, rets nx s.pc, none⟩
    obtain ⟨env, ha, he, hentry⟩ := enter_func1 nx code q'.env _ f s.frames t (.atom atomTrue) hargs
    have hcall : Ssa.stepSsa (prog nx code) q' = .next none ⟨1, 0, 0, env, fr :: q'.stack, q'.reds⟩ := by
      rw [step_instr (ins := .callDirect (rets nx s.pc) 1 (callArgs nx s.pc (svOf nx s.pc)) none)
        hb' (by simp [hip, hR.ip])]
      simp only [Ssa.stepInstr, ha, blockOf_entry, he, fr]
    have hs : StackRel nx code (⟨s.pc + 1⟩ :: s.conts) (fr :: q'.stack) :=
      StackRel.call _ _ _ _ s.pc a l t rfl hc hl (hfunc.trans hR.func)
        (hblock.trans hR.block) (by simp [fr, hip, hR.ip]) rfl rfl (hstack ▸ hR.stack)
    exact ((sim_enterCall (s := s) (hentry _ _) (findLabel_lt hl) (hred.trans hR.reds) hs hx).silent hcall).pre hpre

private theorem sim_tailCall {nx code blk} {q : Ssa.State} {s : Beam.State} {t : Nat} {sv : SV} {fs}
    (hR : Rel nx code s q) {r : Ssa.State}
    (hb : Ssa.blockOf (prog nx code) r.func r.block = some blk)
    (h1 : blk.instrs[r.ip]? = some (.constSmall (tmp nx s.pc 16) t))
    (h2 : blk.instrs[r.ip + 1]? = some (.constAtom (tmp nx s.pc 17) atomTrue))
    (hi : r.ip + 1 + 1 = blk.instrs.length) (ht : blk.term = .tailCallDirect 1 (callArgs nx s.pc sv))
    (hr : r.reds = q.reds) (hs : r.stack = q.stack)
    (hh : Holds nx r.env sv s.xs fs) (htgt : t < code.size)
    (hrv : ∀ i < nx, sv.r i ≠ tmp nx s.pc 16 ∧ sv.r i ≠ tmp nx s.pc 17)
    (hfv : sv.f ≠ tmp nx s.pc 16 ∧ sv.f ≠ tmp nx s.pc 17) :
    SimResult nx code r (let (ev, reds) := Beam.takeRed s.reds
      .next ev { s with pc := t, reds := reds, frames := fs }) := by
  obtain ⟨f, q', hpre, hfunc, hblock, hip, hstack, hred, hargs, hx⟩ :=
    materializeCall (s := s) (t := t) hb h1 h2 hh hrv hfv
  obtain ⟨env, ha, he, hentry⟩ := enter_func1 nx code q'.env _ f fs t (.atom atomTrue) hargs
  have hb' := hb
  rw [← hfunc, ← hblock] at hb'
  have hc : Ssa.stepSsa (prog nx code) q' = .next none ⟨1, 0, 0, env, q'.stack, q'.reds⟩ := by
    rw [step_term hb' (hip.trans hi), ht]
    simp only [Ssa.stepTerm, ha, blockOf_entry, he]
  have hst : StackRel nx code s.conts q'.stack := (hstack.trans hs) ▸ hR.stack
  exact ((sim_enterCall (s := s) (hentry _ _) htgt (hred.trans (hr.trans hR.reds)) hst hx).silent hc).pre hpre

theorem sim_callOnly {nx code s q a l} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.callOnly a l)) : SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  cases hl : Beam.findLabel code l with
  | none => exact SimResult.stuck
  | some t =>
    have hb := rel_block hR hc
    simp only [mainBlk, hc, hl] at hb
    exact sim_tailCall (t := t) hR hb (by simp [hR.ip]) (by simp [hR.ip]) (by simp [hR.ip])
      rfl rfl rfl (rel_holds hR) (findLabel_lt hl)
      (fun i hi => by simp only [svOf]; constructor <;> ids) (by simp only [svOf]; constructor <;> ids)

theorem sim_callLast {nx code s q a l d} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.callLast a l d)) : SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  cases hl : Beam.findLabel code l with
  | none => cases s.frames <;> exact SimResult.stuck
  | some t =>
    cases hs : s.frames with
    | nil => exact SimResult.stuck
    | cons fr fs =>
      have hb := rel_block hR hc
      simp only [mainBlk, hc, hl] at hb
      let q1 := st q (q.ip + 1) (Ssa.setV q.env (tmp nx s.pc 18) (encF fs))
      have h1 : Ssa.stepSsa (prog nx code) q = .next none q1 :=
        step_prim1 (op := Op.dealloc.code) (args := [fid nx s.pc]) (fl := none) (vs := [encF s.frames])
          hb (by simp [hR.ip]; rfl) (by simp [Ssa.getVs, hR.frames])
          (by simp [prog, opSem, hs])
      obtain ⟨f, hregs, hx⟩ := hR.vals
      have hh : Holds nx q1.env ((svOf nx s.pc).setF (tmp nx s.pc 18)) s.xs fs :=
        ⟨⟨f, fun i hi => (setV_ne _ _ (by simp only [SV.setF, svOf]; ids)).trans (hregs i hi), hx⟩,
          setV_same _ _ _⟩
      exact (sim_tailCall (r := q1) (t := t) hR hb (by simp [q1, hR.ip]) (by simp [q1, hR.ip])
        (by simp [q1, hR.ip]) rfl rfl rfl hh (findLabel_lt hl)
        (fun i hi => by simp only [SV.setF, svOf]; constructor <;> ids)
        (by simp only [SV.setF]; constructor <;> ids)).silent h1

theorem sim_ret {nx code s q} (hnx : 0 < nx) (hR : Rel nx code s q)
    (hc : code[s.pc]? = some .ret) : SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  have hb := rel_block hR hc
  simp only [mainBlk, hc] at hb
  let d := tmp nx s.pc 15
  let q1 := st q (q.ip + 1) (Ssa.setV q.env d (.int 0))
  have h1 : Ssa.stepSsa (prog nx code) q = .next none q1 :=
    step_set (q := q) (ins := .constSmall d 0) hb (by simp [d, hR.ip]) rfl
  obtain ⟨f, hregs, hx⟩ := hR.vals
  have hret : AtRet nx code q1
      ⟨(svOf nx s.pc).args nx, [.constSmall d 0], .ret ((svOf nx s.pc).args nx ++ [d, d, d])⟩
      ((svOf nx s.pc).args nx ++ [d, d, d]) f s.frames 0 0 0 := by
    refine ⟨hR.func, hb, by simp [q1, hR.ip], rfl, ?_⟩
    simp only [retVals]
    apply getVs_append
    · apply getVs_sv
      · intro i hi
        exact (setV_ne _ _ (by simp only [q1, st_env, d, svOf]; ids)).trans (hregs i hi)
      · exact (setV_ne _ _ (by simp only [q1, st_env, d, svOf]; ids)).trans hR.frames
    · simp [q1, Ssa.getVs, setV_same]
  cases hs : s.conts with
  | nil =>
    simp only
    cases hv : s.xs 0 with
    | none => exact SimResult.stuck
    | some v =>
      obtain ⟨q', he, hd⟩ := ret_normal_root hnx hret (by simpa [hs, q1] using hR.stack)
      rw [← hx 0 hnx v hv] at hd
      exact (SimResult.done he hd).silent h1
  | cons c cs =>
    obtain ⟨q', he, hf, hb, hi, hh, hr, hst⟩ := ret_normal_call hret (by simpa [hs, q1] using hR.stack)
    obtain ⟨⟨f', hregs', hx'⟩, hF⟩ := hh
    exact (SimResult.next he (rel_of (s' := { s with pc := c.pc, conts := cs }) hf hb hi
      ⟨⟨f', hregs', fun i hi w hw => (hx i hi w hw).trans (hx' i hi _ rfl)⟩, hF⟩
      (hr.trans hR.reds) hst)).silent h1

end BeamcProofs.Sim.BeamToSsa

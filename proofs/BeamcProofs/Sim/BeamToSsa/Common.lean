/-
  Shared pieces of the per-instruction simulation proofs: the one-step obligation `SimStep`,
  operand materialisation (`srcEnv`), entering the main block of a pc, and raising.
-/
import BeamcProofs.Sim.BeamToSsa.Exec

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS Obs)

/-- What one BEAM step from `s` requires of a related SSA state `q`: every step is matched by
an SSA run with the same observable events ending in a related state, and every final step
by a silent SSA run to a state that ends with the same outcome. -/
def SimStep (nx : Nat) (code : Beam.Code) (s : Beam.State) (q : Ssa.State) : Prop :=
  (∀ ev s', Beam.stepBeam code s = .next ev s' →
    ∃ q', Star (ssaLTS (prog nx code)) q ((ev.map fun _ => Obs.yield).toList) q' ∧
      Rel nx code s' q') ∧
  (∀ o, Beam.stepBeam code s = .done o →
    ∃ q', Star (ssaLTS (prog nx code)) q [] q' ∧ Ssa.stepSsa (prog nx code) q' = .done o)

theorem jumpBlk_params (nx : Nat) (code : Beam.Code) (pc l : Nat) (ps : List Nat) :
    (jumpBlk nx code pc l ps).params = ps := by
  unfold jumpBlk; split <;> rfl

theorem testBlk_params (nx pc : Nat) (ins : List Ssa.Instr) (neg : Bool) :
    (testBlk nx pc ins neg).params = regs nx pc := by
  unfold testBlk; split <;> rfl

theorem mainBlk_params (nx : Nat) (code : Beam.Code) (pc : Nat) :
    (mainBlk nx code pc).params = regs nx pc := by
  unfold mainBlk
  split <;> (try split) <;>
    simp only [jumpBlk_params, testBlk_params, arithMain, raiseTagBlk, stuckBlk]

/-! ## Intermediate states -/

/-- The SSA state `q` advanced to instruction `ip` with environment `env`. -/
def st (q : Ssa.State) (ip : Nat) (env : Ssa.Env) : Ssa.State := { q with ip := ip, env := env }

@[simp] theorem st_func (q : Ssa.State) (i : Nat) (e : Ssa.Env) : (st q i e).func = q.func := rfl
@[simp] theorem st_block (q : Ssa.State) (i : Nat) (e : Ssa.Env) : (st q i e).block = q.block := rfl
@[simp] theorem st_ip (q : Ssa.State) (i : Nat) (e : Ssa.Env) : (st q i e).ip = i := rfl
@[simp] theorem st_env (q : Ssa.State) (i : Nat) (e : Ssa.Env) : (st q i e).env = e := rfl
@[simp] theorem st_stack (q : Ssa.State) (i : Nat) (e : Ssa.Env) : (st q i e).stack = q.stack := rfl
@[simp] theorem st_reds (q : Ssa.State) (i : Nat) (e : Ssa.Env) : (st q i e).reds = q.reds := rfl
@[simp] theorem st_st (q : Ssa.State) (i j : Nat) (e e' : Ssa.Env) :
    st (st q i e) j e' = st q j e' := rfl

/-- A silent step of an instruction that defines `d := v`. -/
theorem step_set {p : Ssa.Program} {q : Ssa.State} {blk : Ssa.Block} {ins : Ssa.Instr}
    {d : Nat} {v : Val} (hb : Ssa.blockOf p q.func q.block = some blk)
    (hi : blk.instrs[q.ip]? = some ins) (h : Ssa.stepInstr p q ins = Ssa.setDst q d v) :
    Ssa.stepSsa p q = .next none (st q (q.ip + 1) (Ssa.setV q.env d v)) := by
  rw [step_instr hb hi, h]; rfl

theorem star_pre {p : Ssa.Program} {q q1 q2 : Ssa.State} {tr : List Obs}
    (h1 : Star (ssaLTS p) q [] q1) (h2 : Star (ssaLTS p) q1 tr q2) : Star (ssaLTS p) q tr q2 := by
  simpa using Star.trans h1 h2

/-! ## Operands -/

/-- The environment after `srcIns nx pc k s`. -/
def srcEnv (nx pc k : Nat) (s : Beam.Src) (env : Ssa.Env) : Ssa.Env :=
  match s with
  | .int n => Ssa.setV env (tmp nx pc k) (.int n)
  | .atom a => Ssa.setV env (tmp nx pc k) (.atom a)
  | .nil => Ssa.setV env (tmp nx pc k) .nil
  | _ => env

theorem step_src (p : Ssa.Program) (q : Ssa.State) (nx pc k : Nat) (s : Beam.Src) :
    Ssa.stepInstr p q (srcIns nx pc k s) =
      .next none (st q (q.ip + 1) (srcEnv nx pc k s q.env)) := by
  cases s <;> rfl

/-- The materialisation step of operand `s` at instruction `q.ip`. -/
theorem step_srcIns {p : Ssa.Program} {q : Ssa.State} {blk : Ssa.Block} {nx pc k : Nat}
    {s : Beam.Src} (hb : Ssa.blockOf p q.func q.block = some blk)
    (hi : blk.instrs[q.ip]? = some (srcIns nx pc k s)) :
    Ssa.stepSsa p q = .next none (st q (q.ip + 1) (srcEnv nx pc k s q.env)) := by
  rw [step_instr hb hi, step_src]

theorem srcEnv_rid (nx pc k : Nat) (s : Beam.Src) (env : Ssa.Env) {i : Nat} (hi : i < nx) :
    srcEnv nx pc k s env (rid nx pc i) = env (rid nx pc i) := by
  cases s <;> simp only [srcEnv, setV_rid_tmp _ _ hi]

theorem srcEnv_tmp (nx pc k k' : Nat) (s : Beam.Src) (env : Ssa.Env) (hk : k' ≠ k) :
    srcEnv nx pc k s env (tmp nx pc k') = env (tmp nx pc k') := by
  cases s <;> simp only [srcEnv, setV_tmp_tmp _ _ hk]

/-- Materialising another operand (in another temporary) keeps a supported operand. -/
theorem srcEnv_srcId (nx pc k k' : Nat) (t h : Beam.Src) (env : Ssa.Env)
    (hs : supSrc nx h = true) (hk : k ≠ k') :
    srcEnv nx pc k' t env (srcId nx pc k h) = env (srcId nx pc k h) := by
  cases h with
  | reg r =>
    cases r with
    | x i =>
      simp only [supSrc, decide_eq_true_eq] at hs
      exact srcEnv_rid nx pc k' t env hs
    | y _ => simp [supSrc] at hs
  | _ => exact srcEnv_tmp nx pc k' k t env hk

/-- A temporary write keeps a supported operand held in another temporary or a register. -/
theorem setV_srcId (nx pc k k' : Nat) (h : Beam.Src) (env : Ssa.Env) (v : Val)
    (hs : supSrc nx h = true) (hk : k ≠ k') :
    Ssa.setV env (tmp nx pc k') v (srcId nx pc k h) = env (srcId nx pc k h) := by
  cases h with
  | reg r =>
    cases r with
    | x i =>
      simp only [supSrc, decide_eq_true_eq] at hs
      exact setV_rid_tmp env v hs
    | y _ => simp [supSrc] at hs
  | _ => exact setV_tmp_tmp env v hk

/-- Register values of the BEAM state agree with `f`, which the SSA environment holds. -/
def RegsOk (nx pc : Nat) (xs : Nat → Option Val) (env : Ssa.Env) (f : Nat → Val) : Prop :=
  (∀ i < nx, env (rid nx pc i) = some (f i)) ∧ (∀ i < nx, ∀ w, xs i = some w → w = f i)

/-- A supported operand that the BEAM state reads is in the SSA environment after its
materialisation. -/
theorem srcEnv_val {nx pc k : Nat} {s : Beam.State} {src : Beam.Src} {env : Ssa.Env}
    {f : Nat → Val} {v : Val} (hr : RegsOk nx pc s.xs env f) (hs : supSrc nx src = true)
    (hv : Beam.readSrc s src = some v) :
    srcEnv nx pc k src env (srcId nx pc k src) = some v := by
  cases src with
  | reg r =>
    cases r with
    | x i =>
      simp only [supSrc, decide_eq_true_eq] at hs
      simp only [Beam.readSrc, Beam.readReg] at hv
      simp only [srcEnv, srcId, hr.1 i hs, hr.2 i hs v hv]
    | y _ => simp [supSrc] at hs
  | int n => simp only [Beam.readSrc] at hv; cases hv; simp [srcEnv, srcId, setV_same]
  | atom a => simp only [Beam.readSrc] at hv; cases hv; simp [srcEnv, srcId, setV_same]
  | nil => simp only [Beam.readSrc] at hv; cases hv; simp [srcEnv, srcId, setV_same]
  | lit _ => simp [supSrc] at hs

/-- Two operand materialisations in a row. -/
theorem run_src2 {p : Ssa.Program} {q : Ssa.State} {blk : Ssa.Block} {nx pc : Nat}
    {a b : Beam.Src} (hb : Ssa.blockOf p q.func q.block = some blk)
    (h0 : blk.instrs[q.ip]? = some (srcIns nx pc 0 a))
    (h1 : blk.instrs[q.ip + 1]? = some (srcIns nx pc 1 b)) :
    Star (ssaLTS p) q [] (st q (q.ip + 2) (srcEnv nx pc 1 b (srcEnv nx pc 0 a q.env))) := by
  have s1 := step_srcIns hb h0
  have s2 := step_srcIns (q := st q (q.ip + 1) (srcEnv nx pc 0 a q.env)) hb h1
  simp only [st_st, st_ip, st_env] at s2
  exact star_cons s1 (star_cons s2 (Star.refl _))

theorem src2_vals {nx pc : Nat} {s : Beam.State} {env : Ssa.Env} {f : Nat → Val}
    {a b : Beam.Src} {va vb : Val} (hr : RegsOk nx pc s.xs env f) (ha : supSrc nx a = true)
    (hb : supSrc nx b = true) (hva : Beam.readSrc s a = some va)
    (hvb : Beam.readSrc s b = some vb) :
    srcEnv nx pc 1 b (srcEnv nx pc 0 a env) (srcId nx pc 0 a) = some va ∧
    srcEnv nx pc 1 b (srcEnv nx pc 0 a env) (srcId nx pc 1 b) = some vb ∧
    ∀ i < nx, srcEnv nx pc 1 b (srcEnv nx pc 0 a env) (rid nx pc i) = some (f i) := by
  have hr1 : RegsOk nx pc s.xs (srcEnv nx pc 0 a env) f :=
    ⟨fun j hj => (srcEnv_rid _ _ _ _ _ hj).trans (hr.1 j hj), hr.2⟩
  refine ⟨?_, srcEnv_val hr1 hb hvb, fun i hi => (srcEnv_rid _ _ _ _ _ hi).trans (hr1.1 i hi)⟩
  rw [srcEnv_srcId _ _ _ _ _ _ _ ha (by decide)]
  exact srcEnv_val hr ha hva

/-! ## Entering a main block -/

theorem gotoEdge_main {nx : Nat} {code : Beam.Code} {q : Ssa.State} {pc' : Nat}
    {args : List Nat} {g : Nat → Val} (hf : q.func = 1) (hpc : pc' ≤ code.size)
    (hargs : Ssa.getVs q.env args = some ((List.range nx).map g)) :
    ∃ env', Ssa.gotoEdge (prog nx code) q (mainIdx pc') args =
        .next none { st q 0 env' with block := mainIdx pc' } ∧
      ∀ i < nx, env' (rid nx pc' i) = some (g i) := by
  obtain ⟨env', h1, h2⟩ := setVs_regs q.env nx pc' g
  refine ⟨env', ?_, h2⟩
  unfold Ssa.gotoEdge Ssa.enterBlock
  rw [hargs]
  simp only [hf, blockOf_main nx code hpc, mainBlk_params, h1]
  simp [st, hf]

/-- Building the relation for the BEAM state after a step that lands on `pc'`. -/
theorem rel_of {nx : Nat} {code : Beam.Code} {s' : Beam.State} {q : Ssa.State} (g : Nat → Val)
    (hfr : s'.frames = []) (hf : q.func = 1) (hb : q.block = mainIdx s'.pc) (hip : q.ip = 0)
    (henv : ∀ i < nx, q.env (rid nx s'.pc i) = some (g i))
    (hx : ∀ i < nx, ∀ w, s'.xs i = some w → w = g i) (hr : q.reds = s'.reds)
    (hst : StackRel nx code s'.conts q.stack) : Rel nx code s' q :=
  ⟨hfr, hf, hb, hip, ⟨g, henv, hx⟩, hr, hst⟩

/-- A terminator `jump (mainIdx pc') args` whose arguments evaluate to `g`. -/
theorem jump_main {nx : Nat} {code : Beam.Code} {q : Ssa.State} {blk : Ssa.Block} {pc' : Nat}
    {args : List Nat} {g : Nat → Val}
    (hb : Ssa.blockOf (prog nx code) q.func q.block = some blk) (hip : q.ip = blk.instrs.length)
    (ht : blk.term = .jump (mainIdx pc') args) (hf : q.func = 1) (hpc : pc' ≤ code.size)
    (hargs : Ssa.getVs q.env args = some ((List.range nx).map g)) :
    ∃ env', Ssa.stepSsa (prog nx code) q =
        .next none { st q 0 env' with block := mainIdx pc' } ∧
      ∀ i < nx, env' (rid nx pc' i) = some (g i) := by
  obtain ⟨env', h1, h2⟩ := gotoEdge_main (code := code) hf hpc hargs
  refine ⟨env', ?_, h2⟩
  rw [step_term hb hip, ht]
  exact h1

/-- `getVs` of the registers with one register replaced. -/
theorem getVs_regsWith {nx pc d v : Nat} {env : Ssa.Env} {f : Nat → Val} {w : Val}
    (hf : ∀ i < nx, env (rid nx pc i) = some (f i)) (hv : env v = some w) :
    Ssa.getVs env (regsWith nx pc d v) =
      some ((List.range nx).map fun i => if i = d then w else f i) := by
  unfold regsWith
  refine getVs_map env _ _ _ ?_
  intro i hi
  have hi := List.mem_range.mp hi
  by_cases h : i = d
  · simp [h, hv]
  · simp [h, hf i hi]

theorem getVs_regsWith2 {nx pc d1 v1 d2 v2 : Nat} {env : Ssa.Env} {f : Nat → Val}
    {w1 w2 : Val} (hf : ∀ i < nx, env (rid nx pc i) = some (f i)) (hv1 : env v1 = some w1)
    (hv2 : env v2 = some w2) :
    Ssa.getVs env (regsWith2 nx pc d1 v1 d2 v2) =
      some ((List.range nx).map fun i => if i = d2 then w2 else if i = d1 then w1 else f i) := by
  unfold regsWith2
  refine getVs_map env _ _ _ ?_
  intro i hi
  have hi := List.mem_range.mp hi
  by_cases h2 : i = d2
  · simp [h2, hv2]
  · by_cases h1 : i = d1
    · subst h1; simp [h2, hv1]
    · simp [h1, h2, hf i hi]

theorem setX_agree {nx d : Nat} {xs : Nat → Option Val} {f : Nat → Val} {v : Val}
    (hx : ∀ i < nx, ∀ w, xs i = some w → w = f i) :
    ∀ i < nx, ∀ w, Beam.setX xs d v i = some w → w = (if i = d then v else f i) := by
  intro i hi w h
  unfold Beam.setX at h
  by_cases hd : i = d
  · simp [hd] at h; simp [hd, h]
  · simp [hd] at h; simp [hd, hx i hi w h]

/-! ## Exceptions -/

/-- Exceptions never find a handler: every SSA frame of the related stack has no exception
edge, so `propagate` ends the process. -/
theorem propagate_done {nx : Nat} {code : Beam.Code} {p : Ssa.Program} {q : Ssa.State}
    {cs : List Beam.Cont} (hst : StackRel nx code cs q.stack) (cls : ExcClass) (v : Val) :
    Ssa.propagate p q cls v = .done (.exc cls v) := by
  unfold Ssa.propagate
  suffices ∀ cs frs, StackRel nx code cs frs → Ssa.propagate.go p q cls v frs = .done (.exc cls v) from
    this _ _ hst
  intro cs frs h
  induction h with
  | root fr _ _ _ _ he => simp [Ssa.propagate.go, he]
  | call c cs fr frs p a l t _ _ _ _ _ _ _ he _ ih => simp [Ssa.propagate.go, he, ih]

/-- BEAM `raise` with no `try` frame ends the process. -/
theorem raiseExc_done {code : Beam.Code} {s : Beam.State} (hfr : s.frames = []) (cls : ExcClass)
    (v : Val) : Beam.raiseExc code s cls v = .done (.exc cls v) := by
  simp [Beam.raiseExc, hfr, Beam.unwind]

theorem raiseExc_not_next {code : Beam.Code} {s s' : Beam.State} (hfr : s.frames = [])
    {cls : ExcClass} {v : Val} {ev : Option Beam.Event} :
    Beam.raiseExc code s cls v ≠ .next ev s' := by
  rw [raiseExc_done hfr]; intro h; cases h

/-- A terminator `raise cls r` with `r` bound to `v` ends the SSA run like BEAM. -/
theorem raise_term {nx : Nat} {code : Beam.Code} {q : Ssa.State} {blk : Ssa.Block}
    {cls : ExcClass} {r : Nat} {v : Val} {cs : List Beam.Cont}
    (hb : Ssa.blockOf (prog nx code) q.func q.block = some blk) (hip : q.ip = blk.instrs.length)
    (ht : blk.term = .raise cls r) (hv : q.env r = some v) (hst : StackRel nx code cs q.stack) :
    Ssa.stepSsa (prog nx code) q = .done (.exc cls v) := by
  rw [step_term hb hip, ht]
  simp only [Ssa.stepTerm, hv]
  exact propagate_done hst cls v

/-! ## Reductions -/

theorem gotoIns_step {p : Ssa.Program} {q : Ssa.State} {pc t : Nat} :
    Ssa.stepInstr p q (gotoIns pc t) =
      if t ≤ pc then
        (if q.reds < 1 then .next (some .yield) { q with reds := 4000 - 1, ip := q.ip + 1 }
         else .next none { q with reds := q.reds - 1, ip := q.ip + 1 })
      else .next none { q with ip := q.ip + 1 } := by
  unfold gotoIns
  split <;> rfl

end BeamcProofs.Sim.BeamToSsa

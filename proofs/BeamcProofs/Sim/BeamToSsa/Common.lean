/-
  Shared pieces of the per-instruction simulation proofs: the one-step obligation `SimStep`,
  state vectors holding a BEAM register file and frame stack (`Holds`), operand reads,
  register writes, and entering a main block (static or dynamic target).
-/
import BeamcProofs.Sim.BeamToSsa.Exec

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS Obs)

/-- Match a BEAM result: successful steps retain their event and terminal steps their outcome. -/
def SimResult (nx : Nat) (code : Beam.Code) (q : Ssa.State) (result : Beam.StepRes) : Prop :=
  (∀ ev s', result = .next ev s' →
    ∃ q', Star (ssaLTS (prog nx code)) q ((ev.map fun _ => Obs.yield).toList) q' ∧
      Rel nx code s' q') ∧
  (∀ o, result = .done o →
    ∃ q', Star (ssaLTS (prog nx code)) q [] q' ∧ Ssa.stepSsa (prog nx code) q' = .done o)

/-- One BEAM step from `s` is matched from `q`. -/
abbrev SimStep (nx : Nat) (code : Beam.Code) (s : Beam.State) (q : Ssa.State) : Prop :=
  SimResult nx code q (Beam.stepBeam code s)

theorem SimResult.stuck {nx code q} : SimResult nx code q .stuck :=
  ⟨fun _ _ h => (by cases h), fun _ h => by cases h⟩

theorem SimResult.next {nx code q q' ev s}
    (h : Star (ssaLTS (prog nx code)) q ((ev.map fun _ => Obs.yield).toList) q')
    (hr : Rel nx code s q') : SimResult nx code q (.next ev s) :=
  ⟨fun _ _ hn => by cases hn; exact ⟨q', h, hr⟩, fun _ h => by cases h⟩

theorem SimResult.done {nx code q q' o}
    (h : Star (ssaLTS (prog nx code)) q [] q')
    (hf : Ssa.stepSsa (prog nx code) q' = .done o) : SimResult nx code q (.done o) :=
  ⟨fun _ _ h => (by cases h), fun _ hd => by cases hd; exact ⟨q', h, hf⟩⟩

theorem SimResult.pre {nx code q q' result}
    (h : Star (ssaLTS (prog nx code)) q [] q') (hs : SimResult nx code q' result) :
    SimResult nx code q result := by
  constructor
  · intro ev s' hnext
    obtain ⟨q'', hq, hr⟩ := hs.1 ev s' hnext
    exact ⟨q'', star_pre h hq, hr⟩
  · intro o hd
    obtain ⟨q'', hq, hf⟩ := hs.2 o hd
    exact ⟨q'', star_pre h hq, hf⟩

theorem SimResult.silent {nx code q q' result}
    (h : Ssa.stepSsa (prog nx code) q = .next none q') (hs : SimResult nx code q' result) :
    SimResult nx code q result :=
  hs.pre (star1 h)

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

/-- A no-op step (`HeapCheck`). -/
theorem step_nop {p : Ssa.Program} {q : Ssa.State} {blk : Ssa.Block} {w : Nat}
    (hb : Ssa.blockOf p q.func q.block = some blk) (hi : blk.instrs[q.ip]? = some (.heapCheck w)) :
    Ssa.stepSsa p q = .next none (st q (q.ip + 1) q.env) := by
  rw [step_instr hb hi]; rfl

/-- A `Prim` with one result that succeeds. -/
theorem step_prim1 {p : Ssa.Program} {q : Ssa.State} {blk : Ssa.Block} {d : Nat} {op : Nat}
    {args : List Nat} {fl : Option Nat} {vs : List Val} {v : Val}
    (hb : Ssa.blockOf p q.func q.block = some blk)
    (hi : blk.instrs[q.ip]? = some (.prim [d] op args fl))
    (ha : Ssa.getVs q.env args = some vs) (hp : p.primSem op vs = some (.ok [v])) :
    Ssa.stepSsa p q = .next none (st q (q.ip + 1) (Ssa.setV q.env d v)) := by
  rw [step_instr hb hi]
  simp [Ssa.stepInstr, ha, hp, Ssa.setVs]
  rfl

/-! ## Register files held by a state vector -/

/-- `sv` holds the BEAM register file `xs` (every defined register) and frame stack `fs`. -/
def Holds (nx : Nat) (env : Ssa.Env) (sv : SV) (xs : Nat → Option Val) (fs : List Beam.Frame) :
    Prop :=
  (∃ f : Nat → Val, (∀ i < nx, env (sv.r i) = some (f i)) ∧ (∀ i < nx, ∀ w, xs i = some w → w = f i)) ∧
  env sv.f = some (encF fs)

/-- Writes to other ids keep what a state vector holds. -/
theorem Holds.setV {nx : Nat} {env : Ssa.Env} {sv : SV} {xs fs} (h : Holds nx env sv xs fs)
    {d : Nat} (v : Val) (hr : ∀ i < nx, sv.r i ≠ d) (hf : sv.f ≠ d) :
    Holds nx (Ssa.setV env d v) sv xs fs := by
  obtain ⟨⟨f, h1, h2⟩, h3⟩ := h
  exact ⟨⟨f, fun i hi => by rw [setV_ne _ _ (hr i hi)]; exact h1 i hi, h2⟩,
    by rw [setV_ne _ _ hf]; exact h3⟩

/-- The main block of a pc holds the BEAM state of a related pair. -/
theorem rel_holds {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    (h : Rel nx code s q) : Holds nx q.env (svOf nx s.pc) s.xs s.frames :=
  ⟨h.vals, h.frames⟩

theorem rel_of {nx : Nat} {code : Beam.Code} {s' : Beam.State} {q : Ssa.State}
    (hf : q.func = 1) (hb : q.block = mainIdx s'.pc) (hip : q.ip = 0)
    (hh : Holds nx q.env (svOf nx s'.pc) s'.xs s'.frames) (hr : q.reds = s'.reds)
    (hst : StackRel nx code s'.conts q.stack) : Rel nx code s' q :=
  ⟨hf, hb, hip, hh.1, hh.2, hr, hst⟩

theorem jumpBlk_params (nx : Nat) (code : Beam.Code) (pc l : Nat) (ps : List Nat) :
    (jumpBlk nx code pc l ps).params = ps := by
  unfold jumpBlk; split <;> rfl

theorem testBlk_params (nx pc : Nat) (ins : List Ssa.Instr) (neg : Bool) :
    (testBlk nx pc ins neg).params = (svOf nx pc).args nx := by
  unfold testBlk; split <;> rfl

theorem mainBlk_params (nx : Nat) (code : Beam.Code) (pc : Nat) :
    (mainBlk nx code pc).params = (svOf nx pc).args nx := by
  unfold mainBlk
  split <;> (try split) <;>
    simp only [jumpBlk_params, testBlk_params, arithMain, raiseTagBlk, frameOpBlk, stuckBlk]

/-- Entering the main block of `pc'` with a state vector holding `xs`, `fs`. -/
theorem gotoEdge_main {nx : Nat} {code : Beam.Code} {q : Ssa.State} {pc' : Nat} {sv : SV}
    {xs fs} (hf : q.func = 1) (hpc : pc' ≤ code.size) (hh : Holds nx q.env sv xs fs) :
    ∃ env', Ssa.gotoEdge (prog nx code) q (mainIdx pc') (sv.args nx) =
        .next none { st q 0 env' with block := mainIdx pc' } ∧
      Holds nx env' (svOf nx pc') xs fs := by
  obtain ⟨⟨f, h1, h2⟩, h3⟩ := hh
  obtain ⟨env', e1, e2, e3⟩ := setVs_sv q.env nx pc' f (encF fs)
  refine ⟨env', ?_, ⟨f, e2, h2⟩, e3⟩
  unfold Ssa.gotoEdge Ssa.enterBlock
  rw [getVs_sv q.env nx sv f _ h1 h3]
  have hp : (mainBlk nx code pc').params = (svOf nx pc').args nx := mainBlk_params nx code pc'
  simp only [hf, blockOf_main nx code hpc, hp, e1]
  simp [st, hf]

theorem jump_main {nx : Nat} {code : Beam.Code} {q : Ssa.State} {blk : Ssa.Block} {pc' : Nat}
    {sv : SV} {xs fs} (hb : Ssa.blockOf (prog nx code) q.func q.block = some blk)
    (hip : q.ip = blk.instrs.length) (ht : blk.term = .jump (mainIdx pc') (sv.args nx))
    (hf : q.func = 1) (hpc : pc' ≤ code.size) (hh : Holds nx q.env sv xs fs) :
    ∃ env', Ssa.stepSsa (prog nx code) q = .next none { st q 0 env' with block := mainIdx pc' } ∧
      Holds nx env' (svOf nx pc') xs fs := by
  obtain ⟨env', h1, h2⟩ := gotoEdge_main (code := code) (pc' := pc') hf hpc hh
  exact ⟨env', by rw [step_term hb hip, ht]; exact h1, h2⟩

/-- The translated main block for a decoded instruction. -/
theorem rel_block {nx code s q ins} (hr : Rel nx code s q) (hc : code[s.pc]? = some ins) :
    Ssa.blockOf (prog nx code) q.func q.block = some (mainBlk nx code s.pc) := by
  rw [hr.func, hr.block, blockOf_main nx code (Nat.le_of_lt (pc_lt_of_get hc))]

theorem sim_nextJ {nx code : _} {q : Ssa.State} {blk : Ssa.Block} {pc : Nat} {sv : SV}
    {s : Beam.State} (hb : Ssa.blockOf (prog nx code) q.func q.block = some blk)
    (hip : q.ip = blk.instrs.length) (ht : blk.term = nextJ nx pc sv)
    (hf : q.func = 1) (hpc : pc < code.size) (hh : Holds nx q.env sv s.xs s.frames)
    (hr : q.reds = s.reds) (hs : StackRel nx code s.conts q.stack) :
    SimResult nx code q (.next none { s with pc := pc + 1 }) := by
  obtain ⟨_, hj, hh'⟩ := jump_main hb hip ht hf hpc hh
  exact SimResult.next (star1 hj) (rel_of (by simpa using hf) rfl rfl hh' (by simpa using hr) hs)

theorem goto_empty {nx : Nat} {code : Beam.Code} {q : Ssa.State} {b : Nat} {blk : Ssa.Block}
    (hb : Ssa.blockOf (prog nx code) q.func b = some blk) (hp : blk.params = []) :
    Ssa.gotoEdge (prog nx code) q b [] = .next none { q with block := b, ip := 0 } := by
  simp [Ssa.gotoEdge, Ssa.getVs, Ssa.enterBlock, hb, hp, Ssa.setVs]

theorem jump_empty {nx : Nat} {code : Beam.Code} {q : Ssa.State} {b : Nat} {blk blk' : Ssa.Block}
    (hb : Ssa.blockOf (prog nx code) q.func q.block = some blk) (hi : q.ip = blk.instrs.length)
    (ht : blk.term = .jump b []) (hb' : Ssa.blockOf (prog nx code) q.func b = some blk')
    (hp : blk'.params = []) :
    Ssa.stepSsa (prog nx code) q = .next none { q with block := b, ip := 0 } := by
  rw [step_term hb hi, ht]
  exact goto_empty hb' hp

/-- The reduction instruction charges precisely the same step as `Beam.takeRed`. -/
theorem step_reds1 {p : Ssa.Program} {q : Ssa.State} {blk : Ssa.Block}
    (hb : Ssa.blockOf p q.func q.block = some blk)
    (hi : blk.instrs[q.ip]? = some (.redsCheck 1)) :
    Ssa.stepSsa p q = .next ((Beam.takeRed q.reds).1.map fun _ => Ssa.Event.yield)
      { q with ip := q.ip + 1, reds := (Beam.takeRed q.reds).2 } := by
  rw [step_instr hb hi]
  by_cases hz : q.reds = 0
  · simp [Ssa.stepInstr, Beam.takeRed, hz, Beam.contextReds, Ssa.stepInstr.contextRedsSsa]
  · have hn : ¬ q.reds < 1 := by omega
    simp [Ssa.stepInstr, Beam.takeRed, hz, hn]

theorem takeRed_obs (r : Nat) :
    obs ((Beam.takeRed r).1.map fun _ => Ssa.Event.yield) =
      ((Beam.takeRed r).1.map fun _ => Obs.yield).toList := by
  cases (Beam.takeRed r).1 <;> rfl

theorem find_range_eq (n t : Nat) (ht : t < n) :
    (List.range n).find? (fun c : Nat => c == t) = some t := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.find?_append]
    by_cases h : t < n
    · rw [ih h]; rfl
    · have htn : t = n := by omega
      subst htn
      have : (List.range t).find? (fun c : Nat => c == t) = none := by
        rw [List.find?_eq_none]; intro c hc; simp at hc ⊢; omega
      rw [this]; simp

theorem dispatch_find (nx : Nat) (code : Beam.Code) (sv : SV) {t : Nat} (ht : t < code.size) :
    ((List.range code.size).map fun (c : Nat) =>
        (Ssa.SwitchKey.small (c : Int), mainIdx c, sv.args nx)).find?
      (fun c => valEqExact c.1.toVal (.int (t : Int))) =
    some (Ssa.SwitchKey.small (t : Int), mainIdx t, sv.args nx) := by
  rw [List.find?_map]
  have : ((fun c : Ssa.SwitchKey × Nat × List Nat => valEqExact c.1.toVal (.int (t : Int))) ∘
      fun (c : Nat) => (Ssa.SwitchKey.small (c : Int), mainIdx c, sv.args nx)) =
      fun c : Nat => c == t := by
    funext c
    have hi : ((c : Int) = (t : Int)) ↔ c = t := Int.ofNat_inj
    by_cases h : c = t <;> simp [Ssa.SwitchKey.toVal, valEqExact, h, hi]
  rw [this, find_range_eq _ _ ht]
  rfl

/-- A dynamic jump (`dispatch`) to the pc held in `t`. -/
theorem dispatch_main {nx : Nat} {code : Beam.Code} {q : Ssa.State} {blk : Ssa.Block}
    {tv tpc : Nat} {sv : SV} {xs fs} (hb : Ssa.blockOf (prog nx code) q.func q.block = some blk)
    (hip : q.ip = blk.instrs.length) (ht : blk.term = dispatch code nx tv sv)
    (hf : q.func = 1) (htv : q.env tv = some (.int (tpc : Int))) (hpc : tpc < code.size)
    (hh : Holds nx q.env sv xs fs) :
    ∃ env', Ssa.stepSsa (prog nx code) q = .next none { st q 0 env' with block := mainIdx tpc } ∧
      Holds nx env' (svOf nx tpc) xs fs := by
  obtain ⟨env', h1, h2⟩ := gotoEdge_main (code := code) (pc' := tpc) hf (Nat.le_of_lt hpc) hh
  refine ⟨env', ?_, h2⟩
  rw [step_term hb hip, ht]
  simp only [dispatch, Ssa.stepTerm, htv, dispatch_find nx code sv hpc]
  exact h1

/-! ## Operands -/

theorem srcOk_x {nx : Nat} {s : Beam.Src} (hs : srcOk nx s = true) {i : Nat}
    (h : s = .reg (.x i)) : i < nx := by
  subst h; simpa [srcOk, xOk] using hs

/-- The environment after `srcIns nx pc k j s` read value `v`. -/
def srcEnv (nx pc k : Nat) (s : Beam.Src) (v : Val) (env : Ssa.Env) : Ssa.Env :=
  match s with
  | .reg (.x _) => env
  | _ => Ssa.setV env (tmp nx pc k) v

theorem evalSrc_of_read {s : Beam.State} {src : Beam.Src} {v : Val}
    (h : Beam.readSrc s src = some v) (hx : ∀ i, src ≠ .reg (.x i)) : evalSrc s.frames src = some v := by
  cases src with
  | reg r =>
    cases r with
    | x i => exact absurd rfl (hx i)
    | y n => simpa [Beam.readSrc, Beam.readReg, evalSrc] using h
  | int n => simpa [Beam.readSrc, evalSrc] using h
  | atom a => simpa [Beam.readSrc, evalSrc] using h
  | nil => simpa [Beam.readSrc, evalSrc] using h
  | lit w => simpa [Beam.readSrc, evalSrc] using h

/-- Materialising operand `j` of `pc` (it is `src`) that the BEAM state reads as `v`. -/
theorem step_src {nx : Nat} {code : Beam.Code} {q : Ssa.State} {blk : Ssa.Block}
    {pc k j : Nat} {src : Beam.Src} {s : Beam.State} {v : Val}
    (hb : Ssa.blockOf (prog nx code) q.func q.block = some blk)
    (hi : blk.instrs[q.ip]? = some (srcIns nx pc k j src)) (hat : srcAt code pc j = some src)
    (hF : q.env (fid nx pc) = some (encF s.frames)) (hv : Beam.readSrc s src = some v) :
    Ssa.stepSsa (prog nx code) q = .next none (st q (q.ip + 1) (srcEnv nx pc k src v q.env)) := by
  by_cases hx : ∃ i, src = .reg (.x i)
  · obtain ⟨i, rfl⟩ := hx
    exact step_nop (w := 0) hb hi
  · have hx' : ∀ i, src ≠ .reg (.x i) := fun i h => hx ⟨i, h⟩
    have he := evalSrc_of_read hv hx'
    have hins : srcIns nx pc k j src = prim [tmp nx pc k] (.src pc j) [fid nx pc] none := by
      cases src with
      | reg r => cases r with
        | x i => exact absurd rfl (hx' i)
        | y _ => rfl
      | _ => rfl
    have henv : srcEnv nx pc k src v q.env = Ssa.setV q.env (tmp nx pc k) v := by
      cases src with
      | reg r => cases r with
        | x i => exact absurd rfl (hx' i)
        | y _ => rfl
      | _ => rfl
    rw [henv]
    rw [hins] at hi
    exact step_prim1 (vs := [encF s.frames]) hb hi (by simp [Ssa.getVs, hF])
      (by simp [prog, opSem, hat, he])

/-- After materialisation, the operand id holds `v` (given the registers it may name). -/
theorem srcEnv_val {nx pc k : Nat} {src : Beam.Src} {s : Beam.State} {v : Val} {env : Ssa.Env}
    {f : Nat → Val} (hr : ∀ i < nx, env (rid pc i) = some (f i))
    (hx : ∀ i < nx, ∀ w, s.xs i = some w → w = f i) (hs : srcOk nx src = true)
    (hv : Beam.readSrc s src = some v) : srcEnv nx pc k src v env (srcId nx pc k src) = some v := by
  cases src with
  | reg r =>
    cases r with
    | x i =>
      have hi : i < nx := by simpa [srcOk, xOk] using hs
      simp only [Beam.readSrc, Beam.readReg] at hv
      simp only [srcEnv, srcId, hr i hi, hx i hi v hv]
    | y n => simp [srcEnv, srcId, setV_same]
  | _ => simp [srcEnv, srcId, setV_same]

/-- Materialisation only writes temporary `k`. -/
theorem srcEnv_other {nx pc k : Nat} {src : Beam.Src} {v : Val} {env : Ssa.Env} {d : Nat}
    (hd : d ≠ tmp nx pc k) : srcEnv nx pc k src v env d = env d := by
  cases src with
  | reg r => cases r with
    | x _ => rfl
    | y _ => exact setV_ne _ _ hd
  | _ => exact setV_ne _ _ hd

/-- A materialised operand of temporary `k` survives a write to another temporary. -/
theorem srcId_ne {nx pc k k' : Nat} {src : Beam.Src} (hs : srcOk nx src = true) (hk : k ≠ k') :
    srcId nx pc k src ≠ tmp nx pc k' := by
  cases src with
  | reg r =>
    cases r with
    | x i =>
      have : i < nx := by simpa [srcOk, xOk] using hs
      simp only [srcId]; ids
    | y _ => simp only [srcId]; ids
  | _ => simp only [srcId]; ids

/-- Reading an operand preserves the entry state vector. -/
theorem Holds.srcEnv {nx pc k : Nat} {env : Ssa.Env} {s : Beam.State} {src : Beam.Src} (v : Val)
    (hh : Holds nx env (svOf nx pc) s.xs s.frames) :
    Holds nx (srcEnv nx pc k src v env) (svOf nx pc) s.xs s.frames := by
  obtain ⟨⟨f, hr, hx⟩, hf⟩ := hh
  exact ⟨⟨f, fun i hi => (srcEnv_other (by simp only [svOf]; ids)).trans (hr i hi), hx⟩,
    (srcEnv_other (by simp only [svOf]; ids)).trans hf⟩

structure SrcRead (nx pc k : Nat) (src : Beam.Src) (v : Val) (s : Beam.State)
    (q : Ssa.State) where
  val : (srcEnv nx pc k src v q.env) (srcId nx pc k src) = some v
  holds : Holds nx (srcEnv nx pc k src v q.env) (svOf nx pc) s.xs s.frames

theorem read_src {nx pc k : Nat} {s : Beam.State} {q : Ssa.State} {src : Beam.Src} {v : Val}
    (hh : Holds nx q.env (svOf nx pc) s.xs s.frames) (hs : srcOk nx src = true)
    (hv : Beam.readSrc s src = some v) : SrcRead nx pc k src v s q :=
  ⟨srcEnv_val hh.1.choose_spec.1 hh.1.choose_spec.2 hs hv, hh.srcEnv v⟩

/-- The two consecutive source reads used by binary instructions. -/
theorem step_src2 {nx code pc q blk a b s u v}
    (hb : Ssa.blockOf (prog nx code) q.func q.block = some blk)
    (hi : blk.instrs[q.ip]? = some (srcIns nx pc 0 0 a))
    (hj : blk.instrs[q.ip + 1]? = some (srcIns nx pc 1 1 b))
    (ha : srcAt code pc 0 = some a) (hb' : srcAt code pc 1 = some b)
    (hoa : srcOk nx a = true) (hob : srcOk nx b = true)
    (hu : Beam.readSrc s a = some u) (hv : Beam.readSrc s b = some v)
    (hh : Holds nx q.env (svOf nx pc) s.xs s.frames) :
    let q' := st q (q.ip + 1 + 1) (srcEnv nx pc 1 b v (srcEnv nx pc 0 a u q.env))
    Star (ssaLTS (prog nx code)) q [] q' ∧
      q'.env (srcId nx pc 0 a) = some u ∧ q'.env (srcId nx pc 1 b) = some v ∧
      Holds nx q'.env (svOf nx pc) s.xs s.frames := by
  let q1 := st q (q.ip + 1) (srcEnv nx pc 0 a u q.env)
  have h1 := step_src hb hi ha hh.2 hu
  have hr1 := read_src (k := 0) (q := q) hh hoa hu
  have h2 := step_src (q := q1) hb hj hb' hr1.holds.2 hv
  have hr2 := read_src (k := 1) (q := q1) hr1.holds hob hv
  exact ⟨star_cons h1 (star1 h2), (srcEnv_other (srcId_ne hoa (by decide))).trans hr1.val,
    hr2.val, hr2.holds⟩

/-- A write through the state vector, including the functional update of encoded y registers. -/
theorem step_dst {nx pc k : Nat} {code : Beam.Code} {q : Ssa.State} {blk : Ssa.Block}
    {sv : SV} {d : Beam.Reg} {src : Nat} {v : Val} {s s' : Beam.State}
    (hb : Ssa.blockOf (prog nx code) q.func q.block = some blk)
    (hi : blk.instrs[q.ip]? = some (dstIns nx pc k sv src d))
    (hh : Holds nx q.env sv s.xs s.frames) (hv : q.env src = some v)
    (hw : Beam.writeReg s d v = some s')
    (hnr : ∀ i < nx, sv.r i ≠ tmp nx pc k) :
    ∃ env', Ssa.stepSsa (prog nx code) q = .next none (st q (q.ip + 1) env') ∧
      Holds nx env' (dstSV nx pc k sv src d) s'.xs s'.frames ∧
      (∀ i, i ≠ tmp nx pc k → env' i = q.env i) := by
  obtain ⟨⟨f, hregs, hx⟩, hF⟩ := hh
  cases d with
  | x n =>
    change some { s with xs := Beam.setX s.xs n v } = some s' at hw
    cases hw
    refine ⟨q.env, step_nop hb hi, ⟨⟨fun i => if i = n then v else f i, ?_, ?_⟩, hF⟩, fun _ _ => rfl⟩
    · intro i hi
      by_cases he : i = n <;> simp [dstSV, SV.setR, he, hv, hregs i hi]
    · intro i hi w hw
      by_cases he : i = n
      · simpa [Beam.setX, he, eq_comm] using hw
      · simpa [he] using hx i hi w (by simpa [Beam.setX, he] using hw)
  | y n =>
    cases hy : Beam.setY s.frames n v with
    | none => simp [Beam.writeReg, hy] at hw
    | some fs =>
      simp [Beam.writeReg, hy] at hw
      subst s'
      refine ⟨_, step_prim1 (vs := [encF s.frames, v]) hb hi (by simp [Ssa.getVs, hF, hv])
        (by simp [prog, opSem, hy]), ⟨⟨f, ?_, hx⟩, setV_same _ _ _⟩, fun i hi => setV_ne _ _ hi⟩
      intro i hi
      exact (setV_ne _ _ (hnr i hi)).trans (hregs i hi)

theorem writeReg_reds_stack {s s' : Beam.State} {d : Beam.Reg} {v : Val}
    (hw : Beam.writeReg s d v = some s') : s'.reds = s.reds ∧ s'.conts = s.conts := by
  cases d with
  | x n => cases hw; exact ⟨rfl, rfl⟩
  | y n =>
    cases hy : Beam.setY s.frames n v <;> simp [Beam.writeReg, hy] at hw
    subst s'; exact ⟨rfl, rfl⟩

/-- Finish an instruction by writing its result and continuing at the next BEAM pc. -/
theorem sim_writeNext {nx code q blk s d k src v}
    (hb : Ssa.blockOf (prog nx code) q.func q.block = some blk)
    (hi : blk.instrs[q.ip]? = some (dstIns nx s.pc k (svOf nx s.pc) src d))
    (hit : q.ip + 1 = blk.instrs.length)
    (ht : blk.term = nextJ nx s.pc (dstSV nx s.pc k (svOf nx s.pc) src d))
    (hf : q.func = 1) (hp : s.pc < code.size)
    (hh : Holds nx q.env (svOf nx s.pc) s.xs s.frames) (hv : q.env src = some v)
    (hr : q.reds = s.reds) (hs : StackRel nx code s.conts q.stack) :
    SimResult nx code q (match Beam.writeReg s d v with
      | some s' => .next none { s' with pc := s.pc + 1 }
      | none => .stuck) := by
  cases hw : Beam.writeReg s d v with
  | none => exact SimResult.stuck
  | some s' =>
    obtain ⟨env', hstep, hh', -⟩ := step_dst hb hi hh hv hw (fun i hi => by simp only [svOf]; ids)
    obtain ⟨hred, hstack⟩ := writeReg_reds_stack hw
    exact (sim_nextJ (q := st q (q.ip + 1) env') (s := s') hb hit ht hf hp hh'
      (hr.trans hred.symm) (hstack ▸ hs)).silent hstep

end BeamcProofs.Sim.BeamToSsa

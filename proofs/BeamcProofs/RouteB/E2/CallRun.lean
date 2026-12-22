import BeamcProofs.RouteB.E2.T14MakeFunCall
import BeamcProofs.CertCheck.SegprodCont

/-!
# The straight-line run into a call, cut from a real execution (MAKEFUN-CALL-RUN (a), P4)

The producer reads a call's constant arguments by looking back over straight-line ops
(`const_before`, `xentry_before`); `T14MakeFunCall` / `BifCmpArg3` give the registers' values on every
`LineRun` into the call. Here a real execution gives that run: when the machine stands at op `pos` and
the ops `j .. pos - 1` are straight (`Straight`), the last `pos - j` steps went through exactly those
ops.

* `pc_from`: one step back. A step that lands at op `i + 1`, not a label, with op `i` straight, is op
  `i`'s local step: a jump lands at a label, a call or a restart at op 0, a return after a call op
  (`FramesCall`), a runtime call after itself or, polling, at itself (`nopoll`).
* `lineRun_into`: the run, from a start at a label or at op 0 (a cut point, a function's entry).
* `framesCall_step` / `envOk_step`: what the run needs of the state, kept by every step: each frame
  returns to the op after a call op, and the constants are the running function's.
* `nopoll_makeFun` / `nopoll_bifCmp`: the two calls that use it do not poll.
* `lineRun_of_init`: all of it from the boot state (`Init`), with no premise on the start.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.RouteB.E2

open beamc_core BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}

/-- Every frame returns to the op after a call op of its function. -/
def FramesCall (prog : Prog) (s : State W) : Prop :=
  ∀ fr ∈ s.frames, ∃ q op, fr.retOp = q + 1 ∧ prog.opAt fr.func q = some op ∧ ¬ StraightOp op

/-- The constants are the running function's. -/
def EnvOk (prog : Prog) (s : State W) : Prop := s.m.env = prog.consts s.func

/-- A local step falls through or lands at a label. -/
theorem machStep_pc {ops : List mach.MachOp} {m m' : MState} (h : MachStep ops m m') :
    m'.pc = m.pc + 1 ∨ ∃ l, ops[m'.pc]? = some (.Label l) := by
  cases h with
  | jmp _ hl => exact .inr ⟨_, hl⟩
  | jccTaken _ _ hl => exact .inr ⟨_, hl⟩
  | floatNeg =>
    left
    simp only [MState.adv, MState.floatNeg]
    split <;> rfl
  | _ =>
    left
    simp only [MState.adv, MState.alu_pc, MState.shift_pc, MState.fcmp,
      MState.setFlags, MState.set, MState.mulOvf, MState.load64, MState.store64, MState.divRem]

/-- A runtime call's op is not straight. -/
theorem callee_op {f pc : Nat} {c : Callee} (h : tbl.calleeAt prog f pc = some c) :
    ∃ op, prog.opAt f pc = some op ∧ ¬ StraightOp op := by
  unfold AbiTable.calleeAt at h
  split at h
  · exact ⟨_, by assumption, id⟩
  · exact ⟨_, by assumption, id⟩
  · exact ⟨_, by assumption, id⟩
  · cases h

/-- **One step back along a straight line.** -/
theorem pc_from {s s' : State W} {tr : Trace} (h : MachEvStep arch abi prog tbl runtime s tr s')
    (fc : FramesCall prog s) (run : s'.outcome = .running) {i : Nat} (hpc : s'.m.pc = i + 1)
    {op : mach.MachOp} (hop : prog.opAt s'.func i = some op) (hs : StraightOp op)
    (nl : ∀ l, prog.opAt s'.func (i + 1) ≠ some (.Label l))
    (nopoll : ∀ c, tbl.calleeAt prog s'.func (i + 1) = some c → (tbl.row c).resumes ≠ .poll) :
    s.func = s'.func ∧ s.m.pc = i ∧
      ∃ ops, prog.funcs[s'.func]? = some ops ∧ MachStep ops s.m s'.m := by
  -- a step by an op that is not straight does not come from op `i`
  have bad : ∀ {op' : mach.MachOp}, prog.opAt s'.func i = some op' → ¬ StraightOp op' → False := by
    intro op' h1 h2
    rw [hop] at h1
    cases h1
    exact h2 hs
  cases h with
  | @localOp ops m' _ hf st _ =>
    have hpc' : m'.pc = i + 1 := hpc
    rcases machStep_pc st with e | ⟨l, hl⟩
    · exact ⟨rfl, by omega, ops, hf, st⟩
    · exfalso
      rw [hpc'] at hl
      refine nl l ?_
      show prog.opAt s.func (i + 1) = _
      rw [Prog.opAt, hf]
      exact hl
  | @rtCall c _ _ _ hc _ hr =>
    exfalso
    obtain ⟨hres, -⟩ := hr
    obtain ⟨op', h1, h2⟩ := callee_op hc
    cases hrs : (tbl.row c).resumes with
    | next =>
      rw [hrs] at hres
      obtain ⟨hp, hfn, -⟩ := hres
      have e : s.m.pc = i := by omega
      exact bad (by rw [hfn, ← e]; exact h1) h2
    | poll =>
      rw [hrs] at hres
      obtain ⟨hp, hfn, -⟩ := hres
      rcases hp with hp | hp
      · have e : s.m.pc = i := by omega
        exact bad (by rw [hfn, ← e]; exact h1) h2
      · have e : s.m.pc = i + 1 := by omega
        exact nopoll c (by rw [hfn, ← e]; exact hc) hrs
    | restart =>
      rw [hrs] at hres
      have := hres.1
      omega
  | callFunc _ _ _ _ _ hp => exact absurd (hp.2.2.2.1.symm.trans hpc) (by omega)
  | callInd _ _ _ _ _ hp hx =>
    exact absurd ((hx.2.2.2.1.trans hp.2.2.2.1).symm.trans hpc) (by omega)
  | @ret fr rest m' _ _ hfr _ _ hp =>
    exfalso
    obtain ⟨q, op', hq, h1, h2⟩ := fc fr (by rw [hfr]; exact List.mem_cons_self ..)
    have hp4 : m'.pc = fr.retOp := hp.2.2.2.1
    have hpc' : m'.pc = i + 1 := hpc
    have e : q = i := by omega
    exact bad (e ▸ h1) h2
  | retTop => cases run
  | tailFunc _ _ _ _ hp => exact absurd (hp.2.2.1.symm.trans hpc) (by omega)
  | tailInd _ _ _ _ hp hx => exact absurd ((hx.2.2.2.1.trans hp.2.2.1).symm.trans hpc) (by omega)
  | @xret _ fr rest m' _ _ _ hfr _ _ hp =>
    exfalso
    obtain ⟨q, op', hq, h1, h2⟩ := fc fr (by rw [hfr]; exact List.mem_cons_self ..)
    have hp4 : m'.pc = fr.retOp := hp.2.2.2.1
    have hpc' : m'.pc = i + 1 := hpc
    have e : q = i := by omega
    exact bad (e ▸ h1) h2
  | xretTop => cases run
  | @callXret _ _ _ m' _ h2 _ _ _ _ hp =>
    exfalso
    have hp4 : m'.pc = s.m.pc + 1 := hp.2.2.2.1
    have hpc' : m'.pc = i + 1 := hpc
    have e : s.m.pc = i := by omega
    exact bad (e ▸ h2) id
  | frameNop _ h2 _ =>
    exfalso
    have hpc' : s.m.pc + 1 = i + 1 := hpc
    have e : s.m.pc = i := by omega
    rcases h2 with h2 | h2
    · exact bad (e ▸ h2) id
    · exact bad (e ▸ h2) id
  | @frameEnter _ m' _ h2 _ _ hp =>
    exfalso
    obtain ⟨-, -, -, -, -, hp6, -⟩ := hp
    have hpc' : m'.pc = i + 1 := hpc
    have e : s.m.pc = i := by omega
    exact bad (e ▸ h2) id
  | @frameExit _ m' _ h2 _ hp =>
    exfalso
    obtain ⟨-, -, -, -, -, hp6, -⟩ := hp
    have hpc' : m'.pc = i + 1 := hpc
    have e : s.m.pc = i := by omega
    exact bad (e ▸ h2) id
  | trap => cases run
  | @jumpTable _ _ l k ops m' _ _ _ _ _ hf hl hp =>
    exfalso
    have hp1 : m'.pc = k := hp.1
    have hpc' : m'.pc = i + 1 := hpc
    refine nl l ?_
    show prog.opAt s.func (i + 1) = _
    rw [Prog.opAt, hf, ← hpc', hp1]
    exact hl

/-- **A step keeps `FramesCall`**: a call pushes the op after itself, a return pops, a restart leaves
no frame. -/
theorem framesCall_step {s s' : State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s') (fc : FramesCall prog s) :
    FramesCall prog s' := by
  cases h with
  | rtCall _ _ _ hr =>
    obtain ⟨hres, -⟩ := hr
    revert hres
    cases (tbl.row _).resumes with
    | next => intro hres fr hfr; rw [hres.2.2.1] at hfr; exact fc fr hfr
    | poll => intro hres fr hfr; rw [hres.2.2.1] at hfr; exact fc fr hfr
    | restart => intro hres fr hfr; rw [hres.2.1] at hfr; cases hfr
  | callFunc _ h2 =>
    intro fr hfr
    rcases List.mem_cons.mp hfr with rfl | hfr
    · exact ⟨_, _, rfl, h2, id⟩
    · exact fc fr hfr
  | callInd _ h2 =>
    intro fr hfr
    rcases List.mem_cons.mp hfr with rfl | hfr
    · exact ⟨_, _, rfl, h2, id⟩
    · exact fc fr hfr
  | ret _ _ hfs => exact fun fr hfr => fc fr (by rw [hfs]; exact List.mem_cons_of_mem _ hfr)
  | xret _ _ _ hfs => exact fun fr hfr => fc fr (by rw [hfs]; exact List.mem_cons_of_mem _ hfr)
  | _ => exact fc

/-- **A step keeps `EnvOk`**: control enters a function with its constants. -/
theorem envOk_step {s s' : State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s') (e : EnvOk prog s) : EnvOk prog s' := by
  cases h with
  | localOp _ _ st _ => exact st.env_eq.trans e
  | rtCall _ _ _ hr => exact hr.2.2.2.2.1
  | callFunc _ _ _ _ _ hp => exact hp.2.2.2.2.1
  | callInd _ _ _ _ _ hp hx => exact hx.2.2.2.2.2.1.trans hp.2.2.2.2.1
  | ret _ _ _ _ _ hp => exact hp.2.2.2.2.1
  | tailFunc _ _ _ _ hp => exact hp.2.2.2.1
  | tailInd _ _ _ _ hp hx => exact hx.2.2.2.2.2.1.trans hp.2.2.2.1
  | xret _ _ _ _ _ _ hp => exact hp.2.2.2.2.1
  | callXret _ _ _ _ _ _ hp => exact hp.2.2.2.2.1
  | frameEnter _ _ _ _ hp => exact hp.2.2.2.2.2.2.1.trans e
  | frameExit _ _ _ hp => exact hp.2.2.2.2.2.2.1.trans e
  | jumpTable _ _ _ _ _ _ _ hp => exact hp.2.2.1.trans e
  | _ => exact e

/-- Where an execution may be cut: at op 0 or at a label (a function's entry, a cut point). -/
def AtStart (prog : Prog) (s : State W) : Prop :=
  s.m.pc = 0 ∨ ∃ l, prog.opAt s.func s.m.pc = some (.Label l)

/-- **The straight-line run into op `pos`** (MAKEFUN-CALL-RUN (a), any call site): an execution
`σ 0 … σ K` from a cut (`AtStart`, `FramesCall`) stands at op `pos` of function `F`, which is no
label and does not poll, and the ops `j .. pos - 1` are straight. Then its last `pos - j` steps are the
`LineRun` over them; the state at op `i` is `σ (K - (pos - i))`, at the call `σ K`. -/
theorem lineRun_into {σ : Nat → State W} {ev : Nat → Trace} {K : Nat}
    (step : ∀ k, k < K → MachEvStep arch abi prog tbl runtime (σ k) (ev k) (σ (k + 1)))
    (start : AtStart prog (σ 0)) (fc : FramesCall prog (σ 0)) (run : (σ K).outcome = .running)
    {F j pos : Nat} {ops : List mach.MachOp} (hf : (σ K).func = F) (hops : prog.funcs[F]? = some ops)
    (hpc : (σ K).m.pc = pos) (hj : j ≤ pos) (st : Straight ops j pos)
    (nl : ∀ l, ops[pos]? ≠ some (.Label l))
    (nopoll : ∀ c, tbl.calleeAt prog F pos = some c → (tbl.row c).resumes ≠ .poll) :
    pos - j ≤ K ∧ LineRun ops (fun i => (σ (K - (pos - i))).m) j pos ∧
      ∀ i, j ≤ i → i ≤ pos → (σ (K - (pos - i))).func = F := by
  have opAt : ∀ q, prog.opAt F q = ops[q]? := fun q => by rw [Prog.opAt, hops]; rfl
  have fcs : ∀ k, k ≤ K → FramesCall prog (σ k) := by
    intro k
    induction k with
    | zero => exact fun _ => fc
    | succ k ih => exact fun hk => framesCall_step (step k (by omega)) (ih (by omega))
  -- `d` steps before the end the machine is at op `pos - d`
  have back : ∀ d, d ≤ pos - j → d ≤ K ∧ (σ (K - d)).func = F ∧ (σ (K - d)).m.pc = pos - d ∧
      (σ (K - d)).outcome = .running ∧
      (0 < d → MachStep ops (σ (K - d)).m (σ (K - d + 1)).m) := by
    intro d
    induction d with
    | zero => exact fun _ => ⟨by omega, hf, hpc, run, fun h => absurd h (by omega)⟩
    | succ d ih =>
      intro hd
      obtain ⟨hK, hF, hp, hrun, -⟩ := ih (by omega)
      -- the op at `pos - d` is no label and does not poll
      have nl' : ∀ l, ops[pos - d]? ≠ some (.Label l) := by
        intro l hl
        rcases Nat.eq_zero_or_pos d with rfl | hd0
        · exact nl l hl
        · obtain ⟨op, hop, hs⟩ := st (pos - d) (by omega) (by omega)
          rw [hl] at hop
          cases hop
          exact hs
      have np' : ∀ c, tbl.calleeAt prog F (pos - d) = some c → (tbl.row c).resumes ≠ .poll := by
        intro c hc
        rcases Nat.eq_zero_or_pos d with rfl | hd0
        · exact nopoll c hc
        · obtain ⟨op, hop, hs⟩ := st (pos - d) (by omega) (by omega)
          obtain ⟨op', h1, h2⟩ := callee_op hc
          rw [opAt, hop] at h1
          cases h1
          exact absurd hs h2
      have hK' : d < K := by
        by_contra hc
        have e : K - d = 0 := by omega
        rw [e] at hF hp
        rcases start with h0 | ⟨l, hl⟩
        · omega
        · rw [hF, hp, opAt] at hl
          exact nl' l hl
      have e : K - d = K - (d + 1) + 1 := by omega
      have e2 : pos - d = pos - (d + 1) + 1 := by omega
      have s := step (K - (d + 1)) (by omega)
      rw [e] at hF hp hrun
      rw [e2] at hp nl' np'
      obtain ⟨op, hop, hs⟩ := st (pos - (d + 1)) (by omega) (by omega)
      obtain ⟨h1, h2, ops', h3, h4⟩ := pc_from s (fcs _ (by omega)) hrun hp
        (by rw [hF, opAt]; exact hop) hs (fun l => by rw [hF, opAt]; exact nl' l)
        (fun c hc => np' c (by rw [← hF]; exact hc))
      rw [hF, hops] at h3
      cases h3
      exact ⟨by omega, h1.trans hF, h2, BeamcProofs.CertCheck.SegprodTrace.MachEvStep.running s,
        fun _ => h4⟩
  refine ⟨(back _ le_rfl).1, ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩, fun i h1 h2 =>
    (back (pos - i) (by omega)).2.1⟩
  · have := (back (pos - i) (by omega)).2.2.1
    show (σ (K - (pos - i))).m.pc = i
    omega
  · obtain ⟨hK, -, -, -, hs⟩ := back (pos - i) (by omega)
    have e : K - (pos - (i + 1)) = K - (pos - i) + 1 := by omega
    show MachStep ops (σ (K - (pos - i))).m (σ (K - (pos - (i + 1)))).m
    rw [e]
    exact hs (by omega)

/-- The constants along an execution are the running function's, from a start where they are. -/
theorem envOk_run {σ : Nat → State W} {ev : Nat → Trace} {K : Nat}
    (step : ∀ k, k < K → MachEvStep arch abi prog tbl runtime (σ k) (ev k) (σ (k + 1)))
    (e : EnvOk prog (σ 0)) : ∀ k, k ≤ K → EnvOk prog (σ k)
  | 0, _ => e
  | k + 1, hk => envOk_step (step k (by omega)) (envOk_run step e k (by omega))

/-- **`CallRt MakeFun` does not poll** (`nopoll` at such a call, for the concrete table): its row
resumes at the next op. -/
theorem nopoll_makeFun {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {F pos : Nat} {sp : Std.U32} (h : prog.opAt F pos = some (.CallRt .MakeFun sp)) :
    ∀ c, (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt prog F pos = some c →
      ((abiTable (W := W) arch thunkOf unpack exportOf).row c).resumes ≠ .poll := by
  intro c hc
  unfold AbiTable.calleeAt at hc
  rw [h] at hc
  obtain rfl := Option.some.inj hc
  have e : ((abiTable (W := W) arch thunkOf unpack exportOf).row (.rt .MakeFun)).resumes = .next := rfl
  rw [e]
  intro h
  cases h

/-- **`CallRt BifCmp` does not poll** (`nopoll` at such a call, for the concrete table): its row
resumes at the next op. -/
theorem nopoll_bifCmp {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {F pos : Nat} {sp : Std.U32} (h : prog.opAt F pos = some (.CallRt .BifCmp sp)) :
    ∀ c, (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt prog F pos = some c →
      ((abiTable (W := W) arch thunkOf unpack exportOf).row c).resumes ≠ .poll := by
  intro c hc
  unfold AbiTable.calleeAt at hc
  rw [h] at hc
  obtain rfl := Option.some.inj hc
  have e : ((abiTable (W := W) arch thunkOf unpack exportOf).row (.rt .BifCmp)).resumes = .next := rfl
  rw [e]
  intro h
  cases h

/-- **The boot state is such a start**: op 0, no frame, the entry function's constants. -/
theorem start_of_init {f : Nat} {s : State W} (i : Init arch abi prog f s) :
    AtStart prog s ∧ FramesCall prog s ∧ EnvOk prog s := by
  obtain ⟨hf, hp, hfr, -, -, -, he, -⟩ := i
  refine ⟨.inl hp, fun fr h => ?_, ?_⟩
  · rw [hfr] at h
    cases h
  · show s.m.env = prog.consts s.func
    rw [he, hf]

/-- **MAKEFUN-CALL-RUN (a)**: an execution from the boot state that stands at op `pos` of `F`, with
the ops `j .. pos - 1` straight, came to it along their `LineRun`, and the constants there are `F`'s. -/
theorem lineRun_of_init {σ : Nat → State W} {ev : Nat → Trace} {K : Nat}
    (step : ∀ k, k < K → MachEvStep arch abi prog tbl runtime (σ k) (ev k) (σ (k + 1)))
    {f : Nat} (init : Init arch abi prog f (σ 0)) (run : (σ K).outcome = .running)
    {F j pos : Nat} {ops : List mach.MachOp} (hf : (σ K).func = F) (hops : prog.funcs[F]? = some ops)
    (hpc : (σ K).m.pc = pos) (hj : j ≤ pos) (st : Straight ops j pos)
    (nl : ∀ l, ops[pos]? ≠ some (.Label l))
    (nopoll : ∀ c, tbl.calleeAt prog F pos = some c → (tbl.row c).resumes ≠ .poll) :
    ∃ m : Nat → MState, LineRun ops m j pos ∧ (σ K).m = m pos ∧ (σ K).m.env = prog.consts F := by
  obtain ⟨h1, h2, h3⟩ := start_of_init init
  obtain ⟨-, run', -⟩ := lineRun_into step h1 h2 run hf hops hpc hj st nl nopoll
  refine ⟨_, run', ?_, ?_⟩
  · show (σ K).m = (σ (K - (pos - pos))).m
    rw [Nat.sub_self, Nat.sub_zero]
  · have e : (σ K).m.env = prog.consts (σ K).func := envOk_run step h3 K le_rfl
    rw [e, hf]

end BeamcProofs.RouteB.E2

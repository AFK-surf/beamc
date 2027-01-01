import BeamcProofs.RouteB.Checker.RunFrames

/-!
# The flags are defined where they are read, along a `MachEv` run (K2, CUT-P-GUARD; x86-64)

GUARD-STEP at a `SetCC` / `Jcc`: `MachStep` has no edge when the condition is undefined. The walk
does not give it everywhere (the producer folds a cold stub's `Jcc` without reading its condition), so
it is a static fact of the code, `FlagStatic prog fl`: a table `fl f k c` of the conditions defined
before each op, consistent op by op as the depth table is (`FrameDepth`): an op defines a condition by
setting the flags (`sets`), or hands on the one before it (`keeps`); a jump hands its own on to its
label. A compare whose two paths meet at a label before the `Jcc` is covered.

* `FlagInv prog fl s`: the state's constants are its function's, and a condition the table calls
  defined is defined;
* `FlagInv.step`: every edge keeps it (`FrInv` gives where a return lands: after a call).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.RouteB.Checker.RunFlags

open beamc_core BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.Checker.FrameChain
open BeamcProofs.RouteB.Checker.RunFrames

variable {W : Type}

/-- The conditions a compare of two words defines. -/
def intCond : mach.Cond → Bool
  | .MulOvf | .Unord | .Ord => false
  | _ => true

/-- The conditions the flags of an addition define. -/
def addCond : mach.Cond → Bool
  | .Eq | .Ne | .Ovf | .NoOvf => true
  | _ => false

/-- The conditions a zero test defines. -/
def zeroCond : mach.Cond → Bool
  | .Eq | .Ne => true
  | _ => false

def aluSets : mach.AluOp → mach.Cond → Bool
  | .Add, c => addCond c
  | .Mul, _ => false
  | _, c => intCond c

/-- **Op `op` defines condition `c`** (x86-64: a logic op and a shift by a nonzero count set the
flags). -/
def sets : mach.MachOp → mach.Cond → Bool
  | .CmpRR _ _, c => intCond c
  | .CmpRI _ _, c => intCond c
  | .AluRR op _ _, c => aluSets op c
  | .AluRI op _ _, c => aluSets op c
  | .Shift _ _ amt, c => decide (amt.val % 64 ≠ 0) && zeroCond c
  | .MulOvf _ _, .MulOvf => true
  | _, _ => false

/-- **Op `op` leaves the flags alone** when it goes on at the next op. -/
def keeps : mach.MachOp → Bool
  | .Label _ | .MovRR _ _ | .MovRI _ _ | .Load _ _ _ | .Store _ _ _ | .Lea _ _ _ | .LoadIdx _ _ _ _
  | .Bswap _ _ | .LeaSym _ _ | .PrimDesc _ _ | .SetCC _ _ | .Jcc _ _ => true
  | _ => false

/-- **`fl` is a table of defined conditions of `prog`** (static), every condition read is defined, and
the target's logic ops and shifts set the flags. -/
structure FlagStatic (prog : Prog) (fl : Nat → Nat → mach.Cond → Bool) : Prop where
  entry : ∀ g c, fl g 0 c = false
  /-- Past an op that may fall through (a `Jmp` does not; nor do a return, a tail jump, a `Trap`,
  which leave the function). -/
  next : ∀ g k op c, prog.opAt g k = some op → (∀ l, op ≠ .Jmp l) → fl g (k + 1) c = true →
    sets op c = true ∨ (keeps op = true ∧ fl g k c = true)
  jmp : ∀ (g : Nat) (ops : List mach.MachOp) (k j : Nat) (l : Std.U32) (c : mach.Cond),
    prog.funcs[g]? = some ops → (ops[k]? = some (.Jmp l) ∨ ∃ d, ops[k]? = some (.Jcc d l)) →
    LabelAt ops l j → fl g j c = true → fl g k c = true
  use : ∀ g k c, ((∃ d, prog.opAt g k = some (.SetCC c d)) ∨
    ∃ l, prog.opAt g k = some (.Jcc c l)) → fl g k c = true
  env : ∀ g, (prog.consts g).logicFlags = true ∧ (prog.consts g).shiftFlags = true

/-- **The flags at a state** (except at a `CallRt RecvWait` poll site, where returning/re-polling
clears the flags and no flag-reading op sits at the call site). -/
structure FlagInv (prog : Prog) (fl : Nat → Nat → mach.Cond → Bool) (s : MachEv.State W) : Prop where
  env : s.m.env = prog.consts s.func
  flags : ∀ c, (∀ n, prog.opAt s.func s.m.pc ≠ some (.CallRt .RecvWait n)) →
    fl s.func s.m.pc c = true → (s.m.condition c).isSome

/-- After an op that neither sets nor keeps the flags, none is defined. -/
theorem FlagStatic.after {prog : Prog} {fl : Nat → Nat → mach.Cond → Bool} (fs : FlagStatic prog fl)
    {g k : Nat} {op : mach.MachOp} {c : mach.Cond} (hop : prog.opAt g k = some op)
    (hs : sets op c = false) (hk : keeps op = false) (hj : ∀ l, op ≠ .Jmp l) :
    fl g (k + 1) c = false := by
  cases h : fl g (k + 1) c with
  | false => rfl
  | true =>
    rcases fs.next _ _ _ _ hop hj h with h | ⟨h, -⟩
    · rw [hs] at h; cases h
    · rw [hk] at h; cases h

/-- The condition reads the flag fields only. -/
theorem condition_congr {m m' : MState} (h1 : m'.flags = m.flags) (h2 : m'.mulOverflow = m.mulOverflow)
    (h3 : m'.xflags = m.xflags) (c : mach.Cond) : m'.condition c = m.condition c := by
  cases c <;> simp only [MState.condition, h1, h2, h3]

theorem cond_cmp {m : MState} {c : mach.Cond} {a b : BitVec 64} (h : intCond c = true) :
    ((m.setFlags (some (a, b))).adv.condition c).isSome := by
  cases c <;> simp [intCond] at h <;> rfl

theorem cond_alu {m : MState} {op : mach.AluOp} {d : Nat} {a b : BitVec 64} {c : mach.Cond}
    (env : m.env.logicFlags = true) (h : aluSets op c = true) :
    ((m.alu op d a b).adv.condition c).isSome := by
  have e : (m.set d (aluVal op a b)).env.logicFlags = true := env
  cases op with
  | Add => cases c <;> simp [aluSets, addCond] at h <;> rfl
  | Mul => simp [aluSets] at h
  | Sub => cases c <;> simp [aluSets, intCond] at h <;> rfl
  | And =>
    simp only [MState.alu, env, if_true]
    exact cond_cmp (by cases c <;> simp_all [aluSets, intCond])
  | Or =>
    simp only [MState.alu, env, if_true]
    exact cond_cmp (by cases c <;> simp_all [aluSets, intCond])
  | Xor =>
    simp only [MState.alu, env, if_true]
    exact cond_cmp (by cases c <;> simp_all [aluSets, intCond])

/-- **A local step keeps the table's meaning.** -/
theorem flags_local {prog : Prog} {fl : Nat → Nat → mach.Cond → Bool} (fs : FlagStatic prog fl)
    {g : Nat} {ops : List mach.MachOp} (hf : prog.funcs[g]? = some ops) {m m' : MState}
    (st : MachStep ops m m')
    (logic : m.env.logicFlags = true) (shift : m.env.shiftFlags = true)
    (I : ∀ c, fl g m.pc c = true → (m.condition c).isSome) :
    ∀ c, fl g m'.pc c = true → (m'.condition c).isSome := by
  intro c h
  have back : ∀ {op : mach.MachOp}, ops[m.pc]? = some op → fl g (m.pc + 1) c = true →
      (hj : ∀ l, op ≠ .Jmp l := by simp) →
      sets op c = true ∨ (keeps op = true ∧ fl g m.pc c = true) := fun hop h hj =>
    fs.next g m.pc _ c (by simp [Prog.opAt, hf, hop]) hj h
  have keep : ∀ {op : mach.MachOp}, ops[m.pc]? = some op → sets op c = false →
      m'.pc = m.pc + 1 → m'.flags = m.flags → m'.mulOverflow = m.mulOverflow →
      m'.xflags = m.xflags → (hj : ∀ l, op ≠ .Jmp l := by simp) → (m'.condition c).isSome := by
    intro op hop hs hpc h1 h2 h3 hj
    rw [hpc] at h
    rcases back hop h hj with h | ⟨-, h⟩
    · rw [hs] at h; cases h
    · rw [condition_congr h1 h2 h3]; exact I c h
  have none' : ∀ {op : mach.MachOp}, ops[m.pc]? = some op → sets op c = false →
      keeps op = false → m'.pc = m.pc + 1 → (hj : ∀ l, op ≠ .Jmp l := by simp) →
      (m'.condition c).isSome := by
    intro op hop hs hk hpc hj
    rw [hpc, fs.after (by simp [Prog.opAt, hf, hop]) hs hk hj] at h; cases h
  cases st with
  | label hop => exact keep hop rfl rfl rfl rfl rfl
  | movRR hop => exact keep hop rfl rfl rfl rfl rfl
  | movFF hop => exact keep hop rfl rfl rfl rfl rfl
  | movFG hop => exact keep hop rfl rfl rfl rfl rfl
  | movGF hop => exact keep hop rfl rfl rfl rfl rfl
  | movRI hop => exact keep hop rfl rfl rfl rfl rfl
  | load hop => exact keep hop rfl rfl rfl rfl rfl
  | loadF hop => exact keep hop rfl rfl rfl rfl rfl
  | store hop => exact keep hop rfl rfl rfl rfl rfl
  | storeF hop => exact keep hop rfl rfl rfl rfl rfl
  | lea hop => exact keep hop rfl rfl rfl rfl rfl
  | loadIdx hop => exact keep hop rfl rfl rfl rfl rfl
  | bswap hop => exact keep hop rfl rfl rfl rfl rfl
  | leaSym hop => exact keep hop rfl rfl rfl rfl rfl
  | primDesc hop => exact keep hop rfl rfl rfl rfl rfl
  | setCC hop => exact keep hop rfl rfl rfl rfl rfl
  | jccNot hop => exact keep hop rfl rfl rfl rfl rfl
  | jmp hop hl =>
    have h' := I c (fs.jmp g ops m.pc _ _ c hf (.inl hop) hl h)
    cases c <;> exact h'
  | jccTaken hop _ hl =>
    have h' := I c (fs.jmp g ops m.pc _ _ c hf (.inr ⟨_, hop⟩) hl h)
    cases c <;> exact h'
  | cmpRR hop =>
    rcases back hop h with h | ⟨h, -⟩
    · exact cond_cmp h
    · cases h
  | cmpRI hop =>
    rcases back hop h with h | ⟨h, -⟩
    · exact cond_cmp h
    · cases h
  | aluRR hop =>
    have h' : fl g (m.pc + 1) c = true := by simpa [MState.adv] using h
    rcases back hop h' with h | ⟨h, -⟩
    · exact cond_alu logic h
    · cases h
  | aluRI hop =>
    have h' : fl g (m.pc + 1) c = true := by simpa [MState.adv] using h
    rcases back hop h' with h | ⟨h, -⟩
    · exact cond_alu logic h
    · cases h
  | mulOvf hop =>
    rcases back hop h with h | ⟨h, -⟩
    · cases c <;> simp [sets] at h; rfl
    · cases h
  | @shift op d amt hop =>
    have hpc : (m.shift op d.val d.val amt).pc = m.pc := by
      simp only [MState.shift]; split <;> rfl
    have h' : fl g (m.pc + 1) c = true := by
      have := h; simp only [MState.adv, hpc] at this; exact this
    rcases back hop h' with h | ⟨h, -⟩
    · simp only [sets, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [MState.shift, shift, true_and, if_pos h.1]
      cases c <;> simp [zeroCond] at h <;> rfl
    · cases h
  | rorRI hop => exact none' hop rfl rfl rfl
  | floatNeg hop =>
    exact none' hop rfl rfl (by simp only [MState.adv, MState.floatNeg]; split <;> rfl)
  | divRem hop => exact none' hop rfl rfl (by simp [MState.adv, MState.divRem]; rfl)
  | floatCmp hop => exact none' hop rfl rfl rfl
  | floatBin hop => exact none' hop rfl rfl rfl
  | floatSqrt hop => exact none' hop rfl rfl rfl
  | intToFloat hop => exact none' hop rfl rfl rfl
  | floatToInt hop => exact none' hop rfl rfl rfl

section
variable {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable W} {dep : Nat → Nat → Bool}
  {fl : Nat → Nat → mach.Cond → Bool} {runtime : Runtime W}

/-- A state at op `0`, with its function's constants. -/
theorem FlagInv.zero (fs : FlagStatic prog fl) {s : MachEv.State W}
    (env : s.m.env = prog.consts s.func) (pc : s.m.pc = 0) : FlagInv prog fl s where
  env := env
  flags := fun c _ h => by rw [pc, fs.entry] at h; cases h

/-- A state right after an op that neither sets nor keeps the flags. -/
theorem FlagInv.after (fs : FlagStatic prog fl) {s : MachEv.State W} {k : Nat} {op : mach.MachOp}
    (env : s.m.env = prog.consts s.func) (pc : s.m.pc = k + 1)
    (hop : prog.opAt s.func k = some op) (hs : ∀ c, sets op c = false) (hk : keeps op = false)
    (hj : ∀ l, op ≠ .Jmp l := by simp) : FlagInv prog fl s where
  env := env
  flags := fun c _ h => by rw [pc, fs.after hop (hs c) hk hj] at h; cases h

/-- **Every edge keeps the flags' meaning**, into a running state. -/
theorem FlagInv.step {s s' : MachEv.State W} {tr : Trace} (st : RunStatic prog tbl dep)
    (fs : FlagStatic prog fl) (I : FrInv abi prog tbl dep s) (F : FlagInv prog fl s)
    (h : MachEvStep Arch.x86 abi prog tbl runtime s tr s') (run' : s'.outcome = .running) :
    FlagInv prog fl s' := by
  have back : ∀ {fr : MachFrame} {rest : List MachFrame}, s.frames = fr :: rest →
      ∃ k op, fr.retOp = k + 1 ∧ prog.opAt fr.func k = some op ∧ (∀ c, sets op c = false) ∧
        keeps op = false ∧ ∀ l, op ≠ .Jmp l := by
    intro fr rest hfr
    have ch := I.chain
    rw [hfr] at ch
    obtain ⟨-, -, -, ⟨k, hk, safe⟩, -⟩ := ch
    rcases safe with ⟨f, n, h, -⟩ | ⟨r, n, h, -⟩ | ⟨y, n, h, -⟩
    · exact ⟨k, _, hk, h, fun _ => rfl, rfl, by simp⟩
    · exact ⟨k, _, hk, h, fun _ => rfl, rfl, by simp⟩
    · exact ⟨k, _, hk, h, fun _ => rfl, rfl, by simp⟩
  cases h with
  | localOp _ hops hstep _ =>
    obtain ⟨e1, e2⟩ := fs.env s.func
    exact ⟨hstep.env_eq.trans F.env,
      fun c _ hc =>
        flags_local fs hops hstep (by rw [F.env]; exact e1) (by rw [F.env]; exact e2)
          (fun c' hc' => F.flags c' (by
            intro n hn
            simp only [Prog.opAt, hops] at hn
            cases hstep <;> simp_all) hc') c hc⟩
  | rtCall _ hc _ sat =>
    rename_i c _ _
    unfold RowSat at sat
    obtain ⟨res, -, -, -, env, -⟩ := sat
    cases hr : (tbl.row c).resumes with
    | next =>
      rw [hr] at res
      obtain ⟨pc, fn, -⟩ := res
      have hop : ∃ op, prog.opAt s.func s.m.pc = some op ∧ (∀ c, sets op c = false) ∧
          keeps op = false ∧ ∀ l, op ≠ .Jmp l := by
        unfold AbiTable.calleeAt at hc
        split at hc
        · rename_i hop; exact ⟨_, hop, fun _ => rfl, rfl, by simp⟩
        · rename_i hop; exact ⟨_, hop, fun _ => rfl, rfl, by simp⟩
        · rename_i hop; exact ⟨_, hop, fun _ => rfl, rfl, by simp⟩
        · cases hc
      obtain ⟨op, hop, h1, h2, hj⟩ := hop
      exact .after fs env pc (by rw [fn]; exact hop) h1 h2 hj
    | poll =>
      rw [hr] at res
      obtain ⟨hpos, fn, -, -, -, -⟩ := res
      obtain ⟨rfl, n, hop⟩ := st.pollOnlyRecvWait _ _ _ hc hr
      rcases hpos with pc | pc
      · exact .after fs env pc (by rw [fn]; exact hop) (fun _ => rfl) rfl (by simp)
      · exact ⟨env, fun _ hnr _ => absurd (by rw [fn, pc]; exact hop) (hnr n)⟩
    | restart =>
      rw [hr] at res
      exact .zero fs env res.1
  | callFunc _ _ _ _ _ post => exact .zero fs post.2.2.2.2.1 post.2.2.2.1
  | callInd _ _ _ _ _ post xp =>
    exact .zero fs (xp.2.2.2.2.2.1.trans post.2.2.2.2.1) (xp.2.2.2.1.trans post.2.2.2.1)
  | ret _ _ hfr _ _ post =>
    obtain ⟨k, op, hk, hop, h1, h2, hj⟩ := back hfr
    exact .after fs post.2.2.2.2.1 (post.2.2.2.1.trans hk) hop h1 h2 hj
  | retTop => simp at run'
  | tailFunc _ _ _ _ post => exact .zero fs post.2.2.2.1 post.2.2.1
  | tailInd _ _ _ _ post xp =>
    exact .zero fs (xp.2.2.2.2.2.1.trans post.2.2.2.1) (xp.2.2.2.1.trans post.2.2.1)
  | xret _ _ _ hfr _ _ post =>
    obtain ⟨k, op, hk, hop, h1, h2, hj⟩ := back hfr
    exact .after fs post.2.2.2.2.1 (post.2.2.2.1.trans hk) hop h1 h2 hj
  | xretTop => simp at run'
  | callXret _ hop _ _ _ _ rpost =>
    exact .after fs rpost.2.2.2.2.1 rpost.2.2.2.1 hop (fun _ => rfl) rfl
  | frameNop _ hop _ =>
    rcases hop with hop | hop
    · exact .after fs F.env rfl hop (fun _ => rfl) rfl
    · exact .after fs F.env rfl hop (fun _ => rfl) rfl
  | frameEnter _ hop _ _ post =>
    exact .after fs (post.2.2.2.2.2.2.1.trans F.env) post.2.2.2.2.2.1 hop (fun _ => rfl) rfl
  | frameExit _ hop _ post =>
    exact .after fs (post.2.2.2.2.2.2.1.trans F.env) post.2.2.2.2.2.1 hop (fun _ => rfl) rfl
  | trap => simp at run'
  | jumpTable _ hop hdense =>
    rw [noDense st hop] at hdense; cases hdense

/-- The boot state. -/
theorem FlagInv.init (fs : FlagStatic prog fl) {f : Nat} {s0 : MachEv.State W}
    (init : MachEv.Init Arch.x86 abi prog f s0) : FlagInv prog fl s0 := by
  obtain ⟨fn, pc, -, -, -, -, env, -⟩ := init
  exact .zero fs (by rw [fn]; exact env) pc

/-- **The condition a `SetCC` / `Jcc` reads is defined.** -/
theorem FlagInv.use {s : MachEv.State W} (fs : FlagStatic prog fl) (F : FlagInv prog fl s)
    {c : mach.Cond} (h : (∃ d, prog.opAt s.func s.m.pc = some (.SetCC c d)) ∨
      ∃ l, prog.opAt s.func s.m.pc = some (.Jcc c l)) : (s.m.condition c).isSome :=
  F.flags c (by
    intro n hn
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at hn <;> cases hn) (fs.use _ _ c h)

end

end BeamcProofs.RouteB.Checker.RunFlags

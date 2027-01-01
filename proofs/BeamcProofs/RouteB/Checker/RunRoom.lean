import BeamcProofs.RouteB.Checker.RunGuard

/-!
# What an inline heap check has compared (E2-ROOM, the branch not taken; LV; x86-64)

`segprod.rs` `heap_room` reads the room of a `GcAlloc` stub off the ops before its branch, `Lea t, [heap + n];
Load l, [ctx.heap_limit]; CmpRR t, l; Jcc Ugt stub`. That the machine at the `Jcc` has compared these two words is a
fact of the run, not of the state alone:

* `Check`: the four ops; `CheckInv`: what they have established, op by op, at every check of the state's function;
* `CheckInv.step`: every edge of the machine keeps it (`RunProbe.ProbeInv.path` is the same for the stack check), so
  `checkInv_run`: it holds along a run from an entry;
* `room_below`: the branch not taken, `heap + n ≤ heap_limit`. The machine's `Lea` wraps: `low` says that the heap limit
  is `2 ^ 31` below the top of the address space.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.RouteB.Checker.RunRoom

open beamc_core BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.RouteB.Checker.RunFrames

variable {W : Type}

/-- The heap limit. -/
def hlim (s : MachEv.State W) : BitVec 64 := ctxWord abiReal s .heapLimit

/-- **An inline heap check at ops `p`–`p + 3`** of `g`. -/
structure Check (prog : Prog) (g p : Nat) (t l : Std.U8) (off offL : Std.I32) (lab : Std.U32) : Prop where
  lea : prog.opAt g p = some (.Lea t 13#u8 off)
  load : prog.opAt g (p + 1) = some (.Load l 15#u8 offL)
  cmp : prog.opAt g (p + 2) = some (.CmpRR t l)
  jcc : prog.opAt g (p + 3) = some (.Jcc .Ugt lab)
  limit : offL.val = 8
  regs : t.val ≠ l.val ∧ t.val ≠ 13 ∧ l.val ≠ 13

/-- What the check has established, op by op. -/
structure CheckAt (s : MachEv.State W) (p : Nat) (t l : Std.U8) (off : Std.I32) : Prop where
  one : s.m.pc = p + 1 → s.m.regs t.val = s.m.addr 13 off
  two : s.m.pc = p + 2 → s.m.regs t.val = s.m.addr 13 off ∧ s.m.regs l.val = hlim s
  three : s.m.pc = p + 3 → s.m.flags = some (s.m.addr 13 off, hlim s)

/-- **What every heap check of the state's function has established.** -/
def CheckInv (prog : Prog) (s : MachEv.State W) : Prop :=
  ∀ ⦃p t l off offL lab⦄, Check prog s.func p t l off offL lab → CheckAt s p t l off

section
variable {prog : Prog} {tbl : AbiTable W} {dep : Nat → Nat → Bool} {runtime : Runtime W}

/-- At op `0`, no check has begun. -/
theorem check_zero {s : MachEv.State W} (pc : s.m.pc = 0) : CheckInv prog s := by
  intro p t l off offL lab _
  exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩

/-- The ops whose fall-through a check speaks of. -/
def CheckOp : mach.MachOp → Prop
  | .Lea _ _ _ | .Load _ _ _ | .CmpRR _ _ => True
  | _ => False

/-- Right after an op of no check. -/
theorem check_other {s : MachEv.State W} {k : Nat} {op : mach.MachOp} (pc : s.m.pc = k + 1)
    (hop : prog.opAt s.func k = some op) (hn : ¬ CheckOp op) : CheckInv prog s := by
  intro p t l off offL lab C
  have no : ∀ {j op'}, k = j → prog.opAt s.func j = some op' → CheckOp op' → False := by
    intro j op' e h hc
    subst e
    obtain rfl := Option.some.inj (hop.symm.trans h)
    exact hn hc
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact (no (j := p) (by omega) C.lea trivial).elim
  · exact (no (j := p + 1) (by omega) C.load trivial).elim
  · exact (no (j := p + 2) (by omega) C.cmp trivial).elim

/-- **A local step advances the check.** -/
theorem check_local {s : MachEv.State W} {ops : List mach.MachOp} {m' : MState}
    (hf : prog.funcs[s.func]? = some ops) (ctx : s.m.regs 15 = s.proc.ctxAddr) (J : CheckInv prog s)
    (st : MachStep ops s.m m') : CheckInv prog { s with m := m' } := by
  intro p t l off offL lab C
  have C : Check prog s.func p t l off offL lab := C
  have J := J C
  have at' : ∀ {k : Nat} {op : mach.MachOp}, ops[k]? = some op → prog.opAt s.func k = some op := by
    intro k op h; simp [Prog.opAt, hf, h]
  -- the op at the pc is the check's op at `j` only when `j` is the pc
  have same : ∀ {op op' : mach.MachOp} {j : Nat}, ops[s.m.pc]? = some op → s.m.pc = j →
      prog.opAt s.func j = some op' → op = op' := by
    intro op op' j h e h'
    subst e
    exact Option.some.inj ((at' h).symm.trans h')
  -- a jump lands on a label
  have jump : ∀ {x : Std.U32} {j : Nat}, LabelAt ops x j → m'.pc = j → CheckAt { s with m := m' } p t l off := by
    intro x j hl pc
    have lab : ∀ {k op}, m'.pc = k → prog.opAt s.func k = some op → op = .Label x := by
      intro k op e h
      rw [← e, pc, at' hl] at h
      exact (Option.some.inj h).symm
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := lab h C.load; cases this
    · have := lab h C.cmp; cases this
    · have := lab h C.jcc; cases this
  -- falling through op `op`
  have fall : ∀ {op : mach.MachOp}, ops[s.m.pc]? = some op → m'.pc = s.m.pc + 1 →
      (∀ d b o, op = .Lea d b o → s.m.pc = p → m'.regs t.val = m'.addr 13 off) →
      (∀ d b o, op = .Load d b o → s.m.pc = p + 1 →
        m'.regs t.val = m'.addr 13 off ∧ m'.regs l.val = hlim ({ s with m := m' } : MachEv.State W)) →
      (∀ a b, op = .CmpRR a b → s.m.pc = p + 2 →
        m'.flags = some (m'.addr 13 off, hlim ({ s with m := m' } : MachEv.State W))) →
      CheckAt { s with m := m' } p t l off := by
    intro op hop pc f1 f2 f3
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h' : m'.pc = p + 1 := h
      exact f1 _ _ _ (same hop (j := p) (by omega) C.lea) (by omega)
    · have h' : m'.pc = p + 2 := h
      exact f2 _ _ _ (same hop (j := p + 1) (by omega) C.load) (by omega)
    · have h' : m'.pc = p + 3 := h
      exact f3 _ _ (same hop (j := p + 2) (by omega) C.cmp) (by omega)
  -- the plain ops
  have plain : ∀ {op : mach.MachOp}, ops[s.m.pc]? = some op → m'.pc = s.m.pc + 1 →
      (∀ d b o, op ≠ .Lea d b o) → (∀ d b o, op ≠ .Load d b o) → (∀ a b, op ≠ .CmpRR a b) →
      CheckAt { s with m := m' } p t l off := fun hop pc h1 h2 h3 =>
    fall hop pc (fun d b o e => absurd e (h1 d b o)) (fun d b o e => absurd e (h2 d b o))
      (fun a b e => absurd e (h3 a b))
  obtain ⟨ntl, nt, nl⟩ := C.regs
  have load : ∀ {d b : Std.U8} {o : Std.I32}, ops[s.m.pc]? = some (.Load d b o) →
      m' = (s.m.load64 d.val b.val o).adv → CheckAt { s with m := m' } p t l off := by
    intro d b o hop e
    refine fall hop (by rw [e]; rfl) (by simp) (fun _ _ _ _ hp => ?_) (by simp)
    have h := same hop hp C.load
    injection h with h1 h2 h3
    subst h1 h2 h3
    subst e
    constructor
    · show Function.update s.m.regs d.val (s.m.mem.read64 (s.m.addr (15#u8 : Std.U8).val o)) t.val =
        Function.update s.m.regs d.val (s.m.mem.read64 (s.m.addr (15#u8 : Std.U8).val o)) 13 + off.bv.signExtend 64
      rw [Function.update_of_ne ntl, Function.update_of_ne (Ne.symm nl)]
      exact J.one hp
    · show Function.update s.m.regs d.val (s.m.mem.read64 (s.m.addr (15#u8 : Std.U8).val o)) d.val = _
      rw [Function.update_self]
      show s.m.mem.read64 (s.m.regs 15 + o.bv.signExtend 64) = s.m.mem.read64 (s.proc.ctxAddr + 8#64)
      have e8 : o.bv.signExtend 64 = 8#64 := by
        have hb : o.bv = 8#32 := BitVec.eq_of_toInt_eq (by
          have : o.bv.toInt = 8 := C.limit
          rw [this]; decide)
        rw [hb]; decide
      rw [e8, ctx]
  cases st
  case label hop => exact plain hop rfl (by simp) (by simp) (by simp)
  case lea d b o hop _ _ =>
    have hop' : ops[s.m.pc]? = some (.Lea d b o) := by assumption
    refine fall hop' rfl (fun _ _ _ _ hp => ?_) (by simp) (by simp)
    have h := same hop' hp C.lea
    injection h with h1 h2 h3
    subst h1 h2 h3
    show Function.update s.m.regs d.val (s.m.addr (13#u8 : Std.U8).val o) d.val =
      Function.update s.m.regs d.val (s.m.addr (13#u8 : Std.U8).val o) 13 + o.bv.signExtend 64
    rw [Function.update_self, Function.update_of_ne (Ne.symm nt)]
    rfl
  case load d b o _ _ _ => exact load (by assumption) rfl
  case loadF d b o _ _ _ => exact load (by assumption) rfl
  case cmpRR a b _ _ _ =>
    have hop' : ops[s.m.pc]? = some (.CmpRR a b) := by assumption
    refine fall hop' rfl (by simp) (by simp) (fun _ _ _ hp => ?_)
    have h := same hop' hp C.cmp
    injection h with h1 h2
    subst h1 h2
    obtain ⟨e1, e2⟩ := J.two hp
    show some (s.m.regs a.val, s.m.regs b.val) = some (s.m.addr 13 off, hlim s)
    rw [e1, e2]
  case jccNot d x _ _ => exact plain (op := .Jcc d x) (by assumption) rfl (by simp) (by simp) (by simp)
  case jccTaken x j _ _ _ => exact jump (x := x) (j := j) (by assumption) rfl
  case jmp x j _ _ => exact jump (x := x) (j := j) (by assumption) rfl
  case floatNeg =>
    exact plain (by assumption) (by simp only [MState.adv, MState.floatNeg]; split <;> rfl) (by simp) (by simp)
      (by simp)
  case shift =>
    exact plain (by assumption) (by simp only [MState.adv, MState.shift]; split <;> rfl) (by simp) (by simp) (by simp)
  case aluRR => exact plain (by assumption) (by simp [MState.adv]) (by simp) (by simp) (by simp)
  case aluRI => exact plain (by assumption) (by simp [MState.adv]) (by simp) (by simp) (by simp)
  all_goals exact plain (by assumption) rfl (by simp) (by simp) (by simp)

/-- **Every edge keeps what the heap checks have established** (x86-64), into a running state: a local step advances
them, and every other edge lands at an entry or just after a call or a frame op. -/
theorem CheckInv.step {s s' : MachEv.State W} {tr : Trace} (st : RunStatic prog tbl dep)
    (I : FrInv abiReal prog tbl dep s) (J : CheckInv prog s)
    (h : MachEvStep Arch.x86 abiReal prog tbl runtime s tr s') (run' : s'.outcome = .running) : CheckInv prog s' := by
  -- a return to the caller of `fr`
  have pop : ∀ {t : MachEv.State W} {fr : MachFrame} {rest : List MachFrame}, s.frames = fr :: rest →
      t.func = fr.func → t.m.pc = fr.retOp → CheckInv prog t := by
    intro t fr rest hfr fn pc
    obtain ⟨-, -, k, hk, hc⟩ := I.calls fr (by rw [hfr]; exact List.mem_cons_self ..)
    rcases hc with ⟨f, n, h, -⟩ | ⟨r, n, h⟩
    · exact check_other (pc.trans hk) (by rw [fn]; exact h) (by simp [CheckOp])
    · exact check_other (pc.trans hk) (by rw [fn]; exact h) (by simp [CheckOp])
  cases h with
  | localOp _ hops hstep _ => exact check_local hops I.ctx J hstep
  | rtCall _ hc _ sat =>
    rename_i c _ _
    unfold RowSat at sat
    have res := sat.1
    cases hr : (tbl.row c).resumes with
    | next =>
      rw [hr] at res
      obtain ⟨pc, fn, -⟩ := res
      unfold AbiTable.calleeAt at hc
      split at hc
      · rename_i hop
        exact check_other pc (by rw [fn]; exact hop) (by simp [CheckOp])
      · rename_i hop
        exact check_other pc (by rw [fn]; exact hop) (by simp [CheckOp])
      · rename_i hop
        exact check_other pc (by rw [fn]; exact hop) (by simp [CheckOp])
      · cases hc
    | poll =>
      rw [hr] at res
      obtain ⟨hpos, fn, -, -, -, -⟩ := res
      obtain ⟨rfl, n, hop⟩ := st.pollOnlyRecvWait _ _ _ hc hr
      rcases hpos with pc | pc
      · exact check_other pc (by rw [fn]; exact hop) (by simp [CheckOp])
      · intro p t l off offL lab C
        rw [fn] at C
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · rw [pc] at h; rw [h, C.load] at hop; cases hop
        · rw [pc] at h; rw [h, C.cmp] at hop; cases hop
        · rw [pc] at h; rw [h, C.jcc] at hop; cases hop
    | restart =>
      rw [hr] at res
      exact check_zero res.1
  | callFunc _ _ _ _ _ post => exact check_zero post.2.2.2.1
  | callInd _ _ _ _ _ post xp => exact check_zero (xp.2.2.2.1.trans post.2.2.2.1)
  | ret _ _ hfr _ _ post => exact pop hfr rfl post.2.2.2.1
  | retTop => simp at run'
  | tailFunc _ _ _ _ post => exact check_zero post.2.2.1
  | tailInd _ _ _ _ post xp => exact check_zero (xp.2.2.2.1.trans post.2.2.1)
  | xret _ _ _ hfr _ _ post => exact pop hfr rfl post.2.2.2.1
  | xretTop => simp at run'
  | callXret _ hop _ _ _ _ rpost =>
    exact check_other rpost.2.2.2.1 hop (by simp [CheckOp])
  | frameNop _ hop _ =>
    rcases hop with hop | hop
    · exact check_other rfl hop (by simp [CheckOp])
    · exact check_other rfl hop (by simp [CheckOp])
  | frameEnter _ hop _ _ post =>
    exact check_other post.2.2.2.2.2.1 hop (by simp [CheckOp])
  | frameExit _ hop _ post =>
    exact check_other post.2.2.2.2.2.1 hop (by simp [CheckOp])
  | trap => simp at run'
  | jumpTable _ hop hdense =>
    rw [noDense st hop] at hdense; cases hdense

/-- **Along a run from an entry every heap check has compared what it says.** -/
theorem checkInv_run (st : RunStatic prog tbl dep) {τ : Nat → MachEv.State W} (pc0 : (τ 0).m.pc = 0) :
    ∀ n, (∀ m, m < n → ∃ tr, MachEvStep Arch.x86 abiReal prog tbl runtime (τ m) tr (τ (m + 1))) →
      (∀ m, m < n → FrInv abiReal prog tbl dep (τ m)) → (τ n).outcome = .running → CheckInv prog (τ n)
  | 0, _, _, _ => check_zero pc0
  | n + 1, steps, fr, run => by
    obtain ⟨tr, h⟩ := steps n (Nat.lt_succ_self n)
    have rn : (τ n).outcome = .running := by
      generalize τ (n + 1) = s' at h
      cases h <;> assumption
    exact (checkInv_run st pc0 n (fun m hm => steps m (by omega)) (fun m hm => fr m (by omega)) rn).step st
      (fr n (Nat.lt_succ_self n)) h run

/-- **The branch of a heap check not taken: the room is there.** `low`: the machine's `heap + off` does not wrap. -/
theorem room_below {s : MachEv.State W} (J : CheckInv prog s) {p : Nat} {t l : Std.U8} {off offL : Std.I32}
    {lab : Std.U32} (C : Check prog s.func p t l off offL lab) (pc : s.m.pc = p + 3)
    (sep : (s.m.regs 13).toNat ≤ (hlim s).toNat) (low : (hlim s).toNat + 2 ^ 31 ≤ 2 ^ 64) (pos : 0 < off.val)
    (nt : s.m.condition .Ugt = some false) : ((s.m.regs 13).toNat : Int) + off.val ≤ (hlim s).toNat := by
  rw [MState.condition_of_flags _ _ (by simp) ((J C).three pc)] at nt
  have hc : (hlim s).ult (s.m.addr 13 off) = false := by simpa [cmpCond] using nt
  have ge : (s.m.addr 13 off).toNat ≤ (hlim s).toNat := by simpa [BitVec.ult] using hc
  have ub : off.val < 2 ^ 31 := by scalar_tac
  have e := RunGuard.addr_nonneg (m := s.m) (b := 13#u8) (off := off) (by omega) (by
    show ((s.m.regs 13).toNat : Int) + off.val < 2 ^ 64
    omega)
  have e : ((s.m.addr 13 off).toNat : Int) = (s.m.regs 13).toNat + off.val := e
  omega

end

end BeamcProofs.RouteB.Checker.RunRoom

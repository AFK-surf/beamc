import BeamcProofs.RouteB.Checker.RunFrames
import BeamcProofs.RouteB.E2.ApplyMfaRun

/-!
# Where an indirect call or tail jump goes, along a `MachEv` run (K2, CUT-P-GUARD; x86-64)

The only indirect jumps of a CUT build end a resolver's call: `CallFunc ApplyMfaPacked; CmpRI rax, 0;
Jcc Eq l; CallInd rax`, or the same with `FrameExit; TailJmpInd rax` (`segprod.rs` `resolver_call_at`,
`tail_mfa_at`); the shape is stated for `CallRt ApplyMfa` too, whose row answers the same way. The states inside it
are no walk states (GUARD-MID); they are followed here on the machine:

* `Resolver prog tbl g j`: that shape at op `j`; `IndStatic`: every indirect jump ends one (static);
* `IndInv s`: inside one, `rax` is what the resolver's row left: `beamc_xret`, `0`, or a function's x-entry
  (`XEntry`), the flags after the compare read it, and past the untaken `Jcc` it is not `0` (`Target`);
* `IndInv.step`: every edge keeps it. Nothing is asked of the walk: the row's answer is one of the three whatever the
  resolver is called with (`applyMfa_answer`), an export's address being an x-entry (`ResolverRows.entries`).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.RouteB.Checker.RunInd

open beamc_core BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.Checker.FrameChain
open BeamcProofs.RouteB.Checker.RunFrames

variable {W : Type}

/-- The ops that call a resolver: `CallFunc ApplyMfaPacked` and `CallRt ApplyMfa`. -/
def Resolves (tbl : AbiTable W) (op : mach.MachOp) : Prop :=
  (∃ f n, op = .CallFunc f n ∧ tbl.thunkOf f.val = some .applyMfaPacked) ∨
    (∃ n, op = .CallRt .ApplyMfa n) ∨ ∃ n, op = .CallRt .ApplyFun n

theorem not_resolves_func {tbl : AbiTable W} {f n : Std.U32} (h : tbl.thunkOf f.val ≠ some .applyMfaPacked) :
    ¬ Resolves tbl (.CallFunc f n) := by
  rintro (⟨f', n', e, ht⟩ | ⟨n', e⟩ | ⟨n', e⟩)
  · injection e with e1 _
    subst e1
    exact h ht
  · cases e
  · cases e

theorem not_resolves_rt {tbl : AbiTable W} {sym : mach.RtSym} {n : Std.U32}
    (h1 : sym ≠ .ApplyMfa) (h2 : sym ≠ .ApplyFun) :
    ¬ Resolves tbl (.CallRt sym n) := by
  rintro (⟨f', n', e, -⟩ | ⟨n', e⟩ | ⟨n', e⟩)
  · cases e
  · injection e with e1 _
    exact h1 e1
  · injection e with e1 _
    exact h2 e1

/-- **A resolver's call at op `j`** of `g`. -/
structure Resolver (prog : Prog) (tbl : AbiTable W) (g j : Nat) : Prop where
  call : ∃ op, prog.opAt g j = some op ∧ Resolves tbl op
  cmp : prog.opAt g (j + 1) = some (.CmpRI 0#u8 0#i32)
  jcc : ∃ l, prog.opAt g (j + 2) = some (.Jcc .Eq l)
  last : (∃ n, prog.opAt g (j + 3) = some (.CallInd 0#u8 n)) ∨
    ((∃ fr, prog.opAt g (j + 3) = some (.FrameExit fr)) ∧
      prog.opAt g (j + 4) = some (.TailJmpInd 0#u8))

/-- **Every indirect jump ends a resolver's call** (static). -/
structure IndStatic (prog : Prog) (tbl : AbiTable W) : Prop where
  call : ∀ g k r n, prog.opAt g k = some (.CallInd r n) →
    r = 0#u8 ∧ ∃ j, k = j + 3 ∧ Resolver prog tbl g j
  tail : ∀ g k r, prog.opAt g k = some (.TailJmpInd r) →
    r = 0#u8 ∧ ∃ j, k = j + 4 ∧ (∃ fr, prog.opAt g (j + 3) = some (.FrameExit fr)) ∧
      Resolver prog tbl g j

/-- The resolvers' rows in the runtime table, and that an export's address (`entries`) and every address the program
names a function at (`codes`: the local fun `erlang:apply/2` unwraps to) is a function's x-entry. -/
structure ResolverRows (prog : Prog) (tbl : AbiTable W) (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : Prop where
  packed : (tbl.row (.thunk .applyMfaPacked)).sem = .applyMfa (.packed unpack) exportOf
  terms : (tbl.row (.rt .ApplyMfa)).sem = .applyMfa .terms exportOf
  fun_ : (tbl.row (.rt .ApplyFun)).sem = .applyFun exportOf
  entries : ∀ m f a w, exportOf m f a = some w → XEntry prog w
  codes : ∀ w g, prog.funcAt w = some g → XEntry prog w

/-- **The `ApplyFun` resolver row's answer**, whatever it is called with. -/
theorem applyFun_answer {sig} {row : AbiRow} {s s' : MachEv.State W} {tr : Trace}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (h : RowSat arch abi prog runtime sig row s tr s') (hsem : row.sem = .applyFun exportOf) :
    s'.m.regs arch.retReg = prog.xret ∨ s'.m.regs arch.retReg = 0 ∨
      (∃ m f a, exportOf m f a = some (s'.m.regs arch.retReg)) ∨
      ∃ g, prog.funcAt (s'.m.regs arch.retReg) = some g := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hs, -⟩ := h
  rw [hsem] at hs
  simp only [RowSem.holds] at hs
  obtain ⟨fv, vals, -, -, -, -, hs⟩ := hs
  cases fv with
  | fn fk caps =>
    cases fk with
    | «local» m index arity =>
      dsimp only at hs
      unfold resolveLocal at hs
      by_cases ha : arity = vals.length
      · rw [if_pos ha] at hs
        by_cases hb : abi.xMax < vals.length + caps.length
        · rw [if_pos hb] at hs
          exact .inr (.inl hs.2.2.1)
        · rw [if_neg hb] at hs
          obtain ⟨-, -, g, -, -, hg, -⟩ := hs
          exact .inr (.inr (.inr ⟨g, hg⟩))
      · rw [if_neg ha] at hs
        exact .inr (.inl hs.2.2.1)
    | exported m f arity =>
      dsimp only at hs
      by_cases ha : arity = vals.length
      · rw [if_pos ha] at hs
        exact BeamcProofs.RouteB.E2.resolveUnwrapped_answer hs.2
      · rw [if_neg ha] at hs
        exact .inr (.inl hs.2.2.1)
    | legacy _ => cases hs
  | _ => exact .inr (.inl hs.2.2.1)

/-- The resolver's answer: the builtin's return stub, `0` when it raised, or a function's x-entry. -/
def Answer (prog : Prog) (s : MachEv.State W) : Prop :=
  s.m.regs 0 = prog.xret ∨ s.m.regs 0 = 0 ∨ XEntry prog (s.m.regs 0)

/-- The answer past the untaken `Jcc`: where the indirect jump goes. -/
def Target (prog : Prog) (s : MachEv.State W) : Prop :=
  s.m.regs 0 = prog.xret ∨ XEntry prog (s.m.regs 0)

/-- **Inside a resolver's call.** -/
structure IndAt (prog : Prog) (s : MachEv.State W) (j : Nat) : Prop where
  one : s.m.pc = j + 1 → Answer prog s
  two : s.m.pc = j + 2 → Answer prog s ∧ s.m.flags = some (s.m.regs 0, 0)
  three : s.m.pc = j + 3 → Target prog s
  four : s.m.pc = j + 4 → (∃ fr, prog.opAt s.func (j + 3) = some (.FrameExit fr)) → Target prog s

def IndInv (prog : Prog) (tbl : AbiTable W) (s : MachEv.State W) : Prop :=
  ∀ j, Resolver prog tbl s.func j → IndAt prog s j

section
variable {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable W} {dep : Nat → Nat → Bool}
  {runtime : Runtime W} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)}

theorem IndInv.zero {s : MachEv.State W} (pc : s.m.pc = 0) : IndInv prog tbl s :=
  fun _ _ => ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩

/-- Right after an op that is no op of a resolver's call. -/
theorem IndInv.other {s : MachEv.State W} {k : Nat} {op : mach.MachOp} (pc : s.m.pc = k + 1)
    (hop : prog.opAt s.func k = some op)
    (h1 : ¬ Resolves tbl op)
    (h2 : op ≠ .CmpRI 0#u8 0#i32) (h3 : ∀ l, op ≠ .Jcc .Eq l) (h4 : ∀ fr, op ≠ .FrameExit fr) :
    IndInv prog tbl s := by
  intro j R
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h hx => ?_⟩
  · obtain ⟨op', ho, hr⟩ := R.call
    obtain rfl : k = j := by omega
    obtain rfl : op = op' := Option.some.inj (hop.symm.trans ho)
    exact absurd hr h1
  · obtain rfl : k = j + 1 := by omega
    exact absurd (Option.some.inj (hop.symm.trans R.cmp)) h2
  · obtain ⟨l, hl⟩ := R.jcc
    obtain rfl : k = j + 2 := by omega
    exact absurd (Option.some.inj (hop.symm.trans hl)) (h3 l)
  · obtain ⟨fr, hfr⟩ := hx
    obtain rfl : k = j + 3 := by omega
    exact absurd (Option.some.inj (hop.symm.trans hfr)) (h4 fr)

/-- At a `Label`: no op of a resolver's call. -/
theorem IndInv.label {s : MachEv.State W} {l : Std.U32}
    (hl : prog.opAt s.func s.m.pc = some (.Label l)) : IndInv prog tbl s := by
  intro j R
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h hx => ?_⟩
  · rw [h, R.cmp] at hl; cases hl
  · obtain ⟨l', hl'⟩ := R.jcc
    rw [h, hl'] at hl; cases hl
  · rcases R.last with ⟨n, hn⟩ | ⟨⟨fr, hfr⟩, -⟩
    · rw [h, hn] at hl; cases hl
    · rw [h, hfr] at hl; cases hl
  · obtain ⟨fr, hfr⟩ := hx
    rcases R.last with ⟨n, hn⟩ | ⟨-, ht⟩
    · rw [hn] at hfr; cases hfr
    · rw [h, ht] at hl; cases hl

/-- **A local step keeps the answer inside a resolver's call.** -/
theorem IndInv.local {s : MachEv.State W} {ops : List mach.MachOp} {m' : MState}
    (hf : prog.funcs[s.func]? = some ops) (J : IndInv prog tbl s) (st : MachStep ops s.m m') :
    IndInv prog tbl { s with m := m' } := by
  have at' : ∀ {k : Nat} {op : mach.MachOp}, ops[k]? = some op → prog.opAt s.func k = some op := by
    intro k op h; simp [Prog.opAt, hf, h]
  by_cases hc : ∃ a i, ops[s.m.pc]? = some (.CmpRI a i)
  · obtain ⟨a, i, hop⟩ := hc
    obtain ⟨-, e⟩ : ([] : Trace) = [] ∧
        m' = (s.m.setFlags (some (s.m.regs a.val, i.bv.signExtend 64))).adv := by
      cases st <;> simp_all
    by_cases h0 : (mach.MachOp.CmpRI a i) = .CmpRI 0#u8 0#i32
    · injection h0 with ha hi
      subst ha hi
      have pc' : m'.pc = s.m.pc + 1 := by rw [e]; rfl
      intro j R
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h hx => ?_⟩
      · obtain ⟨op', ho, hr⟩ := R.call
        have h' : m'.pc = j + 1 := h
        obtain rfl : s.m.pc = j := by omega
        obtain rfl := Option.some.inj ((at' hop).symm.trans ho)
        exact absurd hr (by simp [Resolves])
      · have h' : m'.pc = j + 2 := h
        have ans := (J j R).one (by omega)
        subst e
        exact ⟨ans, by simp [MState.adv, MState.setFlags]⟩
      · obtain ⟨l, hl⟩ := R.jcc
        have h' : m'.pc = j + 3 := h
        have e2 : s.m.pc = j + 2 := by omega
        rw [← e2] at hl
        exact absurd ((at' hop).symm.trans hl) (by simp)
      · obtain ⟨fr, hfr⟩ := hx
        have h' : m'.pc = j + 4 := h
        have e2 : s.m.pc = j + 3 := by omega
        rw [← e2] at hfr
        exact absurd ((at' hop).symm.trans hfr) (by simp)
    · refine IndInv.other (s := { s with m := m' }) (k := s.m.pc) (by rw [e]; rfl) (at' hop)
        (by simp [Resolves]) h0 (by simp) (by simp)
  by_cases hj : ∃ l, ops[s.m.pc]? = some (.Jcc .Eq l)
  · obtain ⟨l, hop⟩ := hj
    cases st
    case jccTaken hl => exact IndInv.label (s := { s with m := _ }) (at' hl)
    case jccNot c l' hcond hop' =>
      have hop'' : ops[s.m.pc]? = some (.Jcc c l') := by assumption
      obtain ⟨rfl, rfl⟩ : mach.Cond.Eq = c ∧ l = l' := by
        have := Option.some.inj (hop.symm.trans hop''); injection this; exact ⟨‹_›, ‹_›⟩
      have hcd : s.m.condition .Eq = some false := by assumption
      intro j R
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h hx => ?_⟩
      · obtain ⟨op', ho, hr⟩ := R.call
        have h' : s.m.pc + 1 = j + 1 := h
        obtain rfl : s.m.pc = j := by omega
        obtain rfl := Option.some.inj ((at' hop).symm.trans ho)
        exact absurd hr (by simp [Resolves])
      · have h' : s.m.pc + 1 = j + 2 := h
        have hc := R.cmp
        have e2 : s.m.pc = j + 1 := by omega
        rw [← e2] at hc
        exact absurd ((at' hop).symm.trans hc) (by simp)
      · have h' : s.m.pc + 1 = j + 3 := h
        obtain ⟨ans, fl⟩ := (J j R).two (by omega)
        rw [MState.condition_of_flags _ _ (by simp) fl] at hcd
        have ne : s.m.regs 0 ≠ 0 := by simpa [cmpCond] using hcd
        exact ans.imp_right fun h => h.resolve_left ne
      · obtain ⟨fr, hfr⟩ := hx
        have h' : s.m.pc + 1 = j + 4 := h
        have e2 : s.m.pc = j + 3 := by omega
        rw [← e2] at hfr
        exact absurd ((at' hop).symm.trans hfr) (by simp)
    all_goals exact absurd (hop.symm.trans (by assumption)) (by simp)
  have go : ∀ {op : mach.MachOp}, ops[s.m.pc]? = some op → m'.pc = s.m.pc + 1 →
      ¬ Resolves tbl op → (∀ fr, op ≠ .FrameExit fr) →
      IndInv prog tbl { s with m := m' } := by
    intro op hop pc h1 h4
    exact IndInv.other (s := { s with m := m' }) pc (at' hop) h1
      (fun h => hc ⟨_, _, h ▸ hop⟩) (fun l h => hj ⟨l, h ▸ hop⟩) h4
  cases st
  case jmp hl => exact IndInv.label (s := { s with m := _ }) (at' hl)
  case jccTaken hl => exact IndInv.label (s := { s with m := _ }) (at' hl)
  case floatNeg hop _ _ _ =>
    exact go hop (by simp only [MState.adv, MState.floatNeg]; split <;> rfl) (by simp [Resolves]) (by simp)
  case shift hop _ =>
    exact go hop (by simp only [MState.adv, MState.shift]; split <;> rfl) (by simp [Resolves]) (by simp)
  case aluRR hop _ _ => exact go hop (by simp [MState.adv]) (by simp [Resolves]) (by simp)
  case aluRI hop _ => exact go hop (by simp [MState.adv]) (by simp [Resolves]) (by simp)
  all_goals exact go (by assumption) rfl (by simp [Resolves]) (by simp)

/-- **Every edge keeps the answer inside a resolver's call**, into a running state. -/
theorem IndInv.step {s s' : MachEv.State W} {tr : Trace} (st : RunStatic prog tbl dep)
    (pr : ResolverRows prog tbl unpack exportOf) (I : FrInv abi prog tbl dep s) (J : IndInv prog tbl s)
    (h : MachEvStep Arch.x86 abi prog tbl runtime s tr s') (run' : s'.outcome = .running) :
    IndInv prog tbl s' := by
  have ret : ∀ {fr : MachFrame} {rest : List MachFrame} {t : MachEv.State W},
      s.frames = fr :: rest → t.func = fr.func → t.m.pc = fr.retOp → IndInv prog tbl t := by
    intro fr rest t hfr fn pc
    obtain ⟨-, -, k, hk, hc⟩ := I.calls fr (by rw [hfr]; exact List.mem_cons_self ..)
    rcases hc with ⟨f, n, h, ht⟩ | ⟨r, n, h⟩
    · exact IndInv.other (pc.trans hk) (by rw [fn]; exact h) (not_resolves_func (by rw [ht]; simp)) (by simp)
        (by simp) (by simp)
    · exact IndInv.other (pc.trans hk) (by rw [fn]; exact h) (by simp [Resolves]) (by simp) (by simp) (by simp)
  cases h with
  | localOp _ hops hstep _ => exact J.local hops hstep
  | rtCall _ hc _ sat =>
    rename_i c _ _
    have sat' := sat
    unfold RowSat at sat
    obtain ⟨res, -⟩ := sat
    cases hr : (tbl.row c).resumes with
    | next =>
      rw [hr] at res
      obtain ⟨pc, fn, -⟩ := res
      -- a resolver's call leaves its answer
      have answered : ∀ {op : mach.MachOp},
          ((∃ src : MfaSrc, (tbl.row c).sem = .applyMfa src exportOf) ∨
            (tbl.row c).sem = .applyFun exportOf) →
          prog.opAt s.func s.m.pc = some op → op ≠ .CmpRI 0#u8 0#i32 → (∀ l, op ≠ .Jcc .Eq l) →
          (∀ fr, op ≠ .FrameExit fr) → IndInv prog tbl s' := by
        intro op hsem hop h2 h3 h4 j R
        have ans3 : s'.m.regs 0 = prog.xret ∨ s'.m.regs 0 = 0 ∨
            (∃ m g a, exportOf m g a = some (s'.m.regs 0)) ∨ ∃ g, prog.funcAt (s'.m.regs 0) = some g := by
          rcases hsem with ⟨src, hsem⟩ | hsem
          · exact BeamcProofs.RouteB.E2.applyMfa_answer sat' hsem
          · exact applyFun_answer sat' hsem
        have ans : Answer prog s' := by
          rcases ans3 with h | h | ⟨m, g, a, h⟩ | ⟨g, h⟩
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (pr.entries m g a _ h))
          · exact .inr (.inr (pr.codes _ g h))
        have hj : ∀ {k : Nat} {o : mach.MachOp}, s.m.pc = k → prog.opAt s'.func k = some o → op = o := by
          intro k o e h
          rw [fn, ← e, hop] at h
          exact Option.some.inj h
        refine ⟨fun _ => ans, fun h => ?_, fun h => ?_, fun h hx => ?_⟩
        · exact absurd (hj (k := j + 1) (by omega) R.cmp) h2
        · obtain ⟨l, hl⟩ := R.jcc
          exact absurd (hj (k := j + 2) (by omega) hl) (h3 l)
        · obtain ⟨fr, hfr⟩ := hx
          exact absurd (hj (k := j + 3) (by omega) hfr) (h4 fr)
      unfold AbiTable.calleeAt at hc
      split at hc
      · rename_i sym n hop
        by_cases hs : sym = .ApplyMfa
        · subst hs
          simp only [Option.some.injEq] at hc
          subst hc
          exact answered (.inl ⟨_, pr.terms⟩) hop (by simp) (by simp) (by simp)
        · by_cases hf : sym = .ApplyFun
          · subst hf
            simp only [Option.some.injEq] at hc
            subst hc
            exact answered (.inr pr.fun_) hop (by simp) (by simp) (by simp)
          · exact .other pc (by rw [fn]; exact hop) (not_resolves_rt hs hf) (by simp) (by simp) (by simp)
      · rename_i hop
        exact .other pc (by rw [fn]; exact hop) (by simp [Resolves]) (by simp) (by simp) (by simp)
      · rename_i f n hop
        by_cases ht : tbl.thunkOf f.val = some .applyMfaPacked
        · rw [ht] at hc
          simp only [Option.map_some, Option.some.injEq] at hc
          subst hc
          exact answered (.inl ⟨_, pr.packed⟩) hop (by simp) (by simp) (by simp)
        · exact .other pc (by rw [fn]; exact hop) (not_resolves_func ht) (by simp) (by simp) (by simp)
      · cases hc
    | poll =>
      rw [hr] at res
      obtain ⟨hpos, fn, -, -, -, -⟩ := res
      obtain ⟨rfl, n, hop⟩ := st.pollOnlyRecvWait _ _ _ hc hr
      rcases hpos with pc | pc
      · exact .other pc (by rw [fn]; exact hop)
          (not_resolves_rt (by intro e; cases e) (by intro e; cases e))
          (by simp) (by simp) (by simp)
      · intro j R
        rw [fn] at R
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h hx => ?_⟩
        · rw [pc] at h; rw [h, R.cmp] at hop; cases hop
        · obtain ⟨l', hl'⟩ := R.jcc
          rw [pc] at h; rw [h, hl'] at hop; cases hop
        · rcases R.last with ⟨m, hm⟩ | ⟨⟨fr, hfr⟩, -⟩
          · rw [pc] at h; rw [h, hm] at hop; cases hop
          · rw [pc] at h; rw [h, hfr] at hop; cases hop
        · obtain ⟨fr, hfr⟩ := hx
          rcases R.last with ⟨m, hm⟩ | ⟨-, ht⟩
          · rw [fn, hm] at hfr; cases hfr
          · rw [pc] at h; rw [h, ht] at hop; cases hop
    | restart =>
      rw [hr] at res
      exact .zero res.1
  | callFunc _ _ _ _ _ post => exact .zero post.2.2.2.1
  | callInd _ _ _ _ _ post xp => exact .zero (xp.2.2.2.1.trans post.2.2.2.1)
  | ret _ _ hfr _ _ post => exact ret hfr rfl post.2.2.2.1
  | retTop => simp at run'
  | tailFunc _ _ _ _ post => exact .zero post.2.2.1
  | tailInd _ _ _ _ post xp => exact .zero (xp.2.2.2.1.trans post.2.2.1)
  | xret _ _ _ hfr _ _ post => exact ret hfr rfl post.2.2.2.1
  | xretTop => simp at run'
  | callXret _ hop _ _ _ _ rpost =>
    exact .other rpost.2.2.2.1 hop (by simp [Resolves]) (by simp) (by simp) (by simp)
  | frameNop _ hop h0 =>
    exfalso
    have e := st.frameOp _ _ _ hop
    rcases hop with hop | hop
    · exact st.up _ _ (st.depth.enter _ _ _ hop).2 (by omega)
    · exact st.up _ _ (st.depth.exit _ _ _ hop).1 (by omega)
  | frameEnter _ hop _ _ post =>
    exact .other post.2.2.2.2.2.1 hop (by simp [Resolves]) (by simp) (by simp) (by simp)
  | frameExit _ hop _ post =>
    rename_i frame m' _ _
    obtain ⟨-, -, -, regs, -, pc, -⟩ := post
    have ns : 0 ∉ prog.saved Arch.x86 s.func := fun hm =>
      absurd ((StepReady.savedCsrs_sublist _ _).subset hm) (by decide)
    have r0 : m'.regs 0 = s.m.regs 0 := regs 0 (by decide) ns (by simp [Arch.x86])
    intro j R
    have hj : ∀ {k : Nat} {op : mach.MachOp}, s.m.pc = k → prog.opAt s.func k = some op →
        op = .FrameExit frame := by
      intro k op e h
      rw [← e, hop] at h
      exact (Option.some.inj h).symm
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h hx => ?_⟩
    · obtain ⟨op', ho, hr⟩ := R.call
      have h' : m'.pc = j + 1 := h
      obtain rfl := hj (k := j) (by omega) ho
      exact absurd hr (by simp [Resolves])
    · have h' : m'.pc = j + 2 := h
      have := hj (k := j + 1) (by omega) R.cmp; cases this
    · obtain ⟨l, hl⟩ := R.jcc
      have h' : m'.pc = j + 3 := h
      have := hj (k := j + 2) (by omega) hl; cases this
    · have h' : m'.pc = j + 4 := h
      show m'.regs 0 = _ ∨ XEntry prog (m'.regs 0)
      rw [r0]
      exact (J j R).three (by omega)
  | trap => simp at run'
  | jumpTable _ hop hdense =>
    rw [noDense st hop] at hdense; cases hdense

/-- **At an indirect jump, its register holds `beamc_xret` or a function's x-entry.** -/
theorem IndInv.target {s : MachEv.State W} (is : IndStatic prog tbl) (J : IndInv prog tbl s)
    {r : Std.U8} (h : (∃ n, prog.opAt s.func s.m.pc = some (.CallInd r n)) ∨
      prog.opAt s.func s.m.pc = some (.TailJmpInd r)) :
    s.m.regs r.val = prog.xret ∨ XEntry prog (s.m.regs r.val) := by
  rcases h with ⟨n, h⟩ | h
  · obtain ⟨rfl, j, hj, R⟩ := is.call _ _ _ _ h
    exact (J j R).three hj
  · obtain ⟨rfl, j, hj, hx, R⟩ := is.tail _ _ _ h
    exact (J j R).four hj hx

end

end BeamcProofs.RouteB.Checker.RunInd

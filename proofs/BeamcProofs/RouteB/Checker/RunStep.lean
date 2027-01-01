import BeamcProofs.RouteB.Checker.RunFlags
import BeamcProofs.RouteB.Checker.StepReady
import BeamcProofs.Sim.MachEvXEntry

/-!
# A running state off the runtime calls steps (K2, CUT-P-GUARD, GUARD-STEP; x86-64)

`canStep_of_run`: from the frames (`FrInv`), the flags (`FlagInv`) and the static facts of the code
(`StepStatic`), every op has its edge. Asked of the walk: the room below SP at a call and at a
`FrameEnter`, that a `Store` writes only writable bytes, and that an indirect call or tail jump goes
to `beamc_xret` or to a function's x-entry (`IndTarget`: the resolver's answers, GUARD-MID).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.RouteB.Checker.RunStep

open beamc_core BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.Checker.FrameChain
open BeamcProofs.RouteB.Checker.RunFrames
open BeamcProofs.RouteB.Checker.RunFlags
open BeamcProofs.RouteB.Checker.StepReady
open BeamcProofs.RouteB.Checker.StepClass

variable {W : Type}

/-- The ops the CUT walk refuses (their segment step breaks `SegWF`: `e2_divRem_absurd`,
`e2_floatBin_absurd`, `e2_floatUn_absurd`, `e2_floatNeg_absurd`) and the machine steps only under a
side condition. -/
def Refused : mach.MachOp → Prop
  | .DivRem _ | .FloatBin _ _ _ _ | .FloatSqrt _ _ | .FloatNeg _ _ | .FloatToInt _ _ => True
  | _ => False

/-- **The static facts progress reads** (x86-64), op by op. -/
structure StepStatic (prog : Prog) (tbl : AbiTable W) : Prop where
  /-- Every jump's label is bound. -/
  label : ∀ (g : Nat) (ops : List mach.MachOp) (k : Nat) (l : Std.U32), prog.funcs[g]? = some ops →
    (ops[k]? = some (.Jmp l) ∨ ∃ c, ops[k]? = some (.Jcc c l)) → ∃ j, LabelAt ops l j
  /-- A direct call goes to a function of the program or to a runtime thunk. -/
  call : ∀ g k f n, prog.opAt g k = some (.CallFunc f n) →
    f.val < prog.funcs.length ∨ (tbl.thunkOf f.val).isSome
  /-- A direct tail jump goes to a function of the program. -/
  tail : ∀ g k f, prog.opAt g k = some (.TailJmpFunc f) →
    f.val < prog.funcs.length ∧ tbl.thunkOf f.val = none
  refused : ∀ g k op, prog.opAt g k = some op → ¬ Refused op
  size : ∀ g k d b i sz, prog.opAt g k = some (.LoadIdx d b i sz) → LoadIdxSize sz
  /-- `beamc_xret` is no function entry. -/
  xret : prog.funcAt prog.xret = none
  /-- Control does not run off the end of a function. -/
  inside : ∀ (g : Nat) (ops : List mach.MachOp) (k : Nat) (op : mach.MachOp),
    prog.funcs[g]? = some ops → ops[k]? = some op → BeamcProofs.Top.DepthKeeping op ∨
      (∃ fr, op = .FrameEnter fr) ∨ (∃ fr, op = .FrameExit fr) → k + 1 < ops.length

/-- **An indirect call or tail jump goes to `beamc_xret`** (the builtin's answer) **or to a function's x-entry**. -/
def IndTarget (prog : Prog) (s : MachEv.State W) : Prop :=
  ∀ r, ((∃ n, prog.opAt s.func s.m.pc = some (.CallInd r n)) ∨
    prog.opAt s.func s.m.pc = some (.TailJmpInd r)) → s.m.regs r.val = prog.xret ∨ XEntry prog (s.m.regs r.val)

/-- **A running state's pc is inside its function.** -/
def PcIn (prog : Prog) (s : MachEv.State W) : Prop :=
  ∃ ops op, prog.funcs[s.func]? = some ops ∧ ops[s.m.pc]? = some op

/-- **`CanStep` on a run** (GUARD-STEP). -/
theorem canStep_of_run {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable W}
    {dep : Nat → Nat → Bool} {fl : Nat → Nat → mach.Cond → Bool} {s : MachEv.State W}
    (st : RunStatic prog tbl dep)
    (ss : StepStatic prog tbl) (fs : FlagStatic prog fl) (I : FrInv abi prog tbl dep s)
    (F : FlagInv prog fl s) (inside : PcIn prog s) (ind : IndTarget prog s) (args : 256 ≤ abi.xMax)
    (room : ((∃ f n, prog.opAt s.func s.m.pc = some (.CallFunc f n)) ∨
      (∃ r n, prog.opAt s.func s.m.pc = some (.CallInd r n))) →
      s.stackLo.toNat + 8 ≤ (s.m.regs Arch.x86.spReg).toNat)
    (enter : ∀ fr, prog.opAt s.func s.m.pc = some (.FrameEnter fr) →
      s.stackLo.toNat + fr.val ≤ (s.m.regs Arch.x86.spReg).toNat)
    (w : LocalWritesKeep abi prog s) : CanStep Arch.x86 abi prog tbl s := by
  obtain ⟨ops, op, hf, hop⟩ := inside
  have hat : prog.opAt s.func s.m.pc = some op := by simp [Prog.opAt, hf, hop]
  have down : dep s.func s.m.pc = false →
      (s.m.regs Arch.x86.spReg).toNat = entrySlot prog dep s := fun h => (entrySlot_down h).symm
  by_cases hi : (∃ r n, op = .CallInd r n) ∨ ∃ r, op = .TailJmpInd r
  · intro run _ runtime
    rcases hi with ⟨r, n, rfl⟩ | ⟨r, rfl⟩
    · rcases ind r (.inl ⟨n, hat⟩) with hx | ⟨f, hx, lt, np⟩
      · obtain ⟨m₁, h1⟩ := callPost_exists (prog.retAddr s.func (s.m.pc + 1)) s.m (prog.consts s.func)
        obtain ⟨m', h2⟩ := retPost_exists (m₁.set Arch.x86.retReg (ctxWord abi s (.xReg 0)))
          (prog.consts s.func) (s.m.pc + 1)
        exact ⟨_, _, .callXret run hat hx ss.xret (room (.inr ⟨r, n, hat⟩)) h1 h2⟩
      · obtain ⟨m₁, h1⟩ := callPost_exists (prog.retAddr s.func (s.m.pc + 1)) s.m (prog.consts f)
        exact ⟨_, _, .callInd run hat hx lt (room (.inr ⟨r, n, hat⟩)) h1
          (xentryPost_exists_le Arch.x86 abi _ _ x86_cArgs_nodup _ (Nat.le_trans np args) m₁)⟩
    · rcases ind r (.inr hat) with hx | ⟨f, hx, lt, np⟩
      · rcases ret_ready I.chain (down (st.depth.tailInd _ _ _ hat)) with
          ⟨fr, rest, h1, h2, h3⟩ | ⟨h1, h2⟩
        · obtain ⟨m', hm⟩ := retPost_exists (s.m.set Arch.x86.retReg (ctxWord abi s (.xReg 0)))
            (prog.consts fr.func) fr.retOp
          exact ⟨_, _, .xret run hat hx h1 h2 h3 hm⟩
        · exact ⟨_, _, .xretTop run hat hx h1 h2⟩
      · obtain ⟨m₁, h1⟩ := tailPost_exists Arch.x86 s.m (prog.consts f)
        exact ⟨_, _, .tailInd run hat hx lt h1
          (xentryPost_exists_le Arch.x86 abi _ _ x86_cArgs_nodup _ (Nat.le_trans np args) m₁)⟩
  · by_cases hc : ∃ c, tbl.calleeAt prog s.func s.m.pc = some c
    · obtain ⟨c, hc⟩ := hc
      exact fun _ h => by rw [hc] at h; cases h
    have hc' : tbl.calleeAt prog s.func s.m.pc = none := by
      cases h : tbl.calleeAt prog s.func s.m.pc with
      | none => rfl
      | some c => exact absurd ⟨c, h⟩ hc
    refine canStep_of_edgeReady hf hop ?_ (fun _ => w) st.cs.frames.fits
    have cls := st.cs.classes _ _ _ _ hf hop
    have ref := ss.refused _ _ _ hat
    have ready : OpDyn ops s.m op → BeamcProofs.CertCheck.MachTotal.OpReady ops s.m op :=
      opReady_of_class cls
    cases op with
    | CallFunc f n =>
      have ht : tbl.thunkOf f.val = none := by
        unfold AbiTable.calleeAt at hc'
        rw [hat] at hc'
        simpa using hc'
      refine ⟨ht, ?_, room (.inl ⟨f, n, hat⟩)⟩
      rcases ss.call _ _ _ _ hat with h | h
      · exact h
      · rw [ht] at h; cases h
    | TailJmpFunc f => exact (ss.tail _ _ _ hat).symm
    | Ret => exact ret_ready I.chain (down (st.depth.ret _ _ hat))
    | FrameEnter fr => exact .inr ⟨st.frameOp _ _ _ (.inl hat), enter fr hat⟩
    | FrameExit fr => trivial
    | Trap => trivial
    | CallInd r n => exact absurd (.inl ⟨r, n, rfl⟩) hi
    | TailJmpInd r => exact absurd (.inr ⟨r, rfl⟩) hi
    | CallRt sym n => exact absurd ⟨.rt sym, by simp [AbiTable.calleeAt, hat]⟩ hc
    | GrowStack fr => exact absurd ⟨.grow, by simp [AbiTable.calleeAt, hat]⟩ hc
    | DivRem r => exact absurd trivial ref
    | FloatBin a b c d => exact absurd trivial ref
    | FloatSqrt a b => exact absurd trivial ref
    | FloatNeg a b => exact absurd trivial ref
    | FloatToInt a b => exact absurd trivial ref
    | LoadIdx d b i sz => exact ready (ss.size _ _ _ _ _ _ hat)
    | SetCC c d => exact ready (F.use fs (.inl ⟨d, hat⟩))
    | Jmp l => exact ready (ss.label _ _ _ _ hf (.inl hop))
    | Jcc c l => exact ready ⟨F.use fs (.inr ⟨l, hat⟩), ss.label _ _ _ _ hf (.inr ⟨c, hop⟩)⟩
    | _ => exact ready trivial

/-! ## The pc stays inside the code -/

section
variable {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable W} {dep : Nat → Nat → Bool}
  {runtime : Runtime W}

theorem pcIn_of_lt {s : MachEv.State W} {ops : List mach.MachOp} (hf : prog.funcs[s.func]? = some ops)
    (h : s.m.pc < ops.length) : PcIn prog s :=
  ⟨ops, ops[s.m.pc], hf, List.getElem?_eq_getElem h⟩

/-- The op after one that falls through is inside the code. -/
theorem pcIn_after {s : MachEv.State W} {k : Nat} {op : mach.MachOp} (ss : StepStatic prog tbl)
    (hop : prog.opAt s.func k = some op) (pc : s.m.pc = k + 1)
    (hk : BeamcProofs.Top.DepthKeeping op ∨ (∃ fr, op = .FrameEnter fr) ∨ ∃ fr, op = .FrameExit fr) :
    PcIn prog s := by
  cases hf : prog.funcs[s.func]? with
  | none => simp [Prog.opAt, hf] at hop
  | some ops =>
    have hop' : ops[k]? = some op := by simpa [Prog.opAt, hf] using hop
    exact pcIn_of_lt hf (by rw [pc]; exact ss.inside _ _ _ _ hf hop' hk)

/-- **Every edge into a running state lands inside the code**, given that no function is empty. -/
theorem pcIn_step {s s' : MachEv.State W} {tr : Trace} (st : RunStatic prog tbl dep)
    (ss : StepStatic prog tbl) (ne : ∀ (g : Nat) (ops : List mach.MachOp), prog.funcs[g]? = some ops → 0 < ops.length)
    (I : FrInv abi prog tbl dep s)
    (h : MachEvStep Arch.x86 abi prog tbl runtime s tr s') (run' : s'.outcome = .running) :
    PcIn prog s' := by
  have zero : ∀ {t : MachEv.State W}, t.func < prog.funcs.length → t.m.pc = 0 → PcIn prog t := by
    intro t hf pc
    have hf' := List.getElem?_eq_getElem hf
    exact pcIn_of_lt hf' (by rw [pc]; exact ne _ _ hf')
  have call : ∀ {fr : MachFrame} {rest : List MachFrame}, s.frames = fr :: rest →
      ∃ k op, fr.retOp = k + 1 ∧ prog.opAt fr.func k = some op ∧
        BeamcProofs.Top.DepthKeeping op := by
    intro fr rest hfr
    have ch := I.chain
    rw [hfr] at ch
    obtain ⟨-, -, -, ⟨k, hk, safe⟩, -⟩ := ch
    rcases safe with ⟨f, n, h, -⟩ | ⟨r, n, h, -⟩ | ⟨y, n, h, -⟩ <;>
      exact ⟨k, _, hk, h, by unfold BeamcProofs.Top.DepthKeeping; simp⟩
  cases h with
  | localOp _ hops hstep _ =>
    rename_i ops m' _ _
    have lab : ∀ {l k}, LabelAt ops l k → k < ops.length := fun h =>
      (List.getElem?_eq_some_iff.mp h).1
    by_cases hj : ∃ l k, LabelAt ops l k ∧ m'.pc = k
    · obtain ⟨l, k, hl, e⟩ := hj
      exact pcIn_of_lt (s := { s with m := m' }) hops (by show m'.pc < _; rw [e]; exact lab hl)
    · have hop : ∃ op, ops[s.m.pc]? = some op ∧ m'.pc = s.m.pc + 1 ∧
          BeamcProofs.Top.DepthKeeping op := by
        cases hstep
        case jmp hop hl _ => exact absurd ⟨_, _, hl, rfl⟩ hj
        case jccTaken hop _ hl _ => exact absurd ⟨_, _, hl, rfl⟩ hj
        all_goals
          refine ⟨_, ‹_›, ?_, by unfold BeamcProofs.Top.DepthKeeping; simp⟩
          first
            | rfl
            | (simp [MState.adv]; done)
            | (simp only [MState.adv, MState.floatNeg]; split <;> rfl)
            | (simp only [MState.adv, MState.shift]; split <;> rfl)
      obtain ⟨op, hop, pc, hk⟩ := hop
      exact pcIn_after (s := { s with m := m' }) ss
        (by show prog.opAt s.func s.m.pc = _; simp [Prog.opAt, hops, hop]) pc (.inl hk)
  | rtCall _ hc _ sat =>
    rename_i c _ _
    unfold RowSat at sat
    obtain ⟨res, -⟩ := sat
    cases hr : (tbl.row c).resumes with
    | next =>
      rw [hr] at res
      obtain ⟨pc, fn, -⟩ := res
      have hop : ∃ op, prog.opAt s.func s.m.pc = some op ∧ BeamcProofs.Top.DepthKeeping op := by
        unfold AbiTable.calleeAt at hc
        split at hc
        · rename_i hop; exact ⟨_, hop, by unfold BeamcProofs.Top.DepthKeeping; simp⟩
        · rename_i hop; exact ⟨_, hop, by unfold BeamcProofs.Top.DepthKeeping; simp⟩
        · rename_i hop; exact ⟨_, hop, by unfold BeamcProofs.Top.DepthKeeping; simp⟩
        · cases hc
      obtain ⟨op, hop, hk⟩ := hop
      exact pcIn_after ss (by rw [fn]; exact hop) pc (.inl hk)
    | poll =>
      rw [hr] at res
      obtain ⟨hpos, fn, -, -, -, -⟩ := res
      obtain ⟨rfl, n, hop⟩ := st.pollOnlyRecvWait _ _ _ hc hr
      rcases hpos with pc | pc
      · exact pcIn_after ss (by rw [fn]; exact hop) pc
          (.inl (by unfold BeamcProofs.Top.DepthKeeping; simp))
      · cases hf : prog.funcs[s.func]? with
        | none => simp [Prog.opAt, hf] at hop
        | some ops =>
          exact ⟨ops, .CallRt .RecvWait n, by rw [fn]; exact hf,
            by rw [pc]; simpa [Prog.opAt, hf] using hop⟩
    | restart =>
      rw [hr] at res
      exact zero res.2.2.2.1 res.1
  | callFunc _ _ _ hf _ post => exact zero hf post.2.2.2.1
  | callInd _ _ _ hf _ post xp => exact zero hf (xp.2.2.2.1.trans post.2.2.2.1)
  | ret _ _ hfr _ _ post =>
    obtain ⟨k, op, hk, hop, hd⟩ := call hfr
    exact pcIn_after ss hop (post.2.2.2.1.trans hk) (.inl hd)
  | retTop => simp at run'
  | tailFunc _ _ _ hf post => exact zero hf post.2.2.1
  | tailInd _ _ _ hf post xp => exact zero hf (xp.2.2.2.1.trans post.2.2.1)
  | xret _ _ _ hfr _ _ post =>
    obtain ⟨k, op, hk, hop, hd⟩ := call hfr
    exact pcIn_after ss hop (post.2.2.2.1.trans hk) (.inl hd)
  | xretTop => simp at run'
  | callXret _ hop _ _ _ _ rpost =>
    exact pcIn_after ss hop rpost.2.2.2.1 (.inl (by unfold BeamcProofs.Top.DepthKeeping; simp))
  | frameNop _ hop _ =>
    rcases hop with hop | hop
    · exact pcIn_after ss hop rfl (.inr (.inl ⟨_, rfl⟩))
    · exact pcIn_after ss hop rfl (.inr (.inr ⟨_, rfl⟩))
  | frameEnter _ hop _ _ post => exact pcIn_after ss hop post.2.2.2.2.2.1 (.inr (.inl ⟨_, rfl⟩))
  | frameExit _ hop _ post => exact pcIn_after ss hop post.2.2.2.2.2.1 (.inr (.inr ⟨_, rfl⟩))
  | trap => simp at run'
  | jumpTable _ hop hdense =>
    rw [noDense st hop] at hdense; cases hdense

end

end BeamcProofs.RouteB.Checker.RunStep

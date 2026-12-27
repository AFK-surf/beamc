import BeamcProofs.RouteB.Checker.CutUnwindEntry
import BeamcProofs.RouteB.Checker.ResolverTgt
import BeamcProofs.Sim.FullReprFacts

/-!
# Every frame has its check where an exception is raised (CALL-PROP-CHECK, P4)

A call of a compiled function may have no exception check after it only where the callee raises nothing. The functions
that raise nothing are a set `NT` closed on the machine code (`NtSet`): their ops make no runtime call that may raise,
no indirect call or jump, and call and tail call only functions of the set. The producer takes a call without a check
only to a function of `NT` (`site` below).

So a frame without a check, or of a function in `NT`, has only functions of `NT` above it (`StackOk`, kept by every
step: `stackOk_run`), and where the machine is at a runtime call that may raise, every frame has its check
(`checked_of_raise`).

`Ck g a`: op `a` of function `g` starts a check. A `CallInd` enters no function: it is a packed resolver's, which
answered `beamc_xret` (`callInd_none`). Named premises, of the producer: `NtSet`, `site`, and `ind`, every `CallInd` is
a resolver's.

**A direct builtin call whose result is returned as it is** (`[Label;] [FrameExit;] Ret` after it) needs no check: its
code is a `PropCode` (`propCode_tail`), and it returns the non-value exactly where the builtin raised
(`bif_nonValue_iff`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.CallChecks

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf ResolverOk)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns (edgeW)
open BeamcProofs.RouteB.Checker.MacroBounds (Resolved AtPacked)
open BeamcProofs.RouteB.Checker.MacroPred (edge_running resolver_back)
open BeamcProofs.RouteB.Checker.MacroWindow (ProducerOf resolver_ops)
open BeamcProofs.RouteB.Checker.ResolverTgt (over_check)
open BeamcProofs.RouteB.Checker.CutUnwind (PopsOnce PropOp PropCode)
open BeamcProofs.RouteB.Checker.CutUnwindEntry (BlockOp)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {NT : Nat → Prop} {Ck : Nat → Nat → Prop}

/-- **A runtime call that raises nothing.** -/
def Quiet : MachEv.Callee → Prop
  | .rt .Yield | .rt .GcAlloc | .rt .GrowStack | .rt .BifCmp | .rt .MakeFun | .grow => True
  | _ => False

/-- **An op of a function that raises nothing**, `NT` such functions. -/
def NtOp (P : WProg World) (NT : Nat → Prop) : beamc_core.mach.MachOp → Prop
  | .CallFunc f _ => P.tbl.thunkOf f.val = none ∧ NT f.val
  | .TailJmpFunc f => P.tbl.thunkOf f.val = none ∧ NT f.val
  | .CallInd _ _ => False
  | .TailJmpInd _ => False
  | .CallRt sym _ => Quiet (.rt sym)
  | _ => True

/-- **`NT` is closed on the machine code.** -/
def NtSet (P : WProg World) (NT : Nat → Prop) : Prop :=
  ∀ g, NT g → ∀ pc op, P.prog.opAt g pc = some op → NtOp P NT op

/-- **The frames, `g` the function above them**: one without a check, or of a function of `NT`, has a function of `NT`
above it. -/
def StackOk (NT : Nat → Prop) (Ck : Nat → Nat → Prop) : List MachFrame → Nat → Prop
  | [], _ => True
  | fr :: rest, g => ((¬ Ck fr.func fr.retOp ∨ NT fr.func) → NT g) ∧ StackOk NT Ck rest fr.func

theorem StackOk.to {fs : List MachFrame} {g g' : Nat} (h : StackOk NT Ck fs g) (hg : NT g → NT g') :
    StackOk NT Ck fs g' := by
  cases fs with
  | nil => trivial
  | cons fr rest => exact ⟨fun c => hg (h.1 c), h.2⟩

/-- **Under a function that is not in `NT` every frame has its check.** -/
theorem StackOk.checked : ∀ {fs : List MachFrame} {g : Nat}, StackOk NT Ck fs g → ¬ NT g →
    ∀ fr ∈ fs, Ck fr.func fr.retOp
  | [], _, _, _ => fun _ h => by cases h
  | fr :: rest, _, h, hg => by
    have hc : Ck fr.func fr.retOp := Classical.byContradiction fun c => hg (h.1 (.inl c))
    have hn : ¬ NT fr.func := fun n => hg (h.1 (.inr n))
    intro fr' hfr
    rcases List.mem_cons.mp hfr with rfl | hfr
    · exact hc
    · exact StackOk.checked h.2 hn fr' hfr

/-- **A step keeps it.** -/
theorem stackOk_step (nt : NtSet P NT) {s s' : MachEv.State World} {tr : Trace}
    (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    (site : ∀ f n, P.prog.opAt s.func s.m.pc = some (.CallFunc f n) → P.tbl.thunkOf f.val = none →
      Ck s.func (s.m.pc + 1) ∨ NT f.val)
    (ind : ∀ r n, P.prog.opAt s.func s.m.pc = some (.CallInd r n) → P.prog.funcAt (s.m.regs r.val) = none)
    (H : StackOk NT Ck s.frames s.func) : StackOk NT Ck s'.frames s'.func := by
  cases h with
  | callFunc _ hop ht =>
    refine ⟨fun c => ?_, H⟩
    rcases c with c | c
    · exact (site _ _ hop ht).resolve_left c
    · exact (nt _ c _ _ hop).2
  | callInd _ hop hf =>
    rw [ind _ _ hop] at hf
    cases hf
  | tailFunc _ hop => exact H.to fun n => (nt _ n _ _ hop).2
  | tailInd _ hop => exact H.to fun n => (nt _ n _ _ hop).elim
  | ret _ _ hfr =>
    rw [hfr] at H
    exact H.2
  | xret _ _ _ hfr =>
    rw [hfr] at H
    exact H.2
  | rtCall _ _ _ hrow =>
    unfold MachEv.RowSat at hrow
    obtain ⟨hres, -⟩ := hrow
    split at hres
    · obtain ⟨-, hf, hfr, -⟩ := hres
      rw [hf, hfr]
      exact H
    · obtain ⟨-, hf, hfr, -⟩ := hres
      rw [hf, hfr]
      exact H
    · obtain ⟨-, hfr, -⟩ := hres
      rw [hfr]
      trivial
  | _ => exact H

/-- **Along a run from an empty stack.** -/
theorem stackOk_run (nt : NtSet P NT) {s0 : MachEv.State World} {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = [])
    (site : ∀ k, InLen τ.len (k + 1) → ∀ f sf, P.prog.opAt (τ.st k).func (τ.st k).m.pc = some (.CallFunc f sf) →
      P.tbl.thunkOf f.val = none → Ck (τ.st k).func ((τ.st k).m.pc + 1) ∨ NT f.val)
    (ind : ∀ k, InLen τ.len (k + 1) → ∀ r sf, P.prog.opAt (τ.st k).func (τ.st k).m.pc = some (.CallInd r sf) →
      P.prog.funcAt ((τ.st k).m.regs r.val) = none) :
    ∀ k, InLen τ.len k → StackOk NT Ck (τ.st k).frames (τ.st k).func
  | 0, _ => by
    rw [τ.start, h0]
    trivial
  | k + 1, hin =>
    stackOk_step nt (τ.step k hin) (site k hin) (ind k hin)
      (stackOk_run nt h0 site ind k (hin.le (Nat.le_succ k)))

/-- **Op `pc` of `g` is the `CallInd` of a packed resolver's call**: the resolver is three ops before it. -/
def OfResolver (P : WProg World) (g pc : Nat) : Prop :=
  ∃ (q : Usize) (f n : U32), pc = q.val + 3 ∧ mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f ∧
    P.prog.opAt g q.val = some (.CallFunc f n) ∧
    mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf q = ok true

/-- **A resolver's `CallInd` enters no function**: the resolver answered `beamc_xret`, still in the return register. -/
theorem callInd_none (hP : ProducerOf P) {s0 : MachEv.State World} {τ : Traj (edgeW P mabi) s0}
    (h0 : s0.frames = []) (hz : s0.m.pc = 0) {n : Nat} (RO : ResolverOk P τ.st n) {k : Nat} (hk : k < n)
    (hin : InLen τ.len (k + 1)) (T : TableOf P (τ.st k).func) {r : U8} {sf : U32}
    (hop : P.prog.opAt (τ.st k).func (τ.st k).m.pc = some (.CallInd r sf))
    (hr : OfResolver P (τ.st k).func (τ.st k).m.pc) : P.prog.funcAt ((τ.st k).m.regs r.val) = none := by
  obtain ⟨g, hf⟩ : ∃ g, (τ.st k).func = g := ⟨_, rfl⟩
  rw [hf] at T hop hr
  obtain ⟨q, f, m, hp, hth, hcall, hres⟩ := hr
  have at_ : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, T.code]
  obtain ⟨l, n1, o1, o2, o3⟩ := resolver_ops hres
  rw [← at_] at o1 o2 o3
  rw [hp, o3] at hop
  cases hop
  have hcal : P.tbl.calleeAt P.prog g q.val = some (.thunk .applyMfaPacked) := by
    simp [MachEv.AbiTable.calleeAt, hcall, RO.thunk f hth]
  -- the run was at the resolver, which returned
  obtain ⟨i, rfl, f0, p0, ne⟩ := resolver_back h0 hz (hin.le (Nat.le_succ k)) (edge_running (τ.step k hin)) hf hp
    (by simp [MachEv.AbiTable.calleeAt, o3]) (fun _ h => by rw [o3] at h; cases h) o1 o2 hcal
  have ne' : (τ.st (i + 1)).m.regs P.arch.retReg ≠ 0 := by
    rw [hP.cret] at ne
    simpa using ne
  have rs : Resolved P τ.st i :=
    ⟨⟨⟨_, by rw [f0, p0]; exact hcal, .inl rfl⟩, q, p0, .inl (by rw [f0]; exact hres)⟩, ne'⟩
  -- its row's step, the compare and the untaken `Jcc`
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' (by rw [f0, p0]; exact hcal) (τ.step i (hin.le (by omega)))
  unfold MachEv.RowSat at hrow
  obtain ⟨hresu, -⟩ := hrow
  rw [hP.next _ (.inl rfl)] at hresu
  obtain ⟨p1, f1, -⟩ := hresu
  rw [p0] at p1
  rw [f0] at f1
  obtain ⟨-, h3⟩ := over_check hP T f1 p1 o1 o2 ne'
  obtain ⟨-, -, e3, -⟩ := h3 (hin.le (Nat.le_succ _))
  rw [e3, hP.cret, RO.xret i (by omega) rs (by unfold AtPacked; rw [f0, p0]; exact hcal)]
  exact RO.noEntry

/-- **`stackOk_run` from the producer's facts**: `site`, a call without a check is to a function of `NT`; `ind`, every
`CallInd` is a resolver's. -/
theorem stackOk_of (nt : NtSet P NT) (hP : ProducerOf P) {s0 : MachEv.State World} {τ : Traj (edgeW P mabi) s0}
    (h0 : s0.frames = []) (hz : s0.m.pc = 0) (RO : ∀ n, InLen τ.len n → ResolverOk P τ.st n)
    (T : ∀ k, InLen τ.len (k + 1) → TableOf P (τ.st k).func)
    (site : ∀ g pc f sf, P.prog.opAt g pc = some (.CallFunc f sf) → P.tbl.thunkOf f.val = none →
      Ck g (pc + 1) ∨ NT f.val)
    (ind : ∀ g pc r sf, P.prog.opAt g pc = some (.CallInd r sf) → OfResolver P g pc) :
    ∀ k, InLen τ.len k → StackOk NT Ck (τ.st k).frames (τ.st k).func :=
  stackOk_run nt h0 (fun _ _ f sf h ht => site _ _ f sf h ht) fun k hin r sf h =>
    callInd_none hP h0 hz (RO _ hin) (Nat.lt_succ_self k) hin (T k hin) h (ind _ _ r sf h)

/-- **A function at a runtime call that may raise is not in `NT`.** -/
theorem not_nt_of_raise (nt : NtSet P NT) {g pc : Nat} {c : MachEv.Callee}
    (hc : P.tbl.calleeAt P.prog g pc = some c) (nq : ¬ Quiet c) : ¬ NT g := by
  intro n
  unfold MachEv.AbiTable.calleeAt at hc
  split at hc
  · rename_i sym sf hop
    cases hc
    exact nq (nt _ n _ _ hop)
  · cases hc
    exact nq trivial
  · rename_i f sf hop
    rw [(nt _ n _ _ hop).1] at hc
    cases hc
  · cases hc

/-- **Where the machine is at a runtime call that may raise, every frame has its check.** -/
theorem checked_of_raise (nt : NtSet P NT) {s : MachEv.State World} (H : StackOk NT Ck s.frames s.func)
    {c : MachEv.Callee} (hc : P.tbl.calleeAt P.prog s.func s.m.pc = some c) (nq : ¬ Quiet c) :
    ∀ fr ∈ s.frames, Ck fr.func fr.retOp :=
  H.checked (not_nt_of_raise nt hc nq)

/-! ## A direct builtin call whose result is returned as it is -/

/-- The code from `a` to its `Ret` at `i2`. -/
def tailPcs (a i2 : Nat) : List Nat := (List.range (i2 + 1 - a)).map (a + ·)

theorem tailPcs_length (a i2 : Nat) : (tailPcs a i2).length = i2 + 1 - a := by simp [tailPcs]

theorem tailPcs_get {a i2 k : Nat} (hk : k < (tailPcs a i2).length) : (tailPcs a i2)[k] = a + k := by
  simp [tailPcs]

/-- **The code after such a call is a `PropCode`**: from `a`, labels and the function's `FrameExit` up to a `Ret` at
`i2`. Its first op is no check. -/
theorem propCode_tail {arch : MachEv.Arch} {prog : MachEv.Prog} {g : Nat} {ops : List beamc_core.mach.MachOp}
    {a i2 : Nat} (hle : a ≤ i2) (hblk : ∀ j, a ≤ j → j < i2 → ∃ op, ops[j]? = some op ∧ BlockOp arch prog g op)
    (hret : ops[i2]? = some .Ret) (once : PopsOnce ops a i2) :
    PropCode arch prog g ops (tailPcs a i2) ∧ (tailPcs a i2)[0]? = some a ∧
      (∀ c l, ops[a]? ≠ some (.Jcc c l)) ∧ ∀ r imm, ops[a]? ≠ some (.CmpRI r imm) := by
  have hlen := tailPcs_length a i2
  have cls : ∀ k, k < (tailPcs a i2).length → ∀ op, ops[a + k]? = some op → BlockOp arch prog g op ∨ op = .Ret := by
    intro k hk op h
    rcases Nat.lt_or_ge (a + k) i2 with h' | h'
    · obtain ⟨op', hop, hb⟩ := hblk (a + k) (by omega) h'
      rw [hop] at h
      cases h
      exact .inl hb
    · rw [show a + k = i2 by omega, hret] at h
      cases h
      exact .inr rfl
  have nj : ∀ k, k < (tailPcs a i2).length → ∀ c l, ops[a + k]? ≠ some (.Jcc c l) := by
    intro k hk c l h
    rcases cls k hk _ h with (⟨x, hx⟩ | ⟨d, i, hx, -⟩ | ⟨fr, hx, -⟩) | hx <;> cases hx
  have nc : ∀ k, k < (tailPcs a i2).length → ∀ r imm, ops[a + k]? ≠ some (.CmpRI r imm) := by
    intro k hk r imm h
    rcases cls k hk _ h with (⟨x, hx⟩ | ⟨d, i, hx, -⟩ | ⟨fr, hx, -⟩) | hx <;> cases hx
  have h0 : 0 < (tailPcs a i2).length := by omega
  refine ⟨⟨h0, fun k hk => ?_, ⟨i2, ?_, hret⟩, fun k hk l h => ?_, fun k hk r imm h => ?_,
    fun k m hk hm hkm f f' h h' => ?_⟩, ?_, nj 0 h0, nc 0 h0⟩
  · rw [tailPcs_get (Nat.lt_of_succ_lt hk), tailPcs_get hk, ← Nat.add_assoc]
    obtain ⟨op, hop, hb⟩ := hblk (a + k) (by omega) (by omega)
    rcases hb with ⟨x, rfl⟩ | ⟨d, i, rfl, hd, hi⟩ | ⟨fr, rfl, hf, hnz⟩
    · exact .label hop
    · exact .movNV hop hd hi
    · exact .frameExit hop hf hnz
  · have hl : (tailPcs a i2).length - 1 < (tailPcs a i2).length := by omega
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl, tailPcs_get hl]
    congr 1
    omega
  · rw [tailPcs_get hk] at h
    exact (nj _ hk _ _ h).elim
  · rw [tailPcs_get hk] at h
    exact nc _ hk _ _ h
  · rw [tailPcs_get hk] at h
    rw [tailPcs_get hm] at h'
    have h2 : a + m ≠ i2 := fun e => by rw [e, hret] at h'; cases h'
    exact once _ _ (Nat.le_add_right _ _) (by omega) (by omega) f f' h h'
  · rw [List.getElem?_eq_getElem h0, tailPcs_get h0]
    rfl

/-- **A direct builtin call returns the non-value exactly where the builtin raised**: a value's word is never it. -/
theorem bif_nonValue_iff {row : MachEv.AbiRow} {s s' : MachEv.State World} {tr : Trace} (hsem : row.sem = .bifDirect)
    (h : MachEv.RowSat P.arch mabi P.prog P.runtime P.tbl.signals row s tr s') :
    ∃ modAtom funAtom arity vals outcome w₁,
      P.prog.bifOfKey (P.arch.arg s.m 1).toNat = some (modAtom, funAtom, arity) ∧
      MachEv.ArgsRepr (MachEv.heapView P.arch P.prog s)
        ((List.range arity).map (fun i => P.arch.arg s.m (2 + i))) vals ∧
      P.runtime.bifStep s.proc.world (P.prog.modAtom s.func) modAtom funAtom vals = (outcome, w₁, tr) ∧
      (s'.m.regs P.arch.retReg = MachEv.theNonValue ↔ ∃ e, outcome = .raised e) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hS, -⟩ := h
  rw [hsem] at hS
  unfold MachEv.RowSem.holds at hS
  obtain ⟨modAtom, funAtom, arity, vals, outcome, hkey, -, -, hargs, hstep, hout⟩ := hS
  refine ⟨modAtom, funAtom, arity, vals, outcome, w₁, hkey, hargs, hstep, ?_⟩
  cases outcome with
  | returned v =>
    refine ⟨fun e => ?_, fun ⟨_, e⟩ => by cases e⟩
    have hv : FullRepr (MachEv.heapView P.arch P.prog s') (s'.m.regs P.arch.retReg) v := hout
    rw [e] at hv
    exact (FullRepr.not_theNonValue hv).elim
  | raised e => exact ⟨fun _ => ⟨e, rfl⟩, fun _ => hout.1⟩

end BeamcProofs.RouteB.Checker.CallChecks

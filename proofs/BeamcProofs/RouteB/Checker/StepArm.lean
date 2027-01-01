import BeamcProofs.RouteB.Checker.Pending
import BeamcProofs.RouteB.Checker.RowStep

/-!
# `StepW`'s arms that enter a function or come back to one (EMPTY-STEPS, WHOLE-STACK; LV)

* `macro_at`: at a call, an end or a raise (an op whose call pushes no empty step first) the position is past the
  boundary's empty steps, so the step is a macro step: `UnwindArm`'s and `enter_arm`'s `he`;
* `enter_arm`: `StepW`'s `.call` / `.tail` clause: the hop is silent and ends at the callee's entry, a cut point;
* `resume_arm`: its `.rtcall` clause when the call returned;
* `return_arm`: its `.ret` clause where the callee returned into a caller.

Each gives the contract at the next position from the state half (the source's move, `Inv` or `CutContract`, the stack),
which stays with its rows.
-/

namespace BeamcProofs.RouteB.Checker.StepArm

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutChecked (EmptyPos inv_congr)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyCall
open BeamcProofs.RouteB.Checker.EmptyMoved (LeadCall)
open BeamcProofs.RouteB.Checker.EmptySel
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (silent_off)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RowStep
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
  {Stack : List (Kont World) → State World → MachEv.State World → Prop}

/-- **At a call without an empty step first, no `Label` and no `Jcc`, the step is a macro step.** -/
theorem macro_at (fn : ∀ g, g < P.nfun → FnFacts P g)
    (hops : ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val) (hB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hE : R.E = E P R.T.st R.T.len)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (hnd : ∀ i, InLen R.T.len (i + 1) → AtHandlerResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0 →
      (InLen R.T.len (i + 8) → HandlerJump P (R.T.st (i + 8))) ∧
      ∀ m, InLen R.T.len m → i < m → m ≤ i + 8 → ¬ LeadOp P (R.T.st m))
    (htr : ∀ i, InLen R.T.len (i + 1) → WalkReach.TrampolineJump P (R.T.st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (R.T.st i0) ∧ (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0)
    {g k0 c i : Nat} (hg : g < P.nfun) (CL : CutLabels P g) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    (trav : R.Trav g c k0 i k) (hop : R.T.hop R.B R.E k ev k')
    {eC : Nat → BitVec 64} {pin : EntryPin} {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa} {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets}
        {π : Nat → Nat}
    {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin cm ma pw (P.W g) c π i σs (R.T.st k.1))
    (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    {tr : List (Nat × Nat)} (hp : InvPath (P.X g) c π i pi ci ar0 w0 tr) {n ch : Nat} (hn : tr[i]? = some (n, ch))
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci n = some cl) (nl : ∀ l, cl.op ≠ .Label l)
    (nj : ∀ cond l, cl.op ≠ .Jcc cond l) (nc : ¬ LeadCall cl)
    (h1 : ¬ TailRes (P.W g) cl → n ≤ cl.pB.steps.val.length) : k.2 = R.E k.1 := by
  obtain ⟨k, e⟩ := k
  rcases hop with ⟨he, -⟩ | ⟨he, -⟩
  swap
  · exact he
  exfalso
  obtain ⟨y, ch', hpc, hstep⟩ := at_inv hI hp
  have hp' := hp
  obtain ⟨hcc, -, ht, -, -⟩ := hp'
  obtain ⟨cl', hc', h⟩ := empty_call fn hops hB hC hE abs hnd htr hg CL stubB sf trav he hcc ht hstep hpc
    (fun cl hc h0 => (ep pi ci ar0 w0 tr hp _ ch' cl hstep hc).1 (.inl h0))
    (fun cl hc he0 hnc => (ep pi ci ar0 w0 tr hp _ ch' cl hstep hc).2.2.1 he0 hnc)
  rw [hn] at hstep
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hstep)
  rw [hc] at hc'
  cases hc'
  rcases h with ⟨h, -⟩ | ⟨-, -, ⟨l, h, -⟩ | ⟨_, ⟨-, ⟨cond, l, h⟩, -⟩ | ⟨-, ⟨cond, l, h⟩, -⟩, -⟩⟩ |
      ⟨-, -, ⟨l, h⟩ | ⟨h2, -, -, ntl⟩⟩ | ⟨⟨-, ⟨cond, l, h⟩, -⟩, -⟩
  · exact nc h
  · exact nl l h
  · exact nj cond l h
  · exact nj cond l h
  · exact nl l h
  · have := h1 ntl; omega
  · exact nj cond l h

/-- A `one_op` call that pushes at most one step (`push_end` once). -/
theorem len_le_succ_of_push_end {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {c : Call mf sigs atoms}
    (h : ∃ e r1 p1, mach_verify.segprod.push_end c.pB e = ok (r1, p1) ∧ p1.steps.val = c.pA.steps.val) :
    c.pA.steps.val.length ≤ c.pB.steps.val.length + 1 := by
  obtain ⟨e, r1, p1, hp, he⟩ := h
  rw [← he]
  rcases push_end_ok hp with ⟨-, rfl⟩ | ⟨i, -, -, hs, -, -⟩
  · omega
  · simp [hs]

/-- **`StepW`'s `.call` / `.tail` clause, the machine's half**: at a call or tail call of the function `f` the hop is
silent and ends at `f`'s entry, a cut point, one step after the call; there the callee's contract is its `CutStart`
with a stack. `ent`: `f`'s entry cut is at op 0 (`BootAccept.checkMach_entry`). -/
theorem enter_arm (hRB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) (h0 : (R.T.st 0).frames = [])
    (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (T : TableOf P g) (CL : CutLabels P g) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1) (hf : (R.T.st k.1).func = g)
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry) {f : U32}
    (hcall : (∃ n, c.op = .CallFunc f n) ∨ c.op = .TailJmpFunc f) (nt : P.tbl.thunkOf f.val = none)
    (hf' : f.val < P.nfun)
    (ent : P.entry f.val < (P.X f.val).cert.cut.cuts.val.length ∧ cutPc (P.X f.val) (P.entry f.val) = 0) :
    ev = [] ∧ R.Cut k' ∧ (∃ i, k.1 ≤ i ∧ k'.1 = i + 1 ∧ InLen R.T.len (i + 1) ∧
        R.T.st i = movePc (R.T.st k.1) c.pos.val) ∧
      ∀ eC pin ks σs', CutStart P f.val eC pin (P.entry f.val) σs' (R.T.st k'.1) →
        Stack ks σs' (R.T.st k'.1) → EntryCsr P mabi eC ks (R.T.st k'.1) → Pend P R ks k'.1 →
        BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) σs' →
        (wholeChecked P mabi R Stack).Contract (wc (.cut f.val (P.entry f.val))) σs' k' := by
  have opi : ∀ {i}, R.T.st i = movePc (R.T.st k.1) c.pos.val →
      (∃ n, opOf P (R.T.st i) = some (.CallFunc f n)) ∨ opOf P (R.T.st i) = some (.TailJmpFunc f) := by
    intro i hsi
    have h : opOf P (R.T.st i) = some c.op := call_opAt c (by rw [hsi]; exact hf ▸ T.code) (by rw [hsi]; rfl)
    rcases hcall with ⟨n, e⟩ | e
    · exact .inl ⟨n, by rw [h, e]⟩
    · exact .inr (by rw [h, e])
  have cut : ∀ {i}, InLen R.T.len (i + 1) → R.T.st i = movePc (R.T.st k.1) c.pos.val → ¬ InRes P R.T.st i →
      ¬ InStub P R.T.st i → CutAt P R.T.st (i + 1, 0) := by
    intro i hin hsi out nst
    have hs := R.T.step i hin
    obtain ⟨e1, e2, -⟩ := entered hs (opi hsi) nt
    refine cutAt_entered hs (opi hsi) nt nst out ⟨by rw [e1]; exact hf', P.entry f.val, ?_⟩
    rw [e1, e2]
    exact ⟨ent.1, ent.2.symm⟩
  obtain ⟨i, hki, rfl, rfl, hin, hsi, out, nst, -⟩ := op_step hRB h0 hz thunk T CL hop he run hf a
    (fun l h => by rcases hcall with ⟨_, e⟩ | e <;> cases h.symm.trans e)
    (fun l h => by rcases hcall with ⟨_, e⟩ | e <;> cases h.symm.trans e)
    fun i _ hin hsi out nst _ => .inl (cut hin hsi out nst).1
  have hcut : R.Cut (i + 1, 0) := by rw [hC]; exact cut hin hsi out nst
  have npi : ¬ Raising P R.T.st (i + 1) := by
    refine Pending.raising_ret hRB hop he run.prop ?_ (fun l h => ?_) (fun l h => ?_) (fun _ _ h => ?_) ?_
    · rcases opi hsi with ⟨n, h⟩ | h <;> (unfold opOf at h; simp [MachEv.AbiTable.calleeAt, h, nt])
    · rcases opi hsi with ⟨n, h'⟩ | h' <;> cases h'.symm.trans h
    · rcases opi hsi with ⟨n, h'⟩ | h' <;> cases h'.symm.trans h
    · rcases opi hsi with ⟨n, h'⟩ | h' <;> cases h'.symm.trans h
    · rintro ⟨-, q, _, _, -, h, -⟩
      have h0 := (entered (R.T.step i hin) (opi hsi) nt).2.1
      omega
  refine ⟨silent_off (R.T.step i hin) ?_, hcut, ⟨i, hki, rfl, hin, hsi⟩, fun eC pin ks σs' h1 h2 h3 h4 h5 => ?_⟩
  · rcases opi hsi with ⟨n, h⟩ | h <;> (unfold opOf at h; simp [MachEv.AbiTable.calleeAt, h, nt])
  · show WContract P R Stack (wc (.cut f.val (P.entry f.val))) σs' (i + 1, 0)
    simp only [WContract, dec_wc]
    exact ⟨hf', ⟨hcut, by rw [hU]; exact npi⟩, eC, pin, ks, h1, ⟨h2, h3, h4⟩, h5⟩

/-- **`StepW`'s `.rtcall` clause when the call returned**: the caller's `resume` contract, from the position
(`EmptyWire.plain_next`) and the state half at the next index. -/
theorem resume_arm {g c k0 i : Nat} {π : Nat → Nat} {p : CPath} {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (hg : g < P.nfun) (hp : p ∈ P.paths g) (hx : Extends p c π i) (hk : P.kind g p i = .rtcall)
    (trav : R.Trav g c k0 i k) (hop : R.T.hop R.B R.E k ev k')
    (nx : (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ R.U k'.1) ∧
      EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k')
    {eC : Nat → BitVec 64} {pin : EntryPin} {ks : List (Kont World)} {σs' : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c
      (push π i (p.choice i)) (i + 1) σs' (R.T.st k'.1)) (hs : Stacked P mabi R Stack eC ks σs' k')
    (no : BeamcProofs.CertCheck.CutWalk.LeftNone (P.X g) c (push π i (p.choice i)) (i + 1))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) σs') :
    (wholeChecked P mabi R Stack).Contract (wc (.resume g c (chOf p (i + 1)))) σs' k' := by
  obtain ⟨h1, h2, h3⟩ := rtcall_next hg hp hx hk trav hop nx
  show WContract P R Stack (wc (.resume g c (chOf p (i + 1)))) σs' k'
  simp only [WContract, dec_wc]
  have same : ∀ j < i + 1, shiftCh (chOf p (i + 1)) (fun _ => 0) j = push π i (p.choice i) j := by
    intro j hj
    obtain ⟨-, -, hch⟩ := hx
    rw [shiftCh_chOf hj]
    unfold push
    split
    · next h => rw [h]
    · exact hch j (by omega)
  refine ⟨h1, k0, eC, pin, ks, h2, h3, ?_, hs, ?_, safe⟩ <;> rw [chOf_length]
  · exact inv_congr hI same
  · exact BeamcProofs.CertCheck.CutWalk.leftNone_congr no same

/-- **`StepW`'s `.ret` clause where the callee returned into the caller `K`** (CALLPOST): the caller's `resume`
contract, from its pending activation (`ResumeOk`), its traversal to the call and the return. -/
theorem return_arm {row : MachEv.AbiRow} (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart) (tr : P.TraceOk)
    (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) {K : Kont World} (hr : ResumeOk P mabi R row K) (segs : SegsOk P K.g)
    (T : TableOf P K.g)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X K.g).segs.val.length), SegFwd (P.X K.g).segs.val[ci.val])
    (trav : R.Trav K.g K.c K.k0 (K.ch.length - 1) K.kc) {kr : Nat} (ret : R.Returns K.kc kr)
    (np : ¬ Raising P R.T.st kr) {rest : List Continuation} {ts : List BeamcCore.Opt.ssa.ValType}
    {vs : List FullVal} {σs' : State World} (hs : SrcBack K rest vs σs')
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) σs') (tys : ResTys P K ts)
    (ht : TgtBack P mabi row K (R.T.st kr))
    (hv : RetRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) ((R.T.st kr).m.regs P.arch.retReg) ts vs)
    {ks : List (Kont World)} (st : Stack ks σs' (R.T.st kr))
    (ent : EntryCsr P mabi (Callee.homeCsr P.arch P.prog (R.T.st kr)) ks (R.T.st kr)) (pend : Pend P R ks kr) :
    (wholeChecked P mabi R Stack).Contract (wc (.resume K.g K.c K.ch)) σs' (kr, 0) := by
  obtain ⟨h1, h2⟩ := resume_pos nr tr hC hU hr.1 segs T sf trav ret np
  show WContract P R Stack (wc (.resume K.g K.c K.ch)) σs' (kr, 0)
  simp only [WContract, dec_wc]
  exact ⟨hr.1, K.k0, Callee.homeCsr P.arch P.prog (R.T.st kr), K.pin, ks, h1, h2,
    hr.2.2.2.1 kr ret h1 rest ts vs σs' hs safe ht tys hv, ⟨st, ent, pend⟩, hr.2.1, safe⟩

end BeamcProofs.RouteB.Checker.StepArm

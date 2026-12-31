import BeamcProofs.CertCheck.StoreKeep
import BeamcProofs.CertCheck.SegprodDispatch
import BeamcProofs.CertCheck.ZonesIn
import BeamcProofs.CertCheck.WalkNext
import BeamcProofs.CertCheck.CutInv
import BeamcProofs.RouteB.Checker.RunGuard

section

/-!
# A `Store` of a CUT run's walk goes to a `StoreZone` word (K2, CUT-P-GUARD)

`storeZone_of_store`: at a coherent walk state whose current segment step was produced by a `Store`
(`Call`), when the checker accepts the step, the word the machine stores to is a `StoreZone` word:
`WalkStore.store_of_zone`'s hypothesis. The segment's address node is the machine's address by E2
(`SegprodSound.addr_writes`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.GuardStore

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.SegprodSound
open BeamcProofs.CertCheck.SegprodTrace (Call)
open BeamcProofs.CertCheck.Coh (Coh)
open BeamcProofs.CertCheck.SubstState (Below)

set_option maxHeartbeats 1000000 in
/-- **The word a produced, accepted `Store` writes is a `StoreZone` word.** -/
theorem storeZone_of_store {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {src base : U8} {off : I32}
    (hop : c.op = .Store src base off) {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws))
    {Zn : BeamcProofs.CertCheck.Region.Zones} {ar ar' : XA} {st st' : certcheck_mach.MState}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hm : ops[m.pc]? = some (.Store src base off)) (step : BeamcProofs.Sim.MachStep ops m m')
    (pin : PinInv c.pB E m c.sp)
    (pre : c.arA.nodes.val <+: ar.nodes.val) (no : c.arA.overflow = false)
    (hc : Coh Zn (Reads.ofState m) ar st E ρ φ) (ba : Below (ar, st))
    (bm : SegStep.BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (h : certcheck_mach.apply_writes ar st (alloc.vec.Vec.deref ws) = ok (true, ar', st'))
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena ar) (alloc.vec.Vec.deref ws))
    (fa0 : BeamcProofs.CertCheck.Walk.Facts ar) (fa : BeamcProofs.CertCheck.Walk.Facts ar')
    (opq : BeamcProofs.CertCheck.Extend.OpqFree E)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar')) :
    StoreKeep.StoreZone Zn E (m.addr base.val off) := by
  have heq := c.eq
  rw [hr, hop] at heq
  obtain ⟨wf0, -, -, sm0, -⟩ := fa0
  have eff := (e2_store heq ⟨wf0, sm0, hc.pv⟩ pre no hm step pin).2.1
  obtain ⟨a, ar1, v, ha, hv, -, hws, -, -⟩ := one_op_store heq
  have gv := (reg_writes hv).1
  have grow : ar.nodes.val <+: ar'.nodes.val := (Walk.applyWrites_grows (Reads.ofState m) h).1
  have dv : (alloc.vec.Vec.deref ws).val = ws.val := BeamcProofs.Ssa.deref_val ws
  have hws' := dv.trans hws
  have eff' : StepEffect (wArena ar) E (Reads.ofState m) (Reads.ofState m')
      (alloc.vec.Vec.deref ws).val := by rw [dv]; exact eff
  have hlen : 0 < (alloc.vec.Vec.deref ws).val.length := by rw [hws']; simp
  have hl : ((alloc.vec.Vec.deref ws).val[0]'hlen).loc = .Mem a 8#u8 := by
    rw [List.getElem_of_eq hws' hlen]; rfl
  -- a `Store` writes memory only, and a term comparison is written to a register (`SegWF`)
  have noCmp : ¬ BeamcProofs.CertCheck.TermCmpSubst.CmpWrites (wArena ar)
      (alloc.vec.Vec.deref ws).val := by
    rintro ⟨k, hk, hn, tc⟩
    rcases swf.1 k hk hn with mt | ⟨⟨r, hloc⟩, -⟩
    · exact tc.not_tree mt
    · obtain rfl : k = 0 := by rw [hws'] at hk; simpa using hk
      rw [hl] at hloc; cases hloc
  refine ApplyStores.storeZone_of_segStep (Reads.ofState m) (Reads.ofState m') hc ba bm rb h eff' swf
    (fun w => absurd w noCmp) fa opq nnv hlen hl fun E' ρ' pv' hsp hctx => ?_
  obtain ⟨wf, -, -, sm, -⟩ := fa
  have pin' : PinInv c.pB E' m c.sp := by
    unfold PinInv at pin ⊢
    rw [hsp, hctx]; exact pin
  exact ((addr_writes ha).2 E' ρ' ar' ⟨wf, sm, pv'⟩ ((gv.1.trans pre).trans grow)
    (ovf_of_grows gv no) m pin').eval pv'

end BeamcProofs.CertCheck.GuardStore

end

section

/-!
# The walk's `Store` (K2, CUT-P-GUARD; x86-64)

`RunGuard.WalkFacts.store` at a state standing at the op of the walk's current call:

* `store_step`: a produced `Store` is one infallible `Float` step with the call's writes;
* `storeZone_of_walk`: so the accepted path's iteration at it (`WalkNext`) accepted the write, and the
  word it goes to is a `StoreZone` word of the activation's frame environment;
* `seen_store`: there `CutInv.seen` is the machine itself, so `InvBody`'s `CohAtW`, weakened to the frame
  (`CohAtP.imp`), is that lemma's `co`;
* `store_of_zone`: such a word may be written, and lies outside `[entry slot, stackTop)` and the stack
  limit's word.

The link of the walk's entry SP (`pin.sp`) to the machine's entry slot is a hypothesis (`link`: LV's
`Stack` relation carries it).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.WalkStore

open BeamcCore.CertCheck
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.SegprodTrace (Call OriginAt Same)
open BeamcProofs.CertCheck.ZonesIn (ZonesIn)
open BeamcProofs.CertCheck.MachTotal (IsReg)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.CertCheck.StoreKeep (StoreZone)
open BeamcProofs.CertCheck.WalkNext (Fine iter_writes)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.RunFrames
open BeamcProofs.RouteB.Checker.RunGuard (StoreFacts)

variable {World : Type}

/-- **A produced `Store` is one infallible `Float` step** carrying the call's writes. -/
theorem store_step {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {src base : U8} {off : I32}
    (hop : c.op = .Store src base off) {arF : BeamcCore.Opt.ssa_sym.sym.Arena} {j : Nat}
    {a : opt_verify.seg.SymStep} (o : OriginAt c arF j a) :
    c.r = .Ok (.Step .Float a.writes) ∧ a.kind = .Float ∧ a.fails = ssa_sym.sym.NONE ∧
      BeamcProofs.CertCheck.AddSound.Grows c.arA arF := by
  have h := c.eq
  rw [hop] at h
  cases o with
  | stepped hr _ same pre =>
    rw [hr] at h
    obtain ⟨-, -, -, -, -, rfl, -, -, -⟩ := BeamcProofs.CertCheck.SegprodSound.one_op_store h
    obtain ⟨k, w, f, -⟩ := same
    have hw : _ = a.writes := w
    rw [← hw]
    refine ⟨hr, ?_, f.symm.trans (by
      show opt_verify.seg.NONE = ssa_sym.sym.NONE
      unfold opt_verify.seg.NONE ssa_sym.sym.NONE; rfl), pre⟩
    have k' : opt_verify.seg.StepKind.Float = BeamcProofs.CertCheck.SegprodTrace.skel a.kind := k
    cases hk : a.kind <;> rw [hk] at k' <;>
      simp [BeamcProofs.CertCheck.SegprodTrace.skel] at k' ⊢
  | inCall lo hb _ _ =>
    -- a `Store`'s call pushes nothing itself
    exfalso
    have hp : c.pA = c.pB := by
      unfold mach_verify.segprod.one_op at h
      obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      exact e.2.1.symm
    rw [hp] at hb
    have := (List.getElem?_eq_some_iff.mp hb).1
    omega

/-- **The word a walk's `Store` goes to** is a `StoreZone` word, for an environment with the
activation's entry SP and `ctx`. `swf`, `fa`, `nnv`: the step's writes are well formed
(`check_segment`), the arena after the step has its facts, and the step makes no value node: the
premises E2's step lemmas take of every step (`StepPrem`). -/
theorem storeZone_of_walk {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {src base : U8} {off : I32}
    (hop : c.op = .Store src base off) {s : opt_verify.seg.Segment} {choices : Slice U32}
    {y z : WState} {stp : opt_verify.seg.SymStep} {arF : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hs : s.steps.val[y.2.2.1.step.val]? = some stp) (o : OriginAt c arF y.2.2.1.step.val stp)
    (it : Iter s choices y z) (fz : Fine z) (hr : y.2.2.2.2 = true)
    (pre : arF.nodes.val <+: y.1.nodes.val) (no : arF.overflow = false)
    {ops : List beamc_core.mach.MachOp} {m : MState}
    (hm : ops[m.pc]? = some (.Store src base off)) (reg : IsReg src) (gpr : IsGpr base)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {hv : HeapView}
    {cm : Nat → Nat → Option Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {np : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits} {ecsr : Nat → BitVec 64}
    {sp ctx : BitVec 64}
    (co : BeamcProofs.CertCheck.Walk.CohAtP (BeamcProofs.CertCheck.Walk.Frame ecsr sp ctx) Zn
      (Reads.ofState m) hv cm ma vn np lits (y.1, y.2.1))
    (hctx : m.regs c.pB.ri.ctx.val = ctx) (hsp : m.regs c.pB.ri.sp.val = sp + c.sp.bv)
    (fa0 : BeamcProofs.CertCheck.Walk.Facts y.1) (fa : BeamcProofs.CertCheck.Walk.Facts z.1)
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena y.1) (alloc.vec.Vec.deref stp.writes))
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena z.1)) :
    ∃ E : WEnv, E.spEntry = sp ∧ E.ctx = ctx ∧ StoreZone Zn E (m.addr base.val off) := by
  obtain ⟨hcr, hk, hf, gr⟩ := store_step c hop o
  have hw := iter_writes it fz hr hs hk hf
  obtain ⟨ba, bm, rb, -, E, ρ, φ, hc, opq, -, -, -, -, -, -, -, -, -, -, esp, ectx⟩ := co
  obtain ⟨m', step⟩ := BeamcProofs.CertCheck.MachTotal.machStep_of_ready (m := m) hm ⟨reg, gpr⟩
  refine ⟨E, esp, ectx, ?_⟩
  exact BeamcProofs.CertCheck.GuardStore.storeZone_of_store c hop hcr hm step
    ⟨hctx.trans ectx.symm, by rw [hsp, esp]⟩ (gr.1.trans pre)
    (BeamcProofs.CertCheck.SegprodSound.ovf_of_grows gr no) hc ba bm rb hw swf fa0 fa opq nnv

open BeamcProofs.CertCheck.CutWalk (CutCtx SegCalls seen) in
/-- **At a `Store` the walk reads the machine as it is** (`CutInv.seen` is the machine itself but at
the later steps of a tail resolver's call): the walk's current call there is the `Store`'s, so
`InvBody`'s coherence is `storeZone_of_walk`'s `co`. -/
theorem seen_store {X : CutCtx World} {W : SegCalls} {ci : Std.Usize} {σ : MachEv.State World}
    {y : WState} {c : Call W.mf W.sigs W.atoms} {src base : U8} {off : I32}
    (hc : W.C ci y.2.2.1.step.val = some c) (hop : c.op = .Store src base off) :
    seen X W ci σ y = σ := by
  refine if_neg fun ⟨c', hc', t, _⟩ => ?_
  rw [hc] at hc'
  obtain rfl := Option.some.inj hc'
  rcases t.2.1 with ⟨_, _, -, hcall⟩ | ⟨_, hcall⟩ | ⟨_, hcall⟩ <;> (rw [hop] at hcall; cases hcall)

/-- **A `StoreZone` word may be written, leaves the return addresses and the stack limit alone**:
`WalkFacts.store`. `link` (LV): the walk's entry SP is the machine's entry slot. -/
theorem store_of_zone {prog : Prog} {dep : Nat → Nat → Bool} {s : MachEv.State World}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv} {sp a : BitVec 64} (h : StoreZone Zn E a)
    (zi : ZonesIn abiReal s Zn) (esp : E.spEntry = sp) (ctx : E.ctx = s.proc.ctxAddr)
    (sep : Separated Arch.x86 abiReal s)
    (os : OffSeparated abiReal prog s) (bs : BinsSeparated abiReal s)
    (link : sp.toNat = entrySlot prog dep s) (low : s.stackLo.toNat ≤ entrySlot prog dep s)
    (big : 2 ^ 31 ≤ s.stackLo.toNat) : StoreFacts prog dep s a := by
  subst esp
  have alloc : ∀ a w, Zn.alloc a w → s.proc.youngLo.toNat ≤ a ∧
      a + w ≤ (ctxWord abiReal s .heapLimit).toNat := by
    intro a w hz
    obtain ⟨t, h1, -, ha⟩ := zi.alloc
    obtain ⟨-, l, u⟩ := ha a w hz
    exact ⟨le_trans h1 l, u⟩
  have cur : ∀ a w, Zn.cursor a w → s.proc.youngLo.toNat ≤ a ∧
      a + w ≤ (ctxWord abiReal s .heapLimit).toNat :=
    fun a w h => let c := zi.cursor a w h; ⟨c.2.1, c.2.2.1⟩
  have allocOrCur : ∀ a w, Zn.alloc a w ∨ Zn.cursor a w → s.proc.youngLo.toNat ≤ a ∧
      a + w ≤ (ctxWord abiReal s .heapLimit).toNat :=
    fun a w h => h.elim (alloc a w) (cur a w)
  refine ⟨BeamcProofs.CertCheck.StoreKeep.wordKeeps_of_storeZone (fun a w hz => (zi.stack_in hz).2)
    alloc cur ctx sep os bs h, ?_, fun i hi j hj he => ?_, fun f hf i hi j hj he => ?_⟩
  · rw [← link]
    exact BeamcProofs.CertCheck.StoreKeep.low_of_storeZone alloc cur ctx sep (by rw [link]; exact low)
      big h
  · obtain ⟨eb, o⟩ := BeamcProofs.RouteB.Checker.RunProbe.lim_bytes sep.ctxApart j hj
    have ht := s.stackTop.isLt
    have hl := (ctxWord abiReal s .heapLimit).isLt
    have w16 : (s.proc.ctxAddr + 16#64).toNat + 8 ≤ 2 ^ 64 := (sep.ctxApart .stackLimit trivial).1
    have byte : a.toNat + 8 ≤ 2 ^ 64 → (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      intro w
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [← he] at eb o
    rcases h with ⟨h, -⟩ | ⟨k, hk, e⟩ | h
    · obtain ⟨-, l, u⟩ := zi.stack_in h
      rw [byte (by omega)] at o
      omega
    · have w := (sep.ctxApart (.xReg k) hk).1
      have w' : (s.proc.ctxAddr + BitVec.ofNat 64 (0x68 + 8 * k)).toNat + 8 ≤ 2 ^ 64 := w
      have e' : a = s.proc.ctxAddr + BitVec.ofNat 64 (0x68 + 8 * k) := by rw [e, ctx]; rfl
      rw [byte (by rw [e']; exact w'), e'] at eb
      have hc := s.proc.ctxAddr.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eb w16 w'
      omega
    · obtain ⟨l, u⟩ := allocOrCur _ _ h
      have y : (s.proc.ctxAddr + 16#64).toNat + 8 ≤ s.proc.youngLo.toNat ∨
          (ctxWord abiReal s .heapLimit).toNat ≤ (s.proc.ctxAddr + 16#64).toNat :=
        (sep.2.2.1 .stackLimit trivial).2.1
      rw [byte (by omega)] at eb
      omega
  · obtain ⟨eb, o⟩ := BeamcProofs.RouteB.Checker.ExcField.exc_bytes sep.ctxApart hf j hj
    have ht := s.stackTop.isLt
    have hl := (ctxWord abiReal s .heapLimit).isLt
    have y := (sep.2.2.1 f hf.off.1).2.1
    have byte : a.toNat + 8 ≤ 2 ^ 64 → (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      intro w
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rcases h with ⟨h, -⟩ | ⟨k, hk, e⟩ | h
    · obtain ⟨-, l, u⟩ := zi.stack_in h
      rw [← he, byte (by omega)] at o
      omega
    · have e' : a = s.proc.ctxAddr + BitVec.ofNat 64 (0x68 + 8 * k) := by rw [e, ctx]; rfl
      rw [e'] at he
      exact BeamcProofs.RouteB.Checker.ExcField.exc_ne_xReg sep.ctxApart hf hk hi hj he
    · obtain ⟨l, u⟩ := allocOrCur _ _ h
      rw [← he, byte (by omega)] at eb
      omega

end BeamcProofs.RouteB.Checker.WalkStore

end

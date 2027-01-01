import BeamcProofs.CertCheck.SegprodData
import BeamcProofs.CertCheck.AddReach
import BeamcProofs.RouteB.Checker.MachStepEffect
import BeamcProofs.CertCheck.Walk
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.RouteB.Checker.FrameStep

/-!
# E2, the data class: what the producer's nodes denote (V2, from LV's template)

The nodes `segprod` builds for a register read (`reg`: `Ctx`, the stack pointer's
`SpEntry + d`, or `InReg r`) are `Writes` in any later well-formed arena without overflow, with
the machine register's word, given the producer's own invariant `PinInv` (the context register
is `E.ctx`, the stack pointer is `E.spEntry + d` for the producer's offset `d`; LV's pattern
table §1, option 2).
-/

namespace BeamcProofs.CertCheck.SegprodSound

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.AddReach
open BeamcProofs.CertCheck.LiveStep (Kid.lt)
open BeamcProofs.RouteB.Checker.MachStepEffect (Writes)

/-- The extracted arena. -/
abbrev XA := BeamcCore.Opt.ssa_sym.sym.Arena

/-! ## Arithmetic trees over `SpEntry` -/

/-- A tree of `SpEntry` / `Imm` leaves under `Add` / `Sub` (what `sp_node` builds). -/
inductive ArithT (A : WArena) : Nat → Prop where
  | spEntry {i} (h : A[i]? = some .SpEntry) : ArithT A i
  | imm {i c} (h : A[i]? = some (.Imm c)) : ArithT A i
  | add {i a b} (h : A[i]? = some (.Add a b)) (lt : a.val < i ∧ b.val < i)
      (ha : ArithT A a.val) (hb : ArithT A b.val) : ArithT A i
  | sub {i a b} (h : A[i]? = some (.Sub a b)) (lt : a.val < i ∧ b.val < i)
      (ha : ArithT A a.val) (hb : ArithT A b.val) : ArithT A i

/-- **An arithmetic tree is written with its coherent word.** -/
theorem arith_writes {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64} {R : Reads}
    (pv : PathVal A E ρ) {i : Nat} (h : ArithT A i) :
    ∀ x : U32, x.val = i → x.val ≠ noneIdx → Writes A E R x (ρ i) := by
  induction h with
  | spEntry hn =>
    intro x hx hne; subst hx
    rw [pv.spEntry _ hn]; exact BeamcProofs.RouteB.Checker.MachStepEffect.Writes.spEntry hne hn
  | imm hn =>
    intro x hx hne; subst hx
    rw [pv.imm _ _ hn]; exact BeamcProofs.RouteB.Checker.MachStepEffect.Writes.imm hne hn
  | @add i a b hn lt _ _ iha ihb =>
    intro x hx hne; subst hx
    have ha := iha a rfl (by unfold noneIdx at hne ⊢; have := x.hBounds; simp at this; omega)
    have hb := ihb b rfl (by unfold noneIdx at hne ⊢; have := x.hBounds; simp at this; omega)
    rw [pv.add _ _ _ hn]
    exact BeamcProofs.RouteB.Checker.MachStepEffect.Writes.add hne hn lt ha hb
  | @sub i a b hn lt _ _ iha ihb =>
    intro x hx hne; subst hx
    have ha := iha a rfl (by unfold noneIdx at hne ⊢; have := x.hBounds; simp at this; omega)
    have hb := ihb b rfl (by unfold noneIdx at hne ⊢; have := x.hBounds; simp at this; omega)
    rw [pv.sub _ _ _ hn]
    exact BeamcProofs.RouteB.Checker.MachStepEffect.Writes.sub hne hn lt ha hb

/-- `ArithT` as a goodness predicate for `AddReach` (in well-formed arenas). -/
def AT (T : BeamcCore.Opt.ssa_sym.sym.Arena) (x : U32) : Prop := ArithT (wArena T) x.val

/-- The admissible arenas: well formed. -/
def WFC (T : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop := BeamcProofs.SsaSym.W.Arena.WF (wArena T)

theorem at_closed : Closed WFC AT where
  add T wf id a b hn ha hb := by
    have hw := BeamcProofs.CertCheck.Rebuild.w_plain hn (by simp [decodeLeaf])
    have lt := wf _ _ hw
    simp only [ofExtracted] at lt
    exact .add (by simpa [ofExtracted] using hw) lt ha hb
  sub T wf id a b hn ha hb := by
    have hw := BeamcProofs.CertCheck.Rebuild.w_plain hn (by simp [decodeLeaf])
    have lt := wf _ _ hw
    simp only [ofExtracted] at lt
    exact .sub (by simpa [ofExtracted] using hw) lt ha hb
  imm T _ id c hn := by
    have hw := BeamcProofs.CertCheck.Rebuild.w_plain hn (by simp [decodeLeaf])
    exact .imm (by simpa [ofExtracted] using hw)

/-- A node with no machine-side children reaches only itself. -/
theorem reaches_leaf {A : WArena} {x y : Nat} {w : WNode} (hw : A[x]? = some w)
    (hk : kidsW w = []) (h : Reaches A x y) : y = x := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c, ⟨w', hw', -, k, hk', -⟩, -⟩
  · rfl
  · rw [hw] at hw'; cases hw'; rw [hk] at hk'; cases hk'

/-! ## The producer's register nodes -/

theorem grows_trans {a b c : XA} (h1 : BeamcProofs.CertCheck.AddSound.Grows a b)
    (h2 : BeamcProofs.CertCheck.AddSound.Grows b c) : BeamcProofs.CertCheck.AddSound.Grows a c :=
  ⟨h1.1.trans h2.1, fun e => h2.2 (h1.2 e)⟩

theorem ovf_of_grows {a b : XA} (g : BeamcProofs.CertCheck.AddSound.Grows a b)
    (no : b.overflow = false) : a.overflow = false := by
  cases e : a.overflow
  · rfl
  · have := g.2 e; rw [no] at this; cases this


theorem w_spEntry {T : XA} {x : Nat} (h : T.nodes.val[x]? = some .SpEntry) :
    (wArena T)[x]? = some .SpEntry := by
  have := BeamcProofs.CertCheck.Rebuild.w_plain h (by simp [decodeLeaf])
  simpa [ofExtracted] using this

theorem w_imm {T : XA} {x : Nat} {c : U64} (h : T.nodes.val[x]? = some (.Imm c)) :
    (wArena T)[x]? = some (.Imm c) := by
  have := BeamcProofs.CertCheck.Rebuild.w_plain h (by simp [decodeLeaf])
  simpa [ofExtracted] using this

theorem hcast_u64_bv (x : I64) : U64.bv (IScalar.hcast .U64 x) = x.bv := by
  simp only [IScalar.hcast]; exact BitVec.signExtend_eq x.bv

/-- **`sp_node`**: the stack pointer's node at offset `delta` is an arithmetic tree worth
`E.spEntry + delta` in every later well-formed arena without overflow. -/
theorem sp_node_at {ar ar' : XA} {delta : I64} {v : U32}
    (h : mach_verify.segprod.sp_node ar delta = ok (v, ar')) :
    BeamcProofs.CertCheck.AddSound.Grows ar ar' ∧
    ∀ T : XA, WFC T → ar'.nodes.val <+: T.nodes.val → ar'.overflow = false →
      AT T v ∧ ∀ E ρ, PathVal (wArena T) E ρ → T.nodes.val.length ≤ 4294967295 →
        ρ v.val = E.spEntry + delta.bv := by
  unfold mach_verify.segprod.sp_node at h
  obtain ⟨⟨base, ar1⟩, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  have g1 := BeamcProofs.CertCheck.AddSound.intern_grows hb
  -- the base node in any later arena
  have baseAt : ∀ T : XA, ar1.nodes.val <+: T.nodes.val → ar1.overflow = false →
      T.nodes.val[base.val]? = some .SpEntry :=
    fun T pre no => (BeamcProofs.CertCheck.AddSound.intern_node hb pre no).1
  split at h
  · rename_i hd
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨g1, fun T wf pre no => ⟨?_, fun E ρ pv _ => ?_⟩⟩
    · exact .spEntry (w_spEntry (baseAt T pre no))
    · rw [pv.spEntry _ (w_spEntry (baseAt T pre no)), hd]
      simp
  · obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have hie : i = IScalar.hcast .U64 delta := (Result.ok_injective hi).symm
    obtain ⟨⟨k, ar2⟩, hk, h⟩ := (bind_eq_ok _ _ _).mp h
    have g2 := BeamcProofs.CertCheck.AddSound.imm_grows hk
    have kAt : ∀ T : XA, ar2.nodes.val <+: T.nodes.val → ar2.overflow = false →
        T.nodes.val[k.val]? = some (.Imm i) := by
      intro T pre no
      unfold ssa_sym.sym.Arena.imm at hk
      exact (BeamcProofs.CertCheck.AddSound.intern_node hk pre no).1
    have hr : ∀ t : U32, (Reaches (wArena ar2) base.val t.val ∨ Reaches (wArena ar2) k.val t.val) →
        Later WFC AT ar2 t := by
      intro t ht T wf pre no
      have no1 : ar1.overflow = false := ovf_of_grows g2 no
      have hb2 := baseAt ar2 g2.1 no1
      have hk2 := kAt ar2 (List.prefix_refl _) no
      rcases ht with ht | ht
      · have e := reaches_leaf (w_spEntry hb2) (by simp [kidsW]) ht
        have e' : t = base := UScalar.eq_of_val_eq e
        subst e'
        exact .spEntry (w_spEntry (baseAt T (g2.1.trans pre) no1))
      · have e := reaches_leaf (w_imm hk2) (by simp [kidsW]) ht
        have e' : t = k := UScalar.eq_of_val_eq e
        subst e'
        exact .imm (w_imm (kAt T pre no))
    obtain ⟨g3, lat⟩ := add_reach at_closed hr h
    refine ⟨grows_trans g1
      (grows_trans g2 g3), fun T wf pre no =>
        ⟨lat T wf pre no, fun E ρ pv sm => ?_⟩⟩
    have sv := BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal pv sm
    have no2 : ar2.overflow = false := ovf_of_grows g3 no
    have no1 : ar1.overflow = false := ovf_of_grows g2 no2
    have hv := ((BeamcProofs.CertCheck.AddSound.add_sound (ρ := ρ) h).2.2 T sv pre no)
    have wb := w_spEntry (baseAt T (g2.1.trans (g3.1.trans pre)) no1)
    have wk := w_imm (kAt T (g3.1.trans pre) no2)
    rw [hv, pv.spEntry _ wb, pv.imm _ _ wk]
    simp only [BeamcProofs.CertCheck.AddSound.sgn, Bool.false_eq_true, ↓reduceIte]
    rw [BeamcProofs.CertCheck.PathValBridge.ofNat_val, hie, hcast_u64_bv]

theorem urem_val {ty} {x y z : UScalar ty} (h : x % y = ok z) : z.val = x.val % y.val := by
  have e : x % y = UScalar.rem x y := rfl
  rw [e] at h
  unfold UScalar.rem at h
  by_cases hy : y.val = 0
  · simp [hy] at h
  · have hy' : (y.val != 0) = true := by simpa using hy
    rw [if_pos hy'] at h
    have h' := (Result.ok_injective h).symm
    subst h'
    have um : ∀ {n} (a b : BitVec n), (a.umod b).toNat = a.toNat % b.toNat := fun a b => by
      show (a % b).toNat = _
      exact BitVec.toNat_umod ..
    exact um _ _

theorem add_val32 {x y z : U32} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h] at this; simp at this; exact this.2.1

/-- `in_reg i` (`i` a register number) decodes as the register read leaf. -/
theorem in_reg_w {T : XA} {x : Nat} {i : U32} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (hin : certcheck_mach.in_reg i = ok n) (hi : i.val < 65536) (h : T.nodes.val[x]? = some n) :
    (wArena T)[x]? = some (.InReg ⟨BitVec.ofNat 32 i.val⟩) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := BeamcProofs.CertCheck.LeafDecode.consts
  unfold certcheck_mach.in_reg at hin
  obtain ⟨j, hj, hin⟩ := (bind_eq_ok _ _ _).mp hin
  obtain ⟨k, hk, hin⟩ := (bind_eq_ok _ _ _).mp hin
  have e := (Result.ok_injective hin).symm
  subst e
  rw [c4] at hj
  rw [c2] at hk
  have jv := urem_val hj
  have kv := add_val32 hk
  have l1 : (65536#u32).val = 65536 := rfl
  have l2 : (509607936#u32).val = 509607936 := rfl
  have hjv : j.val = i.val := by rw [jv, l1]; exact Nat.mod_eq_of_lt hi
  have hkv : k.val = 509607936 + i.val := by rw [kv, hjv, l2]
  rw [BeamcProofs.CertCheck.PathValBridge.w_of h]
  simp only [ofExtractedLeaf, decodeLeaf, c5]
  rw [if_neg (by simp [hkv]; omega), if_pos (by simp [hkv]; omega)]
  simp [hkv]

/-- **The producer's invariant** (LV's pattern table §1): the context register is `E.ctx`, the stack
pointer is `E.spEntry + d` for the producer's offset `d`. -/
def PinInv (p : mach_verify.segprod.Prod) (E : WEnv) (m : BeamcProofs.Sim.MState) (d : I64) : Prop :=
  m.regs p.ri.ctx.val = E.ctx ∧ m.regs p.ri.sp.val = E.spEntry + d.bv

theorem ne_none_of_lt {T : XA} {v : U32} (hv : v.val < T.nodes.val.length)
    (sm : T.nodes.val.length ≤ 4294967295) : v.val ≠ noneIdx := by
  unfold noneIdx; omega

/-- **`reg`: the node the producer reads a register as is written with the register's word.** -/
theorem reg_writes {p : mach_verify.segprod.Prod} {ar ar' : XA} {r : U8} {sp : I64} {v : U32}
    (h : mach_verify.segprod.reg p ar r sp = ok (v, ar')) :
    BeamcProofs.CertCheck.AddSound.Grows ar ar' ∧
    ∀ T : XA, WFC T → ar'.nodes.val <+: T.nodes.val → ar'.overflow = false →
      T.nodes.val.length ≤ 4294967295 →
      ∀ (E : WEnv) (ρ : Nat → BitVec 64) (m : BeamcProofs.Sim.MState), PathVal (wArena T) E ρ →
        PinInv p E m sp → Writes (wArena T) E (Reads.ofState m) v (m.regs r.val) := by
  unfold mach_verify.segprod.reg at h
  split at h
  · rename_i hc
    refine ⟨BeamcProofs.CertCheck.AddSound.intern_grows h, fun T wf pre no sm E ρ m pv pin => ?_⟩
    have hn := (BeamcProofs.CertCheck.AddSound.intern_node h pre no).1
    have hw : (wArena T)[v.val]? = some .Ctx := by
      have := BeamcProofs.CertCheck.Rebuild.w_plain hn (by simp [decodeLeaf])
      simpa [ofExtracted] using this
    have hlt : v.val < T.nodes.val.length := (List.getElem?_eq_some_iff.mp hn).1
    rw [hc, pin.1]
    exact BeamcProofs.RouteB.Checker.MachStepEffect.Writes.ctx (ne_none_of_lt hlt sm) hw
  · split at h
    · rename_i _ hs
      obtain ⟨g, lat⟩ := sp_node_at h
      refine ⟨g, fun T wf pre no sm E ρ m pv pin => ?_⟩
      obtain ⟨hat, hval⟩ := lat T wf pre no
      have hlt : v.val < T.nodes.val.length := by
        cases hat with
        | spEntry h' => simpa [wArena] using (List.getElem?_eq_some_iff.mp h').1
        | imm h' => simpa [wArena] using (List.getElem?_eq_some_iff.mp h').1
        | add h' => simpa [wArena] using (List.getElem?_eq_some_iff.mp h').1
        | sub h' => simpa [wArena] using (List.getElem?_eq_some_iff.mp h').1
      have wr := arith_writes (R := Reads.ofState m) pv hat v rfl (ne_none_of_lt hlt sm)
      rw [hval E ρ pv sm, ← pin.2, ← hs] at wr
      exact wr
    · obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
      have hiv : i.val = r.val := by
        have e := (Result.ok_injective hi).symm
        rw [e]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      refine ⟨BeamcProofs.CertCheck.AddSound.intern_grows h, fun T wf pre no sm E ρ m pv pin => ?_⟩
      have hnode := (BeamcProofs.CertCheck.AddSound.intern_node h pre no).1
      have hw := in_reg_w hn (by rw [hiv]; scalar_tac) hnode
      have hlt : v.val < T.nodes.val.length := (List.getElem?_eq_some_iff.mp hnode).1
      have wr := BeamcProofs.RouteB.Checker.MachStepEffect.Writes.inReg (E := E)
        (R := Reads.ofState m) (ne_none_of_lt hlt sm) hw
      simp only [BeamcProofs.RouteB.Checker.MachStepEffect.ofState_reg] at wr
      have hu : (⟨BitVec.ofNat 32 i.val⟩ : U32).val = r.val := by
        show (BitVec.ofNat 32 i.val).toNat = r.val
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac), hiv]
      convert wr using 2
      rw [← hu]

/-! ## Per-op lemmas (T1a / T1b / T2 / T3) -/

/-- A write of a register other than `sp` / `ctx` keeps the producer's invariant. -/
theorem pin_set {p : mach_verify.segprod.Prod} {E : WEnv} {m : BeamcProofs.Sim.MState} {d : I64}
    {r : U8} {w : BitVec 64} (hs : r ≠ p.ri.sp) (hc : r ≠ p.ri.ctx) (pin : PinInv p E m d) :
    PinInv p E ((m.set r.val w).adv) d := by
  have hs' : p.ri.sp.val ≠ r.val := fun e => hs (UScalar.eq_of_val_eq e.symm)
  have hc' : p.ri.ctx.val ≠ r.val := fun e => hc (UScalar.eq_of_val_eq e.symm)
  refine ⟨?_, ?_⟩
  · show Function.update m.regs r.val w p.ri.ctx.val = E.ctx
    rw [Function.update_of_ne hc']; exact pin.1
  · show Function.update m.regs r.val w p.ri.sp.val = E.spEntry + d.bv
    rw [Function.update_of_ne hs']; exact pin.2

theorem cast32_val (r : U8) : (UScalar.cast .U32 r).val = r.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

/-- **T1a `MovRR dst src`**: the producer's `Float` step is the machine step's effect, and the
producer's invariant is kept. -/
theorem e2_movRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst src : U8} {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRR dst src) pos sp start onPath first prev sub =
      ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {T : XA} (wf : WFC T) (pre : ar'.nodes.val <+: T.nodes.val) (no : ar'.overflow = false)
    (sm : T.nodes.val.length ≤ 4294967295) {E : WEnv} {ρ : Nat → BitVec 64}
    (pv : PathVal (wArena T) E ρ) {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hop : ops[m.pc]? = some (.MovRR dst src)) (st : BeamcProofs.Sim.MachStep ops m m')
    (pin : PinInv p E m sp) :
    kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp := by
  obtain ⟨v, hreg, hs, hc, rfl, hws, rfl, rfl, -, -, -, -⟩ :=
    BeamcProofs.CertCheck.SegprodData.one_op_movRR h
  obtain ⟨-, wr⟩ := reg_writes hreg
  have W := wr T wf pre no sm E ρ m pv pin
  obtain ⟨eff, hpc⟩ := BeamcProofs.RouteB.Checker.MachStepEffect.movRR_effect hop st
    (r := UScalar.cast .U32 dst) (cast32_val dst) W
  refine ⟨rfl, by rw [hws]; exact eff, hpc, ?_, rfl, rfl⟩
  rw [BeamcProofs.RouteB.Checker.MachStepEffect.movRR_post hop st]
  exact pin_set hs hc pin

/-! ## The step's word valuation `evalC` (read leaves through `R`) -/

section Eval

variable {E : WEnv} {ρ : Nat → BitVec 64} {R : Reads}

/-- A value node, `Op` or `Fails` is the base valuation's (`evalNode`'s default). -/
theorem evalNode_value {A : WArena} {g : Nat → BitVec 64} {x : Nat} {w : WNode}
    (h : isValueNode w = true) : evalNode A E ρ R g x (some w) = ρ x := by
  cases w <;> simp_all [isValueNode, evalNode]

/-- **Fuel above the index does not matter** in a well-formed arena. -/
theorem evalW_fuel {A : WArena} (wf : BeamcProofs.SsaSym.W.Arena.WF A) :
    ∀ x f, x < f → evalW A E ρ R f x = evalC A E ρ R x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    unfold evalC
    simp only [evalW]
    cases hw : A[x]? with
    | none => rfl
    | some w =>
      by_cases nv : isValueNode w = true
      · rw [evalNode_value nv, evalNode_value nv]
      · have nv' : isValueNode w = false := by simpa using nv
        apply evalNode_congr
        · intro k hk
          have hlt : k.val < x := Kid.lt wf ⟨w, hw, nv', k, hk, rfl⟩
          rw [ih k.val hlt f' (by omega), ih k.val hlt x hlt]
        · intro k _; rfl

/-- The node's word from its children's (`evalC` unfolded once). -/
theorem evalC_node {A : WArena} (wf : BeamcProofs.SsaSym.W.Arena.WF A) {x : Nat} {w : WNode}
    (hw : A[x]? = some w) (nv : isValueNode w = false) :
    evalC A E ρ R x = evalNode A E ρ R (fun j => evalC A E ρ R j) x (some w) := by
  unfold evalC
  simp only [evalW]
  rw [hw]
  apply evalNode_congr
  · intro k hk
    have hlt : k.val < x := Kid.lt wf ⟨w, hw, nv, k, hk, rfl⟩
    exact evalW_fuel wf k.val x hlt
  · intro k _; rfl

/-- **`evalC` satisfies the sum equations** (with the coherent `ρ` for immediates). -/
theorem sumVal_evalC {T : XA} (pv : PathVal (wArena T) E ρ)
    (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena T)) (sm : T.nodes.val.length ≤ 4294967295) :
    BeamcProofs.CertCheck.AddSound.SumVal (evalC (wArena T) E ρ R) T where
  imm i c h := by
    have hw := w_imm h
    rw [evalC_node wf hw (by simp [isValueNode])]
    simp only [evalNode]
    rw [pv.imm _ _ hw, BeamcProofs.CertCheck.PathValBridge.ofNat_val]
  add i a b h := by
    have hw := BeamcProofs.CertCheck.Rebuild.w_plain h (by simp [decodeLeaf])
    rw [evalC_node wf hw (by simp [ofExtracted, isValueNode])]
    simp [ofExtracted, evalNode, u]
  sub i a b h := by
    have hw := BeamcProofs.CertCheck.Rebuild.w_plain h (by simp [decodeLeaf])
    rw [evalC_node wf hw (by simp [ofExtracted, isValueNode])]
    simp [ofExtracted, evalNode, u]
  small := sm
  band i a b h := by
    have hw := BeamcProofs.CertCheck.Rebuild.w_plain h (by simp [decodeLeaf])
    rw [evalC_node wf hw (by simp [ofExtracted, isValueNode])]
    simp [ofExtracted, evalNode, u]
  bor i a b h := by
    have hw := BeamcProofs.CertCheck.Rebuild.w_plain h (by simp [decodeLeaf])
    rw [evalC_node wf hw (by simp [ofExtracted, isValueNode])]
    simp [ofExtracted, evalNode, u]
  bxor i a b h := by
    have hw := BeamcProofs.CertCheck.Rebuild.w_plain h (by simp [decodeLeaf])
    rw [evalC_node wf hw (by simp [ofExtracted, isValueNode])]
    simp [ofExtracted, evalNode, u]
  mul i a b h := by
    have hw := BeamcProofs.CertCheck.Rebuild.w_plain h (by simp [decodeLeaf])
    rw [evalC_node wf hw (by simp [ofExtracted, isValueNode])]
    simp [ofExtracted, evalNode, u]

end Eval

/-! ## Nodes written with their `evalC` word, closed under what the simplifiers build -/

section EW

variable {A : WArena} {E : WEnv} {R : Reads}

/-- A two-child word node from two written children (`And` / `Or` / `Xor` / `Mul`). -/
theorem writes_bin {x a b : U32} {wa wb w : BitVec 64} {n : WNode} (hx : x.val ≠ noneIdx)
    (hn : A[x.val]? = some n) (hk : kidsW n = [a, b]) (hal : allowedW n = true)
    (hfp : flagsPlaced A n ↔ (isFlagsLeaf A[a.val]? = false ∧ isFlagsLeaf A[b.val]? = false))
    (lt : a.val < x.val ∧ b.val < x.val) (ha : Writes A E R a wa) (hb : Writes A E R b wb)
    (hd : DenoteW A E R (u a) wa → DenoteW A E R (u b) wb → DenoteW A E R x.val w) :
    Writes A E R x w := by
  refine ⟨hx, .mk hn hal ?_ ?_ ?_, hd ha.den hb.den⟩
  · exact hfp.mpr ⟨ha.not_flags, hb.not_flags⟩
  · rw [hk]; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact lt
  · rw [hk]; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ha.tree, hb.tree⟩

/-- Any written node is written with its `evalC` word. -/
theorem writes_evalC {ρ : Nat → BitVec 64} (pv : PathVal A E ρ) {x : U32} {w : BitVec 64}
    (h : Writes A E R x w) : Writes A E R x (evalC A E ρ R x.val) := by
  have e := BeamcProofs.CertCheck.DenoteEval.denote_eval pv h.den h.tree
  rw [← e]; exact h

end EW

/-- The admissible arenas for a fixed coherent `E ρ`: well formed, small, `PathVal`. -/
def CS (E : WEnv) (ρ : Nat → BitVec 64) (T : XA) : Prop :=
  BeamcProofs.SsaSym.W.Arena.WF (wArena T) ∧ T.nodes.val.length ≤ 4294967295 ∧
    PathVal (wArena T) E ρ

/-- Written with the `evalC` word. -/
def EW (E : WEnv) (ρ : Nat → BitVec 64) (R : Reads) (T : XA) (x : U32) : Prop :=
  Writes (wArena T) E R x (evalC (wArena T) E ρ R x.val)

theorem w_node {T : XA} {x : Nat} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : T.nodes.val[x]? = some n) (hd : decodeLeaf n = none) :
    (wArena T)[x]? = some (ofExtracted n) :=
  BeamcProofs.CertCheck.Rebuild.w_plain h hd

theorem ew_closed (E : WEnv) (ρ : Nat → BitVec 64) (R : Reads) : Closed (CS E ρ) (EW E ρ R) where
  add T c id a b hn ha hb := by
    obtain ⟨wf, sm, pv⟩ := c
    have hw : (wArena T)[id.val]? = some (.Add a b) := by
      simpa [ofExtracted] using w_node hn (by simp [decodeLeaf])
    have lt := wf _ _ hw
    have hne : id.val ≠ noneIdx := ne_none_of_lt (List.getElem?_eq_some_iff.mp hn).1 sm
    unfold EW
    rw [evalC_node wf hw (by simp [isValueNode])]
    simpa [evalNode, u] using
      BeamcProofs.RouteB.Checker.MachStepEffect.Writes.add hne hw lt ha hb
  sub T c id a b hn ha hb := by
    obtain ⟨wf, sm, pv⟩ := c
    have hw : (wArena T)[id.val]? = some (.Sub a b) := by
      simpa [ofExtracted] using w_node hn (by simp [decodeLeaf])
    have lt := wf _ _ hw
    have hne : id.val ≠ noneIdx := ne_none_of_lt (List.getElem?_eq_some_iff.mp hn).1 sm
    unfold EW
    rw [evalC_node wf hw (by simp [isValueNode])]
    simpa [evalNode, u] using
      BeamcProofs.RouteB.Checker.MachStepEffect.Writes.sub hne hw lt ha hb
  imm T c id k hn := by
    obtain ⟨wf, sm, pv⟩ := c
    have hw := w_imm hn
    have hne : id.val ≠ noneIdx := ne_none_of_lt (List.getElem?_eq_some_iff.mp hn).1 sm
    unfold EW
    rw [evalC_node wf hw (by simp [isValueNode])]
    simp only [evalNode]
    rw [pv.imm _ _ hw]
    exact BeamcProofs.RouteB.Checker.MachStepEffect.Writes.imm hne hw

theorem ew_bin (E : WEnv) (ρ : Nat → BitVec 64) (R : Reads) :
    ∀ T, CS E ρ T → ∀ (id a b : U32) (n : BeamcCore.Opt.ssa_sym.sym.Node),
      T.nodes.val[id.val]? = some n → AluNode n a b → EW E ρ R T a → EW E ρ R T b →
      EW E ρ R T id := by
  intro T c id a b n hn hk ha hb
  obtain ⟨wf, sm, pv⟩ := c
  have hne : id.val ≠ noneIdx := ne_none_of_lt (List.getElem?_eq_some_iff.mp hn).1 sm
  rcases hk with rfl | rfl | rfl | rfl
  · have hw : (wArena T)[id.val]? = some (.And a b) := by
      simpa [ofExtracted] using w_node hn (by simp [decodeLeaf])
    unfold EW
    rw [evalC_node wf hw (by simp [isValueNode])]
    simp only [evalNode, u]
    exact writes_bin hne hw rfl rfl (by simp [flagsPlaced, kidsW]) (wf _ _ hw) ha hb
      (fun da db => by simpa [u] using DenoteW.and hw (wf _ _ hw) da db)
  · have hw : (wArena T)[id.val]? = some (.Or a b) := by
      simpa [ofExtracted] using w_node hn (by simp [decodeLeaf])
    unfold EW
    rw [evalC_node wf hw (by simp [isValueNode])]
    simp only [evalNode, u]
    exact writes_bin hne hw rfl rfl (by simp [flagsPlaced, kidsW]) (wf _ _ hw) ha hb
      (fun da db => by simpa [u] using DenoteW.or hw (wf _ _ hw) da db)
  · have hw : (wArena T)[id.val]? = some (.Xor a b) := by
      simpa [ofExtracted] using w_node hn (by simp [decodeLeaf])
    unfold EW
    rw [evalC_node wf hw (by simp [isValueNode])]
    simp only [evalNode, u]
    exact writes_bin hne hw rfl rfl (by simp [flagsPlaced, kidsW]) (wf _ _ hw) ha hb
      (fun da db => by simpa [u] using DenoteW.xor hw (wf _ _ hw) da db)
  · have hw : (wArena T)[id.val]? = some (.Mul a b) := by
      simpa [ofExtracted] using w_node hn (by simp [decodeLeaf])
    unfold EW
    rw [evalC_node wf hw (by simp [isValueNode])]
    simp only [evalNode, u]
    exact writes_bin hne hw rfl rfl (by simp [flagsPlaced, kidsW]) (wf _ _ hw) ha hb
      (fun da db => by simpa [u] using DenoteW.mul hw (wf _ _ hw) da db)

/-! ## Everything a register node reaches is written -/

theorem arith_lt {A : WArena} {i : Nat} (h : ArithT A i) : i < A.length := by
  cases h with
  | spEntry h => exact (List.getElem?_eq_some_iff.mp h).1
  | imm h => exact (List.getElem?_eq_some_iff.mp h).1
  | add h => exact (List.getElem?_eq_some_iff.mp h).1
  | sub h => exact (List.getElem?_eq_some_iff.mp h).1

theorem arith_reach {A : WArena} {x y : Nat} (hx : ArithT A x) (h : Reaches A x y) : ArithT A y := by
  induction h with
  | refl => exact hx
  | tail _ hk ih =>
    obtain ⟨w, hw, -, k, hk, rfl⟩ := hk
    cases ih with
    | spEntry h' => rw [h'] at hw; cases hw; simp [kidsW] at hk
    | imm h' => rw [h'] at hw; cases hw; simp [kidsW] at hk
    | add h' _ ha hb =>
      rw [h'] at hw; cases hw
      simp only [kidsW, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact ha
      · exact hb
    | sub h' _ ha hb =>
      rw [h'] at hw; cases hw
      simp only [kidsW, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact ha
      · exact hb

/-- **Every node a register node reaches is written with its `evalC` word.** -/
theorem reg_reach_ew {p : mach_verify.segprod.Prod} {ar ar' : XA} {r : U8} {sp : I64} {v : U32}
    (h : mach_verify.segprod.reg p ar r sp = ok (v, ar')) {E : WEnv} {ρ : Nat → BitVec 64}
    {m : BeamcProofs.Sim.MState} {T : XA} (c : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) (pin : PinInv p E m sp) :
    ∀ t : U32, Reaches (wArena T) v.val t.val → EW E ρ (Reads.ofState m) T t := by
  obtain ⟨wf, sm, pv⟩ := c
  have W := (reg_writes h).2 T wf pre no sm E ρ m pv pin
  intro t ht
  unfold mach_verify.segprod.reg at h
  split at h
  · have hn := (BeamcProofs.CertCheck.AddSound.intern_node h pre no).1
    have hw : (wArena T)[v.val]? = some .Ctx := by
      simpa [ofExtracted] using w_node hn (by simp [decodeLeaf])
    have e' : t = v := UScalar.eq_of_val_eq (reaches_leaf hw (by simp [kidsW]) ht)
    subst e'
    exact writes_evalC pv W
  · split at h
    · obtain ⟨-, lat⟩ := sp_node_at h
      obtain ⟨hat, -⟩ := lat T wf pre no
      have ha := arith_reach hat ht
      have hlt : t.val < T.nodes.val.length := by simpa [wArena] using arith_lt ha
      exact writes_evalC pv (arith_writes pv ha t rfl (ne_none_of_lt hlt sm))
    · obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
      have hiv : i.val = r.val := by
        have e := (Result.ok_injective hi).symm
        rw [e]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      have hnode := (BeamcProofs.CertCheck.AddSound.intern_node h pre no).1
      have hw := in_reg_w hn (by rw [hiv]; scalar_tac) hnode
      have e' : t = v := UScalar.eq_of_val_eq (reaches_leaf hw (by simp [kidsW]) ht)
      subst e'
      exact writes_evalC pv W

/-! ## T1b `AluRR` -/

theorem two_ok {T : Type} {a b : T} {v : alloc.vec.Vec T} (h : mach_verify.segprod.two a b = ok v) :
    v.val = [a, b] := by
  unfold mach_verify.segprod.two at h
  obtain ⟨v1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [BeamcProofs.Ssa.push_ok _ _ _ h, BeamcProofs.Ssa.push_ok _ _ _ h1]
  simp [alloc.vec.Vec.new]

theorem one_op_aluRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {aop : beamc_core.mach.AluOp} {dst src : U8} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRR aop dst src) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ a ar1 b ar2 r ar3 fl, mach_verify.segprod.reg p ar dst sp = ok (a, ar1) ∧
      mach_verify.segprod.reg p ar1 src sp = ok (b, ar2) ∧
      ssa_sym.sym.Arena.alu ar2 aop a b = ok (r, ar3) ∧
      mach_verify.segprod.flags_of ar3 aop a b r = ok (fl, ar') ∧
      dst ≠ p.ri.sp ∧ dst ≠ p.ri.ctx ∧ kind = .Float ∧
      ws.val = [{ loc := .Reg (UScalar.cast .U32 dst), val := r }, { loc := .Flags, val := fl }] ∧
      p' = p ∧ sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨a, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨b, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, ar3⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨fl, ar4⟩, h4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rr, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rr with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
    obtain ⟨hs, hc, rfl⟩ := BeamcProofs.CertCheck.SegprodData.reg_write_ok hw
    exact ⟨a, ar1, b, ar2, r, ar3, fl, h1, h2, h3, h4, hs, hc, rfl, two_ok hv1, rfl, rfl⟩

theorem aluW_eq (op : beamc_core.mach.AluOp) (x y : BitVec 64) :
    BeamcProofs.CertCheck.AddSound.aluW op x y = BeamcProofs.Sim.aluVal op x y := by
  cases op <;> rfl

theorem alu_regs (m : BeamcProofs.Sim.MState) (op : beamc_core.mach.AluOp) (d : Nat) (a b : BitVec 64) :
    (m.alu op d a b).regs = Function.update m.regs d (BeamcProofs.Sim.aluVal op a b) := by
  cases op <;> simp only [BeamcProofs.Sim.MState.alu] <;> (try split) <;> rfl

/-- A write of a register other than `sp` / `ctx` through an ALU op keeps the producer's
invariant. -/
theorem pin_alu {p : mach_verify.segprod.Prod} {E : WEnv} {m : BeamcProofs.Sim.MState} {d : I64}
    {r : U8} {op : beamc_core.mach.AluOp} {a b : BitVec 64} (hs : r ≠ p.ri.sp) (hc : r ≠ p.ri.ctx)
    (pin : PinInv p E m d) : PinInv p E ((m.alu op r.val a b).adv) d := by
  have hs' : p.ri.sp.val ≠ r.val := fun e => hs (UScalar.eq_of_val_eq e.symm)
  have hc' : p.ri.ctx.val ≠ r.val := fun e => hc (UScalar.eq_of_val_eq e.symm)
  refine ⟨?_, ?_⟩
  · show (m.alu op r.val a b).regs p.ri.ctx.val = E.ctx
    rw [alu_regs, Function.update_of_ne hc']; exact pin.1
  · show (m.alu op r.val a b).regs p.ri.sp.val = E.spEntry + d.bv
    rw [alu_regs, Function.update_of_ne hs']; exact pin.2

theorem grows_refl' (a : XA) : BeamcProofs.CertCheck.AddSound.Grows a a := ⟨List.prefix_refl _, id⟩

/-- **T1b `AluRR op dst src`** (x86's `logicFlags`): the producer's `Float` step is the machine
step's effect, the producer's invariant kept. -/
theorem e2_aluRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {aop : beamc_core.mach.AluOp} {dst src : U8} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRR aop dst src) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hop : ops[m.pc]? = some (.AluRR aop dst src)) (st : BeamcProofs.Sim.MachStep ops m m')
    (hl : m.env.logicFlags = true) (pin : PinInv p E m sp) :
    kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp := by
  obtain ⟨a, ar1, b, ar2, r, ar3, fl, h1, h2, h3, h4, hs, hc, rfl, hws, rfl, rfl⟩ := one_op_aluRR h
  obtain ⟨wf, sm, pv⟩ := c
  set R := Reads.ofState m
  -- the arenas grow; no overflow on the way
  have g1 := (reg_writes h1).1
  have g2 := (reg_writes h2).1
  have g3 := (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := fun _ => 0) h3).1
  have g4 : BeamcProofs.CertCheck.AddSound.Grows ar3 ar' := by
    unfold mach_verify.segprod.flags_of at h4
    cases aop
    · exact BeamcProofs.CertCheck.AddSound.intern_grows h4
    · exact BeamcProofs.CertCheck.AddSound.intern_grows h4
    all_goals first
      | (have e := Result.ok_injective h4; simp only [Prod.mk.injEq] at e; rw [← e.2]
         exact grows_refl' _)
      | (obtain ⟨⟨z, ar5⟩, hz, h4⟩ := (bind_eq_ok _ _ _).mp h4
         exact grows_trans (BeamcProofs.CertCheck.AddSound.imm_grows hz)
           (BeamcProofs.CertCheck.AddSound.intern_grows h4))
  have p3 : ar3.nodes.val <+: T.nodes.val := g4.1.trans pre
  have p2 : ar2.nodes.val <+: T.nodes.val := g3.1.trans p3
  have p1 : ar1.nodes.val <+: T.nodes.val := g2.1.trans p2
  have no3 := ovf_of_grows g4 no
  have no2 := ovf_of_grows g3 no3
  have no1 := ovf_of_grows g2 no2
  have Wa := (reg_writes h1).2 T wf p1 no1 sm E ρ m pv pin
  have Wb := (reg_writes h2).2 T wf p2 no2 sm E ρ m pv pin
  -- the result node
  have hr : ∀ t : U32, (Reaches (wArena ar2) a.val t.val ∨ Reaches (wArena ar2) b.val t.val) →
      Later (CS E ρ) (EW E ρ R) ar2 t := by
    intro t ht T' c' pre' no'
    rcases ht with ht | ht
    · exact reg_reach_ew h1 c' (g2.1.trans pre') (ovf_of_grows g2 no') pin t
        (Reaches.of_prefix (BeamcProofs.CertCheck.Coh.wArena_prefix pre') ht)
    · exact reg_reach_ew h2 c' pre' no' pin t
        (Reaches.of_prefix (BeamcProofs.CertCheck.Coh.wArena_prefix pre') ht)
  have Wr : EW E ρ R T r :=
    (alu_reach (ew_closed E ρ R) (ew_bin E ρ R) hr h3).2 T ⟨wf, sm, pv⟩ p3 no3
  have hval := (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := evalC (wArena T) E ρ R) h3).2 T
    (sumVal_evalC pv wf sm) p3 no3
  have ea := BeamcProofs.CertCheck.DenoteEval.denote_eval pv Wa.den Wa.tree
  have eb := BeamcProofs.CertCheck.DenoteEval.denote_eval pv Wb.den Wb.tree
  have Wr' : Writes (wArena T) E R r (BeamcProofs.Sim.aluVal aop (m.regs dst.val) (m.regs src.val)) := by
    have : evalC (wArena T) E ρ R r.val =
        BeamcProofs.Sim.aluVal aop (m.regs dst.val) (m.regs src.val) := by
      rw [hval, aluW_eq, ← ea, ← eb]
    unfold EW at Wr
    rw [this] at Wr
    exact Wr
  -- the flags node
  have hf : BeamcProofs.RouteB.Checker.MachStepEffect.AluFlagsNode (wArena T) E R aop
      (m.regs dst.val) (m.regs src.val) fl := by
    unfold mach_verify.segprod.flags_of at h4
    cases aop
    · have hn := (BeamcProofs.CertCheck.AddSound.intern_node h4 pre no).1
      exact ⟨a, b, by simpa [ofExtracted] using w_node hn (by simp [decodeLeaf]), Wa.den, Wb.den⟩
    · have hn := (BeamcProofs.CertCheck.AddSound.intern_node h4 pre no).1
      exact ⟨a, b, by simpa [ofExtracted] using w_node hn (by simp [decodeLeaf]), Wa.den, Wb.den⟩
    all_goals first
      | (have e := Result.ok_injective h4; simp only [Prod.mk.injEq] at e; rw [← e.1]
         show (opt_verify.seg.NONE).val = noneIdx
         simp [opt_verify.seg.NONE, noneIdx, core.num.U32.MAX, U32.rMax])
      | (obtain ⟨⟨z, ar5⟩, hz, h4⟩ := (bind_eq_ok _ _ _).mp h4
         have hn := (BeamcProofs.CertCheck.AddSound.intern_node h4 pre no).1
         have g5 := BeamcProofs.CertCheck.AddSound.intern_grows h4
         unfold ssa_sym.sym.Arena.imm at hz
         have hzn := (BeamcProofs.CertCheck.AddSound.intern_node hz (g5.1.trans pre)
           (ovf_of_grows g5 no)).1
         exact ⟨r, z, 0#u64, by simpa [ofExtracted] using w_node hn (by simp [decodeLeaf]),
           Wr'.den, w_imm hzn, rfl⟩)
  obtain ⟨eff, hpc⟩ := BeamcProofs.RouteB.Checker.MachStepEffect.aluRR_effect hop st hl
    (r := UScalar.cast .U32 dst) (cast32_val dst) Wr' hf
  refine ⟨rfl, by rw [hws]; exact eff, hpc, ?_, rfl, rfl⟩
  rw [BeamcProofs.RouteB.Checker.MachStepEffect.aluRR_post hop st]
  exact pin_alu hs hc pin

/-! ## More T1a / T1b ops -/

theorem pin_regs {p : mach_verify.segprod.Prod} {E : WEnv} {m m' : BeamcProofs.Sim.MState} {d : I64}
    (h : m'.regs = m.regs) (pin : PinInv p E m d) : PinInv p E m' d := by
  unfold PinInv; rw [h]; exact pin

/-- The node a binary producer op builds over two register reads (`alu`), written with the
machine's word. -/
theorem alu_writes {p : mach_verify.segprod.Prod} {ar ar1 ar2 ar3 : XA} {a b r : U32} {d s : U8}
    {sp : I64} {aop : beamc_core.mach.AluOp}
    (h1 : mach_verify.segprod.reg p ar d sp = ok (a, ar1))
    (h2 : mach_verify.segprod.reg p ar1 s sp = ok (b, ar2))
    (h3 : ssa_sym.sym.Arena.alu ar2 aop a b = ok (r, ar3))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T) (pre : ar3.nodes.val <+: T.nodes.val)
    (no : ar3.overflow = false) {m : BeamcProofs.Sim.MState} (pin : PinInv p E m sp) :
    BeamcProofs.CertCheck.AddSound.Grows ar ar3 ∧
    Writes (wArena T) E (Reads.ofState m) a (m.regs d.val) ∧
    Writes (wArena T) E (Reads.ofState m) b (m.regs s.val) ∧
    Writes (wArena T) E (Reads.ofState m) r (BeamcProofs.Sim.aluVal aop (m.regs d.val) (m.regs s.val)) := by
  obtain ⟨wf, sm, pv⟩ := c
  have g1 := (reg_writes h1).1
  have g2 := (reg_writes h2).1
  have g3 := (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := fun _ => 0) h3).1
  have p2 : ar2.nodes.val <+: T.nodes.val := g3.1.trans pre
  have p1 : ar1.nodes.val <+: T.nodes.val := g2.1.trans p2
  have no2 := ovf_of_grows g3 no
  have no1 := ovf_of_grows g2 no2
  have Wa := (reg_writes h1).2 T wf p1 no1 sm E ρ m pv pin
  have Wb := (reg_writes h2).2 T wf p2 no2 sm E ρ m pv pin
  have hr : ∀ t : U32, (Reaches (wArena ar2) a.val t.val ∨ Reaches (wArena ar2) b.val t.val) →
      Later (CS E ρ) (EW E ρ (Reads.ofState m)) ar2 t := by
    intro t ht T' c' pre' no'
    rcases ht with ht | ht
    · exact reg_reach_ew h1 c' (g2.1.trans pre') (ovf_of_grows g2 no') pin t
        (Reaches.of_prefix (BeamcProofs.CertCheck.Coh.wArena_prefix pre') ht)
    · exact reg_reach_ew h2 c' pre' no' pin t
        (Reaches.of_prefix (BeamcProofs.CertCheck.Coh.wArena_prefix pre') ht)
  have Wr : EW E ρ (Reads.ofState m) T r :=
    (alu_reach (ew_closed E ρ _) (ew_bin E ρ _) hr h3).2 T ⟨wf, sm, pv⟩ pre no
  have hval := (BeamcProofs.CertCheck.AddSound.alu_sound
    (ρ := evalC (wArena T) E ρ (Reads.ofState m)) h3).2 T (sumVal_evalC pv wf sm) pre no
  have ea := BeamcProofs.CertCheck.DenoteEval.denote_eval pv Wa.den Wa.tree
  have eb := BeamcProofs.CertCheck.DenoteEval.denote_eval pv Wb.den Wb.tree
  refine ⟨grows_trans g1 (grows_trans g2 g3), Wa, Wb, ?_⟩
  have : evalC (wArena T) E ρ (Reads.ofState m) r.val =
      BeamcProofs.Sim.aluVal aop (m.regs d.val) (m.regs s.val) := by
    rw [hval, aluW_eq, ← ea, ← eb]
  unfold EW at Wr
  rw [this] at Wr
  exact Wr

theorem one_op_mulOvf {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst src : U8} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MulOvf dst src) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ a ar1 b ar2 r ar3 fl, mach_verify.segprod.reg p ar dst sp = ok (a, ar1) ∧
      mach_verify.segprod.reg p ar1 src sp = ok (b, ar2) ∧
      ssa_sym.sym.Arena.alu ar2 .Mul a b = ok (r, ar3) ∧
      ssa_sym.sym.Arena.intern ar3 (.Mul a b) = ok (fl, ar') ∧
      dst ≠ p.ri.sp ∧ dst ≠ p.ri.ctx ∧ kind = .Float ∧
      ws.val = [{ loc := .Reg (UScalar.cast .U32 dst), val := r },
        { loc := .Flags, val := fl }] ∧
      p' = p ∧ sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨a, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨b, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, ar3⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨fl, ar4⟩, h4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rr, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rr with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
    obtain ⟨hs, hc, rfl⟩ := BeamcProofs.CertCheck.SegprodData.reg_write_ok hw
    exact ⟨a, ar1, b, ar2, r, ar3, fl, h1, h2, h3, h4, hs, hc, rfl, two_ok hv1, rfl, rfl⟩

theorem seg_none_val : (opt_verify.seg.NONE).val = noneIdx := by
  simp [opt_verify.seg.NONE, noneIdx, core.num.U32.MAX, U32.rMax]

theorem pin_mulOvf {p : mach_verify.segprod.Prod} {E : WEnv} {m : BeamcProofs.Sim.MState} {d : I64}
    {r s : U8} (hs : r ≠ p.ri.sp) (hc : r ≠ p.ri.ctx) (pin : PinInv p E m d) :
    PinInv p E ((m.mulOvf r.val s.val).adv) d := by
  have hs' : p.ri.sp.val ≠ r.val := fun e => hs (UScalar.eq_of_val_eq e.symm)
  have hc' : p.ri.ctx.val ≠ r.val := fun e => hc (UScalar.eq_of_val_eq e.symm)
  refine ⟨?_, ?_⟩
  · show Function.update m.regs r.val _ p.ri.ctx.val = E.ctx
    rw [Function.update_of_ne hc']; exact pin.1
  · show Function.update m.regs r.val _ p.ri.sp.val = E.spEntry + d.bv
    rw [Function.update_of_ne hs']; exact pin.2

/-- **T1b `MulOvf dst src`**: the product, the flags clobbered. -/
theorem e2_mulOvf {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst src : U8} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MulOvf dst src) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hop : ops[m.pc]? = some (.MulOvf dst src)) (st : BeamcProofs.Sim.MachStep ops m m')
    (pin : PinInv p E m sp) :
    kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp := by
  obtain ⟨a, ar1, b, ar2, r, ar3, fl, h1, h2, h3, h4, hs, hc, rfl, hws, rfl, rfl⟩ := one_op_mulOvf h
  have g4 := BeamcProofs.CertCheck.AddSound.intern_grows h4
  obtain ⟨-, Wa, Wb, Wr⟩ := alu_writes h1 h2 h3 c (g4.1.trans pre) (ovf_of_grows g4 no) pin
  have hmul : (wArena T)[fl.val]? = some (.Mul a b) :=
    w_node (BeamcProofs.CertCheck.AddSound.intern_node h4 pre no).1 (by simp [decodeLeaf])
  have hpost := BeamcProofs.RouteB.Checker.MachStepEffect.mulOvf_post hop st
  have eff : StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m')
      [{ loc := .Reg (UScalar.cast .U32 dst), val := r }, { loc := .Flags, val := fl }] :=
    BeamcProofs.RouteB.Checker.MachStepEffect.StepEffect.regFlags Wr
      (by rw [hpost]; simp [BeamcProofs.Sim.MState.mulOvf, BeamcProofs.Sim.MState.adv,
        BeamcProofs.Sim.MState.set, BeamcProofs.Sim.aluVal, cast32_val dst])
      (fun _ => .mul hmul Wa.den Wb.den (by rw [hpost]; rfl) (by rw [hpost]; rfl)
        (by rw [hpost]; rfl))
      (by rw [hpost]; rfl)
  refine ⟨rfl, by rw [hws]; exact eff, by rw [hpost]; rfl, ?_, rfl, rfl⟩
  rw [hpost]
  exact pin_mulOvf hs hc pin

theorem one_op_cmpRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {a b : U8} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRR a b) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ x ar1 y ar2 fl, mach_verify.segprod.reg p ar a sp = ok (x, ar1) ∧
      mach_verify.segprod.reg p ar1 b sp = ok (y, ar2) ∧
      ssa_sym.sym.Arena.intern ar2 (.Sub x y) = ok (fl, ar') ∧ kind = .Float ∧
      ws.val = [{ loc := .Flags, val := fl }] ∧ p' = p ∧ sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨x, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨y, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨fl, ar3⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
  exact ⟨x, ar1, y, ar2, fl, h1, h2, h3, rfl, BeamcProofs.CertCheck.SegprodData.one_ok hv1, rfl, rfl⟩

/-- **T1b `CmpRR a b`**: the flags of `a - b`. -/
theorem e2_cmpRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {a b : U8} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRR a b) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hop : ops[m.pc]? = some (.CmpRR a b)) (st : BeamcProofs.Sim.MachStep ops m m')
    (pin : PinInv p E m sp) :
    kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp := by
  obtain ⟨x, ar1, y, ar2, fl, h1, h2, h3, rfl, hws, rfl, rfl⟩ := one_op_cmpRR h
  obtain ⟨wf, sm, pv⟩ := c
  have g3 := BeamcProofs.CertCheck.AddSound.intern_grows h3
  have g2 := (reg_writes h2).1
  have p2 : ar2.nodes.val <+: T.nodes.val := g3.1.trans pre
  have p1 : ar1.nodes.val <+: T.nodes.val := g2.1.trans p2
  have no2 := ovf_of_grows g3 no
  have no1 := ovf_of_grows g2 no2
  have Wx := (reg_writes h1).2 T wf p1 no1 sm E ρ m pv pin
  have Wy := (reg_writes h2).2 T wf p2 no2 sm E ρ m pv pin
  have hn := (BeamcProofs.CertCheck.AddSound.intern_node h3 pre no).1
  obtain ⟨eff, hpc⟩ := BeamcProofs.RouteB.Checker.MachStepEffect.cmpRR_effect hop st
    (by simpa [ofExtracted] using w_node hn (by simp [decodeLeaf])) Wx.den Wy.den
  refine ⟨rfl, by rw [hws]; exact eff, hpc, ?_, rfl, rfl⟩
  rw [BeamcProofs.RouteB.Checker.MachStepEffect.cmpRR_post hop st]
  exact pin_regs rfl pin

theorem one_op_movRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst : U8} {imm : U64} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRI dst imm) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ v, ssa_sym.sym.Arena.imm ar imm = ok (v, ar') ∧ dst ≠ p.ri.sp ∧ dst ≠ p.ri.ctx ∧
      kind = .Float ∧ ws.val = [{ loc := .Reg (UScalar.cast .U32 dst), val := v }] ∧
      p' = p ∧ sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨v, ar1⟩, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
    obtain ⟨hs, hc, rfl⟩ := BeamcProofs.CertCheck.SegprodData.reg_write_ok hw
    exact ⟨v, hv, hs, hc, rfl, BeamcProofs.CertCheck.SegprodData.one_ok hv1, rfl, rfl⟩

/-- **T1a `MovRI dst imm`**. -/
theorem e2_movRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst : U8} {imm : U64} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRI dst imm) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hop : ops[m.pc]? = some (.MovRI dst imm)) (st : BeamcProofs.Sim.MachStep ops m m')
    (pin : PinInv p E m sp) :
    kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp := by
  obtain ⟨v, hv, hs, hc, rfl, hws, rfl, rfl⟩ := one_op_movRI h
  obtain ⟨wf, sm, pv⟩ := c
  unfold ssa_sym.sym.Arena.imm at hv
  have hn := (BeamcProofs.CertCheck.AddSound.intern_node hv pre no).1
  have hw := w_imm hn
  have W := BeamcProofs.RouteB.Checker.MachStepEffect.Writes.imm (E := E) (R := Reads.ofState m)
    (ne_none_of_lt (List.getElem?_eq_some_iff.mp hn).1 sm) hw
  rw [BeamcProofs.CertCheck.PathValBridge.ofNat_val] at W
  obtain ⟨eff, hpc⟩ := BeamcProofs.RouteB.Checker.MachStepEffect.movRI_effect hop st
    (r := UScalar.cast .U32 dst) (cast32_val dst) W
  refine ⟨rfl, by rw [hws]; exact eff, hpc, ?_, rfl, rfl⟩
  rw [BeamcProofs.RouteB.Checker.MachStepEffect.movRI_post hop st]
  exact pin_set hs hc pin

/-! ## Addresses (`addr`): Lea / Store / Load -/

theorem imm_cast_bv {off : I32} {i : I64} {i1 : U64} (hi : lift (IScalar.cast .I64 off) = ok i)
    (hi1 : lift (IScalar.hcast .U64 i) = ok i1) : U64.bv i1 = off.bv.signExtend 64 := by
  have e1 : i = IScalar.cast .I64 off := (Result.ok_injective hi).symm
  have e2 : i1 = IScalar.hcast .U64 i := (Result.ok_injective hi1).symm
  subst e1 e2
  rw [hcast_u64_bv]
  exact IScalar.cast_bv_eq .I64 off

/-- **`addr base off`**: the node is written with `base`'s register plus the sign-extended
offset (the machine's `MState.addr`). -/
theorem addr_writes {p : mach_verify.segprod.Prod} {ar ar' : XA} {base : U8} {off : I32} {sp : I64}
    {x : U32} (h : mach_verify.segprod.addr p ar base off sp = ok (x, ar')) :
    BeamcProofs.CertCheck.AddSound.Grows ar ar' ∧
    ∀ (E : WEnv) (ρ : Nat → BitVec 64) (T : XA), CS E ρ T → ar'.nodes.val <+: T.nodes.val →
      ar'.overflow = false → ∀ m : BeamcProofs.Sim.MState, PinInv p E m sp →
        Writes (wArena T) E (Reads.ofState m) x (m.regs base.val + off.bv.signExtend 64) := by
  unfold mach_verify.segprod.addr at h
  obtain ⟨⟨b, ar1⟩, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  have gb := (reg_writes hb).1
  split at h
  · rename_i hoff
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨gb, fun E ρ T c pre no m pin => ?_⟩
    obtain ⟨wf, sm, pv⟩ := c
    have W := (reg_writes hb).2 T wf pre no sm E ρ m pv pin
    subst hoff
    simpa using W
  · obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨k, ar2⟩, hk, h⟩ := (bind_eq_ok _ _ _).mp h
    have gk := BeamcProofs.CertCheck.AddSound.imm_grows hk
    have ga := (BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) h)
    have ga' : BeamcProofs.CertCheck.AddSound.Grows ar2 ar' := ⟨ga.1, ga.2.1⟩
    refine ⟨grows_trans gb (grows_trans gk ga'), fun E ρ T c pre no m pin => ?_⟩
    obtain ⟨wf, sm, pv⟩ := c
    have p2 : ar2.nodes.val <+: T.nodes.val := ga'.1.trans pre
    have p1 : ar1.nodes.val <+: T.nodes.val := gk.1.trans p2
    have no2 := ovf_of_grows ga' no
    have no1 := ovf_of_grows gk no2
    have Wb := (reg_writes hb).2 T wf p1 no1 sm E ρ m pv pin
    have kAt : ∀ T' : XA, ar2.nodes.val <+: T'.nodes.val → ar2.overflow = false →
        T'.nodes.val[k.val]? = some (.Imm i1) := by
      intro T' pre' no'
      unfold ssa_sym.sym.Arena.imm at hk
      exact (BeamcProofs.CertCheck.AddSound.intern_node hk pre' no').1
    have hr : ∀ t : U32, (Reaches (wArena ar2) b.val t.val ∨ Reaches (wArena ar2) k.val t.val) →
        Later (CS E ρ) (EW E ρ (Reads.ofState m)) ar2 t := by
      intro t ht T' c' pre' no'
      rcases ht with ht | ht
      · exact reg_reach_ew hb c' (gk.1.trans pre') (ovf_of_grows gk no') pin t
          (Reaches.of_prefix (BeamcProofs.CertCheck.Coh.wArena_prefix pre') ht)
      · obtain ⟨wf', sm', pv'⟩ := c'
        have hk2 := w_imm (kAt ar2 (List.prefix_refl _) no')
        have e' : t = k := UScalar.eq_of_val_eq (reaches_leaf hk2 (by simp [kidsW]) ht)
        subst e'
        have hkT := kAt T' pre' no'
        exact writes_evalC pv' (BeamcProofs.RouteB.Checker.MachStepEffect.Writes.imm (E := E)
          (R := Reads.ofState m) (ne_none_of_lt (List.getElem?_eq_some_iff.mp hkT).1 sm') (w_imm hkT))
    have Wx : EW E ρ (Reads.ofState m) T x :=
      (add_reach (ew_closed E ρ _) hr h).2 T ⟨wf, sm, pv⟩ pre no
    have hval := ga.2.2
    have hv := (BeamcProofs.CertCheck.AddSound.add_sound (ρ := evalC (wArena T) E ρ (Reads.ofState m)) h).2.2
      T (sumVal_evalC pv wf sm) pre no
    have eb := BeamcProofs.CertCheck.DenoteEval.denote_eval pv Wb.den Wb.tree
    have hkT := w_imm (kAt T p2 no2)
    have ek : evalC (wArena T) E ρ (Reads.ofState m) k.val = U64.bv i1 := by
      rw [evalC_node wf hkT (by simp [isValueNode])]
      simp only [evalNode]
      rw [pv.imm _ _ hkT, BeamcProofs.CertCheck.PathValBridge.ofNat_val]
    have : evalC (wArena T) E ρ (Reads.ofState m) x.val = m.regs base.val + off.bv.signExtend 64 := by
      rw [hv, ← eb, ek, imm_cast_bv hi hi1]
      simp [BeamcProofs.CertCheck.AddSound.sgn]
    unfold EW at Wx
    rw [this] at Wx
    exact Wx

theorem one_op_lea {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst base : U8} {off : I32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Lea dst base off) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ a, mach_verify.segprod.addr p ar base off sp = ok (a, ar') ∧ dst ≠ p.ri.sp ∧ dst ≠ p.ri.ctx ∧
      kind = .Float ∧ ws.val = [{ loc := .Reg (UScalar.cast .U32 dst), val := a }] ∧
      p' = p ∧ sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨a, ar1⟩, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
    obtain ⟨hs, hc, rfl⟩ := BeamcProofs.CertCheck.SegprodData.reg_write_ok hw
    exact ⟨a, ha, hs, hc, rfl, BeamcProofs.CertCheck.SegprodData.one_ok hv1, rfl, rfl⟩

/-- **T1a `Lea dst base off`**. -/
theorem e2_lea {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst base : U8} {off : I32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Lea dst base off) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hop : ops[m.pc]? = some (.Lea dst base off)) (st : BeamcProofs.Sim.MachStep ops m m')
    (pin : PinInv p E m sp) :
    kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp := by
  obtain ⟨a, ha, hs, hc, rfl, hws, rfl, rfl⟩ := one_op_lea h
  have W := (addr_writes ha).2 E ρ T c pre no m pin
  obtain ⟨eff, hpc⟩ := BeamcProofs.RouteB.Checker.MachStepEffect.lea_effect hop st
    (r := UScalar.cast .U32 dst) (cast32_val dst) W
  refine ⟨rfl, by rw [hws]; exact eff, hpc, ?_, rfl, rfl⟩
  rw [BeamcProofs.RouteB.Checker.MachStepEffect.lea_post hop st]
  exact pin_set hs hc pin

theorem one_op_store {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {src base : U8} {off : I32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Store src base off) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ a ar1 v, mach_verify.segprod.addr p ar base off sp = ok (a, ar1) ∧
      mach_verify.segprod.reg p ar1 src sp = ok (v, ar') ∧
      kind = .Float ∧ ws.val = [{ loc := .Mem a 8#u8, val := v }] ∧ p' = p ∧ sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨a, ar1⟩, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨v, ar2⟩, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
  exact ⟨a, ar1, v, ha, hv, rfl, BeamcProofs.CertCheck.SegprodData.one_ok hv1, rfl, rfl⟩

/-- **T1a `Store src base off`**: one 8-byte store. -/
theorem e2_store {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {src base : U8} {off : I32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Store src base off) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hop : ops[m.pc]? = some (.Store src base off)) (st : BeamcProofs.Sim.MachStep ops m m')
    (pin : PinInv p E m sp) :
    kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp := by
  obtain ⟨a, ar1, v, ha, hv, rfl, hws, rfl, rfl⟩ := one_op_store h
  have gv := (reg_writes hv).1
  obtain ⟨wf, sm, pv⟩ := c
  have Wa := (addr_writes ha).2 E ρ T ⟨wf, sm, pv⟩ (gv.1.trans pre) (ovf_of_grows gv no) m pin
  have Wv := (reg_writes hv).2 T wf pre no sm E ρ m pv pin
  obtain ⟨eff, hpc⟩ := BeamcProofs.RouteB.Checker.MachStepEffect.store_effect hop st Wa Wv
  refine ⟨rfl, by rw [hws]; exact eff, hpc, ?_, rfl, rfl⟩
  rw [BeamcProofs.RouteB.Checker.MachStepEffect.store_post hop st]
  exact pin_regs rfl pin

/-! ## Load, CmpRI -/

/-- `in_mem a 8` decodes as the 8-byte memory read leaf. -/
theorem in_mem8_w {T : XA} {x : Nat} {a : U32} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (hin : certcheck_mach.in_mem a 8#u8 = ok n) (h : T.nodes.val[x]? = some n) :
    (wArena T)[x]? = some (.InMem a ⟨BitVec.ofNat 8 8⟩) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := BeamcProofs.CertCheck.LeafDecode.consts
  unfold certcheck_mach.in_mem at hin
  obtain ⟨j, hj, hin⟩ := (bind_eq_ok _ _ _).mp hin
  obtain ⟨k, hk, hin⟩ := (bind_eq_ok _ _ _).mp hin
  have e := (Result.ok_injective hin).symm
  subst e
  rw [c3] at hk
  have hjv : j.val = 8 := by
    have e := (Result.ok_injective hj).symm
    rw [e]; rfl
  have kv := add_val32 hk
  have l3 : (506462208#u32).val = 506462208 := rfl
  have hkv : k.val = 506462216 := by rw [kv, hjv, l3]
  rw [BeamcProofs.CertCheck.PathValBridge.w_of h]
  simp only [ofExtractedLeaf, decodeLeaf, c5]
  rw [if_neg (by simp [hkv]), if_neg (by simp [hkv]), if_pos (by simp [hkv])]
  simp [hkv]

theorem one_op_load {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst base : U8} {off : I32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Load dst base off) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ a ar1 n v, mach_verify.segprod.addr p ar base off sp = ok (a, ar1) ∧
      certcheck_mach.in_mem a 8#u8 = ok n ∧ ssa_sym.sym.Arena.intern ar1 n = ok (v, ar') ∧
      dst ≠ p.ri.sp ∧ dst ≠ p.ri.ctx ∧
      kind = .Float ∧ ws.val = [{ loc := .Reg (UScalar.cast .U32 dst), val := v }] ∧
      p' = p ∧ sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨a, ar1⟩, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨v, ar2⟩, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
    obtain ⟨hs, hc, rfl⟩ := BeamcProofs.CertCheck.SegprodData.reg_write_ok hw
    exact ⟨a, ar1, n, v, ha, hn, hv, hs, hc, rfl, BeamcProofs.CertCheck.SegprodData.one_ok hv1,
      rfl, rfl⟩

/-- **T1a `Load dst base off`**: the 8-byte read at the address. -/
theorem e2_load {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst base : U8} {off : I32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Load dst base off) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hop : ops[m.pc]? = some (.Load dst base off)) (st : BeamcProofs.Sim.MachStep ops m m')
    (pin : PinInv p E m sp) :
    kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp := by
  obtain ⟨a, ar1, n, v, ha, hn, hv, hs, hc, rfl, hws, rfl, rfl⟩ := one_op_load h
  have gv := BeamcProofs.CertCheck.AddSound.intern_grows hv
  obtain ⟨wf, sm, pv⟩ := c
  have Wa := (addr_writes ha).2 E ρ T ⟨wf, sm, pv⟩ (gv.1.trans pre) (ovf_of_grows gv no) m pin
  have hnode := (BeamcProofs.CertCheck.AddSound.intern_node hv pre no).1
  have hw := in_mem8_w hn hnode
  have lt : a.val < v.val := wf _ _ hw
  have W := BeamcProofs.RouteB.Checker.MachStepEffect.Writes.inMem
    (ne_none_of_lt (List.getElem?_eq_some_iff.mp hnode).1 sm) hw lt
    (by right; right; right; rfl) Wa
  have W' : Writes (wArena T) E (Reads.ofState m) v
      (m.mem.read64 (m.addr base.val off)) := by
    have h8 : ((⟨BitVec.ofNat 8 8⟩ : U8) : Nat) = 8 := rfl
    rw [h8] at W
    simpa [BeamcProofs.Sim.Memory.readSized, BeamcProofs.Sim.MState.addr] using W
  obtain ⟨eff, hpc⟩ := BeamcProofs.RouteB.Checker.MachStepEffect.load_effect hop st
    (r := UScalar.cast .U32 dst) (cast32_val dst) W'
  refine ⟨rfl, by rw [hws]; exact eff, hpc, ?_, rfl, rfl⟩
  rw [BeamcProofs.RouteB.Checker.MachStepEffect.load_post hop st]
  exact pin_set hs hc pin

/-! ## Immediate operands: CmpRI, AluRI -/

/-- An `imm` node is written with its word (and reaches only itself). -/
theorem imm_writes {ar ar' : XA} {c : U64} {k : U32} (hk : ssa_sym.sym.Arena.imm ar c = ok (k, ar'))
    {E : WEnv} {ρ : Nat → BitVec 64} {R : Reads} {T : XA} (cs : CS E ρ T)
    (pre : ar'.nodes.val <+: T.nodes.val) (no : ar'.overflow = false) :
    Writes (wArena T) E R k (U64.bv c) ∧
      ∀ t : U32, Reaches (wArena T) k.val t.val → EW E ρ R T t := by
  obtain ⟨wf, sm, pv⟩ := cs
  unfold ssa_sym.sym.Arena.imm at hk
  have hn := (BeamcProofs.CertCheck.AddSound.intern_node hk pre no).1
  have hw := w_imm hn
  have W := BeamcProofs.RouteB.Checker.MachStepEffect.Writes.imm (E := E) (R := R)
    (ne_none_of_lt (List.getElem?_eq_some_iff.mp hn).1 sm) hw
  rw [BeamcProofs.CertCheck.PathValBridge.ofNat_val] at W
  refine ⟨W, fun t ht => ?_⟩
  have e' : t = k := UScalar.eq_of_val_eq (reaches_leaf hw (by simp [kidsW]) ht)
  subst e'
  exact writes_evalC pv W

/-- The `alu` node over two written operands whose reaches are written. -/
theorem alu_core {ar2 ar3 : XA} {a b r : U32} {aop : beamc_core.mach.AluOp}
    (h3 : ssa_sym.sym.Arena.alu ar2 aop a b = ok (r, ar3))
    {E : WEnv} {ρ : Nat → BitVec 64} {R : Reads} {T : XA} (c : CS E ρ T)
    (pre : ar3.nodes.val <+: T.nodes.val) (no : ar3.overflow = false)
    (hr : ∀ t : U32, (Reaches (wArena ar2) a.val t.val ∨ Reaches (wArena ar2) b.val t.val) →
      Later (CS E ρ) (EW E ρ R) ar2 t)
    {wa wb : BitVec 64} (Wa : Writes (wArena T) E R a wa) (Wb : Writes (wArena T) E R b wb) :
    Writes (wArena T) E R r (BeamcProofs.Sim.aluVal aop wa wb) := by
  obtain ⟨wf, sm, pv⟩ := c
  have Wr : EW E ρ R T r := (alu_reach (ew_closed E ρ R) (ew_bin E ρ R) hr h3).2 T ⟨wf, sm, pv⟩ pre no
  have hval := (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := evalC (wArena T) E ρ R) h3).2 T
    (sumVal_evalC pv wf sm) pre no
  have ea := BeamcProofs.CertCheck.DenoteEval.denote_eval pv Wa.den Wa.tree
  have eb := BeamcProofs.CertCheck.DenoteEval.denote_eval pv Wb.den Wb.tree
  have : evalC (wArena T) E ρ R r.val = BeamcProofs.Sim.aluVal aop wa wb := by
    rw [hval, aluW_eq, ← ea, ← eb]
  unfold EW at Wr
  rw [this] at Wr
  exact Wr

/-- The flags node `flags_of` builds over written operands and result. -/
theorem flags_of_node {ar3 ar4 : XA} {a b r fl : U32} {aop : beamc_core.mach.AluOp}
    (h4 : mach_verify.segprod.flags_of ar3 aop a b r = ok (fl, ar4))
    {E : WEnv} {R : Reads} {T : XA} (pre : ar4.nodes.val <+: T.nodes.val) (no : ar4.overflow = false)
    {wa wb : BitVec 64} (Wa : Writes (wArena T) E R a wa) (Wb : Writes (wArena T) E R b wb)
    (Wr : Writes (wArena T) E R r (BeamcProofs.Sim.aluVal aop wa wb)) :
    BeamcProofs.CertCheck.AddSound.Grows ar3 ar4 ∧
      BeamcProofs.RouteB.Checker.MachStepEffect.AluFlagsNode (wArena T) E R aop wa wb fl := by
  unfold mach_verify.segprod.flags_of at h4
  cases aop
  · have hn := (BeamcProofs.CertCheck.AddSound.intern_node h4 pre no).1
    exact ⟨BeamcProofs.CertCheck.AddSound.intern_grows h4,
      a, b, by simpa [ofExtracted] using w_node hn (by simp [decodeLeaf]), Wa.den, Wb.den⟩
  · have hn := (BeamcProofs.CertCheck.AddSound.intern_node h4 pre no).1
    exact ⟨BeamcProofs.CertCheck.AddSound.intern_grows h4,
      a, b, by simpa [ofExtracted] using w_node hn (by simp [decodeLeaf]), Wa.den, Wb.den⟩
  all_goals first
    | (have e := Result.ok_injective h4; simp only [Prod.mk.injEq] at e
       obtain ⟨rfl, rfl⟩ := e
       exact ⟨grows_refl' _, seg_none_val⟩)
    | (obtain ⟨⟨z, ar5⟩, hz, h4⟩ := (bind_eq_ok _ _ _).mp h4
       have hn := (BeamcProofs.CertCheck.AddSound.intern_node h4 pre no).1
       have g5 := BeamcProofs.CertCheck.AddSound.intern_grows h4
       have gz := BeamcProofs.CertCheck.AddSound.imm_grows hz
       unfold ssa_sym.sym.Arena.imm at hz
       have hzn := (BeamcProofs.CertCheck.AddSound.intern_node hz (g5.1.trans pre)
         (ovf_of_grows g5 no)).1
       exact ⟨grows_trans gz g5, r, z, 0#u64,
         by simpa [ofExtracted] using w_node hn (by simp [decodeLeaf]), Wr.den, w_imm hzn, rfl⟩)

theorem one_op_cmpRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {a : U8} {imm : I32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRI a imm) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ x ar1 i i1 y ar2 fl, mach_verify.segprod.reg p ar a sp = ok (x, ar1) ∧
      lift (IScalar.cast .I64 imm) = ok i ∧ lift (IScalar.hcast .U64 i) = ok i1 ∧
      ssa_sym.sym.Arena.imm ar1 i1 = ok (y, ar2) ∧
      ssa_sym.sym.Arena.intern ar2 (.Sub x y) = ok (fl, ar') ∧ kind = .Float ∧
      ws.val = [{ loc := .Flags, val := fl }] ∧ p' = p ∧ sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · -- after the packed resolver: absorbed (`Goto`), or the plain compare
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp at e
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp at e
      · obtain ⟨⟨x, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨y, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨fl, ar3⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
        exact ⟨x, ar1, i, i1, y, ar2, fl, h1, hi, hi1, h2, h3, rfl,
          BeamcProofs.CertCheck.SegprodData.one_ok hv1, rfl, rfl⟩
  · obtain ⟨⟨x, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨y, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨fl, ar3⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
    exact ⟨x, ar1, i, i1, y, ar2, fl, h1, hi, hi1, h2, h3, rfl,
      BeamcProofs.CertCheck.SegprodData.one_ok hv1, rfl, rfl⟩

/-- **T1b `CmpRI a imm`**: the flags of `a - sext(imm)`. -/
theorem e2_cmpRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {a : U8} {imm : I32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRI a imm) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hop : ops[m.pc]? = some (.CmpRI a imm)) (st : BeamcProofs.Sim.MachStep ops m m')
    (pin : PinInv p E m sp) :
    kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp := by
  obtain ⟨x, ar1, i, i1, y, ar2, fl, h1, hi, hi1, h2, h3, rfl, hws, rfl, rfl⟩ := one_op_cmpRI h
  have g3 := BeamcProofs.CertCheck.AddSound.intern_grows h3
  have g2 := BeamcProofs.CertCheck.AddSound.imm_grows h2
  have p2 : ar2.nodes.val <+: T.nodes.val := g3.1.trans pre
  have p1 : ar1.nodes.val <+: T.nodes.val := g2.1.trans p2
  have no2 := ovf_of_grows g3 no
  have no1 := ovf_of_grows g2 no2
  obtain ⟨wf, sm, pv⟩ := c
  have Wx := (reg_writes h1).2 T wf p1 no1 sm E ρ m pv pin
  obtain ⟨Wy, -⟩ := imm_writes (R := Reads.ofState m) h2 ⟨wf, sm, pv⟩ p2 no2
  rw [imm_cast_bv hi hi1] at Wy
  have hn := (BeamcProofs.CertCheck.AddSound.intern_node h3 pre no).1
  obtain ⟨eff, hpc⟩ := BeamcProofs.RouteB.Checker.MachStepEffect.cmpRI_effect hop st
    (by simpa [ofExtracted] using w_node hn (by simp [decodeLeaf])) Wx.den Wy.den
  refine ⟨rfl, by rw [hws]; exact eff, hpc, ?_, rfl, rfl⟩
  rw [BeamcProofs.RouteB.Checker.MachStepEffect.cmpRI_post hop st]
  exact pin_regs rfl pin

theorem one_op_aluRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {aop : beamc_core.mach.AluOp} {dst : U8} {imm : I32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRI aop dst imm) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ a ar1 i i1 b ar2 r ar3 fl, mach_verify.segprod.reg p ar dst sp = ok (a, ar1) ∧
      lift (IScalar.cast .I64 imm) = ok i ∧ lift (IScalar.hcast .U64 i) = ok i1 ∧
      ssa_sym.sym.Arena.imm ar1 i1 = ok (b, ar2) ∧
      ssa_sym.sym.Arena.alu ar2 aop a b = ok (r, ar3) ∧
      mach_verify.segprod.flags_of ar3 aop a b r = ok (fl, ar') ∧
      dst ≠ p.ri.sp ∧ dst ≠ p.ri.ctx ∧ kind = .Float ∧
      ws.val = [{ loc := .Reg (UScalar.cast .U32 dst), val := r }, { loc := .Flags, val := fl }] ∧
      p' = p ∧ sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  by_cases hd : dst = p.ri.sp
  · simp only [hd, ↓reduceIte] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, -⟩ := e
    cases e1
  simp only [hd, ↓reduceIte] at h
  obtain ⟨⟨a, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨b, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, ar3⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨fl, ar4⟩, h4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rr, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rr with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
    obtain ⟨hs, hc, rfl⟩ := BeamcProofs.CertCheck.SegprodData.reg_write_ok hw
    exact ⟨a, ar1, i, i1, b, ar2, r, ar3, fl, h1, hi, hi1, h2, h3, h4, hs, hc, rfl, two_ok hv1,
      rfl, rfl⟩

/-- **T1b `AluRI op dst imm`** (x86's `logicFlags`). -/
theorem e2_aluRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {aop : beamc_core.mach.AluOp} {dst : U8} {imm : I32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRI aop dst imm) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hop : ops[m.pc]? = some (.AluRI aop dst imm)) (st : BeamcProofs.Sim.MachStep ops m m')
    (hl : m.env.logicFlags = true) (pin : PinInv p E m sp) :
    kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp := by
  obtain ⟨a, ar1, i, i1, b, ar2, r, ar3, fl, h1, hi, hi1, h2, h3, h4, hs, hc, rfl, hws, rfl, rfl⟩ :=
    one_op_aluRI h
  have g4 : BeamcProofs.CertCheck.AddSound.Grows ar3 ar' := by
    unfold mach_verify.segprod.flags_of at h4
    cases aop
    · exact BeamcProofs.CertCheck.AddSound.intern_grows h4
    · exact BeamcProofs.CertCheck.AddSound.intern_grows h4
    all_goals first
      | (have e := Result.ok_injective h4; simp only [Prod.mk.injEq] at e; rw [← e.2]
         exact grows_refl' _)
      | (obtain ⟨⟨z, ar5⟩, hz, h4⟩ := (bind_eq_ok _ _ _).mp h4
         exact grows_trans (BeamcProofs.CertCheck.AddSound.imm_grows hz)
           (BeamcProofs.CertCheck.AddSound.intern_grows h4))
  have g3 := (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := fun _ => 0) h3).1
  have g2 := BeamcProofs.CertCheck.AddSound.imm_grows h2
  have p3 : ar3.nodes.val <+: T.nodes.val := g4.1.trans pre
  have p2 : ar2.nodes.val <+: T.nodes.val := g3.1.trans p3
  have p1 : ar1.nodes.val <+: T.nodes.val := g2.1.trans p2
  have no3 := ovf_of_grows g4 no
  have no2 := ovf_of_grows g3 no3
  have no1 := ovf_of_grows g2 no2
  obtain ⟨wf, sm, pv⟩ := c
  have Wa := (reg_writes h1).2 T wf p1 no1 sm E ρ m pv pin
  obtain ⟨Wb, -⟩ := imm_writes (R := Reads.ofState m) h2 ⟨wf, sm, pv⟩ p2 no2
  rw [imm_cast_bv hi hi1] at Wb
  have hr : ∀ t : U32, (Reaches (wArena ar2) a.val t.val ∨ Reaches (wArena ar2) b.val t.val) →
      Later (CS E ρ) (EW E ρ (Reads.ofState m)) ar2 t := by
    intro t ht T' c' pre' no'
    rcases ht with ht | ht
    · exact reg_reach_ew h1 c' (g2.1.trans pre') (ovf_of_grows g2 no') pin t
        (Reaches.of_prefix (BeamcProofs.CertCheck.Coh.wArena_prefix pre') ht)
    · exact (imm_writes h2 c' pre' no').2 t
        (Reaches.of_prefix (BeamcProofs.CertCheck.Coh.wArena_prefix pre') ht)
  have Wr := alu_core h3 ⟨wf, sm, pv⟩ p3 no3 hr Wa Wb
  obtain ⟨-, hf⟩ := flags_of_node h4 pre no Wa Wb Wr
  obtain ⟨eff, hpc⟩ := BeamcProofs.RouteB.Checker.MachStepEffect.aluRI_effect hop st hl
    (r := UScalar.cast .U32 dst) (cast32_val dst) Wr hf
  refine ⟨rfl, by rw [hws]; exact eff, hpc, ?_, rfl, rfl⟩
  rw [BeamcProofs.RouteB.Checker.MachStepEffect.aluRI_post hop st]
  exact pin_alu hs hc pin


/-! ## SetCC -/

theorem cond_code_ok {c : beamc_core.mach.Cond} {i : U8} (h : ssa_sym.sym.cond_code c = ok i) :
    condOfCode i.val = some c ∧ (c ≠ .MulOvf → c ≠ .Unord → c ≠ .Ord → i.val ≤ 11) := by
  cases c <;> simp only [ssa_sym.sym.cond_code] at h <;> have e := (Result.ok_injective h).symm <;>
    subst e <;> refine ⟨rfl, ?_⟩ <;> intros <;> first | decide | (exfalso; simp_all)

theorem flags_w {T : XA} {x : Nat}
    (h : T.nodes.val[x]? = some BeamcProofs.CertCheck.Rebuild.flagsNode) :
    (wArena T)[x]? = some .InFlags := by
  have := (BeamcProofs.CertCheck.Rebuild.flags_leaf_iff T x).mpr h
  cases hw : (wArena T)[x]? with
  | none => rw [hw] at this; simp [isFlagsLeaf] at this
  | some w => rw [hw] at this; cases w <;> simp_all [isFlagsLeaf]

theorem one_op_setCC {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {cond : beamc_core.mach.Cond} {dst : U8} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.SetCC cond dst) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ f ar1 i c, ssa_sym.sym.Arena.intern ar BeamcProofs.CertCheck.Rebuild.flagsNode = ok (f, ar1) ∧
      ssa_sym.sym.cond_code cond = ok i ∧
      ssa_sym.sym.Arena.intern ar1 (.SetCC i f f) = ok (c, ar') ∧
      dst ≠ p.ri.sp ∧ dst ≠ p.ri.ctx ∧ kind = .Float ∧
      ws.val = [{ loc := .Reg (UScalar.cast .U32 dst), val := c }] ∧ p' = p ∧ sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · simp at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [BeamcProofs.CertCheck.Rebuild.in_flags_eq] at hn
  have en := (Result.ok_injective hn).symm
  subst en
  obtain ⟨⟨f, ar1⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨c, ar2⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
    obtain ⟨hs, hcc, rfl⟩ := BeamcProofs.CertCheck.SegprodData.reg_write_ok hw
    exact ⟨f, ar1, i, c, hf, hi, hc, hs, hcc, rfl, BeamcProofs.CertCheck.SegprodData.one_ok hv1,
      rfl, rfl⟩

/-- **T1b `SetCC cond dst`** (a condition code the machine-tree check admits: not `MulOvf`,
`Unord`, `Ord`). -/
theorem e2_setCC {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {cond : beamc_core.mach.Cond} {dst : U8} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.SetCC cond dst) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    (hcode : cond ≠ .MulOvf ∧ cond ≠ .Unord ∧ cond ≠ .Ord)
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (cs : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hop : ops[m.pc]? = some (.SetCC cond dst)) (st : BeamcProofs.Sim.MachStep ops m m')
    (pin : PinInv p E m sp) :
    kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp := by
  obtain ⟨f, ar1, i, c, hf, hi, hc, hs, hcc, rfl, hws, rfl, rfl⟩ := one_op_setCC h
  obtain ⟨wf, sm, pv⟩ := cs
  have gc := BeamcProofs.CertCheck.AddSound.intern_grows hc
  have hcn := (BeamcProofs.CertCheck.AddSound.intern_node hc pre no).1
  have hfn := (BeamcProofs.CertCheck.AddSound.intern_node hf (gc.1.trans pre)
    (ovf_of_grows gc no)).1
  have hwf := flags_w hfn
  have hwc : (wArena T)[c.val]? = some (.SetCC i f f) := by
    simpa [ofExtracted] using w_node hcn (by simp [decodeLeaf])
  have lt := wf _ _ hwc
  obtain ⟨hcd, hle⟩ := cond_code_ok hi
  have hle' := hle hcode.1 hcode.2.1 hcode.2.2
  have mtf : MachTree (wArena T) f.val :=
    .mk hwf rfl (by simp [flagsPlaced, kidsW]) (by simp [kidsW]) (by simp [kidsW])
  have hx : ∀ b, m.condition cond = some b →
      Writes (wArena T) E (Reads.ofState m) c (BeamcProofs.Sim.boolWord b) := by
    intro b hb
    refine ⟨ne_none_of_lt (List.getElem?_eq_some_iff.mp hcn).1 sm,
      .mk hwc (by simpa [allowedW] using Nat.le_trans hle' (by decide))
        (by simp [flagsPlaced]; exact fun _ => hle') ?_ ?_, ?_⟩
    · simp only [kidsW, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      rintro k (rfl | rfl) <;> exact lt.1
    · simp only [kidsW, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      rintro k (rfl | rfl) <;> exact mtf
    · exact .condFlags hwc lt.1 hwf hcd
        (by rw [BeamcProofs.RouteB.Checker.MachStepEffect.ofState_condition]; exact hb)
  obtain ⟨eff, hpc⟩ := BeamcProofs.RouteB.Checker.MachStepEffect.setCC_effect hop st
    (r := UScalar.cast .U32 dst) (cast32_val dst) hx
  refine ⟨rfl, by rw [hws]; exact eff, hpc, ?_, rfl, rfl⟩
  obtain ⟨b, -, e⟩ := BeamcProofs.RouteB.Checker.MachStepEffect.setCC_post hop st
  rw [e]
  exact pin_set hs hcc pin

/-! ## Shift -/

theorem shift_amt {amt i : U8} {n : U32} (hi : amt % 64#u8 = ok i)
    (hn : lift (UScalar.cast .U32 i) = ok n) : n.val = amt.val % 64 := by
  have sp := UScalar.rem_spec amt (y := 64#u8) (by decide)
  rw [hi] at sp
  have e := (Aeneas.Std.WP.spec_ok _).mp sp
  have e2 : UScalar.cast .U32 i = n := Result.ok_injective hn
  rw [← e2, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]
  simpa using e

/-- **`Arena.shift`'s result is written with the machine's shift** of the operand's word. -/
theorem shift_writes {ar1 ar' : XA} {a r : U32} {op : beamc_core.mach.ShiftOp} {amt : U8}
    {w : BitVec 64} (h : ssa_sym.sym.Arena.shift ar1 op a amt = ok (r, ar'))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (cs : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) {R : Reads} (Wa : Writes (wArena T) E R a w) :
    Writes (wArena T) E R r (BeamcProofs.Sim.shiftVal op w (amt.val % 64)) := by
  obtain ⟨wf, sm, pv⟩ := cs
  unfold ssa_sym.sym.Arena.shift at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hnv := shift_amt hi hn
  split at h
  · rename_i hn0
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    have h0 : amt.val % 64 = 0 := by rw [← hnv, hn0]; rfl
    rw [h0]
    cases op <;> simpa [BeamcProofs.Sim.shiftVal] using Wa
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi2v : i2.val = n.val := by
      have e : UScalar.cast .U8 n = i2 := Result.ok_injective hi2
      rw [← e, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]
    have hrn := (BeamcProofs.CertCheck.AddSound.intern_node h pre no).1
    have hw : (wArena T)[r.val]? = some (.Shift i1 a i2) := by
      simpa [ofExtracted] using w_node hrn (by simp [decodeLeaf])
    have lt := wf _ _ hw
    have hcode : shiftOfCode i1.val = some op := by
      cases op <;> simp [ssa_sym.sym.shift_code] at hi1 <;> subst hi1 <;> rfl
    have hk : i2.val % 64 = amt.val % 64 := by rw [hi2v, hnv]; omega
    refine ⟨ne_none_of_lt (List.getElem?_eq_some_iff.mp hrn).1 sm,
      .mk hw (by simp [allowedW, hcode]) (by simp [flagsPlaced, kidsW, Wa.not_flags])
        (by simp only [kidsW, List.mem_singleton]; rintro k rfl; exact lt)
        (by simp only [kidsW, List.mem_singleton]; rintro k rfl; exact Wa.tree), ?_⟩
    rw [← hk]
    exact .shift hw lt hcode Wa.den
  | some x =>
    have hxa := BeamcProofs.CertCheck.AddSound.imm_of_some ho
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    have g := BeamcProofs.CertCheck.AddSound.imm_grows h
    have hwA : (wArena T)[a.val]? = some (.Imm x) :=
      w_imm (BeamcProofs.CertCheck.AddSound.prefix_getElem? (g.1.trans pre) hxa)
    -- the operand's word is the constant's
    have ew : w = x.bv := by
      have e := Wa.eval pv
      rw [evalW_fuel wf _ _ (Nat.lt_succ_self _), evalC_node wf hwA rfl] at e
      simp only [evalNode] at e
      rw [← e, pv.imm a.val x hwA, BeamcProofs.CertCheck.PathValBridge.ofNat_val]
    subst ew
    have Wc := (imm_writes (R := R) h ⟨wf, sm, pv⟩ pre no).1
    have hn64 : n.val < 64 := by rw [hnv]; omega
    suffices hcv : U64.bv c = BeamcProofs.Sim.shiftVal op x.bv (amt.val % 64) by
      rw [← hcv]; exact Wc
    rw [← hnv]
    cases op with
    | Shl =>
      dsimp only at hc
      have sp := UScalar.ShiftLeft_spec x n _ (by simpa using hn64) rfl
      rw [hc] at sp
      exact ((Aeneas.Std.WP.spec_ok _).mp sp).2
    | Shr =>
      dsimp only at hc
      have sp := UScalar.ShiftRight_spec x n (by simpa using hn64)
      rw [hc] at sp
      exact ((Aeneas.Std.WP.spec_ok _).mp sp).2
    | Sar =>
      dsimp only at hc
      obtain ⟨i1, hi1, hc⟩ := (bind_eq_ok _ _ _).mp hc
      obtain ⟨i2, hi2, hc⟩ := (bind_eq_ok _ _ _).mp hc
      have e1 : UScalar.hcast .I64 x = i1 := Result.ok_injective hi1
      have sp := IScalar.ShiftRight_spec i1 n (by simpa using hn64)
      rw [hi2] at sp
      have e2 := ((Aeneas.Std.WP.spec_ok _).mp sp).2
      have e3 : IScalar.hcast .U64 i2 = c := Result.ok_injective hc
      rw [← e3, hcast_u64_bv]
      change IScalar.bv i2 = _
      rw [e2, ← e1, UScalar.hcast_bv_eq]
      simp [BeamcProofs.Sim.shiftVal]

theorem one_op_shift {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {sop : beamc_core.mach.ShiftOp} {dst : U8} {amt : U8} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Shift sop dst amt) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ a ar1 r, mach_verify.segprod.reg p ar dst sp = ok (a, ar1) ∧
      ssa_sym.sym.Arena.shift ar1 sop a amt = ok (r, ar') ∧
      dst ≠ p.ri.sp ∧ dst ≠ p.ri.ctx ∧ kind = .Float ∧
      ws.val = [{ loc := .Reg (UScalar.cast .U32 dst), val := r },
        { loc := .Flags, val := opt_verify.seg.NONE }] ∧
      p' = p ∧ sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨a, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rr, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rr with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨fw, hfw, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
    obtain ⟨hs, hc, rfl⟩ := BeamcProofs.CertCheck.SegprodData.reg_write_ok hw
    have efw : fw = { loc := .Flags, val := opt_verify.seg.NONE } := by
      unfold mach_verify.segprod.flags_none at hfw; exact (Result.ok_injective hfw).symm
    subst efw
    exact ⟨a, ar1, r, h1, h2, hs, hc, rfl, two_ok hv1, rfl, rfl⟩

theorem pin_shift {p : mach_verify.segprod.Prod} {E : WEnv} {m : BeamcProofs.Sim.MState} {d : I64}
    {r amt : U8} {op : beamc_core.mach.ShiftOp} (hs : r ≠ p.ri.sp) (hc : r ≠ p.ri.ctx)
    (pin : PinInv p E m d) : PinInv p E ((m.shift op r.val r.val amt).adv) d := by
  have hs' : p.ri.sp.val ≠ r.val := fun e => hs (UScalar.eq_of_val_eq e.symm)
  have hc' : p.ri.ctx.val ≠ r.val := fun e => hc (UScalar.eq_of_val_eq e.symm)
  have hr : ((m.shift op r.val r.val amt).adv).regs =
      Function.update m.regs r.val (BeamcProofs.Sim.shiftVal op (m.regs r.val) (amt.val % 64)) := by
    simp only [BeamcProofs.Sim.MState.shift]; split <;> rfl
  refine ⟨?_, ?_⟩
  · show ((m.shift op r.val r.val amt).adv).regs p.ri.ctx.val = E.ctx
    rw [hr, Function.update_of_ne hc']; exact pin.1
  · show ((m.shift op r.val r.val amt).adv).regs p.ri.sp.val = E.spEntry + d.bv
    rw [hr, Function.update_of_ne hs']; exact pin.2

/-- **T1b `Shift op dst amt`**: the shifted word (masked count), the flags clobbered. -/
theorem e2_shift {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {sop : beamc_core.mach.ShiftOp} {dst amt : U8} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Shift sop dst amt) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hop : ops[m.pc]? = some (.Shift sop dst amt)) (st : BeamcProofs.Sim.MachStep ops m m')
    (pin : PinInv p E m sp) :
    kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp := by
  obtain ⟨a, ar1, r, h1, h2, hs, hc, rfl, hws, rfl, rfl⟩ := one_op_shift h
  have g2 : BeamcProofs.CertCheck.AddSound.Grows ar1 ar' := by
    unfold ssa_sym.sym.Arena.shift at h2
    obtain ⟨_, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
    obtain ⟨_, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
    split at h2
    · have e := Result.ok_injective h2
      simp only [Prod.mk.injEq] at e
      rw [← e.2]; exact BeamcProofs.CertCheck.AddSound.grows_refl _
    obtain ⟨o, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
    cases o with
    | none =>
      obtain ⟨_, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
      obtain ⟨_, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
      exact BeamcProofs.CertCheck.AddSound.intern_grows h2
    | some x =>
      obtain ⟨_, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
      exact BeamcProofs.CertCheck.AddSound.imm_grows h2
  have p1 : ar1.nodes.val <+: T.nodes.val := g2.1.trans pre
  have no1 := ovf_of_grows g2 no
  obtain ⟨wf, sm, pv⟩ := c
  have Wx := (reg_writes h1).2 T wf p1 no1 sm E ρ m pv pin
  have Wr := shift_writes h2 ⟨wf, sm, pv⟩ pre no Wx
  obtain ⟨eff, hpc⟩ := BeamcProofs.RouteB.Checker.MachStepEffect.shift_effect hop st
    (r := UScalar.cast .U32 dst) (cast32_val dst) Wr seg_none_val
  refine ⟨rfl, by rw [hws]; exact eff, hpc, ?_, rfl, rfl⟩
  rw [BeamcProofs.RouteB.Checker.MachStepEffect.shift_post hop st]
  exact pin_shift hs hc pin

/-! ## T3: `LeaSym` / `PrimDesc` -/

/-- **`EnvSyms`**: the environment's symbol leaves are the machine's function constants
(`env.syms` / `env.prims`), kept by boot and the call edges. -/
def EnvSyms (E : WEnv) (m : BeamcProofs.Sim.MState) : Prop :=
  (∀ n : U32, E.literal n.val = some (m.env.syms (.Literal n))) ∧
  (∀ n : U32, E.xentry n.val = some (m.env.syms (.XEntry n))) ∧
  E.xret = m.env.syms .XRet ∧
  (∀ l : U32, E.primDesc l.val = some (m.env.prims l))

/-- The node `LeaSym` interns for a symbol. -/
def symNode : beamc_core.mach.SymRef → BeamcCore.Opt.ssa_sym.sym.Node
  | .Literal n => .Literal n
  | .XEntry n => .XEntry n
  | .XRet => .XRet

theorem one_op_leaSym {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst : U8} {sym : beamc_core.mach.SymRef} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LeaSym dst sym) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ v, ssa_sym.sym.Arena.intern ar (symNode sym) = ok (v, ar') ∧ dst ≠ p.ri.sp ∧
      dst ≠ p.ri.ctx ∧ kind = .Float ∧ ws.val = [{ loc := .Reg (UScalar.cast .U32 dst), val := v }] ∧
      p' = p ∧ sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have en : n = symNode sym := by
    cases sym <;> exact (Result.ok_injective hn).symm
  subst en
  obtain ⟨⟨v, ar1⟩, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
    obtain ⟨hs, hc, rfl⟩ := BeamcProofs.CertCheck.SegprodData.reg_write_ok hw
    exact ⟨v, hv, hs, hc, rfl, BeamcProofs.CertCheck.SegprodData.one_ok hv1, rfl, rfl⟩

/-- A leaf without children (allowed, no flags child) written with `w`. -/
theorem writes_leaf {A : WArena} {E : WEnv} {R : Reads} {x : U32} {n : WNode} {w : BitVec 64}
    (hx : x.val ≠ noneIdx) (hn : A[x.val]? = some n) (hk : kidsW n = []) (hal : allowedW n = true)
    (hd : DenoteW A E R x.val w) : Writes A E R x w :=
  ⟨hx, .mk hn hal (by cases n <;> simp_all [flagsPlaced, kidsW]) (by rw [hk]; simp) (by rw [hk]; simp), hd⟩

/-- **T3 `LeaSym dst sym`**: the function constant. -/
theorem e2_leaSym {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst : U8} {sym : beamc_core.mach.SymRef} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LeaSym dst sym) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hop : ops[m.pc]? = some (.LeaSym dst sym)) (st : BeamcProofs.Sim.MachStep ops m m')
    (pin : PinInv p E m sp) (syms : EnvSyms E m) :
    kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp := by
  obtain ⟨v, hv, hs, hc, rfl, hws, rfl, rfl⟩ := one_op_leaSym h
  obtain ⟨wf, sm, pv⟩ := c
  have hn := (BeamcProofs.CertCheck.AddSound.intern_node hv pre no).1
  have hne := ne_none_of_lt (List.getElem?_eq_some_iff.mp hn).1 sm
  have W : Writes (wArena T) E (Reads.ofState m) v (m.env.syms sym) := by
    obtain ⟨sl, sx, sr, -⟩ := syms
    cases sym with
    | Literal n =>
      have hw : (wArena T)[v.val]? = some (.Literal n) := by
        simpa [ofExtracted, symNode] using w_node hn (by simp [decodeLeaf, symNode])
      exact writes_leaf hne hw rfl rfl (.literal hw (sl n))
    | XEntry n =>
      have hw : (wArena T)[v.val]? = some (.XEntry n) := by
        simpa [ofExtracted, symNode] using w_node hn (by simp [decodeLeaf, symNode])
      exact writes_leaf hne hw rfl rfl (.xentry hw (sx n))
    | XRet =>
      have hw : (wArena T)[v.val]? = some .XRet := by
        simpa [ofExtracted, symNode] using w_node hn (by simp [decodeLeaf, symNode])
      rw [← sr]
      exact writes_leaf hne hw rfl rfl (.xret hw)
  obtain ⟨eff, hpc⟩ := BeamcProofs.RouteB.Checker.MachStepEffect.leaSym_effect hop st
    (r := UScalar.cast .U32 dst) (cast32_val dst) W
  refine ⟨rfl, by rw [hws]; exact eff, hpc, ?_, rfl, rfl⟩
  rw [BeamcProofs.RouteB.Checker.MachStepEffect.leaSym_post hop st]
  exact pin_set hs hc pin

theorem one_op_primDesc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst : U8} {l : U32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.PrimDesc dst l) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ v, ssa_sym.sym.Arena.intern ar (.PrimDesc l) = ok (v, ar') ∧ dst ≠ p.ri.sp ∧
      dst ≠ p.ri.ctx ∧ kind = .Float ∧ ws.val = [{ loc := .Reg (UScalar.cast .U32 dst), val := v }] ∧
      p' = p ∧ sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨v, ar1⟩, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
    obtain ⟨hs, hc, rfl⟩ := BeamcProofs.CertCheck.SegprodData.reg_write_ok hw
    exact ⟨v, hv, hs, hc, rfl, BeamcProofs.CertCheck.SegprodData.one_ok hv1, rfl, rfl⟩

/-- **T3 `PrimDesc dst l`**: the primitive descriptor. -/
theorem e2_primDesc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst : U8} {l : U32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.PrimDesc dst l) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hop : ops[m.pc]? = some (.PrimDesc dst l)) (st : BeamcProofs.Sim.MachStep ops m m')
    (pin : PinInv p E m sp) (syms : EnvSyms E m) :
    kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp := by
  obtain ⟨v, hv, hs, hc, rfl, hws, rfl, rfl⟩ := one_op_primDesc h
  obtain ⟨wf, sm, pv⟩ := c
  have hn := (BeamcProofs.CertCheck.AddSound.intern_node hv pre no).1
  have hne := ne_none_of_lt (List.getElem?_eq_some_iff.mp hn).1 sm
  have hw : (wArena T)[v.val]? = some (.PrimDesc l) := by
    simpa [ofExtracted] using w_node hn (by simp [decodeLeaf])
  have W : Writes (wArena T) E (Reads.ofState m) v (m.env.prims l) :=
    writes_leaf hne hw rfl rfl (.primDesc hw (syms.2.2.2 l))
  obtain ⟨eff, hpc⟩ := BeamcProofs.RouteB.Checker.MachStepEffect.primDesc_effect hop st
    (r := UScalar.cast .U32 dst) (cast32_val dst) W
  refine ⟨rfl, by rw [hws]; exact eff, hpc, ?_, rfl, rfl⟩
  rw [BeamcProofs.RouteB.Checker.MachStepEffect.primDesc_post hop st]
  exact pin_set hs hc pin

/-! ## T1b: `LoadIdx` -/

/-- The `in_mem` leaf of any width decodes to `InMem`. -/
theorem in_mem_w {T : XA} {x : Nat} {a : U32} {w : U8} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (hin : certcheck_mach.in_mem a w = ok n) (h : T.nodes.val[x]? = some n) :
    (wArena T)[x]? = some (.InMem a ⟨BitVec.ofNat 8 w.val⟩) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := BeamcProofs.CertCheck.LeafDecode.consts
  unfold certcheck_mach.in_mem at hin
  obtain ⟨j, hj, hin⟩ := (bind_eq_ok _ _ _).mp hin
  obtain ⟨k, hk, hin⟩ := (bind_eq_ok _ _ _).mp hin
  have e := (Result.ok_injective hin).symm
  subst e
  rw [c3] at hk
  have hjv : j.val = w.val := by
    have e := (Result.ok_injective hj).symm
    rw [e]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have kv := add_val32 hk
  have l3 : (506462208#u32).val = 506462208 := rfl
  have hw256 : w.val < 256 := by scalar_tac
  have hkv : k.val = 506462208 + w.val := by rw [kv, hjv, l3]
  rw [BeamcProofs.CertCheck.PathValBridge.w_of h]
  simp only [ofExtractedLeaf, decodeLeaf, c5]
  rw [if_neg (by simp [hkv]; omega), if_neg (by simp [hkv]; omega), if_pos (by simp [hkv]; omega)]
  simp [hkv]

theorem one_op_loadIdx {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst base index size : U8} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LoadIdx dst base index size) pos sp start
      onPath first prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ b ar1 x ar2 a ar3 n r, mach_verify.segprod.reg p ar base sp = ok (b, ar1) ∧
      mach_verify.segprod.reg p ar1 index sp = ok (x, ar2) ∧
      ssa_sym.sym.Arena.add ar2 b x false = ok (a, ar3) ∧ certcheck_mach.in_mem a size = ok n ∧
      ssa_sym.sym.Arena.intern ar3 n = ok (r, ar') ∧ dst ≠ p.ri.sp ∧ dst ≠ p.ri.ctx ∧
      kind = .Float ∧ ws.val = [{ loc := .Reg (UScalar.cast .U32 dst), val := r }] ∧
      p' = p ∧ sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨b, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨x, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨a, ar3⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n, h4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, ar4⟩, h5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rr, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rr with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
    obtain ⟨hs, hc, rfl⟩ := BeamcProofs.CertCheck.SegprodData.reg_write_ok hw
    exact ⟨b, ar1, x, ar2, a, ar3, n, r, h1, h2, h3, h4, h5, hs, hc, rfl,
      BeamcProofs.CertCheck.SegprodData.one_ok hv1, rfl, rfl⟩

/-- The sum of two register nodes is written with the sum of the registers. -/
theorem idx_writes {p : mach_verify.segprod.Prod} {ar ar1 ar2 ar3 : XA} {base index : U8} {sp : I64}
    {b x a : U32} (h1 : mach_verify.segprod.reg p ar base sp = ok (b, ar1))
    (h2 : mach_verify.segprod.reg p ar1 index sp = ok (x, ar2))
    (h3 : ssa_sym.sym.Arena.add ar2 b x false = ok (a, ar3))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T) (pre : ar3.nodes.val <+: T.nodes.val)
    (no : ar3.overflow = false) {m : BeamcProofs.Sim.MState} (pin : PinInv p E m sp) :
    BeamcProofs.CertCheck.AddSound.Grows ar ar3 ∧
      Writes (wArena T) E (Reads.ofState m) a (m.regs base.val + m.regs index.val) := by
  have g1 := (reg_writes h1).1
  have g2 := (reg_writes h2).1
  have ga := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) h3
  have ga' : BeamcProofs.CertCheck.AddSound.Grows ar2 ar3 := ⟨ga.1, ga.2.1⟩
  refine ⟨grows_trans g1 (grows_trans g2 ga'), ?_⟩
  obtain ⟨wf, sm, pv⟩ := c
  have p2 : ar2.nodes.val <+: T.nodes.val := ga'.1.trans pre
  have p1 : ar1.nodes.val <+: T.nodes.val := g2.1.trans p2
  have no2 := ovf_of_grows ga' no
  have no1 := ovf_of_grows g2 no2
  have Wb := (reg_writes h1).2 T wf p1 no1 sm E ρ m pv pin
  have Wx := (reg_writes h2).2 T wf p2 no2 sm E ρ m pv pin
  have hr : ∀ t : U32, (Reaches (wArena ar2) b.val t.val ∨ Reaches (wArena ar2) x.val t.val) →
      Later (CS E ρ) (EW E ρ (Reads.ofState m)) ar2 t := by
    intro t ht T' c' pre' no'
    rcases ht with ht | ht
    · exact reg_reach_ew h1 c' (g2.1.trans pre') (ovf_of_grows g2 no') pin t
        (Reaches.of_prefix (BeamcProofs.CertCheck.Coh.wArena_prefix pre') ht)
    · exact reg_reach_ew h2 c' pre' no' pin t
        (Reaches.of_prefix (BeamcProofs.CertCheck.Coh.wArena_prefix pre') ht)
  have Wa : EW E ρ (Reads.ofState m) T a :=
    (add_reach (ew_closed E ρ _) hr h3).2 T ⟨wf, sm, pv⟩ pre no
  have hv := (BeamcProofs.CertCheck.AddSound.add_sound
    (ρ := evalC (wArena T) E ρ (Reads.ofState m)) h3).2.2 T (sumVal_evalC pv wf sm) pre no
  have eb := BeamcProofs.CertCheck.DenoteEval.denote_eval pv Wb.den Wb.tree
  have ex := BeamcProofs.CertCheck.DenoteEval.denote_eval pv Wx.den Wx.tree
  have : evalC (wArena T) E ρ (Reads.ofState m) a.val = m.regs base.val + m.regs index.val := by
    rw [hv, ← eb, ← ex]
    simp [BeamcProofs.CertCheck.AddSound.sgn]
  unfold EW at Wa
  rw [this] at Wa
  exact Wa

/-- **T1b `LoadIdx dst base index size`** (`size` ∈ {1, 2, 4, 8}): the zero-extended read at
`base + index`. -/
theorem e2_loadIdx {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst base index size : U8} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LoadIdx dst base index size) pos sp start
      onPath first prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    (hsz : size.val = 1 ∨ size.val = 2 ∨ size.val = 4 ∨ size.val = 8)
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hop : ops[m.pc]? = some (.LoadIdx dst base index size)) (st : BeamcProofs.Sim.MachStep ops m m')
    (pin : PinInv p E m sp) :
    kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp := by
  obtain ⟨b, ar1, x, ar2, a, ar3, n, r, h1, h2, h3, h4, h5, hs, hc, rfl, hws, rfl, rfl⟩ :=
    one_op_loadIdx h
  have g5 := BeamcProofs.CertCheck.AddSound.intern_grows h5
  obtain ⟨wf, sm, pv⟩ := c
  have Wa := (idx_writes h1 h2 h3 ⟨wf, sm, pv⟩ (g5.1.trans pre) (ovf_of_grows g5 no) pin).2
  have hnode := (BeamcProofs.CertCheck.AddSound.intern_node h5 pre no).1
  have hw := in_mem_w h4 hnode
  have lt : a.val < r.val := wf _ _ hw
  have hsz' : (⟨BitVec.ofNat 8 size.val⟩ : U8).val = size.val := by
    show (BitVec.ofNat 8 size.val).toNat = size.val
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by scalar_tac)
  have W := BeamcProofs.RouteB.Checker.MachStepEffect.Writes.inMem
    (ne_none_of_lt (List.getElem?_eq_some_iff.mp hnode).1 sm) hw lt (by rw [hsz']; exact hsz) Wa
  rw [hsz'] at W
  obtain ⟨eff, hpc⟩ := BeamcProofs.RouteB.Checker.MachStepEffect.loadIdx_effect hop st
    (r := UScalar.cast .U32 dst) (cast32_val dst) W
  refine ⟨rfl, by rw [hws]; exact eff, hpc, ?_, rfl, rfl⟩
  rw [BeamcProofs.RouteB.Checker.MachStepEffect.loadIdx_post hop st]
  exact pin_set hs hc pin

/-! ## Ops whose word is an opaque computation (never accepted)

`RorRI`, `Bswap`, `DivRem`, `FloatBin`, `FloatSqrt`, `IntToFloat`, `FloatToInt`, `FloatNeg` write
an `Opaque` compute node, which is not a machine tree (`allowedW`) nor a term comparison:
`check_segment`'s
`mach_tree_ok` refuses such a segment, so their E2 obligation is vacuous (`SegWF` of the step's
writes is absurd). -/

/-- An opaque compute node is not a machine tree. -/
theorem opq_not_tree {A : WArena} {x : Nat} {k a b : U32} (hn : A[x]? = some (.Opaque k a b))
    (mt : MachTree A x) : False := by
  cases mt with
  | mk hw hal _ _ _ => rw [hn] at hw; cases hw; simp [allowedW] at hal

/-- A code below the read leaves' decodes to the opaque node itself. -/
theorem decode_opq {k a b : U32} (h1 : k.val ≠ 61863) (h2 : k.val < 506462208) :
    decodeLeaf (.Opaque k a b) = none := by
  simp only [decodeLeaf]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- **A step writing an opaque compute node `r` is never accepted.** -/
theorem opq_write_absurd {T : XA} {ws : alloc.vec.Vec opt_verify.seg.Write} {r k a b : U32}
    {l : opt_verify.seg.Loc} (hmem : { loc := l, val := r } ∈ ws.val)
    (hn : T.nodes.val[r.val]? = some (.Opaque k a b)) (hk1 : k.val ≠ 61863) (hk2 : k.val < 506462208)
    (sm : T.nodes.val.length ≤ 4294967295)
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena T) (alloc.vec.Vec.deref ws)) : False := by
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hmem
  have hne : r ≠ ssa_sym.sym.NONE := by
    intro e; have := ne_none_of_lt (List.getElem?_eq_some_iff.mp hn).1 sm
    exact this (by rw [e]; simp [ssa_sym.sym.NONE, noneIdx, core.num.U32.MAX, U32.rMax])
  have mt := swf.1 j (by simpa using hj) (by simp only [BeamcProofs.Ssa.deref_val]; rw [hjv]; exact hne)
  simp only [BeamcProofs.Ssa.deref_val, hjv] at mt
  have hw : (wArena T)[r.val]? = some (.Opaque k a b) := by
    simpa [ofExtracted] using w_node hn (decode_opq hk1 hk2)
  rcases mt with mt | ⟨-, c, a', b', x, hc, hcv, -⟩
  · exact opq_not_tree hw mt
  · -- nor a term comparison: its code is above the read leaves'
    rw [hw] at hc
    simp only [Option.some.injEq, WNode.Opaque.injEq] at hc
    have hcv' : c.val = 2080374784 + x := hcv
    rw [← hc.1] at hcv'
    omega

/-- The tail of a one-write producer arm after the value node: `reg_write`, `one`. -/
theorem tail_one {p p' : mach_verify.segprod.Prod} {dst : U8} {r : U32} {ar ar' : XA} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32} {first prev first' prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : (do
      let r1 ← mach_verify.segprod.reg_write p dst r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => do
        let v ← mach_verify.segprod.one val
        ok (core.result.Result.Ok (mach_verify.segprod.Op.Step opt_verify.seg.StepKind.Float v),
          p, ar, sp, onPath, first, prev, sub)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          mach_verify.segprod.Op (core.convert.FromSame Std.U16) residual
        ok (r2, p, ar, sp, onPath, first, prev, sub)) =
      ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ar' = ar ∧ ws.val = [{ loc := .Reg (UScalar.cast .U32 dst), val := r }] := by
  obtain ⟨rr, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rr with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
    obtain ⟨-, -, rfl⟩ := BeamcProofs.CertCheck.SegprodData.reg_write_ok hw
    exact ⟨rfl, BeamcProofs.CertCheck.SegprodData.one_ok hv1⟩

/-- **`Bswap`** is never accepted. -/
theorem e2_bswap_absurd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst : U8} {wide : Bool} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Bswap dst wide) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {T : XA} (pre : ar'.nodes.val <+: T.nodes.val) (no : ar'.overflow = false)
    (sm : T.nodes.val.length ≤ 4294967295)
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena T) (alloc.vec.Vec.deref ws)) : False := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨a, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, ar2⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, hws⟩ := tail_one h
  have hiv : i.val ≤ 1 := by
    have e : UScalar.cast_fromBool .U32 wide = i := Result.ok_injective hi
    rw [← e]; cases wide <;> simp [UScalar.cast_fromBool] <;> decide
  have hkv := add_val32 hi1
  have l : (234881026#u32).val = 234881026 := rfl
  exact opq_write_absurd (l := .Reg (UScalar.cast .U32 dst)) (by rw [hws]; simp)
    (BeamcProofs.CertCheck.AddSound.intern_node hr pre no).1 (by omega) (by omega) sm swf

/-- **`RorRI`** is never accepted. -/
theorem e2_rorRI_absurd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst amt : U8} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.RorRI dst amt) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {T : XA} (pre : ar'.nodes.val <+: T.nodes.val) (no : ar'.overflow = false)
    (sm : T.nodes.val.length ≤ 4294967295)
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena T) (alloc.vec.Vec.deref ws)) : False := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨a, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨k, ar2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, ar3⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rr, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rr with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨fw, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
    obtain ⟨-, -, rfl⟩ := BeamcProofs.CertCheck.SegprodData.reg_write_ok hw
    have hws := two_ok hv1
    have l : (234881025#u32).val = 234881025 := rfl
    exact opq_write_absurd (l := .Reg (UScalar.cast .U32 dst)) (by rw [hws]; simp)
      (BeamcProofs.CertCheck.AddSound.intern_node hr pre no).1 (by omega) (by omega) sm swf

/-- `float_un` writes an opaque node `code(src)` to `dst`. -/
theorem float_un_spec {p : mach_verify.segprod.Prod} {ar ar' : XA} {code : U32} {dst src : U8}
    {sp : I64} {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.float_un p ar code dst src sp = ok (.Ok (.Step kind ws), ar')) :
    ∃ a ar1 r, ssa_sym.sym.Arena.intern ar1 (.Opaque code a opt_verify.seg.NONE) = ok (r, ar') ∧
      ws.val = [{ loc := .Reg (UScalar.cast .U32 dst), val := r }] := by
  unfold mach_verify.segprod.float_un at h
  obtain ⟨⟨a, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, ar2⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rr, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rr with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    obtain ⟨-, -, rfl⟩ := BeamcProofs.CertCheck.SegprodData.reg_write_ok hw
    exact ⟨a, ar1, r, hr, BeamcProofs.CertCheck.SegprodData.one_ok hv1⟩

/-- **`FloatSqrt` / `IntToFloat` / `FloatToInt`** are never accepted. -/
theorem e2_floatUn_absurd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA} {op : beamc_core.mach.MachOp}
    {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hop : (∃ d s, op = .FloatSqrt d s) ∨ (∃ d s, op = .IntToFloat d s) ∨ (∃ d s, op = .FloatToInt d s))
    (h : mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {T : XA} (pre : ar'.nodes.val <+: T.nodes.val) (no : ar'.overflow = false)
    (sm : T.nodes.val.length ≤ 4294967295)
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena T) (alloc.vec.Vec.deref ws)) : False := by
  have fin : ∀ {code : U32}, code.val ≠ 61863 → code.val < 506462208 → ∀ {dst src : U8},
      mach_verify.segprod.float_un p ar code dst src sp = ok (.Ok (.Step kind ws), ar') → False := by
    intro code h1 h2 dst src hf
    obtain ⟨a, ar1, r, hr, hws⟩ := float_un_spec hf
    exact opq_write_absurd (l := .Reg (UScalar.cast .U32 dst)) (by rw [hws]; simp)
      (BeamcProofs.CertCheck.AddSound.intern_node hr pre no).1 h1 h2 sm swf
  rcases hop with ⟨d, s, rfl⟩ | ⟨d, s, rfl⟩ | ⟨d, s, rfl⟩ <;>
    (unfold mach_verify.segprod.one_op at h
     obtain ⟨⟨r, ar1⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
     have e := Result.ok_injective h
     simp only [Prod.mk.injEq] at e
     obtain ⟨rfl, -, rfl, -⟩ := e
     exact fin (by decide) (by decide) hf)

/-- **`FloatNeg`** is never accepted. -/
theorem e2_floatNeg_absurd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {dst src : U8} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatNeg dst src) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {T : XA} (pre : ar'.nodes.val <+: T.nodes.val) (no : ar'.overflow = false)
    (sm : T.nodes.val.length ≤ 4294967295)
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena T) (alloc.vec.Vec.deref ws)) : False := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨a, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, ar2⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨fs1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rr, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rr with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
    obtain ⟨-, -, rfl⟩ := BeamcProofs.CertCheck.SegprodData.reg_write_ok hw
    have hws := two_ok hv1
    exact opq_write_absurd (l := .Reg (UScalar.cast .U32 dst)) (by rw [hws]; simp)
      (BeamcProofs.CertCheck.AddSound.intern_node hr pre no).1 (by decide) (by decide) sm swf

/-- **`FloatCmp`**: the flags clobbered. -/
theorem e2_floatCmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {a b : U8} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatCmp a b) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {E : WEnv} {T : XA} {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hop : ops[m.pc]? = some (.FloatCmp a b)) (st : BeamcProofs.Sim.MachStep ops m m')
    (pin : PinInv p E m sp) :
    kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨fw, hfw, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
  have efw : fw = { loc := .Flags, val := opt_verify.seg.NONE } := by
    unfold mach_verify.segprod.flags_none at hfw; exact (Result.ok_injective hfw).symm
  subst efw
  obtain ⟨eff, hpc⟩ := BeamcProofs.RouteB.Checker.MachStepEffect.floatCmp_effect (A := wArena T)
    (E := E) hop st seg_none_val
  refine ⟨rfl, by rw [BeamcProofs.CertCheck.SegprodData.one_ok hv]; exact eff, hpc, ?_, rfl, rfl⟩
  rw [BeamcProofs.RouteB.Checker.MachStepEffect.floatCmp_post hop st]
  exact pin_regs rfl pin

/-- **`FloatBin`** is never accepted. -/
theorem e2_floatBin_absurd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {fop : beamc_core.mach.FloatBin} {dst lhs rhs : U8} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatBin fop dst lhs rhs) pos sp start
      onPath first prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {T : XA} (pre : ar'.nodes.val <+: T.nodes.val) (no : ar'.overflow = false)
    (sm : T.nodes.val.length ≤ 4294967295)
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena T) (alloc.vec.Vec.deref ws)) : False := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨a, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨b, ar2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, ar3⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, hws⟩ := tail_one h
  have hiv : i.val < 4 := by
    have e := (Result.ok_injective hi).symm
    subst e
    rw [IScalar.hcast_val_eq]
    cases fop <;> simp [read_discriminant, beamc_core.mach.FloatBin.read_discriminant] <;>
      first | decide | norm_num | omega
  have hkv := add_val32 hi1
  have l : (234881280#u32).val = 234881280 := rfl
  exact opq_write_absurd (l := .Reg (UScalar.cast .U32 dst)) (by rw [hws]; simp)
    (BeamcProofs.CertCheck.AddSound.intern_node hr pre no).1 (by omega) (by omega) sm swf

/-- **`DivRem`** is never accepted. -/
theorem e2_divRem_absurd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {rem : Bool} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.DivRem rem) pos sp start
      onPath first prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {T : XA} (pre : ar'.nodes.val <+: T.nodes.val) (no : ar'.overflow = false)
    (sm : T.nodes.val.length ≤ 4294967295)
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena T) (alloc.vec.Vec.deref ws)) : False := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨a, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨b, ar2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, ar3⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨m8, ar4⟩, h4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨m16, ar5⟩, h5, h⟩ := (bind_eq_ok _ _ _).mp h
  have g4 := (sp_node_at h4).1
  have g5 := (sp_node_at h5).1
  obtain ⟨rr, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rr with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨fw, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
    obtain ⟨-, -, rfl⟩ := BeamcProofs.CertCheck.SegprodData.reg_write_ok hw
    have hmem : ({ loc := .Reg (UScalar.cast .U32 p.ri.s0), val := r } : opt_verify.seg.Write) ∈ v1.val := by
      unfold mach_verify.segprod.four at hv1
      obtain ⟨x1, hx1, hv1⟩ := (bind_eq_ok _ _ _).mp hv1
      obtain ⟨x2, hx2, hv1⟩ := (bind_eq_ok _ _ _).mp hv1
      obtain ⟨x3, hx3, hv1⟩ := (bind_eq_ok _ _ _).mp hv1
      rw [BeamcProofs.Ssa.push_ok _ _ _ hv1, BeamcProofs.Ssa.push_ok _ _ _ hx3, BeamcProofs.Ssa.push_ok _ _ _ hx2, BeamcProofs.Ssa.push_ok _ _ _ hx1]
      simp
    have hiv : i.val ≤ 1 := by
      have e : UScalar.cast_fromBool .U32 rem = i := Result.ok_injective hi
      rw [← e]; cases rem <;> simp [UScalar.cast_fromBool] <;> decide
    have hkv := add_val32 hi1
    have l : (234881056#u32).val = 234881056 := rfl
    exact opq_write_absurd hmem
      (BeamcProofs.CertCheck.AddSound.intern_node hr ((g4.1.trans g5.1).trans pre)
        (ovf_of_grows g4 (ovf_of_grows g5 no))).1 (by omega) (by omega) sm swf

/-! ## T5: `FrameEnter` / `FrameExit` (SP moves: `StepEffectPin`) -/

/-- **`StepEffect` with SP / `ctx` left to `PinInv`** (FrameEnter / FrameExit, LV 12-15 10:29):
the other registers as `StepEffect.regK`; SP is tracked by the producer's offset. -/
structure StepEffectPin (A : WArena) (E : WEnv) (R R' : Reads) (ws : List SegWrite)
    (spR ctxR : Nat) : Prop where
  regW : ∀ r i, LastWrite ws (.Reg r) i → ∀ ρ, PathVal A E ρ → R'.reg r.val = evalW A E ρ R (i + 1) i
  regK : ∀ r : U32, r.val ≠ spR → r.val ≠ ctxR → NoWrite ws (.Reg r) → R'.reg r.val = R.reg r.val
  flagsW : ∀ i, LastWrite ws .Flags i → FlagsW A E R i R'
  flagsK : NoWrite ws .Flags → R'.flagState = R.flagState
  mem : ∀ ρ, PathVal A E ρ → ∃ vs : List (BitVec 64), vs.length = (memW ws).length ∧
    (∀ k (hk : k < (memW ws).length) (hv : k < vs.length), ((memW ws)[k]).2.val ≠ noneIdx →
      vs[k] = evalW A E ρ R (((memW ws)[k]).2.val + 1) ((memW ws)[k]).2.val) ∧
    R'.mem = ((memW ws).zip vs).foldl
      (fun m p => m.write64 (evalW A E ρ R (p.1.1.val + 1) p.1.1.val) p.2) R.mem

theorem i64_add {x y z : I64} (h : x + y = ok z) : z.val = x.val + y.val ∧ z.bv = x.bv + y.bv := by
  have := IScalar.add_equiv x y; rw [h] at this; simp at this; exact ⟨this.2.2.1, this.2.2.2⟩

theorem i64_sub {x y z : I64} (h : x - y = ok z) : z.val = x.val - y.val ∧ z.bv = x.bv - y.bv := by
  have := IScalar.sub_equiv x y; rw [h] at this; simp at this; exact ⟨this.2.2.1, this.2.2.2⟩

theorem i64_mul {x y z : I64} (h : x * y = ok z) : z.val = x.val * y.val ∧ z.bv = x.bv * y.bv := by
  have := IScalar.mul_equiv x y; rw [show (IScalar.mul x y) = x * y from rfl, h] at this
  simp at this; exact ⟨this.2.2.1, this.2.2.2⟩

theorem i64_bv_add_nat {x d : I64} {F : Nat} (h : d.val = x.val + (F : Int)) :
    d.bv = x.bv + BitVec.ofNat 64 F := by
  rw [← I64.BitVec_ofInt_val d, ← I64.BitVec_ofInt_val x, h, BitVec.ofInt_add, BitVec.ofInt_natCast]

theorem hcast_i64_small {ty : UScalarTy} {x : UScalar ty} (h : x.val < 2 ^ 63) :
    (UScalar.hcast .I64 x).val = (x.val : Int) := by
  rw [UScalar.hcast_val_eq]
  apply Int.bmod_eq_of_le <;> first | omega | (simp [IScalarTy.numBits]; omega) | simp [IScalarTy.numBits]

theorem hcast_usize_val {k : I64} (h0 : 0 ≤ k.val) (hlt : k.val ≤ (Usize.max : Int)) :
    (IScalar.hcast .Usize k).val = k.val.toNat := by
  rw [IScalar.hcast_val_eq]
  have e : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by
    have := UScalar.rMax_eq_pow_numBits .Usize
    rw [UScalar.rMax_eq_max, UScalar.max_USize_eq] at this
    have hp : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
    omega
  have e' : ((Usize.max : Nat) : Int) + 1 = 2 ^ UScalarTy.Usize.numBits := by exact_mod_cast e
  rw [Int.emod_eq_of_lt h0 (by rw [← e']; omega)]

/-! ### `FrameExit`: the reload loop -/

/-- One `FrameExit` reload entry: saved CSR `j` reads its slot `SpEntry + s + (frame - 8 (N - j))`
in every later admissible arena. -/
def ExitEntry (s : I64) (fr N : Nat) (saved : List U32) (ar : XA) (j : Nat)
    (w : opt_verify.seg.Write) : Prop :=
  ∃ hs : j < saved.length, w.loc = .Reg saved[j] ∧
    ∀ (E : WEnv) (ρ : Nat → BitVec 64) (T : XA), CS E ρ T → ar.nodes.val <+: T.nodes.val →
      ar.overflow = false → ∀ R : Reads,
        Writes (wArena T) E R w.val (R.mem.read64 (E.spEntry + s.bv + BitVec.ofNat 64 (fr - 8 * (N - j))))

theorem ExitEntry.mono {s : I64} {fr N : Nat} {saved : List U32} {ar ar' : XA} {j : Nat}
    {w : opt_verify.seg.Write} (g : BeamcProofs.CertCheck.AddSound.Grows ar ar')
    (h : ExitEntry s fr N saved ar j w) : ExitEntry s fr N saved ar' j w := by
  obtain ⟨hs, hl, hw⟩ := h
  exact ⟨hs, hl, fun E ρ T c pre no R => hw E ρ T c (g.1.trans pre) (ovf_of_grows g no) R⟩

/-- The reload loop's invariant. -/
def ExitInv (n s : I64) (fr : Nat) (saved : List U32) (ar0 : XA)
    (x : XA × alloc.vec.Vec opt_verify.seg.Write × I64) : Prop :=
  BeamcProofs.CertCheck.AddSound.Grows ar0 x.1 ∧ 0 ≤ x.2.2.val ∧ x.2.2.val ≤ n.val ∧
  (x.2.1.val.length : Int) = 1 + x.2.2.val ∧
  x.2.1.val[0]? = some { loc := .Flags, val := opt_verify.seg.NONE } ∧
  ∀ j (hj : j + 1 < x.2.1.val.length), ExitEntry s fr saved.length saved x.1 j x.2.1.val[j + 1]

set_option maxHeartbeats 3000000 in
theorem exit_step {s f n : I64} {fr : Nat} {saved : alloc.vec.Vec U32} {ar0 : XA}
    (hf : f.val = fr) (hn : n.val = saved.val.length) (h8 : 8 * saved.val.length ≤ fr)
    (x x' : XA × alloc.vec.Vec opt_verify.seg.Write × I64) (inv : ExitInv n s fr saved.val ar0 x)
    (step : mach_verify.segprod.frame_exit_writes_loop.body s f saved n x.1 x.2.1 x.2.2 = ok (.cont x')) :
    ExitInv n s fr saved.val ar0 x' := by
  obtain ⟨ar, ws, k⟩ := x
  obtain ⟨g0, k0, kn, hlen, h0, hall⟩ := inv
  dsimp only at g0 k0 kn hlen h0 hall step
  unfold mach_verify.segprod.frame_exit_writes_loop.body at step
  by_cases hk : k < n
  swap
  · rw [if_neg hk] at step; cases Result.ok_injective step
  rw [if_pos hk] at step
  have hkv : k.val < n.val := hk
  obtain ⟨i, hi, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨i1, hi1, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨i4, hi4, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨⟨a, ar1⟩, ha, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨n1, hn1, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨⟨v, ar2⟩, hv, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨i5, hi5, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨i6, hi6, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨ws1, hws1, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨k1, hk1, step⟩ := (bind_eq_ok _ _ _).mp step
  have e := Result.ok_injective step
  simp only [ControlFlow.cont.injEq] at e
  subst e
  have vi := (i64_add hi).1
  have vi1 := (i64_mul hi1).1
  have vi2 := (i64_sub hi2).1
  have vi3 := (i64_mul hi3).1
  have vi4 := (i64_add hi4).1
  have vk1 := (i64_add hk1).1
  have l8 : (8#i64).val = 8 := by first | rfl | decide | simp
  have l1 : (1#i64).val = 1 := by first | rfl | decide | simp
  rw [l8] at vi1 vi3
  rw [l1] at vk1
  have ga := (sp_node_at ha).1
  have gv := BeamcProofs.CertCheck.AddSound.intern_grows hv
  have g2 : BeamcProofs.CertCheck.AddSound.Grows ar ar2 := grows_trans ga gv
  have hmax : (saved.val.length : Int) ≤ (Usize.max : Int) := by exact_mod_cast saved.property
  have hkN : (k.val.toNat : Int) = k.val := Int.toNat_of_nonneg k0
  have e5 : i5.val = k.val.toNat := by
    have e := (Result.ok_injective hi5).symm
    subst e
    exact hcast_usize_val k0 (by omega)
  obtain ⟨hl5, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi6
  have hw1 := BeamcProofs.Ssa.push_ok _ _ _ hws1
  have hle : 8 * (saved.val.length - k.val.toNat) ≤ fr := by omega
  have hkl : k.val.toNat ≤ saved.val.length := by omega
  have hd : i4.val = s.val + ((fr - 8 * (saved.val.length - k.val.toNat) : Nat) : Int) := by
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hkl, vi4, vi3, vi2, vi1, vi, hkN, hf, hn]
    push_cast; ring
  show ExitInv n s fr saved.val ar0 (ar2, ws1, k1)
  unfold ExitInv
  try dsimp only
  rw [hw1]
  refine ⟨grows_trans g0 g2, by omega, by omega, ?_, ?_, fun j hj => ?_⟩
  · simp only [List.length_append, List.length_singleton]; push_cast; omega
  · rw [List.getElem?_append_left (by omega)]; exact h0
  · simp only [List.length_append, List.length_singleton] at hj
    by_cases hjl : j + 1 < ws.val.length
    · rw [List.getElem_append_left hjl]
      exact (hall j hjl).mono g2
    · have hjk : j = k.val.toNat := by omega
      rw [List.getElem_append_right (by omega)]
      have hz : j + 1 - ws.val.length = 0 := by omega
      simp only [hz, List.getElem_singleton]
      refine ⟨by omega, by simp [e5, hjk], fun E ρ T c pre no R => ?_⟩
      rw [hjk]
      obtain ⟨wf, sm, pv⟩ := c
      have p1 : ar1.nodes.val <+: T.nodes.val := gv.1.trans pre
      have no1 := ovf_of_grows gv no
      obtain ⟨hat, hval⟩ := (sp_node_at ha).2 T wf p1 no1
      have hnT := (BeamcProofs.CertCheck.AddSound.intern_node hv pre no).1
      have hw := in_mem8_w hn1 hnT
      have lt : a.val < v.val := wf _ _ hw
      have hvl := (List.getElem?_eq_some_iff.mp hnT).1
      have Wa : Writes (wArena T) E R a (E.spEntry + I64.bv i4) := by
        have W := arith_writes (R := R) pv hat a rfl (ne_none_of_lt (Nat.lt_trans lt hvl) sm)
        rw [hval E ρ pv sm] at W; exact W
      have W := BeamcProofs.RouteB.Checker.MachStepEffect.Writes.inMem
        (ne_none_of_lt hvl sm) hw lt (by right; right; right; rfl) Wa
      have h8' : ((⟨BitVec.ofNat 8 8⟩ : U8) : Nat) = 8 := rfl
      rw [h8'] at W
      have eb := i64_bv_add_nat hd
      show Writes _ _ _ v _
      rw [add_assoc, ← eb]
      simpa [BeamcProofs.Sim.Memory.readSized] using W

/-- **The reload loop**: the flags clobber, then one reload per saved CSR. -/
theorem exit_loop {s f n : I64} {fr : Nat} {saved : alloc.vec.Vec U32} {ar ar' : XA}
    {ws0 ws : alloc.vec.Vec opt_verify.seg.Write}
    (hf : f.val = fr) (hn : n.val = saved.val.length) (h8 : 8 * saved.val.length ≤ fr)
    (h0 : ws0.val = [{ loc := .Flags, val := opt_verify.seg.NONE }])
    (h : mach_verify.segprod.frame_exit_writes_loop ar s f saved n ws0 0#i64 = ok (ws, ar')) :
    BeamcProofs.CertCheck.AddSound.Grows ar ar' ∧ ws.val.length = 1 + saved.val.length ∧
      ws.val[0]? = some { loc := .Flags, val := opt_verify.seg.NONE } ∧
      ∀ j (hj : j + 1 < ws.val.length),
        ExitEntry s fr saved.val.length saved.val ar' j ws.val[j + 1] := by
  unfold mach_verify.segprod.frame_exit_writes_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : XA × alloc.vec.Vec opt_verify.seg.Write × I64) =>
      mach_verify.segprod.frame_exit_writes_loop.body s f saved n x.1 x.2.1 x.2.2)
    (ExitInv n s fr saved.val ar)
    (fun (y : alloc.vec.Vec opt_verify.seg.Write × XA) =>
      BeamcProofs.CertCheck.AddSound.Grows ar y.2 ∧ y.1.val.length = 1 + saved.val.length ∧
      y.1.val[0]? = some { loc := .Flags, val := opt_verify.seg.NONE } ∧
      ∀ j (hj : j + 1 < y.1.val.length),
        ExitEntry s fr saved.val.length saved.val y.2 j y.1.val[j + 1])
    (fun x x' inv step => exit_step hf hn h8 x x' inv step) ?_ _ _ ?_ h
  · rintro ⟨a, w, k⟩ ⟨w', a'⟩ ⟨g, k0, kn, hlen, hz, hall⟩ step
    dsimp only at g k0 kn hlen hz hall step ⊢
    unfold mach_verify.segprod.frame_exit_writes_loop.body at step
    by_cases hk : k < n
    · rw [if_pos hk] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rw [if_neg hk] at step
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have hk' : ¬ k.val < n.val := hk
      refine ⟨g, by omega, hz, hall⟩
  · refine ⟨⟨List.prefix_refl _, id⟩, by simp, by simp [hn], by rw [h0]; simp, by rw [h0]; simp,
      fun j hj => ?_⟩
    simp only [h0, List.length_singleton] at hj
    omega

/-! ### `FrameExit` -/

theorem one_op_frameExit {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {frame : U32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameExit frame) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ f sv n ws0, lift (UScalar.hcast .I64 frame) = ok f ∧
      mach_verify.segprod.saved_csrs mf = ok sv ∧
      lift (UScalar.hcast .I64 (alloc.vec.Vec.len sv)) = ok n ∧
      ws0.val = [{ loc := .Flags, val := opt_verify.seg.NONE }] ∧
      mach_verify.segprod.frame_exit_writes_loop ar sp f sv n ws0 0#i64 = ok (ws, ar') ∧
      sp + f = ok sp' ∧ kind = .Float ∧ p' = p := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  split at h
  · have e := Result.ok_injective h; simp at e
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h; simp at e
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h; simp at e
  obtain ⟨f, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ws1, ar1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sp1, hsp, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
  unfold mach_verify.segprod.frame_exit_writes at hl
  obtain ⟨sv, hsv, hl⟩ := (bind_eq_ok _ _ _).mp hl
  obtain ⟨n, hn, hl⟩ := (bind_eq_ok _ _ _).mp hl
  try simp only [mach_verify.segprod.flags_none, bind_ok] at hl
  obtain ⟨ws0, hws0, hl⟩ := (bind_eq_ok _ _ _).mp hl
  exact ⟨f, sv, n, ws0, hf, hsv, hn, by rw [BeamcProofs.Ssa.push_ok _ _ _ hws0]; simp, hl, hsp,
    rfl, rfl⟩

set_option maxHeartbeats 3000000 in
/-- **E2 `FrameExit`** (x86): the step reloads every saved CSR from its slot (the reloads are
written with the slot words under `SpEntry + d`), keeps the other registers but SP, keeps the
memory; SP moves by `frame` (`PinInv` at `d + frame`). The machine half: `FrameExitPost` for the
function's saved CSRs, the frame holds them (`8 n ≤ frame`), `ctx` is neither saved nor SP. -/
theorem e2_frameExit {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {frame : U32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameExit frame) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) {m m' : BeamcProofs.Sim.MState}
    (hsp : p.ri.sp.val = BeamcProofs.Sim.MachEv.Arch.x86.spReg)
    (mach : ∀ sv, mach_verify.segprod.saved_csrs mf = ok sv →
      BeamcProofs.Sim.MachEv.FrameExitPost BeamcProofs.Sim.MachEv.Arch.x86 (sv.val.map (·.val))
        frame.val m m' ∧ 8 * sv.val.length ≤ frame.val ∧ p.ri.ctx.val ∉ sv.val.map (·.val) ∧
        p.ri.ctx.val ≠ BeamcProofs.Sim.MachEv.Arch.x86.spReg)
    (pin : PinInv p E m sp) :
    kind = .Float ∧
      StepEffectPin (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val p.ri.sp.val p.ri.ctx.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p := by
  obtain ⟨f, sv, n, ws0, hf, hsv, hn, h0, hl, hsp', rfl, rfl⟩ := one_op_frameExit h
  obtain ⟨post, h8, hctx, hcsp⟩ := mach sv hsv
  have hfv : f.val = (frame.val : Int) := by
    have e := (Result.ok_injective hf).symm; subst e
    exact hcast_i64_small (by have hfb : frame.val ≤ 4294967295 := (by scalar_tac); omega)
  have hlen8 : sv.val.length < 2 ^ 63 := by
    have : frame.val ≤ 4294967295 := by scalar_tac
    omega
  have hnv : n.val = (sv.val.length : Int) := by
    have e := (Result.ok_injective hn).symm; subst e
    exact hcast_i64_small (by simpa using hlen8)
  obtain ⟨g, hlen, hz, hall⟩ := exit_loop hfv hnv h8 h0 hl
  obtain ⟨rsp, rld, rmem, rfl8, -, rxf⟩ := BeamcProofs.RouteB.Checker.FrameStep.frameExit_regs post
  have rkeep := post.2.2.2.1
  have rpc : m'.pc = m.pc + 1 := post.2.2.2.2.2.1
  have pv := c.2.2
  have spv : m.regs BeamcProofs.Sim.MachEv.Arch.x86.spReg = E.spEntry + sp.bv := by
    rw [← hsp]; exact pin.2
  -- every write past the first is a reload of a saved CSR
  have entry : ∀ k (hk : k < ws.val.length), 0 < k →
      ∃ j, ∃ hj : j < sv.val.length, k = j + 1 ∧ ws.val[k].loc = .Reg sv.val[j] ∧
        ∀ R : Reads, Writes (wArena T) E R ws.val[k].val
          (R.mem.read64 (E.spEntry + sp.bv + BitVec.ofNat 64 (frame.val - 8 * (sv.val.length - j)))) := by
    intro k hk hpos
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨hs, hloc, hw⟩ := hall j hk
    exact ⟨j, hs, rfl, hloc, hw E ρ T c pre no⟩
  have w0 : ∀ hk : 0 < ws.val.length, ws.val[0] = { loc := .Flags, val := opt_verify.seg.NONE } := by
    intro hk; rw [List.getElem?_eq_getElem hk] at hz; exact Option.some.inj hz
  have hpos : 0 < ws.val.length := by omega
  refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, rpc, ⟨?_, ?_⟩, rfl⟩
  · -- regW
    intro r i hw ρ' pv'
    obtain ⟨k, hk, hl', hv, hne, -⟩ := hw
    rcases Nat.eq_zero_or_pos k with rfl | kp
    · rw [w0 hk] at hl'; cases hl'
    obtain ⟨j, hj, rfl, hloc, W⟩ := entry k hk kp
    rw [hloc] at hl'
    cases hl'
    rw [← hv, (W (Reads.ofState m)).eval pv']
    have := rld j (by simpa using hj)
    simp only [List.getElem_map] at this
    simp only [BeamcProofs.RouteB.Checker.MachStepEffect.ofState_reg,
      BeamcProofs.RouteB.Checker.MachStepEffect.ofState_mem]
    rw [this, spv]
    simp [BeamcProofs.Sim.MachEv.Arch.x86]
  · -- regK
    intro r hr1 hr2 hnw
    have hns : r.val ∉ sv.val.map (·.val) := by
      intro hm
      obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hm
      simp only [List.length_map] at hj
      simp only [List.getElem_map] at hjv
      obtain ⟨j', _, hjj, hloc, _⟩ := entry (j + 1) (by omega) (by omega)
      have hjj' : j' = j := by omega
      subst j'
      have e : sv.val[j] = r := UScalar.eq_of_val_eq hjv
      have hmem : ws.val[j + 1]'(by omega) ∈ ws.val := List.getElem_mem _
      exact hnw _ hmem (by rw [hloc, e])
    simp only [BeamcProofs.RouteB.Checker.MachStepEffect.ofState_reg]
    exact rkeep r.val (by rw [← hsp]; exact hr1) hns
      (by intro lr slot hlr; simp [BeamcProofs.Sim.MachEv.Arch.x86] at hlr)
  · -- flagsW: the flags write is `NONE`
    intro i hw
    obtain ⟨k, hk, hl', hv, hne, -⟩ := hw
    rcases Nat.eq_zero_or_pos k with rfl | kp
    · rw [w0 hk] at hv; exact absurd (hv ▸ seg_none_val) hne
    · obtain ⟨j, hj, rfl, hloc, -⟩ := entry k hk kp
      rw [hloc] at hl'; cases hl'
  · -- flagsK: the flags are written
    intro hnw
    exact absurd (by rw [w0 hpos]) (hnw _ (List.getElem_mem hpos))
  · -- memory: no memory write
    intro ρ' _
    have hmw : memW ws.val = [] := by
      unfold memW
      rw [List.filterMap_eq_nil_iff]
      intro w hw
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
      rcases Nat.eq_zero_or_pos k with rfl | kp
      · rw [w0 hk]
      · obtain ⟨j, hj, rfl, hloc, -⟩ := entry k hk kp
        simp only [hloc]
    refine ⟨[], by simp [hmw], by simp [hmw], ?_⟩
    simp [hmw, rmem]
  · -- ctx is kept
    rw [rkeep p'.ri.ctx.val hcsp hctx
      (by intro lr slot hlr; simp [BeamcProofs.Sim.MachEv.Arch.x86] at hlr)]
    exact pin.1
  · -- SP moves by `frame`
    have e := (i64_add hsp').2
    rw [hsp, rsp, spv, e, add_assoc]
    congr 2
    rw [← I64.BitVec_ofInt_val f, hfv, BitVec.ofInt_natCast]


/-! ### `FrameEnter`: the frame-word loop -/

theorem i64_div8 {x z : I64} (h : x / 8#i64 = ok z) (h0 : 0 ≤ x.val) : z.val = x.val / 8 := by
  have hy : (8#i64).val ≠ 0 := by first | decide | simp
  obtain ⟨z', hz', hv⟩ := IScalar.div_spec (x := x) hy (by
    intro hc; have := hc.2; revert this; first | decide | simp)
  rw [h] at hz'
  cases Result.ok_injective hz'
  rw [hv]
  have l8 : (8#i64).val = 8 := by first | rfl | decide | simp
  rw [l8]
  first | exact Int.tdiv_eq_ediv_of_nonneg h0 | exact Int.tdiv_eq_ediv h0 (by omega) | omega

/-- One `FrameEnter` word: word `i` of the new frame is a memory write at
`SpEntry + (s - frame + 8 i)`, of `NONE` or, at saved CSR `j`'s slot, of that register. -/
def EnterEntry (s : I64) (fr N : Nat) (saved : List U32) (ar : XA) (i : Nat)
    (e : opt_verify.seg.Write) : Prop :=
  (∃ a, e.loc = .Mem a 8#u8 ∧
    ∀ (E : WEnv) (ρ : Nat → BitVec 64) (T : XA), CS E ρ T → ar.nodes.val <+: T.nodes.val →
      ar.overflow = false → ∀ R : Reads,
        Writes (wArena T) E R a (E.spEntry + BitVec.ofInt 64 (s.val - fr + 8 * i))) ∧
  (e.val = opt_verify.seg.NONE ∨ ∃ j, ∃ hj : j < saved.length, j < N ∧ 8 * (N - j) ≤ fr ∧
    8 * i = fr - 8 * (N - j) ∧
    ∀ (E : WEnv) (ρ : Nat → BitVec 64) (T : XA), CS E ρ T → ar.nodes.val <+: T.nodes.val →
      ar.overflow = false → ∀ R : Reads, Writes (wArena T) E R e.val (R.reg saved[j].val))

theorem EnterEntry.mono {s : I64} {fr N : Nat} {saved : List U32} {ar ar' : XA} {i : Nat}
    {e : opt_verify.seg.Write} (g : BeamcProofs.CertCheck.AddSound.Grows ar ar')
    (h : EnterEntry s fr N saved ar i e) : EnterEntry s fr N saved ar' i e := by
  obtain ⟨⟨a, hl, ha⟩, hv⟩ := h
  refine ⟨⟨a, hl, fun E ρ T c pre no R => ha E ρ T c (g.1.trans pre) (ovf_of_grows g no) R⟩, ?_⟩
  rcases hv with hv | ⟨j, hj, a1, a2, a3, hw⟩
  · exact .inl hv
  · exact .inr ⟨j, hj, a1, a2, a3, fun E ρ T c pre no R => hw E ρ T c (g.1.trans pre) (ovf_of_grows g no) R⟩

/-- The frame-word loop's invariant. -/
def EnterInv (f s : I64) (fr : Nat) (saved : List U32) (ar0 : XA)
    (x : XA × alloc.vec.Vec opt_verify.seg.Write × I64) : Prop :=
  BeamcProofs.CertCheck.AddSound.Grows ar0 x.1 ∧ 0 ≤ x.2.2.val ∧ x.2.2.val % 8 = 0 ∧
  x.2.2.val ≤ f.val ∧ (x.2.1.val.length : Int) = 1 + x.2.2.val / 8 ∧
  x.2.1.val[0]? = some { loc := .Flags, val := opt_verify.seg.NONE } ∧
  ∀ i (hi : i + 1 < x.2.1.val.length), EnterEntry s fr saved.length saved x.1 i x.2.1.val[i + 1]

/-- The word's value: `NONE`, or (inside the saved area) the saved CSR's register. -/
theorem enter_val {w f i3 k n : I64} {saved : alloc.vec.Vec U32} {ar1 ar2 : XA} {v : U32}
    (h : (if n > 0#i64 then do
        let i6 ← f - i3
        if w >= i6 then
          if k < n then do
            let i7 ← lift (IScalar.hcast .Usize k)
            let i8 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) saved i7
            let n1 ← certcheck_mach.in_reg i8
            let (v1, ar3) ← ssa_sym.sym.Arena.intern ar1 n1
            ok (ar3, v1)
          else ok (ar1, opt_verify.seg.NONE)
        else ok (ar1, opt_verify.seg.NONE)
      else ok (ar1, opt_verify.seg.NONE)) = ok (ar2, v)) :
    (ar2 = ar1 ∧ v = opt_verify.seg.NONE) ∨
      ∃ i6 i7 i8 n1, f - i3 = ok i6 ∧ w.val ≥ i6.val ∧ k.val < n.val ∧ 0 < n.val ∧
        lift (IScalar.hcast .Usize k) = ok i7 ∧
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) saved i7 = ok i8 ∧
        certcheck_mach.in_reg i8 = ok n1 ∧ ssa_sym.sym.Arena.intern ar1 n1 = ok (v, ar2) := by
  by_cases hn : n > 0#i64
  · rw [if_pos hn] at h
    obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
    by_cases hw : w >= i6
    · rw [if_pos hw] at h
      by_cases hk : k < n
      · rw [if_pos hk] at h
        obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨v1, ar3⟩, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have hn' : (0#i64).val < n.val := hn
        have l0 : (0#i64).val = 0 := by first | rfl | decide | simp
        exact .inr ⟨i6, i7, i8, n1, hi6, hw, hk, by omega, hi7, hi8, hn1, hv1⟩
      · rw [if_neg hk] at h
        have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
        exact .inl ⟨e.1.symm, e.2.symm⟩
    · rw [if_neg hw] at h
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
      exact .inl ⟨e.1.symm, e.2.symm⟩
  · rw [if_neg hn] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    exact .inl ⟨e.1.symm, e.2.symm⟩

set_option maxHeartbeats 3000000 in
theorem enter_step {s f n : I64} {fr : Nat} {saved : alloc.vec.Vec U32} {ar0 : XA}
    (hf : f.val = fr) (hn : n.val = saved.val.length) (h8 : 8 * saved.val.length ≤ fr)
    (al : fr % 8 = 0) (small : ∀ r ∈ saved.val, r.val < 65536)
    (x x' : XA × alloc.vec.Vec opt_verify.seg.Write × I64) (inv : EnterInv f s fr saved.val ar0 x)
    (step : mach_verify.segprod.one_op_loop.body s f saved n x.1 x.2.1 x.2.2 = ok (.cont x')) :
    EnterInv f s fr saved.val ar0 x' := by
  obtain ⟨ar, ws, w⟩ := x
  obtain ⟨g0, w0, wm, wf', hlen, h0, hall⟩ := inv
  dsimp only at g0 w0 wm wf' hlen h0 hall step
  unfold mach_verify.segprod.one_op_loop.body at step
  obtain ⟨i, hi, step⟩ := (bind_eq_ok _ _ _).mp step
  by_cases hc : i <= f
  swap
  · rw [if_neg hc] at step; cases Result.ok_injective step
  rw [if_pos hc] at step
  have hcv : i.val ≤ f.val := hc
  obtain ⟨i1, hi1, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨⟨a, ar1⟩, ha, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨i4, hi4, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨i5, hi5, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨k, hk, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨⟨ar2, v⟩, hv, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨ws1, hws1, step⟩ := (bind_eq_ok _ _ _).mp step
  have e := Result.ok_injective step
  simp only [ControlFlow.cont.injEq] at e
  subst e
  have l8 : (8#i64).val = 8 := by first | rfl | decide | simp
  have vi := (i64_add hi).1
  have vi1 := (i64_sub hi1).1
  have vi2 := (i64_add hi2).1
  have vi3 := (i64_mul hi3).1
  have vi4 := (i64_sub hi4).1
  have vi5 := (i64_sub hi5).1
  rw [l8] at vi vi3
  have ga := (sp_node_at ha).1
  -- the value's arena step
  have gv : BeamcProofs.CertCheck.AddSound.Grows ar1 ar2 := by
    rcases enter_val hv with ⟨rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hv1⟩
    · exact ⟨List.prefix_refl _, id⟩
    · exact BeamcProofs.CertCheck.AddSound.intern_grows hv1
  have g2 : BeamcProofs.CertCheck.AddSound.Grows ar ar2 := grows_trans ga gv
  have hw1 := BeamcProofs.Ssa.push_ok _ _ _ hws1
  show EnterInv f s fr saved.val ar0 (ar2, ws1, i)
  unfold EnterInv
  try dsimp only
  rw [hw1]
  have hwN : (w.val.toNat : Int) = w.val := Int.toNat_of_nonneg w0
  have hidx : ws.val.length = 1 + w.val.toNat / 8 := by omega
  refine ⟨grows_trans g0 g2, by omega, by omega, by omega, ?_, ?_, fun j hj => ?_⟩
  · simp only [List.length_append, List.length_singleton]; push_cast; omega
  · rw [List.getElem?_append_left (by omega)]; exact h0
  · simp only [List.length_append, List.length_singleton] at hj
    by_cases hjl : j + 1 < ws.val.length
    · rw [List.getElem_append_left hjl]
      exact (hall j hjl).mono g2
    · have hjk : j = w.val.toNat / 8 := by omega
      rw [List.getElem_append_right (by omega)]
      have hz : j + 1 - ws.val.length = 0 := by omega
      simp only [hz, List.getElem_singleton]
      have h8j : (8 * j : Int) = w.val := by subst hjk; omega
      refine ⟨⟨a, rfl, fun E ρ T c pre no R => ?_⟩, ?_⟩
      · obtain ⟨wf, sm, pv⟩ := c
        have p1 : ar1.nodes.val <+: T.nodes.val := gv.1.trans pre
        have no1 := ovf_of_grows gv no
        obtain ⟨hat, hval⟩ := (sp_node_at ha).2 T wf p1 no1
        have hal := arith_lt hat
        have W := arith_writes (R := R) pv hat a rfl
          (ne_none_of_lt (by simpa [wArena] using hal) sm)
        rw [hval E ρ pv sm, ← I64.BitVec_ofInt_val i2, vi2, vi1, hf] at W
        have e : s.val - (fr : Int) + 8 * (j : Int) = s.val - fr + w.val := by omega
        rw [e]; exact W
      · rcases enter_val hv with ⟨-, hvn⟩ | ⟨i6, i7, i8, n1, hi6, hw6, hkn, hn0, hi7, hi8, hn1, hv1⟩
        · exact .inl hvn
        right
        have vi6 := (i64_sub hi6).1
        have hi5n : 0 ≤ i5.val := by omega
        have vk := i64_div8 hk hi5n
        have hkN : (k.val.toNat : Int) = k.val := Int.toNat_of_nonneg (by omega)
        have hmax : (saved.val.length : Int) ≤ (Usize.max : Int) := by exact_mod_cast saved.property
        have e7 : i7.val = k.val.toNat := by
          have e := (Result.ok_injective hi7).symm
          subst e
          exact hcast_usize_val (by omega) (by omega)
        obtain ⟨hl8, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi8
        have hjs : k.val.toNat < saved.val.length := by omega
        refine ⟨k.val.toNat, hjs, by omega, by omega, by omega, fun E ρ T c pre no R => ?_⟩
        obtain ⟨wf, sm, pv⟩ := c
        have hnode := (BeamcProofs.CertCheck.AddSound.intern_node hv1 pre no).1
        have hsm : (saved.val[i7.val]).val < 65536 := small _ (List.getElem_mem _)
        have hw := in_reg_w hn1 hsm hnode
        have hlt : v.val < T.nodes.val.length := (List.getElem?_eq_some_iff.mp hnode).1
        have wr := BeamcProofs.RouteB.Checker.MachStepEffect.Writes.inReg (E := E) (R := R)
          (ne_none_of_lt hlt sm) hw
        have hu : (⟨BitVec.ofNat 32 (saved.val[i7.val]).val⟩ : U32).val = (saved.val[i7.val]).val := by
          show (BitVec.ofNat 32 _).toNat = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hu] at wr
        have es : saved.val[i7.val] = saved.val[k.val.toNat] := by simp [e7]
        rw [es] at wr
        exact wr

/-- **The frame-word loop**: the flags clobber, then one memory write per word of the frame. -/
theorem enter_loop {s f n : I64} {fr : Nat} {saved : alloc.vec.Vec U32} {ar ar' : XA}
    {ws0 ws : alloc.vec.Vec opt_verify.seg.Write}
    (hf : f.val = fr) (hn : n.val = saved.val.length) (h8 : 8 * saved.val.length ≤ fr)
    (al : fr % 8 = 0) (small : ∀ r ∈ saved.val, r.val < 65536)
    (h0 : ws0.val = [{ loc := .Flags, val := opt_verify.seg.NONE }])
    (h : mach_verify.segprod.one_op_loop ar s f ws0 saved n 0#i64 = ok (ar', ws)) :
    BeamcProofs.CertCheck.AddSound.Grows ar ar' ∧ ws.val.length = 1 + fr / 8 ∧
      ws.val[0]? = some { loc := .Flags, val := opt_verify.seg.NONE } ∧
      ∀ i (hi : i + 1 < ws.val.length),
        EnterEntry s fr saved.val.length saved.val ar' i ws.val[i + 1] := by
  unfold mach_verify.segprod.one_op_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : XA × alloc.vec.Vec opt_verify.seg.Write × I64) =>
      mach_verify.segprod.one_op_loop.body s f saved n x.1 x.2.1 x.2.2)
    (EnterInv f s fr saved.val ar)
    (fun (y : XA × alloc.vec.Vec opt_verify.seg.Write) =>
      BeamcProofs.CertCheck.AddSound.Grows ar y.1 ∧ y.2.val.length = 1 + fr / 8 ∧
      y.2.val[0]? = some { loc := .Flags, val := opt_verify.seg.NONE } ∧
      ∀ i (hi : i + 1 < y.2.val.length),
        EnterEntry s fr saved.val.length saved.val y.1 i y.2.val[i + 1])
    (fun x x' inv step => enter_step hf hn h8 al small x x' inv step) ?_ _ _ ?_ h
  · rintro ⟨a, w, k⟩ ⟨a', w'⟩ ⟨g, k0, km, kf, hlen, hz, hall⟩ step
    dsimp only at g k0 km kf hlen hz hall step ⊢
    unfold mach_verify.segprod.one_op_loop.body at step
    obtain ⟨i, hi, step⟩ := (bind_eq_ok _ _ _).mp step
    by_cases hc : i <= f
    · rw [if_pos hc] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rw [if_neg hc] at step
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have hc' : ¬ i.val ≤ f.val := hc
      have vi := (i64_add hi).1
      have l8 : (8#i64).val = 8 := by first | rfl | decide | simp
      rw [l8] at vi
      refine ⟨g, by omega, hz, hall⟩
  · have l0 : (0#i64).val = 0 := by first | rfl | decide | simp
    refine ⟨⟨List.prefix_refl _, id⟩, by simp [l0], by simp [l0], by simp [l0, hf], by rw [h0]; simp [l0],
      by rw [h0]; simp, fun j hj => ?_⟩
    simp only [h0, List.length_singleton] at hj
    omega

/-! ### `FrameEnter` -/

theorem one_op_frameEnter {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {frame : U32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameEnter frame) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ f sv n ws0, lift (UScalar.hcast .I64 frame) = ok f ∧ sp - f = ok sp' ∧
      ws0.val = [{ loc := .Flags, val := opt_verify.seg.NONE }] ∧
      mach_verify.segprod.saved_csrs mf = ok sv ∧
      lift (UScalar.hcast .I64 (alloc.vec.Vec.len sv)) = ok n ∧
      mach_verify.segprod.one_op_loop ar sp f ws0 sv n 0#i64 = ok (ar', ws) ∧
      kind = .Float ∧ p' = p := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  split at h
  · have e := Result.ok_injective h; simp at e
  split at h
  · have e := Result.ok_injective h; simp at e
  split at h
  · have e := Result.ok_injective h; simp at e
  obtain ⟨f, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sp1, hsp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨fw, hfw, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws0, hws0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sv, hsv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar1, ws1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
  have efw : fw = { loc := .Flags, val := opt_verify.seg.NONE } := by
    unfold mach_verify.segprod.flags_none at hfw; exact (Result.ok_injective hfw).symm
  subst efw
  exact ⟨f, sv, n, ws0, hf, hsp, by rw [BeamcProofs.Ssa.push_ok _ _ _ hws0]; simp, hsv, hn, hl,
    rfl, rfl⟩

/-- The address a memory write names (`0` off memory). -/
def memAddr (e : opt_verify.seg.Write) : U32 :=
  match e.loc with
  | .Mem a _ => a
  | _ => 0#u32

theorem memW_mems (l : List opt_verify.seg.Write) (h : ∀ e ∈ l, ∃ a, e.loc = .Mem a 8#u8) :
    memW l = l.map (fun e => (memAddr e, e.val)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, ha⟩ := h e (by simp)
    have ih' := ih (fun e' he' => h e' (by simp [he']))
    unfold memW at ih' ⊢
    simp only [List.filterMap_cons, List.map_cons, ha, ih', memAddr]

theorem foldl_zip_maps {α β γ δ : Type} (l : List α) (F : α → β) (G : α → γ) (W : δ → β × γ → δ)
    (d : δ) : ((l.map F).zip (l.map G)).foldl W d = l.foldl (fun d e => W d (F e, G e)) d := by
  induction l generalizing d with
  | nil => rfl
  | cons e l ih => simp [ih]

theorem foldl_congr_range {α M : Type} (rest : List α) (A : α → BitVec 64) (B : Nat → BitVec 64)
    (W : M → BitVec 64 → M) (h : ∀ k (hk : k < rest.length), A rest[k] = B k) (d : M) :
    rest.foldl (fun d e => W d (A e)) d = (List.range rest.length).foldl (fun d k => W d (B k)) d := by
  have hm : rest.map A = (List.range rest.length).map B :=
    List.ext_getElem (by simp) (fun k h1 h2 => by simp [h])
  calc rest.foldl (fun d e => W d (A e)) d = (rest.map A).foldl W d := by simp [List.foldl_map]
    _ = ((List.range rest.length).map B).foldl W d := by rw [hm]
    _ = _ := by simp [List.foldl_map]

theorem addr_eq (b : BitVec 64) (s : I64) (fr i : Nat) :
    b + BitVec.ofInt 64 (s.val - fr + 8 * i) =
      b + s.bv - BitVec.ofNat 64 fr + BitVec.ofNat 64 (8 * i) := by
  have e : s.val - (fr : Int) + 8 * (i : Int) = s.val + (-(fr : Int)) + ((8 * i : Nat) : Int) := by
    push_cast; ring
  rw [e, BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast,
    BitVec.ofInt_natCast, I64.BitVec_ofInt_val]
  simp only [sub_eq_add_neg, add_assoc]

set_option maxHeartbeats 3000000 in
/-- **E2 `FrameEnter`** (x86): the step writes every word of the new frame (`NONE`, or at saved
CSR `j`'s slot that register), keeps every register but SP, clobbers the flags; SP moves down by
`frame` (`PinInv` at `d - frame`). The machine half: `FrameEnterPost` for the function's saved
CSRs, the frame holds them and is word-aligned, the saved CSRs are register numbers, `ctx` is not
SP. -/
theorem e2_frameEnter {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {frame : U32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameEnter frame) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub'))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T) (pre : ar'.nodes.val <+: T.nodes.val)
    (no : ar'.overflow = false) {m m' : BeamcProofs.Sim.MState}
    (hsp : p.ri.sp.val = BeamcProofs.Sim.MachEv.Arch.x86.spReg)
    (mach : ∀ sv, mach_verify.segprod.saved_csrs mf = ok sv →
      BeamcProofs.Sim.MachEv.FrameEnterPost BeamcProofs.Sim.MachEv.Arch.x86 (sv.val.map (·.val))
        frame.val m m' ∧ 8 * sv.val.length ≤ frame.val ∧ frame.val % 8 = 0 ∧
        (∀ r ∈ sv.val, r.val < 65536) ∧ p.ri.ctx.val ≠ BeamcProofs.Sim.MachEv.Arch.x86.spReg)
    (pin : PinInv p E m sp) :
    kind = .Float ∧
      StepEffectPin (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val p.ri.sp.val p.ri.ctx.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p := by
  obtain ⟨f, sv, n, ws0, hf, hsp', h0, hsv, hn, hl, rfl, rfl⟩ := one_op_frameEnter h
  obtain ⟨post, h8, al, small, hcsp⟩ := mach sv hsv
  have hfb : frame.val ≤ 4294967295 := by scalar_tac
  have hfv : f.val = (frame.val : Int) := by
    have e := (Result.ok_injective hf).symm; subst e
    exact hcast_i64_small (by omega)
  have hlen8 : sv.val.length < 2 ^ 63 := by omega
  have hnv : n.val = (sv.val.length : Int) := by
    have e := (Result.ok_injective hn).symm; subst e
    exact hcast_i64_small (by simpa using hlen8)
  obtain ⟨g, hlen, hz, hall⟩ := enter_loop hfv hnv h8 al small h0 hl
  obtain ⟨rsp, rkeep, -, -, -⟩ := BeamcProofs.RouteB.Checker.FrameStep.frameEnter_regs post
  have rpc : m'.pc = m.pc + 1 := post.2.2.2.2.2.1
  have pv := c.2.2
  have spv : m.regs BeamcProofs.Sim.MachEv.Arch.x86.spReg = E.spEntry + sp.bv := by
    rw [← hsp]; exact pin.2
  have fbv : I64.bv f = BitVec.ofNat 64 frame.val := by
    have := I64.BitVec_ofInt_val f
    rw [hfv, BitVec.ofInt_natCast] at this
    exact this.symm
  -- the writes: the flags clobber, then the frame's words
  obtain ⟨x0, rest, hws⟩ : ∃ x0 rest, ws.val = x0 :: rest := by
    cases e : ws.val with
    | nil => rw [e] at hlen; simp at hlen
    | cons x r => exact ⟨x, r, rfl⟩
  have hx0 : x0 = { loc := .Flags, val := opt_verify.seg.NONE } := by
    rw [hws] at hz; simpa using hz
  subst hx0
  have hrl : rest.length = frame.val / 8 := by rw [hws] at hlen; simp at hlen; omega
  have ent : ∀ i (hi : i < rest.length), EnterEntry sp frame.val sv.val.length sv.val ar' i rest[i] := by
    intro i hi
    have := hall i (by rw [hws]; simp; omega)
    simpa [hws] using this
  have mems : ∀ e ∈ rest, ∃ a, e.loc = .Mem a 8#u8 := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨⟨a, ha, -⟩, -⟩ := ent i hi
    exact ⟨a, ha⟩
  have hmw : memW ws.val = rest.map (fun e => (memAddr e, e.val)) := by
    rw [hws, ← memW_mems rest mems]
    simp [memW]
  -- the address of word `i` is `SP' + 8 i`
  have addr : ∀ (ρ' : Nat → BitVec 64), PathVal (wArena T) E ρ' → ∀ i (hi : i < rest.length),
      evalW (wArena T) E ρ' (Reads.ofState m) ((memAddr rest[i]).val + 1) (memAddr rest[i]).val =
        m.regs BeamcProofs.Sim.MachEv.Arch.x86.spReg - BitVec.ofNat 64 frame.val +
          BitVec.ofNat 64 (8 * i) := by
    intro ρ' pv' i hi
    obtain ⟨⟨a, ha, hw⟩, -⟩ := ent i hi
    have hm : memAddr rest[i] = a := by simp [memAddr, ha]
    rw [hm, (hw E ρ T c pre no (Reads.ofState m)).eval pv', addr_eq, spv]
  have noReg : ∀ (r : U32) k (hk : k < ws.val.length), ws.val[k].loc ≠ .Reg r := by
    intro r k hk hl'
    rcases Nat.eq_zero_or_pos k with rfl | kp
    · simp [hws] at hl'
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      obtain ⟨⟨a, ha, -⟩, -⟩ := ent i (by rw [hws] at hk; simpa using hk)
      have : ws.val[i + 1] = rest[i]'(by rw [hws] at hk; simpa using hk) := by simp [hws]
      rw [this, ha] at hl'; cases hl'
  refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, rpc, ⟨?_, ?_⟩, rfl⟩
  · -- regW: no register write
    intro r i hw
    obtain ⟨k, hk, hl', -⟩ := hw
    exact absurd hl' (noReg r k hk)
  · -- regK
    intro r hr1 _ _
    simp only [BeamcProofs.RouteB.Checker.MachStepEffect.ofState_reg]
    exact rkeep r.val (by rw [← hsp]; exact hr1)
  · -- flagsW: the flags write is `NONE`
    intro i hw
    obtain ⟨k, hk, hl', hv, hne, -⟩ := hw
    rcases Nat.eq_zero_or_pos k with rfl | kp
    · simp only [hws, List.getElem_cons_zero] at hv
      exact absurd (hv ▸ seg_none_val) hne
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      obtain ⟨⟨a, ha, -⟩, -⟩ := ent i (by rw [hws] at hk; simpa using hk)
      have : ws.val[i + 1] = rest[i]'(by rw [hws] at hk; simpa using hk) := by simp [hws]
      rw [this, ha] at hl'; cases hl'
  · -- flagsK: the flags are written
    intro hnw
    exact (hnw { loc := .Flags, val := opt_verify.seg.NONE } (by rw [hws]; exact List.mem_cons_self) rfl).elim
  · -- memory: every word of the frame, read back from the memory after the step
    intro ρ' pv'
    refine ⟨rest.map (fun e => m'.mem.read64
        (evalW (wArena T) E ρ' (Reads.ofState m) ((memAddr e).val + 1) (memAddr e).val)),
      by simp [hmw], ?_, ?_⟩
    · intro k hk hv hne
      simp only [hmw, List.getElem_map] at hne ⊢
      have hk' : k < rest.length := by simpa [hmw] using hk
      obtain ⟨-, hval⟩ := ent k hk'
      rcases hval with hn' | ⟨j, hj, hjn, hjf, hkj, hw⟩
      · exact absurd (by rw [hn']; exact seg_none_val) hne
      rw [(hw E ρ T c pre no (Reads.ofState m)).eval pv', addr ρ' pv' k hk', hkj]
      have sl := BeamcProofs.RouteB.Checker.FrameStep.frameEnter_slot post j (by simpa using hj)
      simp only [List.getElem_map, List.length_map] at sl
      simp only [BeamcProofs.Sim.MachEv.Arch.x86] at sl
      simp only [BeamcProofs.RouteB.Checker.MachStepEffect.ofState_reg]
      exact sl
    · simp only [BeamcProofs.RouteB.Checker.MachStepEffect.ofState_mem]
      rw [hmw, foldl_zip_maps]
      have em := BeamcProofs.RouteB.Checker.FrameStep.frameEnter_mem post al (by omega)
      simp only at em
      have key := foldl_congr_range rest
        (fun e => evalW (wArena T) E ρ' (Reads.ofState m) ((memAddr e).val + 1) (memAddr e).val)
        (fun k => m.regs BeamcProofs.Sim.MachEv.Arch.x86.spReg - BitVec.ofNat 64 frame.val +
          BitVec.ofNat 64 (8 * k))
        (fun X a => X.write64 a (m'.mem.read64 a)) (fun k hk => addr ρ' pv' k hk) m.mem
      rw [hrl] at key
      exact em.symm.trans key.symm
  · -- ctx is kept
    rw [rkeep p'.ri.ctx.val hcsp]
    exact pin.1
  · -- SP moves down by `frame`
    have e := (i64_sub hsp').2
    rw [hsp, rsp, spv, e, fbv]
    simp only [sub_eq_add_neg, add_assoc]

/-! ## `gc_roots`: the producer facts the Gc step needs (`Slots8`, slot addresses are trees) -/

/-- A root location `gc_roots` emits: a register, or an 8-byte stack slot whose address node is an
`SpEntry`-offset arithmetic tree (`AT`, hence a machine tree) in every later arena. -/
def RootOK (ar : XA) (l : opt_verify.seg.Loc) : Prop :=
  (∃ r, l = .Reg r) ∨ ∃ a, ∃ d : I64, l = .Mem a 8#u8 ∧
    ∀ T : XA, WFC T → ar.nodes.val <+: T.nodes.val → ar.overflow = false →
      AT T a ∧ ∀ E ρ, PathVal (wArena T) E ρ → T.nodes.val.length ≤ 4294967295 →
        ρ a.val = E.spEntry + d.bv

theorem RootOK.mono {ar ar' : XA} {l : opt_verify.seg.Loc}
    (g : BeamcProofs.CertCheck.AddSound.Grows ar ar') (h : RootOK ar l) : RootOK ar' l := by
  rcases h with h | ⟨a, d, rfl, hw⟩
  · exact .inl h
  · exact .inr ⟨a, d, rfl, fun T wf pre no => hw T wf (g.1.trans pre) (ovf_of_grows g no)⟩

/-- The argument-register loops (no safepoint): registers only. -/
theorem gc_roots_regs {p : mach_verify.segprod.Prod} {r0 roots : alloc.vec.Vec opt_verify.seg.Loc}
    {i : Usize}
    (h0 : ∀ l ∈ r0.val, ∃ r, l = .Reg r)
    (h : mach_verify.segprod.gc_roots_loop0 p r0 i = ok roots ∨
      mach_verify.segprod.gc_roots_loop2 p r0 i = ok roots) :
    ∀ l ∈ roots.val, ∃ r, l = .Reg r := by
  have key : ∀ (x : alloc.vec.Vec opt_verify.seg.Loc × Usize)
      (y : ControlFlow (alloc.vec.Vec opt_verify.seg.Loc × Usize) (alloc.vec.Vec opt_verify.seg.Loc)),
      (∀ l ∈ x.1.val, ∃ r, l = .Reg r) →
      (do
        let i1 := alloc.vec.Vec.len p.ri.args
        if x.2 < i1 then
          let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args x.2
          let i3 ← lift (UScalar.cast .U32 i2)
          let roots1 ← alloc.vec.Vec.push x.1 (opt_verify.seg.Loc.Reg i3)
          let i4 ← x.2 + 1#usize
          ok (ControlFlow.cont (roots1, i4))
        else ok (ControlFlow.done x.1)) = ok y →
      match y with
      | .cont x' => ∀ l ∈ x'.1.val, ∃ r, l = .Reg r
      | .done z => ∀ l ∈ z.val, ∃ r, l = .Reg r := by
    rintro ⟨rs, k⟩ y hx step
    dsimp only at hx step
    by_cases hk : k < alloc.vec.Vec.len p.ri.args
    · rw [if_pos hk] at step
      obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rs1, hrs1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i4, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      dsimp only
      rw [BeamcProofs.Ssa.push_ok _ _ _ hrs1]
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact hx l hl
      · simp at hl; exact ⟨_, hl⟩
    · rw [if_neg hk] at step
      cases Result.ok_injective step
      exact hx
  rcases h with h | h
  · unfold mach_verify.segprod.gc_roots_loop0 at h
    refine BeamcProofs.Opt.Escape.loop_success
      (fun (x : alloc.vec.Vec opt_verify.seg.Loc × Usize) =>
        mach_verify.segprod.gc_roots_loop0.body p x.1 x.2)
      (fun x => ∀ l ∈ x.1.val, ∃ r, l = .Reg r) (fun z => ∀ l ∈ z.val, ∃ r, l = .Reg r)
      (fun x x' hx st => key x (.cont x') hx st) (fun x z hx st => key x (.done z) hx st) _ _ h0 h
  · unfold mach_verify.segprod.gc_roots_loop2 at h
    refine BeamcProofs.Opt.Escape.loop_success
      (fun (x : alloc.vec.Vec opt_verify.seg.Loc × Usize) =>
        mach_verify.segprod.gc_roots_loop2.body p x.1 x.2)
      (fun x => ∀ l ∈ x.1.val, ∃ r, l = .Reg r) (fun z => ∀ l ∈ z.val, ∃ r, l = .Reg r)
      (fun x x' hx st => key x (.cont x') hx st) (fun x z hx st => key x (.done z) hx st) _ _ h0 h

set_option maxHeartbeats 3000000 in
/-- The safepoint loop: registers, and stack slots at `sp_node (sp + slot)`. -/
theorem gc_roots_loop1_spec {sp : I64} {rs : alloc.vec.Vec beamc_core.abi.StackMapRoot}
    {ar ar' : XA} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.gc_roots_loop1 ar sp (alloc.vec.Vec.new opt_verify.seg.Loc) rs 0#usize =
      ok (roots, ar')) :
    BeamcProofs.CertCheck.AddSound.Grows ar ar' ∧ ∀ l ∈ roots.val, RootOK ar' l := by
  unfold mach_verify.segprod.gc_roots_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : XA × alloc.vec.Vec opt_verify.seg.Loc × Usize) =>
      mach_verify.segprod.gc_roots_loop1.body sp rs x.1 x.2.1 x.2.2)
    (fun x => BeamcProofs.CertCheck.AddSound.Grows ar x.1 ∧ ∀ l ∈ x.2.1.val, RootOK x.1 l)
    (fun y => BeamcProofs.CertCheck.AddSound.Grows ar y.2 ∧ ∀ l ∈ y.1.val, RootOK y.2 l)
    ?_ ?_ _ _ ⟨⟨List.prefix_refl _, id⟩, by simp⟩ h
  · rintro ⟨a0, r0, k⟩ x' ⟨g, hx⟩ step
    dsimp only at g hx step
    unfold mach_verify.segprod.gc_roots_loop1.body at step
    by_cases hk : k < alloc.vec.Vec.len rs
    swap
    · rw [if_neg hk] at step; cases Result.ok_injective step
    rw [if_pos hk] at step
    obtain ⟨r, -, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨⟨ar1, roots1⟩, hm, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
    cases Result.ok_injective step
    dsimp only
    -- the one root
    have regPush : ∀ (x : U32) (v : alloc.vec.Vec opt_verify.seg.Loc),
        alloc.vec.Vec.push r0 (opt_verify.seg.Loc.Reg x) = ok v → ∀ l ∈ v.val, RootOK a0 l := by
      intro x v hv l hl
      rw [BeamcProofs.Ssa.push_ok _ _ _ hv] at hl
      rcases List.mem_append.mp hl with hl | hl
      · exact hx l hl
      · simp at hl; exact .inl ⟨_, hl⟩
    split at hm
    · -- a register
      obtain ⟨idx, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨v, hv, hm⟩ := (bind_eq_ok _ _ _).mp hm
      have e := Result.ok_injective hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨g, ?_⟩
      by_cases h0 : idx >= 0#i64
      · rw [if_pos h0] at hv
        obtain ⟨i2, -, hv⟩ := (bind_eq_ok _ _ _).mp hv
        obtain ⟨s, -, hv⟩ := (bind_eq_ok _ _ _).mp hv
        by_cases h3 : i2 < Slice.len s
        · rw [if_pos h3] at hv
          obtain ⟨i4, -, hv⟩ := (bind_eq_ok _ _ _).mp hv
          obtain ⟨i5, -, hv⟩ := (bind_eq_ok _ _ _).mp hv
          obtain ⟨i6, -, hv⟩ := (bind_eq_ok _ _ _).mp hv
          exact regPush _ _ hv
        · rw [if_neg h3] at hv
          exact regPush _ _ hv
      · rw [if_neg h0] at hv
        exact regPush _ _ hv
    · -- a stack slot
      obtain ⟨i2, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
      split at hm
      · -- a negative slot offset: refused (`Reg NONE`)
        obtain ⟨rs2, hrs2, hm⟩ := (bind_eq_ok _ _ _).mp hm
        have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨g, regPush _ _ hrs2⟩
      obtain ⟨i2', -, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨i3, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨⟨a, ar2⟩, ha, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨rs2, hrs2, hm⟩ := (bind_eq_ok _ _ _).mp hm
      have e := Result.ok_injective hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨ga, hat⟩ := sp_node_at ha
      refine ⟨grows_trans g ga, fun l hl => ?_⟩
      rw [BeamcProofs.Ssa.push_ok _ _ _ hrs2] at hl
      rcases List.mem_append.mp hl with hl | hl
      · exact (hx l hl).mono ga
      · simp at hl
        subst hl
        exact .inr ⟨a, i3, rfl, fun T wf pre no => hat T wf pre no⟩
    · -- the saved-CSR mask: nothing
      have e := Result.ok_injective hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨g, hx⟩
  · rintro ⟨a0, r0, k⟩ ⟨roots', ar''⟩ ⟨g, hx⟩ step
    dsimp only at g hx step ⊢
    unfold mach_verify.segprod.gc_roots_loop1.body at step
    by_cases hk : k < alloc.vec.Vec.len rs
    · rw [if_pos hk] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rw [if_neg hk] at step
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨g, hx⟩


set_option maxHeartbeats 3000000 in
/-- The safepoint loop: registers, and stack slots at `sp_node (sp + slot)`. -/
theorem gc_roots_loop3_spec {sp : I64} {rs : alloc.vec.Vec beamc_core.abi.StackMapRoot}
    {ar ar' : XA} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.gc_roots_loop3 ar sp (alloc.vec.Vec.new opt_verify.seg.Loc) rs 0#usize =
      ok (roots, ar')) :
    BeamcProofs.CertCheck.AddSound.Grows ar ar' ∧ ∀ l ∈ roots.val, RootOK ar' l := by
  unfold mach_verify.segprod.gc_roots_loop3 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : XA × alloc.vec.Vec opt_verify.seg.Loc × Usize) =>
      mach_verify.segprod.gc_roots_loop3.body sp rs x.1 x.2.1 x.2.2)
    (fun x => BeamcProofs.CertCheck.AddSound.Grows ar x.1 ∧ ∀ l ∈ x.2.1.val, RootOK x.1 l)
    (fun y => BeamcProofs.CertCheck.AddSound.Grows ar y.2 ∧ ∀ l ∈ y.1.val, RootOK y.2 l)
    ?_ ?_ _ _ ⟨⟨List.prefix_refl _, id⟩, by simp⟩ h
  · rintro ⟨a0, r0, k⟩ x' ⟨g, hx⟩ step
    dsimp only at g hx step
    unfold mach_verify.segprod.gc_roots_loop3.body at step
    by_cases hk : k < alloc.vec.Vec.len rs
    swap
    · rw [if_neg hk] at step; cases Result.ok_injective step
    rw [if_pos hk] at step
    obtain ⟨r, -, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨⟨ar1, roots1⟩, hm, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
    cases Result.ok_injective step
    dsimp only
    -- the one root
    have regPush : ∀ (x : U32) (v : alloc.vec.Vec opt_verify.seg.Loc),
        alloc.vec.Vec.push r0 (opt_verify.seg.Loc.Reg x) = ok v → ∀ l ∈ v.val, RootOK a0 l := by
      intro x v hv l hl
      rw [BeamcProofs.Ssa.push_ok _ _ _ hv] at hl
      rcases List.mem_append.mp hl with hl | hl
      · exact hx l hl
      · simp at hl; exact .inl ⟨_, hl⟩
    split at hm
    · -- a register
      obtain ⟨idx, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨v, hv, hm⟩ := (bind_eq_ok _ _ _).mp hm
      have e := Result.ok_injective hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨g, ?_⟩
      by_cases h0 : idx >= 0#i64
      · rw [if_pos h0] at hv
        obtain ⟨i2, -, hv⟩ := (bind_eq_ok _ _ _).mp hv
        obtain ⟨s, -, hv⟩ := (bind_eq_ok _ _ _).mp hv
        by_cases h3 : i2 < Slice.len s
        · rw [if_pos h3] at hv
          obtain ⟨i4, -, hv⟩ := (bind_eq_ok _ _ _).mp hv
          obtain ⟨i5, -, hv⟩ := (bind_eq_ok _ _ _).mp hv
          obtain ⟨i6, -, hv⟩ := (bind_eq_ok _ _ _).mp hv
          exact regPush _ _ hv
        · rw [if_neg h3] at hv
          exact regPush _ _ hv
      · rw [if_neg h0] at hv
        exact regPush _ _ hv
    · -- a stack slot
      obtain ⟨i2, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
      split at hm
      · -- a negative slot offset: refused (`Reg NONE`)
        obtain ⟨rs2, hrs2, hm⟩ := (bind_eq_ok _ _ _).mp hm
        have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨g, regPush _ _ hrs2⟩
      obtain ⟨i2', -, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨i3, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨⟨a, ar2⟩, ha, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨rs2, hrs2, hm⟩ := (bind_eq_ok _ _ _).mp hm
      have e := Result.ok_injective hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨ga, hat⟩ := sp_node_at ha
      refine ⟨grows_trans g ga, fun l hl => ?_⟩
      rw [BeamcProofs.Ssa.push_ok _ _ _ hrs2] at hl
      rcases List.mem_append.mp hl with hl | hl
      · exact (hx l hl).mono ga
      · simp at hl
        subst hl
        exact .inr ⟨a, i3, rfl, fun T wf pre no => hat T wf pre no⟩
    · -- the saved-CSR mask: nothing
      have e := Result.ok_injective hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨g, hx⟩
  · rintro ⟨a0, r0, k⟩ ⟨roots', ar''⟩ ⟨g, hx⟩ step
    dsimp only at g hx step ⊢
    unfold mach_verify.segprod.gc_roots_loop3.body at step
    by_cases hk : k < alloc.vec.Vec.len rs
    · rw [if_pos hk] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rw [if_neg hk] at step
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨g, hx⟩

/-- **`gc_roots`**: the arena grows; every root is a register or an 8-byte stack slot at an
`SpEntry`-offset tree (`RootOK`). -/
theorem gc_roots_spec {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {safepoint : U32} {sp : I64} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.gc_roots p mf ar safepoint sp = ok (roots, ar')) :
    BeamcProofs.CertCheck.AddSound.Grows ar ar' ∧ ∀ l ∈ roots.val, RootOK ar' l := by
  unfold mach_verify.segprod.gc_roots at h
  have nil : ∀ l ∈ (alloc.vec.Vec.new opt_verify.seg.Loc).val, ∃ r, l = .Reg r := by simp
  have refused : ∀ rs : alloc.vec.Vec opt_verify.seg.Loc,
      alloc.vec.Vec.push (alloc.vec.Vec.new opt_verify.seg.Loc)
        (opt_verify.seg.Loc.Reg opt_verify.seg.NONE) = ok rs → ∀ l ∈ rs.val, RootOK ar l := by
    intro rs hrs l hl
    rw [BeamcProofs.Ssa.push_ok _ _ _ hrs] at hl
    simp at hl; exact .inl ⟨_, hl⟩
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  repeat' (first
    | split at h
    | (dsimp only at h; split at h)
    | (obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; dsimp only at h; split at h))
  all_goals (try dsimp only at h)
  all_goals first
    | (obtain ⟨rs, hrs, h⟩ := (bind_eq_ok _ _ _).mp h
       have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
       obtain ⟨rfl, rfl⟩ := e
       first
         | exact ⟨⟨List.prefix_refl _, id⟩, refused rs hrs⟩
         | exact ⟨⟨List.prefix_refl _, id⟩, fun l hl => .inl (gc_roots_regs nil (.inl hrs) l hl)⟩
         | exact ⟨⟨List.prefix_refl _, id⟩, fun l hl => .inl (gc_roots_regs nil (.inr hrs) l hl)⟩)
    | (obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
       obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
       first | exact gc_roots_loop1_spec h | exact gc_roots_loop3_spec h)
    | (obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
       first | exact gc_roots_loop1_spec h | exact gc_roots_loop3_spec h)
    | (first | exact gc_roots_loop1_spec h | exact gc_roots_loop3_spec h)

/-- **`Slots8`'s producer half**: every memory root `gc_roots` emits is 8 bytes wide. -/
theorem gc_roots_slots8 {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {safepoint : U32} {sp : I64} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.gc_roots p mf ar safepoint sp = ok (roots, ar')) :
    ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val → w = 8#u8 := by
  intro ad w hm
  rcases (gc_roots_spec h).2 _ hm with ⟨r, hr⟩ | ⟨a, d, hr, -⟩
  · cases hr
  · cases hr; rfl

/-- **Slot addresses are trees**: a memory root's address node is an `SpEntry`-offset arithmetic
tree (`AT`, a machine tree) worth `SpEntry + d` in every later admissible arena. -/
theorem gc_roots_at {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {safepoint : U32} {sp : I64} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.gc_roots p mf ar safepoint sp = ok (roots, ar')) :
    ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val → ∃ d : I64,
      ∀ T : XA, WFC T → ar'.nodes.val <+: T.nodes.val → ar'.overflow = false →
        AT T ad ∧ ∀ E ρ, PathVal (wArena T) E ρ → T.nodes.val.length ≤ 4294967295 →
          ρ ad.val = E.spEntry + d.bv := by
  intro ad w hm
  rcases (gc_roots_spec h).2 _ hm with ⟨r, hr⟩ | ⟨a, d, hr, hw⟩
  · cases hr
  · cases hr; exact ⟨d, hw⟩

/-! ## T11 / E2-PPROP: the fold of a call's exception check (producer side) -/

/-- The ops strictly between `a` and `b` are labels that are not cuts. -/
def NCL (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction) (a b : Nat) : Prop :=
  ∀ j, a < j → j < b → ∃ x, mf.ops.val[j]? = some (.Label x) ∧ mach_verify.segprod.cut_of p x = ok opt_verify.seg.NONE

theorem NCL.empty {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {a : Nat} :
    NCL p mf a (a + 1) := fun j h1 h2 => absurd h2 (by omega)

theorem NCL.snoc {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {a b : Nat}
    {x : U32} (h : NCL p mf a b) (hx : mf.ops.val[b]? = some (.Label x))
    (hc : mach_verify.segprod.cut_of p x = ok opt_verify.seg.NONE) : NCL p mf a (b + 1) := by
  intro j h1 h2
  rcases Nat.lt_or_ge j b with hj | hj
  · exact h j h1 hj
  · obtain rfl : j = b := by omega
    exact ⟨x, hx, hc⟩

/-- Non-cut labels strictly between `a` and `b` (`hopped = false`), or with one tail-merged
`Jmp l` at `j` jumping to `p.label_pos[l] = tgt` (`tgt ≠ NOPOS`, `tgt.val ≠ j`,
`tgt.val < mf.ops.val.length`) and non-cut labels from `a` to `j` and from `tgt` to `b`
(`hopped = true`). -/
def PropSeg (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction)
    (a b : Nat) (hopped : Bool) : Prop :=
  if hopped then
    ∃ (j : Nat) (l : U32) (tgt : Usize),
      a < j ∧ j < mf.ops.val.length ∧
      mf.ops.val[j]? = some (.Jmp l) ∧
      p.label_pos.val[l.val]? = some tgt ∧
      tgt ≠ mach_verify.segprod.NOPOS ∧
      tgt.val ≠ j ∧ tgt.val < mf.ops.val.length ∧
      tgt.val < b ∧
      NCL p mf a j ∧ NCL p mf tgt.val b
  else
    a < b ∧ NCL p mf a b

theorem PropSeg.empty {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} (a : Nat) :
    PropSeg p mf a (a + 1) false :=
  ⟨by omega, NCL.empty⟩

theorem PropSeg.snoc {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {a b : Nat} {hp : Bool} (s : PropSeg p mf a b hp) {x : U32}
    (hx : mf.ops.val[b]? = some (.Label x))
    (hc : mach_verify.segprod.cut_of p x = ok opt_verify.seg.NONE) :
    PropSeg p mf a (b + 1) hp := by
  cases hp
  · dsimp only [PropSeg] at s ⊢
    exact ⟨Nat.lt_succ_of_lt s.1, s.2.snoc hx hc⟩
  · dsimp only [PropSeg] at s ⊢
    obtain ⟨j, l, tgt, h1, h2, h3, h4, h5, h6, h7, h8, n1, n2⟩ := s
    exact ⟨j, l, tgt, h1, h2, h3, h4, h5, h6, h7, by omega, n1, n2.snoc hx hc⟩

theorem PropSeg.hop {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {a j : Nat} (s : PropSeg p mf a j false) {l : U32} {tgt : Usize}
    (hj : j < mf.ops.val.length) (hjp : mf.ops.val[j]? = some (.Jmp l))
    (hlp : p.label_pos.val[l.val]? = some tgt) (hnp : tgt ≠ mach_verify.segprod.NOPOS)
    (hne : tgt.val ≠ j) (hlt : tgt.val < mf.ops.val.length) :
    PropSeg p mf a (tgt.val + 1) true :=
  ⟨j, l, tgt, s.1, hj, hjp, hlp, hnp, hne, hlt, by omega, s.2, NCL.empty⟩

/-- **The propagation block** after label position `lp`: `MovRI cret, THE_NON_VALUE`,
optionally followed by at most one tail-merged `Jmp` (forward or backward), the function's own
`FrameExit` (none when frameless), `Ret`, with only non-cut labels around them. -/
def PropBlock (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction) (lp : Nat) : Prop :=
  ∃ i0 i2, lp < i0 ∧
    mf.ops.val[i0]? = some (.MovRI p.ri.cret abi.TERM_THE_NON_VALUE) ∧ NCL p mf lp i0 ∧
    mf.ops.val[i2]? = some .Ret ∧
    ((p.frame = none ∧ ∃ hp, PropSeg p mf i0 i2 hp) ∨
      ∃ f i1 h1 h2, p.frame = some f ∧ (h1 && h2) = false ∧
        mf.ops.val[i1]? = some (.FrameExit f) ∧
        PropSeg p mf i0 i1 h1 ∧ PropSeg p mf i1 i2 h2)

/-- The scan's invariant: state `s` at op `i`, `hopped` flag `hp`. -/
def PBInv (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction) (lp : Nat)
    (x : U8 × Usize × Bool) : Prop :=
  (x.1.val = 0 ∧ x.2.2 = false ∧ lp < x.2.1.val ∧ NCL p mf lp x.2.1.val) ∨
  (x.1.val = 1 ∧ ∃ i0, lp < i0 ∧
     mf.ops.val[i0]? = some (.MovRI p.ri.cret abi.TERM_THE_NON_VALUE) ∧ NCL p mf lp i0 ∧
     p.frame.isSome ∧ PropSeg p mf i0 x.2.1.val x.2.2) ∨
  (x.1.val = 2 ∧ ∃ i0 i1 h1 h2, lp < i0 ∧
     mf.ops.val[i0]? = some (.MovRI p.ri.cret abi.TERM_THE_NON_VALUE) ∧ NCL p mf lp i0 ∧
     (h1 && h2) = false ∧ (h1 || h2) = x.2.2 ∧
     ((p.frame = none ∧ i1 = i0 ∧ h1 = false) ∨
       ∃ f, p.frame = some f ∧ mf.ops.val[i1]? = some (.FrameExit f) ∧ PropSeg p mf i0 i1 h1) ∧
     PropSeg p mf i1 x.2.1.val h2) ∨
  (x.1.val = 3 ∧ PropBlock p mf lp) ∨ x.1.val = 4

theorem opt_eq_true {a b : Option U32}
    (h : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 a b = ok true) :
    a = b := by
  unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at h
  cases a <;> cases b <;>
    simp_all [BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.cmp.PartialEqU32, read_discriminant] <;>
    first | decide | (revert h; decide) | skip

set_option maxHeartbeats 3000000 in
theorem pb_step {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {lp : Nat}
    (x x' : U8 × Usize × Bool) (inv : PBInv p mf lp x)
    (step : mach_verify.segprod.prop_from_loop.body p.ri.pool p.ri.falloc p.ri.args p.ri.rets p.ri.s0 p.ri.s1
      p.ri.sp p.ri.ctx p.ri.reds p.ri.heap p.ri.cret p.ri.fs0 p.ri.fs1 p.label_pos p.cut_of p.frame p.steps p.ends
      p.resolved p.resolver_pos p.last_callind p.exc_branches mf p.ri.cret x.1 x.2.1 x.2.2 = ok (.cont x')) :
    PBInv p mf lp x' := by
  obtain ⟨s, i, hp⟩ := x
  dsimp only [PBInv] at inv
  dsimp only at step
  unfold mach_verify.segprod.prop_from_loop.body at step
  by_cases hs : s < 3#u8
  swap
  · rw [if_neg hs] at step; cases Result.ok_injective step
  rw [if_pos hs] at step
  have hs' : s.val < 3 := hs
  by_cases hi : i < alloc.vec.Vec.len mf.ops
  swap
  · rw [if_neg hi] at step; cases Result.ok_injective step
  rw [if_pos hi] at step
  obtain ⟨mo, hmo, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨⟨st1, i12, hp1⟩, hst1, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨i8, hi8, step⟩ := (bind_eq_ok _ _ _).mp step
  cases Result.ok_injective step
  obtain ⟨hl, hmoe⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
  have hget : mf.ops.val[i.val]? = some mo := by rw [hmoe]; simp
  have hi8v : i8.val = i12.val + 1 := by
    have := UScalar.add_equiv i12 1#usize; rw [hi8] at this; simp at this; omega
  have four : PBInv p mf lp (4#u8, i8, hp1) := .inr (.inr (.inr (.inr rfl)))
  cases mo
  all_goals first
    | (have e := Result.ok_injective hst1; cases e; exact four)
    | skip
  case Label x =>
    obtain ⟨c, hb, hst1⟩ := (bind_eq_ok _ _ _).mp hst1
    obtain ⟨st2, hst2, hst1⟩ := (bind_eq_ok _ _ _).mp hst1
    have e := Result.ok_injective hst1; cases e
    by_cases hcn : c = opt_verify.seg.NONE
    · subst hcn
      rw [if_neg (by simp)] at hst2
      have e2 := Result.ok_injective hst2; subst e2
      have hc : mach_verify.segprod.cut_of p x = ok opt_verify.seg.NONE := hb
      dsimp only [PBInv]
      rw [hi8v]
      rcases inv with ⟨h0, hhp, hlt, n0⟩ | ⟨h1, i0, a0, c0, d0, e0, s1⟩ |
        ⟨h2, i0, i1, h1', h2', a0, c0, d0, hh, hor, f0, s2⟩ | ⟨h3, -⟩ | h4
      · exact .inl ⟨h0, hhp, by omega, n0.snoc hget hc⟩
      · exact .inr (.inl ⟨h1, i0, a0, c0, d0, e0, s1.snoc hget hc⟩)
      · exact .inr (.inr (.inl ⟨h2, i0, i1, h1', h2', a0, c0, d0, hh, hor, f0, s2.snoc hget hc⟩))
      · omega
      · omega
    · rw [if_pos (by simpa using hcn)] at hst2
      have e2 := Result.ok_injective hst2; subst e2; exact four
  case MovRI dst imm =>
    obtain ⟨st2, hst2, hst1⟩ := (bind_eq_ok _ _ _).mp hst1
    have e := Result.ok_injective hst1; cases e
    dsimp only [PBInv]
    rw [hi8v]
    by_cases c0 : s = 0#u8
    · rw [if_pos c0] at hst2
      by_cases c1 : dst = p.ri.cret
      · rw [if_pos c1] at hst2
        by_cases c2 : imm = abi.TERM_THE_NON_VALUE
        · rw [if_pos c2] at hst2
          subst c1 c2
          have ⟨hhp, hlt, n0⟩ : hp = false ∧ lp < i.val ∧ NCL p mf lp i.val := by
            have v0 : s.val = 0 := by rw [c0]; rfl
            rcases inv with ⟨-, hhp, hlt, n0⟩ | ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨h3, -⟩ | h4
            · exact ⟨hhp, hlt, n0⟩
            all_goals omega
          by_cases fs : core.option.Option.is_some p.frame = true
          · rw [if_pos fs] at hst2
            have e2 := Result.ok_injective hst2; subst e2
            subst hhp
            exact .inr (.inl ⟨rfl, i.val, hlt, hget, n0, fs, PropSeg.empty i.val⟩)
          · rw [if_neg fs] at hst2
            have e2 := Result.ok_injective hst2; subst e2
            subst hhp
            have fn : p.frame = none := by
              simpa [core.option.Option.is_some] using fs
            exact .inr (.inr (.inl ⟨rfl, i.val, i.val, false, false, hlt, hget, n0, rfl, rfl,
              .inl ⟨fn, rfl, rfl⟩, PropSeg.empty i.val⟩))
        · rw [if_neg c2] at hst2
          have e2 := Result.ok_injective hst2; subst e2; exact .inr (.inr (.inr (.inr rfl)))
      · rw [if_neg c1] at hst2
        have e2 := Result.ok_injective hst2; subst e2; exact .inr (.inr (.inr (.inr rfl)))
    · rw [if_neg c0] at hst2
      have e2 := Result.ok_injective hst2; subst e2; exact .inr (.inr (.inr (.inr rfl)))
  case Jmp label =>
    obtain ⟨li, hli, hst1⟩ := (bind_eq_ok _ _ _).mp hst1
    obtain ⟨tgt, htgt, hst1⟩ := (bind_eq_ok _ _ _).mp hst1
    have hliv : li.val = label.val := by
      have e := (Result.ok_injective hli).symm; subst e
      exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    cases hp
    · rw [if_neg (by simp)] at hst1
      by_cases hgt : s > 0#u8
      · rw [if_pos hgt] at hst1
        by_cases hnp : tgt != mach_verify.segprod.NOPOS
        · rw [if_pos hnp] at hst1
          by_cases hne : tgt != i
          · rw [if_pos hne] at hst1
            by_cases hlt : tgt < alloc.vec.Vec.len mf.ops
            · rw [if_pos hlt] at hst1
              have e := Result.ok_injective hst1
              have est : st1 = s := (congrArg Prod.fst e).symm
              have ei : i12 = tgt := (congrArg (fun x => x.2.1) e).symm
              have ehp : hp1 = true := (congrArg (fun x => x.2.2) e).symm
              rw [ei] at hi8v
              rw [est, ehp]
              have hlp : p.label_pos.val[label.val]? = some tgt := by
                by_cases hl' : li < alloc.vec.Vec.len p.label_pos
                · rw [if_pos hl'] at htgt
                  obtain ⟨li2, hli2, htgt⟩ := (bind_eq_ok _ _ _).mp htgt
                  have hli2v : li2.val = label.val := by
                    rw [Result.ok_injective (hli2.symm.trans hli), hliv]
                  obtain ⟨hl2, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ htgt
                  rw [← hli2v]; simp [hl2]
                · rw [if_neg hl'] at htgt
                  have e := Result.ok_injective htgt
                  simp [e] at hnp
              have hnp' : tgt ≠ mach_verify.segprod.NOPOS := by simpa using hnp
              have hne' : tgt.val ≠ i.val := fun heq => by
                have := UScalar.eq_of_val_eq heq; simp [this] at hne
              have hlt' : tgt.val < mf.ops.val.length := hlt
              dsimp only [PBInv]
              rw [hi8v]
              rcases inv with ⟨h0, -⟩ | ⟨h1, i0, a0, c0, d0, e0, s1⟩ |
                ⟨h2, i0, i1, h1', h2', a0, c0, d0, -, hor, f0, s2⟩ | ⟨h3, -⟩ | h4
              · have : 0 < s.val := hgt; omega
              · exact .inr (.inl ⟨h1, i0, a0, c0, d0, e0, s1.hop hl hget hlp hnp' hne' hlt'⟩)
              · cases h1' <;> cases h2' <;> simp at hor
                exact .inr (.inr (.inl ⟨h2, i0, i1, false, true, a0, c0, d0, rfl, rfl, f0,
                  s2.hop hl hget hlp hnp' hne' hlt'⟩))
              · omega
              · omega
            · rw [if_neg hlt] at hst1
              have e := Result.ok_injective hst1; cases e; exact four
          · rw [if_neg hne] at hst1
            have e := Result.ok_injective hst1; cases e; exact four
        · rw [if_neg hnp] at hst1
          have e := Result.ok_injective hst1; cases e; exact four
      · rw [if_neg hgt] at hst1
        have e := Result.ok_injective hst1; cases e; exact four
    · rw [if_pos rfl] at hst1
      have e := Result.ok_injective hst1; cases e; exact four
  case FrameExit frame =>
    obtain ⟨st2, hst2, hst1⟩ := (bind_eq_ok _ _ _).mp hst1
    have e := Result.ok_injective hst1; cases e
    dsimp only [PBInv]
    rw [hi8v]
    by_cases c0 : s = 1#u8
    · rw [if_pos c0] at hst2
      obtain ⟨b, hb, hst2⟩ := (bind_eq_ok _ _ _).mp hst2
      cases b
      · rw [if_neg (by simp)] at hst2
        have e2 := Result.ok_injective hst2; subst e2; exact .inr (.inr (.inr (.inr rfl)))
      · rw [if_pos rfl] at hst2
        have e2 := Result.ok_injective hst2; subst e2
        have hfr : p.frame = some frame := (opt_eq_true hb).symm
        rcases inv with ⟨h0, -⟩ | ⟨-, i0, a0, c0', d0, -, s1⟩ | ⟨h2, -⟩ | ⟨h3, -⟩ | h4
        · have : s.val = 1 := by rw [c0]; rfl
          omega
        · exact .inr (.inr (.inl ⟨rfl, i0, i.val, hp, false, a0, c0', d0, by simp, by simp,
            .inr ⟨frame, hfr, hget, s1⟩, PropSeg.empty i.val⟩))
        all_goals
          have : s.val = 1 := by rw [c0]; rfl
          omega
    · rw [if_neg c0] at hst2
      have e2 := Result.ok_injective hst2; subst e2; exact .inr (.inr (.inr (.inr rfl)))
  case Ret =>
    obtain ⟨st2, hst2, hst1⟩ := (bind_eq_ok _ _ _).mp hst1
    have e := Result.ok_injective hst1; cases e
    dsimp only [PBInv]
    rw [hi8v]
    by_cases c0 : s = 2#u8
    · rw [if_pos c0] at hst2
      have e2 := Result.ok_injective hst2; subst e2
      have v2 : s.val = 2 := by rw [c0]; rfl
      rcases inv with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨-, i0, i1, h1', h2', a0, c0', d0, hh, -, f0, s2⟩ | ⟨h3, -⟩ | h4
      · omega
      · omega
      · refine .inr (.inr (.inr (.inl ⟨rfl, i0, i.val, a0, c0', d0, hget, ?_⟩)))
        rcases f0 with ⟨fn, rfl, -⟩ | ⟨f, hf, hfe, s1⟩
        · exact .inl ⟨fn, h2', s2⟩
        · exact .inr ⟨f, i1, h1', h2', hf, hh, hfe, s1, s2⟩
      · omega
      · omega
    · rw [if_neg c0] at hst2
      have e2 := Result.ok_injective hst2; subst e2; exact .inr (.inr (.inr (.inr rfl)))

/-- **`prop_block` accepts** only the exact propagation block after the label's position. -/
theorem prop_block_spec {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {l : U32} (h : mach_verify.segprod.prop_block p mf l = ok true) :
    ∃ lp : Usize, p.label_pos.val[l.val]? = some lp ∧ lp ≠ mach_verify.segprod.NOPOS ∧
      PropBlock p mf lp.val := by
  unfold mach_verify.segprod.prop_block at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lp, hat, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv : i.val = l.val := by
    have e := (Result.ok_injective hi).symm; subst e
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  by_cases hnp : lp = mach_verify.segprod.NOPOS
  · rw [if_pos hnp] at h; cases Result.ok_injective h
  rw [if_neg hnp] at h
  have hlp : p.label_pos.val[l.val]? = some lp := by
    by_cases hlt : i < alloc.vec.Vec.len p.label_pos
    · rw [if_pos hlt] at hat
      obtain ⟨i2, hi2, hat⟩ := (bind_eq_ok _ _ _).mp hat
      have hi2v : i2.val = l.val := by
        have e := (Result.ok_injective hi2).symm; subst e
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      obtain ⟨hl2, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hat
      rw [← hi2v]; simp [hl2]
    · rw [if_neg hlt] at hat
      exact absurd (Result.ok_injective hat).symm hnp
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold mach_verify.segprod.prop_from at h
  obtain ⟨st, hst, h⟩ := (bind_eq_ok _ _ _).mp h
  have e3 : st = 3#u8 := by
    have e := Result.ok_injective h
    simpa using e
  have hi2v : i2.val = lp.val + 1 := by
    have := UScalar.add_equiv lp 1#usize; rw [hi2] at this; simp at this; omega
  refine ⟨lp, hlp, hnp, ?_⟩
  unfold mach_verify.segprod.prop_from_loop at hst
  have key := BeamcProofs.Opt.Escape.loop_success
    (fun (x : U8 × Usize × Bool) => mach_verify.segprod.prop_from_loop.body p.ri.pool p.ri.falloc p.ri.args p.ri.rets
      p.ri.s0 p.ri.s1 p.ri.sp p.ri.ctx p.ri.reds p.ri.heap p.ri.cret p.ri.fs0 p.ri.fs1 p.label_pos p.cut_of p.frame
      p.steps p.ends p.resolved p.resolver_pos p.last_callind p.exc_branches mf p.ri.cret x.1 x.2.1 x.2.2)
    (PBInv p mf lp.val) (fun y => y = 3#u8 → PropBlock p mf lp.val)
    (fun x x' inv st => pb_step x x' inv st) ?_ (0#u8, i2, false) st
    (.inl ⟨rfl, rfl, by show lp.val < i2.val; omega, by show NCL p mf lp.val i2.val; rw [hi2v]; exact NCL.empty⟩) hst
  · exact key e3
  · rintro ⟨s, j, hp⟩ y hinv step hy
    dsimp only [PBInv] at hinv
    dsimp only at step
    unfold mach_verify.segprod.prop_from_loop.body at step
    have hy3 : s.val = 3 := by
      have fin : y = s := by
        by_cases hs : s < 3#u8
        · rw [if_pos hs] at step
          by_cases hi : j < alloc.vec.Vec.len mf.ops
          · rw [if_pos hi] at step
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
          · rw [if_neg hi] at step
            have e := Result.ok_injective step
            simp only [ControlFlow.done.injEq] at e
            exact e.symm
        · rw [if_neg hs] at step
          have e := Result.ok_injective step
          simp only [ControlFlow.done.injEq] at e
          exact e.symm
      rw [← fin, hy]; rfl
    rcases hinv with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, pb⟩ | h4
    · omega
    · omega
    · omega
    · exact pb
    · omega

/-- **The call before the check signals an exception by `k`**: a direct call (`THE_NON_VALUE`,
or `0` for the `ApplyMfaPacked` thunk), the `CallInd` the resolver resolved (`last_callind`),
`CallRt Send`, or another `CallRt` whose runtime row's fail sentinel is `k`. -/
theorem call_exc_value_spec {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {lp : Usize} {k : U64} (h : mach_verify.segprod.call_exc_value p mf lp k = ok true) :
    ∃ op, mf.ops.val[lp.val]? = some op ∧
      ((∃ f n, op = .CallFunc f n ∧ (k = abi.TERM_THE_NON_VALUE ∨ k = 0#u64)) ∨
        (∃ a n, op = .CallInd a n ∧ k = abi.TERM_THE_NON_VALUE ∧ p.last_callind = lp) ∨
        (∃ n, op = .CallRt .Send n ∧ k = abi.TERM_THE_NON_VALUE) ∨
        (∃ rs n, op = .CallRt rs n ∧ rs ≠ .Send)) := by
  unfold mach_verify.segprod.call_exc_value at h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
  refine ⟨mf.ops.val[lp.val], List.getElem?_eq_getElem hl, ?_⟩
  generalize mf.ops.val[lp.val] = mo at h ⊢
  cases mo
  all_goals (try dsimp only at h)
  all_goals first
    | (cases Result.ok_injective h; done)
    | skip
  case CallFunc f n =>
    obtain ⟨t, -, h⟩ := (bind_eq_ok _ _ _).mp h
    refine .inl ⟨f, n, rfl, ?_⟩
    by_cases ht : f = t
    · rw [if_pos ht] at h; have e := Result.ok_injective h; exact .inr (by simpa using e)
    · rw [if_neg ht] at h; have e := Result.ok_injective h; exact .inl (by simpa using e)
  case CallInd a n =>
    by_cases hk : k = abi.TERM_THE_NON_VALUE
    · rw [if_pos hk] at h
      have e := Result.ok_injective h
      exact .inr (.inl ⟨a, n, rfl, hk, by simpa using e⟩)
    · rw [if_neg hk] at h; cases Result.ok_injective h
  case CallRt rs n =>
    cases rs
    all_goals (try dsimp only at h)
    all_goals first
      | (cases Result.ok_injective h; done)
      | skip
    case Send =>
      have e := Result.ok_injective h
      exact .inr (.inr (.inl ⟨n, rfl, by simpa using e⟩))
    all_goals exact .inr (.inr (.inr ⟨_, n, rfl, fun e => by cases e⟩))

theorem cond_eq_true {c : beamc_core.mach.Cond}
    (h : mach.Cond.Insts.CoreCmpPartialEqCond.eq c .Eq = ok true) : c = .Eq := by
  unfold mach.Cond.Insts.CoreCmpPartialEqCond.eq at h
  have e := of_decide_eq_true (Result.ok_injective h)
  cases c
  all_goals first
    | rfl
    | (exfalso
       have e' := congrArg IScalar.val e
       simp [read_discriminant, beamc_core.mach.Cond.read_discriminant] at e')
    | (exfalso
       have e' := congrArg IScalar.val e
       simp [read_discriminant, beamc_core.mach.Cond.read_discriminant] at e'
       omega)

/-- `p_prop` accepts: the call two ops back signals by `k`, and the label is the propagation
block. -/
theorem p_prop_spec {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Usize} {k : U64} {label : U32}
    (h : mach_verify.segprod.p_prop p mf pos k label = ok true) :
    2 ≤ pos.val ∧ ∃ c : Usize, c.val = pos.val - 2 ∧
      mach_verify.segprod.call_exc_value p mf c k = ok true ∧
      mach_verify.segprod.prop_block p mf label = ok true := by
  unfold mach_verify.segprod.p_prop at h
  by_cases hp : pos < 2#usize
  · rw [if_pos hp] at h; cases Result.ok_injective h
  rw [if_neg hp] at h
  have hpv : ¬ pos.val < 2 := hp
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  have hcv : c.val = pos.val - 2 := by
    have := UScalar.sub_equiv pos 2#usize; rw [hc] at this; simp at this; omega
  cases b
  · rw [if_neg (by simp)] at h; cases Result.ok_injective h
  · rw [if_pos rfl] at h
    exact ⟨by omega, c, hcv, hb, h⟩

theorem from_residual_ok {T E F : Type} {inst : core.convert.From F E}
    {r : core.result.Result Never E} {o : T}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst r =
      ok (core.result.Result.Ok o)) : False := by
  cases r with
  | Ok x => cases x
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h

set_option maxHeartbeats 3000000 in
/-- **`jcc` without a cold stub goes on at `pos + 1` only by the T11 fold**: the op before is
`CmpRI cret imm`, the condition is `Eq`, and `p_prop` holds of `imm` (the call before signals by
it, the label is the propagation block); nothing else changes. -/
theorem jcc_goto {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {cond : beamc_core.mach.Cond} {label : U32}
    {onPath : alloc.vec.Vec U32} {first prev first' prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {g : Usize}
    (h : mach_verify.segprod.jcc p mf ar pos s cond label onPath first prev sub =
      ok (.Ok (.Goto g), p', ar', first', prev', sub'))
    (hs : mach_verify.segprod.stub_at p mf label = ok none) :
    g.val = pos.val + 1 ∧ p' = p ∧ ar' = ar ∧ first' = first ∧ prev' = prev ∧ sub' = sub ∧
      cond = .Eq ∧ 0 < pos.val ∧ ∃ imm k,
        mf.ops.val[pos.val - 1]? = some (.CmpRI p.ri.cret imm) ∧
        (∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok k) ∧
        mach_verify.segprod.p_prop p mf pos k label = ok true := by
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hs] at ho
  cases Result.ok_injective ho
  dsimp only at h
  obtain ⟨tp, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases htp : tp = mach_verify.segprod.NOPOS
  · rw [if_pos htp] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
  rw [if_neg htp] at h
  obtain ⟨⟨p1, mf1, fold⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  -- what the fold flag says
  have hfold : fold = true → p1 = p ∧ cond = .Eq ∧ 0 < pos.val ∧ ∃ imm k,
      mf.ops.val[pos.val - 1]? = some (.CmpRI p.ri.cret imm) ∧
      (∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok k) ∧
      mach_verify.segprod.p_prop p mf pos k label = ok true := by
    intro hft
    subst hft
    by_cases hp0 : pos > 0#usize
    · rw [if_pos hp0] at hf
      have hp0v : 0 < pos.val := hp0
      obtain ⟨b, hb, hf⟩ := (bind_eq_ok _ _ _).mp hf
      cases b
      · rw [if_neg (by simp)] at hf
        have e := Result.ok_injective hf; simp only [Prod.mk.injEq] at e; cases e.2.2
      rw [if_pos rfl] at hf
      have hc := cond_eq_true hb
      obtain ⟨i, hi, hf⟩ := (bind_eq_ok _ _ _).mp hf
      obtain ⟨mo, hmo, hf⟩ := (bind_eq_ok _ _ _).mp hf
      obtain ⟨⟨p2, b1⟩, hpb, hf⟩ := (bind_eq_ok _ _ _).mp hf
      have e := Result.ok_injective hf; simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, -, rfl⟩ := e
      have hiv : i.val = pos.val - 1 := by
        have := UScalar.sub_equiv pos 1#usize; rw [hi] at this; simp at this; omega
      obtain ⟨hl, hmoe⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
      have hget : mf.ops.val[pos.val - 1]? = some mo := by rw [hmoe, ← hiv]; simp
      cases mo
      all_goals (try dsimp only at hpb)
      all_goals first
        | (have e := Result.ok_injective hpb; simp only [Prod.mk.injEq] at e; cases e.2; done)
        | skip
      case CmpRI a imm =>
        obtain ⟨b2, hb2, hpb⟩ := (bind_eq_ok _ _ _).mp hpb
        have e := Result.ok_injective hpb; simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        by_cases ha : a = p.ri.cret
        · rw [if_pos ha] at hb2
          subst ha
          obtain ⟨i1, hi1, hb2⟩ := (bind_eq_ok _ _ _).mp hb2
          obtain ⟨i2, hi2, hb2⟩ := (bind_eq_ok _ _ _).mp hb2
          exact ⟨rfl, hc, hp0v, imm, i2, hget, ⟨i1, hi1, hi2⟩, hb2⟩
        · rw [if_neg ha] at hb2; cases Result.ok_injective hb2
    · rw [if_neg hp0] at hf
      have e := Result.ok_injective hf; simp only [Prod.mk.injEq] at e; cases e.2.2
  cases fold <;> (first | (simp only at h) | skip)
  · -- not folded: the branch step, never `Goto`
    try rw [if_neg (by simp)] at h
    exfalso
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨r, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨c1, _, h⟩ := (bind_eq_ok _ _ _).mp h
      by_cases hc1 : c1 = opt_verify.seg.NONE
      · subst hc1
        rw [if_neg (by simp)] at h
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
      · rw [if_pos (by simpa using hc1)] at h
        obtain ⟨⟨mf2, handler_jcc⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
        simp only [uncurry_apply_pair] at h
        split at h
        · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨r1, p5⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨cf1, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · obtain ⟨⟨r2, p6⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨cf2, -, h⟩ := (bind_eq_ok _ _ _).mp h
            split at h
            · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
            · obtain ⟨r3, hr3, h⟩ := (bind_eq_ok _ _ _).mp h
              have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
              obtain ⟨rfl, -⟩ := e
              exact from_residual_ok hr3
          · obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, -⟩ := e
            exact from_residual_ok hr2
        · obtain ⟨⟨r1, p5⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨cf1, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
          · obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, -⟩ := e
            exact from_residual_ok hr2
    · obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, -⟩ := e
      exact from_residual_ok hr2
  · try rw [if_pos rfl] at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Goto.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    obtain ⟨rfl, hc, hp, rest⟩ := hfold rfl
    have hiv : i.val = pos.val + 1 := by
      have := UScalar.add_equiv pos 1#usize; rw [hi] at this; simp at this; omega
    exact ⟨hiv, rfl, rfl, rfl, rfl, rfl, hc, hp, rest⟩

end BeamcProofs.CertCheck.SegprodSound

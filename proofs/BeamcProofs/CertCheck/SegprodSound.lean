import BeamcProofs.CertCheck.SegprodData
import BeamcProofs.CertCheck.AddReach
import BeamcProofs.RouteB.Checker.MachStepEffect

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

end BeamcProofs.CertCheck.SegprodSound

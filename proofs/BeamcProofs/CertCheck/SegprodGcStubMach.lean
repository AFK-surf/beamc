import BeamcProofs.CertCheck.SegprodGcStub
import BeamcProofs.CertCheck.SegprodGcSite
import BeamcProofs.CertCheck.CsrSiteMach
import BeamcProofs.RouteB.E2.SavedCsrsExtracted
import BeamcProofs.RouteB.E2.Framed
import BeamcProofs.Sim.F0.Moves
import BeamcProofs.Sim.MachToIsa.SpillReadWrite

/-!
# E2 T6, the cold stubs: the machine side (G7, T6b-2; in progress)

What the machine does at a cold stub the producer accepted (`SegprodGcStub.stub_at_spec`): the
saves (`Store r, [sp + off]`, before any argument move, `sp` / `ctx` never saved, slots pairwise
apart), the argument moves, one runtime call, the restores (`Load r, [sp + off]`, the same pairs)
and the jump back. This file builds it up from `MachStep`:

* `apart8_of_offsets`: two save slots whose offsets are 8 or more apart are `Apart8` words.
-/

namespace BeamcProofs.CertCheck.SegprodGcStubMach

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Sim.F0 (Apart8 read64_write64_apart)

/-- A 32-bit offset, sign-extended, as an integer. -/
theorem signExtend_toInt (a : Std.I32) : (a.bv.signExtend 64).toInt = a.val := by
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  rfl

/-- **Save slots apart**: on any stack pointer, two slots whose offsets are 8 or more apart (in
either direction) are `Apart8` words. -/
theorem apart8_of_offsets (sp : BitVec 64) {a b : Std.I32}
    (h : 8 ≤ a.val - b.val ∨ 8 ≤ b.val - a.val) :
    Apart8 (sp + a.bv.signExtend 64) (sp + b.bv.signExtend 64) := by
  unfold Apart8
  have e : sp + a.bv.signExtend 64 - (sp + b.bv.signExtend 64) =
      a.bv.signExtend 64 - b.bv.signExtend 64 := by abel
  rw [e]
  have ha := signExtend_toInt a
  have hb := signExtend_toInt b
  have ba : -(2 ^ 31 : Int) ≤ a.val ∧ a.val < 2 ^ 31 := by
    have := a.hmin; have := a.hmax; constructor <;> scalar_tac
  have bb : -(2 ^ 31 : Int) ≤ b.val ∧ b.val < 2 ^ 31 := by
    have := b.hmin; have := b.hmax; constructor <;> scalar_tac
  have hd : (a.bv.signExtend 64 - b.bv.signExtend 64).toInt = a.val - b.val := by
    rw [BitVec.toInt_sub, ha, hb]
    apply Int.bmod_eq_of_le <;> omega
  generalize a.bv.signExtend 64 - b.bv.signExtend 64 = d at hd ⊢
  have hlt := d.isLt
  rw [BitVec.toInt_eq_toNat_cond] at hd
  split at hd <;> omega

/-! ## One machine step at a stub op -/

open BeamcProofs.Sim (MachStep MState)

variable {ops : List beamc_core.mach.MachOp} {m m' : MState}

theorem step_label {l : Std.U32} (hop : ops[m.pc]? = some (.Label l)) (h : MachStep ops m m') :
    m' = m.adv := by
  cases h <;> simp_all

theorem step_store {r b : Std.U8} {off : Std.I32} (hop : ops[m.pc]? = some (.Store r b off))
    (h : MachStep ops m m') : m' = (m.store64 r.val b.val off).adv := by
  cases h <;> simp_all

theorem step_load {d b : Std.U8} {off : Std.I32} (hop : ops[m.pc]? = some (.Load d b off))
    (h : MachStep ops m m') : m' = (m.load64 d.val b.val off).adv := by
  cases h <;> simp_all

theorem step_movRR {d s : Std.U8} (hop : ops[m.pc]? = some (.MovRR d s))
    (h : MachStep ops m m') : m' = (m.set d.val (m.regs s.val)).adv := by
  cases h <;> simp_all

theorem step_movRI {d : Std.U8} {imm : Std.U64} (hop : ops[m.pc]? = some (.MovRI d imm))
    (h : MachStep ops m m') : m' = (m.set d.val imm.bv).adv := by
  cases h <;> simp_all

theorem step_jmp {l : Std.U32} (hop : ops[m.pc]? = some (.Jmp l)) (h : MachStep ops m m') :
    ∃ k, BeamcProofs.Sim.LabelAt ops l k ∧ m' = m.goto k := by
  cases h <;> simp_all
  exact ⟨_, ‹_›, rfl⟩

/-! ## Before the call: the saves -/

/-- What the stub's ops before its call keep, against the machine state `m0` at the stub's label:
`sp` and `ctx`, every register until the first argument move (`moved`), each saved pair's slot
holding the register's word at `m0`, every word apart from all the save slots. -/
structure PreInv (spR ctxR : Nat) (m0 m : MState) (saves : List (Std.U32 × Std.I32))
    (moved : Bool) : Prop where
  sp : m.regs spR = m0.regs spR
  ctx : m.regs ctxR = m0.regs ctxR
  regs : moved = false → ∀ r, m.regs r = m0.regs r
  saved : ∀ x ∈ saves, m.mem.read64 (m0.regs spR + x.2.bv.signExtend 64) = m0.regs x.1.val
  other : ∀ a, (∀ x ∈ saves, Apart8 a (m0.regs spR + x.2.bv.signExtend 64)) →
    m.mem.read64 a = m0.mem.read64 a

theorem PreInv.start (spR ctxR : Nat) (m0 : MState) : PreInv spR ctxR m0 m0 [] false :=
  ⟨rfl, rfl, fun _ _ => rfl, by simp, fun _ _ => rfl⟩

theorem PreInv.adv {spR ctxR : Nat} {m0 m : MState} {saves moved} (h : PreInv spR ctxR m0 m saves moved) :
    PreInv spR ctxR m0 m.adv saves moved :=
  ⟨h.sp, h.ctx, h.regs, h.saved, h.other⟩

theorem cast_u8_u32 (x : Std.U8) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  simp [UScalarTy.numBits] at *
  omega

/-- **A save** `Store src, [sp + off]` before any argument move, `src` not `sp`, its slot apart
from every earlier save's: the new slot holds `src`'s word at `m0`, the earlier ones keep theirs. -/
theorem PreInv.store {spR ctxR : Nat} {m0 m : MState} {saves : List (Std.U32 × Std.I32)}
    (h : PreInv spR ctxR m0 m saves false) {src : Std.U8} {off : Std.I32}
    (hap : ∀ x ∈ saves, Apart8 (m0.regs spR + x.2.bv.signExtend 64) (m0.regs spR + off.bv.signExtend 64)) :
    PreInv spR ctxR m0 (m.store64 src.val spR off).adv (saves ++ [(UScalar.cast .U32 src, off)]) false := by
  have haddr : m.addr spR off = m0.regs spR + off.bv.signExtend 64 := by
    simp only [MState.addr, h.sp]
  refine ⟨h.sp, h.ctx, fun _ r => h.regs rfl r, fun x hx => ?_, fun a ha => ?_⟩
  · simp only [MState.adv, MState.store64, haddr]
    rcases List.mem_append.mp hx with hx | hx
    · rw [read64_write64_apart _ _ _ _ (hap x hx)]
      exact h.saved x hx
    · rw [List.mem_singleton.mp hx]
      simp only [cast_u8_u32]
      rw [BeamcProofs.Sim.Memory.read64_write64_same, h.regs rfl]
  · simp only [MState.adv, MState.store64, haddr]
    rw [read64_write64_apart _ _ _ _ (ha _ (List.mem_append_right _ (List.mem_singleton_self _)))]
    exact h.other a (fun x hx => ha x (List.mem_append_left _ hx))

/-- **An argument move** into `d`, neither `sp` nor `ctx`: the memory and the saves are kept; the
registers other than `sp` / `ctx` are no longer tracked (`moved`). -/
theorem PreInv.set {spR ctxR : Nat} {m0 m : MState} {saves moved}
    (h : PreInv spR ctxR m0 m saves moved) {d : Nat} {v : BitVec 64} (hsp : d ≠ spR) (hctx : d ≠ ctxR) :
    PreInv spR ctxR m0 (m.set d v).adv saves true := by
  refine ⟨?_, ?_, fun e => absurd e (by decide), ?_, ?_⟩
  · simp only [MState.adv, MState.set, Function.update_of_ne (Ne.symm hsp)]; exact h.sp
  · simp only [MState.adv, MState.set, Function.update_of_ne (Ne.symm hctx)]; exact h.ctx
  · intro x hx; simp only [MState.adv, MState.set]; exact h.saved x hx
  · intro a ha; simp only [MState.adv, MState.set]; exact h.other a ha

/-! ## After the call: the restores -/

/-- What the stub's ops after its call keep, against the machine state `mB` right after the call:
the memory, `sp` and `ctx`, every register no restore wrote, and each restored register holding
its slot's word at `mB`. -/
structure PostInv (spR ctxR : Nat) (mB m : MState) (loads : List (Std.U32 × Std.I32)) : Prop where
  sp : m.regs spR = mB.regs spR
  ctx : m.regs ctxR = mB.regs ctxR
  mem : m.mem = mB.mem
  unloaded : ∀ r : Nat, (∀ x ∈ loads, x.1.val ≠ r) → m.regs r = mB.regs r
  loaded : ∀ x ∈ loads, m.regs x.1.val = mB.mem.read64 (mB.regs spR + x.2.bv.signExtend 64)

theorem PostInv.start (spR ctxR : Nat) (mB : MState) : PostInv spR ctxR mB mB [] :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, by simp⟩

theorem PostInv.adv {spR ctxR : Nat} {mB m : MState} {loads} (h : PostInv spR ctxR mB m loads) :
    PostInv spR ctxR mB m.adv loads :=
  ⟨h.sp, h.ctx, h.mem, h.unloaded, h.loaded⟩

theorem PostInv.goto {spR ctxR : Nat} {mB m : MState} {loads} (h : PostInv spR ctxR mB m loads)
    (k : Nat) : PostInv spR ctxR mB (m.goto k) loads :=
  ⟨h.sp, h.ctx, h.mem, h.unloaded, h.loaded⟩

/-- **A restore** `Load dst, [sp + off]`, `dst` not `sp` / `ctx`, of a register no other restore
reads from another slot (`uniq`): `dst` holds its slot's word at `mB`. -/
theorem PostInv.load {spR ctxR : Nat} {mB m : MState} {loads : List (Std.U32 × Std.I32)}
    (h : PostInv spR ctxR mB m loads) {dst : Std.U8} {off : Std.I32}
    (hsp : dst.val ≠ spR) (hctx : dst.val ≠ ctxR)
    (uniq : ∀ x ∈ loads, x.1 = UScalar.cast .U32 dst → x = (UScalar.cast .U32 dst, off)) :
    PostInv spR ctxR mB (m.load64 dst.val spR off).adv (loads ++ [(UScalar.cast .U32 dst, off)]) := by
  have haddr : m.addr spR off = mB.regs spR + off.bv.signExtend 64 := by
    simp only [MState.addr, h.sp]
  refine ⟨?_, ?_, ?_, fun r hr => ?_, fun x hx => ?_⟩
  · simp only [MState.adv, MState.load64, MState.set, Function.update_of_ne (Ne.symm hsp)]; exact h.sp
  · simp only [MState.adv, MState.load64, MState.set, Function.update_of_ne (Ne.symm hctx)]; exact h.ctx
  · simp only [MState.adv, MState.load64, MState.set]; exact h.mem
  · have hne : dst.val ≠ r := by
      have := hr _ (List.mem_append_right _ (List.mem_singleton_self _))
      simpa [cast_u8_u32] using this
    simp only [MState.adv, MState.load64, MState.set, Function.update_of_ne (Ne.symm hne)]
    exact h.unloaded r (fun x hx => hr x (List.mem_append_left _ hx))
  · simp only [MState.adv, MState.load64, MState.set, haddr, h.mem]
    rcases List.mem_append.mp hx with hx | hx
    · by_cases hx1 : x.1 = UScalar.cast .U32 dst
      · rw [uniq x hx hx1]; simp [cast_u8_u32]
      · have hne : x.1.val ≠ dst.val := by
          intro e; apply hx1; apply UScalar.eq_of_val_eq; rw [e, cast_u8_u32]
        rw [Function.update_of_ne hne]
        exact h.loaded x hx
    · rw [List.mem_singleton.mp hx]; simp [cast_u8_u32]

/-! ## Before the call, op by op -/

open BeamcProofs.CertCheck.SegprodGcStub (ScanOp ScanStep ScanKeep PairApart SavesApart slot_overlaps_false cast_i64_val')

/-- The argument registers are neither `sp` nor `ctx` (x86-64's register table; a premise here). -/
def ArgsApart (p : mach_verify.segprod.Prod) : Prop :=
  ∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true → d.val ≠ p.ri.sp.val ∧ d.val ≠ p.ri.ctx.val

/-- **One op before the call**, with the machine's step there: the invariant goes on, and the
machine is at the scan's next op. `fin` is the stub's final save list (its slots pairwise apart,
`SavesApart`), of which the scan's saves so far are a prefix. -/
theorem pre_step {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} {m0 m m' : MState}
    (hargs : ArgsApart p) {fin : alloc.vec.Vec (Std.U32 × Std.I32)} (hfin : SavesApart fin)
    (hpre : sc'.saves.val <+: fin.val)
    (inv : PreInv p.ri.sp.val p.ri.ctx.val m0 m sc.saves.val sc.moved)
    (hs : ScanStep p mf frame sc sc') (hc : sc'.called = false) (hpc : m.pc = sc.i.val)
    (step : MachStep mf.ops.val m m') :
    PreInv p.ri.sp.val p.ri.ctx.val m0 m' sc'.saves.val sc'.moved ∧ m'.pc = sc'.i.val := by
  obtain ⟨-, op, hop, hso⟩ := hs
  rw [← hpc] at hop
  cases op with
  | Label x =>
    obtain ⟨-, keep, hi, hmv⟩ := hso
    rw [step_label hop step, keep.saves, hmv]
    exact ⟨inv.adv, by simp [MState.adv, hpc, hi]⟩
  | MovRR d s =>
    obtain ⟨-, ha, keep, hi, hmv⟩ := hso
    rw [step_movRR hop step, keep.saves, hmv]
    obtain ⟨h1, h2⟩ := hargs d ha
    exact ⟨inv.set h1 h2, by simp [MState.adv, MState.set, hpc, hi]⟩
  | MovRI d imm =>
    obtain ⟨-, ha, -, -, -, -, -, -, -, hsv, -, hi, hmv⟩ := hso
    rw [step_movRI hop step, hsv, hmv]
    obtain ⟨h1, h2⟩ := hargs d ha
    exact ⟨inv.set h1 h2, by simp [MState.adv, MState.set, hpc, hi]⟩
  | Store src base off =>
    obtain ⟨-, hb, -, -, hsv, -, -, -, -, -, -, -, -, -, hi, hmv0, hmv, -, -⟩ := hso
    rw [step_store hop step, hb, hmv, hmv0]
    rw [hmv0] at inv
    rw [show sc'.saves.val = sc.saves.val ++ [(UScalar.cast .U32 src, off)] from hsv]
    refine ⟨inv.store (fun x hx => ?_), by simp [MState.adv, MState.store64, hpc, hi]⟩
    -- `x` comes before the new save in `fin`: their slots are apart.
    obtain ⟨t, ht⟩ := hpre
    rw [hsv] at ht
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
    have hfa : fin.val[a]? = some sc.saves.val[a] := by
      rw [← ht]; simp [List.getElem?_append_left ha]
    have hfb : fin.val[sc.saves.val.length]? = some (UScalar.cast .U32 src, off) := by
      rw [← ht]; simp
    obtain ⟨hov, -⟩ := hfin a _ _ _ ha hfa hfb
    have := slot_overlaps_false hov
    rw [cast_i64_val', cast_i64_val'] at this
    exact apart8_of_offsets _ this
  | CallRt sym safepoint =>
    obtain ⟨-, -, hcl, -⟩ := hso
    rw [hc] at hcl; cases hcl
  | GrowStack fr =>
    obtain ⟨-, hcl, -⟩ := hso
    rw [hc] at hcl; cases hcl
  | Load dst base off =>
    obtain ⟨hcl, -, -, -, hcl', -⟩ := hso
    rw [hc, hcl] at hcl'; cases hcl'
  | Jmp label =>
    obtain ⟨hcl, -, hcl', -⟩ := hso
    rw [hc, hcl] at hcl'; cases hcl'
  | _ => exact hso.elim

/-! ## After the call, op by op -/

/-- The producer's label positions are the machine's (`label_at p l = ok t` and `Label l` at `k`
give `k = t`): from the producer's `label_pos` and the program's labels being unique (a premise
here; `SegprodLabelPos`, `F0.LabelsUnique`). -/
def LabelsAgree (p : mach_verify.segprod.Prod) (ops : List beamc_core.mach.MachOp) : Prop :=
  ∀ (l : Std.U32) (t : Std.Usize) (k : Nat), mach_verify.segprod.label_at p l = ok t →
    t ≠ mach_verify.segprod.NOPOS → BeamcProofs.Sim.LabelAt ops l k → k = t.val

/-- No op is `Label NONE` (labels are below `num_labels`, a `u32`: `LabelsBelow`); so a `Jmp`
the machine takes (to a placed label) is not to `NONE`. -/
def NoLabelNone (ops : List beamc_core.mach.MachOp) : Prop :=
  ∀ k : Nat, ops[k]? ≠ some (beamc_core.mach.MachOp.Label opt_verify.seg.NONE)

/-- The restores of the stub's final list `finL` read each register from one slot. -/
def LoadsUniq (finL : List (Std.U32 × Std.I32)) : Prop :=
  ∀ x ∈ finL, ∀ y ∈ finL, x.1 = y.1 → x = y

/-- **One op after the call that is not a jump** (a label or a restore), with the machine's step:
the invariant goes on, and the machine is at the scan's next op. -/
theorem post_step {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} {mB m m' : MState}
    {finL : List (Std.U32 × Std.I32)} (huniq : LoadsUniq finL) (hpre : sc'.loads.val <+: finL)
    (hreg : ∀ x ∈ finL, x.1.val ≠ p.ri.sp.val ∧ x.1.val ≠ p.ri.ctx.val)
    (inv : PostInv p.ri.sp.val p.ri.ctx.val mB m sc.loads.val)
    (hs : ScanStep p mf frame sc sc') (hc : sc.called = true) (hpc : m.pc = sc.i.val)
    (hnj : ∀ l, mf.ops.val[sc.i.val]? ≠ some (.Jmp l))
    (step : MachStep mf.ops.val m m') :
    PostInv p.ri.sp.val p.ri.ctx.val mB m' sc'.loads.val ∧ m'.pc = sc'.i.val := by
  obtain ⟨-, op, hop0, hso⟩ := hs
  have hop := hop0
  rw [← hpc] at hop
  cases op with
  | Label x =>
    obtain ⟨-, keep, hi, -⟩ := hso
    rw [step_label hop step, keep.loads]
    exact ⟨inv.adv, by simp [MState.adv, hpc, hi]⟩
  | Load dst base off =>
    obtain ⟨-, hb, hld, -, -, -, -, -, -, -, -, -, hi, -⟩ := hso
    rw [step_load hop step, hb]
    rw [show sc'.loads.val = sc.loads.val ++ [(UScalar.cast .U32 dst, off)] from hld]
    have hmem : (UScalar.cast .U32 dst, off) ∈ finL := by
      obtain ⟨t, ht⟩ := hpre; rw [← ht, hld]; simp
    obtain ⟨h1, h2⟩ := hreg _ hmem
    rw [cast_u8_u32] at h1 h2
    refine ⟨inv.load h1 h2 (fun x hx hx1 => huniq x ?_ _ hmem hx1), by simp [MState.adv, MState.load64, MState.set, hpc, hi]⟩
    obtain ⟨t, ht⟩ := hpre; rw [← ht, hld]; simp [hx]
  | Jmp l => exact (hnj l hop0).elim
  | MovRR d s => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
  | MovRI d imm => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
  | Store src base off => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
  | CallRt sym safepoint => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
  | GrowStack fr => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
  | _ => exact hso.elim

/-- **The hop into another stub's shared restore tail** (`Jmp l`, `l` a non-cut label at `t`,
`l` not `NONE`: labels are below `num_labels`, E2-SEGSOUND-PREMISES (1)):
the machine jumps to `l`'s position and steps over the label; the invariant goes on, and the
machine is at the scan's next op `t + 1`. -/
theorem post_hop {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} {mB m m1 m2 : MState}
    (hla : LabelsAgree p mf.ops.val)
    (inv : PostInv p.ri.sp.val p.ri.ctx.val mB m sc.loads.val)
    (hs : ScanStep p mf frame sc sc') (hpc : m.pc = sc.i.val) (hcont : sc'.back = opt_verify.seg.NONE)
    {l : Std.U32} (hnl : NoLabelNone mf.ops.val)
    (hop0 : mf.ops.val[sc.i.val]? = some (.Jmp l))
    (step1 : MachStep mf.ops.val m m1) (step2 : MachStep mf.ops.val m1 m2) :
    PostInv p.ri.sp.val p.ri.ctx.val mB m2 sc'.loads.val ∧ m2.pc = sc'.i.val := by
  obtain ⟨-, op, hop', hso⟩ := hs
  rw [hop0] at hop'
  cases hop'
  obtain ⟨-, -, -, -, -, -, -, -, -, hld, hhop⟩ := hso
  have hop := hop0
  rw [← hpc] at hop
  obtain ⟨k, hk, rfl⟩ := step_jmp hop step1
  have hl : l ≠ opt_verify.seg.NONE := by
    rintro rfl
    exact hnl k hk
  rcases hhop with ⟨-, -, -, t, ht, htn, hi, -, -⟩ | ⟨-, -, hb⟩
  · have hkt := hla l t k ht htn hk
    have hl2 : mf.ops.val[(m.goto k).pc]? = some (.Label l) := by
      simpa [MState.goto, BeamcProofs.Sim.LabelAt] using hk
    rw [step_label hl2 step2, hld]
    exact ⟨(inv.goto k).adv, by simp [MState.adv, MState.goto, hkt, hi]⟩
  · rw [hb] at hcont
    exact (hl hcont).elim

/-! ## The scan's lists grow, its call stays made -/

theorem scan_saves_prefix {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} (hs : ScanStep p mf frame sc sc') :
    sc.saves.val <+: sc'.saves.val := by
  obtain ⟨-, op, -, hso⟩ := hs
  cases op with
  | Label x => obtain ⟨-, keep, -⟩ := hso; rw [keep.saves] <;> exact List.prefix_refl _
  | MovRR d s => obtain ⟨-, -, keep, -⟩ := hso; rw [keep.saves] <;> exact List.prefix_refl _
  | MovRI d imm =>
    obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv] <;> exact List.prefix_refl _
  | Store src base off =>
    obtain ⟨-, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact List.prefix_append _ _
  | Load dst base off =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv] <;> exact List.prefix_refl _
  | CallRt sym safepoint =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv] <;> exact List.prefix_refl _
  | GrowStack fr =>
    obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv] <;> exact List.prefix_refl _
  | Jmp label =>
    obtain ⟨-, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv] <;> exact List.prefix_refl _
  | _ => exact hso.elim

theorem scan_loads_prefix {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} (hs : ScanStep p mf frame sc sc') :
    sc.loads.val <+: sc'.loads.val := by
  obtain ⟨-, op, -, hso⟩ := hs
  cases op with
  | Label x => obtain ⟨-, keep, -⟩ := hso; rw [keep.loads] <;> exact List.prefix_refl _
  | MovRR d s => obtain ⟨-, -, keep, -⟩ := hso; rw [keep.loads] <;> exact List.prefix_refl _
  | MovRI d imm =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hld, -⟩ := hso; rw [hld] <;> exact List.prefix_refl _
  | Store src base off =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hld, -⟩ := hso; rw [hld] <;> exact List.prefix_refl _
  | Load dst base off =>
    obtain ⟨-, -, hld, -⟩ := hso; rw [hld]; exact List.prefix_append _ _
  | CallRt sym safepoint =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hld, -⟩ := hso; rw [hld] <;> exact List.prefix_refl _
  | GrowStack fr =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hld, -⟩ := hso; rw [hld] <;> exact List.prefix_refl _
  | Jmp label =>
    obtain ⟨-, -, -, -, -, -, -, -, -, hld, -⟩ := hso; rw [hld] <;> exact List.prefix_refl _
  | _ => exact hso.elim

theorem scan_called_mono {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} (hs : ScanStep p mf frame sc sc')
    (hc : sc.called = true) : sc'.called = true := by
  obtain ⟨-, op, -, hso⟩ := hs
  cases op with
  | Label x => obtain ⟨-, keep, -⟩ := hso; rw [keep.called, hc]
  | Load dst base off => obtain ⟨-, -, -, -, hcl, -⟩ := hso; rw [hcl, hc]
  | Jmp label => obtain ⟨-, -, hcl, -⟩ := hso; rw [hcl, hc]
  | CallRt sym safepoint => obtain ⟨-, -, hcl, -⟩ := hso; exact hcl
  | GrowStack fr => obtain ⟨-, hcl, -⟩ := hso; exact hcl
  | MovRR d s => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
  | MovRI d imm => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
  | Store src base off => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
  | _ => exact hso.elim

/-! ## The runs, scan and machine in lock step -/

/-- Before the call: one machine step per scan op, the scan not yet at its call. -/
inductive PreRun (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction)
    (frame : Std.I64) :
    mach_verify.segprod.StubScan → MState → mach_verify.segprod.StubScan → MState → Prop where
  | refl {sc m} : PreRun p mf frame sc m sc m
  | step {sc sc1 sc2 m m1 m2} : ScanStep p mf frame sc sc1 → sc1.called = false →
      MachStep mf.ops.val m m1 → PreRun p mf frame sc1 m1 sc2 m2 → PreRun p mf frame sc m sc2 m2

theorem PreRun.saves_prefix {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} {m m' : MState}
    (hr : PreRun p mf frame sc m sc' m') : sc.saves.val <+: sc'.saves.val := by
  induction hr with
  | refl => exact List.prefix_refl _
  | step hs _ _ _ ih => exact (scan_saves_prefix hs).trans ih

/-- **The saves, run to the call**: against the machine state `m0` at the stub's label, each save
slot holds its register's word, `sp` / `ctx` are kept, and the machine is at the scan's op. -/
theorem pre_run {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} {m0 m m' : MState}
    (hargs : ArgsApart p) {fin : alloc.vec.Vec (Std.U32 × Std.I32)} (hfin : SavesApart fin)
    (hr : PreRun p mf frame sc m sc' m') (hpre : sc'.saves.val <+: fin.val)
    (inv : PreInv p.ri.sp.val p.ri.ctx.val m0 m sc.saves.val sc.moved) (hpc : m.pc = sc.i.val) :
    PreInv p.ri.sp.val p.ri.ctx.val m0 m' sc'.saves.val sc'.moved ∧ m'.pc = sc'.i.val := by
  induction hr with
  | refl => exact ⟨inv, hpc⟩
  | step hs hc step hr1 ih =>
    obtain ⟨inv1, hpc1⟩ := pre_step hargs hfin (hr1.saves_prefix.trans hpre) inv hs hc hpc step
    exact ih hpre inv1 hpc1

/-- After the call: one machine step per scan op, two for the hop into a shared restore tail
(the jump and its label), the scan not yet at its `Jmp back`. -/
inductive PostRun (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction)
    (frame : Std.I64) :
    mach_verify.segprod.StubScan → MState → mach_verify.segprod.StubScan → MState → Prop where
  | refl {sc m} : PostRun p mf frame sc m sc m
  | step {sc sc1 sc2 m m1 m2} : ScanStep p mf frame sc sc1 → sc1.back = opt_verify.seg.NONE →
      (∀ l, mf.ops.val[sc.i.val]? ≠ some (.Jmp l)) →
      MachStep mf.ops.val m m1 → PostRun p mf frame sc1 m1 sc2 m2 → PostRun p mf frame sc m sc2 m2
  | hop {sc sc1 sc2 m m1 m2 m3} {l : Std.U32} : ScanStep p mf frame sc sc1 →
      sc1.back = opt_verify.seg.NONE → mf.ops.val[sc.i.val]? = some (.Jmp l) →
      MachStep mf.ops.val m m1 → MachStep mf.ops.val m1 m2 → PostRun p mf frame sc1 m2 sc2 m3 →
      PostRun p mf frame sc m sc2 m3

theorem PostRun.loads_prefix {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} {m m' : MState}
    (hr : PostRun p mf frame sc m sc' m') : sc.loads.val <+: sc'.loads.val := by
  induction hr with
  | refl => exact List.prefix_refl _
  | step hs _ _ _ _ ih => exact (scan_loads_prefix hs).trans ih
  | hop hs _ _ _ _ _ ih => exact (scan_loads_prefix hs).trans ih

/-- **The restores, run to the `Jmp back`**: against the machine state `mB` right after the call,
the memory, `sp` / `ctx` and every register no restore wrote are kept, each restored register
holds its slot's word, and the machine is at the scan's op. Every jump the scan meets before its
`Jmp back` is to a placed label, so not to `NONE` (`hnone`: no `Label NONE`; labels are below `num_labels`). -/
theorem post_run {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} {mB m m' : MState}
    (hla : LabelsAgree p mf.ops.val)
    (hnone : NoLabelNone mf.ops.val)
    {finL : List (Std.U32 × Std.I32)} (huniq : LoadsUniq finL)
    (hreg : ∀ x ∈ finL, x.1.val ≠ p.ri.sp.val ∧ x.1.val ≠ p.ri.ctx.val)
    (hr : PostRun p mf frame sc m sc' m') (hpre : sc'.loads.val <+: finL)
    (inv : PostInv p.ri.sp.val p.ri.ctx.val mB m sc.loads.val) (hc : sc.called = true)
    (hpc : m.pc = sc.i.val) :
    PostInv p.ri.sp.val p.ri.ctx.val mB m' sc'.loads.val ∧ m'.pc = sc'.i.val := by
  induction hr with
  | refl => exact ⟨inv, hpc⟩
  | step hs _ hnj step hr1 ih =>
    obtain ⟨inv1, hpc1⟩ := post_step huniq (hr1.loads_prefix.trans hpre) hreg inv hs hc hpc hnj step
    exact ih hpre inv1 (scan_called_mono hs hc) hpc1
  | hop hs hb hop0 step1 step2 hr1 ih =>
    obtain ⟨inv1, hpc1⟩ := post_hop hla inv hs hpc hb hnone hop0 step1 step2
    exact ih hpre inv1 (scan_called_mono hs hc) hpc1

/-! ## The scan's run, split at its call -/

/-- One scan step that leaves the call still ahead. -/
def PreScan (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction)
    (frame : Std.I64) (sc sc' : mach_verify.segprod.StubScan) : Prop :=
  ScanStep p mf frame sc sc' ∧ sc'.called = false

theorem scan_pre_of_uncalled {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc0 sc : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (ScanStep p mf frame) sc0 sc) (hc : sc.called = false) :
    Relation.ReflTransGen (PreScan p mf frame) sc0 sc := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hs ih =>
    have hx : x.called = false := by
      cases e : x.called
      · rfl
      · rw [scan_called_mono hs e] at hc; cases hc
    exact (ih hx).tail ⟨hs, hc⟩

/-- **The scan's run, split at its call**: a run from a scan with the call ahead to one past it is
steps with the call still ahead, the call (`called` turns `true`), then steps after it. -/
theorem scan_split {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc0 sc : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (ScanStep p mf frame) sc0 sc) (h0 : sc0.called = false)
    (hc : sc.called = true) :
    ∃ a b, Relation.ReflTransGen (PreScan p mf frame) sc0 a ∧ a.called = false ∧
      ScanStep p mf frame a b ∧ b.called = true ∧ Relation.ReflTransGen (ScanStep p mf frame) b sc := by
  induction h with
  | refl => rw [h0] at hc; cases hc
  | @tail x y hxy hs ih =>
    cases e : x.called
    · exact ⟨x, y, scan_pre_of_uncalled hxy e, e, hs, hc, Relation.ReflTransGen.refl⟩
    · obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := ih e
      exact ⟨a, b, h1, h2, h3, h4, h5.tail hs⟩

/-! ## A saved register across the stub: save, call, restore -/

/-- **A register the stub saves and restores comes back with its word at the stub's label**,
when the call keeps `sp` and the save slot's word: the restore reads the slot at `sp + off`, which
holds the register's word from the save. -/
theorem stub_saved_reg {spR ctxR : Nat} {m0 mC mB mF : MState} {saves loads : List (Std.U32 × Std.I32)}
    {moved : Bool} {r : Std.U32} {off : Std.I32}
    (pre : PreInv spR ctxR m0 mC saves moved) (hs : (r, off) ∈ saves)
    (hsp : mB.regs spR = mC.regs spR)
    (hslot : mB.mem.read64 (m0.regs spR + off.bv.signExtend 64) =
      mC.mem.read64 (m0.regs spR + off.bv.signExtend 64))
    (post : PostInv spR ctxR mB mF loads) (hl : (r, off) ∈ loads) :
    mF.regs r.val = m0.regs r.val := by
  have h := post.loaded (r, off) hl
  have hsv := pre.saved (r, off) hs
  simp only at h hsv
  rw [h, hsp, pre.sp, hslot, hsv]

section call
open BeamcProofs.Sim.MachEv BeamcProofs.CertCheck.SegprodGcSite
variable {W : Type}

/-- **The runtime call keeps an aligned stack word no root names** (`RowSat`'s stack clause): a
save slot the collection does not relocate holds the same word after the call. -/
theorem call_keeps_slot {arch : Arch} {abi : Abi} {P : Prog} {runtime : BeamcProofs.Spec.Runtime W}
    {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop}
    {row : AbiRow} {s s' : State W} {tr : BeamcProofs.Spec.Trace}
    (sat : RowSat arch abi P runtime signals row s tr s')
    (hres : row.resumes = .next) (hws : row.writtenSlots s.m = [])
    (xg : row.TouchesBuf abi s.m → XExtraSep abi P s) {x : BitVec 64}
    (hin : InStack arch s x.toNat) (ha : x.toNat % 8 = 0)
    (hnr : Loc.slot x ∉ machRoots arch abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites) :
    s'.m.mem.read64 x = s.m.mem.read64 x ∧ s'.m.regs arch.spReg = s.m.regs arch.spReg := by
  obtain ⟨hsp, -, -, -, hst, -⟩ := rowSat_frame sat hres hws xg
  refine ⟨?_, hsp⟩
  rcases hst _ hin ha with h | ⟨-, h⟩
  · simpa using h
  · exact (hnr (by simpa using h)).elim

end call

/-! ## The restores read each register from one slot -/

/-- Saves pairwise apart save each register once. -/
theorem saves_reg_uniq {saves : alloc.vec.Vec (Std.U32 × Std.I32)} (h : SavesApart saves)
    {x y : Std.U32 × Std.I32} (hx : x ∈ saves.val) (hy : y ∈ saves.val) (he : x.1 = y.1) : x = y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact ((h i j _ _ hij (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)).2 he).elim
  · rfl
  · exact ((h j i _ _ hij (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hi)).2 he.symm).elim

/-- **The restores read each register from one slot** when every restore is a save and the
saves are pairwise apart (`stub_at_spec`). -/
theorem loads_uniq {saves : alloc.vec.Vec (Std.U32 × Std.I32)} (h : SavesApart saves)
    {loads : List (Std.U32 × Std.I32)} (hls : ∀ y ∈ loads, y ∈ saves.val) : LoadsUniq loads :=
  fun x hx y hy he => saves_reg_uniq h (hls x hx) (hls y hy) he

/-! ## The whole stub: every saved register comes back -/

/-- Once the call is made, a scan step adds no save. -/
theorem scan_saves_called {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} (hs : ScanStep p mf frame sc sc')
    (hc : sc'.called = true) : sc'.saves = sc.saves := by
  obtain ⟨-, op, -, hso⟩ := hs
  cases op with
  | Label x => obtain ⟨-, keep, -⟩ := hso; exact keep.saves
  | MovRR d s => obtain ⟨-, -, keep, -⟩ := hso; exact keep.saves
  | MovRI d imm => obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; exact hsv
  | Store src base off =>
    obtain ⟨hcl, -, -, -, -, -, hcl', -⟩ := hso; rw [hcl', hcl] at hc; cases hc
  | Load dst base off => obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; exact hsv
  | CallRt sym safepoint => obtain ⟨-, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; exact hsv
  | GrowStack fr => obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; exact hsv
  | Jmp label => obtain ⟨-, -, -, -, -, -, -, -, hsv, -⟩ := hso; exact hsv
  | _ => exact hso.elim

/-- Before the call, a scan step adds no restore. -/
theorem scan_loads_uncalled {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} (hs : ScanStep p mf frame sc sc')
    (hc : sc.called = false) : sc'.loads = sc.loads := by
  obtain ⟨-, op, -, hso⟩ := hs
  cases op with
  | Label x => obtain ⟨-, keep, -⟩ := hso; exact keep.loads
  | MovRR d s => obtain ⟨-, -, keep, -⟩ := hso; exact keep.loads
  | MovRI d imm => obtain ⟨-, -, -, -, -, -, -, -, -, -, hld, -⟩ := hso; exact hld
  | Store src base off => obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hld, -⟩ := hso; exact hld
  | Load dst base off => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
  | CallRt sym safepoint => obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hld, -⟩ := hso; exact hld
  | GrowStack fr => obtain ⟨-, -, -, -, -, -, -, -, -, -, hld, -⟩ := hso; exact hld
  | Jmp label => obtain ⟨hcl, -⟩ := hso; rw [hc] at hcl; cases hcl
  | _ => exact hso.elim

/-- A save's register is neither `sp` nor `ctx`, kept along the scan. -/
theorem scan_saves_regs {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} (hs : ScanStep p mf frame sc sc')
    (h : ∀ x ∈ sc.saves.val, x.1.val ≠ p.ri.sp.val ∧ x.1.val ≠ p.ri.ctx.val) :
    ∀ x ∈ sc'.saves.val, x.1.val ≠ p.ri.sp.val ∧ x.1.val ≠ p.ri.ctx.val := by
  obtain ⟨-, op, -, hso⟩ := hs
  cases op with
  | Label x => obtain ⟨-, keep, -⟩ := hso; rw [keep.saves]; exact h
  | MovRR d s => obtain ⟨-, -, keep, -⟩ := hso; rw [keep.saves]; exact h
  | MovRI d imm => obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact h
  | Store src base off =>
    obtain ⟨-, -, -, -, hsv, -, -, -, -, -, -, -, -, -, -, -, -, hsp, hctx, -⟩ := hso
    rw [hsv]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h x hx
    · rw [List.mem_singleton.mp hx]
      simp only [cast_u8_u32]
      exact ⟨fun e => hsp (UScalar.eq_of_val_eq e), fun e => hctx (UScalar.eq_of_val_eq e)⟩
  | Load dst base off => obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact h
  | CallRt sym safepoint => obtain ⟨-, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact h
  | GrowStack fr => obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact h
  | Jmp label => obtain ⟨-, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact h
  | _ => exact hso.elim

theorem PreRun.facts {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} {m m' : MState}
    (hr : PreRun p mf frame sc m sc' m') (hc : sc.called = false)
    (hreg : ∀ x ∈ sc.saves.val, x.1.val ≠ p.ri.sp.val ∧ x.1.val ≠ p.ri.ctx.val) :
    sc'.loads = sc.loads ∧ sc'.called = false ∧
      ∀ x ∈ sc'.saves.val, x.1.val ≠ p.ri.sp.val ∧ x.1.val ≠ p.ri.ctx.val := by
  induction hr with
  | refl => exact ⟨rfl, hc, hreg⟩
  | step hs hc1 _ _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih hc1 (scan_saves_regs hs hreg)
    exact ⟨h1.trans (scan_loads_uncalled hs hc), h2, h3⟩

theorem PostRun.saves_eq {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} {m m' : MState}
    (hr : PostRun p mf frame sc m sc' m') (hc : sc.called = true) : sc'.saves = sc.saves := by
  induction hr with
  | refl => rfl
  | step hs _ _ _ _ ih =>
    have h1 := scan_called_mono hs hc
    exact (ih h1).trans (scan_saves_called hs h1)
  | hop hs _ _ _ _ _ ih =>
    have h1 := scan_called_mono hs hc
    exact (ih h1).trans (scan_saves_called hs h1)

/-- `stub_saved_reg` for a pair `x`. -/
theorem stub_saved_reg' {spR ctxR : Nat} {m0 mC mB mF : MState} {saves loads : List (Std.U32 × Std.I32)}
    {moved : Bool} {x : Std.U32 × Std.I32}
    (pre : PreInv spR ctxR m0 mC saves moved) (hs : x ∈ saves)
    (hsp : mB.regs spR = mC.regs spR)
    (hslot : mB.mem.read64 (m0.regs spR + x.2.bv.signExtend 64) =
      mC.mem.read64 (m0.regs spR + x.2.bv.signExtend 64))
    (post : PostInv spR ctxR mB mF loads) (hl : x ∈ loads) :
    mF.regs x.1.val = m0.regs x.1.val := by
  rw [post.loaded x hl, hsp, pre.sp, hslot, pre.saved x hs]

/-- **Every register the stub saves comes back with its word at the stub's label** (`m0`): the
scan runs from its start (no saves, no restores, no move) to its call `a → b` with the machine in
lock step (`PreRun`), the call takes the machine from `mC` to `mB` keeping `sp` and every save
slot's word, then the restores run to the `Jmp back` (`PostRun`). The final scan's saves are
pairwise apart and are exactly its restores (`stub_at_spec`). -/
theorem stub_regs_back {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} (hargs : ArgsApart p) (hla : LabelsAgree p mf.ops.val)
    (hnone : NoLabelNone mf.ops.val)
    {sc0 a b scF : mach_verify.segprod.StubScan} {m0 mC mB mF : MState}
    (h0s : sc0.saves.val = []) (h0l : sc0.loads.val = []) (h0m : sc0.moved = false)
    (h0c : sc0.called = false) (hpc0 : m0.pc = sc0.i.val)
    (hpre : PreRun p mf frame sc0 m0 a mC)
    (hab : ScanStep p mf frame a b) (hbc : b.called = true)
    (hpost : PostRun p mf frame b mB scF mF) (hpcB : mB.pc = b.i.val)
    (hfin : SavesApart scF.saves) (hls : ∀ y ∈ scF.loads.val, y ∈ scF.saves.val)
    (hsl : ∀ x ∈ scF.saves.val, x ∈ scF.loads.val)
    (hsp : mB.regs p.ri.sp.val = mC.regs p.ri.sp.val)
    (hslot : ∀ x ∈ scF.saves.val, mB.mem.read64 (m0.regs p.ri.sp.val + x.2.bv.signExtend 64) =
      mC.mem.read64 (m0.regs p.ri.sp.val + x.2.bv.signExtend 64)) :
    ∀ x ∈ scF.saves.val, mF.regs x.1.val = m0.regs x.1.val := by
  have hFs : scF.saves = a.saves := (hpost.saves_eq hbc).trans (scan_saves_called hab hbc)
  obtain ⟨hal, hac, hareg⟩ := hpre.facts h0c (by rw [h0s]; simp)
  have hbl : b.loads.val = [] := by rw [scan_loads_uncalled hab hac, hal, h0l]
  have start : PreInv p.ri.sp.val p.ri.ctx.val m0 m0 sc0.saves.val sc0.moved := by
    rw [h0s, h0m]; exact PreInv.start _ _ _
  obtain ⟨preI, -⟩ := pre_run hargs hfin hpre (by rw [hFs] <;> exact List.prefix_refl _) start hpc0
  have postS : PostInv p.ri.sp.val p.ri.ctx.val mB mB b.loads.val := by
    rw [hbl]; exact PostInv.start _ _ _
  have hregF : ∀ x ∈ scF.loads.val, x.1.val ≠ p.ri.sp.val ∧ x.1.val ≠ p.ri.ctx.val := by
    intro x hx; have := hls x hx; rw [hFs] at this; exact hareg x this
  obtain ⟨postI, -⟩ := post_run hla hnone (loads_uniq hfin hls) hregF hpost
    (List.prefix_refl _) postS hbc hpcB
  intro x hx
  have hxa : x ∈ a.saves.val := by rw [← hFs]; exact hx
  exact stub_saved_reg' preI hxa hsp (hslot x hx) postI (hsl x hx)

/-- **Where the stub keeps its saved registers across the call** (`m0` at the stub's label, `mC`
just before the call, `mB` just after it, `mF` at the `Jmp back`): `sp` at the call is `sp` at the label,
each save slot holds its register's word at the label before the call, and each register at the
`Jmp back` holds its slot's word after the call. Hypotheses as `stub_regs_back` without the
slot's word kept across the call (the collector may relocate it: a root slot). -/
theorem stub_reg_slots {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} (hargs : ArgsApart p) (hla : LabelsAgree p mf.ops.val)
    (hnone : NoLabelNone mf.ops.val)
    {sc0 a b scF : mach_verify.segprod.StubScan} {m0 mC mB mF : MState}
    (h0s : sc0.saves.val = []) (h0l : sc0.loads.val = []) (h0m : sc0.moved = false)
    (h0c : sc0.called = false) (hpc0 : m0.pc = sc0.i.val)
    (hpre : PreRun p mf frame sc0 m0 a mC)
    (hab : ScanStep p mf frame a b) (hbc : b.called = true)
    (hpost : PostRun p mf frame b mB scF mF) (hpcB : mB.pc = b.i.val)
    (hfin : SavesApart scF.saves) (hls : ∀ y ∈ scF.loads.val, y ∈ scF.saves.val)
    (hsl : ∀ x ∈ scF.saves.val, x ∈ scF.loads.val)
    (hsp : mB.regs p.ri.sp.val = mC.regs p.ri.sp.val) :
    mC.regs p.ri.sp.val = m0.regs p.ri.sp.val ∧
    (∀ x ∈ scF.saves.val,
      mC.mem.read64 (m0.regs p.ri.sp.val + x.2.bv.signExtend 64) = m0.regs x.1.val ∧
      mF.regs x.1.val = mB.mem.read64 (m0.regs p.ri.sp.val + x.2.bv.signExtend 64)) ∧
    (∀ r : Nat, (∀ x ∈ scF.loads.val, x.1.val ≠ r) → mF.regs r = mB.regs r) ∧
    (∀ ad, (∀ x ∈ scF.saves.val, Apart8 ad (m0.regs p.ri.sp.val + x.2.bv.signExtend 64)) →
      mC.mem.read64 ad = m0.mem.read64 ad) ∧ mF.mem = mB.mem := by
  have hFs : scF.saves = a.saves := (hpost.saves_eq hbc).trans (scan_saves_called hab hbc)
  obtain ⟨hal, hac, hareg⟩ := hpre.facts h0c (by rw [h0s]; simp)
  have hbl : b.loads.val = [] := by rw [scan_loads_uncalled hab hac, hal, h0l]
  have start : PreInv p.ri.sp.val p.ri.ctx.val m0 m0 sc0.saves.val sc0.moved := by
    rw [h0s, h0m]; exact PreInv.start _ _ _
  obtain ⟨preI, -⟩ := pre_run hargs hfin hpre (by rw [hFs] <;> exact List.prefix_refl _) start hpc0
  have postS : PostInv p.ri.sp.val p.ri.ctx.val mB mB b.loads.val := by
    rw [hbl]; exact PostInv.start _ _ _
  have hregF : ∀ x ∈ scF.loads.val, x.1.val ≠ p.ri.sp.val ∧ x.1.val ≠ p.ri.ctx.val := by
    intro x hx; have := hls x hx; rw [hFs] at this; exact hareg x this
  obtain ⟨postI, -⟩ := post_run hla hnone (loads_uniq hfin hls) hregF hpost
    (List.prefix_refl _) postS hbc hpcB
  refine ⟨preI.sp, fun x hx => ⟨preI.saved x (by rw [← hFs]; exact hx), ?_⟩, postI.unloaded,
    fun ad h => preI.other ad (by rw [← hFs]; exact h), postI.mem⟩
  rw [postI.loaded x (hsl x hx), hsp, preI.sp]

section callStub
open BeamcProofs.Sim.MachEv BeamcProofs.CertCheck.SegprodGcSite
variable {W : Type}

/-- **The stub around a runtime call** (`RowSat` from `s` to `s'`, the machine states just before
and after the call): with `A x` the save slot `sp + off` of a save `x` (`sp` at the stub's label `m0`),
each saved register reads at the label what slot `A x` reads before the call and at the `Jmp back`
(`mF`) what it reads after (a relocated root slot: `regAt`); and a saved register whose slot is an
aligned stack word no root names comes back with its word at the label (`keptAt`). -/
theorem stub_call_regs {arch : Arch} {abi : Abi} {P : Prog} {runtime : BeamcProofs.Spec.Runtime W}
    {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop}
    {row : AbiRow} {s s' : State W} {tr : BeamcProofs.Spec.Trace}
    (sat : RowSat arch abi P runtime signals row s tr s')
    (hres : row.resumes = .next) (hws : row.writtenSlots s.m = [])
    (xg : row.TouchesBuf abi s.m → XExtraSep abi P s)
    {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hspR : arch.spReg = p.ri.sp.val)
    {frame : Std.I64} (hargs : ArgsApart p) (hla : LabelsAgree p mf.ops.val)
    (hnone : NoLabelNone mf.ops.val)
    {sc0 a b scF : mach_verify.segprod.StubScan} {m0 mF : MState}
    (h0s : sc0.saves.val = []) (h0l : sc0.loads.val = []) (h0m : sc0.moved = false)
    (h0c : sc0.called = false) (hpc0 : m0.pc = sc0.i.val)
    (hpre : PreRun p mf frame sc0 m0 a s.m)
    (hab : ScanStep p mf frame a b) (hbc : b.called = true)
    (hpost : PostRun p mf frame b s'.m scF mF) (hpcB : s'.m.pc = b.i.val)
    (hfin : SavesApart scF.saves) (hls : ∀ y ∈ scF.loads.val, y ∈ scF.saves.val)
    (hsl : ∀ x ∈ scF.saves.val, x ∈ scF.loads.val) :
    s.m.regs p.ri.sp.val = m0.regs p.ri.sp.val ∧
    (∀ x ∈ scF.saves.val,
      m0.regs x.1.val = s.read (.slot (m0.regs p.ri.sp.val + x.2.bv.signExtend 64)) ∧
      mF.regs x.1.val = s'.read (.slot (m0.regs p.ri.sp.val + x.2.bv.signExtend 64))) ∧
    (∀ x ∈ scF.saves.val,
      InStack arch s (m0.regs p.ri.sp.val + x.2.bv.signExtend 64).toNat →
      (m0.regs p.ri.sp.val + x.2.bv.signExtend 64).toNat % 8 = 0 →
      Loc.slot (m0.regs p.ri.sp.val + x.2.bv.signExtend 64) ∉
        machRoots arch abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites →
      mF.regs x.1.val = m0.regs x.1.val) ∧
    (∀ r : Nat, (∀ x ∈ scF.loads.val, x.1.val ≠ r) → mF.regs r = s'.read (.reg r)) ∧
    (∀ ad, (∀ x ∈ scF.saves.val, Apart8 ad (m0.regs p.ri.sp.val + x.2.bv.signExtend 64)) →
      m0.mem.read64 ad = s.read (.slot ad) ∧ mF.mem.read64 ad = s'.read (.slot ad)) := by
  obtain ⟨hsp0, -⟩ := rowSat_frame sat hres hws xg
  have hsp : s'.m.regs p.ri.sp.val = s.m.regs p.ri.sp.val := by rw [← hspR]; exact hsp0
  obtain ⟨hspC, hx, hun, hmem, hmF⟩ := stub_reg_slots hargs hla hnone h0s h0l h0m h0c hpc0 hpre hab hbc hpost hpcB
    hfin hls hsl hsp
  refine ⟨hspC, fun x hxs => ⟨(hx x hxs).1.symm, (hx x hxs).2⟩, fun x hxs hin ha hnr => ?_, hun,
    fun ad h => ⟨(hmem ad h).symm, by rw [hmF]; rfl⟩⟩
  have hk := (call_keeps_slot sat hres hws xg hin ha hnr).1
  rw [(hx x hxs).2, hk, (hx x hxs).1]

end callStub

/-! ## The producer's `roots` / `kept` registers are saves -/

open BeamcProofs.CertCheck.SegprodGcStub (RegSplit RowSlot)

/-- **A `kept` register is a save** (`RegSplit`, `stub.regs` the saves' registers): what holds for
every save (and a condition `Q` on its pair) holds for every `kept` register. -/
theorem kept_regs_of_saves {mf : BeamcCore.Mach.mach.PhysMachFunction} {stub : mach_verify.segprod.Stub}
    {saves : List (Std.U32 × Std.I32)} {rr kept : alloc.vec.Vec opt_verify.seg.Loc}
    {P : Std.U32 → Prop} {Q : Std.U32 × Std.I32 → Prop}
    (hreg : stub.regs.val = saves.map Prod.fst) (hsplit : RegSplit mf stub rr kept)
    (hall : ∀ x ∈ saves, Q x → P x.1)
    (hq : ∀ (i : Nat) (hi : i < saves.length), opt_verify.seg.Loc.Reg saves[i].1 ∈ kept.val → Q saves[i]) :
    ∀ r : Std.U32, opt_verify.seg.Loc.Reg r ∈ kept.val → P r := by
  intro r hr
  obtain ⟨i, hi, he⟩ := hsplit.2.2.1 _ hr
  have hi' : i < saves.length := by
    have := hi; rw [hreg, List.length_map] at this; exact this
  have hri : stub.regs.val[i] = saves[i].1 := by simp [hreg]
  injection he with he
  rw [he, hri] at hr ⊢
  exact hall _ (List.getElem_mem hi') (hq i hi' hr)

/-- **A register root of the stub is a save whose slot is a stack-slot root of the row**
(`RegSplit`, `stub.regs` / `stub.slots` the saves' registers / slots). -/
theorem root_regs_of_saves {mf : BeamcCore.Mach.mach.PhysMachFunction} {stub : mach_verify.segprod.Stub}
    {saves : List (Std.U32 × Std.I32)} {rr kept : alloc.vec.Vec opt_verify.seg.Loc}
    {P : Std.U32 → Prop}
    (hreg : stub.regs.val = saves.map Prod.fst) (hslots : stub.slots.val = saves.map Prod.snd)
    (hsplit : RegSplit mf stub rr kept)
    (hall : ∀ x ∈ saves, RowSlot mf stub.sp x.2 → P x.1) :
    ∀ r : Std.U32, opt_verify.seg.Loc.Reg r ∈ rr.val → P r := by
  intro r hr
  obtain ⟨i, hi, hs, he, hrow⟩ := hsplit.2.1 _ hr
  have hi' : i < saves.length := by
    have := hi; rw [hreg, List.length_map] at this; exact this
  have hri : stub.regs.val[i] = saves[i].1 := by simp [hreg]
  have hsi : stub.slots.val[i] = saves[i].2 := by simp [hslots]
  injection he with he
  rw [he, hri]
  rw [hsi] at hrow
  exact hall _ (List.getElem_mem hi') hrow

/-! ## Before the call, a register no argument move writes is kept -/

/-- **One op before the call keeps a register that is no argument register**, and the machine is at
the scan's next op. -/
theorem pre_step_reg {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} {m m' : MState} {r : Nat}
    (hr : ∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true → d.val ≠ r)
    (hs : ScanStep p mf frame sc sc') (hc : sc'.called = false) (hpc : m.pc = sc.i.val)
    (step : MachStep mf.ops.val m m') :
    m'.regs r = m.regs r ∧ m'.pc = sc'.i.val := by
  obtain ⟨-, op, hop, hso⟩ := hs
  rw [← hpc] at hop
  cases op with
  | Label x =>
    obtain ⟨-, -, hi, -⟩ := hso
    rw [step_label hop step]
    exact ⟨rfl, by simp [MState.adv, hpc, hi]⟩
  | MovRR d s =>
    obtain ⟨-, ha, -, hi, -⟩ := hso
    rw [step_movRR hop step]
    exact ⟨by simp [MState.adv, MState.set, Function.update_of_ne (hr d ha).symm],
      by simp [MState.adv, MState.set, hpc, hi]⟩
  | MovRI d imm =>
    obtain ⟨-, ha, -, -, -, -, -, -, -, -, -, hi, -⟩ := hso
    rw [step_movRI hop step]
    exact ⟨by simp [MState.adv, MState.set, Function.update_of_ne (hr d ha).symm],
      by simp [MState.adv, MState.set, hpc, hi]⟩
  | Store src base off =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hi, -⟩ := hso
    rw [step_store hop step]
    exact ⟨by simp [MState.adv, MState.store64], by simp [MState.adv, MState.store64, hpc, hi]⟩
  | CallRt sym safepoint =>
    obtain ⟨-, -, hcl, -⟩ := hso
    rw [hc] at hcl; cases hcl
  | GrowStack fr =>
    obtain ⟨-, hcl, -⟩ := hso
    rw [hc] at hcl; cases hcl
  | Load dst base off =>
    obtain ⟨hcl, -, -, -, hcl', -⟩ := hso
    rw [hc, hcl] at hcl'; cases hcl'
  | Jmp label =>
    obtain ⟨hcl, -, hcl', -⟩ := hso
    rw [hc, hcl] at hcl'; cases hcl'
  | _ => exact hso.elim

/-- **The saves keep every register that is no argument register** (the registers an unsaved
register root of the row lives in, `ArgsApart`'s counterpart for the row's roots). -/
theorem pre_run_reg {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} {m m' : MState} {r : Nat}
    (hr : ∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true → d.val ≠ r)
    (hrun : PreRun p mf frame sc m sc' m') (hpc : m.pc = sc.i.val) :
    m'.regs r = m.regs r := by
  induction hrun with
  | refl => rfl
  | step hs hc step _ ih =>
    obtain ⟨h1, hpc1⟩ := pre_step_reg hr hs hc hpc step
    rw [ih hpc1, h1]


section rowMach
open BeamcProofs.Sim.MachEv BeamcProofs.CertCheck.SegprodGcSite BeamcProofs.CertCheck.SegprodGcInline
open BeamcProofs.CertCheck.SegprodGcStub (RowSlot)
open BeamcProofs.Sim.F0.CertBridge (MfIn rootAbs rootRaw)
variable {W : Type}

/-- **A save slot that is a stack-slot root of the call's row is a machine root** (`rowIn`): the
row at the stub's `CallRt` is the program's StackMap row there (`stackRoots_callRt`). -/
theorem rowSlot_mach {abi : Abi} {P : Prog} {s : State W} {liveX : Nat}
    {written : CtxField → Bool} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hin : MfIn Arch.x86.csrs P s.func mf) {sym : beamc_core.mach.RtSym} {safepoint : Std.U32}
    (hop : mf.ops.val[s.m.pc]? = some (.CallRt sym safepoint))
    (hn : safepoint ≠ opt_verify.seg.NONE) (hl : safepoint.val < mf.safepoints.val.length)
    {off : Std.I32} (h0 : 0 ≤ off.val) (hrow : RowSlot mf safepoint off) :
    Loc.slot (s.m.regs Arch.x86.spReg + off.bv.signExtend 64) ∈
      machRoots Arch.x86 abi P s (s.m.pc + 1) liveX written := by
  obtain ⟨row, hrow0, e, he, hk, hc⟩ := hrow
  have hrow1 : mf.safepoints.val[safepoint.val] = row := by
    rw [List.getElem?_eq_getElem hl] at hrow0; exact Option.some.inj hrow0
  have hc' : off.bv.signExtend 64 = e.reg_or_slot.bv.signExtend 64 := by
    have := congrArg IScalar.bv hc
    rw [IScalar.cast_bv_eq, IScalar.cast_bv_eq] at this
    exact this.symm
  have hv : e.reg_or_slot.val = off.val := by
    have := congrArg BitVec.toInt hc'
    rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide)] at this
    exact this.symm
  have h0' : 0 ≤ e.reg_or_slot.val := by rw [hv]; exact h0
  have haddr : off.bv.signExtend 64 = BitVec.ofNat 64 e.reg_or_slot.val.toNat := by
    rw [hc']
    have hB := e.reg_or_slot.hBounds
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide)]
    have hv2 : e.reg_or_slot.bv.toInt = e.reg_or_slot.val := rfl
    rw [hv2, BitVec.toInt_eq_toNat_cond]
    simp only [IScalarTy.numBits] at hB ⊢
    simp only [BitVec.toNat_ofNat]
    have hlt : e.reg_or_slot.val.toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    split <;> omega
  rw [haddr]
  simp only [machRoots, List.mem_append, List.mem_map]
  refine .inl (.inl (.inl ⟨FLoc.slot e.reg_or_slot.val.toNat, ?_, rfl⟩))
  rw [stackRoots_callRt hin hop hn hl, Option.getD_some, List.mem_filterMap]
  refine ⟨e, ?_, by simp only [rootAbs, rootRaw, if_pos h0', hk]⟩
  rw [hrow1]; exact he

end rowMach

/-! ## Save slots are at non-negative offsets -/

theorem scan_step_nonneg {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan} (hs : ScanStep p mf frame sc sc')
    (h : ∀ x ∈ sc.saves.val, 0 ≤ x.2.val) : ∀ x ∈ sc'.saves.val, 0 ≤ x.2.val := by
  obtain ⟨-, op, -, hso⟩ := hs
  cases op with
  | Label x => obtain ⟨-, keep, -⟩ := hso; rw [keep.saves]; exact h
  | MovRR d s => obtain ⟨-, -, keep, -⟩ := hso; rw [keep.saves]; exact h
  | MovRI d imm => obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact h
  | Store src base off =>
    obtain ⟨-, -, h0, -, hsv, -⟩ := hso
    rw [hsv]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h x hx
    · rw [List.mem_singleton.mp hx]; exact h0
  | Load dst base off => obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact h
  | CallRt sym safepoint => obtain ⟨-, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact h
  | GrowStack fr => obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact h
  | Jmp label => obtain ⟨-, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact h
  | _ => exact hso.elim

/-- **Every save of an accepted scan is at a non-negative offset** (the `Store` arm's
`0 ≤ off`), for the scan `stub_at_spec` gives. -/
theorem scan_saves_nonneg {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc0 sc : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (ScanStep p mf frame) sc0 sc) (h0 : sc0.saves.val = []) :
    ∀ x ∈ sc.saves.val, 0 ≤ x.2.val := by
  induction h with
  | refl => rw [h0]; simp
  | tail _ hs ih => exact scan_step_nonneg hs ih

/-! ## T6b-2: `GcSite` for a cold stub -/

/-! ## `is_x86_csr` -/

open BeamcProofs.Ssa (bind_eq_ok loop_ind add1_ok)

theorem x86_csr_val : mach.X86_CSR.val = [3#u8, 5#u8, 12#u8] := by
  unfold mach.X86_CSR; first | rfl | simp [Array.make]

theorem aidx_ok {α} {n : Std.Usize} (v : Array α n) (i : Std.Usize) (x : α)
    (h : Array.index_usize v i = ok x) : v.val[i.val]? = some x := by
  unfold Array.index_usize at h
  split at h
  · simp at h
  · rename_i y hy; simp at h; subst h; exact hy

/-- **`is_x86_csr` refuses only the x86 callee-saved registers** (`rbx`, `rbp`, `r12`). -/
theorem is_x86_csr_false {r : Std.U8} (h : mach_verify.segprod.is_x86_csr r = ok false) :
    r.val ≠ 3 ∧ r.val ≠ 5 ∧ r.val ≠ 12 := by
  have key : ∀ (j : Nat) (v : Std.U8), mach.X86_CSR.val[j]? = some v → v ≠ r := by
    unfold mach_verify.segprod.is_x86_csr mach_verify.segprod.is_x86_csr_loop at h
    refine loop_ind _ (fun x => 3 - x.2.val)
      (fun x => x.1 = false → ∀ j < x.2.val, ∀ v : Std.U8, mach.X86_CSR.val[j]? = some v → v ≠ r)
      (fun y => y = false → ∀ (j : Nat) (v : Std.U8), mach.X86_CSR.val[j]? = some v → v ≠ r)
      ?_ _ _ (by simp) h rfl
    rintro ⟨found, k⟩ hi
    dsimp only at hi ⊢
    unfold mach_verify.segprod.is_x86_csr_loop.body
    simp only [lift, bind_ok, Slice.len, Array.to_slice, x86_csr_val, List.length_cons,
      List.length_nil] at *
    constructor
    · intro y hy
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
      · rename_i hge
        have := Result.ok_injective hy
        simp only [ControlFlow.done.injEq] at this
        subst this
        intro hf j v hv
        have hj : j < 3 := by
          by_contra hc
          rw [List.getElem?_eq_none (by simp; omega)] at hv
          cases hv
        have hk : 3 ≤ k.val := by simp at hge; omega
        exact hi hf j (by omega) v hv
    · intro x' hx
      split at hx
      · rename_i hlt
        obtain ⟨v1, h1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hv1 := aidx_ok _ _ _ h1
        rw [x86_csr_val] at hv1
        obtain ⟨f1, hf1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨k2, hk2, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have := Result.ok_injective hx
        simp only [ControlFlow.cont.injEq] at this
        subst this
        have e2 := add1_ok _ _ hk2
        have hlt' : k.val < 3 := by simpa using hlt
        refine ⟨fun hf j hj v hv => ?_, by simp only; omega⟩
        dsimp only at hf hj
        split at hf1
        · have e1 := Result.ok_injective hf1; subst e1; cases hf
        · rename_i hne
          rw [← Result.ok_injective hf1] at hf
          rcases Nat.lt_or_ge j k.val with hjk | hjk
          · exact hi hf j hjk v hv
          · have hjk' : j = k.val := by omega
            subst hjk'
            rw [hv1] at hv; cases hv; exact hne
      · simp at hx
  refine ⟨fun e => key 0 3#u8 (by rw [x86_csr_val]; rfl) ?_, fun e => key 1 5#u8 (by rw [x86_csr_val]; rfl) ?_,
    fun e => key 2 12#u8 (by rw [x86_csr_val]; rfl) ?_⟩ <;>
    exact UScalar.eq_of_val_eq (by simp [e])

/-- The saves of an accepted scan are no x86 callee-saved register (`is_x86_csr`). -/
theorem scan_saves_noncsr {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc0 sc : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (ScanStep p mf frame) sc0 sc) (h0 : sc0.saves.val = []) :
    ∀ x ∈ sc.saves.val, x.1.val ≠ 3 ∧ x.1.val ≠ 5 ∧ x.1.val ≠ 12 := by
  induction h with
  | refl => rw [h0]; simp
  | @tail a b _ hs ih =>
    obtain ⟨-, op, -, hso⟩ := hs
    cases op with
    | Label x => obtain ⟨-, keep, -⟩ := hso; rw [keep.saves]; exact ih
    | MovRR d s => obtain ⟨-, -, keep, -⟩ := hso; rw [keep.saves]; exact ih
    | MovRI d imm => obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | Store src base off =>
      obtain ⟨-, -, -, -, hsv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcsr⟩ := hso
      rw [hsv]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih x hx
      · rw [List.mem_singleton.mp hx]
        simp only [cast_u8_u32]
        exact is_x86_csr_false hcsr
    | Load dst base off => obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | CallRt sym safepoint => obtain ⟨-, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | GrowStack fr => obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | Jmp label => obtain ⟨-, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | _ => exact hso.elim

/-- A stub's saved registers are register bytes (`Store`'s `src`, a `u8`). -/
theorem scan_saves_small {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc0 sc : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (ScanStep p mf frame) sc0 sc) (h0 : sc0.saves.val = []) :
    ∀ x ∈ sc.saves.val, x.1.val < 256 := by
  induction h with
  | refl => rw [h0]; simp
  | @tail a b _ hs ih =>
    obtain ⟨-, op, -, hso⟩ := hs
    cases op with
    | Label x => obtain ⟨-, keep, -⟩ := hso; rw [keep.saves]; exact ih
    | MovRR d s => obtain ⟨-, -, keep, -⟩ := hso; rw [keep.saves]; exact ih
    | MovRI d imm => obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | Store src base off =>
      obtain ⟨-, -, -, -, hsv, -⟩ := hso
      rw [hsv]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih x hx
      · rw [List.mem_singleton.mp hx]
        simp only [cast_u8_u32]
        have hb := src.hBounds
        simp only [UScalarTy.numBits] at hb
        omega
    | Load dst base off => obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | CallRt sym safepoint => obtain ⟨-, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | GrowStack fr => obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | Jmp label => obtain ⟨-, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | _ => exact hso.elim

/-- A register `RootOf` a row, other than `NONE`, is an x86 callee-saved register. -/
theorem rootOf_reg_csr {sp : Std.I64} {rs : List beamc_core.abi.StackMapRoot}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {r : Std.U32}
    (h : BeamcProofs.CertCheck.SegprodGcInline.RootOf sp rs ar (.Reg r)) (hne : r ≠ opt_verify.seg.NONE) :
    r.val = 3 ∨ r.val = 5 ∨ r.val = 12 := by
  rcases h with h | ⟨x, -, -, -, hi⟩
  · exact absurd h hne
  have hm := List.mem_of_getElem? hi
  simpa using hm

/-- The saves of an accepted scan are in 8-aligned slots inside the frame. -/
theorem scan_saves_slot {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc0 sc : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (ScanStep p mf frame) sc0 sc) (h0 : sc0.saves.val = []) :
    ∀ x ∈ sc.saves.val, 0 ≤ x.2.val ∧ x.2.val + 8 ≤ frame.val ∧ x.2.val % 8 = 0 := by
  induction h with
  | refl => rw [h0]; simp
  | @tail a b _ hs ih =>
    obtain ⟨-, op, -, hso⟩ := hs
    cases op with
    | Label x => obtain ⟨-, keep, -⟩ := hso; rw [keep.saves]; exact ih
    | MovRR d s => obtain ⟨-, -, keep, -⟩ := hso; rw [keep.saves]; exact ih
    | MovRI d imm => obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | Store src base off =>
      obtain ⟨-, -, h0', h8, hsv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hal, -⟩ := hso
      rw [hsv]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih x hx
      · rw [List.mem_singleton.mp hx]; exact ⟨h0', h8, hal⟩
    | Load dst base off => obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | CallRt sym safepoint => obtain ⟨-, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | GrowStack fr => obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | Jmp label => obtain ⟨-, -, -, -, -, -, -, -, hsv, -⟩ := hso; rw [hsv]; exact ih
    | _ => exact hso.elim

/-- A non-negative 32-bit offset, sign-extended, is its natural value. -/
theorem signExtend_nonneg {off : Std.I32} (h0 : 0 ≤ off.val) :
    off.bv.signExtend 64 = BitVec.ofNat 64 off.val.toNat := by
  have hB := off.hBounds
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  have hv2 : off.bv.toInt = off.val := rfl
  rw [hv2, BitVec.toInt_eq_toNat_cond]
  simp only [IScalarTy.numBits] at hB ⊢
  simp only [BitVec.toNat_ofNat]
  have hlt : off.val.toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  split <;> omega

/-- **A save slot inside the frame is a stack word** (`keptOk`'s `InStack` and alignment): with
the frame `[sp, sp + frame)` inside the stack and `sp` 8-aligned, the slot `sp + off`
(`0 ≤ off`, `off + 8 ≤ frame`, `off % 8 = 0`) is at `sp.toNat + off`, inside the stack and aligned. -/
theorem slot_in_frame {sp : BitVec 64} {off : Std.I32} {frame : Int} {top : Nat}
    (h0 : 0 ≤ off.val) (h8 : off.val + 8 ≤ frame) (hal : off.val % 8 = 0)
    (hF : (sp.toNat : Int) + frame ≤ top) (htop : top < 2 ^ 64) (hsp : sp.toNat % 8 = 0) :
    sp.toNat ≤ (sp + off.bv.signExtend 64).toNat ∧ (sp + off.bv.signExtend 64).toNat + 8 ≤ top ∧
      (sp + off.bv.signExtend 64).toNat % 8 = 0 ∧
      ((sp + off.bv.signExtend 64).toNat : Int) = sp.toNat + off.val := by
  rw [signExtend_nonneg h0, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hlt : off.val.toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
  omega

open BeamcProofs.Ssa (vidx_ok) in
/-- **`row_has_slot` says `false` only when the row has no stack-slot root at `off`**
(the converse of `row_has_slot_true`): a `kept` register's slot is no `RowSlot`. -/
theorem row_has_slot_false {mf : BeamcCore.Mach.mach.PhysMachFunction} {sp : Std.U32} {off : Std.I32}
    (h : mach_verify.segprod.row_has_slot mf sp off = ok false) : ¬ RowSlot mf sp off := by
  rintro ⟨row, hrow, e, he, hk, hc⟩
  unfold mach_verify.segprod.row_has_slot at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv : i.val = sp.val := by
    have := (Result.ok_injective hi).symm
    rw [this]; exact BeamcProofs.CertCheck.SegprodGcInline.cast_usize_u32 sp
  simp only [alloc.vec.Vec.len] at h
  split at h
  · obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi2v : i2.val = sp.val := by
      have := (Result.ok_injective hi2).symm
      rw [this]; exact BeamcProofs.CertCheck.SegprodGcInline.cast_usize_u32 sp
    obtain ⟨ms, hms, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hl, rfl⟩ := vidx_ok _ _ _ hms
    have hrow' : mf.safepoints.val[i2.val] = row := by
      have := hrow; rw [← hi2v, List.getElem?_eq_getElem hl] at this; exact Option.some.inj this
    rw [hrow'] at h
    unfold mach_verify.segprod.row_has_slot_loop at h
    have key := loop_ind _ (fun z => row.roots.val.length - z.2.val)
      (fun z => z.1 = false → ∀ (j : Nat) (hj : j < row.roots.val.length), j < z.2.val →
        ¬ ((row.roots.val[j]).loc_kind = .StackSlot ∧
          IScalar.cast .I64 (row.roots.val[j]).reg_or_slot = IScalar.cast .I64 off))
      (fun z => z = false → ∀ (j : Nat) (hj : j < row.roots.val.length),
        ¬ ((row.roots.val[j]).loc_kind = .StackSlot ∧
          IScalar.cast .I64 (row.roots.val[j]).reg_or_slot = IScalar.cast .I64 off)) ?_ _ _
      (fun _ j _ h0 => absurd h0 (by simp)) h rfl
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      exact key j hj ⟨hk, hc⟩
    rintro ⟨hit, k⟩ hI
    dsimp only at hI ⊢
    unfold mach_verify.segprod.row_has_slot_loop.body
    simp only [alloc.vec.Vec.len]
    constructor
    · intro y hy
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
      · rename_i hge
        have := Result.ok_injective hy
        simp only [ControlFlow.done.injEq] at this
        subst this
        intro hf j hj
        exact hI hf j hj (by simp at hge; omega)
    · intro z' hz
      split at hz
      · rename_i hlt
        have hlt' : k.val < row.roots.val.length := by simpa using hlt
        obtain ⟨smr, hsmr, hz⟩ := (bind_eq_ok _ _ _).mp hz
        obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hsmr
        obtain ⟨h1, hh1, hz⟩ := (bind_eq_ok _ _ _).mp hz
        obtain ⟨k1, hk1, hz⟩ := (bind_eq_ok _ _ _).mp hz
        have := Result.ok_injective hz
        simp only [ControlFlow.cont.injEq] at this
        subst this
        have e1 := add1_ok _ _ hk1
        refine ⟨fun hf j hj hjk => ?_, by simp only; omega⟩
        dsimp only at hf hjk
        rcases Nat.lt_or_ge j k.val with hjk' | hjk'
        · split at hh1
          · cases Result.ok_injective hh1; exact hI hf j hj hjk'
          · obtain ⟨_, -, hh1⟩ := (bind_eq_ok _ _ _).mp hh1
            obtain ⟨_, -, hh1⟩ := (bind_eq_ok _ _ _).mp hh1
            split at hh1
            · cases Result.ok_injective hh1; cases hf
            · cases Result.ok_injective hh1; exact hI hf j hj hjk'
          · cases Result.ok_injective hh1; exact hI hf j hj hjk'
        · have hjk2 : j = k.val := by omega
          subst hjk2
          split at hh1
          · rename_i hkind; rintro ⟨h2, -⟩; rw [hkind] at h2; cases h2
          · obtain ⟨i2', hi2', hh1⟩ := (bind_eq_ok _ _ _).mp hh1
            obtain ⟨i3', hi3', hh1⟩ := (bind_eq_ok _ _ _).mp hh1
            split at hh1
            · cases Result.ok_injective hh1; cases hf
            · rename_i hne
              rintro ⟨-, h3⟩
              apply hne
              have e2 : i2' = IScalar.cast .I64 (row.roots.val[k.val]).reg_or_slot := by
                simpa [lift] using hi2'.symm
              have e3 : i3' = IScalar.cast .I64 off := by simpa [lift] using hi3'.symm
              rw [e2, e3]; exact h3
          · rename_i hkind; rintro ⟨h2, -⟩; rw [hkind] at h2; cases h2
      · simp at hz
  · rename_i hge
    have : sp.val < mf.safepoints.val.length := by
      by_contra hc'
      rw [List.getElem?_eq_none (by omega)] at hrow; cases hrow
    exact absurd (by simpa [hiv] using this) hge

/-! ## GCSITE-STUB-SLOTAT: a slot root is apart from every save slot -/

section slotAt
open BeamcProofs.CertCheck.SegprodSound BeamcProofs.RouteB.Checker.MachInv BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.SegprodGcStub (StubRootOf SlotOkWith slot_overlaps_false cast_i64_val')

/-- **The word of a stack-slot root's node**: `sp_node (sp + off)` evaluates, in any checker arena
`T` extending its own, to `SpEntry + sp + off`. -/
theorem spnode_evalC {sp : Std.I64} {xo : Std.I16} (h0 : 0 ≤ xo.val) {off : Std.I64} {a : Std.U32}
    {ar0 ar0' A T : XA} (ho : sp + IScalar.cast .I64 xo = ok off)
    (hsn : mach_verify.segprod.sp_node ar0 off = ok (a, ar0'))
    (g : BeamcProofs.CertCheck.AddSound.Grows ar0' A)
    (wf : WFC T) (pre : A.nodes.val <+: T.nodes.val) (no : A.overflow = false)
    (sm : T.nodes.val.length ≤ 4294967295)
    {E : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena T) E ρ) (R : Reads) :
    evalC (wArena T) E ρ R a.val = E.spEntry + sp.bv + BitVec.ofNat 64 xo.val.toNat := by
  obtain ⟨-, hat⟩ := sp_node_at hsn
  have no0 : ar0'.overflow = false := ovf_of_grows g no
  obtain ⟨hAT, hval⟩ := hat T wf (g.1.trans pre) no0
  have hlt : a.val < T.nodes.val.length := by
    have := arith_lt hAT; simpa [wArena] using this
  have hw := arith_writes (R := R) pv hAT a rfl (ne_none_of_lt hlt sm)
  have he : evalC (wArena T) E ρ R a.val = ρ a.val := hw.eval pv
  rw [he, hval E ρ pv sm, add_assoc]
  congr 1
  have hb : IScalar.bv off = IScalar.bv sp + IScalar.bv (IScalar.cast .I64 xo) := (i64_add ho).2
  have hB := xo.hBounds
  simp only [I64.bv]
  rw [hb, IScalar.cast_bv_eq]
  congr 1
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  have hv : xo.bv.toInt = xo.val := rfl
  rw [hv, BitVec.toInt_eq_toNat_cond]
  simp only [IScalarTy.numBits] at hB ⊢
  simp only [BitVec.toNat_ofNat]
  have hlt2 : xo.val.toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt2]
  split <;> omega

/-- Two words `sp + a`, `sp + b` with small offsets at least 8 apart are `Apart8`. -/
theorem apart8_ofNat (sp : BitVec 64) {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : 8 ≤ (a : Int) - b ∨ 8 ≤ (b : Int) - a) :
    Apart8 (sp + BitVec.ofNat 64 a) (sp + BitVec.ofNat 64 b) := by
  unfold Apart8
  have e : sp + BitVec.ofNat 64 a - (sp + BitVec.ofNat 64 b) = BitVec.ofNat 64 a - BitVec.ofNat 64 b := by
    abel
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  omega

/-- **A row slot root at no save offset is `Apart8` from every save slot** (`stub_slots_ok`:
the same offset or apart; `StubRootOf`: not the same). -/
theorem rowslot_apart_save (sp : BitVec 64) {xo : Std.I16} (h0 : 0 ≤ xo.val) {y : Std.I32}
    (hy0 : 0 ≤ y.val) (hne : IScalar.cast .I64 y ≠ IScalar.cast .I64 xo)
    (hok : SlotOkWith (IScalar.cast .I64 xo) (IScalar.cast .I64 y)) :
    Apart8 (sp + BitVec.ofNat 64 xo.val.toNat) (sp + y.bv.signExtend 64) := by
  rw [signExtend_nonneg hy0]
  rcases hok with e | hov
  · exact absurd e.symm hne
  have := slot_overlaps_false hov
  have hx : (IScalar.cast .I64 xo).val = xo.val := IScalar.val_mod_pow_greater_numBits _ _ (by decide)
  rw [hx, cast_i64_val'] at this
  have hBx := xo.hBounds
  have hBy := y.hBounds
  simp only [IScalarTy.numBits] at hBx hBy
  apply apart8_ofNat sp (by omega) (by omega)
  omega

end slotAt

/-! ## `stub_slots_ok`'s frame half: the save slots lie below the CSR save area -/

theorem stub_slots_ok_loop0_below {stub : mach_verify.segprod.Stub} {csr_lo : Std.I64} {ok1 : Bool}
    {y : Std.U32 × alloc.vec.Vec Std.I32 × Bool}
    (h : mach_verify.segprod.stub_slots_ok_loop0 stub csr_lo ok1 0#usize = ok y) :
    y.1 = stub.sp ∧ y.2.1 = stub.slots ∧ (y.2.2 = true → ok1 = true ∧
      ∀ j (hj : j < stub.slots.val.length), (IScalar.cast .I64 stub.slots.val[j]).val + 8 ≤ csr_lo.val) := by
  unfold mach_verify.segprod.stub_slots_ok_loop0 at h
  refine loop_ind _ (fun z => stub.slots.val.length - z.2.val)
    (fun z => (z.1 = true → ok1 = true) ∧ (z.1 = true → ∀ j (hj : j < stub.slots.val.length),
      j < z.2.val → (IScalar.cast .I64 stub.slots.val[j]).val + 8 ≤ csr_lo.val))
    (fun y => y.1 = stub.sp ∧ y.2.1 = stub.slots ∧ (y.2.2 = true → ok1 = true ∧
      ∀ j (hj : j < stub.slots.val.length), (IScalar.cast .I64 stub.slots.val[j]).val + 8 ≤ csr_lo.val))
    ?_ _ _ ⟨id, fun _ j _ h2 => absurd h2 (by simp)⟩ h
  rintro ⟨o, k⟩ ⟨hok, hI⟩
  dsimp only at hok hI ⊢
  unfold mach_verify.segprod.stub_slots_ok_loop0.body
  simp only [alloc.vec.Vec.len]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · rename_i hge
      have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      refine ⟨rfl, rfl, fun ht => ⟨hok ht, fun j hj => hI ht j hj ?_⟩⟩
      have : ¬ k.val < stub.slots.val.length := by simpa using hge
      omega
  · intro x' hx
    split at hx
    · rename_i hlt
      have hlt' : k.val < stub.slots.val.length := by simpa using hlt
      obtain ⟨i1, hi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi1
      obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have e2 : i2 = IScalar.cast .I64 stub.slots.val[k.val] := by simpa [lift] using hi2.symm
      subst e2
      obtain ⟨i3, hi3, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨o2, ho2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have := Result.ok_injective hx
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e1 := add1_ok _ _ hk1
      have a3 := IScalar.add_equiv (IScalar.cast .I64 stub.slots.val[k.val]) 8#i64
      rw [hi3] at a3
      try simp only at a3
      have hstep : o2 = true → o = true ∧ (IScalar.cast .I64 stub.slots.val[k.val]).val + 8 ≤ csr_lo.val := by
        intro ht
        split at ho2
        · cases Result.ok_injective ho2; cases ht
        · rename_i hgt
          cases Result.ok_injective ho2
          refine ⟨ht, ?_⟩
          have : ¬ i3.val > csr_lo.val := by intro c; apply hgt; simpa [IScalar.lt_equiv] using c
          have h8 : (8#i64 : Std.I64).val = 8 := by decide
          have := a3.2.1
          rw [h8] at this
          omega
      refine ⟨⟨fun ht => hok (hstep ht).1, fun ht j hj hjk => ?_⟩, by simp only; omega⟩
      dsimp only at ht hjk
      rcases Nat.lt_or_ge j k.val with hjk' | hjk'
      · exact hI (hstep ht).1 j hj hjk'
      · have : j = k.val := by omega
        subst this; exact (hstep ht).2
    · simp at hx

/-- **`stub_slots_ok`'s frame half**: every save slot lies below the CSR save area (`csr_lo`,
`frame_size - 8 · |saved CSRs|`, as the producer computes it). -/
theorem stub_slots_ok_below {mf : BeamcCore.Mach.mach.PhysMachFunction} {stub : mach_verify.segprod.Stub}
    (h : mach_verify.segprod.stub_slots_ok mf stub = ok true) :
    ∃ (v : alloc.vec.Vec Std.U32) (i3 csr_lo : Std.I64),
      mach_verify.segprod.saved_csrs mf = ok v ∧
      8#i64 * UScalar.hcast .I64 (alloc.vec.Vec.len v) = ok i3 ∧
      UScalar.hcast .I64 mf.frame_size - i3 = ok csr_lo ∧
      ∀ y ∈ stub.slots.val, (IScalar.cast .I64 y).val + 8 ≤ csr_lo.val := by
  unfold mach_verify.segprod.stub_slots_ok at h
  simp only [lift, bind_ok] at h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨csr, hcsr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨y, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hy1, hy2, hy3⟩ := stub_slots_ok_loop0_below h0
  have hok1 : y.2.2 = true := by
    obtain ⟨i4, v1, ok1⟩ := y
    simp only at hy1 hy2 hy3 ⊢
    subst hy1 hy2
    simp at h
    split at h
    · first | (cases Result.ok_injective h; rfl) | exact h | simpa using h
    · split at h
      · obtain ⟨ms, -, h⟩ := (bind_eq_ok _ _ _).mp h
        exact (BeamcProofs.CertCheck.SegprodGcStub.stub_slots_ok_loop1_spec h).1
      · first | (cases Result.ok_injective h; rfl) | exact h | simpa using h
  obtain ⟨-, hall⟩ := hy3 hok1
  refine ⟨v, i3, csr, hv, hi3, hcsr, fun y hy => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  exact hall j hj

/-! ## GCSITE-STUB-KEPT: a `kept` register's slot is no stack-slot root of the row -/

/-- What `stub_reg_split` puts in `kept`: a stub register whose save slot (if any) the row does not
have as a stack-slot root (`row_has_slot = false`, `row_has_slot_false`). -/
def KeptNotRow (mf : BeamcCore.Mach.mach.PhysMachFunction) (stub : mach_verify.segprod.Stub)
    (kept : alloc.vec.Vec opt_verify.seg.Loc) : Prop :=
  ∀ l ∈ kept.val, ∃ (i : Nat) (hi : i < stub.regs.val.length), l = .Reg stub.regs.val[i] ∧
    ∀ hs : i < stub.slots.val.length, ¬ RowSlot mf stub.sp stub.slots.val[i]

set_option maxHeartbeats 1000000 in
theorem stub_reg_split_kept {mf : BeamcCore.Mach.mach.PhysMachFunction} {stub : mach_verify.segprod.Stub}
    {rr kept : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.stub_reg_split mf stub = ok (rr, kept)) : KeptNotRow mf stub kept := by
  unfold mach_verify.segprod.stub_reg_split at h
  split at h
  · unfold mach_verify.segprod.stub_reg_split_loop at h
    refine loop_ind _ (fun z => stub.regs.val.length - z.2.2.val)
      (fun z => KeptNotRow mf stub z.2.1) (fun y => KeptNotRow mf stub y.2) ?_ _ _
      (by intro l hl; simp at hl) h
    rintro ⟨r0, k0, i⟩ hK
    dsimp only at hK ⊢
    unfold mach_verify.segprod.stub_reg_split_loop.body
    simp only [alloc.vec.Vec.len]
    constructor
    · intro y hy
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
      · have := Result.ok_injective hy
        simp only [ControlFlow.done.injEq] at this
        subst this
        exact hK
    · intro z' hz
      split at hz
      · rename_i hlt
        have hlt' : i.val < stub.regs.val.length := by simpa using hlt
        obtain ⟨⟨r1, k1⟩, hrk, hz⟩ := (bind_eq_ok _ _ _).mp hz
        obtain ⟨i4, hi4, hz⟩ := (bind_eq_ok _ _ _).mp hz
        have := Result.ok_injective hz
        simp only [ControlFlow.cont.injEq] at this
        subst this
        have e4 := add1_ok _ _ hi4
        refine ⟨?_, by simp only; omega⟩
        dsimp only
        split at hrk
        · rename_i hls
          have hls' : i.val < stub.slots.val.length := by simpa using hls
          obtain ⟨o, ho, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
          obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ho
          obtain ⟨b, hb, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
          split at hrk
          · obtain ⟨i5, hi5, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi5
            obtain ⟨r2, hr2, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            have e := Result.ok_injective hrk
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            exact hK
          · rename_i hbf
            have hb' : mach_verify.segprod.row_has_slot mf stub.sp stub.slots.val[i.val] = ok false := by
              cases b
              · exact hb
              · exact absurd rfl hbf
            obtain ⟨i5, hi5, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi5
            obtain ⟨k2, hk2, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            have e := Result.ok_injective hrk
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            intro l hl
            rw [BeamcProofs.Ssa.push_ok _ _ _ hk2] at hl
            rcases List.mem_append.mp hl with hl | hl
            · exact hK l hl
            · rw [List.mem_singleton.mp hl]
              exact ⟨i.val, hlt', rfl, fun _ => row_has_slot_false hb'⟩
        · rename_i hls
          obtain ⟨i5, hi5, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
          obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi5
          obtain ⟨k2, hk2, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
          have e := Result.ok_injective hrk
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          intro l hl
          rw [BeamcProofs.Ssa.push_ok _ _ _ hk2] at hl
          rcases List.mem_append.mp hl with hl | hl
          · exact hK l hl
          · rw [List.mem_singleton.mp hl]
            refine ⟨i.val, hlt', rfl, fun hs => absurd hs ?_⟩
            simpa using hls
      · simp at hz
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    intro l hl; simp at hl

section keptMach
open BeamcProofs.Sim.MachEv BeamcProofs.CertCheck.SegprodGcSite BeamcProofs.CertCheck.SegprodGcInline
open BeamcProofs.Sim.F0.CertBridge (MfIn rootAbs rootRaw rootAbs_slot_iff)
variable {W : Type}

/-- The caller frames' roots (`machRoots`' second part). -/
def callerRoots (arch : Arch) (prog : Prog) (s : State W) : List Loc :=
  s.frames.zipIdx.flatMap (fun ⟨fr, j⟩ =>
    ((prog.stackRoots fr.func fr.retOp).getD []).map
      (frameLoc arch prog s j (fr.sp + BitVec.ofNat 64 arch.raPush)))

/-- With no caller frames (F0) there are no caller roots. -/
theorem callerRoots_nil {arch : Arch} {prog : Prog} {s : State W} (h : s.frames = []) :
    callerRoots arch prog s = [] := by
  simp [callerRoots, h]

/-- **A stack word of this frame that is no stack-slot root of the call's row is no machine root**:
the row's roots are its slots `SP + off` (`stackRoots_callRt`), the caller frames' roots lie apart
from this frame `[SP, SP + F)` (`hcallers`; none in F0, `callerRoots_nil`), and the `ctx` roots lie
outside the process stack (`Separated`). -/
theorem slot_not_machRoot {abi : Abi} {P : Prog} {s : State W} {liveX : Nat}
    {written : CtxField → Bool} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hin : MfIn Arch.x86.csrs P s.func mf) {sym : beamc_core.mach.RtSym} {safepoint : Std.U32}
    (hop : mf.ops.val[s.m.pc]? = some (.CallRt sym safepoint))
    (hn : safepoint ≠ opt_verify.seg.NONE) (hl : safepoint.val < mf.safepoints.val.length)
    {F : Int} (hcallers : ∀ l ∈ callerRoots Arch.x86 P s, ∀ a, l = Loc.slot a →
      (a.toNat : Int) + 8 ≤ (s.m.regs Arch.x86.spReg).toNat ∨
        ((s.m.regs Arch.x86.spReg).toNat : Int) + F ≤ a.toNat)
    (hsep : Separated Arch.x86 abi s)
    (hlo : s.stackLo.toNat ≤ (s.m.regs Arch.x86.spReg).toNat)
    {off : Std.I32} (h0 : 0 ≤ off.val)
    (hst : InStack Arch.x86 s (s.m.regs Arch.x86.spReg + off.bv.signExtend 64).toNat)
    (hAF : ((s.m.regs Arch.x86.spReg + off.bv.signExtend 64).toNat : Int) + 8 ≤
      (s.m.regs Arch.x86.spReg).toNat + F)
    (hnr : ¬ RowSlot mf safepoint off) :
    Loc.slot (s.m.regs Arch.x86.spReg + off.bv.signExtend 64) ∉
      machRoots Arch.x86 abi P s (s.m.pc + 1) liveX written := by
  have hB := off.hBounds
  simp only [IScalarTy.numBits] at hB
  obtain ⟨hst1, hst2⟩ := hst
  intro hm
  unfold machRoots at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hm | hm) | hm) | hm
  · -- the row's own roots
    rw [stackRoots_callRt hin hop hn hl, Option.getD_some, List.mem_map] at hm
    obtain ⟨fl, hfl, he⟩ := hm
    rw [List.mem_filterMap] at hfl
    obtain ⟨e, hemem, hea⟩ := hfl
    cases fl with
    | reg r => cases he
    | slot o =>
      simp only [FLoc.at, Loc.slot.injEq] at he
      have hraw := (rootAbs_slot_iff _ _ _).mp hea
      unfold rootRaw at hraw
      split at hraw
      · rename_i he0
        have heB := e.reg_or_slot.hBounds
        simp only [IScalarTy.numBits] at heB
        cases hk : e.loc_kind <;> rw [hk] at hraw <;> simp at hraw
        -- `o = e.off`, and `SP + o = SP + off`: the same small offset
        have ho : o = e.reg_or_slot.val.toNat := by omega
        rw [signExtend_nonneg h0] at he
        have he2 := congrArg BitVec.toNat (add_left_cancel he)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at he2
        apply hnr
        refine ⟨_, List.getElem?_eq_getElem hl, e, hemem, hk, ?_⟩
        apply IScalar.eq_of_val_eq
        rw [IScalar.val_mod_pow_greater_numBits _ _ (by decide),
          BeamcProofs.CertCheck.SegprodGcStub.cast_i64_val']
        omega
      · cases hraw
  · -- the caller frames: apart from this frame
    rcases hcallers _ hm _ rfl with h | h <;> omega
  · -- `excReason` / `excTrace`
    rw [List.mem_map] at hm
    obtain ⟨f, hfm, hf⟩ := hm
    simp only [Loc.slot.injEq] at hf
    obtain ⟨-, -, hsf, -⟩ := hsep
    obtain ⟨-, -, hout⟩ := hsf f (ctxReal_of_notX (fun i e => by subst e; simp at hfm))
    rw [hf] at hout
    omega
  · -- the live x registers
    rw [List.mem_map] at hm
    obtain ⟨i, hi, hf⟩ := hm
    simp only [Loc.slot.injEq] at hf
    rw [List.mem_filter, List.mem_range] at hi
    obtain ⟨-, -, hsf, -⟩ := hsep
    obtain ⟨-, -, hout⟩ := hsf (.xReg i) (by show i < abi.xRegs; omega)
    rw [hf] at hout
    omega

end keptMach

/-! ## The callee-saved registers across the stub -/

section csrs
open BeamcProofs.CertCheck.GcRootsCover (IsRegRoot root_step_cover)
open BeamcProofs.CertCheck.SegprodGcInline (Framed cwf_true aidx_ok)

/-- **What `with_csrs` adds to `kept`** (`apply_gc`'s `saved`): callee-saved registers only. -/
theorem with_csrs_mem {kept : Slice opt_verify.seg.Loc} {sv : alloc.vec.Vec opt_verify.seg.Loc}
    (h : certcheck_mach.with_csrs kept = ok sv) :
    ∀ l ∈ sv.val, l ∈ kept.val ∨
      ∃ r : Std.U32, l = .Reg r ∧ r.val ∈ BeamcProofs.Sim.MachEv.Arch.x86.csrs := by
  unfold certcheck_mach.with_csrs at h
  obtain ⟨out, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  have hout : out.val = kept.val := by
    obtain ⟨w, read, shape⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
      (alloc.slice.Slice.to_vec_spec opt_verify.seg.Loc.Insts.CoreCloneClone kept
        (fun x _ => BeamcProofs.CertCheck.SegprodGcStub.loc_clone x))
    cases Result.ok_injective (read.symm.trans ho)
    exact (congrArg Slice.val shape).symm
  unfold certcheck_mach.with_csrs_loop at h
  refine loop_ind _ (fun z => 3 - z.2.val)
    (fun z => ∀ l ∈ z.1.val, l ∈ kept.val ∨
      ∃ r : Std.U32, l = .Reg r ∧ r.val ∈ BeamcProofs.Sim.MachEv.Arch.x86.csrs)
    (fun y => ∀ l ∈ y.val, l ∈ kept.val ∨
      ∃ r : Std.U32, l = .Reg r ∧ r.val ∈ BeamcProofs.Sim.MachEv.Arch.x86.csrs) ?_ _ _
    (fun l hl => .inl (hout ▸ hl)) h
  rintro ⟨o, i⟩ hI
  dsimp only at hI ⊢
  unfold certcheck_mach.with_csrs_loop.body
  simp only [lift, bind_ok]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this; exact hI
  · intro z' hz
    split at hz
    · obtain ⟨c, hc, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨o1, ho1, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨i4, hi4, hz⟩ := (bind_eq_ok _ _ _).mp hz
      have := Result.ok_injective hz
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e4 := add1_ok _ _ hi4
      obtain ⟨hil, rfl⟩ := BeamcProofs.CertCheck.SegprodGcInline.aidx_ok _ _ _ hc
      have hi3 : i.val < 3 := by simpa using hil
      refine ⟨fun l hl => ?_, by simp only; omega⟩
      dsimp only at hl
      rw [BeamcProofs.Ssa.push_ok _ _ _ ho1] at hl
      rcases List.mem_append.mp hl with hl | hl
      · exact hI l hl
      · refine .inr ⟨_, List.mem_singleton.mp hl, ?_⟩
        rw [cast_u8_u32]
        have key : ∀ c ∈ mach.X86_CSR.val, c.val ∈ BeamcProofs.Sim.MachEv.Arch.x86.csrs := by
          intro c hc
          rw [x86_csr_val] at hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;> simp [BeamcProofs.Sim.MachEv.Arch.x86]
        exact key _ (List.getElem_mem hil)
    · simp at hz

/-- `GcRootsCover.root_step_cover` for `stub_row_roots`' loop body: a stack slot at a save slot's
offset is skipped, a register root never is. -/
theorem stub_root_step_cover {sp : Std.I64} {slots : alloc.vec.Vec Std.I32}
    {x : beamc_core.abi.StackMapRoot} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {rts rts2 : alloc.vec.Vec opt_verify.seg.Loc}
    (h : (match x.loc_kind with
      | beamc_core.abi.GcLocKind.PhysReg =>
        do
        let idx ← lift (IScalar.cast .I64 x.reg_or_slot)
        let v ←
          if idx >= 0#i64
          then
            do
            let i2 ← lift (IScalar.hcast .Usize idx)
            let s ← lift (Array.to_slice mach.X86_CSR)
            let i3 := Slice.len s
            if i2 < i3
            then
              let i4 ← lift (IScalar.hcast .Usize idx)
              let i5 ← Array.index_usize mach.X86_CSR i4
              let i6 ← lift (UScalar.cast .U32 i5)
              alloc.vec.Vec.push rts (opt_verify.seg.Loc.Reg i6)
            else
              alloc.vec.Vec.push rts (opt_verify.seg.Loc.Reg
                opt_verify.seg.NONE)
          else
            alloc.vec.Vec.push rts (opt_verify.seg.Loc.Reg
              opt_verify.seg.NONE)
        ok (ar, v)
      | beamc_core.abi.GcLocKind.StackSlot =>
        do
        let i2 ← lift (IScalar.cast .I64 x.reg_or_slot)
        if i2 < 0#i64
        then
          let roots2 ←
            alloc.vec.Vec.push rts (opt_verify.seg.Loc.Reg
              opt_verify.seg.NONE)
          ok (ar, roots2)
        else
          let i3 ← lift (IScalar.cast .I64 x.reg_or_slot)
          let b ← mach_verify.segprod.has_off slots i3
          if b
          then ok (ar, rts)
          else
            let i4 ← lift (IScalar.cast .I64 x.reg_or_slot)
            let i5 ← sp + i4
            let (a, ar2) ← mach_verify.segprod.sp_node ar i5
            let roots2 ←
              alloc.vec.Vec.push rts (opt_verify.seg.Loc.Mem a 8#u8)
            ok (ar2, roots2)
      | beamc_core.abi.GcLocKind.SavedCsrMask => ok (ar, rts)) = ok (ar2, rts2)) :
    (∀ l ∈ rts.val, l ∈ rts2.val) ∧
      ∀ r : Std.U32, IsRegRoot x r.val → opt_verify.seg.Loc.Reg r ∈ rts2.val := by
  cases hk : x.loc_kind with
  | PhysReg =>
    refine root_step_cover (sp := sp) (ar := ar) (ar2 := ar2) ?_
    rw [hk] at h ⊢
    exact h
  | StackSlot =>
    refine ⟨?_, fun r hr => by rw [IsRegRoot, hk] at hr; cases hr.1⟩
    rw [hk] at h
    simp only [lift, bind_ok] at h
    split at h
    · obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      intro l hl
      rw [BeamcProofs.Ssa.push_ok _ _ _ hr2]; exact List.mem_append_left _ hl
    · obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact fun l hl => hl
      · obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨a, ar3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        intro l hl
        rw [BeamcProofs.Ssa.push_ok _ _ _ hr2]; exact List.mem_append_left _ hl
  | SavedCsrMask =>
    rw [hk] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨fun l hl => hl, fun r hr => by rw [IsRegRoot, hk] at hr; cases hr.1⟩

/-- **GC-ROOTS-COVER at a cold stub** (`gc_roots_cover`'s counterpart): `stub_row_roots` lists every
register root of the row. -/
theorem stub_row_roots_cover {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {safepoint : Std.U32} {sp : Std.I64}
    {slots : alloc.vec.Vec Std.I32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.stub_row_roots mf ar safepoint sp slots = ok (roots, ar'))
    (hn : safepoint ≠ opt_verify.seg.NONE) (hl : safepoint.val < mf.safepoints.val.length)
    (hf : Framed mf safepoint sp) :
    ∀ x ∈ (mf.safepoints.val[safepoint.val]).roots.val, ∀ r : Std.U32, IsRegRoot x r.val →
      opt_verify.seg.Loc.Reg r ∈ roots.val := by
  unfold mach_verify.segprod.stub_row_roots at h
  rw [cwf_true hf] at h
  simp only [bind_ok] at h
  rw [if_pos trivial, if_neg hn] at h
  simp only [lift, bind_ok] at h
  rw [if_neg (by simp only [GE.ge, UScalar.le_equiv, BeamcProofs.CertCheck.SegprodGcInline.cast_usize_u32, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)] at h
  obtain ⟨ms, hms, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hi, hms'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hms
  have ems : ms = mf.safepoints.val[safepoint.val] := by
    rw [hms']; congr 1; exact BeamcProofs.CertCheck.SegprodGcInline.cast_usize_u32 _
  rw [← ems]
  generalize ms.roots = rs at h ⊢
  unfold mach_verify.segprod.stub_row_roots_loop at h
  have key := loop_ind _ (fun x => rs.val.length - x.2.2.val)
    (fun x => ∀ j (hj : j < rs.val.length), j < x.2.2.val → ∀ r : Std.U32, IsRegRoot rs.val[j] r.val →
      opt_verify.seg.Loc.Reg r ∈ x.2.1.val)
    (fun y => ∀ j (hj : j < rs.val.length), ∀ r : Std.U32, IsRegRoot rs.val[j] r.val →
      opt_verify.seg.Loc.Reg r ∈ y.1.val)
    ?_ _ _ (fun j _ hj => by simp at hj) h
  · intro x hx r hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact key j hj r hr
  rintro ⟨ar1, rts, i⟩ inv
  dsimp only at inv ⊢
  unfold mach_verify.segprod.stub_row_roots_loop.body
  simp only [alloc.vec.Vec.len]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · rename_i hge
      have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      have hge' : ¬ i.val < rs.val.length := by simpa using hge
      exact fun j hj r hr => inv j hj (by omega) r hr
  · intro x' hx
    split at hx
    · obtain ⟨r0, hrr, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hil, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hrr
      obtain ⟨⟨ar2, rts2⟩, h2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have := Result.ok_injective hx
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e2 := add1_ok _ _ hi2
      obtain ⟨sub, new⟩ := stub_root_step_cover h2
      refine ⟨fun j hj hlt r hr => ?_, by simp only; omega⟩
      dsimp only at hlt ⊢
      by_cases hji : j = i.val
      · subst hji; exact new r hr
      · exact sub _ (inv j hj (by omega) r hr)
    · simp at hx

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.CertBridge (rootAbs rootRaw) in
/-- A row entry that is the register root `r` of the program's StackMap row is `IsRegRoot`. -/
theorem isRegRoot_of_abs {x : beamc_core.abi.StackMapRoot} {r : Nat}
    (h : rootAbs Arch.x86.csrs x = some (FLoc.reg r)) : IsRegRoot x r := by
  by_cases h0 : 0 ≤ x.reg_or_slot.val
  · cases hk : x.loc_kind <;> simp only [rootAbs, rootRaw, if_pos h0, hk] at h
    · refine ⟨hk, h0, ?_⟩
      obtain ⟨n, hn, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      exact hn
    · cases h
    · cases h
  · simp only [rootAbs, rootRaw, if_neg h0] at h
    cases h

open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.CertCheck.CsrSiteMach (RegHome homeCsr_reg homeCsr_slot)

/-- **The stub's saves and restores leave the CSR homes alone**: a state `m` of the stub that
differs from `s.m` in memory only at the save slots has the words of `s` at the homes. The save
slots lie below the CSR save area (`stub_slots_ok_below`). -/
theorem homeCsr_stub {W : Type} {P : Prog} {s : State W} {m : MState} {r : Nat}
    {saves : List (Std.U32 × Std.I32)}
    (hsp : m.regs Arch.x86.spReg = s.m.regs Arch.x86.spReg) (hreg : m.regs r = s.m.regs r)
    (hmem : ∀ ad, (∀ x ∈ saves, Apart8 ad (s.m.regs Arch.x86.spReg + x.2.bv.signExtend 64)) →
      m.mem.read64 ad = s.m.mem.read64 ad)
    (hnn : ∀ x ∈ saves, 0 ≤ x.2.val) (hfr : P.frameSize s.func < 2 ^ 32)
    (hfit : 8 * (P.saved Arch.x86 s.func).length ≤ P.frameSize s.func)
    (hbelow : ∀ x ∈ saves, x.2.val + 8 ≤
      (P.frameSize s.func : Int) - 8 * (P.saved Arch.x86 s.func).length) :
    homeCsr Arch.x86 P { s with m := m } r = homeCsr Arch.x86 P s r := by
  by_cases h : RegHome Arch.x86 P s r
  · have h' : RegHome Arch.x86 P { s with m := m } r := fun he => by
      show saveSlot Arch.x86 P s.func (m.regs Arch.x86.spReg) r = none
      rw [hsp]; exact h he
    rw [homeCsr_reg h, homeCsr_reg h']; exact hreg
  · unfold RegHome at h
    rw [Classical.not_imp] at h
    obtain ⟨he, hs⟩ := h
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hs
    have ha' : saveSlot Arch.x86 P s.func (m.regs Arch.x86.spReg) r = some a := by rw [hsp]; exact ha
    rw [homeCsr_slot he ha, homeCsr_slot (s := { s with m := m }) he ha']
    refine hmem a fun x hx => ?_
    unfold saveSlot at ha
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp ha
    have hlt := BeamcProofs.RouteB.E2.CsrSlots.idxOf?_lt hk
    have h0 := hnn x hx
    have hb := hbelow x hx
    have ho : Arch.x86.csrSaveSlotOffset (P.frameSize s.func) (P.saved Arch.x86 s.func).length k =
        P.frameSize s.func - 8 * ((P.saved Arch.x86 s.func).length - k) := rfl
    rw [signExtend_nonneg h0, ho]
    exact apart8_ofNat _ (by omega) (by omega) (by omega)

end csrs

section gcStub
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.CertCheck.CsrSiteMach (HomesAt CsrHomesHeld RegHome reg_root homeCsr_reg regHome_of_not_csr
  csrSite_homeCsr)
open BeamcProofs.CertCheck.WalkGcStep (SavedKeep)
open BeamcProofs.CertCheck.ApplyGc (HomeNone)
open BeamcProofs.Sim.MachEv BeamcProofs.CertCheck.SegprodGcSite BeamcProofs.CertCheck.SegprodGcInline
open BeamcProofs.CertCheck.Coh BeamcProofs.CertCheck.GcMachProd BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.Region (Zones)
open BeamcProofs.SsaSym.W
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.CertCheck.SegprodSound (WFC)
variable {W : Type}

/-- **T6b-2, `e2_gcStubProd`: the cold stub's `Gc` step is a `GcSite`** from the machine state at the
stub's label (`m0`) to the one at its `Jmp back` (`mF`), around the runtime call `s → s'` that
satisfies a collecting row. The scan and the machine run in lock step (`PreRun`, the call `a → b`,
`PostRun`, as `stub_at_spec` gives the scan); the stub's registers are its saves (`stub_at_spec`), split
into register roots and `kept` (`RegSplit`), its roots the register roots and the row's other roots
(`more`, `StubRoots`).

Named premises (each a fact of the row or the producer, discharged by the caller):
the stub's call is the `CallRt` at `s` (its row the stub's safepoint, `MfIn`), so a save whose slot is a stack-slot root of the row has its slot in `machRoots` (`rowSlot_mach`; `hnn` from `scan_saves_nonneg`);
`keptOk` a `kept` register's slot is an aligned stack word no root names;
`hmore` / `noNone` the row's other roots are `RootOf` the row (`gc_roots_row`), and the `Gc` step has no `Reg NONE` root
(`check_segment`, `roots_ok_noNone`), so a register one is in `machRoots` (`rootOf_reg_mach`); such a register is a CSR
(`rootOf_reg_csr`), no argument register (`argsNotCsr`, the x86 register table) and no restore
writes it (`hnc`: the stub saves no CSR, `scan_saves_noncsr`, and every restore is a save); `slotApart` a slot root's address is in `machRoots` and apart from every
save slot (`StubRoots` leaves the save slots out, `stub_slots_ok` wants the rest apart:
GCSITE-STUB-SLOTAT), so it reads the same at the label as before the call and at the
`Jmp back` as after it;
`savedIn` the collection's `saved` is `kept` and the callee-saved registers (`with_csrs_mem`);
`ownRoots` the row's register roots are roots of the step (`stub_row_roots_cover`); `hm` / `held` the
checker's CSR homes are the machine's at the stub's label (`CsrSiteMach.HomesAt`, on `{s with m := m0}`)
and a register that is its CSR's home holds the entry word (CSR-HOMES-HELD). The stub neither saves
nor restores a callee-saved register, so `GcSite.keptReg` there is the call's (as
`CsrSiteMach.savedKeep_of_kept`). The entry words after the step are the words at the homes at the
`Jmp back` (`homeCsr` of `{s' with m := mF}`), and the last conjunct says they are the ones the call
left, as those at the label are the ones it found: the save slots are below the CSR save area
(`hbelow`, `stub_slots_ok_below`), which was GCSITE-COLLECT-HOMEKEEP;
`heapZone` / `zStack` / `zCtx` as `gcSite_collect_at`. -/
theorem e2_gcStubProd {abi : Abi} {P : Prog} {runtime : BeamcProofs.Spec.Runtime W}
    {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop}
    {row : AbiRow} {s s' : State W} {tr : BeamcProofs.Spec.Trace}
    (sat : RowSat Arch.x86 abi P runtime signals row s tr s')
    (hcol : row.collects = true) (hres : row.resumes = .next) (hws : row.writtenSlots s.m = [])
    (xg : row.TouchesBuf abi s.m → XExtraSep abi P s)
    {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hspR : Arch.x86.spReg = p.ri.sp.val)
    {frame : Std.I64} (hargs : ArgsApart p) (hla : LabelsAgree p mf.ops.val)
    (hnone : NoLabelNone mf.ops.val)
    {sc0 a b scF : mach_verify.segprod.StubScan} {m0 mF : BeamcProofs.Sim.MState}
    (h0s : sc0.saves.val = []) (h0l : sc0.loads.val = []) (h0m : sc0.moved = false)
    (h0c : sc0.called = false) (hpc0 : m0.pc = sc0.i.val)
    (hpre : PreRun p mf frame sc0 m0 a s.m)
    (hab : ScanStep p mf frame a b) (hbc : b.called = true)
    (hpost : PostRun p mf frame b s'.m scF mF) (hpcB : s'.m.pc = b.i.val)
    (hfin : SavesApart scF.saves) (hls : ∀ y ∈ scF.loads.val, y ∈ scF.saves.val)
    (hsl : ∀ x ∈ scF.saves.val, x ∈ scF.loads.val)
    {stub : mach_verify.segprod.Stub}
    (hreg : stub.regs.val = scF.saves.val.map Prod.fst) (hslots : stub.slots.val = scF.saves.val.map Prod.snd)
    {rr keptV more : alloc.vec.Vec opt_verify.seg.Loc} (hsplit : RegSplit mf stub rr keptV)
    {roots saved : Slice opt_verify.seg.Loc}
    (savedIn : ∀ r : Std.U32, certcheck_mach.loc_in saved (.Reg r) = ok true →
      opt_verify.seg.Loc.Reg r ∈ keptV.val ∨ r.val ∈ Arch.x86.csrs)
    (ownRoots : ∀ r : Std.U32, FLoc.reg r.val ∈ (P.stackRoots s.func (s.m.pc + 1)).getD [] →
      opt_verify.seg.Loc.Reg r ∈ roots.val)
    (hroots : ∀ l ∈ roots.val, l ∈ rr.val ∨ l ∈ more.val)
    (hin : MfIn Arch.x86.csrs P s.func mf) {sym : beamc_core.mach.RtSym}
    (hop : mf.ops.val[s.m.pc]? = some (.CallRt sym stub.sp))
    (hn : stub.sp ≠ opt_verify.seg.NONE) (hl : stub.sp.val < mf.safepoints.val.length)
    (hnn : ∀ x ∈ scF.saves.val, 0 ≤ x.2.val)
    (hkeptNR : KeptNotRow mf stub keptV)
    (hslotF : ∀ x ∈ scF.saves.val, 0 ≤ x.2.val ∧ x.2.val + 8 ≤ frame.val ∧ x.2.val % 8 = 0)
    (hframeIn : ((s.m.regs Arch.x86.spReg).toNat : Int) + frame.val ≤ s.stackTop.toNat)
    (hsp8 : (s.m.regs Arch.x86.spReg).toNat % 8 = 0)
    (hcallers : ∀ l ∈ callerRoots Arch.x86 P s, ∀ a, l = Loc.slot a →
      (a.toNat : Int) + 8 ≤ (s.m.regs Arch.x86.spReg).toNat ∨
        ((s.m.regs Arch.x86.spReg).toNat : Int) + frame.val ≤ a.toNat)
    (hsep : Separated Arch.x86 abi s)
    (hlo : s.stackLo.toNat ≤ (s.m.regs Arch.x86.spReg).toNat)
    {spo : Std.I64} {arx : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hmore : ∀ l ∈ more.val,
      BeamcProofs.CertCheck.SegprodGcStub.StubRootOf spo (mf.safepoints.val[stub.sp.val]).roots.val
        stub.slots.val arx l)
    (hok : ∀ e ∈ (mf.safepoints.val[stub.sp.val]).roots.val, e.loc_kind = .StackSlot →
      ∀ y ∈ stub.slots.val, BeamcProofs.CertCheck.SegprodGcStub.SlotOkWith
        (IScalar.cast .I64 e.reg_or_slot) (IScalar.cast .I64 y))
    (noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val)
    (argsNotCsr : ∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true →
      d.val ≠ 3 ∧ d.val ≠ 5 ∧ d.val ≠ 12)
    (hnc : ∀ x ∈ scF.saves.val, x.1.val ≠ 3 ∧ x.1.val ≠ 5 ∧ x.1.val ≠ 12)
    {Zn Zn' : Zones} {ar1 : Arena} {st1 st' : Coh.MState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {PE PE' : WEnv → Prop} {en : Bool}
    (wf : WFC ar1) (pre : arx.nodes.val <+: ar1.nodes.val) (no : arx.overflow = false)
    (pin : ∀ E ρ φ, Coh Zn (Reads.ofState m0) ar1 st1 E ρ φ → PE E →
      s.m.regs Arch.x86.spReg = E.spEntry + spo.bv)
    (heapZone : ∀ E ρ φ, Coh Zn (Reads.ofState m0) ar1 st1 E ρ φ → PE E → E.valNode = vn →
      BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → E.view.Le (heapView Arch.x86 P s) →
      ∀ g : BitVec 64 → BitVec 64, (∀ w, w &&& 3#64 = 3#64 → g w = w) →
      (∀ l ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites,
        (s.read l &&& 3#64 = 3#64 ∨ ∃ v, BeamcProofs.Sim.FullRepr (heapView Arch.x86 P s) (s.read l) v) →
          s'.read l = g (s.read l)) →
      HeapZone Zn' ar1 st1 st' E ρ g)
    (hm : HomesAt Arch.x86 P { s with m := m0 } en Zn ar1 st1 PE)
    (held : CsrHomesHeld Arch.x86 ar1 st1 en)
    (hbelow : ∀ y ∈ stub.slots.val, (IScalar.cast .I64 y).val + 8 ≤ (mf.frame_size.val : Int) -
      8 * (BeamcProofs.Sim.MachEv.savedCsrs [3, 5, 12] mf.saved_csr_mask.val).length)
    (hfit : 8 * (BeamcProofs.Sim.MachEv.savedCsrs [3, 5, 12] mf.saved_csr_mask.val).length ≤
      mf.frame_size.val)
    (framePost : ∀ E ρ φ, Coh Zn (Reads.ofState m0) ar1 st1 E ρ φ → PE E → E.valNode = vn →
      PE' { E with view := heapView Arch.x86 P s', epoch := st'.epoch.val,
                   csr := fun k => some (homeCsr Arch.x86 P { s' with m := mF } k),
                   live := GcLive (Reads.ofState m0) roots ar1 E ρ })
    (zStack : Zn'.stack = Zn.stack) (zCtx : Zn'.ctx = Zn.ctx) :
    GcSite Zn Zn' (Reads.ofState m0) (Reads.ofState mF) (heapView Arch.x86 P s) (heapView Arch.x86 P s')
      vn roots saved ar1 st1 st' (homeCsr Arch.x86 P { s' with m := mF }) en PE PE' ∧
    ∀ r ∈ Arch.x86.csrs,
      homeCsr Arch.x86 P { s with m := m0 } r = homeCsr Arch.x86 P s r ∧
      homeCsr Arch.x86 P { s' with m := mF } r = homeCsr Arch.x86 P s' r := by
  obtain ⟨hspC, hregs, hkept, hun, hmem⟩ := stub_call_regs sat hres hws xg hspR hargs hla hnone h0s h0l h0m h0c
    hpc0 hpre hab hbc hpost hpcB hfin hls hsl
  -- SP and the callee-saved registers: the stub neither saves nor restores them
  have hsp0 : m0.regs Arch.x86.spReg = s.m.regs Arch.x86.spReg := by rw [hspR]; exact hspC.symm
  have hFs : scF.saves = a.saves := (hpost.saves_eq hbc).trans (scan_saves_called hab hbc)
  obtain ⟨-, -, hareg⟩ := hpre.facts h0c (by rw [h0s]; simp)
  have hspF : mF.regs Arch.x86.spReg = s'.m.regs Arch.x86.spReg := by
    refine hun _ fun x hx => ?_
    have := hls x hx
    rw [hFs] at this
    rw [hspR]; exact (hareg x this).1
  have csrs3 : ∀ r : Nat, r ∈ Arch.x86.csrs → r = 3 ∨ r = 5 ∨ r = 12 := by
    intro r hr; simpa [Arch.x86] using hr
  have csr0 : ∀ r ∈ Arch.x86.csrs, m0.regs r = s.m.regs r := by
    intro r hr
    have h3 := csrs3 r hr
    refine (pre_run_reg (fun d hd e => ?_) hpre hpc0).symm
    have := argsNotCsr d hd; omega
  have csrF : ∀ r ∈ Arch.x86.csrs, mF.regs r = s'.m.regs r := by
    intro r hr
    have h3 := csrs3 r hr
    refine hun _ fun x hx e => ?_
    have := hnc x (hls x hx); omega
  obtain ⟨hfn, hent, hspS⟩ : s'.func = s.func ∧ s'.entered = s.entered ∧
      s'.m.regs Arch.x86.spReg = s.m.regs Arch.x86.spReg := by
    have h := sat
    unfold RowSat at h
    simp only [hres] at h
    exact ⟨h.1.2.1, h.1.2.2.2.1, h.1.2.2.2.2⟩
  -- GCSITE-STUB-KEPT: a `kept` register's slot is an aligned stack word no root names.
  have keptOk : ∀ x ∈ scF.saves.val, opt_verify.seg.Loc.Reg x.1 ∈ keptV.val →
      InStack Arch.x86 s (m0.regs p.ri.sp.val + x.2.bv.signExtend 64).toNat ∧
      (m0.regs p.ri.sp.val + x.2.bv.signExtend 64).toNat % 8 = 0 ∧
      Loc.slot (m0.regs p.ri.sp.val + x.2.bv.signExtend 64) ∉
        machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites := by
    intro x hx hk
    rw [← hspC, ← hspR]
    obtain ⟨h0, h8, hal⟩ := hslotF x hx
    obtain ⟨hs1, hs2, hs3, hs4⟩ := slot_in_frame (sp := s.m.regs Arch.x86.spReg) (top := s.stackTop.toNat)
      h0 h8 hal hframeIn s.stackTop.isLt hsp8
    refine ⟨⟨hs1, hs2⟩, hs3, slot_not_machRoot hin hop hn hl hcallers hsep hlo h0 ⟨hs1, hs2⟩
      (by omega) ?_⟩
    -- not a stack-slot root of the row: `kept`'s register is a save whose slot the row lacks
    obtain ⟨i, hi, he, hnr⟩ := hkeptNR _ hk
    have hi' : i < scF.saves.val.length := by
      have := hi; rw [hreg, List.length_map] at this; exact this
    have hs : i < stub.slots.val.length := by rw [hslots, List.length_map]; exact hi'
    have hri : stub.regs.val[i] = scF.saves.val[i].1 := by simp [hreg]
    have hsi : stub.slots.val[i] = scF.saves.val[i].2 := by simp [hslots]
    have hx1 : x.1 = scF.saves.val[i].1 := by
      rw [← hri]; injection he
    have hxe : x = scF.saves.val[i] := saves_reg_uniq hfin hx (List.getElem_mem hi') hx1
    have := hnr hs
    rw [hsi, ← hxe] at this
    exact this
  -- GCSITE-STUB-SLOTAT: a slot root is a machine root and apart from every save slot.
  have slotApart : ∀ E ρ φ, Coh Zn (Reads.ofState m0) ar1 st1 E ρ φ → PE E →
      ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
        Loc.slot (BeamcProofs.CertCheck.EvalStable.evalC (wArena ar1) E ρ (Reads.ofState m0) ad.val) ∈
          machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites ∧
        ∀ x ∈ scF.saves.val, Apart8
          (BeamcProofs.CertCheck.EvalStable.evalC (wArena ar1) E ρ (Reads.ofState m0) ad.val)
          (m0.regs p.ri.sp.val + x.2.bv.signExtend 64) := by
    intro E ρ φ coh hP ad w hm
    rcases hroots _ hm with h | h
    · obtain ⟨i, hi, hs, e, -⟩ := hsplit.2.1 _ h
      cases e
    obtain ⟨hR, hA⟩ := hmore _ h
    obtain ⟨x, hx, hk, h0, hns, off, ar0, ar0', ho, hsn, g⟩ := hA ad w rfl
    refine ⟨rootOf_slot_evalC (abi := abi) (liveX := row.liveX s.m) (written := row.ctxWrites)
      hin hop hn hl hR wf pre no coh.small coh.pv (Reads.ofState m0) (pin E ρ φ coh hP), fun y hy => ?_⟩
    rw [spnode_evalC h0 ho hsn g wf pre no coh.small coh.pv (Reads.ofState m0), ← pin E ρ φ coh hP, hspR, hspC]
    have hy2 : y.2 ∈ stub.slots.val := by rw [hslots]; exact List.mem_map_of_mem hy
    exact rowslot_apart_save _ h0 (hnn y hy) (hns _ hy2) (hok x hx hk _ hy2)
  refine ⟨gcSite_collect_at sat hcol hres hws xg ?_
    (fun E ρ φ coh hP ad w hm => ⟨_, (slotApart E ρ φ coh hP ad w hm).1,
      (hmem _ (slotApart E ρ φ coh hP ad w hm).2).1, (hmem _ (slotApart E ρ φ coh hP ad w hm).2).2⟩)
    heapZone ?_ ?_ framePost zStack zCtx, ?_⟩
  · intro r hr
    rcases hroots _ (loc_in_reg hr) with h | h
    · exact root_regs_of_saves
        (P := fun r : Std.U32 => ∃ l ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites,
          m0.regs r.val = s.read l ∧ mF.regs r.val = s'.read l)
        hreg hslots hsplit (fun x hx hrow => ⟨_, by
          rw [← hspC, ← hspR]
          exact rowSlot_mach hin hop hn hl (hnn x hx) hrow, (hregs x hx).1, (hregs x hx).2⟩) r h
    · have hne : r ≠ opt_verify.seg.NONE := by intro e; subst e; exact noNone (loc_in_reg hr)
      have hcsr := rootOf_reg_csr (hmore _ h).1 hne
      have harg : ∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true → d.val ≠ r.val := by
        intro d hd e; have := argsNotCsr d hd; omega
      have hnl : ∀ x ∈ scF.loads.val, x.1.val ≠ r.val := by
        intro x hx e; have := hnc x (hls x hx); omega
      refine ⟨_, rootOf_reg_mach hin hop hn hl (hmore _ h).1 hne, ?_, hun _ hnl⟩
      show m0.regs r.val = s.m.regs r.val
      exact (pre_run_reg harg hpre hpc0).symm
  · -- keptReg: a `kept` register comes back from its save slot; a callee-saved one is the call's
    intro e he hs hnr hst
    show mF.regs e.1.val = m0.regs e.1.val
    rcases savedIn _ hs with hk | hcsr
    · exact kept_regs_of_saves (P := fun r : Std.U32 => mF.regs r.val = m0.regs r.val)
        (Q := fun x => InStack Arch.x86 s (m0.regs p.ri.sp.val + x.2.bv.signExtend 64).toNat ∧
          (m0.regs p.ri.sp.val + x.2.bv.signExtend 64).toNat % 8 = 0 ∧
          Loc.slot (m0.regs p.ri.sp.val + x.2.bv.signExtend 64) ∉
            machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites)
        hreg hsplit (fun x hx hq => hkept x hx hq.1 hq.2.1 hq.2.2)
        (fun i hi hk' => keptOk _ (List.getElem_mem hi) hk') e.1 hk
    · obtain ⟨-, -, -, -, -, hcl⟩ := rowSat_frame sat hres hws xg
      simp only [hcol, ↓reduceIte] at hcl
      rw [csrF _ hcsr, csr0 _ hcsr]
      refine hcl.2.2 _ hcsr fun hroot => ?_
      rcases reg_root hroot with h | h
      · exact BeamcProofs.CertCheck.GcRootsCover.loc_in_false hnr (ownRoots _ h)
      · have h' : RegHome Arch.x86 P { s with m := m0 } e.1.val := fun hE => by
          show saveSlot Arch.x86 P s.func (m0.regs Arch.x86.spReg) e.1.val = none
          rw [hsp0]; exact h hE
        obtain ⟨k, hk⟩ := held e he hcsr ((hm.reg _ hcsr).mpr h')
        obtain ⟨w, hw, -, -, -, hc'⟩ := hst _ .refl
        rw [hk] at hw; cases hw; simp [BeamcProofs.CertCheck.Collect.isCsr] at hc'
  · -- csr: the homes are `{s with m := m0}`'s, and so `{s' with m := mF}`'s
    have hS := csrSite_homeCsr (s := { s with m := m0 }) (s' := { s' with m := mF })
      (saved := alloc.vec.Vec.deref (alloc.vec.Vec.new opt_verify.seg.Loc)) (st' := st') hm hfn (hspF.trans (hspS.trans hsp0.symm))
      (fun h => hent.trans h) (fun h => .inl (hent.symm.trans h))
      (fun r hr => absurd (loc_in_reg hr) (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.new]))
    refine ⟨fun e he k hk hid hnone hs => ?_, hS.home⟩
    have hv : e.1.val = k.val := by rw [hid]; simp
    have hr : RegHome Arch.x86 P { s' with m := mF } e.1.val := by
      by_cases hcsr : e.1.val ∈ Arch.x86.csrs
      swap
      · exact regHome_of_not_csr hcsr
      intro hE
      have h := (hm.reg e.1 hcsr).mp hnone (hent.symm.trans hE)
      show saveSlot Arch.x86 P s'.func (mF.regs Arch.x86.spReg) e.1.val = none
      rw [hfn, hspF, hspS, ← hsp0]; exact h
    rw [← hv, homeCsr_reg hr]
    rfl
  · -- the words at the homes are the call's
    intro r hr
    have hsv : P.saved Arch.x86 s.func =
        BeamcProofs.Sim.MachEv.savedCsrs [3, 5, 12] mf.saved_csr_mask.val := by
      unfold Prog.saved; rw [hin.mask]; rfl
    have hfr : mf.frame_size.val < 2 ^ 32 := mf.frame_size.hBounds
    have hb : ∀ x ∈ scF.saves.val, x.2.val + 8 ≤ (P.frameSize s.func : Int) -
        8 * (P.saved Arch.x86 s.func).length := by
      intro x hx
      have := hbelow x.2 (by rw [hslots]; exact List.mem_map_of_mem hx)
      rw [cast_i64_val'] at this
      rw [hsv, hin.frame]; exact this
    refine ⟨homeCsr_stub (saves := scF.saves.val) hsp0 (csr0 r hr) (fun ad h => ?_) hnn
        (by rw [hin.frame]; exact hfr) (by rw [hsv, hin.frame]; exact hfit) hb,
      homeCsr_stub (saves := scF.saves.val) hspF (csrF r hr) (fun ad h => ?_) hnn
        (by rw [hfn, hin.frame]; exact hfr) (by rw [hfn, hsv, hin.frame]; exact hfit)
        (by rw [hfn]; exact hb)⟩
    · exact (hmem ad (by rw [← hspC, ← hspR]; exact h)).1
    · exact (hmem ad (by rw [← hspC, ← hspR, ← hspS]; exact h)).2

end gcStub

/-! ## Composition glue: the producer's facts for `e2_gcStubProd` -/

/-- **The producer's CSR save area bound**, as `stub_slots_ok_below` computes it, is
`frame - 8 · |saved CSRs|`. -/
theorem csr_lo_val {mf : BeamcCore.Mach.mach.PhysMachFunction} {v : alloc.vec.Vec Std.U32}
    {i3 csr_lo : Std.I64}
    (h3 : 8#i64 * UScalar.hcast .I64 (alloc.vec.Vec.len v) = ok i3)
    (hc : UScalar.hcast .I64 mf.frame_size - i3 = ok csr_lo)
    (hsmall : v.val.length < 2 ^ 32) :
    csr_lo.val = (mf.frame_size.val : Int) - 8 * v.val.length := by
  have h3' : IScalar.mul 8#i64 (UScalar.hcast .I64 (alloc.vec.Vec.len v)) = ok i3 := h3
  have m := IScalar.mul_equiv 8#i64 (UScalar.hcast .I64 (alloc.vec.Vec.len v))
  rw [h3'] at m
  have s := IScalar.sub_equiv (UScalar.hcast .I64 mf.frame_size) i3
  rw [hc] at s
  have e8 : (8#i64 : Std.I64).val = 8 := by decide
  have hl : (UScalar.hcast .I64 (alloc.vec.Vec.len v)).val = v.val.length := by
    rw [UScalar.hcast_val_eq]
    have : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
    rw [this]
    apply Int.bmod_eq_of_le <;> simp [IScalarTy.numBits] <;> omega
  have hf : (UScalar.hcast .I64 mf.frame_size).val = mf.frame_size.val := by
    rw [UScalar.hcast_val_eq]
    have hB := mf.frame_size.hBounds
    simp only [UScalarTy.numBits] at hB
    apply Int.bmod_eq_of_le <;> simp [IScalarTy.numBits] <;> omega
  obtain ⟨-, -, hm, -⟩ := m
  obtain ⟨-, hs, -⟩ := s
  rw [hs, hm, e8, hl, hf]

open BeamcProofs.CertCheck.SegprodGcStub (scan0 stub_at_spec stub_reg_split_spec stub_slots_ok_row
  SlotOkWith) in
/-- **The producer's facts for `e2_gcStubProd`, from what it accepted**: the stub `stub_at` found
(its scan from `scan0` to `scF`), the register split, `stub_slots_ok` and `frame_fits` give every
producer premise of `e2_gcStubProd`: the saves and restores (`hfin`, `hls`, `hsl`, `hreg`,
`hslots`), the save slots' offsets (`hnn`, `hslotF`), no CSR saved (`hnc`), the split (`hsplit`,
`hkeptNR`), the row slots against the save slots (`hok`), the save slots below the CSR save area
(`hbelow` with `csrLo = frame - 8n`) and the frame's fit (`hfit`), with `n` the saved CSRs of the
function's mask (`savedCsrs`). -/
theorem stub_prod_facts {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {l : Std.U32} {stub : mach_verify.segprod.Stub} {rr keptV : alloc.vec.Vec opt_verify.seg.Loc}
    (hat : mach_verify.segprod.stub_at p mf l = ok (some stub))
    (hsplit : mach_verify.segprod.stub_reg_split mf stub = ok (rr, keptV))
    (hok : mach_verify.segprod.stub_slots_ok mf stub = ok true)
    (hff : mach_verify.segprod.frame_fits mf = ok true) :
    ∃ (frame : Std.I64) (i0 : Std.Usize) (scF : mach_verify.segprod.StubScan),
      Relation.ReflTransGen (ScanStep p mf frame) (scan0 i0) scF ∧
      scF.back = stub.back ∧ stub.back ≠ opt_verify.seg.NONE ∧ scF.sp = stub.sp ∧
      SavesApart scF.saves ∧ (∀ y ∈ scF.loads.val, y ∈ scF.saves.val) ∧
      (∀ x ∈ scF.saves.val, x ∈ scF.loads.val) ∧
      stub.regs.val = scF.saves.val.map Prod.fst ∧ stub.slots.val = scF.saves.val.map Prod.snd ∧
      (∀ x ∈ scF.saves.val, 0 ≤ x.2.val) ∧
      (∀ x ∈ scF.saves.val, 0 ≤ x.2.val ∧ x.2.val + 8 ≤ frame.val ∧ x.2.val % 8 = 0) ∧
      (∀ x ∈ scF.saves.val, x.1.val ≠ 3 ∧ x.1.val ≠ 5 ∧ x.1.val ≠ 12) ∧
      RegSplit mf stub rr keptV ∧ KeptNotRow mf stub keptV ∧
      (stub.sp ≠ opt_verify.seg.NONE → ∀ hl : stub.sp.val < mf.safepoints.val.length,
        ∀ e ∈ (mf.safepoints.val[stub.sp.val]).roots.val, e.loc_kind = .StackSlot →
          ∀ y ∈ stub.slots.val, SlotOkWith (IScalar.cast .I64 e.reg_or_slot) (IScalar.cast .I64 y)) ∧
      (∀ y ∈ stub.slots.val, (IScalar.cast .I64 y).val + 8 ≤
        (mf.frame_size.val : Int) -
          8 * (BeamcProofs.Sim.MachEv.savedCsrs [3, 5, 12] mf.saved_csr_mask.val).length) ∧
      8 * (BeamcProofs.Sim.MachEv.savedCsrs [3, 5, 12] mf.saved_csr_mask.val).length ≤
        mf.frame_size.val := by
  obtain ⟨pos0, -, -, frame, -, -, i0, sc, -, hrun, -, hback, hbne, hsp, -, -, hreg, -, hsl, hls,
    hfin, hslots⟩ := stub_at_spec hat
  have h0 : (scan0 i0).saves.val = [] := rfl
  -- the saved CSRs: one list for `frame_fits` and `stub_slots_ok`, `savedCsrs` of the mask
  obtain ⟨v, hv, hfit, hfr, -⟩ := BeamcProofs.RouteB.E2.frame_fits_true hff
  obtain ⟨v', hv', hmap⟩ := BeamcProofs.RouteB.E2.CsrSlots.saved_csrs_eq_savedCsrs mf
  rw [hv] at hv'
  cases Result.ok_injective hv'
  have hlen : v.val.length = (BeamcProofs.Sim.MachEv.savedCsrs [3, 5, 12] mf.saved_csr_mask.val).length := by
    rw [← hmap, List.length_map]
  obtain ⟨v2, i3, csr, hv2, h3, hc, hbelow⟩ := stub_slots_ok_below hok
  rw [hv] at hv2
  cases Result.ok_injective hv2
  have hcsr := csr_lo_val h3 hc (by omega)
  refine ⟨frame, i0, sc, hrun, hback, hbne, hsp, hfin, hls, hsl, hreg, hslots,
    scan_saves_nonneg hrun h0, scan_saves_slot hrun h0, scan_saves_noncsr hrun h0,
    stub_reg_split_spec hsplit, stub_reg_split_kept hsplit,
    fun hn hl => stub_slots_ok_row hok hn hl, fun y hy => ?_, by omega⟩
  have := hbelow y hy
  rw [hcsr, hlen] at this
  exact this

end BeamcProofs.CertCheck.SegprodGcStubMach

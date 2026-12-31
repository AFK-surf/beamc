import BeamcProofs.CertCheck.ZonesInBoot
import BeamcProofs.CertCheck.BootGlue
import BeamcProofs.CertCheck.Witness
import BeamcProofs.CertCheck.Inv0Witness
import BeamcProofs.Sim.MachToIsa.AbiReal

/-!
# R10 witness for the boot: the entry contract of `max(a, b)`

`Xmax` is the checked-function context of `Witness.maxFn` / `Witness.maxCert` (cut 0 = block 0 /
pc 0): its code is `maxFn` lowered at base 0 (`maxCode`, `maxCode_lowered`), in module 0; no link,
no names. `XmaxW` takes `segs` / `bifs` from `Witness` (`xmaxW_isMax`).

`maxSafe`: the source run of `max` on two `I64` arguments compares, branches forward and returns,
never stuck (`SafeFrom`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.BootMax

open BeamcCore.CertCheck
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound (Segment)

variable {World : Type}

/-- `maxFn` lowered at base 0: `cmp`, `branch`, the two returns. -/
def maxCode : Array FullSsa.Block :=
  #[.prim ⟨.cmpI64Lt, [.param 1, .param 2], [4], none⟩,
    .control (.condBr (.param 5) ⟨2, []⟩ ⟨3, []⟩),
    .control (.retMany [.param 2]),
    .control (.retMany [.param 1])]

theorem maxCode_lowered :
    BeamcProofs.Opt.Extracted.CoreToFullSsa.function Witness.maxFn 0 (fun _ => none) =
      some maxCode := by
  with_unfolding_all rfl

/-- The program: `maxCode` in module 0. -/
def maxProgram : FullSsa.Program where
  blocks := fun m => if m = 0 then maxCode else #[]
  exports := fun _ _ _ => .undefined

/-- The initial state of `max a b`. -/
def s0 (process : Process World) (a b : Int64) : State World :=
  State.initial ⟨0, 0⟩ process [.i64 a, .i64 b]

/-- After the comparison (value `2` lives in slot `entry.length + 2 = 4`). -/
def s1 (process : Process World) (a b : Int64) (c : Bool) : State World :=
  ((s0 process a b).advance).withRegs ((s0 process a b).frame.regs.write 4 (.bool c))

/-- At a return row. -/
def s2 (process : Process World) (a b : Int64) (c : Bool) : State World :=
  ((s1 process a b c).withRegs (s1 process a b c).frame.regs).atPc (if c then 2 else 3)

theorem step_s0 (runtime : Runtime World) (process : Process World) (a b : Int64) :
    FullSsa.step runtime maxProgram (s0 process a b) = .next [] (s1 process a b (decide (a < b))) :=
  rfl

theorem step_s1 (runtime : Runtime World) (process : Process World) (a b : Int64) :
    ∀ c : Bool, FullSsa.step runtime maxProgram (s1 process a b c) = .next [] (s2 process a b c)
  | true => rfl
  | false => rfl

theorem step_s2 (runtime : Runtime World) (process : Process World) (a b : Int64) :
    ∀ c : Bool, ∃ tr f, FullSsa.step runtime maxProgram (s2 process a b c) = .done tr f
  | true => ⟨_, _, rfl⟩
  | false => ⟨_, _, rfl⟩

/-- **The source run of `max a b` is safe.** -/
theorem maxSafe (runtime : Runtime World) (process : Process World) (a b : Int64) :
    BeamcProofs.Top.SafeFrom (FullSsa.step runtime maxProgram) (s0 process a b) := by
  intro n trace s seg
  have r0 := BeamcProofs.Top.resumeStep_next (step_s0 runtime process a b)
  have r1 := BeamcProofs.Top.resumeStep_next (step_s1 runtime process a b (decide (a < b)))
  obtain ⟨tr, f, h2⟩ := step_s2 runtime process a b (decide (a < b))
  have r2 : BeamcProofs.Top.resumeStep (FullSsa.step runtime maxProgram)
      (s2 process a b (decide (a < b))) = .done tr f := by
    simp [BeamcProofs.Top.resumeStep, h2]
  cases seg with
  | nil => rw [step_s0]; exact fun h => by cases h
  | cons first rest =>
    rw [r0] at first
    cases first
    cases rest with
    | nil => rw [step_s1]; exact fun h => by cases h
    | cons first rest =>
      rw [r1] at first
      cases first
      cases rest with
      | nil => rw [h2]; exact fun h => by cases h
      | cons first rest => rw [r2] at first; cases first

/-! ## The entry regions of `max` -/

theorem sat_add_pos {k y : I64} (hk : 0 ≤ k.val) (hy : 0 < y.val) :
    0 < (core.num.I64.saturating_add k y).val := by
  have hk2 : k.val < 2 ^ 63 := by simpa using k.hmax
  have hy2 : y.val < 2 ^ 63 := by simpa using y.hmax
  show 0 < (BitVec.ofInt _ (Max.max (IScalar.min .I64) (Min.min (IScalar.max .I64)
    (k.val + y.val)))).toInt
  rw [BitVec.toInt_ofInt, IScalar.min_def, IScalar.max_def]
  simp only [IScalarTy.I64_numBits_eq]
  have e : Max.max (-2 ^ (64 - 1)) (Min.min (2 ^ (64 - 1) - 1) (k.val + y.val)) =
      Min.min (2 ^ 63 - 1) (k.val + y.val) := by omega
  rw [e, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

/-- The zones of `max`'s entry: no stack, no heap, every `ctx` range. -/
def maxZones : Region.Zones where
  stack := fun _ _ => False
  ctx := fun _ _ => True
  heap := fun _ _ => False
  alloc := fun _ _ => False
  stack_ctx := fun _ _ _ _ h _ => h.elim
  stack_heap := fun _ _ _ _ h _ => h.elim
  ctx_heap := fun _ _ _ _ _ h => h.elim
  stack_alloc := fun _ _ _ _ h _ => h.elim
  ctx_alloc := fun _ _ _ _ _ h => h.elim
  alloc_heap := fun _ _ _ _ h _ => h.elim

/-- The entry state of `max` has no known region: no heap room, no start term, an empty stack
window (`stack_lo = stack_hi = 0`); the `ctx` words lie in a zone of their own (`E.ctx` below 2^63 - 8, real
offsets nonnegative). -/
theorem max_regionFacts {E : BeamcProofs.SsaSym.W.WEnv} {ρ : Nat → BitVec 64}
    {st : certcheck_mach.MState} (hroom : st.room = 0#i64) (hterms : st.terms.val = [])
    (hcs : st.ctx_slots.val = [])
    (hlo : st.stack_lo = 0#i64) (hhi : st.stack_hi = 0#i64) (hctx : E.ctx.toNat + 8 ≤ 2 ^ 63) :
    ∃ Zn, Region.RegionFacts Zn E ρ st := by
  refine ⟨maxZones, ?_, ?_, ?_, ?_, Region.no_cursor_of_nil hcs⟩
  · rintro k w hw ⟨guard, nl, hg, hn, hk, hs⟩
    obtain ⟨i1, hi1, hg2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hg
    change ok _ = ok _ at hi1
    have e1 := Result.ok_injective hi1
    have hi1v : i1.val = 18544 := by
      rw [← e1, UScalar.hcast_val_eq]; decide +kernel
    have hgv : guard.val = i1.val + 16 := by
      have proof := IScalar.add_equiv i1 16#i64
      rw [hg2] at proof
      simp only [Result.match.ok] at proof
      scalar_tac
    rw [hlo] at hn
    have hlt : (0#i64 : I64) < guard := by
      show (0#i64 : I64).val < guard.val
      scalar_tac
    rw [if_pos hlt] at hn
    obtain ⟨r, hr, hrv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
      (IScalar.neg_step (0#i64 : I64) (by scalar_tac))
    have enl : nl = r := Result.ok_injective (hn.symm.trans hr)
    rw [hhi] at hs
    have hk' : 0 ≤ k.val := by
      have h1 : nl.val ≤ k.val := hk
      have h2 : nl.val = 0 := by rw [enl, hrv]; scalar_tac
      omega
    have hs' : (core.num.I64.saturating_add k (UScalar.hcast .I64 w)).val ≤ 0 := hs
    have hw' : 0 < (UScalar.hcast .I64 w).val := by
      have hw8 : w.val < 256 := by scalar_tac
      have hw0 : 0 < w.val := hw
      rw [UScalar.hcast_val_eq]
      simp only [IScalarTy.I64_numBits_eq]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
      omega
    have := sat_add_pos hk' hw'
    omega
  · intro k hk
    refine ⟨?_, trivial⟩
    have h0 := BeamcProofs.CertCheck.BootRun.ctx_real_offset_nonneg hk
    have hv : k.val = k.bv.toInt := rfl
    have hc := BitVec.toInt_eq_toNat_cond k.bv
    have hlt := k.bv.isLt
    have hk63 : k.bv.toNat < 2 ^ 63 := by split at hc <;> omega
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · rintro b k w hw ⟨-, hr, -⟩
    rw [hroom] at hr
    exact absurd hr (by decide)
  · rintro b k w hw ⟨hc, -⟩
    have := Region.contains_mem hc
    simp [alloc.vec.Vec.deref, hterms] at this

/-! ## The context and the contract -/

/-- **`Xmax`**: `max`'s checked-function context. `segs` / `bifs` are arguments; `XmaxW` gives those of `Witness`. -/
def Xmax (runtime : Runtime World) (segs : Slice opt_verify.seg.Segment)
    (bifs : Slice (Std.U32 × Std.U32 × Std.Usize)) (arch : BeamcProofs.Sim.MachEv.Arch) (prog : BeamcProofs.Sim.MachEv.Prog) (tbl : BeamcProofs.Sim.MachEv.AbiTable World) :
    CutWalk.CutCtx World where
  runtime := runtime
  code := maxProgram
  names := ⟨[], [], #[]⟩
  m := 0
  base := 0
  entry := [(0#u32 : Std.U32), (1#u32 : Std.U32)]
  link := { funIndex := none }
  f := Witness.maxFn
  cert := Witness.maxCert
  abi := Witness.abi
  segs := segs
  bifs := bifs
  arP := Witness.arPre
  func := 0
  arch := arch
  prog := prog
  tbl := tbl
  mabi := BeamcProofs.Sim.F0.AbiWitness.abiReal
  litAddr := fun _ => none

/-- The arguments the boot registers hold. -/
def argOf (σt : BeamcProofs.Sim.MachEv.State World) (r : Nat) : Int64 :=
  Int64.ofInt (σt.m.regs r).toInt

theorem maxFn_vt : Witness.maxFn.val_types.val =
    [BeamcCore.Opt.ssa.ValType.I64, BeamcCore.Opt.ssa.ValType.I64, BeamcCore.Opt.ssa.ValType.Bool] :=
  rfl

theorem maxFn_blocks : Witness.maxFn.blocks.val = [
    { id := (0#u32 : Std.U32), params := Witness.vec [(0#u32 : Std.U32), (1#u32 : Std.U32)],
      instrs := Witness.vec [.CmpLt (2#u32 : Std.U32) (0#u32 : Std.U32) (1#u32 : Std.U32)],
      term := .Branch (2#u32 : Std.U32) (1#u32 : Std.U32) (Witness.vec []) (2#u32 : Std.U32)
        (Witness.vec []) },
    { id := (1#u32 : Std.U32), params := Witness.vec [], instrs := Witness.vec [],
      term := .Return (Witness.vec [(1#u32 : Std.U32)]) },
    { id := (2#u32 : Std.U32), params := Witness.vec [], instrs := Witness.vec [],
      term := .Return (Witness.vec [(0#u32 : Std.U32)]) }] :=
  rfl

theorem maxFn_noTerm : ∀ n : Nat, Witness.maxFn.val_types.val[n]? ≠ some BeamcCore.Opt.ssa.ValType.Term := by
  intro n h
  rw [maxFn_vt] at h
  rcases n with _ | _ | _ | n <;> simp at h

theorem maxFn_ty {v : BeamcCore.Opt.ssa.ValId} {t : BeamcCore.Opt.ssa.ValType} (hv : v.val < 2)
    (h : Witness.maxFn.val_types.val[v.val]? = some t) : t = .I64 := by
  rw [maxFn_vt] at h
  rcases hn : v.val with _ | _ | n
  · rw [hn] at h; simp at h; exact h.symm
  · rw [hn] at h; simp at h; exact h.symm
  · omega

theorem max_noExc : ∀ blk ∈ BeamcProofs.CertCheck.Witness.maxFn.blocks.val, ∀ ins ∈ blk.instrs.val, ∀ d a x,
    ins ≠ .Prim d .GetException a x := by
  intro blk hb ins hi d a x e
  subst e
  rw [maxFn_blocks] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> simp [Witness.vec] at hi

/-- The entry contract's locations: parameters `0`, `1` in registers `0`, `1`. -/
theorem max_hk : ∀ (hc : 0 < Witness.maxCert.contracts.val.length),
    ∀ x ∈ (Witness.maxCert.contracts.val[0]).mach_locs.val,
      BootEntry.EntryLocR [(0#u32 : Std.U32), (1#u32 : Std.U32)] Witness.abi.arg_locs.val x := by
  intro hc x hx
  have e : (Witness.maxCert.contracts.val[0]).mach_locs.val =
      [(.Reg 0#u32, .Val 1#u8 (.Val 0#u32)), (.Reg 1#u32, .Val 1#u8 (.Val 1#u32)),
        (.Reg 3#u32, .EntryWord 3#u32), (.Reg 5#u32, .EntryWord 5#u32),
        (.Reg 12#u32, .EntryWord 12#u32)] := rfl
  rw [e] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨1#u8, 0#u32, rfl, 0, 0#u32, rfl, rfl, rfl⟩
  · exact .inl ⟨1#u8, 1#u32, rfl, 1, 1#u32, rfl, rfl, rfl⟩
  · exact .inr (.inl ⟨3#u32, rfl, rfl, by decide⟩)
  · exact .inr (.inl ⟨5#u32, rfl, rfl, by decide⟩)
  · exact .inr (.inl ⟨12#u32, rfl, rfl, by decide⟩)

/-- **The entry contract of `max`** (R10): the boot state of `max a b`, with `a`, `b` the words
of registers `0`, `1`, and any boot `MachEv` state of function 0 (`Init` on the real ABI), pinned at
its SP and `ctx`. -/
theorem boot_max (runtime : Runtime World) (segs : Slice opt_verify.seg.Segment)
    (bifs : Slice (Std.U32 × Std.U32 × Std.Usize)) (arch : BeamcProofs.Sim.MachEv.Arch) (prog : BeamcProofs.Sim.MachEv.Prog) (tbl : BeamcProofs.Sim.MachEv.AbiTable World) (process : Process World)
    (σt : BeamcProofs.Sim.MachEv.State World) (view : BeamcProofs.Sim.HeapView)
    (hview : view.Le (BeamcProofs.Sim.MachEv.heapView arch prog σt))
    (init : BeamcProofs.Sim.MachEv.Init arch BeamcProofs.Sim.F0.AbiWitness.abiReal prog 0 σt)
    (hyh : σt.proc.youngLo.toNat ≤ (σt.m.regs arch.heapReg).toNat) (hra : arch.raPush ≤ 8) :
    CutWalk.CutContract (Xmax runtime segs bifs arch prog tbl) (fun k => σt.m.regs k)
      ⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, view⟩ 0
      (s0 process (argOf σt 0) (argOf σt 1)) σt := by
  have hf : σt.func = 0 := init.1
  have hpc : σt.m.pc = 0 := init.2.1
  have hk := max_hk
  have hfacts : ∀ (hi : 0 < Witness.maxCert.cut.inv.val.length),
      (Witness.maxCert.cut.inv.val[0]).facts.val = [] := fun _ => rfl
  refine BeamcProofs.CertCheck.BootContract.boot_contract
    (show 0 < Witness.maxCert.cut.cuts.val.length by decide) rfl
    ⟨rfl, rfl, hf, by rw [hpc]; rfl⟩ (maxSafe runtime process _ _) hview rfl ?_
  refine BeamcProofs.CertCheck.BootContract.boot_run (ps := [(0#u32 : Std.U32), (1#u32 : Std.U32)])
    (pin := ⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, view⟩) (w := fun u => σt.m.regs u) hk hfacts ?_ ?_
    (fun u j off hj hr => by rcases j with _ | _ | j <;> (try simp at hj) <;> cases hr)
    (fun u j off hj hr => by rcases j with _ | _ | j <;> (try simp at hj) <;> cases hr)
    (fun _ _ => rfl) ?_ rfl ?_ ?_
    (fun _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ _ v _ => BeamcProofs.SsaSym.Ext.rawId_none max_noExc v)
  · -- hP
    rintro u ⟨j, u', hj, rfl⟩
    rcases j with _ | _ | j
    · cases hj
      refine ⟨.I64, .i64 (argOf σt 0), rfl, ?_, rfl⟩
      exact (BeamcProofs.CertCheck.BootSrc.bootEs_val (0#u32 : Std.U32)).trans rfl
    · cases hj
      refine ⟨.I64, .i64 (argOf σt 1), rfl, ?_, rfl⟩
      exact (BeamcProofs.CertCheck.BootSrc.bootEs_val (1#u32 : Std.U32)).trans rfl
    · simp at hj
  · -- hw
    intro u j r hj hr
    rcases j with _ | _ | j
    · cases hj; cases hr; rfl
    · cases hj; cases hr; rfl
    · simp at hj
  · -- hrg
    intro ar0 work work1 ar st env rd lits h _
    obtain ⟨es, -, hlo, hhi⟩ := BeamcProofs.CertCheck.BootRun.startRun_entry' hk hfacts h
    exact BeamcProofs.CertCheck.ZonesIn.entry_regionFacts_zonesIn init hyh
      init.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 (le_refl _) rfl rfl es.room es.tags es.ctx_slots
      (by rw [hlo]; exact le_refl (0 : Int)) (by rw [hhi]; exact Int.natCast_nonneg _) hra
  · -- hcr: no constant row
    intro blk ins v n hb hi hr _
    change blk ∈ Witness.maxFn.blocks.val at hb
    rw [maxFn_blocks] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · change ins ∈ [BeamcCore.Opt.ssa.SsaInstr.CmpLt (2#u32 : Std.U32) (0#u32 : Std.U32)
        (1#u32 : Std.U32)] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      simp only [BeamcProofs.SsaSym.Ext.baseRecipe] at hr
      split at hr <;> cases hr
    · change ins ∈ ([] : List BeamcCore.Opt.ssa.SsaInstr) at hi; simp at hi
    · change ins ∈ ([] : List BeamcCore.Opt.ssa.SsaInstr) at hi; simp at hi
  · -- hty
    intro v t x ht hx
    change Witness.maxFn.val_types.val[v.val]? = some t at ht
    change (s0 process (argOf σt 0) (argOf σt 1)).frame.regs
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot [(0#u32 : Std.U32), (1#u32 : Std.U32)] v) =
        some x at hx
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.slot] at hx
    split at hx
    · rename_i j hj
      obtain ⟨hjl, hjv, -⟩ := List.idxOf?_eq_some_iff.mp hj
      have hj2 : j < 2 := by simpa using hjl
      have hv : v.val < 2 := by
        rcases j with _ | _ | j
        · rw [← hjv]; simp
        · rw [← hjv]; simp
        · omega
      rw [maxFn_ty hv ht]
      rcases j with _ | _ | j
      · cases hx; exact BeamcProofs.SsaSym.laneValue_i64 _
      · cases hx; exact BeamcProofs.SsaSym.laneValue_i64 _
      · omega
    · change [FullVal.i64 (argOf σt 0), FullVal.i64 (argOf σt 1)][2 + v.val]? = some x at hx
      rw [List.getElem?_eq_none (by simp)] at hx
      cases hx

/-- `Xmax` with the witness's segments and BIF keys (`Witness`). -/
def XmaxW (runtime : Runtime World) (arch : BeamcProofs.Sim.MachEv.Arch) (prog : BeamcProofs.Sim.MachEv.Prog) (tbl : BeamcProofs.Sim.MachEv.AbiTable World) : CutWalk.CutCtx World :=
  Xmax runtime Witness.segsMax Witness.bifsMax arch prog tbl

theorem xmaxW_isMax (runtime : Runtime World) (arch : BeamcProofs.Sim.MachEv.Arch) (prog : BeamcProofs.Sim.MachEv.Prog) (tbl : BeamcProofs.Sim.MachEv.AbiTable World) : Inv0Witness.IsMax (XmaxW runtime arch prog tbl) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The entry contract of `max` on `XmaxW`** (R10, LV's `inv0` input), pinned at the boot SP and
`ctx`. -/
theorem boot_maxW (runtime : Runtime World) (arch : BeamcProofs.Sim.MachEv.Arch) (prog : BeamcProofs.Sim.MachEv.Prog) (tbl : BeamcProofs.Sim.MachEv.AbiTable World) (process : Process World)
    (σt : BeamcProofs.Sim.MachEv.State World)
    (init : BeamcProofs.Sim.MachEv.Init arch BeamcProofs.Sim.F0.AbiWitness.abiReal prog 0 σt)
    (hyh : σt.proc.youngLo.toNat ≤ (σt.m.regs arch.heapReg).toNat) (hra : arch.raPush ≤ 8) :
    CutWalk.CutContract (XmaxW runtime arch prog tbl) (fun k => σt.m.regs k)
      ⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ 0
      (s0 process (argOf σt 0) (argOf σt 1)) σt :=
  boot_max runtime _ _ arch prog tbl process σt _ (CutWalk.viewLe_refl _) init hyh hra

end BeamcProofs.CertCheck.BootMax

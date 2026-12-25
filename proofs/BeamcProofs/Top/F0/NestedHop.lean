/-
# FULLREPR-NESTED-WITNESS: the F0 hop reaches the return of `get_module_info/1`

`nested_hop_f0`: on the instance `iF0` of the F0 run, under `modelLive`'s runtime (whose
`get_module_info/1` lays out `[{ok, <<"x">>}]` at the heap top, `ThunkReturnLive`), the live hop of
`machSim_live_glc` from a boot state `sG` of `module_info/0` reaches the `apply_mfa_packed` call
(op 7 of function 1) and, by a MachEv `rtCall` edge, the call's return state, which the hop
relates too. There `x_regs[0]` represents the nested-binary result (`FullRepr` through
`cons` / `tuple` / `binary`). The edge's `RowSat` is the one `THUNK-RETURN` gives for the native
call (`live_thunk`): the trusted clause and the joint `LoadsImage` witness (`loadsImage_live`) hold
for this model, and the hop's guard (`GuardLC`, with the new `InMem`) supplies its antecedents.

`sG` differs from `ComposeWitness.sR` in two words only: the reductions register `r14 = 2` (so the
hot path runs, not the yield), and `ctx.heap_limit` a page above the heap top (so the young block has
room for the result on the young heap; otherwise beamrt's `alloc_words` puts it into an overflow
fragment and lowers `heap_limit`, a case `modelLive` fail-stops on).
-/
import BeamcProofs.Top.F0.ComposeHop
import BeamcProofs.Top.F0.NestedResult
import BeamcProofs.Top.NativeOpFactsInstX86

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.F0.NestedHop

open BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.MachRel
open BeamcProofs.Sim.F0.Narrow BeamcProofs.Sim.F0.CertCheck
open BeamcProofs.Top.OpFactsX86Cert (x86CalleeSym)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.F0.RunData (objF0 imgF0 stF0)
open BeamcProofs.Top.F0.ComposeWitness
open BeamcProofs.Top.F0.ComposeHop
open BeamcProofs.Top.F0.MirrorF0
open BeamcProofs.Top.LoadsImageWitness (bootRetBV noLiterals)
open BeamcProofs.Sim.F0.Witness (sp0 ctx0 young0 lim0 proc0 xe0)
open BeamcProofs.Sim.F0 (apart_of_sep)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Top.ThunkReturnLive
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

variable {dataAddr : String → Option (BitVec 64)}

set_option maxRecDepth 100000

/-! ## The boot state -/

/-- `ctx.heap_limit`: a page above the heap top `young0`. -/
def limG : BitVec 64 := young0 + 4096

def memG : Memory :=
  ((Memory.write64 (Memory.write64 (fun _ => 0) (ctx0 + BitVec.ofNat 64 232) xe0) sp0
    bootRetBV).write64 (ctx0 + BitVec.ofNat 64 16) lim0).write64
    (ctx0 + BitVec.ofNat 64 8) limG

def regsG (r : Nat) : BitVec 64 :=
  if r = 4 then sp0 else if r = 15 then ctx0 else if r = 13 then young0
  else if r = 14 then 2 else 0

/-- The `MachEv` boot state of `module_info/0` with reductions left and heap room. -/
def sG : MachEv.State Unit where
  m := { pc := 0, regs := regsG, flags := none, mem := memG, env := progR.consts 1 }
  func := 1
  frames := []
  outcome := .running
  stackTop := sp0 + 8
  stackLo := 0x100000000
  entered := false
  proc := proc0

theorem readG_hl : memG.read64 (ctx0 + BitVec.ofNat 64 8) = limG :=
  Memory.read64_write64_same _ _ _

theorem readG_lim : memG.read64 (ctx0 + BitVec.ofNat 64 16) = lim0 := by
  unfold memG
  rw [Sim.F0.read64_write64_apart _ (ctx0 + BitVec.ofNat 64 16) (ctx0 + BitVec.ofNat 64 8) _
    (apart_of_sep (by decide) (by decide) (by decide))]
  exact Memory.read64_write64_same _ _ _

theorem readG_ra : memG.read64 sp0 = bootRetBV := by
  unfold memG
  rw [Sim.F0.read64_write64_apart _ sp0 (ctx0 + BitVec.ofNat 64 8) _
      (apart_of_sep (by decide) (by decide) (by decide)),
    Sim.F0.read64_write64_apart _ sp0 (ctx0 + BitVec.ofNat 64 16) _
      (apart_of_sep (by decide) (by decide) (by decide))]
  exact Memory.read64_write64_same _ _ _

/-- The `ctx` words lie below the young generation. -/
theorem ctx_below (f : CtxField) (hf : CtxReal abiReal f) :
    (ctx0 + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat = 0x10000000000 + abiReal.ctxOff f ∧
      abiReal.ctxOff f ≤ 232 := by
  have hle : abiReal.ctxOff f ≤ 232 := BeamcProofs.Sim.F0.Witness.off_le hf
  refine ⟨?_, hle⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show abiReal.ctxOff f < 2 ^ 64 by omega),
    show ctx0.toNat = 0x10000000000 by decide]
  exact Nat.mod_eq_of_lt (by omega)

/-- `Separated` from the two words it reads: the heap top and `heap_limit`. -/
theorem sep_of (s : MachEv.State Unit) (proc : s.proc = proc0) (top : s.stackTop = sp0 + 8)
    (lo : s.stackLo = 0x100000000) (h13 : s.m.regs 13 = young0)
    (hl : s.m.mem.read64 (ctx0 + BitVec.ofNat 64 8) = limG) :
    Separated Arch.x86 abiReal s := by
  have hy : s.proc.youngLo = young0 := by rw [proc]; rfl
  have hc : s.proc.ctxAddr = ctx0 := by rw [proc]; rfl
  have hlim : ctxWord abiReal s .heapLimit = limG := by
    show s.m.mem.read64 (s.proc.ctxAddr + BitVec.ofNat 64 8) = _
    rw [hc, hl]
  refine ⟨?_, ?_, ?_, ?_, by rw [hlim]; decide⟩
  · show (s.m.regs 13).toNat ≤ _
    rw [h13, hlim]; decide
  · left; rw [top, hy]; decide
  · intro f hf
    obtain ⟨e, hle⟩ := ctx_below f hf
    rw [hc, hlim, e, lo, top, hy]
    have : young0.toNat = 0x20000000000 := by decide
    have : (sp0 + 8).toNat = 4296015872 := by decide
    have : limG.toNat = 0x20000000000 + 4096 := by decide
    refine ⟨by omega, by omega, by right; omega⟩
  · show s.proc.youngLo.toNat ≤ (s.m.regs 13).toNat
    rw [hy, h13]

theorem readG_xe : memG.read64 (ctx0 + BitVec.ofNat 64 232) = xe0 := by
  unfold memG
  rw [Sim.F0.read64_write64_apart _ (ctx0 + BitVec.ofNat 64 232) (ctx0 + BitVec.ofNat 64 8) _
      (apart_of_sep (by decide) (by decide) (by decide)),
    Sim.F0.read64_write64_apart _ (ctx0 + BitVec.ofNat 64 232) (ctx0 + BitVec.ofNat 64 16) _
      (apart_of_sep (by decide) (by decide) (by decide)),
    Sim.F0.read64_write64_apart _ (ctx0 + BitVec.ofNat 64 232) sp0 _
      (apart_of_sep (by decide) (by decide) (by decide))]
  exact Memory.read64_write64_same _ _ _

/-- The overflow buffer sits right below `stackLo`, apart from the young generation and `ctx`
(as `Witness.xsep0`). -/
theorem xsepG : XExtraSep abiReal progR sG := by
  refine ⟨?_, .inl (by decide), ?_, fun _ _ h => by
    simp [sG, proc0, show ∀ a, progR.literals a = none from fun _ => rfl] at h,
    fun _ _ h => by simp [sG, proc0] at h⟩
  · show (memG.read64 (ctx0 + BitVec.ofNat 64 232)).toNat + 8 * (256 - 16) =
      (0x100000000 : BitVec 64).toNat
    rw [readG_xe]; decide
  · intro f hf
    right
    have hle : abiReal.ctxOff f ≤ 232 := BeamcProofs.Sim.F0.Witness.off_le hf
    show (0x100000000 : BitVec 64).toNat ≤
      (ctx0 + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat
    have e : (ctx0 + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat =
        0x10000000000 + abiReal.ctxOff f := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show abiReal.ctxOff f < 2 ^ 64 by omega),
        show ctx0.toNat = 0x10000000000 by decide]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e]
    have : (0x100000000 : BitVec 64).toNat = 0x100000000 := by decide
    omega

theorem offG : OffInMem progR sG ∧ OffSeparated abiReal progR sG :=
  have hl : ∀ a, progR.literals a = none := fun _ => rfl
  ⟨fun _ _ h => by simp [sG, proc0, hl] at h, fun _ h => by simp [sG, proc0, hl] at h⟩

theorem binsG : BinsInMem sG ∧ BinsSeparated abiReal sG :=
  ⟨fun _ _ h => by simp [sG, proc0] at h, fun _ _ h => by simp [sG, proc0] at h⟩

/-- **`MachEv.Init`** of `module_info/0` at `sG`. -/
theorem initG : Init Arch.x86 abiReal progR 1 sG := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, by decide, by decide, by decide, by decide,
    ?_, ?_, sep_of sG rfl rfl rfl rfl readG_hl, offG.1, offG.2, binsG.1, binsG.2, xsepG⟩
  · show memG.read64 sp0 = bootRetBV
    exact readG_ra
  · show 0x100000000 + 18544 + 16 ≤ (memG.read64 (ctx0 + BitVec.ofNat 64 16)).toNat
    rw [readG_lim]; decide
  · show (memG.read64 (ctx0 + BitVec.ofNat 64 16)).toNat ≤ sp0.toNat
    rw [readG_lim]; decide

theorem bootG : BeamcProofs.Sim.F0.BootOk iF0.arch iF0.abi iF0.prog runtimeLive sG fcR processMI [] where
  count := by rw [fcR_entry]; rfl
  argsRepr _ _ _ _ hv := by simp at hv
  typed id x h := by
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand, FullSsa.Operand.read, fcR_entry] at h
  -- At boot the machine is no fetch ahead (`pending = []`).
  ahead := ⟨[], .done _, by
    show List.Forall₂ _ [] ((processMI.mailbox.messages).map (·.value) ++ [])
    exact List.Forall₂.nil⟩

/-- `runtimeLive`'s world is `Unit`, so a BIF answers the same before and after any fetch
(`FETCH-LOCAL`, hence `ArrivalsOk` on the F0 admission set). -/
theorem arrivalsOk_live : runtimeLive.ArrivalsOk iF0.prog.f0Adm where
  exitFetched w pid _ h := (runtimeLive_reached_by_fetch w pid).symm.trans h
  fetchLocal := by
    intro _ w w' _ _ _ _ _ _ _
    cases w; cases w'; rfl

theorem hfcG : (certOf mirrorF0 (lowOf stF0)).funcs sG.func = some fcR :=
  certOf_at mirrorF0 (lowOf stF0) hg1

/-! ## From `sG` to the `apply_mfa_packed` call -/

section path
open BeamcProofs.Sim.F0.WitnessStF0 (opsB)

/-- The packed MFA `module_info/0` loads into `rsi` (`erlang:get_module_info/1`). -/
theorem key_eq : (4297195545#u64 : Std.U64).bv = gmiKey := by decide

/-- The word `module_info/0` stores into `x_regs[0]`: the atom `f0` (atom 31). -/
theorem f0_eq : (1995#u64 : Std.U64).bv = BitVec.ofNat 64 (encodeAtom 31).toNat := by decide

/-- The call state's facts. -/
structure CallFacts (m7 : MState) : Prop where
  pc : m7.pc = 7
  sp : m7.regs 4 = sp0 - BitVec.ofNat 64 8
  key : m7.regs 6 = gmiKey
  heap : m7.regs 13 = young0
  ctx : m7.regs 15 = ctx0
  env : m7.env = progR.consts 1
  limit : m7.mem.read64 (ctx0 + BitVec.ofNat 64 8) = limG
  x0 : m7.mem.read64 (ctx0 + BitVec.ofNat 64 104) = BitVec.ofNat 64 (encodeAtom 31).toNat

/-- From `sG` to op 7 of function 1 (`CallFunc` to the `apply_mfa_packed` thunk): `FrameEnter 8`,
the reductions `Sub` (one left), the `Jcc Le` not taken, `Label 6`, `MovRI 0 f0`, the store of
`x_regs[0]`, `MovRI 6 key`. -/
theorem path_to_apply (runtime : Runtime Unit) : ∃ m7 : MState,
    RelSeg (MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Unit) runtime) sG 7 []
      { sG with m := m7, entered := true } ∧ CallFacts m7 := by
  obtain ⟨m1, post⟩ := Sim.F0.frameEnterTotal_x86 (BeamcProofs.Sim.F0.WitnessStF0.frameFitsS (er := bootRetBV) (lits := noLiterals)) 1 sG.m
    (by decide)
  have pc1 : m1.pc = 1 := post.2.2.2.2.2.1
  have reg1 : ∀ r, r ≠ 4 → m1.regs r = regsG r := fun r h => post.2.1 r h
  have sp1 : m1.regs 4 = sp0 - BitVec.ofNat 64 8 := post.1
  have env1 : m1.env = progR.consts 1 := post.2.2.2.2.2.2.1
  have lim1 : m1.mem.read64 (ctx0 + BitVec.ofNat 64 8) = limG := by
    rw [BeamcProofs.Sim.F0.read64_outside_range (m := memG) (lo := sp0 - BitVec.ofNat 64 8)
      (len := 8) post.2.2.2.2.1 (by decide) (by decide) (by right; decide)]
    exact readG_hl
  let s1 : MachEv.State Unit := { sG with m := m1, entered := true }
  have st1 : MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Unit) runtime sG [] s1 :=
    .frameEnter rfl opR (by decide) (by decide) post
  let m2 := (m1.alu .Sub 14 (m1.regs 14) ((1#i32 : Std.I32).bv.signExtend 64)).adv
  have r14 : m1.regs 14 = 2 := by rw [reg1 14 (by decide)]; rfl
  have st2 : MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Unit) runtime s1 [] { s1 with m := m2 } :=
    .localOp rfl opsR (.aluRI (op := .Sub) (d := 14#u8) (imm := 1#i32) (by rw [pc1]; rfl)
      (by unfold IsGpr; decide)) (HeapLimitKept.of_mem rfl)
  have pc2 : m2.pc = 2 := by simp [m2, MState.adv, pc1]
  have cond : m2.condition .Le = some false := by
    simp only [m2, MState.condition, MState.adv, MState.alu, MState.set, MState.setFlags, aluFlags,
      r14]
    decide
  let m3 := m2.adv
  have st3 : MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Unit) runtime { s1 with m := m2 } []
      { s1 with m := m3 } :=
    .localOp rfl opsR (.jccNot (c := .Le) (l := 5#u32) (by rw [pc2]; rfl) cond)
      (HeapLimitKept.of_mem rfl)
  let m4 := m3.adv
  have pc3 : m3.pc = 3 := by simp [m3, MState.adv, pc2]
  have st4 : MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Unit) runtime { s1 with m := m3 } []
      { s1 with m := m4 } :=
    .localOp rfl opsR (.label (l := 6#u32) (by rw [pc3]; rfl))
      (HeapLimitKept.of_mem rfl)
  have pc4 : m4.pc = 4 := by simp [m4, MState.adv, pc3]
  let m5 := (m4.set 0 (1995#u64 : Std.U64).bv).adv
  have st5 : MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Unit) runtime { s1 with m := m4 } []
      { s1 with m := m5 } :=
    .localOp rfl opsR (.movRI (d := 0#u8) (imm := 1995#u64)
      (by rw [pc4]; rfl) (by unfold IsGpr; decide))
      (HeapLimitKept.of_mem rfl)
  have pc5 : m5.pc = 5 := by simp [m5, MState.adv, MState.set, pc4]
  -- the store of `x_regs[0]`, at `ctx0 + 104`
  have r15_5 : m5.regs 15 = ctx0 := by
    simp only [m5, m4, m3, m2, MState.adv, MState.set, MState.alu, MState.setFlags]
    simp [Function.update, reg1 15 (by decide), regsG]
  have r0_5 : m5.regs 0 = (1995#u64 : Std.U64).bv := by
    simp [m5, MState.adv, MState.set]
  let m6 := (m5.store64 0 15 104#i32).adv
  have addr6 : m5.addr 15 104#i32 = ctx0 + BitVec.ofNat 64 104 := by
    unfold MState.addr; rw [r15_5]; rfl
  have st6 : MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Unit) runtime { s1 with m := m5 } []
      { s1 with m := m6 } := by
    refine .localOp rfl opsR (.store (r := 0#u8) (b := 15#u8) (off := 104#i32)
      (by rw [pc5]; rfl) (by unfold IsGpr; decide)
      (by unfold IsGpr; decide)) ?_
    unfold HeapLimitKept
    show (m5.mem.write64 (m5.addr 15 104#i32) (m5.regs 0)).read64 (ctx0 + BitVec.ofNat 64 8) =
      m5.mem.read64 (ctx0 + BitVec.ofNat 64 8)
    rw [addr6]
    exact Sim.F0.read64_write64_apart _ _ _ _ (apart_of_sep (by decide) (by decide) (by decide))
  let m7 := (m6.set 6 (4297195545#u64 : Std.U64).bv).adv
  have st7 : MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Unit) runtime { s1 with m := m6 } []
      { s1 with m := m7 } :=
    .localOp rfl opsR (.movRI (d := 6#u8) (imm := 4297195545#u64)
      (by rw [show m6.pc = 6 by simp [m6, MState.adv, MState.store64, pc5]]; rfl)
      (by unfold IsGpr; decide))
      (HeapLimitKept.of_mem rfl)
  have mem7 : m7.mem = m5.mem.write64 (ctx0 + BitVec.ofNat 64 104) (1995#u64 : Std.U64).bv := by
    show (m5.mem.write64 (m5.addr 15 104#i32) (m5.regs 0)) = _
    rw [addr6, r0_5]
  have mem5 : m5.mem = m1.mem := rfl
  refine ⟨m7, .cons st1 (.cons st2 (.cons st3 (.cons st4 (.cons st5 (.cons st6 (.cons st7
    (.nil _))))))), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [m7, m6, MState.adv, MState.set, MState.store64, pc5]
  · simp [m7, m6, m5, m4, m3, m2, MState.adv, MState.set, MState.store64, MState.alu,
      MState.setFlags, Function.update, sp1]
  · simp [m7, MState.adv, MState.set, key_eq] <;> rfl
  · simp [m7, m6, m5, m4, m3, m2, MState.adv, MState.set, MState.store64, MState.alu,
      MState.setFlags, Function.update, reg1 13 (by decide), regsG]
  · simp [m7, m6, MState.adv, MState.set, MState.store64, Function.update, r15_5]
  · simp [m7, m6, m5, m4, m3, m2, MState.adv, MState.set, MState.store64, MState.alu,
      MState.setFlags, env1]
  · rw [mem7, Sim.F0.read64_write64_apart _ _ _ _ (apart_of_sep (by decide) (by decide) (by decide)),
      mem5, lim1]
  · rw [mem7, Memory.read64_write64_same, f0_eq]

/-- Op 7 of function 1 calls the `apply_mfa_packed` thunk. -/
theorem callee7 : (iF0.tbl Unit).calleeAt iF0.prog 1 7 = some (.thunk .applyMfaPacked) := rfl

end path

/-! ## The native call and its return -/

/-- The `apply_mfa_packed` thunk's linker symbol. -/
theorem calleeSym_apply : x86CalleeSym (.thunk .applyMfaPacked) = applySym := by
  apply BeamcProofs.Top.OpFactsX86Cert.symOfId_eq
  unfold BeamcCore.Verify.abi_names.native_thunk.thunk_symbol
  rw [BeamcProofs.Top.func_symbol_applyMfaPacked]
  simp (config := { decide := true }) [alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    applySym, strText_toStr]

/-- The native state at the thunk entry of the relocation at 38 entered from the MachEv call state
(the return address pushed). -/
def tOf (m7 : MState) : X86St :=
  { pc := externPc 38, r := Function.update m7.regs 4 (m7.regs 4 - 8),
    flags := ⟨none, none, none, none, none⟩,
    mem := m7.mem.write64 (m7.regs 4 - 8) (progR.retAddr 1 8) }

theorem ra_apart (a : Nat) (ha : 0x10000000000 ≤ a) (hb : a + 8 ≤ 2 ^ 64) :
    Sim.F0.Apart8 (BitVec.ofNat 64 a) (sp0 - BitVec.ofNat 64 8 - 8) := by
  have e : (sp0 - BitVec.ofNat 64 8 - 8).toNat = 4296015848 := by decide
  have ea : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply apart_of_sep
  · rw [e, ea]; right; omega
  · rw [ea]; omega
  · rw [e]; decide

theorem tOf_live {m7 : MState} (F : CallFacts m7) : Live objF0 (tOf m7) := by
  have r15 : (tOf m7).r 15 = ctx0 := by
    show Function.update m7.regs 4 (m7.regs 4 - 8) 15 = _
    rw [Function.update_of_ne (by decide), F.ctx]
  have r13 : (tOf m7).r 13 = young0 := by
    show Function.update m7.regs 4 (m7.regs 4 - 8) 13 = _
    rw [Function.update_of_ne (by decide), F.heap]
  have r6 : (tOf m7).r 6 = liveState.r 6 := by
    show Function.update m7.regs 4 (m7.regs 4 - 8) 6 = _
    rw [Function.update_of_ne (by decide), F.key]; rfl
  have memRead : ∀ o, o ≤ 232 → (tOf m7).mem.read64 (ctx0 + BitVec.ofNat 64 o) =
      m7.mem.read64 (ctx0 + BitVec.ofNat 64 o) := by
    intro o ho
    have e : ctx0 + BitVec.ofNat 64 o = BitVec.ofNat 64 (0x10000000000 + o) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [show ctx0.toNat = 0x10000000000 by decide]
      omega
    show (m7.mem.write64 (m7.regs 4 - 8) _).read64 _ = _
    rw [F.sp, e]
    exact Sim.F0.read64_write64_apart _ _ _ _ (ra_apart _ (by omega) (by omega))
  obtain ⟨o, ho, hr⟩ := liveState_live.1
  refine ⟨⟨o, ho, hr⟩, by rw [r6]; exact liveState_live.2.1, ⟨.atom 31, ?_, ?_, ?_⟩⟩
  · show FullRepr emptyView ((tOf m7).mem.read64 ((tOf m7).r 15 + BitVec.ofNat 64 0x68)) _
    rw [r15, memRead 0x68 (by decide), F.x0]
    exact fullRepr_atom (by decide)
  · rw [r13]; decide
  · show (_ : BitVec 64).toNat + 64 ≤ ((tOf m7).mem.read64 ((tOf m7).r 15 + BitVec.ofNat 64 8)).toNat
    rw [r13, r15, memRead 8 (by decide), F.limit]; decide

/-- No call is `erlang:apply/2,3` to `runtimeLive`: its names are the object's atoms, and no atom
of F0 is `apply`. -/
theorem isApply_live (m f n : Nat) : runtimeLive.isApply m f n = false := by
  apply BeamcProofs.Spec.Runtime.isApply_false_of_names (names := objF0.atoms) rfl
  rintro ⟨-, ha, -⟩
  exact absurd (List.mem_iff_getElem?.mpr ⟨_, ha⟩) (by decide)

/-! ## The hop -/

/-- **FULLREPR-NESTED-WITNESS.** Under `modelLive`'s runtime, the live hop of `module_info/0` from
`sG` relates a state at the `apply_mfa_packed` call and, after the MachEv `rtCall` edge whose
`RowSat` is THUNK-RETURN's for the native `get_module_info/1` call, the return state, where
`x_regs[0]` represents `[{ok, <<"x">>}]`, a binary inside a tuple inside a list. -/
theorem nested_hop_f0 :
    ∃ hop : RankedSimulationRel
        (MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Unit) runtimeLive)
        (MachEv.Ends iF0.arch iF0.abi iF0.prog (iF0.tbl Unit))
        (stepEdge (resumeStep (FullSsa.step runtimeLive loweredLive)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtimeLive loweredLive)))),
      hop.related sG (State.initial ⟨31, 4⟩ processMI []) [] ∧
      (∀ {m s owed}, hop.related m s owed →
        GuardLC iF0.arch iF0.abi iF0.prog (iF0.tbl Unit) (objRows iF0.arch objF0) m) ∧
      ∃ m s owed, hop.related m s owed ∧
        (iF0.tbl Unit).calleeAt iF0.prog m.func m.m.pc = some (.thunk .applyMfaPacked) ∧
        -- the native call: the thunk entry `t` entered from `m`, its `get_module_info/1` edge, and
        -- the MachEv successor `m'` THUNK-RETURN names for that edge (`X86RtReturn`)
        ∃ t out v tr m' s' owed',
          X86RtEnter iF0.prog (x86Scratch (.thunk .applyMfaPacked)) m t ∧
          EventEdge (x86LTSR objF0.text objF0.relocs dataAddr) abiLive runtimeLive
            (x86RedsBackend objF0.text) objF0.redsSites ⟨t, m.proc.world⟩ out v ∧
          RowSat Arch.x86 abiReal iF0.prog runtimeLive (iF0.tbl Unit).signals
            ((iF0.tbl Unit).row (.thunk .applyMfaPacked)) m tr m' ∧
          eraseInternalEvents out = eraseInternalEvents tr ∧ v.world = m'.proc.world ∧
          v.cpu.pc = opAddrOf iF0.prog m'.func m'.m.pc ∧ RegsRelX86 m'.m v.cpu ∧
          MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Unit) runtimeLive m tr m' ∧
          hop.related m' s' owed' ∧
          FullRepr (heapView iF0.arch iF0.prog m') (ctxWord iF0.abi m' (.xReg 0))
            F0.NestedResult.gmiResult := by
  have safe : SafeFrom (FullSsa.step runtimeLive loweredLive)
      (State.initial ⟨fcR.modAtom, fcR.base⟩ processMI []) := by
    rw [fcR_point]; exact safeLive runtimeLive
  have h := machSim_live_glc (W := Unit) (runtime := runtimeLive) instanceOf_f0
    (by rw [tbl_eq]; exact progOfImage_r Unit) rfl entryNoRowF0 ⟨_, loweredLive_eq⟩
    (fun m f n _ => isApply_live m f n) (fun m f n _ _ => isApply_live m f n)
    (noCmpF0 Unit) inFrameF0 (safepointOf_machStackRoots instanceOf_f0) _ (checkedF0 Unit) sG 1 fcR processMI []
    initG hfcG bootG arrivalsOk_live safe
  rw [fcR_point] at h
  obtain ⟨hop, h0, hg, -⟩ := h
  obtain ⟨m7, path, F⟩ := path_to_apply runtimeLive
  obtain ⟨_, _, x7, owed7, -, rel7, -⟩ := hop.replay path h0
  let s7 : MachEv.State Unit := { sG with m := m7, entered := true }
  have hc : (iF0.tbl Unit).calleeAt iF0.prog s7.func s7.m.pc = some (.thunk .applyMfaPacked) := by
    show (iF0.tbl Unit).calleeAt iF0.prog 1 m7.pc = _
    rw [F.pc]; exact callee7
  have running : s7.outcome = .running := rfl
  obtain ⟨⟨guard, -⟩, chainHere, -, inm, -⟩ := hg rel7
  have csok := guard.1 _ hc
  have hp : ProgOfImage Arch.x86 objF0 noLiterals bootRetBV iF0.prog (iF0.tbl Unit) := by
    rw [tbl_eq]; exact progOfImage_r Unit
  have sep : Separated Arch.x86 abiReal s7 := sep_of s7 rfl rfl rfl F.heap F.limit
  have ops7 : iF0.prog.funcs[s7.func]? = some Sim.F0.WitnessStF0.opsB := opsR
  have nl : nextNonLabel Sim.F0.WitnessStF0.opsB s7.m.pc = 7 := by
    show nextNonLabel _ m7.pc = 7
    rw [F.pc]
    exact nextNonLabel_of_not_label (op := .CallFunc 4294967292#u32 1#u32) rfl (fun _ h => by cases h)
  have chain : ((iF0.tbl Unit).row (.thunk .applyMfaPacked)).collects = true →
      GcChain Arch.x86 iF0.prog (objRows Arch.x86 objF0) s7.m.pc s7 ∧
        RootsInStack Arch.x86 iF0.prog s7 ∧ CurRootsInStack Arch.x86 iF0.prog s7.m.pc s7 := by
    intro hcol
    have := chainHere running _ ops7 (.thunk .applyMfaPacked) (by rw [nl]; exact callee7) hcol
    rw [nl] at this
    rw [show s7.m.pc = 7 from F.pc]
    exact this
  have enter : X86RtEnter iF0.prog (x86Scratch (.thunk .applyMfaPacked)) s7 (tOf m7) := by
    refine ⟨by
        show Function.update m7.regs 4 (m7.regs 4 - 8) 4 = m7.regs 4 - 8
        exact Function.update_self .., ?_, fun r _ h4 _ => Function.update_of_ne h4 _ _,
      fun fr hop' => ?_⟩
    · show m7.mem.write64 (m7.regs 4 - 8) (progR.retAddr 1 8) =
        m7.mem.write64 (m7.regs 4 - 8) (progR.retAddr 1 (m7.pc + 1))
      rw [F.pc]
    · change iF0.prog.opAt 1 m7.pc = _ at hop'
      rw [F.pc] at hop'
      cases hop'
  have hl := tOf_live F
  have hcall : liveCall objF0 (tOf m7) =
      some ⟨mfaMod ((tOf m7).r 6), mfaFun ((tOf m7).r 6), [hl.2.2.choose]⟩ := by
    unfold liveCall; rw [dif_pos hl]
  obtain ⟨hm, hf⟩ := gmi_names hl.2.1
  have edge := EventEdge.bif (I := x86LTSR objF0.text objF0.relocs dataAddr) (abi := abiLive)
    (runtime := runtimeLive) (reds := x86RedsBackend objF0.text) (costs := objF0.redsSites)
    (world := ()) hcall (bifStep_gmi liveRt_f0 hm hf _ _ _) rfl
  obtain ⟨o38, ho38, hr38⟩ := liveState_live.1
  have hrel : RelocAtX86 objF0.relocs o38 (x86CalleeSym (.thunk .applyMfaPacked)) := by
    rw [calleeSym_apply]; exact hr38
  have hpc : (tOf m7).pc = externPc o38 := ho38
  have hctx : s7.m.regs Arch.x86.ctxReg = s7.proc.ctxAddr := F.ctx
  have hlo : s7.stackLo.toNat ≤ (s7.m.regs Arch.x86.spReg).toNat := by
    show (0x100000000 : BitVec 64).toNat ≤ (m7.regs 4).toNat
    rw [F.sp]; decide
  have hhi : (s7.m.regs Arch.x86.spReg).toNat ≤ s7.stackTop.toNat := by
    show (m7.regs 4).toNat ≤ (sp0 + 8).toNat
    rw [F.sp]; decide
  obtain ⟨tr, s8, rs, er, hw8, -, hres8⟩ := (live_thunk liveObj_f0 liveRt_f0 iF0.prog (iF0.tbl Unit) hp (.thunk .applyMfaPacked)
    o38 hrel (tOf m7) s7 hpc running hc csok sep hctx hlo hhi
    (fun h => ⟨(chain h).1, (chain h).2.1⟩) (fun h => (chain h).2.2) inm enter).1 _ _ edge
  -- `apply_mfa_packed` resumes at the next op: the return's pc and registers.
  obtain ⟨hpc8, hregs8⟩ := hres8
  have step8 : MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Unit) runtimeLive s7 tr s8 :=
    .rtCall running hc csok rs
  obtain ⟨_, _, x8, owed8, -, rel8, -⟩ := hop.replay (.cons step8 (.nil _)) rel7
  refine ⟨hop, h0, hg, s7, x7, owed7, rel7, hc, tOf m7, _, _, tr, s8, x8, owed8, enter, edge, rs, er,
    hw8, hpc8, hregs8, step8, rel8, ?_⟩
  -- the row's result: `get_module_info/1` on `f0` returns `[{ok, <<"x">>}]`
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hsem, -⟩ := rs
  obtain ⟨ma, fa, ar, hun, hif⟩ := hsem
  have hun' : unpackMfa (m7.regs 6) = some (ma, fa, ar) := hun
  rw [unpackMfa_eq, F.key] at hun'
  simp only [Option.some.injEq, Prod.mk.injEq] at hun'
  obtain ⟨rfl, rfl, rfl⟩ := hun'
  have hgmi : IsGmi objF0 gmiKey := liveState_live.2.1
  obtain ⟨hm', hf'⟩ := gmi_names hgmi
  rw [hgmi.2.2] at hif
  -- #1773: the packed source's arity (1, `get_module_info/1`) is below `xMax`, so the row is the
  -- MFA loop (`resolveMfa`); its NIF / `apply` conjuncts are not read here
  rw [if_pos (show (1 : Nat) < abiReal.xMax by decide)] at hif
  obtain ⟨-, -, hif⟩ := hif
  rw [if_pos (by rw [hp.atomName, hp.atomName, hgmi.1, hgmi.2.1]; decide)] at hif
  obtain ⟨vals, outcome, hargs, hstep, hres⟩ := hif
  have x0r : FullRepr (heapView Arch.x86 iF0.prog s7) (ctxWord abiReal s7 (.xReg 0)) (.atom 31) := by
    show FullRepr _ (m7.mem.read64 (ctx0 + BitVec.ofNat 64 104)) _
    rw [F.x0]; exact fullRepr_atom (by decide)
  change List.Forall₂ _ [ctxWord abiReal s7 (.xReg 0)] vals at hargs
  have hvals : vals = [.atom 31] := by
    rcases hargs with _ | ⟨r, rest⟩
    cases rest
    rw [FullRepr.functional r x0r]
  subst hvals
  rw [bifStep_callerMod _ _ 0 _, bifStep_gmi liveRt_f0 hm' hf'] at hstep
  simp only [Prod.mk.injEq] at hstep
  obtain ⟨hout, -, -⟩ := hstep
  rw [← hout] at hres
  exact hres.2

end BeamcProofs.Top.F0.NestedHop

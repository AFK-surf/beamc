/-
**The AArch64 F0 site lemmas on the image's words** (B0c): `f0_a64_callImm_site`,
`f0_a64_yield_site`, `f0_a64_return_site` and `f0_a64_reload_site`
(`Sim/MachToIsa/F0SiteWitnessA64.lean`) instantiated at every `STEP_A64_SETUP` and
`STEP_SITES` step of the F0 AArch64 run. The words are read off the certified image
(`tablesF0A64.text`, `wordsAt`) and their decodings decided by the kernel; immediates, spill slots
and frame sizes are compared with the selected program's ops (`stF0A64.mach`); the site
addresses are the function offset plus the step's `off` (`siteStepsF0A64_eq`, against
`stepsF0A64` / `funcOffsetsF0A64`), so every listed op falls under one lemma.

Since #1323 the certified build encodes plain (every step one op, no setup site, stub or fused
pair), so the F0 AArch64 run has no such step and the instances are gone; the step lists are
empty and the coverage checks hold vacuously.
-/
import BeamcProofs.Top.F0.SiteWitnessData
import BeamcProofs.Top.F0.RunDataA64
import BeamcProofs.Sim.MachToIsa.F0SiteWitnessA64Reloc

namespace BeamcProofs.Top.F0.SiteWitnessDataA64

open Aeneas Aeneas.Std beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Sim
open BeamcProofs.Sim.F0SiteWitness BeamcProofs.Top.F0.CompiledData BeamcProofs.Top.F0.RunData
open BeamcProofs.Top.F0.SiteWitnessData

/-! ## Reading words off the image -/

/-- The `n` words at `p` (0 past the end). -/
def wordsAt (code : List Std.U8) (p n : Nat) : List (BitVec 32) :=
  (List.range n).map fun i => (fetch32 code (p + 4 * i)).getD 0

theorem codeAt_of_take {code : List Std.U8} {p : Nat} {ws : List (BitVec 32)}
    (h : (code.drop p).take (4 * ws.length) = (ws.map le32).flatten) (hp : p ≤ code.length) :
    CodeAt code p ws := by
  refine ⟨code.take p, (code.drop p).drop (4 * ws.length), ?_, by simp; omega⟩
  conv_lhs =>
    rw [← List.take_append_drop p code, ← List.take_append_drop (4 * ws.length) (code.drop p), h]
  simp [List.append_assoc]

abbrev textA : List Std.U8 := tablesF0A64.text
abbrev relocsA : List Reloc := tablesF0A64.relocs

/-- The `k`-th op of the `f`-th selected function of the AArch64 run. -/
def opA (f k : Nat) : Option mach.MachOp :=
  (stF0A64.mach.functions.val[f]?).bind (·.ops.val[k]?)

/-- The immediate of op `k` of function `f` (`0` when it is not a `MovRI`). -/
def immA (f k : Nat) : BitVec 64 := ((opA f k).bind movRIImm).getD 0

/-- Decoded words (`none` for a word that does not decode). -/
def decodeAll (ws : List (BitVec 32)) : List Inst := ws.filterMap decodeA64

macro "a64_code" : tactic => `(tactic| exact codeAt_of_take (by decide +kernel) (by decide +kernel))

/-- The `k`-th AArch64 relocation of the image, checked by the kernel. -/
macro "a64_reloc " k:num : tactic =>
  `(tactic| exact ⟨relocsA[$k]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩)

/-! ## Which step each site is -/

/-- The AArch64 setup-site (`STEP_A64_SETUP`, kind 7) and site (`STEP_SITES`, kind 1) steps of
the F0 run as (function, first op, op count, kind, address). -/
def siteStepsF0A64 : List (Nat × Nat × Nat × Nat × Nat) := []

theorem siteStepsF0A64_eq :
    ((List.range stepsF0A64.val.length).flatMap fun f =>
      ((stepsF0A64.val[f]!).val.filter (fun st => st.kind.val = 7 ∨ st.kind.val = 1)).map
        fun st => (f, st.first.val, st.count.val, st.kind.val, funcOffsetsF0A64[f]! + st.off.val)) =
      siteStepsF0A64 := by
  decide +kernel

/-! ## CallImm: `bl stub; stub: movz/movk x1 …; b apply_mfa_packed_thunk` -/

/-- The `CallImm` site at `site` (op `k` of function `f` the `MovRI x1`), its stub at `stub`
with `n` `mov` words, on the image. -/
structure A64CallImmAt (f k site stub n : Nat) (imm26 : BitVec 26) : Prop where
  hs : CodeAt textA site (wordsAt textA site 1)
  hdbl : decodeA64 ((fetch32 textA site).getD 0) = some (.branch true imm26)
  ht : brTarget site imm26.toInt = some stub
  hl : NoRelocIn relocsA site 4
  hstub : CodeAt textA stub (wordsAt textA stub n ++ wordsAt textA (stub + 4 * n) 1)
  hl2 : NoRelocIn relocsA stub (4 * n)
  hdec : (wordsAt textA stub n).map decodeA64 = (decodeAll (wordsAt textA stub n)).map some
  hrd : ∀ i ∈ decodeAll (wordsAt textA stub n), instRd i = some 1
  hv : movChainVal (decodeAll (wordsAt textA stub n)) = some (immA f k)
  hwb : (fetch32 textA (stub + 4 * n)).getD 0 &&& 0xFC000000#32 = 0x14000000#32
  hr : RelocAtA64 relocsA (stub + 4 * n) "beamrt_apply_mfa_packed_thunk"

theorem wordsAt_one (code : List Std.U8) (p : Nat) : wordsAt code p 1 = [(fetch32 code p).getD 0] := by
  simp [wordsAt]

theorem wordsAt_length (code : List Std.U8) (p n : Nat) : (wordsAt code p n).length = n := by
  simp [wordsAt]

theorem A64CallImmAt.run {f k site stub n : Nat} {imm26 : BitVec 26}
    (c : A64CallImmAt f k site stub n imm26) {s : A64St} (hpc : s.pc = site) :
    ∃ t, Spec.Mach.Star (a64LTSR textA relocsA) s [] t ∧ t.pc = externPc (stub + 4 * n) ∧
      t.x = Function.update (Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4))) 1 (immA f k) ∧
      t.sp = s.sp ∧ t.nzcv = s.nzcv ∧ t.mem = s.mem := by
  subst hpc
  have hs := c.hs; rw [wordsAt_one] at hs
  have hstub := c.hstub; rw [wordsAt_one] at hstub
  have := f0_a64_callImm_site (relocs := relocsA) hs c.hdbl c.ht c.hl hstub
    (by rw [wordsAt_length]; exact c.hl2) c.hdec c.hrd c.hv c.hwb
    (by rw [wordsAt_length]; exact c.hr)
  simpa [wordsAt_length] using this

/-! ## Yield: `bl stub; stub: (str xr, [sp, #off])*; mov x0, x28; b yield_thunk` -/

/-- A `Store src, [sp + off]` op (`sp` is register 31) as (src, off). -/
def storeSp : mach.MachOp → Option (Nat × Int)
  | .Store src base off => if base.val = 31 then some (src.val, off.val) else none
  | _ => none

/-- The spills of a stub: `n` words at `p`, read as `str` (`src`, `off` from the decoding). -/
def spillsAt (code : List Std.U8) (p n : Nat) : List A64Spill :=
  (wordsAt code p n).map fun w =>
    match decodeA64 w with
    | some (.ldStImm false false rt 31 off) => { word := w, src := rt, off := off }
    | _ => { word := w, src := 0, off := 0 }

/-- The `Yield` site at `site` (op `k` of function `f` its first `Store`), its stub at `stub`
with `n` spills, on the image; each spill is the run's `Store` at `[sp + off * 8]`. -/
structure A64YieldAt (f k site stub n : Nat) (imm26 : BitVec 26) : Prop where
  hs : CodeAt textA site (wordsAt textA site 1)
  hdbl : decodeA64 ((fetch32 textA site).getD 0) = some (.branch true imm26)
  ht : brTarget site imm26.toInt = some stub
  hl : NoRelocIn relocsA site 4
  hok : ∀ sp ∈ spillsAt textA stub n, sp.Ok
  hstub : CodeAt textA stub ((spillsAt textA stub n).map (·.word) ++ wordsAt textA (stub + 4 * n) 2)
  hl2 : NoRelocIn relocsA stub (4 * n + 4)
  hdmov : decodeA64 ((fetch32 textA (stub + 4 * n)).getD 0) = some (.logicReg 1 0 0 31 28 0)
  hwb : (fetch32 textA (stub + 4 * n + 4)).getD 0 &&& 0xFC000000#32 = 0x14000000#32
  hr : RelocAtA64 relocsA (stub + 4 * n + 4) "beamrt_yield_thunk"
  hops : (List.range n).map (fun i => (opA f (k + i)).bind storeSp) =
    (spillsAt textA stub n).map (fun sp => some (sp.src.toNat, (sp.off.toNat * 8 : Int)))

theorem spillsAt_length (code : List Std.U8) (p n : Nat) : (spillsAt code p n).length = n := by
  simp [spillsAt, wordsAt]

theorem A64YieldAt.run {f k site stub n : Nat} {imm26 : BitVec 26}
    (c : A64YieldAt f k site stub n imm26) {s : A64St} (hpc : s.pc = site) :
    ∃ t, Spec.Mach.Star (a64LTSR textA relocsA) s [] t ∧ t.pc = externPc (stub + 4 * n + 4) ∧
      t.x = Function.update (Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4))) 0 (s.x 28) ∧
      t.mem = a64SpillMem (Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4))) s.sp s.mem
        (spillsAt textA stub n) ∧
      t.sp = s.sp ∧ t.nzcv = s.nzcv := by
  subst hpc
  have hs := c.hs; rw [wordsAt_one] at hs
  have hstub : CodeAt textA stub ((spillsAt textA stub n).map (·.word) ++
      [(fetch32 textA (stub + 4 * n)).getD 0, (fetch32 textA (stub + 4 * n + 4)).getD 0]) := by
    have := c.hstub; simpa [wordsAt, List.range_succ, Nat.add_assoc] using this
  have := f0_a64_yield_site (relocs := relocsA) hs c.hdbl c.ht c.hl c.hok hstub
    (by rw [spillsAt_length]; exact c.hl2) c.hdmov c.hwb (by rw [spillsAt_length]; exact c.hr)
  simpa [spillsAt_length] using this

/-! ## Return: `b stub; stub: movz x0 …; ldr x30, [sp, #o]; add sp, sp, #n; ret` -/

/-- A `FrameExit n` op's frame size. -/
def frameExitSize : mach.MachOp → Option Nat
  | .FrameExit n => some n.val
  | _ => none

/-- The return site at `site` (op `k` of function `f` the `MovRI x0`, then `FrameExit` and
`Ret`), its stub at `stub` with `m` `mov` words, on the image; the stub pops the run's frame
size and reloads `x30` from the frame's top word. -/
structure A64ReturnAt (f k site stub m : Nat) (imm26 : BitVec 26) (o n : BitVec 12) : Prop where
  hs : CodeAt textA site (wordsAt textA site 1)
  hdb : decodeA64 ((fetch32 textA site).getD 0) = some (.branch false imm26)
  ht : brTarget site imm26.toInt = some stub
  hl : NoRelocIn relocsA site 4
  hstub : CodeAt textA stub (wordsAt textA stub m ++ wordsAt textA (stub + 4 * m) 3)
  hl2 : NoRelocIn relocsA stub (4 * m + 12)
  hdec : (wordsAt textA stub m).map decodeA64 = (decodeAll (wordsAt textA stub m)).map some
  hrd : ∀ i ∈ decodeAll (wordsAt textA stub m), instRd i = some 0
  hv : movChainVal (decodeAll (wordsAt textA stub m)) = some (immA f k)
  hdld : decodeA64 ((fetch32 textA (stub + 4 * m)).getD 0) = some (.ldStImm true false 30 31 o)
  hdadd : decodeA64 ((fetch32 textA (stub + 4 * m + 4)).getD 0) =
    some (.addSubImm false false false 31 31 n)
  hdret : decodeA64 ((fetch32 textA (stub + 4 * m + 8)).getD 0) = some .ret
  hframe : (opA f (k + 1)).bind frameExitSize = some n.toNat ∧ o.toNat * 8 + 8 = n.toNat

theorem A64ReturnAt.run {f k site stub m : Nat} {imm26 : BitVec 26} {o n : BitVec 12}
    (c : A64ReturnAt f k site stub m imm26 o n) {s : A64St} (hpc : s.pc = site) :
    ∃ t, Spec.Mach.Star (a64LTSR textA relocsA) s [] t ∧
      t.pc = (s.mem.read64 (s.sp + o.setWidth 64 * 8)).toNat ∧
      t.x = Function.update (Function.update s.x 0 (immA f k)) 30
        (s.mem.read64 (s.sp + o.setWidth 64 * 8)) ∧
      t.sp = s.sp + n.setWidth 64 ∧ t.mem = s.mem ∧ t.nzcv = s.nzcv := by
  subst hpc
  have hs := c.hs; rw [wordsAt_one] at hs
  have hstub : CodeAt textA stub (wordsAt textA stub m ++
      [(fetch32 textA (stub + 4 * m)).getD 0, (fetch32 textA (stub + 4 * m + 4)).getD 0,
       (fetch32 textA (stub + 4 * m + 8)).getD 0]) := by
    have := c.hstub; simpa [wordsAt, List.range_succ, Nat.add_assoc] using this
  exact f0_a64_return_site (relocs := relocsA) hs c.hdb c.ht c.hl hstub
    (by rw [wordsAt_length]; exact c.hl2) c.hdec c.hrd c.hv c.hdld c.hdadd c.hdret

/-! ## Reload after the yield (`STEP_SITES`): `ldr x0, [sp, #0]` -/

/-- A `Load dst, [sp + off]` op (`sp` is register 31) as (dst, off). -/
def loadSp : mach.MachOp → Option (Nat × Int)
  | .Load dst base off => if base.val = 31 then some (dst.val, off.val) else none
  | _ => none

/-! ## Every kind-7 / kind-1 op is covered -/

/-- The lemma instance of each `siteStepsF0A64` row (same order). -/
def siteLemmasA64 : List String := []

/-- Each row's ops are the ones its lemma speaks about: `MovRI x1` + `CallFunc` (callImm),
`Store`* + `MovRR x0 x28` + `CallRt Yield` (yield), `MovRI x0` + `FrameExit` + `Ret` (return),
`Load` (reload). -/
def rowShape : String → List mach.MachOp → Bool
  | "callImm", [.MovRI d _, .CallFunc _ _] => d.val == 1
  | "yield", ops => match ops.reverse with
    | .CallRt .Yield _ :: .MovRR d r :: sts =>
      d.val == 0 && r.val == 28 && sts.all (fun o => (storeSp o).isSome)
    | _ => false
  | "return", [.MovRI d _, .FrameExit _, .Ret] => d.val == 0
  | "reload", [.Load _ b _] => b.val == 31
  | _, _ => false

def lemmaKind (nm : String) : String :=
  if nm.startsWith "f0_a64_callImm" then "callImm"
  else if nm.startsWith "f0_a64_yield" then "yield"
  else if nm.startsWith "f0_a64_return" then "return"
  else "reload"

/-- `f0_ops_covered_a64` (kinds 7 and 1): every op of every such step of the F0 AArch64 run
falls under the lemma instance listed for its step, of the shape that lemma states. -/
theorem f0_ops_covered_a64_setup :
    siteStepsF0A64.length = siteLemmasA64.length ∧
    (List.zip siteStepsF0A64 siteLemmasA64).all (fun p =>
      rowShape (lemmaKind p.2)
        ((List.range p.1.2.2.1).filterMap fun i => opA p.1.1 (p.1.2.1 + i))) = true := by
  decide +kernel

/-! ## Fused pairs (`STEP_A64_PAIR`, kind 8) -/

/-- The AArch64 fused-pair steps of the F0 run as (function, first op, op count, address). -/
def pairStepsF0A64 : List (Nat × Nat × Nat × Nat) := []

theorem pairStepsF0A64_eq :
    ((List.range stepsF0A64.val.length).flatMap fun f =>
      ((stepsF0A64.val[f]!).val.filter (fun st => st.kind.val = 8)).map
        fun st => (f, st.first.val, st.count.val, funcOffsetsF0A64[f]! + st.off.val)) =
      pairStepsF0A64 := by
  decide +kernel

/-- A `CmpRI x0 0` + `Jcc Eq` pair at `pc` as `cbz x0` to `t`, the address of the `Jcc`'s label
(the step of the function whose first op is that `Label`). -/
def labelPc (f n : Nat) : Option Nat :=
  ((stepsF0A64.val[f]!).val.find? fun st => match opA f st.first.val with
    | some (.Label l) => l.val == n
    | _ => false).map fun st => funcOffsetsF0A64[f]! + st.off.val

def cmpJccEq : Option mach.MachOp → Option mach.MachOp → Option Nat
  | some (.CmpRI a imm), some (.Jcc .Eq l) => if a.val = 0 ∧ imm.val = 0 then some l.val else none
  | _, _ => none

/-- `cbz x0` at `pc` for ops `k`, `k + 1` of function `f`, to the `Jcc`'s label. -/
structure A64CbzAt (f k pc t : Nat) (imm19 : BitVec 19) : Prop where
  hc : CodeAt textA pc (wordsAt textA pc 1)
  hd : decodeA64 ((fetch32 textA pc).getD 0) = some (.cbz false 0 imm19)
  ht : brTarget pc imm19.toInt = some t
  hn : NoRelocIn relocsA pc 4
  hl : (cmpJccEq (opA f k) (opA f (k + 1))).bind (labelPc f) = some t

theorem A64CbzAt.run {f k pc t : Nat} {imm19 : BitVec 19} (c : A64CbzAt f k pc t imm19)
    {s : A64St} (hpc : s.pc = pc) :
    (s.x 0 = 0 → Spec.Mach.Star (a64LTSR textA relocsA) s [] { s with pc := t }) ∧
    (s.x 0 ≠ 0 → Spec.Mach.Star (a64LTSR textA relocsA) s [] { s with pc := s.pc + 4 }) := by
  have hc := c.hc; rw [wordsAt_one, ← hpc] at hc
  have hd := c.hd; rw [← hpc] at hd
  have ht := c.ht; rw [← hpc] at ht
  have hn := c.hn; rw [← hpc] at hn
  have h := f0_a64_cbz_site hn hc hd ht
  simpa [A64St.rz] using h

/-- `f0_ops_covered_a64` (kind 8): each fused-pair step of the run is one of the instances
above (`pairStepsF0A64_eq` lists them; the instances pin each step's ops). -/
def pairLemmasA64 : List String := []

theorem f0_ops_covered_a64_pairs : pairStepsF0A64.length = pairLemmasA64.length := by decide

end BeamcProofs.Top.F0.SiteWitnessDataA64

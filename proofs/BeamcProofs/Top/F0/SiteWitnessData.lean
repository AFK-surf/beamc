/-
**The F0 site lemmas on the image's bytes** (x86-64): `f0_x86_callImm_site`,
`f0_x86_cmp_site`, `f0_x86_yield_site` and `f0_x86_return_site`
(`Sim/MachToIsa/F0SiteWitness.lean`) instantiated at every `STEP_SITES` step of the F0 sample
(`f0_ops_covered_x86`), with every byte, immediate, displacement and spill read from the
certified image (`tablesF0`, `Top/F0/CompiledData.lean`) and the selected program (`stF0.mach`,
`Top/F0/RunData.lean`) and checked by the kernel, so a change of the encoder's output breaks the
build here instead of leaving a lemma about bytes the image no longer holds.

The site addresses are the function offset plus the `off` of the encoder step that holds the
site (`siteStepsF0`, checked against `stepsF0` / `funcOffsetsF0`); the stub addresses are the
targets the site's `rel32` resolves to (`x86Target`, decided).
-/
import BeamcProofs.Top.F0.CompiledData
import BeamcProofs.Top.F0.RunData
import BeamcProofs.Sim.MachToIsa.F0SiteWitness

namespace BeamcProofs.Top.F0.SiteWitnessData

open Aeneas Aeneas.Std beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Sim BeamcProofs.Sim.F0SiteWitness
open BeamcProofs.Top.F0.CompiledData BeamcProofs.Top.F0.RunData

/-! ## Reading bytes off the image -/

instance (relocs : List Reloc) (pc len : Nat) : Decidable (NoRelocIn relocs pc len) := by
  unfold NoRelocIn; infer_instance

/-- Bytes `bs` at `p` of `code`, from a decidable check of the slice. -/
theorem x86BytesAt_of_take {code bs : List Std.U8} {p : Nat}
    (h : (code.drop p).take bs.length = bs) (hp : p ≤ code.length) : X86BytesAt code p bs := by
  refine ⟨code.take p, (code.drop p).drop bs.length, ?_, by simp; omega⟩
  conv_lhs => rw [← List.take_append_drop p code, ← List.take_append_drop bs.length (code.drop p), h]
  simp [List.append_assoc]

/-- The little-endian 32-bit field at `p` (0 past the end). -/
def rel32At (code : List Std.U8) (p : Nat) : BitVec 32 :=
  (code.getD (p + 3) 0#u8).bv ++ (code.getD (p + 2) 0#u8).bv ++ (code.getD (p + 1) 0#u8).bv ++
    (code.getD p 0#u8).bv

/-- The byte at `p` (0 past the end). -/
abbrev byteAt (code : List Std.U8) (p : Nat) : Std.U8 := code.getD p 0#u8

/-- The immediate of a `MovRI` op. -/
def movRIImm : mach.MachOp → Option (BitVec 64)
  | .MovRI _ v => some v.bv
  | _ => none

/-- The `k`-th op of the `f`-th selected function of the x86-64 run. -/
def opF0 (f k : Nat) : Option mach.MachOp :=
  (stF0.mach.functions.val[f]?).bind (·.ops.val[k]?)

abbrev textF0 : List Std.U8 := tablesF0.text
abbrev relocsTF0 : List Reloc := tablesF0.relocs

/-! ## Which step each site is -/

/-- The x86-64 setup-site steps (`STEP_SITES`) of the F0 run as (function, first op, op count,
site address): the address is the function offset plus the step's `off`. -/
def siteStepsF0 : List (Nat × Nat × Nat × Nat) :=
  [(1, 6, 2, 27), (1, 8, 1, 32), (1, 14, 2, 45), (1, 18, 3, 52),
   (2, 8, 2, 83), (2, 10, 1, 88), (2, 16, 3, 101), (2, 22, 3, 112)]

/-- `siteStepsF0` is exactly the run's `STEP_SITES` steps, at the run's addresses. -/
theorem siteStepsF0_eq :
    ((List.range stepsF0.val.length).flatMap fun f =>
      ((stepsF0.val[f]!).val.filter (·.kind.val = 1)).map fun st =>
        (f, st.first.val, st.count.val, funcOffsetsF0[f]! + st.off.val)) = siteStepsF0 := by
  decide +kernel

/-! ## CallImm: `call stub; stub: movabs rsi, imm; jmp apply_mfa_packed_thunk` -/

/-- The `CallImm` site at `site` with its stub at `stub`, on the image: the site's `call`, the
stub's `movabs rsi` with the image's immediate bytes, the `jmp` whose field is the relocation
to the thunk; the immediate is the run's `MovRI` value of op `k` of function `f`. -/
structure X86CallImmAt (f k site stub : Nat) : Prop where
  hs : X86BytesAt textF0 site (call32Bytes (rel32At textF0 (site + 1)))
  ht : x86Target site 5 (rel32At textF0 (site + 1)) = some stub
  hl : NoRelocIn relocsTF0 site 5
  hl2 : NoRelocIn relocsTF0 stub 10
  hstub : X86BytesAt textF0 stub
    (movabsRsiBytes (byteAt textF0 (stub + 2)) (byteAt textF0 (stub + 3)) (byteAt textF0 (stub + 4))
      (byteAt textF0 (stub + 5)) (byteAt textF0 (stub + 6)) (byteAt textF0 (stub + 7))
      (byteAt textF0 (stub + 8)) (byteAt textF0 (stub + 9)) ++
      jmp32Bytes (rel32At textF0 (stub + 11)))
  hr : RelocAtX86 relocsTF0 (stub + 10 + 1) "beamrt_apply_mfa_packed_thunk"
  himm : (opF0 f k).bind movRIImm = some (le64val (byteAt textF0 (stub + 2))
    (byteAt textF0 (stub + 3)) (byteAt textF0 (stub + 4)) (byteAt textF0 (stub + 5))
    (byteAt textF0 (stub + 6)) (byteAt textF0 (stub + 7)) (byteAt textF0 (stub + 8))
    (byteAt textF0 (stub + 9)))

/-- The immediate of op `k` of function `f` (`0` when it is not a `MovRI`). -/
def immF0 (f k : Nat) : BitVec 64 := ((opF0 f k).bind movRIImm).getD 0

theorem X86CallImmAt.run {f k site stub : Nat} (c : X86CallImmAt f k site stub) {s : X86St}
    (hpc : s.pc = site) :
    ∃ t, Spec.Mach.Star (x86LTSR textF0 relocsTF0) s [] t ∧ t.pc = externPc (stub + 10 + 1) ∧
      t.r = Function.update (Function.update s.r 4 (s.r 4 - 8)) 6 (immF0 f k) ∧
      t.mem = s.mem.write64 (s.r 4 - 8) (BitVec.ofNat 64 (s.pc + 5)) ∧ t.flags = s.flags := by
  subst hpc
  have hi : immF0 f k = le64val (byteAt textF0 (stub + 2)) (byteAt textF0 (stub + 3))
      (byteAt textF0 (stub + 4)) (byteAt textF0 (stub + 5)) (byteAt textF0 (stub + 6))
      (byteAt textF0 (stub + 7)) (byteAt textF0 (stub + 8)) (byteAt textF0 (stub + 9)) := by
    simp [immF0, c.himm]
  rw [hi]
  exact f0_x86_callImm_site c.hs c.ht c.hl c.hl2 c.hstub c.hr

/-- Byte checks on the image are decided by the kernel. -/
macro "f0_bytes" : tactic =>
  `(tactic| exact x86BytesAt_of_take (by decide +kernel) (by decide +kernel))

/-- The `k`-th relocation of the image, checked by the kernel to be `X86PcRel32` to `S` with
addend −4 at `off`. -/
macro "f0_reloc " k:num : tactic =>
  `(tactic| exact ⟨relocsTF0[$k]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩)

theorem f0_x86_callImm_fn1 : X86CallImmAt 1 6 27 368 where
  hs := by f0_bytes
  ht := by decide +kernel
  hl := by decide +kernel
  hl2 := by decide +kernel
  hstub := by f0_bytes
  hr := by f0_reloc 1
  himm := by decide +kernel

theorem f0_x86_callImm_fn2 : X86CallImmAt 2 8 83 385 where
  hs := by f0_bytes
  ht := by decide +kernel
  hl := by decide +kernel
  hl2 := by decide +kernel
  hstub := by f0_bytes
  hr := by f0_reloc 2
  himm := by decide +kernel

/-- The two CallImm stubs load different MFAs (`fn1`: `0x1_0022_0019`, `fn2`: `0x2_0022_0019`),
both the run's. -/
example : immF0 1 6 = 0x100220019 ∧ immF0 2 8 = 0x200220019 := by decide +kernel

/-! ## Yield: `call stub; stub: (mov [rsp + off], r)*; mov rdi, r15; jmp yield_thunk` -/

/-- A `Store src, [rsp + off]` op as (src, off) (`rsp` is register 4). -/
def storeRsp : mach.MachOp → Option (Nat × Int)
  | .Store src base off => if base.val = 4 then some (src.val, off.val) else none
  | _ => none

/-- The `Yield` site at `site` (op `k` of function `f` the first of its `Store`s, then
`MovRR rdi r15` + `CallRt Yield`) with its stub at `stub`, on the image; each spill is a
`Store` op of the run at `[rsp + off]`, at `[rsp + off + 8]` in the stub (after the `call`). -/
structure X86YieldAt (f k site stub : Nat) (sps : List X86Spill) : Prop where
  hs : X86BytesAt textF0 site (call32Bytes (rel32At textF0 (site + 1)))
  ht : x86Target site 5 (rel32At textF0 (site + 1)) = some stub
  hl : NoRelocIn relocsTF0 site 5
  hok : ∀ sp ∈ sps, sp.Ok
  hl2 : NoRelocIn relocsTF0 stub ((spillBytes sps).length + 3)
  hstub : X86BytesAt textF0 stub (spillBytes sps ++ movRdiR15Bytes ++
    jmp32Bytes (rel32At textF0 (stub + (spillBytes sps).length + 3 + 1)))
  hr : RelocAtX86 relocsTF0 (stub + (spillBytes sps).length + 3 + 1) "beamrt_yield_thunk"
  hops : (List.range sps.length).map (fun i => (opF0 f (k + i)).bind storeRsp) =
    sps.map (fun sp => some (sp.src.toNat, sp.off.toInt - 8))

theorem X86YieldAt.run {f k site stub : Nat} {sps : List X86Spill} (c : X86YieldAt f k site stub sps)
    {s : X86St} (hpc : s.pc = site) :
    ∃ t, Spec.Mach.Star (x86LTSR textF0 relocsTF0) s [] t ∧
      t.pc = externPc (stub + (spillBytes sps).length + 3 + 1) ∧
      t.r = Function.update (Function.update s.r 4 (s.r 4 - 8)) 7 (s.r 15) ∧
      t.mem = spillMem (Function.update s.r 4 (s.r 4 - 8))
        (s.mem.write64 (s.r 4 - 8) (BitVec.ofNat 64 (s.pc + 5))) sps ∧ t.flags = s.flags := by
  subst hpc
  exact f0_x86_yield_site c.hs c.ht c.hok c.hl c.hl2 c.hstub c.hr

/-- `module_info/0`'s yield: no spill. -/
theorem f0_x86_yield_fn1 : X86YieldAt 1 14 45 346 [] where
  hs := by f0_bytes
  ht := by decide +kernel
  hl := by decide +kernel
  hok := by simp
  hl2 := by decide +kernel
  hstub := by f0_bytes
  hr := by f0_reloc 0
  hops := rfl

/-- The spill of `module_info/1`'s yield (op 16, `Store r0 [rsp + 0]`): `mov [rsp + 8], rax`. -/
def spillFn2 : X86Spill := { bytes := (textF0.drop 341).take 5, src := 0, off := 8 }

/-- `module_info/1`'s yield: the stub stores `r0` first, then falls into `module_info/0`'s
`mov rdi, r15; jmp` (the stubs share the tail). -/
theorem f0_x86_yield_fn2 : X86YieldAt 2 16 101 341 [spillFn2] where
  hs := by f0_bytes
  ht := by decide +kernel
  hl := by decide +kernel
  hok := by simp only [List.mem_singleton, forall_eq]; decide +kernel
  hl2 := by decide +kernel
  hstub := by f0_bytes
  hr := by f0_reloc 0
  hops := by decide +kernel

/-! ## Cmp: `test rax, rax` for `CmpRI r0, 0` -/

/-- A `CmpRI r, imm` op as (r, imm). -/
def cmpRI : mach.MachOp → Option (Nat × Int)
  | .CmpRI r v => some (r.val, v.val)
  | _ => none

/-- The cmp site at `site` (op `k` of function `f`, `CmpRI r0 0`) on the image: `test rax, rax`,
no byte of it relocated. -/
structure X86CmpAt (f k site : Nat) : Prop where
  hb : X86BytesAt textF0 site testRaxBytes
  hl : NoRelocIn relocsTF0 site 3
  hop : (opF0 f k).bind cmpRI = some (0, 0)

theorem X86CmpAt.run {f k site : Nat} (c : X86CmpAt f k site) {s : X86St} (hpc : s.pc = site) :
    Spec.Mach.Star (x86LTSR textF0 relocsTF0) s []
      ({ s with flags := x86SubFlags (s.r 0) 0 }.adv 3) := by
  subst hpc
  exact f0_x86_cmp_site c.hb c.hl

theorem f0_x86_cmp_fn1 : X86CmpAt 1 8 32 where
  hb := by f0_bytes
  hl := by decide +kernel
  hop := by decide +kernel

theorem f0_x86_cmp_fn2 : X86CmpAt 2 10 88 where
  hb := by f0_bytes
  hl := by decide +kernel
  hop := by decide +kernel

/-! ## Return: `jmp stub; stub: mov eax, 19; add rsp, 8; ret` -/

/-- The return site at `site` (op `k` of function `f` the `MovRI r0 19`, then `FrameExit 8` and
`Ret`, checked in `f0_ops_covered_x86`) with its stub at `stub`, on the image; no byte of the site
or the stub is relocated. -/
structure X86ReturnAt (f k site stub : Nat) : Prop where
  hs : X86BytesAt textF0 site (jmp32Bytes (rel32At textF0 (site + 1)))
  ht : x86Target site 5 (rel32At textF0 (site + 1)) = some stub
  hl : NoRelocIn relocsTF0 site 5
  hl2 : NoRelocIn relocsTF0 stub 10
  hstub : X86BytesAt textF0 stub (movEax19Bytes ++ frameExitBytes 8 0 ++ retBytes)

theorem X86ReturnAt.run {f k site stub : Nat} (c : X86ReturnAt f k site stub) {s : X86St}
    (hpc : s.pc = site) :
    ∃ t, Spec.Mach.Star (x86LTSR textF0 relocsTF0) s [] t ∧
      t.pc = (s.mem.read64 (s.r 4 + 8)).toNat ∧ t.r 0 = 19 ∧ t.r 4 = s.r 4 + 8 + 8 ∧
      (∀ k, k ≠ 0 → k ≠ 4 → t.r k = s.r k) ∧ t.mem = s.mem := by
  subst hpc
  exact f0_x86_return_site c.hs c.ht c.hl c.hl2 c.hstub

/-- Both functions return through the one stub at 356. -/
theorem f0_x86_return_fn1 : X86ReturnAt 1 18 52 356 where
  hs := by f0_bytes
  ht := by decide +kernel
  hl := by decide +kernel
  hl2 := by decide +kernel
  hstub := by f0_bytes

theorem f0_x86_return_fn2 : X86ReturnAt 2 22 112 356 where
  hs := by f0_bytes
  ht := by decide +kernel
  hl := by decide +kernel
  hl2 := by decide +kernel
  hstub := by f0_bytes

/-! ## Every `STEP_SITES` op is covered -/

/-- The lemma instance of each `siteStepsF0` row (same order). -/
def siteLemmasX86 : List String :=
  ["f0_x86_callImm_fn1", "f0_x86_cmp_fn1", "f0_x86_yield_fn1", "f0_x86_return_fn1",
   "f0_x86_callImm_fn2", "f0_x86_cmp_fn2", "f0_x86_yield_fn2", "f0_x86_return_fn2"]

/-- Each row's ops are the ones its lemma speaks about: `MovRI rsi` + `CallFunc` (callImm),
`CmpRI r0 0` (cmp), `Store [rsp + _]`* + `MovRR rdi r15` + `CallRt Yield` (yield),
`MovRI r0 19` + `FrameExit 8` + `Ret` (return: the stub's `mov eax, 19` / `add rsp, 8`). -/
def rowShapeX86 : String → List mach.MachOp → Bool
  | "callImm", [.MovRI d _, .CallFunc _ _] => d.val == 6
  | "cmp", [.CmpRI r v] => r.val == 0 && v.val == 0
  | "yield", ops => match ops.reverse with
    | .CallRt .Yield _ :: .MovRR d r :: sts =>
      d.val == 7 && r.val == 15 && sts.all (fun o => (storeRsp o).isSome)
    | _ => false
  | "return", [.MovRI d v, .FrameExit n, .Ret] => d.val == 0 && v.val == 19 && n.val == 8
  | _, _ => false

def lemmaKindX86 (nm : String) : String :=
  if nm.startsWith "f0_x86_callImm" then "callImm"
  else if nm.startsWith "f0_x86_cmp" then "cmp"
  else if nm.startsWith "f0_x86_yield" then "yield"
  else "return"

/-- `f0_ops_covered_x86`: every op of every `STEP_SITES` step of the F0 x86-64 run falls under
the lemma instance listed for its step, of the shape that lemma states; with `siteStepsF0_eq`
the steps are all the run's. -/
theorem f0_ops_covered_x86 :
    siteStepsF0.length = siteLemmasX86.length ∧
    (List.zip siteStepsF0 siteLemmasX86).all (fun p =>
      rowShapeX86 (lemmaKindX86 p.2)
        ((List.range p.1.2.2.1).filterMap fun i => opF0 p.1.1 (p.1.2.1 + i))) = true := by
  decide +kernel

end BeamcProofs.Top.F0.SiteWitnessData

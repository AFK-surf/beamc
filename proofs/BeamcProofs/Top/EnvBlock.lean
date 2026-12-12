/-
`ENCODE-ENV` (workflow E, E5): what the image holds at an env-reading data op (`EnvEffectOp`:
`DivRem`, `FloatNeg`, `PrimDesc`, `LeaSym`), per ISA. `BackendParts.encodedEnvOps` asks for
`envBlock prog img.text img.relocs (opAddr i k) op` at each such op.

* `DivRem`, `FloatNeg`: the bytes implement the op under the target's configuration (`env.div`,
  `env.fneg`).
* `PrimDesc d l`: the bytes are the id move with the id field the image holds, and they implement
  the op when `env.prims l` is that id. That the id names the descriptor's row of the emitted
  primitive table (`check_prim`) is proved with it (`verify_encoded_layout_primDesc`) but not part
  of the field: nothing downstream reads it yet.
* `LeaSym`: the `lea` (x86-64, a literal) / `adrp`+`add` (AArch64, every symbol) with its displacement fields relocated to the
  literal's symbol (`sym_ref_name`). That the linker writes the symbol's address (`env.syms`) is
  the `TCB-LINK` premise row (owner A), not part of this field.
* x86-64 `LeaSym` of `XEntry` / `XRet` is not covered (`x86EnvBlock` is `True` there): its target is the validator's
  walk state (`xentries` / `xret`), row `ENCODE-ENV-XSYM` (x86-64 only; AArch64's `LeaSym` goes
  through relocations for every symbol and is proved, `verify_encoded_layout_leaSym_a64`).

The theorems that give `envBlock` (`Sim/MachToIsa/VerifyEnvBlock.lean`) also assume the step shape
the certified build checks (#1323; row `ENCODE-ENV-BIND`) and the register classes
`X86EnvRegs` / `A64EnvRegs` (row `ENCODE-ENV-REGCLASS`).
-/
import BeamcProofs.Sim.MachToIsa.ExternReloc
import BeamcProofs.Sim.MachToIsa.X86BlockSym
import BeamcProofs.Sim.MachToIsa.X86BlockDivRem
import BeamcProofs.Sim.MachToIsa.X86BlockFloatNeg
import BeamcProofs.Sim.MachToIsa.A64BlockSym
import BeamcProofs.Sim.MachToIsa.A64BlockFloatNeg
import BeamcCore.Verify.FunsExternal

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.A64 BeamcProofs.Spec.Mach

open Classical in
/-- The symbol name the validator gives a relocation of `sym` (`sym_ref_name`; `""` where
it fails, which `expect_x86` rejects). -/
noncomputable def symRefName (prog : BeamcCore.Mach.mach.PhysMachProgram) (sym : mach.SymRef) : String :=
  if h : ∃ s, encode.sym_ref_name prog sym = ok s then Classical.choose h else ""

theorem symRefName_eq {prog : BeamcCore.Mach.mach.PhysMachProgram} {sym : mach.SymRef} {s : String}
    (h : encode.sym_ref_name prog sym = ok s) : symRefName prog sym = s := by
  have he : ∃ s, encode.sym_ref_name prog sym = ok s := ⟨s, h⟩
  unfold symRefName
  split
  · rename_i hh
    exact (Result.ok_injective (h.symm.trans (Classical.choose_spec hh))).symm
  · exact absurd he ‹_›

/-- An x86-64 data relocation (`X86Pc32`, addend −4) to `S` at field `off`, as `claim_reloc`
checks for a `SymLit`. -/
def RelocAtX86Pc32 (relocs : List Reloc) (off : Nat) (S : String) : Prop :=
  ∃ r ∈ relocs, r.offset.val = off ∧ r.symbol = S ∧ r.kind = .X86Pc32 ∧ r.addend.val = -4

/-- An AArch64 `adrp` page relocation (`AArch64AdrpPage21`, addend 0) to `S` at the instruction
`off`. -/
def RelocAtA64Page (relocs : List Reloc) (off : Nat) (S : String) : Prop :=
  ∃ r ∈ relocs, r.offset.val = off ∧ r.symbol = S ∧ r.kind = .AArch64AdrpPage21 ∧ r.addend.val = 0

/-- An AArch64 `add` low-12 relocation (`AArch64AddLo12`, addend 0) to `S` at the instruction
`off`. -/
def RelocAtA64Lo12 (relocs : List Reloc) (off : Nat) (S : String) : Prop :=
  ∃ r ∈ relocs, r.offset.val = off ∧ r.symbol = S ∧ r.kind = .AArch64AddLo12 ∧ r.addend.val = 0

end BeamcProofs.Sim

namespace BeamcProofs.Top

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.A64 BeamcProofs.Spec.Mach BeamcProofs.Sim

/-- **`ENCODE-ENV` on x86-64**: what the image holds at an env-reading data op at `pc`. -/
noncomputable def x86EnvBlock (prog : BeamcCore.Mach.mach.PhysMachProgram) (code : List Std.U8)
    (relocs : List Reloc) (pc : Nat) : beamc_core.mach.MachOp → Prop
  | .DivRem rem => ∃ bs, X86BytesAt code pc bs ∧ BlockX86 bs (effOp (.DivRem rem))
      (fun m => EffPre (.DivRem rem) m ∧ m.env.div = some ⟨10, 11, true⟩)
  | .FloatNeg d s => ∃ bs, X86BytesAt code pc bs ∧ BlockX86 bs (effOp (.FloatNeg d s))
      (fun m => EffPre (.FloatNeg d s) m ∧ m.env.fneg = some ⟨some 47⟩)
  | .PrimDesc d l => ∃ id : BitVec 32, X86BytesAt code pc (primIdBytes d id) ∧
      BlockX86 (primIdBytes d id) (effOp (.PrimDesc d l))
        (fun m => EffPre (.PrimDesc d l) m ∧ m.env.prims l = id.setWidth 64)
  | .LeaSym d (.Literal n) => ∃ disp, X86BytesAt code pc (leaRipBytes d disp) ∧
      RelocAtX86Pc32 relocs (pc + 3) (symRefName prog (.Literal n))
  -- `LeaSym` of `XEntry` / `XRet`: row `ENCODE-ENV-XSYM` (the target is the validator's walk
  -- state `xentries` / `xret`, a `Sym` field and no relocation).
  | .LeaSym _ (.XEntry _) => True
  | .LeaSym _ .XRet => True
  | _ => True

/-- **`ENCODE-ENV` on AArch64**: what the image holds at an env-reading data op at `pc`. -/
noncomputable def a64EnvBlock (prog : BeamcCore.Mach.mach.PhysMachProgram) (code : List Std.U8)
    (relocs : List Reloc) (pc : Nat) : beamc_core.mach.MachOp → Prop
  | .DivRem rem => ∃ ws, CodeAt code pc ws ∧ BlockA64 ws (effOp (.DivRem rem))
      (fun m => EffPre (.DivRem rem) m ∧ m.env.div = some ⟨17, 15, false⟩)
  | .FloatNeg d s => ∃ ws, CodeAt code pc ws ∧ BlockA64 ws (effOp (.FloatNeg d s))
      (fun m => EffPre (.FloatNeg d s) m ∧ m.env.fneg = some ⟨none⟩)
  | .PrimDesc d l => ∃ (lo hi : BitVec 16) (wide : Bool) (ws : List (BitVec 32)), CodeAt code pc ws ∧
      ws.map decodeA64 = (a64PrimInsts (d.bv.setWidth 5) lo hi wide).map some ∧
      BlockA64 ws (effOp (.PrimDesc d l))
        (fun m => EffPre (.PrimDesc d l) m ∧ m.env.prims l = a64PrimId lo hi wide)
  | .LeaSym d sym => ∃ (lo : BitVec 2) (hi : BitVec 19) (imm12 : BitVec 12) (w1 w2 : BitVec 32),
      CodeAt code pc [w1, w2] ∧ decodeA64 w1 = some (.adr true (d.bv.setWidth 5) lo hi) ∧
      decodeA64 w2 = some (.addSubImm false false false (d.bv.setWidth 5) (d.bv.setWidth 5) imm12) ∧
      RelocAtA64Page relocs pc (symRefName prog sym) ∧
      RelocAtA64Lo12 relocs (pc + 4) (symRefName prog sym)
  | _ => True

end BeamcProofs.Top

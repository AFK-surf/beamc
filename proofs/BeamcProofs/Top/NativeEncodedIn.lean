import BeamcProofs.EncodeVerifyFacts
import BeamcProofs.Sim.MachToIsa.LocalLayout
import BeamcProofs.Sim.MachToIsa.StepEncodedOp
import BeamcProofs.Sim.MachToIsa.ExternReloc
import BeamcProofs.Sim.MachToIsa.X86BlockSym
import BeamcProofs.Top.Obligations
import BeamcProofs.Top.EnvBlock

/-!
# The strengthened encoding facts `nativeMachEv` reads (narrow scope: `NarrowKinds`)

`EncodeVerify.EncodedFacts` (#1278) gives, for a kind-0 step, `x86BlockAt` / `a64BlockAt`: the
op's effect is reached by *some* run of its bytes (`BlockX86`). The native ⇒ `MachEv` direction
needs the native run to be *forced* through the block: every step inside the block's bytes and
the only one from its state (`BlockInX86` / `BlockInA64`, `RunWithin`), the pinned debit encoded
exactly (`X86DebitEncoding`), local branches decoded to their label addresses, and fall-through
addresses contiguous. That is the shape of `X86LocalLayout` / `A64LocalLayout` (B3), which
`x86_local_machEv` / `a64_local_machEv` (`MachEvLocal.lean`) take.

V5's ruling (12-12 05:06, (a)+(b)): Front B proves the In versions of the block lemmas and the
`Jmp` / `Jcc` branch decoding (target = `lpc`); V1b adds E7' (debit encoding) and updates
`EncodedFacts`. Until those land, `nativeMachEv`'s proof takes the statements below as named
hypotheses (`ENC-IN-X86`, `ENC-IN-A64` in the tsv comment rows), to be replaced by V1b's theorem.

**Narrow scope (`NarrowKinds`).** Every step covers one op (`count = 1`); with E1 (`StepsCover`
from 0) step `j` of function `i` is op `j`, so `stepAddr addrs i` (`encAddr`, with the text end past the last op) is the op address function the
local layout is stated over. A64 narrow steps never defer a move (`pending = none`). The local
layout constrains only the local ops (`LocalStraight`, labels, `Jmp` / `Jcc`); PRIM / RT /
GROW_CALL steps (call and grow sequences leaving the block) get a site clause, added with the
call / grow edges (milestone 2).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim BeamcProofs.EncodeVerify

/-- The step kinds of the narrow certified build (V5 / V1b, 12-12 05:27): `OP = 0`,
`PRIM = 2`, `RT = 4`, `GROW_CALL = 9` (`encode::verify::STEP_GROW_CALL`, per-op stack growth;
not the shared a64 stub `STEP_GROW = 5`), nothing outlined. Not a premise: V1b's
`verify_certified_narrowKinds` (12-13 18:00) gives it from `verify_encoded_layout_certified … = ok`,
together with `verify_encoded_layout … = ok`. -/
def NarrowKinds (w : encode.EncodeWitness) : Prop :=
  ∀ (i j : Nat) (st : EncStep), (fnSteps w.steps i)[j]? = some st →
    st.kind.val = 0 ∨ st.kind.val = 2 ∨ st.kind.val = 4 ∨ st.kind.val = 9

/-! ## Site clause: the non-local ops (V5 12-12 06:08)

The local layout speaks only of the local ops. Every other op (`FrameEnter`, `FrameExit`, `Ret`,
`Trap`, the calls and tail jumps, the runtime calls and grow sequences, the env ops) gets its
bytes from the encoder's own `emit_op`, run with the function's saved-CSR mask (the state the
verifier threads from the function's `FrameEnter`), up to the fields the linker or the function
layout fills in: a direct call's `rel32` resolves to the callee's text offset, every relocation
the emitter requests is in the image at its field, and no other relocation touches the op's
bytes. Source: `verify_encoded_layout` replays `emit_op` op by op (Front B, E3-In). -/

/-- The x86-64 op emitter's state at an op of a function whose prologue saved `mask`. -/
def x86OpsStateMask (mask : Std.U8) : encode.x86_64.OpsState :=
  { x86OpsState0 with saved_csr_mask := mask }

/-- Byte `k` of the emitted buffer lies in a 4-byte field the image fills in later. -/
def X86InField (fields : List Nat) (k : Nat) : Prop := ∃ p ∈ fields, p ≤ k ∧ k < p + 4

/-- The linker symbol of a `SymLit` reference (Front B, E5b: `sym_ref_name prog sym`). -/
noncomputable abbrev x86SymLitName : mach.PhysMachProgram → mach.SymRef → String := symRefName

/-- An x86-64 data relocation (`X86Pc32`, addend −4) to `S` at field `off`, as `claim_reloc`
checks for a `SymLit`. -/
def RelocAtX86Pc32 (relocs : List Reloc) (off : Nat) (S : String) : Prop :=
  ∃ r ∈ relocs, r.offset.val = off ∧ r.symbol = S ∧ r.kind = .X86Pc32 ∧ r.addend.val = -4

/-- The field offset of an x86-64 relocation request. -/
def x86ReqPos : encode.x86_64.RelocReq → Nat
  | .RtCall p _ => p.val
  | .GrowStack p => p.val
  | .SymLit p _ => p.val

/-- **`SITE-X86`**: the bytes at `addr` are op `op`'s emitted bytes under mask `mask`, with the
fields resolved (`field_func`, `claim_reloc`): a fixup to a native thunk is an `X86PcRel32`
relocation to the thunk's symbol, any other fixup's `rel32` reaches `funcAddr g` (function `g`'s
text offset); the emitter's relocation requests are `SymLit` data relocations (`expect_x86`
rejects inline runtime relocations); no relocation touches the op's other bytes. -/
def X86SiteAt (prog : mach.PhysMachProgram) (code : List Std.U8) (relocs : List Reloc)
    (funcAddr : Nat → Nat) (addr : Nat) (op : mach.MachOp) (mask : Std.U8) : Prop :=
  ∃ r, encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask mask) (oneOp op) 0#usize 0#u32
      = .ok r ∧
    let bs := r.2.1.buf.val
    let fixPos := r.2.2.func_fixups.val.map (fun x => x.pos.val)
    let relPos := r.2.2.relocs.val.map x86ReqPos
    let symPos := r.2.2.sym_fixups.val.map (fun x => x.1.val)
    addr + bs.length ≤ code.length ∧
    (∀ k < bs.length, ¬ X86InField (fixPos ++ relPos ++ symPos) k → code[addr + k]? = bs[k]?) ∧
    (∀ x ∈ r.2.2.func_fixups.val,
      (∀ S, abi_names.native_thunk.thunk_symbol x.func = .ok (some S) →
        RelocAtX86 relocs (addr + x.pos.val) S) ∧
      (abi_names.native_thunk.thunk_symbol x.func = .ok none →
        ∃ d : BitVec 32, X86BytesAt code (addr + x.pos.val) (le32 d) ∧
          x86Target (addr + x.pos.val) 4 d = some (funcAddr x.func.val))) ∧
    (∀ q ∈ r.2.2.relocs.val, ∃ p sym, q = .SymLit p sym ∧
      RelocAtX86Pc32 relocs (addr + p.val) (x86SymLitName prog sym)) ∧
    (∀ k < bs.length, ¬ X86InField (fixPos ++ relPos) k → ∀ rr ∈ relocs, rr.offset.val ≠ addr + k)

/-! ## Site clause, AArch64 (`SITE-A64`, for B3)

As `X86SiteAt`, on 32-bit words: the emitter's words at `addr`, except the words of its function
fixups (`bl` / `b` with a 26-bit offset, `field_func`). A relocated word (`SymPage` / `SymLo12`,
`field_reloc`) is the emitted word itself (the linker's addend is the relocation's); the relocation
is in the image at it. A function fixup is either a thunk call (`AArch64Call26` relocation to the
thunk's symbol, the emitted word) or a `bl` / `b` whose opcode bits are the emitted ones and whose
target reaches `funcAddr g`, directly or through one branch-island veneer (`follow`). -/

/-- The AArch64 op emitter's state at an op of a function whose prologue saved `mask`. -/
def a64OpsStateMask (mask : Std.U8) : encode.aarch64.OpsState :=
  { a64OpsState0 with saved_csr_mask := mask }

/-- The 32-bit word `w` at byte `p` (little-endian). -/
def A64WordAt (code : List Std.U8) (p : Nat) (w : BitVec 32) : Prop := X86BytesAt code p (le32 w)

/-- The field offset of an AArch64 relocation request. -/
def a64ReqPos : encode.aarch64.RelocReq → Nat
  | .RtCall p _ => p.val
  | .GrowStack p => p.val
  | .SymPage p _ => p.val
  | .SymLo12 p _ => p.val

/-- The words of a branch-island veneer (`adr x16, 0; ldrsw x17, [x16, #16]; add x16, x16, x17;
br x16`, `verify/a64.rs` `follow`). -/
def a64VeneerWords : List (BitVec 32) := [0x10000010#32, 0xB9801211#32, 0x8B110210#32, 0xD61F0200#32]

/-- A 26-bit branch at `p` (word `w`) reaches `t`: its target, or the target of the veneer there. -/
def A64Reaches26 (code : List Std.U8) (p : Nat) (w : BitVec 32) (t : Nat) : Prop :=
  let tgt : Int := p + 4 * (w.setWidth 26).toInt
  tgt = t ∨ ∃ (v : Nat) (d : BitVec 32), tgt = v ∧ X86BytesAt code v ((a64VeneerWords ++ [d]).flatMap le32) ∧
    (v : Int) + d.toInt = t

/-- **`SITE-A64`**: the bytes at `addr` are op `op`'s emitted words under mask `mask`, the function
fixups resolved (`field_func`), the relocations in the image (`claim_reloc`), no other relocation on
the op's words. -/
def A64SiteAt (prog : mach.PhysMachProgram) (code : List Std.U8) (relocs : List Reloc)
    (funcAddr : Nat → Nat) (addr : Nat) (op : mach.MachOp) (mask : Std.U8) : Prop :=
  ∃ r, encode.aarch64.emit_op ⟨alloc.vec.Vec.new _⟩ (a64OpsStateMask mask) (oneOp op) 0#usize 0#u32
      = .ok r ∧
    let bs := r.2.1.buf.val
    let fixPos := r.2.2.func_fixups.val.map (fun x => x.pos.val)
    addr + bs.length ≤ code.length ∧
    (∀ k < bs.length, (∀ p ∈ fixPos, ¬ (p ≤ k ∧ k < p + 4)) → code[addr + k]? = bs[k]?) ∧
    (∀ x ∈ r.2.2.func_fixups.val, ∃ we w : BitVec 32,
      X86BytesAt bs x.pos.val (le32 we) ∧ A64WordAt code (addr + x.pos.val) w ∧
      ((∀ S, abi_names.native_thunk.thunk_symbol x.func = .ok (some S) →
        w = we ∧ RelocAtA64 relocs (addr + x.pos.val) S) ∧
      (abi_names.native_thunk.thunk_symbol x.func = .ok none →
        w &&& 0xFC000000#32 = we &&& 0xFC000000#32 ∧
        A64Reaches26 code (addr + x.pos.val) w (funcAddr x.func.val)))) ∧
    (∀ q ∈ r.2.2.relocs.val,
      (∃ p sym, q = .SymPage p sym ∧ ∃ rr ∈ relocs, rr.offset.val = addr + p.val ∧
        rr.symbol = x86SymLitName prog sym ∧ rr.kind = .AArch64AdrpPage21 ∧ rr.addend.val = 0) ∨
      (∃ p sym, q = .SymLo12 p sym ∧ ∃ rr ∈ relocs, rr.offset.val = addr + p.val ∧
        rr.symbol = x86SymLitName prog sym ∧ rr.kind = .AArch64AddLo12 ∧ rr.addend.val = 0)) ∧
    (∀ k < bs.length, (∀ p ∈ fixPos ++ r.2.2.relocs.val.map a64ReqPos, ¬ (p ≤ k ∧ k < p + 4)) →
      ∀ rr ∈ relocs, rr.offset.val ≠ addr + k)

/-- The ops the local layout does not cover: neither a local straight op nor `Label` / `Jmp` /
`Jcc`. -/
def NonLocalOp (op : mach.MachOp) : Prop :=
  ¬ LocalStraight op ∧ (∀ l, op ≠ .Label l) ∧ (∀ l, op ≠ .Jmp l) ∧ (∀ c l, op ≠ .Jcc c l)

/-- The ops ENC-IN's site clause covers, by constructor: the calls and tail jumps through a
function fixup or a register, the frame ops, `Ret` and `Trap`. Each is a `NonLocalOp`
(`nonLocal_*`); the runtime-call sites (`CallRt`, `GrowStack`: E4's `X86RtCallAt` /
`X86GrowCallAt`, the RT / GROW_CALL steps) are not. Stated by constructor, not as
`NonLocalOp ∧ …`: `NonLocalOp` holds of a straight op with no `MachStep` (an ill-classed
register), whose emitter state is not the mask-only one `X86SiteAt` replays. -/
def SiteOp : mach.MachOp → Prop
  | .CallFunc .. | .TailJmpFunc _ | .CallInd .. | .TailJmpInd _ | .FrameEnter _ | .FrameExit _
  | .Ret | .Trap => True
  | _ => False

/-- Function `i`'s saved-CSR mask (`PhysMachFunction.saved_csr_mask`), which the emitter replays
its frame ops under. -/
def fnMask (prog : mach.PhysMachProgram) (i : Nat) : Std.U8 :=
  ((prog.functions.val[i]?).map (·.saved_csr_mask)).getD 0#u8

/-- Function `g`'s text offset in the image. -/
def x86FuncAddr (out : encode.CompiledProgram) (g : Nat) : Nat :=
  ((out.funcs.val[g]?).map (fun cf => cf.text_offset.val)).getD 0

/-- Op `k` of function `i`'s address: its validated step address, the function's text end past
its last op (`verify_encoded_layout_cursor`: the cursor ends at `text_offset + text_len`). -/
def encAddr (out : encode.CompiledProgram) (addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (i k : Nat) : Nat :=
  if k < (((addrs.val.map (·.val))[i]?).getD []).length then stepAddr addrs i k
  else ((out.funcs.val[i]?).map (fun cf => cf.text_offset.val + cf.text_len.val)).getD 0

/-- Op `k` is not an env op (ENC-IN's local layout owns it). -/
def NotEnvAt (ops : List mach.MachOp) (k : Nat) : Prop := ¬ EnvEffectOp (ops[k]?.getD .Trap)

/-- **The env ops' layout** (ENC-IN, third part; E5's `x86EnvBlock`, In version). -/
structure X86EnvLayout (ops : List mach.MachOp) (code : List Std.U8) (relocs : List Reloc)
    (addr : Nat → Nat) (envOk : MachConsts → Prop) (symName : mach.SymRef → String)
    (xsym : mach.SymRef → Nat) : Prop where
  block : ∀ k op, ops[k]? = some op → EnvEffectOp op → (∀ d sym, op ≠ .LeaSym d sym) → ∃ bs,
    X86BytesAt code (addr k) bs ∧ addr (k + 1) = addr k + bs.length ∧
      BlockInX86 bs (effOp op) (fun m => EffPre op m ∧ envOk m.env)
  /-- A literal's address: the `X86Pc32` data relocation (ISA-DATA-RELOC). -/
  leaSym : ∀ k d n, ops[k]? = some (.LeaSym d (.Literal n)) → ∃ disp,
    X86BytesAt code (addr k) (BeamcProofs.X86.leaRipBytes d disp) ∧
      RelocAtX86Pc32 relocs (addr k + 3) (symName (.Literal n)) ∧ addr (k + 1) = addr k + 7
  /-- An x-entry's or `beamc_xret`'s address: a resolved `rip` displacement, no relocation
  (`local_env_leaX`; the validator accepts only x-entries here). -/
  leaSymX : ∀ k d x, ops[k]? = some (.LeaSym d x) → (∀ n, x ≠ .Literal n) → ∃ disp,
    X86BytesAt code (addr k) (BeamcProofs.X86.leaRipBytes d disp) ∧
      x86Target (addr k) 7 disp = some (xsym x) ∧ addr (k + 1) = addr k + 7

/-- `beamc_xret`'s text offset: the first `.text` symbol named `beamc_xret`, as the object's
reading (`CompiledTables.ofProgram`'s `xret`) and the verifier's walk (`walk_bases`, `check_xret`)
find it. No validated `LeaSym` names it (`field_sym` rejects `XRet`), so `leaSymX` never reads it. -/
def x86XRetAddr (out : encode.CompiledProgram) : Nat :=
  ((out.symbols.val.find? fun s =>
    s.name == "beamc_xret" && (match s.section with | .Text => true | _ => false)).map
      (·.offset.val)).getD 0

theorem x86XRetAddr_eq (out : encode.CompiledProgram) :
    x86XRetAddr out = ((CompiledTables.ofProgram out).xret).getD 0 := rfl

/-- The address an x-entry / `beamc_xret` reference resolves to. -/
def x86XSymAddr (out : encode.CompiledProgram) : mach.SymRef → Nat
  | .XEntry g => ((out.funcs.val[g.val]?).map (·.xentry.val)).getD 0
  | .XRet => x86XRetAddr out
  | .Literal _ => 0

/-- **The x86-64 configuration of function `i`'s constants** (E5's `x86EnvBlock` conditions; Front B
states it in `VerifyLocalX86.lean`, this is the interface until then): the `DivRem` and `FloatNeg`
expansions, and each local primitive descriptor's global id (`wit.prims`, the deduplicated rows
`PrimTable::patch` writes; `check_prim` checks the site's id against it). -/
def X86EnvOk (prog : mach.PhysMachProgram) (out : encode.CompiledProgram) (w : encode.EncodeWitness)
    (i : Nat) (env : MachConsts) : Prop :=
  env.div = some ⟨10, 11, true⟩ ∧ env.fneg = some ⟨some 47⟩ ∧
    (∀ x, (∀ n, x ≠ .Literal n) → env.syms x = BitVec.ofNat 64 (x86XSymAddr out x)) ∧
    ∀ l : Std.U32, l.val < (((prog.functions.val[i]?).map (·.prims.val.length)).getD 0) →
      env.prims l = (((w.prims.ids.val[((w.prims.starts.val[i]?).map (·.val)).getD 0 + l.val]?).map
        (·.bv.setWidth 64)).getD 0)

/-- **`ENC-IN-X86`**: `verify_encoded_layout` accepting an x86-64 program with `NarrowKinds` steps gives
each function's local layout at the validated step addresses. -/
def EncodedInX86 : Prop :=
  ∀ (prog : mach.PhysMachProgram) (out : encode.CompiledProgram) (w : encode.EncodeWitness)
    (reds : alloc.vec.Vec (Std.U32 × Std.U32)) (addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))),
    out.target = .LinuxX86_64 → NarrowKinds w →
    encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, addrs, rets)) →
    ∀ i < prog.functions.val.length,
      X86LocalLayout (fnOps prog i) out.text.val (encAddr out addrs i) (NotEnvAt (fnOps prog i)) ∧
      (∀ k op, (fnOps prog i)[k]? = some op → SiteOp op →
        X86SiteAt prog out.text.val out.relocs.val (x86FuncAddr out) (encAddr out addrs i k) op
          (fnMask prog i)) ∧
      (∀ k op r, (fnOps prog i)[k]? = some op → SiteOp op →
        encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask (fnMask prog i)) (oneOp op)
          0#usize 0#u32 = .ok r →
        encAddr out addrs i (k + 1) = encAddr out addrs i k + r.2.1.buf.val.length) ∧
      X86EnvLayout (fnOps prog i) out.text.val out.relocs.val (encAddr out addrs i)
        (X86EnvOk prog out w i) (x86SymLitName prog) (x86XSymAddr out)

open BeamcProofs.A64 in
/-- **The env ops' layout on AArch64** (ENC-IN, third part): a block under `EffPre ∧ envOk m.env`
for `DivRem` (`sdiv` + `msub`), `FloatNeg` and `PrimDesc` (`mov_imm` of the global id); every
`LeaSym` (literal, x-entry or `beamc_xret`) is `adrp` + `add` with its `AArch64AdrpPage21` /
`AArch64AddLo12` relocations (`aarch64.rs:1019`, all resolved by the linker; run by
ISA-DATA-RELOC). -/
structure A64EnvLayout (ops : List mach.MachOp) (code : List Std.U8) (relocs : List Reloc)
    (addr : Nat → Nat) (envOk : MachConsts → Prop) (symName : mach.SymRef → String) : Prop where
  block : ∀ k op, ops[k]? = some op → EnvEffectOp op → (∀ d sym, op ≠ .LeaSym d sym) → ∃ ws,
    CodeAt code (addr k) ws ∧ addr (k + 1) = addr k + 4 * ws.length ∧
      BlockInA64 ws (effOp op) (fun m => EffPre op m ∧ envOk m.env)
  leaSym : ∀ k d sym, ops[k]? = some (.LeaSym d sym) → ∃ (w1 w2 : BitVec 32) (lo : BitVec 2)
    (hi : BitVec 19) (imm12 : BitVec 12),
    CodeAt code (addr k) [w1, w2] ∧
    decodeA64 w1 = some (.adr true (d.bv.setWidth 5) lo hi) ∧
    decodeA64 w2 = some (.addSubImm false false false (d.bv.setWidth 5) (d.bv.setWidth 5) imm12) ∧
    (∃ rr ∈ relocs, rr.offset.val = addr k ∧ rr.symbol = symName sym ∧
      rr.kind = .AArch64AdrpPage21 ∧ rr.addend.val = 0) ∧
    (∃ rr ∈ relocs, rr.offset.val = addr k + 4 ∧ rr.symbol = symName sym ∧
      rr.kind = .AArch64AddLo12 ∧ rr.addend.val = 0) ∧
    addr (k + 1) = addr k + 8

/-- **The AArch64 configuration of function `i`'s constants**: the `DivRem` expansion
(`a64_divrem_block`), `FloatNeg` (`a64_emit_floatNeg`) and each local primitive descriptor's global
id (`wit.prims`, as on x86-64). The symbols' addresses are the linker's (ISA-DATA-RELOC). -/
def A64EnvOk (prog : mach.PhysMachProgram) (w : encode.EncodeWitness) (i : Nat)
    (env : MachConsts) : Prop :=
  env.div = some ⟨17, 15, false⟩ ∧ env.fneg = some ⟨none⟩ ∧
    ∀ l : Std.U32, l.val < (((prog.functions.val[i]?).map (·.prims.val.length)).getD 0) →
      env.prims l = (((w.prims.ids.val[((w.prims.starts.val[i]?).map (·.val)).getD 0 + l.val]?).map
        (·.bv.setWidth 64)).getD 0)

/-- **`ENC-IN-A64`**: as `EncodedInX86`, AArch64 (Linux, macOS), no deferred moves: the local
layout of the non-env ops, the site clause and step size of `SiteOp`s, the env layout. -/
def EncodedInA64 : Prop :=
  ∀ (prog : mach.PhysMachProgram) (out : encode.CompiledProgram) (w : encode.EncodeWitness)
    (reds : alloc.vec.Vec (Std.U32 × Std.U32)) (addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))),
    out.target ≠ .LinuxX86_64 → NarrowKinds w →
    encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, addrs, rets)) →
    ∀ i < prog.functions.val.length,
      A64LocalLayout (fnOps prog i) out.text.val (encAddr out addrs i) (fun _ => none)
        (NotEnvAt (fnOps prog i)) ∧
      (∀ k op, (fnOps prog i)[k]? = some op → SiteOp op →
        A64SiteAt prog out.text.val out.relocs.val (x86FuncAddr out) (encAddr out addrs i k) op
          (fnMask prog i)) ∧
      (∀ k op r, (fnOps prog i)[k]? = some op → SiteOp op →
        encode.aarch64.emit_op ⟨alloc.vec.Vec.new _⟩ (a64OpsStateMask (fnMask prog i)) (oneOp op)
          0#usize 0#u32 = .ok r →
        encAddr out addrs i (k + 1) = encAddr out addrs i k + r.2.1.buf.val.length) ∧
      A64EnvLayout (fnOps prog i) out.text.val out.relocs.val (encAddr out addrs i)
        (A64EnvOk prog w i) (x86SymLitName prog)

end BeamcProofs.Top

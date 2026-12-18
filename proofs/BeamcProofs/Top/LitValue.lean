import BeamcProofs.Sim.FullRepr
import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Top.EnvBlock
import BeamcProofs.Top.General

/-!
# LIT-VALUE-FROM-VERIFY (1): the word of a literal `LeaSym` represents the literal's value

**Statement draft for review (V5 / Fable, 12-18 14:00 UTC). Proofs are `sorry`; nothing here is
imported by the headline yet.**

A pointer literal `n` is materialised by `LeaSym r (.Literal n)`, which writes
`env.syms (.Literal n)` (`Sim/MachToIsa/Effects.lean:40`), on x86-64 `x86SymAddrD`:
`dataAddr "beamc_lit_n"`, which `LoadsImage.linkData` (`TCB-LINK-DATA`) places at the object's
`dataBase sec + off`. This file states that this word *represents* literal node `n`'s source
value (`CoreToFullSsa.literalTable`, what FullSsa's `ConstLiteral` reads), in every heap view
that holds the loaded literal areas:

* `LitWordRepr` — the predicate V2's selection row (`LitRowOk`, #1895) takes as a named premise;
* `LitAreaLoaded` — **trusted, META-LOAD's named clause `LIT-AREA-LOADED`** (not a new TCB row,
  lead's ruling 12-18 12:59): the words the runtime holds at the literal areas after program
  registration are the words the extracted checker decodes;
* `litWordRepr_of_check` — the proof obligation (due 12-19 18:00): from the extracted
  literal-area check `encode.verify.lits.check` (run by `verify_encoded`, fail-closed),
  `LitAreaLoaded` and the symbol placement, every materialised pointer literal's word represents
  its value.

## The trusted clause: `LitAreaLoaded` (META-LOAD)

`lits.rs` decodes two areas from the written object: the read-only area (`beamc_pure_literals`,
`.rodata`, `ro` words) and the storage image (packed after it: a `u64` bitmap per 64 words, a set
bit a `u32` reference `offset | READONLY`, a clear bit a `u64`), which beamrt unpacks into
`.bss` (`beamc_literal_storage`, `literal_bss_size` bytes) at startup, resolving each reference to
the address of its place. The clause says the runtime's memory holds exactly that: each `ro`
word at `dataBase rodata + pure + 8 i`, each storage word at `dataBase bss + 8 i`, a reference
resolved to its place's address. It is the precise form of META-LOAD's existing sentence on
the constant area (#1698: beamrt materialises the packed stream at program registration,
`program/literals.rs` `register` → `materialize` → `restore`, trusted, not proved). That the
areas are not written afterwards is not part of it: it is R-GC-1 (META-RT).

**Without it** the value side of a literal `LeaSym` would have to be trusted per literal
(`LitWordRepr` as a premise of the headline for every program), i.e. the compiler's literal
encoder would be trusted. With it, the encoder is checked (`lits.rs` compares each object with
its `LitNode`) and only the loader's copy is trusted.

**Evidence:** #1919 (SF xprobe) compared the `BEAMC_DUMP_LITERAL_AREAS` dump with memory at the
first `beamrt_call_xentry` on the production OTP boot hello image: read-only 25,508 and storage
119,376 words, 0 mismatches (side evidence, production build). On a certified image it is
untested (`TCB_UNTESTED` `LIT-AREA-LOADED-CERT`), closed by the certified hello88 comparison in
SF's xprobe PR (12-19 14:00).
-/

namespace BeamcProofs.Top.LitValue

open Aeneas Aeneas.Std
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.Opt.Extracted

/-- **`LitWordRepr h p n w`** (LIT-VALUE-FROM-VERIFY (1); the premise V2's `LitRowOk` takes):
word `w` represents literal node `n`'s source value in heap view `h`. -/
def LitWordRepr (h : HeapView) (p : BeamcCore.Opt.ssa.SsaProgram) (n : Nat) (w : BitVec 64) : Prop :=
  ∀ v, (CoreToFullSsa.literalTable p)[n]? = some (some v) → FullRepr h w v

/-- The two base addresses of the literal areas, from the linkage and the object's symbols:
`.rodata`'s `beamc_pure_literals` and `.bss`'s storage (section offset 0 of the object's `.bss`
input section). -/
noncomputable def roBase (link : Frontend.Linkage) (out : encode.CompiledProgram) : Nat :=
  (link.dataBase (Image.secIdx .Rodata)).toNat +
    ((out.symbols.val.find? fun s => s.name == "beamc_pure_literals").map (·.offset.val)).getD 0

noncomputable def bssBase (link : Frontend.Linkage) : Nat :=
  (link.dataBase (Image.secIdx .Bss)).toNat

/-- The loaded value of a decoded word: an immediate as is, a reference as its place's address
(the place's offset carries the term's tag). -/
noncomputable def litWord (link : Frontend.Linkage) (out : encode.CompiledProgram) :
    encode.verify.lits.Word → UInt64
  | .Imm v => UInt64.ofNat v.val
  | .Ref pl => UInt64.ofNat ((if pl.readonly then roBase link out else bssBase link) + pl.offset.val)

/-- **`LIT-AREA-LOADED`** (META-LOAD's named clause; the trusted half of LIT-VALUE-FROM-VERIFY (1)): memory
`m` holds the literal areas as the extracted checker decodes them, references resolved. -/
def LitAreaLoaded (link : Frontend.Linkage) (out : encode.CompiledProgram) (m : Mem) : Prop :=
  ∀ areas, encode.verify.lits.decode out = ok (.Ok areas) →
    (∀ i (w : Std.U64), areas.ro.val[i]? = some w → m (roBase link out + 8 * i) = some (UInt64.ofNat w.val)) ∧
    (∀ i x, areas.storage.val[i]? = some x → m (bssBase link + 8 * i) = some (litWord link out x))

/-- **LIT-VALUE-FROM-VERIFY (1)** (proof due 12-19 18:00 UTC): a pointer literal `n` that code
materialises (its `LeaSym` is in some function, its node not an immediate) has a symbol the
checked object places, and with the areas loaded its linked address represents its value. -/
theorem litWordRepr_of_check {prog : BeamcCore.Mach.mach.PhysMachProgram}
    {out : encode.CompiledProgram} {p : BeamcCore.Opt.ssa.SsaProgram} {link : Frontend.Linkage}
    {h : HeapView} {n : Nat}
    (lits : prog.literals = p.literals) (recs : prog.records = p.records)
    (checked : encode.verify.lits.check prog out = ok (.Ok ()))
    (loaded : LitAreaLoaded link out h.stable)
    (linked : ∀ S, link.dataAddr S =
      ((Image.ofProgram out).dataSyms S).map
        fun q => link.dataBase q.1 + BitVec.ofNat 64 q.2)
    (used : ∃ f ∈ prog.functions.val, ∃ r, mach.MachOp.LeaSym r (.Literal (UScalar.ofNat n)) ∈ f.ops.val)
    (pointer : ∀ node, p.literals.val[n]? = some node → encode.verify.lits.immediate node = ok none) :
    LitWordRepr h p n ((link.dataAddr (symRefName prog (.Literal (UScalar.ofNat n)))).getD 0) := by
  sorry

end BeamcProofs.Top.LitValue

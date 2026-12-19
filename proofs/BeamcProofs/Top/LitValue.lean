import BeamcProofs.Sim.FullRepr
import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Top.EnvBlock
import BeamcProofs.Top.General
import BeamcProofs.EncodeVerifyObjLits

/-!
# LIT-VALUE-FROM-VERIFY (1): the word of a literal `LeaSym` represents the literal's value

**Statement for review (V5 / Fable 12-18; restated 12-19 on the written object, LIT-SYMS-POST-GLUE
route (b), #1975). The proof is `sorry` (due 12-20 12:00 UTC); nothing here is imported by the
headline yet.**

A pointer literal `n` is materialised by `LeaSym r (.Literal n)`, which writes
`env.syms (.Literal n)` (`Sim/MachToIsa/Effects.lean:40`), on x86-64 `x86SymAddrD`:
`dataAddr "beamc_lit_n"`, which `LoadsImage.linkData` (`TCB-LINK`, named clause `LINK-DATA`) places at the object's
`dataBase sec + off`. This file states that this word *represents* literal node `n`'s source
value (`CoreToFullSsa.literalTable`, what FullSsa's `ConstLiteral` reads), in every heap view
that holds the loaded literal areas:

* `LitWordRepr` — the predicate V2's ConstLiteral selection row takes as a named premise (signature
  agreed with V2 12-17 23:35; V2's PR not yet open);
* `LitAreaLoaded` — **trusted, TCB row `LIT-AREA-LOADED`** (lead's ruling 12-18 14:15, after
  Fable's review 14:07: a row of its own; the row names who is trusted for each part): the
  constant area `prog.literals` (the headline's binder, `BOOT-LITERALS`) holds the literal areas
  as the extracted checker decodes them. Not yet a premise of the headline;
* `litWordRepr_of_check` — the proof obligation (due 12-19 18:00): from the extracted
  literal-area check `encode.verify.lits.check` (run by `verify_encoded`, fail-closed),
  `LitAreaLoaded` and the symbol placement, every materialised pointer literal's word represents
  its value.

## The trusted clause: `LitAreaLoaded` (TCB row `LIT-AREA-LOADED`)

`lits.rs` decodes two areas from the written object: the read-only area (`beamc_pure_literals`,
`.rodata`, `ro` words) and the storage image (packed after it: a `u64` bitmap per 64 words, a set
bit a `u32` reference `offset | READONLY`, a clear bit a `u64`), which beamrt unpacks into
`.bss` (`beamc_literal_storage`, `literal_bss_size` bytes) at startup, resolving each reference to
the address of its place. The clause says the runtime's memory holds exactly that: each `ro`
word at the final address of `beamc_pure_literals` + 8 i, each storage word at the final address of
`beamc_literal_storage` + 8 i, a reference resolved to its place's address (final addresses: the
linked image, after the entry glue). It is said once, of the constant area `prog.literals`
(`Sim/MachEv.lean` `Prog.literals`), never of a state: the model never writes it. A state's
`heapView` reads it where the young generation and `proc.off` do not cover the address
(`MachEv.lean:621-625`); that the literal areas are not shadowed is the premise `sees`, OPEN
`LIT-AREA-VISIBLE` (the young half from `OffSeparated`; the `proc.off` half has no invariant yet).
That the area symbols are the only ones of their names is OPEN `LIT-SYM-UNIQUE`. It sharpens META-LOAD's sentence on the constant area (#1698: beamrt materialises the packed
stream at program registration, `program/literals.rs` `register` → `materialize` → `restore`)
and adds trust that sentence did not state (Fable 12-18 14:07, listed in the row): the content
claim (beamrt's `restore` and the checker's `decode` agree word for word on every accepted
stream), the read-only half (linker and OS loader), the header's relocated bases, and alignment / the 2^64 bound. (The
entry glue leaving both areas and the header unchanged was in this list until 12-19: `loaded` is now
said of the written object, and `objlits_areas` proves its areas are the image's.)

**Without it** the value side of a literal `LeaSym` would have to be trusted per literal
(`LitWordRepr` as a premise of the headline for every program), i.e. the compiler's literal
encoder would be trusted. With it, the encoder is checked (`lits.rs` compares each object with
its `LitNode`) and only the loader's copy is trusted.

**Evidence:** #1919 (SF xprobe) compared the `BEAMC_DUMP_LITERAL_AREAS` dump with memory at the
first `beamrt_call_xentry` on the production OTP boot hello image: read-only 25,508 and storage
119,376 words, 0 mismatches (side evidence, production build). On a certified image it is
untested (`TCB_UNTESTED` `LIT-AREA-LOADED-CERT`), closed by SF's twin-image probe (12-19 14:00
Draft; the gate: every PT_LOAD segment's bytes and program header equal to the certified image's).
-/

namespace BeamcProofs.Top.LitValue

open Aeneas Aeneas.Std
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.Opt.Extracted

/-- **`LitWordRepr h p n w`** (LIT-VALUE-FROM-VERIFY (1); the premise V2's ConstLiteral selection row takes):
word `w` represents literal node `n`'s source value in heap view `h`. -/
def LitWordRepr (h : HeapView) (p : BeamcCore.Opt.ssa.SsaProgram) (n : Nat) (w : BitVec 64) : Prop :=
  ∀ v, (CoreToFullSsa.literalTable p)[n]? = some (some v) → FullRepr h w v

/-- The final linked address of an object data symbol (on the headline, `model.link.dataAddr`,
placed by `LoadsImage.linkData` from the headline's `obj`, i.e. after the entry glue). -/
noncomputable def symAddr (link : Frontend.Linkage) (S : String) : Option Nat :=
  (link.dataAddr S).map (·.toNat)

/-- The loaded value of a decoded word: an immediate as is, a reference as the final address of
its area's symbol plus its offset (the offset carries the term's tag); `none` if that symbol is
not linked. -/
noncomputable def litWord (link : Frontend.Linkage) : encode.verify.lits.Word → Option Nat
  | .Imm v => some v.val
  | .Ref pl => (symAddr link (if pl.readonly then "beamc_pure_literals" else "beamc_literal_storage")).map
      (· + pl.offset.val)

/-- **`LIT-AREA-LOADED`** (META-LOAD's named clause; the trusted half of LIT-VALUE-FROM-VERIFY (1)):
memory `m` holds the literal areas as the extracted checker decodes them, at the **final** linked
addresses of `beamc_pure_literals` / `beamc_literal_storage` (V5 P1-3), references resolved; each
area 8-aligned and ending below `2^64` (V5 P1-4: where the loader maps it). -/
def LitAreaLoaded (link : Frontend.Linkage) (out : encode.CompiledProgram) (m : Mem) : Prop :=
  ∀ areas, encode.verify.lits.decode out = .ok (.Ok areas) →
    (areas.ro.val ≠ [] → ∃ a, symAddr link "beamc_pure_literals" = some a ∧ a % 8 = 0 ∧
        a + 8 * areas.ro.val.length ≤ 2 ^ 64 ∧
        ∀ i (w : Std.U64), areas.ro.val[i]? = some w → m (a + 8 * i) = some (UInt64.ofNat w.val)) ∧
    (areas.storage.val ≠ [] → ∃ a, symAddr link "beamc_literal_storage" = some a ∧ a % 8 = 0 ∧
        a + 8 * areas.storage.val.length ≤ 2 ^ 64 ∧
        ∀ i x, areas.storage.val[i]? = some x →
          ∃ v, litWord link x = some v ∧ v < 2 ^ 64 ∧ m (a + 8 * i) = some (UInt64.ofNat v))

/-- A literal node's child indices: a tuple's elements, a cons's head and tail, a map's keys and
values, a record's values. -/
def litChildren : BeamcCore.Opt.ssa.LitNode → List Nat
  | .Tuple ids => ids.val.map (·.val)
  | .Cons h t => [h.val, t.val]
  | .Map ks vs => ks.val.map (·.val) ++ vs.val.map (·.val)
  | .NativeRecord _ _ _ _ vs => vs.val.map (·.val)
  | _ => []

/-- `LitReach p n k`: node `k` of the literal arena is reachable from node `n` through
`litChildren`. -/
inductive LitReach (p : BeamcCore.Opt.ssa.SsaProgram) : Nat → Nat → Prop where
  | refl (n : Nat) : LitReach p n n
  | child {n c k : Nat} {node : BeamcCore.Opt.ssa.LitNode} :
      p.literals.val[n]? = some node → c ∈ litChildren node → LitReach p c k → LitReach p n k

/-- The literal kinds (1) covers, **for literal `n`** (lead's P0 12-18 14:08: per literal, not the
whole arena): no node reachable from `n` is an exported fun, a native record or a map (V5 P0-1 /
P0-2: `FullRepr` has no exported-fun or native-record constructor, and `literalNode` builds a map
from the literal's own key order, not `canonPairs`). OPEN `LIT-VALUE-KINDS` lifts this per kind. -/
def LitKindsCovered (p : BeamcCore.Opt.ssa.SsaProgram) (n : Nat) : Prop :=
  ∀ k node, LitReach p n k → p.literals.val[k]? = some node → match node with
    | .ExternalFun .. | .NativeRecord .. | .Map .. => False
    | _ => True

/-- **LIT-VALUE-FROM-VERIFY (1)** (proof due 12-20 12:00 UTC; restated 12-19 on the written object,
lead 10:08): a pointer literal `n` that code materialises (its `LeaSym` is in some function, its
node not an immediate) has a linked address, and with the areas loaded that address represents its
value.

* `checked` is core's literal check on the image `out` (`lits.rs`: every literal object against
  its `LitNode`).
* `snap` / `viewed` / `objChecked` are the object literal check on the written bytes (#1966,
  `objlits`; LIT-SYMS-POST-GLUE): the snapshot core took of `out`, the bytes' `data_view` `v`,
  and `check` accepting `v` against it. `EncodeVerifyObjLits` turns them into: `v`'s literal areas
  are `out`'s (`objlits_areas`), each literal symbol of `v` sits at `out`'s symbol's place relative
  to `beamc_pure_literals` (`objlits_places`), and every literal reference resolves inside `v`
  (`objlits_references`).
* `fromObj` is TCB-LINK's LINK-DATA (a): the data symbols the linker places are the written
  object's (`v`'s); `linked` is `NativeModel.LinkData obj` (`Top/General.lean`) for `link`.
* `loaded` is the trusted clause on the constant area `area`, now of the written object `v.data`
  (on the headline `prog.literals`): the entry glue leaving the areas unchanged is no longer
  trusted, `objlits_areas` proves it. `sees` is OPEN `LIT-AREA-VISIBLE`. -/
theorem litWordRepr_of_check {prog : BeamcCore.Mach.mach.PhysMachProgram}
    {out : encode.CompiledProgram} {p : BeamcCore.Opt.ssa.SsaProgram} {obj : Image}
    {link : Frontend.Linkage} {h : HeapView} {n : Std.U32}
    (lits : prog.literals = p.literals) (recs : prog.records = p.records)
    (checked : encode.verify.lits.check prog out = .ok (.Ok ()))
    {snap : encode.verify.objlits.LitSnapshot} {bytes : Slice Std.U8}
    {v : encode.verify.objfile.ObjView}
    (snapd : encode.verify.objlits.snapshot out = .ok (.Ok snap))
    (viewed : encode.verify.objfile.data_view bytes = .ok (some v))
    (objChecked : encode.verify.objlits.check snap v.data (alloc.vec.Vec.deref v.outside) = .ok (.Ok ()))
    (fromObj : obj.dataSyms = (Image.ofProgram v.data).dataSyms)
    (linked : ∀ S q, obj.dataSyms S = some q →
      link.dataAddr S = some (link.dataBase q.1 + BitVec.ofNat 64 q.2))
    {area : Mem} (loaded : LitAreaLoaded link v.data area)
    (sees : ∀ a x, area a = some x → h.stable a = some x)
    (kinds : LitKindsCovered p n.val)
    (used : ∃ f ∈ prog.functions.val, ∃ r, beamc_core.mach.MachOp.LeaSym r (.Literal n) ∈ f.ops.val)
    (pointer : ∀ node, p.literals.val[n.val]? = some node → encode.verify.lits.immediate node = .ok none) :
    ∃ a, link.dataAddr (symRefName prog (.Literal n)) = some a ∧ LitWordRepr h p n.val a := by
  sorry

end BeamcProofs.Top.LitValue

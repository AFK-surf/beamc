import BeamcProofs.Sim.FullRepr
import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Top.EnvBlock
import BeamcProofs.Top.General
import BeamcProofs.EncodeVerifyObjLits
import BeamcProofs.EncodeVerifyLits
import BeamcProofs.EncodeVerifyLitAreas
import BeamcProofs.Top.LitRepr
import BeamcProofs.Lift.AtomTable

/-!
# LIT-VALUE-FROM-VERIFY (1): the word of a literal `LeaSym` represents the literal's value

**Statement reviewed by V5 / Fable 12-18, restated 12-19 on the written object (LIT-SYMS-POST-GLUE
route (b), #1975), proved 12-20 (#1980): the checker half is `EncodeVerifyLits.check_spec` and
`EncodeVerifyLitAreas`, the value half `Top/LitRepr.lean`'s `repr_of_objOK`. Nothing here is
imported by the headline yet.**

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
* `litWordRepr_of_check` — from the extracted literal-area check `encode.verify.lits.check`
  (run by `verify_encoded`, fail-closed), the object check (`objlits`), `LitAreaLoaded` and the
  symbol placement, every pointer literal's linked word represents its value.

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
(`MachEv.lean:621-625`); that the literal areas are not shadowed is the premise `sees`
(`LIT-AREA-VISIBLE`), which `heapView_sees_literals` gives from `Separated` and `OffSeparated`.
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
memory `m` holds the literal areas as the extracted checker decodes them (`decode_areas`), at the
**final** linked addresses of `beamc_pure_literals` / `beamc_literal_storage` (V5 P1-3),
references resolved; each area 8-aligned and ending below `2^64` (V5 P1-4: where the loader maps
it). -/
def LitAreaLoaded (link : Frontend.Linkage) (out : encode.CompiledProgram) (m : Mem) : Prop :=
  ∀ d, encode.verify.lits.decode_areas out = .ok (.Ok d) →
    (d.areas.ro.val ≠ [] → ∃ a, symAddr link "beamc_pure_literals" = some a ∧ a % 8 = 0 ∧
        a + 8 * d.areas.ro.val.length ≤ 2 ^ 64 ∧
        ∀ i (w : Std.U64), d.areas.ro.val[i]? = some w → m (a + 8 * i) = some (UInt64.ofNat w.val)) ∧
    (d.areas.storage.val ≠ [] → ∃ a, symAddr link "beamc_literal_storage" = some a ∧ a % 8 = 0 ∧
        a + 8 * d.areas.storage.val.length ≤ 2 ^ 64 ∧
        ∀ i x, d.areas.storage.val[i]? = some x →
          ∃ v, litWord link x = some v ∧ v < 2 ^ 64 ∧ m (a + 8 * i) = some (UInt64.ofNat v))

/-! ## The object's data symbols -/

theorem dataSyms_eq (o : encode.CompiledProgram) (S : String) :
    (Image.ofProgram o).dataSyms S = (o.symbols.val.find? fun s =>
      s.name == S && Image.isDataSym S && (match s.section with | .Text => false | _ => true)).map
        fun s => (Image.secIdx s.section, s.offset.val) := rfl

theorem find?_at {α} {p : α → Bool} : ∀ {l : List α} {i : Nat} {x : α},
    l[i]? = some x → p x = true → (∀ j < i, ∀ y, l[j]? = some y → p y = false) → l.find? p = some x
  | [], _, _, hx, _, _ => by simp at hx
  | a :: t, 0, x, hx, px, _ => by simp at hx; subst hx; simp [px]
  | a :: t, i + 1, x, hx, px, before => by
    simp only [List.getElem?_cons_succ] at hx
    have pa : p a = false := before 0 (by omega) a rfl
    simp only [List.find?_cons, pa]
    exact find?_at hx px (fun j hj y hy => before (j + 1) (by omega) y (by simpa using hy))

theorem bv_addr (X : BitVec 64) (u w Y : Nat) (hY : (X + BitVec.ofNat 64 u).toNat = Y)
    (hlt : Y + w < 2 ^ 64) : X + BitVec.ofNat 64 (u + w) = BitVec.ofNat 64 (Y + w) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at *
  have := X.isLt
  omega

/-- **LIT-VALUE-FROM-VERIFY (1)** (restated 12-19 on the written object, lead 10:08; proved 12-20):
a pointer literal `n` whose symbol the written object defines has a linked address, and with the
areas loaded that address represents its value.

* `checked` is core's literal check on the image `out` (`lits.rs`: every literal object against
  its `LitNode`; `EncodeVerifyLits.check_spec`).
* `snap` / `viewed` / `objChecked` are the object literal check on the written bytes (#1966,
  `objlits`; LIT-SYMS-POST-GLUE): the snapshot core took of `out`, the bytes' `data_view` `v`,
  and `check` accepting `v` against it. `EncodeVerifyObjLits` turns them into: `v`'s literal areas
  are `out`'s (`objlits_areas`), each literal symbol of `v` sits at `out`'s symbol's place relative
  to `beamc_pure_literals` (`objlits_places`); `EncodeVerifyLitAreas` reads the area symbols of
  `v` (`decode_areas_spec`, `area_symbols_storage`).
* `fromObj` is TCB-LINK's LINK-DATA (a): the data symbols the linker places are the written
  object's (`v`'s); `linked` is `NativeModel.LinkData obj` (`Top/General.lean`) for `link`.
* `loaded` is the trusted clause on the constant area `area`, of the written object `v.data`
  (on the headline `prog.literals`). `sees` is `LIT-AREA-VISIBLE`: `heapView_sees_literals` gives it
  for `heapView` from `Separated` and `OffSeparated`.
* `used` and `referenced` are what the ConstLiteral row materialising `n` has at its `LeaSym`: some
  function's op is `LeaSym _ (Literal n)`, and core's output carries a relocation to the name the
  encoder gives `n` (`symRefName`; `VerifyLocalEnvX86` gives it from `verify_encoded`). From them the
  checks give what were the composition facts `named` / `defined` (closed 12-20): `check`'s names
  loop makes that name read back as `n` (`literal_index`, so a `beamc_lit_` name,
  `literal_index_prefix`), and `objlits`' `refs` makes the written object define a symbol of that
  exact name (`objlits_refs_defined`). -/
theorem litWordRepr_of_check {prog : BeamcCore.Mach.mach.PhysMachProgram}
    {out : encode.CompiledProgram} {p : BeamcCore.Opt.ssa.SsaProgram} {obj : Image}
    {link : Frontend.Linkage} {h : HeapView} {n : Std.U32}
    (lits : prog.literals = p.literals)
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
    (used : ∃ f ∈ prog.functions.val, ∃ op ∈ f.ops.val, ∃ r, op = .LeaSym r (.Literal n))
    (referenced : ∃ r ∈ out.relocs.val, r.symbol = symRefName prog (.Literal n)) :
    ∃ a, link.dataAddr (symRefName prog (.Literal n)) = some a ∧ LitWordRepr h p n.val a := by
  -- the name the encoder gives `n` reads back as `n` (`check`'s names loop) and is defined in the
  -- written object (`objlits`' `refs`)
  obtain ⟨-, -, -, -, -, -, -, names, leas⟩ := EncodeVerify.Lits.check_spec checked
  have hlt : n.val < prog.literals.val.length := by
    obtain ⟨f, hf, op, hop, r, hr⟩ := used; exact leas f hf op hop r n hr
  obtain ⟨nm0, hnm0, hidx⟩ := names n hlt
  have hsym : symRefName prog (.Literal n) = nm0 := BeamcProofs.Sim.symRefName_eq hnm0
  have named : EncodeVerify.ObjLits.nameLit (symRefName prog (.Literal n)) = .ok (some n) ∧
      "beamc_lit_".isPrefixOf (symRefName prog (.Literal n)) = true := by
    rw [hsym]; exact ⟨hidx, EncodeVerify.Lits.literal_index_prefix hidx⟩
  have defined : ∃ s ∈ v.data.symbols.val, s.name = symRefName prog (.Literal n) := by
    obtain ⟨r, hr, hrs⟩ := referenced
    obtain ⟨s, hs, e⟩ := EncodeVerify.ObjLits.objlits_refs_defined snapd objChecked r hr n
      (by rw [hrs]; exact named.1)
    exact ⟨s, hs, e.trans hrs⟩
  clear used referenced
  generalize symRefName prog (.Literal n) = nm at named defined ⊢
  -- the checker on the image
  obtain ⟨areas, hdec, pl, pure, hpure, objs, allb, -, -⟩ := EncodeVerify.Lits.check_spec checked
  obtain ⟨di, hdi, hdia⟩ := EncodeVerify.LitAreas.decode_areas_of_decode hdec
  obtain ⟨di', dv, hdi', hdv, hsame, -, -⟩ := EncodeVerify.ObjLits.objlits_areas snapd objChecked
  have edi : di' = di := by
    have := Result.ok_injective (hdi'.symm.trans hdi); cases this; rfl
  subst edi
  obtain ⟨ero, est⟩ := EncodeVerify.LitAreas.same_areas_eq hsame
  obtain ⟨⟨i0, s0, hfind0, hs0, hsec0⟩, hrob, hstb, hstne⟩ := EncodeVerify.LitAreas.decode_areas_spec hdv
  obtain ⟨pi, pv, hpi, hpv, places⟩ := EncodeVerify.ObjLits.objlits_places snapd objChecked
  have epi : pi = pure := by
    have := Result.ok_injective (hpi.symm.trans hpure); cases this; rfl
  subst epi
  -- the object's literal symbol for `n`, and the image's
  obtain ⟨s, hs, hsname⟩ := defined
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
  have nameIdx : ∀ y : encode.DefinedSymbol, y.name = nm →
      EncodeVerify.ObjLits.litIndexOf y = .ok (some n) := by
    intro y hy
    have := named.1
    unfold EncodeVerify.ObjLits.nameLit at this
    unfold EncodeVerify.ObjLits.litIndexOf; rw [hy]; exact this
  obtain ⟨-, -, huniq, t, a, ht, htidx, hpt, hps⟩ := places i s n hi (nameIdx s hsname)
  obtain ⟨q, hq, hbnd⟩ := allb t ht n htidx
  have hpt' := EncodeVerify.LitAreas.place_of_spec hpt
  have hps' := EncodeVerify.LitAreas.place_of_spec hps
  -- the loaded areas
  let A : Bool → Nat := fun b =>
    (symAddr link (if b then "beamc_pure_literals" else "beamc_literal_storage")).getD 0
  obtain ⟨LR, LS⟩ := loaded dv hdv
  have L : Loaded h dv.areas.ro.val dv.areas.storage.val A := by
    refine ⟨fun i w hw => ?_, fun i x hx => ?_, fun ne => ?_, fun ne => ?_, hrob, hstb⟩
    · have ne : dv.areas.ro.val ≠ [] := by intro e; simp [e] at hw
      obtain ⟨a', ha', -, -, mem⟩ := LR ne
      have : A true = a' := by simp [A, ha']
      rw [this]; exact sees _ _ (mem i w hw)
    · have ne : dv.areas.storage.val ≠ [] := by intro e; simp [e] at hx
      obtain ⟨a', ha', -, -, mem⟩ := LS ne
      obtain ⟨v', hv', lt, hm⟩ := mem i x hx
      have hA : A false = a' := by simp [A, ha']
      have el : loadW A x = v' := by
        cases x with
        | Imm w => simp [litWord] at hv'; simp [loadW, hv']
        | Ref r =>
          simp only [litWord, Option.map_eq_some_iff] at hv'
          obtain ⟨a'', ha'', rfl⟩ := hv'
          simp only [loadW, A]; rw [ha'']; rfl
      rw [el, hA]; exact ⟨lt, sees _ _ hm⟩
    · obtain ⟨a', ha', a8, ab, -⟩ := LR ne
      have : A true = a' := by simp [A, ha']
      rw [this]; exact ⟨a8, ab⟩
    · obtain ⟨a', ha', a8, ab, -⟩ := LS ne
      have : A false = a' := by simp [A, ha']
      rw [this]; exact ⟨a8, ab⟩
  have objs' : ∀ j q node, pl j = some q → p.literals.val[j]? = some node →
      ObjOK p.literals.val dv.areas.ro.val dv.areas.storage.val pl q node := by
    intro j q node hq hn
    have := objs j q node hq (by rw [lits]; exact hn)
    rw [lits, ← hdia, ← ero, ← est] at this
    exact this
  -- the symbol `nm` in the object
  have nonText : ∀ y : encode.DefinedSymbol, (y.section = .Rodata ∨ y.section = .Bss) →
      (match y.section with | .Text => false | _ => true) = true := by
    intro y hy; rcases hy with hy | hy <;> rw [hy]
  have hsec : s.section = .Rodata ∨ s.section = .Bss := by
    rcases hps' with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have dnm : obj.dataSyms nm = some (Image.secIdx s.section, s.offset.val) := by
    rw [fromObj, dataSyms_eq]
    have hdata : Image.isDataSym nm = true := by simp [Image.isDataSym, named.2]
    rw [find?_at (x := s) hi (by simp [hsname, hdata, nonText s hsec]) ?_]
    · rfl
    · intro j hj y hy
      by_contra hpy
      have hpy' : y.name = nm := (by simpa using hpy : _ ∧ _).1
      have := huniq j y hy (nameIdx y hpy')
      omega
  refine ⟨_, linked nm _ dnm, fun val hv => ?_⟩
  -- the node of `n` and its first word: the address is inside its area
  have hlen : n.val < p.literals.val.length := by
    have := (Array.getElem?_eq_some_iff.mp hv).1
    rwa [CoreToFullSsa.literalTable_size] at this
  obtain ⟨node, hnode⟩ : ∃ node, p.literals.val[n.val]? = some node :=
    ⟨_, List.getElem?_eq_getElem hlen⟩
  obtain ⟨x0, hx0⟩ := ObjOK.word0 (objs' n.val q node hq hnode) (by
    have kk := kinds n.val node (.refl _) hnode
    revert kk hnode; cases node <;> intro _ kk <;> first | trivial | exact kk.elim)
  obtain ⟨-, -, -, hb0, -⟩ := L.word hx0
  have FR := repr_of_objOK L objs' n.val val q hv kinds hq
  suffices e : link.dataBase (Image.secIdx s.section) + BitVec.ofNat 64 s.offset.val =
      BitVec.ofNat 64 (addrOf A q) by
    simp only at e ⊢; rw [e]; exact FR
  rcases hbnd with ⟨tro, tge, qro, qoff⟩ | ⟨tbss, qro, qoff⟩
  · -- read-only area: `s` is `beamc_pure_literals`' offset plus `q`'s
    obtain ⟨-, aro, -, aoff⟩ | ⟨tb, -, -⟩ := hpt'
    swap; · rw [tro] at tb; cases tb
    obtain ⟨sro, -, sge, soff⟩ | ⟨-, ab, -⟩ := hps'
    swap; · rw [aro] at ab; cases ab
    -- `beamc_pure_literals` in the object
    obtain ⟨s0', hs0', hn0, before0⟩ := EncodeVerify.LitAreas.find_spec hfind0
    rw [hs0] at hs0'; cases hs0'
    have n0 : s0.name = "beamc_pure_literals" :=
      BeamcProofs.Lift.AtomTable.utf8Bytes_inj (hn0.trans EncodeVerify.LitAreas.pure_bytes.symm)
    have dpure : obj.dataSyms "beamc_pure_literals" = some (1, s0.offset.val) := by
      rw [fromObj, dataSyms_eq]
      rw [find?_at (x := s0) hs0 (by simp [n0, Image.isDataSym, hsec0]) ?_]
      · simp [hsec0, Image.secIdx]
      · intro j hj y hy
        have := before0 j hj y hy
        have : y.name ≠ "beamc_pure_literals" := fun e => this (by rw [e]; exact EncodeVerify.LitAreas.pure_bytes)
        simp [this]
    obtain ⟨i1, s1, hf1, hs1, hoff1⟩ := EncodeVerify.LitAreas.pure_offset_spec hpv
    rw [hfind0] at hf1
    have : i1 = i0 := by have := Result.ok_injective hf1; cases this; rfl
    subst this
    rw [hs0] at hs1; cases hs1
    have hA : A true = (link.dataBase 1 + BitVec.ofNat 64 s0.offset.val).toNat := by
      simp [A, symAddr, linked _ _ dpure]
    have qro' : q.readonly = true := qro
    have hoff : s.offset.val = s0.offset.val + q.offset.val := by
      have := congrArg UScalar.val hoff1; omega
    simp only [sro, Image.secIdx, addrOf, qro']
    rw [hoff]
    apply bv_addr _ _ _ _ hA.symm
    have : q.offset.val / 8 * 8 ≤ q.offset.val ∧ q.offset.val < q.offset.val / 8 * 8 + 8 := by omega
    have hb1 : A true + 8 * (q.offset.val / 8) + 8 ≤ 2 ^ 64 := by simpa [qro'] using hb0
    omega
  · -- storage: `s` is at `.bss` offset `q`'s, `beamc_literal_storage` at offset 0
    obtain ⟨tr, -, -, -⟩ | ⟨-, abss, aoff⟩ := hpt'
    · rw [tbss] at tr; cases tr
    obtain ⟨-, ar, -, -⟩ | ⟨sbss, -, soff⟩ := hps'
    · rw [abss] at ar; cases ar
    have qro' : q.readonly = false := qro
    have stne : dv.areas.storage.val ≠ [] := by
      intro e
      unfold wordAt at hx0; rw [qro'] at hx0; simp [e] at hx0
    obtain ⟨sall, sex⟩ := EncodeVerify.LitAreas.area_symbols_storage
      (EncodeVerify.LitAreas.objlits_area_symbols objChecked)
    obtain ⟨ss, hss, hssn⟩ := sex (by
      intro e; apply hstne stne; rw [e]; rfl)
    have nmS : ∀ y : encode.DefinedSymbol, y.name = "beamc_literal_storage" →
        beamc_core.utf8Bytes y.name = encode.verify.objlits.STORAGE.val := by
      intro y hy; rw [hy]; unfold encode.verify.objlits.STORAGE; exact EncodeVerify.LitAreas.storage_bytes
    have ssname : ss.name = "beamc_literal_storage" :=
      BeamcProofs.Lift.AtomTable.utf8Bytes_inj (hssn.trans (by
        unfold encode.verify.objlits.STORAGE; exact EncodeVerify.LitAreas.storage_bytes.symm))
    have dstor : obj.dataSyms "beamc_literal_storage" = some (3, 0) := by
      rw [fromObj, dataSyms_eq]
      cases hf : v.data.symbols.val.find? (fun s => s.name == "beamc_literal_storage" &&
          Image.isDataSym "beamc_literal_storage" &&
          (match s.section with | .Text => false | _ => true)) with
      | none =>
        exfalso
        rw [List.find?_eq_none] at hf
        apply hf ss hss
        obtain ⟨sb, -⟩ := sall ss hss hssn
        simp [ssname, Image.isDataSym, sb]
      | some x =>
        have px := List.find?_some hf
        have xm := List.mem_of_find?_eq_some hf
        have xn : x.name = "beamc_literal_storage" := by simp at px; exact px.1
        obtain ⟨xb, xo⟩ := sall x xm (nmS x xn)
        simp [xb, xo, Image.secIdx]
    have hA : A false = (link.dataBase 3 + BitVec.ofNat 64 0).toNat := by
      simp [A, symAddr, linked _ _ dstor]
    simp only [sbss, Image.secIdx, addrOf, qro']
    have hoff : s.offset.val = 0 + q.offset.val := by
      have e1 := congrArg UScalar.val soff; have e2 := congrArg UScalar.val aoff; omega
    rw [hoff]
    apply bv_addr _ _ _ _ hA.symm
    have : q.offset.val / 8 * 8 ≤ q.offset.val ∧ q.offset.val < q.offset.val / 8 * 8 + 8 := by omega
    have hb1 : A false + 8 * (q.offset.val / 8) + 8 ≤ 2 ^ 64 := by simpa [qro'] using hb0
    omega

/-! ## `LIT-AREA-VISIBLE`: the heap view reads the constant area -/

/-- **The heap view sees the literals** (`LIT-AREA-VISIBLE`, discharging `litWordRepr_of_check`'s
`sees` for `h := heapView`, `area := prog.literals`): in a state whose young generation ends at or
below `heap_limit` (`Separated`) and whose heap outside it is separated (`OffSeparated`, with its
literal conjunct `offLitsApart`, #2004), `heapView` reads every word of the constant area as it
is. `heapView` reads the young generation `[youngLo, heap reg)` from memory, else `proc.off`, else
`prog.literals`: a literal word is apart from every `off` word, so `off` has none there, and it
ends at or below `youngLo` or starts at or above `heap_limit ≥ heap reg`, so it is not young. -/
theorem heapView_sees_literals {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi}
    {prog : MachEv.Prog} {s : MachEv.State W}
    (sep : MachEv.Separated arch abi s) (offSep : MachEv.OffSeparated abi prog s) :
    ∀ a x, prog.literals a = some x → (MachEv.heapView arch prog s).stable a = some x := by
  intro a x hx
  have hoff : s.proc.off a = none := by
    cases e : s.proc.off a with
    | none => rfl
    | some y =>
      exfalso
      have := MachEv.OffSeparated.offLitsApart offSep a (by simp [e]) a (by simp [hx])
      omega
  have hor : ((s.proc.off a).orElse fun _ => prog.literals a) = some x := by simp [hoff, hx]
  obtain ⟨-, hyoung, -⟩ := offSep a (by rw [hor]; rfl)
  have hle := sep.1
  unfold MachEv.heapView
  dsimp only
  rw [if_neg]
  · exact hor
  · rintro ⟨h1, h2⟩; omega

end BeamcProofs.Top.LitValue

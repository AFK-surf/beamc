import BeamcProofs.Top.LitValue
import BeamcProofs.Top.LiteralMapKeys
import BeamcProofs.Top.LitSnapFinal
import BeamcProofs.Top.LitTables
import BeamcProofs.Top.NativeEncodedInX86Cert
import BeamcProofs.Top.NativeFinish

/-!
# `litSees_of_run`: a certified run's literal `LeaSym`s point at their values

For every certified linux-x86_64 run, every literal `LeaSym d (.Literal n)` of the selected program
whose literal kinds the value half covers (`LitKindsCovered`) has its symbol placed by the linker
(`LoadsImage.linkData`), and any heap view that reads the loaded constant area (`LitAreaLoaded`,
the trusted META-LOAD clause, on the object's literal view `Image.litProg`) reads there a
representation of the literal's value (`LitWordRepr`).

The pieces:
* `finish_checked_lits` (gap 2): the certified validator ran `lits::check` on the encoding `out`,
  and the finished image keeps `out`'s symbols, relocations, storage size and literal areas.
* `leaLit_reloc`: the certified validator gives every literal `LeaSym` its `X86Pc32` relocation
  to `symRefName` (`local_env_leaLit`).
* `lits::check` (`check_spec`): that name reads back as `n` (`NamesLit`), every relocation naming
  a literal names a symbol the image defines (`refs_defined` on `image_refs`), the storage symbol
  is well formed (`area_symbols`).
* `DriverAgrees`' `LitAgrees` (gap 3, META-DRIVER): the object's literal view is the image, or it
  passed `objlits::check` against the image's snapshot (`objlits_areas`, `objlits_places`,
  `objlits_refs_defined`, `objlits_area_symbols`).
* `litWordRepr_of_view` (`Top/LitValue.lean`) puts them together.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.EncInX86

open beamc_core BeamcCore.Mach BeamcCore.Verify
open BeamcProofs BeamcProofs.X86 BeamcProofs.Sim BeamcProofs.EncodeVerify
open BeamcProofs.Sim.VerifyLocalX86 (NarrowWit)
open BeamcProofs.EncodeVerify.Certified (verify_certified_narrowKinds verify_certified_opKinds)

/-- **A literal `LeaSym` is relocated to its literal's name** on the certified build
(`local_env_leaLit` without its kind premises). -/
theorem leaLit_reloc {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok (reds, addrs, rets)))
    {g : Nat} {f : mach.PhysMachFunction} (hf : prog.functions.val[g]? = some f)
    {k : Nat} {d : Std.U8} {n : Std.U32} (hop : f.ops.val[k]? = some (.LeaSym d (.Literal n))) :
    ∃ r ∈ out.relocs.val, r.symbol = symRefName prog (.Literal n) := by
  obtain ⟨hcs, hl⟩ := verify_certified_narrowKinds prog out w _ h
  have hok := verify_certified_opKinds prog out w _ h
  have hw : NarrowWit prog w :=
    ⟨fun _ v _ st hv hst => (hcs v (List.mem_of_getElem? hv) st (List.mem_of_getElem? hst)).2.2.1,
      fun _ v _ st hv hst => (hcs v (List.mem_of_getElem? hv) st (List.mem_of_getElem? hst)).2.1,
      hok.1⟩
  have hnk := narrowKinds_of_certified hcs
  have hnk' : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step), w.steps.val[i]? = some v → v.val[j]? = some st →
      VerifyLocalX86.NarrowKind st := by
    intro i v j st hv hst
    have := hnk i j st (by simp [fnSteps, hv, hst])
    simpa [VerifyLocalX86.NarrowKind] using this
  have hkop := VerifyLocalX86.layout_kind_op ht hl hw hnk'
  have hkEnv : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), prog.functions.val[i]? = some f →
      w.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      (∀ d l, op ≠ .PrimDesc d l) → BeamcProofs.Top.EnvEffectOp op →
      st.kind = encode.verify.STEP_OP := by
    intro i f v j st op hf hv hst hop hnp he
    exact hkop i f v j st op hf hv hst hop (envOp_rule hnp he).1 (envOp_rule hnp he).2
  have hi : g < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨_, -, ⟨r, hr, -, hs, -⟩, -⟩ := VerifyLocalX86.local_env_leaLit ht hl hw hkEnv g hi k d n
    (by rw [VerifyLocalX86.fnOps_of hf]; exact hop)
  exact ⟨r, hr, hs⟩

end BeamcProofs.Top.EncInX86

namespace BeamcProofs.Top.LitSees

open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.Top.LitValue
open BeamcProofs.EncodeVerify
open BeamcProofs.Top.General (CertifiedRun)

/-! ## Small facts -/

theorem find_congr {a b : encode.CompiledProgram} (hsym : a.symbols = b.symbols) (nm : Str) :
    encode.verify.lits.find a nm = encode.verify.lits.find b nm := by
  simp only [encode.verify.lits.find, encode.verify.lits.find_loop,
    encode.verify.lits.find_loop.body, hsym]

theorem pure_offset_congr {a b : encode.CompiledProgram} (hsym : a.symbols = b.symbols) :
    encode.verify.objlits.pure_offset a = encode.verify.objlits.pure_offset b := by
  simp only [encode.verify.objlits.pure_offset, encode.verify.lits.find_pure, find_congr hsym, hsym]

/-- A symbol in `.rodata` at or after `pure`, or in `.bss`, has a place. -/
theorem place_of_bound {s : encode.DefinedSymbol} {pure : Std.U32}
    (h : (s.section = .Rodata ∧ pure.val ≤ s.offset.val) ∨ s.section = .Bss) :
    ∃ a, encode.verify.objlits.place_of s pure = ok (some a) := by
  unfold encode.verify.objlits.place_of
  rcases h with ⟨hs, hle⟩ | hs
  · obtain ⟨z, hz, -⟩ := BeamcProofs.usub_ok s.offset pure hle
    have hge : s.offset ≥ pure := hle
    simp only [hs, encode.SymSection.Insts.CoreCmpPartialEqSymSection.eq,
      encode.SymSection.read_discriminant, bind_ok]
    simp [hge, hz]
  · simp [hs, encode.SymSection.Insts.CoreCmpPartialEqSymSection.eq,
      encode.SymSection.read_discriminant]

/-- The first symbol of a name. -/
theorem first_named {l : List encode.DefinedSymbol} {nm : String} (h : ∃ s ∈ l, s.name = nm) :
    ∃ (i : Nat) (s : encode.DefinedSymbol), l[i]? = some s ∧ s.name = nm ∧
      ∀ j < i, ∀ y, l[j]? = some y → y.name ≠ nm := by
  classical
  have hex : ∃ i : Nat, ∃ s : encode.DefinedSymbol, l[i]? = some s ∧ s.name = nm := by
    obtain ⟨s, hs, hn⟩ := h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
    exact ⟨i, s, hi, hn⟩
  obtain ⟨s, hs, hn⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, s, hs, hn, fun j hj y hy hyn => Nat.find_min hex hj ⟨y, hy, hyn⟩⟩

theorem nameIdx {y : encode.DefinedSymbol} {nm : String} {n : Std.U32}
    (named : ObjLits.nameLit nm = ok (some n)) (hy : y.name = nm) :
    ObjLits.litIndexOf y = ok (some n) := by
  unfold ObjLits.nameLit at named
  unfold ObjLits.litIndexOf; rw [hy]; exact named

/-! ## The object's literal view, either case of `LitAgrees` -/

/-- **One literal, from the image's checks and `LitAgrees`**: `out` is what `lits::check`
accepted, `final` the finished image (same symbols, relocations and storage size, decoding to
`out`'s areas), `nm` the literal's name, relocated in `out`. -/
theorem litWordRepr_of_agrees {prog : mach.PhysMachProgram} {out final : encode.CompiledProgram}
    {p : BeamcCore.Opt.ssa.SsaProgram} {obj : Image} {link : Frontend.Linkage} {h : HeapView}
    {n : Std.U32} {nm : String}
    (lits : prog.literals = p.literals)
    (checked : encode.verify.lits.check prog out = .ok (.Ok ()))
    (hsym : final.symbols = out.symbols) (hrel : final.relocs = out.relocs)
    (hbss : final.literal_bss_size = out.literal_bss_size)
    (hdecF : ∀ d, encode.verify.lits.decode_areas out = .ok (.Ok d) →
      encode.verify.lits.decode_areas final = .ok (.Ok d))
    (agrees : LitAgrees obj (Image.ofProgram final))
    (linked : ∀ S q, obj.dataSyms S = some q →
      link.dataAddr S = some (link.dataBase q.1 + BitVec.ofNat 64 q.2))
    {area : Mem} (loaded : ∀ v, obj.litProg = some v → LitAreaLoaded link v area)
    (sees : h.Sees area)
    (hlen : n.val < p.literals.val.length) (kinds : LitKindsCovered p n.val) (mk : MapKeysDistinct p)
    (named : ObjLits.nameLit nm = .ok (some n) ∧ "beamc_lit_".isPrefixOf nm = true)
    (referenced : ∃ r ∈ out.relocs.val, r.symbol = nm) :
    ∃ a, link.dataAddr nm = some a ∧ LitWordRepr h p n.val a ∧ a &&& 3#64 ≠ 3#64 := by
  obtain ⟨areas, hdec, pl, pure, hpure, -, allb, -, -, -, ⟨refs, hrefs, hdef⟩, harea⟩ :=
    Lits.check_spec checked
  obtain ⟨di, hdi, -⟩ := LitAreas.decode_areas_of_decode hdec
  obtain ⟨r, hr, hrs⟩ := referenced
  have rname : ObjLits.nameLit r.symbol = ok (some n) := by rw [hrs]; exact named.1
  rcases agrees with ⟨hprog, hds⟩ | ⟨vo, vi, snap, outside, hvo, hvi, hds, hs, hc⟩
  · -- the object's literal view is the finished image
    have hv : obj.litProg = some final := hprog
    have defined : ∃ s ∈ final.symbols.val, s.name = nm := by
      have hm := ObjLits.image_refs_spec hrefs r hr n rname
      obtain ⟨s, hs, hsn⟩ := ObjLits.refs_defined_spec hdef r.symbol
        (by simpa [alloc.vec.Vec.deref] using hm)
      exact ⟨s, by rw [hsym]; exact hs, hsn.trans hrs⟩
    refine litWordRepr_of_view lits checked (v := final)
      ⟨di, hdecF di hdi, fun di' hdi' => by
        rw [hdi] at hdi'; cases Result.ok_injective hdi'; exact ⟨rfl, rfl⟩⟩
      (first_named defined) ?_ ?_ hds linked (loaded final hv) sees hlen kinds mk named
    · intro s hs hsn pure' hpure'
      rw [hpure] at hpure'
      cases Result.ok_injective hpure'
      have hs' : s ∈ out.symbols.val := by rw [← hsym]; exact hs
      have hidx := nameIdx named.1 hsn
      obtain ⟨q, -, hb⟩ := allb s hs' n (by
        unfold Lits.litIdx; unfold ObjLits.litIndexOf at hidx; exact hidx)
      obtain ⟨a, ha⟩ := place_of_bound (s := s) (pure := pure) (by
        rcases hb with ⟨h1, h2, -⟩ | ⟨h1, -⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr h1)
      exact ⟨pure, s, a, by rw [pure_offset_congr hsym]; exact hpure, hs', hidx, ha, ha⟩
    · rw [hsym, hbss]
      exact LitAreas.area_symbols_storage harea
  · -- the object's literal view `vo` passed the object check against the image's snapshot
    have hvi' : vi = final := by
      have e : (Image.ofProgram final).litProg = some final := rfl
      exact (Option.some.inj (e.symm.trans hvi)).symm
    rw [hvi'] at hs
    have defined : ∃ s ∈ vo.symbols.val, s.name = nm := by
      obtain ⟨s, hs, hsn⟩ := ObjLits.objlits_refs_defined hs hc r (by rw [hrel]; exact hr) n rname
      exact ⟨s, hs, hsn.trans hrs⟩
    obtain ⟨di', dv, hdi', hdv, hsame, -, -⟩ := ObjLits.objlits_areas hs hc
    rw [hdecF di hdi] at hdi'
    cases Result.ok_injective hdi'
    obtain ⟨ero, est⟩ := LitAreas.same_areas_eq hsame
    obtain ⟨pi, pv, hpi, hpv, places⟩ := ObjLits.objlits_places hs hc
    have hpi' : pi = pure := by
      rw [pure_offset_congr hsym, hpure] at hpi
      have := Result.ok_injective hpi
      cases this; rfl
    subst hpi'
    refine litWordRepr_of_view lits checked (v := vo)
      ⟨dv, hdv, fun di' hdi'' => by
        rw [hdi] at hdi''; cases Result.ok_injective hdi''
        exact ⟨ero, est⟩⟩
      (first_named defined) ?_ (LitAreas.area_symbols_storage (LitAreas.objlits_area_symbols hc))
      hds linked (loaded vo hvo) sees hlen kinds mk named
    intro s hs' hsn pure' hpure'
    rw [hpure] at hpure'
    cases Result.ok_injective hpure'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs'
    obtain ⟨-, -, -, t, a, ht, htn, hpt, hps⟩ := places i s n hi (nameIdx named.1 hsn)
    exact ⟨pv, t, a, hpv, by rw [← hsym]; exact ht, htn, hpt, hps⟩

/-! ## `litSees_of_run` -/

/-- **The literal addresses of a run in any certified build mode** (the strict checker's or Route B's,
CUT-SWITCH: nothing here reads which one accepted the selection): a literal `LeaSym` of covered kinds names a
linked address, a list or boxed pointer (LIT-NONIMM), that represents the literal's value. -/
theorem litAt_of_spec {mode : Std.U64} (hmode : certified mode = true) {prod : Production} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img obj : Image}
    {St World : Type} {model : NativeModel St World} {literals : ConstArea}
    {extra : Slice BeamcCore.Opt.ssa.FuncId} {eR e1 : prod.Ends}
    (spec : CompileSpec mode raw .LinuxX86_64 witness extra st)
    (finished : prod.Finished mode eR st.beam st.mach .LinuxX86_64 img e1)
    (agrees : DriverAgrees obj img)
    (linkData : model.LinkData obj)
    (loaded : ∀ v, obj.litProg = some v → LitAreaLoaded model.link v literals) :
    ∀ (g : Nat) (f : mach.PhysMachFunction), st.mach.functions.val[g]? = some f →
    ∀ (k : Nat) (d : Std.U8) (n : Std.U32), f.ops.val[k]? = some (.LeaSym d (.Literal n)) →
      LitKindsCovered (loweredProgram st.optimized st.low) n.val →
      ∃ a, model.link.dataAddr (symRefName st.mach (.Literal n)) = some a ∧
        a &&& 3#64 ≠ 3#64 ∧ ∀ h : HeapView, h.Sees literals →
          LitWordRepr h (loweredProgram st.optimized st.low) n.val a := by
  intro g f hf k d n hop kinds
  obtain ⟨final, hfin, rfl, -⟩ := finished
  rw [hmode] at hfin
  obtain ⟨out, w, ⟨reds, addrs, rets⟩, hv, checked, hsym, hrel, hbss, htgt, hdecF⟩ :=
    LitSnap.finish_checked_lits _ _ _ _ _ _ hfin
  obtain ⟨_, _, _, _, _, -, hft, -, -, -, -, -, -, -, -, -, ht0⟩ := finish_checked_ok _ _ _ _ _ _ _ hfin
  have ht : out.target = .LinuxX86_64 := htgt.symm.trans (hft.trans ht0)
  have lits := LitTables.mach_literals spec
  -- map keys are distinct: `check_narrow`'s `map_keys_distinct` on the lifted program, whose
  -- literals the certified build does not optimise (`OptimizeStep`: the optimized program is it)
  have mk : MapKeysDistinct (loweredProgram st.optimized st.low) := by
    have narrow : BeamcCore.Lift.ssa.program.check_narrow st.beam st.core true = ok (.Ok ()) := by
      have h := spec.narrow; rw [hmode] at h; exact h
    have hopt : st.optimized = st.core := by
      have h := spec.optimized; unfold OptimizeStep at h; rw [hmode] at h
      exact h.2
    have lt : BeamcProofs.Opt.Extracted.CoreToFullSsa.literalTable (loweredProgram st.optimized st.low) =
        BeamcProofs.Opt.Extracted.CoreToFullSsa.literalTable st.core := by
      rw [← hopt]; rfl
    intro j keys values hn ks hks
    rw [lt] at hks
    have hn' : st.core.literals.val[j]? = some (.Map keys values) := by rw [← hopt]; exact hn
    exact LiteralMapKeys.literal_map_pool_keys_nodup_of_narrow narrow hn'
      (hks.imp fun {_ _} e => by simp [LiteralMapKeys.litVal, e])
  obtain ⟨-, -, -, -, _, -, -, -, -, -, -, -, -, hlit⟩ := agrees
  -- the literal's name
  obtain ⟨-, -, -, -, -, -, -, names, lea, -⟩ := Lits.check_spec checked
  have hlen : n.val < st.mach.literals.val.length :=
    lea f (List.mem_of_getElem? hf) _ (List.mem_of_getElem? hop) d n rfl
  obtain ⟨nm, hsr, hidx⟩ := names n hlen
  have hnm : symRefName st.mach (.Literal n) = nm := symRefName_eq hsr
  have named : ObjLits.nameLit nm = .ok (some n) ∧ "beamc_lit_".isPrefixOf nm = true :=
    ⟨by unfold ObjLits.nameLit; exact hidx, Lits.literal_index_prefix hidx⟩
  obtain ⟨r, hr, hrs⟩ := EncInX86.leaLit_reloc ht hv hf hop
  rw [hnm] at hrs ⊢
  have one : ∀ h : HeapView, h.Sees literals →
      ∃ a, model.link.dataAddr nm = some a ∧ LitWordRepr h (loweredProgram st.optimized st.low) n.val a ∧
        a &&& 3#64 ≠ 3#64 :=
    fun h sees => litWordRepr_of_agrees lits checked hsym hrel hbss hdecF hlit linkData loaded sees
      (by rw [← lits]; exact hlen) kinds mk named ⟨r, hr, hrs⟩
  obtain ⟨a, ha, -, ptr⟩ := one ⟨literals, fun _ => none, literals⟩
    (fun _ _ hx => ⟨hx, Option.isSome_iff_exists.mpr ⟨_, hx⟩⟩)
  refine ⟨a, ha, ptr, fun h sees => ?_⟩
  obtain ⟨a', ha', hrep, -⟩ := one h sees
  rw [ha] at ha'
  cases ha'
  exact hrep

/-- **`litSees_of_run` in any certified build mode** (`litAt_of_spec` without the pointer tag). -/
theorem litSees_of_spec {mode : Std.U64} (hmode : certified mode = true) {prod : Production} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img obj : Image}
    {St World : Type} {model : NativeModel St World} {literals : ConstArea}
    {extra : Slice BeamcCore.Opt.ssa.FuncId} {eR e1 : prod.Ends}
    (spec : CompileSpec mode raw .LinuxX86_64 witness extra st)
    (finished : prod.Finished mode eR st.beam st.mach .LinuxX86_64 img e1)
    (agrees : DriverAgrees obj img)
    (linkData : model.LinkData obj)
    (loaded : ∀ v, obj.litProg = some v → LitAreaLoaded model.link v literals) :
    ∀ (g : Nat) (f : mach.PhysMachFunction), st.mach.functions.val[g]? = some f →
    ∀ (k : Nat) (d : Std.U8) (n : Std.U32), f.ops.val[k]? = some (.LeaSym d (.Literal n)) →
      LitKindsCovered (loweredProgram st.optimized st.low) n.val →
      ∃ a, model.link.dataAddr (symRefName st.mach (.Literal n)) = some a ∧
        ∀ h : HeapView, h.Sees literals →
          LitWordRepr h (loweredProgram st.optimized st.low) n.val a := by
  intro g f hf k d n hop kinds
  obtain ⟨a, ha, -, repr⟩ := litAt_of_spec hmode spec finished agrees linkData loaded g f hf k d n hop kinds
  exact ⟨a, ha, repr⟩

/-- **`litSees_of_run`**: on every certified linux-x86_64 run whose loaded object agrees with the
image (`DriverAgrees`) and is linked as `LoadsImage.linkData` says, every literal `LeaSym` of the
selected program whose literal kinds are covered names a linked address, and every heap view that
reads the loaded constant area (`LitAreaLoaded` on the object's literal view) represents the
literal's value there. -/
theorem litSees_of_run {prod : Production} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img obj : Image}
    {St World : Type} {model : NativeModel St World} {literals : ConstArea}
    (run : CertifiedRun prod raw .LinuxX86_64 witness st img)
    (agrees : DriverAgrees obj img)
    (linkData : model.LinkData obj)
    (loaded : ∀ v, obj.litProg = some v → LitAreaLoaded model.link v literals) :
    ∀ (g : Nat) (f : mach.PhysMachFunction), st.mach.functions.val[g]? = some f →
    ∀ (k : Nat) (d : Std.U8) (n : Std.U32), f.ops.val[k]? = some (.LeaSym d (.Literal n)) →
      LitKindsCovered (loweredProgram st.optimized st.low) n.val →
      ∃ a, model.link.dataAddr (symRefName st.mach (.Literal n)) = some a ∧
        ∀ h : HeapView, h.Sees literals →
          LitWordRepr h (loweredProgram st.optimized st.low) n.val a := by
  obtain ⟨_, _, _, spec, -, finished⟩ := run
  exact litSees_of_spec certified_certifiedMode spec finished agrees linkData loaded

end BeamcProofs.Top.LitSees

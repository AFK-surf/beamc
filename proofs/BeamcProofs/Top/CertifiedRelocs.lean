import BeamcProofs.Top.General
import BeamcProofs.Top.OrchExports
import BeamcProofs.EncodeVerifyRelocs

/-! # CERT-RT-RELOCS: the certified image relocates only against modelled runtime callees (E1)

A general invariant of the certified build, for every certified run (not only F0): every `.text`
and `.data.rel.ro` relocation of the image's object names a symbol the object defines or the
symbol of a certified runtime callee (`EncodeVerify.Relocs.CertifiedRtName`: the admitted rows of
`RT_ENTRIES`, listed by `certifiedRtName_fourteen`, `grow` among them since `STACK-EXIT` closed and `GcAlloc`
since `GCALLOC-NOT-INSTANTIATED` closed, `BifCmp`, `MakeFun`, `Prim`, `ApplyMfa`, `BifAdd`, `BifSub` and `Send` the last; named by the encoder's `NativeThunk::func_symbol`). This is the quantifier domain of
the trusted thunk-return clause (`THUNK-RETURN`): no relocated runtime callee is `unmodeledRow`.

Why: the certified validator `verify_encoded_layout_certified` refuses, fail closed, any other
relocation (`runtime_relocs_modeled`, `EncodeVerify.Relocs.verify_certified_relocs`), and
`finish_checked` returns the validated encoding with the same relocations and symbols
(`Orch.Exports.finish_checked_certified`). -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top

open BeamcCore.Opt BeamcProofs.EncodeVerify.Relocs

/-- `finish_checked` accepting in the certified build: every relocation of the image it returns is
modelled. -/
theorem finish_checked_relocs {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    (m : BeamcCore.Mach.mach.PhysMachProgram) (target : Target)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target true = ok (.Ok img, e1)) :
    ∀ r ∈ img.relocs.val ++ img.relro_relocs.val, RelocModeled img r := by
  obtain ⟨out, w, x, hv, hrel, hrelro, hsym⟩ :=
    Orch.Exports.finish_checked_certified ends e0 e1 m target true rfl img h
  have modeled := verify_certified_relocs m out w x hv
  intro r hr nm hname
  rw [hrel, hrelro] at hr
  rcases modeled r hr nm hname with ⟨s, hs, n, hn, hval⟩ | hrt
  · exact .inl ⟨s, by rw [hsym]; exact hs, n, hn, hval⟩
  · exact .inr hrt

/-- **CERT-RT-RELOCS**: the object of every certified run relocates only against its own symbols
and the certified runtime callees. -/
theorem General.certifiedRun_relocs {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {st : Stages} {img : Image}
    (run : General.CertifiedRun prod raw target witness st img) :
    ∃ out : BeamcCore.Verify.encode.CompiledProgram, img = Image.ofProgram out ∧
      ∀ r ∈ out.relocs.val ++ out.relro_relocs.val, RelocModeled out r := by
  obtain ⟨eR, extra, e1, _, _, out, hfin, himg, -⟩ := run
  rw [certified_certifiedMode] at hfin
  exact ⟨out, himg, finish_checked_relocs prod.ends eR e1 st.mach target out hfin⟩

end BeamcProofs.Top

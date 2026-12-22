import BeamcProofs.Top.NativeFinishExports
import BeamcProofs.Top.NativeInstX86Of

/-!
# `InstX86Layout` of a certified run (owner K2)

`instX86Layout_of_finish`: the layout properties of `instX86` for the image a certified
`finish_checked` writes (`img = Image.ofProgram final`), with `out` / `w` / `addrs` the validated
encoding `finish_checked_ok` reads off it:

* `xentries`: the certified validator's x-entry check (Front B, `xentries_of_certified`);
* `exportsAtEntries`: the finished image's export table names x-entries (Front B,
  `exportsAtEntries_of_finish`; `final.funcs = out.funcs`, so the x-entries are `out`'s);
* `xretNotEntry` / `xretNe` (V1b `entry_points`, not yet on this branch) and `frameFits` (Front B
  over L1 #1377) stay named.
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open beamc_core BeamcCore.Opt BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

theorem x86XEntryOf_funcs {a b : encode.CompiledProgram} (h : a.funcs = b.funcs) (g : Nat) :
    x86XEntryOf a g = x86XEntryOf b g := by
  unfold x86XEntryOf; rw [h]

/-- **The layout of `instX86` at a certified run's image.** -/
theorem instX86Layout_of_finish {E : Type} {ends : BeamcCore.Orch.PipelineEnds E} {eR e1 : E}
    {st : Stages} {target : Target} {final out : encode.CompiledProgram} {w : encode.EncodeWitness}
    {sites addrs rets} {bootRet : BitVec 64} {literals : ConstArea}
    {bifOfKey : Nat → Option (Nat × Nat × Nat)} {dataAddr : String → Option (BitVec 64)}
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach target true = ok (.Ok final, e1))
    (hv : encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (sites, addrs, rets)))
    (hfun : final.funcs = out.funcs)
    -- V1b `entry_points` (xret part)
    (xretNotEntry : x86FuncAt out st.mach.functions.val.length (BitVec.ofNat 64 (x86XRetAddr out)) = none)
    (xretNe : BitVec.ofNat 64 (x86XRetAddr out) ≠ 0)
    -- Front B over L1 #1377
    (frameFits : (instX86 st (Image.ofProgram final) out w addrs bootRet literals bifOfKey dataAddr).prog.FrameFits
      Arch.x86)
    (bifKeys : bifOfKey = directBifKeyOf st.mach.atom_table.val) :
    InstX86Layout st (Image.ofProgram final) out w addrs bootRet literals bifOfKey where
  xretNotEntry := xretNotEntry
  xretNe := xretNe
  xentries := ExportsX86Cert.xentries_of_certified hv
  exportsAtEntries := fun m f a e he => by
    obtain ⟨g, hg, hx⟩ := FinishExports.exportsAtEntries_of_finish ends eR st.mach target final e1 hfin
      m f a e he
    exact ⟨g, hg, by rw [hx, x86XEntryOf_funcs hfun]⟩
  frameFits := frameFits
  bifKeys := bifKeys

end BeamcProofs.Top

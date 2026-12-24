import BeamcProofs.CertCheck.SegprodGcSiteDispatch
import BeamcProofs.RouteB.Checker.GcStubRun
import BeamcProofs.Top.CutProg

/-!
# `StubStat` of an accepted program (GC-TGT; V1b)

`GcStubRun.StubStat` is what the cold stubs of a function ask of it. Here it is read off an accepted
`check_program_cut` on x86-64, for the whole program `CutProg.wprog` of its data:

* `mf`: the certificate's function is the linked program's (`LinkedX86`, `CutProg.progIn_of`);
* `fits`: `produce` accepted its frame (`frame_fits_of_produce`);
* `frame`: the frame the producer reads is that of a `FrameEnter` (`FramedOf`), and the structural checks have every
  `FrameEnter` carry the function's frame size (`ProgStruct.frameOk`);
* `regs`: the producer's register roles are x86-64's (`CallsOf.ri`).
* `still`, `words`, `noLoop`, `roomRegs`: the producer's own checks of a stub (`stub_scan_op`, `stub_at`) and of the
  inline heap check (`heap_check_regs`), true of every function and every producer state.

`stubStat_of` puts them together.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.StubStatOf

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodGcStub (heap_room_regs stub_at_back_ne)
open BeamcProofs.CertCheck.StructProg (ProgStruct)
open BeamcProofs.RouteB.Checker.GcStubRun (StubStat)
open BeamcProofs.RouteB.Checker.StubStill (Still WordsKept)
open BeamcProofs.Sim
open BeamcProofs.Top.CutCtxOf
open BeamcProofs.Top.CutProg

variable {World : Type} {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
  {certs : Slice BeamcCore.Opt.certfmt.Cert} {sigs : Slice (U32 × U32)} {E : CutEnv World}
  {p : BeamcCore.Opt.ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  {D : Nat → CutFnData} {W : Nat → SegCalls}

/-- **The certificate's function is the program's** (`StubStat.mf`). -/
theorem mfIn_of (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W) {g : Nat}
    (hg : g < mach'.functions.val.length) :
    BeamcProofs.Sim.F0.CertBridge.MfIn E.arch.csrs E.prog g (W g).mf := by
  have h := (progIn_of L).mfIn g hg
  rw [L.arch, A.mf g hg, ← (List.getElem?_eq_some_iff.mp (A.acc g hg).mf).2]
  exact h

/-- **The function's frame fits** (`StubStat.fits`). -/
theorem fits_of (A : ProgData low mach' certs sigs E p t D W) {g : Nat} (hg : g < mach'.functions.val.length) :
    mach_verify.segprod.frame_fits (W g).mf = ok true := by
  obtain ⟨_, _, -, hprod, -⟩ := (A.acc g hg).segs
  rw [A.mf g hg]
  exact BeamcProofs.CertCheck.SegprodGcSiteDispatch.frame_fits_of_produce hprod

/-- **The frame the producer reads is the function's** (`StubStat.frame`). -/
theorem frame_of (st : ProgStruct low mach') (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    {g : Nat} (hg : g < mach'.functions.val.length) {f : U32} (hf : (W g).p0.frame = some f) :
    f.val = (W g).mf.frame_size.val := by
  obtain ⟨_, framed, -⟩ := (A.calls g hg).start
  obtain ⟨k, hk⟩ := framed.2.2 f hf
  have M := mfIn_of L A hg
  have hop : E.prog.opAt g k = some (.FrameEnter f) := by
    simp [MachEv.Prog.opAt, M.hops, hk]
  rw [← M.frame]
  exact (st.frameOk (progIn_of L) (.inl hop)).2.2.2.1.symm

/-- **The producer's register roles are x86-64's** (`StubStat.regs`). -/
theorem regs_of (A : ProgData low mach' certs sigs E p t D W) {g : Nat} (hg : g < mach'.functions.val.length) :
    mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok (W g).p0.ri := by
  obtain ⟨ri, hri, hregs⟩ := (A.calls g hg).ri
  simp only [mach.reg_info, BeamcCore.Mach.mach.reg_info, Result.ok.injEq] at hri
  subst hri
  exact hregs

/-- **A growth in a cold stub comes after nothing but labels** (`StubStat.still`). -/
theorem still_of (mf : BeamcCore.Mach.mach.PhysMachFunction) : Still mf := by
  intro p frame a b n h hop
  obtain ⟨-, op, ho, hs⟩ := h
  obtain rfl := Option.some.inj (ho.symm.trans hop)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2⟩ := hs
  exact ⟨h1, h2⟩

/-- **A register move into the second argument register clears the words read** (`StubStat.words`). -/
theorem words_of (mf : BeamcCore.Mach.mach.PhysMachFunction) : WordsKept mf := by
  intro p frame a b d s h hop hd
  obtain ⟨-, op, ho, hs⟩ := h
  obtain rfl := Option.some.inj (ho.symm.trans hop)
  obtain ⟨-, -, keep, -⟩ := hs
  obtain ⟨a1, ha1, clear, -⟩ := keep.has_words
  exact clear (Option.some.inj (hd.symm.trans ha1))

/-- **`StubStat` of every function of an accepted program** on x86-64. -/
theorem stubStat_of (st : ProgStruct low mach') (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    {rd : RunData} {g : Nat} (hg : g < mach'.functions.val.length) :
    StubStat (wprog E p t mach'.functions.val.length D W rd) g where
  mf := mfIn_of L A hg
  fits := fits_of A hg
  frame _ hf := Nat.le_of_eq (frame_of st L A hg hf)
  regs := regs_of A hg
  still := still_of _
  words := words_of _
  noLoop _ _ _ h := (stub_at_back_ne h).symm
  roomRegs _ _ _ _ _ _ _ _ h hne h1 h2 :=
    have r := heap_room_regs h hne h1 h2
    ⟨r.1, r.2.1, r.2.2.1⟩

end BeamcProofs.Top.StubStatOf

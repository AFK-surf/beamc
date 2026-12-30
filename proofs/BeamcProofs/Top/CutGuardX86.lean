import BeamcProofs.Top.CodeStaticCut
import BeamcProofs.Top.CutNparams
import BeamcProofs.Top.MachSimRunLC
import BeamcProofs.Top.NativeAheadInstX86
import BeamcProofs.Top.NativeInstX86Of
import BeamcProofs.RouteB.Checker.RunGuard

/-!
# The guard along the runs of a CUT build on x86-64 (K2, CUT-P-GUARD)

`RunGuard.guardRuns_of_walk` at `instX86`, the instance the native hop and the selection hop are stated
at (`guardRuns_instX86`). The static premises come from the build's own checks:

* `CodeStatic` from the accepted `check_program_cut` (`codeStatic_of_cut`, V1b). `beamc_xret` is no
  function entry: the validated layout (`xret_facts`); the flags: `x86ConstsOf`;
* `RowsOf` from the object's stack map (`ProgOfImage`): a call the collector walks (`WalkedCallAt`: none is
  `CallRt BifCmp`, whose call may have no row) has its row, and the boot landing has none (`entryNoRow_of_layout`);
* the runtime table's facts hold of the concrete table; an export's address is the x-entry of a function with at most
  256 parameters (`xentries_inst`: the finished image's exports, and CUT-NPARAMS).

What the walk owes (`WalkFacts`: GUARD-WALK, GUARD-PRE, GUARD-LINK) and the landing value
(GUARD-LANDING) stay premises. `WalkFacts` is asked for every depth table with `CodeStatic`: the one
the check gives is under an `∃`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutGuardX86

open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.RouteB.Checker (ReachFromM)
open BeamcProofs.RouteB.Checker.CutGuard (GuardRuns)
open BeamcProofs.RouteB.Checker.CutGuardOf
open BeamcProofs.RouteB.Checker.FrameChain (RowsOf callRt_of_callee)
open BeamcProofs.RouteB.Checker.RunGuard
open BeamcProofs.RouteB.Checker.RunFrames (XEntry)
open BeamcProofs.RouteB.Checker.RunProbe (limFacts_abiTable)
open BeamcProofs.Top.General

variable {World : Type}

/-- **The object's rows are those of a program it describes**, when the boot landing has none: `RowsOf` and
`ProgOfImage.walked` leave out the same call, `CallRt BifCmp`. -/
theorem rowsOf_of_progOfImage {arch : Arch} {obj : Image} {literals : ConstArea} {bootRet : BitVec 64}
    {prog : Prog} {tbl : AbiTable World} (pio : ProgOfImage arch obj literals bootRet prog tbl)
    (entryNoRow : objRows arch obj bootRet.toNat = none) : RowsOf prog (objRows arch obj) where
  row g pc walked := by
    obtain ⟨safe, notCmp⟩ := walked
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (pio.walked g pc safe fun h =>
      let ⟨n, op⟩ := callRt_of_callee h
      notCmp n op)
    obtain ⟨l, hl, perm⟩ := pio.stackRoots g pc e safe he
    refine ⟨stackMapRoots arch e, ?_, l, hl, perm⟩
    unfold objRows
    rw [he, ← pio.frameSize g pc e safe he]
    rfl
  boot := by rw [pio.entryRet]; exact entryNoRow

/-- The accepted `check_program_cut` of a certified build with CUT-SWITCH on. -/
theorem check_of_compileSpec {mode raw target witness extra st}
    (cs : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    (cut : cutSwitch mode = true) :
    ∃ fi, BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut st.low target st.mach
      (alloc.vec.Vec.deref witness.cut_certs) = ok (fi, BeamcCore.CertCheck.opt_verify.VALID) := by
  obtain ⟨fi, code, h, hc⟩ := cs.cutChecked cert cut
  have e : code = BeamcCore.CertCheck.opt_verify.VALID := by
    have e1 : code = BeamcCore.Orch.opt_verify.VALID := by simpa using hc
    rw [e1]
    first
    | rfl
    | (unfold BeamcCore.Orch.opt_verify.VALID BeamcCore.CertCheck.opt_verify.VALID <;> rfl)
  subst e
  exact ⟨fi, h⟩

/-- **`GuardRuns` of a program of the build** with `CodeStatic`, at an object of a validated encoding.
`hsm` and `htext` tie the object's tables to that encoding (`finish_checked_ok`); `lt` is
`BootsAtExports`'. -/
theorem guardRuns_of_static {mach : mach.PhysMachProgram} {final out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {sites : alloc.vec.Vec (Std.U32 × Std.U32)}
    {steps : alloc.vec.Vec (alloc.vec.Vec Std.U32)}
    {rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))} {obj : Image} {bootRet : BitVec 64}
    {literals : ConstArea} {runtime : Runtime World} {s0 : MachEv.State World} {P : Prog}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {f : Nat}
    (static : ∃ dep fl,
      CodeStatic P (abiTable (W := World) Arch.x86 reservedThunk unpackMfa exportOf) dep fl)
    (hfuncs : P.funcs = mach.functions.val.map (·.ops.val))
    (hv : encode.verify.verify_encoded_layout_certified mach out w = ok (.Ok (sites, steps, rets)))
    (htext : final.text = out.text) (hsm : final.stack_maps = out.stack_maps)
    (agrees : DriverAgrees obj (Image.ofProgram final)) (lt : obj.text.length < bootRet.toNat)
    (pio : ProgOfImage Arch.x86 obj literals bootRet P
      (abiTable (W := World) Arch.x86 reservedThunk unpackMfa exportOf))
    (entries : ∀ m f a w, exportOf m f a = some w → XEntry P w)
    (codes : ∀ w g, P.funcAt w = some g → XEntry P w)
    (entry : f < mach.functions.val.length) (init : MachEv.Init Arch.x86 abiReal P f s0)
    (walk : ∀ dep fl,
      CodeStatic P (abiTable (W := World) Arch.x86 reservedThunk unpackMfa exportOf) dep fl →
      ∀ t, ReachFromM Arch.x86 abiReal P
          (abiTable (W := World) Arch.x86 reservedThunk unpackMfa exportOf) runtime s0 t →
        t.outcome = .running →
        WalkFacts P (abiTable (W := World) Arch.x86 reservedThunk unpackMfa exportOf) dep t)
    (landing : ∀ t, ReachFromM Arch.x86 abiReal P
        (abiTable (W := World) Arch.x86 reservedThunk unpackMfa exportOf) runtime s0 t →
      LandingVal Arch.x86 abiReal P t) :
    GuardRuns Arch.x86 abiReal P (abiTable (W := World) Arch.x86 reservedThunk unpackMfa exportOf)
      (objRows Arch.x86 obj) runtime s0 := by
  obtain ⟨dep, fl, cs⟩ := static
  exact guardRuns_of_walk
    (rowsOf_of_progOfImage pio (entryNoRow_of_layout (certified_layout_same _ _ _ _ hv) htext hsm agrees lt))
    cs tblFacts_abiTable limFacts_abiTable (resolverRows_abiTable entries codes)
    (by rw [hfuncs, List.length_map]; exact entry) init (walk dep fl cs) landing

/-- **Every address `instX86`'s program names a function at is an x-entry**, of a function with at most 256
parameters (CUT-NPARAMS). -/
theorem xentry_of_funcAt {mode : Std.U64} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {img : Image} {bootRet : BitVec 64} {literals : ConstArea}
    {bifOfKey : Nat → Option (Nat × Nat × Nat)} {addrOf : String → Option (BitVec 64)}
    {out : encode.CompiledProgram} {w : encode.EncodeWitness} {steps : alloc.vec.Vec (alloc.vec.Vec Std.U32)}
    (cs : CompileSpec mode raw .LinuxX86_64 witness extra st) (cert : certified mode = true)
    (cut : cutSwitch mode = true) (v : BitVec 64) (g : Nat)
    (hg : (instX86 st img out w steps bootRet literals bifOfKey addrOf).prog.funcAt v = some g) :
    XEntry (instX86 st img out w steps bootRet literals bifOfKey addrOf).prog v := by
  have lt := (x86FuncAt_some hg).1
  refine ⟨g, hg, ?_, ?_⟩
  · show g < (st.mach.functions.val.map (·.ops.val)).length
    rw [List.length_map]
    exact lt
  · show ((st.mach.functions.val[g]?).map (·.nparams.val)).getD 0 ≤ 256
    rw [List.getElem?_eq_getElem lt]
    exact CutNparams.nparams_le_max_of_compileSpec cs cert cut g _ (List.getElem?_eq_getElem lt)

/-- **Every export's address at `instX86` is the x-entry of a function** of the program, with at most 256 parameters. -/
theorem xentries_inst {mode : Std.U64} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {obj : Image} {bootRet : BitVec 64} {literals : ConstArea}
    {addrOf : String → Option (BitVec 64)} {final out : encode.CompiledProgram} {w : encode.EncodeWitness}
    {sites : alloc.vec.Vec (Std.U32 × Std.U32)} {steps : alloc.vec.Vec (alloc.vec.Vec Std.U32)}
    {rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))}
    (cs : CompileSpec mode raw .LinuxX86_64 witness extra st) (cert : certified mode = true)
    (cut : cutSwitch mode = true)
    (enc : EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets) (m f a : Nat)
    (v : BitVec 64)
    (h : (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).exportOf m f a =
      some v) :
    XEntry (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).prog v := by
  simp only [instX86, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨g, hg⟩ := enc.exports m f a e he
  exact xentry_of_funcAt cs cert cut _ g hg

/-- **`GuardRuns` at `instX86`** of a CUT build: the first hop's guard along the runs the native hop is
proved on, from a start at any function `f`. -/
theorem guardRuns_instX86 {mode : Std.U64} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {final out : encode.CompiledProgram} {w : encode.EncodeWitness}
    {sites : alloc.vec.Vec (Std.U32 × Std.U32)} {steps : alloc.vec.Vec (alloc.vec.Vec Std.U32)}
    {rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))} {obj : Image} {bootRet : BitVec 64}
    {literals : ConstArea}
    {bifOfKey : Nat → Option (Nat × Nat × Nat)} {dataAddr : String → Option (BitVec 64)}
    {runtime : Runtime World} {f : Nat} {s0 : MachEv.State World}
    (cs : CompileSpec mode raw .LinuxX86_64 witness extra st) (cert : certified mode = true)
    (cut : cutSwitch mode = true)
    (hv : encode.verify.verify_encoded_layout_certified st.mach out w =
      ok (.Ok (sites, steps, rets)))
    (htext : final.text = out.text) (hsm : final.stack_maps = out.stack_maps)
    (agrees : DriverAgrees obj (Image.ofProgram final)) (lt : obj.text.length < bootRet.toNat)
    (pio : ProgOfImage Arch.x86 obj literals bootRet
      (instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).prog
      ((instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).tbl World))
    (entries : ∀ m f a v,
      (instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).exportOf m f a = some v →
        XEntry (instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).prog v)
    (codes : ∀ v g,
      (instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).prog.funcAt v = some g →
        XEntry (instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).prog v)
    (entry : f < st.mach.functions.val.length)
    (init : MachEv.Init Arch.x86 abiReal
      (instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).prog f s0)
    (walk : ∀ dep fl,
      CodeStatic (instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).prog
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).tbl World)
        dep fl →
      ∀ t, ReachFromM Arch.x86 abiReal
          (instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).prog
          ((instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).tbl World)
          runtime s0 t → t.outcome = .running →
        WalkFacts (instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).prog
          ((instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).tbl World)
          dep t)
    (landing : ∀ t, ReachFromM Arch.x86 abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).prog
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).tbl World)
        runtime s0 t →
      LandingVal Arch.x86 abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).prog t) :
    GuardRuns Arch.x86 abiReal
      (instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).prog
      ((instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey dataAddr).tbl World)
      (objRows Arch.x86 obj) runtime s0 := by
  obtain ⟨fi, h⟩ := check_of_compileSpec cs cert cut
  refine guardRuns_of_static ?_ rfl hv htext hsm agrees lt pio entries codes entry init
    walk landing
  exact CodeStaticCut.codeStatic_of_cut h rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (XRetFactsX86.xret_facts (certified_layout_same _ _ _ _ hv) st.mach.functions.val.length).1
    (fun _ => ⟨rfl, rfl⟩)

end BeamcProofs.Top.CutGuardX86

/-
# `machSim`, narrow: `Checked` from the mirror of `check_func_cert`

`Narrow.Checked` (the program-dependent premises of the hop) for a program every function of which
the Lean mirror of `check_func_cert` accepts (`CertCheck.checkFunc`, P2's `checkFunc_sound` /
`checkFunc_wf`), placed by the module layout (`lowered_of_placed`).

`ProgChecked` is what the certified run gives, per function and for the whole program:
* per certified function `g` (`FuncChecked`): a check context `fx` that fits `g` of `prog`
  (`CertCheck.Fits`), the mirror's verdict, the certificate `toFuncCert fx.f modAtom base entry
  fx.rows`, its entry, and where the function sits in the SSA program (member, `ModuleFunctionAt`,
  the module atom);
* for the program: the atom table and the linear tables (`ProgFits`, `FuncsFit`), the builtins'
  exports (`hexp`), every function certified (`total`), and the callees of the tail calls
  (`callees`: a certified function of the program, linked at its base).

The Bridge (P2, extracted `check_func_cert` ⇔ `checkFunc`) and V2's `strictChecked` (#1273) give
`ProgChecked`'s per-function verdicts at the `CertifiedRun` level; `callees` and `total` come from
the gate running on every function and the lowered program's link.
-/
import BeamcProofs.Sim.F0.Narrow
import BeamcProofs.Sim.F0.NarrowPlaced
import BeamcProofs.Sim.F0.CertCheck

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.Narrow

open beamc_core BeamcProofs.Spec FullMachine FullSsa BeamcProofs.Top
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (ModuleFunctionAt programLink programExt)
open MachEv MachRel BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck

variable {W : Type}

/-- The label table of a checked function binds each label once. -/
theorem labelsUnique_of {ops : List mach.MachOp} {labels : List Nat} (h : LabelsOf ops labels) :
    LabelsUnique ops := by
  intro l k k' hk hk'
  have e1 := h.complete l k hk
  have e2 := h.complete l k' hk'
  omega

/-- **One checked function** `g` with certificate `fc`. -/
def FuncChecked (arch : Arch) (prog : Prog) (p : ssa.SsaProgram) (atoms : List String)
    (fns : List ssa.SsaFunction) (g : Nat) (fc : FuncCert) : Prop :=
  ∃ (fx : Fx) (modAtom base : Nat) (entry : List ssa.ValId),
    fc = toFuncCert fx.f modAtom base entry fx.rows ∧ fx.arch = arch ∧ Fits fx prog g ∧
    checkFunc fx atoms fns = true ∧
    (fx.f.blocks.val[0]?).map (fun b => b.params.val) = some entry ∧
    fx.f ∈ p.functions.val ∧ ModuleFunctionAt p fx.f base ∧
    modAtom = fx.f.mod_atom.val ∧ prog.modAtom g = modAtom

/-- **A checked function has every StackMap root in its frame** (`check_func_cert`'s function-level
`roots_in_frame`): the collector's walk reads the current frame's root slots below `stackTop`
(`ChainHere`'s `CurRootsInStack`). -/
theorem FuncChecked.rootsInFrame {arch : Arch} {prog : Prog} {p : ssa.SsaProgram}
    {atoms : List String} {fns : List ssa.SsaFunction} {g : Nat} {fc : FuncCert}
    (h : FuncChecked arch prog p atoms fns g fc) : RootsInFrame arch prog g := by
  obtain ⟨fx, -, -, -, -, harch, fits, hchk, -⟩ := h
  rw [← harch]
  exact rootsInFrame_of fits (checkFunc_rootsInFrame hchk)

/-- **What the certified run gives** for the narrow hop. -/
structure ProgChecked (arch : Arch) (prog : Prog) (cert : Cert) (p : ssa.SsaProgram)
    (code : FullSsa.Program) (atoms : List String) (fns : List ssa.SsaFunction)
    (thunkOf : Nat → Option ThunkKind) (unpack : BitVec 64 → Option (Nat × Nat × Nat)) : Prop where
  funcs : ∀ g fc, cert.funcs g = some fc → FuncChecked arch prog p atoms fns g fc
  /-- No dense jump-table dispatch (MACHEV-JUMP-TABLE; the strict check refuses jump tables). -/
  noDense : ∀ f pc, prog.denseAt f pc = none
  total : ∀ g, g < prog.funcs.length → ∃ fc, cert.funcs g = some fc
  /-- No frame past the program's functions (`InstanceOf.frameSize`: `getD 0`). -/
  frameBeyond : ∀ g, prog.funcs.length ≤ g → prog.frameSize g = 0
  pf : ProgFits atoms prog thunkOf unpack
  ff : FuncsFit fns thunkOf
  hexp : ∀ m f n, F0Builtin (prog.atomName m) (prog.atomName f) n → code.exports m f n = .builtin
  /-- The callee of every certified tail call is a certified function of the program, linked at
  its base (`programLink`), with the program's entry. -/
  callees : ∀ g fc pc (id : ssa.FuncId) (args : alloc.vec.Vec ssa.ValId), cert.funcs g = some fc →
    fc.TermAt pc (.TailCallDirect id args) → ∃ fc', cert.funcs id.val = some fc' ∧
      fns[id.val]? = some fc'.fn ∧
      (fc'.fn.blocks.val[0]?).map (fun b => b.params.val) = some fc'.entry ∧
      (programLink (funIndex := none) p).callee id = some (fc'.fn, fc'.base)
  /-- A certified `ConstLiteral` row's literal constant holds its value (`LitWords`; vacuous while
  the strict gate refuses every literal address, reason 69). -/
  litWords : ∀ (W : Type) g fc pc dst (lit : Std.U32), cert.funcs g = some fc →
    fc.InstrAt pc (.ConstLiteral dst lit) → LitRowOk arch AbiWitness.abiReal prog g fc pc dst lit.val →
    LitWords W arch AbiWitness.abiReal prog cert p g lit

/-- `head?` form of the entry parameters. -/
theorem entry_head {f : ssa.SsaFunction} {entry : List ssa.ValId}
    (h : (f.blocks.val[0]?).map (fun b => b.params.val) = some entry) :
    ∃ blk, f.blocks.val.head? = some blk ∧ blk.params.val = entry := by
  cases hb : f.blocks.val[0]? with
  | none => rw [hb] at h; cases h
  | some blk =>
    rw [hb] at h
    exact ⟨blk, by rw [List.head?_eq_getElem?]; exact hb, Option.some.inj h⟩

/-- A certified local tail call row, from its local part and the program's callees. -/
theorem tailRowCert_of_local {arch : Arch} {prog : Prog} {cert : Cert} {p : ssa.SsaProgram}
    {fns : List ssa.SsaFunction} {tbl : AbiTable W} {fx : Fx} {g : Nat} {fc : FuncCert} {pc : Nat}
    (harch : fx.arch = arch)
    (callees : ∀ (id : ssa.FuncId) (args : alloc.vec.Vec ssa.ValId),
      fc.TermAt pc (.TailCallDirect id args) → ∃ fc', cert.funcs id.val = some fc' ∧
        fns[id.val]? = some fc'.fn ∧
        (fc'.fn.blocks.val[0]?).map (fun b => b.params.val) = some fc'.entry ∧
        (programLink (funIndex := none) p).callee id = some (fc'.fn, fc'.base))
    (lt : LocalTail fx fns prog tbl g fc pc) :
    TailRowCert arch AbiWitness.abiReal prog tbl p cert g fc pc := by
  obtain ⟨id, args, tat, hall⟩ := lt
  obtain ⟨fc', hc', hf', he', hl'⟩ := callees id args tat
  obtain ⟨row, boxed⟩ := hall fc' hf' he'
  subst harch
  exact ⟨id.val, id, args, fc', hc', tat, hl', boxed, row⟩

/-- **`Checked` from the mirror's verdicts.** -/
theorem checked_of_prog {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {arch : Arch} {prog : Prog} {cert : Cert} {p : ssa.SsaProgram}
    {code : FullSsa.Program} {atoms : List String} {fns : List ssa.SsaFunction}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {e : Exports}
    (built : programExt p e funIndex = some code)
    (pc : ProgChecked arch prog cert p code atoms fns thunkOf unpack) :
    Checked W arch AbiWitness.abiReal prog cert p funIndex code thunkOf unpack exportOf := by
  -- Per certified function: the mirror's soundness with placement.
  have sound : ∀ g fc, cert.funcs g = some fc → ∃ fx : Fx, fx.arch = arch ∧ Fits fx prog g ∧
      ∃ base, fc.WellFormed arch prog p funIndex code g ∧
      EntryCert arch AbiWitness.abiReal prog (abiTable (W := W) arch thunkOf unpack exportOf) g fc ∧
      ∀ pc' k, fc.opAt pc' = some k →
        RowCert arch AbiWitness.abiReal prog (abiTable (W := W) arch thunkOf unpack exportOf) unpack code g fc
            (rankFn fx base) pc' ∨
          LocalTail fx fns prog (abiTable (W := W) arch thunkOf unpack exportOf) g fc pc' ∨
          LitRowShape arch AbiWitness.abiReal prog g fc pc' ∨
          ConsRowCert arch AbiWitness.abiReal prog g fc pc' ∨
          SwitchRowCert arch AbiWitness.abiReal prog g fc pc' ∨
          CmpRowCert arch AbiWitness.abiReal prog g fc pc' := by
    intro g fc hfc
    obtain ⟨fx, modAtom, base, entry, rfl, harch, fits, hc, hentry, member, placed, hmod, hpm⟩ :=
      pc.funcs g fc hfc
    obtain ⟨li, lt⟩ := lowered_of_placed (fc := toFuncCert fx.f modAtom base entry fx.rows) built
      member placed hmod (entry_head hentry)
    have pl : Placed prog p funIndex code g (toFuncCert fx.f modAtom base entry fx.rows) :=
      ⟨member, placed, ⟨hmod, hpm⟩, li, lt⟩
    obtain ⟨wf, ent, rows⟩ := checkFunc_sound (W := W) (thunkOf := thunkOf) (unpack := unpack)
      (exportOf := exportOf) fits pc.pf pc.ff pc.hexp hentry pl hc
    subst harch
    exact ⟨fx, rfl, fits, base, wf, ent, rows⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, pc.noDense⟩
  · show ∀ g fc, cert.funcs g = some fc → _
    intro g fc hfc
    obtain ⟨fx, -, fits, -, wf, -, -⟩ := sound g fc hfc
    exact ⟨(List.getElem?_eq_some_iff.mp fits.hops).1, wf⟩
  · intro g fc hfc
    obtain ⟨-, -, -, -, -, ent, -⟩ := sound g fc hfc
    exact ent
  · show ∀ g fc, cert.funcs g = some fc → _
    intro g fc hfc
    obtain ⟨fx, harch, -, base, -, -, rows⟩ := sound g fc hfc
    refine ⟨rankFn fx base, fun pc' k hk => ?_⟩
    rcases rows pc' k hk with r | lt | ⟨dst, lit, iat, lok⟩ | cons | switch | cmp
    · exact .inl r
    · exact .inr (.inl ⟨trivial,
        tailRowCert_of_local harch (fun id args tat => pc.callees g fc pc' id args hfc tat) lt⟩)
    · exact .inr (.inr (.inl ⟨dst, lit, iat, lok, pc.litWords W g fc pc' dst lit hfc iat lok⟩))
    · exact .inr (.inr (.inr (.inl cons)))
    · exact .inr (.inr (.inr (.inr (.inl switch))))
    · exact .inr (.inr (.inr (.inr (.inr cmp))))
  · intro g ops hops
    have hg : g < prog.funcs.length := (List.getElem?_eq_some_iff.mp hops).1
    obtain ⟨fc, hfc⟩ := pc.total g hg
    obtain ⟨fx, -, -, -, -, -, fits, -⟩ := pc.funcs g fc hfc
    rw [fits.hops] at hops
    cases hops
    exact labelsUnique_of fits.labels
  · show ∀ g, _
    intro g
    by_cases hg : g < prog.funcs.length
    · obtain ⟨fc, hfc⟩ := pc.total g hg
      obtain ⟨fx, modAtom, base, entry, -, harch, fits, hc, -⟩ := pc.funcs g fc hfc
      obtain ⟨-, -, -, -, -, -, -, -, -, -, ff⟩ :=
        checkFunc_wf (modAtom := modAtom) (base := base) (entry := entry) fits hc
      subst harch
      exact ff
    · exact .inl (pc.frameBeyond g (Nat.le_of_not_lt hg))
  · intro g fc hfc
    obtain ⟨fx, modAtom, base, entry, rfl, -, fits, hc, -⟩ := pc.funcs g fc hfc
    exact checkFunc_cover fits hc

/-- **`machSim`, narrow, from the mirror's verdicts**: `machSim_narrow` with `Checked` from
`checked_of_prog`. -/
theorem machSim_of_progChecked {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {arch : Arch} {prog : Prog} {cert : Cert} {p : ssa.SsaProgram}
    {code : FullSsa.Program} {atoms : List String} {fns : List ssa.SsaFunction}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {e : Exports} {runtime : Runtime W}
    (archOk : ArchOk arch) (real : arch = Arch.x86 ∨ arch = Arch.a64)
    (xretNotEntry : prog.funcAt prog.xret = none)
    (built : programExt p e funIndex = some code)
    (chk : ProgChecked arch prog cert p code atoms fns thunkOf unpack)
    (xretNe : prog.xret ≠ 0) (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    {s0 : MachEv.State W} {f : Nat} (init : Init arch AbiWitness.abiReal prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch AbiWitness.abiReal prog runtime s0 fc process args)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel
        (MachEvStep arch AbiWitness.abiReal prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
        (MachEv.Ends arch AbiWitness.abiReal prog (abiTable (W := W) arch thunkOf unpack exportOf))
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime code)))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      ∀ {m s owed}, hop.related m s owed →
        MachEv.Guard arch AbiWitness.abiReal prog (abiTable (W := W) arch thunkOf unpack exportOf) m :=
  machSim_narrow archOk AbiWitness.abiOk_real real xretNotEntry (checked_of_prog built chk) xretNe
    ⟨e, built⟩ applyFree exportsFree init hfc boot one safe

end BeamcProofs.Sim.F0.Narrow

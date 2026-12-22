/-
# `machSim`, narrow, for a certified run (selection closure; owner P1)

`Sim/F0/NarrowSound.lean` proves the hop for any program whose functions the mirror of
`check_func_cert` accepts (`ProgChecked`). This file builds `ProgChecked` for a certified run and
K2's instance of it (`InstanceOf`, `Top/MachEvInst.lean`):

* the certificate `certOf`: function `g` of the run gets `toFuncCert fx.f modAtom base entry fx.rows`
  for the check context `fx` the strict check accepted, at the base the module layout gives it
  (`Sroa.callee_of_row`: the base `programLink` resolves its id to);
* `progChecked_of_run`: `ProgChecked` from the strict check's per-function verdicts and the
  lowered program's facts;
* `machSim_run`: the hop with liveness (`machSim_narrow_live` / `machSim_of_progChecked`).

Named premises, each with its owner (V2's narrow closure table):
* `StrictMirror` — the Bridge: `CompileSpec.strictChecked` (#1273) unfolds, after L1's extraction
  of `check_program_strict`, to the mirror accepting every function (P2's Bridge, 12-13 12:00);
* `sameLen` — the selected program has as many functions as the lowered one: the Bridge
  (`CertBridgeProgram`; `check_program_strict`'s shape check, `mach_verify/linear/mod.rs:111`)
  gives it, with `StrictMirror`;
* `rechecked` — `CompileSpec.rechecked` (`recheck_lowered`): gives `FunctionIds` of the lowered
  program and that tail calls name its functions (`Top/RecheckFacts.lean`);
* `selHeader`, `fnsSmall` — a selected function has its SSA function's module, and the program
  has fewer than `2^32 - 5` functions: P2's fail-closed checks (#1324, reason codes 59/60), from
  the Bridge once it lands;
* `hexp` — the builtins' exports (`CertCheck`'s `tail_mfa` rows): P2, builtin-first
  `projectModule` + LiftBridge lemma, then by definition;
* `xretNotEntry`, `xretNe` — layout (K2's `InstanceOf`).

`ExitStacktraceErased` is gone (ERASED-STRIP, #1468): the hop matches exits up to their stack trace
(`EndsUpTo`). `TraceReprTotal` comes from `abiReal`'s modelled `traceRepr` (`Sim/MachToIsa/AbiReal.lean`,
the empty trace only); under `EndsUpTo` the stack trace is not compared, so this does not bear on
soundness; it is needed only so that a raise's trace word decodes (`hTrace`, E2E_UNCLOSABLE
`compose.traces`).
-/
import BeamcProofs.Top.MachEvInstFits
import BeamcProofs.Top.General
import BeamcProofs.Top.LitValue
import BeamcProofs.Sim.F0.NarrowSound
import BeamcProofs.Opt.Extracted.SroaEditWrapper
import BeamcProofs.Top.RecheckFacts
import BeamcProofs.Sim.F0.CertBridgeFunc
import BeamcProofs.Sim.F0.CertBridgeProgram
import BeamcProofs.Sim.F0.CertBridgeAssemble

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.General

open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.MachRel
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck BeamcProofs.Sim.F0.Narrow
open BeamcProofs.Opt.Extracted.CoreToFullSsa (ModuleFunctionAt programLink programExt)
open BeamcProofs.Top
open Classical

/-- The SSA functions of the run's lowered program. -/
abbrev fnsOf (st : Stages) : List ssa.SsaFunction := st.low.functions.val.map (·.ssa)

/-- **The Bridge** (P2, after L1's extraction of `check_program_strict`): every selected function
has a check context that fits it in the instance's program and that the mirror accepts, over the
lowered SSA function of the same index. -/
def StrictMirror (target : Target) (st : Stages) (i : MachEvInst) : Prop :=
  ∀ g, g < st.mach.functions.val.length → ∃ fx : Fx, fx.arch = archOf target ∧
    Fits fx i.prog g ∧ checkFunc fx st.mach.atom_table.val (fnsOf st) = true ∧
    (fnsOf st)[g]? = some fx.f ∧ fx.f.blocks.val ≠ []

/-- The check context the Bridge gives function `g`. -/
noncomputable def fxOf {target : Target} {st : Stages} {i : MachEvInst}
    (mirror : StrictMirror target st i) (g : Nat) (hg : g < st.mach.functions.val.length) : Fx :=
  Classical.choose (mirror g hg)

/-- The entry parameters of a function. -/
def entryOf (f : ssa.SsaFunction) : List ssa.ValId :=
  ((f.blocks.val[0]?).map (fun b => b.params.val)).getD []

/-- The base of function `f` of `p` in its module's layout, the one `programLink` resolves its id
to (`Sroa.callee_of_row`), when `p`'s ids are its indices. -/
noncomputable def baseOf (p : ssa.SsaProgram) (f : ssa.SsaFunction) : Nat :=
  if h : ∃ base, (programLink (funIndex := none) p).callee f.id = some (f, base) then Classical.choose h else 0

theorem baseOf_spec {p : ssa.SsaProgram} (ids : Opt.FullPassSound.Gvn.FunctionIds p) {g : Nat}
    {f : ssa.SsaFunction} (row : p.functions.val[g]? = some f) :
    (programLink (funIndex := none) p).callee f.id = some (f, baseOf p f) ∧ ModuleFunctionAt p f (baseOf p f) := by
  have hid : f.id.val = g := ids g f row
  obtain ⟨base, hl, hm⟩ := Opt.Extracted.Sroa.callee_of_row ids row hid
  have ex : ∃ base, (programLink (funIndex := none) p).callee f.id = some (f, base) := ⟨base, hl⟩
  have hb : baseOf p f = base := by
    unfold baseOf
    rw [dif_pos ex]
    have h2 : (programLink (funIndex := none) p).callee f.id = some (f, Classical.choose ex) := Classical.choose_spec ex
    have := hl.symm.trans h2
    exact (Prod.mk.inj (Option.some.inj this)).2.symm
  rw [hb]
  exact ⟨hl, hm⟩

/-- **The certificate of the run**: function `g` gets the Bridge's rows, at its layout base. -/
noncomputable def certOf {target : Target} {st : Stages} {i : MachEvInst}
    (mirror : StrictMirror target st i) (p : ssa.SsaProgram) : Cert :=
  ⟨fun g => if hg : g < st.mach.functions.val.length then
    let fx := fxOf mirror g hg
    some (toFuncCert fx.f fx.f.mod_atom.val (baseOf p fx.f) (entryOf fx.f) fx.rows)
    else none⟩

theorem fxOf_spec {target : Target} {st : Stages} {i : MachEvInst}
    (mirror : StrictMirror target st i) {g : Nat} (hg : g < st.mach.functions.val.length) :
    (fxOf mirror g hg).arch = archOf target ∧ Fits (fxOf mirror g hg) i.prog g ∧
      checkFunc (fxOf mirror g hg) st.mach.atom_table.val (fnsOf st) = true ∧
      (fnsOf st)[g]? = some (fxOf mirror g hg).f ∧ (fxOf mirror g hg).f.blocks.val ≠ [] :=
  Classical.choose_spec (mirror g hg)

theorem entryOf_spec {f : ssa.SsaFunction} (ne : f.blocks.val ≠ []) :
    (f.blocks.val[0]?).map (fun b => b.params.val) = some (entryOf f) := by
  cases h : f.blocks.val with
  | nil => exact absurd h ne
  | cons b bs => simp [entryOf, h]

/-! ## `ProgChecked` for a certified run -/

/-- The lowered SSA program of a run. -/
abbrev lowOf (st : Stages) : ssa.SsaProgram := loweredProgram st.optimized st.low

theorem lowOf_functions (st : Stages) : (lowOf st).functions.val = fnsOf st := by
  simp [lowOf, loweredProgram, fnsOf]

theorem certOf_at {target : Target} {st : Stages} {i : MachEvInst}
    (mirror : StrictMirror target st i) (p : ssa.SsaProgram) {g : Nat}
    (hg : g < st.mach.functions.val.length) :
    (certOf mirror p).funcs g = some (toFuncCert (fxOf mirror g hg).f
      (fxOf mirror g hg).f.mod_atom.val (baseOf p (fxOf mirror g hg).f)
      (entryOf (fxOf mirror g hg).f) (fxOf mirror g hg).rows) := by
  simp only [certOf, dif_pos hg]

theorem certOf_none {target : Target} {st : Stages} {i : MachEvInst}
    (mirror : StrictMirror target st i) (p : ssa.SsaProgram) {g : Nat}
    (hg : ¬ g < st.mach.functions.val.length) : (certOf mirror p).funcs g = none := by
  simp only [certOf, dif_neg hg]

/-- **The value fields of an instance of a run** (`InstanceOf`'s value-pinned part, which `instX86`
has by definition): what `ProgChecked` reads of the instance. -/
structure InstVals (target : Target) (st : Stages) (i : MachEvInst) : Prop where
  thunkOf : i.thunkOf = reservedThunk
  unpack : i.unpack = unpackMfa
  funcs : i.prog.funcs = st.mach.functions.val.map (·.ops.val)
  frameSize : ∀ g, i.prog.frameSize g = ((st.mach.functions.val[g]?).map (·.frame_size.val)).getD 0
  modAtom : ∀ g, i.prog.modAtom g = ((st.mach.functions.val[g]?).map (·.mod_atom.val)).getD 0
  atomName : ∀ n, i.prog.atomName n = st.mach.atom_table.val.getD n ""
  savedCsrMask : ∀ g,
    i.prog.savedCsrMask g = ((st.mach.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0
  stackRoots : ∀ g k, i.prog.stackRoots g k = machStackRoots (archOf target).csrs st.mach g k
  denseTables : ∀ g d, i.prog.denseTables g d = machDenseTables st.mach.functions.val g d
  bifOfKey : i.prog.bifOfKey = directBifKeyOf st.mach.atom_table.val

theorem _root_.BeamcProofs.Top.InstanceOf.vals {target : Target} {st : Stages} {img : Image} {i : MachEvInst}
    (h : InstanceOf target st img i) : InstVals target st i :=
  ⟨h.thunkOf, h.unpack, h.funcs, h.frameSize, h.modAtom, h.atomName, h.savedCsrMask, h.stackRoots,
    h.denseTables, h.bifOfKey⟩

/-- **`ProgChecked` for a certified run** in K2's instance. -/
theorem progChecked_of_run {target : Target} {st : Stages} {i : MachEvInst}
    {code : FullSsa.Program}
    (inst : InstVals target st i) (mirror : StrictMirror target st i)
    (ids : Opt.FullPassSound.Gvn.FunctionIds (lowOf st))
    (sameLen : st.mach.functions.val.length = st.low.functions.val.length)
    (selHeader : ∀ (g : Nat) (mf : mach.PhysMachFunction) (lf : lower_rt.LowFunction),
      st.mach.functions.val[g]? = some mf → st.low.functions.val[g]? = some lf →
      mf.mod_atom = lf.ssa.mod_atom)
    (tailTargets : ∀ (g : Nat) (f : ssa.SsaFunction), (fnsOf st)[g]? = some f →
      ∀ (row : Nat) (blk : ssa.SsaBlock) (id : ssa.FuncId) (args : alloc.vec.Vec ssa.ValId),
      f.blocks.val[row]? = some blk → blk.term = .TailCallDirect id args → id.val < (fnsOf st).length)
    (fnsSmall : (fnsOf st).length ≤ 2 ^ 32 - 5)
    (hexp : ∀ m f n, F0Builtin (i.prog.atomName m) (i.prog.atomName f) n →
      code.exports m f n = .builtin)
    (noDense : ∀ f pc, i.prog.denseAt f pc = none)
    (litSees : LitSees st i.prog) :
    ProgChecked (archOf target) i.prog (certOf mirror (lowOf st)) (lowOf st) code
      st.mach.atom_table.val (fnsOf st) i.thunkOf i.unpack := by
  have lenF : (fnsOf st).length = st.mach.functions.val.length := by
    simp [fnsOf, sameLen]
  have rowOf : ∀ {g} (hg : g < st.mach.functions.val.length),
      (lowOf st).functions.val[g]? = some (fxOf mirror g hg).f := fun hg => by
    rw [lowOf_functions]; exact (fxOf_spec mirror hg).2.2.2.1
  refine ⟨?_, noDense, ?_, ?_, ?_, ?_, hexp, ?_, ?_⟩
  · -- funcs
    intro g fc hfc
    by_cases hg : g < st.mach.functions.val.length
    · rw [certOf_at mirror _ hg] at hfc
      cases hfc
      obtain ⟨harch, fits, hc, hrow, hne⟩ := fxOf_spec mirror hg
      have row := rowOf hg
      refine ⟨fxOf mirror g hg, _, _, _, rfl, harch, fits, hc, entryOf_spec hne,
        List.mem_of_getElem? row, (baseOf_spec ids row).2, rfl, ?_⟩
      obtain ⟨mf, hmf⟩ : ∃ mf, st.mach.functions.val[g]? = some mf :=
        ⟨_, List.getElem?_eq_getElem hg⟩
      obtain ⟨lf, hlf⟩ : ∃ lf, st.low.functions.val[g]? = some lf :=
        ⟨_, List.getElem?_eq_getElem (sameLen ▸ hg)⟩
      have hf : (fxOf mirror g hg).f = lf.ssa := by
        have := hrow
        simp only [fnsOf, List.getElem?_map, hlf, Option.map_some] at this
        exact (Option.some.inj this).symm
      rw [inst.modAtom g, hmf, hf]
      simp [selHeader g mf lf hmf hlf]
    · rw [certOf_none mirror _ hg] at hfc
      cases hfc
  · -- total
    intro g hg
    rw [inst.funcs, List.length_map] at hg
    exact ⟨_, certOf_at mirror _ hg⟩
  · -- frameBeyond
    intro g hg
    rw [inst.funcs, List.length_map] at hg
    rw [inst.frameSize g, List.getElem?_eq_none hg]
    rfl
  · -- ProgFits (K2)
    rw [inst.thunkOf, inst.unpack]
    refine progFits_reserved (fun n s h => ?_) (fun key => by rw [inst.bifOfKey])
    rw [inst.atomName n, List.getD_eq_getElem?_getD, h]
    rfl
  · -- FuncsFit (K2)
    rw [inst.thunkOf]
    exact funcsFit_reserved fnsSmall
  · -- callees
    intro g fc pc id args hfc tat
    by_cases hg : g < st.mach.functions.val.length
    · rw [certOf_at mirror _ hg] at hfc
      cases hfc
      obtain ⟨row, blk, hb, ht, -⟩ := tat
      have hj : id.val < st.mach.functions.val.length := by
        rw [← lenF]
        exact tailTargets g _ (fxOf_spec mirror hg).2.2.2.1 row blk id args hb ht
      obtain ⟨-, -, -, hrowj, hnej⟩ := fxOf_spec mirror hj
      have rowj := rowOf hj
      have idEq : (fxOf mirror id.val hj).f.id = id :=
        UScalar.eq_of_val_eq (ids _ _ rowj)
      refine ⟨_, certOf_at mirror _ hj, hrowj, entryOf_spec hnej, ?_⟩
      have := (baseOf_spec ids rowj).1
      rw [idEq] at this
      exact this
    · rw [certOf_none mirror _ hg] at hfc
      cases hfc
  · -- litWords: the literal's `LeaSym` names it; its value from `litSees` in the boundary's heap
    -- view, which reads the constant area (B3's `heapView_sees_literals`: `Separated`, `OffSeparated`)
    intro W g fc pc dst lit _ _ lok _ bootSp s t v rel offSep hg hv
    obtain ⟨ops, k, moves, d, hops, -, -, -, ⟨n, hn, hlea⟩, -⟩ := lok.ops
    obtain rfl : n = lit := UScalar.eq_of_val_eq hn
    rw [inst.funcs, List.getElem?_map] at hops
    cases hmf : st.mach.functions.val[g]? with
    | none => rw [hmf] at hops; cases hops
    | some mf =>
      rw [hmf] at hops
      obtain rfl := Option.some.inj hops
      obtain ⟨-, -, -, -, henv, -⟩ := rel.here
      rw [henv, hg]
      exact litSees g mf hmf _ d n hlea _ (BeamcProofs.Top.LitValue.heapView_sees_literals rel.sep offSep) v hv

/-- **No dense table dispatch in a strictly checked program** (MACHEV-JUMP-TABLE): the strict
check refuses every function with jump tables (`certify`), and the instance's tables are the
selected program's. -/
theorem noDense_of_strict {target : Target} {st : Stages} {i : MachEvInst} {ctx : Slice U64}
    (dense : ∀ g d, i.prog.denseTables g d = machDenseTables st.mach.functions.val g d)
    (hstrict : BeamcCore.MachVerify.mach_verify.linear.check_program_strict st.low target st.mach ctx =
      .ok (.Ok ())) :
    ∀ f pc, i.prog.denseAt f pc = none :=
  Prog.denseAt_none_of fun g d => by
    rw [dense]
    exact machDenseTables_none (CertBridge.check_program_strict_noTables hstrict) g d

/-- **`ProgChecked` from the certified build's strict check** (E of `nativeMachEv_x86`'s `ahead` input): the strict
check accepting the run's Mach program gives the shape facts (`sameLen`, `fnsSmall`,
`check_program_strict_ok`); `rechecked` gives the lowered program's ids and tail targets. The
per-function mirror verdicts (`StrictMirror`), the module headers (`selHeader`) and the builtins'
exports (`hexp`) are the remaining named premises (P2: the Bridge's per-function part). -/
theorem progChecked_of_strict {target : Target} {st : Stages} {i : MachEvInst}
    {code : FullSsa.Program} {ctx : Slice U64}
    (inst : InstVals target st i)
    (hstrict : BeamcCore.MachVerify.mach_verify.linear.check_program_strict st.low target st.mach ctx =
      .ok (.Ok ()))
    (rechecked : BeamcCore.Orch.recheck_lowered st.low = .ok (.Ok ()))
    (mirror : StrictMirror target st i)
    (selHeader : ∀ (g : Nat) (mf : mach.PhysMachFunction) (lf : lower_rt.LowFunction),
      st.mach.functions.val[g]? = some mf → st.low.functions.val[g]? = some lf →
      mf.mod_atom = lf.ssa.mod_atom)
    (hexp : ∀ m f n, F0Builtin (i.prog.atomName m) (i.prog.atomName f) n →
      code.exports m f n = .builtin)
    (litSees : LitSees st i.prog) :
    ProgChecked (archOf target) i.prog (certOf mirror (lowOf st)) (lowOf st) code
      st.mach.atom_table.val (fnsOf st) i.thunkOf i.unpack := by
  obtain ⟨small, sameLen, -, -⟩ := CertBridge.check_program_strict_ok hstrict
  have fnsSmall : (fnsOf st).length ≤ 2 ^ 32 - 5 := by
    simp only [fnsOf, List.length_map]; omega
  have ids : Opt.FullPassSound.Gvn.FunctionIds (lowOf st) := fun j g h =>
    RecheckFacts.recheck_ids rechecked (by simp [fnsOf] at fnsSmall; omega) j g
      (by rw [lowOf_functions] at h; exact h)
  exact progChecked_of_run inst mirror ids sameLen selHeader
    (RecheckFacts.recheck_tail_targets rechecked) fnsSmall hexp
    (noDense_of_strict inst.denseTables hstrict) litSees

/-- **The boot functions' entry parameters are terms** (`EntryParamsTerm`, V2's `bootOk`): every
certificate's entry parameters have type `Term`, given that every function's entry block does
(E1's `check_func_cert` reason 67, at the program level). -/
theorem certOf_entryParamsTerm {target : Target} {st : Stages} {i : MachEvInst}
    (mirror : StrictMirror target st i) (p : ssa.SsaProgram)
    (hterm : ∀ (g : Nat) (f : ssa.SsaFunction), (fnsOf st)[g]? = some f → ∀ b0, f.blocks.val[0]? = some b0 →
      ∀ v ∈ b0.params.val, f.val_types.val[v.val]? = some .Term) :
    ∀ g fc, (certOf mirror p).funcs g = some fc →
      ∀ id ∈ fc.entry, BeamcProofs.SsaSym.TyIs fc.fn id .Term := by
  intro g fc hfc id hid
  by_cases hg : g < st.mach.functions.val.length
  · rw [certOf_at mirror p hg] at hfc
    cases hfc
    obtain ⟨-, -, -, hrow, hne⟩ := fxOf_spec mirror hg
    have he := entryOf_spec hne
    cases hb : (fxOf mirror g hg).f.blocks.val[0]? with
    | none => rw [hb] at he; cases he
    | some b0 =>
      rw [hb] at he
      have e : entryOf (fxOf mirror g hg).f = b0.params.val := (Option.some.inj he).symm
      change id ∈ entryOf (fxOf mirror g hg).f at hid
      rw [e] at hid
      exact hterm g _ hrow b0 hb id hid
  · rw [certOf_none mirror p hg] at hfc
    cases hfc

/-! ## The hop for a certified run -/

theorem archOk_of {arch : Arch} (real : arch = Arch.x86 ∨ arch = Arch.a64) : ArchOk arch := by
  rcases real with rfl | rfl
  · exact archOk_x86
  · exact archOk_a64


/-- **`machSim`, narrow, for a certified run**, in K2's instance: from every boot state of a
certified function, the hop with liveness into the resumed lowered program. -/
theorem machSim_run {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {W : Type} {target : Target} {st : Stages} {img : Image} {i : MachEvInst}
    {e : Exports} {lowered : FullSsa.Program} {runtime : Runtime W}
    (inst : InstanceOf target st img i) (mirror : StrictMirror target st i)
    (lowLinks : programExt (lowOf st) e funIndex = some lowered)
    (rechecked : BeamcCore.Orch.recheck_lowered st.low = .ok (.Ok ()))
    (sameLen : st.mach.functions.val.length = st.low.functions.val.length)
    (selHeader : ∀ (g : Nat) (mf : mach.PhysMachFunction) (lf : lower_rt.LowFunction),
      st.mach.functions.val[g]? = some mf → st.low.functions.val[g]? = some lf →
      mf.mod_atom = lf.ssa.mod_atom)
    (fnsSmall : (fnsOf st).length ≤ 2 ^ 32 - 5)
    (hexp : ∀ m f n, F0Builtin (i.prog.atomName m) (i.prog.atomName f) n →
      lowered.exports m f n = .builtin)
    (applyFree : Sim.F0.F0ApplyFree runtime i.prog)
    (exportsFree : Sim.F0.ExportsApplyFree runtime lowered)
    (noDense : ∀ f pc, i.prog.denseAt f pc = none)
    (litSees : LitSees st i.prog)
    {s0 : MachEv.State W} {f : Nat} (init : Init i.arch i.abi i.prog f s0) {fc : FuncCert}
    (hfc : (certOf mirror (lowOf st)).funcs s0.func = some fc) {process : Process W}
    {args : List FullVal} (boot : BootOk i.arch i.abi i.prog runtime s0 fc process args)
    (one : runtime.ArrivalsOk i.prog.f0Adm)
    (safe : SafeFrom (FullSsa.step runtime lowered)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel
        (MachEvStep i.arch i.abi i.prog (i.tbl W) runtime)
        (MachEv.Ends i.arch i.abi i.prog (i.tbl W))
        (stepEdge (resumeStep (FullSsa.step runtime lowered)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime lowered)))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      (∀ {m s owed}, hop.related m s owed → MachEv.Guard i.arch i.abi i.prog (i.tbl W) m) ∧
      ∀ {m s owed}, hop.related m s owed →
        (¬ ∃ trace m', MachEvStep i.arch i.abi i.prog (i.tbl W) runtime m trace m') →
        (¬ ∃ last final, MachEv.Ends i.arch i.abi i.prog (i.tbl W) m last final) →
        ¬ MidStop i.arch i.abi i.prog (i.tbl W) m →
        ∃ n trace s', Opt.FullPassSound.Segment (resumeStep (FullSsa.step runtime lowered))
          s n trace s' ∧ FullSsa.step runtime lowered s' = .stuck := by
  have ids : Opt.FullPassSound.Gvn.FunctionIds (lowOf st) := fun i g h =>
    RecheckFacts.recheck_ids rechecked (by simp [fnsOf] at fnsSmall; omega) i g
      (by rw [lowOf_functions] at h; exact h)
  have pc := progChecked_of_run (code := lowered) inst.vals mirror ids sameLen selHeader
    (RecheckFacts.recheck_tail_targets rechecked) fnsSmall hexp noDense litSees
  rw [← inst.arch] at pc
  have chk := checked_of_prog (W := W) (exportOf := i.exportOf) lowLinks pc
  rw [inst.abi] at init boot ⊢
  -- `abiReal`'s modelled `traceRepr` (`AbiReal.lean`: the erased trace only) gives both.
  have traces : TraceReprTotal AbiWitness.abiReal := fun _ _ _ => ⟨.nil, rfl⟩
  have real : i.arch = Arch.x86 ∨ i.arch = Arch.a64 := by
    rw [inst.arch]; cases target <;> simp [archOf]
  exact machSim_narrow_live (archOk_of real) AbiWitness.abiOk_real real inst.xretNotEntry chk
    inst.xretNe ⟨e, lowLinks⟩ applyFree exportsFree traces init hfc boot one safe

/-- Wiring: `archOf` (K2's `InstanceOf`) and the Bridge's `archOfTarget` are the same map. To be
merged into one definition (`archOf`) once both are on main (owner P1). -/
theorem archOf_eq_archOfTarget (t : Target) :
    archOf t = BeamcProofs.Sim.F0.CertBridge.archOfTarget t := by
  cases t <;> rfl

end BeamcProofs.Top.General

import BeamcProofs.CertCheck.CheckMachAll
import BeamcProofs.CertCheck.ListedCuts
import BeamcProofs.CertCheck.LocsSorted
import BeamcProofs.CertCheck.RaisedOff
import BeamcProofs.RouteB.Checker.WholeStep
import BeamcProofs.RouteB.E2.CsrSlotsExtracted
import BeamcProofs.Top.CutBootOf
import BeamcProofs.Top.CutNoTrap

/-!
# `FnStat` of an accepted function (WHOLE-STEP; LV)

`WholeStep.FnStat` is what the assembled `StepW` asks of one function, its producer's calls and its certificate.
`fnStat_of` reads it off the acceptance on x86-64, where the function's context is `cutCtxOf` and its call table
`CallsOf` (`callsOf_accepts`):

* the register roles (`args`, `rets`) and the heap register: `mach::reg_info`'s x86-64 row;
* `fwd`, `EdgeStat.params`, `mean`, `typed`: `check_mach_listed`'s first loop (`ListedCuts`; its `locs_named` is
  CUT-CONTRACT-NAMES) and `entry_ok`;
* `sorted`: that loop too (`LocsSorted`);
* `slots`: `cut_abi`'s save slots are the mask's (`cut_abi_slots`);
* `good`: `check_mach`'s last check, `tgt_cover`;
* `room`: the arena only grows along `check_mach`, whose last arena did not overflow;
* `EdgeStat.wf`, `sig`, `callee`: each function of the lowered program well typed (`WfTyped`).

Named premises, each with its row in `RULES.md`: `stat` / `link` / `lits` as in `CutNoTrap.fnFacts_of`;
`tie` (CUT-NRETS: the program header's check, `CutProg.progStat_of` gives it);
`callees` (the other functions' entries, `ProgStat`'s supplier).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutFnStat

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd segFwd_of_check_segment)
open BeamcProofs.CertCheck.CallMove (CallStat)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.ListedCuts
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.StartCoh (Named)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EdgeArm (EdgeStat)
open BeamcProofs.RouteB.Checker.EmptyCall (SegsOk)
open BeamcProofs.RouteB.Checker.TailClause (Callees)
open BeamcProofs.RouteB.Checker.WholeStep (FnStat)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym (Env EnvTyped sigsOf valType valTypeCode)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top.CutCtxOf
open BeamcProofs.Top.CutCalls
open BeamcProofs.Top.General (entryOf baseOf baseOf_spec)

variable {World : Type}

/-! ## The register roles -/

theorem x86_rets : beamc_core.mach.X86_REGS.rets.val = [0#u8, 2#u8, 1#u8, 6#u8, 7#u8, 8#u8] := by
  rw [beamc_core.mach.X86_REGS, beamc_core.mach.X86_RETS]
  rfl

/-- **The producer's register roles on x86-64** are `Arch.x86`'s. -/
theorem x86_roles {ri : beamc_core.mach.RegInfo} {r : mach_verify.segprod.Regs}
    (hri : mach.reg_info .LinuxX86_64 = ok ri) (h : mach_verify.segprod.regs_of ri = ok r) :
    r.args.val.map (fun x : U8 => x.val) = MachEv.Arch.x86.cArgs ∧
      ∃ r0, r.rets.val[0]? = some r0 ∧ r0.val = MachEv.Arch.x86.retReg ∧ r0 ≠ r.ctx ∧ r0 ≠ r.sp ∧
        r.sp.val = MachEv.Arch.x86.spReg ∧ r.ctx.val = MachEv.Arch.x86.ctxReg := by
  obtain ⟨ha, hsp, hctx⟩ := BeamcProofs.CertCheck.SegprodGcSite.regs_of_fields h
  refine ⟨by rw [ha]; exact BeamcProofs.CertCheck.CutArgLoc.reg_info_args hri, 0#u8, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [mach.reg_info, BeamcCore.Mach.mach.reg_info, Result.ok.injEq] at hri
    subst hri
    unfold mach_verify.segprod.regs_of at h
    obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v2, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v3, h3, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    show v3.val[0]? = _
    rw [BeamcProofs.CertCheck.BarNcKeep.toVec8 h3, x86_rets]
    rfl
  · simp only [mach.reg_info, BeamcCore.Mach.mach.reg_info, Result.ok.injEq] at hri
    subst hri
    intro e
    have hv := congrArg (fun x : U8 => x.val) e
    simp only [hctx, BeamcProofs.CertCheck.SegprodGcSite.x86_regs_arch.2.2] at hv
    simp [MachEv.Arch.x86] at hv
  · simp only [mach.reg_info, BeamcCore.Mach.mach.reg_info, Result.ok.injEq] at hri
    subst hri
    intro e
    have hv := congrArg (fun x : U8 => x.val) e
    simp only [hsp, BeamcProofs.CertCheck.SegprodGcSite.x86_regs_arch.2.1] at hv
    simp [MachEv.Arch.x86] at hv
  · simp only [mach.reg_info, BeamcCore.Mach.mach.reg_info, Result.ok.injEq] at hri
    subst hri
    rw [hsp, hctx]
    exact BeamcProofs.CertCheck.SegprodGcSite.x86_regs_arch.2

/-- **`cut_abi`'s heap register on x86-64** is `Arch.x86`'s. -/
theorem cut_abi_x86_heap {names : Slice String} {fs : U32} {np : Usize} {mask : U8}
    {lts : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U64)}
    {abi : certcheck_mach.path_check.Abi}
    (h : certcheck_mach.path_check.cut_abi_lits .LinuxX86_64 names fs np mask lts = ok abi) :
    abi.heap_reg.val = MachEv.Arch.x86.heapReg := by
  unfold certcheck_mach.path_check.cut_abi_lits at h
  obtain ⟨ri, hri, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := (Result.ok_injective h).symm
  show i.val = _
  rw [BeamcProofs.CertCheck.BarNcStart.lift_eq' hi]
  simp only [mach.reg_info, BeamcCore.Mach.mach.reg_info, Result.ok.injEq] at hri
  subst hri
  rw [beamc_core.mach.X86_REGS]
  rfl

/-- **`cut_abi`'s save slots** are the mask's (CHECKMACH-CSR-SLOTS). -/
theorem cut_abi_slots {target : BeamcCore.Opt.Target} {names : Slice String} {fs : U32} {np : Usize} {mask : U8}
    {lts : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U64)}
    {abi : certcheck_mach.path_check.Abi}
    (h : certcheck_mach.path_check.cut_abi_lits target names fs np mask lts = ok abi) :
    abi.csr_slots.val.map (fun q => (q.1.val, q.2.val)) =
      BeamcProofs.RouteB.E2.CsrSlots.slotsSpec MachEv.Arch.x86.csrs mask.val := by
  unfold certcheck_mach.path_check.cut_abi_lits at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := (Result.ok_injective h).symm
  obtain ⟨v, hv, e⟩ := BeamcProofs.RouteB.E2.CsrSlots.csr_slots_of_eq_slotsSpec mask
  rw [h1] at hv
  cases Result.ok_injective hv
  exact e

/-! ## The contracts -/

/-- **CUT-CONTRACT-NAMES** (`check_mach_listed` checks it at every cut, `contractNames_of`): a contract's meanings are
values of the function and entry words. -/
def ContractNames (X : CutCtx World) : Prop :=
  ∀ d (hd : d < X.cert.contracts.val.length), ∀ x ∈ (X.cert.contracts.val[d]).mach_locs.val,
    (∃ lane u, x.2 = .Val lane (.Val u) ∧ u.val < X.f.val_types.val.length ∧ u ≠ ssa_sym.sym.NONE) ∨
      ∃ reg, x.2 = .EntryWord reg

section
variable {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
  {mach' : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert}
  {sigs : Slice (U32 × U32)} {g : Nat} {d : CutFnData}

/-- **`check_mach`'s last check, `tgt_cover`**, accepted. -/
theorem checkMach_cover {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {vals : Slice BeamcCore.Opt.witness.ValFact} {segs : Slice opt_verify.seg.Segment}
    {cert : BeamcCore.Opt.certfmt.Cert} {abi : certcheck_mach.path_check.Abi}
    (h : certcheck_mach.path_check.check_mach ar f vals segs cert abi = ok (opt_verify.VALID, ar')) :
    certcheck_mach.path_check.tgt_cover segs cert = ok opt_verify.VALID := by
  have ne : opt_verify.REJECT_SIZE ≠ opt_verify.VALID := by
    unfold opt_verify.REJECT_SIZE opt_verify.VALID
    decide
  unfold certcheck_mach.path_check.check_mach at h
  obtain ⟨⟨code, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if (code != opt_verify.VALID) = true then _ else _) = _ at h
  by_cases hc : (code != opt_verify.VALID) = true
  · rw [if_pos hc] at h
    have e : code = opt_verify.VALID := congrArg Prod.fst (Result.ok_injective h)
    simp [e] at hc
  rw [if_neg hc] at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | false =>
    rw [if_neg (by simp)] at h
    exact absurd (congrArg Prod.fst (Result.ok_injective h)) ne
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | false =>
    rw [if_neg (by simp)] at h
    exact absurd (congrArg Prod.fst (Result.ok_injective h)) ne
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | false =>
    rw [if_neg (by simp)] at h
    exact absurd (congrArg Prod.fst (Result.ok_injective h)) ne
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | false =>
    rw [if_neg (by simp)] at h
    exact absurd (congrArg Prod.fst (Result.ok_injective h)) ne
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | false =>
    rw [if_neg (by simp)] at h
    exact absurd (congrArg Prod.fst (Result.ok_injective h)) ne
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨code1, hcov, h⟩ := (bind_eq_ok _ _ _).mp h
  have e : code1 = opt_verify.VALID := congrArg Prod.fst (Result.ok_injective h)
  rw [hcov, e]

/-- Every segment of an accepted function moves forward. -/
theorem fwd_of (hd : d.Accepts low target mach' certs sigs g) (ci : Nat) (h : ci < d.segs.val.length) :
    SegFwd d.segs.val[ci] := by
  obtain ⟨-, hlen, -⟩ := checkMachListed_meta hd.listed
  obtain ⟨_, s, _, -, hs, -, -, hck, -⟩ := (checkMach_cutRow hd.listed).2 ci (by omega)
  rw [List.getElem?_eq_getElem h] at hs
  cases hs
  exact segFwd_of_check_segment hck

/-- **The contract of a cut at block 0 names entry parameters only**: `entry_ok` at the entry, `label0_ok` at every
other. -/
theorem params_of (hd : d.Accepts low target mach' certs sigs g) (E : CutEnv World)
    (p : BeamcCore.Opt.ssa.SsaProgram) (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) (e : Nat)
    (he : e < (cutCtxOf E p t g d).cert.contracts.val.length) (h0 : cutBlock (cutCtxOf E p t g d) e = 0) (u : Nat)
    (hu : Named ((cutCtxOf E p t g d).cert.contracts.val[e]).mach_locs.val u) :
    ∃ q ∈ (cutCtxOf E p t g d).entry, q.val = u := by
  obtain ⟨hcn, R⟩ := checkMach_cutRow hd.listed
  have he' : e < d.cert.contracts.val.length := he
  obtain ⟨c, _, k, hc, -, hk, hblk, -, -, -, hl⟩ := R e (by omega)
  have hk' : k = d.cert.contracts.val[e] := by
    rw [List.getElem?_eq_getElem he'] at hk
    exact (Option.some.inj hk).symm
  have hb : c.2.val = 0 := by
    have h1 : cutBlock (cutCtxOf E p t g d) e = c.2.val := by
      show ((d.cert.cut.cuts.val[e]?).map (·.2.val)).getD 0 = _
      rw [hc]
      rfl
    rw [← h1, h0]
  have h0l : 0 < d.lf.ssa.blocks.val.length := by omega
  have hb0 := List.getElem?_eq_getElem h0l
  have hent : (cutCtxOf E p t g d).entry = (d.lf.ssa.blocks.val[0]).params.val := by
    show entryOf d.lf.ssa = _
    unfold entryOf
    rw [hb0]
    rfl
  rw [hent]
  obtain ⟨l, lane, u', hin, rfl⟩ := hu
  have hink : (l, .Val lane (.Val u')) ∈ k.mach_locs.val := by rw [hk']; exact hin
  by_cases hz : c.1.val = 0
  · obtain ⟨-, e', hle, hz', -, hke, hok⟩ := BeamcProofs.CertCheck.BootAccept.checkMach_entry hd.listed
    have h1 := cut_zero R hc hz
    have h2 := cut_zero R (List.getElem?_eq_getElem hle) hz'
    subst h1
    subst h2
    rw [← hk'] at hok
    rcases BeamcProofs.CertCheck.BootEntry.entry_ok_spec hb0 hok _ hink with ⟨_, u1, hm, j, hj, -⟩ | ⟨_, hm, -⟩
    · cases hm
      exact ⟨_, List.mem_of_getElem? hj, rfl⟩
    · cases hm
  · exact is_entry_param_spec hb0 (label0_ok_spec (hl hb hz) _ hink lane u' rfl)

/-- **CUT-CONTRACT-NAMES** of an accepted function: `locs_named` at every cut. -/
theorem contractNames_of (hd : d.Accepts low target mach' certs sigs g) (E : CutEnv World)
    (p : BeamcCore.Opt.ssa.SsaProgram) (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) :
    ContractNames (cutCtxOf E p t g d) := by
  intro e he x hx
  obtain ⟨hcn, R⟩ := checkMach_cutRow hd.listed
  have he' : e < d.cert.contracts.val.length := he
  obtain ⟨_, _, k, -, -, hk, -, -, -, hnm, -⟩ := R e (by omega)
  have hk' : k = d.cert.contracts.val[e] := by
    rw [List.getElem?_eq_getElem he'] at hk
    exact (Option.some.inj hk).symm
  exact locs_named_spec hnm x (by rw [hk']; exact hx)

/-- No contract of an accepted function names the unused index `NONE` as a value. -/
theorem named_ne_none (hd : d.Accepts low target mach' certs sigs g) (E : CutEnv World)
    (p : BeamcCore.Opt.ssa.SsaProgram) (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) :
    ∀ c (hc : c < (cutCtxOf E p t g d).cert.contracts.val.length), ∀ v,
      BeamcProofs.CertCheck.StartCoh.Named ((cutCtxOf E p t g d).cert.contracts.val[c]).mach_locs.val v →
        v ≠ ssa_sym.sym.NONE.val := by
  rintro c hc v ⟨l, lane, u, hin, rfl⟩
  rcases contractNames_of hd E p t c hc _ hin with ⟨_, _, h, -, hne⟩ | ⟨_, h⟩
  · injection h with _ h
    injection h with h
    subst h
    exact fun e => hne (UScalar.eq_of_val_eq e)
  · cases h

/-- **`EdgeStat` of an accepted function** on x86-64, of a lowered program whose functions are well typed. -/
theorem edgeStat_of (hd : d.Accepts low .LinuxX86_64 mach' certs sigs g) (E : CutEnv World)
    (p : BeamcCore.Opt.ssa.SsaProgram) (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable)
    (harch : E.arch = MachEv.Arch.x86)
    (wf : ∀ (g : Nat) (f : BeamcCore.Opt.ssa.SsaFunction), p.functions.val[g]? = some f →
      BeamcProofs.SsaSym.WfTyped (sigsOf p) f)
    (ids : Opt.FullPassSound.Gvn.FunctionIds p) (row : p.functions.val[g]? = some d.lf.ssa)
    (stat : ∀ Es : Env, EnvTyped (cutCtxOf E p t g d).f Es → Es.literal = (cutCtxOf E p t g d).link.literal →
      (cutCtxOf E p t g d).SrcNames Es → Statics (cutCtxOf E p t g d) Es) :
    EdgeStat (cutCtxOf E p t g d) (sigsOf p) where
  stat := stat
  rows := (stat ⟨fun _ => none, fun _ => none, (cutCtxOf E p t g d).link.literal, (cutCtxOf E p t g d).names.names,
      (cutCtxOf E p t g d).rawMark⟩
    ⟨fun _ _ _ _ h => by simp at h, BeamcProofs.RouteB.Checker.CutBootEntry.programLink_literal_termShape p t⟩ rfl
    ⟨rfl, fun _ => rfl, rfl⟩).rows
  heap _ := by
    show d.abi.heap_reg.val = E.arch.heapReg
    rw [harch]
    exact cut_abi_x86_heap hd.abi
  ret := by
    show E.arch.heapReg ≠ E.arch.retReg
    rw [harch]
    simp [MachEv.Arch.x86]
  entry blk0 h := by
    have h : d.lf.ssa.blocks.val[0]? = some blk0 := h
    show entryOf d.lf.ssa = _
    unfold entryOf
    rw [h]
    rfl
  callee := (baseOf_spec ids row).1
  wf := wf _ _ row
  sig := by
    show (p.functions.val[d.lf.ssa.id.val]?).map _ = _
    rw [ids g _ row, row]
    rfl
  mean e he x hx := by
    rcases contractNames_of hd E p t e he x hx with ⟨lane, u, h, -⟩ | h
    · exact .inl ⟨lane, u, h⟩
    · exact .inr h
  facts := (BeamcProofs.CertCheck.BootAccept.checkMach_entry hd.listed).1
  stackLo0 := (BeamcProofs.Top.CutBootOf.cut_abi_stack_x86 hd.abi).1
  inStack d hd' x hx := BeamcProofs.CertCheck.LocsSorted.checkMach_locsInStack hd.listed d hd' x hx
  params := params_of hd E p t
  typed e he v hv := by
    obtain ⟨l, lane, u, hin, rfl⟩ := hv
    rcases contractNames_of hd E p t e he _ hin with ⟨_, _, h, hlt, -⟩ | ⟨_, h⟩
    · cases h
      exact ⟨_, List.getElem?_eq_getElem hlt⟩
    · cases h
  contracts c hc := by
    obtain ⟨-, hlen, -⟩ := checkMachListed_meta hd.listed
    have h1 := (checkMach_cutRow hd.listed).1
    have hc : c < d.segs.val.length := hc
    show c < d.cert.contracts.val.length
    omega

/-- The arena the producer left has not overflowed: `check_mach` only adds to it, and its last arena has not. -/
theorem room_of (hd : d.Accepts low target mach' certs sigs g) : d.arP.overflow = false := by
  obtain ⟨no, fr, -⟩ := BeamcProofs.CertCheck.CheckMachAll.checkMach_allPaths CutStepGlue.gcGrows hd.listed hd.bifs
  by_contra h
  have h : d.arP.overflow = true := by simpa using h
  rw [fr.1 h] at no
  cases no

/-- **`FnStat` of an accepted function** on x86-64. -/
theorem fnStat_of (hd : d.Accepts low .LinuxX86_64 mach' certs sigs g) (E : CutEnv World)
    (p : BeamcCore.Opt.ssa.SsaProgram) (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable)
    (harch : E.arch = MachEv.Arch.x86)
    (wf : ∀ (g : Nat) (f : BeamcCore.Opt.ssa.SsaFunction), p.functions.val[g]? = some f →
      BeamcProofs.SsaSym.WfTyped (sigsOf p) f)
    (ids : Opt.FullPassSound.Gvn.FunctionIds p) (row : p.functions.val[g]? = some d.lf.ssa)
    {P : WProg World} (hP : P.arch = MachEv.Arch.x86) (hX : P.X g = cutCtxOf E p t g d)
    (hpaths : P.paths g = pathsOf (P.X g))
    (hseg : ∀ q s, (P.X g).segs.val[q.shape.startCut]? = some s → P.seg g q = s)
    (hW : CallsOf (P.X g) .LinuxX86_64 (P.W g)) (harF : (P.W g).arF = d.arP)
    (hdom : ∀ ci n c, (P.W g).C ci n = some c → ci.val < d.segs.val.length)
    (ops : P.prog.funcs[g]? = some (P.W g).mf.ops.val) (below : LabelsBelow (P.W g).mf)
    (uniq : BeamcProofs.Sim.F0.LabelsUnique (P.W g).mf.ops.val)
    (mask : P.prog.savedCsrMask g = d.mf.saved_csr_mask.val) (link : (P.X g).LinkOk) (lits : (P.X g).LitFacts)
    (stat : ∀ Es : Env, EnvTyped (P.X g).f Es → Es.literal = (P.X g).link.literal →
      (P.X g).SrcNames Es → Statics (P.X g) Es)
    (small : d.lf.ssa.blocks.val.length < 2 ^ 32)
    (callees : Callees P BeamcProofs.Sim.F0.AbiWitness.abiReal (sigsOf p) g)
    (tie : ∀ (f np nr : U32) rs, (P.W g).sigs.val[f.val]? = some (np, nr) → (sigsOf p).rets f = some rs →
      nr.val = rs.length) :
    FnStat P BeamcProofs.Sim.F0.AbiWitness.abiReal (sigsOf p) g := by
  have fwd : ∀ (ci : Nat) (h : ci < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci] := by
    rw [hX]
    exact fwd_of hd
  have hdom' : ∀ ci n c, (P.W g).C ci n = some c → ci.val < (P.X g).segs.val.length := by
    rw [hX]
    exact hdom
  obtain ⟨ri, hri, hregs⟩ := hW.ri
  obtain ⟨hargs, r0, hr0, hret, hctx, hsp, hri2⟩ := x86_roles hri hregs
  have hB : ∀ ci n (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci n = some cl →
      cl.pB.ri = (P.W g).p0.ri := fun ci n cl hc => ((hW.inv ci (hdom' ci n cl hc)).lp _ _ hc).2.ri
  exact {
    table := BeamcProofs.Top.CutNoTrap.tableOf_of hW ops below uniq
    segs := by
      intro q hq
      rw [hpaths] at hq
      obtain ⟨_, ci, _, hs, _, -, -, e⟩ := (pathsOf_spec (P.X g) q).mp hq
      have hc : q.shape.startCut = ci := by rw [e]; rfl
      have h : (P.X g).segs.val[q.shape.startCut]? = some (P.X g).segs.val[ci] := by
        rw [hc]
        exact List.getElem?_eq_getElem hs
      rw [hseg q _ h]
      exact h
    fwd := fun ci hs => fwd ci.val hs
    entry := hW.entryLabel
    edge := by
      revert stat
      rw [hX]
      exact fun stat => edgeStat_of hd E p t harch wf ids row stat
    call := ⟨link, lits, fwd, stat, by rw [hX]; exact small, raisedOff _, by rw [hX]; exact uniq⟩
    callees := callees
    room := by rw [harF]; exact room_of hd
    args := fun ci n cl hc => by rw [hB ci n cl hc, hP]; exact hargs
    rets := fun ci n cl hc => by rw [hB ci n cl hc, hP]; exact ⟨r0, hr0, hret, hctx, hsp⟩
    ri := by rw [hP]; exact hri2
    tie := tie
    mabi := by rw [hX]; rfl
    good := by rw [hX]; exact (BeamcProofs.CertCheck.TgtCover.tgt_cover_sound (checkMach_cover hd.checked)).2
    arP := by rw [hX, harF]; rfl
    sorted := by
      rw [hX]
      intro c ct h
      obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.mp h
      exact BeamcProofs.CertCheck.LocsSorted.checkMach_locsSorted hd.listed c hc
    window := by
      rw [hX, hP]
      obtain ⟨h1, h2⟩ := BeamcProofs.Top.CutBootOf.cut_abi_stack_x86 hd.abi
      exact ⟨h1, le_of_eq h2⟩
    slots := by
      rw [hX, hP, mask]
      exact cut_abi_slots hd.abi
    cuts := by
      obtain ⟨-, h, -⟩ := checkMachListed_meta hd.listed
      rw [hX]
      exact Nat.le_of_eq h.symm }

end

end BeamcProofs.Top.CutFnStat

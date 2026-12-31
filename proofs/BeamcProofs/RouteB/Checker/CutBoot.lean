import BeamcProofs.CertCheck.ZonesInBoot
import BeamcProofs.CertCheck.BootAccept
import BeamcProofs.CertCheck.BootGlue
import BeamcProofs.CertCheck.CutChecked
import BeamcProofs.CertCheck.BootRegion
import BeamcProofs.CertCheck.CutArgLoc
import BeamcProofs.CertCheck.StartCoh
import BeamcProofs.Opt.Extracted.SinkReads

/-!
# Rule 12 for one checked function: the boot state enters the entry cut (G7)

`bootAt_cut`: at the boot state `s0` of the compiled function `X.func` (`MachEv.Init`, `BootOk`),
with the source's run from the initial state safe (`SafeFrom`) and `check_mach_listed` accepting
`X`'s certificate, the initial states are related by the cut hop's `Checked` instance
(`cutChecked X …`) at the entry cut (`RelI … (.atCut e)`). The whole-program instance
(`composeCut`, LV) takes the function `f = s0.func` and applies this to `X_f`.

The entry cut's facts are read off the acceptance (`BootAccept.checkMach_entry`: no invariant
facts, an entry cut at tgt position `0` and src block `0`, `entry_ok`); `boot_contract` /
`boot_run` (P3) do the rest. Named premises:

* `FcLink X fc` — the certificate's function record is `X`'s (built with `X_f`; LV).
* `EntryAbi X` — the entry block's parameters are `X.entry`, distinct; the checker ABI's argument
  locations are the arch's argument registers; `X.f` has unique definitions; the link's literals
  are terms.
* `EntryRegions X sp ctx` (`hrg`) — the entry regions lie in the machine's zones, for environments
  pinned at the boot SP / `ctx`: P3's `BootRegion.entry_regionFacts` (with the `cut_abi` call-site
  facts on `stack_lo` / `stack_hi` / `raPush`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.CutBoot

open BeamcCore.CertCheck
open BeamcProofs.Spec FullMachine
open BeamcProofs.RouteB.Checker
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.BootCoh (IsParam)
open BeamcProofs.CertCheck.BootSrc (bootEs)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)

variable {World : Type}

/-- The certificate's record of the function is `X`'s (LV: `X_f` is built from `cert.funcs f`). -/
structure FcLink (X : CutCtx World) (fc : BeamcProofs.Sim.MachRel.FuncCert) : Prop where
  fn : fc.fn = X.f
  entry : fc.entry = X.entry
  modAtom : fc.modAtom = X.m
  base : fc.base = X.base

/-- The entry's static facts (named premises). -/
structure EntryAbi (X : CutCtx World) : Prop where
  /-- The entry block's parameters are the entry list. -/
  block0 : ∃ b0, X.f.blocks.val[0]? = some b0 ∧ b0.params.val = X.entry
  /-- The entry parameters are distinct (`verify_function`). -/
  nodup : (X.entry.map (fun e : U32 => e.val)).Nodup
  /-- The checker ABI's argument registers are the arch's. -/
  argRegs : ∀ (j : Nat) (r : U32), X.abi.arg_locs.val[j]? = some (BeamcCore.Opt.certfmt.MachLoc.Reg r) →
    X.arch.cArgs[j]? = some r.val
  /-- Every argument location is a register. False for `cut_abi` past `|cArgs|` parameters (its
  `CtxWord` locations): BOOT-ARGS-CTXWORDS (OPEN, G7), so `bootAt_cut` covers functions with at
  most `|cArgs|` parameters. -/
  inRegs : BeamcProofs.CertCheck.BootEntry.ArgsInRegs X.abi
  /-- Every entry parameter has a register argument location (BOOT-ARGS-CTXWORDS). -/
  hasLoc : ∀ j : Nat, j < X.entry.length → ∃ r : U32, X.abi.arg_locs.val[j]? = some (.Reg r)
  /-- Each value has one definition (`verify_function`). -/
  unique : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs X.f
  /-- No parameter is a raw stack trace (EXC-RAW, `raw_flow_ok`). -/
  rawEntry : ∀ p ∈ X.entry, ¬ BeamcProofs.SsaSym.Ext.RawId X.f p
  /-- The link's literals are terms. -/
  litTerms : ∀ n x, X.link.literal n = some x → FullVal.TermShape x

/-- **`hrg`** (P3 `BootRegion.entry_regionFacts`): an entry start state's regions lie in the
machine's zones, for an environment pinned at the boot SP and `ctx`. -/
def EntryRegions (X : CutCtx World) (s0 : BeamcProofs.Sim.MachEv.State World) (sp ctx : BitVec 64) : Prop :=
  ∀ (E : BeamcProofs.SsaSym.W.WEnv) (ρ : Nat → BitVec 64) (st : certcheck_mach.MState),
    E.spEntry = sp → E.ctx = ctx → st.room = 0#i64 → st.tags.val = [] → st.ctx_slots.val = [] →
    st.stack_lo = X.abi.stack_lo → st.stack_hi = X.abi.stack_hi →
    ∃ Zn, BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st ∧ BeamcProofs.CertCheck.ZonesIn.ZonesAt X.arch X.mabi X.prog s0 Zn

/-- **`EntryRegions` on the real ABI** from P3's `BootRegion.entry_regionFacts_heapReg` (the
machine's own zones, heap top at the heap register; BOOT-HEAP-TOP): the boot state's `Init`, whose
`Separated` has `youngLo ≤ heapReg` as its fourth part, and the checker ABI's stack window (`hlo0` / `hhi`: ENTRY-STACK-WINDOW, the `cut_abi` call site; `hra`: `raPush ≤ 8`). -/
theorem entryRegions_real {X : CutCtx World} {f : Nat} {s0 : BeamcProofs.Sim.MachEv.State World}
    (init : BeamcProofs.Sim.MachEv.Init X.arch BeamcProofs.Sim.F0.AbiWitness.abiReal X.prog f s0)
    (hlo0 : 0 ≤ X.abi.stack_lo.val) (hhi : X.abi.stack_hi.val ≤ X.arch.raPush)
    (hra : X.arch.raPush ≤ 8) (hm : X.mabi = BeamcProofs.Sim.F0.AbiWitness.abiReal) :
    EntryRegions X s0 (s0.m.regs X.arch.spReg) s0.proc.ctxAddr := by
  intro E ρ st hsp hctx hroom htags hcs hlo hhi'
  have hyh : s0.proc.youngLo.toNat ≤ (s0.m.regs X.arch.heapReg).toNat := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sep⟩ := init.entry
    exact sep.2.2.2.1
  rw [hm]
  exact BeamcProofs.CertCheck.ZonesIn.entry_regionFacts_zonesIn init hyh
    init.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 (le_refl _) hsp hctx
    hroom htags hcs (by rw [hlo]; exact hlo0) (by rw [hhi']; exact hhi) hra

/-- **`EntryRegions` wherever a function is entered** on the real ABI: a call or a tail call enters it with callers
below, so not at an `Init`; the machine's own zones there. -/
theorem entryRegions_at {X : CutCtx World} {s0 : BeamcProofs.Sim.MachEv.State World}
    (hsptop : (s0.m.regs X.arch.spReg).toNat + X.arch.raPush ≤ s0.stackTop.toNat)
    (hguard : s0.stackLo.toNat + BeamcProofs.Sim.F0.AbiWitness.abiReal.stackGuard + 16 ≤
      (BeamcProofs.Sim.MachEv.ctxWord BeamcProofs.Sim.F0.AbiWitness.abiReal s0 .stackLimit).toNat)
    (hlimsp : (BeamcProofs.Sim.MachEv.ctxWord BeamcProofs.Sim.F0.AbiWitness.abiReal s0 .stackLimit).toNat ≤
      (s0.m.regs X.arch.spReg).toNat)
    (sep : BeamcProofs.Sim.MachEv.Separated X.arch BeamcProofs.Sim.F0.AbiWitness.abiReal s0)
    (osep : BeamcProofs.Sim.MachEv.OffSeparated BeamcProofs.Sim.F0.AbiWitness.abiReal X.prog s0)
    (hlo0 : 0 ≤ X.abi.stack_lo.val) (hhi : X.abi.stack_hi.val ≤ X.arch.raPush)
    (hra : X.arch.raPush ≤ 8) (hm : X.mabi = BeamcProofs.Sim.F0.AbiWitness.abiReal) :
    EntryRegions X s0 (s0.m.regs X.arch.spReg) s0.proc.ctxAddr := by
  intro E ρ st hsp hctx hroom htags hcs hlo hhi'
  rw [hm]
  refine ⟨BeamcProofs.CertCheck.ZonesOf.zonesOf X.arch BeamcProofs.Sim.F0.AbiWitness.abiReal X.prog s0 sep osep
      (s0.m.regs X.arch.heapReg).toNat sep.2.2.2.1 sep.1,
    BeamcProofs.CertCheck.BootRegion.entry_regionFacts_at hsptop hguard hlimsp sep ?_ ?_ hsp hctx hroom htags hcs
      (by rw [hlo]; exact hlo0) (by rw [hhi']; exact hhi) hra,
    ⟨BeamcProofs.CertCheck.ZonesIn.zonesIn_zonesOf, fun _ _ h =>
      BeamcProofs.CertCheck.ZonesIn.heapView_heapZ (abi := BeamcProofs.Sim.F0.AbiWitness.abiReal) (le_refl _) h⟩⟩
  · intro a w hw hl hu
    exact ⟨hw, hl, hu⟩
  · intro f hf
    exact ⟨by decide, f, hf, le_refl _, le_refl _⟩

/-- **`ConstRegs` at the entry** (`boot_run`'s `hcr`): no constant row's definition dominates the
function's first position, since the only definitions available there are the entry block's
parameters and a value has one definition. -/
theorem constRegs_entry {f : BeamcCore.Opt.ssa.SsaFunction}
    (unique : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs f)
    (E : BeamcProofs.SsaSym.Env) (entry : List BeamcCore.Opt.ssa.ValId) (regs : RegFile) :
    BeamcProofs.SsaSym.Ext.ConstRegs f E entry regs (0, 0) := by
  intro blk ins v n hblk hins hr hdom
  exfalso
  obtain ⟨b, p, hdef, hpd⟩ := hdom
  -- the definition's site dominates `(0, 0)`: it is `(0, 0)` itself
  have hsite : (b, BeamcProofs.Opt.Extracted.Sroa.site p) = ((0 : Nat), (0 : Nat)) := by
    rcases hpd with h | h
    · exact h
    · exact (h Relation.ReflTransGen.refl).elim
  simp only [Prod.mk.injEq] at hsite
  obtain ⟨rfl, hs⟩ := hsite
  have hp : p = none := by
    cases p with
    | none => rfl
    | some k => simp [BeamcProofs.Opt.Extracted.Sroa.site] at hs
  subst hp
  -- the constant row is a second definition, at an instruction
  obtain ⟨b', hb'⟩ := List.getElem_of_mem hblk
  obtain ⟨k, hk⟩ := List.getElem_of_mem hins
  obtain ⟨hb'l, rfl⟩ := hb'
  obtain ⟨hkl, rfl⟩ := hk
  have hdef' : BeamcProofs.Opt.Extracted.SinkLayout.Defines f v b' (some k) :=
    ⟨_, _, List.getElem?_eq_getElem hb'l, List.getElem?_eq_getElem hkl, BeamcProofs.SsaSym.Ext.recipe_dst_mem hr⟩
  have := (BeamcProofs.Opt.Extracted.SinkLayout.Defines.unique unique hdef hdef').2
  cases this

/-- **Rule 12 for one checked function** (`BootOb` at `X_f`). -/
theorem bootAt_cut {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi}
    {paths : List CPath} {M : Nat} {cutRank : Nat → Nat}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    {vals : Slice BeamcCore.Opt.witness.ValFact} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (acc : certcheck_mach.path_check.check_mach_listed ar X.f vals X.segs X.cert X.abi =
      ok (opt_verify.VALID, ar'))
    {s0 : BeamcProofs.Sim.MachEv.State World} {f : Nat}
    (hf : f = X.func) (init : BeamcProofs.Sim.MachEv.Init X.arch mabi X.prog f s0)
    {T : MTrace X mabi} {B : Nat → Prop} {Cut : Nat × Nat → Prop} {E : Nat → Nat} {W : SegCalls}
    {cm : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {k : Nat × Nat} (hT : T.st k.1 = s0)
    {fc : BeamcProofs.Sim.MachRel.FuncCert} (link : FcLink X fc) (ea : EntryAbi X)
    {process : Process World} {args : List FullVal}
    (boot : BeamcProofs.Sim.F0.BootOk X.arch mabi X.prog X.runtime s0 fc process args)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args))
    (hrg : EntryRegions X s0 (s0.m.regs X.arch.spReg) s0.proc.ctxAddr)
    -- the run is at a cut point there
    (he0 : Cut k)
    -- the two sides' worlds at the start (CUT-WORLD-AHEAD; from `BootOk` once it carries the pid and the mailbox)
    (ahead : AheadX X (State.initial ⟨fc.modAtom, fc.base⟩ process args) s0) :
    ∃ x, RelI (cutChecked X mabi paths M cutRank T B Cut E W cm ma pw Exit) x
      (State.initial ⟨fc.modAtom, fc.base⟩ process args) k := by
  obtain ⟨hfacts, e, he, hpc0, hb0e, hkl, hok⟩ :=
    BeamcProofs.CertCheck.BootAccept.checkMach_entry acc
  obtain ⟨b0, hb0, hps⟩ := ea.block0
  have hloc := BeamcProofs.CertCheck.BootEntry.entry_ok_spec hb0 hok
  rw [hps] at hloc
  have hk : ∀ (hc : e < X.cert.contracts.val.length),
      ∀ x ∈ (X.cert.contracts.val[e]).mach_locs.val,
        BeamcProofs.CertCheck.BootEntry.EntryLocR X.entry X.abi.arg_locs.val x :=
    fun _ x hx => BeamcProofs.CertCheck.BootEntry.entryLocR_of ea.inRegs hx (hloc x hx)
  have hfe : ∀ (hi : e < X.cert.cut.inv.val.length), (X.cert.cut.inv.val[e]).facts.val = [] :=
    fun hi => hfacts e hi
  have hcb : cutBlock X e = 0 := by
    simp [cutBlock, List.getElem?_eq_getElem he, hb0e]
  have hcp : cutPc X e = 0 := by
    simp [cutPc, labelStart, List.getElem?_eq_getElem he, hpc0]
  obtain ⟨hfn, hent, hmod, hbase⟩ := link
  have nd : (fc.entry.map (fun e : U32 => e.val)).Nodup := by
    rw [hent]; exact ea.nodup
  have harg : ∀ j : Nat, j < fc.entry.length → ∃ r : U32,
      X.abi.arg_locs.val[j]? = some (BeamcCore.Opt.certfmt.MachLoc.Reg r) := by
    rw [hent]; exact ea.hasLoc
  have hP := BeamcProofs.CertCheck.BootGlue.boot_hP (lit := X.link.literal)
    (names := X.names.names) (mark := X.rawMark) boot nd ea.argRegs harg
  have hty := BeamcProofs.CertCheck.BootGlue.boot_hty boot ea.argRegs harg
  have hw := BeamcProofs.CertCheck.BootGlue.boot_hw (regs := s0.m.regs) nd ea.argRegs
  rw [hent, hfn] at hP
  rw [hent, hfn] at hty
  rw [hent] at hw
  let pin : EntryPin := ⟨s0.m.regs X.arch.spReg, s0.proc.ctxAddr,
    BeamcProofs.Sim.MachEv.heapView X.arch X.prog s0⟩
  refine ⟨.atCut e, ?_⟩
  show _ ∧ ∃ entryCsr pin, CutContract X entryCsr pin e _ (T.st k.1) ∧ AheadX X _ (T.st k.1)
  rw [hT]
  refine ⟨he0, fun k => s0.m.regs k, pin, ?_, ahead⟩
  refine BeamcProofs.CertCheck.BootContract.boot_contract he hcb
    ⟨by show fc.modAtom = X.m; exact hmod,
     by show fc.base = blockPc X.f X.base 0; simp [blockPc, hbase],
     by rw [init.1, hf],
     by rw [init.2.1, hcp]⟩ safe (viewLe_refl _) rfl ?_
  refine BeamcProofs.CertCheck.BootContract.boot_run (ps := X.entry) (pin := pin)
    (w := BeamcProofs.CertCheck.BootGlue.paramW X.entry X.arch.cArgs s0.m.regs)
    hk hfe hP (fun u j r hj hr => hw u j r hj hr)
    (fun _ _ _ _ hl => absurd (ea.inRegs _ (List.mem_of_getElem? hl)) (by rintro ⟨_, h⟩; cases h))
    (fun _ _ _ _ hl => absurd (ea.inRegs _ (List.mem_of_getElem? hl)) (by rintro ⟨_, h⟩; cases h))
    (fun _ _ => rfl) ?_ hcb
    (constRegs_entry ea.unique _ _ _) hty ea.litTerms
    (BeamcProofs.CertCheck.StartCoh.start_raw hk ea.rawEntry)
  intro ar0 work work1 ar1 st env rd lits hsr _
  obtain ⟨es, -, hlo, hhi⟩ :=
    BeamcProofs.CertCheck.BootRun.startRun_entry' (ps := X.entry) hk hfe hsr
  exact hrg _ _ st rfl rfl es.room es.tags es.ctx_slots hlo hhi

/-! ## Arguments past the argument registers (BOOT-ARGS-CTXWORDS, step 1: the statements)

`cut_abi` gives argument `j ≥ |cArgs|` the `ctx` x-register word `j - |cArgs|` (`CtxWord`;
`certcheck_mach.rs` `cut_abi`, `CertCheck.CutArgLoc.cut_abi_arg_locs`, #1934; `argLocsCut_of_cut_abi`). Step 2 proves
`bootAt_cut` with `ArgLocsCut` in place of `EntryAbi.inRegs` / `hasLoc` and `BootCtxArgs` beside
`BootOk`; both reduce to today's premises for functions with at most `|cArgs|` parameters
(`argLocsCut_of_entryAbi`, `bootCtxArgs_of_short`). -/

/-- **The boot facts of the arguments in `ctx` words**: argument `j ≥ |cArgs|` is represented by
the boot state's `ctx` x-register word `j - |cArgs|`, in the parameter's lane (what `BootOk.argsRepr`
says of the register arguments). -/
def BootCtxArgs (arch : BeamcProofs.Sim.MachEv.Arch) (abi : BeamcProofs.Sim.MachEv.Abi)
    (prog : BeamcProofs.Sim.MachEv.Prog) (s0 : BeamcProofs.Sim.MachEv.State World)
    (fc : BeamcProofs.Sim.MachRel.FuncCert) (args : List FullVal) : Prop :=
  ∀ (j : Nat) id v, fc.entry[j]? = some id → arch.cArgs.length ≤ j → args[j]? = some v →
    ∃ ty, BeamcProofs.SsaSym.TyIs fc.fn id ty ∧
      BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView arch prog s0) ty
        (BeamcProofs.Sim.MachEv.ctxWord abi s0 (.xReg (j - arch.cArgs.length))) v

/-- **The checker ABI's argument locations**, `cut_abi`'s: register `cArgs[j]` below `|cArgs|`,
else the `ctx` word of x register `j - |cArgs|` (`CutArgLoc.argLoc`). -/
def ArgLocsCut (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) : Prop :=
  ∀ j, j < X.entry.length → ∃ l, X.abi.arg_locs.val[j]? = some l ∧
    (j < X.arch.cArgs.length → ∃ r : U32, l = .Reg r ∧ X.arch.cArgs[j]? = some r.val) ∧
    (X.arch.cArgs.length ≤ j → ∃ u : U32, l = .CtxWord u ∧
      u.val = mabi.ctxOff (.xReg (j - X.arch.cArgs.length)) ∧
      ∃ k : Std.I64, k.bv = BitVec.ofNat 64 u.val ∧ certcheck_mach.ctx_real_offset k = ok true)

/-- Today's register-only premises are the special case. -/
theorem argLocsCut_of_entryAbi {X : CutCtx World} (mabi : BeamcProofs.Sim.MachEv.Abi)
    (ea : EntryAbi X) : ArgLocsCut X mabi := by
  intro j hj
  obtain ⟨r, hr⟩ := ea.hasLoc j hj
  have hc := ea.argRegs j r hr
  have hjc : j < X.arch.cArgs.length := (List.getElem?_eq_some_iff.mp hc).1
  exact ⟨_, hr, fun _ => ⟨r, rfl, hc⟩, fun h => absurd h (Nat.not_le.mpr hjc)⟩

/-- A function with at most `|cArgs|` parameters has no `ctx`-word argument. -/
theorem bootCtxArgs_of_short {arch : BeamcProofs.Sim.MachEv.Arch} {abi : BeamcProofs.Sim.MachEv.Abi}
    {prog : BeamcProofs.Sim.MachEv.Prog} {runtime : Runtime World} {s0 : BeamcProofs.Sim.MachEv.State World}
    {fc : BeamcProofs.Sim.MachRel.FuncCert} {process : Process World} {args : List FullVal}
    (_boot : BeamcProofs.Sim.F0.BootOk arch abi prog runtime s0 fc process args)
    (short : fc.entry.length ≤ arch.cArgs.length) : BootCtxArgs arch abi prog s0 fc args := by
  intro j id v hid hj hv
  have : j < args.length := (List.getElem?_eq_some_iff.mp hv).1
  have : j < fc.entry.length := (List.getElem?_eq_some_iff.mp hid).1
  omega

/-- **`ArgLocsCut` from `cut_abi`** (`CutArgLoc.cut_abi_arg_locs`, #1934): the checker `Abi` that
`cut_abi` builds for the function's `nparams` parameters, within `cut_args_fit`, on the real ABI. -/
theorem argLocsCut_of_cut_abi {X : CutCtx World} {target : BeamcCore.Opt.Target}
    {names : Slice String} {fs : Std.U32} {nparams : Std.Usize} {mask : Std.U8}
    {lts : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U64)}
    (h : certcheck_mach.path_check.cut_abi_lits target names fs nparams mask lts = ok X.abi)
    (hn : X.entry.length = nparams.val)
    (hfit : nparams.val ≤ (CertCheck.CutArgLoc.regArgs target).length + 16)
    (harch : X.arch.cArgs = CertCheck.CutArgLoc.regArgs target) :
    ArgLocsCut X BeamcProofs.Sim.F0.AbiWitness.abiReal := by
  obtain ⟨hlen, hall⟩ := CertCheck.CutArgLoc.cut_abi_arg_locs h hfit
  intro j hj
  have hjl : j < X.abi.arg_locs.val.length := by omega
  have his := hall j hjl
  refine ⟨_, List.getElem?_eq_getElem hjl, fun hreg => ?_, fun hctx => ?_⟩
  · rw [harch] at hreg
    have ha : CertCheck.CutArgLoc.argLoc (CertCheck.CutArgLoc.regArgs target) j =
        .reg ((CertCheck.CutArgLoc.regArgs target).getD j 0) := by
      simp [CertCheck.CutArgLoc.argLoc, hreg]
    rw [ha] at his
    revert his
    cases X.abi.arg_locs.val[j] with
    | Reg u =>
      intro his
      refine ⟨u, rfl, ?_⟩
      rw [harch, List.getElem?_eq_getElem hreg]
      simp only [CertCheck.CutArgLoc.ArgLoc.Is] at his
      rw [his]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hreg]
    | _ => intro his; exact his.elim
  · rw [harch] at hctx
    rw [CertCheck.CutArgLoc.argLoc_ctx_xReg hctx] at his
    revert his
    cases X.abi.arg_locs.val[j] with
    | CtxWord u =>
      intro his
      refine ⟨u, rfl, by rw [harch]; exact his, ?_⟩
      have hi : j - (CertCheck.CutArgLoc.regArgs target).length < 16 := by omega
      have hu : u.val = 104 + 8 * (j - (CertCheck.CutArgLoc.regArgs target).length) := his
      have hm : j - (CertCheck.CutArgLoc.regArgs target).length < 16 := hi
      have hreal : ∀ k : Std.I64, 104 ≤ k.val → k.val < 232 → (k.val - 104) % 8 = 0 →
          certcheck_mach.ctx_real_offset k = Aeneas.Std.Result.ok true := by
        intro k hlo hhi hmod
        have hlen_eq : ∀ (named : Array Std.I32 9#usize),
            Slice.len (Array.to_slice named) = 9#usize := fun named => by
          apply UScalar.eq_of_val_eq
          have : named.val.length = 9 := by simpa using named.property
          simp [Slice.len, Array.to_slice, this]
        have hloop : ∀ (n : Nat) (named : Array Std.I32 9#usize) (found : Bool) (i : Usize),
            9 - i.val = n → i.val ≤ 9 →
            ∃ b : Bool, certcheck_mach.ctx_real_offset_loop k named found i = Aeneas.Std.Result.ok b := by
          intro n
          induction n with
          | zero =>
            intro named found i hn9 hi9
            refine ⟨found, ?_⟩
            unfold certcheck_mach.ctx_real_offset_loop
            rw [loop.eq_1]
            unfold certcheck_mach.ctx_real_offset_loop.body
            have hnl : ¬ (i < Slice.len (Array.to_slice named)) := by
              rw [hlen_eq named]
              intro h; exact absurd h (by change ¬ (i.val < 9); omega)
            simp only [lift, bind_ok, hnl, ↓reduceIte]
          | succ n ih =>
            intro named found i hn9 hi9
            unfold certcheck_mach.ctx_real_offset_loop
            rw [loop.eq_1]
            unfold certcheck_mach.ctx_real_offset_loop.body
            have hlt : i < Slice.len (Array.to_slice named) := by
              rw [hlen_eq named]
              change i.val < 9; omega
            simp only [lift, bind_ok, hlt, ↓reduceIte]
            cases found
            · have hi_lt : i.val < named.val.length := by
                have : named.val.length = 9 := by simpa using named.property
                omega
              have hget : Array.index_usize named i = Aeneas.Std.Result.ok (named.val[i.val]'hi_lt) := by
                unfold Array.index_usize
                rw [show named[i]? = named.val[i.val]? from rfl, List.getElem?_eq_getElem hi_lt]
              rw [hget, bind_ok]
              obtain ⟨i4, hi4, hi4v⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
                (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
              rw [hi4, bind_ok]
              have h1 : (1#usize : Usize).val = 1 := by decide
              rw [h1] at hi4v
              simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
              have hih := ih named (decide (IScalar.cast .I64 (named.val[i.val]'hi_lt) = k)) i4 (by omega) (by omega)
              simp only [certcheck_mach.ctx_real_offset_loop, certcheck_mach.ctx_real_offset_loop.body, lift, bind_ok] at hih
              exact hih
            · exact ⟨true, by simp only [↓reduceIte, bind_ok]⟩
        unfold certcheck_mach.ctx_real_offset
        obtain ⟨b, hb⟩ := hloop 9 _ false 0#usize (by decide) (by decide)
        rw [hb, bind_ok]
        have hx0 : (IScalar.cast .I64 abi.CTX_OFF_X_REGS : Std.I64).val = 104 := by
          simp [abi.CTX_OFF_X_REGS]
        simp only [lift, bind_ok]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hge : k >= (IScalar.cast .I64 abi.CTX_OFF_X_REGS : Std.I64) := by
            change k.val ≥ _; omega
          simp only [hge, ↓reduceIte]
          obtain ⟨diff, hdiff, hdv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
            (IScalar.sub_spec (x := k) (y := IScalar.cast .I64 abi.CTX_OFF_X_REGS) (by scalar_tac) (by scalar_tac))
          rw [hdiff, bind_ok]
          have hdv' : diff.val = k.val - 104 := by rw [hdv, hx0]
          have h8 : (8#i64 : Std.I64).val = 8 := by decide
          obtain ⟨r, hr, hrv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
            (IScalar.rem_spec diff (y := 8#i64) (by decide))
          rw [hr, bind_ok]
          have hrv' : r.val = 0 := by
            rw [hrv, h8, Int.tmod_eq_emod_of_nonneg (by omega)]; omega
          have hr0 : r = 0#i64 := IScalar.eq_of_val_eq hrv'
          rw [if_pos hr0]
          obtain ⟨q, hq, hqv⟩ := IScalar.div_spec (x := diff) (y := 8#i64) (by decide)
            (fun hc => by rw [h8] at hc; exact absurd hc.2 (by decide))
          rw [hq, bind_ok]
          have hqv' : q.val = (k.val - 104) / 8 := by
            rw [hqv, h8, Int.tdiv_eq_ediv_of_nonneg (by omega), hdv']
          have hcnt : (UScalar.hcast .I64 abi.CTX_X_REG_COUNT : Std.I64).val = 16 := by
            rw [UScalar.hcast_val_eq]; decide +kernel
          have hqlt : q < (UScalar.hcast .I64 abi.CTX_X_REG_COUNT : Std.I64) := by
            change q.val < _; omega
          simp [hqlt]
        · rfl
      set m := j - (CertCheck.CutArgLoc.regArgs target).length
      interval_cases m <;> first
        | exact ⟨104#i64, by rw [hu]; rfl, hreal 104#i64 (by decide) (by decide) (by decide)⟩
        | exact ⟨112#i64, by rw [hu]; rfl, hreal 112#i64 (by decide) (by decide) (by decide)⟩
        | exact ⟨120#i64, by rw [hu]; rfl, hreal 120#i64 (by decide) (by decide) (by decide)⟩
        | exact ⟨128#i64, by rw [hu]; rfl, hreal 128#i64 (by decide) (by decide) (by decide)⟩
        | exact ⟨136#i64, by rw [hu]; rfl, hreal 136#i64 (by decide) (by decide) (by decide)⟩
        | exact ⟨144#i64, by rw [hu]; rfl, hreal 144#i64 (by decide) (by decide) (by decide)⟩
        | exact ⟨152#i64, by rw [hu]; rfl, hreal 152#i64 (by decide) (by decide) (by decide)⟩
        | exact ⟨160#i64, by rw [hu]; rfl, hreal 160#i64 (by decide) (by decide) (by decide)⟩
        | exact ⟨168#i64, by rw [hu]; rfl, hreal 168#i64 (by decide) (by decide) (by decide)⟩
        | exact ⟨176#i64, by rw [hu]; rfl, hreal 176#i64 (by decide) (by decide) (by decide)⟩
        | exact ⟨184#i64, by rw [hu]; rfl, hreal 184#i64 (by decide) (by decide) (by decide)⟩
        | exact ⟨192#i64, by rw [hu]; rfl, hreal 192#i64 (by decide) (by decide) (by decide)⟩
        | exact ⟨200#i64, by rw [hu]; rfl, hreal 200#i64 (by decide) (by decide) (by decide)⟩
        | exact ⟨208#i64, by rw [hu]; rfl, hreal 208#i64 (by decide) (by decide) (by decide)⟩
        | exact ⟨216#i64, by rw [hu]; rfl, hreal 216#i64 (by decide) (by decide) (by decide)⟩
        | exact ⟨224#i64, by rw [hu]; rfl, hreal 224#i64 (by decide) (by decide) (by decide)⟩
    | _ => intro his; exact his.elim

/-! ## Step 2: `bootAt_cut` with `ctx`-word arguments (BOOT-ARGS-CTXWORDS) -/

/-- The entry's static facts with `cut_abi`'s locations (`ArgLocsCut`, registers and `ctx` words)
in place of `EntryAbi.inRegs` / `hasLoc` / `argRegs`. -/
structure EntryAbiCtx (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) : Prop where
  block0 : ∃ b0, X.f.blocks.val[0]? = some b0 ∧ b0.params.val = X.entry
  nodup : (X.entry.map (fun e : U32 => e.val)).Nodup
  /-- `cut_abi`'s argument locations (`argLocsCut_of_cut_abi`). -/
  locs : ArgLocsCut X mabi
  /-- One location per entry parameter (`cut_abi` builds `nparams` of them). -/
  locsLen : X.abi.arg_locs.val.length = X.entry.length
  unique : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs X.f
  /-- No parameter is a raw stack trace (EXC-RAW, `raw_flow_ok`). -/
  rawEntry : ∀ p ∈ X.entry, ¬ BeamcProofs.SsaSym.Ext.RawId X.f p
  litTerms : ∀ n x, X.link.literal n = some x → FullVal.TermShape x

/-- The word of parameter `u`: its argument register below `|cArgs|`, else its `ctx` word. -/
def paramWc (entry : List BeamcCore.Opt.ssa.ValId) (cArgs : List Nat) (regs : Nat → BitVec 64)
    (cw : Nat → BitVec 64) (u : Nat) : BitVec 64 :=
  match (entry.map (fun e : U32 => e.val)).idxOf? u with
  | some j => if j < cArgs.length then regs (cArgs.getD j 0) else cw (j - cArgs.length)
  | none => 0

theorem paramWc_at {entry : List BeamcCore.Opt.ssa.ValId} {cArgs : List Nat}
    {regs cw : Nat → BitVec 64} (nd : (entry.map (fun e : U32 => e.val)).Nodup) {j : Nat} {u : U32}
    (hj : entry[j]? = some u) :
    paramWc entry cArgs regs cw u.val =
      if j < cArgs.length then regs (cArgs.getD j 0) else cw (j - cArgs.length) := by
  have hm : (entry.map (fun e : U32 => e.val))[j]? = some u.val := by simp [hj]
  simp [paramWc, BeamcProofs.CertCheck.BootGlue.idxOf?_nodup nd hm]

/-- `ArgLocsCut` makes every argument location a register or a `ctx` word. -/
theorem argsInRegsCtx_of {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi}
    (ea : EntryAbiCtx X mabi) : BeamcProofs.CertCheck.BootEntry.ArgsInRegsCtx X.abi := by
  intro l hl
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
  obtain ⟨l', hl', hreg, hctx⟩ := ea.locs j (by rw [← ea.locsLen]; exact hj)
  rw [List.getElem?_eq_getElem hj] at hl'
  cases Option.some.inj hl'
  by_cases hlt : j < X.arch.cArgs.length
  · obtain ⟨r, hr, -⟩ := hreg hlt; exact .inl ⟨r, hr⟩
  · obtain ⟨u, hu, -⟩ := hctx (Nat.le_of_not_lt hlt); exact .inr ⟨u, hu⟩

/-- **The entry cut's contract at a function's entry** (rule 12; a boot, a call and a tail call): the source has just
entered the function with `args` in its registers, the machine is at op 0, and each argument's word, its register's
or past `|cArgs|` its `ctx` word (`paramWc`), represents it. The contract's entry words are the machine's registers and
its pins the machine's SP, `ctx` and heap view. `e`: the entry cut (`BootAccept.checkMach_entry`). -/
theorem entry_contract {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi}
    (hfacts : ∀ i (hi : i < X.cert.cut.inv.val.length), (X.cert.cut.inv.val[i]).facts.val = [])
    {e : Nat} (he : e < X.cert.cut.cuts.val.length) (hb0e : (X.cert.cut.cuts.val[e]).2.val = 0)
    (hpc0 : (X.cert.cut.cuts.val[e]).1.val = 0) (hkl : e < X.cert.contracts.val.length)
    (hok : certcheck_mach.path_check.entry_ok X.f (X.cert.contracts.val[e]) X.abi = ok true)
    (ea : EntryAbiCtx X mabi) {σs : State World} {s0 : BeamcProofs.Sim.MachEv.State World} {args : List FullVal}
    (hm : σs.currentModule = X.m) (hpc : σs.frame.point.pc = X.base) (hregs : σs.frame.regs = fun n => args[n]?)
    (hf : s0.func = X.func) (ht : s0.m.pc = 0) (count : args.length = X.entry.length)
    (repr : ∀ (j : Nat) (id : BeamcCore.Opt.ssa.ValId) v, X.entry[j]? = some id → args[j]? = some v →
      ∃ ty, X.f.val_types.val[id.val]? = some ty ∧
        BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog s0) ty
          (if j < X.arch.cArgs.length then s0.m.regs (X.arch.cArgs.getD j 0)
           else BeamcProofs.Sim.MachEv.ctxWord mabi s0 (.xReg (j - X.arch.cArgs.length))) v)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σs)
    (hrg : EntryRegions X s0 (s0.m.regs X.arch.spReg) s0.proc.ctxAddr) :
    CutContract X (fun k => s0.m.regs k) ⟨s0.m.regs X.arch.spReg, s0.proc.ctxAddr,
      BeamcProofs.Sim.MachEv.heapView X.arch X.prog s0⟩ e σs s0 := by
  obtain ⟨b0, hb0, hps⟩ := ea.block0
  have hloc := BeamcProofs.CertCheck.BootEntry.entry_ok_spec hb0 hok
  rw [hps] at hloc
  have hk : ∀ (hc : e < X.cert.contracts.val.length),
      ∀ x ∈ (X.cert.contracts.val[e]).mach_locs.val,
        BeamcProofs.CertCheck.BootEntry.EntryLocR X.entry X.abi.arg_locs.val x :=
    fun _ x hx => BeamcProofs.CertCheck.BootEntry.entryLocR_of_regsCtx (argsInRegsCtx_of ea) hx
      (hloc x hx)
  have hfe : ∀ (hi : e < X.cert.cut.inv.val.length), (X.cert.cut.inv.val[e]).facts.val = [] :=
    fun hi => hfacts e hi
  have hcb : cutBlock X e = 0 := by
    simp [cutBlock, List.getElem?_eq_getElem he, hb0e]
  have hcp : cutPc X e = 0 := by
    simp [cutPc, labelStart, List.getElem?_eq_getElem he, hpc0]
  let cw : Nat → BitVec 64 := fun k => BeamcProofs.Sim.MachEv.ctxWord mabi s0 (.xReg k)
  let w := paramWc X.entry X.arch.cArgs s0.m.regs cw
  -- the parameters' words and values
  have hP : ∀ u, IsParam X.entry u → ∃ t x, X.f.val_types.val[u]? = some t ∧
      (bootEs (fun n => args[n]?) X.entry X.link.literal X.names.names X.rawMark).val u = some x ∧
      BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog s0) t (w u) x := by
    rintro u ⟨j, u', hj, rfl⟩
    have hjl : j < X.entry.length := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨v, hv⟩ : ∃ v, args[j]? = some v :=
      ⟨args[j]'(by rw [count]; exact hjl), List.getElem?_eq_getElem _⟩
    have hes : (bootEs (fun n => args[n]?) X.entry X.link.literal X.names.names X.rawMark).val u'.val
        = some v := by
      rw [BeamcProofs.CertCheck.BootSrc.bootEs_val u', BeamcProofs.CertCheck.BootGlue.slot_at ea.nodup hj]
      exact hv
    rw [show w u'.val = _ from paramWc_at ea.nodup hj]
    obtain ⟨ty, hty, hrep⟩ := repr j u' v hj hv
    exact ⟨ty, v, hty, hes, hrep⟩
  have hty : ∀ (v : BeamcCore.Opt.ssa.ValId) t x, X.f.val_types.val[v.val]? = some t →
      (fun n => args[n]?) (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry v) = some x →
      BeamcProofs.SsaSym.LaneValue t x := by
    intro v t x ht hx
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.slot] at hx
    split at hx
    · rename_i j hj
      obtain ⟨hjl, hjv, -⟩ := List.idxOf?_eq_some_iff.mp hj
      have hjf : X.entry[j]? = some v := by rw [List.getElem?_eq_getElem hjl, hjv]
      obtain ⟨ty, hty, hrep⟩ := repr j v x hjf hx
      obtain rfl : ty = t := Option.some.inj (hty.symm.trans ht)
      exact BeamcProofs.CertCheck.BootShape.laneValue_of_laneRepr hrep
    · have hge : args.length ≤ X.entry.length + v.val := by rw [count]; omega
      simp [List.getElem?_eq_none hge] at hx
  let pin : EntryPin := ⟨s0.m.regs X.arch.spReg, s0.proc.ctxAddr,
    BeamcProofs.Sim.MachEv.heapView X.arch X.prog s0⟩
  -- the register and `ctx`-word locations
  have hw : ∀ (u : U32) (j : Nat) (r : U32), X.entry[j]? = some u →
      X.abi.arg_locs.val[j]? = some (.Reg r) → (BeamcProofs.SsaSym.W.Reads.ofState s0.m).reg r.val = w u.val := by
    intro u j r hj hr
    have hjl : j < X.entry.length := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨l, hl, hreg, hctx⟩ := ea.locs j hjl
    rw [hr] at hl; cases hl
    rw [show w u.val = _ from paramWc_at ea.nodup hj]
    by_cases hlt : j < X.arch.cArgs.length
    · obtain ⟨r', hr', hc⟩ := hreg hlt
      cases hr'
      rw [if_pos hlt]
      have : X.arch.cArgs.getD j 0 = r.val := by simp [List.getD_eq_getElem?_getD, hc]
      rw [this]; rfl
    · obtain ⟨u', hu', -⟩ := hctx (Nat.le_of_not_lt hlt); cases hu'
  have hwc : ∀ (u : U32) (j : Nat) (off : U32), X.entry[j]? = some u →
      X.abi.arg_locs.val[j]? = some (.CtxWord off) →
      (BeamcProofs.SsaSym.W.Reads.ofState s0.m).mem.read64 (pin.ctx + BitVec.ofNat 64 off.val) = w u.val := by
    intro u j off hj ho
    have hjl : j < X.entry.length := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨l, hl, hreg, hctx⟩ := ea.locs j hjl
    rw [ho] at hl; cases hl
    rw [show w u.val = _ from paramWc_at ea.nodup hj]
    by_cases hlt : j < X.arch.cArgs.length
    · obtain ⟨r', hr', -⟩ := hreg hlt; cases hr'
    · obtain ⟨u', hu', hoff, -⟩ := hctx (Nat.le_of_not_lt hlt)
      cases hu'
      rw [if_neg hlt]
      show s0.m.mem.read64 (s0.proc.ctxAddr + BitVec.ofNat 64 off.val) =
        BeamcProofs.Sim.MachEv.ctxWord mabi s0 (.xReg (j - X.arch.cArgs.length))
      unfold BeamcProofs.Sim.MachEv.ctxWord
      rw [hoff]
  have hctxR : ∀ (u : U32) (j : Nat) (off : U32), X.entry[j]? = some u →
      X.abi.arg_locs.val[j]? = some (.CtxWord off) →
      ∃ k : Std.I64, k.bv = BitVec.ofNat 64 off.val ∧ certcheck_mach.ctx_real_offset k = ok true := by
    intro u j off hj ho
    have hjl : j < X.entry.length := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨l, hl, hreg, hctx⟩ := ea.locs j hjl
    rw [ho] at hl; cases hl
    by_cases hlt : j < X.arch.cArgs.length
    · obtain ⟨r', hr', -⟩ := hreg hlt; cases hr'
    · obtain ⟨u', hu', -, hk⟩ := hctx (Nat.le_of_not_lt hlt)
      cases hu'; exact hk
  refine BeamcProofs.CertCheck.BootContract.boot_contract he hcb
    ⟨hm, by rw [hpc]; simp [blockPc], hf, by rw [ht, hcp]⟩ safe (viewLe_refl _) rfl ?_
  refine BeamcProofs.CertCheck.BootContract.boot_run (ps := X.entry) (pin := pin) (w := w)
    hk hfe (by rw [hregs]; exact hP) hw hwc hctxR (fun _ _ => rfl) ?_ hcb (constRegs_entry ea.unique _ _ _)
    (by rw [hregs]; exact hty) ea.litTerms
    (BeamcProofs.CertCheck.StartCoh.start_raw hk ea.rawEntry)
  intro ar0 work work1 ar1 st env rd lits hsr _
  obtain ⟨es, -, hlo, hhi⟩ :=
    BeamcProofs.CertCheck.BootRun.startRun_entry' (ps := X.entry) hk hfe hsr
  exact hrg _ _ st rfl rfl es.room es.tags es.ctx_slots hlo hhi

/-- **The entry cut's contract at the boot state** (rule 12, the per-function core of
`bootAt_cut_ctx`, independent of the walk trace): the entry cut `e` (block 0, tgt position 0) has its
contract between the source's initial state and the boot state `s0`. The whole-program boot
(`CutWholeBoot.bootOb_whole`) reads it at `X_g`. -/
theorem bootContract_ctx {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi}
    {vals : Slice BeamcCore.Opt.witness.ValFact} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (acc : certcheck_mach.path_check.check_mach_listed ar X.f vals X.segs X.cert X.abi =
      ok (opt_verify.VALID, ar'))
    {s0 : BeamcProofs.Sim.MachEv.State World} {f : Nat}
    (hf : f = X.func) (init : BeamcProofs.Sim.MachEv.Init X.arch mabi X.prog f s0)
    {fc : BeamcProofs.Sim.MachRel.FuncCert} (link : FcLink X fc) (ea : EntryAbiCtx X mabi)
    {process : Process World} {args : List FullVal}
    (boot : BeamcProofs.Sim.F0.BootOk X.arch mabi X.prog X.runtime s0 fc process args)
    (bootCtx : BootCtxArgs X.arch mabi X.prog s0 fc args)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args))
    (hrg : EntryRegions X s0 (s0.m.regs X.arch.spReg) s0.proc.ctxAddr) :
    ∃ e, cutBlock X e = 0 ∧ cutPc X e = 0 ∧ (∃ l, X.cert.cut.cuts.val[e]? = some l ∧ l.1.val = 0) ∧ ∃ entryCsr pin,
      (pin.sp = s0.m.regs X.arch.spReg ∧ pin.ctx = s0.proc.ctxAddr ∧
        pin.view = BeamcProofs.Sim.MachEv.heapView X.arch X.prog s0) ∧
        CutContract X entryCsr pin e (State.initial ⟨fc.modAtom, fc.base⟩ process args) s0 := by
  obtain ⟨hfacts, e, he, hpc0, hb0e, hkl, hok⟩ :=
    BeamcProofs.CertCheck.BootAccept.checkMach_entry acc
  obtain ⟨hfn, hent, hmod, hbase⟩ := link
  refine ⟨e, by simp [cutBlock, List.getElem?_eq_getElem he, hb0e],
    by simp [cutPc, labelStart, List.getElem?_eq_getElem he, hpc0],
    ⟨_, List.getElem?_eq_getElem he, hpc0⟩, _, _, ⟨rfl, rfl, rfl⟩,
    entry_contract hfacts he hb0e hpc0 hkl hok ea (args := args) hmod hbase rfl (init.1.trans hf) init.2.1
      (boot.count.trans (by rw [hent])) (fun j id v hj hv => ?_) safe hrg⟩
  have hjf : fc.entry[j]? = some id := by rw [hent]; exact hj
  by_cases hlt : j < X.arch.cArgs.length
  · obtain ⟨r, hr⟩ : ∃ r, X.arch.cArgs[j]? = some r := ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨ty, hty, hrep⟩ := boot.argsRepr j id v hjf hv
    rw [BeamcProofs.Sim.MachEv.argWord_reg hr] at hrep
    refine ⟨ty, by rw [← hfn]; exact hty, ?_⟩
    rw [if_pos hlt, show X.arch.cArgs.getD j 0 = r by simp [List.getD_eq_getElem?_getD, hr]]
    exact hrep
  · obtain ⟨ty, hty, hrep⟩ := bootCtx j id v hjf (Nat.le_of_not_lt hlt) hv
    exact ⟨ty, by rw [← hfn]; exact hty, by rw [if_neg hlt]; exact hrep⟩

/-- **Rule 12 for one checked function, `ctx`-word arguments included** (BOOT-ARGS-CTXWORDS
step 2): `bootAt_cut` for any number of parameters within `cut_abi`'s locations, the arguments past
`|cArgs|` represented by the boot state's `ctx` x-register words (`BootCtxArgs`). -/
theorem bootAt_cut_ctx {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi}
    {paths : List CPath} {M : Nat} {cutRank : Nat → Nat}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    {vals : Slice BeamcCore.Opt.witness.ValFact} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (acc : certcheck_mach.path_check.check_mach_listed ar X.f vals X.segs X.cert X.abi =
      ok (opt_verify.VALID, ar'))
    {s0 : BeamcProofs.Sim.MachEv.State World} {f : Nat}
    (hf : f = X.func) (init : BeamcProofs.Sim.MachEv.Init X.arch mabi X.prog f s0)
    {T : MTrace X mabi} {B : Nat → Prop} {Cut : Nat × Nat → Prop} {E : Nat → Nat} {W : SegCalls}
    {cm : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {k : Nat × Nat} (hT : T.st k.1 = s0)
    {fc : BeamcProofs.Sim.MachRel.FuncCert} (link : FcLink X fc) (ea : EntryAbiCtx X mabi)
    {process : Process World} {args : List FullVal}
    (boot : BeamcProofs.Sim.F0.BootOk X.arch mabi X.prog X.runtime s0 fc process args)
    (bootCtx : BootCtxArgs X.arch mabi X.prog s0 fc args)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args))
    (hrg : EntryRegions X s0 (s0.m.regs X.arch.spReg) s0.proc.ctxAddr)
    -- the run is at a cut point there
    (he0 : Cut k)
    -- the two sides' worlds at the start (CUT-WORLD-AHEAD; from `BootOk` once it carries the pid and the mailbox)
    (ahead : AheadX X (State.initial ⟨fc.modAtom, fc.base⟩ process args) s0) :
    ∃ x, RelI (cutChecked X mabi paths M cutRank T B Cut E W cm ma pw Exit) x
      (State.initial ⟨fc.modAtom, fc.base⟩ process args) k := by
  obtain ⟨e, -, -, -, eC, pin, -, hc⟩ :=
    bootContract_ctx acc hf init link ea boot bootCtx safe hrg
  refine ⟨.atCut e, ?_⟩
  show _ ∧ ∃ entryCsr pin, CutContract X entryCsr pin e _ (T.st k.1) ∧ AheadX X _ (T.st k.1)
  rw [hT]
  exact ⟨he0, eC, pin, hc, ahead⟩

end BeamcProofs.RouteB.Checker.CutBoot

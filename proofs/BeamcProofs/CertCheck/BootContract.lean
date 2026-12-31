import BeamcProofs.CertCheck.VnLane
import BeamcProofs.CertCheck.BootSrc
import BeamcProofs.CertCheck.CutStartOb

/-!
# Boot: the entry cut's run clause (`CutContract`'s last conjunct at the initial state)

Every preamble run at the entry cut (`StartRun`) starts a coherent walk on both sides: the tgt side
from `startRun_entry` + `boot_cohAtE_entry`, the src side from `boot_src`, tied by `boot_valLink`.

The base environment `bootE`: the entry stack pointer and `ctx` words (`spE`, `ctxW`, the machine's
at the entry: every later `SpEntry` / `Ctx` address is relative to them); meanings
`bootValNode (vnOf …)` (a parameter's `Val` node means its
declared lane and the src value), the entry CSRs, the machine memory at epoch 0, the literal table's link addresses
(`X.litAddr`, BOOT-LITERAL: `boot_run` states `Ew.literal n = some a` wherever `X.litAddr n = some a`),
no opaque operations.

Named premises (registered in `RouteB/Checker/RULES.md`, "#1663 named premises", as sub-items of
CUT-P-BOOT):
- `hk` / `hfacts`: the entry contract's locations are `EntryLocR` and its invariant has no facts
  (`startRun_entry`).
- `hP` / `hw`: each parameter's word represents its src value (`BootOk.argsRepr`).
- `hwc`: a parameter at `CtxWord off` (`cut_abi` past the register arguments) has its word at
  `[ctx + off]` (G7's `BootCtxArgs`, BOOT-ARGS-CTXWORDS).
- `hcsr`: the entry CSRs are the machine's registers.
- `hrg`: the entry regions lie in the machine's zones (V2, `MachEv.Init`).
- `hcb`, `hcr`, `hty`, `hlitT`: the entry cut is block 0; `ConstRegs` at `(0, 0)`; the initial
  registers have their declared lanes; the literals are terms.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.BootContract

open BeamcCore.CertCheck
open BeamcProofs.SsaSym
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine
open BeamcProofs.RouteB.Checker.MachInv (wArena FlagState)
open BeamcProofs.CertCheck.BootStart
open BeamcProofs.CertCheck.BootRun
open BeamcProofs.CertCheck.BootCoh
open BeamcProofs.CertCheck.BootSrc
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)

variable {World : Type}

/-- The base environment at the entry, with the run's constants `Y` (`X.syms`: the function's
machine constants, total, and the runtime's comparison; EFF-ENV-FIXED). -/
noncomputable def bootE (A : WArena)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (view : BeamcProofs.Sim.HeapView) (R : Reads) (entryCsr : Nat → BitVec 64)
    (spE ctxW : BitVec 64) (Y : BeamcProofs.CertCheck.Walk.Syms) : WEnv where
  valNode := bootValNode A vn
  view := view
  epoch := 0
  memAt := ⟨fun _ => some R.mem, fun _ => view⟩
  spEntry := spE
  ctx := ctxW
  csr := fun k => some (entryCsr k)
  fresh := fun _ => none
  callRet := fun _ _ => none
  callExc := fun _ => none
  literal := fun n => some (Y.literal n)
  xentry := fun n => some (Y.xentry n)
  xret := Y.xret
  primDesc := fun n => some (Y.primDesc n)
  opaqueOp := Y.opaqueOp
  termCmpWord := Y.termCmpWord

theorem bootE_opqFree {A vn view R entryCsr spE ctxW} {X : CutWalk.CutCtx World} :
    Extend.OpqFree (bootE A vn view R entryCsr spE ctxW X.syms) :=
  fun _ _ _ _ => rfl

/-- The boot environment of a run with arena `ar` (`boot_run`'s witness). -/
noncomputable abbrev runBase (X : CutWalk.CutCtx World) (σs : State World)
    (σt : BeamcProofs.Sim.MachEv.State World) (ps : List U32) (view : BeamcProofs.Sim.HeapView)
    (entryCsr : Nat → BitVec 64) (spE ctxW : BitVec 64) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) :
    WEnv :=
  bootE (wArena ar) (vnOf X.f (bootEs σs.frame.regs X.entry X.link.literal X.names.names X.rawMark)
    (IsParam ps)) view (Reads.ofState σt.m) entryCsr spE ctxW X.syms

noncomputable abbrev runE (X : CutWalk.CutCtx World) (σs : State World)
    (σt : BeamcProofs.Sim.MachEv.State World) (ps : List U32) (view : BeamcProofs.Sim.HeapView)
    (w : Nat → BitVec 64) (entryCsr : Nat → BitVec 64) (spE ctxW : BitVec 64)
    (ar : BeamcCore.Opt.ssa_sym.sym.Arena) : WEnv :=
  Eb (wArena ar) (runBase X σs σt ps view entryCsr spE ctxW ar) (fun _ => 0) (fun _ => (none, none)) w
    ((Reads.ofState σt.m).reg X.abi.heap_reg.val) (fun _ => (none, none))
    (bootLive (wArena ar) (IsParam ps))

noncomputable abbrev runρ (X : CutWalk.CutCtx World) (σs : State World)
    (σt : BeamcProofs.Sim.MachEv.State World) (ps : List U32) (view : BeamcProofs.Sim.HeapView)
    (w : Nat → BitVec 64) (entryCsr : Nat → BitVec 64) (spE ctxW : BitVec 64)
    (ar : BeamcCore.Opt.ssa_sym.sym.Arena) : Nat → BitVec 64 :=
  ρb (wArena ar) (runBase X σs σt ps view entryCsr spE ctxW ar) (fun _ => 0) (fun _ => (none, none)) w
    ((Reads.ofState σt.m).reg X.abi.heap_reg.val) (fun _ => (none, none))

/-- **The entry cut's run clause.** -/
theorem boot_run {X : CutWalk.CutCtx World} {entryCsr : Nat → BitVec 64} {c : Nat}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World} {ps : List U32}
    {pin : CutWalk.EntryPin} {w : Nat → BitVec 64}
    (hk : ∀ (hc : c < X.cert.contracts.val.length),
      ∀ x ∈ (X.cert.contracts.val[c]).mach_locs.val, BootEntry.EntryLocR ps X.abi.arg_locs.val x)
    (hfacts : ∀ (hi : c < X.cert.cut.inv.val.length), (X.cert.cut.inv.val[c]).facts.val = [])
    (hP : ∀ u, IsParam ps u → ∃ t x, X.f.val_types.val[u]? = some t ∧
      (bootEs σs.frame.regs X.entry X.link.literal X.names.names X.rawMark).val u = some x ∧
      BeamcProofs.Sim.LaneRepr pin.view t (w u) x)
    (hw : ∀ (u : U32) (j : Nat) (r : U32), ps[j]? = some u → X.abi.arg_locs.val[j]? = some (.Reg r) →
      (Reads.ofState σt.m).reg r.val = w u.val)
    (hwc : ∀ (u : U32) (j : Nat) (off : U32), ps[j]? = some u →
      X.abi.arg_locs.val[j]? = some (.CtxWord off) →
      (Reads.ofState σt.m).mem.read64 (pin.ctx + BitVec.ofNat 64 off.val) = w u.val)
    (hctxR : ∀ (u : U32) (j : Nat) (off : U32), ps[j]? = some u →
      X.abi.arg_locs.val[j]? = some (.CtxWord off) →
      ∃ k : Std.I64, k.bv = BitVec.ofNat 64 off.val ∧ certcheck_mach.ctx_real_offset k = ok true)
    (hcsr : ∀ k : Nat, k < 256 → entryCsr k = (Reads.ofState σt.m).reg k)
    (hrg : ∀ ar0 work work1 ar st env rd lits,
      StartRun X.f X.cert X.abi X.bifs c ar0 work work1 ar st env rd lits → Walk.Facts ar →
      ∃ Zn, Region.RegionFacts Zn (runE X σs σt ps pin.view w entryCsr pin.sp pin.ctx ar)
        (runρ X σs σt ps pin.view w entryCsr pin.sp pin.ctx ar) st ∧
        BeamcProofs.CertCheck.ZonesIn.ZonesAt X.arch X.mabi X.prog σt Zn)
    (hcb : cutBlock X c = 0)
    (hcr : BeamcProofs.SsaSym.Ext.ConstRegs X.f
      (bootEs σs.frame.regs X.entry X.link.literal X.names.names X.rawMark) X.entry σs.frame.regs (0, 0))
    (hty : ∀ (v : BeamcCore.Opt.ssa.ValId) t x, X.f.val_types.val[v.val]? = some t →
      σs.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry v) = some x →
      LaneValue t x)
    (hlitT : ∀ n x, X.link.literal n = some x → FullVal.TermShape x)
    -- a readable value is no raw stack trace (EXC-RAW: the function's parameters are none)
    (hnr : ∀ ar0 work work1 ar st env rd lits,
      StartRun X.f X.cert X.abi X.bifs c ar0 work work1 ar st env rd lits →
      ∀ v : BeamcCore.Opt.ssa.ValId, rd.val[v.val]? = some true → ¬ BeamcProofs.SsaSym.Ext.RawId X.f v) :
    ∀ ar0 work work1 ar st env rd lits,
      StartRun X.f X.cert X.abi X.bifs c ar0 work work1 ar st env rd lits →
      Walk.Facts ar →
      ∃ (Zn : BeamcProofs.CertCheck.Region.Zones) (Es : Env) (Ew : WEnv) (ρ : Nat → BitVec 64)
        (φ : Nat → FlagState),
        CohAtE Zn (Reads.ofState σt.m) lits (ar, st) Ew ρ φ ∧
        BeamcProofs.CertCheck.ZonesIn.ZonesAt X.arch X.mabi X.prog σt Zn ∧
        (∀ ps : certcheck_mach.path_check.P, ps.env = env → ps.readable = rd →
          BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena ar) Es X.f X.entry ps
            σs.frame.regs (cutBlock X c, 0)) ∧
        EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
        (ValLink ar ar Ew Es ∧ BeamcProofs.CertCheck.VnLane.VnLane Ew.valNode) ∧ Ew.csr = (fun i => some (entryCsr i)) ∧
        Ew.spEntry = pin.sp ∧ Ew.ctx = pin.ctx ∧ Ew.view = pin.view ∧
        (∀ i, Ew.live i → i < ar.nodes.val.length) ∧
        (∀ i, ar.nodes.val.length ≤ i → Ew.valNode i = none) ∧
        X.syms.Of Ew := by
  intro ar0 work work1 ar st env rd lits hsr fa
  obtain ⟨es, tP, -, -⟩ := BootRun.startRun_entry' hk hfacts hsr
  have hterms : ∀ t ∈ st.terms.val, ∃ u, ar.nodes.val[t.val]? = some (.Val u) ∧ IsParam ps u.val :=
    fun t ht => by
      obtain ⟨u, ⟨j, hj⟩, -, hn⟩ := tP t ht
      exact ⟨u, hn fa.2.2.1, j, u, hj, rfl⟩
  have henvr := CutWalk.StartRun.env_eq hsr
  have hnone : ∀ i ∈ env.val, i = ssa_sym.sym.NONE := resize_none henvr
  let Es := bootEs σs.frame.regs X.entry X.link.literal X.names.names X.rawMark
  let R := Reads.ofState σt.m
  let vn := vnOf X.f Es (IsParam ps)
  let E := bootE (wArena ar) vn pin.view R entryCsr pin.sp pin.ctx X.syms
  let ρ0 : Nat → BitVec 64 := fun _ => 0
  let φ0 : Nat → FlagState := fun _ => (none, none)
  let d := R.reg X.abi.heap_reg.val
  obtain ⟨Zn, hz, hzi⟩ := hrg ar0 work work1 ar st env rd lits hsr fa
  have coh := boot_cohAtE_entry (Zn := Zn) (R := R) (E := E) (ρ := ρ0) (φ := φ0) (w := w) (d := d)
    (flv := φ0) (vn := vn) es fa bootE_opqFree rfl (vnOf_hP hP) hw hwc
    (fun k hk => by show some (entryCsr k) = some (R.reg k); rw [hcsr k hk]) rfl rfl rfl hz
    hterms (by
      intro x b off0 hx _ _
      obtain ⟨h8, j, u, off, c, hj, hal, hn, ha, -⟩ := es.mem x hx
      obtain ⟨-, hc⟩ := hn fa.2.2.1
      have hhv := BeamcProofs.CertCheck.BootStart.boot_hv (A := wArena ar) (E := E) (vn := vn)
        (w := w) (d := d) (P := IsParam ps) rfl (vnOf_hP hP)
      have pv := boot_pathVal fa.1 fa.2.1 (E := E) (bootE_opqFree (X := X)) ρ0 φ0 w d φ0
        (bootLive (wArena ar) (IsParam ps)) hhv
      have sv := BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal pv fa.2.2.2.1
      have hxb := ha (ρb (wArena ar) E ρ0 φ0 w d φ0) ar sv (List.prefix_refl _) fa.2.2.1
      have hcw : ρb (wArena ar) E ρ0 φ0 w d φ0 c.val = pin.ctx :=
        pv.ctx c.val (by
          simp only [wArena, List.getElem?_map, hc, Option.map_some]
          rfl)
      obtain ⟨k, hk_bv, hk_real⟩ := hctxR u j off hj hal
      have hct := hz.ctx k hk_real
      rw [hxb, hcw, ← hk_bv, h8]
      exact ⟨hct.1, .inr hct.2⟩)
  have htyp : EnvTyped X.f Es := by
    refine ⟨?_, hlitT⟩
    intro n t x ht hx
    simp only [Es, bootEs] at hx
    split at hx
    · rename_i h
      have hv := Classical.choose_spec h
      exact hty _ t x (by rw [hv]; exact ht) hx
    · cases hx
  refine ⟨Zn, Es, _, _, _, coh, hzi, ?_, htyp, rfl, ⟨rfl, fun _ => rfl, rfl⟩, ⟨boot_valLink (by rfl),
      BeamcProofs.CertCheck.VnLane.vnLane_boot (BeamcProofs.CertCheck.VnLane.vnLane_vnOf htyp)⟩, Eb_csr rfl, rfl, rfl, rfl, ?_, ?_,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro p he hr
    rw [hcb]
    have hn : ∀ i ∈ p.env.val, i = ssa_sym.sym.NONE := by rw [he]; exact hnone
    exact (boot_src (ar := BeamcProofs.SsaSym.Ext.absArena ar) (lit := X.link.literal)
      (names := X.names.names) (mark := X.rawMark) (f := X.f) (entry := X.entry) (regs := σs.frame.regs) (ps := p)
      hn hcr hty hlitT (by rw [hr]; exact hnr _ _ _ _ _ _ _ _ hsr)).1
  · rintro i ⟨v, hv, -⟩
    simpa [wArena] using (List.getElem?_eq_some_iff.mp hv).1
  · intro i hi
    show bootValNode (wArena ar) vn i = none
    unfold bootValNode
    rw [List.getElem?_eq_none (by simpa [wArena] using hi)]

/-- **The entry cut's contract** at the initial states: positions (`hpos`, from `State.initial` and
the link), `SafeFrom` (the src program's), and `boot_run`. -/
theorem boot_contract {X : CutWalk.CutCtx World} {entryCsr : Nat → BitVec 64} {pin : CutWalk.EntryPin} {c : Nat}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hc : c < X.cert.cut.cuts.val.length) (hcb : cutBlock X c = 0)
    (hpos : σs.currentModule = X.m ∧ σs.frame.point.pc = blockPc X.f X.base 0 ∧
      σt.func = X.func ∧ σt.m.pc = cutPc X c)
    (hsafe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σs)
    (hview : pin.view.Le (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt))
    (hpctx : pin.ctx = σt.proc.ctxAddr)
    (hrun : ∀ ar0 work work1 ar st env rd lits,
      StartRun X.f X.cert X.abi X.bifs c ar0 work work1 ar st env rd lits → Walk.Facts ar →
      ∃ (Zn : BeamcProofs.CertCheck.Region.Zones) (Es : Env) (Ew : WEnv) (ρ : Nat → BitVec 64)
        (φ : Nat → FlagState),
        CohAtE Zn (Reads.ofState σt.m) lits (ar, st) Ew ρ φ ∧
        BeamcProofs.CertCheck.ZonesIn.ZonesAt X.arch X.mabi X.prog σt Zn ∧
        (∀ ps : certcheck_mach.path_check.P, ps.env = env → ps.readable = rd →
          BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena ar) Es X.f X.entry ps
            σs.frame.regs (cutBlock X c, 0)) ∧
        EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
        (ValLink ar ar Ew Es ∧ BeamcProofs.CertCheck.VnLane.VnLane Ew.valNode) ∧ Ew.csr = (fun i => some (entryCsr i)) ∧
        Ew.spEntry = pin.sp ∧ Ew.ctx = pin.ctx ∧ Ew.view = pin.view ∧
        (∀ i, Ew.live i → i < ar.nodes.val.length) ∧
        (∀ i, ar.nodes.val.length ≤ i → Ew.valNode i = none) ∧
        X.syms.Of Ew) :
    CutContract X entryCsr pin c σs σt := by
  obtain ⟨hm, hp, hf, ht⟩ := hpos
  refine ⟨hc, hm, by rw [hcb]; exact hp, hf, ht, by rw [hcb]; exact Relation.ReflTransGen.refl, hsafe, hview, hpctx,
    fun ar0 work work1 ar st env rd lits hsr fa => ?_⟩
  obtain ⟨Zn, Es, Ew, ρ, φ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    hrun ar0 work work1 ar st env rd lits hsr fa
  exact ⟨Zn, Es, Ew, ρ, φ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

end BeamcProofs.CertCheck.BootContract

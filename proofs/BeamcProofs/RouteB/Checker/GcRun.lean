import BeamcProofs.CertCheck.CsrHomesOk
import BeamcProofs.CertCheck.CsrHomesWalk
import BeamcProofs.CertCheck.MovedCrossOf
import BeamcProofs.RouteB.Checker.GcTgtRun
import BeamcProofs.RouteB.Checker.HeapMovesRun
import BeamcProofs.RouteB.Checker.KeptStep

/-!
# GC-TGT on the run: an inline collection point's step (LV; x86-64)

At a `Gc` step of an accepted path whose call is `CallRt Yield | GcAlloc` or `GrowStack` the machine takes that call's
row (`row_run`), so `GcTgtRun`'s site is the run's:

* `gcAt_run`: the walk at its event and the machine after the step (`GcTgtRun.GcAt`), from the run's facts;
* `gcTgt_inline`: `StayTgt.gc`, the entry words after the step those at the callee-saved registers' homes;
* `pc_inline`, `ctxAddr_inline`: `StayTgt.pc` and `.ctxAddr`;
* `homeCsr_row`, `entry_nc`: a row that does not collect keeps the homes, wherever they are, and that half with them;
* `entry_inline`: the pending callers' half of the entry words (`EntryCsr`) goes with them.

`EpochOpens`: where a step opens an epoch the prophecy `ma` is the memory after it; a run with its own prophecies has it
(`epochOpens_self`, MEMAT-PROPHECY).
-/

namespace BeamcProofs.RouteB.Checker.GcRun

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.ApplyGc (HomeNone)
open BeamcProofs.CertCheck.CallMove (restart)
open BeamcProofs.CertCheck.CsrHomesAt (HomesTab)
open BeamcProofs.CertCheck.CsrSiteMach (HomesAt RegHome homeCsr_reg)
open BeamcProofs.CertCheck.CutChecked (RunAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (CohAtP Facts facts_back')
open BeamcProofs.RouteB.Checker.AheadStay (StayOp)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.Callee (AtCall homeCsr saveLayout_x86)
open BeamcProofs.RouteB.Checker.CalleeRun (Kept SiteOk entry_back)
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EntryCsrOf (entryCsr_congr)
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.GcTgtRun
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.RunFrames
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.RunProph
open BeamcProofs.RouteB.Checker.StoreRun (RunHere tblFacts_of)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch)

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-! ## The epoch a step opens -/

/-- **The prophecy `ma` is right at an epoch a step of a traversal opens**: the memory after the step, and the view
after it where the step's epoch joins the record's collections, else the view of the epoch before. -/
def EpochOpens (R : WRun P mabi) : Prop :=
  ∀ {g k0 i : Nat} {k' : Nat × Nat}, R.ATrav k0 (i + 1) k' → ∀ {pi ci : Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}, Accepted (P.X g) pi ci ar0 w0 → ∀ {y y' : WState}
    {ps ps' : certcheck_mach.path_check.P} {l l' : certcheck_word.Lits}, TgtAt (P.X g) pi ci ar0 w0 i y ps l →
    TgtAt (P.X g) pi ci ar0 w0 (i + 1) y' ps' l' → y.2.2.2.2 = true → y'.2.2.2.2 = true →
    y.2.1.epoch.val < y'.2.1.epoch.val → P.ma g k0 pi ar0 w0 y'.2.1.epoch.val = some (R.T.st k'.1).m.mem ∧
    (ps'.gc_epochs.val ≠ ps.gc_epochs.val → (P.ma g k0 pi ar0 w0).view y'.2.1.epoch.val =
      MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1)) ∧
    (ps'.gc_epochs.val = ps.gc_epochs.val → (P.ma g k0 pi ar0 w0).view y'.2.1.epoch.val =
      (P.ma g k0 pi ar0 w0).view y.2.1.epoch.val)

/-- **A run with its own prophecies has it** (`RunProph.epochOpens_run`). -/
theorem epochOpens_self (R0 : Reads) {s0 : MachEv.State World} (τ : Traj (edgeW P mabi) s0) :
    EpochOpens (selfRun τ) := by
  intro g k0 i k' h pi ci ar0 w0 hA y y' ps ps' l l' ht ht1 r r' lt
  exact epochOpens_run (R := baseRun τ) (g := g) R0 (oneCut_of rfl) (atrav_withProph (R := baseRun τ) h) hA ht ht1
    r r' lt

/-! ## The callee-saved registers' homes -/

/-- **Where a collection was accepted the homes hold the entry words**, `hm` the machine's homes there. -/
theorem homes_at {X : CutCtx World} {eC : Nat → BitVec 64} {pin : EntryPin} {ma : BeamcProofs.SsaSym.W.Openings}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {npin np : Nat → Option (BitVec 64)} {hv : HeapView}
    {cm : Nat → Nat → Option Memory} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {lits : certcheck_word.Lits} {y : WState} {psT : certcheck_mach.path_check.P} {t : MachEv.State World}
    {en : Bool} (coh : CohAtP (CutEnvV X eC pin ma Zn npin y psT) Zn (Reads.ofState t.m) hv cm ma vn np lits
      (y.1, y.2.1))
    (ok : certcheck_mach.csr_homes_ok y.1 y.2.1 en = ok true)
    (hm : HomesAt Arch.x86 X.prog t en Zn y.1 y.2.1 (CutEnvV X eC pin ma Zn npin y psT)) :
    ∀ r ∈ Arch.x86.csrs, homeCsr Arch.x86 X.prog t r = eC r := by
  obtain ⟨-, -, -, -, E, ρ, φ, hc, -, -, -, -, -, -, -, -, -, -, hp⟩ := coh
  intro r hr
  obtain ⟨q, rfl⟩ : ∃ q : U32, q.val = r := by
    simp only [Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨3#u32, rfl⟩
    · exact ⟨5#u32, rfl⟩
    · exact ⟨12#u32, rfl⟩
  have h := BeamcProofs.CertCheck.CsrHomesOk.homeCsr_held ok hm hc hp q hr
  have e : E.csr q.val = some (eC q.val) := congrFun hp.1.1.1 q.val
  exact (Option.some.inj (e.symm.trans h)).symm

/-- Before the frame is entered every home is the register. -/
theorem regHome_grow {X : CutCtx World} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {t : MachEv.State World}
    {PE : BeamcProofs.SsaSym.W.WEnv → Prop} (hm : HomesAt Arch.x86 X.prog t false Zn ar st PE) :
    ∀ r ∈ Arch.x86.csrs, RegHome Arch.x86 X.prog t r := by
  intro r hr
  obtain ⟨q, rfl⟩ : ∃ q : U32, q.val = r := by
    simp only [Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨3#u32, rfl⟩
    · exact ⟨5#u32, rfl⟩
    · exact ⟨12#u32, rfl⟩
  refine (hm.reg q hr).mp ?_
  unfold HomeNone certcheck_mach.csr_home_slot
  exact if_neg Bool.false_ne_true

/-- **A row that resumes at the next op and does not collect keeps a home that is the register.** -/
theorem homeCsr_nc {prog : MachEv.Prog} {runtime : Runtime World} {signals} {row : MachEv.AbiRow}
    {t t' : MachEv.State World} {tr : Trace} (sat : MachEv.RowSat Arch.x86 mabi prog runtime signals row t tr t')
    (hc : row.collects = false) (next : row.resumes = .next) {r : Nat} (hr : r ∈ Arch.x86.csrs)
    (h : RegHome Arch.x86 prog t r) : homeCsr Arch.x86 prog t' r = homeCsr Arch.x86 prog t r := by
  unfold MachEv.RowSat at sat
  obtain ⟨hres, -, -, -, -, -, -, -, -, -, -, -, -, hh, -⟩ := sat
  rw [next] at hres
  obtain ⟨-, hf, -, he, hsp⟩ := hres
  rw [hc, if_neg Bool.false_ne_true] at hh
  have h' : RegHome Arch.x86 prog t' r := by
    unfold RegHome at h ⊢
    rw [he, hf, hsp]
    exact h
  rw [homeCsr_reg h, homeCsr_reg h', hh.1 r hr]

/-- **Such a row keeps every home**, the save slots too: it writes no word of the live stack, where the slots of a frame
that is up lie. `c`: not the stack growth, which runs before the frame is entered (`homeCsr_nc`). -/
theorem homeCsr_row {tbl : MachEv.AbiTable World} {prog : MachEv.Prog} {dep : Nat → Nat → Bool}
    {runtime : Runtime World} (st : RunStatic prog tbl dep) (tf : TblFacts tbl) (fc : Callee.FrameCert Arch.x86 prog)
    {t t' : MachEv.State World} {tr : Trace} (I : FrInv abiReal prog tbl dep t) (x : MachEv.XExtraSep abiReal prog t)
    {c : MachEv.Callee} (hc : tbl.calleeAt prog t.func t.m.pc = some c) (hg : c ≠ .grow)
    (next : (tbl.row c).resumes = .next) (hcol : (tbl.row c).collects = false)
    (sat : MachEv.RowSat Arch.x86 abiReal prog runtime tbl.signals (tbl.row c) t tr t') {r : Nat}
    (hr : r ∈ Arch.x86.csrs) : homeCsr Arch.x86 prog t' r = homeCsr Arch.x86 prog t r := by
  have cb := rowSat_callBack sat next x
  obtain ⟨-, up⟩ := body_of_callee st hc hg
  by_cases h : RegHome Arch.x86 prog t r
  · exact homeCsr_nc sat hcol next hr h
  obtain ⟨en, hs⟩ := Classical.not_imp.mp h
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hs
  have hb' : MachEv.saveSlot Arch.x86 prog t'.func (t'.m.regs Arch.x86.spReg) r = some b := by
    rw [cb.func, cb.sp]
    exact hb
  rw [BeamcProofs.CertCheck.CsrSiteMach.homeCsr_slot en hb,
    BeamcProofs.CertCheck.CsrSiteMach.homeCsr_slot (cb.entered en) hb']
  obtain ⟨o, e, hlo, ho, h8⟩ := Callee.saveSlot_in saveLayout_x86 fc hb
  have up' : dep t.func t.m.pc = true := up.resolve_right (by omega)
  have ea := entrySlot_up (prog := prog) up'
  have top := I.chain.top
  have ht := t.stackTop.isLt
  have al := (RunSites.chainUp_of_run st I up').1
  have eb : b.toNat = (t.m.regs Arch.x86.spReg).toNat + o := by
    rw [e]
    exact Callee.toNat_add_ofNat (by omega)
  rcases cb.stack b.toNat ⟨by omega, by omega⟩ (by omega) with hw | w | ⟨hc', -⟩
  · exact (not_written_save tf sat eb hlo hw).elim
  · rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at w
  · rw [hcol] at hc'; cases hc'

/-! ## The entry words of a pending caller across a collecting row -/

/-- **A collecting row keeps the caller's half of the entry words** (`CalleeKept.entry_back`), the homes before it at
the entry words. -/
theorem entry_row {tbl : MachEv.AbiTable World} {prog : MachEv.Prog} {dep : Nat → Nat → Bool}
    {runtime : Runtime World}
    (st : RunStatic prog tbl dep) (ps : RunProbe.ProbeStatic prog tbl) (tf : TblFacts tbl)
    (fc : Callee.FrameCert Arch.x86 prog) {t t' : MachEv.State World} {tr : Trace} (I : FrInv abiReal prog tbl dep t)
    (Pr : RunProbe.ProbeInv prog tbl dep t) (sep : MachEv.Separated Arch.x86 abiReal t)
    (x : MachEv.XExtraSep abiReal prog t) {c : MachEv.Callee} (hc : tbl.calleeAt prog t.func t.m.pc = some c)
    (next : (tbl.row c).resumes = .next) (hcol : (tbl.row c).collects = true)
    (sat : MachEv.RowSat Arch.x86 abiReal prog runtime tbl.signals (tbl.row c) t tr t') {q : MachEv.State World}
    (site : SiteOk Arch.x86 abiReal prog q) (k : Kept Arch.x86 abiReal prog q t) {eC : Nat → BitVec 64}
    (ent : EntryHalf Arch.x86 abiReal prog eC q t) (homes : ∀ r ∈ Arch.x86.csrs, homeCsr Arch.x86 prog t r = eC r) :
    EntryHalf Arch.x86 abiReal prog (homeCsr Arch.x86 prog t') q t' := by
  have cb := rowSat_callBack sat next x
  have es := (RunSites.entrySlot_of_run I k.frames).2
  have hg : c ≠ .grow := by rintro rfl; rw [tf.grow] at hcol; cases hcol
  obtain ⟨body, up⟩ := body_of_callee st hc hg
  have w := Pr.window ps
  have e8 : Arch.x86.raPush = 8 := rfl
  exact entry_back hcol (fun r b hs => by
    obtain ⟨o, e, hlo, hhi, -⟩ := Callee.saveSlot_in saveLayout_x86 fc hs
    have ht := t.stackTop.isLt
    have htop := I.chain.top
    have hlt : (t.m.regs Arch.x86.spReg).toNat + o < 2 ^ 64 := by
      rcases up with hd | h0
      · unfold RunFrames.entrySlot at htop; rw [hd] at htop; simp at htop; omega
      · rw [h0] at hhi; omega
    have eb : b.toNat = (t.m.regs Arch.x86.spReg).toNat + o := by
      rw [e]
      exact Callee.toNat_add_ofNat hlt
    exact not_written_save tf sat eb hlo) saveLayout_x86 fc site.chain site.up k
    ⟨up.elim (fun h => .inl (I.entered h)) (fun h => .inr (fc.noSave0 _ h)), by omega, k.lims.1⟩ sep (by omega) cb ent
    homes

/-! ## On the run -/

section Run
variable {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P mabi}

/-- **The rows of the inline collection points** are no buffer writers. -/
theorem noBuf (S : ProgStat P mabi row sigs) (cal : MachEv.Callee) (m : MState) (h1 : cal ≠ .rt .ApplyFun)
    (h2 : cal ≠ .thunk .applyMfaPacked) (h3 : cal ≠ .rt .ApplyMfa) : ¬ (P.tbl.row cal).TouchesBuf mabi m := by
  obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
  rw [htbl]
  have h := fun j => MachEv.abiTable_noBuffer_except (W := World) P.arch thunkOf unpack exportOf cal m j h1 h2 h3
  exact MachEv.AbiRow.not_touchesBuf (fun j => (h j).1) (by rw [(h 0).2]; exact Nat.zero_le _)

/-- **The machine takes the call's row**, from the call's op to the macro step's end; `t` is the state at the op. -/
theorem row_run (S : ProgStat P mabi row sigs) (r : RunStat R) {g : Nat} (hg : g < P.nfun) {k k' : Nat × Nat}
    {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1)
    (run : BranchRun P R.T.st k.1) {pin : EntryPin} {ci : Usize} {y : WState}
    (ht : TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y) {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hc : (P.W g).C ci y.2.2.1.step.val = some cl) {cal : MachEv.Callee}
    (hcal : P.tbl.calleeAt P.prog g cl.pos.val = some cal) (nres : ¬ CutWhole.ResolverCallee cal) :
    ∃ i tr, k.1 ≤ i ∧ k' = (i + 1, 0) ∧ InLen R.T.len (i + 1) ∧ R.T.st i = movePc (R.T.st k.1) cl.pos.val ∧
      P.tbl.calleeAt P.prog (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc = some cal ∧
      MachEv.RowSat P.arch mabi P.prog P.runtime P.tbl.signals (P.tbl.row cal) (movePc (R.T.st k.1) cl.pos.val) tr
        (R.T.st k'.1) ∧ ev = tr := by
  obtain ⟨i, hki, hk, hev, hin, hsi, -⟩ := RowStep.call_step r.B r.frames r.pc S.thunk (S.fn g hg).table S.shared
    (cutLabels_of (S.facts g hg) (S.fn g hg).entry) hg hop he run ht hc hcal nres
  have hf : (R.T.st k.1).func = g := ht.1.trans (S.shared g hg).2.2.2.2.2
  have hcal' : P.tbl.calleeAt P.prog (movePc (R.T.st k.1) cl.pos.val).func
      (movePc (R.T.st k.1) cl.pos.val).m.pc = some cal := by
    show P.tbl.calleeAt P.prog (R.T.st k.1).func cl.pos.val = some cal
    rw [hf]
    exact hcal
  have h := (BeamcProofs.Sim.F0.step_call' (by rw [hsi]; exact hcal') (R.T.step i hin)).2
  rw [hsi] at h
  subst hk
  exact ⟨i, _, hki, rfl, hin, hsi, hcal', h, hev⟩

/-- What the machine calls at a call of the producer. -/
theorem callee_at (S : ProgStat P mabi row sigs) {g : Nat} (hg : g < P.nfun)
    (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) :
    (∀ sym q, cl.op = .CallRt sym q → P.tbl.calleeAt P.prog g cl.pos.val = some (.rt sym)) ∧
      ∀ n, cl.op = .GrowStack n → P.tbl.calleeAt P.prog g cl.pos.val = some .grow := by
  have hopc : P.prog.opAt g cl.pos.val = some cl.op :=
    (show P.prog.opAt g cl.pos.val = (P.W g).mf.ops.val[cl.pos.val]? by
      simp [MachEv.Prog.opAt, (S.fn g hg).table.code]).trans cl.atOp
  exact ⟨fun sym q h => by simp [MachEv.AbiTable.calleeAt, hopc, h],
    fun n h => by simp [MachEv.AbiTable.calleeAt, hopc, h]⟩

variable (S : ProgStat P mabi row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun)
  (G : MoveStat P g) (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {k0 i c : Nat} {k k' : Nat × Nat}
  {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') {eC : Nat → BitVec 64} {pin : EntryPin}
  {π' : Nat → Nat} {σs : State World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {tr : List (Nat × Nat)} (hr : RunAt (P.X g) c π' i pi ci ar0 w0 tr)
  (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length) {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (hT : TgtAt (P.X g) pi ci ar0 w0 i y psT lits)
  (hb : InvBody (P.X g) eC pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs (R.T.st k.1) pi ci ar0 w0 y psT)
  {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
  {j : U32} (hi : Iter (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y
    (ar, st, cur, .Gc j, false))
  (hte : certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur (.Gc j) =
    ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2)
  {a : SymStep} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
  (sT : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y (restart ar2 st2 cur2) a cl) {sp rm : U32}
  {ro ke : alloc.vec.Vec opt_verify.seg.Loc} (hk : a.kind = .Gc sp ro ke rm)

include hr hT hi hte in
/-- `EpochOpens` at a `Gc` event. -/
theorem epoch_run (R0 : Reads) (epo : EpochOpens R) (ha : R.ATrav k0 (i + 1) k') :
    P.ma g k0 pi ar0 w0 st2.epoch.val = some (R.T.st k'.1).m.mem ∧
    (ps'.gc_epochs.val ≠ psT.gc_epochs.val → (P.ma g k0 pi ar0 w0).view st2.epoch.val =
      MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1)) ∧
    (ps'.gc_epochs.val = psT.gc_epochs.val → (P.ma g k0 pi ar0 w0).view st2.epoch.val =
      (P.ma g k0 pi ar0 w0).view y.2.1.epoch.val) := by
  have hT1 : ∃ lits', TgtAt (P.X g) pi ci ar0 w0 (i + 1) (restart ar2 st2 cur2) ps' lits' := by
    obtain ⟨y', ps'', lits', hT', hy', -, -⟩ :=
      BeamcProofs.RouteB.Checker.WalkPos.tgtAt_facts hr.2.1 hr.2.2.1 (i + 1) (by have := hr.2.2.2.1; omega)
    have hpx : pi.val < (P.X g).cert.paths.val.length := by obtain ⟨_, hpx, _⟩ := hT; exact hpx
    have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    obtain ⟨x0, ps0, q0, qy, qy', h0, w, w'⟩ :=
      BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hpx hs hT hT'
    cases w' with
    | iter hz hi' =>
      obtain ⟨rfl, rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ _ _ w hz hy (BeamcProofs.RouteB.Checker.Walk.iter_running hi')
      have := BeamcProofs.CertCheck.RetWord.iter_det hi hi'
      rw [this] at hy'; cases hy'
    | event hz hte_ hsmf_ =>
      cases hz with
      | iter hz' hi' =>
        obtain ⟨rfl, rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ _ _ w hz' hy (BeamcProofs.RouteB.Checker.Walk.iter_running hi')
        have ed := BeamcProofs.CertCheck.RetWord.iter_det hi hi'
        simp only [Prod.mk.injEq] at ed
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := ed
        rw [hte] at hte_
        simp only [Result.ok.injEq, Prod.mk.injEq] at hte_
        obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hte_
        obtain ⟨rfl, -⟩ := hsmf_.nonbranch (by simp)
        exact ⟨lits', hT'⟩
  obtain ⟨lits', hT1⟩ := hT1
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have e := tgt_gc_epoch R0 hy hi hte
  exact epo ha hr.2.1 hT hT1 hy rfl (by show y.2.1.epoch.val < st2.epoch.val; omega)

include hr hT hi hte sT hk in
/-- **The collection's epoch opens with the machine's memory and heap view after the step.** -/
theorem memOpen_run (R0 : Reads) (epo : EpochOpens R) (ha : R.ATrav k0 (i + 1) k') :
    (P.ma g k0 pi ar0 w0).Opens st2.epoch.val (R.T.st k'.1).m.mem
      (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1)) := by
  obtain ⟨h1, h2, -⟩ := epoch_run hr hpc hs hT hi hte R0 epo ha
  have e := (BeamcProofs.CertCheck.WalkRecord.tgt_event_gcs hte).2.1 _ rfl
    (notBif (by rw [(applyGc_at hi sT.at_ hk).2]; exact sT.at_) hk)
  exact ⟨h1, h2 (by rw [e]; simp)⟩

include hr hT hi hte in
/-- **The comparison's epoch opens with the machine's memory after the step and the view before it.** -/
theorem memKept_run (R0 : Reads) (epo : EpochOpens R) (ha : R.ATrav k0 (i + 1) k')
    (hbif : certcheck_mach.path_check.bifcmp_step (P.X g).segs.val[ci.val] j = ok true) :
    (P.ma g k0 pi ar0 w0).Carries y.2.1.epoch.val st2.epoch.val (R.T.st k'.1).m.mem := by
  obtain ⟨h1, -, h2⟩ := epoch_run hr hpc hs hT hi hte R0 epo ha
  exact ⟨h1, h2 (by rw [(BeamcProofs.CertCheck.WalkRecord.tgt_event_gcs hte).2.2.2 _ rfl hbif])⟩

include S r x86 hg G frame hop hr hpc hs hT hb hi hte fa2 sT hk in
/-- **`GcTgtRun.GcAt` at a collection step of the run.** -/
theorem gcAt_run (R0 : Reads) (epo : EpochOpens R) (ha : R.ATrav k0 (i + 1) k') :
    GcAt (P.X g) (P.W g) ci pin (P.ma g k0 pi ar0 w0) (R.T.st k.1) (R.T.st k'.1) (P.X g).segs.val[ci.val]
      (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y psT ps' ar ar2 st st2 cur cur2 j a cl sp rm
      ro ke := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, -, -, eF⟩ := S.shared g hg
  obtain ⟨_, _, _, coh, -, -, -, ⟨-, alive⟩, -, tpc⟩ := hb
  obtain ⟨below, -, -, -, E, ρ, φ, -, -, cov, -⟩ := coh
  have M := r.mem k'.1 (WTrace.hop_in hop).2
  have fc := S.call.fc
  rw [x86] at fc
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  exact
    { x86 := eA.trans x86
      pos := tpc
      inv := F.table.inv ci hs
      noErr := F.table.noErr ci hs
      fwd := F.fwd ci hs
      step := sT
      kind := hk
      chk := G.chk ci hs
      room := F.room
      pre := F.grow i pi ci ar0 w0 y psT lits hr.2.1 hT
      iter := hi
      event := hte
      facts := facts_back' (a := (ar, st)) (b := (ar2, st2)) (tgt_event_grow (barGrows CutStepGlue.gcGrows) hte) fa2
      alive := alive
      below := below
      cov := ⟨_, cov⟩
      tab := BeamcProofs.CertCheck.CsrHomesWalk.homesTab_tgtAt R0 CutStepGlue.gcGrows hT (.inl hy)
      slots := by rw [eP, eF, ← x86]; exact F.slots
      fit := by
        rw [eP, eF]
        rcases fc.fits g with h | ⟨h, -⟩
        · rw [fc.noSave0 g h]
          simp
        · exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_add_right _ _)) h
      frame := by rw [eP, eF]; exact frame
      noSave := fun h => by
        rw [eP, eF]
        exact fc.noSave0 g (by rw [frame, h]; rfl)
      ri := by rw [← x86]; exact F.ri
      sep0 := by rw [eA, F.mabi]; exact (r.mem k.1 (WTrace.hop_in hop).1).sep
      sep := by rw [eA, F.mabi]; exact M.sep
      osep := by rw [eP, F.mabi]; exact M.osep
      omem := by rw [eP]; exact M.omem
      memOpen := memOpen_run hr hpc hs hT hi hte sT hk R0 epo ha
      hMv := (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo R0 hT hy).1
      pendBelow := by
        obtain ⟨rv0, -⟩ := BeamcProofs.CertCheck.PendBarrier.res_at CutStepGlue.gcGrows R0 hT hy
          (EmptyWire.facts_at hr.2.1 hr.2.2.1 (Nat.lt_of_succ_lt hr.2.2.2.1) hT hy).1.2.2.1
        rintro x ⟨e, he, -, v, hv, rfl⟩
        rcases rv0 e he v hv with ⟨u, hu⟩ | ⟨u, hu⟩ <;> exact (List.getElem?_eq_some_iff.mp hu).1 }

include S r x86 hg hop hb sT hk hs in
/-- **The row the machine takes at an inline collection point**, and the point: a `CallRt Yield | GcAlloc`, its row
collecting, or a `GrowStack`. -/
theorem inline_row (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1) (st' : StayOp cl.op) :
    ∃ cal i tr, k.1 ≤ i ∧ k' = (i + 1, 0) ∧ InLen R.T.len (i + 1) ∧ R.T.st i = movePc (R.T.st k.1) cl.pos.val ∧
      P.tbl.calleeAt P.prog g cl.pos.val = some cal ∧ ¬ CutWhole.ResolverCallee cal ∧
      P.tbl.calleeAt P.prog (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc = some cal ∧
      (P.tbl.row cal).resumes = .next ∧ (∀ m, (P.tbl.row cal).writtenSlots m = []) ∧
      (∀ m, ¬ (P.tbl.row cal).TouchesBuf mabi m) ∧
      MachEv.RowSat P.arch mabi P.prog P.runtime P.tbl.signals (P.tbl.row cal) (movePc (R.T.st k.1) cl.pos.val) tr
        (R.T.st k'.1) ∧
      ((∃ sym q, cl.op = .CallRt sym q ∧ BeamcProofs.CertCheck.SegprodGcInline.GcSym sym ∧
          (P.tbl.row cal).collects = true) ∨
        ∃ n, cl.op = .GrowStack n ∧ (P.tbl.row cal).collects = false ∧
          (P.tbl.row cal).regsKept = Arch.x86.growKeeps ∧
          ∀ i, i < 16 → (P.tbl.row cal).ctxWrites (.xReg i) = false) := by
  obtain ⟨_, _, _, -, -, -, -, -, -, tpc⟩ := id hb
  obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
  have F := S.fn g hg
  obtain ⟨c1, c2⟩ := callee_at S hg cl
  obtain ⟨cal, hcal, hq, op⟩ : ∃ cal, P.tbl.calleeAt P.prog g cl.pos.val = some cal ∧
      (cal = .rt .Yield ∨ cal = .rt .GcAlloc ∨ cal = .grow) ∧
      ((∃ sym q, cl.op = .CallRt sym q ∧ BeamcProofs.CertCheck.SegprodGcInline.GcSym sym ∧
          (P.tbl.row cal).collects = true) ∨
        ∃ n, cl.op = .GrowStack n ∧ (P.tbl.row cal).collects = false ∧
          (P.tbl.row cal).regsKept = Arch.x86.growKeeps ∧
          ∀ i, i < 16 → (P.tbl.row cal).ctxWrites (.xReg i) = false) := by
    rcases st' with ⟨q, h⟩ | ⟨q, h⟩ | ⟨n, h⟩ | ⟨q, h⟩
    · exact ⟨_, c1 _ _ h, .inl rfl, .inl ⟨_, _, h, trivial, by rw [htbl]; rfl⟩⟩
    · exact ⟨_, c1 _ _ h, .inr (.inl rfl), .inl ⟨_, _, h, trivial, by rw [htbl]; rfl⟩⟩
    · exact ⟨_, c2 _ h, .inr (.inr rfl), .inr ⟨_, h, by rw [htbl]; rfl, by rw [htbl, x86]; rfl,
        fun _ _ => by rw [htbl]; rfl⟩⟩
    · -- a term comparison's step is a barrier
      exfalso
      obtain ⟨⟨ws, hr1⟩, -⟩ := handed sT (F.table.inv ci hs) (F.table.noErr ci hs) hk (.inl ⟨_, _, h, nofun⟩)
      have e := cl.eq
      rw [h, hr1] at e
      obtain ⟨-, -, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        -, -, -, -, -, -, -, -, _, -, -, -, -, _, -, -, -, ho⟩ := BeamcProofs.RouteB.E2.one_op_bifCmp e
      cases ho
  have nres : ¬ CutWhole.ResolverCallee cal := by
    rcases hq with rfl | rfl | rfl <;> (rintro (h | h | h) <;> cases h)
  obtain ⟨i, tr, h1, h2, h3, h4, h5, h6, -⟩ := row_run S r hg hop he run tpc sT.call hcal nres
  exact ⟨cal, i, tr, h1, h2, h3, h4, hcal, nres, h5, by rw [htbl]; rcases hq with rfl | rfl | rfl <;> rfl,
    fun m => by rw [htbl]; rcases hq with rfl | rfl | rfl <;> rfl,
    fun m => noBuf S cal m (by rcases hq with rfl | rfl | rfl <;> nofun) (fun h => nres (.inl h))
      (fun h => nres (.inr (.inl h))), h6, op⟩

include S r x86 hg G hop hr hpc hs hT hb hi hte fa2 sT hk in
/-- **`StayTgt.gc` and `.mv` from the collection's site**, the entry words after the step those at the homes. -/
theorem gcTgt_of (R0 : Reads)
    (memOpen : (P.ma g k0 pi ar0 w0).Opens st2.epoch.val (R.T.st k'.1).m.mem
      (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1)))
    (s8 : BeamcProofs.CertCheck.WalkGcStep.Slots8 (alloc.vec.Vec.deref ro))
    (site : SiteAt (P.X g) (P.W g) ci eC pin (P.ma g k0 pi ar0 w0) (R.T.st k.1) (R.T.st k'.1) y psT ps' ar ar2 st st2
      cur2 sp rm ro ke (ValOf (P.X g) c σs (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1)) pi ci ar0 w0
        (P.pw g k0 pi ar0 w0) y psT)) :
    GcTgt (ValOf (P.X g) c σs (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1)) pi ci ar0 w0
        (P.pw g k0 pi ar0 w0) y psT)
      (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin (P.W g) ci (P.cm g k0 pi ar0 w0) (P.ma g k0 pi ar0 w0)
      (R.T.st k.1) (R.T.st k'.1) y (restart ar2 st2 cur2) psT ps' ∧
    MovedCross (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
      (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0 y (restart ar2 st2 cur2) psT ps' := by
  obtain ⟨eA, eP, -⟩ := S.shared g hg
  have e2 := (gc_event_same R0 hte).2.1
  have pre := (S.fn g hg).grow i pi ci ar0 w0 y psT lits hr.2.1 hT
  have site' : ∀ Zn vn npin,
      ValOf (P.X g) c σs (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1)) pi ci ar0 w0
        (P.pw g k0 pi ar0 w0) y psT vn npin →
      BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV (P.X g) eC pin (P.ma g k0 pi ar0 w0) Zn npin y psT) Zn
        (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k.1) y).m)
        (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1))
        (P.cm g k0 pi ar0 w0) (P.ma g k0 pi ar0 w0) vn npin psT.lits (y.1, y.2.1) →
      BeamcProofs.CertCheck.ZonesIn.ZonesIn (P.X g).mabi (R.T.st k.1) Zn → ∃ Zn' mv,
      BeamcProofs.CertCheck.ZonesIn.ZonesIn (P.X g).mabi (R.T.st k'.1) Zn' ∧
      (∀ x w, mv x = some w → (∃ e ∈ st2.mem.val, e.2.2.val = x) ∧
        ∀ E ρ φ, BeamcProofs.CertCheck.Coh.Coh Zn'
          (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m)
          ar2 st2 E ρ φ → E.spEntry = pin.sp → ρ x = w) ∧
      ∀ saved ar1 st1 ar3 st3,
        BeamcProofs.CertCheck.ApplyGcSpec.GcOut (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k.1) y).m) ps'.lits y.1 y.2.1
          (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm (sp != ssa_sym.sym.NONE) saved ar1 st1 ar3 st3 ar st →
        BeamcProofs.CertCheck.HeapZoneOf.TermLane ar3 (alloc.vec.Vec.deref ro) st3.regs.val st3.mem.val vn →
        (∀ i w, (BeamcProofs.RouteB.Checker.MachInv.wArena ar1)[i]? = some w → BeamcProofs.CertCheck.Collect.unbVal (BeamcProofs.CertCheck.ApplyGc.ubS st1) w = true →
          ∀ v, vn i ≠ some (.Term, v)) →
        (∃ csrW, BeamcProofs.CertCheck.GcMachProd.GcSite Zn Zn' (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k.1) y).m)
          (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m)
          (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1))
          (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1)) (pin := npin) vn
          (alloc.vec.Vec.deref ro) saved ar1 st1 st3 csrW (sp != ssa_sym.sym.NONE)
          (CutEnvV (P.X g) eC pin (P.ma g k0 pi ar0 w0) Zn npin y psT)
          (CutEnvV (P.X g) (homeCsr (P.X g).arch (P.X g).prog (R.T.st k'.1)) pin (P.ma g k0 pi ar0 w0) Zn'
            (gcPinH ps' npin st2 (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) mv)
            (restart ar2 st2 cur2) ps')) ∧
        (∀ b kf wd, 0 < wd.val → BeamcProofs.CertCheck.Region.TermWord b kf wd st3 →
          (∃ ep' w' tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w', b) ∈ st3.moved.val ∧
            ∃ known, certcheck_mach.known_terms y.1 y.2.1 = ok known ∧ (w', tag, sz) ∈ known.val) →
          ∀ reg ∈ st3.regs.val, reg.2 = b →
            ((Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m).reg reg.1.val + kf.bv).toNat + wd.val ≤ 2 ^ 64 ∧
            Zn'.heap ((Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m).reg reg.1.val + kf.bv).toNat wd.val) ∧
        (∀ E ρ φ, BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k.1) y).m) ar1 st1 E ρ φ →
          CutEnvV (P.X g) eC pin (P.ma g k0 pi ar0 w0) Zn npin y psT E → E.valNode = vn →
          ∀ b kf wd, 0 < wd.val → BeamcProofs.CertCheck.Region.TermWord b kf wd st3 →
            (∃ ep' w' tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w', b) ∈ st3.moved.val ∧
              ∃ known, certcheck_mach.known_terms y.1 y.2.1 = ok known ∧ (w', tag, sz) ∈ known.val) →
            ∀ u, BeamcProofs.CertCheck.ApplyGcMem.UncarriedSlot (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k.1) y).m) ar1 st1 st1.epoch.val (BeamcProofs.CertCheck.ApplyGc.ubS st1) (alloc.vec.Vec.deref ro) u →
            (u.1, 8#u8, b) ∈ st3.mem.val → ar1.nodes.val.length ≤ b.val →
              ((Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m).mem.read64 (ρ u.1.val) + kf.bv).toNat + wd.val ≤ 2 ^ 64 ∧
              Zn'.heap ((Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m).mem.read64 (ρ u.1.val) + kf.bv).toNat wd.val) ∧
        (∀ E ρ φ, BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k.1) y).m) ar1 st1 E ρ φ →
          CutEnvV (P.X g) eC pin (P.ma g k0 pi ar0 w0) Zn npin y psT E → E.valNode = vn →
          ∀ e ∈ st3.mem.val, e.2.1 = 8#u8 →
            (∃ ad, opt_verify.seg.Loc.Mem ad 8#u8 ∈ (alloc.vec.Vec.deref ro).val ∧
              BeamcProofs.CertCheck.Coh.Good (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k.1) y).m) ar1 st1 ad e.1) →
            (ρ e.1.val).toNat + 8 ≤ 2 ^ 64 ∧ Zn.stack (ρ e.1.val).toNat 8) ∧
        ((st1.heap_reg != ssa_sym.sym.NONE) = true → rm > 0#u32 →
          ∀ i6 st4, certcheck_mach.reg_get ar3 st3 st1.heap_reg = ok (i6, ar, st4) →
            BeamcProofs.CertCheck.WalkGcStep.HeapPrem Zn' (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) ar st4 st) := by
    intro Zn vn npin vo coh hz
    obtain ⟨Zn', mv, hz', hmvF, hmvEq, zone, m⟩ := site Zn vn npin vo hz
    refine ⟨Zn', mv, hz', hmvF, fun saved ar1 st1 ar3 st3 out tl ub => ?_⟩
    obtain ⟨⟨csrW, gcs⟩, tree_ro, rss, heap⟩ := m saved ar1 st1 ar3 st3 out tl ub
    refine ⟨⟨csrW, gcs⟩, ?_, ?_, rss, heap⟩
    · intro b kf wd hwd tw hmv reg hreg hrb
      have out0 := out
      have mid := BeamcProofs.CertCheck.GcTgtWalk.gcOut_mid out0
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, chOut, -, -, -, g12, -⟩ := out
      have fa_ar : Facts ar := facts_back' (a := (ar, st)) (b := (ar2, st2))
        (tgt_event_grow (barGrows CutStepGlue.gcGrows) hte) fa2
      have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (ar, st))
        ⟨mid.2.1.trans mid.2.2.1, fun ho => mid.2.2.2.1 (g12.2.1 ho)⟩ fa_ar
      have nnv1 := (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hr.2.1 hr.2.2.1 hr.2.2.2.1 hT hpc hs hi hte).1.left
        (BeamcProofs.CertCheck.Coh.wArena_prefix (mid.2.1.trans mid.2.2.1))
      have coh0 := coh
      obtain ⟨below0, -, -, -, E0, ρ0, φ0, hc0, opq0, cv0, lt0, ll0, vw0, -, -, -, evn0, hpin0, hP0⟩ := coh
      have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
      have fa_y := (EmptyWire.facts_at hr.2.1 hr.2.2.1 (Nat.lt_of_succ_lt hr.2.2.2.1) hT hy).1
      have coh1 := chOut.2.2 fa1 nnv1 (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _)
        (BeamcProofs.CertCheck.Walk.CohAtP.lits_sub coh0 (gc_event_same R0 hte).2.2)
      obtain ⟨-, -, -, -, E1, ρ1, φ1, hc1, -, cv1, -, -, vw1, -, -, -, evn1, hpin1, hP1⟩ := coh1
      obtain ⟨gFn, view', vle', -, -, -, gReg, gMem, -⟩ := gcs.move E1 ρ1 φ1 hc1 hP1 hpin1 evn1 cv1 vw1
      have harch : (P.X g).arch = Arch.x86 := eA.trans x86
      have regKeep : ∀ r : U32, certcheck_mach.loc_in (alloc.vec.Vec.deref ro) (.Reg r) = ok true →
          ∀ x, FullRepr (MachEv.heapView Arch.x86 (P.X g).prog (R.T.st k.1))
            ((Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k.1) y).m).reg r.val) x →
          FullRepr (MachEv.heapView Arch.x86 (P.X g).prog (R.T.st k'.1))
            ((Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m).reg r.val) x :=
        fun r hr x hx => by
          rw [← harch]
          exact vle' ▸ ((gReg r hr).2 x (by rwa [harch]))
      have hMv0 := (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo R0 hT hy).1
      have pendB0 : ∀ x, BeamcProofs.CertCheck.PendPin.Pend psT x → x < y.1.nodes.val.length := by
        obtain ⟨rv0, -⟩ := BeamcProofs.CertCheck.PendBarrier.res_at CutStepGlue.gcGrows R0 hT hy fa_y.2.2.1
        rintro x ⟨e, he, -, v, hv, rfl⟩
        rcases rv0 e he v hv with ⟨u, hu⟩ | ⟨u, hu⟩ <;> exact (List.getElem?_eq_some_iff.mp hu).1
      have tl_of0 : ∀ (t u : U32), y.1.nodes.val[t.val]? = some (.Val u) →
          (P.X g).f.val_types.val[u.val]? = some .Term → ∀ ty x, vn t.val = some (ty, x) → ty = .Term :=
        fun t u hu hty ty x hvn =>
          BeamcProofs.CertCheck.BranchFactsOf.termLeaf_lane R0 CutStepGlue.gcGrows hr.2.1 hT hy vo.1
            vo.2.2.2.1 hu hty hvn
      rcases hmvEq with rfl | hnoMem
      · exact BeamcProofs.RouteB.Checker.GcTgtRun.movedZone_of_gcOut out0 hte
          (facts_back' (a := (ar, st)) (b := (ar2, st2)) (tgt_event_grow (barGrows CutStepGlue.gcGrows) hte) fa2)
          below0 ⟨_, cv0⟩ hMv0 pendB0 vo.2.2.2.2 tl_of0 hc1 hP1 hpin1 evn1 cv1
          (by rwa [← harch]) (by intro a x hx; exact zone a x (by rwa [harch])) regKeep _
          (fun u' hunc' t' x hm_in' hge' hrep' => by
            obtain ⟨ad, hm_ro, hg_ad⟩ := hunc'.2.2.2.1
            obtain ⟨hmt_ad, hnf_ad⟩ := tree_ro ad hm_ro
            have hgv := hg_ad.2 hmt_ad E1 ρ1 φ1 hc1
            unfold BeamcProofs.CertCheck.Coh.GoodV at hgv
            rw [ite_eq_right (by simp [hnf_ad])] at hgv
            exact ⟨BeamcProofs.RouteB.Checker.GcTgtRun.gcSlotMv_eq_of_gcOut out0 fa_ar hc1 hP1.1.1.2.1 u' t' hunc' hm_in' hge',
              by rw [← harch, ← vle', hgv]; exact (gMem ad 8#u8 hm_ro).2 x (by rw [harch, ← hgv]; exact hrep')⟩)
          (BeamcProofs.RouteB.Checker.GcTgtRun.moved_word_eq_of_gcOut out0 below0 ⟨_, cv0⟩ hMv0 fa_ar)
          (BeamcProofs.RouteB.Checker.GcTgtRun.slot_fresh_of_gcOut out0 below0 ⟨_, cv0⟩ fa_ar)
          b kf wd hwd tw hmv reg hreg hrb
      · exact BeamcProofs.RouteB.Checker.GcTgtRun.movedZone_of_gcOut out0 hte
          (facts_back' (a := (ar, st)) (b := (ar2, st2)) (tgt_event_grow (barGrows CutStepGlue.gcGrows) hte) fa2)
          below0 ⟨_, cv0⟩ hMv0 pendB0 vo.2.2.2.2 tl_of0 hc1 hP1 hpin1 evn1 cv1
          (by rwa [← harch]) (by intro a x hx; exact zone a x (by rwa [harch])) regKeep mv
          (fun u' hunc' _ _ _ _ _ => by
            obtain ⟨ad, hm_ro, -⟩ := hunc'.2.2.2.1
            exact absurd hm_ro (hnoMem ad))
          (BeamcProofs.RouteB.Checker.GcTgtRun.moved_word_eq_of_gcOut out0 below0 ⟨_, cv0⟩ hMv0 fa_ar)
          (BeamcProofs.RouteB.Checker.GcTgtRun.slot_fresh_of_gcOut out0 below0 ⟨_, cv0⟩ fa_ar)
          b kf wd hwd tw hmv reg hreg hrb
    · intro E1 ρ1 φ1 hc1 hP1 evn1 b kf wd hwd tw hmv u hunc hm_in hge
      have out0 := out
      have mid := BeamcProofs.CertCheck.GcTgtWalk.gcOut_mid out0
      have fa_ar : Facts ar := facts_back' (a := (ar, st)) (b := (ar2, st2))
        (tgt_event_grow (barGrows CutStepGlue.gcGrows) hte) fa2
      have coh0 := coh
      obtain ⟨below0, -, -, -, E0, ρ0, φ0, hc0, -, cv0, -, -, -, -, -, -, -, hpin0, -⟩ := coh
      have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
      have fa_y := (EmptyWire.facts_at hr.2.1 hr.2.2.1 (Nat.lt_of_succ_lt hr.2.2.2.1) hT hy).1
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, chOut, -, -, -, g12, -⟩ := out
      have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (ar, st))
        ⟨mid.2.1.trans mid.2.2.1, fun ho => mid.2.2.2.1 (g12.2.1 ho)⟩ fa_ar
      have nnv1 := (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hr.2.1 hr.2.2.1 hr.2.2.2.1 hT hpc hs hi hte).1.left
        (BeamcProofs.CertCheck.Coh.wArena_prefix (mid.2.1.trans mid.2.2.1))
      have coh1 := chOut.2.2 fa1 nnv1 (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _)
        (BeamcProofs.CertCheck.Walk.CohAtP.lits_sub coh0 (gc_event_same R0 hte).2.2)
      obtain ⟨-, -, -, -, E1', ρ1', φ1', hc1', -, cv1', -, -, vw1', -, -, -, evn1', hpin1', hP1'⟩ := coh1
      obtain ⟨gFn, view', vle', -, -, -, gReg, gMem, -⟩ := gcs.move E1' ρ1' φ1' hc1' hP1' hpin1' evn1' cv1' vw1'
      have harch : (P.X g).arch = Arch.x86 := eA.trans x86
      have regKeep : ∀ r : U32, certcheck_mach.loc_in (alloc.vec.Vec.deref ro) (.Reg r) = ok true →
          ∀ x, FullRepr (MachEv.heapView Arch.x86 (P.X g).prog (R.T.st k.1))
            ((Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k.1) y).m).reg r.val) x →
          FullRepr (MachEv.heapView Arch.x86 (P.X g).prog (R.T.st k'.1))
            ((Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m).reg r.val) x :=
        fun r hr x hx => by
          rw [← harch]
          exact vle' ▸ ((gReg r hr).2 x (by rwa [harch]))
      have hMv0 := (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo R0 hT hy).1
      have pendB0 : ∀ x, BeamcProofs.CertCheck.PendPin.Pend psT x → x < y.1.nodes.val.length := by
        obtain ⟨rv0, -⟩ := BeamcProofs.CertCheck.PendBarrier.res_at CutStepGlue.gcGrows R0 hT hy fa_y.2.2.1
        rintro x ⟨e, he, -, v, hv, rfl⟩
        rcases rv0 e he v hv with ⟨u', hu'⟩ | ⟨u', hu'⟩ <;> exact (List.getElem?_eq_some_iff.mp hu').1
      have tl_of0 : ∀ (t u' : U32), y.1.nodes.val[t.val]? = some (.Val u') →
          (P.X g).f.val_types.val[u'.val]? = some .Term → ∀ ty x, vn t.val = some (ty, x) → ty = .Term :=
        fun t u' hu' hty ty x hvn =>
          BeamcProofs.CertCheck.BranchFactsOf.termLeaf_lane R0 CutStepGlue.gcGrows hr.2.1 hT hy vo.1
            vo.2.2.2.1 hu' hty hvn
      have hu_eq : ρ1 u.1.val = ρ1' u.1.val := by
        have hsp_u : BeamcProofs.CertCheck.HomesSp.SpTerm (BeamcProofs.RouteB.Checker.MachInv.wArena ar1) u.1.val :=
          hunc.2.1.2
        rw [← BeamcProofs.CertCheck.CutWalk.evalSp_eq fa1.1 hc1.pv hP1.1.1.2.1 u.1.val hsp_u,
            BeamcProofs.CertCheck.CutWalk.evalSp_eq fa1.1 hc1'.pv hP1'.1.1.2.1 u.1.val hsp_u]
      rcases hmvEq with rfl | hnoMem
      · rw [hu_eq]
        exact BeamcProofs.RouteB.Checker.GcTgtRun.movedSlotZone_of_gcOut out0 hte fa_ar
          below0 ⟨_, cv0⟩ hMv0 pendB0 vo.2.2.2.2 tl_of0 hc1' hP1' hpin1' evn1' cv1'
          (by rw [← harch]; exact vw1') (by intro a x hx; exact zone a x (by rwa [harch])) regKeep _
          (fun u' hunc' t' x hm_in' hge' hrep' => by
            obtain ⟨ad, hm_ro, hg_ad⟩ := hunc'.2.2.2.1
            obtain ⟨hmt_ad, hnf_ad⟩ := tree_ro ad hm_ro
            have hgv := hg_ad.2 hmt_ad E1' ρ1' φ1' hc1'
            unfold BeamcProofs.CertCheck.Coh.GoodV at hgv
            rw [ite_eq_right (by simp [hnf_ad])] at hgv
            exact ⟨BeamcProofs.RouteB.Checker.GcTgtRun.gcSlotMv_eq_of_gcOut out0 fa_ar hc1' hP1'.1.1.2.1 u' t' hunc' hm_in' hge',
              by rw [← harch, ← vle', hgv]; exact (gMem ad 8#u8 hm_ro).2 x (by rw [harch, ← hgv]; exact hrep')⟩)
          (BeamcProofs.RouteB.Checker.GcTgtRun.moved_word_eq_of_gcOut out0 below0 ⟨_, cv0⟩ hMv0 fa_ar)
          (BeamcProofs.RouteB.Checker.GcTgtRun.slot_fresh_of_gcOut out0 below0 ⟨_, cv0⟩ fa_ar)
          (fun u' t' hunc' hm_in' hge' =>
            BeamcProofs.RouteB.Checker.GcTgtRun.gcSlotMv_eq_of_gcOut out0 fa_ar hc1' hP1'.1.1.2.1 u' t' hunc' hm_in' hge')
          b kf wd hwd tw hmv u hunc hm_in hge
      · obtain ⟨ad, hm_ro, -⟩ := hunc.2.2.2.1
        exact absurd hm_ro (hnoMem ad)
  have h := BeamcProofs.CertCheck.GcTgtWalk.gcTgt_walk CutStepGlue.gcGrows hr.2.1 hr.2.2.1 hr.2.2.2.1 hT hpc hs hb hi
    hte fa2 sT.at_ hk pre (G.chk ci hs) s8 (by rw [← e2]; exact memOpen) site'
  have e : homeCsr P.arch P.prog (R.T.st k'.1) = homeCsr (P.X g).arch (P.X g).prog (R.T.st k'.1) := by rw [eA, eP]
  rw [e]
  have F := S.fn g hg
  obtain ⟨_, _, _, -, -, -, -, ⟨-, alive⟩, -⟩ := id hb
  exact ⟨h, movedCross_gc CutStepGlue.gcGrows hr.2.1 hr.2.2.1 hr.2.2.2.1 hT hpc hs alive hi hte fa2 sT.at_ hk pre (G.chk ci hs) F.call.lk
    F.call.lf F.edge.heap F.edge.ret (by rw [eA]; exact (r.mem k.1 (WTrace.hop_in hop).1).al8)
    (by
      have hm := r.mem k.1 (WTrace.hop_in hop).1
      rw [eA]
      exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1))
    (by rw [eP]; exact (r.mem k'.1 (WTrace.hop_in hop).2).omem) memOpen.1
    (fun Zn vn npin vo hco hz => by
      obtain ⟨Zn', mv, hz', hmvF, m⟩ := site' Zn vn npin vo hco hz
      exact ⟨Zn', mv, hz', fun saved ar1 st1 ar3 st3 out tl ub => by
        obtain ⟨h1, _, _, _, h3⟩ := m saved ar1 st1 ar3 st3 out tl ub
        exact ⟨h1, h3⟩⟩)⟩

include S r x86 hg G frame hop hr hpc hs hT hb hi hte fa2 sT hk in
/-- **`StayTgt.gc` and `.mv` at an inline collection point**: the entry words after the step are those at the
homes. `mf`: the certificate's function is the program's. -/
theorem gcTgt_inline (R0 : Reads) (epo : EpochOpens R) (ha : R.ATrav k0 (i + 1) k') (he : k.2 = R.E k.1)
    (run : BranchRun P R.T.st k.1) (st' : StayOp cl.op)
    (mf : BeamcProofs.Sim.F0.CertBridge.MfIn P.arch.csrs P.prog g (P.W g).mf)
    (hx : ∀ i, i < 16 → i < mabi.xRegs ∧ mabi.ctxOff (.xReg i) = 0x68 + 8 * i)
    (frameIn : (movePc (R.T.st k.1) cl.pos.val).entered = true →
      ((movePc (R.T.st k.1) cl.pos.val).m.regs Arch.x86.spReg).toNat + (P.W g).mf.frame_size.val ≤
        (movePc (R.T.st k.1) cl.pos.val).stackTop.toNat)
    (frameIn0 : (P.W g).mf.frame_size = 0#u32 →
      ((movePc (R.T.st k.1) cl.pos.val).m.regs Arch.x86.spReg).toNat + (P.W g).mf.frame_size.val ≤
        (movePc (R.T.st k.1) cl.pos.val).stackTop.toNat)
    (low : (movePc (R.T.st k.1) cl.pos.val).stackLo.toNat ≤
      ((movePc (R.T.st k.1) cl.pos.val).m.regs Arch.x86.spReg).toNat) :
    GcTgt (ValOf (P.X g) c σs (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1)) pi ci ar0 w0
        (P.pw g k0 pi ar0 w0) y psT)
      (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin (P.W g) ci (P.cm g k0 pi ar0 w0) (P.ma g k0 pi ar0 w0)
      (R.T.st k.1) (R.T.st k'.1) y (restart ar2 st2 cur2) psT ps' ∧
    MovedCross (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
      (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0 y (restart ar2 st2 cur2) psT ps' := by
  have H := gcAt_run S r x86 hg G frame hop hr hpc hs hT hb hi hte fa2 sT hk R0 epo ha
  have F := S.fn g hg
  obtain ⟨eA, eP, -, -, -, eF⟩ := S.shared g hg
  obtain ⟨cal, i', tr', -, -, -, -, -, -, -, next, ws, nb, sat, op⟩ := inline_row S r x86 hg hop hs hb sT hk he run st'
  obtain ⟨_, _, _, -, -, ⟨hctxAddr, -⟩, -⟩ := id hb
  have sat' : MachEv.RowSat (P.X g).arch (P.X g).mabi (P.X g).prog P.runtime P.tbl.signals (P.tbl.row cal)
      (movePc (R.T.st k.1) cl.pos.val) tr' (R.T.st k'.1) := by
    rw [eA, F.mabi, eP]
    exact sat
  have nb' : ¬ (P.tbl.row cal).TouchesBuf (P.X g).mabi (movePc (R.T.st k.1) cl.pos.val).m := by
    rw [F.mabi]
    exact nb _
  have site : SiteAt (P.X g) (P.W g) ci eC pin (P.ma g k0 pi ar0 w0) (R.T.st k.1) (R.T.st k'.1) y psT ps' ar ar2 st st2
      cur2 sp rm ro ke (ValOf (P.X g) c σs (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1)) pi ci ar0 w0
        (P.pw g k0 pi ar0 w0) y psT) := by
    have tl_of : ∀ vn npin, ValOf (P.X g) c σs (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1)) pi ci ar0 w0
        (P.pw g k0 pi ar0 w0) y psT vn npin → ∀ (t u : U32), y.1.nodes.val[t.val]? = some (.Val u) →
        (P.X g).f.val_types.val[u.val]? = some .Term → ∀ ty x, vn t.val = some (ty, x) → ty = .Term := by
      intro vn npin vo t u hu hty ty x hvn
      exact BeamcProofs.CertCheck.BranchFactsOf.termLeaf_lane R0 CutStepGlue.gcGrows hr.2.1 hT
        (BeamcProofs.RouteB.Checker.Walk.iter_running hi) vo.1 vo.2.2.2.1 hu hty hvn
    rcases op with ⟨sym, q, ho, hs', hc⟩ | ⟨n, ho, hc, keeps, hctx⟩
    · have hfi : ((movePc (R.T.st k.1) cl.pos.val).m.regs Arch.x86.spReg).toNat + (P.W g).mf.frame_size.val ≤
          (movePc (R.T.st k.1) cl.pos.val).stackTop.toNat := by
        rcases (H.callRt ho hs').2.2.2.2.1 with hne | h0
        · refine frameIn ?_
          obtain ⟨-, -, -, -, -, -, -, -, -, hpc_y0⟩ := id hb
          obtain ⟨-, -, c1, d, -, -, hc1, pos, -, -, hen, -⟩ := hpc_y0
          rw [sT.call] at hc1; cases hc1
          have hd : cl.sp = d := by
            rcases pos with ⟨h, -⟩ | h | h
            · exact BeamcProofs.CertCheck.OpenTgt.absorb_offset h
            · exfalso; have hdone := h.1.1; obtain ⟨⟨⟨_, hr0⟩, -⟩, -⟩ := H.callRt ho hs'; rw [hr0] at hdone; cases hdone
            · exact h.2.1.symm
          subst hd
          exact (hen.resolve_left hne).2
        · exact frameIn0 h0
      exact site_callRt H ho hs' (by rw [eP, eF, ← x86]; exact mf) sat' hc next (ws _) nb' eC
        (fun _ _ vo => vo.2.2.2.2) tl_of (by exact_mod_cast hfi) low
        (by rw [eP, eF, ← x86]; exact S.call.fc.slots g)
    · exact site_grow H ho ((F.args ci _ cl sT.call).trans (by rw [x86])) keeps sat' hc next (ws _) nb' eC
        hctx (fun i hi => by rw [F.mabi]; exact hx i hi) hctxAddr
        (fun _ _ vo => vo.2.2.2.2) tl_of
  have s8 : BeamcProofs.CertCheck.WalkGcStep.Slots8 (alloc.vec.Vec.deref ro) := by
    rcases op with ⟨sym, q, ho, hs', -⟩ | ⟨n, ho, -⟩
    · exact (H.callRt ho hs').2.2.2.2.2.1
    · exact (H.grow ho).2.2.2.2.1
  exact gcTgt_of S r x86 hg G hop hr hpc hs hT hb hi hte fa2 sT hk R0 H.memOpen s8 site

include S r hg hop hs hb sT x86 hk in
/-- **`StayTgt.pc` and `.ctxAddr` at an inline collection point.** -/
theorem pc_inline (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1) (st' : StayOp cl.op) :
    TgtPc (P.X g) (P.W g) pin ci (R.T.st k'.1) (restart ar2 st2 cur2) ∧
      (R.T.st k'.1).proc.ctxAddr = (R.T.st k.1).proc.ctxAddr ∧ (R.T.st k'.1).frames = (R.T.st k.1).frames := by
  have F := S.fn g hg
  have I := F.table.inv ci hs
  obtain ⟨eA, -⟩ := S.shared g hg
  obtain ⟨_, _, _, -, -, -, -, -, -, tpc⟩ := id hb
  obtain ⟨cal, i', tr', -, -, -, -, hcal, nres, -, next, -, -, sat, op⟩ :=
    inline_row S r x86 hg hop hs hb sT hk he run st'
  have hr1 : ∃ ws, cl.r = .Ok (.Step (.Gc sp ro ke rm) ws) := by
    rcases op with ⟨sym, q, ho, hs', -⟩ | ⟨n, ho, -⟩
    · exact (handed sT I (F.table.noErr ci hs) hk (.inl ⟨sym, q, ho, by rintro rfl; exact hs'⟩)).1
    · exact (handed sT I (F.table.noErr ci hs) hk (.inr ⟨n, ho⟩)).1
  obtain ⟨ws, hr1⟩ := hr1
  have ri := (I.lp _ _ sT.call).2.ri
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hlt, hin, hB, nB⟩ : k.1 < k'.1 ∧ InLen R.T.len k'.1 ∧ MacroBounds.B P R.T.st k'.1 ∧
        ∀ j, k.1 < j → j < k'.1 → ¬ MacroBounds.B P R.T.st j := by
      rcases id hop with ⟨h, -⟩ | ⟨-, -, hlt, hB, nB, -⟩
      · exact absurd he (Nat.ne_of_lt h)
      · rw [r.B] at hB nB
        exact ⟨hlt, (WTrace.hop_in hop).2, hB, nB⟩
    exact tgtPc_row (τ := EmptyWire.trajOf R) r.frames r.pc S.thunk F.table S.shared
      (cutLabels_of (S.facts g hg) F.entry) hg hlt hin hB nB run hs tpc sT (F.fwd ci hs)
      (by rw [ri, eA]; exact F.ri.1) (by rw [ri, eA]; exact F.ri.2) hr1 hcal nres next
  · unfold MachEv.RowSat at sat
    exact sat.2.2.2.2.2.2.2.2.1
  · unfold MachEv.RowSat at sat
    have h := sat.1
    rw [next] at h
    exact h.2.2.1

end Run

/-! ## The pending callers' half of the entry words -/

section Entry
variable {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

/-- **`EntryCsr` across a collection's row**: the entry words are those at the homes, before the row the walk's
(`homes`) and after it the run's own. `here`: the run's frames at the call's op; `top`: the pending caller is kept up to
there. -/
theorem entry_row_at (S : ProgStat P abiReal row sigs) (x86 : P.arch = Arch.x86) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) {t t' : MachEv.State World}
    (here : RunHere P dep t) {tr : Trace} {cal : MachEv.Callee}
    (hcal : P.tbl.calleeAt P.prog t.func t.m.pc = some cal) (next : (P.tbl.row cal).resumes = .next)
    (sat : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row cal) t tr t')
    {eC : Nat → BitVec 64} (homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog t r = eC r)
    (keep : (P.tbl.row cal).collects = false → ∀ r ∈ Arch.x86.csrs,
      homeCsr Arch.x86 P.prog t' r = homeCsr Arch.x86 P.prog t r)
    {ks : List (Kont World)} (top : ∀ kt ∈ ks.head?, SiteOk P.arch abiReal P.prog kt.call ∧
      Kept P.arch abiReal P.prog kt.call t) (ent : EntryCsr P abiReal eC ks t) :
    EntryCsr P abiReal (homeCsr P.arch P.prog t') ks t' := by
  have fc := S.ret.fc
  cases hc : (P.tbl.row cal).collects
  · rw [x86] at sat homes
    refine entryCsr_congr (fun r hr => ?_) fc ?_ (fun kt hkt => ?_) ent
    · rw [x86] at hr ⊢
      rw [keep hc r hr]
      exact homes r hr
    · rw [x86]
      exact sat.viewLe_of_nc hc fun _ => here.extra
    · obtain ⟨site, top'⟩ := top kt hkt
      rw [x86] at fc site top' ⊢
      exact KeptStep.slots_row cs.run (tblFacts_of S x86) fc here.frames here.extra hcal next hc sat site top'
  · cases ks with
    | nil => trivial
    | cons kt ks =>
      obtain ⟨h1, h2⟩ := ent
      obtain ⟨site, top'⟩ := top kt rfl
      refine And.intro ?_ h2
      rw [x86] at sat homes fc h1 site top' ⊢
      exact entry_row cs.run cs.probe (tblFacts_of S x86) fc here.frames here.probe here.heap.sep here.extra hcal next hc
        sat site top' h1 homes

/-- The pending caller nearest the top is kept. -/
theorem top_of_stack {ks : List (Kont World)} {σs : State World} {t0 : MachEv.State World}
    (stack : CalleeRun.StackK P abiReal R row (SiteOk P.arch abiReal P.prog) (AtCall P.arch P.prog) ks σs t0) :
    ∀ kt ∈ ks.head?, SiteOk P.arch abiReal P.prog kt.call ∧ Kept P.arch abiReal P.prog kt.call t0 := by
  intro kt hkt
  cases ks with
  | nil => simp at hkt
  | cons k1 ks =>
    obtain rfl : k1 = kt := by simpa using hkt
    have kc : CalleeRun.KeptChain P.arch abiReal P.prog (SiteOk P.arch abiReal P.prog) (AtCall P.arch P.prog)
      (k1.call :: ks.map Kont.call) t0 := stack.2.1
    cases kc with
    | cons top site _ _ => exact ⟨site, top⟩

/-- **`EntryCsr` across an inline collection point** (`ExitFacts.runs`), reached from `t0` by a move of the pc. -/
theorem entry_inline (S : ProgStat P abiReal row sigs) (x86 : P.arch = Arch.x86) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) {t0 t t' : MachEv.State World}
    {q : Nat} (ht : t = movePc t0 q) (here : RunHere P dep t) {tr : Trace} {cal : MachEv.Callee}
    (hcal : P.tbl.calleeAt P.prog t.func t.m.pc = some cal) (next : (P.tbl.row cal).resumes = .next)
    (sat : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row cal) t tr t')
    {eC : Nat → BitVec 64} (homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog t r = eC r)
    (keep : (P.tbl.row cal).collects = false → ∀ r ∈ Arch.x86.csrs,
      homeCsr Arch.x86 P.prog t' r = homeCsr Arch.x86 P.prog t r)
    {ks : List (Kont World)} {σs : State World} (stack : CalleeRun.StackK P abiReal R row
      (SiteOk P.arch abiReal P.prog) (AtCall P.arch P.prog) ks σs t0) (ent : EntryCsr P abiReal eC ks t0) :
    EntryCsr P abiReal (homeCsr P.arch P.prog t') ks t' := by
  refine entry_row_at S x86 cs here hcal next sat homes keep (fun kt hkt => ?_) ?_
  · obtain ⟨site, top⟩ := top_of_stack stack kt hkt
    refine ⟨site, ?_⟩
    rw [ht]
    exact AheadStay.kept_move top
  · refine entryCsr_congr (fun _ _ => rfl) S.ret.fc ?_ (fun _ _ => ?_) ent
    · rw [ht]
      exact BeamcProofs.CertCheck.CutWalk.viewLe_refl _
    · rw [ht]
      exact .of_mem rfl

/-- **`EntryCsr` across a row that does not collect** and resumes at the next op, reached from `t0` by a move of the pc:
`homes`, the entry words after it at the homes (`homeCsr_row`). -/
theorem entry_nc (S : ProgStat P abiReal row sigs) (x86 : P.arch = Arch.x86) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl)
    {t0 t t' : MachEv.State World} {q : Nat} (ht : t = movePc t0 q) (here : RunHere P dep t) {tr : Trace}
    {cal : MachEv.Callee} (hcal : P.tbl.calleeAt P.prog t.func t.m.pc = some cal)
    (next : (P.tbl.row cal).resumes = .next) (hc : (P.tbl.row cal).collects = false)
    (sat : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row cal) t tr t')
    {eC : Nat → BitVec 64} (homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog t' r = eC r)
    {ks : List (Kont World)} {σs : State World} (stack : CalleeRun.StackK P abiReal R row
      (SiteOk P.arch abiReal P.prog) (AtCall P.arch P.prog) ks σs t0) (ent : EntryCsr P abiReal eC ks t0) :
    EntryCsr P abiReal (homeCsr P.arch P.prog t') ks t' := by
  have fc := S.ret.fc
  have ent' : EntryCsr P abiReal eC ks t := by
    refine entryCsr_congr (fun _ _ => rfl) fc ?_ (fun _ _ => ?_) ent
    · rw [ht]
      exact BeamcProofs.CertCheck.CutWalk.viewLe_refl _
    · rw [ht]
      exact .of_mem rfl
  rw [x86] at sat
  refine entryCsr_congr homes fc ?_ (fun kt hkt => ?_) ent'
  · rw [x86]
    exact sat.viewLe_of_nc hc fun _ => here.extra
  · obtain ⟨site, top⟩ := top_of_stack stack kt hkt
    have top' : Kept P.arch abiReal P.prog kt.call t := by
      rw [ht]
      exact AheadStay.kept_move top
    rw [x86] at fc site top' ⊢
    exact KeptStep.slots_row cs.run (tblFacts_of S x86) fc here.frames here.extra hcal next hc sat site top'

end Entry

end BeamcProofs.RouteB.Checker.GcRun

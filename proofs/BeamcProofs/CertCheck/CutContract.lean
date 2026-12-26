import BeamcProofs.CertCheck.CutWalk
import BeamcProofs.CertCheck.WalkGc
import BeamcProofs.RouteB.Checker.Walk
import BeamcProofs.SsaSym.SrcWalk
import BeamcProofs.Sim.MachEv
import BeamcProofs.CertCheck.MachSyms
import BeamcProofs.RouteB.E2.TermCmpView
import BeamcProofs.CertCheck.ZonesIn
import BeamcProofs.CertCheck.CaughtLink

/-! # The cut contract (rule 11, LV; rule 12 `start_sound` is stated against it, G7)

`CutContract X c σs σt`: the src state `σs` (resumed `FullSsa`) and the tgt state `σt` (`MachEv`)
are at cut `c` of the checked function `X.f`, and **every run of the checker's walk preamble for
`c`** (`StartRun`: `path`'s code up to `start_facts`, from any arena) starts a coherent walk on
both sides:

* tgt: V2's `CohAt` with the reads of `σt.m` (`CohAtE`: its valuation named);
* src: P2's `EnvDenote` at row `0` of the cut's block, with the lanes (`EnvTyped`), the link's
  literals and atom names;
* the two meet: every value node's tgt meaning (`WEnv.valNode`) is its src denotation
  (`ValLink`), which barriers (rule 6) compare;
* src-side carried facts: `PReach` (the cut's block is reachable, P2), `SafeFrom`, and that the frame holds an
  exception only in a handler's block (`CaughtIn`: the walk starts there with `pending = handler_at`).

The quantification over preamble runs keeps the contract a property of the two states alone:
paths share one arena (`check_mach_listed_loop3` threads it), so each path runs its own preamble
in its own arena. The path invariant takes the run of the path at hand (`StartOb`); the end of a
path re-establishes the end cut's contract for every run (rule 11, `end_loc` against the same
meanings).

The entry values of the callee-saved registers (`Csr` nodes, `WEnv.csr`) are a parameter,
`entryCsr` (P1 12-15 06:20, option (b)): every cut of one activation shares them, so the walk from
cut to cut keeps them, and the callee premise (P1) passes the caller's words at a call site and
asks for them back at the return. The `Checked` instance of an activation is taken at its
`entryCsr`. -/

open Aeneas Aeneas.Std Result

/-- **The value map's lane tag is its value's** (UNBOXED-LANE, P1): `ValLink` fixes the value a node means,
not the lane tag beside it. -/
def BeamcProofs.CertCheck.VnLane.VnLane
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)) : Prop :=
  ∀ i t v, vn i = some (t, v) → t = BeamcProofs.SsaSym.valLane v

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.SsaSym
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc Link)
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState (Below)
open BeamcProofs.CertCheck.SegStep (BelowM)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.CertCheck.Walk
open BeamcProofs.RouteB.Checker.MachInv

variable {World : Type}

/-- **The walk preamble of cut `c`** (`path_check::path` up to `start_facts`, the path-independent
part, on the #1871 extraction): from arena `ar0` and work counter `work`, the unboxed lanes, the
CSR home nodes, the start-contract loop (`path_loop0`, one `start_loc` per contract location), the
heap register read, the symbolic start state `(ar, st)`, the src walk's environment `env` (all
`NONE`) and readable set `rd`, and the start literals `lits`. `bifs` is `path`'s argument
(`check_mach_listed`'s BIF keys). -/
def StartRun (f : BeamcCore.Opt.ssa.SsaFunction) (cert : BeamcCore.Opt.certfmt.Cert) (abi : certcheck_mach.path_check.Abi)
    (bifs : Slice (Std.U32 × Std.U32 × Std.Usize))
    (c : Nat) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (work : Std.U64) (work1 : Std.U64)
    (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st : certcheck_mach.MState) (env : alloc.vec.Vec Std.U32) (rd : alloc.vec.Vec Bool)
    (lits : certcheck_word.Lits) : Prop :=
  ∃ (hk : c < cert.contracts.val.length) (hi : c < cert.cut.inv.val.length)
    (st0 st1 st2 : certcheck_mach.MState) (ar1 ar2 ar3 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (vub : alloc.vec.Vec Bool) (homes : alloc.vec.Vec (Std.U32 × Std.U32))
    (v11 : alloc.vec.Vec (Std.U32 × Std.U32)) (v14 : alloc.vec.Vec Bool) (l0 : certcheck_word.Lits)
    (bf : alloc.vec.Vec (Std.U32 × Std.U32 × Std.Usize)),
    certcheck_mach.MState.new = ok st0 ∧
    certcheck_mach.path_check.unboxed_lanes f = ok vub ∧
    certcheck_mach.csr_home_nodes ar0 (alloc.vec.Vec.deref abi.csr_slots) = ok (homes, ar1) ∧
    (∃ (alive0 : alloc.vec.Vec Std.U32) (arA : BeamcCore.Opt.ssa_sym.sym.Arena),
      certcheck_mach.path_check.start_alive ar1 f cert.contracts.val[c] = ok (alive0, arA) ∧
      certcheck_mach.path_check.path_loop0 arA f work cert.contracts.val[c]
        { st0 with stack_lo := abi.stack_lo, stack_hi := abi.stack_hi, unboxed := vub,
                   heap_reg := abi.heap_reg, csr_homes := homes }
        alive0 opt_verify.VALID 0#usize =
      Result.ok (ar2, work1, cert.contracts.val[c].copies, cert.contracts.val[c].claims,
        cert.contracts.val[c].pending, cert.contracts.val[c].avail, cert.contracts.val[c].live,
        cert.contracts.val[c].mach, cert.contracts.val[c].mach_locs, st1, opt_verify.VALID)) ∧
    (if abi.heap_reg != ssa_sym.sym.NONE then
        (do let (_, a, s) ← certcheck_mach.reg_get ar2
              { st1 with mem_facts := alloc.vec.Vec.len st1.mem } abi.heap_reg
            Result.ok (a, s))
      else Result.ok (ar2, { st1 with mem_facts := alloc.vec.Vec.len st1.mem })) =
      Result.ok (ar3, st2) ∧
    alloc.vec.CloneVec.clone (BuiltinClone (Std.U32 × Std.U32)) st2.regs = ok v11 ∧
    st = { st2 with epoch_regs := v11 } ∧
    certcheck_word.Lits.new = ok l0 ∧
    alloc.slice.Slice.to_vec (BuiltinClone (Std.U32 × Std.U32 × Std.Usize)) bifs = ok bf ∧
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      (alloc.vec.Vec.len f.val_types) ssa_sym.sym.NONE = ok env ∧
    alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool)
      (alloc.vec.Vec.len f.val_types) false = ok v14 ∧
    certcheck_mach.path_check.mark_readable f cert.contracts.val[c] v14 = ok rd ∧
    certcheck_mach.path_check.start_facts ar3 (alloc.vec.Vec.deref (cert.cut.inv.val[c]).facts)
      l0 = Result.ok (ar, lits)

/-- The preamble's src environment is `resize … NONE`. -/
theorem StartRun.env_eq {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {bifs : Slice (Std.U32 × Std.U32 × Std.Usize)}
    {c : Nat} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {work work1 : Std.U64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {env : alloc.vec.Vec Std.U32} {rd : alloc.vec.Vec Bool}
    {lits : certcheck_word.Lits}
    (h : StartRun f cert abi bifs c ar0 work work1 ar st env rd lits) :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      (alloc.vec.Vec.len f.val_types) ssa_sym.sym.NONE = ok env := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, he, -⟩ := h
  exact he

/-- V2's `CohAt` with its valuation named (so the src side can be tied to it). -/
def CohAtE (Zn : BeamcProofs.CertCheck.Region.Zones) (R : Reads) (lits : certcheck_word.Lits) (a : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState) (E : WEnv)
    (ρ : Nat → BitVec 64) (φ : Nat → FlagState) : Prop :=
  Below a ∧ BelowM a ∧ BeamcProofs.CertCheck.Region.RegionBelow a.2 a.1.nodes.val.length ∧
    (∀ p ∈ lits.v.val, p.1.val < a.1.nodes.val.length) ∧
    Coh Zn R a.1 a.2 E ρ φ ∧ BeamcProofs.CertCheck.Extend.OpqFree E ∧
    BeamcProofs.CertCheck.LiveWalk.Cov E.live a.1 a.2 ∧ BeamcProofs.RouteB.Checker.MachInv.LitsTrue ρ lits ∧
    BeamcProofs.CertCheck.LiveWalk.LitsRL E.live a.1 lits

/-- **The two sides meet on the shared arena**: a value node's tgt meaning is its src
denotation. The tgt arena `arT` is a prefix of the src walk's `arS` (the src walk runs after the
tgt walk, in the same arena). -/
def ValLink (arT arS : BeamcCore.Opt.ssa_sym.sym.Arena) (Ew : WEnv) (Es : Env) : Prop :=
  ∀ i t v, i < arT.nodes.val.length → Ew.valNode i = some (t, v) →
    denote (absArena arS) Es i = some v

/-- The static data of one checked function: its lowered code and link, its certificate. -/
structure CutCtx (World : Type) where
  runtime : Runtime World
  code : FullSsa.Program
  names : BeamcProofs.Opt.Extracted.CoreToFullSsa.ExtCtx
  m : Nat
  base : Nat
  entry : List BeamcCore.Opt.ssa.ValId
  link : Link
  f : BeamcCore.Opt.ssa.SsaFunction
  cert : BeamcCore.Opt.certfmt.Cert
  abi : certcheck_mach.path_check.Abi
  /-- The checked segments (one per cut) and the BIF keys `check_mach_listed` passes to `path`. -/
  segs : Slice opt_verify.seg.Segment
  bifs : Slice (Std.U32 × Std.U32 × Std.Usize)
  /-- The arena the producer left, which `check_mach` starts from: the nodes `segs` names are in it. -/
  arP : BeamcCore.Opt.ssa_sym.sym.Arena
  /-- The `MachEv` function index of the compiled `f`. -/
  func : Nat
  /-- The target's architecture and linked program (the heap view `heapView arch prog` reads). -/
  arch : BeamcProofs.Sim.MachEv.Arch
  prog : BeamcProofs.Sim.MachEv.Prog
  /-- The runtime-call table of the linked image: the one `ProgOfImage` binds with `prog` (its
  thunks are the certified ones, `EncodeVerifyRelocs.certified_rt_symbol_true`). -/
  tbl : BeamcProofs.Sim.MachEv.AbiTable World
  /-- The machine's ABI (`MachEv.Abi`): the `ctx` field offsets the walk's zones are read at
  (`ZonesIn`) and a resolver's result (`seen`). The run is over this ABI. -/
  mabi : BeamcProofs.Sim.MachEv.Abi
  /-- **The literal table's link addresses** (BOOT-LITERAL, lead 12-19 00:48): `litAddr n` is the
  word `LeaSym r (.Literal n)` puts in `r`, the linked data address of literal `n`'s symbol (B3's
  `Top.General.litAddr st dataAddr n` (`Top/LitAddr.lean`) at the composition; a bare function here so `CertCheck/` does
  not import `Top/`). It agrees with the function's machine constants (`LinkOk.lit`), which the boot
  environment's `literal` is (`CutCtx.syms`, `bootE`). -/
  litAddr : Nat → Option (BitVec 64)

/-- **The linked program's facts the cut walk does not check** (`CUTCTX-LINK`, owner V5): the
compiled function's defining module is the cut's module. The BIF-key half is a fact of the barrier
step, row BIF-KEY (LV, CUT-P-STEP-SRC). -/
structure CutCtx.LinkOk (X : CutCtx World) : Prop where
  modm : X.prog.modAtom X.func = X.m
  /-- **BOOT-LITERAL's link half** (owner LV, given by the composition, `Top/CutCtxOf`): the literal
  table's address of `n` is the word `LeaSym` writes for it. -/
  lit : ∀ (n : Std.U32) a, X.litAddr n.val = some a →
    (X.prog.consts X.func).syms (.Literal n) = a
  /-- **No paired `Add` / `Sub`** (`CUT-UNADMITTED-ROWS`): no step is the barrier of an arithmetic slow call. Such a
  call comes from a `CallRt BifAdd` / `BifSub` only (`SegprodTrace.arith_from`), whose rows are not admitted. The source
  runs an unpaired `Add` / `Sub` silently (`SsaSym.Ext.Quiet`); this is what makes every `Add` / `Sub` unpaired. -/
  noArith : ∀ s ∈ X.segs.val, ∀ a ∈ s.steps.val, ∀ b imm args roots, a.kind = .Barrier b imm args roots →
    ¬ BeamcProofs.CertCheck.BarrierRow.IsArith b

/-- **The run's constants** (`EFF-ENV-FIXED`): the compiled function's machine constants and the
runtime's comparison as the walk reads it (`viewCmp`, at the program's atom names). Every state of the
activation has `m.env = X.prog.consts X.func`. -/
noncomputable def CutCtx.syms (X : CutCtx World) : BeamcProofs.CertCheck.Walk.Syms :=
  BeamcProofs.CertCheck.MachSyms.machSyms (X.prog.consts X.func)
    (BeamcProofs.RouteB.E2.TermCmp.viewCmp X.names.names X.runtime.termCmpWord)

/-- **BOOT-LITERAL**: an environment with the run's constants has the literal table's addresses. -/
theorem CutCtx.LinkOk.literal {X : CutCtx World} (h : X.LinkOk) {E : WEnv} (hE : X.syms.Of E)
    {n : Std.U32} {a : BitVec 64} (ha : X.litAddr n.val = some a) : E.literal n.val = some a := by
  rw [hE.2.2.2.1]
  show some ((X.prog.consts X.func).syms (.Literal
    (BeamcProofs.CertCheck.MachSyms.ofNat32 n.val))) = _
  rw [BeamcProofs.CertCheck.MachSyms.ofNat32_val, h.lit n a ha]

/-- **The linked literals**: those the image has an address for (`EnvSide`'s `S`, `Ok`'s first
argument). -/
def CutCtx.linked (X : CutCtx World) (n : Nat) : Prop := (X.litAddr n).isSome = true

/-- The atom that starts a raw stack trace in the run's memory (`MachEv.RawTrace`). -/
def CutCtx.rawMark (X : CutCtx World) : Nat := X.prog.literals.rawMark

/-- **The source environment's names, `Fresh` keys and raw mark**: the program's atom names, no meaning for a `Fresh` node
(`Wexpand.SrcFreshNone`: `Es` is the boot's or the last cut's, and no hop gives a key one). The end checks' word rules
read it (END-WORDS). The mark is the run's. -/
def CutCtx.SrcNames (X : CutCtx World) (Es : Env) : Prop :=
  Es.names = X.names.names ∧ (∀ n, Es.fresh n = none) ∧ Es.rawMark = X.rawMark

/-- The src block of cut `c` (`cuts[c].1` is its label in the machine code, `CutCert.cuts`' g block). -/
def cutBlock (X : CutCtx World) (c : Nat) : Nat := ((X.cert.cut.cuts.val[c]?).map (·.2.val)).getD 0

/-- The position of label `l` in `ops`: its last `Label` op's (`segprod.rs` `produce`'s `label_pos`). -/
def labelIx (ops : List beamc_core.mach.MachOp) (l : Nat) : Option Nat :=
  (List.range ops.length).reverse.find? fun i =>
    match ops[i]? with
    | some (.Label x) => decide (x.val = l)
    | _ => false

/-- **The op a cut label `l` starts at** (`produce`'s `starts`; P4, 12-22: a cut's first component is a label, not
a position): op 0 for the entry (`0`), else the label's op; the id past every label is block 0's own label, after
the prologue. -/
def labelStart (ops : List beamc_core.mach.MachOp) (l : Nat) : Nat :=
  if l = 0 then 0 else ((labelIx ops l).orElse fun _ => labelIx ops 0).getD 0

/-- The tgt position of cut `c` in the function's compiled code. -/
def cutPc (X : CutCtx World) (c : Nat) : Nat :=
  labelStart ((X.prog.funcs[X.func]?).getD []) (((X.cert.cut.cuts.val[c]?).map (·.1.val)).getD 0)

/-- **The activation's entry pins** (P3 12-16 00:45): the entry stack pointer, the `ctx` word and
the heap view the walk's valuation fixes at the cut, as `entryCsr` for the CSRs. Downstream: E2's
`PinInv` (`spEntry`), #1733 VIEW-PIN (`view`). -/
structure EntryPin where
  sp : BitVec 64
  ctx : BitVec 64
  view : BeamcProofs.Sim.HeapView

/-- **The contract of cut `c`.** -/
def CutContract (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin) (c : Nat) (σs : State World) (σt : BeamcProofs.Sim.MachEv.State World) :
    Prop :=
  c < X.cert.cut.cuts.val.length ∧
  -- positions
  σs.currentModule = X.m ∧ σs.frame.point.pc = blockPc X.f X.base (cutBlock X c) ∧
  σt.func = X.func ∧ σt.m.pc = cutPc X c ∧
  -- src-side carried facts
  BeamcProofs.Opt.Extracted.Sroa.PReach X.f (cutBlock X c, 0) ∧
  (BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σs ∧
    BeamcProofs.CertCheck.CaughtLink.CaughtIn X.f (cutBlock X c) σs) ∧
  -- the pinned heap view is below `σt`'s (VIEW-PIN): a value's representation read through it
  -- stays readable in `σt`
  pin.view.Le (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) ∧
  -- the pinned `ctx` word is the machine's
  pin.ctx = σt.proc.ctxAddr ∧
  -- every preamble run starts a coherent walk on both sides
  ∀ ar0 work work1 ar st env rd lits,
    StartRun X.f X.cert X.abi X.bifs c ar0 work work1 ar st env rd lits →
    Facts ar →
    ∃ (Zn : BeamcProofs.CertCheck.Region.Zones) (Es : Env) (Ew : WEnv) (ρ : Nat → BitVec 64)
      (φ : Nat → FlagState),
      CohAtE Zn (Reads.ofState σt.m) lits (ar, st) Ew ρ φ ∧
      -- the walk's zones are the machine's, the heap zone with every word its view reads
      BeamcProofs.CertCheck.ZonesIn.ZonesAt X.arch X.mabi X.prog σt Zn ∧
      (∀ ps : certcheck_mach.path_check.P, ps.env = env → ps.readable = rd →
        BeamcProofs.SsaSym.Ext.EnvDenote (absArena ar) Es X.f X.entry ps σs.frame.regs
          (cutBlock X c, 0)) ∧
      EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
      (ValLink ar ar Ew Es ∧ BeamcProofs.CertCheck.VnLane.VnLane Ew.valNode) ∧ Ew.csr = (fun i => some (entryCsr i)) ∧
      Ew.spEntry = pin.sp ∧ Ew.ctx = pin.ctx ∧ Ew.view = pin.view ∧
      -- the run's value meanings only grow (P1 12-15 19:07): nothing beyond the preamble yet
      (∀ i, Ew.live i → i < ar.nodes.val.length) ∧
      (∀ i, ar.nodes.val.length ≤ i → Ew.valNode i = none) ∧
      -- the run's constants: symbol words and the comparison (EFF-ENV-FIXED)
      X.syms.Of Ew

/-- `HeapView.Le` is reflexive. -/
theorem viewLe_refl (h : BeamcProofs.Sim.HeapView) : h.Le h :=
  .refl h

end BeamcProofs.CertCheck.CutWalk

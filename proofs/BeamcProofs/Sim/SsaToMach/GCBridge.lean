/-
The GC bridge: the stack map rows the collector reads cover every live tagged root of every
stopped frame (`CoversFull`), composed from

* H1 (proved, `lower_program_stackmaps` → `labelled_entry_roots`): an accepted LowerRt entry
  labelled `(b, k)` lists every GC value live across instruction `k`;
* H3 (proved, `MachLowerStackMap.map_safepoints_roots`): `map_safepoints` keeps exactly the
  rows with an `ExpectedRoot`;

and the named premises below, each owned by the front that will discharge it (README table
"GC bridge premises"). `gc_preserves_full` (`GC.lean`) then gives copying-GC preservation.
-/
import BeamcProofs.Sim.SsaToMach.GC
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Owner
import BeamcProofs.Sim.SsaToMach.MachLowerStackMap
import BeamcCore.LowerRt.Funs

namespace BeamcProofs.Sim.SsaToMach

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.Mach beamc_core
open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Loc)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)
open StackMapCheck (StackMapSound GcVal kindOf labelled_entry_roots)
open MachLowerStackMap (StackMapInputs SafepointRoots ValueRoot ExpectedRoot)
open beamc_core.abi (GcRootKind GcLocKind StackMapEntry StackMapRoot)

/-- What the pipeline produced for one function: its LowerRt output, the inputs and output of
`map_safepoints`, the selector's frame size and its safepoint owner table. -/
structure FunctionMaps where
  low : lower_rt.LowFunction
  webs : lower_rt.BsWebs
  input : StackMapInputs
  frame : U32
  maps : alloc.vec.Vec mach.MachSafepoint
  owners : List Nat

/-- The active frame is stopped at a safepoint instruction of its function: one `lower_rt` gave
a safepoint, decided by the extracted `lower_rt.instr_is_safepoint_w` on the function's own
constant table and match-context webs (those the selection used, `fns`): calls, closure creation,
sends and receives, reduction checks, heap checks, Term arithmetic slow paths and primitive
calls. `META-RT` states that beamrt collects only at such states: inside a runtime call, at a
heap check (`beamrt_gc_alloc`, `crates/beamrt/src/exports.rs:823-850`) and while suspended in a
receive (`gc::collect_at_suspend`, `crates/beamrt/src/gc.rs:1398`, `1468-1472`). A plain
reduction yield does not collect; it counts as a GC point conservatively.

Known gap (before F1): terminators are not covered (`InstrPoint` asks `k < instrs.length`). A
tail call to a builtin (`TailCallBif`) enters the runtime with its frame already popped; with no
caller below (F0) there is no root to protect, but with a saved caller below, that caller's roots
must be covered at such a state too. -/
def GcPoint {W : Type} (p : ssa.SsaProgram) (fns : ssa.SsaFunction → Option FunctionMaps)
    (s : FullMachine.State W) : Prop :=
  ∃ f base b k blk i fm, InstrPoint p s.frame.point f base b k ∧ fns f = some fm ∧
    f.blocks.val[b]? = some blk ∧ blk.instrs.val[k]? = some i ∧
    BeamcCore.LowerRt.lower_rt.instr_is_safepoint_w f fm.input.consts fm.input.webs i = ok true

/-- A program none of whose instructions is a safepoint has no GC point; the GC-point premises
then hold for want of a state to check. -/
theorem not_gcPoint_of_no_safepoint {W : Type} {p : ssa.SsaProgram}
    {fns : ssa.SsaFunction → Option FunctionMaps} {s : FullMachine.State W}
    (quiet : ∀ f base b k blk i fm, InstrPoint p s.frame.point f base b k → fns f = some fm →
      f.blocks.val[b]? = some blk → blk.instrs.val[k]? = some i →
        BeamcCore.LowerRt.lower_rt.instr_is_safepoint_w f fm.input.consts fm.input.webs i ≠ ok true) :
    ¬ GcPoint p fns s := by
  rintro ⟨f, base, b, k, blk, i, fm, at_, maps, block, instr, safepoint⟩
  exact quiet f base b k blk i fm at_ maps block instr safepoint

/-- **P-B** (Front B, V2.0 `safepoint_owners_match_spec`; V2.1 `select_safepoint_owners`):
safepoint index `i` was allocated while selecting the instruction its LowerRt entry names. -/
def P_B (low : lower_rt.LowFunction) (owners : List Nat) : Prop :=
  owners.length = low.safepoints.val.length ∧
    ∀ i (h : i < low.safepoints.val.length),
      owners[i]? = some ((low.safepoints.val[i].block.val <<< 32) ||| low.safepoints.val[i].instr.val)

/-- **P-B2** (B2 `verify_encoded`, Rust V1.7a; Lean V1.9 pending), verbatim as confirmed by B2:
for safepoint `i`, if `i` is retained and its call returns at `pc` (code-start-relative), the
row at `pc` has this function's frame size and roots equal to `maps[i].roots` up to
permutation; non-retained safepoints have no row. -/
def P_B2 (lookup : Nat → Option StackMapEntry) (retAddr : Nat → Option Nat)
    (retained : Nat → Bool) (maps : List mach.MachSafepoint) (frame : Nat) : Prop :=
  ∀ i pc (h : i < maps.length), retAddr i = some pc →
    (retained i = true → ∃ e, lookup pc = some e ∧ e.frame_size.val = frame ∧
        e.roots.val.Perm maps[i].roots.val) ∧
    (retained i = false → lookup pc = none)

/-- **P-RA-ROOTS** (Front B, V2.0 `map_safepoints_rows_rooted`): every tagged root row of an
entry denotes a boxed, non-constant, non-phantom, non-web value whose `ValueRoot` slot lies in
the frame, 8-aligned. -/
def P_RA_ROOTS (fm : FunctionMaps) : Prop :=
  ∀ i (h : i < fm.low.safepoints.val.length) (x : ssa.ValId) (cold : Bool),
    (x, GcRootKind.TaggedTerm) ∈ fm.low.safepoints.val[i].roots.val →
    mach.is_cold_safepoint fm.low.ssa fm.input.consts fm.input.webs
      (UScalar.cast .Usize fm.low.safepoints.val[i].block)
      (UScalar.cast .Usize fm.low.safepoints.val[i].instr) = ok cold →
    lower_rt.BsWebs.of fm.input.webs x = ok lower_rt.BS_WEB_NONE ∧
    fm.input.raw.val[x.val]? = some false ∧ fm.input.consts.val[x.val]? = some none ∧
    fm.input.phantom.val[x.val]? = some false ∧
    ∃ off : I32, ValueRoot fm.input cold x off ∧ 0 ≤ (IScalar.cast .I16 off).val ∧
      (IScalar.cast .I16 off).val.toNat % 8 = 0 ∧
      (IScalar.cast .I16 off).val.toNat + 8 ≤ fm.frame.val

private theorem pair_decode {a b c d : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32)
    (hd : d < 2 ^ 32) (eq : (a <<< 32) ||| b = (c <<< 32) ||| d) : a = c ∧ b = d := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hb, ← Nat.shiftLeft_add_eq_or_of_lt hd,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq] at eq
  omega

/-- The selection-side premises of the bridge, as one hypothesis: the V2 `verify_selection`
line's `SelectionRootsSound` is to establish exactly this structure (and remove `noCsr`).

* `pB` — **P-B**: safepoint `i` was allocated for the instruction its entry names;
* `pBSim` — **P-B-SIM**: a frame stopped in instruction `(b, k)` is at the call carrying a
  safepoint allocated for `(b, k)`;
* `pRaRoots` — **P-RA-ROOTS**: tagged root rows are spilled values (`P_RA_ROOTS`);
* `pRaLive` — **P-RA-LIVE** (location part; the value part is `SafepointRelFull`): a rooted
  value's frame location is its `ValueRoot` slot;
* `pRaCsr` — **P-RA-CSR**: `map_safepoints` ran without callee-saved root registers. -/
structure SelectionRoots {W : Type} (p : ssa.SsaProgram) (s : FullMachine.State W)
    (fns : ssa.SsaFunction → Option FunctionMaps) (spAt : Nat → Option (ssa.SsaFunction × Nat))
    (place : Nat → Nat → Option Loc) : Prop where
  pB : ∀ f fm, fns f = some fm → P_B fm.low fm.owners
  pBSim : ∀ d pt, callPoint s d = some pt → ∀ f base b k, InstrPoint p pt f base b k →
    ∃ i fm, spAt d = some (f, i) ∧ fns f = some fm ∧ fm.owners[i]? = some ((b <<< 32) ||| k)
  pRaRoots : ∀ f fm, fns f = some fm → P_RA_ROOTS fm
  pRaLive : ∀ d f i fm (x : ssa.ValId) cold off, spAt d = some (f, i) → fns f = some fm →
    ValueRoot fm.input cold x off →
    place d (slot (entryOf f) x) = some (.slot (IScalar.cast .I16 off).val.toNat)
  pRaCsr : ∀ f fm, fns f = some fm → fm.input.noCsr ∧
    mach.map_safepoints fm.low fm.input.target fm.input.consts fm.input.raw fm.input.phantom
      fm.input.webs fm.input.webBase fm.input.locations fm.input.saved fm.frame 0#u8 false =
      ok (.Ok fm.maps)

/-- **The GC bridge.** Every live tagged root of every stopped frame is listed, at its frame
location, by the row the collector reads for that frame. -/
theorem checked_stack_maps_full {W : Type} {p : ssa.SsaProgram} {s : FullMachine.State W}
    (fns : ssa.SsaFunction → Option FunctionMaps)
    (spAt : Nat → Option (ssa.SsaFunction × Nat))
    (frames : List StackMapEntry) (place : Nat → Nat → Option Loc)
    (lookup : Nat → Option StackMapEntry) (retAddr : ssa.SsaFunction → Nat → Option Nat)
    (retained : ssa.SsaFunction → Nat → Bool) (RA : Nat → Option Nat)
    -- H1 (proved: `lower_program_stackmaps`), with P-LOWSEM: the executed function is `low.ssa`.
    (h1 : ∀ f fm, fns f = some fm → fm.low.ssa = f ∧
      StackMapSound fm.low.ssa fm.webs fm.low.safepoints.deref)
    -- P-B, P-B-SIM, P-RA-ROOTS, P-RA-LIVE, P-RA-CSR (V2 `SelectionRootsSound`).
    (sel : SelectionRoots p s fns spAt place)
    -- P-B2 (B2 `verify_encoded`).
    (pB2 : ∀ f fm, fns f = some fm → P_B2 lookup (retAddr f) (retained f) fm.maps.val fm.frame.val)
    -- P-RA-FRAME (V2 selection simulation; retained-ness with B2's table): frame `d`'s
    -- physical return address `RA d` is the return address of its safepoint, which is retained.
    (pRaFrame : ∀ d f i, spAt d = some (f, i) → retained f i = true ∧
      ∃ pc, RA d = some pc ∧ retAddr f i = some pc)
    -- P-RGC1 (trusted runtime): the collector reads each frame's row at that frame's return
    -- address.
    (pRgc1 : ∀ d pc, RA d = some pc → frames[d]? = lookup pc) :
    CoversFull p s place frames := by
  intro d r v live
  obtain ⟨pt, regs, f, base, b, k, x, cp, _, ip, ⟨across, isTerm⟩, rEq, _⟩ := live
  obtain ⟨i, fm, sp, fmAt, own⟩ := sel.pBSim d pt cp f base b k ip
  obtain ⟨_, _, blk, atB, kLt, _⟩ := ip
  obtain ⟨ssaEq, sound⟩ := h1 f fm fmAt
  rw [ssaEq] at sound
  obtain ⟨olen, oeq⟩ := sel.pB f fm fmAt
  have iLt : i < fm.low.safepoints.val.length := by
    have := (List.getElem?_eq_some_iff.1 own).1
    omega
  have bLt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.1 atB).1
  have nbSmall := sound.1
  have smallK := sound.2.1 b blk atB
  have labels := oeq i iLt
  rw [own] at labels
  obtain ⟨lb, lk⟩ := pair_decode (by omega) (by omega)
    (fm.low.safepoints.val[i].block.hBounds) (fm.low.safepoints.val[i].instr.hBounds)
    (Option.some.inj labels)
  have hsv : fm.low.safepoints.deref.val = fm.low.safepoints.val := by simp [alloc.vec.Vec.deref]
  have iLt' : i < fm.low.safepoints.deref.val.length := by rw [hsv]; exact iLt
  have geq : fm.low.safepoints.deref.val[i] = fm.low.safepoints.val[i] := List.getElem_of_eq hsv _
  obtain ⟨rooted, _⟩ := labelled_entry_roots sound (i := i) (b := b) (k := k) iLt'
    (by rw [geq]; exact lb.symm) (by rw [geq]; exact lk.symm) atB kLt
  have xLt : x.val < f.val_types.val.length := (List.getElem?_eq_some_iff.1 isTerm).1
  have termAt : f.val_types.val[x.val] = .Term :=
    Option.some.inj ((List.getElem?_eq_getElem xLt).symm.trans isTerm)
  obtain ⟨row, rowIn, rowVal, _, rowKind⟩ :=
    rooted x.val across ⟨xLt, by rw [termAt]; rfl⟩
  have rowEq : row = (x, GcRootKind.TaggedTerm) := by
    rw [termAt] at rowKind
    have k2 : row.2 = GcRootKind.TaggedTerm := (Option.some.inj rowKind).symm
    have k1 : row.1 = x := UScalar.eq_of_val_eq rowVal
    cases row; simp_all
  rw [rowEq, geq] at rowIn
  obtain ⟨noCsr, mapped⟩ := sel.pRaCsr f fm fmAt
  obtain ⟨related, _⟩ := MachLowerStackMap.map_safepoints_roots noCsr mapped
  have mLt : i < fm.maps.val.length := by rw [← related.length_eq]; exact iLt
  have rel := List.forall₂_iff_get.1 related |>.2 i iLt mLt
  obtain ⟨_, cold, coldRun, pfx, _⟩ := rel
  obtain ⟨web, raw, nonconst, nonphantom, off, vroot, o0, o8, ofit⟩ :=
    sel.pRaRoots f fm fmAt i iLt x cold rowIn coldRun
  have inMaps : (⟨GcLocKind.StackSlot, GcRootKind.TaggedTerm, IScalar.cast .I16 off⟩ : StackMapRoot) ∈
      fm.maps.val[i].roots.val :=
    (pfx _).2 ⟨(x, GcRootKind.TaggedTerm), rowIn,
      ExpectedRoot.value (row := (x, GcRootKind.TaggedTerm)) web raw nonconst nonphantom vroot⟩
  obtain ⟨isRetained, pc, ra, ret⟩ := pRaFrame d f i sp
  have frameAt := pRgc1 d pc ra
  obtain ⟨present, _⟩ := pB2 f fm fmAt i pc mLt ret
  obtain ⟨e, lk', fsz, perm⟩ := present isRetained
  refine ⟨e, _, by rw [frameAt, lk'], by rw [rEq]; exact sel.pRaLive d f i fm x cold off sp fmAt vroot, ?_⟩
  exact tagged_spill_location o0 o8 (by rw [fsz]; exact ofit) (perm.mem_iff.2 inMaps)

/-- The interface of the V2 `verify_selection` line (`SelectionRootsSound`), checked against the
final `PhysMachFunction.safepoints` instead of going through `map_safepoints`: a frame stopped in
instruction `(b, k)` is at the call carrying safepoint `i` of its function, whose final row has,
for every tagged value live across `(b, k)`, a root decoding to that value's frame location.
(The value part — the location holds the current value — is `SafepointRelFull`.) -/
def SelectionRootsSound {W : Type} (p : ssa.SsaProgram) (s : FullMachine.State W)
    (fns : ssa.SsaFunction → Option FunctionMaps) (spAt : Nat → Option (ssa.SsaFunction × Nat))
    (place : Nat → Nat → Option Loc) : Prop :=
  ∀ d pt, callPoint s d = some pt → ∀ f base b k, InstrPoint p pt f base b k →
    ∃ i fm, spAt d = some (f, i) ∧ fns f = some fm ∧ ∃ h : i < fm.maps.val.length,
      ∀ x, TaggedAcross f b k x → ∃ root ∈ fm.maps.val[i].roots.val, ∃ l,
        taggedRootLocation fm.frame.val root = some l ∧ place d (slot (entryOf f) x) = some l

/-- The bridge from `SelectionRootsSound`, `P-B2`, `P-RA-FRAME` and `P-RGC1` alone. -/
theorem covers_full_of_selection {W : Type} {p : ssa.SsaProgram} {s : FullMachine.State W}
    {fns : ssa.SsaFunction → Option FunctionMaps} {spAt : Nat → Option (ssa.SsaFunction × Nat)}
    {frames : List StackMapEntry} {place : Nat → Nat → Option Loc}
    {lookup : Nat → Option StackMapEntry} {retAddr : ssa.SsaFunction → Nat → Option Nat}
    {retained : ssa.SsaFunction → Nat → Bool} {RA : Nat → Option Nat}
    (sel : SelectionRootsSound p s fns spAt place)
    (pB2 : ∀ f fm, fns f = some fm → P_B2 lookup (retAddr f) (retained f) fm.maps.val fm.frame.val)
    (pRaFrame : ∀ d f i, spAt d = some (f, i) → retained f i = true ∧
      ∃ pc, RA d = some pc ∧ retAddr f i = some pc)
    (pRgc1 : ∀ d pc, RA d = some pc → frames[d]? = lookup pc) :
    CoversFull p s place frames := by
  intro d r v live
  obtain ⟨pt, regs, f, base, b, k, x, cp, _, ip, ta, rEq, _⟩ := live
  obtain ⟨i, fm, sp, fmAt, hi, all⟩ := sel d pt cp f base b k ip
  obtain ⟨root, rin, l, dec, pl⟩ := all x ta
  obtain ⟨isRet, pc, ra, ret⟩ := pRaFrame d f i sp
  have frameAt := pRgc1 d pc ra
  obtain ⟨present, _⟩ := pB2 f fm fmAt i pc hi ret
  obtain ⟨e, lk, fsz, perm⟩ := present isRet
  refine ⟨e, l, by rw [frameAt, lk], by rw [rEq]; exact pl, ?_⟩
  exact List.mem_filterMap.2 ⟨root, perm.mem_iff.2 rin, by rw [fsz]; exact dec⟩

/-- **The old, unrestricted quantifier is unsatisfiable.** At a state whose active frame is at an
instruction of a function the selection gave no safepoint (`maps = []`), `SelectionRootsSound`
fails: `callPoint s 0` is the active frame itself. So the selection-side premises are stated
only at GC points (`GcPoint`); do not widen them back to every reachable state. -/
theorem selectionRootsSound_false_of_no_safepoints {W : Type} {p : ssa.SsaProgram}
    {s : FullMachine.State W} {fns : ssa.SsaFunction → Option FunctionMaps}
    {spAt : Nat → Option (ssa.SsaFunction × Nat)} {place : Nat → Nat → Option Loc}
    {f : ssa.SsaFunction} {base b k : Nat} {fm : FunctionMaps}
    (at_ : InstrPoint p s.frame.point f base b k) (maps : fns f = some fm)
    (empty : fm.maps.val = []) :
    ¬ SelectionRootsSound p s fns spAt place := by
  intro sound
  obtain ⟨i, fm', _, found, bound, _⟩ := sound 0 s.frame.point rfl f base b k at_
  rw [maps] at found
  cases found
  rw [empty] at bound
  exact Nat.not_lt_zero _ bound

end BeamcProofs.Sim.SsaToMach

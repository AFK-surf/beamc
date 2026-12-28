import BeamcProofs.Top.NarrowRawTryEdges
import BeamcProofs.Top.NarrowHandlerEdgesOk
import BeamcProofs.Top.LiftTrampolineLanding
import BeamcProofs.Top.NarrowRowsBase

/-!
# Closing `HandlerEdgesOk` from `GoodE` (`NarrowTryEdgesOk`)

Provides:
1. Core `GoodE` preservation lemmas for `emit` (when `instr_edge = ok none`), `emit_in` (on an
   `.Unreachable` block, when `instr_edge = ok none`), `new_val`, `new_block`, and `terminate_block`
   / `finish_*`.
2. `rawTryEdgeOk_of_pending`: upgrades `PendingTryEdgeOk` + handler-label `GetException` head +
   `LiftMixed.instr_successor` into `NarrowHandlerEdgesOk.RawTryEdgeOk`.
3. `handlerEdgesOk_of_raw`: applies `NarrowHandlerEdgesOk.compact_handler_edges` to obtain
   `NarrowHandlerEdge.HandlerEdgesOk`.
-/

namespace BeamcProofs.Top.NarrowTryEdgesOk

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin (Pushed PushedRow RowsOk)
open BeamcProofs.Top.NarrowRawTryEdges (TryTrampoline PendingTryEdgeOk CurUnreachable GoodE
  tryTrampoline_append tryTrampoline_set_unreachable emit_goodE exc_edge_goodE)
open BeamcProofs.Top.NarrowHandlerEdgesOk (RawTryEdgeOk compact_handler_edges)
open BeamcProofs.Top.NarrowRowsBase (HoldsN)

open BeamcProofs.Top.NarrowHandlerEdge (IsTryEdgeInstr)

/-- `FnLift.emit` with a non-`try`-edge instruction preserves `GoodE` unconditionally. -/
theorem emit_non_try_goodE {m : beam.BeamModule} (self : FnLift) (ins : ssa.SsaInstr)
    (notTry : ¬ IsTryEdgeInstr ins) :
    HoldsN (FnLift.emit self ins) (GoodE m) (GoodE m self) := by
  rintro ⟨hpend, hcur, hstk⟩ after run
  unfold FnLift.emit at run
  cases hc : self.cur with
  | none =>
    simp [hc] at run
    subst run; exact ⟨hpend, hcur, hstk⟩
  | some c =>
    simp only [hc, lift, bind_ok] at run
    obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, hsb, rfl⟩ := vidx_mut_ok _ _ _ _ idxRun
    obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    have hcast : (UScalar.cast .Usize c : Usize).val = c.val := BeamcProofs.Ssa.cast_usize c
    have hat : self.blocks.val[c.val]? = some sb := by
      have := List.getElem?_eq_getElem inside
      rwa [← hsb, hcast] at this
    have hv : v.val = sb.instrs.val ++ [ins] := BeamcProofs.Ssa.push_ok _ _ _ pushed
    have hblocks : (self.blocks.set (UScalar.cast .Usize c) { sb with instrs := v }).val =
        self.blocks.val.set c.val { sb with instrs := v } := by
      rw [alloc.vec.Vec.set_val_eq, hcast]
    obtain ⟨row', hat', hunreach⟩ := hcur c hc
    have hrowEq : row' = sb := Option.some.inj (hat'.symm.trans hat)
    subst hrowEq
    refine ⟨?_, ?_, hstk⟩
    · intro k blk atK x hx raw htry hraw
      have liftTramp : ∀ r, TryTrampoline m self r →
          TryTrampoline m { self with blocks := self.blocks.set (UScalar.cast .Usize c) { row' with instrs := v } } r :=
        fun r hr => tryTrampoline_set_unreachable hr hat hunreach hblocks rfl
      by_cases hkc : k = c.val
      · subst hkc
        have hlt : c.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp hat).1
        dsimp only at atK; rw [hblocks, List.getElem?_set_self hlt] at atK
        obtain rfl := Option.some.inj atK
        change x ∈ v.val at hx; rw [hv] at hx
        rcases List.mem_append.mp hx with old | single
        · exact liftTramp raw (hpend c.val row' hat x old raw htry hraw)
        · obtain rfl := List.mem_singleton.mp single
          exact absurd htry notTry
      · dsimp only at atK; rw [hblocks, List.getElem?_set_ne (Ne.symm hkc)] at atK
        exact liftTramp raw (hpend k blk atK x hx raw htry hraw)
    · intro c' hc'
      have hcc' : c' = c := Option.some.inj hc'.symm
      rw [hcc']
      have hlt : c.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp hat).1
      exact ⟨{ row' with instrs := v }, by dsimp only; rw [hblocks, List.getElem?_set_self hlt], hunreach⟩

/-- `FnLift.emit` with a non-edged instruction preserves `GoodE`. -/
theorem emit_none_goodE {m : beam.BeamModule} (self : FnLift) (ins : ssa.SsaInstr)
    (noEdge : ssa.verify.instr_edge ins = ok none) :
    HoldsN (FnLift.emit self ins) (GoodE m) (GoodE m self) := by
  intro hg after run
  exact emit_goodE hg (fun raw h => by rw [noEdge] at h; exact absurd (Result.ok_injective h) (by simp)) run

/-- `FnLift.emit_in` on an `.Unreachable` block with a non-edged instruction preserves `GoodE`. -/
theorem emit_in_unreach_goodE {m : beam.BeamModule} (self : FnLift) (b : U32) (ins : ssa.SsaInstr)
    (noEdge : ssa.verify.instr_edge ins = ok none)
    (unreach : ∃ row, self.blocks.val[b.val]? = some row ∧ row.term = .Unreachable) :
    HoldsN (FnLift.emit_in self b ins) (GoodE m) (GoodE m self) := by
  intro ⟨hpend, hcur, hstk⟩ after run
  obtain ⟨row, hat, hterm⟩ := unreach
  unfold FnLift.emit_in at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, hsb, rfl⟩ := vidx_mut_ok _ _ _ _ idxRun
  obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  have hcast : (UScalar.cast .Usize b : Usize).val = b.val := BeamcProofs.Ssa.cast_usize b
  have hsbEq : sb = row := by
    have := List.getElem?_eq_getElem inside
    rw [← hsb, hcast] at this
    exact Option.some.inj (this.symm.trans hat)
  subst hsbEq
  have hblocks : (self.blocks.set (UScalar.cast .Usize b) { sb with instrs := v }).val =
      self.blocks.val.set b.val { sb with instrs := v } := by
    rw [alloc.vec.Vec.set_val_eq, hcast]
  have hv : v.val = sb.instrs.val ++ [ins] := BeamcProofs.Ssa.push_ok _ _ _ pushed
  have hlt : b.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp hat).1
  refine ⟨?_, ?_, hstk⟩
  · intro k blk atK x hx raw htry hraw
    have liftTramp : ∀ r, TryTrampoline m self r →
        TryTrampoline m { self with blocks := self.blocks.set (UScalar.cast .Usize b) { sb with instrs := v } } r :=
      fun r hr => tryTrampoline_set_unreachable hr hat hterm hblocks rfl
    by_cases hkb : k = b.val
    · subst hkb
      dsimp only at atK; rw [hblocks, List.getElem?_set_self hlt] at atK
      obtain rfl := Option.some.inj atK
      change x ∈ v.val at hx; rw [hv] at hx
      rcases List.mem_append.mp hx with old | single
      · exact liftTramp raw (hpend b.val sb hat x old raw htry hraw)
      · obtain rfl := List.mem_singleton.mp single
        rw [noEdge] at hraw; exact absurd (Result.ok_injective hraw) (by simp)
    · dsimp only at atK; rw [hblocks, List.getElem?_set_ne (Ne.symm hkb)] at atK
      exact liftTramp raw (hpend k blk atK x hx raw htry hraw)
  · intro c hc
    obtain ⟨blk', hat', hunreach⟩ := hcur c hc
    by_cases hcb : c.val = b.val
    · refine ⟨{ sb with instrs := v }, ?_, hterm⟩
      dsimp only; rw [hblocks, hcb, List.getElem?_set_self hlt]
    · refine ⟨blk', ?_, hunreach⟩
      dsimp only; rw [hblocks, List.getElem?_set_ne (Ne.symm hcb), hat']

/-- `FnLift.new_val` preserves `GoodE` (leaves `blocks`, `cur`, `ssa_of`, `hstack` untouched). -/
theorem new_val_goodE {m : beam.BeamModule} (self : FnLift) (t : ssa.ValType) :
    HoldsN (FnLift.new_val self t) (fun out => GoodE m out.2) (GoodE m self) := by
  rintro ⟨hpend, hcur, hstk⟩ ⟨id, after⟩ run
  unfold FnLift.new_val at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨hpend, hcur, hstk⟩

/-- `FnLift.new_block` preserves `GoodE` (appends an empty `.Unreachable` block). -/
theorem new_block_goodE {m : beam.BeamModule} (self : FnLift)
    (fits : self.blocks.val.length < 2 ^ 32) :
    HoldsN (FnLift.new_block self) (fun out => GoodE m out.2) (GoodE m self) := by
  rintro ⟨hpend, hcur, hstk⟩ ⟨t, after⟩ run
  obtain ⟨hshape, htVal, hblocks⟩ := LiftExcEdge.new_block_row run fits
  have hssa : after.ssa_of = self.ssa_of := by
    unfold FnLift.new_block at run
    simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl
  have hcurEq : after.cur = self.cur := by
    unfold FnLift.new_block at run
    simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl
  have hstkEq : after.hstack = self.hstack := by
    unfold FnLift.new_block at run
    simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl
  have hlab : after.label_block = self.label_block := by
    unfold FnLift.new_block at run
    simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl
  refine ⟨?_, ?_, hstkEq ▸ hstk⟩
  · intro k blk atK ins hins raw htry hraw
    by_cases hlt : k < self.blocks.val.length
    · rw [hblocks, List.getElem?_append_left hlt] at atK
      exact tryTrampoline_append (hpend k blk atK ins hins raw htry hraw) hblocks hssa hlab
    · rw [hblocks, List.getElem?_append_right (Nat.le_of_not_lt hlt)] at atK
      by_cases heq : k - self.blocks.val.length = 0
      · rw [heq, List.getElem?_cons_zero] at atK
        obtain rfl := Option.some.inj atK
        simp [LiftExcEdge.newRow, alloc.vec.Vec.new] at hins
      · cases hdiff : k - self.blocks.val.length with
        | zero => exact absurd hdiff heq
        | succ n => simp [hdiff] at atK
  · intro c hc
    rw [hcurEq] at hc
    obtain ⟨blk, hat, hunreach⟩ := hcur c hc
    have hlt : c.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp hat).1
    exact ⟨blk, by rw [hblocks, List.getElem?_append_left hlt, hat], hunreach⟩

/-- `ssa.lift.terminate_block` preserves `PendingTryEdgeOk` and clears `cur` to `none` when
`cur` was `.Unreachable`. -/
theorem terminate_block_goodE {m : beam.BeamModule} (self : FnLift) (term : ssa.SsaTerm)
    (out : Slice ssa.SsaBlock × Option U32)
    (hg : GoodE m self)
    (run : ssa.lift.terminate_block self.blocks.deref self.cur term = ok out) :
    GoodE m { self with blocks := { slice := out.1 }, cur := out.2 } := by
  obtain ⟨hpend, hcur, hstk⟩ := hg
  cases hc : self.cur with
  | none =>
    simp [ssa.lift.terminate_block, hc] at run
    obtain ⟨h1, h2⟩ := Prod.mk.inj run
    have heq : ({ self with blocks := { slice := out.1 }, cur := out.2 } : FnLift) = self := by
      have hb : ({ slice := out.1 } : alloc.vec.Vec ssa.SsaBlock) = self.blocks := by
        apply alloc.vec.Vec.ext
        change out.1.val = self.blocks.val
        rw [← h1, deref_val]
      rw [hb, ← h2, ← hc]
    rw [heq]
    exact ⟨hpend, hcur, hstk⟩
  | some c =>
    obtain ⟨row, hat, hunreach⟩ := hcur c hc
    have inside : c.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp hat).1
    have insideD : c.val < self.blocks.deref.val.length := by rw [deref_val]; exact inside
    obtain ⟨actual', done, rows⟩ :=
      BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec self.blocks.deref c term insideD
    rw [hc] at run
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans run))
    rw [← h1, ← h2]
    have hblocks : ({ self with blocks := { slice := actual' }, cur := none } : FnLift).blocks.val =
        self.blocks.val.set c.val { row with term := term } := by
      change actual'.val = _
      rw [rows]
      have hrow : self.blocks.deref.val[c.val]'insideD = row :=
        Option.some.inj ((List.getElem?_eq_getElem insideD).symm.trans (by rw [deref_val]; exact hat))
      rw [hrow]
      simp only [deref_val]
    refine ⟨?_, (fun _ h => nomatch h), hstk⟩
    intro k blk atK ins hins raw htry hraw
    have liftTramp : ∀ r, TryTrampoline m self r →
        TryTrampoline m { self with blocks := { slice := actual' }, cur := none } r :=
      fun r hr => tryTrampoline_set_unreachable hr hat hunreach hblocks rfl
    by_cases hkc : k = c.val
    · subst hkc
      change actual'.val[c.val]? = some blk at atK
      rw [show actual'.val = self.blocks.val.set c.val { row with term := term } from hblocks,
          List.getElem?_set_self inside] at atK
      obtain rfl := Option.some.inj atK
      exact liftTramp raw (hpend c.val row hat ins hins raw htry hraw)
    · change actual'.val[k]? = some blk at atK
      rw [show actual'.val = self.blocks.val.set c.val { row with term := term } from hblocks,
          List.getElem?_set_ne (Ne.symm hkc)] at atK
      exact liftTramp raw (hpend k blk atK ins hins raw htry hraw)

/-- Upgrade `PendingTryEdgeOk` into `RawTryEdgeOk` using:
- `head`: every `try` handler label block `ssa_of[b] = some dst` (`dst ≠ NONE`) starts with
  `.Prim d .GetException (Vec.new ValId) none`.
- `fits`: instruction edge count + terminator successor count fits in `Usize.max` (so
  `LiftMixed.instr_successor` proves `Successor source k raw.val`). -/
theorem rawTryEdgeOk_of_pending {m : beam.BeamModule} {s : FnLift}
    (pending : PendingTryEdgeOk m s)
    (head : ∀ (lab : U32) (b : Usize) (dst : ssa.BlockId),
      Pushed m lab false →
      LiftHandlerAnalysis.LabelBlock s lab b →
      s.ssa_of.val[b.val]? = some dst →
      dst ≠ BeamcCore.Lift.ssa.program.NONE →
      ∃ (land : ssa.SsaBlock) (d : alloc.vec.Vec ssa.ValId) (rest : List ssa.SsaInstr),
        s.blocks.val[dst.val]? = some land ∧
        land.instrs.val = .Prim d .GetException (alloc.vec.Vec.new ssa.ValId) none :: rest)
    (fits : ∀ (k : Nat) (blk : ssa.SsaBlock), s.blocks.val[k]? = some blk →
      BeamcProofs.Opt.Extracted.LiftReachability.Reachable s.blocks k →
      ∃ ts : alloc.vec.Vec (ssa.BlockId × Usize),
        ssa.verify.term_succs blk.term (alloc.vec.Vec.new (ssa.BlockId × Usize)) = ok ts ∧
        (blk.instrs.val.filter BeamcProofs.Sim.BeamToSsa.LiftMixed.hasEdge).length + ts.val.length ≤ Usize.max) :
    RawTryEdgeOk s.blocks := by
  intro k blk atK hreach ins hins raw htry hraw
  obtain ⟨tramp, dst, args, b, lab, hp, hlb, hdst, hne, htramp, hpar, hinsT, hterm⟩ :=
    pending k blk atK ins hins raw htry hraw
  obtain ⟨land, d, rest, hland, hlandInstrs⟩ := head lab b dst hp hlb hdst hne
  obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hins
  obtain ⟨ts, tsRun, cap⟩ := fits k blk atK hreach
  have hsucc := BeamcProofs.Sim.BeamToSsa.LiftMixed.instr_successor atK tsRun cap hidx hraw
  exact ⟨tramp, land, dst, args, d, rest, hsucc, htramp, hpar, hinsT, hterm, hland, hlandInstrs⟩

/-- Apply `NarrowHandlerEdgesOk.compact_handler_edges` to obtain `HandlerEdgesOk`. -/
theorem handlerEdgesOk_of_raw {f : ssa.SsaFunction} {source : alloc.vec.Vec ssa.SsaBlock}
    (fits : source.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok f.blocks))
    (rawOk : RawTryEdgeOk source) :
    NarrowHandlerEdge.HandlerEdgesOk f :=
  compact_handler_edges fits run rawOk

end BeamcProofs.Top.NarrowTryEdgesOk

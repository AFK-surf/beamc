import BeamcProofs.Top.NarrowTryLabelRow
import BeamcProofs.Top.NarrowRowsBase
import BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin

/-!
# Pre-compaction `RawTryEdgeOk` for `try`-admitted narrow certified builds

Tracks `PendingTryEdgeOk` across `FnLift`: every instruction exception edge `raw` points to an
empty `try` trampoline jumping to `ssa_of[b] = some dst` (`dst ≠ NONE`) where `b` is the block
of a `try` handler label (`Pushed m lab false`).

After `lift_all` finishes, combining `PendingTryEdgeOk` with
`NarrowTryLabelRow.label_try_case_immediate_of_narrow` and `LiftExcEdge.try_case_row` upgrades
every pending edge to `NarrowHandlerEdgesOk.RawTryEdgeOk`, and
`NarrowHandlerEdgesOk.compact_handler_edges` yields `NarrowHandlerEdge.HandlerEdgesOk`.
-/

namespace BeamcProofs.Top.NarrowRawTryEdges

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin (Pushed PushedRow RowsOk)

/-- A `try` trampoline block in `s.blocks`: empty params/instrs, `Jump dst args` where `dst` is
the SSA block of a `try` handler label (`isCatch = false`). -/
def TryTrampoline (m : beam.BeamModule) (s : FnLift) (raw : ssa.BlockId) : Prop :=
  ∃ (tramp : ssa.SsaBlock) (dst : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId)
    (b : Usize) (lab : U32),
    Pushed m lab false ∧
    LiftHandlerAnalysis.LabelBlock s lab b ∧
    s.ssa_of.val[b.val]? = some dst ∧
    dst ≠ BeamcCore.Lift.ssa.program.NONE ∧
    s.blocks.val[raw.val]? = some tramp ∧
    tramp.params.val = [] ∧
    tramp.instrs.val = [] ∧
    tramp.term = .Jump dst args

open BeamcProofs.Top.NarrowHandlerEdge (IsTryEdgeInstr)

/-- Every `try`-edge instruction's exception edge `raw` in `s.blocks` points to a `TryTrampoline`. -/
def PendingTryEdgeOk (m : beam.BeamModule) (s : FnLift) : Prop :=
  ∀ (k : Nat) (blk : ssa.SsaBlock), s.blocks.val[k]? = some blk →
    ∀ ins ∈ blk.instrs.val, ∀ raw : ssa.BlockId,
      IsTryEdgeInstr ins →
      ssa.verify.instr_edge ins = ok (some raw) →
      TryTrampoline m s raw

/-- Any live cursor `s.cur = some c` points to a block whose terminator is still `.Unreachable`
(hence never aliases any `TryTrampoline`, whose terminator is `.Jump`). -/
def CurUnreachable (s : FnLift) : Prop :=
  ∀ c : U32, s.cur = some c →
    ∃ blk : ssa.SsaBlock, s.blocks.val[c.val]? = some blk ∧ blk.term = .Unreachable

/-- Combined pre-compaction handler-edge invariant across `FnLift`. -/
def GoodE (m : beam.BeamModule) (s : FnLift) : Prop :=
  PendingTryEdgeOk m s ∧ CurUnreachable s ∧ RowsOk (PushedRow m) s.hstack

/-- `TryTrampoline` is preserved when `blocks` grows by appending a fresh block and `ssa_of` is
unchanged. -/
theorem tryTrampoline_append {m : beam.BeamModule} {s s' : FnLift} {row : ssa.SsaBlock}
    {raw : ssa.BlockId}
    (h : TryTrampoline m s raw)
    (hblocks : s'.blocks.val = s.blocks.val ++ [row])
    (hssa : s'.ssa_of = s.ssa_of)
    (hlab : s'.label_block = s.label_block := by rfl) :
    TryTrampoline m s' raw := by
  obtain ⟨tramp, dst, args, b, lab, hp, hlb, hdst, hne, htramp, hpar, hins, hterm⟩ := h
  have hlt : raw.val < s.blocks.val.length := (List.getElem?_eq_some_iff.mp htramp).1
  refine ⟨tramp, dst, args, b, lab, hp, ?_, hssa ▸ hdst, hne, ?_, hpar, hins, hterm⟩
  · simpa only [LiftHandlerAnalysis.LabelBlock, hlab] using hlb
  · rw [hblocks, List.getElem?_append_left hlt, htramp]

/-- `TryTrampoline` is preserved when modifying any block `c` whose terminator is `.Unreachable`
(since a trampoline's terminator is `.Jump`). -/
theorem tryTrampoline_set_unreachable {m : beam.BeamModule} {s s' : FnLift}
    {c : Nat} {old next : ssa.SsaBlock} {raw : ssa.BlockId}
    (h : TryTrampoline m s raw)
    (hat : s.blocks.val[c]? = some old)
    (hunreach : old.term = .Unreachable)
    (hblocks : s'.blocks.val = s.blocks.val.set c next)
    (hssa : s'.ssa_of = s.ssa_of)
    (hlab : s'.label_block = s.label_block := by rfl) :
    TryTrampoline m s' raw := by
  obtain ⟨tramp, dst, args, b, lab, hp, hlb, hdst, hne, htramp, hpar, hins, hterm⟩ := h
  have hneIdx : c ≠ raw.val := by
    intro heq; subst heq
    rw [hat] at htramp; obtain rfl := Option.some.inj htramp
    rw [hunreach] at hterm; cases hterm
  refine ⟨tramp, dst, args, b, lab, hp, ?_, hssa ▸ hdst, hne, ?_, hpar, hins, hterm⟩
  · simpa only [LiftHandlerAnalysis.LabelBlock, hlab] using hlb
  · rw [hblocks, List.getElem?_set_ne hneIdx, htramp]

/-- `PendingTryEdgeOk` is preserved when appending `ins` (whose edge, if any, is a `TryTrampoline`)
to the open block `s.cur`. -/
theorem pending_emit_at_cur {m : beam.BeamModule} {s s' : FnLift}
    {c : U32} {row : ssa.SsaBlock} {v : alloc.vec.Vec ssa.SsaInstr} {ins : ssa.SsaInstr}
    (hpend : PendingTryEdgeOk m s)
    (hcur : CurUnreachable s)
    (hc : s.cur = some c)
    (hat : s.blocks.val[c.val]? = some row)
    (hpush : v.val = row.instrs.val ++ [ins])
    (hblocks : s'.blocks.val = s.blocks.val.set c.val { row with instrs := v })
    (hssa : s'.ssa_of = s.ssa_of)
    (hedge : ∀ raw, ssa.verify.instr_edge ins = ok (some raw) → TryTrampoline m s raw)
    (hlab : s'.label_block = s.label_block := by rfl) :
    PendingTryEdgeOk m s' := by
  obtain ⟨row', hat', hunreach⟩ := hcur c hc
  have hrowEq : row' = row := Option.some.inj (hat'.symm.trans hat)
  subst hrowEq
  intro k blk atK x hx raw htry hraw
  have liftTramp : ∀ r, TryTrampoline m s r → TryTrampoline m s' r :=
    fun r hr => tryTrampoline_set_unreachable hr hat hunreach hblocks hssa hlab
  by_cases hkc : k = c.val
  · subst hkc
    have hlt : c.val < s.blocks.val.length := (List.getElem?_eq_some_iff.mp hat).1
    rw [hblocks, List.getElem?_set_self hlt] at atK
    obtain rfl := Option.some.inj atK
    change x ∈ v.val at hx
    rw [hpush] at hx
    rcases List.mem_append.mp hx with old | single
    · exact liftTramp raw (hpend c.val row' hat x old raw htry hraw)
    · obtain rfl := List.mem_singleton.mp single
      exact liftTramp raw (hedge raw hraw)
  · rw [hblocks, List.getElem?_set_ne (Ne.symm hkc)] at atK
    exact liftTramp raw (hpend k blk atK x hx raw htry hraw)

/-- `GoodE` is preserved by `FnLift.emit` when the emitted instruction's edge (if any) is already
a `TryTrampoline` in `self`. -/
theorem emit_goodE {m : beam.BeamModule} {self after : FnLift} {ins : ssa.SsaInstr}
    (hg : GoodE m self)
    (hedge : ∀ raw, ssa.verify.instr_edge ins = ok (some raw) → TryTrampoline m self raw)
    (run : FnLift.emit self ins = ok after) :
    GoodE m after := by
  obtain ⟨hpend, hcur, hstk⟩ := hg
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
    refine ⟨?_, ?_, hstk⟩
    · exact pending_emit_at_cur hpend hcur hc hat hv hblocks rfl hedge
    · intro c' hc'
      have hcc' : c' = c := Option.some.inj hc'.symm
      rw [hcc']
      obtain ⟨blk', hat', hunreach⟩ := hcur c hc
      have hlt : c.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp hat').1
      refine ⟨{ sb with instrs := v }, ?_, ?_⟩
      · dsimp only; rw [hblocks, List.getElem?_set_self hlt]
      · have heq : sb = blk' := Option.some.inj (hat.symm.trans hat')
        dsimp only; rw [heq, hunreach]

/-- `FnLift.exc_edge` on a `Certified` module preserves `GoodE` and guarantees that any returned
`some e` is a `TryTrampoline` in `after`. -/
theorem exc_edge_goodE {state after : FnLift} {input : LiftInput} {index : Usize}
    {res : Option ssa.BlockId}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (fits : state.blocks.val.length < 2 ^ 32)
    (hg : GoodE input.m state)
    (run : FnLift.exc_edge state input index = ok (.Ok res, after)) :
    GoodE input.m after ∧ (∀ e, res = some e → TryTrampoline input.m after e) := by
  obtain ⟨hpend, hcur, hstk⟩ := hg
  cases res with
  | none =>
    cases he : state.hstack.val with
    | nil =>
      have h := LiftF0Rows.exc_edge_empty state input index he
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (h.symm.trans run))
      exact ⟨⟨hpend, hcur, hstk⟩, fun _ h => by cases h⟩
    | cons hd tl =>
      exfalso
      -- When hstack is non-empty, `exc_edge` returns `Ok (some e)` or `Err _`
      unfold FnLift.exc_edge at run
      simp only [alloc.vec.Vec.is_empty, bind_ok] at run
      have hne : decide (state.hstack.length = 0) = false := by
        simp [alloc.vec.Vec.length, he]
      rw [hne] at run
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨y_none, lab, is_catch⟩, idxNone, run⟩ := (bind_eq_ok _ _ _).mp run
      have hmemNone : (y_none, lab, is_catch) ∈ state.hstack.val := by
        obtain ⟨inside, heq⟩ := vidx_ok _ _ _ idxNone
        rw [heq]; exact List.getElem_mem inside
      have isFalseNone : is_catch = false :=
        NarrowHandlerBridge.pushed_not_catch code (hstk _ hmemNone)
      simp only [uncurry_apply_pair, isFalseNone, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨⟨r, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok] at run
  | some e =>
    obtain ⟨_, lab, b, dst, args, row, hp, hbol, hdst, hne, heVal, hcurEq, hssaEq, hstkEq,
      hblocksEq, hrowInstrs, hrowTerm⟩ :=
      NarrowHandlerBridge.exc_edge_try_trampoline code hstk run fits
    have hlb : LiftHandlerAnalysis.LabelBlock state lab b :=
      (LiftHandlerAnalysis.block_of_label_ok hbol).1
    have htrampAt : after.blocks.val[e.val]? = some row := by
      rw [hblocksEq, heVal, List.getElem?_append_right (le_refl _)]
      simp
    have htrampParamsAndLabel : row.params.val = [] ∧ after.label_block = state.label_block := by
      unfold FnLift.exc_edge at run
      simp only [alloc.vec.Vec.is_empty, bind_ok] at run
      split at run
      · cases (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective run)).1)
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨y_unused, lab', isCatch⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have hmem : (y_unused, lab', isCatch) ∈ state.hstack.val := by
        obtain ⟨inside, heq⟩ := vidx_ok _ _ _ idxRun
        rw [heq]; exact List.getElem_mem inside
      have isFalse : isCatch = false :=
        NarrowHandlerBridge.pushed_not_catch code (hstk _ hmem)
      simp only [uncurry_apply_pair, isFalse, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨⟨resT, afterT⟩, trRun, run⟩ := (bind_eq_ok _ _ _).mp run
      unfold FnLift.trampoline at trRun
      obtain ⟨rB, _, trRun⟩ := (bind_eq_ok _ _ _).mp trRun
      cases rB with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at trRun
        obtain ⟨rfl, rfl⟩ := trRun
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run
      | Ok ea =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at trRun
        obtain ⟨⟨t, s1⟩, blkRun, trRun⟩ := (bind_eq_ok _ _ _).mp trRun
        obtain ⟨hs1Eq, htVal, hs1Blks⟩ := LiftExcEdge.new_block_row blkRun fits
        obtain ⟨w, castRun, trRun⟩ := (bind_eq_ok _ _ _).mp trRun
        have hwEq : w = UScalar.cast .Usize t := by
          simp only [lift] at castRun
          exact (Result.ok_injective castRun).symm
        subst hwEq
        obtain ⟨⟨sb, back⟩, idxRunT, trRun⟩ := (bind_eq_ok _ _ _).mp trRun
        obtain ⟨insideT, hsbT, hbackT⟩ := vidx_mut_ok _ _ _ _ idxRunT
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective trRun)
        simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨_, rfl⟩ := run
        have htCast : (UScalar.cast .Usize t : Usize).val = state.blocks.val.length := by
          rw [BeamcProofs.Ssa.cast_usize, htVal]
        have hsbAt : s1.blocks.val[state.blocks.val.length]? = some sb := by
          rw [hsbT, ← htCast]; exact List.getElem?_eq_getElem insideT
        rw [hs1Blks, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hsbAt
        have hsbEq : sb = LiftExcEdge.newRow t := (Option.some.inj hsbAt).symm
        have hrowAt' : (back { sb with term := ssa.SsaTerm.Jump ea.1 ea.2 }).val[state.blocks.val.length]? =
            some { sb with term := ssa.SsaTerm.Jump ea.1 ea.2 } := by
          rw [hbackT, alloc.vec.Vec.set_val_eq, htCast, List.getElem?_set_self (by rw [hs1Blks]; simp)]
        have heqRow : row = { sb with term := ssa.SsaTerm.Jump ea.1 ea.2 } := by
          rw [heVal] at htrampAt
          exact Option.some.inj (htrampAt.symm.trans hrowAt')
        refine ⟨?_, ?_⟩
        · rw [heqRow, hsbEq]; simp [LiftExcEdge.newRow, alloc.vec.Vec.new]
        · change s1.label_block = state.label_block; rw [hs1Eq]
    have htrampParams : row.params.val = [] := htrampParamsAndLabel.1
    have hlbEq : after.label_block = state.label_block := htrampParamsAndLabel.2
    have heTramp : TryTrampoline input.m after e :=
      ⟨row, dst, args, b, lab, hp, by simpa only [LiftHandlerAnalysis.LabelBlock, hlbEq] using hlb,
       hssaEq ▸ hdst, hne, htrampAt, htrampParams, hrowInstrs, hrowTerm⟩
    refine ⟨⟨?_, ?_, hstkEq ▸ hstk⟩, fun e' he' => (Option.some.inj he') ▸ heTramp⟩
    · intro k blk atK ins hins raw htry hraw
      by_cases hke : k = e.val
      · subst hke
        rw [htrampAt] at atK; obtain rfl := Option.some.inj atK
        rw [hrowInstrs] at hins; cases hins
      · have hlt : k < state.blocks.val.length := by
          have := (List.getElem?_eq_some_iff.mp atK).1
          rw [hblocksEq, List.length_append, List.length_singleton] at this
          omega
        rw [hblocksEq, List.getElem?_append_left hlt] at atK
        exact tryTrampoline_append (hpend k blk atK ins hins raw htry hraw) hblocksEq hssaEq hlbEq
    · intro c hc
      rw [hcurEq] at hc
      obtain ⟨blk, hat, hunreach⟩ := hcur c hc
      have hlt : c.val < state.blocks.val.length := (List.getElem?_eq_some_iff.mp hat).1
      exact ⟨blk, by rw [hblocksEq, List.getElem?_append_left hlt, hat], hunreach⟩

end BeamcProofs.Top.NarrowRawTryEdges

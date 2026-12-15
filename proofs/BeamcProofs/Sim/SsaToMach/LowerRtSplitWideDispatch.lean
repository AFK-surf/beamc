/-
L1 (stage 101, Route B): every chunk `split_chunks_ok` accepts, translated, is a chain site.

The three kinds (map update, record update, two-pass map lookup) give translated rows, the wide row
(the translation of the original instruction) at `Pad.wideAt`, the chain contract, a common
failure target, and fresh slots that are slots of values at or above the first fresh value `n0`.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideAssembleMG
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWidePad

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Dispatch

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open Kinds Chain Xlate Assemble AssembleMG MapGet

variable {World : Type}

/-- What the program-level simulation needs of one split instruction. -/
structure ChainOut (runtime : Runtime World) (m : Nat) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (link : Link) (n0 : Nat) (orig : ssa.SsaInstr) (rows : List ssa.SsaInstr) where
  prows : List PrimBlock
  wide : PrimBlock
  fresh : Nat → Prop
  translated : rows.mapM (fun r => instr f base entry r link) = some (prows.map Block.prim)
  wideTranslated : instr f base entry orig link = some (.prim wide)
  length : prows.length = rows.length
  contract : Contract runtime m prows (Pad.wideAt orig rows.length) wide fresh
  rowsFail : ∀ i (h : i < prows.length), prows[i].failBlock = wide.failBlock
  freshSlots : ∀ r, fresh r → ∃ v : ssa.ValId, r = slot entry v ∧ n0 ≤ v.val

/-- The facts of the original instruction the chain needs: its operands and destinations are
values below `n0`, its destinations are distinct and not among its operands. -/
structure OrigFacts (orig : ssa.SsaInstr) (n0 : Nat) : Prop where
  below : ∀ v ∈ instrDests orig ++ instrOperands orig, v.val < n0
  dstsNodup : (instrDests orig).Nodup
  notDst : ∀ v ∈ instrOperands orig, v ∉ instrDests orig

/-- **The dispatch.** -/
theorem chainOut_of {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {ins : ssa.SsaInstr} {rows : Slice ssa.SsaInstr} {n0 : Usize} {types : Slice ssa.ValType}
    (h : lower_rt.split_chunks_ok ins rows n0 types = ok true)
    (facts : OrigFacts ins n0.val)
    (exit : ∀ fail, instrFailBlock ins = fail → ∃ fb, continuation f base fail = some fb)
    (runtime : Runtime World) (m : Nat) :
    Nonempty (ChainOut runtime m f base entry link n0.val ins rows.val) := by
  obtain ⟨dsts, op, args, fail, rfl, kinds⟩ := Check.split_chunks_ok_cases h
  obtain ⟨fb, hfb⟩ := exit fail (by simp [instrFailBlock])
  have below : ∀ v ∈ args.val, v.val < n0.val := fun v hv =>
    facts.below v (by simp [instrDests, instrOperands, hv])
  have dbelow : ∀ v ∈ dsts.val, v.val < n0.val := fun v hv =>
    facts.below v (by simp [instrDests, instrOperands, hv])
  rcases kinds with ⟨kind, hk, nz, hc⟩ | ⟨size, idxs, inplace, rfl, hc⟩ | ⟨rfl, hc⟩
  · obtain ⟨c, p, tr, wtr, ck, wf, -, fresh, con⟩ :=
      mapPut_contract (entry := entry) (link := link) hk nz hc hfb below dbelow runtime m
    have notMG : op ≠ .MapGetElements := by
      rcases Check.map_put_kind_ok hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | z <;> first | (simp; done) | omega
    refine ⟨⟨c.rows, c.wide p, fun r => r ∈ c.temps, tr, wtr, by rw [Chain1.rows_length, ck], ?_, ?_, fresh⟩⟩
    · have : Pad.wideAt (.Prim dsts op args fail) rows.val.length = c.k - 1 := by
        unfold Pad.wideAt; split
        · rename_i e; cases e; exact absurd rfl notMG
        · rw [ck]
      rw [this]; exact con
    · intro i hi
      rw [Chain1.rows_getElem c hi]; rfl
  · obtain ⟨c, p, tr, wtr, ck, wf, -, fresh, con⟩ :=
      updateRecord_contract (entry := entry) (link := link) (inplace := inplace) hc hfb below dbelow runtime m
    refine ⟨⟨c.rows, c.wide p, fun r => r ∈ c.temps, tr, wtr, by rw [Chain1.rows_length, ck], ?_, ?_, fresh⟩⟩
    · have : Pad.wideAt (.Prim dsts (.UpdateRecord size idxs inplace) args fail) rows.val.length = c.k - 1 := by
        simp [Pad.wideAt, ck]
      rw [this]; exact con
    · intro i hi
      rw [Chain1.rows_getElem c hi]; rfl
  · have nodup : dsts.val.Nodup := by simpa [instrDests] using facts.dstsNodup
    have notDst : ∀ v ∈ args.val, v ∉ dsts.val := by
      intro v hv; simpa [instrDests, instrOperands] using facts.notDst v (by simp [instrOperands, hv])
    obtain ⟨c, tr, wtr, crl, wf, cL, fresh, con⟩ :=
      mapGet_contract (entry := entry) (link := link) hc hfb below dbelow nodup notDst runtime m
    refine ⟨⟨c.rows, c.wide, c.fresh, tr, wtr, crl, ?_, ?_, fresh⟩⟩
    · have : Pad.wideAt (.Prim dsts .MapGetElements args fail) rows.val.length = c.L := by
        simp [Pad.wideAt, cL]
      rw [this]; exact con
    · intro i hi
      rw [MGChain.rows_getElem hi]; rfl

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Dispatch

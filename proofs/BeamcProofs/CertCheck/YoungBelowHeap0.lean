import BeamcProofs.CertCheck.AllocAbove
import BeamcProofs.CertCheck.ZonesOf

/-!
# `YOUNG-BELOW-HEAP0`: the young generation starts at or below the epoch's allocation base

W-ALLOC-SOUND's exit (`heapView_alloc_region`) needs `s.proc.youngLo ≤ ρ heap0` for the walk's
`heap0` (the heap register's node at the epoch's opening, `apply_gc`) whenever it is set. A
collection moves `youngLo` and always opens a new epoch (`apply_gc` re-reads `heap0`; a barrier's
`new_epoch` sets it to `NONE`), so the fact is per epoch: at the opening the allocation zone starts
at the heap top, which `Separated` puts at or above `youngLo`, and inside the epoch `youngLo` does
not move. The walk carries it as `AllocAbove` on the epoch's zones (`CertCheck/AllocAbove.lean`).

* `allocAbove_zonesOf`: the machine's zones at an opening with heap top `top` (`zonesOf`) satisfy
  it, by `allocZ` (`top ≤ a`) and `youngLo ≤ top` (the Gc step's `allocAbove'`).
-/

namespace BeamcProofs.CertCheck.YoungBelowHeap0

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Region
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type}

/-- **At an opening** the machine's zones (`zonesOf` with heap top `top`, `youngLo ≤ top`) lie
above `youngLo`. -/
theorem allocAbove_zonesOf (arch : Arch) (abi : Abi) (prog : Prog) (s : State W)
    (sep : Separated arch abi s) (osep : OffSeparated abi prog s) (top : Nat)
    (htop : s.proc.youngLo.toNat ≤ top) (htop2 : top ≤ (ctxWord abi s .heapLimit).toNat)
    (st : certcheck_mach.MState) :
    AllocAbove (BeamcProofs.CertCheck.ZonesOf.zonesOf arch abi prog s sep osep top htop htop2)
      s.proc.youngLo.toNat st := by
  rintro - - a w ⟨-, h, h2⟩
  exact ⟨le_trans htop h, lt_of_le_of_lt h2 (BitVec.isLt _)⟩

/-- **`youngKeep`, the machine half**: an edge that runs no collecting row keeps `youngLo` (every
compiled edge only moves `m`, `func`, `frames`, `entered` or `outcome`; a non-collecting runtime
row keeps it by `RowSat`). A walk step that is neither a `Gc` step nor a barrier runs only such
edges, so the hop's `youngKeep` is this lemma along the hop's edges. -/
theorem youngLo_keep {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime} {s s' : State W} {tr}
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (hnc : ∀ c, tbl.calleeAt prog s.func s.m.pc = some c → (tbl.row c).collects = false) :
    s'.proc.youngLo = s.proc.youngLo := by
  cases h with
  | rtCall _ hc _ hr =>
    have hif := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [if_neg (by rw [hnc _ hc]; decide)] at hif
    exact hif.2.1
  | _ => rfl

/-- `youngLo_keep` along a run of edges that run no collecting row. -/
theorem youngLo_keep_star {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime} {s s' : State W}
    (h : Relation.ReflTransGen (fun a b => ∃ tr, MachEvStep arch abi prog tbl runtime a tr b ∧
      ∀ c, tbl.calleeAt prog a.func a.m.pc = some c → (tbl.row c).collects = false) s s') :
    s'.proc.youngLo = s.proc.youngLo := by
  induction h with
  | refl => rfl
  | tail _ hab ih =>
    obtain ⟨tr, hs, hnc⟩ := hab
    rw [youngLo_keep hs hnc, ih]

end BeamcProofs.CertCheck.YoungBelowHeap0

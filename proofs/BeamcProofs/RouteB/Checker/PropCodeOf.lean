import BeamcProofs.RouteB.Checker.CallChecks
import BeamcProofs.RouteB.Checker.RetSiteOf
import BeamcProofs.Top.CutCallProp

/-!
# The code an exception goes through, from the producer's checks (RAISE-PROP-CODE, CALL-PROP-CHECK, P4)

`CutUnwind.PropCode` of the ops the machine runs from where an exception shows to the function's `Ret`, at the three
places it starts:

* after a `CallRt Raise` (`raise_jmp`, `jmp_code`): the producer took the call, so its next op jumps to the propagation
  block (`raise_leaves`, `ERR_RAISE_TAIL`);
* after a call with its check (`check_code`): `CheckAt`'s `CmpRI`, `Jcc Eq` and block. `check_val`: the check of a
  direct call is against `0` for the packed resolver and against the non-value for every other callee, a `CallInd`'s
  against the non-value (`check_val_ind`); `fold_code`: the code after any check;
* after a direct builtin call whose answer is returned as it is (`tail_code`).

`block_of` is the block itself. A label's position in the producer's table is where the code binds it only for a label
the code binds: the table's last entry is block 0's label under a fresh id. So `CodeFacts.jump` is asked of the code
(reason 106), as is `CodeFacts.exit` (reason 61). `Top/CutPropCode.lean` has them of an accepted program.

Each code is at most three ops longer than the function's.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.PropCodeOf

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodSound (NCL prop_block_spec imm_cast_bv)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.CallChecks (tailPcs propCode_tail tailPcs_length)
open BeamcProofs.RouteB.Checker.CutUnwind (Loads PopsOnce PropCode PropOp)
open BeamcProofs.RouteB.Checker.CutUnwindEntry (BlockOp foldPcs foldPcs_length propCode_fold)
open BeamcProofs.RouteB.Checker.RetSiteOf (CheckAt packed_ok)
open BeamcProofs.Ssa (bind_eq_ok add1_ok vidx_ok)
open BeamcProofs.Sim
open BeamcProofs.Top.CutCallProp (Leaves)

/-- What the codes are read with in function `g`: the producer's label table is the scan's, labels are below the label
count and bound once, every jump's label is bound, `cret` is the return register, and a `FrameExit` pops the frame. -/
structure CodeFacts (arch : MachEv.Arch) (prog : MachEv.Prog) (g : Nat) (p : mach_verify.segprod.Prod)
    (mf : BeamcCore.Mach.mach.PhysMachFunction) : Prop where
  lp : LP mf p.label_pos
  below : LabelsBelow mf
  uniq : BeamcProofs.Sim.F0.LabelsUnique mf.ops.val
  cret : p.ri.cret.val = arch.retReg
  exit : ∀ (k : Nat) (f : U32), mf.ops.val[k]? = some (.FrameExit f) → f.val = prog.frameSize g ∧ f.val ≠ 0
  jump : ∀ (k : Nat) (l : U32), (mf.ops.val[k]? = some (.Jmp l) ∨ ∃ c, mf.ops.val[k]? = some (.Jcc c l)) →
    ∃ j : Nat, LabelAt mf.ops.val l j

theorem nv_bv : (abi.TERM_THE_NON_VALUE : U64).bv = MachEv.theNonValue := by
  unfold abi.TERM_THE_NON_VALUE
  rfl

section
variable {arch : MachEv.Arch} {prog : MachEv.Prog} {g : Nat} {p : mach_verify.segprod.Prod}
  {mf : BeamcCore.Mach.mach.PhysMachFunction}

/-- **The propagation block** at a label the code binds: block ops up to a `Ret`, the non-value's load among them. -/
theorem block_of (F : CodeFacts arch prog g p mf) {l : U32} (bound : ∃ j : Nat, LabelAt mf.ops.val l j)
    (h : mach_verify.segprod.prop_block p mf l = ok true) :
    ∃ a i2 : Nat, LabelAt mf.ops.val l a ∧ a ≤ i2 ∧ mf.ops.val[i2]? = some .Ret ∧
      (∀ j, a ≤ j → j < i2 → ∃ op, mf.ops.val[j]? = some op ∧ BlockOp arch prog g op) ∧
      PopsOnce mf.ops.val a i2 ∧
      ∃ m d imm, a ≤ m ∧ m ≤ i2 ∧ mf.ops.val[m]? = some (.MovRI d imm) := by
  obtain ⟨x, hx, hne, i0, i2, h0, h2, hmov, n0, hret, fr⟩ := prop_block_spec h
  have e : labelAt p l = x.val := by
    unfold labelAt
    rw [hx]
  have hat : LabelAt mf.ops.val l x.val := by
    have h1 := labelPosOK_of_lp F.lp F.below l (by
      rw [e]
      exact fun h' => hne (UScalar.eq_of_val_eq h')) bound
    rw [e] at h1
    exact h1
  have lab : ∀ {a b : Nat}, NCL p mf a b → ∀ j, a < j → j < b →
      ∃ op, mf.ops.val[j]? = some op ∧ BlockOp arch prog g op := by
    intro a b n j ha hb
    obtain ⟨y, hy, -⟩ := n j ha hb
    exact ⟨_, hy, .inl ⟨y, rfl⟩⟩
  -- the only `FrameExit` is the block's own
  have at_ : ∀ {a b : Nat}, NCL p mf a b → ∀ j, a < j → j < b → ∀ f, mf.ops.val[j]? ≠ some (.FrameExit f) := by
    intro a b n j ha hb f h
    obtain ⟨y, hy, -⟩ := n j ha hb
    rw [hy] at h
    cases h
  have low : ∀ j, x.val ≤ j → j ≤ i0 → ∀ f, mf.ops.val[j]? ≠ some (.FrameExit f) := by
    intro j h1 h2 f h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · have h3 : mf.ops.val[x.val]? = some (.Label l) := hat
      rw [h3] at h
      cases h
    rcases Nat.eq_or_lt_of_le h2 with rfl | h2
    · rw [hmov] at h
      cases h
    · exact at_ n0 j h1 h2 f h
  have once : PopsOnce mf.ops.val x.val i2 := by
    intro j j' hj hjj hj2 f f' h h'
    have g1 : i0 < j := Nat.lt_of_not_le fun h2 => low j hj h2 f h
    rcases fr with ⟨-, n1⟩ | ⟨-, i1, -, -, -, -, n1, n2⟩
    · exact at_ n1 j g1 (by omega) f h
    · have g2 : i1 ≤ j := Nat.le_of_not_lt fun h2 => at_ n1 j g1 h2 f h
      exact at_ n2 j' (by omega) hj2 f' h'
  refine ⟨x.val, i2, hat, by omega, hret, fun j hj hj2 => ?_, once, i0, _, _, by omega, by omega, hmov⟩
  rcases Nat.eq_or_lt_of_le hj with rfl | hj
  · exact ⟨_, hat, .inl ⟨l, rfl⟩⟩
  rcases Nat.lt_trichotomy j i0 with h' | rfl | h'
  · exact lab n0 j hj h'
  · exact ⟨_, hmov, .inr (.inl ⟨_, _, rfl, F.cret, nv_bv⟩)⟩
  rcases fr with ⟨-, n1⟩ | ⟨f, i1, -, -, -, hf, n1, n2⟩
  · exact lab n1 j h' hj2
  rcases Nat.lt_trichotomy j i1 with h3 | rfl | h3
  · exact lab n1 j h' h3
  · exact ⟨_, hf, .inr (.inr ⟨f, rfl, F.exit _ f hf⟩)⟩
  · exact lab n2 j h3 hj2

/-- One more op, no `FrameExit`, before a code whose first op is no check. -/
theorem propCode_cons {ops : List beamc_core.mach.MachOp} {a b : Nat} {pcs : List Nat}
    (h : PropCode arch prog g ops pcs) (h0 : pcs[0]? = some b) (o : PropOp arch prog g ops a b)
    (nj : ∀ c l, ops[b]? ≠ some (.Jcc c l)) (nc : ∀ r imm, ops[b]? ≠ some (.CmpRI r imm))
    (nf : ∀ f, ops[a]? ≠ some (.FrameExit f)) :
    PropCode arch prog g ops (a :: pcs) := by
  obtain ⟨p0, st, ⟨last, hl, hr⟩, cj, cc, once⟩ := h
  have e0 : pcs[0]'p0 = b := (List.getElem?_eq_some_iff.mp h0).2
  have hl' : (a :: pcs).getLast? = some last := by
    cases pcs with
    | nil => exact absurd p0 (Nat.lt_irrefl 0)
    | cons c t => rw [List.getLast?_cons_cons]; exact hl
  refine ⟨Nat.succ_pos _, ?_, ⟨last, hl', hr⟩, ?_, ?_, ?_⟩
  · rintro (_ | k) hk
    · have h1 : PropOp arch prog g ops a (pcs[0]'p0) := by rw [e0]; exact o
      exact h1
    · exact st k (Nat.lt_of_succ_lt_succ hk)
  · rintro (_ | k) hk l h
    · have h1 : ops[pcs[0]'p0]? = some (.Jcc .Eq l) := h
      rw [e0] at h1
      exact absurd h1 (nj _ l)
    · exact cj k (Nat.lt_of_succ_lt_succ hk) l h
  · rintro (_ | k) hk r imm h
    · have h1 : ops[pcs[0]'p0]? = some (.CmpRI r imm) := h
      rw [e0] at h1
      exact nc r imm h1
    · exact cc k (Nat.lt_of_succ_lt_succ hk) r imm h
  · rintro (_ | k) (_ | m) hk hm hkm f f' h h'
    · exact absurd hkm (Nat.lt_irrefl 0)
    · exact nf f h
    · exact absurd hkm (Nat.not_lt_zero _)
    · exact once k m (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hkm) f f' h h'

/-! ## After a raise -/

/-- **A `Jmp` to the propagation block** starts a code. -/
theorem jmp_code (F : CodeFacts arch prog g p mf) {a : Nat} {l : U32} (hop : mf.ops.val[a]? = some (.Jmp l))
    (h : mach_verify.segprod.prop_block p mf l = ok true) :
    ∃ pcs, pcs.length ≤ mf.ops.val.length + 3 ∧ PropCode arch prog g mf.ops.val pcs ∧ pcs[0]? = some a := by
  obtain ⟨b, i2, hl, hle, hret, blk, once, -⟩ := block_of F (F.jump a l (.inl hop)) h
  obtain ⟨pc, h0, nj, nc⟩ := propCode_tail hle blk hret once
  have h2 := (List.getElem?_eq_some_iff.mp hret).1
  refine ⟨a :: tailPcs b i2, ?_, propCode_cons pc h0 (.jmp hop hl fun k' h' => F.uniq l _ _ h' hl) nj nc
    (fun f h => by rw [hop] at h; cases h), rfl⟩
  rw [List.length_cons, tailPcs_length]
  omega

/-- `raise_leaves`: the next op jumps to the propagation block. -/
theorem raise_leaves_inv {pos : Usize} (h : mach_verify.segprod.raise_leaves p mf pos = ok true) :
    ∃ l, mf.ops.val[pos.val + 1]? = some (.Jmp l) ∧ mach_verify.segprod.prop_block p mf l = ok true := by
  unfold mach_verify.segprod.raise_leaves at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hl, e⟩ := vidx_ok _ _ _ hmo
  have hop : mf.ops.val[pos.val + 1]? = some mo := by
    rw [← add1_ok _ _ hi, List.getElem?_eq_getElem hl, e]
  cases mo
  case Jmp l => exact ⟨l, hop, h⟩
  all_goals cases Result.ok_injective h

/-- **A `CallRt Raise` the producer took** (`ne`, `CallsOf.noErr`) is followed by a jump to the propagation block. -/
theorem raise_jmp {sigs : Slice (U32 × U32)} {atoms : Slice String} (c : Call mf sigs atoms) {n : U32}
    (hop : c.op = .CallRt .Raise n) (ne : ∀ e, c.r = .Err e → e = 0#u16) :
    ∃ l, mf.ops.val[c.pos.val + 1]? = some (.Jmp l) ∧ mach_verify.segprod.prop_block c.pB mf l = ok true := by
  have h := c.eq
  rw [hop] at h
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i hbt
    rw [hbt] at hb
    exact raise_leaves_inv hb
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact absurd (ne _ e.1.symm) (by unfold mach_verify.segprod.ERR_RAISE_TAIL; decide)

/-! ## After a call with its check -/

/-- **What a direct call's check compares with**: `0` after the packed resolver, the non-value after any other. -/
theorem check_val {q : Usize} {l f n : U32} (K : CheckAt p mf q l)
    (hop : mf.ops.val[q.val]? = some (.CallFunc f n)) :
    ∃ imm : I32, mf.ops.val[q.val + 1]? = some (.CmpRI p.ri.cret imm) ∧
      ((mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f ∧ imm.bv.signExtend 64 = 0) ∨
        (mach_verify.segprod.THUNK_APPLY_MFA_PACKED ≠ ok f ∧ imm.bv.signExtend 64 = MachEv.theNonValue)) := by
  obtain ⟨imm, k, o1, ⟨i1, h1, h2⟩, hk⟩ := K.cmp
  have h := hk p rfl fun r m e => by
    rw [hop] at e
    cases e
  have hb := imm_cast_bv h1 h2
  obtain ⟨t, ht⟩ := packed_ok
  unfold mach_verify.segprod.call_exc_value at h
  rw [ResolverTgt.index_of hop] at h
  simp only [bind_ok, ht] at h
  refine ⟨imm, o1, ?_⟩
  split at h
  · rename_i e
    have hk0 : k = 0#u64 := of_decide_eq_true (Result.ok_injective h)
    refine .inl ⟨by rw [e]; exact ht, ?_⟩
    rw [← hb, hk0]
    first | rfl | simp
  · rename_i e
    have hk0 : k = abi.TERM_THE_NON_VALUE := of_decide_eq_true (Result.ok_injective h)
    refine .inr ⟨fun h' => e (Result.ok_injective (h'.symm.trans ht)), ?_⟩
    rw [← hb, hk0]
    exact nv_bv

/-- **The code after a call with its check** against the non-value or `0`, which loads the non-value. -/
theorem code_of_check (F : CodeFacts arch prog g p mf) {q : Usize} {l : U32} (K : CheckAt p mf q l) {imm : I32}
    (o1 : mf.ops.val[q.val + 1]? = some (.CmpRI p.ri.cret imm))
    (hv : imm.bv.signExtend 64 = MachEv.theNonValue ∨ imm.bv.signExtend 64 = 0) :
    ∃ pcs : List Nat, pcs.length ≤ mf.ops.val.length + 3 ∧ PropCode arch prog g mf.ops.val pcs ∧
      pcs[0]? = some (q.val + 1) ∧ Loads mf.ops.val pcs 0 := by
  obtain ⟨a, i2, hl, hle, hret, blk, once, m, d, w, hm1, hm2, hm⟩ :=
    block_of F (F.jump _ l (.inr ⟨_, K.jcc⟩)) K.prop
  have h2 := (List.getElem?_eq_some_iff.mp hret).1
  have hlen := foldPcs_length (q.val + 1) a i2 hle
  have hi : m - a + 2 < (foldPcs (q.val + 1) a i2).length := by omega
  have e : (foldPcs (q.val + 1) a i2)[m - a + 2]'hi = m := by
    simp only [foldPcs, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
    omega
  exact ⟨foldPcs (q.val + 1) a i2, by omega,
    propCode_fold o1 F.cret hv K.jcc hl (fun k' h' => F.uniq l _ _ h' hl) hle blk hret once, rfl,
    ⟨m - a + 2, hi, Nat.zero_le _, d, w, by rw [e]; exact hm⟩⟩

/-- **What a `send`'s check compares with**: the non-value. -/
theorem check_val_send {q : Usize} {l n : U32} (K : CheckAt p mf q l)
    (hop : mf.ops.val[q.val]? = some (.CallRt .Send n)) :
    ∃ imm : I32, mf.ops.val[q.val + 1]? = some (.CmpRI p.ri.cret imm) ∧
      imm.bv.signExtend 64 = MachEv.theNonValue := by
  obtain ⟨imm, k, o1, ⟨i1, h1, h2⟩, hk⟩ := K.cmp
  have h := hk p rfl fun r m e => by
    rw [hop] at e
    cases e
  unfold mach_verify.segprod.call_exc_value at h
  rw [ResolverTgt.index_of hop] at h
  simp only [bind_ok] at h
  have hk0 : k = abi.TERM_THE_NON_VALUE := of_decide_eq_true (Result.ok_injective h)
  refine ⟨imm, o1, ?_⟩
  rw [← imm_cast_bv h1 h2, hk0]
  exact nv_bv


/-- **The code after a check**, which loads the non-value. -/
abbrev fold_code := @code_of_check

/-- **A `CallInd`'s check** compares with the non-value. -/
theorem check_val_ind {q : Usize} {l n : U32} {r : U8} (K : CheckAt p mf q l)
    (hop : mf.ops.val[q.val]? = some (.CallInd r n)) :
    ∃ imm : I32, mf.ops.val[q.val + 1]? = some (.CmpRI p.ri.cret imm) ∧
      imm.bv.signExtend 64 = MachEv.theNonValue := by
  obtain ⟨imm, k, o1, ⟨i1, h1, h2⟩, hk⟩ := K.cmp
  have h := hk { p with last_callind := q } rfl fun _ _ _ => rfl
  have hb := imm_cast_bv h1 h2
  unfold mach_verify.segprod.call_exc_value at h
  rw [ResolverTgt.index_of hop] at h
  simp only [bind_ok] at h
  refine ⟨imm, o1, ?_⟩
  split at h
  · rename_i e
    rw [← hb, e]
    exact nv_bv
  · cases Result.ok_injective h
/-- **The code after a direct call with its check**, which loads the non-value. -/
theorem check_code (F : CodeFacts arch prog g p mf) {q : Usize} {l f n : U32} (K : CheckAt p mf q l)
    (hop : mf.ops.val[q.val]? = some (.CallFunc f n)) :
    ∃ (pcs : List Nat) (imm : I32), pcs.length ≤ mf.ops.val.length + 3 ∧ PropCode arch prog g mf.ops.val pcs ∧
      pcs[0]? = some (q.val + 1) ∧ Loads mf.ops.val pcs 0 ∧
      mf.ops.val[q.val + 1]? = some (.CmpRI p.ri.cret imm) ∧
      ((mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f ∧ imm.bv.signExtend 64 = 0) ∨
        (mach_verify.segprod.THUNK_APPLY_MFA_PACKED ≠ ok f ∧ imm.bv.signExtend 64 = MachEv.theNonValue)) := by
  obtain ⟨imm, o1, hv⟩ := check_val K hop
  obtain ⟨pcs, h1, h2, h3, h4⟩ := code_of_check F K o1 (hv.elim (fun h => .inr h.2) fun h => .inl h.2)
  exact ⟨pcs, imm, h1, h2, h3, h4, o1, hv⟩

/-! ## After a call whose answer is returned as it is -/

/-- **The code after such a call**: it starts with no check. -/
theorem tail_code (F : CodeFacts arch prog g p mf) {a : Nat} {frame : U32}
    (h : Leaves mf.ops.val frame a ∨ ((∃ l, mf.ops.val[a]? = some (.Label l)) ∧ Leaves mf.ops.val frame (a + 1))) :
    ∃ pcs, pcs.length ≤ mf.ops.val.length + 3 ∧ PropCode arch prog g mf.ops.val pcs ∧ pcs[0]? = some a ∧
      (∀ c l, mf.ops.val[a]? ≠ some (.Jcc c l)) ∧ ∀ r imm, mf.ops.val[a]? ≠ some (.CmpRI r imm) := by
  have leave : ∀ b, Leaves mf.ops.val frame b → ∃ i2, b ≤ i2 ∧ i2 ≤ b + 1 ∧ mf.ops.val[i2]? = some .Ret ∧
      ∀ j, b ≤ j → j < i2 → ∃ op, mf.ops.val[j]? = some op ∧ BlockOp arch prog g op := by
    rintro b (⟨-, hr⟩ | ⟨-, hf, hr⟩)
    · exact ⟨b, Nat.le_refl _, Nat.le_succ _, hr, fun j h1 h2 => absurd h2 (by omega)⟩
    · refine ⟨b + 1, Nat.le_succ _, Nat.le_refl _, hr, fun j h1 h2 => ?_⟩
      obtain rfl : j = b := by omega
      exact ⟨_, hf, .inr (.inr ⟨frame, rfl, F.exit _ _ hf⟩)⟩
  obtain ⟨i2, hle, hret, blk, once⟩ : ∃ i2, a ≤ i2 ∧ mf.ops.val[i2]? = some .Ret ∧
      (∀ j, a ≤ j → j < i2 → ∃ op, mf.ops.val[j]? = some op ∧ BlockOp arch prog g op) ∧
      PopsOnce mf.ops.val a i2 := by
    rcases h with h | ⟨⟨l, hl⟩, h⟩
    · obtain ⟨i2, h1, h4, h2, h3⟩ := leave a h
      exact ⟨i2, h1, h2, h3, fun j j' h5 h6 h7 => absurd h7 (by omega)⟩
    · obtain ⟨i2, h1, h4, h2, h3⟩ := leave _ h
      refine ⟨i2, by omega, h2, fun j hj hj2 => ?_, fun j j' hj hjj hj2 f f' hf _ => ?_⟩
      swap
      · obtain rfl : j = a := by omega
        rw [hl] at hf
        cases hf
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact ⟨_, hl, .inl ⟨l, rfl⟩⟩
      · exact h3 j hj hj2
  obtain ⟨pc, h0, nj, nc⟩ := propCode_tail hle blk hret once
  have h2 := (List.getElem?_eq_some_iff.mp hret).1
  exact ⟨tailPcs a i2, by rw [tailPcs_length]; omega, pc, h0, nj, nc⟩

end

end BeamcProofs.RouteB.Checker.PropCodeOf

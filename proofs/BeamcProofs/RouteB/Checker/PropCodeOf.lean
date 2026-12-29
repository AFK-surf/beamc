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

/-- **The propagation block** at a label the code binds: a `PropCode` up to `Ret`, of length at most
`3 * ops.length + 1`, containing `MovRI cret, NV`, whose ops are labels, `MovRI`, `Jmp`, `FrameExit`, or `Ret`. -/
theorem block_of (F : CodeFacts arch prog g p mf) {l : U32} (bound : ∃ j : Nat, LabelAt mf.ops.val l j)
    (h : mach_verify.segprod.prop_block p mf l = ok true) :
    ∃ a : Nat, ∃ pcs : List Nat, LabelAt mf.ops.val l a ∧
      pcs.length ≤ 3 * mf.ops.val.length + 1 ∧
      PropCode arch prog g mf.ops.val pcs ∧
      pcs[0]? = some a ∧ Loads mf.ops.val pcs 0 ∧
      ∀ pc ∈ pcs, (∃ x, mf.ops.val[pc]? = some (.Label x)) ∨
        (∃ d imm, mf.ops.val[pc]? = some (.MovRI d imm)) ∨
        (∃ l', mf.ops.val[pc]? = some (.Jmp l')) ∨
        (∃ f, mf.ops.val[pc]? = some (.FrameExit f)) ∨
        mf.ops.val[pc]? = some .Ret := by
  obtain ⟨x, hx, hne, i0, i2, h0, hmov, n0, hret, fr⟩ := prop_block_spec h
  have e : labelAt p l = x.val := by
    unfold labelAt
    rw [hx]
  have hat : LabelAt mf.ops.val l x.val := by
    have h1 := labelPosOK_of_lp F.lp F.below l (by
      rw [e]
      exact fun h' => hne (UScalar.eq_of_val_eq h')) bound
    rw [e] at h1
    exact h1
  -- Helpers for building a `PropCode` backwards from a `PropCode` whose head is no check.
  let IsBlkOp (pc : Nat) : Prop :=
    (∃ y, mf.ops.val[pc]? = some (.Label y)) ∨
    (∃ d imm, mf.ops.val[pc]? = some (.MovRI d imm)) ∨
    (∃ l', mf.ops.val[pc]? = some (.Jmp l')) ∨
    (∃ f, mf.ops.val[pc]? = some (.FrameExit f)) ∨
    mf.ops.val[pc]? = some .Ret
  have cons_lab : ∀ {a b : Nat} {pcs : List Nat} {y : U32},
      mf.ops.val[a]? = some (.Label y) → b = a + 1 →
      PropCode arch prog g mf.ops.val pcs → pcs[0]? = some b →
      (∀ c l', mf.ops.val[b]? ≠ some (.Jcc c l')) → (∀ r imm, mf.ops.val[b]? ≠ some (.CmpRI r imm)) →
      (∀ pc ∈ pcs, IsBlkOp pc) →
      PropCode arch prog g mf.ops.val (a :: pcs) ∧ (a :: pcs)[0]? = some a ∧
        (∀ c l', mf.ops.val[a]? ≠ some (.Jcc c l')) ∧ (∀ r imm, mf.ops.val[a]? ≠ some (.CmpRI r imm)) ∧
        (∀ pc ∈ (a :: pcs), IsBlkOp pc) := by
    intro a b pcs y hlab hb hpc h0 nj nc hblk
    subst hb
    refine ⟨propCode_cons hpc h0 (.label hlab) nj nc (fun f hf => by rw [hlab] at hf; cases hf), rfl,
      (fun c l' h => by rw [hlab] at h; cases h), (fun r imm h => by rw [hlab] at h; cases h), ?_⟩
    rintro pc hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact .inl ⟨y, hlab⟩
    · exact hblk pc hm
  have ncl_cons : ∀ {a b : Nat} {pcs : List Nat},
      NCL p mf a b → a < b →
      PropCode arch prog g mf.ops.val pcs → pcs[0]? = some b →
      (∀ c l', mf.ops.val[b]? ≠ some (.Jcc c l')) → (∀ r imm, mf.ops.val[b]? ≠ some (.CmpRI r imm)) →
      (∀ pc ∈ pcs, IsBlkOp pc) →
      ∃ pcs', pcs'.length = (b - (a + 1)) + pcs.length ∧
        PropCode arch prog g mf.ops.val pcs' ∧ pcs'[0]? = some (a + 1) ∧
        (∀ c l', mf.ops.val[a + 1]? ≠ some (.Jcc c l')) ∧ (∀ r imm, mf.ops.val[a + 1]? ≠ some (.CmpRI r imm)) ∧
        (∀ pc ∈ pcs', IsBlkOp pc) ∧
        (∀ pc ∈ pcs', (∀ f', mf.ops.val[pc]? ≠ some (.FrameExit f')) ∨ pc ∈ pcs) ∧
        (∀ k, k < pcs.length → pcs'[(b - (a + 1)) + k]? = pcs[k]?) := by
    intro a b pcs n hlt hpc h0 nj nc hblk
    have aux : ∀ d, a + 1 + d = b →
        ∃ pcs', pcs'.length = d + pcs.length ∧
          PropCode arch prog g mf.ops.val pcs' ∧ pcs'[0]? = some (a + 1) ∧
          (∀ c l', mf.ops.val[a + 1]? ≠ some (.Jcc c l')) ∧ (∀ r imm, mf.ops.val[a + 1]? ≠ some (.CmpRI r imm)) ∧
          (∀ pc ∈ pcs', IsBlkOp pc) ∧
          (∀ pc ∈ pcs', (∀ f', mf.ops.val[pc]? ≠ some (.FrameExit f')) ∨ pc ∈ pcs) ∧
          (∀ k, k < pcs.length → pcs'[d + k]? = pcs[k]?) := by
      intro d
      induction d generalizing a with
      | zero =>
        intro hd
        have heq : a + 1 = b := by omega
        subst heq
        exact ⟨pcs, by simp, hpc, h0, nj, nc, hblk, fun pc hm => .inr hm, by intro k _; simp⟩
      | succ d ih =>
        intro hd
        obtain ⟨y, hy, -⟩ := n (a + 1) (by omega) (by omega)
        have n' : NCL p mf (a + 1) b := fun j h1 h2 => n j (by omega) h2
        obtain ⟨tail, tlen, tpc, t0, tnj, tnc, tblk, tnf, tidx⟩ := ih n' (by omega) (by omega)
        obtain ⟨hpc', h0', nj', nc', blk'⟩ := cons_lab hy rfl tpc t0 tnj tnc tblk
        refine ⟨(a + 1) :: tail, by simp [tlen]; omega, hpc', h0', nj', nc', blk', ?_, ?_⟩
        · rintro pc hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact .inl fun f' hf' => by rw [hy] at hf'; cases hf'
          · exact tnf pc hm'
        · intro k hk
          show ((a + 1) :: tail)[(d + 1) + k]? = pcs[k]?
          rw [show (d + 1) + k = (d + k) + 1 by omega, List.getElem?_cons_succ]
          exact tidx k hk
    simpa [show b - (a + 1) = b - a - 1 by omega] using aux (b - (a + 1)) (by omega)
  have seg_cons : ∀ {a b : Nat} {hp : Bool} {pcs : List Nat},
      BeamcProofs.CertCheck.SegprodSound.PropSeg p mf a b hp →
      b < mf.ops.val.length →
      PropCode arch prog g mf.ops.val pcs → pcs[0]? = some b →
      (∀ c l', mf.ops.val[b]? ≠ some (.Jcc c l')) → (∀ r imm, mf.ops.val[b]? ≠ some (.CmpRI r imm)) →
      (∀ pc ∈ pcs, IsBlkOp pc) →
      ∃ pcs', (hp = false → pcs'.length = (b - (a + 1)) + pcs.length) ∧
        (hp = true → pcs'.length + (a + 1) ≤ 2 * mf.ops.val.length + pcs.length) ∧
        PropCode arch prog g mf.ops.val pcs' ∧ pcs'[0]? = some (a + 1) ∧
        (∀ c l', mf.ops.val[a + 1]? ≠ some (.Jcc c l')) ∧ (∀ r imm, mf.ops.val[a + 1]? ≠ some (.CmpRI r imm)) ∧
        (∀ pc ∈ pcs', IsBlkOp pc) ∧
        (∀ pc ∈ pcs', (∀ f', mf.ops.val[pc]? ≠ some (.FrameExit f')) ∨ pc ∈ pcs) := by
    intro a b hp pcs seg hb_lt hpc h0 nj nc hblk
    cases hp
    · obtain ⟨hlt, n⟩ := seg
      obtain ⟨pcs', plen, hpc', h0', nj', nc', blk', nf', -⟩ := ncl_cons n hlt hpc h0 nj nc hblk
      exact ⟨pcs', (fun _ => plen), (fun h => by cases h), hpc', h0', nj', nc', blk', nf'⟩
    · obtain ⟨j, l', tgt, h1, h2, hjp, hlp, hnp, -, hlt, htb, n1, n2⟩ := seg
      obtain ⟨s1, s1len, s1pc, s10, s1nj, s1nc, s1blk, s1nf, -⟩ := ncl_cons n2 htb hpc h0 nj nc hblk
      have htgt_lab : LabelAt mf.ops.val l' tgt.val := by
        have hok := labelPosOK_of_lp F.lp F.below l' (by
          unfold labelAt; rw [hlp]
          exact fun h' => hnp (UScalar.eq_of_val_eq h')) (F.jump j l' (.inl hjp))
        unfold labelAt at hok; rw [hlp] at hok; exact hok
      obtain ⟨s2pc, s20, s2nj, s2nc, s2blk⟩ := cons_lab htgt_lab rfl s1pc s10 s1nj s1nc s1blk
      have s3pc : PropCode arch prog g mf.ops.val (j :: tgt.val :: s1) :=
        propCode_cons s2pc s20 (.jmp hjp htgt_lab fun k' h' => F.uniq l' _ _ h' htgt_lab) s2nj s2nc
          (fun f hf => by rw [hjp] at hf; cases hf)
      have s3blk : ∀ pc ∈ (j :: tgt.val :: s1), IsBlkOp pc := by
        rintro pc hmem
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact .inr (.inr (.inl ⟨l', hjp⟩))
        · exact s2blk pc hm
      obtain ⟨pcs', plen, hpc', h0', nj', nc', blk', nf', -⟩ :=
        ncl_cons n1 h1 s3pc rfl (fun c l'' h => by rw [hjp] at h; cases h)
          (fun r imm h => by rw [hjp] at h; cases h) s3blk
      refine ⟨pcs', (fun h => by cases h), (fun _ => by simp [plen, s1len]; omega), hpc', h0', nj', nc', blk', ?_⟩
      rintro pc hm
      rcases nf' pc hm with h' | hm'
      · exact .inl h'
      · rcases List.mem_cons.mp hm' with rfl | hm''
        · exact .inl fun f' hf' => by rw [hjp] at hf'; cases hf'
        · rcases List.mem_cons.mp hm'' with rfl | hm'''
          · exact .inl fun f' hf' => by rw [htgt_lab] at hf'; cases hf'
          · exact s1nf pc hm'''
  -- Base: `[i2]` (`Ret`)
  have base_pc : PropCode arch prog g mf.ops.val [i2] :=
    ⟨Nat.succ_pos 0, fun k hk => by simp at hk, ⟨i2, rfl, hret⟩,
      fun k hk => by simp at hk, fun k hk => by simp at hk, fun k m hk hm hkm => by simp at hk hm; omega⟩
  have base_blk : ∀ pc ∈ ([i2] : List Nat), IsBlkOp pc := by
    intro pc hm; simp at hm; subst hm; exact .inr (.inr (.inr (.inr hret)))
  -- Build from `i0 + 1` to `Ret`
  have hret_lt := (List.getElem?_eq_some_iff.mp hret).1
  have hmov_lt := (List.getElem?_eq_some_iff.mp hmov).1
  obtain ⟨post, postLen, postPc, post0, postNj, postNc, postBlk⟩ :
      ∃ post, post.length + i0 ≤ 3 * mf.ops.val.length ∧
        PropCode arch prog g mf.ops.val post ∧ post[0]? = some (i0 + 1) ∧
        (∀ c l', mf.ops.val[i0 + 1]? ≠ some (.Jcc c l')) ∧
        (∀ r imm, mf.ops.val[i0 + 1]? ≠ some (.CmpRI r imm)) ∧
        (∀ pc ∈ post, IsBlkOp pc) := by
    rcases fr with ⟨-, hp, s⟩ | ⟨f, i1, h1, h2, -, hh, hfe, s1, s2⟩
    · obtain ⟨p', plf, plt, pc', p0, pnj, pnc, pblk, -⟩ :=
        seg_cons s hret_lt base_pc rfl (fun c l' h => by rw [hret] at h; cases h)
          (fun r imm h => by rw [hret] at h; cases h) base_blk
      refine ⟨p', ?_, pc', p0, pnj, pnc, pblk⟩
      cases hp
      · have h1 := plf rfl; have h2 : i0 < i2 := s.1; simp at h1; omega
      · have := plt rfl; simp at this; omega
    · have hfe_lt := (List.getElem?_eq_some_iff.mp hfe).1
      obtain ⟨t1, t1f, t1t, t1pc, t10, t1nj, t1nc, t1blk, t1nf⟩ :=
        seg_cons s2 hret_lt base_pc rfl (fun c l' h => by rw [hret] at h; cases h)
          (fun r imm h => by rw [hret] at h; cases h) base_blk
      have hfe_pc : PropCode arch prog g mf.ops.val (i1 :: t1) := by
        obtain ⟨p0, st, last, cj, cc, once⟩ := t1pc
        have e0 : t1[0]'p0 = i1 + 1 := (List.getElem?_eq_some_iff.mp t10).2
        have hl' : (i1 :: t1).getLast? = some last.choose := by
          cases t1 with
          | nil => exact absurd p0 (Nat.lt_irrefl 0)
          | cons c t => rw [List.getLast?_cons_cons]; exact last.choose_spec.1
        refine ⟨Nat.succ_pos _, ?_, ⟨last.choose, hl', last.choose_spec.2⟩, ?_, ?_, ?_⟩
        · rintro (_ | k) hk
          · exact show PropOp arch prog g mf.ops.val i1 (t1[0]'p0) from by
              rw [e0]; exact .frameExit hfe (F.exit _ f hfe).1 (F.exit _ f hfe).2
          · exact st k (Nat.lt_of_succ_lt_succ hk)
        · rintro (_ | k) hk l' h'
          · exact absurd (by simpa [e0] using h') (t1nj _ l')
          · exact cj k (Nat.lt_of_succ_lt_succ hk) l' h'
        · rintro (_ | k) hk r imm h'
          · exact absurd (by simpa [e0] using h') (t1nc r imm)
          · exact cc k (Nat.lt_of_succ_lt_succ hk) r imm h'
        · rintro (_ | k) (_ | m) hk hm hkm f' f'' h' h''
          · exact absurd hkm (Nat.lt_irrefl 0)
          · have h''m : mf.ops.val[t1[m]'(Nat.lt_of_succ_lt_succ hm)]? = some (.FrameExit f'') := by
              simpa [List.getElem_cons_succ] using h''
            rcases t1nf _ (List.getElem_mem _) with hne | hmem
            · exact hne f'' h''m
            · simp at hmem; subst hmem; rw [hret] at h''m; cases h''m
          · exact absurd hkm (Nat.not_lt_zero _)
          · exact once k m (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hkm) f' f'' h' h''
      have hfe_blk : ∀ pc ∈ (i1 :: t1), IsBlkOp pc := by
        rintro pc hm; rcases List.mem_cons.mp hm with rfl | hm
        · exact .inr (.inr (.inr (.inl ⟨f, hfe⟩)))
        · exact t1blk pc hm
      obtain ⟨p', plf, plt, pc', p0, pnj, pnc, pblk, -⟩ :=
        seg_cons s1 hfe_lt hfe_pc rfl (fun c l' h => by rw [hfe] at h; cases h)
          (fun r imm h => by rw [hfe] at h; cases h) hfe_blk
      refine ⟨p', ?_, pc', p0, pnj, pnc, pblk⟩
      cases h1 <;> cases h2 <;> simp at hh
      · have a1 := plf rfl; have a2 := t1f rfl; have : i0 < i1 := s1.1; have : i1 < i2 := s2.1; simp at a1 a2; omega
      · have a1 := plf rfl; have a2 := t1t rfl; have : i0 < i1 := s1.1; simp at a1 a2; omega
      · have a1 := plt rfl; have a2 := t1f rfl; have : i1 < i2 := s2.1; simp at a1 a2; omega
  -- Prepend `MovRI` at `i0`
  have mov_pc : PropCode arch prog g mf.ops.val (i0 :: post) :=
    propCode_cons postPc post0 (.movNV hmov F.cret nv_bv) postNj postNc (fun f hf => by rw [hmov] at hf; cases hf)
  have mov_blk : ∀ pc ∈ (i0 :: post), IsBlkOp pc := by
    rintro pc hm; rcases List.mem_cons.mp hm with rfl | hm
    · exact .inr (.inl ⟨_, _, hmov⟩)
    · exact postBlk pc hm
  -- Prepend labels from `x.val + 1` to `i0`
  obtain ⟨pre, preLen, prePc, pre0, preNj, preNc, preBlk, -, preIdx⟩ :=
    ncl_cons n0 h0 mov_pc rfl (fun c l' h => by rw [hmov] at h; cases h)
      (fun r imm h => by rw [hmov] at h; cases h) mov_blk
  -- Prepend `Label l` at `x.val`
  obtain ⟨finPc, fin0, -, -, finBlk⟩ := cons_lab hat rfl prePc pre0 preNj preNc preBlk
  refine ⟨x.val, x.val :: pre, hat, by simp [preLen]; omega, finPc, fin0, ?_, finBlk⟩
  refine ⟨(i0 - (x.val + 1)) + 1, by simp [preLen], Nat.zero_le _, p.ri.cret, abi.TERM_THE_NON_VALUE, ?_⟩
  have hp := preIdx 0 (by simp)
  rw [show (i0 - (x.val + 1)) + 0 = i0 - (x.val + 1) by omega] at hp
  have hq : (x.val :: pre)[(i0 - (x.val + 1)) + 1]? = some i0 := by
    rw [List.getElem?_cons_succ]
    simpa using hp
  rw [(List.getElem?_eq_some_iff.mp hq).2]
  exact hmov

/-! ## After a raise -/

/-- **A `Jmp` to the propagation block** starts a code. -/
theorem jmp_code (F : CodeFacts arch prog g p mf) {a : Nat} {l : U32} (hop : mf.ops.val[a]? = some (.Jmp l))
    (h : mach_verify.segprod.prop_block p mf l = ok true) :
    ∃ pcs, pcs.length ≤ 3 * mf.ops.val.length + 3 ∧ PropCode arch prog g mf.ops.val pcs ∧ pcs[0]? = some a := by
  obtain ⟨b, bpcs, hl, hblen, pc, h0, -, -⟩ := block_of F (F.jump a l (.inl hop)) h
  refine ⟨a :: bpcs, by simp; omega, propCode_cons pc h0 (.jmp hop hl fun k' h' => F.uniq l _ _ h' hl)
    (fun c' l' h' => by rw [hl] at h'; cases h') (fun r' i' h' => by rw [hl] at h'; cases h')
    (fun f h' => by rw [hop] at h'; cases h'), rfl⟩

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
    ∃ pcs : List Nat, pcs.length ≤ 3 * mf.ops.val.length + 3 ∧ PropCode arch prog g mf.ops.val pcs ∧
      pcs[0]? = some (q.val + 1) ∧ Loads mf.ops.val pcs 0 := by
  obtain ⟨a, bpcs, hl, hblen, hpc, hb0, hld, -⟩ := block_of F (F.jump _ l (.inr ⟨_, K.jcc⟩)) K.prop
  have jpc : PropCode arch prog g mf.ops.val ((q.val + 2) :: bpcs) :=
    propCode_cons hpc hb0 (.jcc K.jcc hl fun k' h' => F.uniq l _ _ h' hl)
      (fun c' l' h' => by rw [hl] at h'; cases h') (fun r' i' h' => by rw [hl] at h'; cases h')
      (fun f h' => by rw [K.jcc] at h'; cases h')
  have hpc' : PropCode arch prog g mf.ops.val ((q.val + 1) :: (q.val + 2) :: bpcs) := by
    obtain ⟨p0, st, ⟨last, hlast, hr⟩, cj, cc, once⟩ := jpc
    refine ⟨Nat.succ_pos _, ?_, ⟨last, by rw [List.getLast?_cons_cons]; exact hlast, hr⟩, ?_, ?_, ?_⟩
    · rintro (_ | k) hk
      · exact .cmp o1 F.cret hv
      · exact st k (Nat.lt_of_succ_lt_succ hk)
    · rintro (_ | k) hk l' h'
      · exact ⟨_, _, o1⟩
      · exact cj k (Nat.lt_of_succ_lt_succ hk) l' h'
    · rintro (_ | k) hk r' i' h'
      · simp [K.jcc] at h'
      · exact cc k (Nat.lt_of_succ_lt_succ hk) r' i' h'
    · rintro (_ | k) (_ | m) hk hm hkm f f' h' h''
      · exact absurd hkm (Nat.lt_irrefl 0)
      · simp [o1] at h'
      · exact absurd hkm (Nat.not_lt_zero _)
      · exact once k m (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hkm) f f' h' h''
  exact ⟨(q.val + 1) :: (q.val + 2) :: bpcs, by simp; omega, hpc', rfl,
    by obtain ⟨k, hk, hkle, d, w, hm⟩ := hld; exact ⟨k + 2, by simp; omega, Nat.zero_le _, d, w, by simpa using hm⟩⟩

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
    ∃ (pcs : List Nat) (imm : I32), pcs.length ≤ 3 * mf.ops.val.length + 3 ∧ PropCode arch prog g mf.ops.val pcs ∧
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
    ∃ pcs, pcs.length ≤ 3 * mf.ops.val.length + 3 ∧ PropCode arch prog g mf.ops.val pcs ∧ pcs[0]? = some a ∧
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

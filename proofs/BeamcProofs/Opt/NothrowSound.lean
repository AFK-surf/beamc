/-
`beamc_core::mach` exception-freedom analysis (`compute_nothrow`, `nothrow_summary`,
`compute_nothrow_from_summaries`): soundness and exact equivalence, proved directly on the
Aeneas extraction in `BeamcCore/Opt/Funs.lean` (parts in `Opt/Nothrow/*`).
-/
import BeamcProofs.Opt.Nothrow.Worklist

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.NothrowProofs
open BeamcCore.Opt

/-! ## Main theorems -/

theorem getD_dflt_eq (ss : List mach.NothrowSummary) (i : Nat) (h : i < ss.length) : ss.getD i dflt = ss[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Hypotheses on a function table: `fs` has the functions `fns` (`func_count` and `func`
answer accordingly). `LowProgram`'s `FuncTable` impl satisfies them (`functions[i].ssa`). -/
structure Table {T : Type} (inst : mach.FuncTable T) (fs : T) (fns : List ssa.SsaFunction) : Prop where
  count : ∃ nn : Usize, inst.func_count fs = ok nn ∧ nn.val = fns.length
  func : ∀ (i : Usize) (h : i.val < fns.length), inst.func fs i = ok fns[i.val]

/-- **Exact equivalence (Track 11B-2 cached-summary backend).** If `sums` holds the summary of
every function (`sums[i] = nothrow_summary fns[i]`), then `compute_nothrow_from_summaries sums`
and the whole-program `compute_nothrow` (`compute_nothrow_in` over the function table) return
the same result (both succeed, with the same vector). Size bounds: the `u32` indices of the
Rust code. -/
theorem compute_nothrow_from_summaries_eq {T : Type} (inst : mach.FuncTable T) (fs : T)
    (fns : List ssa.SsaFunction) (htab : Table inst fs fns) (sums : Slice mach.NothrowSummary)
    (hlen : sums.val.length = fns.length)
    (hsum : ∀ i (h : i < fns.length), mach.nothrow_summary fns[i] = ok (sums.val[i]'(by omega)))
    (hsmall : sums.val.length < U32.max) (hE : tot sums.val sums.val.length ≤ U32.max) :
    mach.compute_nothrow_from_summaries sums = mach.compute_nothrow_in inst fs := by
  have hum : U32.max ≤ Usize.max := by scalar_tac
  obtain ⟨nn, hc, hnn⟩ := htab.count
  obtain ⟨a, ha, hga⟩ := compute_nothrow_from_summaries_isGfp sums hsmall hE
  obtain ⟨b, hb, hgb⟩ := compute_nothrow_isGfp inst fs fns sums.val hlen
    (fun i h => by rw [getD_dflt_eq _ _ (by omega)]; exact hsum i h) nn hc hnn htab.func (by omega)
  rw [ha, hb]
  have := IsGfp.unique hga hgb
  congr 1
  exact alloc.vec.Vec.ext _ _ this

theorem foldN_true (nf : Std.Usize) (nt : Slice Bool) (f : ssa.SsaFunction) :
    ∀ (l : List ssa.SsaInstr) acc, l.foldlM (stepN nf nt f) acc = ok true →
      acc = true ∧ ∀ x ∈ l, mach.instr_nothrow nf nt f x = ok true := by
  intro l
  induction l with
  | nil => intro acc h; simp [pure_tc_eq] at h; exact ⟨h, by simp⟩
  | cons x xs ih =>
    intro acc h
    simp only [List.foldlM_cons, bind_tc_eq] at h
    rw [bind_eq_ok] at h
    obtain ⟨a, h1, h2⟩ := h
    obtain ⟨ha, hxs⟩ := ih a h2
    subst ha
    simp only [stepN, bind_tc_eq] at h1
    rw [bind_eq_ok] at h1
    obtain ⟨b, hb, h3⟩ := h1
    cases b <;> cases acc <;> simp at h3
    exact ⟨rfl, fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hb
      · exact hxs y hy⟩

theorem foldFB_true (nf : Std.Usize) (nt : Slice Bool) (f : ssa.SsaFunction) :
    ∀ (l : List ssa.SsaBlock) acc, l.foldlM (stepFB nf nt f) acc = ok true →
      acc = true ∧ ∀ x ∈ l, mach.block_nothrow nf nt f x = ok true := by
  intro l
  induction l with
  | nil => intro acc h; simp [pure_tc_eq] at h; exact ⟨h, by simp⟩
  | cons x xs ih =>
    intro acc h
    simp only [List.foldlM_cons, bind_tc_eq] at h
    rw [bind_eq_ok] at h
    obtain ⟨a, h1, h2⟩ := h
    obtain ⟨ha, hxs⟩ := ih a h2
    subst ha
    simp only [stepFB, bind_tc_eq] at h1
    rw [bind_eq_ok] at h1
    obtain ⟨b, hb, h3⟩ := h1
    cases b <;> cases acc <;> simp at h3
    exact ⟨rfl, fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hb
      · exact hxs y hy⟩

theorem block_nothrow_true (nf : Std.Usize) (nt : Slice Bool) (f : ssa.SsaFunction)
    (blk : ssa.SsaBlock) (h : mach.block_nothrow nf nt f blk = ok true) :
    (∀ x ∈ blk.instrs.val, mach.instr_nothrow nf nt f x = ok true) ∧
      mach.term_nothrow nf nt blk.term = ok true := by
  unfold mach.block_nothrow at h
  rw [block_nothrow_loop_eq nf nt f blk _ 0#usize true rfl] at h
  simp only [bind_tc_eq, Std.bind_assoc] at h
  rw [bind_eq_ok] at h
  obtain ⟨r, hr, h⟩ := h
  simp only [bind_ok, uncurry_apply_pair] at h
  rw [bind_eq_ok] at h
  obtain ⟨b, hb, h3⟩ := h
  have hd0 : (blk.instrs.val.drop (0#usize : Usize).val) = blk.instrs.val := by simp
  rw [hd0] at hr
  cases b <;> cases r <;> simp at h3
  exact ⟨(foldN_true nf nt f _ true hr).2, hb⟩

/-- **Soundness of `compute_nothrow`** (greatest-fixpoint invariant). For every function `i`
marked exception-free, every instruction of every block passes `instr_nothrow` and every
terminator passes `term_nothrow` under the computed `nt`: no instruction can raise on its own
(`instr_nothrow_local`), and every direct callee `c` (`CallDirect` / `TailCallDirect`) satisfies
`c < n ∧ nt[c]`. -/
theorem compute_nothrow_sound {T : Type} (inst : mach.FuncTable T) (fs : T) (fns : List ssa.SsaFunction)
    (htab : Table inst fs fns) (sums : List mach.NothrowSummary) (hlen : sums.length = fns.length)
    (hsum : ∀ i (h : i < fns.length), mach.nothrow_summary fns[i] = ok (sums[i]'(by omega)))
    (hsmall : fns.length < Usize.max)
    (nt : alloc.vec.Vec Bool) (hnt : mach.compute_nothrow_in inst fs = ok nt)
    (i : Nat) (hi : i < fns.length) (hti : nt.val.getD i false = true) :
    ∃ nn : Usize, nn.val = fns.length ∧
    mach.function_nothrow nn (alloc.vec.Vec.deref nt) fns[i] = ok true ∧
    ∀ blk ∈ fns[i].blocks.val,
      (∀ x ∈ blk.instrs.val, mach.instr_nothrow nn (alloc.vec.Vec.deref nt) fns[i] x = ok true) ∧
      mach.term_nothrow nn (alloc.vec.Vec.deref nt) blk.term = ok true := by
  have hsum' : ∀ i (h : i < fns.length), mach.nothrow_summary fns[i] = ok (sums.getD i dflt) :=
    fun i h => by rw [getD_dflt_eq _ _ (by omega)]; exact hsum i h
  obtain ⟨nn, hc, hnn⟩ := htab.count
  obtain ⟨nt', h1, hg⟩ := compute_nothrow_isGfp inst fs fns sums hlen hsum' nn hc hnn htab.func hsmall
  rw [hnt] at h1; simp at h1; subst h1
  have hl : (alloc.vec.Vec.deref nt).val.length = nn.val := by
    rw [deref_val, hg.1.1, hlen, hnn]
  have hf := function_nothrow_of_summary nn (alloc.vec.Vec.deref nt) _ hl _ (hsum' i hi)
  have hok : fnOK nn.val (alloc.vec.Vec.deref nt).val (sums.getD i dflt) = true := by
    rw [deref_val, hnn, ← hlen]; exact hg.1.2 i (by omega) hti
  rw [hok] at hf
  refine ⟨nn, hnn, hf, ?_⟩
  unfold mach.function_nothrow at hf
  rw [function_nothrow_loop_eq nn _ _ _ 0#usize true rfl] at hf
  have hd0 : (fns[i].blocks.val.drop (0#usize : Usize).val) = fns[i].blocks.val := by simp
  rw [hd0] at hf
  intro blk hblk
  exact block_nothrow_true _ _ _ blk ((foldFB_true _ _ _ _ true hf).2 blk hblk)

/-- Direct-call corollary: a `CallDirect` in an exception-free function targets an
exception-free function inside the program. -/
theorem compute_nothrow_sound_call {T : Type} (inst : mach.FuncTable T) (fs : T) (fns : List ssa.SsaFunction)
    (htab : Table inst fs fns) (sums : List mach.NothrowSummary) (hlen : sums.length = fns.length)
    (hsum : ∀ i (h : i < fns.length), mach.nothrow_summary fns[i] = ok (sums[i]'(by omega)))
    (hsmall : fns.length < Usize.max)
    (nt : alloc.vec.Vec Bool) (hnt : mach.compute_nothrow_in inst fs = ok nt)
    (i : Nat) (hi : i < fns.length) (hti : nt.val.getD i false = true)
    (blk : ssa.SsaBlock) (hblk : blk ∈ fns[i].blocks.val)
    d (c : ssa.FuncId) a b (hc : ssa.SsaInstr.CallDirect d c a b ∈ blk.instrs.val) :
    c.val < fns.length ∧ nt.val.getD c.val false = true := by
  obtain ⟨nn, hnn, -, h⟩ := compute_nothrow_sound inst fs fns htab sums hlen hsum hsmall nt hnt i hi hti
  have := (h blk hblk).1 _ hc
  have hl : (alloc.vec.Vec.deref nt).val.length = nn.val := by
    obtain ⟨nn', hc', hnn'⟩ := htab.count
    obtain ⟨nt', h1, hg⟩ := compute_nothrow_isGfp inst fs fns sums hlen
      (fun i h => by rw [getD_dflt_eq _ _ (by omega)]; exact hsum i h) nn' hc' hnn' htab.func hsmall
    rw [hnt] at h1; simp at h1; subst h1; rw [deref_val, hg.1.1, hlen, hnn]
  rw [instr_nothrow_call _ _ _ hl] at this
  simp [cgood] at this
  rw [hnn] at this
  exact ⟨this.1, by simpa [List.getD_eq_getElem?_getD] using this.2⟩

/-- Every non-call instruction of an exception-free function cannot raise on its own. -/
theorem compute_nothrow_sound_local {T : Type} (inst : mach.FuncTable T) (fs : T) (fns : List ssa.SsaFunction)
    (htab : Table inst fs fns) (sums : List mach.NothrowSummary) (hlen : sums.length = fns.length)
    (hsum : ∀ i (h : i < fns.length), mach.nothrow_summary fns[i] = ok (sums[i]'(by omega)))
    (hsmall : fns.length < Usize.max)
    (nt : alloc.vec.Vec Bool) (hnt : mach.compute_nothrow_in inst fs = ok nt)
    (i : Nat) (hi : i < fns.length) (hti : nt.val.getD i false = true)
    (blk : ssa.SsaBlock) (hblk : blk ∈ fns[i].blocks.val)
    (x : ssa.SsaInstr) (hx : x ∈ blk.instrs.val) (hnc : ∀ d c a b, x ≠ .CallDirect d c a b) :
    mach.instr_nothrow_local fns[i] x = ok true := by
  obtain ⟨nn, -, -, h⟩ := compute_nothrow_sound inst fs fns htab sums hlen hsum hsmall nt hnt i hi hti
  rw [← instr_nothrow_noncall nn (alloc.vec.Vec.deref nt) _ x hnc]
  exact (h blk hblk).1 x hx

end BeamcCore.Opt.NothrowProofs


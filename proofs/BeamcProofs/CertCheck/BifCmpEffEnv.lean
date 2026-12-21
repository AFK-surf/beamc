import BeamcProofs.CertCheck.BifCmpWalk

/-!
# EFF-ENV-FIXED: `cohAtP_bifcmp`'s `eff` cannot hold at a real `B_BIFCMP` step (P1, 12-21; B on #2120)

`eff` asks `StepEffect` of **every** environment coherent with the state. The step writes
`cret := Opaque(OPQ_TERM_CMP_SEG + x, a, b)`, whose word is `E.termCmpWord x mem wa wb`
(`MachInv.evalNode`), and `Coh` never reads `E.termCmpWord`. So the environment with that field
replaced by any constant is coherent too, and `eff` gives the one machine register two words.

* `coh_termCmpWord`: `Coh` is kept when `termCmpWord` is replaced.
* `eff_termCmp_false`: `eff`'s form at a state some environment is coherent with, whose step's last
  write of a register is a segment term comparison, is contradictory.

* `coh_literal`, `eff_literal_false`: the same at an ordinary write step (`StepPrem.eff`), for a
  register loaded with a `Literal` node the state does not name yet.

* `swf_opaque_false`: `cohAtP_bifcmp`'s other premise `swf` fails at the same step, whatever the
  environment; not repaired yet (RULES.md, BIFCMP-TERMCMP-WRITE).

Hence `eff` is asked only of environments the walk's predicate `P` holds of (`cohAtP_write`,
`cohAtP_step`, `cohAtP_bifcmp`, `StepPrem`), and must be discharged at `Walk.WalkEnv`, which fixes
the run's constants (`Walk.Syms`). These lemmas show why the `P := True` forms (`cohAt_write`,
`cohAt_step`, `cohAt_bifcmp`, `StepPrem`'s default) are not enough.
-/

namespace BeamcProofs.CertCheck.BifCmpEffEnv

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.EvalStable (kidsW)

variable {Zn : BeamcProofs.CertCheck.Region.Zones}

/-- `Coh` never reads `E.termCmpWord`. -/
theorem coh_termCmpWord {R : Reads} {A : Arena} {S : MState} {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} (hc : Coh Zn R A S E ρ φ)
    (f : BitVec 64 → BeamcProofs.Sim.Memory → BitVec 64 → BitVec 64 → BitVec 64) :
    Coh Zn R A S { E with termCmpWord := f } ρ φ := by
  obtain ⟨pv, fv, hm, no, sm, m8, reg⟩ := hc
  refine ⟨?_, fv, ?_, no, sm, m8, ?_⟩
  · cases pv; constructor <;> assumption
  · cases hm; constructor <;> assumption
  · cases reg; constructor <;> assumption

/-- **`eff` at a term comparison is contradictory.** -/
theorem eff_termCmp_false {R R' : Reads} {A : Arena} {S : MState} {ws : List SegWrite}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R A S E ρ φ)
    {r : U32} {i : Nat} (hw : LastWrite ws (.Reg r) i) {k a b : Std.U32}
    (hn : (wArena A)[i]? = some (.Opaque k a b)) (hk : isTermCmpSeg (u k) = true)
    (eff : ∀ E ρ φ, Coh Zn R A S E ρ φ → StepEffect (wArena A) E R R' ws) : False := by
  have word : ∀ w : BitVec 64, R'.reg r.val = w := by
    intro w
    have hc' := coh_termCmpWord hc (fun _ _ _ _ => w)
    have h := (eff _ ρ φ hc').regW r i hw ρ hc'.pv
    rw [h]
    simp only [evalW, hn, evalNode, hk, if_true]
  have := (word 0).symm.trans (word 1)
  exact absurd this (by decide)

/-! ### The same shape at an ordinary write step (`StepPrem.eff`)

`mov r, <literal address>`: the first use of a `Literal` node the state does not name yet. -/

/-- `Coh` at a state that does not name the `Literal` node `i` leaves its word free: any word `w`
for it is coherent, with the environment's literal address changed to match. -/
theorem coh_literal {R : Reads} {A : Arena} {S : MState} {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} (hc : Coh Zn R A S E ρ φ) {i : Nat} {n : Std.U32}
    (hn : (wArena A)[i]? = some (.Literal n))
    (uniq : ∀ (j : Nat) (m : Std.U32), (wArena A)[j]? = some (.Literal m) → u m = u n → j = i)
    (leaf : ∀ (j : Nat) (x : WNode), (wArena A)[j]? = some x → ∀ c ∈ kidsW x, u c ≠ i)
    (regs : ∀ r, ¬ RegHolds S r i) (mem : ∀ e ∈ S.mem.val, e.1.val ≠ i ∧ e.2.2.val ≠ i)
    (heap : ∀ b k w, BeamcProofs.CertCheck.Region.HeapWord b k w S → b.val ≠ i)
    (term : ∀ b k w, BeamcProofs.CertCheck.Region.TermWord b k w S → b.val ≠ i)
    (w : BitVec 64) :
    ∃ E' ρ', Coh Zn R A S E' ρ' φ ∧ ρ' i = w := by
  classical
  obtain ⟨pv, fv, hm, no, sm, m8, reg⟩ := hc
  let ρ' : Nat → BitVec 64 := fun j => if j = i then w else ρ j
  let E' : WEnv := { E with literal := fun m => if m = u n then some w else E.literal m }
  have old : ∀ j, j ≠ i → ρ' j = ρ j := fun j h => if_neg h
  have ne : ∀ (j : Nat) (x : WNode), (wArena A)[j]? = some x → (∀ m, x ≠ .Literal m) → j ≠ i := by
    rintro j x h hl rfl
    rw [hn] at h
    exact hl _ (Option.some.inj h).symm
  have kid : ∀ (j : Nat) (x : WNode) (c : Std.U32), (wArena A)[j]? = some x → c ∈ kidsW x → ρ' (u c) = ρ (u c) :=
    fun j x c h hk => old _ (leaf j x h c hk)
  refine ⟨E', ρ', ⟨?_, ?_, ?_, no, sm, m8, ?_⟩, if_pos rfl⟩
  · refine
      { value := fun j hl hv => ?_
        imm := fun j c h => by rw [old j (ne j _ h (by simp))]; exact pv.imm j c h
        fresh := fun j k h => by rw [old j (ne j _ h (by simp))]; exact pv.fresh j k h
        spEntry := fun j h => by rw [old j (ne j _ h (by simp))]; exact pv.spEntry j h
        ctx := fun j h => by rw [old j (ne j _ h (by simp))]; exact pv.ctx j h
        csr := fun j k h => by rw [old j (ne j _ h (by simp))]; exact pv.csr j k h
        callRet := fun j c k h => by rw [old j (ne j _ h (by simp))]; exact pv.callRet j c k h
        callExc := fun j c h => by rw [old j (ne j _ h (by simp))]; exact pv.callExc j c h
        literal := fun j m h => ?_
        xentry := fun j m h => by rw [old j (ne j _ h (by simp))]; exact pv.xentry j m h
        xret := fun j h => by rw [old j (ne j _ h (by simp))]; exact pv.xret j h
        primDesc := fun j m h => by rw [old j (ne j _ h (by simp))]; exact pv.primDesc j m h
        add := fun j a b h => by
          rw [old j (ne j _ h (by simp)), kid j _ a h (by simp [kidsW]), kid j _ b h (by simp [kidsW])]
          exact pv.add j a b h
        sub := fun j a b h => by
          rw [old j (ne j _ h (by simp)), kid j _ a h (by simp [kidsW]), kid j _ b h (by simp [kidsW])]
          exact pv.sub j a b h
        band := fun j a b h => by
          rw [old j (ne j _ h (by simp)), kid j _ a h (by simp [kidsW]), kid j _ b h (by simp [kidsW])]
          exact pv.band j a b h
        bor := fun j a b h => by
          rw [old j (ne j _ h (by simp)), kid j _ a h (by simp [kidsW]), kid j _ b h (by simp [kidsW])]
          exact pv.bor j a b h
        bxor := fun j a b h => by
          rw [old j (ne j _ h (by simp)), kid j _ a h (by simp [kidsW]), kid j _ b h (by simp [kidsW])]
          exact pv.bxor j a b h
        mul := fun j a b h => by
          rw [old j (ne j _ h (by simp)), kid j _ a h (by simp [kidsW]), kid j _ b h (by simp [kidsW])]
          exact pv.mul j a b h
        shift := fun j s a k op h ho => by
          rw [old j (ne j _ h (by simp)), kid j _ a h (by simp [kidsW])]
          exact pv.shift j s a k op h ho
        load := fun j a e m h he => by
          rw [old j (ne j _ h (by simp)), kid j _ a h (by simp [kidsW])]
          exact pv.load j a e m h he
        setCC := fun j c a b cond r h hcd hr => by
          rw [kid j _ a h (by simp [kidsW]), kid j _ b h (by simp [kidsW])] at hr
          rw [old j (ne j _ h (by simp))]
          exact pv.setCC j c a b cond r h hcd hr
        opaqueOp := fun j k a b x h hx => by
          rw [kid j _ a h (by simp [kidsW]), kid j _ b h (by simp [kidsW])] at hx
          rw [old j (ne j _ h (by simp))]
          exact pv.opaqueOp j k a b x h hx
        loadNarrow := fun j k a ei c m h h1 h2 h3 h4 => by
          rw [old j (ne j _ h (by simp)), kid j _ a h (by simp [kidsW])]
          exact pv.loadNarrow j k a ei c m h h1 h2 h3 h4 }
    · have hj : j ≠ i := by
        rintro rfl
        rw [hn] at hv
        simp [isValueNode] at hv
      rw [old j hj]
      exact pv.value j hl hv
    · by_cases hj : j = i
      · subst hj
        rw [hn] at h
        cases h
        show (if u n = u n then some w else E.literal (u n)) = some (ρ' j)
        rw [if_pos rfl]
        exact congrArg some (if_pos rfl).symm
      · show (if u m = u n then some w else E.literal (u m)) = some (ρ' j)
        rw [if_neg (fun e => hj (uniq j m h e)), old j hj]
        exact pv.literal j m h
  · refine ⟨fun fl p q h => ?_, fun fl p q h => ?_, fun j k ci fl c cond h h1 h2 h3 h4 => ?_⟩
    · rw [kid fl _ p h (by simp [kidsW]), kid fl _ q h (by simp [kidsW])]; exact fv.sub fl p q h
    · rw [kid fl _ p h (by simp [kidsW]), kid fl _ q h (by simp [kidsW])]; exact fv.add fl p q h
    · rw [old j (ne j _ h (by simp))]; exact fv.cond j k ci fl c cond h h1 h2 h3 h4
  · obtain ⟨M, hM, hmem⟩ := hm.mem
    refine ⟨fun r x hx => ?_, hm.flags, ⟨M, hM, ?_⟩, hm.facts.1, fun M' hM' j hj hjf => ?_⟩
    · rw [old x (fun e => regs r (e ▸ hx))]; exact hm.regs r x hx
    · rw [hmem]
      exact (BeamcProofs.CertCheck.SegStep.applyWrites_congr _ M
        (fun e he => ⟨old _ (mem e he).1, old _ (mem e he).2⟩)).symm
    · have hb := mem _ (List.getElem_mem hj)
      rw [old _ hb.1, old _ hb.2]
      exact hm.facts.2 M' hM' j hj hjf
  · refine ⟨reg.stack, reg.ctx, fun b k x hx hh => ?_, fun b k x hx ht => ?_⟩
    · rw [old _ (heap b k x hh)]; exact reg.alloc b k x hx hh
    · rw [old _ (term b k x ht)]; exact reg.term b k x hx ht

/-- **`StepPrem.eff` at the first use of a literal is contradictory**: a write step whose last
write of a register is a `Literal` node the state does not name. -/
theorem eff_literal_false {R R' : Reads} {A : Arena} {S : MState} {ws : List SegWrite}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R A S E ρ φ)
    {r : U32} {i : Nat} (hw : LastWrite ws (.Reg r) i) {n : Std.U32}
    (hn : (wArena A)[i]? = some (.Literal n))
    (uniq : ∀ (j : Nat) (m : Std.U32), (wArena A)[j]? = some (.Literal m) → u m = u n → j = i)
    (leaf : ∀ (j : Nat) (x : WNode), (wArena A)[j]? = some x → ∀ c ∈ kidsW x, u c ≠ i)
    (regs : ∀ r, ¬ RegHolds S r i) (mem : ∀ e ∈ S.mem.val, e.1.val ≠ i ∧ e.2.2.val ≠ i)
    (heap : ∀ b k w, BeamcProofs.CertCheck.Region.HeapWord b k w S → b.val ≠ i)
    (term : ∀ b k w, BeamcProofs.CertCheck.Region.TermWord b k w S → b.val ≠ i)
    (eff : ∀ E ρ φ, Coh Zn R A S E ρ φ → StepEffect (wArena A) E R R' ws) : False := by
  have word : ∀ w : BitVec 64, R'.reg r.val = w := by
    intro w
    obtain ⟨E', ρ', hc', hi⟩ := coh_literal hc hn uniq leaf regs mem heap term w
    have h := (eff E' ρ' φ hc').regW r i hw ρ' hc'.pv
    rw [h, ← hi]
    simp only [evalW, hn, evalNode]
  have := (word 0).symm.trans (word 1)
  exact absurd this (by decide)

/-! ### The same step's `swf` (Fable 12-21): the segment check's exception is missing in `SegWF` -/

/-- **`cohAtP_bifcmp`'s `swf` cannot hold at a real `B_BIFCMP` step**: `SegWF` asks a machine tree of
every written value, and a term comparison `Opaque(OPQ_TERM_CMP_SEG + x, a, b)` is none
(`allowedW`). `check_segment` accepts that write by its own case (`term_cmp_write_ok`). -/
theorem swf_opaque_false {A : WArena} {ws : Slice SegWrite} {k : Nat} (hk : k < ws.val.length)
    (hne : ws.val[k].val ≠ ssa_sym.sym.NONE) {c a b : Std.U32}
    (hn : A[ws.val[k].val.val]? = some (.Opaque c a b))
    (swf : BeamcProofs.CertCheck.Walk.SegWF A ws) : False := by
  cases swf.1 k hk hne with
  | mk hw hal _ _ _ =>
    rw [hn] at hw
    cases hw
    simp [BeamcProofs.CertCheck.EvalStable.allowedW] at hal

end BeamcProofs.CertCheck.BifCmpEffEnv

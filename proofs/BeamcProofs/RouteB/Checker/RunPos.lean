import BeamcProofs.RouteB.Checker.NoTrapRun

/-!
# Where a followed run is at each position (MACRO-FACTS, `called`; LV)

`NoTrapRun.between` keeps of a state between two boundaries only that it is at no `Trap`. MACRO-FACTS asks more of it:
a runtime call the run comes to is a producer's call, a cold stub's or a resolver's. `Pos` says where the machine is:
at an op the producer absorbs (`OnGoto`), at a call of a segment's table (`OnCall`), in the exit of a tail call through
a resolver (`OnTail`), in propagation code (`OnProp`), inside a cold stub or inside a resolver's call. `run_pos` gives it
at every position, from the position at the boundaries (`AtWalk` / `OnProp`); `called_of_pos` is
`MacroEnds.macroFacts_of`'s `called`. Only the steps before the position are used, so the run may be finite.
-/

namespace BeamcProofs.RouteB.Checker.RunPos

open Aeneas Aeneas.Std Result
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.WalkReach
open BeamcProofs.RouteB.Checker.NoTrapRun
open BeamcProofs.Sim

variable {World : Type} {P : WProg World}

/-- **At an op the producer absorbs** in function `g`: a call that goes on without a step. -/
def OnGoto (P : WProg World) (s : MachEv.State World) : Prop :=
  P.prog.funcs[s.func]? = some (P.W s.func).mf.ops.val ∧
    ∃ (ca : Call (P.W s.func).mf (P.W s.func).sigs (P.W s.func).atoms) (q : Usize),
      s.m.pc = ca.pos.val ∧ ca.r = .Ok (.Goto q) ∧
      ca.pA.steps.val.length = ca.pB.steps.val.length ∧ CallOk (P.W s.func).p0 ca

/-- **At a call of a segment's table**: some step of the segment `ci` was pushed by the call at this op. -/
def OnCall (P : WProg World) (s : MachEv.State World) : Prop :=
  s.func < P.nfun ∧ P.prog.funcs[s.func]? = some (P.W s.func).mf.ops.val ∧
    ∃ (ci : Usize) (hs : ci.val < (P.X s.func).segs.val.length) (j : Nat)
      (c : Call (P.W s.func).mf (P.W s.func).sigs (P.W s.func).atoms),
      j < (P.X s.func).segs.val[ci.val].steps.val.length ∧ (P.W s.func).C ci j = some c ∧ c.pos.val = s.m.pc

/-- **In the exit of a tail call through a resolver**, past its window: the `FrameExit` or the `TailJmpInd`. -/
def OnTail (P : WProg World) (s : MachEv.State World) : Prop :=
  (∃ n, opOf P s = some (.FrameExit n)) ∨ ∃ r, opOf P s = some (.TailJmpInd r)

/-- **At an op of a propagation code** (`CutUnwind.unwW`), its `Ret` too. -/
def OnProp (P : WProg World) (s : MachEv.State World) : Prop :=
  ∃ ops pcs j, ∃ (hj : j < pcs.length), P.prog.funcs[s.func]? = some ops ∧
    BeamcProofs.RouteB.Checker.CutUnwind.RunCode P.arch P.prog s.func ops pcs ∧ s.m.pc = pcs[j]

/-- **Where the run is at position `j`.** -/
def Pos (P : WProg World) (st : Nat → MachEv.State World) (j : Nat) : Prop :=
  OnGoto P (st j) ∨ OnCall P (st j) ∨ OnTail P (st j) ∨ OnProp P (st j) ∨ InStub P st j ∨ InWindow P st j ∨
    InHandler P st j ∨ HandlerJump P (st j)

/-- **Over the absorbed ops up to position `j`**: `j` is still on them, or the run came to where they lead, or to an
unwinding jump (`NoTrapRun.reach_upto`). -/
theorem reach_upto {st : Nat → MachEv.State World} {g k0 j : Nat}
    (hfn : P.prog.funcs[g]? = some (P.W g).mf.ops.val) (step : ∀ i, k0 ≤ i → i < j → AbsorbedAt P st g i)
    {x y : Nat × I64} (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 x y) :
    ∀ k, k0 ≤ k → k ≤ j → (st k).func = g → (st k).m.pc = x.1 →
      OnGoto P (st j) ∨ ∃ i, k ≤ i ∧ i ≤ j ∧
        (((st i).func = g ∧ (st i).m.pc = y.1) ∨
          (i < j ∧ (UnwindJump P (st i) ∨ HandlerJump P (st i) ∨ WalkReach.TrampolineJump P (st i)))) := by
  induction a with
  | refl x => exact fun k _ hk hf hp => .inr ⟨k, Nat.le_refl k, hk, .inl ⟨hf, hp⟩⟩
  | goto ca hx hr np lp nc rest ih =>
    intro k h0 hk hf hp
    subst hx
    rcases Nat.lt_or_ge k j with hlt | hge
    · rcases step k h0 hlt ca _ hf hp hr np lp with ⟨hf', hp'⟩ | hu | hh | ht
      · rcases ih (k + 1) (by omega) hlt hf' hp' with h | ⟨i, h1, h2, h⟩
        · exact .inl h
        · exact .inr ⟨i, by omega, h2, h⟩
      · exact .inr ⟨k, Nat.le_refl k, hk, .inr ⟨hlt, .inl hu⟩⟩
      · exact .inr ⟨k, Nat.le_refl k, hk, .inr ⟨hlt, .inr (.inl hh)⟩⟩
      · exact .inr ⟨k, Nat.le_refl k, hk, .inr ⟨hlt, .inr (.inr ht)⟩⟩
    · obtain rfl : k = j := by omega
      left
      unfold OnGoto
      rw [hf]
      exact ⟨hfn, ca, _, hp, hr, np, lp⟩

/-- **From a walk boundary, before the next one** (`NoTrapRun.between`). -/
theorem pos_between {st : Nat → MachEv.State World} {n k j : Nat} (h : AtWalk P st n k) (hj : j ≤ n)
    (hk : k ≤ j) (no : NoB P st k j) : Pos P st j := by
  obtain ⟨⟨g, pin, ci, y, hlt, hg, hpr, hfn, ht, step, -, cutLabel, moved, notEdge, tail, hnd, htr⟩⟩ := h
  have hs : ci.val < (P.X g).segs.val.length := ht.2.1
  have hI : Inv (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0
      (P.X g).segs.val[ci.val].steps.val (P.W g).arF ((P.W g).C ci) := by
    obtain ⟨_, _, _, _, _, hI, _⟩ := ht
    exact hI
  obtain ⟨hf, -, c, d, hfn', -, hc, ⟨ha, -⟩ | tl | ed, -⟩ := ht
  rotate_right
  · exact absurd ed (notEdge c d hc)
  · rcases reach_upto (k0 := k) hfn (fun i h0 hi => step i (by omega) (no (i + 1) (by omega) hi)) ha k (Nat.le_refl k)
        hk (hf.trans hg) rfl with
      h | ⟨i, hki, hij, ⟨hfi, hp⟩ | ⟨hlt', hu⟩⟩
    · exact .inl h
    · rcases Nat.lt_or_ge i j with hij' | hij'
      · by_cases hl : ∃ l, c.op = .Label l
        · obtain ⟨l, hl⟩ := hl
          have hne : i ≠ k := by
            rintro rfl
            exact moved c hc hp l hl
          have hin : InStub P st i := by
            by_contra hin
            obtain ⟨e, he, hpe⟩ := cutLabel c l hc hl
            refine no i (by omega) hij (.inl ⟨?_, hin⟩)
            unfold AtCut
            rw [hfi]
            exact ⟨hlt, e, he, hp.trans hpe⟩
          exact .inr (.inr (.inr (.inr (.inl (stub_stays hin hki hij no)))))
        · have hprod : Produced P (st i) := by
            unfold Produced
            rw [hfi]
            exact ⟨hlt, ci, hs, _, c, hI.lt hc, hc, hp.symm, fun l hl' => hl ⟨l, hl'⟩⟩
          by_cases h1 : InStub P st (i + 1)
          · exact .inr (.inr (.inr (.inr (.inl (stub_stays h1 (by omega) hij' no)))))
          · by_cases h2 : InWindow P st (i + 1)
            · exact .inr (.inr (.inr (.inr (.inr (.inl (window_stays h2 (by omega) hij' no))))))
            · by_cases h3 : AtHandlerResolver P (st i) ∧ (st (i + 1)).m.regs P.arch.retReg = 0
              · obtain ⟨-, hj8⟩ := hnd i (by omega) h3.1 h3.2
                rcases Nat.lt_or_ge (i + 8) j with hgt | hle
                · exact (no (i + 9) (by omega) (by omega) (b_of_handler (hj8 (by omega)))).elim
                · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, by omega, by omega, h3.1, h3.2⟩))))))
              · by_cases h4 : InHandler P st (i + 1)
                · obtain ⟨i0, h1', h2', hr, hz⟩ := h4
                  obtain ⟨-, hj8⟩ := hnd i0 (by omega) hr hz
                  rcases Nat.lt_or_ge (i0 + 8) j with hgt | hle
                  · exact (no (i0 + 9) (by omega) (by omega) (b_of_handler (hj8 (by omega)))).elim
                  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i0, by omega, by omega, hr, hz⟩))))))
                · exact (no (i + 1) (by omega) hij' (b_of_produced hprod h1 h2 h3 h4)).elim
      · obtain rfl : i = j := by omega
        right; left
        unfold OnCall
        rw [hfi]
        exact ⟨hlt, hfn, ci, hs, _, c, hI.lt hc, hc, hp.symm⟩
    · rcases hu with hu | hh | ht
      · exact (no (i + 1) (by omega) hlt' (b_of_unwind hu)).elim
      · exact (no (i + 1) (by omega) hlt' (b_of_handler hh)).elim
      · obtain ⟨i0, rfl, hres, z⟩ := htr i (by omega) ht
        obtain ⟨-, hj8⟩ := hnd i0 (by omega) hres z
        rcases Nat.lt_or_ge (i0 + 8) j with hgt | hle
        · exact (no (i0 + 9) (by omega) (by omega) (b_of_handler (hj8 (by omega)))).elim
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i0, by omega, by omega, hres, z⟩))))))
  · rcases Nat.lt_or_ge k j with h | h
    · exact (no (k + 1) (by omega) h (tail c d hc tl (by omega))).elim
    · obtain rfl : k = j := by omega
      refine .inr (.inr (.inl ?_))
      unfold OnTail
      rcases MidState.tailAt_op (X := P.X g) (by rw [hf]; exact hfn') tl with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [hpr] at h
      · exact .inl ⟨_, h⟩
      · exact .inr ⟨_, h⟩

/-- **From a walk boundary of an infinite run to a later boundary** (`WalkReach.later_of_tgtPc`). -/
theorem later_of_atWalk {st : Nat → MachEv.State World} {k : Nat} (h : AtWalk P st (k + 1) k)
    (step : ∀ g, g < P.nfun → ∀ i, ¬ B P st (i + 1) → AbsorbedAt P st g i)
    (back : ∀ i sb, AtStub P (st i) sb → ∃ j, i < j ∧ AtBack P (st j) sb)
    (hndInf : ∀ i, AtHandlerResolver P (st i) → (st (i + 1)).m.regs P.arch.retReg = 0 →
      HandlerJump P (st (i + 8)))
    (htrInf : ∀ i, WalkReach.TrampolineJump P (st i) → ∃ k', i < k' ∧ B P st k') : ∃ k', k < k' ∧ B P st k' := by
  obtain ⟨⟨g, pin, ci, y, hlt, hg, -, -, ht, -, -, cutLabel, moved, notEdge, tail, -⟩⟩ := h
  by_contra no
  exact no (later_of_tgtPc hlt hg (fun i hi => step g hlt i fun hb => no ⟨i + 1, by omega, hb⟩) back ht cutLabel moved
    notEdge (fun c d hc tl => tail c d hc tl (Nat.lt_succ_self k)) hndInf htrInf)

/-- **Where a run is at every position up to `n`**, given at every boundary a walk position, or an op of a propagation
code whose step ends at a boundary (UNW-BOUNDARY). -/
theorem run_pos {st : Nat → MachEv.State World} {n : Nat} (h0 : B P st 0)
    (atB : ∀ k, k ≤ n → B P st k → AtWalk P st n k ∨ (OnProp P (st k) ∧ (k < n → B P st (k + 1)))) :
    ∀ j, j ≤ n → Pos P st j := by
  intro j hj
  obtain ⟨k, hk, hb, no⟩ := last_boundary h0 j
  rcases atB k (by omega) hb with hw | ⟨ho, hn⟩
  · exact pos_between hw hj hk no
  · rcases Nat.lt_or_ge k j with h | h
    · exact (no (k + 1) (by omega) h (hn (by omega))).elim
    · obtain rfl : k = j := by omega
      exact .inr (.inr (.inr (.inl ho)))

/-- An op of a propagation code is no runtime call. -/
theorem noCall_of_prop {s : MachEv.State World} (h : OnProp P s) :
    P.tbl.calleeAt P.prog s.func s.m.pc = none := by
  obtain ⟨ops, pcs, j, hj, hf, hc, hp⟩ := h
  obtain ⟨-, steps, ⟨last, hl, hret⟩, -⟩ := hc
  have key : ∀ op, ops[pcs[j]]? = some op →
      (∀ a b, op ≠ .CallRt a b) → (∀ a, op ≠ .GrowStack a) → (∀ a b, op ≠ .CallFunc a b) →
      P.tbl.calleeAt P.prog s.func s.m.pc = none := by
    intro op ho h1 h2 h3
    have hop : P.prog.opAt s.func s.m.pc = some op := by
      simp only [MachEv.Prog.opAt, hf, hp, Option.bind_eq_bind, Option.bind_some]
      exact ho
    unfold MachEv.AbiTable.calleeAt
    rw [hop]
    cases op with
    | CallRt a b => exact absurd rfl (h1 a b)
    | GrowStack a => exact absurd rfl (h2 a)
    | CallFunc a b => exact absurd rfl (h3 a b)
    | _ => first | rfl | simp
  rcases Nat.lt_or_ge (j + 1) pcs.length with h | h
  · have hs := steps j h
    generalize pcs[j + 1] = q at hs
    rcases hs with hs | ⟨op, ho, hw, -⟩
    swap
    · exact key op ho (by rintro _ _ rfl; cases hw) (by rintro _ rfl; cases hw) (by rintro _ _ rfl; cases hw)
    cases hs <;> (rename_i ho _; first | exact key _ ho (by simp) (by simp) (by simp) | skip) <;>
      exact key _ (by assumption) (by simp) (by simp) (by simp)
  · have e : pcs[j] = last := by
      rw [List.getLast?_eq_getElem?, show pcs.length - 1 = j by omega, List.getElem?_eq_getElem hj] at hl
      exact Option.some.inj hl
    exact key _ (by rw [e]; exact hret) (by simp) (by simp) (by simp)

/-- **`macroFacts_of`'s `called`**: outside the cold stubs, a runtime call the run comes to is a producer's call. -/
theorem called_of_pos {mabi : MachEv.Abi} {s0 : MachEv.State World} (hP : ProducerOf P)
    {τ : BeamcProofs.Top.Traj (BeamcProofs.RouteB.Checker.CutWholeRuns.edgeW P mabi) s0} {i : Nat}
    (hin : BeamcProofs.Top.InLen τ.len i) (h : Pos P τ.st i) (out : ¬ InStub P τ.st i) {c : MachEv.Callee}
    (hc : P.tbl.calleeAt P.prog (τ.st i).func (τ.st i).m.pc = some c) : Produced P (τ.st i) := by
  rcases h with ⟨hfn, ca, q, hp, hr, -⟩ | ⟨hlt, hfn, ci, hs, j, ca, hj, hC, hp⟩ | h | h | h | h | (⟨i0, h1, h2, hr, z⟩ | hhj)
  · exfalso
    have hop : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some ca.op := call_opAt ca hfn hp
    unfold MachEv.AbiTable.calleeAt at hc
    rw [hop] at hc
    rcases goto_op ca hr with ⟨l, h⟩ | ⟨l, h⟩ | ⟨_, l, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> (rw [h] at hc; simp at hc)
  · refine ⟨hlt, ci, hs, j, ca, hj, hC, hp, fun l hl => ?_⟩
    have hop : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some ca.op := call_opAt ca hfn hp.symm
    unfold MachEv.AbiTable.calleeAt at hc
    rw [hop, hl] at hc
    simp at hc
  · exfalso
    unfold MachEv.AbiTable.calleeAt at hc
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (unfold opOf at h; rw [h] at hc; simp at hc)
  · rw [noCall_of_prop h] at hc; cases hc
  · exact absurd h out
  · rw [(window_state hP hin h).2] at hc; cases hc
  · rw [(handler_state hP hin h1 h2 hr z).2.1] at hc; cases hc
  · obtain ⟨_, _, _, _, _, _, _, hop, _⟩ := hhj
    unfold MachEv.AbiTable.calleeAt at hc
    unfold opOf at hop
    rw [hop] at hc; simp at hc

end BeamcProofs.RouteB.Checker.RunPos

import BeamcProofs.RouteB.Checker.WalkReach

/-!
# No state of a followed run is at a `Trap` (DEAD-NO-TRAP, between two boundaries; LV)

`CertCheck/NoTrap.lean` `no_trap_call` shows, at a walk boundary, that the current step's call is no `Trap`'s.
This file carries it to every state of the run. After a walk boundary `k` (`AtWalk`) and before the next one,
a state is at an op absorbed before the call (`Label`, `Jmp`, a folded `Jcc`, a resolver's `CallInd`), at the
call itself, inside a cold stub, or inside a resolver's call (`between`); none is at a `Trap`:

* an absorbed op by its shape (`goto_op`), the call by `AtWalk`;
* inside a resolver's call by `MacroWindow.window_op`;
* inside a cold stub by `stub`, a premise: `stub_at` accepts no `Trap` (`stub_scan_op`), and the run stays on
  the ops it scanned (T6, with `back`).

A boundary of the unwinding relation (`InProp`, and past an activation's end below a raising callee) is at one op
of the propagation code, and the next state is a boundary again (`AtProp`).

Only the steps before the state asked about are used, so the run may be finite: a run that came to a `Trap`
would be.
-/

namespace BeamcProofs.RouteB.Checker.NoTrapRun

open Aeneas Aeneas.Std Result
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.WalkReach
open BeamcProofs.Sim

variable {World : Type} {P : WProg World}

/-- The state is at no `Trap`. -/
abbrev NoTrap (P : WProg World) (s : MachEv.State World) : Prop := opOf P s ≠ some .Trap

/-- No boundary in `(k, j]`. -/
abbrev NoB (P : WProg World) (st : Nat → MachEv.State World) (k j : Nat) : Prop :=
  ∀ m, k < m → m ≤ j → ¬ B P st m

/-- **Inside a stub, and no boundary since**: still inside. -/
theorem stub_stays {st : Nat → MachEv.State World} {k i j : Nat} (h : InStub P st i) (hk : k ≤ i)
    (hij : i ≤ j) (no : NoB P st k j) : InStub P st j := by
  classical
  obtain ⟨i0, sb, hlt, hat, nb⟩ := h
  refine ⟨i0, sb, by omega, hat, fun m h1 h2 hb => ?_⟩
  have ex : ∃ m, i0 < m ∧ AtBack P (st m) sb := ⟨m, h1, hb⟩
  have hs := Nat.find_spec ex
  have hle : Nat.find ex ≤ m := Nat.find_min' ex ⟨h1, hb⟩
  have hgt : i < Nat.find ex := by
    by_contra hc
    exact nb _ hs.1 (by omega) hs.2
  exact no (Nat.find ex) (by omega) (by omega) (.inr (.inl ⟨i0, sb, hs.1, hat, hs.2,
    fun m' a b c => Nat.find_min ex b ⟨a, c⟩⟩))

/-- **Inside a resolver's call, and no boundary since**: still inside. -/
theorem window_stays {st : Nat → MachEv.State World} {k i j : Nat} (h : InWindow P st i) (hk : k ≤ i)
    (hij : i ≤ j) (no : NoB P st k j) : InWindow P st j := by
  obtain ⟨i0, h1, h2, hr, h3⟩ := h
  refine ⟨i0, by omega, ?_, hr, fun ht => ?_⟩
  · by_contra hc
    exact no (i0 + 4) (by omega) (by omega) (.inr (.inr (.inl ⟨i0, hr, .inl rfl⟩)))
  · have := h3 ht
    by_contra hc
    exact no (i0 + 3) (by omega) (by omega) (.inr (.inr (.inl ⟨i0, hr, .inr ⟨rfl, ht⟩⟩)))

/-- **Over the absorbed ops up to position `j`**: `j` is still on them, at no `Trap`, or the run came to where
they lead, or to an unwinding jump. -/
theorem reach_upto {st : Nat → MachEv.State World} {g k0 j : Nat}
    (hfn : P.prog.funcs[g]? = some (P.W g).mf.ops.val) (step : ∀ i, k0 ≤ i → i < j → AbsorbedAt P st g i)
    {x y : Nat × I64} (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 x y) :
    ∀ k, k0 ≤ k → k ≤ j → (st k).func = g → (st k).m.pc = x.1 →
      NoTrap P (st j) ∨ ∃ i, k ≤ i ∧ i ≤ j ∧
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
      have hop : opOf P (st k) = some ca.op := call_opAt ca (by rw [hf]; exact hfn) hp
      intro ht
      have e : ca.op = .Trap := Option.some.inj (hop.symm.trans ht)
      rcases goto_op ca hr with ⟨l, h⟩ | ⟨l, h⟩ | ⟨_, l, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> (rw [e] at h; cases h)

/-- **The boundary `k` is a position of a function's walk**, whose current call is no `Trap`'s
(`no_trap_call`). The other fields are `later_of_tgtPc`'s premises, asked of the steps before `n` only, `step` of those
that end at no boundary (the `CallInd` after a resolver that answered a function's entry goes there). -/
structure AtWalk (P : WProg World) (st : Nat → MachEv.State World) (n k : Nat) : Prop where
  walk : ∃ (g : Nat) (pin : EntryPin) (ci : Usize) (y : BeamcProofs.RouteB.Checker.Walk.WState),
    g < P.nfun ∧ (P.X g).func = g ∧ (P.X g).prog = P.prog ∧ P.prog.funcs[g]? = some (P.W g).mf.ops.val ∧
    TgtPc (P.X g) (P.W g) pin ci (st k) y ∧
    (∀ i, i < n → ¬ B P st (i + 1) → AbsorbedAt P st g i) ∧
    (∀ c, (P.W g).C ci y.2.2.1.step.val = some c → c.op ≠ .Trap) ∧
    -- `cutLabel` (CUT-POS)
    (∀ c l, (P.W g).C ci y.2.2.1.step.val = some c → c.op = .Label l →
      ∃ e, e < (P.X g).cert.cut.cuts.val.length ∧ c.pos.val = cutPc (P.X g) e) ∧
    -- `moved`
    (∀ c, (P.W g).C ci y.2.2.1.step.val = some c → (st k).m.pc = c.pos.val → ∀ l, c.op ≠ .Label l) ∧
    -- `notEdge`
    (∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → ¬ EdgeAt (P.W g) c (st k) d y) ∧
    -- `tail`
    (∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → TailAt (P.W g) c (st k) d y →
      k < n → B P st (k + 1)) ∧
    -- `hnd` (raised `try/catch` `ApplyMfa` check + cold trampoline window: `i + 1..i + 8`, `HandlerJump` at `i + 8`)
    (∀ i, i < n → AtHandlerResolver P (st i) → (st (i + 1)).m.regs P.arch.retReg = 0 →
      (∀ m, i < m → m < i + 9 → m ≤ n → NoTrap P (st m)) ∧ (i + 8 < n → HandlerJump P (st (i + 8)))) ∧
    -- `htr` (taken cold trampoline jump `q + 2` of `resolver_handler_call_at`: came from `AtHandlerResolver` at `i - 2`)
    (∀ i, i < n → WalkReach.TrampolineJump P (st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (st i0) ∧ (st (i0 + 1)).m.regs P.arch.retReg = 0)

/-- **The boundary `k` is at an op of the propagation code** (`unwW`), whose step ends at a boundary. -/
def AtProp (P : WProg World) (st : Nat → MachEv.State World) (n k : Nat) : Prop :=
  NoTrap P (st k) ∧ (k < n → B P st (k + 1))

/-- An op of the propagation code, its `Ret` too, is no `Trap`. -/
theorem noTrap_of_prop {s : MachEv.State World} {ops : List beamc_core.mach.MachOp} {pcs : List Nat} {j : Nat}
    (hf : P.prog.funcs[s.func]? = some ops)
    (hc : BeamcProofs.RouteB.Checker.CutUnwind.RunCode P.arch P.prog s.func ops pcs)
    (hj : j < pcs.length) (hp : s.m.pc = pcs[j]) : NoTrap P s := by
  intro ht
  have hop : ops[pcs[j]]? = some .Trap := by
    have h := ht
    simp only [opOf, MachEv.Prog.opAt, hf, hp, Option.bind_eq_bind, Option.bind_some] at h
    exact h
  obtain ⟨-, steps, ⟨last, hl, hret⟩, -⟩ := hc
  rcases Nat.lt_or_ge (j + 1) pcs.length with h | h
  · have hs := steps j h
    generalize pcs[j] = p at hs hop
    generalize pcs[j + 1] = q at hs
    rcases hs with hs | ⟨op, h1, hw, -⟩
    · cases hs <;> simp_all
    · rw [hop] at h1
      cases h1
      cases hw
  · have e : pcs[j] = last := by
      rw [List.getLast?_eq_getElem?, show pcs.length - 1 = j by omega, List.getElem?_eq_getElem hj] at hl
      exact Option.some.inj hl
    rw [e, hret] at hop
    cases hop

/-- **From a walk boundary, before the next one**: at no `Trap`, inside a stub, or inside a resolver's call. -/
theorem between {st : Nat → MachEv.State World} {n k j : Nat} (h : AtWalk P st n k) (hj : j ≤ n)
    (hk : k ≤ j) (no : NoB P st k j) : NoTrap P (st j) ∨ InStub P st j ∨ InWindow P st j := by
  obtain ⟨⟨g, pin, ci, y, hlt, hg, hpr, hfn, ht, step, hnt, cutLabel, moved, notEdge, tail, hnd, htr⟩⟩ := h
  have hs : ci.val < (P.X g).segs.val.length := ht.2.1
  have hI : Inv (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0
      (P.X g).segs.val[ci.val].steps.val (P.W g).arF ((P.W g).C ci) := by
    obtain ⟨_, _, _, _, _, hI, _⟩ := ht
    exact hI
  obtain ⟨hf, -, c, d, hfn', -, hc, ⟨ha, -⟩ | tl | ed, -⟩ := ht
  rotate_right
  · exact absurd ed (notEdge c d hc)
  · rcases reach_upto (k0 := k) hfn (fun i h0 hi => step i (by omega) (no (i + 1) (by omega) hi)) ha k
      (Nat.le_refl k) hk (hf.trans hg) rfl with
      h | ⟨i, hki, hij, ⟨hfi, hp⟩ | ⟨hlt', hu⟩⟩
    · exact .inl h
    · have hop : opOf P (st i) = some c.op := call_opAt c (by rw [hfi]; exact hfn) hp
      rcases Nat.lt_or_ge i j with hij' | hij'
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
          exact .inr (.inl (stub_stays hin hki hij no))
        · have hprod : Produced P (st i) := by
            unfold Produced
            rw [hfi]
            exact ⟨hlt, ci, hs, _, c, hI.lt hc, hc, hp.symm, fun l hl' => hl ⟨l, hl'⟩⟩
          by_cases h1 : InStub P st (i + 1)
          · exact .inr (.inl (stub_stays h1 (by omega) hij' no))
          · by_cases h2 : InWindow P st (i + 1)
            · exact .inr (.inr (window_stays h2 (by omega) hij' no))
            · by_cases h3 : AtHandlerResolver P (st i) ∧ (st (i + 1)).m.regs P.arch.retReg = 0
              · obtain ⟨nt, hj8⟩ := hnd i (by omega) h3.1 h3.2
                rcases Nat.lt_or_ge j (i + 9) with hlt9 | hge9
                · exact .inl (nt j (by omega) hlt9 hj)
                · exact (no (i + 9) (by omega) (by omega) (b_of_handler (hj8 (by omega)))).elim
              · by_cases h4 : HandlerJump P (st (i + 1))
                · rcases Nat.lt_or_ge (i + 1) j with hlt1 | hge1
                  · exact (no (i + 2) (by omega) (by omega) (b_of_handler h4)).elim
                  · obtain rfl : j = i + 1 := by omega
                    exact .inl fun e => by
                      obtain ⟨-, -, -, -, -, -, -, hop', -⟩ := h4
                      rw [hop'] at e; cases e
                · exact (no (i + 1) (by omega) hij' (b_of_produced hprod h1 h2 h3 h4)).elim
      · obtain rfl : i = j := by omega
        exact .inl fun e => hnt c hc (Option.some.inj (hop.symm.trans e))
    · rcases hu with hu | hh | ht
      · exact (no (i + 1) (by omega) hlt' (b_of_unwind hu)).elim
      · exact (no (i + 1) (by omega) hlt' (b_of_handler hh)).elim
      · obtain ⟨i0, rfl, hres, z⟩ := htr i (by omega) ht
        obtain ⟨nt, hj8⟩ := hnd i0 (by omega) hres z
        rcases Nat.lt_or_ge j (i0 + 9) with hlt9 | hge9
        · exact .inl (nt j (by omega) hlt9 hj)
        · exact (no (i0 + 9) (by omega) (by omega) (b_of_handler (hj8 (by omega)))).elim
  · rcases Nat.lt_or_ge k j with h | h
    · exact (no (k + 1) (by omega) h (tail c d hc tl (by omega))).elim
    · obtain rfl : k = j := by omega
      left
      intro e
      rcases MidState.tailAt_op (X := P.X g) (by rw [hf]; exact hfn') tl with ⟨_, h⟩ | ⟨_, h⟩ <;>
        (rw [hpr] at h; have := h.symm.trans e; cases this)

/-- **DEAD-NO-TRAP along a run**: at every position up to `n` the machine is at no `Trap`, given at every
boundary a walk position or a propagation op (the guard's relation), and that no state inside a cold stub
is at one (T6). -/
theorem no_trap_run {st : Nat → MachEv.State World} {n : Nat} (h0 : B P st 0)
    (atB : ∀ k, k ≤ n → B P st k → AtWalk P st n k ∨ AtProp P st n k)
    (stub : ∀ j, j ≤ n → InStub P st j → NoTrap P (st j))
    (window : ∀ j, j ≤ n → InWindow P st j → NoTrap P (st j)) :
    ∀ j, j ≤ n → NoTrap P (st j) := by
  intro j hj
  obtain ⟨k, hk, hb, no⟩ : ∃ k, k ≤ j ∧ B P st k ∧ NoB P st k j := by
    clear hj
    induction j with
    | zero => exact ⟨0, Nat.le_refl 0, h0, fun m h1 h2 => by omega⟩
    | succ j ih =>
      by_cases h : B P st (j + 1)
      · exact ⟨j + 1, Nat.le_refl _, h, fun m h1 h2 => by omega⟩
      · obtain ⟨k, hk, hb, no⟩ := ih
        refine ⟨k, by omega, hb, fun m h1 h2 => ?_⟩
        rcases Nat.lt_or_ge j m with h' | h'
        · obtain rfl : m = j + 1 := by omega
          exact h
        · exact no m h1 h'
  rcases atB k (by omega) hb with hw | ⟨ho, hn⟩
  · rcases between hw hj hk no with h | h | h
    · exact h
    · exact stub j hj h
    · exact window j hj h
  · rcases Nat.lt_or_ge k j with h | h
    · exact (no (k + 1) (by omega) h (hn (by omega))).elim
    · obtain rfl : k = j := by omega
      exact ho

/-- `window` of `no_trap_run`, for a run of the machine. -/
theorem noTrap_window {mabi : MachEv.Abi} {s0 : MachEv.State World} (hP : ProducerOf P)
    {τ : BeamcProofs.Top.Traj (BeamcProofs.RouteB.Checker.CutWholeRuns.edgeW P mabi) s0} {j : Nat}
    (hin : BeamcProofs.Top.InLen τ.len j) (hw : InWindow P τ.st j) : NoTrap P (τ.st j) := by
  obtain ⟨-, op, ho, h⟩ := window_op hP hin hw
  intro ht
  have e : op = .Trap := Option.some.inj (ho.symm.trans ht)
  subst e
  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h

end BeamcProofs.RouteB.Checker.NoTrapRun

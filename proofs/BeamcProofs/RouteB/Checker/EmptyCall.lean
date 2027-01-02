import BeamcProofs.RouteB.Checker.EmptyWire

/-!
# The empty steps at a call, its return and a callee's entry (EMPTY-STEPS; LV)

What `StepW` asks of the positions at the ends of a piece, beside `EmptyWire.plain_next`:

* **a resume point** (`WContract`'s `.resume`): the path's step before it is a `Barrier` (`barrier_at`: the
  resume's choices are those of a listed path up to a call), so `EmptyPos` holds there (`emptyPos_resume`), and where a
  callee returned the position is no cut point (`notCut_returns`), which `atrav_resume` asks;
* **after a runtime call that returned** (`StepW`'s `.rtcall`): `rtcall_next`, from `plain_next`;
* **a callee's entry** (`StepW`'s `.call` and `.tail`): the call's step enters it at a cut point with nothing left of the
  caller's path, so the cut point is `(i + 1, 0)` (`cutAt_entered`).

Named premises: `segs` (the program is built with each path's own segment, `WProg.seg`), `np` (UNW-BOUNDARY: the
callee did not raise).
-/

namespace BeamcProofs.RouteB.Checker.EmptyCall

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutChecked (EmptyPos RunAt emptyPos_congr)
open BeamcProofs.CertCheck.CutShape (choiceAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BranchHopOf (InRes)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyArrive
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-! ## The resume points -/

/-- **A listed path's segment is its cut's.** -/
def SegsOk (P : WProg World) (g : Nat) : Prop :=
  ∀ p ∈ P.paths g, (P.X g).segs.val[p.shape.startCut]? = some (P.seg g p)

/-- A call or runtime call step is a `Barrier`. -/
theorem barrier_of_kind {s : opt_verify.seg.Segment} {st : Nat}
    (h : kindOfStep s st = .call ∨ kindOfStep s st = .rtcall) :
    ∀ a, s.steps.val[st]? = some a → ∃ b r1 r2 v, a.kind = .Barrier b r1 r2 v := by
  intro a ha
  unfold kindOfStep at h
  rw [ha] at h
  cases hk : a.kind with
  | Barrier b r1 r2 v => exact ⟨b, r1, r2, v, rfl⟩
  | End =>
    simp only [hk] at h
    rcases h with h | h <;> (split at h <;> cases h)
  | _ => simp [hk] at h

/-- **What a resume point is**: just after a call step of a listed path, whose choices up to it are the resume's. -/
theorem resume_path {g c : Nat} {ch : List Nat} (h : WCut.resume g c ch ∈ resumes P) :
    g < P.nfun ∧ ∃ p ∈ P.paths g, ∃ i, p.shape.startCut = c ∧ ch = chOf p (i + 1) ∧ i < p.shape.len ∧
      (P.kind g p i = .call ∨ P.kind g p i = .rtcall) := by
  unfold resumes at h
  obtain ⟨g', hg, h⟩ := List.mem_flatMap.mp h
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
  obtain ⟨s, hs, h⟩ := List.mem_map.mp h
  obtain ⟨rfl, hc, hch⟩ := WCut.resume.inj h
  obtain ⟨hs, hs0⟩ := List.mem_filter.mp hs
  unfold starts at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · simp at hs0
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hi, hk⟩ := List.mem_filter.mp hi
  exact ⟨List.mem_range.mp hg, p, hp, i, hc, hch.symm, List.mem_range.mp hi, by simpa using hk⟩

theorem mem_resumes {g i : Nat} {p : CPath} (hg : g < P.nfun) (hp : p ∈ P.paths g) (hi : i < p.shape.len)
    (hk : P.kind g p i = .call ∨ P.kind g p i = .rtcall) :
    WCut.resume g p.shape.startCut (chOf p (i + 1)) ∈ resumes P := by
  refine List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr
    ⟨i + 1, List.mem_filter.mpr ⟨?_, by simp⟩, rfl⟩⟩⟩
  exact List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simpa using hk⟩, rfl⟩)

/-- The choices of a resume point are the path's. -/
theorem shiftCh_chOf {p : CPath} {s j : Nat} {π : Nat → Nat} (h : j < s) : shiftCh (chOf p s) π j = p.choice j := by
  unfold shiftCh
  rw [chOf_length, if_pos h]
  simp [chOf, List.getD, List.getElem?_map, List.getElem?_range h]

/-- **Every accepted run with the choices of a listed path up to its call `i` makes a `Barrier` there.** -/
theorem barrier_at (tr : P.TraceOk) {g : Nat} (segs : SegsOk P g) {p : CPath} (hp : p ∈ P.paths g) {i : Nat}
    (hi : i < p.shape.len) (hk : P.kind g p i = .call ∨ P.kind g p i = .rtcall) {π : Nat → Nat}
    (hπ : ∀ j < i, π j = p.choice j) {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    {t : List (Nat × Nat)} (hr : RunAt (P.X g) p.shape.startCut π i pi ci ar0 w0 t)
    (hs : ci.val < (P.X g).segs.val.length) {n ch : Nat} {a : SymStep} (hn : t[i]? = some (n, ch))
    (ha : (P.X g).segs.val[ci.val].steps.val[n]? = some a) : ∃ b r1 r2 v, a.kind = .Barrier b r1 r2 v := by
  obtain ⟨hcc, -, ⟨_, _, r⟩, hl, hch⟩ := hr
  obtain ⟨⟨a1, r1⟩, hl1, hc1⟩ := tr.1 g p hp
  have hsg : (P.X g).segs.val[ci.val] = P.seg g p := by
    have h := segs p hp
    rw [← hcc, List.getElem?_eq_getElem hs] at h
    exact Option.some.inj h
  rw [hsg] at r ha
  rw [hl1] at hi
  have hit : i < t.length := by omega
  have he := armRun_det_fst r1 r i hi hit (fun j h1 h2 hj => by
    have h3 : choiceAt t j = choiceAt (P.trace g p) j := by
      rw [hch j (by omega), hπ j hj, hc1 j]
    simpa [choiceAt, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using h3.symm)
  rw [List.getElem?_eq_getElem hit] at hn
  have hn1 : (t[i]).1 = n := congrArg Prod.fst (Option.some.inj hn)
  refine barrier_of_kind (st := n) ?_ a ha
  unfold WProg.kind kindOfTrace at hk
  rw [List.getElem?_eq_getElem hi] at hk
  simp only [Option.map_some, Option.getD_some] at hk
  rw [← hn1, ← he]
  exact hk

/-- **`EmptyPos` at a resume point**, whatever brought the run there. -/
theorem emptyPos_resume (tr : P.TraceOk) {g c : Nat} {ch : List Nat} (h : WCut.resume g c ch ∈ resumes P)
    (segs : SegsOk P g) (T : TableOf P g)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    (Cut : Nat × Nat → Prop) (k' : Nat) (ncl2 : ¬ Cut (k', 2)) :
    EmptyPos (P.X g) (P.W g) Cut c (shiftCh ch (fun _ => 0)) ch.length (k', 0) := by
  obtain ⟨-, p, hp, i, rfl, rfl, hi, hk⟩ := resume_path h
  rw [chOf_length]
  exact emptyPos_barrier T.noErr sf T.inv (fun pi ci ar0 w0 t hr hs n ch a hn ha =>
    barrier_at tr segs hp hi hk (fun j hj => shiftCh_chOf (by omega)) hr hs hn ha) ncl2

/-! ## Where a callee returned -/

/-- **Only the end of an activation loses a frame** (`nr`: no runtime call restarts the process, `abiTable_noRestart`). -/
theorem atEnd_of_pop {s s' : MachEv.State World} {tr : Trace}
    (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart) (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    (hf : s'.frames.length < s.frames.length) : AtEnd P s := by
  cases h with
  | ret _ hop _ => exact ⟨_, hop, trivial⟩
  | xret _ hop _ _ => exact ⟨_, hop, trivial⟩
  | rtCall _ _ _ hrow =>
    exfalso
    unfold MachEv.RowSat at hrow
    obtain ⟨hres, -⟩ := hrow
    split at hres
    · obtain ⟨-, -, h, -⟩ := hres
      rw [h] at hf
      exact Nat.lt_irrefl _ hf
    · obtain ⟨-, -, h, -⟩ := hres
      rw [h] at hf
      exact Nat.lt_irrefl _ hf
    · next h => exact nr _ h
  | _ => first
    | exact absurd hf (Nat.lt_irrefl _)
    | (simp only [List.length_cons] at hf; omega)

/-- **Where a callee returned the position is no cut point** (`atrav_resume`'s `hw`): at a cut's `Label` the caller's
path has its `End Edge` left. -/
theorem notCut_returns (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart) {R : WRun P mabi} (hC : R.Cut = CutAt P R.T.st) {x : Nat × Nat} {kr : Nat}
    (h : R.Returns x kr) (np : ¬ InProp P R.T.st kr) : ¬ R.Cut (kr, 0) := by
  obtain ⟨-, -, -, hd, ⟨kc, hk, hlt, -, deep⟩, hlen⟩ := h
  obtain ⟨i, rfl⟩ : ∃ i, kr = i + 1 := ⟨kr - 1, by omega⟩
  have hf : (R.T.st (i + 1)).frames.length < (R.T.st i).frames.length := by
    rw [hd]
    exact deep i (by omega) (by omega)
  have hs : MachEvStep P.arch mabi P.prog P.tbl P.runtime (R.T.st i) (R.T.ev i) (R.T.st (i + 1)) :=
    R.T.step i (hlen i (by omega))
  rw [hC]
  rintro ⟨hc, h⟩
  have h2 : 0 < arr P R.T.st (i + 1) := arr_ret_pos hc np (atEnd_of_pop nr hs hf) hf
  rw [← h] at h2
  omega

/-- **The caller's position when its callee has returned**: the traversal and `EmptyPos` of `WContract`'s `.resume`. -/
theorem resume_pos (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart) (tr : P.TraceOk) {R : WRun P mabi}
    (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) {g c k0 kr : Nat} {ch : List Nat}
    {x : Nat × Nat} (h : WCut.resume g c ch ∈ resumes P) (segs : SegsOk P g) (T : TableOf P g)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    (trav : R.Trav g c k0 (ch.length - 1) x) (ret : R.Returns x kr)
    (np : ¬ Raising P R.T.st kr) :
    R.Trav g c k0 ch.length (kr, 0) ∧
      EmptyPos (P.X g) (P.W g) R.Cut c (shiftCh ch (fun _ => 0)) ch.length (kr, 0) := by
  refine ⟨⟨?_, trav.2.1, by rw [hU]; exact np⟩, emptyPos_resume tr h segs T sf _ kr ?_⟩
  · have h1 := atrav_resume R trav.1 ret (notCut_returns nr hC ret (not_inProp_of np))
    obtain ⟨-, p, -, i, -, rfl, -⟩ := resume_path h
    rw [chOf_length] at h1 ⊢
    exact h1
  · intro hc2
    rw [hC] at hc2
    have h2 : 2 = arr P R.T.st kr := hc2.2
    unfold arr at h2
    split at h2
    · rename_i hcl
      obtain ⟨i', h', ⟨⟨_, _, hop', -⟩, -⟩, -⟩ := hcl.2.2
      obtain ⟨-, -, -, hd, ⟨kc, hk, hlt, -, deep⟩, hlen⟩ := ret
      have hf : (R.T.st (i' + 1)).frames.length < (R.T.st i').frames.length := by
        rw [← h', hd]; exact deep i' (by omega) (by omega)
      have hs : MachEvStep P.arch mabi P.prog P.tbl P.runtime (R.T.st i') (R.T.ev i') (R.T.st (i' + 1)) :=
        R.T.step i' (hlen i' (by omega))
      obtain ⟨op, hop, hend⟩ := atEnd_of_pop nr hs hf
      rw [hop] at hop'; cases hop'
      simp [EndOp] at hend
    · split at h2 <;> omega

/-- **The position after a runtime call that returned** (`StepW`'s `.rtcall`), from what `EmptyWire.plain_next` gives at
the step. -/
theorem rtcall_next {R : WRun P mabi} {g c k0 i : Nat} {π : Nat → Nat} {p : CPath} {k k' : Nat × Nat}
    {ev : List (semM P mabi).Ev} (hg : g < P.nfun) (hp : p ∈ P.paths g) (hx : Extends p c π i)
    (hk : P.kind g p i = .rtcall) (trav : R.Trav g c k0 i k) (hop : R.T.hop R.B R.E k ev k')
    (nx : (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ R.U k'.1) ∧
      EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k') :
    WCut.resume g c (chOf p (i + 1)) ∈ resumes P ∧ R.Trav g c k0 (chOf p (i + 1)).length k' ∧
      EmptyPos (P.X g) (P.W g) R.Cut c (shiftCh (chOf p (i + 1)) (fun _ => 0)) (chOf p (i + 1)).length k' := by
  obtain ⟨rfl, hi, hch⟩ := hx
  rw [chOf_length]
  refine ⟨mem_resumes hg hp hi (.inr hk), ⟨.hop trav.1 hop nx.1.1 nx.1.2.1, trav.2.1, nx.1.2.2⟩,
    emptyPos_congr nx.2 fun j hj => ?_⟩
  rw [shiftCh_chOf hj]
  unfold push
  split
  · next h => rw [h]
  · exact hch j (by omega)

/-! ## Propagation codes -/

/-- **A macro step enters no propagation code** (UNW-BOUNDARY), from outside one, by a last op, at `i`, that is neither
a call nor an unwinding jump: the positions between are no boundary, so in none either. -/
theorem np_step {st : Nat → MachEv.State World} {k i : Nat} (hlt : k < i + 1)
    (nB : ∀ j, k < j → j < i + 1 → ¬ B P st j) (np : ¬ InProp P st k)
    (off : P.tbl.calleeAt P.prog (st i).func (st i).m.pc = none) (nu : ¬ UnwindJump P (st i)) :
    ¬ InProp P st (i + 1) := by
  have npi : ¬ InProp P st i := by
    rcases Nat.lt_or_ge k i with h | h
    · exact fun hi => nB i h (Nat.lt_succ_self i) (.inr (.inr (.inr (.inl hi))))
    · obtain rfl : i = k := by omega
      exact np
  rintro (⟨m, hm, hj, ch⟩ | ⟨m, hm, h2, hr, z⟩)
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h | rfl
    · exact npi (.inl ⟨m, h, hj, fun q h1 h2 => ch q h1 (by omega)⟩)
    · rcases hj with h | ⟨c, h, -⟩
      · exact nu h
      · cases off.symm.trans h
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h | rfl
    · exact npi (.inr ⟨m, h, by omega, hr, z⟩)
    · obtain ⟨⟨_, hc, -⟩, -⟩ := hr
      cases off.symm.trans hc

/-! ## A callee's entry -/

/-- The state just after a direct call or tail call of a function: at the function's first op, with a frame more at a
call, the same frames at a tail call. -/
theorem entered {s s' : MachEv.State World} {tr : Trace}
    (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') {f : U32}
    (hop : (∃ n, opOf P s = some (.CallFunc f n)) ∨ opOf P s = some (.TailJmpFunc f))
    (nt : P.tbl.thunkOf f.val = none) :
    s'.func = f.val ∧ s'.m.pc = 0 ∧ ((∃ n, opOf P s = some (.CallFunc f n)) → s.frames.length < s'.frames.length) ∧
      s.frames.length ≤ s'.frames.length := by
  unfold opOf at hop ⊢
  cases h with
  | localOp _ hops h' =>
    exfalso
    rcases hop with ⟨n, h⟩ | h <;> exact BeamcProofs.Sim.F0.opAt_nonLocal hops h' h trivial
  | rtCall _ hc =>
    exfalso
    rcases hop with ⟨n, h⟩ | h <;> simp [MachEv.AbiTable.calleeAt, h, nt] at hc
  | callFunc _ h1 _ _ _ hp =>
    rename_i f' sp m' _ _ _ _
    obtain ⟨-, -, -, hpc, -⟩ := hp
    have e : f' = f := by
      rcases hop with ⟨n, h⟩ | h
      · rw [h1] at h; exact (beamc_core.mach.MachOp.CallFunc.inj (Option.some.inj h)).1
      · rw [h1] at h; cases h
    subst e
    exact ⟨rfl, hpc, fun _ => Nat.lt_succ_self _, Nat.le_succ _⟩
  | tailFunc _ h1 _ _ hp =>
    rename_i f' m' _ _ _
    obtain ⟨-, -, hpc, -⟩ := hp
    have e : f' = f := by
      rcases hop with ⟨n, h⟩ | h
      · rw [h1] at h; cases h
      · rw [h1] at h; exact beamc_core.mach.MachOp.TailJmpFunc.inj (Option.some.inj h)
    subst e
    exact ⟨rfl, hpc, (fun ⟨n, h⟩ => by rw [h1] at h; cases h), Nat.le_refl _⟩
  | _ =>
    exfalso
    rcases hop with ⟨n, h⟩ | h <;> simp_all

/-- **A callee's entry is a cut point with no empty step before it.** `i`: the call's op, outside a cold stub and a
resolver's ops (`EmptyArrive.leads_call`'s way to a call). -/
theorem cutAt_entered {st : Nat → MachEv.State World} {i : Nat} {tr : Trace}
    (hs : MachEvStep P.arch mabi P.prog P.tbl P.runtime (st i) tr (st (i + 1))) {f : U32}
    (hop : (∃ n, opOf P (st i) = some (.CallFunc f n)) ∨ opOf P (st i) = some (.TailJmpFunc f))
    (nt : P.tbl.thunkOf f.val = none) (nst : ¬ InStub P st i) (nr : ¬ InRes P st i)
    (hat : AtCut P (st (i + 1))) : CutAt P st (i + 1, 0) := by
  obtain ⟨-, -, hlt, hle⟩ := entered hs hop nt
  have nj : ∀ sb, ¬ AtStub P (st i) sb := by
    rintro sb ⟨cd, l, h, -⟩
    rcases hop with ⟨n, h'⟩ | h' <;> cases h.symm.trans h'
  have hns : ¬ InStub P st (i + 1) := by
    rintro ⟨i0, sb, h, ha, nob⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h0 | rfl
    · exact nst ⟨i0, sb, h0, ha, fun m a b => nob m a (by omega)⟩
    · exact nj sb ha
  have hnb : ¬ StubBack P st (i + 1) := by
    rintro ⟨i0, sb, h, ha, -, nob⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h0 | rfl
    · exact nst ⟨i0, sb, h0, ha, fun m a b => nob m a (by omega)⟩
    · exact nj sb ha
  have hw : ¬ AfterWindow P st (i + 1) := by
    rintro ⟨i0, rs, h⟩
    have h0 : i0 < i ∧ i < i0 + 4 := by omega
    exact nr ⟨i0, h0.1, h0.2, rs.1, fun ⟨_, _, z, _⟩ => rs.2 z⟩
  refine ⟨⟨hat, hns⟩, ?_⟩
  show 0 = arr P st (i + 1)
  rcases hop with hc | ht
  · exact (arr_enter hnb (fun h => hw h.1) (hlt hc)).symm
  · unfold arr
    have hna : ¬ (Cut P st (i + 1) ∧ ¬ InProp P st (i + 1) ∧ HandlerClobArr P st (i + 1)) := by
      rintro ⟨-, -, i', h, ⟨⟨_, _, ho, -⟩, -⟩, -⟩
      obtain rfl : i' = i := by omega
      rw [ht] at ho
      cases ho
    have hnb' : ¬ (Cut P st (i + 1) ∧ ¬ InProp P st (i + 1) ∧ Arrived P st (i + 1)) := by
      rintro ⟨-, -, h | h | ⟨i', h, -, -, hf, -⟩ | ⟨i', h, -, hl⟩ | ⟨i', h, hj, -⟩⟩
      · exact hnb h
      · exact hw h.1
      · obtain rfl : i' = i := by omega
        exact hf f ht
      · obtain rfl : i' = i := by omega
        omega
      · obtain rfl : i' = i := by omega
        obtain ⟨_, _, l', -, -, -, -, hh, -⟩ := hj
        rw [ht] at hh
        cases hh
    rw [ite_eq_right hna, ite_eq_right hnb']

end BeamcProofs.RouteB.Checker.EmptyCall

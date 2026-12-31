import BeamcProofs.CertCheck.HomesStart
import BeamcProofs.CertCheck.InstrSymGrows
import BeamcProofs.CertCheck.AliveStart
import BeamcProofs.CertCheck.BootEntry

/-!
# The cut walk's preamble only grows the arena (`START-GROWS`, LV)

`HomesStart.StartGrows`: after `csr_home_nodes`, the preamble (`CutContract.StartRun`) builds nodes
only by `intern` / `imm` / `add` / `alu` and by `wexpand` / `reg_get`, each of which only grows the
arena (`AddSound.Grows`: the old nodes are a prefix, overflow is kept):

* `instr_sym` (`ssa_sym.ssa.instr_sym`, `instr_sym_ext`, `path_check.instr_sym`: `InstrSymGrows`), under `const_node`;
* `start_alive` (`AliveStart.startAlive_named`);
* `start_loc`: `meaning_node`, `wexpand`, `start_term`, `loc_node`; its loop `path_loop0`;
* the heap register's `reg_get`; `start_facts` (`fix_lit`).

The step tactic is `SegprodGrows`' (`g_leaf`), with these functions' lemmas added.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.StartGrows

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.CertCheck.SegprodTrace

/-! ## `const_node` -/

theorem constInner_grows {fi : BeamcCore.Opt.ssa.FuncId} {i i1 : U32} {i2 : U16}
    {cc : BeamcCore.Opt.ssa.CallConv} {v v1 v3 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType}
    {v2 : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock} {u out : U32} {b k : Usize} {ar : XA} {y : XA × U32}
    (h : certcheck_mach.path_check.const_node_loop0_loop0 ar fi i i1 i2 cc v v1 v2 v3 u out b k =
      ok y) : Grows ar y.1 := by
  unfold certcheck_mach.path_check.const_node_loop0_loop0 at h
  refine loop_success
    (fun (x : XA × U32 × Usize) => certcheck_mach.path_check.const_node_loop0_loop0.body fi i i1 i2
      cc v v1 v2 v3 u b x.1 x.2.1 x.2.2)
    (fun x => Grows ar x.1) (fun y => Grows ar y.1) ?_ ?_ (ar, out, k) y (Grows.refl _) h
  · rintro ⟨a, o, j⟩ x' g step
    unfold certcheck_mach.path_check.const_node_loop0_loop0.body at step
    dsimp only at step g
    obtain ⟨sb, -, step⟩ := (bind_eq_ok _ _ _).mp step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨ins, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨b1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a1, o1⟩, hm, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at e
        subst e
        refine g.trans ?_
        split at hm
        · obtain ⟨s, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
          obtain ⟨⟨s1, a2⟩, hi, hm⟩ := (bind_eq_ok _ _ _).mp hm
          try dsimp only at hm
          obtain ⟨i5, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
          have e := Result.ok_injective hm
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, -⟩ := e
          exact instrSym_grows hi
        · have e := Result.ok_injective hm
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, -⟩ := e
          exact Grows.refl _
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨a, o, j⟩ y g step
    unfold certcheck_mach.path_check.const_node_loop0_loop0.body at step
    dsimp only at step g
    obtain ⟨sb, -, step⟩ := (bind_eq_ok _ _ _).mp step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e
        exact g
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact g

/-- **`const_node` only grows the arena.** -/
theorem constNode_grows {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {u r : U32}
    (h : certcheck_mach.path_check.const_node ar f u = ok (r, ar')) : Grows ar ar' := by
  unfold certcheck_mach.path_check.const_node certcheck_mach.path_check.const_node_loop0 at h
  refine loop_success
    (fun (x : XA × U32 × Usize) => certcheck_mach.path_check.const_node_loop0.body f u x.1 x.2.1 x.2.2)
    (fun x => Grows ar x.1) (fun y => Grows ar y.2) ?_ ?_ (ar, ssa_sym.sym.NONE, 0#usize) (r, ar')
    (Grows.refl _) h
  · rintro ⟨a, o, j⟩ x' g step
    unfold certcheck_mach.path_check.const_node_loop0.body at step
    dsimp only at step g
    split at step
    · split at step
      · obtain ⟨⟨a1, o1⟩, hi, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at e
        subst e
        exact g.trans (constInner_grows hi)
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨a, o, j⟩ y g step
    unfold certcheck_mach.path_check.const_node_loop0.body at step
    dsimp only at step g
    split at step
    · split at step
      · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e
        exact g
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact g

/-! ## `start_loc` -/

theorem meaningNode_grows {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction}
    {mng : BeamcCore.Opt.certfmt.LocMeaning} {v : U32}
    (h : certcheck_mach.path_check.meaning_node ar f mng = ok (v, ar')) : Grows ar ar' := by
  unfold certcheck_mach.path_check.meaning_node at h
  cases mng with
  | Val a e =>
    simp only at h
    unfold certcheck_mach.path_check.val_expr at h
    cases e with
    | Val u => exact val_grows h
    | Const u => exact constNode_grows h
    | _ =>
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact Grows.refl _
  | EntryWord reg =>
    simp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exact intern_grows' h

theorem wexpand_grows {ar ar' : XA} {lits : certcheck_word.Lits} {alive : Slice U32} {n epoch r : U32} {work work' : U64}
    (h : certcheck_word.wexpand ar lits alive n epoch work = ok (r, ar', work')) : Grows ar ar' := by
  have g := (BeamcProofs.RouteB.Cut.Wexpand.wexpand_sound_of
    (Good := BeamcProofs.CertCheck.BootEntry.ValSelf)
    (fun _ _ _ _ g v => BeamcProofs.CertCheck.BootEntry.valSelf_mono g v)
    (BeamcProofs.CertCheck.BootEntry.rowSound_valSelf _ _ _) h).1
  exact ⟨g.1, g.2⟩

theorem startTerm_grows {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {mng : BeamcCore.Opt.certfmt.LocMeaning}
    {st st' : certcheck_mach.MState}
    (h : certcheck_mach.path_check.start_term ar f mng st = ok (ar', st')) : Grows ar ar' := by
  have g := (BeamcProofs.CertCheck.BootEntry.start_term_spec h).1
  exact ⟨g.1, g.2⟩

theorem locNode_grows {ar ar' : XA} {l : BeamcCore.Opt.certfmt.MachLoc} {o}
    (h : certcheck_mach.path_check.loc_node ar l = ok (o, ar')) : Grows ar ar' := by
  unfold certcheck_mach.path_check.loc_node at h
  cases l <;> simp only at h <;> grows_auto0

/-- **`start_loc` only grows the arena.** -/
theorem startLoc_grows {ar ar' : XA} {f : BeamcCore.Opt.ssa.SsaFunction}
    {p : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning} {st st' : certcheck_mach.MState} {work work' : U64}
    {code : U8} {alive : Slice U32}
    (h : certcheck_mach.path_check.start_loc ar f p st alive work = ok (code, ar', st', work')) :
    Grows ar ar' := by
  obtain ⟨l, mng⟩ := p
  unfold certcheck_mach.path_check.start_loc at h
  change Aeneas.Std.bind (certcheck_mach.path_check.meaning_node ar f mng) _ = _ at h
  obtain ⟨⟨v, ar1⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
  refine (meaningNode_grows hm).trans ?_
  change (if v = ssa_sym.sym.NONE then _ else _) = _ at h
  by_cases hv : v = ssa_sym.sym.NONE
  · rw [if_pos hv] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, -⟩ := e
    exact Grows.refl _
  rw [if_neg hv] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar2, work1, w⟩, hw2, h⟩ := (bind_eq_ok _ _ _).mp h
  have g2 : Grows ar1 ar2 := by
    cases mng with
    | Val a e =>
      change Aeneas.Std.bind (certcheck_word.wexpand _ _ _ _ _ _) _ = _ at hw2
      obtain ⟨⟨w1, ar3, work2⟩, hwe, hw2⟩ := (bind_eq_ok _ _ _).mp hw2
      change ok _ = ok _ at hw2
      have e := Result.ok_injective hw2
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, -, -⟩ := e
      exact wexpand_grows hwe
    | EntryWord _ =>
      have e := Result.ok_injective hw2
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, -, -⟩ := e
      exact Grows.refl _
  refine g2.trans ?_
  change (if w = ssa_sym.sym.NONE then _ else _) = _ at h
  by_cases hw : w = ssa_sym.sym.NONE
  · rw [if_pos hw] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, -⟩ := e
    exact Grows.refl _
  rw [if_neg hw] at h
  obtain ⟨⟨ar3, st1⟩, hst, h⟩ := (bind_eq_ok _ _ _).mp h
  refine (startTerm_grows hst).trans ?_
  cases l with
  | Reg r =>
    change Aeneas.Std.bind (certcheck_mach.reg_set st1 r w) _ = _ at h
    obtain ⟨st2, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, -⟩ := e
    exact Grows.refl _
  | Slot a =>
    change Aeneas.Std.bind (certcheck_mach.path_check.loc_node ar3 _) _ = _ at h
    obtain ⟨⟨o, ar4⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    refine (locNode_grows hl).trans ?_
    cases o with
    | none =>
      change ok _ = _ at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, -⟩ := e
      exact Grows.refl _
    | some pr =>
      change Aeneas.Std.bind (alloc.vec.Vec.push st1.mem _) _ = _ at h
      obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change ok _ = _ at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, -⟩ := e
      exact Grows.refl _
  | CtxWord a =>
    change Aeneas.Std.bind (certcheck_mach.path_check.loc_node ar3 _) _ = _ at h
    obtain ⟨⟨o, ar4⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    refine (locNode_grows hl).trans ?_
    cases o with
    | none =>
      change ok _ = _ at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, -⟩ := e
      exact Grows.refl _
    | some pr =>
      change Aeneas.Std.bind (alloc.vec.Vec.push st1.mem _) _ = _ at h
      obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change ok _ = _ at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, -⟩ := e
      exact Grows.refl _

/-- **The start-contract loop only grows the arena.** -/
theorem pathLoop0_grows {ar : XA} {f : BeamcCore.Opt.ssa.SsaFunction} {work : U64}
    {k : BeamcCore.Opt.certfmt.ContractExt} {st : certcheck_mach.MState} {alive0 : alloc.vec.Vec U32} {code : U8} {i : Usize} {r}
    (h : certcheck_mach.path_check.path_loop0 ar f work k st alive0 code i = ok r) : Grows ar r.1 := by
  unfold certcheck_mach.path_check.path_loop0 at h
  refine loop_success
    (fun (y : XA × U64 × certcheck_mach.MState × U8 × Usize) =>
      certcheck_mach.path_check.path_loop0.body f k alive0 y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)
    (fun y => Grows ar y.1) (fun r => Grows ar r.1) ?_ ?_ (ar, work, st, code, i) r (Grows.refl _) h
  · rintro ⟨a1, w1, s1, c1, i1⟩ y' g hb
    unfold certcheck_mach.path_check.path_loop0.body at hb
    dsimp only at hb
    by_cases hc : i1 < alloc.vec.Vec.len k.mach_locs
    · rw [if_pos hc] at hb
      by_cases hv : c1 = opt_verify.VALID
      · rw [if_pos hv] at hb
        obtain ⟨p, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only at hb
        obtain ⟨⟨c2, a2, s2, w2⟩, hsl, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only at hb
        obtain ⟨i2, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.cont.injEq] at e
        subst e
        exact g.trans (startLoc_grows hsl)
      · rw [if_neg hv] at hb
        cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      cases Result.ok_injective hb
  · rintro ⟨a1, w1, s1, c1, i1⟩ b g hb
    unfold certcheck_mach.path_check.path_loop0.body at hb
    dsimp only at hb
    by_cases hc : i1 < alloc.vec.Vec.len k.mach_locs
    · rw [if_pos hc] at hb
      by_cases hv : c1 = opt_verify.VALID
      · rw [if_pos hv] at hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only at hb
        obtain ⟨⟨_, _, _, _⟩, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only at hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases Result.ok_injective hb
      · rw [if_neg hv] at hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e
        subst e
        exact g
    · rw [if_neg hc] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact g

/-! ## `start_facts` -/

theorem fixLit_grows {ar ar' : XA} {u : U32} {lits lits' : certcheck_word.Lits}
    (h : certcheck_mach.path_check.fix_lit ar u lits = ok (ar', lits')) : Grows ar ar' := by
  unfold certcheck_mach.path_check.fix_lit at h
  obtain ⟨⟨x, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨fif, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨t, ar3⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨l, ar4⟩, h4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lits1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, -⟩ := e
  exact ((val_grows h1).trans (imm_grows' h2)).trans ((alu_grows h3).trans (intern_grows' h4))

theorem startFacts_grows {ar ar' : XA} {facts : Slice (U32 × BeamcCore.Opt.witness.ValFact)}
    {lits lits' : certcheck_word.Lits}
    (h : certcheck_mach.path_check.start_facts ar facts lits = ok (ar', lits')) : Grows ar ar' := by
  unfold certcheck_mach.path_check.start_facts certcheck_mach.path_check.start_facts_loop at h
  refine loop_success
    (fun (x : XA × certcheck_word.Lits × Usize) =>
      certcheck_mach.path_check.start_facts_loop.body facts x.1 x.2.1 x.2.2)
    (fun x => Grows ar x.1) (fun y => Grows ar y.1) ?_ ?_ (ar, lits, 0#usize) (ar', lits')
    (Grows.refl _) h
  · rintro ⟨a, l, j⟩ x' g step
    unfold certcheck_mach.path_check.start_facts_loop.body at step
    dsimp only at step g
    split at step
    · obtain ⟨⟨i1, vf⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨a1, l1⟩, hf, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at e
      subst e
      refine g.trans ?_
      split at hf
      · exact fixLit_grows hf
      · have e := Result.ok_injective hf
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -⟩ := e
        exact Grows.refl _
    · cases Result.ok_injective step
  · rintro ⟨a, l, j⟩ y g step
    unfold certcheck_mach.path_check.start_facts_loop.body at step
    dsimp only at step g
    split at step
    · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact g

/-! ## The preamble -/

open BeamcProofs.CertCheck.CutWalk (CutCtx) in
/-- **`START-GROWS`**: the preamble after `csr_home_nodes` only grows the arena, for every `X`
and cut. -/
theorem startGrows {World : Type} (X : CutCtx World) (c : Nat) :
    BeamcProofs.CertCheck.HomesStart.StartGrows X c := by
  intro ar0 w0 w1 ar3 st env rd lits hsr homes ar1 hch
  obtain ⟨hkc, hic, st0, st1, st2, a1, a2, a3, vub, homes', v11, v14, l0, bf0,
    -, -, hch', ⟨alive0, arA, hal, _, -, hloop⟩, hheapRd, -, -, -, -, -, -, -, hfacts⟩ := hsr
  have e := Result.ok_injective (hch'.symm.trans hch)
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  have gA : Grows a1 arA := (BeamcProofs.CertCheck.AliveStart.startAlive_named hal).1
  have g12 : Grows a1 a2 := gA.trans (pathLoop0_grows hloop)
  have g23 : Grows a2 a3 := by
    split at hheapRd
    · obtain ⟨⟨_, a, s⟩, hg, hheapRd⟩ := (bind_eq_ok _ _ _).mp hheapRd
      have e := Result.ok_injective hheapRd
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, -⟩ := e
      exact (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1.1
    · have e := Result.ok_injective hheapRd
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, -⟩ := e
      exact Grows.refl _
  exact (g12.trans g23).trans (startFacts_grows hfacts)

open BeamcProofs.CertCheck.CutWalk in
/-- **`HomesInv` at every state of an accepted path's target walk**, with no premise on the preamble
(`HomesStart.homesInv_tgtAt` with `startGrows`). -/
theorem homesInv_tgtAt' {World : Type} (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows)
    {X : CutCtx World} {pi ci : Usize} {ar0 : XA} {w0 : U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) :
    ∃ arH, BeamcProofs.CertCheck.HomesSp.HomesInv arH (y.1, y.2.1) :=
  BeamcProofs.CertCheck.HomesStart.homesInv_tgtAt R gcG (startGrows X ci.val) rfl ht hy

end BeamcProofs.CertCheck.StartGrows

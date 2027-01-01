import BeamcProofs.CertCheck.HomesWalk
import BeamcProofs.CertCheck.CutInv
import BeamcProofs.CertCheck.CutStartOb

/-!
# `HomesInv` at every state of a path's target walk (`CSR-HOME-STABLE` / `SLOT-ADDR-NOVAL`, LV)

The preamble (`CutContract.StartRun`) sets `csr_homes` by `csr_home_nodes` and nothing after it
changes them: `start_loc` (`start_term`, `reg_set`, a memory push) and the heap register read
(`reg_get`, a `Step`) keep them (`startRun_homes`). With the preamble's arena grown from
`csr_home_nodes`' (named premise `StartGrows`, below) P3's `homesInv_start` gives `HomesInv` at the
walk's start, and `HomesWalk.homesInv_run` carries it to every state of the run (`homesInv_tgtAt`).

`StartGrows` (**START-GROWS**): the preamble after `csr_home_nodes` (`path_loop0`'s `start_loc`s:
`meaning_node`, `wexpand`, `start_term`, `loc_node`; the heap register read; `start_facts`) only
grows the arena. A premise here, proved for every `X` and cut by `StartGrows.startGrows`
(`CertCheck/StartGrows.lean`; `homesInv_tgtAt'` is `homesInv_tgtAt` without it).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.HomesStart

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.HomesWalk (fixedPart step_fixed regSet_fixed step_homes regSet_homes)
open BeamcProofs.CertCheck.HomesSp (HomesInv homesInv_start)
open BeamcProofs.CertCheck.CutWalk

variable {World : Type}

local macro "injh " h:ident : tactic =>
  `(tactic| (have e := Result.ok_injective $h:ident
             simp only [Prod.mk.injEq] at e
             obtain ⟨-, e2⟩ := e
             subst e2
             rfl))

/-- `start_term` only adds to the state's terms. -/
theorem startTerm_fixed {ar ar' : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {mng : BeamcCore.Opt.certfmt.LocMeaning} {st st' : MState}
    (h : certcheck_mach.path_check.start_term ar f mng st = ok (ar', st')) :
    fixedPart st' = fixedPart st := by
  unfold certcheck_mach.path_check.start_term at h
  cases mng with
  | EntryWord _ =>
    try simp only at h
    injh h
  | Val a ve =>
    cases ve with
    | Val u =>
      try simp only at h
      obtain ⟨ui, -, h⟩ := (bind_eq_ok _ _ _).mp h
      try simp only at h
      split at h
      · obtain ⟨vt, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨⟨x, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          try simp only at h
          obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · injh h
          · obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
            injh h
        · injh h
      · injh h
    | _ =>
      try simp only at h
      injh h

theorem startTerm_homes {ar ar' : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {mng : BeamcCore.Opt.certfmt.LocMeaning} {st st' : MState}
    (h : certcheck_mach.path_check.start_term ar f mng st = ok (ar', st')) :
    st'.csr_homes = st.csr_homes := congrArg Prod.fst (startTerm_fixed h)

/-- **`start_loc` keeps the fixed part (`csr_homes`, `stack_lo`, `stack_hi`).** -/
theorem startLoc_fixed {ar ar' : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {p : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning} {st st' : MState} {work work' : U64} {code : U8}
    {alive : Slice U32} (h : certcheck_mach.path_check.start_loc ar f p st alive work = ok (code, ar', st', work')) :
    fixedPart st' = fixedPart st := by
  obtain ⟨l, mng⟩ := p
  unfold certcheck_mach.path_check.start_loc at h
  change Aeneas.Std.bind (certcheck_mach.path_check.meaning_node ar f mng) _ = _ at h
  obtain ⟨⟨v, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if v = ssa_sym.sym.NONE then _ else _) = _ at h
  by_cases hv : v = ssa_sym.sym.NONE
  · rw [if_pos hv] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, e2, -⟩ := e
    subst e2
    rfl
  rw [if_neg hv] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar2, work1, w⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if w = ssa_sym.sym.NONE then _ else _) = _ at h
  by_cases hw : w = ssa_sym.sym.NONE
  · rw [if_pos hw] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, e2, -⟩ := e
    subst e2
    rfl
  rw [if_neg hw] at h
  obtain ⟨⟨ar3, st1⟩, hst, h⟩ := (bind_eq_ok _ _ _).mp h
  have eh := startTerm_fixed hst
  cases l with
  | Reg r =>
    change Aeneas.Std.bind (certcheck_mach.reg_set st1 r w) _ = _ at h
    obtain ⟨st2, hs2, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, e2, -⟩ := e
    subst e2
    exact (regSet_fixed hs2).trans eh
  | Slot a =>
    change Aeneas.Std.bind (certcheck_mach.path_check.loc_node ar3 _) _ = _ at h
    obtain ⟨⟨o, ar4⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases o with
    | none =>
      change ok _ = _ at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, e2, -⟩ := e
      subst e2
      exact eh
    | some pr =>
      change Aeneas.Std.bind (alloc.vec.Vec.push st1.mem _) _ = _ at h
      obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change ok _ = _ at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, e2, -⟩ := e
      subst e2
      exact eh
  | CtxWord a =>
    change Aeneas.Std.bind (certcheck_mach.path_check.loc_node ar3 _) _ = _ at h
    obtain ⟨⟨o, ar4⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases o with
    | none =>
      change ok _ = _ at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, e2, -⟩ := e
      subst e2
      exact eh
    | some pr =>
      change Aeneas.Std.bind (alloc.vec.Vec.push st1.mem _) _ = _ at h
      obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change ok _ = _ at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, e2, -⟩ := e
      subst e2
      exact eh

theorem startLoc_homes {ar ar' : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {p : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning} {st st' : MState} {work work' : U64} {code : U8}
    {alive : Slice U32} (h : certcheck_mach.path_check.start_loc ar f p st alive work = ok (code, ar', st', work')) :
    st'.csr_homes = st.csr_homes := congrArg Prod.fst (startLoc_fixed h)

/-- **The start-contract loop keeps the fixed part (`csr_homes`, `stack_lo`, `stack_hi`).** -/
theorem pathLoop0_fixed {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {work : U64} {k : BeamcCore.Opt.certfmt.ContractExt} {st : MState} {alive0 : alloc.vec.Vec U32} {code : U8} {i : Usize}
    {r : Arena × U64 × alloc.vec.Vec (U32 × U32) × alloc.vec.Vec BeamcCore.Opt.certfmt.Claim ×
      alloc.vec.Vec (U32 × U32) × alloc.vec.Vec U32 × alloc.vec.Vec U32 × BeamcCore.Opt.certfmt.MachCarry ×
      alloc.vec.Vec (BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning) × MState × U8}
    (h : certcheck_mach.path_check.path_loop0 ar f work k st alive0 code i = ok r) :
    fixedPart r.2.2.2.2.2.2.2.2.2.1 = fixedPart st := by
  unfold certcheck_mach.path_check.path_loop0 at h
  refine loop_success
    (fun (y : Arena × U64 × MState × U8 × Usize) =>
      certcheck_mach.path_check.path_loop0.body f k alive0 y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)
    (fun y => fixedPart y.2.2.1 = fixedPart st)
    (fun r => fixedPart r.2.2.2.2.2.2.2.2.2.1 = fixedPart st)
    ?_ ?_ (ar, work, st, code, i) r rfl h
  · rintro ⟨a1, w1, s1, c1, i1⟩ y' hy hb
    unfold certcheck_mach.path_check.path_loop0.body at hb
    dsimp only at hb
    by_cases hc : i1 < alloc.vec.Vec.len k.mach_locs
    · rw [if_pos hc] at hb
      by_cases hv : c1 = opt_verify.VALID
      · rw [if_pos hv] at hb
        obtain ⟨p, hp, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only at hb
        obtain ⟨⟨c2, a2, s2, w2⟩, hsl, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only at hb
        obtain ⟨i2, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.cont.injEq] at e
        subst e
        exact (startLoc_fixed hsl).trans hy
      · rw [if_neg hv] at hb
        cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      cases Result.ok_injective hb
  · rintro ⟨a1, w1, s1, c1, i1⟩ b hy hb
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
        exact hy
    · rw [if_neg hc] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact hy

/-- **The start-contract loop keeps the homes.** -/
theorem pathLoop0_homes {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {work : U64} {k : BeamcCore.Opt.certfmt.ContractExt} {st : MState} {alive0 : alloc.vec.Vec U32} {code : U8} {i : Usize}
    {r : Arena × U64 × alloc.vec.Vec (U32 × U32) × alloc.vec.Vec BeamcCore.Opt.certfmt.Claim ×
      alloc.vec.Vec (U32 × U32) × alloc.vec.Vec U32 × alloc.vec.Vec U32 × BeamcCore.Opt.certfmt.MachCarry ×
      alloc.vec.Vec (BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning) × MState × U8}
    (h : certcheck_mach.path_check.path_loop0 ar f work k st alive0 code i = ok r) :
    r.2.2.2.2.2.2.2.2.2.1.csr_homes = st.csr_homes := congrArg Prod.fst (pathLoop0_fixed h)

/-- **The preamble's homes are `csr_home_nodes`'.** -/
theorem startRun_homes {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {bifs : Slice (U32 × U32 × Usize)} {c : Nat}
    {ar0 : Arena} {work work1 : U64} {ar : Arena} {st : MState} {env : alloc.vec.Vec U32}
    {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits}
    (h : StartRun f cert abi bifs c ar0 work work1 ar st env rd lits) :
    ∃ homes ar1, certcheck_mach.csr_home_nodes ar0 (alloc.vec.Vec.deref abi.csr_slots) =
      ok (homes, ar1) ∧ st.csr_homes = homes := by
  obtain ⟨hkc, hic, st0, st1, st2, ar1, ar2, ar3, vub, homes, v11, v14, l0, bf0,
    -, -, hch, ⟨alive0, arA, -, _, -, hloop⟩, hheapRd, -, hst, -⟩ := h
  refine ⟨homes, ar1, hch, ?_⟩
  have e1 : st1.csr_homes = homes := pathLoop0_homes hloop
  have e2 : st2.csr_homes = st1.csr_homes := by
    by_cases hc : (abi.heap_reg != ssa_sym.sym.NONE) = true
    · rw [if_pos hc] at hheapRd
      obtain ⟨⟨_, a, s⟩, hg, hheapRd⟩ := (bind_eq_ok _ _ _).mp hheapRd
      have e := Result.ok_injective hheapRd
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact step_homes (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1
    · rw [if_neg hc] at hheapRd
      have e := Result.ok_injective hheapRd
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      rfl
  rw [hst]
  exact e2.trans e1

/-- **START-GROWS** (proved: `StartGrows.startGrows`): the preamble after `csr_home_nodes` and
`paired_results` only grow the arena. -/
def StartGrows (X : CutCtx World) (c : Nat) : Prop :=
  ∀ ar0 w0 w1 ar3 st env rd lits, StartRun X.f X.cert X.abi X.bifs c ar0 w0 w1 ar3 st env rd lits →
    ∀ homes ar1, certcheck_mach.csr_home_nodes ar0 (alloc.vec.Vec.deref X.abi.csr_slots) =
      ok (homes, ar1) → BeamcProofs.CertCheck.AddSound.Grows ar1 ar3

/-- **`HomesInv` at every state of an accepted path's target walk** (CSR-HOME-STABLE /
SLOT-ADDR-NOVAL wiring): at index `i` of the run (`TgtAt`), running or at a stop the path accepts,
`HomesInv` holds since `csr_home_nodes`' arena. -/
theorem homesInv_tgtAt (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat}
    (sg : StartGrows X c) {pi ci : Std.Usize} {ar0 : Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (hci : ci.val = c) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) :
    ∃ arH, HomesInv arH (y.1, y.2.1) := by
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, -, hpr, htr, hsm, hbf, hsp, hasp, -, hw⟩ := ht
  subst hci
  obtain ⟨homes, ar1, hch, hh⟩ := startRun_homes hsr
  have g13 := sg ar0 w0 w1 ar3 st env rd lits hsr homes ar1 hch
  have g34 := paired_results_grow hpr
  obtain ⟨p4s, o4s, ⟨ts, tg, sz, hst2s⟩, -⟩ := apply_src_projs_fields hasp
  have g4s : BeamcProofs.CertCheck.AddSound.Grows ar4 ar4s := ⟨p4s, o4s⟩
  have h1 : HomesInv ar1 (ar1, st) := homesInv_start hch hh
  have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
  have h4 : HomesInv ar1 (ar4s, st2s) := by
    have hch_eq : stM.csr_homes = st.csr_homes := by
      unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf; rw [hmf]
    exact ⟨by rw [hst2s, hch_eq]; exact h1.1,
      BeamcProofs.CertCheck.AddReach.grows_trans' (BeamcProofs.CertCheck.AddReach.grows_trans' g13 g34) g4s⟩
  exact ⟨ar1, BeamcProofs.CertCheck.HomesWalk.homesInv_run R gcG hw hy h4⟩

/-- **The preamble keeps the ABI's stack bounds.** -/
theorem startRun_window {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {bifs : Slice (U32 × U32 × Usize)} {c : Nat}
    {ar0 : Arena} {work work1 : U64} {ar : Arena} {st : MState} {env : alloc.vec.Vec U32}
    {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits}
    (h : StartRun f cert abi bifs c ar0 work work1 ar st env rd lits) :
    st.stack_lo = abi.stack_lo ∧ st.stack_hi = abi.stack_hi := by
  obtain ⟨hkc, hic, st0, st1, st2, ar1, ar2, ar3, vub, homes, v11, v14, l0, bf0,
    -, -, hch, ⟨alive0, arA, -, _, -, hloop⟩, hheapRd, -, hst, -⟩ := h
  have e1 : fixedPart st1 = (homes, abi.stack_lo, abi.stack_hi) := pathLoop0_fixed hloop
  have e2 : fixedPart st2 = fixedPart st1 := by
    by_cases hc : (abi.heap_reg != ssa_sym.sym.NONE) = true
    · rw [if_pos hc] at hheapRd
      obtain ⟨⟨_, a, s⟩, hg, hheapRd⟩ := (bind_eq_ok _ _ _).mp hheapRd
      have e := Result.ok_injective hheapRd
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact step_fixed (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1
    · rw [if_neg hc] at hheapRd
      have e := Result.ok_injective hheapRd
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      rfl
  rw [hst]
  have ef := congrArg Prod.snd (e2.trans e1)
  exact ⟨congrArg Prod.fst ef, congrArg Prod.snd ef⟩

/-- **The stack window at every state of an accepted path's target walk.** -/
theorem window_tgtAt (R : BeamcProofs.SsaSym.W.Reads) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) :
    y.2.1.stack_lo = X.abi.stack_lo ∧ y.2.1.stack_hi = X.abi.stack_hi := by
  unfold TgtAt at ht
  obtain ⟨_, _, _, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, -, -, -, hsm, -, -, hasp, -, hw⟩ := ht
  obtain ⟨l0, h0⟩ := startRun_window hsr
  have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
  unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf
  obtain ⟨-, -, ⟨_, _, _, hst2s⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
  obtain ⟨l1, h1⟩ := BeamcProofs.CertCheck.HomesWalk.walkRun_window R hw hy
  exact ⟨l1.trans (by rw [hst2s, hmf]; exact l0), h1.trans (by rw [hst2s, hmf]; exact h0)⟩

end BeamcProofs.CertCheck.HomesStart

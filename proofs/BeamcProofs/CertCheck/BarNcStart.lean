import BeamcProofs.CertCheck.RegsIn
import BeamcProofs.CertCheck.CutContract
import BeamcProofs.CertCheck.RegRoles

/-! # BAR-NC-KEEP part C at the walk's start (P4)

`RegsIn.regsIn_run` needs `SIn P` at the walk's start. The preamble (`CutContract.StartRun`)
starts from `MState.new` (no registers), sets the heap register to `abi.heap_reg`, runs
`start_loc` on every location of the cut's contract (only a `MachLoc::Reg r` location adds a
register, `r`) and reads the heap register (`reg_get`, adds `abi.heap_reg`). So `SIn P` holds at
the start when every register the contract names and the ABI's heap register (or `NONE`) satisfy
`P` (`startRun_sIn`); an accepted `check_mach`'s `contract_regs_ok` gives the former for
`P := (· ∈ reg_roles)` (`RegRoles.contract_regs_ok_sound`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BarNcStart

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.RegsIn

local macro "inj " h:ident : tactic =>
  `(tactic| (have e := Result.ok_injective $h:ident
             simp only [Prod.mk.injEq] at e
             obtain ⟨-, e2⟩ := e
             subst e2
             exact ⟨rfl, rfl⟩))

theorem holds_of_regs {a b : MState} (e : a.regs = b.regs) {q y : Nat} (h : RegHolds a q y) :
    RegHolds b q y := by
  unfold RegHolds at h ⊢; rw [← e]; exact h

/-- `start_term` only adds to the state's terms. -/
theorem startTerm_regs {ar ar' : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {mng : BeamcCore.Opt.certfmt.LocMeaning} {st st' : MState}
    (h : certcheck_mach.path_check.start_term ar f mng st = ok (ar', st')) :
    st'.regs = st.regs ∧ st'.heap_reg = st.heap_reg := by
  unfold certcheck_mach.path_check.start_term at h
  cases mng with
  | EntryWord _ =>
    try simp only at h
    inj h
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
          · inj h
          · obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
            inj h
        · inj h
      · inj h
    | _ =>
      try simp only at h
      inj h

/-- **`start_loc` adds at most the location's register.** -/
theorem startLoc_keys {ar ar' : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {p : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning} {st st' : MState} {work work' : U64} {code : U8}
    {alive : Slice U32}
    (h : certcheck_mach.path_check.start_loc ar f p st alive work = ok (code, ar', st', work')) :
    st'.heap_reg = st.heap_reg ∧
      ∀ q y, RegHolds st' q y → (∃ r, p.1 = .Reg r ∧ q = r.val) ∨ ∃ y', RegHolds st q y' := by
  obtain ⟨l, mng⟩ := p
  have same : ∀ s : MState, s.regs = st.regs → s.heap_reg = st.heap_reg →
      s.heap_reg = st.heap_reg ∧
        ∀ q y, RegHolds s q y → (∃ r, (l, mng).1 = .Reg r ∧ q = r.val) ∨ ∃ y', RegHolds st q y' :=
    fun s er eh => ⟨eh, fun q y hq => .inr ⟨y, holds_of_regs er hq⟩⟩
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
    exact same st rfl rfl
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
    exact same st rfl rfl
  rw [if_neg hw] at h
  obtain ⟨⟨ar3, st1⟩, hst, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨er, eh⟩ := startTerm_regs hst
  cases l with
  | Reg r =>
    change Aeneas.Std.bind (certcheck_mach.reg_set st1 r w) _ = _ at h
    obtain ⟨st2, hs2, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, e2, -⟩ := e
    subst e2
    obtain ⟨h1, h2⟩ := reg_set_keys hs2
    refine ⟨(congrArg Prod.fst h1).trans eh, fun q y hq => ?_⟩
    rcases h2 q y hq with hq | ⟨y', hq⟩
    · exact .inl ⟨r, rfl, hq⟩
    · exact .inr ⟨y', holds_of_regs er hq⟩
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
      exact same st1 er eh
    | some pr =>
      change Aeneas.Std.bind (alloc.vec.Vec.push st1.mem _) _ = _ at h
      obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change ok _ = _ at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, e2, -⟩ := e
      subst e2
      exact same _ er eh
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
      exact same st1 er eh
    | some pr =>
      change Aeneas.Std.bind (alloc.vec.Vec.push st1.mem _) _ = _ at h
      obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change ok _ = _ at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, e2, -⟩ := e
      subst e2
      exact same _ er eh

/-- Every register the contract names satisfies `P`. -/
def LocsIn (P : Nat → Prop) (k : BeamcCore.Opt.certfmt.ContractExt) : Prop :=
  ∀ (i : Nat) (p : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning), k.mach_locs.val[i]? = some p →
    ∀ r, p.1 = .Reg r → P r.val

/-- **The start-contract loop keeps `SIn`.** -/
theorem pathLoop0_sIn {P : Nat → Prop} {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {work : U64} {k : BeamcCore.Opt.certfmt.ContractExt} {st : MState} {alive0 : alloc.vec.Vec U32} {code : U8} {i : Usize}
    {r : Arena × U64 × alloc.vec.Vec (U32 × U32) × alloc.vec.Vec BeamcCore.Opt.certfmt.Claim ×
      alloc.vec.Vec (U32 × U32) × alloc.vec.Vec U32 × alloc.vec.Vec U32 × BeamcCore.Opt.certfmt.MachCarry ×
      alloc.vec.Vec (BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning) × MState × U8}
    (hk : LocsIn P k)
    (h : certcheck_mach.path_check.path_loop0 ar f work k st alive0 code i = ok r)
    (h0 : SIn P st) : SIn P r.2.2.2.2.2.2.2.2.2.1 := by
  unfold certcheck_mach.path_check.path_loop0 at h
  refine loop_success
    (fun (y : Arena × U64 × MState × U8 × Usize) =>
      certcheck_mach.path_check.path_loop0.body f k alive0 y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)
    (fun y => SIn P y.2.2.1)
    (fun r => SIn P r.2.2.2.2.2.2.2.2.2.1)
    ?_ ?_ (ar, work, st, code, i) r h0 h
  · rintro ⟨a1, w1, s1, c1, i1⟩ y' hy hb
    unfold certcheck_mach.path_check.path_loop0.body at hb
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
        have gp := BeamcProofs.CertCheck.RegRoles.vget hp
        obtain ⟨hh, hq⟩ := startLoc_keys hsl
        exact sIn_of hh (fun q y hqy => (hq q y hqy).imp
          (fun ⟨r, hr, e⟩ => e ▸ hk _ p gp r hr) id) hy
      · rw [if_neg hv] at hb
        cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      cases Result.ok_injective hb
  · rintro ⟨a1, w1, s1, c1, i1⟩ b hy hb
    unfold certcheck_mach.path_check.path_loop0.body at hb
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

/-- **`SIn` at the walk's start** (`StartRun`): from the contract's registers and the ABI's heap
register. -/
theorem startRun_sIn {P : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {bifs : Slice (U32 × U32 × Usize)} {c : Nat}
    {ar0 : Arena} {work work1 : U64} {ar : Arena} {st : MState} {env : alloc.vec.Vec U32}
    {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits}
    (h : BeamcProofs.CertCheck.CutWalk.StartRun f cert abi bifs c ar0 work work1 ar st env rd lits)
    (hk : ∀ k, cert.contracts.val[c]? = some k → LocsIn P k)
    (hheap : abi.heap_reg = ssa_sym.sym.NONE ∨ P abi.heap_reg.val) : SIn P st := by
  obtain ⟨hkc, -, st0, st1, st2, ar1, ar2, ar3, vub, homes, v11, -, -, -,
    hnew, -, -, hloop, hheapRd, -, hst, -⟩ := h
  unfold certcheck_mach.MState.new at hnew
  have e0 := (Result.ok_injective hnew).symm
  subst e0
  have s0 : ∀ s : MState, s.regs = alloc.vec.Vec.new (U32 × U32) → s.heap_reg = abi.heap_reg →
      SIn P s := by
    intro s er eh
    refine ⟨fun q y hq => ?_, by rw [eh]; exact hheap⟩
    obtain ⟨e, he, -⟩ := hq
    rw [er] at he
    simp [alloc.vec.Vec.new] at he
  obtain ⟨_alive0, _arA, -, hloop⟩ := hloop
  have s1 : SIn P st1 :=
    pathLoop0_sIn (hk _ (List.getElem?_eq_getElem hkc)) hloop (s0 _ rfl rfl)
  have s2 : SIn P st2 := by
    by_cases hc : (abi.heap_reg != ssa_sym.sym.NONE) = true
    · rw [if_pos hc] at hheapRd
      obtain ⟨⟨_, a, s⟩, hg, hheapRd⟩ := (bind_eq_ok _ _ _).mp hheapRd
      have e := Result.ok_injective hheapRd
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      obtain ⟨-, hh, hq⟩ := reg_get_keys hg
      have hP : P abi.heap_reg.val := by
        rcases hheap with hn | hp
        · simp [hn] at hc
        · exact hp
      have hh' := congrArg Prod.fst hh
      dsimp only [fixedF] at hh'
      refine ⟨fun q y hqy => ?_, by rw [hh']; exact s1.2⟩
      rcases hq q y hqy with rfl | ⟨y', hq'⟩
      · exact hP
      · exact s1.1 q y' hq'
    · rw [if_neg hc] at hheapRd
      have e := Result.ok_injective hheapRd
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact sIn_same rfl rfl s1
  rw [hst]
  exact sIn_same rfl rfl s2

/-- **`SIn` at the walk's start of an accepted `check_mach`**, for `P := (· ∈ reg_roles)`: the
contract's registers by `contract_regs_ok`; the heap register by `hheap` (`cut_abi` takes it from
`RegInfo`). -/
theorem startRun_sIn_checkMach {arA arA' : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {vals : Slice BeamcCore.Opt.witness.ValFact} {segs : Slice opt_verify.seg.Segment}
    {cert : BeamcCore.Opt.certfmt.Cert} {abi : certcheck_mach.path_check.Abi}
    (hcm : certcheck_mach.path_check.check_mach arA f vals segs cert abi =
      ok (opt_verify.VALID, arA'))
    {bifs : Slice (U32 × U32 × Usize)} {c : Nat}
    {ar0 : Arena} {work work1 : U64} {ar : Arena} {st : MState} {env : alloc.vec.Vec U32}
    {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits}
    (h : BeamcProofs.CertCheck.CutWalk.StartRun f cert abi bifs c ar0 work work1 ar st env rd lits)
    (hheap : abi.heap_reg = ssa_sym.sym.NONE ∨
      ∃ q ∈ (alloc.vec.Vec.deref abi.reg_roles).val, q.val = abi.heap_reg.val) :
    SIn (fun r => ∃ q ∈ (alloc.vec.Vec.deref abi.reg_roles).val, q.val = r) st :=
  startRun_sIn h
    (fun k hk' i p hp r hr =>
      ⟨r, (BeamcProofs.CertCheck.RegRoles.checkMach_roles_sound hcm).2.2 c k hk' i p hp r hr, rfl⟩)
    hheap

/-! ### The ABI's heap register is a role register -/

theorem lift_eq' {α} {x y : α} (h : lift x = ok y) : y = x := (Result.ok_injective h).symm

/-- **`cut_abi`'s heap register is in its `reg_roles`** (both from `reg_info target`). -/
theorem cut_abi_heap {target : BeamcCore.Opt.Target} {names : Slice String} {fs : U32}
    {np : Usize} {mask : U8} {abi : certcheck_mach.path_check.Abi}
    (h : certcheck_mach.path_check.cut_abi target names fs np mask = ok abi) :
    ∃ q ∈ (alloc.vec.Vec.deref abi.reg_roles).val, q.val = abi.heap_reg.val := by
  unfold certcheck_mach.path_check.cut_abi at h
  obtain ⟨ri, hri, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v2, hv2, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := (Result.ok_injective h).symm
  subst e
  refine ⟨i, ?_, rfl⟩
  show i ∈ (alloc.vec.Vec.deref v2).val
  rw [BeamcProofs.Ssa.deref_val]
  rw [lift_eq' hi]
  unfold mach_verify.segprod.reg_roles at hv2
  obtain ⟨ri', hri', hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  rw [hri] at hri'
  cases Result.ok_injective hri'
  obtain ⟨o0, -, hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  obtain ⟨o1, -, hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  obtain ⟨a0, -, hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  obtain ⟨o2, h2, hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  obtain ⟨a1, -, hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  obtain ⟨o3, h3, hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  obtain ⟨a2, -, hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  obtain ⟨o4, h4, hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  obtain ⟨a3, -, hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  obtain ⟨o5, h5, hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  obtain ⟨a4, ha4, hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  obtain ⟨o6, h6, hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  obtain ⟨a5, -, hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  obtain ⟨o7, h7, hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  obtain ⟨a6, -, hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  obtain ⟨o8, h8, hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  obtain ⟨a7, -, hv2⟩ := (bind_eq_ok _ _ _).mp hv2
  rw [BeamcProofs.CertCheck.SubstMemo.vec_push_ok hv2, BeamcProofs.CertCheck.SubstMemo.vec_push_ok h8,
    BeamcProofs.CertCheck.SubstMemo.vec_push_ok h7, BeamcProofs.CertCheck.SubstMemo.vec_push_ok h6]
  rw [lift_eq' ha4]
  simp

end BeamcProofs.CertCheck.BarNcStart

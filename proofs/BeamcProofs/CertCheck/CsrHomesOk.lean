import BeamcProofs.CertCheck.CsrSiteMach
import BeamcProofs.CertCheck.SegprodGcInline
import BeamcProofs.CertCheck.HeapRegFrom
import BeamcProofs.CertCheck.BifCmpWalk

/-!
# CSR-HOMES-HELD: what `csr_homes_ok` gives (P3)

Before a collection the checker calls `csr_homes_ok`: each callee-saved register's home (its save
slot inside a frame that saves it, else the register) holds the entry word `Csr(r)`. From its
acceptance:

* `csrHomesHeld_of_ok`: the register half (`CsrSiteMach.CsrHomesHeld`), at any state reached from
  the accepted one by moves that only add nodes and registers (`Step`: the collection's base after
  `gc_boundary`'s loops 0 and 1);
* `slot_bound_sem` / `slot_held`: the slot half: the word at a home slot is the entry word (the last
  write of the slot, the later ones apart, as `mem_read`);
* `homeCsr_held`: both, on the machine: the word at each callee-saved register's home
  (`Callee.homeCsr`) is its entry word, which is what the caller's `PhysReg` root needs;
* `apply_gc_homes` / `barrier_gc_homes` / `raise_homes`: both collections and a `Raise` end call
  the check;
* `csrHomesHeld_applyGc` / `csrHomesHeld_barrier`: the premise `held` of
  `CsrSiteMach.savedKeep_of_row` and `BarCsrSite.barSite_regs`, at the base `(ar1, st1)` of an
  accepted collection (`GcOut`, `BoundaryOut`), from the register table after it being sorted.
-/

namespace BeamcProofs.CertCheck.CsrHomesOk

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.ApplyGc (HomeNone csr_home_slot_congr)
open BeamcProofs.CertCheck.CsrSiteMach
open BeamcProofs.CertCheck.RegFile (Sorted)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev MState := certcheck_mach.MState

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-! ## The lookups -/

/-- **`reg_bound`**: a node other than `NONE` is one the register holds. -/
theorem reg_bound_holds {st : MState} {r v : U32} (h : certcheck_mach.reg_bound st r = ok v)
    (hne : v ≠ ssa_sym.sym.NONE) : RegHolds st r.val v.val := by
  unfold certcheck_mach.reg_bound certcheck_mach.reg_bound_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : U32 × Usize) => certcheck_mach.reg_bound_loop.body st r y.1 y.2)
    (fun (y : U32 × Usize) => y.1 ≠ ssa_sym.sym.NONE → RegHolds st r.val y.1.val)
    (fun o => o ≠ ssa_sym.sym.NONE → RegHolds st r.val o.val) ?_ ?_ _ _
    (fun h => absurd rfl h) h hne
  · rintro ⟨o, i⟩ y' inv step
    unfold certcheck_mach.reg_bound_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a1, a2⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      obtain ⟨hl, he⟩ := vidx_ok _ _ _ hb
      split at ho1
      · rename_i har
        okc ho1
        intro _
        exact ⟨(a1, a2), by rw [he]; exact List.getElem_mem hl, by rw [har], rfl⟩
      · okc ho1; exact inv
    · okc step
  · rintro ⟨o, i⟩ y' inv step
    unfold certcheck_mach.reg_bound_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a1, a2⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact inv

/-- `slot_bound`'s scan and `mem_read`'s, as loop bodies of one state. -/
abbrev slotB (ar : Arena) (st : MState) (addr : U32) (x : Usize × U32 × Bool) :=
  certcheck_mach.slot_bound_loop.body ar st.regs st.flags st.mem st.epoch st.epoch_regs st.stack_lo
    st.stack_hi st.terms st.unboxed st.raw st.tags st.sizes st.heap_reg st.heap0 st.room st.csr_homes
    st.mem_facts st.moved st.past st.ctx_slots st.ctx_rem_bounds addr x.1 x.2.1 x.2.2
abbrev readB (ar : Arena) (st : MState) (addr : U32) (x : Usize × U32 × Bool) :=
  certcheck_mach.mem_read_loop.body ar st.regs st.flags st.mem st.epoch st.epoch_regs st.stack_lo
    st.stack_hi st.terms st.unboxed st.raw st.tags st.sizes st.heap_reg st.heap0 st.room st.csr_homes
    st.mem_facts st.moved st.past st.ctx_slots st.ctx_rem_bounds addr 8#u8 x.1 x.2.1 x.2.2

/-- A turn that goes on is the same whatever the loop returns at its end. -/
theorem cont_leaf {β γ : Type} {y x' : Usize × U32 × Bool}
    (h : (ok (cont y) : Result (ControlFlow (Usize × U32 × Bool) β)) = ok (cont x')) :
    (ok (cont y) : Result (ControlFlow (Usize × U32 × Bool) γ)) = ok (cont x') := by
  have e := Result.ok_injective h
  simp only [ControlFlow.cont.injEq] at e
  rw [e]

/-- The test of a write that is not the address's: past the facts, the scan stops unless it is apart. -/
def apartTurn (β : Type) (ar : Arena) (st : MState) (addr : U32) (i1 : Usize) (out : U32) (dn : Bool)
    (a : U32) (w : U8) : Result (ControlFlow (Usize × U32 × Bool) β) :=
  if i1 >= st.mem_facts then do
    let b ← certcheck_mach.disjoint_in ar st a w addr 8#u8
    if b then ok (cont (i1, out, dn)) else ok (cont (i1, out, true))
  else ok (cont (i1, out, dn))

theorem apart_cont {β γ : Type} {ar : Arena} {st : MState} {addr : U32} {i1 : Usize} {out : U32}
    {dn : Bool} {a : U32} {w : U8} {x' : Usize × U32 × Bool}
    (h : apartTurn β ar st addr i1 out dn a w = ok (cont x')) :
    apartTurn γ ar st addr i1 out dn a w = ok (cont x') := by
  unfold apartTurn at h ⊢
  by_cases c : i1 >= st.mem_facts
  · rw [if_pos c] at h ⊢
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [hb1, bind_ok]
    cases b1
    · exact cont_leaf h
    · exact cont_leaf h
  · rw [if_neg c] at h ⊢
    exact cont_leaf h

/-- One turn of either scan once the write `(a, w, v)` at `i1` is read, whatever the loop returns at
its end. -/
def turn (β : Type) (ar : Arena) (st : MState) (addr : U32) (i1 : Usize) (out : U32) (dn : Bool)
    (a : U32) (w : U8) (v : U32) : Result (ControlFlow (Usize × U32 × Bool) β) :=
  if a = addr then
    if w = 8#u8 then ok (cont (i1, v, true))
    else apartTurn β ar st addr i1 out dn a w
  else do
    let p ← certcheck_mach.base_off ar a
    let p1 ← certcheck_mach.base_off ar addr
    let b ← Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU32 core.cmp.PartialEqI64 p p1
    if b then
      if w = 8#u8 then ok (cont (i1, v, true))
      else apartTurn β ar st addr i1 out dn a w
    else apartTurn β ar st addr i1 out dn a w

theorem turn_cont {β γ : Type} {ar : Arena} {st : MState} {addr : U32} {i1 : Usize} {out : U32}
    {dn : Bool} {a : U32} {w : U8} {v : U32} {x' : Usize × U32 × Bool}
    (h : turn β ar st addr i1 out dn a w v = ok (cont x')) :
    turn γ ar st addr i1 out dn a w v = ok (cont x') := by
  unfold turn at h ⊢
  split at h
  · rename_i c1
    rw [if_pos c1]
    split at h
    · rename_i c2
      rw [if_pos c2]; exact cont_leaf h
    · rename_i c2
      rw [if_neg c2]
      exact apart_cont h
  · rename_i c1
    rw [if_neg c1]
    obtain ⟨p, hp, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨p1, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [hp, bind_ok, hp1, bind_ok, hb, bind_ok]
    split at h
    · rename_i c2
      rw [if_pos c2]
      split at h
      · rename_i c3
        rw [if_pos c3]; exact cont_leaf h
      · rename_i c3
        rw [if_neg c3]
        exact apart_cont h
    · rename_i c2
      rw [if_neg c2]
      exact apart_cont h

theorem turn_done {β : Type} {ar : Arena} {st : MState} {addr : U32} {i1 : Usize} {out : U32}
    {dn : Bool} {a : U32} {w : U8} {v : U32} {o : β}
    (h : turn β ar st addr i1 out dn a w v = ok (done o)) : False := by
  unfold turn apartTurn at h
  split at h
  · split at h
    · okc h
    · split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h <;> okc h
      · okc h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · split at h
      · okc h
      · split at h
        · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h <;> okc h
        · okc h
    · split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h <;> okc h
      · okc h

/-- One turn of `slot_bound`'s scan is one of `mem_read`'s at width 8; the results differ in the
found bit only. -/
theorem slotB_readB {ar : Arena} {st : MState} {addr : U32} (x : Usize × U32 × Bool) :
    (∀ x', slotB ar st addr x = ok (cont x') → readB ar st addr x = ok (cont x')) ∧
    (∀ o, slotB ar st addr x = ok (done o) → ∃ d, readB ar st addr x = ok (done (o, d))) := by
  obtain ⟨i, out, dn⟩ := x
  unfold slotB readB certcheck_mach.slot_bound_loop.body certcheck_mach.mem_read_loop.body
  dsimp only
  split
  swap
  · exact ⟨fun x' h => by okc h, fun o h => ⟨dn, by okc h; rfl⟩⟩
  split
  · exact ⟨fun x' h => by okc h, fun o h => ⟨_, by okc h; rfl⟩⟩
  refine ⟨fun x' h => ?_, fun o h => ?_⟩
  · obtain ⟨i1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨a, w, v⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
    replace h : turn U32 ar st addr i1 out dn a w v = ok (cont x') := h
    rw [h1, bind_ok, h2, bind_ok]
    exact turn_cont (γ := U32 × Bool) h
  · obtain ⟨i1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨a, w, v⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
    replace h : turn U32 ar st addr i1 out dn a w v = ok (done o) := h
    exact (turn_done h).elim

/-- **`slot_bound` is `mem_read`'s scan at width 8.** -/
theorem slot_bound_read {ar : Arena} {st : MState} {addr v : U32}
    (h : certcheck_mach.slot_bound ar st addr = ok v) :
    ∃ d, certcheck_mach.mem_read_loop ar st.regs st.flags st.mem st.epoch st.epoch_regs st.stack_lo
      st.stack_hi st.terms st.unboxed st.raw st.tags st.sizes st.heap_reg st.heap0 st.room st.csr_homes
      st.mem_facts st.moved st.past st.ctx_slots st.ctx_rem_bounds addr 8#u8 (alloc.vec.Vec.len st.mem) ssa_sym.sym.NONE false = ok (v, d) := by
  unfold certcheck_mach.slot_bound certcheck_mach.slot_bound_loop at h
  unfold certcheck_mach.mem_read_loop
  refine BeamcProofs.Opt.Escape.loop_success (slotB ar st addr)
    (fun x => ∀ y, loop (readB ar st addr) x = ok y →
      loop (readB ar st addr) (alloc.vec.Vec.len st.mem, ssa_sym.sym.NONE, false) = ok y)
    (fun o => ∃ d, loop (readB ar st addr)
      (alloc.vec.Vec.len st.mem, ssa_sym.sym.NONE, false) = ok (o, d)) ?_ ?_
    (alloc.vec.Vec.len st.mem, ssa_sym.sym.NONE, false) v (fun _ h => h) h
  · intro x x' inv step y hy
    refine inv y ?_
    rw [loop.eq_1, (slotB_readB x).1 x' step]
    simpa using hy
  · intro x o inv step
    obtain ⟨d, hd⟩ := (slotB_readB x).2 o step
    refine ⟨d, inv _ ?_⟩
    rw [loop.eq_1, hd]
    simp

/-- **`slot_bound` on the machine**: a node other than `NONE` is the word in memory at the
address. -/
theorem slot_bound_sem {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {ar : Arena}
    {st : MState} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : Coh Zn R ar st E ρ φ) {addr v : U32}
    (h : certcheck_mach.slot_bound ar st addr = ok v) (hne : v ≠ ssa_sym.sym.NONE) :
    R.mem.read64 (ρ addr.val) = ρ v.val := by
  obtain ⟨d, hr⟩ := slot_bound_read h
  obtain ⟨M, hM, hmem⟩ := hc.hm.mem
  have val := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) hc.pv
  have reg := BeamcProofs.CertCheck.Region.regionApart_of (List.prefix_refl _) hc.pv val
    hc.region.apart
  have hd : d = true := by
    cases d with
    | true => rfl
    | false => exact absurd ((BeamcProofs.CertCheck.MemRead.mem_read_loop_spec hr).2 rfl).1 hne
  have hs := (BeamcProofs.CertCheck.MemReadSem.mem_read_sem val reg hr hc.mem8 M
    (hc.hm.facts.2 M hM)).1 hd hne
  rw [hmem]
  exact hs

/-- `csr_leaf`: a register id other than `NONE` is the node's. -/
theorem csr_leaf_node {ar : Arena} {v r : U32} (h : certcheck_mach.csr_leaf ar v = ok r)
    (hne : r ≠ ssa_sym.sym.NONE) :
    ∃ k : U8, (wArena ar)[v.val]? = some (.Csr k) ∧ r = UScalar.cast .U32 k := by
  unfold certcheck_mach.csr_leaf at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  cases n
  case Csr k =>
    refine ⟨k, ?_, (Result.ok_injective h).symm⟩
    unfold wArena
    rw [List.getElem?_map, hn']
    rfl
  all_goals exact absurd (Result.ok_injective h).symm hne

/-! ## The check -/

/-- `r`'s home at `(ar, st)` holds `Csr(r)`, as `csr_homes_ok` looks it up. -/
def Held (ar : Arena) (st : MState) (en : Bool) (r : U32) : Prop :=
  ∃ a v, ∃ k : U8, certcheck_mach.csr_home_slot st r en = ok a ∧ v ≠ ssa_sym.sym.NONE ∧
    (a = ssa_sym.sym.NONE → certcheck_mach.reg_bound st r = ok v) ∧
    (a ≠ ssa_sym.sym.NONE → certcheck_mach.slot_bound ar st a = ok v) ∧
    (wArena ar)[v.val]? = some (.Csr k) ∧ r = UScalar.cast .U32 k

theorem csr_ne_none (k : U8) : (UScalar.cast .U32 k : U32) ≠ ssa_sym.sym.NONE := by
  intro h
  have hv := congrArg UScalar.val h
  have e : (ssa_sym.sym.NONE).val = 4294967295 := by unfold ssa_sym.sym.NONE; rfl
  have ek : (UScalar.cast .U32 k : U32).val = k.val := by simp
  have hk : k.val ≤ 255 := by scalar_tac
  omega

/-- One turn: the accumulator stays true only when the turn's register is held. -/
theorem homes_step {ar : Arena} {st : MState} {en ok1 ok2 : Bool} {i i3 : Usize}
    (h : certcheck_mach.csr_homes_ok_loop.body ar st en mach.X86_CSR ok1 i = ok (cont (ok2, i3))) :
    ∃ hi : i.val < mach.X86_CSR.val.length, i3.val = i.val + 1 ∧
      (ok2 = true → ok1 = true ∧ Held ar st en (UScalar.cast .U32 (mach.X86_CSR.val[i.val]))) := by
  unfold certcheck_mach.csr_homes_ok_loop.body at h
  obtain ⟨sl, -, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  swap
  · okc h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hl, rfl⟩ := BeamcProofs.CertCheck.SegprodGcInline.aidx_ok _ _ _ hi2
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective hr
  obtain ⟨a, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨j, hj, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨hl, add1_ok _ _ hj, fun ht => ?_⟩
  subst ht
  split at ho
  · okc ho
  rename_i hvn
  obtain ⟨l, hlf, ho⟩ := (bind_eq_ok _ _ _).mp ho
  split at ho
  · okc ho
  rename_i hlr
  have hlr' : l = UScalar.cast .U32 (mach.X86_CSR.val[i.val]) :=
    UScalar.eq_of_val_eq (by simpa using hlr)
  subst hlr'
  obtain ⟨k, hk, hrk⟩ := csr_leaf_node hlf (csr_ne_none _)
  refine ⟨Result.ok_injective ho, a, v, k, ha, hvn, fun h0 => ?_, fun h0 => ?_, hk, hrk⟩
  · rw [if_pos h0] at hv; exact hv
  · rw [if_neg h0] at hv; exact hv

/-- **An accepted `csr_homes_ok`**: every callee-saved register's home holds its entry word. -/
theorem homes_ok_held {ar : Arena} {st : MState} {en : Bool}
    (h : certcheck_mach.csr_homes_ok ar st en = ok true) (r : U32) (hr : r.val ∈ Arch.x86.csrs) :
    Held ar st en r := by
  have all : ∀ j (hj : j < mach.X86_CSR.val.length),
      Held ar st en (UScalar.cast .U32 (mach.X86_CSR.val[j])) := by
    unfold certcheck_mach.csr_homes_ok certcheck_mach.csr_homes_ok_loop at h
    refine BeamcProofs.Opt.Escape.loop_success
      (fun (y : Bool × Usize) =>
        certcheck_mach.csr_homes_ok_loop.body ar st en mach.X86_CSR y.1 y.2)
      (fun (y : Bool × Usize) => y.1 = true → ∀ j (hj : j < mach.X86_CSR.val.length),
        j < y.2.val → Held ar st en (UScalar.cast .U32 (mach.X86_CSR.val[j])))
      (fun o => o = true → ∀ j (hj : j < mach.X86_CSR.val.length),
        Held ar st en (UScalar.cast .U32 (mach.X86_CSR.val[j]))) ?_ ?_ _ _
      (fun _ j _ h0 => absurd h0 (by simp)) h rfl
    · rintro ⟨o, i⟩ ⟨o', i'⟩ inv step ht j hj hji
      obtain ⟨hi, hi', hs⟩ := homes_step step
      obtain ⟨ho, hheld⟩ := hs ht
      have hi2 : i'.val = i.val + 1 := hi'
      have hji2 : j < i'.val := hji
      by_cases e : j = i.val
      · subst e; exact hheld
      · exact inv ho j hj (show j < i.val by omega)
    · rintro ⟨o, i⟩ y inv step ht j hj
      unfold certcheck_mach.csr_homes_ok_loop.body at step
      obtain ⟨sl, hsl, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective hsl
      dsimp only at step
      split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
      · rename_i hge
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e
        have hge' : ¬ i.val < 3 := by simpa [UScalar.lt_equiv] using hge
        have h3 : mach.X86_CSR.val.length = 3 := mach.X86_CSR.property
        exact inv ht j hj (show j < i.val by omega)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
  have hj3 : j < mach.X86_CSR.val.length := by
    have h3 : mach.X86_CSR.val.length = 3 := mach.X86_CSR.property
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp [Arch.x86] at this
    omega
  have hidx := BeamcProofs.CertCheck.SegprodGcInline.csr_idx j hj3
  have e : r = UScalar.cast .U32 (mach.X86_CSR.val[j]) := by
    refine UScalar.eq_of_val_eq ?_
    have : (Arch.x86.csrs)[j]? = some r.val := hj
    exact Option.some.inj (this.symm.trans hidx)
  rw [e]
  exact all j hj3

/-! ## The two halves -/

/-- **CSR-HOMES-HELD, the register half**, at a state reached from the accepted one by moves that
only add nodes and registers. -/
theorem csrHomesHeld_of_ok {ar ar1 : Arena} {st st1 : MState} {en : Bool}
    (h : certcheck_mach.csr_homes_ok ar st en = ok true) (step : Step (ar, st) (ar1, st1))
    (srt : Sorted st1.regs.val) : CsrHomesHeld Arch.x86 ar1 st1 en := by
  intro e he hcsr hnone
  obtain ⟨a, v, k, ha, hv, hreg, -, hk, hr⟩ := homes_ok_held h e.1 hcsr
  have hn : certcheck_mach.csr_home_slot st e.1 en = ok ssa_sym.sym.NONE := by
    rw [← csr_home_slot_congr (BeamcProofs.CertCheck.ApplyGcMem.Step.homes step)]
    exact hnone
  rw [hn] at ha
  have hold := step.2.1 _ _ (reg_bound_holds (hreg (Result.ok_injective ha).symm) hv)
  have ev := BeamcProofs.CertCheck.YoungBelowHeap0.regHolds_unique srt hold ⟨e, he, rfl, rfl⟩
  exact ⟨k, by rw [hr]; simp, by rw [← ev]; exact BeamcProofs.CertCheck.EvalStable.prefix_getElem? (wArena_prefix step.1.1) hk⟩

/-- **CSR-HOMES-HELD, the slot half**: the word at `r`'s home slot is `r`'s entry word. -/
theorem slot_held {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {ar : Arena} {st : MState}
    {en : Bool} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (h : certcheck_mach.csr_homes_ok ar st en = ok true) (hc : Coh Zn R ar st E ρ φ)
    {r a : U32} (hr : r.val ∈ Arch.x86.csrs)
    (ha : certcheck_mach.csr_home_slot st r en = ok a) (hne : a ≠ ssa_sym.sym.NONE) :
    E.csr r.val = some (R.mem.read64 (ρ a.val)) := by
  obtain ⟨a', v, k, ha', hv, -, hslot, hk, hrk⟩ := homes_ok_held h r hr
  rw [ha] at ha'
  cases Result.ok_injective ha'
  rw [slot_bound_sem hc (hslot hne) hv]
  have e : r.val = k.val := by rw [hrk]; simp
  rw [e]
  exact hc.pv.csr _ k hk

/-- **At every collection the machine's homes hold the entry words**: for each callee-saved
register, the word at its home (the save slot of a frame that is up, else the register) is the
caller's word at entry. -/
theorem homeCsr_held {W : Type} {P : Prog} {s : State W}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {ar : Arena} {st : MState}
    {en : Bool} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState} {PE : WEnv → Prop}
    (h : certcheck_mach.csr_homes_ok ar st en = ok true)
    (hm : HomesAt Arch.x86 P s en Zn ar st PE) (hc : Coh Zn (Reads.ofState s.m) ar st E ρ φ)
    (hP : PE E) (r : U32) (hr : r.val ∈ Arch.x86.csrs) :
    E.csr r.val = some (homeCsr Arch.x86 P s r.val) := by
  obtain ⟨a, v, k, ha, hv, hreg, -, hk, hrk⟩ := homes_ok_held h r hr
  by_cases h0 : a = ssa_sym.sym.NONE
  · subst h0
    rw [homeCsr_reg ((hm.reg r hr).mp ha)]
    have hx := hc.hm.regs _ _ (reg_bound_holds (hreg rfl) hv)
    have e : r.val = k.val := by rw [hrk]; simp
    have hx' : s.m.regs r.val = ρ v.val := hx
    rw [hx', e]
    exact hc.pv.csr _ k hk
  · obtain ⟨-, hent, hsl⟩ := hm.slot E ρ φ hc hP r a ha h0
    rw [homeCsr_slot hent hsl]
    exact slot_held h hc hr ha h0

/-! ## Both collections and a `Raise` end call the check -/

/-- An accepted `apply_gc` passed the check at its own state and frame bit. -/
theorem apply_gc_homes {ar arF : Arena} {st stF : MState}
    {roots kept : Slice opt_verify.seg.Loc} {room : U32} {en : Bool}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF)) :
    certcheck_mach.csr_homes_ok ar st en = ok true := by
  unfold certcheck_mach.apply_gc at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | true => exact hb
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have e := Result.ok_injective h
    simp at e

/-- A `Raise` end that `csr_raise_ok` accepted passed the check, inside the frame: with
`homeCsr_held` the caller's callee-saved words are at their homes when the propagation code
(`FrameExit; Ret`) starts. -/
theorem raise_homes {ar : Arena} {st : MState}
    (h : certcheck_mach.path_check.csr_raise_ok ar st = ok opt_verify.VALID) :
    certcheck_mach.csr_homes_ok ar st true = ok true := by
  unfold certcheck_mach.path_check.csr_raise_ok at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | true => exact hb
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact absurd (Result.ok_injective h) (by unfold certcheck.CC_END opt_verify.VALID; decide)

/-- A collecting barrier that `barrier_gc_step` accepted passed the check, inside the frame. -/
theorem barrier_gc_homes {ar ar1 : Arena} {st st1 : MState} {op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    {ws : Slice opt_verify.seg.Write} {c : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.barrier_gc_step ar st (.Barrier op imm args roots) ws = ok (some c, ar1, st1))
    (col : certcheck_mach.barrier_collects op = ok true) :
    certcheck_mach.csr_homes_ok ar st true = ok true := by
  unfold certcheck_mach.barrier_gc_step at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [col] at hb
  cases Result.ok_injective hb
  simp only [↓reduceIte] at h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b1 with
  | true => exact hb1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have e := Result.ok_injective h
    simp at e

/-! ## The premise `held` at the collection's base -/

/-- Two register tables with the same registers at the same places are sorted together. -/
theorem sorted_of_keys {l l' : List (U32 × U32)} (len : l'.length = l.length)
    (key : ∀ j (hj : j < l.length) (hj' : j < l'.length), l'[j].1 = l[j].1) (hs : Sorted l') :
    Sorted l := by
  refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
  have h := List.pairwise_iff_getElem.mp hs a b (by omega) (by omega) hab
  rwa [key a ha (by omega), key b hb (by omega)] at h

/-- `reg_get` only inserts: a sorted table after it was sorted before. -/
theorem sorted_of_reg_get {ar ar' : Arena} {st st' : MState} {r x : U32}
    (h : certcheck_mach.reg_get ar st r = ok (x, ar', st')) (hs : Sorted st'.regs.val) :
    Sorted st.regs.val := by
  have ins : ∀ (i : Usize), (do
        let (x, ar1) ← ssa_sym.sym.Arena.impl.fresh ar
        let v ← certcheck_word.insert_pair st.regs i (r, x)
        ok (x, ar1, { st with regs := v })) = ok (x, ar', st') → Sorted st.regs.val := by
    intro i h
    obtain ⟨⟨x1, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, rfl⟩ := e
    obtain ⟨-, hvv⟩ := BeamcProofs.CertCheck.RegFile.insert_pair_eq hv
    change Sorted v.val at hs
    rw [hvv] at hs
    have sub := (List.sublist_cons_self (r, x1) (st.regs.val.drop i.val)).append_left
      (st.regs.val.take i.val)
    rw [List.take_append_drop] at sub
    exact List.Pairwise.sublist sub hs
  unfold certcheck_mach.reg_get at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · obtain ⟨⟨k, v⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if k = r then _ else _) = _ at h
    split at h
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, rfl⟩ := e
      exact hs
    · exact ins i h
  · exact ins i h

/-- **CSR-HOMES-HELD at an accepted `apply_gc`**, at its base: the premise `held` of
`savedKeep_of_row`. `srt`: the walk keeps the register table sorted. -/
theorem csrHomesHeld_applyGc {R : Reads} {lits : certcheck_word.Lits} {ar arF : Arena}
    {st stF : MState} {roots kept saved : Slice opt_verify.seg.Loc} {room : U32} {en : Bool}
    {ar1 ar2 : Arena} {st1 st2 : MState}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF))
    (out : BeamcProofs.CertCheck.ApplyGcSpec.GcOut R lits ar st roots kept room en saved ar1 st1 ar2
      st2 arF stF)
    (srt : Sorted stF.regs.val) : CsrHomesHeld Arch.x86 ar1 st1 en := by
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, hst2, -, ch, -, -, -, -, hlen, hreg, -, -, -, -, -, -,
    hfin⟩ := out
  subst hst2
  have srt2 : Sorted v.val := by
    rcases hfin with ⟨-, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
    · exact srt
    · exact sorted_of_reg_get hg srt
  exact csrHomesHeld_of_ok (apply_gc_homes h) ch.1
    (sorted_of_keys hlen (fun j hj hj' => (hreg j hj hj').1) srt2)

/-- **CSR-HOMES-HELD at an accepted collecting barrier**, at the boundary's base: the premise `held`
of `barSite_regs`. -/
theorem csrHomesHeld_barrier {R : Reads} {lits : certcheck_word.Lits} {ar arA : Arena}
    {st stA : MState} {op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : Slice opt_verify.seg.Write}
    {c carry : alloc.vec.Vec (U32 × U8 × U32)} {rs saved : Slice opt_verify.seg.Loc} {okb : Bool}
    {arB : Arena} {stB : MState}
    (h : certcheck_mach.barrier_gc_step ar st (.Barrier op imm args roots) ws = ok (some c, arA, stA))
    (col : certcheck_mach.barrier_collects op = ok true)
    (out : BeamcProofs.CertCheck.ApplyGcSpec.BoundaryOut R lits ar st rs saved true carry okb arB stB
      arA stA)
    (srt : Sorted stA.regs.val) : CsrHomesHeld Arch.x86 arB stB true := by
  obtain ⟨v, T, G, Z, Mv, Pa, C, rfl, -, ch, -, -, -, -, hlen, hreg, -⟩ := out
  exact csrHomesHeld_of_ok (barrier_gc_homes h col) ch.1
    (sorted_of_keys hlen (fun j hj hj' => (hreg j hj hj').1) srt)

end BeamcProofs.CertCheck.CsrHomesOk

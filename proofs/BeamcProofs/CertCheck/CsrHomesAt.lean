import BeamcProofs.CertCheck.CsrSiteMach
import BeamcProofs.CertCheck.SegprodSound
import BeamcProofs.RouteB.E2.CsrSlots
import BeamcProofs.RouteB.E2.GcHome
import BeamcProofs.CertCheck.HomesSp
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.ScalarEval

/-!
# The checker's CSR homes are the machine's save slots (CSR-HOMES-AT; P3)

`CsrSiteMach.HomesAt` at a collecting boundary, on x86-64. `check_function_cut` builds the homes
once, by `csr_home_nodes` on `Abi.csr_slots`: the pair `(r, off)` gives the node of `SpEntry + off`,
built as the producer's `sp_node` (`csr_home_nodes_spec`). Every walk step and collection keeps the
table (`HomesTab`). `csr_home_slot r` finds `r`'s entry inside the frame, or `NONE`
(`csr_home_slot_true`; it never fails). With `Abi.csr_slots` the table of the function's own mask
(`slotsSpec`, CHECKMACH-CSR-SLOTS: `CsrSlotsExtracted.csr_slots_of_eq_slotsSpec`), the home of a
saved CSR is `MachEv.saveSlot` (`homesAt_of_tab`).

Premises of `homesAt_of_tab` the segment simulation gives: `up`, the checker's frame bit is the
machine's when the function saves a CSR (`homesAt_inside`: from `GcHome.gc_boundary_entered_saved`;
`homesAt_growth`: the growth runs before `FrameEnter`), and `pin`, the SP register is the entry SP
less the frame.
-/

namespace BeamcProofs.CertCheck.CsrHomesAt

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.AddSound (Grows grows_refl intern_grows imm_grows)
open BeamcProofs.CertCheck.AddReach (grows_trans')
open BeamcProofs.CertCheck.SegprodSound (WFC AT ArithT sp_node_at)
open BeamcProofs.CertCheck.ApplyGc (HomeNone)
open BeamcProofs.CertCheck.CsrSiteMach
open BeamcProofs.CertCheck.Region (Zones)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.E2.CsrSlots (slotsSpec saveSlot_x86_entry)

/-- A loop whose body keeps an invariant and decreases a measure returns (`RewriteSubstTotal`'s,
without its imports). -/
private theorem loop_total_with {State Output : Type}
    (body : State → Result (ControlFlow State Output)) (remaining : State → Nat)
    (invariant : State → Prop) (result : Output → Prop)
    (step : ∀ state, invariant state →
      (∃ out, body state = ok (.done out) ∧ result out) ∨
        (∃ next, body state = ok (.cont next) ∧ invariant next ∧ remaining next < remaining state)) :
    ∀ state, invariant state → ∃ out, loop body state = ok out ∧ result out := by
  intro state
  induction rank : remaining state using Nat.strong_induction_on generalizing state with
  | _ n ih =>
    intro valid
    rw [loop.eq_1]
    obtain ⟨out, finished, holds⟩ | ⟨next, continued, nextValid, decreases⟩ := step state valid
    · exact ⟨out, by simp only [finished, bind_ok], holds⟩
    · obtain ⟨out, run, holds⟩ := ih (remaining next) (rank ▸ decreases) next rfl nextValid
      exact ⟨out, by simp only [continued, bind_ok, run], holds⟩

private theorem usize_add_val {x y z : Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  exact e.2.1

abbrev XA := BeamcCore.Opt.ssa_sym.sym.Arena

/-! ## `csr_home_nodes` -/

/-- Node `a` is the address `SpEntry + off` in every later well-formed arena without overflow. -/
def HomeAddr (ar0 : XA) (a : U32) (off : I64) : Prop :=
  ∀ T : XA, WFC T → ar0.nodes.val <+: T.nodes.val → T.overflow = false → ar0.overflow = false →
    AT T a ∧ ∀ E ρ, PathVal (wArena T) E ρ → T.nodes.val.length ≤ 4294967295 →
      ρ a.val = E.spEntry + off.bv

theorem HomeAddr.mono {ar0 ar1 : XA} {a : U32} {off : I64} (h : HomeAddr ar0 a off)
    (g : Grows ar0 ar1) : HomeAddr ar1 a off := by
  intro T wf pre no no1
  refine h T wf (g.1.trans pre) no ?_
  cases e : ar0.overflow
  · rfl
  · rw [g.2 e] at no1; cases no1

/-- Entry `j` of the table is slot `j`'s register, at its address. -/
def TabOf (slots : List (U32 × I64)) (ar0 : XA) (homes : List (U32 × U32)) : Prop :=
  ∀ (j : Nat) p, homes[j]? = some p → ∃ s, slots[j]? = some s ∧ p.1 = s.1 ∧ HomeAddr ar0 p.2 s.2

/-- **`csr_home_nodes` builds each slot's address.** -/
theorem csr_home_nodes_spec {ar ar' : XA} {slots : Slice (U32 × I64)}
    {out : alloc.vec.Vec (U32 × U32)}
    (h : certcheck_mach.csr_home_nodes ar slots = ok (out, ar')) :
    out.val.length = slots.val.length ∧ TabOf slots.val ar' out.val := by
  unfold certcheck_mach.csr_home_nodes certcheck_mach.csr_home_nodes_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : XA × alloc.vec.Vec (U32 × U32) × Usize) =>
      certcheck_mach.csr_home_nodes_loop.body slots y.1 y.2.1 y.2.2)
    (fun y => y.2.1.val.length = y.2.2.val ∧ y.2.2.val ≤ slots.val.length ∧
      TabOf slots.val y.1 y.2.1.val)
    (fun r => r.1.val.length = slots.val.length ∧ TabOf slots.val r.2 r.1.val) ?_ ?_ _ _
    ⟨by simp [alloc.vec.Vec.new], by simp, by intro j p hp; simp [alloc.vec.Vec.new] at hp⟩ h
  · rintro ⟨a0, o, i⟩ y' ⟨hl, hle, inv⟩ step
    unfold certcheck_mach.csr_home_nodes_loop.body at step
    try dsimp only at step hl hle inv
    split at step
    · obtain ⟨⟨base, ar1⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, off⟩, hs, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ar2, a⟩, ha, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i1, hi1, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at e
      subst e
      obtain ⟨hil, hse⟩ := sidx_ok _ _ _ hs
      have hiv := usize_add_val hi1
      -- the body's node is `sp_node`'s
      have hsp : mach_verify.segprod.sp_node a0 off = ok (a, ar2) := by
        unfold mach_verify.segprod.sp_node
        rw [hb]
        simp only [bind_ok]
        show (if off = 0#i64 then ok (base, ar1) else do
          let i ← lift (IScalar.hcast .U64 off)
          let (k, ar2) ← ssa_sym.sym.Arena.imm ar1 i
          ssa_sym.sym.Arena.add ar2 base k false) = _
        split at ha
        · rename_i hd
          rw [if_pos hd]
          have e := Result.ok_injective ha
          simp only [Prod.mk.injEq] at e
          rw [e.1, e.2]
        · rename_i hd
          rw [if_neg hd]
          obtain ⟨c, hc, ha⟩ := (bind_eq_ok _ _ _).mp ha
          obtain ⟨⟨k, ar3⟩, hk, ha⟩ := (bind_eq_ok _ _ _).mp ha
          obtain ⟨⟨a1, ar4⟩, hadd, ha⟩ := (bind_eq_ok _ _ _).mp ha
          have e := Result.ok_injective ha
          simp only [Prod.mk.injEq] at e
          rw [hc, bind_ok, hk, bind_ok]
          show ssa_sym.sym.Arena.add ar3 base k false = _
          rw [hadd, e.1, e.2]
      obtain ⟨g, hat⟩ := sp_node_at hsp
      have hv1 := Ssa.push_ok _ _ _ ho1
      refine ⟨?_, ?_, ?_⟩
      · show o1.val.length = i1.val
        rw [hv1, hiv]; simp [hl]
      · show i1.val ≤ _
        rw [hiv]; simpa using hil
      · intro j p hp
        change o1.val[j]? = some p at hp
        rw [hv1] at hp
        by_cases hj : j < o.val.length
        · rw [List.getElem?_append_left hj] at hp
          obtain ⟨s, h1, h2, h3⟩ := inv j p hp
          exact ⟨s, h1, h2, h3.mono g⟩
        · have hj' : j = o.val.length := by
            have := (List.getElem?_eq_some_iff.mp hp).1
            simp at this; omega
          subst hj'
          simp only [List.getElem?_concat_length, Option.some.injEq] at hp
          subst hp
          refine ⟨(r, off), ?_, rfl, fun T wf pre no no0 => hat T wf pre no0⟩
          rw [hl, List.getElem?_eq_getElem hil, hse]
    · cases Result.ok_injective step
  · rintro ⟨a0, o, i⟩ y' ⟨hl, hle, inv⟩ step
    unfold certcheck_mach.csr_home_nodes_loop.body at step
    try dsimp only at step hl hle inv
    split at step
    · obtain ⟨⟨base, ar1⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, off⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ar2, a⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      refine ⟨?_, inv⟩
      have hge' : slots.val.length ≤ i.val := by simpa [Slice.len] using hge
      show o.val.length = _
      omega

/-! ## Along the walk -/

/-- **The table invariant along a path**: the state's homes are the table of `slots` built at an
arena the current one grew from. -/
def HomesTab (slots : List (U32 × I64)) (a : XA × Coh.MState) : Prop :=
  a.2.csr_homes.val.length = slots.length ∧
    ∃ ar0, Grows ar0 a.1 ∧ TabOf slots ar0 a.2.csr_homes.val

/-- At the path start (`check_function_cut`). -/
theorem homesTab_start {ar ar' : XA} {slots : Slice (U32 × I64)} {out : alloc.vec.Vec (U32 × U32)}
    {st : Coh.MState} (h : certcheck_mach.csr_home_nodes ar slots = ok (out, ar'))
    (hs : st.csr_homes = out) : HomesTab slots.val (ar', st) := by
  obtain ⟨h1, h2⟩ := csr_home_nodes_spec h
  exact ⟨by rw [hs]; exact h1, ar', grows_refl _, by rw [hs]; exact h2⟩

/-- Any move that keeps `csr_homes` and grows the arena keeps the table. -/
theorem HomesTab.keep {slots : List (U32 × I64)} {a b : XA × Coh.MState} (h : HomesTab slots a)
    (hh : b.2.csr_homes = a.2.csr_homes) (g : Grows a.1 b.1) : HomesTab slots b := by
  obtain ⟨hl, ar0, g0, ht⟩ := h
  exact ⟨by rw [hh]; exact hl, ar0, grows_trans' g0 g, by rw [hh]; exact ht⟩

/-- Kept by every `Step`. -/
theorem homesTab_step {slots : List (U32 × I64)} {a b : XA × Coh.MState} (hs : Coh.Step a b)
    (h : HomesTab slots a) : HomesTab slots b :=
  h.keep (BeamcProofs.CertCheck.ApplyGcMem.Step.homes hs) hs.1

/-- Kept across a collection: to the base after loops 0 and 1, and to the result. -/
theorem homesTab_gc {R : Reads} {lits : certcheck_word.Lits} {ar : XA} {st : Coh.MState}
    {roots kept : Slice opt_verify.seg.Loc} {room : U32} {en : Bool}
    {saved : Slice opt_verify.seg.Loc} {ar1 ar2 arF : XA} {st1 st2 stF : Coh.MState}
    {slots : List (U32 × I64)}
    (out : BeamcProofs.CertCheck.ApplyGcSpec.GcOut R lits ar st roots kept room en saved ar1 st1
      ar2 st2 arF stF)
    (h : HomesTab slots (ar, st)) : HomesTab slots (ar1, st1) ∧ HomesTab slots (arF, stF) := by
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, rfl, -, ch, -, -, -, g12, -, -, -, -, -, -, -, -, fin⟩ :=
    out
  have h1 := homesTab_step ch.1 h
  refine ⟨h1, ?_⟩
  have h2 : HomesTab slots (ar2, BeamcProofs.CertCheck.ApplyGcSpec.gcState st1 v carry ep er T G Z Mv Pa) :=
    h1.keep rfl ⟨g12.1, g12.2.1⟩
  rcases fin with ⟨rfl, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
  · exact h2
  · exact (homesTab_step (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1 h2).keep rfl
      (grows_refl _)

/-! ## `csr_home_slot` -/

/-- **`csr_home_slot` inside the frame** never fails: it returns `r`'s entry, or `NONE` when the
table has none. -/
theorem csr_home_slot_true (st : Coh.MState) (r : U32) :
    ∃ a, certcheck_mach.csr_home_slot st r true = ok a ∧
      ((∃ j : Nat, st.csr_homes.val[j]? = some (r, a)) ∨
        (a = ssa_sym.sym.NONE ∧ ∀ p ∈ st.csr_homes.val, p.1 ≠ r)) := by
  unfold certcheck_mach.csr_home_slot certcheck_mach.csr_home_slot_loop
  simp only [ite_true]
  refine loop_total_with
    (fun (y : U32 × Usize) => certcheck_mach.csr_home_slot_loop.body st r y.1 y.2)
    (fun y => st.csr_homes.val.length - y.2.val)
    (fun y => (∃ j : Nat, st.csr_homes.val[j]? = some (r, y.1)) ∨
      (y.1 = ssa_sym.sym.NONE ∧ ∀ j < y.2.val, ∀ p, st.csr_homes.val[j]? = some p → p.1 ≠ r))
    (fun a => (∃ j : Nat, st.csr_homes.val[j]? = some (r, a)) ∨
      (a = ssa_sym.sym.NONE ∧ ∀ p ∈ st.csr_homes.val, p.1 ≠ r)) ?_
    (ssa_sym.sym.NONE, 0#usize) (.inr ⟨rfl, fun j hj => absurd hj (by simp)⟩)
  rintro ⟨o, i⟩ inv
  dsimp only at inv
  by_cases hi : i.val < st.csr_homes.val.length
  · refine .inr ?_
    have hx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (U32 × U32)) st.csr_homes i =
        ok st.csr_homes.val[i.val] := by
      rw [alloc.vec.Vec.index_slice_index]
      unfold alloc.vec.Vec.index_usize
      have e : st.csr_homes[i.val]? = some st.csr_homes.val[i.val] := List.getElem?_eq_getElem hi
      rw [e]
    obtain ⟨z, hz, hzv⟩ := BeamcProofs.uadd_ok i 1#usize (by
      have := st.csr_homes.property
      simp only [UScalar.max] at *
      scalar_tac)
    have hzv' : z.val = i.val + 1 := by simpa using hzv
    have hlt : i < alloc.vec.Vec.len st.csr_homes := by
      simpa [UScalar.lt_equiv, alloc.vec.Vec.len] using hi
    refine ⟨(if st.csr_homes.val[i.val].1 = r then st.csr_homes.val[i.val].2 else o, z), ?_, ?_, ?_⟩
    · unfold certcheck_mach.csr_home_slot_loop.body
      simp only [hlt, ite_true, hx, bind_ok]
      show (do
        let out1 ← (if st.csr_homes.val[i.val].1 = r then ok st.csr_homes.val[i.val].2 else ok o)
        let i4 ← i + 1#usize
        ok (cont (out1, i4))) = _
      split <;> simp [hz]
    · dsimp only
      split
      · rename_i he
        refine .inl ⟨i.val, ?_⟩
        rw [List.getElem?_eq_getElem hi, ← he]
        rfl
      · rename_i he
        rcases inv with h | ⟨h1, h2⟩
        · exact .inl h
        · refine .inr ⟨h1, fun j hj p hp => ?_⟩
          by_cases hji : j = i.val
          · subst hji
            rw [List.getElem?_eq_getElem hi] at hp
            cases hp; exact he
          · exact h2 j (by omega) p hp
    · dsimp only; omega
  · refine .inl ⟨o, ?_, ?_⟩
    · have hlt : ¬ i < alloc.vec.Vec.len st.csr_homes := by
        simpa [UScalar.lt_equiv, alloc.vec.Vec.len] using hi
      unfold certcheck_mach.csr_home_slot_loop.body
      simp only [hlt, ite_false]
    · rcases inv with h | ⟨h1, h2⟩
      · exact .inl h
      · refine .inr ⟨h1, fun p hp => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        exact h2 j (by omega) _ (List.getElem?_eq_getElem hj)

/-! ## `HomesAt` -/

/-- An address node is in the arena. -/
theorem at_lt {T : XA} {a : U32} (h : AT T a) : a.val < T.nodes.val.length := by
  have hl : a.val < (wArena T).length := by
    cases h with
    | spEntry h => exact (List.getElem?_eq_some_iff.mp h).1
    | imm h => exact (List.getElem?_eq_some_iff.mp h).1
    | add h => exact (List.getElem?_eq_some_iff.mp h).1
    | sub h => exact (List.getElem?_eq_some_iff.mp h).1
  simpa [wArena] using hl

/-- An address node is not `NONE`. -/
theorem at_ne_none {T : XA} {a : U32} (h : AT T a) (sm : T.nodes.val.length ≤ 4294967295) :
    a ≠ ssa_sym.sym.NONE := by
  have hl := at_lt h
  intro e
  rw [e, BeamcProofs.CertCheck.Coh.none_val] at hl
  omega

/-- A home slot's address is a node of the arena. -/
theorem homeSlot_lt {slots : List (U32 × I64)} {ar : XA} {st : Coh.MState} (tab : HomesTab slots (ar, st))
    (wf : WFC ar) (no : ar.overflow = false) {r a : U32}
    (h : certcheck_mach.csr_home_slot st r true = ok a) (hne : a ≠ ssa_sym.sym.NONE) :
    a.val < ar.nodes.val.length := by
  obtain ⟨-, ar0, g0, ht⟩ := tab
  have no0 : ar0.overflow = false := by
    cases e : ar0.overflow
    · rfl
    · have := g0.2 e; rw [no] at this; cases this
  obtain ⟨a', ha, hc⟩ := csr_home_slot_true st r
  rw [h] at ha
  cases Result.ok_injective ha
  rcases hc with ⟨j, hj⟩ | ⟨e, -⟩
  · obtain ⟨_, -, -, h3⟩ := ht j _ hj
    exact at_lt (h3 ar wf g0.1 no no0).1
  · exact absurd e hne

/-- The saved CSRs of x86-64 are distinct registers below 256. -/
theorem saved_x86 : ∀ mask : Nat, (savedCsrs Arch.x86.csrs mask).Nodup ∧
    ∀ r ∈ savedCsrs Arch.x86.csrs mask, r < 256 := by
  intro mask
  simp only [Arch.x86, savedCsrs]
  split <;> split <;> split <;> simp

/-- The slot's offset as a word. -/
theorem off_bv {off : I64} {n : Nat} (h : off.val = -(8 * (n : Int))) :
    off.bv = -(BitVec.ofNat 64 (8 * n)) := by
  have e : off.bv = BitVec.ofInt 64 off.val := (BitVec.ofInt_toInt).symm
  have h8 : (8 * (n : Int)) = ((8 * n : Nat) : Int) := by simp
  rw [e, h, h8, BitVec.ofInt_neg, BitVec.ofInt_natCast]

/-- **CSR-HOMES-AT** (x86-64): the checker's homes are the machine's. `tab`: the table is that of
`Abi.csr_slots` (`homesTab_start` / `_step` / `_gc`); `hslots`: which is the mask's save-slot table
(CHECKMACH-CSR-SLOTS); `fit`: the save area fits the frame; `up`: when the function saves a CSR, the
checker's frame bit is the machine's; `pin`: inside the frame SP is the entry SP less the frame. -/
theorem homesAt_of_tab {P : Prog} {W : Type} {s : State W} {en : Bool} {Zn : Zones} {ar1 : XA}
    {st1 : Coh.MState} {PE : WEnv → Prop} {slots : List (U32 × I64)}
    (tab : HomesTab slots (ar1, st1))
    (hslots : slots.map (fun p => (p.1.val, p.2.val)) =
      slotsSpec Arch.x86.csrs (P.savedCsrMask s.func))
    (fit : 8 * (P.saved Arch.x86 s.func).length ≤ P.frameSize s.func)
    (wf : WFC ar1) (no : ar1.overflow = false) (sm : ar1.nodes.val.length ≤ 4294967295)
    (up : P.saved Arch.x86 s.func ≠ [] → s.entered = en)
    (pin : ∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → PE E → s.entered = true →
      E.spEntry = s.m.regs Arch.x86.spReg + BitVec.ofNat 64 (P.frameSize s.func)) :
    HomesAt Arch.x86 P s en Zn ar1 st1 PE := by
  obtain ⟨hlen, ar0, g0, ht⟩ := tab
  have no0 : ar0.overflow = false := by
    cases e : ar0.overflow
    · rfl
    · have := g0.2 e; rw [no] at this; cases this
  have hsl : slots.length = (P.saved Arch.x86 s.func).length := by
    have := congrArg List.length hslots
    simpa [BeamcProofs.RouteB.E2.CsrSlots.slotsSpec_length, Prog.saved] using this
  by_cases hs : P.saved Arch.x86 s.func = []
  · refine homesAt_nosave en hs (List.eq_nil_of_length_eq_zero ?_)
    rw [hlen, hsl, hs]; rfl
  have hup := up hs
  cases en with
  | false =>
    have hn : ∀ r, certcheck_mach.csr_home_slot st1 r false = ok ssa_sym.sym.NONE := fun _ => rfl
    refine ⟨fun r _ => ⟨fun _ he => ?_, fun _ => hn r⟩, fun E ρ φ _ _ r a hr hne => ?_⟩
    · rw [hup] at he; cases he
    · rw [hn] at hr
      exact absurd (Result.ok_injective hr).symm hne
  | true =>
  have nd : (P.saved Arch.x86 s.func).Nodup := (saved_x86 (P.savedCsrMask s.func)).1
  have lt256 : ∀ r ∈ P.saved Arch.x86 s.func, r < 256 := (saved_x86 (P.savedCsrMask s.func)).2
  -- entry `j`: the `j`-th saved CSR at its slot
  have entry : ∀ (j : Nat) (r a : U32), st1.csr_homes.val[j]? = some (r, a) →
      ∃ off : I64, (P.saved Arch.x86 s.func)[j]? = some r.val ∧
        off.val = -(8 * (((P.saved Arch.x86 s.func).length - j : Nat) : Int)) ∧
        HomeAddr ar0 a off := by
    intro j r a hj
    obtain ⟨⟨r', off⟩, h1, h2, h3⟩ := ht j _ hj
    cases (show r = r' from h2)
    have hjl : j < (P.saved Arch.x86 s.func).length := by
      rw [← hsl]; exact (List.getElem?_eq_some_iff.mp h1).1
    have h4 := congrArg (fun l => l[j]?) hslots
    simp only [List.getElem?_map, h1, Option.map_some] at h4
    rw [BeamcProofs.RouteB.E2.CsrSlots.slotsSpec_get _ _ _ hjl] at h4
    simp only [Option.some.injEq, Prod.mk.injEq] at h4
    refine ⟨off, ?_, h4.2, h3⟩
    rw [List.getElem?_eq_getElem hjl, h4.1]
    simp only [List.getD_eq_getElem?_getD]
    erw [List.getElem?_eq_getElem hjl]
    rfl
  have hne : ∀ (j : Nat) (r a : U32), st1.csr_homes.val[j]? = some (r, a) → a ≠ ssa_sym.sym.NONE := by
    intro j r a hj
    obtain ⟨off, -, -, h3⟩ := entry j r a hj
    exact at_ne_none (h3 ar1 wf g0.1 no no0).1 sm
  -- a register is saved exactly when the table has an entry for it
  have key : ∀ r : U32, (∀ p ∈ st1.csr_homes.val, p.1 ≠ r) ↔ r.val ∉ P.saved Arch.x86 s.func := by
    intro r
    constructor
    · intro h hm
      obtain ⟨j, hj, hjr⟩ := List.getElem_of_mem hm
      have hj' : j < st1.csr_homes.val.length := by
        have : st1.csr_homes.val.length = slots.length := hlen
        omega
      obtain ⟨off, h1, -, -⟩ := entry j _ _ (List.getElem?_eq_getElem hj')
      rw [List.getElem?_eq_getElem hj, hjr] at h1
      exact h _ (List.getElem_mem hj') (UScalar.eq_of_val_eq (Option.some.inj h1).symm)
    · rintro h ⟨r', a⟩ hp rfl
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hp
      obtain ⟨off, h1, -, -⟩ := entry j _ _ hj
      exact h (List.mem_of_getElem? h1)
  have slotNone : ∀ r : Nat, saveSlot Arch.x86 P s.func (s.m.regs Arch.x86.spReg) r = none ↔
      r ∉ P.saved Arch.x86 s.func := by
    intro r
    simp [saveSlot, List.idxOf?_eq_none_iff]
  constructor
  · intro r _
    obtain ⟨a, ha, hc⟩ := csr_home_slot_true st1 r
    constructor
    · intro hn _
      refine (slotNone _).mpr ((key r).mp ?_)
      rcases hc with ⟨j, hj⟩ | ⟨-, h⟩
      · have e : a = ssa_sym.sym.NONE := by
          unfold HomeNone at hn
          rw [ha] at hn; exact Result.ok_injective hn
        exact absurd e (hne j r a hj)
      · exact h
    · intro hr
      have hk := (key r).mpr ((slotNone _).mp (hr hup))
      rcases hc with ⟨j, hj⟩ | ⟨rfl, -⟩
      · exact absurd rfl (hk _ (List.mem_of_getElem? hj))
      · exact ha
  · intro E ρ φ hcoh hP r a hr hna
    obtain ⟨a', ha, hc⟩ := csr_home_slot_true st1 r
    rw [ha] at hr
    cases Result.ok_injective hr
    rcases hc with ⟨j, hj⟩ | ⟨rfl, -⟩
    swap
    · exact absurd rfl hna
    obtain ⟨off, h1, h2, h3⟩ := entry j r a hj
    refine ⟨lt256 _ (List.mem_of_getElem? h1), hup, ?_⟩
    obtain ⟨hjl, hje⟩ := List.getElem?_eq_some_iff.mp h1
    have hidx : (P.saved Arch.x86 s.func).idxOf? r.val = some j := by
      rw [List.idxOf?_eq_some_iff]
      refine ⟨hjl, by simp [hje], fun k hk => ?_⟩
      intro e
      have e' : (P.saved Arch.x86 s.func)[k]'(Nat.lt_trans hk hjl) =
          (P.saved Arch.x86 s.func)[j] := by simpa [← hje] using e
      exact absurd ((List.Nodup.getElem_inj_iff nd).mp e') (Nat.ne_of_lt hk)
    rw [saveSlot_x86_entry P s.func _ r.val j hidx fit]
    congr 1
    rw [(h3 ar1 wf g0.1 no no0).2 E ρ hcoh.pv sm, pin E ρ φ hcoh hP hup, off_bv h2,
      BitVec.sub_eq_add_neg]

/-- The mask bit `saved_csrs` tests for the `k`-th callee-saved register. -/
theorem mask_bit (m : BitVec 8) (k : Nat) (hk : k < 3) :
    ((m &&& (1#8 <<< k)) ≠ 0#8) ↔ m.toNat / 2 ^ k % 2 = 1 := by
  revert m
  interval_cases k <;> decide

/-- One more callee-saved register: one more saved when its mask bit is set. -/
theorem savedLen_step (mask k : Nat) (hk : k < 3) :
    (savedCsrs (Arch.x86.csrs.take (k + 1)) mask).length =
      (savedCsrs (Arch.x86.csrs.take k) mask).length + (if mask / 2 ^ k % 2 = 1 then 1 else 0) := by
  have h2 : mask / 2 ^ 2 = mask / 2 / 2 := by omega
  have h1 : mask / 2 ^ 1 = mask / 2 := by simp
  have h0 : mask / 2 ^ 0 = mask := by simp
  interval_cases k
  · rw [h0]
    simp only [Arch.x86, List.take, savedCsrs]
    split <;> rfl
  · rw [h1]
    simp only [Arch.x86, List.take, savedCsrs]
    split <;> split <;> rfl
  · rw [h2]
    simp only [Arch.x86, List.take, savedCsrs]
    split <;> split <;> split <;> rfl

/-- **`segprod::saved_csrs` lists as many registers as `Prog.saved`** (x86-64). -/
theorem saved_csrs_length {mf : BeamcCore.Mach.mach.PhysMachFunction} {sv : alloc.vec.Vec U32}
    (h : mach_verify.segprod.saved_csrs mf = ok sv) :
    sv.val.length = (savedCsrs Arch.x86.csrs mf.saved_csr_mask.val).length := by
  have hlen : (Slice.len (Array.to_slice mach.X86_CSR)).val = 3 := by
    simp [Slice.len, Array.to_slice, BeamcProofs.CertCheck.SegprodGcInline.x86_csr_val]
  unfold mach_verify.segprod.saved_csrs mach_verify.segprod.saved_csrs_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec U32 × Usize) => mach_verify.segprod.saved_csrs_loop.body mf y.1 y.2)
    (fun y => y.2.val ≤ 3 ∧ y.1.val.length =
      (savedCsrs (Arch.x86.csrs.take y.2.val) mf.saved_csr_mask.val).length)
    (fun o => o.val.length = (savedCsrs Arch.x86.csrs mf.saved_csr_mask.val).length) ?_ ?_ _ _
    ⟨by simp, by simp [alloc.vec.Vec.new, savedCsrs]⟩ h
  · rintro ⟨o, k⟩ y' ⟨hk3, inv⟩ step
    unfold mach_verify.segprod.saved_csrs_loop.body at step
    simp only [lift, bind_ok] at step
    dsimp only at hk3 inv
    split at step
    · rename_i hlt
      have hk : k.val < 3 := by rw [← hlen]; simpa using hlt
      obtain ⟨i1, h1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, hk1, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at e
      subst e
      have hkv := usize_add_val hk1
      have hkv' : k1.val = k.val + 1 := by simpa using hkv
      rw [BeamcProofs.ushl_u_ok _ _ (by show k.val < 8; omega)] at h1
      have hi1 := Result.ok_injective h1
      subst hi1
      have hb := mask_bit mf.saved_csr_mask.bv k.val hk
      have hcond : ((mf.saved_csr_mask &&& (⟨(1#u8).bv <<< k.val⟩ : U8)) != 0#u8) = true ↔
          mf.saved_csr_mask.val / 2 ^ k.val % 2 = 1 := by
        rw [bne_iff_ne, ← show mf.saved_csr_mask.bv.toNat = mf.saved_csr_mask.val from rfl, ← hb]
        exact not_congr ⟨fun h => congrArg UScalar.bv h, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
      refine ⟨by show k1.val ≤ 3; omega, ?_⟩
      show o1.val.length = (savedCsrs (Arch.x86.csrs.take k1.val) _).length
      have hgrow : o1.val.length = o.val.length +
          (if mf.saved_csr_mask.val / 2 ^ k.val % 2 = 1 then 1 else 0) := by
        split at ho
        · rename_i hc
          obtain ⟨i3, -, ho⟩ := (bind_eq_ok _ _ _).mp ho
          rw [Ssa.push_ok _ _ _ ho, ite_eq_left (hcond.mp hc)]; simp
        · rename_i hc
          cases Result.ok_injective ho
          rw [ite_eq_right (fun h => hc (hcond.mpr h))]; rfl
      rw [hgrow, inv, hkv', savedLen_step _ _ hk]
    · cases Result.ok_injective step
  · rintro ⟨o, k⟩ y' ⟨hk3, inv⟩ step
    unfold mach_verify.segprod.saved_csrs_loop.body at step
    simp only [lift, bind_ok] at step
    dsimp only at hk3 inv
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      have hk : ¬ k.val < 3 := by rw [← hlen]; simpa using hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      have hk' : k.val = 3 := by omega
      rw [inv, hk']
      rfl

/-- **`fit`**: in a function `produce` accepted the save area fits the frame. -/
theorem fit_of_produce {P : Prog} {g : Nat} {ar ar' : XA}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {target : BeamcCore.Opt.Target} {nblocks : Usize}
    {cuts : Slice (U32 × U32)}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {out : mach_verify.segprod.SegOut}
    (hp : mach_verify.segprod.produce ar mf target nblocks cuts sigs atoms = ok (.Ok out, ar'))
    (hmask : P.savedCsrMask g = mf.saved_csr_mask.val) (hframe : P.frameSize g = mf.frame_size.val) :
    8 * (P.saved Arch.x86 g).length ≤ P.frameSize g := by
  obtain ⟨hm, hfit⟩ := BeamcProofs.RouteB.E2.produce_frame_ok hp
  rw [Prog.saved, hmask, hframe]
  by_cases hf : mf.frame_size = 0#u32
  · have h0 : mf.saved_csr_mask = 0#u8 := by
      by_contra hne; exact absurd hf (hm hne)
    rw [h0]
    simp [Arch.x86, savedCsrs]
  · obtain ⟨v, hv, h8, -⟩ := BeamcProofs.RouteB.E2.frame_fits_true (hfit hf)
    rw [← saved_csrs_length hv]
    exact h8

/-- **CSR-HOMES-AT inside the frame** (every collection but the growth, `en = true`): `up` from the
producer's `collects_where_framed` and `EnterInv` (`GcHome.gc_boundary_entered_saved`), `pin` from
the producer's offset `d = -frame`, `fit` from `produce` (`fit_of_produce`). A collecting barrier with
no safepoint (`call_roots` on `NONE`) is placed by the check `collects_where_framed mf 0 d`: take
`safepoint = 0` there; its row has no root to list. -/
theorem homesAt_inside {P : Prog} {W : Type} {s : State W} {Zn : Zones} {ar1 : XA}
    {st1 : Coh.MState} {PE : WEnv → Prop} {slots : List (U32 × I64)}
    {ar ar' : XA} {mf : BeamcCore.Mach.mach.PhysMachFunction} {target : BeamcCore.Opt.Target}
    {nblocks : Usize} {cuts : Slice (U32 × U32)} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {out : mach_verify.segprod.SegOut}
    (hp : mach_verify.segprod.produce ar mf target nblocks cuts sigs atoms = ok (.Ok out, ar'))
    {safepoint : U32} {d : I64}
    (hc : mach_verify.segprod.collects_where_framed mf safepoint d = ok true)
    (inv : BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val s d.val)
    (hsp : safepoint ≠ opt_verify.seg.NONE)
    (hmask : P.savedCsrMask s.func = mf.saved_csr_mask.val)
    (hframe : P.frameSize s.func = mf.frame_size.val)
    (tab : HomesTab slots (ar1, st1))
    (hslots : slots.map (fun p => (p.1.val, p.2.val)) = slotsSpec Arch.x86.csrs mf.saved_csr_mask.val)
    (wf : WFC ar1) (no : ar1.overflow = false) (sm : ar1.nodes.val.length ≤ 4294967295)
    (spd : ∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → PE E →
      s.m.regs Arch.x86.spReg = E.spEntry + d.bv) :
    HomesAt Arch.x86 P s true Zn ar1 st1 PE := by
  have savedNe : P.saved Arch.x86 s.func ≠ [] → mf.saved_csr_mask ≠ 0#u8 := by
    intro h e
    apply h
    rw [Prog.saved, hmask, e]
    rfl
  by_cases hs : P.saved Arch.x86 s.func = []
  · obtain ⟨hlen, -⟩ := tab
    refine homesAt_nosave true hs (List.eq_nil_of_length_eq_zero ?_)
    have h1 := congrArg List.length hslots
    rw [List.length_map, BeamcProofs.RouteB.E2.CsrSlots.slotsSpec_length, ← hmask] at h1
    have h2 : (savedCsrs Arch.x86.csrs (P.savedCsrMask s.func)).length = 0 := by
      have := congrArg List.length hs
      simpa [Prog.saved] using this
    rw [show st1.csr_homes.val.length = slots.length from hlen, h1, h2]
  obtain ⟨hd, he⟩ := BeamcProofs.RouteB.E2.gc_boundary_entered_saved hp hc inv hsp (savedNe hs)
  refine homesAt_of_tab tab (by rw [hmask]; exact hslots) (fit_of_produce hp hmask hframe) wf no sm (fun _ => he)
    fun E ρ φ hcoh hP _ => ?_
  have hdb : d.bv = -(BitVec.ofNat 64 mf.frame_size.val) := by
    have e : d.bv = BitVec.ofInt 64 d.val := (BitVec.ofInt_toInt).symm
    rw [e, hd, BitVec.ofInt_neg, BitVec.ofInt_natCast]
  rw [spd E ρ φ hcoh hP, hframe, hdb, BitVec.add_assoc, BitVec.add_comm (-_), BitVec.add_neg_eq_sub,
    BitVec.sub_self, BitVec.add_zero]

/-- **CSR-HOMES-AT at the growth** (`en = false`): before `FrameEnter`, or in a function that saves
nothing, every CSR's home is its register. -/
theorem homesAt_growth {arch : Arch} {P : Prog} {W : Type} {s : State W} {Zn : Zones} {ar1 : XA}
    {st1 : Coh.MState} {PE : WEnv → Prop}
    (unentered : s.entered = false ∨ P.saved arch s.func = []) :
    HomesAt arch P s false Zn ar1 st1 PE := by
  have hn : ∀ r, certcheck_mach.csr_home_slot st1 r false = ok ssa_sym.sym.NONE := fun _ => rfl
  refine ⟨fun r _ => ⟨fun _ he => ?_, fun _ => hn r⟩, fun E ρ φ _ _ r a hr hne => ?_⟩
  · rcases unentered with h | h
    · rw [h] at he; cases he
    · simp [saveSlot, h]
  · rw [hn] at hr
    exact absurd (Result.ok_injective hr).symm hne

end BeamcProofs.CertCheck.CsrHomesAt

import BeamcProofs.CertCheck.FinishBarrierWalk
import BeamcProofs.CertCheck.FrameKept
import BeamcProofs.CertCheck.BarZone

/-!
# The checker's state across a non-collecting barrier (V1b)

A barrier whose row does not collect (`B_ADD`, `B_SUB`) opens an epoch and moves nothing: the registers it does not
write keep their nodes, the terms and facts stay, the frame's writes are carried (`noncollect_frame_carry`), and the
results' nodes, new or paired, hold the words the call returned.

* `frameCarry_sp2`: where the carry is taken from when the stack pointer follows two operands (`sp_args`);
* `kept_of_frame`: a carried word is the same after the call, from the machine's stack rule;
* `cohAtP_ncState`: the state change at a fixed arena keeps `CohAtP`. The results' words are pinned before it
  (`FinishBarrierWalk.cohAtP_grow_pin`), a paired result becomes live here, the view grows.
-/

namespace BeamcProofs.CertCheck.BarNcState

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.Region (Zones TermWord RegionFacts)
open BeamcProofs.CertCheck.LiveWalk (Cov RL)
open BeamcProofs.CertCheck.FrameKept (CarriedF isSpEntry_true frameCarryF_loop)
open BeamcProofs.CertCheck.BifCmpWalk (Carried carried_holds frameCarry_aligned)
open BeamcProofs.Ssa (bind_eq_ok)

variable {hv : BeamcProofs.Sim.HeapView}
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {ma : BeamcProofs.SsaSym.W.Openings}
variable {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
variable {pin : Nat → Option (BitVec 64)}
variable {lits : certcheck_word.Lits}

/-! ## The term facts of two states with the same tables -/

private theorem next_usize (k : Usize) (room : k.val + 1 ≤ Usize.max) :
    ∃ next : Usize, k + 1#usize = ok next ∧ next.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#usize
  cases h : k + 1#usize <;> simp_all; scalar_tac

/-- `contains` finds every member. -/
theorem contains_of_mem {xs : Slice U32} {x : U32} (h : x ∈ xs.val) : certcheck_mach.contains xs x = ok true := by
  have len : (Slice.len xs).val = xs.val.length := by simp
  have key : ∀ (n : Nat) (i : Usize) (f : Bool), xs.val.length - i.val = n →
      (f = true ∨ ∃ j, ∃ hj : j < xs.val.length, i.val ≤ j ∧ xs.val[j] = x) →
      loop (fun (p : Usize × Bool) => certcheck_mach.contains_loop.body xs x p.1 p.2) (i, f) = ok true := by
    intro n
    induction n with
    | zero =>
      rintro i f hn hf
      have ht : f = true := hf.resolve_right fun ⟨j, hj, hle, _⟩ => by omega
      have hge : ¬ i < Slice.len xs := fun hc => by
        have : i.val < (Slice.len xs).val := hc
        omega
      rw [loop.eq_1]
      have hb : certcheck_mach.contains_loop.body xs x i f = ok (.done true) := by
        unfold certcheck_mach.contains_loop.body
        simp [hge, ht]
      simp only [hb, bind_ok]
    | succ n ih =>
      rintro i f hn hf
      have hi : i.val < xs.val.length := by omega
      have hlt : i < Slice.len xs := by
        show i.val < (Slice.len xs).val
        omega
      rw [loop.eq_1]
      cases f with
      | true =>
        have hb : certcheck_mach.contains_loop.body xs x i true = ok (.done true) := by
          unfold certcheck_mach.contains_loop.body
          simp [hlt]
        simp only [hb, bind_ok]
      | false =>
        obtain ⟨i', hi', hv⟩ := next_usize i (by have := (Slice.len xs).hBounds; scalar_tac)
        have hx : Slice.index_usize xs i = ok xs.val[i.val] := by
          unfold Slice.index_usize
          rw [show xs[i]? = xs.val[i.val]? from rfl, List.getElem?_eq_getElem hi]
          rfl
        have hb : certcheck_mach.contains_loop.body xs x i false = ok (.cont (i', decide (xs.val[i.val] = x))) := by
          unfold certcheck_mach.contains_loop.body
          simp [hlt, hx, hi']
        simp only [hb, bind_ok]
        refine ih i' _ (by omega) ?_
        obtain hf | ⟨j, hj, hle, he⟩ := hf
        · cases hf
        by_cases hji : j = i.val
        · subst hji
          exact .inl (by simp only [decide_eq_true_eq]; exact he)
        · exact .inr ⟨j, hj, by omega, he⟩
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem h
  exact key _ 0#usize false rfl (.inr ⟨j, hj, by simp, he⟩)

/-- A term word of a state is one of any state with its term and the same tag and size facts. -/
theorem termWord_back {b : U32} {k : I64} {w : U8} {st st2 : MState} (tags : st2.tags = st.tags)
    (sizes : st2.sizes = st.sizes) (hb : b ∈ st.terms.val) (h : TermWord b k w st2) : TermWord b k w st := by
  obtain ⟨-, hw, tag, ht, hbc⟩ := h
  refine ⟨contains_of_mem (by simpa [BeamcProofs.Ssa.deref_val] using hb), hw, tag, by rw [← tags]; exact ht, ?_⟩
  have e : Region.boxedTest tag k b st = Region.boxedTest tag k b st2 := by
    unfold Region.boxedTest
    rw [sizes]
  rw [e]
  exact hbc

/-! ## The frame's writes -/

/-- **Where a paired call's carry is taken from**: its stack pointer is the third argument (`sp_args`: two operands
come first), and every carried entry is a write of the frame at or above it, every later write apart. -/
theorem frameCarry_sp2 {ar : Arena} {st : MState} {op : U32} {args : Slice U32}
    {carry : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.noncollect_frame_carry ar st op args = ok carry)
    (hs : certcheck_mach.sp_args op = ok 1#usize) :
    ∀ e ∈ carry.val, ∃ i1 sb sk, args.val[2]? = some i1 ∧
      certcheck_mach.base_off ar i1 = ok (sb, sk) ∧ ar.nodes.val[sb.val]? = some .SpEntry ∧
      CarriedF ar st sk e := by
  unfold certcheck_mach.noncollect_frame_carry at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective (hs.symm.trans hn)
  obtain ⟨at1, hat, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl : at1 = 2#usize := by simpa using hat.symm
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have none : ∀ {c : alloc.vec.Vec (U32 × U8 × U32)}, ok (alloc.vec.Vec.new (U32 × U8 × U32)) = ok c →
      ∀ e ∈ c.val, ∃ i1 sb sk, args.val[2]? = some i1 ∧
        certcheck_mach.base_off ar i1 = ok (sb, sk) ∧ ar.nodes.val[sb.val]? = some .SpEntry ∧
        CarriedF ar st sk e := by
    intro c hc e he
    cases Result.ok_injective hc
    simp at he
  (try dsimp only at h) <;> split at h
  · (try dsimp only at h) <;> split at h
    · exact none h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hil, hie⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi1
    obtain ⟨⟨sb, sk⟩, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    (try dsimp only at h) <;> split at h
    · rename_i hb1t
      subst hb1t
      exact fun e he => ⟨i1, sb, sk, by rw [hie]; exact List.getElem?_eq_getElem hil, hsb, isSpEntry_true hb1,
        frameCarryF_loop h (fun e he => by simp at he) e he⟩
    · exact none h
  · exact none h

/-- **What a paired call keeps of the frame**, over the environments `P`: an aligned word of the epoch's stack zone from
the stack pointer `spW` up to the entry's reads the same after the call. -/
def FrameWords (P : WEnv → Prop) (Zn : Zones) (R R' : Reads) (spW : BitVec 64) : Prop :=
  ∀ E, P E → ∀ sk j : I64, spW = E.spEntry + sk.bv → sk.val ≤ j.val → j.val ≤ 0 → j.val % 8 = 0 →
    Zn.stack (E.spEntry + j.bv).toNat 8 → (E.spEntry + j.bv).toNat + 8 ≤ 2 ^ 64 →
    R'.mem.read64 (E.spEntry + j.bv) = R.mem.read64 (E.spEntry + j.bv)

/-- **A carried write holds after the call.** `spArg`: the call's third argument denotes the stack pointer. -/
theorem kept_of_frame {P : WEnv → Prop} {Zn : Zones} {R R' : Reads} {spW : BitVec 64} {A : Arena} {S : MState}
    {op : U32} {args : Slice U32} {carry : alloc.vec.Vec (U32 × U8 × U32)} (frame : FrameWords P Zn R R' spW)
    (hs : certcheck_mach.sp_args op = ok 1#usize)
    (hcar : certcheck_mach.noncollect_frame_carry A S op args = ok carry)
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R A S E ρ φ) (hP : P E)
    (spArg : ∀ i1 sb sk, args.val[2]? = some i1 → certcheck_mach.base_off A i1 = ok (sb, sk) →
      A.nodes.val[sb.val]? = some .SpEntry → spW = E.spEntry + sk.bv) :
    ∀ e ∈ carry.val, R'.mem.read64 (ρ e.1.val) = ρ e.2.2.val := by
  intro e he
  obtain ⟨i1, sb, sk, h3, hsb, hsbn, car, b, k, hb, hbn, hr, hsk, hk8⟩ := frameCarry_sp2 hcar hs e he
  rw [← carried_holds hc car]
  obtain ⟨m, hm, hme, -⟩ := car
  have w8 : e.2.1 = 8#u8 := by
    have := hc.mem8 _ (List.getElem_mem hm)
    rw [← hme]; exact this
  rw [w8] at hr hk8
  have hk0 : k.val ≤ 0 := by simp at hk8; omega
  have val := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) hc.pv
  have ea := BeamcProofs.CertCheck.MemReadSem.base_off_sound val hb
  have eb := BeamcProofs.CertCheck.Region.baseWord_eq hc.pv hbn
  have eaddr : ρ e.1.val = E.spEntry + k.bv := by
    have : ρ e.1.val = ρ b.val + k.bv := ea
    rw [this, ← eb]; rfl
  rw [BeamcProofs.CertCheck.Region.region_of_eq] at hr
  obtain ⟨⟨b', k'⟩, hb', hr⟩ := (bind_eq_ok _ _ _).mp hr
  rw [hb] at hb'
  obtain ⟨rfl, rfl⟩ : b = b' ∧ k = k' := by
    have := Result.ok_injective hb'; simp only [Prod.mk.injEq] at this; exact this
  obtain ⟨n, hn, hr⟩ := (bind_eq_ok _ _ _).mp hr
  have hn' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  rw [hbn] at hn'
  cases Option.some.inj hn'
  rcases BeamcProofs.CertCheck.Region.regionAt_cases hr
    (by unfold certcheck_mach.RG_STACK certcheck_mach.RG_NONE; decide) with ⟨-, -, hs'⟩ | ⟨hc', -⟩ | ⟨hne, -⟩ | ⟨hne, -⟩
  · have hzz := hc.region.stack k 8#u8 (by decide) hs'
    rw [eaddr]
    exact frame E hP sk k (spArg i1 sb sk h3 hsb hsbn) hsk hk0 (frameCarry_aligned hcar e he b k hb) hzz.2 hzz.1
  · cases hc'
  · exact absurd rfl hne
  · exact absurd rfl hne

/-- A coherent valuation is one of a smaller arena. -/
theorem coh_prefix {Zn : Zones} {R : Reads} {ar A : Arena} {st : MState} {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} (hc : Coh Zn R A st E ρ φ) (pre : ar.nodes.val <+: A.nodes.val)
    (no : ar.overflow = false) : Coh Zn R ar st E ρ φ :=
  ⟨PathVal.of_prefix (wArena_prefix pre) hc.pv, FlagsVal.of_prefix (wArena_prefix pre) hc.fv, hc.hm, no,
    pre.length_le.trans hc.small, hc.mem8, hc.region, fun x b off0 hx hbo hbc =>
      hc.memSpCtx x b off0 hx (base_off_prefix' pre hbo)
        (hbc.imp (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre)
          (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre))⟩

/-! ## The state -/

set_option maxHeartbeats 3000000 in
/-- **The state change of a non-collecting barrier keeps `CohAtP`**, at the arena `A` that has the results' nodes, their
words pinned. `L`: the paired results the new state names, live from here on (`live`: each is pinned to a word of its
meaning). `named`: a register or a term of the new state is the old state's, a new word, or in `L`. -/
theorem cohAtP_ncState {P P' : WEnv → Prop} {Zn Zn' : Zones} {hv' : BeamcProofs.Sim.HeapView} (R R' : Reads)
    {A : Arena} {st st2 : MState} (c : CohAtP P Zn R hv cm ma vn pin lits (A, st)) (sia : InArena (A, st2))
    (vle : hv.Le hv') (fl : st2.flags = ssa_sym.sym.NONE) (mf : st2.mem_facts.val = st2.mem.val.length)
    (mem : ∀ e ∈ st2.mem.val, e ∈ st.mem.val) (tags : st2.tags = st.tags) (sizes : st2.sizes = st.sizes)
    (lo : st2.stack_lo = st.stack_lo) (hi : st2.stack_hi = st.stack_hi) (room : st2.room = 0#i64)
    (hcs : st2.ctx_slots = st.ctx_slots)
    (er : st2.epoch_regs.val = st2.regs.val) (memOpen : ma.Opens st2.epoch.val R'.mem hv') (L : Nat → Prop)
    (live : ∀ y, L y → y < A.nodes.val.length ∧ (∃ k, A.nodes.val[y]? = some (.Val k)) ∧
      ∃ t v w, vn y = some (t, v) ∧ pin y = some w ∧ BeamcProofs.Sim.LaneRepr hv' t w v)
    (regs : ∀ r y, RegHolds st2 r y → (RegHolds st r y ∧ R'.reg r = R.reg r) ∨
      (pin y = some (R'.reg r) ∧ ((∃ k, A.nodes.val[y]? = some (.Fresh k)) ∨ L y)))
    (terms : ∀ t ∈ st2.terms.val,
      t ∈ st.terms.val ∨
      (((∃ e ∈ st.regs.val, e.2 = t) ∨ (∃ c ∈ st.mem.val, c.2.2 = t) ∨
        (∃ k, A.nodes.val[t.val]? = some (.Fresh k)) ∨ L t.val) ∧
       ∀ e ∈ st.tags.val, e.1 ≠ t))
    (hold : ∀ E ρ φ, Coh Zn R A st E ρ φ → P E → ∀ e ∈ st2.mem.val, R'.mem.read64 (ρ e.1.val) = ρ e.2.2.val)
    (zs : Zn'.stack = Zn.stack) (zc : Zn'.ctx = Zn.ctx) (zh : ∀ a w, Zn.heap a w → Zn'.heap a w)
    (zcur : ∀ a w, Zn.cursor a w → Zn'.cursor a w)
    (env : ∀ E, P E → E.view.Le hv →
      P' { E with view := hv', epoch := st2.epoch.val, live := fun i => E.live i ∨ L i }) :
    CohAtP P' Zn' R' hv' cm ma vn pin lits (A, st2) := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  have heldM := hold E ρ φ hc hp
  have pv := hc.pv
  have memAt : E.memAt st2.epoch.val = some R'.mem := by rw [ema]; exact memOpen.1
  have hc' : Coh Zn' R' A st2 { E with view := hv', epoch := st2.epoch.val, live := fun i => E.live i ∨ L i } ρ φ := by
    refine ⟨⟨fun i hl hn => ?_, pv.imm, pv.fresh, pv.spEntry, pv.ctx,
      pv.csr, pv.callRet, pv.callExc, pv.literal, pv.xentry, pv.xret, pv.primDesc, pv.add, pv.sub,
      pv.band, pv.bor, pv.bxor, pv.mul, pv.shift, pv.load, pv.setCC, pv.opaqueOp, pv.loadNarrow⟩, hc.fv,
      ⟨fun r x hx => ?_, fun hne => absurd (by rw [fl]; exact none_val) hne, ⟨R'.mem, memAt, ?_⟩,
        ⟨le_of_eq mf, fun M hM j hj _ => ?_⟩, by
          show hv' = E.memAt.view st2.epoch.val
          rw [ema]; exact memOpen.2.symm⟩, hc.noOvf, hc.small, fun x hx => hc.mem8 x (mem x hx), ?_, ?_⟩
    · rcases hl with hl | hl
      · obtain ⟨t, v, h1, h2⟩ := pv.value i hl hn
        exact ⟨t, v, h1, FinishBarrierWalk.laneRepr_mono (heapViewLe_trans vw vle) h2⟩
      · obtain ⟨-, -, t, v, w, h1, h2, h3⟩ := live i hl
        exact ⟨t, v, by show E.valNode i = _; rw [evn]; exact h1, by rw [(pn i w h2).2]; exact h3⟩
    · rcases regs r x hx with ⟨h0, hk⟩ | ⟨hp', -⟩
      · rw [hk]; exact hc.hm.regs r x h0
      · exact (pn x _ hp').2.symm
    · exact (BeamcProofs.CertCheck.MemReadSem.applyWrites_facts (ρ := fun y : U32 => ρ y.val)
        R'.mem st2.mem.val heldM).symm
    · have hM' : E.memAt st2.epoch.val = some M := hM
      rw [memAt] at hM'
      cases hM'
      exact heldM _ (List.getElem_mem hj)
    · refine ⟨fun k w hw hs => ?_, fun k hk => ?_, fun b k w _ hh => ?_, fun b k w hw ht => ?_, ?_⟩
      · unfold Region.StackWord at hs
        rw [lo, hi] at hs
        rw [zs]
        exact hc.region.stack k w hw hs
      · rw [zc]
        exact hc.region.ctx k hk
      · obtain ⟨-, hr, -⟩ := hh
        rw [room] at hr
        exact absurd hr (by decide)
      · have hm : b ∈ st2.terms.val := by
          simpa [BeamcProofs.Ssa.deref_val] using Region.contains_mem ht.1
        rcases terms b hm with h0 | ⟨-, hn⟩
        · have h := hc.region.term b k w hw (termWord_back tags sizes h0 ht)
          exact ⟨h.1, zh _ _ h.2⟩
        · obtain ⟨e, he, h1⟩ := BarZone.termWord_tag ht
          exact absurd h1 (hn e (by rw [← tags]; exact he))
      · intro b k w hw hcur
        have hce : certcheck_mach.cursor_region_of st2 b k w = certcheck_mach.cursor_region_of st b k w := by
          unfold certcheck_mach.cursor_region_of; rw [hcs]
        rw [hce] at hcur; exact ⟨(hc.region.cursor b k w hw hcur).1, zcur _ _ (hc.region.cursor b k w hw hcur).2⟩
    · intro x b off0 hx hbo hbc
      rw [zs, zc]
      exact hc.memSpCtx x b off0 (mem x hx) hbo hbc
  have hl : ∀ i, E.live i → (fun i => E.live i ∨ L i) i := fun _ h => .inl h
  have new : ∀ y : Nat, ((∃ k, A.nodes.val[y]? = some (.Fresh k)) ∨ L y) → RL (fun i => E.live i ∨ L i) A y := by
    rintro y (⟨k, hk⟩ | hy)
    · exact LiveWalk.rl_fresh hk
    · obtain ⟨-, ⟨k, hk⟩, -⟩ := live y hy
      exact LiveWalk.rl_val hk (.inr hy)
  have regC : ∀ r y, RegHolds st2 r y → RL (fun i => E.live i ∨ L i) A y := by
    intro r y hy
    rcases regs r y hy with ⟨⟨e, he, -, rfl⟩, -⟩ | ⟨-, h⟩
    · exact (cv _ (.inl (.inl ⟨e, he, rfl⟩))).monoL hl
    · exact new y h
  have cov : Cov (fun i => E.live i ∨ L i) A st2 := by
    intro x hx
    rcases hx with hx | ⟨hne, -⟩
    · rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, h1⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩
      · exact regC e.1.val _ ⟨e, he, rfl, rfl⟩
      · exact (cv _ (.inl (.inr (.inl ⟨e, mem e he, h1⟩)))).monoL hl
      · exact (cv _ (.inl (.inr (.inr (.inl ⟨e, by rw [← tags]; exact he, rfl⟩))))).monoL hl
      · exact regC e.1.val _ ⟨e, by rw [← er]; exact he, rfl, rfl⟩
      · rcases terms t ht with h | ⟨h, -⟩
        · exact (cv _ (.inl (.inr (.inr (.inr (.inr ⟨t, h, rfl⟩)))))).monoL hl
        · rcases h with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | h
          · exact (cv _ (.inl (.inl ⟨e, he, rfl⟩))).monoL hl
          · exact (cv _ (.inl (.inr (.inl ⟨e, he, Or.inr rfl⟩)))).monoL hl
          · exact new _ h
    · exact absurd fl hne
  exact ⟨sia.1, sia.2.1, sia.2.2, lb, _, ρ, φ, hc', opq, cov, lt, fun p hp => (ll p hp).monoL hl,
    BeamcProofs.Sim.HeapView.Le.refl _, ci.congr rfl rfl rfl rfl, ecm, ema, evn, pn, env E hp vw⟩

end BeamcProofs.CertCheck.BarNcState

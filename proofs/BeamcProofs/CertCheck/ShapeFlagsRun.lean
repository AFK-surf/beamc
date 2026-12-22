import BeamcProofs.CertCheck.ShapeFlags
import BeamcProofs.CertCheck.SubstMemo

/-!
# CUT-STRUCT-UNCHECKED: `flags_defined` accepting gives the table (reason 110, V1b)

`label_flags` returns with `MeetTo` over all the ops, `flags_defined`'s own loop with `ReadTo`; so an
accepted x86-64 function has a table with `FlagLaws` (`ShapeAcc.flagLaws`).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.CertCheck.ShapeOps

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck BeamcProofs.Sim.F0.CertBridge
open MachEv MachRel
open BeamcCore.MachVerify
open Result ControlFlow
open BeamcProofs.CertCheck.StructFacts

/-- Entry `l` of `v` met with `b`. -/
theorem meet_entry {v v' : alloc.vec.Vec U32} {l b : U32}
    (h : (do
        let i3 ← lift (UScalar.cast .Usize l)
        let known ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i3
        let i4 ← lift (UScalar.cast .Usize l)
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) v i4
        let i5 ← lift (known &&& b)
        ok (back i5) : Result (alloc.vec.Vec U32)) = ok v') :
    v'.val.length = v.val.length ∧
      (∀ (i : Nat) (w' : U32), v'.val[i]? = some w' →
        ∃ w, v.val[i]? = some w ∧ ∀ c, HasC w' c → HasC w c) ∧
      ∀ w, v'.val[l.val]? = some w → ∀ c, HasC w c → HasC b c := by
  have hc : (UScalar.cast .Usize l).val = l.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  simp only [lift, bind_ok] at h
  obtain ⟨known, hk, h⟩ := bind_ok_iff.mp h
  obtain ⟨hlt, hkv⟩ := vec_index_ok hk
  obtain ⟨⟨p, back⟩, hb, h⟩ := bind_ok_iff.mp h
  have hbk := (BeamcProofs.CertCheck.SubstMemo.vec_index_mut_ok hb).2
  dsimp only at h hbk
  have hv' : v'.val = v.val.set l.val (known &&& b) := by
    rw [← Result.ok_injective h, hbk _, hc]
  have hlt' : l.val < v.val.length := by rw [← hc]; exact hlt
  have hkv' : v.val[l.val]? = some known := by
    rw [← hc, List.getElem?_eq_getElem hlt, ← hkv]
  refine ⟨by rw [hv', List.length_set], ?_, ?_⟩
  · intro i w' hw
    rw [hv'] at hw
    by_cases e : l.val = i
    · subst e
      rw [List.getElem?_set_self hlt'] at hw
      cases Option.some.inj hw
      exact ⟨known, hkv', fun c h => (hasC_and.mp h).1⟩
    · rw [List.getElem?_set_ne e] at hw
      exact ⟨w', hw, fun _ h => h⟩
  · intro w hw c h
    rw [hv', List.getElem?_set_self hlt'] at hw
    cases Option.some.inj hw
    exact (hasC_and.mp h).2

/-- A guarded meet: `ins` met at `l` with `b`, or unchanged when `l` is out of range. -/
theorem meet_guard {v v' : alloc.vec.Vec U32} {l b : U32}
    (h : (if UScalar.cast .Usize l < alloc.vec.Vec.len v then (do
        let i3 ← lift (UScalar.cast .Usize l)
        let known ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i3
        let i4 ← lift (UScalar.cast .Usize l)
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) v i4
        let i5 ← lift (known &&& b)
        ok (back i5)) else ok v : Result (alloc.vec.Vec U32)) = ok v') :
    v'.val.length = v.val.length ∧
      (∀ (i : Nat) (w' : U32), v'.val[i]? = some w' →
        ∃ w, v.val[i]? = some w ∧ ∀ c, HasC w' c → HasC w c) ∧
      ∀ w, v'.val[l.val]? = some w → ∀ c, HasC w c → HasC b c := by
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨hge, h⟩
  · exact meet_entry h
  · cases Result.ok_injective h
    refine ⟨rfl, fun i w hw => ⟨w, hw, fun _ h => h⟩, fun w hw => ?_⟩
    have hc : (UScalar.cast .Usize l).val = l.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have : ¬ (UScalar.cast .Usize l).val < (alloc.vec.Vec.len v).val := hge
    have hl : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
    have := (List.getElem?_eq_some_iff.mp hw).1
    omega

section

variable {ops : Slice mach.MachOp} {ins : alloc.vec.Vec U32}

/-- **The first pass**: `label_flags`'s loop. -/
theorem label_flags_meets {ins0 res : alloc.vec.Vec U32} {N : Nat}
    (hlab : ∀ (k : Nat) (l : U32), ops.val[k]? = some (.Label l) →
      l ≠ BeamcCore.CertCheck.mach_verify.cert.NONE)
    (hN : ins0.val.length = N) (hN' : N ≤ BeamcCore.CertCheck.mach_verify.cert.NONE.val)
    (h : BeamcCore.CertCheck.mach_verify.cert.label_flags_loop ops false ins0 0#u32 0#usize = ok res) :
    ∃ bf, MeetTo ops.val bf res.val ops.val.length := by
  unfold BeamcCore.CertCheck.mach_verify.cert.label_flags_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s : alloc.vec.Vec U32 × U32 × Usize => s.1.val.length = N ∧ s.2.2.val ≤ ops.val.length ∧
      ∃ bf, MeetTo ops.val bf s.1.val s.2.2.val ∧ bf s.2.2.val = s.2.1)
    (fun r => ∃ bf, MeetTo ops.val bf r.val ops.val.length) ?_ ?_ (ins0, 0#u32, 0#usize) res
    ⟨hN, by simp, fun _ => 0#u32, ⟨rfl, fun _ _ h => absurd h (by simp), fun _ _ h => absurd h (by simp),
      fun _ _ _ h => absurd h (by simp), fun _ _ _ h => absurd h (by simp)⟩, rfl⟩ h
  · rintro ⟨ins, before, k⟩ ⟨ins1, before1, k1⟩ ⟨hlen, hkle, bf, m, hbf⟩ hs
    dsimp only at hlen hkle m hbf ⊢
    replace hs : BeamcCore.CertCheck.mach_verify.cert.label_flags_loop.body ops false ins before k =
      ok (cont (ins1, before1, k1)) := hs
    unfold BeamcCore.CertCheck.mach_verify.cert.label_flags_loop.body at hs
    dsimp only at hs
    rcases ite_eq_iff.mp hs with ⟨_, hs⟩ | ⟨_, hs⟩
    swap
    · cases Result.ok_injective hs
    obtain ⟨mo, hmo, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨hk, hv⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo
    have hop : ops.val[k.val]? = some mo := by rw [List.getElem?_eq_getElem hk, ← hv]
    obtain ⟨l, hl, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨j, hj, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨⟨insA, beforeA⟩, hA, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨kA, hkA, hs⟩ := bind_ok_iff.mp hs
    cases Result.ok_injective hs
    have hk1 := add_one_ok hkA
    rw [hk1]
    rcases ite_eq_iff.mp hA with ⟨hne, hA⟩ | ⟨heq, hA⟩
    · -- a label
      have emo : mo = .Label l := by
        rcases label_of_ok hl with e | ⟨_, e⟩
        · exact e
        · rw [e] at hne; simp at hne
      simp only [lift, bind_ok] at hA
      obtain ⟨v, hv', hA⟩ := bind_ok_iff.mp hA
      cases Result.ok_injective hA
      subst emo
      obtain ⟨g1, g2, g3⟩ := meet_guard (by simpa only [lift, bind_ok] using hv')
      refine ⟨by rw [g1, hlen], by omega, _, (m.lower g2).extend hop (b' := 0#u32) (fun _ _ => rfl)
        (fun hn => absurd rfl (hn l)) ?_ ?_, Function.update_self _ _ _⟩
      · intro l' w e hw c hc
        cases e
        rw [hbf]; exact g3 w hw c hc
      · rintro l' w (e | ⟨_, e⟩) <;> cases e
    · -- any other op
      have hnl : ∀ l', mo ≠ .Label l' := by
        intro l' e
        subst e
        have : l' = l := by
          rcases label_of_ok hl with e | ⟨hn, _⟩
          · cases e; rfl
          · exact absurd rfl (hn l')
        subst this
        exact hlab _ _ hop (UScalar.eq_of_val_eq (by simpa using heq))
      obtain ⟨v, hv', hA⟩ := bind_ok_iff.mp hA
      obtain ⟨b2, hb2, hA⟩ := bind_ok_iff.mp hA
      cases Result.ok_injective hA
      have g : ins1.val.length = ins.val.length ∧
          (∀ (i : Nat) (w' : U32), ins1.val[i]? = some w' →
            ∃ w, ins.val[i]? = some w ∧ ∀ c, HasC w' c → HasC w c) ∧
          (j ≠ BeamcCore.CertCheck.mach_verify.cert.NONE →
            ∀ w, ins1.val[j.val]? = some w → ∀ c, HasC w c → HasC before c) := by
        rcases ite_eq_iff.mp hv' with ⟨_, hv'⟩ | ⟨hjn, hv'⟩
        · simp only [lift, bind_ok] at hv'
          obtain ⟨g1, g2, g3⟩ := meet_guard (by simpa only [lift, bind_ok] using hv')
          exact ⟨g1, g2, fun _ => g3⟩
        · cases Result.ok_injective hv'
          exact ⟨rfl, fun i w hw => ⟨w, hw, fun _ h => h⟩,
            fun hne => absurd (UScalar.eq_of_val_eq (by simpa using hjn)) hne⟩
      obtain ⟨g1, g2, g3⟩ := g
      refine ⟨by rw [g1, hlen], by omega, _, (m.lower g2).extend hop (b' := before1)
        (fun l' e => absurd e (hnl l')) (fun _ => by unfold Follows; rw [hbf]; exact hb2) ?_ ?_,
        Function.update_self _ _ _⟩
      · intro l' w e; exact absurd e (hnl l')
      · intro l' w e hw c hc
        have ej : l' = j := by
          rcases jump_label_cases hj with q | ⟨q1, q2, _⟩
          · rcases e with e | ⟨d, e⟩ <;> rcases q with q | ⟨d', q⟩ <;> rw [e] at q <;> cases q <;> rfl
          · rcases e with e | ⟨d, e⟩
            · exact absurd e (q1 _)
            · exact absurd e (q2 _ _)
        subst ej
        rw [hbf]
        refine g3 (fun en => ?_) w hw c hc
        -- the table has no entry `NONE`
        have := (List.getElem?_eq_some_iff.mp hw).1
        rw [en, g1, hlen] at this
        omega
  · rintro ⟨ins, before, k⟩ r ⟨_, hkle, bf, m, _⟩ hd
    dsimp only at hkle m
    replace hd : BeamcCore.CertCheck.mach_verify.cert.label_flags_loop.body ops false ins before k =
      ok (done r) := hd
    unfold BeamcCore.CertCheck.mach_verify.cert.label_flags_loop.body at hd
    dsimp only at hd
    rcases ite_eq_iff.mp hd with ⟨_, hd⟩ | ⟨hge, hd⟩
    · exfalso
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨⟨_, _⟩, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      cases Result.ok_injective hd
    · cases Result.ok_injective hd
      have : ¬ k.val < (Slice.len ops).val := hge
      rw [slice_len_eq] at this
      have e : k.val = ops.val.length := by omega
      rw [e] at m
      exact ⟨bf, m⟩

/-- One more op of the second pass. -/
theorem ReadTo.extend {ops : List mach.MachOp} {ins : List U32} {hr : Nat → U32} {n : Nat}
    {op : mach.MachOp} {b' : U32} (m : ReadTo ops ins hr n) (ho : ops[n]? = some op)
    (hl : ∀ l : U32, op = .Label l → l ≠ BeamcCore.CertCheck.mach_verify.cert.NONE →
      ∀ c, HasC b' c → ∃ w, ins[l.val]? = some w ∧ HasC w c)
    (hs : (∀ l, op ≠ .Label l) → Follows op (hr n) b')
    (hu : ∀ c, ((∃ d, op = .SetCC c d) ∨ ∃ l, op = .Jcc c l) → HasC (hr n) c) :
    ReadTo ops ins (Function.update hr (n + 1) b') (n + 1) := by
  have old : ∀ k, k ≤ n → Function.update hr (n + 1) b' k = hr k := fun k hk =>
    Function.update_of_ne (by omega) _ _
  have new : Function.update hr (n + 1) b' (n + 1) = b' := Function.update_self _ _ _
  refine ⟨by rw [old 0 (by omega)]; exact m.zero, ?_, ?_, ?_⟩
  · intro k l hk hop hne c hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | rfl
    · rw [old _ (by omega)] at hc; exact m.label k l lt hop hne c hc
    · rw [ho] at hop
      rw [new] at hc; exact hl l (Option.some.inj hop) hne c hc
  · intro k op' hk hop hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | rfl
    · rw [old _ (by omega), old _ (by omega)]; exact m.step k op' lt hop hn
    · rw [ho] at hop
      cases Option.some.inj hop
      rw [old _ (by omega), new]; exact hs hn
  · intro k c hk hop
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | rfl
    · rw [old _ (by omega)]; exact m.use k c lt hop
    · rw [old _ (by omega)]
      refine hu c ?_
      rw [ho] at hop
      rcases hop with ⟨d, h⟩ | ⟨l, h⟩
      · exact .inl ⟨d, Option.some.inj h⟩
      · exact .inr ⟨l, Option.some.inj h⟩

/-- **The second pass**: `flags_defined`'s loop. -/
theorem flags_defined_reads
    (hlab : ∀ (k : Nat) (l : U32), ops.val[k]? = some (.Label l) →
      l ≠ BeamcCore.CertCheck.mach_verify.cert.NONE)
    (h : BeamcCore.CertCheck.mach_verify.cert.flags_defined_loop ops false ins 0#u32 0#usize true =
      ok true) :
    ∃ hr, ReadTo ops.val ins.val hr ops.val.length := by
  unfold BeamcCore.CertCheck.mach_verify.cert.flags_defined_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s : U32 × Usize × Bool => s.2.1.val ≤ ops.val.length ∧ (s.2.2 = true →
      ∃ hr, ReadTo ops.val ins.val hr s.2.1.val ∧ hr s.2.1.val = s.1))
    (fun r => r = true → ∃ hr, ReadTo ops.val ins.val hr ops.val.length) ?_ ?_
    (0#u32, 0#usize, true) true
    ⟨by simp, fun _ => ⟨fun _ => 0#u32, ⟨rfl, fun _ _ h => absurd h (by simp),
      fun _ _ h => absurd h (by simp), fun _ _ h => absurd h (by simp)⟩, rfl⟩⟩ h rfl
  · rintro ⟨here, k, ok1⟩ ⟨here1, k1, ok2⟩ ⟨hkle, hI⟩ hs
    dsimp only at hkle hI ⊢
    replace hs : BeamcCore.CertCheck.mach_verify.cert.flags_defined_loop.body ops false ins here k ok1 =
      ok (cont (here1, k1, ok2)) := hs
    unfold BeamcCore.CertCheck.mach_verify.cert.flags_defined_loop.body at hs
    dsimp only at hs
    rcases ite_eq_iff.mp hs with ⟨_, hs⟩ | ⟨_, hs⟩
    swap
    · cases Result.ok_injective hs
    obtain ⟨mo, hmo, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨hk, hv⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo
    have hop : ops.val[k.val]? = some mo := by rw [List.getElem?_eq_getElem hk, ← hv]
    obtain ⟨l, hl, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨⟨hereA, okA⟩, hA, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨kA, hkA, hs⟩ := bind_ok_iff.mp hs
    cases Result.ok_injective hs
    have hk1 := add_one_ok hkA
    rw [hk1]
    refine ⟨by omega, fun ht => ?_⟩
    rcases ite_eq_iff.mp hA with ⟨hne, hA⟩ | ⟨heq, hA⟩
    · -- a label
      have emo : mo = .Label l := by
        rcases label_of_ok hl with e | ⟨_, e⟩
        · exact e
        · rw [e] at hne; simp at hne
      simp only [lift, bind_ok] at hA
      obtain ⟨v, hv', hA⟩ := bind_ok_iff.mp hA
      cases Result.ok_injective hA
      subst emo
      obtain ⟨hr, m, hh⟩ := hI ht
      refine ⟨_, m.extend hop (b' := here1) ?_ (fun hn => absurd rfl (hn l)) ?_,
        Function.update_self _ _ _⟩
      · intro l' e _ c hc
        cases e
        rcases ite_eq_iff.mp hv' with ⟨_, hv'⟩ | ⟨_, hv'⟩
        · obtain ⟨hlt, hw⟩ := vec_index_ok hv'
          have hcv : (UScalar.cast .Usize l).val = l.val :=
            UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
          refine ⟨here1, ?_, hc⟩
          rw [← hcv, List.getElem?_eq_getElem hlt, ← hw]
        · cases Result.ok_injective hv'
          exact absurd hc (hasC_zero c)
      · rintro c (⟨_, e⟩ | ⟨_, e⟩) <;> cases e
    · -- any other op
      have hnl : ∀ l', mo ≠ .Label l' := by
        intro l' e
        subst e
        have : l' = l := by
          rcases label_of_ok hl with e | ⟨hn, _⟩
          · cases e; rfl
          · exact absurd rfl (hn l')
        subst this
        exact hlab _ _ hop (UScalar.eq_of_val_eq (by simpa using heq))
      obtain ⟨read, hread, hA⟩ := bind_ok_iff.mp hA
      simp only [lift, bind_ok] at hA
      obtain ⟨ok3, hok3, hA⟩ := bind_ok_iff.mp hA
      obtain ⟨b2, hb2, hA⟩ := bind_ok_iff.mp hA
      cases Result.ok_injective hA
      subst ht
      rcases ite_eq_iff.mp hok3 with ⟨_, hok3⟩ | ⟨hrd, hok3⟩
      · simp at hok3
      have hrd' : here &&& read = read := UScalar.eq_of_val_eq (by simpa using hrd)
      obtain ⟨hr, m, hh⟩ := hI (Result.ok_injective hok3)
      refine ⟨_, m.extend hop (b' := here1) (fun l' e => absurd e (hnl l'))
        (fun _ => by unfold Follows; rw [hh]; exact hb2) ?_, Function.update_self _ _ _⟩
      intro c hc
      rw [hh]
      refine hasC_of_read ?_ hrd'
      rcases hc with ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> exact cond_bit_ok hread
  · rintro ⟨here, k, ok1⟩ r ⟨hkle, hI⟩ hd ht
    dsimp only at hkle hI
    replace hd : BeamcCore.CertCheck.mach_verify.cert.flags_defined_loop.body ops false ins here k ok1 =
      ok (done r) := hd
    unfold BeamcCore.CertCheck.mach_verify.cert.flags_defined_loop.body at hd
    dsimp only at hd
    rcases ite_eq_iff.mp hd with ⟨_, hd⟩ | ⟨hge, hd⟩
    · exfalso
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨⟨_, _⟩, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      cases Result.ok_injective hd
    · cases Result.ok_injective hd
      have : ¬ k.val < (Slice.len ops).val := hge
      rw [slice_len_eq] at this
      have e : k.val = ops.val.length := by omega
      obtain ⟨hr, m, _⟩ := hI ht
      rw [e] at m
      exact ⟨hr, m⟩

end

/-- **110**: an accepted x86-64 function has a table of defined conditions. -/
theorem ShapeAcc.flagLaws {target : Target} {nfuncs : Usize} {x : RFx} (a : ShapeAcc target nfuncs x)
    (hlr : x.a.lr = false)
    (hl : LabelsOf x.mf.ops.val (x.label_at.val.map (·.val)))
    (hn : x.label_at.val.length ≤ NONE) (hsmall : x.mf.ops.val.length + 3 ≤ NONE) :
    ∃ fl : Nat → mach.Cond → Prop, FlagLaws x.mf.ops.val fl := by
  have hNv : BeamcCore.CertCheck.mach_verify.cert.NONE.val = NONE := by
    unfold BeamcCore.CertCheck.mach_verify.cert.NONE core.num.U32.MAX NONE; rfl
  have hlab : ∀ (k : Nat) (l : U32), (alloc.vec.Vec.deref x.mf.ops).val[k]? = some (.Label l) →
      l ≠ BeamcCore.CertCheck.mach_verify.cert.NONE := by
    intro k l hk e
    rw [BeamcProofs.Ssa.deref_val] at hk
    have hp := hl.complete l k hk
    unfold labelPos at hp
    have hnone : (x.label_at.val.map (·.val))[l.val]? = none := by
      rw [List.getElem?_eq_none_iff, List.length_map, e, hNv]; exact hn
    rw [hnone] at hp
    have hkl := (List.getElem?_eq_some_iff.mp hk).1
    simp only [Option.getD_none] at hp
    omega
  have h := a.flags
  rw [hlr] at h
  unfold BeamcCore.CertCheck.mach_verify.cert.flags_defined
    BeamcCore.CertCheck.mach_verify.cert.label_flags at h
  dsimp only at h
  obtain ⟨ins, hins, h⟩ := bind_ok_iff.mp h
  obtain ⟨ins0, hi0, hins⟩ := bind_ok_iff.mp hins
  have hlen : ins0.val.length = x.label_at.val.length := by
    obtain ⟨v, hv, hvp⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
      (alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
        (Slice.len (alloc.vec.Vec.deref x.label_at)) BeamcCore.CertCheck.mach_verify.cert.FLAGS_ALL rfl)
    rw [hv] at hi0
    cases Result.ok_injective hi0
    have hvp' : ins0.val = ([] : List U32).resize (Slice.len (alloc.vec.Vec.deref x.label_at)).val
        BeamcCore.CertCheck.mach_verify.cert.FLAGS_ALL := by simpa [alloc.vec.Vec.new] using hvp
    rw [hvp', slice_len_eq, BeamcProofs.Ssa.deref_val]
    simp [List.resize]
  obtain ⟨bf, m⟩ := label_flags_meets hlab hlen (by rw [hNv]; exact hn) hins
  obtain ⟨hr, r⟩ := flags_defined_reads hlab h
  have laws := flagLaws_of m r hlab
  rw [BeamcProofs.Ssa.deref_val] at laws
  exact ⟨_, laws⟩

end BeamcProofs.CertCheck.ShapeOps

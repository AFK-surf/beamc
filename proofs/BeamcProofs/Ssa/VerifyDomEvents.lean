import BeamcProofs.Ssa.VerifyDomRegister

open Aeneas Aeneas.Std

namespace BeamcProofs.Ssa
open BeamcCore.Opt

def slotMaps (events : List Std.U32) (t v : Nat) : Prop :=
  marked events t ∧ timeOf events t = v

/-- Registration is exact in both directions, for the prefix of processed segments. -/
structure DomEvents (pre post events : List Std.U32) (upto : Nat) : Prop where
  registered : ∀ v, v < upto → marked pre v →
    timeOf pre v < timeOf post v ∧ timeOf post v < events.length ∧
    slotMaps events (timeOf pre v) v ∧ slotMaps events (timeOf post v) v
  described : ∀ t, marked events t →
    let v := timeOf events t
    v < upto ∧ marked pre v ∧ (t = timeOf pre v ∨ t = timeOf post v)

theorem dom_events_empty {pre post events : List Std.U32}
    (h : ∀ t, slot events t = ssa.verify.NONE) : DomEvents pre post events 0 :=
  ⟨fun _ hv => (Nat.not_lt_zero _ hv).elim, fun t ht => (ht (h t)).elim⟩

theorem dom_events_add {pre post events next : List Std.U32} {v : Nat} {id : Std.U32}
    (h : DomEvents pre post events v) (hreg : RegistersInterval pre post events next v id)
    (hid : id.val = v) (hnone : id ≠ ssa.verify.NONE) :
    next.length = events.length ∧ DomEvents pre post next (v + 1) := by
  rcases hreg with ⟨hunmarked, rfl⟩ | ⟨hm, ht, hbound, hfirst, hlast, hset⟩
  · refine ⟨rfl, ⟨?_, ?_⟩⟩
    · intro w hw hmw
      by_cases he : w = v
      · subst w
        exact (hunmarked hmw).elim
      · exact h.registered w (by omega) hmw
    · intro t ht
      obtain ⟨hi, hm, hwhen⟩ := h.described t ht
      exact ⟨by omega, hm, hwhen⟩
  · have hlen : next.length = events.length := by simp [hset]
    have hfirst' : slot next (timeOf pre v) = id := by
      rw [hset, slot_set_other (by omega), slot_set_self (by omega)]
    have hlast' : slot next (timeOf post v) = id := by
      rw [hset, slot_set_self (by simpa)]
    have hkeep (t : Nat) (ht1 : timeOf pre v ≠ t) (ht2 : timeOf post v ≠ t) :
        slot next t = slot events t := by
      rw [hset, slot_set_other ht2, slot_set_other ht1]
    have hmaps (t : Nat) (htm : slot next t = id) : slotMaps next t v := by
      simp [slotMaps, marked, timeOf, htm, hnone, hid]
    have hretain (t w : Nat) (hm : slotMaps events t w) : slotMaps next t w := by
      have hneF : timeOf pre v ≠ t := fun heq => hm.1 (heq ▸ hfirst)
      have hneL : timeOf post v ≠ t := fun heq => hm.1 (heq ▸ hlast)
      simpa only [slotMaps, marked, timeOf, hkeep _ hneF hneL] using hm
    refine ⟨hlen, ⟨?_, ?_⟩⟩
    · intro w hw hmw
      by_cases he : w = v
      · subst w
        exact ⟨ht, hlen ▸ hbound, hmaps _ hfirst', hmaps _ hlast'⟩
      · obtain ⟨horder, hlimit, hpre, hpost⟩ := h.registered w (by omega) hmw
        exact ⟨horder, hlen ▸ hlimit, hretain _ _ hpre, hretain _ _ hpost⟩
    · intro t hmarked
      by_cases hpre : t = timeOf pre v
      · subst t
        have hval : timeOf next (timeOf pre v) = v := (congrArg UScalar.val hfirst').trans hid
        dsimp only
        rw [hval]
        exact ⟨Nat.lt_succ_self v, hm, Or.inl rfl⟩
      · by_cases hpost : t = timeOf post v
        · subst t
          have hval : timeOf next (timeOf post v) = v := (congrArg UScalar.val hlast').trans hid
          dsimp only
          rw [hval]
          exact ⟨Nat.lt_succ_self v, hm, Or.inr rfl⟩
        · have he := hkeep t (Ne.symm hpre) (Ne.symm hpost)
          have hm' : marked events t := by simpa only [marked, he] using hmarked
          obtain ⟨hpre, hm', htime⟩ := h.described t hm'
          have hsame : timeOf next t = timeOf events t := congrArg UScalar.val he
          exact ⟨by rw [hsame]; omega, hsame ▸ hm', hsame ▸ htime⟩

end BeamcProofs.Ssa

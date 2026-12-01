/- Interpret the extracted RegCheck interference facts in the reference location layout. -/
import BeamcProofs.Sim.SsaToMach.Layout
import BeamcProofs.Opt.RegCheckInterf
import BeamcProofs.Opt.RegCheckLiveness

namespace BeamcProofs.Sim.SsaToMach

open BeamcProofs.Spec.Mach (Loc)
open BeamcCore.Opt.InterfProofs

/-- An injective decoding of the allocator's finite indices into register and stack slots.
A live/defined value's assigned index is supplied by the checked location table. -/
structure LocationView (a : Layout) (f : Nat) (raw : List Aeneas.Std.U32) where
  decode : Nat → Loc
  injective : ∀ i j, decode i = decode j → i = j
  agrees : ∀ x i, locOf raw x = some i → a.place f x = decode i

theorem regcheck_liveDistinct {a : Layout} {pt : Point} {raw : List Aeneas.Std.U32} {live : Nat → Bool}
    (h : Inj raw live) (view : LocationView a pt.func raw)
    (tracked : ∀ x, a.live pt x → live x = true ∧ ∃ i, locOf raw x = some i) :
    ∀ x y, a.live pt x → a.live pt y → a.place pt.func x = a.place pt.func y → x = y := by
  intro x y hx hy hxy
  obtain ⟨hx', i, hi⟩ := tracked x hx
  obtain ⟨hy', j, hj⟩ := tracked y hy
  have he := view.injective i j ((view.agrees x i hi).symm.trans (hxy.trans (view.agrees y j hj)))
  exact h x y i hx' hy' hi (he ▸ hj)

theorem regcheck_write_protects {a : Layout} {pt : Point} {raw : List Aeneas.Std.U32}
    {nv : Nat} {spill : List Bool} {liveIn : List BeamcCore.Opt.opt.util.BitSet}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {call : Bool} {live : Nat → Bool} {ds : List Nat}
    (h : InstrSafe nv raw spill liveIn ins call live) (view : LocationView a pt.func raw)
    (hd : ∀ d ∈ ds, d ∈ defsOf ins ∧ ∃ i, locOf raw d = some i)
    (tracked : ∀ x, a.live pt x → live x = true ∧ ∃ i, locOf raw x = some i) :
    a.Protects pt ds := by
  intro x hx d hds hloc
  obtain ⟨hd', j, hj⟩ := hd d hds
  obtain ⟨hx', i, hi⟩ := tracked x hx
  have he := view.injective i j ((view.agrees x i hi).symm.trans (hloc.trans (view.agrees d j hj)))
  by_contra hne
  exact (h.1 d j hd' hj).1 x hx' hne (he ▸ hi)

theorem regcheck_params_protects {a : Layout} {pt : Point} {raw : List Aeneas.Std.U32}
    {params : List BeamcCore.Opt.ssa.ValId} {live : Nat → Bool}
    (h : ParamsSafe raw params live) (view : LocationView a pt.func raw)
    (hd : ∀ d ∈ params.map (·.val), ∃ i, locOf raw d = some i)
    (tracked : ∀ x, a.live pt x → live x = true ∧ ∃ i, locOf raw x = some i) :
    a.Protects pt (params.map (·.val)) := by
  intro x hx d hds hloc
  obtain ⟨j, hj⟩ := hd d hds
  obtain ⟨hx', i, hi⟩ := tracked x hx
  obtain ⟨arg, ha, rfl⟩ := List.mem_map.mp hds
  obtain ⟨n, hn, harg⟩ := List.getElem_of_mem ha
  have hd' : locOf raw params[n].val = some j := by rw [harg]; exact hj
  have he := view.injective i j ((view.agrees x i hi).symm.trans (hloc.trans (view.agrees _ j hj)))
  by_contra hne
  have hh := (h n hn j hd').1 x hx' (by simpa only [harg] using hne)
  exact hh (he ▸ hi)

open BeamcCore.Opt.LivenessProofs (PostFix)

/-- Entry sets accepted by the liveness post-fixpoint test cover the projected live-in
values before applying the interference result. -/
theorem regcheck_postfix_distinct {a : Layout} {pt : Point} {raw : List Aeneas.Std.U32}
    {f : BeamcCore.Opt.ssa.SsaFunction} {liveIn : Aeneas.Std.Slice BeamcCore.Opt.opt.util.BitSet}
    {b : Aeneas.Std.Usize}
    (hp : PostFix f liveIn b) (view : LocationView a pt.func raw)
    (checked : ∀ hb : b.val < liveIn.val.length, Inj raw (bmem liveIn.val[b.val]))
    (tracked : ∀ li, BeamcCore.Opt.opt.regcheck.block_live_in f b liveIn = Aeneas.Std.Result.ok li →
      ∀ x, a.live pt x → bmem li x = true ∧ ∃ i, locOf raw x = some i) :
    ∀ x y, a.live pt x → a.live pt y → a.place pt.func x = a.place pt.func y → x = y := by
  obtain ⟨li, he, hb, hsub⟩ := hp
  apply regcheck_liveDistinct (checked hb) view
  intro x hx
  obtain ⟨hl, hloc⟩ := tracked li he x hx
  exact ⟨hsub x hl, hloc⟩


/-- Interpret the checked spill bit at a call-like safe point. The location
view must connect that bit to the same physical slot used by allocation. -/
theorem regcheck_call_live_slot {a : Layout} {pt : Point} {raw : List Aeneas.Std.U32}
    {nv : Nat} {spill : List Bool} {liveIn : List BeamcCore.Opt.opt.util.BitSet}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {live : Nat → Bool} {x : Nat}
    (h : InstrSafe nv raw spill liveIn ins true live)
    (hx : x < nv) (hl : (live x || sideIn liveIn (sideOf ins) x) = true) (hdef : x ∉ defsOf ins)
    (decodeSpill : ∀ hx : x < spill.length, spill[x] = true →
      ∃ offset, a.place pt.func x = .slot offset) :
    ∃ offset, a.place pt.func x = .slot offset := by
  obtain ⟨hs, hbit⟩ := h.2.2 rfl x hx hl hdef
  exact decodeSpill hs hbit

end BeamcProofs.Sim.SsaToMach

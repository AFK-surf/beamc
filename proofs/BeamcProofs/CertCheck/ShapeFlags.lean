import BeamcProofs.CertCheck.ShapeOps

/-!
# CUT-STRUCT-UNCHECKED: the conditions (reason 110, V1b)

`flags_defined` runs twice over the ops. `label_flags` meets, at each label, the conditions defined
before every way in (`before`: the straight code from the label before that, none defined there).
`flags_defined` then follows the conditions along the code (`here`), taking a label's from the first
pass, and asks each `SetCC` / `Jcc` condition to be there.

`flagTable` is the table of the two: at a label the first pass's, at any other op `here`. Its laws
(`FlagLaws`) are what a run needs: nothing at the entry; past an op, only what the op sets or keeps
(`flags_after`); at a label, only what holds at every jump to it; and each condition read.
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

/-! ## Bits -/

/-- The bit of a condition (`cond_bit`). -/
def condIdx : mach.Cond → Nat
  | .Eq => 0 | .Ne => 1 | .Lt => 2 | .Le => 3 | .Gt => 4 | .Ge => 5 | .Ult => 6 | .Ule => 7
  | .Ugt => 8 | .Uge => 9 | .Ovf => 10 | .NoOvf => 11 | .MulOvf => 12 | .Unord => 13 | .Ord => 14

/-- Condition `c` is in the set `w`. -/
def HasC (w : U32) (c : mach.Cond) : Prop := w.val.testBit (condIdx c) = true

theorem cond_bit_ok {c : mach.Cond} {b : U32}
    (h : BeamcCore.CertCheck.mach_verify.cert.cond_bit c = ok b) : b.val = 2 ^ condIdx c := by
  cases c <;> (cases Result.ok_injective h; rfl)

theorem hasC_zero (c : mach.Cond) : ¬ HasC 0#u32 c := by
  unfold HasC; simp

theorem hasC_and {x y : U32} {c : mach.Cond} : HasC (x &&& y) c ↔ HasC x c ∧ HasC y c := by
  unfold HasC
  rw [UScalar.val_and, Nat.testBit_land, Bool.and_eq_true]

/-- A read condition in the set. -/
theorem hasC_of_read {w b : U32} {c : mach.Cond} (hb : b.val = 2 ^ condIdx c) (h : w &&& b = b) :
    HasC w c := by
  have : HasC (w &&& b) c := by
    rw [h]; unfold HasC; rw [hb]; exact Nat.testBit_two_pow_self
  exact (hasC_and.mp this).1

/-! ## The two passes as traces -/

/-- One op's effect on the set followed along the code. -/
def Follows (op : mach.MachOp) (b a : U32) : Prop :=
  BeamcCore.CertCheck.mach_verify.cert.flags_after op b false = ok a

/-- `flags_after` is monotone: an op sets the same conditions, or keeps those before it. -/
theorem follows_mono {op : mach.MachOp} {b a b' a' : U32} (h : Follows op b a) (h' : Follows op b' a')
    (hb : ∀ c, HasC b c → HasC b' c) : ∀ c, HasC a c → HasC a' c := by
  unfold Follows at h h'
  cases op
  case MovRR | MovRI | Load | Store | Lea | LoadIdx | Bswap | LeaSym | PrimDesc | SetCC | Jcc =>
    cases Result.ok_injective h; cases Result.ok_injective h'; exact hb
  all_goals
    have e : a = a' := by
      unfold BeamcCore.CertCheck.mach_verify.cert.flags_after at h h'
      dsimp only at h h'
      rw [h] at h'
      exact Result.ok_injective h'
    subst e
    exact fun _ hc => hc

theorem label_of_ok {op : mach.MachOp} {l : U32}
    (h : BeamcCore.CertCheck.mach_verify.cert.label_of op = ok l) :
    op = .Label l ∨ ((∀ l', op ≠ .Label l') ∧ l = BeamcCore.CertCheck.mach_verify.cert.NONE) := by
  cases op
  case Label l' => cases Result.ok_injective h; exact .inl rfl
  all_goals
    right
    exact ⟨fun _ c => (nomatch c), (Result.ok_injective h).symm⟩

theorem jump_label_cases {op : mach.MachOp} {l : U32}
    (h : BeamcCore.CertCheck.mach_verify.cert.jump_label op = ok l) :
    (op = .Jmp l ∨ ∃ c, op = .Jcc c l) ∨
      ((∀ l', op ≠ .Jmp l') ∧ (∀ c l', op ≠ .Jcc c l') ∧
        l = BeamcCore.CertCheck.mach_verify.cert.NONE) := by
  cases op
  case Jmp l' => cases Result.ok_injective h; exact .inl (.inl rfl)
  case Jcc c l' => cases Result.ok_injective h; exact .inl (.inr ⟨c, rfl⟩)
  all_goals
    right
    exact ⟨fun _ c => (nomatch c), fun _ _ c => (nomatch c), (Result.ok_injective h).symm⟩

/-- The first pass up to op `n`: the sets `bf` before each op, and the labels' `ins`. -/
structure MeetTo (ops : List mach.MachOp) (bf : Nat → U32) (ins : List U32) (n : Nat) : Prop where
  zero : bf 0 = 0#u32
  label : ∀ k l, k < n → ops[k]? = some (.Label l) → bf (k + 1) = 0#u32
  step : ∀ k op, k < n → ops[k]? = some op → (∀ l, op ≠ .Label l) → Follows op (bf k) (bf (k + 1))
  /-- A label's set holds before the label. -/
  atLabel : ∀ k (l : U32) (w : U32), k < n → ops[k]? = some (.Label l) → ins[l.val]? = some w →
    ∀ c, HasC w c → HasC (bf k) c
  /-- And before every jump to it. -/
  atJump : ∀ k (l : U32) (w : U32), k < n → (ops[k]? = some (.Jmp l) ∨ ∃ d, ops[k]? = some (.Jcc d l)) →
    ins[l.val]? = some w → ∀ c, HasC w c → HasC (bf k) c

/-- Lowering entries of `ins` keeps what `MeetTo` says of it. -/
theorem MeetTo.lower {ops : List mach.MachOp} {bf : Nat → U32} {ins ins' : List U32} {n : Nat}
    (m : MeetTo ops bf ins n)
    (hl : ∀ (i : Nat) (w' : U32), ins'[i]? = some w' → ∃ w, ins[i]? = some w ∧ ∀ c, HasC w' c → HasC w c) :
    MeetTo ops bf ins' n where
  zero := m.zero
  label := m.label
  step := m.step
  atLabel := fun k l w' hk ho hw c hc => by
    obtain ⟨w, h1, h2⟩ := hl _ _ hw
    exact m.atLabel k l w hk ho h1 c (h2 c hc)
  atJump := fun k l w' hk ho hw c hc => by
    obtain ⟨w, h1, h2⟩ := hl _ _ hw
    exact m.atJump k l w hk ho h1 c (h2 c hc)

/-- One more op: the next set `b'`, and `ins` already met with the set before the op. -/
theorem MeetTo.extend {ops : List mach.MachOp} {bf : Nat → U32} {ins : List U32} {n : Nat}
    {op : mach.MachOp} {b' : U32} (m : MeetTo ops bf ins n) (ho : ops[n]? = some op)
    (h0 : ∀ l, op = .Label l → b' = 0#u32) (hs : (∀ l, op ≠ .Label l) → Follows op (bf n) b')
    (hl : ∀ (l w : U32), op = .Label l → ins[l.val]? = some w → ∀ c, HasC w c → HasC (bf n) c)
    (hj : ∀ (l w : U32), (op = .Jmp l ∨ ∃ d, op = .Jcc d l) → ins[l.val]? = some w →
      ∀ c, HasC w c → HasC (bf n) c) :
    MeetTo ops (Function.update bf (n + 1) b') ins (n + 1) := by
  have old : ∀ k, k ≤ n → Function.update bf (n + 1) b' k = bf k := fun k hk =>
    Function.update_of_ne (by omega) _ _
  have new : Function.update bf (n + 1) b' (n + 1) = b' := Function.update_self _ _ _
  refine ⟨by rw [old 0 (by omega)]; exact m.zero, ?_, ?_, ?_, ?_⟩
  · intro k l hk hop
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | rfl
    · rw [old _ (by omega)]; exact m.label k l lt hop
    · rw [ho] at hop
      rw [new]; exact h0 l (Option.some.inj hop)
  · intro k op' hk hop hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | rfl
    · rw [old _ (by omega), old _ (by omega)]; exact m.step k op' lt hop hn
    · rw [ho] at hop
      cases Option.some.inj hop
      rw [old _ (by omega), new]; exact hs hn
  · intro k l w hk hop hw
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | rfl
    · rw [old _ (by omega)]; exact m.atLabel k l w lt hop hw
    · rw [ho] at hop
      rw [old _ (by omega)]; exact hl l w (Option.some.inj hop) hw
  · intro k l w hk hop hw
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | rfl
    · rw [old _ (by omega)]; exact m.atJump k l w lt hop hw
    · rw [old _ (by omega)]
      refine hj l w ?_ hw
      rw [ho] at hop
      rcases hop with h | ⟨d, h⟩
      · exact .inl (Option.some.inj h)
      · exact .inr ⟨d, Option.some.inj h⟩

/-- The second pass up to op `n`: the sets `hr` before each op, with the labels' `ins`. -/
structure ReadTo (ops : List mach.MachOp) (ins : List U32) (hr : Nat → U32) (n : Nat) : Prop where
  zero : hr 0 = 0#u32
  label : ∀ k (l : U32), k < n → ops[k]? = some (.Label l) → l ≠ BeamcCore.CertCheck.mach_verify.cert.NONE →
    ∀ c, HasC (hr (k + 1)) c → ∃ w, ins[l.val]? = some w ∧ HasC w c
  step : ∀ k op, k < n → ops[k]? = some op → (∀ l, op ≠ .Label l) → Follows op (hr k) (hr (k + 1))
  use : ∀ k c, k < n → ((∃ d, ops[k]? = some (.SetCC c d)) ∨ ∃ l, ops[k]? = some (.Jcc c l)) → HasC (hr k) c

/-- `before` is below `here`: from a label on the first pass knows nothing. -/
theorem below_here {ops : List mach.MachOp} {bf hr : Nat → U32} {ins : List U32}
    (m : MeetTo ops bf ins ops.length) (r : ReadTo ops ins hr ops.length) :
    ∀ k, k ≤ ops.length → ∀ c, HasC (bf k) c → HasC (hr k) c := by
  intro k
  induction k with
  | zero => intro _ c h; rw [m.zero] at h; exact absurd h (hasC_zero c)
  | succ k ih =>
    intro hk c h
    obtain ⟨op, hop⟩ : ∃ op, ops[k]? = some op := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    by_cases hl : ∃ l, op = .Label l
    · obtain ⟨l, rfl⟩ := hl
      rw [m.label k l (by omega) hop] at h
      exact absurd h (hasC_zero c)
    · have hn : ∀ l, op ≠ .Label l := fun l e => hl ⟨l, e⟩
      exact follows_mono (m.step k op (by omega) hop hn) (r.step k op (by omega) hop hn)
        (ih (by omega)) c h

/-! ## The table -/

/-- The conditions known before op `k`: at a label those of every way in, else those followed. -/
def flagSet (ops : List mach.MachOp) (ins : List U32) (hr : Nat → U32) (k : Nat) : U32 :=
  match ops[k]? with
  | some (.Label l) => (ins[l.val]?).getD 0#u32
  | _ => hr k

/-- What the table of 110 says of a function's ops. -/
structure FlagLaws (ops : List mach.MachOp) (fl : Nat → mach.Cond → Prop) : Prop where
  entry : ∀ c, ¬ fl 0 c
  /-- Past an op that may fall through: the op sets the condition, or it held before and is kept. -/
  next : ∀ k op c, ops[k]? = some op → (∀ l, op ≠ .Jmp l) → fl (k + 1) c →
    (∃ l, op = .Label l ∧ fl k c) ∨
      ∃ b a, Follows op b a ∧ HasC a c ∧ ∀ d, HasC b d → fl k d
  jmp : ∀ k j (l : U32) c, (ops[k]? = some (.Jmp l) ∨ ∃ d, ops[k]? = some (.Jcc d l)) →
    ops[j]? = some (.Label l) → fl j c → fl k c
  use : ∀ k c, ((∃ d, ops[k]? = some (.SetCC c d)) ∨ ∃ l, ops[k]? = some (.Jcc c l)) → fl k c

theorem flagLaws_of {ops : List mach.MachOp} {bf hr : Nat → U32} {ins : List U32}
    (m : MeetTo ops bf ins ops.length) (r : ReadTo ops ins hr ops.length)
    (hlab : ∀ k l, ops[k]? = some (.Label l) → l ≠ BeamcCore.CertCheck.mach_verify.cert.NONE) :
    FlagLaws ops (fun k c => HasC (flagSet ops ins hr k) c) := by
  have below := below_here m r
  -- the set at a label
  have atL : ∀ {k : Nat} {l : U32} {c : mach.Cond}, ops[k]? = some (.Label l) →
      HasC (flagSet ops ins hr k) c → ∃ w, ins[l.val]? = some w ∧ HasC w c := by
    intro k l c hk h
    unfold flagSet at h
    rw [hk] at h
    dsimp only at h
    cases hw : ins[l.val]? with
    | none => rw [hw] at h; exact absurd h (hasC_zero c)
    | some w => rw [hw] at h; exact ⟨w, rfl, h⟩
  have offL : ∀ {k : Nat} {op : mach.MachOp}, ops[k]? = some op → (∀ l, op ≠ .Label l) →
      flagSet ops ins hr k = hr k := by
    intro k op hk hn
    unfold flagSet
    rw [hk]
    cases op <;> first | rfl | exact absurd rfl (hn _)
  -- before a label the first pass's set bounds it
  have labBf : ∀ {k : Nat} {l : U32} {c : mach.Cond}, ops[k]? = some (.Label l) →
      HasC (flagSet ops ins hr k) c → HasC (bf k) c := by
    intro k l c hk h
    obtain ⟨w, h1, h2⟩ := atL hk h
    exact m.atLabel k l w (List.getElem?_eq_some_iff.mp hk).1 hk h1 c h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c h
    cases h0 : ops[0]? with
    | none =>
      unfold flagSet at h
      rw [h0] at h
      dsimp only at h
      rw [r.zero] at h
      exact hasC_zero c h
    | some op =>
      by_cases hl : ∃ l, op = .Label l
      · obtain ⟨l, rfl⟩ := hl
        have := labBf h0 h
        rw [m.zero] at this
        exact hasC_zero c this
      · dsimp only at h
        rw [offL h0 (fun l e => hl ⟨l, e⟩), r.zero] at h
        exact hasC_zero c h
  · intro k op c hk hnj h
    have hkl := (List.getElem?_eq_some_iff.mp hk).1
    dsimp only at h ⊢
    -- the set past `op`: at a label bounded by the first pass's, else the second's
    have cases_next : HasC (bf (k + 1)) c ∨
        ((∀ l, ops[k + 1]? ≠ some (.Label l)) ∧ HasC (hr (k + 1)) c) := by
      cases h1 : ops[k + 1]? with
      | none =>
        right
        refine ⟨fun l e => by cases e, ?_⟩
        unfold flagSet at h
        rw [h1] at h
        exact h
      | some op1 =>
        by_cases hl : ∃ l, op1 = .Label l
        · obtain ⟨l, rfl⟩ := hl
          exact .inl (labBf h1 h)
        · right
          refine ⟨fun l e => hl ⟨l, Option.some.inj e⟩, ?_⟩
          rw [offL h1 (fun l e => hl ⟨l, e⟩)] at h
          exact h
    by_cases hl : ∃ l, op = .Label l
    · obtain ⟨l, rfl⟩ := hl
      left
      refine ⟨l, rfl, ?_⟩
      rcases cases_next with hb | ⟨_, hh⟩
      · rw [m.label k l hkl hk] at hb
        exact absurd hb (hasC_zero c)
      · obtain ⟨w, hw, hc⟩ := r.label k l hkl hk (hlab k l hk) c hh
        unfold flagSet
        rw [hk]
        dsimp only
        rw [hw]
        exact hc
    · right
      have hn : ∀ l, op ≠ .Label l := fun l e => hl ⟨l, e⟩
      rw [offL hk hn]
      rcases cases_next with hb | ⟨_, hh⟩
      · exact ⟨bf k, bf (k + 1), m.step k op hkl hk hn, hb, fun d hd => below k (by omega) d hd⟩
      · exact ⟨hr k, hr (k + 1), r.step k op hkl hk hn, hh, fun d hd => hd⟩
  · intro k j l c hk hj h
    dsimp only at h ⊢
    obtain ⟨w, hw, hc⟩ := atL hj h
    have hkl : k < ops.length := by
      rcases hk with e | ⟨_, e⟩ <;> exact (List.getElem?_eq_some_iff.mp e).1
    have hb := m.atJump k l w hkl hk hw c hc
    have e : flagSet ops ins hr k = hr k := by
      rcases hk with e | ⟨_, e⟩ <;> exact offL e (fun _ q => (nomatch q))
    rw [e]
    exact below k (by omega) c hb
  · intro k c hk
    dsimp only
    have hkl : k < ops.length := by
      rcases hk with ⟨_, e⟩ | ⟨_, e⟩ <;> exact (List.getElem?_eq_some_iff.mp e).1
    have e : flagSet ops ins hr k = hr k := by
      rcases hk with ⟨_, e⟩ | ⟨_, e⟩ <;> exact offL e (fun _ q => (nomatch q))
    rw [e]
    exact r.use k c hkl hk

end BeamcProofs.CertCheck.ShapeOps

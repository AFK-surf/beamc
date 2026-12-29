import BeamcProofs.CertCheck.MemLeaf

/-!
# What `subst` does to the checker state (rule 5, for the step's valuation)

`rebuild` changes the state only at a read leaf: a register it has not seen gets a new `Fresh`
node (`reg_get`), the flags leaf a new `Fresh` flags node when there is none. So every register
entry `subst` adds names a node pushed during the call, and no two registers share it
(`AddsFresh`): the step's valuation can give each such node the register's word before the step,
and a new flags node the machine's flag state, without touching an old node.
-/

namespace BeamcProofs.CertCheck.SubstState

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Rebuild (bind2 fresh_grow)

local macro "stok " h:ident : tactic =>
  `(tactic| (have e := Result.ok_injective $h:ident
             simp only [Prod.mk.injEq] at e
             exact e.2.2.symm))

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
/-- **`rebuild` changes the state only at a read leaf.** -/
theorem rebuild_state {ar ar' : Arena} {st st' : MState} {memo : Slice (U32 × U32)} {x r : U32}
    (h : certcheck_mach.rebuild ar st memo x = ok (r, ar', st')) :
    st' = st ∨ (∃ rg, certcheck_mach.reg_get ar st rg = ok (r, ar', st')) ∨
      (st.flags = ssa_sym.sym.NONE ∧ ssa_sym.sym.Arena.impl.fresh ar = ok (r, ar') ∧
        st' = { st with flags := r }) := by
  unfold certcheck_mach.rebuild at h
  obtain ⟨n, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | some l =>
    cases l with
    | Reg rg => exact .inr (.inl ⟨rg, h⟩)
    | Flags =>
      try dsimp only at h
      split at h
      · rename_i hnone
        obtain ⟨x1, ar1, hf, h⟩ := bind2 h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact .inr (.inr ⟨hnone, hf, rfl⟩)
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        exact .inl e.2.2.symm
    | Mem a w =>
      try dsimp only at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨x1, ar1, -, h⟩ := bind2 h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      exact .inl e.2.2.symm
  | none =>
    left
    -- the state is threaded through unchanged; each arm is a fixed bind chain ending in `ok`
    cases n
    case SetCC c a b =>
      try dsimp only at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        all_goals (try dsimp only at h)
        all_goals first
          | (obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
             obtain ⟨_, _, -, h⟩ := bind2 h
             obtain ⟨_, _, -, h⟩ := bind2 h
             stok h)
          | (obtain ⟨_, _, -, h⟩ := bind2 h
             stok h)
          | (split at h
             · obtain ⟨_, _, -, h⟩ := bind2 h
               stok h
             · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
               obtain ⟨_, _, -, h⟩ := bind2 h
               obtain ⟨_, _, -, h⟩ := bind2 h
               stok h)
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, _, -, h⟩ := bind2 h
        stok h
    case Opaque o a b =>
      -- a segment term comparison is re-keyed (or `NONE`); the state is unchanged either way
      try dsimp only at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · split at h
        · stok h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · stok h
        iterate 9 obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, _, -, h⟩ := bind2 h
        stok h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, _, -, h⟩ := bind2 h
        stok h
    all_goals (try dsimp only at h)
    all_goals first
      | stok h
      | (obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
         obtain ⟨_, _, -, h⟩ := bind2 h
         stok h)
      | (obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
         obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
         obtain ⟨_, _, -, h⟩ := bind2 h
         stok h)

/-- `fresh` without overflow pushes `Fresh` at index `len`. -/
theorem fresh_node {ar ar' : Arena} {id : U32}
    (h : ssa_sym.sym.Arena.impl.fresh ar = ok (id, ar')) (ho : ar'.overflow = false) :
    id.val = ar.nodes.val.length ∧ ar'.nodes.val = ar.nodes.val ++ [.Fresh ar'.fresh] := by
  unfold ssa_sym.sym.Arena.impl.fresh at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [BeamcProofs.CertCheck.ArenaFacts.max_nodes_eq] at hi2
  have hi2' := (Result.ok_injective hi2).symm
  subst hi2'
  try dsimp only at h
  split at h
  · okc h
    simp at ho
  · obtain ⟨id', hid, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have hidv : id'.val = ar.nodes.val.length := by
      have e := Result.ok_injective hid
      rw [← e]
      exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    okc h
    exact ⟨hidv, BeamcProofs.Ssa.push_ok _ _ _ hv⟩

open BeamcProofs.CertCheck.RegFile (Sorted reg_get_spec)

/-- The state's references lie in the arena: register nodes and the flags node are earlier
nodes; the register table is sorted. -/
def Below (a : Arena × MState) : Prop :=
  Sorted a.2.regs.val ∧ (∀ r x, RegHolds a.2 r x → x < a.1.nodes.val.length) ∧
    (a.2.flags = ssa_sym.sym.NONE ∨ a.2.flags.val < a.1.nodes.val.length)

/-- Node `x` of `b` was pushed after `a` and is a `Fresh`. -/
def NewFresh (a b : Arena × MState) (x : Nat) : Prop :=
  a.1.nodes.val.length ≤ x ∧ ∃ k, b.1.nodes.val[x]? = some (.Fresh k)

/-- **What a move adds is fresh**: every register entry of `b` is one of `a` or names a new
`Fresh` node, no two registers name the same new node, and a changed flags node replaces "none"
by a new `Fresh`. -/
def AddsFresh (a b : Arena × MState) : Prop :=
  (∀ r x, RegHolds b.2 r x → RegHolds a.2 r x ∨ NewFresh a b x) ∧
  (∀ r r' x, RegHolds b.2 r x → RegHolds b.2 r' x → a.1.nodes.val.length ≤ x → r = r') ∧
  (b.2.flags ≠ a.2.flags → a.2.flags = ssa_sym.sym.NONE ∧ NewFresh a b b.2.flags.val)

/-- `Step` with the fresh bookkeeping (when the end state has no overflow). -/
def SStep (a b : Arena × MState) : Prop :=
  Step a b ∧ (Below a → b.1.overflow = false → Below b ∧ AddsFresh a b)

theorem newFresh_mono {a b c : Arena × MState} (h : b.1.nodes.val <+: c.1.nodes.val) {x : Nat}
    (n : NewFresh a b x) : NewFresh a c x :=
  ⟨n.1, n.2.elim fun k hk => ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? h hk⟩⟩

theorem newFresh_back {a b c : Arena × MState} (h : a.1.nodes.val <+: b.1.nodes.val) {x : Nat}
    (n : NewFresh b c x) : NewFresh a c x :=
  ⟨le_trans h.length_le n.1, n.2⟩

/-- A move that keeps the state. -/
theorem sstep_same {a b : Arena × MState} (hs : Step a b) (e : b.2 = a.2) : SStep a b := by
  refine ⟨hs, fun ba _ => ⟨?_, ?_⟩⟩
  · obtain ⟨s1, s2, s3⟩ := ba
    refine ⟨by rw [e]; exact s1, fun r x h => ?_, ?_⟩
    · rw [e] at h; exact lt_of_lt_of_le (s2 r x h) hs.1.1.length_le
    · rw [e]; rcases s3 with h | h
      · exact .inl h
      · exact .inr (lt_of_lt_of_le h hs.1.1.length_le)
  · refine ⟨fun r x h => .inl (by rw [e] at h; exact h), fun r r' x h _ hx => ?_,
      fun h => absurd (by rw [e]) h⟩
    rw [e] at h
    have := ba.2.1 r x h
    omega

theorem sstep_refl (a : Arena × MState) : SStep a a := sstep_same (step_refl a) rfl

theorem sstep_trans (a b c : Arena × MState) (h1 : SStep a b) (h2 : SStep b c) : SStep a c := by
  refine ⟨step_trans a b c h1.1 h2.1, fun ba hoc => ?_⟩
  have hob : b.1.overflow = false := by
    cases e : b.1.overflow
    · rfl
    · have := h2.1.1.2 e; rw [hoc] at this; cases this
  obtain ⟨bb, f1⟩ := h1.2 ba hob
  obtain ⟨bc, f2⟩ := h2.2 bb hoc
  refine ⟨bc, ?_, ?_, ?_⟩
  · intro r x h
    rcases f2.1 r x h with hb | n
    · rcases f1.1 r x hb with ha | n
      · exact .inl ha
      · exact .inr (newFresh_mono h2.1.1.1 n)
    · exact .inr (newFresh_back h1.1.1.1 n)
  · intro r r' x h h' hx
    by_cases hbx : b.1.nodes.val.length ≤ x
    · exact f2.2.1 r r' x h h' hbx
    · have inb : ∀ q, RegHolds c.2 q x → RegHolds b.2 q x := fun q hq => by
        rcases f2.1 q x hq with hb | n
        · exact hb
        · exact absurd n.1 hbx
      exact f1.2.1 r r' x (inb r h) (inb r' h') hx
  · intro hne
    by_cases hb : b.2.flags = a.2.flags
    · have hne' : c.2.flags ≠ b.2.flags := by rw [hb]; exact hne
      obtain ⟨hn, n⟩ := f2.2.2 hne'
      exact ⟨by rw [← hb]; exact hn, newFresh_back h1.1.1.1 n⟩
    · obtain ⟨hn, n⟩ := f1.2.2 hb
      have hbne : b.2.flags ≠ ssa_sym.sym.NONE := fun e => hb (by rw [e, hn])
      have hc := h2.1.2.2.1 hbne
      refine ⟨hn, ?_⟩
      rw [hc]
      exact newFresh_mono h2.1.1.1 n

/-- **`rebuild` moves along `SStep`.** -/
theorem rebuild_sstep {ar ar' : Arena} {st st' : MState} {memo : Slice (U32 × U32)} {x r : U32}
    (hs : Step (ar, st) (ar', st'))
    (h : certcheck_mach.rebuild ar st memo x = ok (r, ar', st')) : SStep (ar, st) (ar', st') := by
  rcases rebuild_state h with e | ⟨rg, hg⟩ | ⟨hnone, hf, e⟩
  · exact sstep_same hs e
  · refine ⟨hs, fun ba ho => ?_⟩
    obtain ⟨srt, e⟩ := reg_get_spec ba.1 hg
    rcases e with ⟨-, e, -⟩ | ⟨hf, hno, est, iff⟩
    · exact (sstep_same hs e).2 ba ho
    obtain ⟨hid, hnodes⟩ := fresh_node hf ho
    have hlen : ar'.nodes.val.length = ar.nodes.val.length + 1 := by rw [hnodes]; simp
    have hnf : NewFresh (ar, st) (ar', st') r.val := ⟨by simp [hid], ⟨ar'.fresh, by
      show ar'.nodes.val[r.val]? = _
      rw [hnodes, hid]; simp⟩⟩
    have hfl : st'.flags = st.flags := by rw [est]
    refine ⟨⟨srt, fun r' y hy => ?_, ?_⟩, fun r' y hy => ?_, fun r1 r2 y h1 h2 hy => ?_,
      fun hne => absurd hfl hne⟩
    · rcases (iff r' y).mp hy with ⟨-, rfl⟩ | hy
      · show r.val < ar'.nodes.val.length; omega
      · have := ba.2.1 r' y hy; dsimp only at this; show y < ar'.nodes.val.length; omega
    · show st'.flags = _ ∨ st'.flags.val < ar'.nodes.val.length
      rw [hfl]; rcases ba.2.2 with h | h
      · exact .inl h
      · dsimp only at h; exact .inr (by omega)
    · rcases (iff r' y).mp hy with ⟨-, rfl⟩ | hy
      · exact .inr hnf
      · exact .inl hy
    · have old : ∀ q, ¬ RegHolds st q y := fun q hq => by
        have := ba.2.1 q y hq; dsimp only at this; simp at hy; omega
      rcases (iff r1 y).mp h1 with ⟨e1, -⟩ | h1
      · rcases (iff r2 y).mp h2 with ⟨e2, -⟩ | h2
        · rw [e1, e2]
        · exact absurd h2 (old r2)
      · exact absurd h1 (old r1)
  · refine ⟨hs, fun ba ho => ?_⟩
    obtain ⟨hid, hnodes⟩ := fresh_node hf ho
    subst e
    have hnf : NewFresh (ar, st) (ar', { st with flags := r }) r.val := ⟨by simp [hid],
      ⟨ar'.fresh, by show ar'.nodes.val[r.val]? = _; rw [hnodes, hid]; simp⟩⟩
    refine ⟨⟨ba.1, fun r' y hy => ?_, .inr ?_⟩, fun r' y hy => .inl hy, fun r1 r2 y h1 _ hy => ?_,
      fun _ => ⟨hnone, hnf⟩⟩
    · have := ba.2.1 r' y hy
      dsimp only at this
      show y < ar'.nodes.val.length; rw [hnodes]; simp; omega
    · show r.val < ar'.nodes.val.length; rw [hnodes, hid]; simp
    · have := ba.2.1 r1 y h1; dsimp only at this; simp at hy; omega

open BeamcProofs.CertCheck.SubstMemo (RebuildSound subst_sound) in
/-- **`subst` is sound with the fresh bookkeeping**: `substGood` along `SStep`. -/
theorem substS (R : Reads) {ar : Arena} {st : MState} {n r : U32} {ar' : Arena} {st' : MState}
    (h : certcheck_mach.subst ar st n = ok (r, ar', st')) :
    SStep (ar, st) (ar', st') ∧ (r ≠ ssa_sym.sym.NONE → Good R ar' st' n r) := by
  have reb : RebuildSound (Good R) SStep := fun ar st memo top r ar' st' h => by
    obtain ⟨hs, hg⟩ := BeamcProofs.CertCheck.MemLeaf.rebuildSound R ar st memo top r ar' st' h
    exact ⟨rebuild_sstep hs h, hg⟩
  exact subst_sound sstep_refl sstep_trans
    (fun ar st ar' st' x r hs g => good_mono R ar st ar' st' x r hs.1 g) reb h

/-- A move that only interns. -/
theorem sstep_intern {ar ar' : Arena} {st : MState} {n : BeamcCore.Opt.ssa_sym.sym.Node} {i : U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (i, ar')) : SStep (ar, st) (ar', st) :=
  sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows
    (BeamcProofs.CertCheck.AddSound.intern_grows h)) rfl

/-- The flags-write shapes of `subst_flags`: a compare, an addition, or a multiply rebuilt over the
substituted operands, or the plain `subst`. -/
def FlagsRes (R : Reads) (ar : Arena) (n : U32) (ar' : Arena) (st' : MState) (v : U32) : Prop :=
  (∃ a b x y, ar.nodes.val[n.val]? = some (.Sub a b) ∧
    (ar'.overflow = false → ar'.nodes.val[v.val]? = some (.Sub x y)) ∧
    x ≠ ssa_sym.sym.NONE ∧ y ≠ ssa_sym.sym.NONE ∧ Good R ar' st' a x ∧ Good R ar' st' b y) ∨
  (∃ a b x y, ar.nodes.val[n.val]? = some (.Add a b) ∧
    (ar'.overflow = false → ar'.nodes.val[v.val]? = some (.Add x y)) ∧
    x ≠ ssa_sym.sym.NONE ∧ y ≠ ssa_sym.sym.NONE ∧ Good R ar' st' a x ∧ Good R ar' st' b y) ∨
  (∃ a b x y, ar.nodes.val[n.val]? = some (.Mul a b) ∧
    (ar'.overflow = false → ar'.nodes.val[v.val]? = some (.Mul x y)) ∧
    x ≠ ssa_sym.sym.NONE ∧ y ≠ ssa_sym.sym.NONE ∧ Good R ar' st' a x ∧ Good R ar' st' b y) ∨
  (∃ n1, ar.nodes.val[n.val]? = some n1 ∧ (∀ a b, n1 ≠ .Sub a b) ∧ (∀ a b, n1 ≠ .Add a b) ∧
    (∀ a b, n1 ≠ .Mul a b) ∧ Good R ar' st' n v)

set_option maxHeartbeats 3000000 in
/-- **`subst_flags` is sound.** -/
theorem substFlags (R : Reads) {ar : Arena} {st : MState} {n v : U32} {ar' : Arena} {st' : MState}
    (h : certcheck_mach.subst_flags ar st n = ok (v, ar', st')) :
    SStep (ar, st) (ar', st') ∧ (v ≠ ssa_sym.sym.NONE → FlagsRes R ar n ar' st' v) := by
  unfold certcheck_mach.subst_flags at h
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn1' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn1
  have plain : (∀ a b, n1 ≠ .Sub a b) → (∀ a b, n1 ≠ .Add a b) → (∀ a b, n1 ≠ .Mul a b) →
      certcheck_mach.subst ar st n = ok (v, ar', st') →
      SStep (ar, st) (ar', st') ∧ (v ≠ ssa_sym.sym.NONE → FlagsRes R ar n ar' st' v) :=
    fun ns na nm h => ⟨(substS R h).1, fun hv => .inr (.inr (.inr ⟨n1, hn1', ns, na, nm, (substS R h).2 hv⟩))⟩
  -- the two rebuilt shapes
  have two : ∀ (a b : U32) (mk : U32 → U32 → BeamcCore.Opt.ssa_sym.sym.Node),
      (do
        let (x, ar1, st1) ← certcheck_mach.subst ar st a
        let (y, ar2, st2) ← certcheck_mach.subst ar1 st1 b
        if x = ssa_sym.sym.NONE then ok (ssa_sym.sym.NONE, ar2, st2)
        else if y = ssa_sym.sym.NONE then ok (ssa_sym.sym.NONE, ar2, st2)
        else
          let (i, ar3) ← ssa_sym.sym.Arena.intern ar2 (mk x y)
          ok (i, ar3, st2)) = ok (v, ar', st') →
      SStep (ar, st) (ar', st') ∧ (v ≠ ssa_sym.sym.NONE → ∃ x y,
        (ar'.overflow = false → ar'.nodes.val[v.val]? = some (mk x y)) ∧
        x ≠ ssa_sym.sym.NONE ∧ y ≠ ssa_sym.sym.NONE ∧ Good R ar' st' a x ∧ Good R ar' st' b y) := by
    intro a b mk h
    obtain ⟨⟨x, ar1, st1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨y, ar2, st2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨s1, g1⟩ := substS R h1
    obtain ⟨s2, g2⟩ := substS R h2
    have none : ∀ ar2' st2', ok (ssa_sym.sym.NONE, ar2', st2') = ok (v, ar', st') →
        ar2' = ar2 → st2' = st2 → SStep (ar, st) (ar', st') ∧ (v ≠ ssa_sym.sym.NONE → ∃ x y,
          (ar'.overflow = false → ar'.nodes.val[v.val]? = some (mk x y)) ∧
          x ≠ ssa_sym.sym.NONE ∧ y ≠ ssa_sym.sym.NONE ∧ Good R ar' st' a x ∧ Good R ar' st' b y) :=
      fun ar2' st2' e e1 e2 => by
        have e := Result.ok_injective e
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        subst e1 e2
        exact ⟨sstep_trans _ _ _ s1 s2, fun hv => absurd rfl hv⟩
    try dsimp only at h
    split at h
    · exact none _ _ h rfl rfl
    · replace h : (if y = ssa_sym.sym.NONE then ok (ssa_sym.sym.NONE, ar2, st2)
          else do
            let (i, ar3) ← ssa_sym.sym.Arena.intern ar2 (mk x y)
            ok (i, ar3, st2)) = ok (v, ar', st') := h
      split at h
      · exact none _ _ h rfl rfl
      · rename_i hx hy
        obtain ⟨i, ar3, hi, h⟩ := bind2 h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        have s3 : SStep (ar2, st2) (ar3, st2) := sstep_intern hi
        refine ⟨sstep_trans _ _ _ (sstep_trans _ _ _ s1 s2) s3, fun _ => ⟨x, y, fun ho => ?_, hx, hy,
          ?_, ?_⟩⟩
        · exact (BeamcProofs.CertCheck.ArenaFacts.intern_ok hi).2.2 ho
        · exact good_mono R _ _ _ _ _ _ (step_trans _ _ _ s2.1 s3.1) (g1 hx)
        · exact good_mono R _ _ _ _ _ _ s3.1 (g2 hy)
  cases n1
  case Add a b =>
    obtain ⟨hs, hr⟩ := two a b .Add h
    exact ⟨hs, fun hv => by
      obtain ⟨x, y, hn, hx, hy, ga, gb⟩ := hr hv
      exact .inr (.inl ⟨a, b, x, y, hn1', hn, hx, hy, ga, gb⟩)⟩
  case Mul a b =>
    obtain ⟨hs, hr⟩ := two a b .Mul h
    exact ⟨hs, fun hv => by
      obtain ⟨x, y, hn, hx, hy, ga, gb⟩ := hr hv
      exact .inr (.inr (.inl ⟨a, b, x, y, hn1', hn, hx, hy, ga, gb⟩))⟩
  case Sub a b =>
    obtain ⟨hs, hr⟩ := two a b .Sub h
    exact ⟨hs, fun hv => by
      obtain ⟨x, y, hn, hx, hy, ga, gb⟩ := hr hv
      exact .inl ⟨a, b, x, y, hn1', hn, hx, hy, ga, gb⟩⟩
  all_goals exact plain (by simp) (by simp) (by simp) h

end BeamcProofs.CertCheck.SubstState

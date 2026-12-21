import BeamcProofs.CertCheck.SubstState
import BeamcProofs.Opt.EscapeLoop

/-!
# What `apply_writes` computes (rule 5, the segment step)

`apply_writes` substitutes every write's value and address first (loop 0, all against the reads
before the step), then applies them to the register table, the epoch's write list and the flags
node in order (loop 1). An accepted call (`ok1 = true`) substituted every value and address to a
node (`≠ NONE`) and wrote memory only 8 bytes wide.

Loop 0 (`loop0_spec`): each write's value is `Good` for its segment node (a flags write: the
`subst_flags` shapes, `FlagsRes`), or a new `Fresh` node for a clobber (`val = NONE`) that no
register names; a memory write's address is `Good` for its address node; the state moved along
`SStep`.
-/

namespace BeamcProofs.CertCheck.ApplyWrites

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Rebuild (bind2 fresh_grow)
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.RegFile (Sorted)
open BeamcProofs.Sim (Memory)

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-- The flags location. -/
def isFlagsLoc : SegLoc → Bool
  | .Flags => true
  | _ => false

theorem isFlagsLoc_iff (l : SegLoc) : isFlagsLoc l = true ↔ l = .Flags := by
  cases l <;> simp [isFlagsLoc]

theorem loc_eq_flags (l : SegLoc) :
    opt_verify.seg.Loc.Insts.CoreCmpPartialEqLoc.eq l .Flags = ok (isFlagsLoc l) := by
  cases l <;> simp [opt_verify.seg.Loc.Insts.CoreCmpPartialEqLoc.eq, read_discriminant,
    opt_verify.seg.Loc.read_discriminant, isFlagsLoc]

/-- `FlagsRes` along a move (the node lookups grow with the arena, `Good` is monotone). -/
theorem flagsRes_mono {R : Reads} {ar ar1 ar2 : Arena} {st1 st2 : MState} {n v : U32}
    (pre : ar.nodes.val <+: ar1.nodes.val) (hs : Step (ar1, st1) (ar2, st2))
    (h : FlagsRes R ar n ar1 st1 v) : FlagsRes R ar2 n ar2 st2 v := by
  have pre2 := pre.trans hs.1.1
  have ovf : ar2.overflow = false → ar1.overflow = false := fun ho => by
    cases e : ar1.overflow
    · rfl
    · have := hs.1.2 e; rw [ho] at this; cases this
  have g := fun {n : Nat} {w : BeamcCore.Opt.ssa_sym.sym.Node} (hw : ar.nodes.val[n]? = some w) =>
    BeamcProofs.CertCheck.AddSound.prefix_getElem? pre2 hw
  have g1 := fun {n : Nat} {w : BeamcCore.Opt.ssa_sym.sym.Node} (hw : ar1.nodes.val[n]? = some w) =>
    BeamcProofs.CertCheck.AddSound.prefix_getElem? hs.1.1 hw
  rcases h with ⟨a, b, x, y, hn, hv, hx, hy, ga, gb⟩ | ⟨a, b, x, y, hn, hv, hx, hy, ga, gb⟩ |
      ⟨n1, hn, ns, na, gn⟩
  · exact .inl ⟨a, b, x, y, g hn, fun ho => g1 (hv (ovf ho)), hx, hy,
      good_mono R _ _ _ _ _ _ hs ga, good_mono R _ _ _ _ _ _ hs gb⟩
  · exact .inr (.inl ⟨a, b, x, y, g hn, fun ho => g1 (hv (ovf ho)), hx, hy,
      good_mono R _ _ _ _ _ _ hs ga, good_mono R _ _ _ _ _ _ hs gb⟩)
  · exact .inr (.inr ⟨n1, g hn, ns, na, good_mono R _ _ _ _ _ _ hs gn⟩)

/-- What one accepted write left after loop 0, in the current state `c` (base `a0`). -/
def WOk (R : Reads) (a0 c : Arena × MState) (w : SegWrite) (v addr : U32) : Prop :=
  v ≠ ssa_sym.sym.NONE ∧
  (w.val = ssa_sym.sym.NONE → c.1.overflow = false →
    NewFresh a0 c v.val ∧ (∀ r, ¬ RegHolds c.2 r v.val) ∧ v.val ≠ c.2.flags.val) ∧
  (match w.loc with
   | .Reg _ => w.val ≠ ssa_sym.sym.NONE → Good R c.1 c.2 w.val v
   | .Mem a wd => wd = 8#u8 ∧ addr ≠ ssa_sym.sym.NONE ∧ Good R c.1 c.2 a addr ∧
       (w.val ≠ ssa_sym.sym.NONE → Good R c.1 c.2 w.val v)
   | .Flags => w.val ≠ ssa_sym.sym.NONE → FlagsRes R c.1 w.val c.1 c.2 v) ∧
  -- STATE-IN-ARENA (fail closed in `write_val` / `write_addr`): the value and a memory address are
  -- arena nodes
  (v.val < c.1.nodes.val.length ∧ ∀ an wd, w.loc = .Mem an wd → addr.val < c.1.nodes.val.length)

theorem ovf_back {a b : Arena × MState} (hs : Step a b) (ho : b.1.overflow = false) :
    a.1.overflow = false := by
  cases e : a.1.overflow
  · rfl
  · have := hs.1.2 e; rw [ho] at this; cases this

/-- `Below` at a later state from the base (no overflow there). -/
theorem below_of {a0 c : Arena × MState} (ba : Below a0) (hs : SStep a0 c)
    (ho : c.1.overflow = false) : Below c := (hs.2 ba ho).1

theorem newFresh_lt {a b : Arena × MState} {x : Nat} (n : NewFresh a b x) :
    x < b.1.nodes.val.length := by
  obtain ⟨-, k, hk⟩ := n
  exact (List.getElem?_eq_some_iff.mp hk).1

/-- **`WOk` along a move.** -/
theorem wOk_mono {R : Reads} {a0 c c' : Arena × MState} {w : SegWrite} {v addr : U32}
    (ba : Below a0) (h0 : SStep a0 c) (hs : SStep c c') (h : WOk R a0 c w v addr) :
    WOk R a0 c' w v addr := by
  obtain ⟨hv, hcl, hloc, hin⟩ := h
  have hle := hs.1.1.1.length_le
  refine ⟨hv, fun hn ho' => ?_, ?_, lt_of_lt_of_le hin.1 hle,
    fun an wd hl => lt_of_lt_of_le (hin.2 an wd hl) hle⟩
  · have ho := ovf_back hs.1 ho'
    obtain ⟨nf, nr, nfl⟩ := hcl hn ho
    have bc := below_of ba h0 ho
    obtain ⟨-, af⟩ := hs.2 bc ho'
    refine ⟨newFresh_mono hs.1.1.1 nf, fun r hr => ?_, ?_⟩
    · rcases af.1 r v.val hr with h1 | h1
      · exact nr r h1
      · have := newFresh_lt nf; have := h1.1; omega
    · by_cases hf : c'.2.flags = c.2.flags
      · rw [hf]; exact nfl
      · obtain ⟨-, n2⟩ := af.2.2 hf
        have := newFresh_lt nf; have := n2.1; omega
  · cases hw : w.loc with
    | Reg r =>
      rw [hw] at hloc
      exact fun hn => good_mono R _ _ _ _ _ _ hs.1 (hloc hn)
    | Mem a wd =>
      rw [hw] at hloc
      obtain ⟨h8, ha, ga, gv⟩ := hloc
      exact ⟨h8, ha, good_mono R _ _ _ _ _ _ hs.1 ga,
        fun hn => good_mono R _ _ _ _ _ _ hs.1 (gv hn)⟩
    | Flags =>
      rw [hw] at hloc
      exact fun hn => flagsRes_mono (List.prefix_refl _) hs.1 (hloc hn)

/-- A move by `fresh` alone (state unchanged). -/
theorem sstep_fresh {ar ar' : Arena} {st : MState} {id : U32}
    (h : ssa_sym.sym.Arena.impl.fresh ar = ok (id, ar')) : SStep (ar, st) (ar', st) := by
  obtain ⟨pre, ovf, -⟩ := fresh_grow h
  exact sstep_same ⟨⟨pre, ovf⟩, fun _ _ h => h, fun _ => rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl

/-- **`in_arena_or_none`** (STATE-IN-ARENA, fail closed): the node if it is an arena node, else
`NONE`. -/
theorem inArenaOrNone {ar : Arena} {x i : U32}
    (h : certcheck_mach.in_arena_or_none ar x = ok i) :
    (x.val < ar.nodes.val.length ∧ i = x) ∨ (¬ x.val < ar.nodes.val.length ∧ i = ssa_sym.sym.NONE) := by
  unfold certcheck_mach.in_arena_or_none ssa_sym.sym.Arena.has at h
  have hcv : (UScalar.cast .Usize x).val = x.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  simp only [lift, bind_ok] at h
  split at h
  · rename_i hb
    left
    refine ⟨?_, (Result.ok_injective h).symm⟩
    have : (UScalar.cast .Usize x).val < (alloc.vec.Vec.len ar.nodes).val := by simpa using hb
    simpa [hcv, alloc.vec.Vec.len] using this
  · rename_i hb
    right
    refine ⟨?_, (Result.ok_injective h).symm⟩
    have : ¬ (UScalar.cast .Usize x).val < (alloc.vec.Vec.len ar.nodes).val := by simpa using hb
    simpa [hcv, alloc.vec.Vec.len] using this

/-- `write_val` is `write_val_node` checked to name an arena node (else `NONE`). -/
theorem writeVal_node {ar ar' : Arena} {st st' : MState} {w : SegWrite} {v : U32}
    (h : certcheck_mach.write_val ar st w = ok (v, ar', st')) :
    ∃ v0, certcheck_mach.write_val_node ar st w = ok (v0, ar', st') ∧
      ((v0.val < ar'.nodes.val.length ∧ v = v0) ∨
        (¬ v0.val < ar'.nodes.val.length ∧ v = ssa_sym.sym.NONE)) := by
  unfold certcheck_mach.write_val at h
  obtain ⟨⟨v0, ar1, st1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨v0, h0, inArenaOrNone hi⟩

/-- **STATE-IN-ARENA of a written value**: an accepted `write_val` result is an arena node. -/
theorem writeVal_lt {ar ar' : Arena} {st st' : MState} {w : SegWrite} {v : U32}
    (h : certcheck_mach.write_val ar st w = ok (v, ar', st')) (hv : v ≠ ssa_sym.sym.NONE) :
    v.val < ar'.nodes.val.length := by
  obtain ⟨v0, -, ⟨hl, rfl⟩ | ⟨-, rfl⟩⟩ := writeVal_node h
  · exact hl
  · exact absurd rfl hv

/-- **`write_val_node`**: a clobber is a new `Fresh` node (state unchanged); otherwise
`subst_flags` for a flags write, `subst` for the others. -/
theorem writeValNode (R : Reads) {ar ar' : Arena} {st st' : MState} {w : SegWrite} {v : U32}
    (h : certcheck_mach.write_val_node ar st w = ok (v, ar', st')) :
    SStep (ar, st) (ar', st') ∧
    (w.val = ssa_sym.sym.NONE → st' = st ∧ (ar'.overflow = false →
      v.val = ar.nodes.val.length ∧ ∃ k, ar'.nodes.val[v.val]? = some (.Fresh k))) ∧
    (w.val ≠ ssa_sym.sym.NONE → v ≠ ssa_sym.sym.NONE →
      (w.loc = .Flags → FlagsRes R ar w.val ar' st' v) ∧
      (w.loc ≠ .Flags → Good R ar' st' w.val v)) := by
  unfold certcheck_mach.write_val_node at h
  split at h
  · rename_i hn
    obtain ⟨i, ar1, hf, h⟩ := bind2 h
    okc h
    refine ⟨sstep_fresh hf, fun _ => ⟨rfl, fun ho => ?_⟩, fun hn' => absurd hn hn'⟩
    obtain ⟨hid, hnodes⟩ := fresh_node hf ho
    exact ⟨hid, ar'.fresh, by rw [hnodes, hid]; simp⟩
  · rename_i hn
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [loc_eq_flags] at hb
    have hb' := (Result.ok_injective hb).symm
    subst hb'
    split at h
    · rename_i hfl
      have hfl' : w.loc = .Flags := (isFlagsLoc_iff _).mp hfl
      obtain ⟨hs, hr⟩ := substFlags R h
      exact ⟨hs, fun hn' => absurd hn' hn, fun _ hv => ⟨fun _ => hr hv, fun c => absurd hfl' c⟩⟩
    · rename_i hfl
      have hfl' : w.loc ≠ .Flags := fun e => hfl ((isFlagsLoc_iff _).mpr e)
      obtain ⟨hs, hr⟩ := substS R h
      exact ⟨hs, fun hn' => absurd hn' hn, fun _ hv => ⟨fun c => absurd c hfl', fun _ => hr hv⟩⟩

/-- **`write_val`**: as `write_val_node`, its result checked to be an arena node (STATE-IN-ARENA). -/
theorem writeVal (R : Reads) {ar ar' : Arena} {st st' : MState} {w : SegWrite} {v : U32}
    (h : certcheck_mach.write_val ar st w = ok (v, ar', st')) :
    SStep (ar, st) (ar', st') ∧
    (w.val = ssa_sym.sym.NONE → st' = st ∧ (ar'.overflow = false →
      v.val = ar.nodes.val.length ∧ ∃ k, ar'.nodes.val[v.val]? = some (.Fresh k))) ∧
    (w.val ≠ ssa_sym.sym.NONE → v ≠ ssa_sym.sym.NONE →
      (w.loc = .Flags → FlagsRes R ar w.val ar' st' v) ∧
      (w.loc ≠ .Flags → Good R ar' st' w.val v)) := by
  obtain ⟨v0, h0, hv⟩ := writeVal_node h
  have old := writeValNode R h0
  rcases hv with ⟨-, rfl⟩ | ⟨hnl, rfl⟩
  · exact old
  · refine ⟨old.1, fun hn => ⟨(old.2.1 hn).1, fun ho => ?_⟩, fun _ hv => absurd rfl hv⟩
    obtain ⟨-, k, hk⟩ := (old.2.1 hn).2 ho
    exact absurd (List.getElem?_eq_some_iff.mp hk).1 hnl

/-- **`write_addr`**: a memory write's address through `subst`; other writes keep the state. -/
theorem writeAddr (R : Reads) {ar ar' : Arena} {st st' : MState} {w : SegWrite} {a : U32}
    (h : certcheck_mach.write_addr ar st w = ok (a, ar', st')) :
    SStep (ar, st) (ar', st') ∧
    (∀ an wd, w.loc = .Mem an wd → a ≠ ssa_sym.sym.NONE → Good R ar' st' an a) := by
  unfold certcheck_mach.write_addr at h
  split at h
  · okc h; exact ⟨sstep_refl _, fun _ _ hl => by simp_all⟩
  · rename_i an0 wd0 hw
    obtain ⟨⟨a0, ar1, st1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨hs, hg⟩ := substS R h0
    refine ⟨hs, fun an wd hl ha => ?_⟩
    rw [hw] at hl
    cases hl
    rcases inArenaOrNone hi with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hg ha
    · exact absurd rfl ha
  · okc h; exact ⟨sstep_refl _, fun _ _ hl => by simp_all⟩

/-- A memory write's address: `subst`'s result, checked to be an arena node (else `NONE`). -/
theorem writeAddr_mem {ar ar' : Arena} {st st' : MState} {w : SegWrite} {a : U32}
    (h : certcheck_mach.write_addr ar st w = ok (a, ar', st')) {an : U32} {wd : U8}
    (hl : w.loc = .Mem an wd) :
    ∃ a0, certcheck_mach.subst ar st an = ok (a0, ar', st') ∧
      ((a0.val < ar'.nodes.val.length ∧ a = a0) ∨
        (¬ a0.val < ar'.nodes.val.length ∧ a = ssa_sym.sym.NONE)) := by
  unfold certcheck_mach.write_addr at h
  rw [hl] at h
  obtain ⟨⟨a0, ar1, st1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨a0, h0, inArenaOrNone hi⟩

/-- **STATE-IN-ARENA of a written address**: an accepted memory write's address is an arena node. -/
theorem writeAddr_lt {ar ar' : Arena} {st st' : MState} {w : SegWrite} {a : U32}
    (h : certcheck_mach.write_addr ar st w = ok (a, ar', st')) {an : U32} {wd : U8}
    (hl : w.loc = .Mem an wd) (ha : a ≠ ssa_sym.sym.NONE) : a.val < ar'.nodes.val.length := by
  obtain ⟨a0, -, ⟨hlt, rfl⟩ | ⟨-, rfl⟩⟩ := writeAddr_mem h hl
  · exact hlt
  · exact absurd rfl ha

open BeamcProofs.Ssa (sidx_ok push_ok)

/-- Loop 0's state after `i` writes, all accepted. -/
def Inv0 (R : Reads) (a0 : Arena × MState) (ws : Slice SegWrite)
    (x : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool × Usize) : Prop :=
  SStep a0 (x.1, x.2.1) ∧
  (x.2.2.2.2.1 = true → x.2.2.1.val.length = x.2.2.2.2.2.val ∧
    x.2.2.2.1.val.length = x.2.2.2.2.2.val ∧ x.2.2.2.2.2.val ≤ ws.val.length ∧
    (∀ k (hk : k < x.2.2.2.2.2.val) (hv : k < x.2.2.1.val.length) (ha : k < x.2.2.2.1.val.length)
      (hw : k < ws.val.length),
      WOk R a0 (x.1, x.2.1) ws.val[k] x.2.2.1.val[k] x.2.2.2.1.val[k]) ∧
    (x.1.overflow = false → ∀ k1 k2 (h1 : k1 < x.2.2.1.val.length) (h2 : k2 < x.2.2.1.val.length)
      (w1 : k1 < ws.val.length) (w2 : k2 < ws.val.length),
      ws.val[k1].val = ssa_sym.sym.NONE → ws.val[k2].val = ssa_sym.sym.NONE →
      x.2.2.1.val[k1] = x.2.2.1.val[k2] → k1 = k2))

/-- Loop 0's result, all writes accepted. -/
def Post0 (R : Reads) (a0 : Arena × MState) (ws : Slice SegWrite)
    (y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool) : Prop :=
  SStep a0 (y.1, y.2.1) ∧
  (y.2.2.2.2 = true → y.2.2.1.val.length = ws.val.length ∧ y.2.2.2.1.val.length = ws.val.length ∧
    (∀ k (hv : k < y.2.2.1.val.length) (ha : k < y.2.2.2.1.val.length) (hw : k < ws.val.length),
      WOk R a0 (y.1, y.2.1) ws.val[k] y.2.2.1.val[k] y.2.2.2.1.val[k]) ∧
    (y.1.overflow = false → ∀ k1 k2 (h1 : k1 < y.2.2.1.val.length) (h2 : k2 < y.2.2.1.val.length)
      (w1 : k1 < ws.val.length) (w2 : k2 < ws.val.length),
      ws.val[k1].val = ssa_sym.sym.NONE → ws.val[k2].val = ssa_sym.sym.NONE →
      y.2.2.1.val[k1] = y.2.2.1.val[k2] → k1 = k2))

set_option maxHeartbeats 3000000 in
/-- **Loop 0** of `apply_writes`. -/
theorem loop0_spec (R : Reads) {ar : Arena} {st : MState} (ba : Below (ar, st))
    {ws : Slice SegWrite} {y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool}
    (h : certcheck_mach.apply_writes_loop0 ar st ws (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.new U32) true 0#usize = ok y) : Post0 R (ar, st) ws y := by
  unfold certcheck_mach.apply_writes_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (Inv0 R (ar, st) ws) (Post0 R (ar, st) ws)
    ?cont ?done _ _ ?init h
  case init =>
    refine ⟨sstep_refl _, fun _ => ⟨rfl, rfl, Nat.zero_le _, fun k hk => absurd hk (by simp),
      fun _ k1 _ h1 => absurd h1 (by simp)⟩⟩
  case done =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ y ⟨hs, hinv⟩ hb
    dsimp only at hs hinv
    unfold certcheck_mach.apply_writes_loop0.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · rename_i hlt hok
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        okc hb
      · okc hb
        rename_i hok
        exact ⟨hs, fun e => absurd e (by simpa using hok)⟩
    · okc hb
      rename_i hge
      refine ⟨hs, fun hok => ?_⟩
      obtain ⟨hlv, hla, hle, hall, hinj⟩ := hinv hok
      have hi : i.val = ws.val.length := by
        have : ¬ i.val < ws.val.length := by simpa [Slice.len] using hge
        omega
      exact ⟨by rw [hlv, hi], by rw [hla, hi], fun k hv ha hw => hall k (by omega) hv ha hw, hinj⟩
  case cont =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ x' ⟨hs, hinv⟩ hb
    dsimp only at hs hinv
    unfold certcheck_mach.apply_writes_loop0.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · rename_i hlt hok
        have hi : i.val < ws.val.length := by simpa [Slice.len] using hlt
        obtain ⟨hlv, hla, hle, hall, hinj⟩ := hinv hok
        obtain ⟨w, hw, hb1⟩ := (bind_eq_ok _ _ _).mp hb
        clear hb
        obtain ⟨hiw, hwe⟩ := sidx_ok _ _ _ hw
        rw [hwe] at hb1
        obtain ⟨⟨v, ar1, st1⟩, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb1
        try dsimp only at hb
        obtain ⟨⟨a, ar2, st2⟩, ha, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨s1, cl, nc⟩ := writeVal R hv
        obtain ⟨s2, ga⟩ := writeAddr R ha
        have s12 := sstep_trans _ _ _ s1 s2
        have s0 := sstep_trans _ _ _ hs s12
        -- the accept flag after this write
        obtain ⟨⟨ar3, st3, ok2⟩, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨vals1, hvals, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨addrs1, haddrs, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        okc hb
        have hi2v : i2.val = i.val + 1 := by
          have e := UScalar.add_equiv i 1#usize; rw [hi2] at e; simpa using e.2.1
        have hv' := push_ok _ _ _ hvals
        have ha' := push_ok _ _ _ haddrs
        -- the state is (ar2, st2) whatever the flag
        have hst : ar3 = ar2 ∧ st3 = st2 ∧
            (ok2 = true → v ≠ ssa_sym.sym.NONE ∧ a ≠ ssa_sym.sym.NONE ∧
              certcheck_mach.narrow_mem ws.val[i.val] = ok false) := by
          split at hok2
          · okc hok2; exact ⟨rfl, rfl, fun e => by cases e⟩
          · split at hok2
            · okc hok2; exact ⟨rfl, rfl, fun e => by cases e⟩
            · rename_i hvn han
              obtain ⟨b, hbm, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              obtain ⟨⟨m, b1⟩, hb1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              okc hok2
              split at hb1
              · okc hb1; exact ⟨rfl, rfl, fun e => by cases e⟩
              · rename_i hbf
                -- C2 (#1754): `writes_outside_frame` may refuse; the state stays `st2`
                obtain ⟨b2, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                split at hb1
                · -- `writes_static` refuses
                  okc hb1; exact ⟨rfl, rfl, fun e => by cases e⟩
                · -- BITMAP-PROVENANCE: `stores_bitmap_base` may refuse; the state stays `st2`
                  obtain ⟨b3, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  obtain ⟨b4, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  okc hb1
                  refine ⟨rfl, rfl, fun _ => ⟨hvn, han, ?_⟩⟩
                  have hb0 : b = false := by simpa using hbf
                  rw [hbm, hb0]
        obtain ⟨e3, e4, hok⟩ := hst
        subst ar3 st3
        unfold Inv0
        dsimp only
        refine ⟨s0, fun hok2 => ?_⟩
        obtain ⟨hvn, han, hnar⟩ := hok hok2
        have vk : ∀ k (hk : k < i.val) (h' : k < vals1.val.length), vals1.val[k] = vals.val[k]'(by omega) :=
          fun k hk h' => by simp only [hv']; exact List.getElem_append_left (by omega)
        have vi : ∀ (h' : i.val < vals1.val.length), vals1.val[i.val] = v :=
          fun h' => by simp only [hv']; rw [List.getElem_append_right (by omega)]; simp [hlv]
        refine ⟨by simp [hv', hlv, hi2v], by simp [ha', hla, hi2v], by omega,
          fun k hk hvk hak hwk => ?_, fun ho2 k1 k2 h1 h2 w1 w2 n1 n2 he => ?_⟩
        rotate_left
        · -- clobber nodes are distinct: the new one is the arena's length before the write
          have hv1 : vals1.val.length = i.val + 1 := by simp [hv', hlv]
          have ho1 := ovf_back s2.1 ho2
          have hoC := ovf_back s1.1 ho1
          have newc : ws.val[i.val].val = ssa_sym.sym.NONE → v.val = arC.nodes.val.length :=
            fun hn => ((cl hn).2 ho1).1
          have oldc : ∀ k (hk : k < i.val) (hw : k < ws.val.length), ws.val[k].val = ssa_sym.sym.NONE →
              (vals.val[k]'(by omega)).val < arC.nodes.val.length := fun k hk hw hn =>
            newFresh_lt ((hall k hk (by omega) (by omega) hw).2.1 hn hoC).1
          by_cases e1 : k1 < i.val <;> by_cases e2 : k2 < i.val
          · rw [vk k1 e1 h1, vk k2 e2 h2] at he
            exact hinj hoC k1 k2 (by omega) (by omega) w1 w2 n1 n2 he
          · have : k2 = i.val := by omega
            subst this
            rw [vk k1 e1 h1, vi h2] at he
            have := oldc k1 e1 w1 n1; rw [he, newc n2] at this; omega
          · have : k1 = i.val := by omega
            subst this
            rw [vk k2 e2 h2, vi h1] at he
            have := oldc k2 e2 w2 n2; rw [← he, newc n1] at this; omega
          · omega
        by_cases hki : k < i.val
        · have e1 : vals1.val[k] = vals.val[k] := by
            simp only [hv']; exact List.getElem_append_left (by omega)
          have e2 : addrs1.val[k] = addrs.val[k] := by
            simp only [ha']; exact List.getElem_append_left (by omega)
          rw [e1, e2]
          exact wOk_mono ba hs s12 (hall k hki (by omega) (by omega) hwk)
        · have hk' : k = i.val := by omega
          subst hk'
          have e1 : vals1.val[i.val] = v := by
            simp only [hv']; rw [List.getElem_append_right (by omega)]; simp [hlv]
          have e2 : addrs1.val[i.val] = a := by
            simp only [ha']; rw [List.getElem_append_right (by omega)]; simp [hla]
          rw [e1, e2]
          refine ⟨hvn, fun hn ho2 => ?_, ?_, lt_of_lt_of_le (writeVal_lt hv hvn) s2.1.1.1.length_le,
            fun an wd hl => writeAddr_lt ha hl han⟩
          · obtain ⟨est, hfr⟩ := cl hn
            have ho1 := ovf_back s2.1 ho2
            obtain ⟨hvl, k, hk⟩ := hfr ho1
            have nf1 : NewFresh (arC, stC) (ar1, st1) v.val := ⟨by simp [hvl], k, hk⟩
            have nf : NewFresh (ar, st) (ar2, st2) v.val :=
              newFresh_mono s2.1.1.1 (newFresh_back hs.1.1.1 nf1)
            have b1 := below_of ba (sstep_trans _ _ _ hs s1) ho1
            obtain ⟨-, af⟩ := s2.2 b1 ho2
            have bc := below_of ba hs (ovf_back s1.1 ho1)
            refine ⟨nf, fun r hr => ?_, ?_⟩
            · rcases af.1 r v.val hr with h1 | h1
              · subst est
                have := bc.2.1 r v.val h1
                simp at this; omega
              · have := h1.1; have := newFresh_lt nf1; omega
            · by_cases hf : st2.flags = st1.flags
              · rw [hf]; subst est
                rcases bc.2.2 with h0 | h0
                · rw [h0]; intro e; exact hvn (UScalar.eq_of_val_eq e)
                · dsimp only at h0; omega
              · obtain ⟨-, n2⟩ := af.2.2 hf
                have := n2.1; have := newFresh_lt nf1; omega
          · cases hloc : ws.val[i.val].loc with
            | Reg r =>
              intro hn
              have hnf : ws.val[i.val].loc ≠ .Flags := by rw [hloc]; simp
              exact good_mono R _ _ _ _ _ _ s2.1 ((nc hn hvn).2 hnf)
            | Mem an wd =>
              have h8 : wd = 8#u8 := by
                unfold certcheck_mach.narrow_mem at hnar
                rw [hloc] at hnar
                have := Result.ok_injective hnar
                simpa using this
              refine ⟨h8, han, ga an wd hloc han, fun hn => ?_⟩
              have hnf : ws.val[i.val].loc ≠ .Flags := by rw [hloc]; simp
              exact good_mono R _ _ _ _ _ _ s2.1 ((nc hn hvn).2 hnf)
            | Flags =>
              intro hn
              exact flagsRes_mono s1.1.1.1 s2.1 ((nc hn hvn).1 hloc)
      · okc hb
    · okc hb

open BeamcProofs.Ssa (vidx_ok)
open BeamcProofs.CertCheck.RegFile (reg_set_spec)

/-- The epoch writes loop 1 appends for writes `ws` (values `vs`, addresses `ads`): one entry per
memory write, in order. -/
def memList (ws : List SegWrite) (vs ads : List U32) : List (U32 × U8 × U32) :=
  (ws.zip (vs.zip ads)).filterMap fun p =>
    match p.1.loc with
    | .Mem _ wd => some (p.2.2, wd, p.2.1)
    | _ => none

theorem memList_snoc {ws : List SegWrite} {vs ads : List U32} (w : SegWrite) (v a : U32)
    (h1 : vs.length = ws.length) (h2 : ads.length = ws.length) :
    memList (ws ++ [w]) (vs ++ [v]) (ads ++ [a]) = memList ws vs ads ++
      (match w.loc with | .Mem _ wd => [(a, wd, v)] | _ => []) := by
  unfold memList
  rw [List.zip_append (by simp [h1, h2]), List.zip_append (by simp [h1, h2]), List.filterMap_append]
  congr 1
  cases hw : w.loc <;> simp [hw]

/-- Register `r` (a node index's register number) is written at `k` and not after, among the first
`i` writes. -/
def LastReg (ws : List SegWrite) (i : Nat) (r : Nat) (k : Nat) : Prop :=
  k < i ∧ ∃ (hk : k < ws.length) (rr : U32), ws[k].loc = .Reg rr ∧ rr.val = r ∧
    ∀ k' (hk' : k' < ws.length), k < k' → k' < i → ∀ rr', ws[k'].loc = .Reg rr' → rr'.val ≠ r

/-- No write to register `r` among the first `i`. -/
def NoReg (ws : List SegWrite) (i : Nat) (r : Nat) : Prop :=
  ∀ k (hk : k < ws.length), k < i → ∀ rr, ws[k].loc = .Reg rr → rr.val ≠ r

/-- The flags are written at `k` and not after, among the first `i` writes. -/
def LastFlags (ws : List SegWrite) (i : Nat) (k : Nat) : Prop :=
  k < i ∧ ∃ hk : k < ws.length, ws[k].loc = .Flags ∧
    ∀ k' (hk' : k' < ws.length), k < k' → k' < i → ws[k'].loc ≠ .Flags

/-- Loop 1 after `i` writes. -/
def Inv1 (st1 : MState) (ws : List SegWrite) (vs ads : List U32) (st : MState) (i : Nat) : Prop :=
  i ≤ ws.length ∧ (st.epoch = st1.epoch ∧ BeamcProofs.CertCheck.Region.RegionSame st1 st) ∧
    Sorted st.regs.val ∧
  st.mem.val = st1.mem.val ++ memList (ws.take i) (vs.take i) (ads.take i) ∧
  (∀ r x, RegHolds st r x → (∃ k, ∃ hv : k < vs.length, LastReg ws i r k ∧ x = vs[k].val) ∨
    (NoReg ws i r ∧ RegHolds st1 r x)) ∧
  ((∃ k, ∃ hv : k < vs.length, LastFlags ws i k ∧ st.flags = vs[k]) ∨
    ((∀ k (hk : k < ws.length), k < i → ws[k].loc ≠ .Flags) ∧ st.flags = st1.flags))

set_option maxHeartbeats 3000000 in
set_option maxHeartbeats 3000000 in
/-- **Loop 0 only moves the arena forward** (no `Below` needed: the substitutions' and fresh
nodes' steps). -/
theorem loop0_sstep (R : Reads) {ar : Arena} {st : MState} {ws : Slice SegWrite}
    {y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool}
    (h : certcheck_mach.apply_writes_loop0 ar st ws (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.new U32) true 0#usize = ok y) : SStep (ar, st) (y.1, y.2.1) := by
  unfold certcheck_mach.apply_writes_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool × Usize =>
      SStep (ar, st) (x.1, x.2.1))
    (fun y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool =>
      SStep (ar, st) (y.1, y.2.1)) ?cont ?done _ _ (sstep_refl _) h
  case done =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ y hs hb
    dsimp only at hs
    unfold certcheck_mach.apply_writes_loop0.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        okc hb
      · okc hb
        exact hs
    · okc hb
      exact hs
  case cont =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ x' hs hb
    dsimp only at hs
    unfold certcheck_mach.apply_writes_loop0.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · obtain ⟨w, hw, hb1⟩ := (bind_eq_ok _ _ _).mp hb
        clear hb
        obtain ⟨hiw, hwe⟩ := sidx_ok _ _ _ hw
        rw [hwe] at hb1
        obtain ⟨⟨v, ar1, st1⟩, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb1
        try dsimp only at hb
        obtain ⟨⟨a, ar2, st2⟩, ha, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨s1, -, -⟩ := writeVal R hv
        obtain ⟨s2, -⟩ := writeAddr R ha
        have s0 := sstep_trans _ _ _ hs (sstep_trans _ _ _ s1 s2)
        obtain ⟨⟨ar3, st3, ok2⟩, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        okc hb
        have hst : ar3 = ar2 ∧ st3 = st2 := by
          split at hok2
          · okc hok2; exact ⟨rfl, rfl⟩
          · split at hok2
            · okc hok2; exact ⟨rfl, rfl⟩
            · obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              obtain ⟨⟨m, b1⟩, hb1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              okc hok2
              split at hb1
              · okc hb1; exact ⟨rfl, rfl⟩
              · obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                split at hb1
                · okc hb1; exact ⟨rfl, rfl⟩
                · obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  okc hb1; exact ⟨rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := hst
        exact s0
      · okc hb
    · okc hb

/-- **Loop 1** of `apply_writes`, all writes accepted. -/
theorem loop1_spec {st1 st2 : MState} {ws : Slice SegWrite} {vals addrs : alloc.vec.Vec U32}
    (hs : Sorted st1.regs.val) (hv : vals.val.length = ws.val.length)
    (ha : addrs.val.length = ws.val.length)
    (h : certcheck_mach.apply_writes_loop1 st1 ws vals addrs true 0#usize = ok st2) :
    Inv1 st1 ws.val vals.val addrs.val st2 ws.val.length := by
  unfold certcheck_mach.apply_writes_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : MState × Usize => Inv1 st1 ws.val vals.val addrs.val x.1 x.2.val)
    (fun st => Inv1 st1 ws.val vals.val addrs.val st ws.val.length) ?cont ?done _ _ ?init h
  case init =>
    refine ⟨Nat.zero_le _, ⟨rfl, BeamcProofs.CertCheck.Region.RegionSame.refl _⟩, hs, by simp [memList], fun r x hx => .inr ⟨fun _ _ hk => absurd hk (by simp), hx⟩,
      .inr ⟨fun _ _ hk => absurd hk (by simp), rfl⟩⟩
  case done =>
    rintro ⟨st, i⟩ y hinv hb
    unfold certcheck_mach.apply_writes_loop1.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        okc hb
      · rename_i hok; exact absurd rfl hok
    · okc hb
      rename_i hge
      have hi : i.val = ws.val.length := by
        have : ¬ i.val < ws.val.length := by simpa [Slice.len] using hge
        have := hinv.1; dsimp only at this; omega
      rw [← hi]; exact hinv
  case cont =>
    rintro ⟨st, i⟩ x' ⟨hle, hep, hsrt, hmem, hreg, hfl⟩ hb
    dsimp only at hle hep hsrt hmem hreg hfl
    unfold certcheck_mach.apply_writes_loop1.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · rename_i hlt _
        have hi : i.val < ws.val.length := by simpa [Slice.len] using hlt
        obtain ⟨w, hw, hb1⟩ := (bind_eq_ok _ _ _).mp hb
        clear hb
        obtain ⟨hiw, hwe⟩ := sidx_ok _ _ _ hw
        rw [hwe] at hb1
        obtain ⟨st3, hst3, hb⟩ := (bind_eq_ok _ _ _).mp hb1
        obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        okc hb
        have hi2v : i2.val = i.val + 1 := by
          have e := UScalar.add_equiv i 1#usize; rw [hi2] at e; simpa using e.2.1
        show Inv1 st1 ws.val vals.val addrs.val st3 i2.val
        rw [hi2v]
        have hvi : i.val < vals.val.length := by omega
        have hai : i.val < addrs.val.length := by omega
        have tk : ∀ {α} (l : List α) (hl : i.val < l.length), l.take (i.val + 1) = l.take i.val ++ [l[i.val]] :=
          fun l hl => by rw [List.take_succ, List.getElem?_eq_getElem hl]; rfl
        have mem' : ∀ m, m = st.mem.val ++ (match ws.val[i.val].loc with
            | .Mem _ wd => [(addrs.val[i.val], wd, vals.val[i.val])] | _ => []) →
            m = st1.mem.val ++ memList (ws.val.take (i.val + 1)) (vals.val.take (i.val + 1))
              (addrs.val.take (i.val + 1)) := fun m hm => by
          rw [hm, hmem, tk ws.val hi, tk vals.val hvi, tk addrs.val hai,
            memList_snoc _ _ _ (by simp; omega) (by simp; omega), List.append_assoc]
        cases hloc : ws.val[i.val].loc with
        | Reg rr =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨x, hx, hst3⟩ := (bind_eq_ok _ _ _).mp hst3
          obtain ⟨_, he1⟩ := vidx_ok _ _ _ hx
          subst he1
          obtain ⟨srt', est, iff⟩ := reg_set_spec hsrt hst3
          refine ⟨by omega, by rw [est]; exact hep, srt', ?_, fun r x hx => ?_, ?_⟩
          · apply mem' st3.mem.val
            rw [est, hloc]; simp
          · rcases (iff r x).mp hx with ⟨hr, hxv⟩ | ⟨hr, hx⟩
            · refine .inl ⟨i.val, hvi, ⟨by omega, hi, rr, hloc, hr.symm, fun k' _ h1 h2 => by omega⟩, hxv⟩
            · rcases hreg r x hx with ⟨k, hk, ⟨hk1, hkw, rk, hrk, hrv, hlast⟩, hxv⟩ | ⟨hno, hx1⟩
              · refine .inl ⟨k, hk, ⟨by omega, hkw, rk, hrk, hrv, fun k' hk' h1 h2 rr' hl => ?_⟩, hxv⟩
                by_cases hk'i : k' < i.val
                · exact hlast k' hk' h1 hk'i rr' hl
                · have : k' = i.val := by omega
                  subst this
                  rw [hloc] at hl; cases hl; exact fun e => hr e.symm
              · refine .inr ⟨fun k' hk' h2 rr' hl => ?_, hx1⟩
                by_cases hk'i : k' < i.val
                · exact hno k' hk' hk'i rr' hl
                · have : k' = i.val := by omega
                  subst this
                  rw [hloc] at hl; cases hl; exact fun e => hr e.symm
          · rw [est]
            rcases hfl with ⟨k, hk, ⟨hk1, hkw, hkf, hlast⟩, hf⟩ | ⟨hno, hf⟩
            · refine .inl ⟨k, hk, ⟨by omega, hkw, hkf, fun k' hk' h1 h2 => ?_⟩, hf⟩
              by_cases hk'i : k' < i.val
              · exact hlast k' hk' h1 hk'i
              · have : k' = i.val := by omega
                subst this; rw [hloc]; simp
            · refine .inr ⟨fun k' hk' h2 => ?_, hf⟩
              by_cases hk'i : k' < i.val
              · exact hno k' hk' hk'i
              · have : k' = i.val := by omega
                subst this; rw [hloc]; simp
        | Mem an wd =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨x, hx, hst3⟩ := (bind_eq_ok _ _ _).mp hst3
          obtain ⟨_, he2⟩ := vidx_ok _ _ _ hx
          subst he2
          obtain ⟨y, hy, hst3⟩ := (bind_eq_ok _ _ _).mp hst3
          obtain ⟨_, he3⟩ := vidx_ok _ _ _ hy
          subst he3
          obtain ⟨m, hm, hst3⟩ := (bind_eq_ok _ _ _).mp hst3
          okc hst3
          have hm' := push_ok _ _ _ hm
          refine ⟨by omega, hep, hsrt, ?_, fun r x hx => ?_, ?_⟩
          · apply mem' m.val; rw [hm', hloc]
          · rcases hreg r x hx with ⟨k, hk, ⟨hk1, hkw, rk, hrk, hrv, hlast⟩, hxv⟩ | ⟨hno, hx1⟩
            · refine .inl ⟨k, hk, ⟨by omega, hkw, rk, hrk, hrv, fun k' hk' h1 h2 rr' hl => ?_⟩, hxv⟩
              by_cases hk'i : k' < i.val
              · exact hlast k' hk' h1 hk'i rr' hl
              · have : k' = i.val := by omega
                subst this; rw [hloc] at hl; cases hl
            · refine .inr ⟨fun k' hk' h2 rr' hl => ?_, hx1⟩
              by_cases hk'i : k' < i.val
              · exact hno k' hk' hk'i rr' hl
              · have : k' = i.val := by omega
                subst this; rw [hloc] at hl; cases hl
          · rcases hfl with ⟨k, hk, ⟨hk1, hkw, hkf, hlast⟩, hf⟩ | ⟨hno, hf⟩
            · refine .inl ⟨k, hk, ⟨by omega, hkw, hkf, fun k' hk' h1 h2 => ?_⟩, hf⟩
              by_cases hk'i : k' < i.val
              · exact hlast k' hk' h1 hk'i
              · have : k' = i.val := by omega
                subst this; rw [hloc]; simp
            · refine .inr ⟨fun k' hk' h2 => ?_, hf⟩
              by_cases hk'i : k' < i.val
              · exact hno k' hk' hk'i
              · have : k' = i.val := by omega
                subst this; rw [hloc]; simp
        | Flags =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨x, hx, hst3⟩ := (bind_eq_ok _ _ _).mp hst3
          obtain ⟨_, he4⟩ := vidx_ok _ _ _ hx
          subst he4
          okc hst3
          refine ⟨by omega, hep, hsrt, ?_, fun r x hx => ?_, ?_⟩
          · apply mem' st.mem.val; rw [hloc]; simp
          · rcases hreg r x hx with ⟨k, hk, ⟨hk1, hkw, rk, hrk, hrv, hlast⟩, hxv⟩ | ⟨hno, hx1⟩
            · refine .inl ⟨k, hk, ⟨by omega, hkw, rk, hrk, hrv, fun k' hk' h1 h2 rr' hl => ?_⟩, hxv⟩
              by_cases hk'i : k' < i.val
              · exact hlast k' hk' h1 hk'i rr' hl
              · have : k' = i.val := by omega
                subst this; rw [hloc] at hl; cases hl
            · refine .inr ⟨fun k' hk' h2 rr' hl => ?_, hx1⟩
              by_cases hk'i : k' < i.val
              · exact hno k' hk' hk'i rr' hl
              · have : k' = i.val := by omega
                subst this; rw [hloc] at hl; cases hl
          · exact .inl ⟨i.val, hvi, ⟨by omega, hi, hloc, fun k' _ h1 h2 => by omega⟩, rfl⟩
      · rename_i hok; exact absurd rfl hok
    · okc hb

/-! ## Memory writes: loop 1's list against `StepEffect`'s -/

/-- Write `w` is a memory write. -/
def isMemW (w : SegWrite) : Bool :=
  match w.loc with
  | .Mem _ _ => true
  | _ => false

/-- The position of write `k` among the memory writes (`memW`'s index). -/
def memIdx (ws : List SegWrite) (k : Nat) : Nat := ((ws.take k).filter isMemW).length

/-- **The two write lists fold alike**: loop 1's epoch writes (`memList`, words `g` of its nodes)
and `StepEffect`'s (`memW` with the words `vs`), when each memory write's address word is `ha`
of its address node and its value word is the `vs` entry at its position. -/
theorem fold_memList (g : U32 → BitVec 64) (ha : U32 → BitVec 64) :
    ∀ (ws : List SegWrite) (vals addrs : List U32) (vs : List (BitVec 64)) (m : Memory),
      vals.length = ws.length → addrs.length = ws.length → vs.length = (memW ws).length →
      (∀ k (hk : k < ws.length) (hv : k < vals.length) (hav : k < addrs.length) a wd,
        ws[k].loc = .Mem a wd → ∃ hj : memIdx ws k < vs.length,
          g addrs[k] = ha a ∧ g vals[k] = vs[memIdx ws k]) →
      (memList ws vals addrs).foldl (fun (m : Memory) e => m.write64 (g e.1) (g e.2.2)) m =
        ((memW ws).zip vs).foldl (fun (m : Memory) p => m.write64 (ha p.1.1) p.2) m := by
  intro ws
  induction ws with
  | nil => intro vals addrs vs m _ _ _ _; simp [memList, memW]
  | cons w ws ih =>
    intro vals addrs vs m hv ha' hvs hk
    cases vals with
    | nil => simp at hv
    | cons v vals =>
    cases addrs with
    | nil => simp at ha'
    | cons a addrs =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hv ha'
    have tail : ∀ (vs' : List (BitVec 64)), vs'.length = (memW ws).length →
        (∀ k (hk : k < ws.length) (hv : k < vals.length) (hav : k < addrs.length) a wd,
          ws[k].loc = .Mem a wd → ∃ hj : memIdx ws k < vs'.length,
            g addrs[k] = ha a ∧ g vals[k] = vs'[memIdx ws k]) → ∀ m',
        (memList ws vals addrs).foldl (fun (m : Memory) e => m.write64 (g e.1) (g e.2.2)) m' =
          ((memW ws).zip vs').foldl (fun (m : Memory) p => m.write64 (ha p.1.1) p.2) m' :=
      fun vs' h1 h2 m' => ih vals addrs vs' m' hv ha' h1 h2
    cases hw : w.loc with
    | Mem an wd =>
      have hmw : memW (w :: ws) = (an, w.val) :: memW ws := by
        simp [memW, List.filterMap_cons, hw]
      have hml : memList (w :: ws) (v :: vals) (a :: addrs) = (a, wd, v) :: memList ws vals addrs := by
        simp [memList, hw]
      rw [hmw] at hvs
      cases vs with
      | nil => simp at hvs
      | cons x vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hvs
      obtain ⟨hj0, e1, e2⟩ := hk 0 (by simp) (by simp) (by simp) an wd hw
      simp only [List.getElem_cons_zero, memIdx, List.take_zero, List.filter_nil,
        List.length_nil] at e1 e2
      rw [hml, hmw, List.zip_cons_cons, List.foldl_cons, List.foldl_cons, e1, e2]
      apply tail vs hvs
      intro k hk' hv' hav' a' wd' hl
      obtain ⟨hj, f1, f2⟩ := hk (k + 1) (by simp; omega) (by simp; omega) (by simp; omega) a' wd'
        (by simpa using hl)
      have hidx : memIdx (w :: ws) (k + 1) = memIdx ws k + 1 := by
        simp [memIdx, List.take_succ_cons, List.filter_cons, isMemW, hw]
      simp only [hidx] at hj f2
      exact ⟨by simpa using hj, by simpa using f1, by simpa using f2⟩
    | Reg r =>
      have hmw : memW (w :: ws) = memW ws := by simp [memW, List.filterMap_cons, hw]
      have hml : memList (w :: ws) (v :: vals) (a :: addrs) = memList ws vals addrs := by
        simp [memList, hw]
      rw [hmw] at hvs
      rw [hml, hmw]
      apply tail vs hvs
      intro k hk' hv' hav' a' wd' hl
      obtain ⟨hj, f1, f2⟩ := hk (k + 1) (by simp; omega) (by simp; omega) (by simp; omega) a' wd'
        (by simpa using hl)
      have hidx : memIdx (w :: ws) (k + 1) = memIdx ws k := by
        simp [memIdx, List.take_succ_cons, List.filter_cons, isMemW, hw]
      simp only [hidx] at hj f2
      exact ⟨by simpa using hj, by simpa using f1, by simpa using f2⟩
    | Flags =>
      have hmw : memW (w :: ws) = memW ws := by simp [memW, List.filterMap_cons, hw]
      have hml : memList (w :: ws) (v :: vals) (a :: addrs) = memList ws vals addrs := by
        simp [memList, hw]
      rw [hmw] at hvs
      rw [hml, hmw]
      apply tail vs hvs
      intro k hk' hv' hav' a' wd' hl
      obtain ⟨hj, f1, f2⟩ := hk (k + 1) (by simp; omega) (by simp; omega) (by simp; omega) a' wd'
        (by simpa using hl)
      have hidx : memIdx (w :: ws) (k + 1) = memIdx ws k := by
        simp [memIdx, List.take_succ_cons, List.filter_cons, isMemW, hw]
      simp only [hidx] at hj f2
      exact ⟨by simpa using hj, by simpa using f1, by simpa using f2⟩

/-- A memory write's position in `memW`, and the entry there. -/
theorem memW_at (ws : List SegWrite) (k : Nat) (hk : k < ws.length) {a : U32} {wd : U8}
    (hl : ws[k].loc = .Mem a wd) :
    ∃ hj : memIdx ws k < (memW ws).length, (memW ws)[memIdx ws k] = (a, ws[k].val) := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w ws ih =>
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hl
      have hmw : memW (w :: ws) = (a, w.val) :: memW ws := by
        simp [memW, List.filterMap_cons, hl]
      simp only [memIdx, List.take_zero, List.filter_nil, List.length_nil, hmw]
      exact ⟨by simp, rfl⟩
    | succ k =>
      simp only [List.getElem_cons_succ] at hl
      obtain ⟨hj, e⟩ := ih k (by simp at hk; omega) hl
      cases hw : w.loc with
      | Mem an wd' =>
        have hmw : memW (w :: ws) = (an, w.val) :: memW ws := by
          simp [memW, List.filterMap_cons, hw]
        have hidx : memIdx (w :: ws) (k + 1) = memIdx ws k + 1 := by
          simp [memIdx, List.take_succ_cons, List.filter_cons, isMemW, hw]
        rw [hidx, hmw]
        exact ⟨by simp; omega, by simpa using e⟩
      | Reg r =>
        have hmw : memW (w :: ws) = memW ws := by simp [memW, List.filterMap_cons, hw]
        have hidx : memIdx (w :: ws) (k + 1) = memIdx ws k := by
          simp [memIdx, List.take_succ_cons, List.filter_cons, isMemW, hw]
        rw [hidx, hmw]
        exact ⟨hj, by simpa using e⟩
      | Flags =>
        have hmw : memW (w :: ws) = memW ws := by simp [memW, List.filterMap_cons, hw]
        have hidx : memIdx (w :: ws) (k + 1) = memIdx ws k := by
          simp [memIdx, List.take_succ_cons, List.filter_cons, isMemW, hw]
        rw [hidx, hmw]
        exact ⟨hj, by simpa using e⟩

end BeamcProofs.CertCheck.ApplyWrites

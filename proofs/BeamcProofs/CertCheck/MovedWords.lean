import BeamcProofs.CertCheck.GcTgtWalk
import BeamcProofs.CertCheck.MovedDefs
import BeamcProofs.CertCheck.AliveStep
import BeamcProofs.CertCheck.SubstMemo
import BeamcProofs.RouteB.Checker.AllocWord
import BeamcProofs.RouteB.Checker.Rule6Args

/-!
# A word found through the collections' names represents the value (MOVED-OK; G7)

`moved_is` looks for a value's word in epoch `ep` one epoch at a time: a node's word in epoch `e` (`wexpand`'s, read off
the epoch's writes, or made of names already found) that the record renames gives the node a name in epoch `e + 1`. The
names found of an epoch are the next look's seed.

* `EpochAt`: what the search uses of one epoch, a valuation of the final arena included: its `wexpand` is sound from any
  seed that is right there (`SeedOK`), and its allocations are the machine's (`RegionOK`).
* `Epochs`: every epoch up to `ep`, and that each entry of the record renames right between two of them (`link`).
* `moved_words_ok`: by the epoch, the seeds found are right; `moved_is_sound`: so is the word accepted, `Rule6Args`'
  `MovedIsSound`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.MovedWords

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok push_ok)
open BeamcProofs.Sim (HeapView FullRepr LaneRepr)
open BeamcProofs.Spec (FullVal)
open BeamcProofs.SsaSym (Env denote valLane laneOf NONE)
open BeamcProofs.SsaSym.Ext (absArena absNode ext_prefix)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal applyWrites)
open BeamcProofs.RouteB.Cut.Word (ValSem NoGc)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.RouteB.Checker.ExitFrame (fr_down)
open BeamcProofs.RouteB.Checker.AllocWord (Ctx FromSound AllocWordSoundThm)
open BeamcProofs.RouteB.Checker.ExitWords (laneRepr_mono)
open BeamcProofs.RouteB.Checker.Rule6Args (MovedIsSound)
open BeamcProofs.RouteB.Checker.MovedFrame
open BeamcProofs.Opt.Escape (loop_success)

/-! ## The epochs up to a look's -/

/-- **The epochs a look reads**, those up to `ep`, and the record between them: what an entry's old word represented
where the epoch before ended, its name represents where its epoch opened. -/
structure Epochs (f : BeamcCore.Opt.ssa.SsaFunction) (V : Env) (a : Arena) (ps : P) (ep : U32) (Ev : Nat → WEnv)
    (rv : Nat → Nat → BitVec 64) (hv : Nat → HeapView) (Mv : Nat → BeamcProofs.Sim.Memory) : Prop where
  nov : a.overflow = false
  bd : (absArena a).length < NONE
  small : a.nodes.val.length ≤ 4294967295
  all : ∀ e : U32, e.val ≤ ep.val → EpochAt f V a ps e (Ev e.val) (rv e.val) (hv e.val) (Mv e.val)
  link : ∀ m ∈ ps.moved.val, 0 < m.1.val → m.1.val ≤ ep.val → ∀ x,
    FullRepr (hv (m.1.val - 1)) (rv (m.1.val - 1) m.2.1.val) x → FullRepr (Ev m.1.val).view (rv m.1.val m.2.2.val) x
  noGc : ∀ m ∈ ps.moved.val, 0 < m.1.val → ∀ e : Nat, m.1.val ≤ e → e ≤ ep.val →
    NoGc ps.gc_epochs.val m.1.val e → ∀ x,
      FullRepr (hv (m.1.val - 1)) (rv (m.1.val - 1) m.2.1.val) x → FullRepr (Ev e).view (rv e m.2.2.val) x

/-! ## The record of one epoch alone -/

/-- The closed epoch's allocation words, or none. -/
theorem epoch_view_loop_spec {past : alloc.vec.Vec certcheck_mach.Past} {e : U32} {r}
    (h : certcheck_mach.path_check.epoch_view_loop past e (alloc.vec.Vec.new (U32 × U8 × U32)) ssa_sym.sym.NONE
      ssa_sym.sym.NONE 0#i64 0#usize = ok r) :
    r.2.2.1 = ssa_sym.sym.NONE ∨ ∃ p ∈ past.val, p.epoch = e ∧ r.1.val = p.mem.val ∧ r.2.1 = p.heap ∧
      r.2.2.1 = p.heap0 ∧ r.2.2.2 = p.room := by
  unfold certcheck_mach.path_check.epoch_view_loop at h
  refine loop_success _
    (fun x : alloc.vec.Vec (U32 × U8 × U32) × U32 × U32 × I64 × Usize => x.2.2.1 = ssa_sym.sym.NONE ∨
      ∃ p ∈ past.val, p.epoch = e ∧ x.1.val = p.mem.val ∧ x.2.1 = p.heap ∧ x.2.2.1 = p.heap0 ∧ x.2.2.2.1 = p.room)
    (fun y => y.2.2.1 = ssa_sym.sym.NONE ∨ ∃ p ∈ past.val, p.epoch = e ∧ y.1.val = p.mem.val ∧ y.2.1 = p.heap ∧
      y.2.2.1 = p.heap0 ∧ y.2.2.2 = p.room) ?_ ?_ _ _ (.inl rfl) h
  · rintro ⟨v1, i, i1, i2, i3⟩ x' inv step
    unfold certcheck_mach.path_check.epoch_view_loop.body at step
    try dsimp only at step inv
    split at step
    swap
    · cases Result.ok_injective step
    obtain ⟨p, hp, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨⟨v2, j, j1, j2⟩, hc, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨i8, -, step⟩ := (bind_eq_ok _ _ _).mp step
    cases Result.ok_injective step
    try dsimp only
    split at hc
    · rename_i he
      obtain ⟨v3, hv, hc⟩ := (bind_eq_ok _ _ _).mp hc
      cases Result.ok_injective hc
      obtain ⟨hl, hp'⟩ := vidx_ok _ _ _ hp
      exact .inr ⟨p, hp' ▸ List.getElem_mem hl, he, BeamcProofs.CertCheck.ApplyGcSpec.clone_val hv, rfl, rfl, rfl⟩
    · cases Result.ok_injective hc
      exact inv
  · rintro ⟨v1, i, i1, i2, i3⟩ y inv step
    unfold certcheck_mach.path_check.epoch_view_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨p, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨v2, j, j1, j2⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i8, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · cases Result.ok_injective step
      exact inv

/-- **`epoch_view`** has the record's literals, alive nodes and allocations of the epoch, and the seed given. -/
theorem epoch_view_spec {ps q : P} {e : U32} {seed : Slice (U32 × U32)}
    (h : certcheck_mach.path_check.epoch_view ps e seed = ok q) :
    ∃ l alv, certcheck_mach.path_check.lits_at ps e = ok l ∧ certcheck_mach.path_check.alive_at ps e = ok alv ∧
      q.lits = l ∧ q.alive.val = [(e, alv)] ∧ q.epoch = e ∧ q.seed.val = seed.val ∧
      q.stack_lo = ps.stack_lo ∧ q.stack_hi = ps.stack_hi ∧
      ((e = ps.epoch ∧ q.mem.val = ps.mem.val ∧ q.heap = ps.heap ∧ q.heap0 = ps.heap0 ∧ q.room = ps.room) ∨
        (e ≠ ps.epoch ∧ (q.heap0 = ssa_sym.sym.NONE ∨ ∃ p ∈ ps.past.val, p.epoch = e ∧ q.mem.val = p.mem.val ∧
          q.heap = p.heap ∧ q.heap0 = p.heap0 ∧ q.room = p.room))) := by
  unfold certcheck_mach.path_check.epoch_view at h
  obtain ⟨l, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v1, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v2, hp, h⟩ := (bind_eq_ok _ _ _).mp h
  have ev := BeamcProofs.RouteB.Cut.Wexpand.to_vec_val hv
  have ep : v2.val = [(e, v1)] := by simpa using BeamcProofs.CertCheck.ArenaOk.vec_push_val hp
  refine ⟨l, v1, hl, ha, ?_⟩
  split at h
  · rename_i he
    obtain ⟨v3, hm, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    exact ⟨rfl, ep, rfl, ev, rfl, rfl, .inl ⟨he, BeamcProofs.CertCheck.ApplyGcSpec.clone_val hm, rfl, rfl, rfl⟩⟩
  · rename_i he
    obtain ⟨⟨v3, i, i1, i2⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    exact ⟨rfl, ep, rfl, ev, rfl, rfl, .inr ⟨he, epoch_view_loop_spec hm⟩⟩

/-- `alloc_word` gives a word only in an epoch with an allocation region. -/
theorem alloc_word_room {ar a1 : Arena} {q : P} {v d w : U32} {work work1 : U64}
    (run : certcheck_mach.path_check.alloc_word ar q v d work = ok (w, a1, work1)) (ne : w ≠ ssa_sym.sym.NONE) :
    q.heap ≠ ssa_sym.sym.NONE ∧ q.heap0 ≠ ssa_sym.sym.NONE ∧ 0 < q.room.val := by
  have none_of : ∀ {b : Arena} {c : U64}, ok (ssa_sym.sym.NONE, b, c) = ok (w, a1, work1) → False :=
    fun h => ne (congrArg Prod.fst (Result.ok_injective h)).symm
  unfold certcheck_mach.path_check.alloc_word at run
  by_cases h1 : d > 64#u32
  · rw [if_pos h1] at run; exact (none_of run).elim
  rw [if_neg h1] at run
  by_cases h2 : q.heap = ssa_sym.sym.NONE
  · rw [if_pos h2] at run; exact (none_of run).elim
  rw [if_neg h2] at run
  by_cases h3 : q.heap0 = ssa_sym.sym.NONE
  · rw [if_pos h3] at run; exact (none_of run).elim
  rw [if_neg h3] at run
  by_cases h4 : q.room <= 0#i64
  · rw [if_pos h4] at run; exact (none_of run).elim
  refine ⟨h2, h3, ?_⟩
  have : ¬ (q.room.val ≤ (0#i64 : I64).val) := h4
  have z : (0#i64 : I64).val = 0 := rfl
  omega

section Look
variable {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} {a : Arena} {ps : P} {ep : U32} {Ev : Nat → WEnv}
  {rv : Nat → Nat → BitVec 64} {hv : Nat → HeapView} {Mv : Nat → BeamcProofs.Sim.Memory}

/-- An intermediate arena of the look is a prefix of the final one. -/
theorem Epochs.pre (G : Epochs f V a ps ep Ev rv hv Mv) {b : Arena} (fr : Fr b a) :
    b.nodes.val <+: a.nodes.val ∧ b.overflow = false :=
  have h := fr_down fr G.nov G.bd
  ⟨ext_prefix h.2, h.1⟩

/-- `wexpand_from` in the epoch's record alone. -/
theorem from_sound (G : Epochs f V a ps ep Ev rv hv Mv) {e : U32} (le : e.val ≤ ep.val) {seed : Slice (U32 × U32)}
    (sd : SeedOK V (Ev e.val) (rv e.val) a seed.val) {q : P}
    (hq : certcheck_mach.path_check.epoch_view ps e seed = ok q) :
    FromSound V (Ev e.val) (rv e.val) a q := by
  obtain ⟨l, alv, hl, ha, el, ea, ee, es, -⟩ := epoch_view_spec hq
  intro alv' halv ar arW u w work work1 run ne pre nov x hx
  have h1 : alv' = alv := BeamcProofs.CertCheck.AliveStep.alive_at_push (l := []) (by rw [ea, ee]; rfl) halv
  subst h1
  rw [el, ee] at run
  exact (G.all e le).wfrom l alv' hl ha (alloc.vec.Vec.deref q.seed)
    (by rw [BeamcProofs.Ssa.deref_val, es]; exact sd) ar arW u w work work1 run ne pre nov x hx

/-- `alloc_word` in the epoch's record alone. -/
theorem alloc_sound (G : Epochs f V a ps ep Ev rv hv Mv) {e : U32} (le : e.val ≤ ep.val) {seed : Slice (U32 × U32)}
    (sd : SeedOK V (Ev e.val) (rv e.val) a seed.val) {q : P}
    (hq : certcheck_mach.path_check.epoch_view ps e seed = ok q) {ar a1 : Arena} {v w : U32} {work work1 : U64}
    (run : certcheck_mach.path_check.alloc_word ar q v 0#u32 work = ok (w, a1, work1)) (ne : w ≠ ssa_sym.sym.NONE)
    (fr : Fr a1 a) {x : FullVal} (hx : denote (absArena a) V v.val = some x) :
    LaneRepr (hv e.val) (valLane x) (rv e.val w.val) x := by
  obtain ⟨n1, n2, pos⟩ := alloc_word_room run ne
  have E := G.all e le
  have reg : RegionOK a (rv e.val) (hv e.val) (Mv e.val) q.mem.val q.heap q.heap0 q.room q.stack_lo q.stack_hi := by
    obtain ⟨l, alv, -, -, -, -, -, -, hslo, hshi, ⟨he, h1, h2, h3, h4⟩ | ⟨he, h | ⟨p, hp, pe, h1, h2, h3, h4⟩⟩⟩ :=
      epoch_view_spec hq
    · rw [h1, h2, h3, h4, hslo, hshi]; exact E.now he
    · exact absurd h n2
    · rw [h1, h2, h3, h4, hslo, hshi]; exact E.past he p hp pe
  obtain ⟨m8, r63, hle, hal, hst, hctx_ap⟩ := reg n1 n2 pos
  have C : Ctx f V (Ev e.val) (rv e.val) a q (hv e.val) (Mv e.val) :=
    { nov := G.nov, bd := G.bd, pv := E.pv, small := G.small, vsem := E.vsem, wfrom := from_sound G le sd hq
      vle := E.vle, mem8 := m8, hroom := r63, hle := hle, halign := hal, hreg := hst, ctx_apart := hctx_ap }
  exact AllocWordSoundThm C ar a1 v w work work1 run ne fr x hx

/-! ## One look -/

/-- **`name_of`** finds an entry of the record. -/
theorem name_of_spec {i w k : U32} (h : certcheck_mach.path_check.name_of ps i w = ok k)
    (ne : k ≠ ssa_sym.sym.NONE) : (i, w, k) ∈ ps.moved.val ∧ w ≠ ssa_sym.sym.NONE := by
  unfold certcheck_mach.path_check.name_of certcheck_mach.path_check.name_of_loop at h
  refine loop_success _
    (fun x : U32 × Usize => x.1 ≠ ssa_sym.sym.NONE → (i, w, x.1) ∈ ps.moved.val ∧ w ≠ ssa_sym.sym.NONE)
    (fun y => y ≠ ssa_sym.sym.NONE → (i, w, y) ∈ ps.moved.val ∧ w ≠ ssa_sym.sym.NONE) ?_ ?_ _ _
    (fun h => absurd rfl h) h ne
  · rintro ⟨out, j⟩ x' inv step
    unfold certcheck_mach.path_check.name_of_loop.body at step
    try dsimp only at step inv
    split at step
    swap
    · cases Result.ok_injective step
    split at step
    swap
    · cases Result.ok_injective step
    obtain ⟨out1, ho, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
    cases Result.ok_injective step
    try dsimp only
    split at ho
    · rename_i hw
      obtain ⟨⟨i2', i3, i4⟩, hp, ho⟩ := (bind_eq_ok _ _ _).mp ho
      obtain ⟨hl, hp'⟩ := vidx_ok _ _ _ hp
      change (if i2' = i then _ else _) = _ at ho
      split at ho
      · rename_i e1
        split at ho
        · rename_i e2
          cases Result.ok_injective ho
          subst e1 e2
          exact fun _ => ⟨hp' ▸ List.getElem_mem hl, by simpa using hw⟩
        · cases Result.ok_injective ho; exact inv
      · cases Result.ok_injective ho; exact inv
    · cases Result.ok_injective ho; exact inv
  · rintro ⟨out, j⟩ y inv step
    unfold certcheck_mach.path_check.name_of_loop.body at step
    try dsimp only at step inv
    split at step
    · split at step
      · obtain ⟨out1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · cases Result.ok_injective step; exact inv
    · cases Result.ok_injective step; exact inv

/-- **`is_gc_ep`** returns false only for an epoch not in `gc_epochs`. -/
theorem is_gc_ep_false {i : U32} (h : certcheck_mach.path_check.is_gc_ep ps i = ok false) :
    i ∉ ps.gc_epochs.val := by
  unfold certcheck_mach.path_check.is_gc_ep certcheck_mach.path_check.is_gc_ep_loop at h
  refine loop_success _
    (fun x : Bool × Usize => x.1 = false → ∀ j : Nat, j < x.2.val → ps.gc_epochs.val[j]? ≠ some i)
    (fun y => y = false → i ∉ ps.gc_epochs.val) ?_ ?_ _ _
    (fun _ _ hj => by simp at hj) h rfl
  · rintro ⟨found, j⟩ x' inv step
    unfold certcheck_mach.path_check.is_gc_ep_loop.body at step
    try dsimp only at step inv
    split at step
    swap
    · cases Result.ok_injective step
    split at step
    · cases Result.ok_injective step
    rename_i hf
    obtain ⟨g, hg, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨j1, hj1, step⟩ := (bind_eq_ok _ _ _).mp step
    cases Result.ok_injective step
    intro heq
    have hneq : g ≠ i := by simpa using heq
    have hv : j1.val = j.val + 1 := by
      have := UScalar.add_equiv j 1#usize
      rw [hj1] at this; simp at this; simpa using this.2.1
    obtain ⟨hl, hg'⟩ := vidx_ok _ _ _ hg
    intro k hk
    by_cases hlt : k < j.val
    · exact inv (Bool.eq_false_iff.mpr hf) k hlt
    · dsimp only at hk
      have : k = j.val := by omega
      subst this
      rw [show ps.gc_epochs.val[j.val]? = some g by rw [List.getElem?_eq_getElem hl, hg']]
      exact fun he => hneq (Option.some.inj he)
  · rintro ⟨found, j⟩ y inv step
    unfold certcheck_mach.path_check.is_gc_ep_loop.body at step
    try dsimp only at step inv
    split at step
    · split at step
      · cases Result.ok_injective step
        rename_i hf; exact fun h => absurd h (by simp [hf])
      · obtain ⟨g, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · rename_i hge
      cases Result.ok_injective step
      intro hf hmem
      obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hmem
      have hlen : j.val ≥ ps.gc_epochs.val.length := by simpa using hge
      exact inv hf k (by omega) (by rw [List.getElem?_eq_getElem hk, hgk])

/-- **`step_carries_moved`**: either a moved entry exists, or the epoch is not in `gc_epochs`. -/
theorem step_carries_moved_spec {i : U32} (h : certcheck_mach.path_check.step_carries_moved ps i = ok true) :
    certcheck_mach.path_check.has_moved ps i = ok true ∨ i ∉ ps.gc_epochs.val := by
  unfold certcheck_mach.path_check.step_carries_moved at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b1
    · exact .inr (is_gc_ep_false hb1)
    · simp at h
  · exact .inl hb

/-- Provenance of a seed: every pair `(n, k)` comes from an entry `m` of `ps.moved` opened at or before `e`, with no
collection in between (`NoGc`), and whose old word represented `n`'s term value. -/
def SeedProv (V : Env) (a : Arena) (ps : P) (hv : Nat → HeapView) (rv : Nat → Nat → BitVec 64) (e : Nat)
    (seed : List (U32 × U32)) : Prop :=
  ∀ p ∈ seed, ∃ m ∈ ps.moved.val, 0 < m.1.val ∧ m.1.val ≤ e ∧ m.2.2 = p.2 ∧
    NoGc ps.gc_epochs.val m.1.val e ∧
    ∀ x, denote (absArena a) V p.1.val = some x →
      valLane x = .Term ∧ FullRepr (hv (m.1.val - 1)) (rv (m.1.val - 1) m.2.1.val) x

theorem seedProv_nil {V : Env} {a : Arena} {ps : P} {hv : Nat → HeapView} {rv : Nat → Nat → BitVec 64} {e : Nat} :
    SeedProv V a ps hv rv e [] := fun _ h => absurd h List.not_mem_nil

theorem seedProv_to_ok (G : Epochs f V a ps ep Ev rv hv Mv) {e : Nat} (he : e ≤ ep.val)
    {seed : List (U32 × U32)} (sp : SeedProv V a ps hv rv e seed) :
    SeedOK V (Ev e) (rv e) a seed := fun p hp v hv0 => by
  obtain ⟨m, hm, h0, hle, hk, hng, hrep⟩ := sp p hp
  obtain ⟨term, hfull⟩ := hrep v hv0
  have r := G.noGc m hm h0 e hle he hng v hfull
  rw [hk] at r
  rw [term]
  exact r

theorem SeedProv.noGc_step {V : Env} {a : Arena} {ps : P} {hv : Nat → HeapView} {rv : Nat → Nat → BitVec 64}
    {e i : U32} (hi : e + 1#u32 = ok i) (hng : i ∉ ps.gc_epochs.val) {seed : List (U32 × U32)}
    (sp : SeedProv V a ps hv rv e.val seed) : SeedProv V a ps hv rv i.val seed := by
  have hv1 : i.val = e.val + 1 := BeamcProofs.CertCheck.CutWalk.add1_u32 _ _ hi
  intro p hp
  obtain ⟨m, hm, h0, hle, hk, ng, hrep⟩ := sp p hp
  refine ⟨m, hm, h0, by omega, hk, ⟨by omega, fun g hg => ?_⟩, hrep⟩
  rcases ng.2 g hg with l | r
  · exact .inl l
  · right
    by_contra hcon
    exact hng ((UScalar.eq_of_val_eq (by omega : g.val = i.val)) ▸ hg)

theorem SeedProv.put {V : Env} {a : Arena} {ps : P} {hv : Nat → HeapView} {rv : Nat → Nat → BitVec 64}
    {e : Nat} {v v' : alloc.vec.Vec (U32 × U32)} {n k : U32}
    (h : SeedProv V a ps hv rv e v.val) (hp : certcheck_mach.memo_put v n k = ok v')
    (hn : ∃ m ∈ ps.moved.val, 0 < m.1.val ∧ m.1.val ≤ e ∧ m.2.2 = k ∧ NoGc ps.gc_epochs.val m.1.val e ∧
      ∀ x, denote (absArena a) V n.val = some x →
        valLane x = .Term ∧ FullRepr (hv (m.1.val - 1)) (rv (m.1.val - 1) m.2.1.val) x) :
    SeedProv V a ps hv rv e v'.val := fun p hm => by
  rcases BeamcProofs.CertCheck.SubstMemo.memo_put_adds hp p hm with hm | rfl
  · exact h p hm
  · exact hn

/-- A name found of a word that represents a term where epoch `e` ended represents it where the next one opened. -/
theorem Epochs.named (G : Epochs f V a ps ep Ev rv hv Mv) {e i w k : U32} (hi : e + 1#u32 = ok i)
    (le : i.val ≤ ep.val) (h : certcheck_mach.path_check.name_of ps i w = ok k) (ne : k ≠ ssa_sym.sym.NONE)
    {x : FullVal} (term : valLane x = .Term)
    (hw : w ≠ ssa_sym.sym.NONE → LaneRepr (hv e.val) (valLane x) (rv e.val w.val) x) :
    LaneRepr (Ev i.val).view (valLane x) (rv i.val k.val) x := by
  obtain ⟨hm, wne⟩ := name_of_spec h ne
  have hv1 : i.val = e.val + 1 := BeamcProofs.CertCheck.CutWalk.add1_u32 _ _ hi
  have r := hw wne
  rw [term] at r ⊢
  refine G.link _ hm (by simp only; omega) le x ?_
  have : i.val - 1 = e.val := by omega
  simp only [this]
  exact r

/-- **`view_name`**: a term's name in the next epoch. -/
theorem view_name_sound (G : Epochs f V a ps ep Ev rv hv Mv) {e i : U32} (hi : e + 1#u32 = ok i) (le : i.val ≤ ep.val)
    {seed : Slice (U32 × U32)} (sd : SeedOK V (Ev e.val) (rv e.val) a seed.val) {q : P}
    (hq : certcheck_mach.path_check.epoch_view ps e seed = ok q) {ar a1 : Arena} {n k : U32} {work work1 : U64}
    (h : certcheck_mach.path_check.view_name ar ps q n work = ok (k, a1, work1)) (ne : k ≠ ssa_sym.sym.NONE)
    (fr : Fr a1 a) {x : FullVal} (term : valLane x = .Term) (hx : denote (absArena a) V n.val = some x) :
    LaneRepr (Ev i.val).view (valLane x) (rv i.val k.val) x := by
  have hv1 : i.val = e.val + 1 := BeamcProofs.CertCheck.CutWalk.add1_u32 _ _ hi
  have le0 : e.val ≤ ep.val := by omega
  obtain ⟨-, -, -, -, -, -, ee, -, -⟩ := epoch_view_spec hq
  have fs := from_sound G le0 sd hq
  unfold certcheck_mach.path_check.view_name at h
  obtain ⟨alive, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w, ar1, w1⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨i', hi', h⟩ := (bind_eq_ok _ _ _).mp h
  rw [ee, hi] at hi'
  obtain rfl := Result.ok_injective hi'
  obtain ⟨k0, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
    obtain ⟨p, nv⟩ := G.pre fr
    exact G.named hi le hk ne term fun wne =>
      laneRepr_mono (G.all e le0).vle (fs alive ha _ _ _ _ _ _ hw wne p nv x hx)
  · obtain ⟨⟨o, ar2, w2⟩, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨k1, hk1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    exact G.named hi le hk1 ne term fun wne => alloc_sound G le0 sd hq ho wne fr hx

/-- **What `moves` takes is a term.** -/
theorem moves_term (G : Epochs f V a ps ep Ev rv hv Mv) {ar : Arena} {n : U32}
    (h : certcheck_mach.path_check.moves ar n = ok true) (fr : Fr ar a) {x : FullVal}
    (hx : denote (absArena a) V n.val = some x) : valLane x = .Term := by
  unfold certcheck_mach.path_check.moves at h
  obtain ⟨nd, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hA : a.nodes.val[n.val]? = some nd :=
    BeamcProofs.CertCheck.AddSound.prefix_getElem? (G.pre fr).1 (BeamcProofs.CertCheck.ArenaFacts.get_ok hn)
  have ha : (absArena a)[n.val]? = some (absNode nd) := by
    simp only [absArena, List.getElem?_map, hA, Option.map_some]
  refine (G.all ep le_rfl).vsem.denoteTyped n.val .Term x ?_ hx
  unfold laneOf
  rw [ha]
  cases nd
  case LitC c => rfl
  case Op op u v =>
    have sg := BeamcProofs.CertCheck.GcTgtWalk.termOp_sig h
    by_cases e : op.val = 14
    · have e' : absNode (.Op op u v) = .op 14 v.val u.val := by simp only [absNode, if_pos e]
      rw [e']
      rw [e] at sg
      exact sg
    · have e' : absNode (.Op op u v) = .op op.val u.val v.val := by simp only [absNode, if_neg e]
      rw [e']
      exact sg
  all_goals cases Result.ok_injective h

/-- **`moved_name`**: a node's name in the next epoch. -/
theorem moved_name_sound (G : Epochs f V a ps ep Ev rv hv Mv) {e i : U32} (hi : e + 1#u32 = ok i)
    (le : i.val ≤ ep.val) {sl sf : Slice (U32 × U32)} (hl : SeedOK V (Ev e.val) (rv e.val) a sl.val)
    (hf : SeedOK V (Ev e.val) (rv e.val) a sf.val) {last first : P}
    (ql : certcheck_mach.path_check.epoch_view ps e sl = ok last)
    (qf : certcheck_mach.path_check.epoch_view ps e sf = ok first) {ar a1 : Arena} {n k : U32} {work work1 : U64}
    (h : certcheck_mach.path_check.moved_name ar ps last first n work = ok (k, a1, work1))
    (ne : k ≠ ssa_sym.sym.NONE) (fr : Fr a1 a) {x : FullVal} (hx : denote (absArena a) V n.val = some x) :
    LaneRepr (Ev i.val).view (valLane x) (rv i.val k.val) x := by
  have fr0 : Fr ar a := (gt_moved_name _ h).trans fr
  unfold certcheck_mach.path_check.moved_name at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · exact absurd (congrArg Prod.fst (Result.ok_injective h)).symm ne
  rename_i hbt
  subst hbt
  have term := moves_term G hb fr0 hx
  obtain ⟨⟨k0, ar1, w1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  try change (if _ then _ else _) = _ at h
  split at h
  · cases Result.ok_injective h
    exact view_name_sound G hi le hl ql h1 ne fr term hx
  rename_i k0e
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
    exact absurd (UScalar.eq_of_val_eq (by simpa using k0e)) ne
  · exact view_name_sound G hi le hf qf h ne fr term hx

/-- A pair added to a seed that is right. -/
theorem SeedOK.put {Ew : WEnv} {ρ : Nat → BitVec 64} {v v' : alloc.vec.Vec (U32 × U32)} {n k : U32}
    (h : SeedOK V Ew ρ a v.val) (hp : certcheck_mach.memo_put v n k = ok v')
    (hn : ∀ x, denote (absArena a) V n.val = some x → LaneRepr Ew.view (valLane x) (ρ k.val) x) :
    SeedOK V Ew ρ a v'.val := fun p hm => by
  rcases BeamcProofs.CertCheck.SubstMemo.memo_put_adds hp p hm with hm | rfl
  · exact h p hm
  · exact hn

/-- Provenance of a name returned by `view_name`. -/
theorem view_name_prov (G : Epochs f V a ps ep Ev rv hv Mv) {e i : U32} (hi : e + 1#u32 = ok i) (le : i.val ≤ ep.val)
    {seed : Slice (U32 × U32)} (sd : SeedOK V (Ev e.val) (rv e.val) a seed.val) {q : P}
    (hq : certcheck_mach.path_check.epoch_view ps e seed = ok q) {ar a1 : Arena} {n k : U32} {work work1 : U64}
    (h : certcheck_mach.path_check.view_name ar ps q n work = ok (k, a1, work1)) (ne : k ≠ ssa_sym.sym.NONE)
    (fr : Fr a1 a) (term_of : ∀ x, denote (absArena a) V n.val = some x → valLane x = .Term) :
    ∃ m ∈ ps.moved.val, 0 < m.1.val ∧ m.1.val ≤ i.val ∧ m.2.2 = k ∧ NoGc ps.gc_epochs.val m.1.val i.val ∧
      ∀ x, denote (absArena a) V n.val = some x →
        valLane x = .Term ∧ FullRepr (hv (m.1.val - 1)) (rv (m.1.val - 1) m.2.1.val) x := by
  have hv1 : i.val = e.val + 1 := BeamcProofs.CertCheck.CutWalk.add1_u32 _ _ hi
  have le0 : e.val ≤ ep.val := by omega
  obtain ⟨-, -, -, -, -, -, ee, -, -⟩ := epoch_view_spec hq
  have fs := from_sound G le0 sd hq
  unfold certcheck_mach.path_check.view_name at h
  obtain ⟨alive, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w, ar1, w1⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨i', hi', h⟩ := (bind_eq_ok _ _ _).mp h
  rw [ee, hi] at hi'
  obtain rfl := Result.ok_injective hi'
  obtain ⟨k0, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
    obtain ⟨hm, wne⟩ := name_of_spec hk ne
    refine ⟨(i, w, k), hm, by dsimp only; omega, le_rfl, rfl, ⟨le_rfl, fun g _ => by dsimp only; omega⟩, fun x hx => ?_⟩
    obtain ⟨p, nv⟩ := G.pre fr
    have t := term_of x hx
    have r := laneRepr_mono (G.all e le0).vle (fs alive ha _ _ _ _ _ _ hw wne p nv x hx)
    rw [t] at r
    have eidx : i.val - 1 = e.val := by omega
    exact ⟨t, by dsimp only; rw [eidx]; exact r⟩
  · obtain ⟨⟨o, ar2, w2⟩, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨k1, hk1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    obtain ⟨hm, wne⟩ := name_of_spec hk1 ne
    refine ⟨(i, o, k), hm, by dsimp only; omega, le_rfl, rfl, ⟨le_rfl, fun g _ => by dsimp only; omega⟩, fun x hx => ?_⟩
    have t := term_of x hx
    have r := alloc_sound G le0 sd hq ho wne fr hx
    rw [t] at r
    have eidx : i.val - 1 = e.val := by omega
    exact ⟨t, by dsimp only; rw [eidx]; exact r⟩

/-- Provenance of a name returned by `moved_name`. -/
theorem moved_name_prov (G : Epochs f V a ps ep Ev rv hv Mv) {e i : U32} (hi : e + 1#u32 = ok i)
    (le : i.val ≤ ep.val) {sl sf : Slice (U32 × U32)} (hl : SeedOK V (Ev e.val) (rv e.val) a sl.val)
    (hf : SeedOK V (Ev e.val) (rv e.val) a sf.val) {last first : P}
    (ql : certcheck_mach.path_check.epoch_view ps e sl = ok last)
    (qf : certcheck_mach.path_check.epoch_view ps e sf = ok first) {ar a1 : Arena} {n k : U32} {work work1 : U64}
    (h : certcheck_mach.path_check.moved_name ar ps last first n work = ok (k, a1, work1))
    (ne : k ≠ ssa_sym.sym.NONE) (fr : Fr a1 a) :
    ∃ m ∈ ps.moved.val, 0 < m.1.val ∧ m.1.val ≤ i.val ∧ m.2.2 = k ∧ NoGc ps.gc_epochs.val m.1.val i.val ∧
      ∀ x, denote (absArena a) V n.val = some x →
        valLane x = .Term ∧ FullRepr (hv (m.1.val - 1)) (rv (m.1.val - 1) m.2.1.val) x := by
  have fr0 : Fr ar a := (gt_moved_name _ h).trans fr
  unfold certcheck_mach.path_check.moved_name at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · exact absurd (congrArg Prod.fst (Result.ok_injective h)).symm ne
  rename_i hbt
  subst hbt
  have term_of := fun x hx => moves_term G hb fr0 (x := x) hx
  obtain ⟨⟨k0, ar1, w1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  try change (if _ then _ else _) = _ at h
  split at h
  · cases Result.ok_injective h
    exact view_name_prov G hi le hl ql h1 ne fr term_of
  rename_i k0e
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
    exact absurd (UScalar.eq_of_val_eq (by simpa using k0e)) ne
  · exact view_name_prov G hi le hf qf h ne fr term_of

/-- **One epoch's look**: preserves `SeedProv` for the next epoch. -/
theorem moved_step_prov (G : Epochs f V a ps ep Ev rv hv Mv) {e i : U32} (hi : e + 1#u32 = ok i)
    (le : i.val ≤ ep.val) {m m' : certcheck_mach.path_check.Moves}
    (hf : SeedOK V (Ev e.val) (rv e.val) a m.first.val) (hl : SeedOK V (Ev e.val) (rv e.val) a m.last.val)
    {ar a1 : Arena} {nodes : Slice U32} {work work1 : U64}
    (h : certcheck_mach.path_check.moved_step ar ps m nodes e work = ok (m', a1, work1)) (fr : Fr a1 a) :
    SeedProv V a ps hv rv i.val m'.first.val ∧ SeedProv V a ps hv rv i.val m'.last.val := by
  unfold certcheck_mach.path_check.moved_step at h
  try dsimp only at h
  obtain ⟨last, ql, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨first, qf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i', hi', h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lits, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨alive, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨arL, wL, vL, vL1⟩, hloop, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  have hl' : SeedOK V (Ev e.val) (rv e.val) a (alloc.vec.Vec.deref m.last).val := by
    rw [BeamcProofs.Ssa.deref_val]; exact hl
  have hf' : SeedOK V (Ev e.val) (rv e.val) a (alloc.vec.Vec.deref m.first).val := by
    rw [BeamcProofs.Ssa.deref_val]; exact hf
  unfold certcheck_mach.path_check.moved_step_loop at hloop
  refine loop_success _
    (fun x : Arena × U64 × alloc.vec.Vec (U32 × U32) × alloc.vec.Vec (U32 × U32) × Usize => Fr x.1 a →
      SeedProv V a ps hv rv i.val x.2.2.1.val ∧ SeedProv V a ps hv rv i.val x.2.2.2.1.val)
    (fun y => Fr y.1 a → SeedProv V a ps hv rv i.val y.2.2.1.val ∧
      SeedProv V a ps hv rv i.val y.2.2.2.val) ?_ ?_ _ _ (fun _ => ⟨seedProv_nil, seedProv_nil⟩) hloop fr
  · rintro ⟨ar0, w0, v, v1, j⟩ x' inv step frN
    unfold certcheck_mach.path_check.moved_step_loop.body at step
    try dsimp only at step inv
    split at step
    swap
    · cases Result.ok_injective step
    obtain ⟨n, -, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨⟨k, arN, wN⟩, hk, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨⟨ar2, w2, v2, v3⟩, hc, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨j', -, step⟩ := (bind_eq_ok _ _ _).mp step
    cases Result.ok_injective step
    try dsimp only at frN ⊢
    try dsimp only at hc
    split at hc
    · rename_i kne
      have kne' : k ≠ ssa_sym.sym.NONE := by simpa using kne
      obtain ⟨v4, h4, hc⟩ := (bind_eq_ok _ _ _).mp hc
      obtain ⟨i2, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
      obtain ⟨⟨i3, ar3, w3⟩, hw, hc⟩ := (bind_eq_ok _ _ _).mp hc
      obtain ⟨v5, h5, hc⟩ := (bind_eq_ok _ _ _).mp hc
      cases Result.ok_injective hc
      have frK : Fr arN a := (BeamcProofs.RouteB.Checker.ArenaFrame.gt_wexpand_from _ hw).trans frN
      obtain ⟨s1, s2⟩ := inv ((gt_moved_name _ hk).trans frK)
      have right := moved_name_prov G hi le hl' hf' ql qf hk kne' frK
      refine ⟨s1.put h4 right, ?_⟩
      split at h5
      · exact s2.put h5 right
      · cases Result.ok_injective h5; exact s2
    · cases Result.ok_injective hc
      exact inv ((gt_moved_name _ hk).trans frN)
  · rintro ⟨ar0, w0, v, v1, j⟩ y inv step
    unfold certcheck_mach.path_check.moved_step_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨n, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨k, arN, wN⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ar2, w2, v2, v3⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j', -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · cases Result.ok_injective step; exact inv

/-! ## The epochs in turn -/

theorem moved_start_le {e : U32} (h : certcheck_mach.path_check.moved_start ps ep = ok e) :
    e.val ≤ ep.val ∧ ∀ j : U32, e.val < j.val → j.val ≤ ep.val →
      certcheck_mach.path_check.has_moved ps j = ok true ∨ j ∉ ps.gc_epochs.val := by
  unfold certcheck_mach.path_check.moved_start certcheck_mach.path_check.moved_start_loop at h
  refine loop_success _
    (fun x : U32 => x.val ≤ ep.val ∧ ∀ j : U32, x.val < j.val → j.val ≤ ep.val →
      certcheck_mach.path_check.has_moved ps j = ok true ∨ j ∉ ps.gc_epochs.val)
    (fun y : U32 => y.val ≤ ep.val ∧ ∀ j : U32, y.val < j.val → j.val ≤ ep.val →
      certcheck_mach.path_check.has_moved ps j = ok true ∨ j ∉ ps.gc_epochs.val)
    ?_ ?_ _ _ ⟨le_rfl, fun _ h1 h2 => by omega⟩ h
  · rintro x x' ⟨hle, hcov⟩ step
    unfold certcheck_mach.path_check.moved_start_loop.body at step
    split at step
    · obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · rename_i hbt
        subst hbt
        obtain ⟨e1, he, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        have hsub := UScalar.sub_equiv x 1#u32
        rw [he] at hsub
        simp at hsub
        refine ⟨by omega, fun j h1 h2 => ?_⟩
        by_cases hje : j.val = x.val
        · obtain rfl : j = x := UScalar.eq_of_val_eq hje
          exact step_carries_moved_spec hb
        · exact hcov j (by omega) h2
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro x y inv step
    unfold certcheck_mach.path_check.moved_start_loop.body at step
    split at step
    · obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨e1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · cases Result.ok_injective step; exact inv
    · cases Result.ok_injective step; exact inv

/-- **The names `moved_words` finds** are right where epoch `ep` opened. -/
theorem moved_words_sound (G : Epochs f V a ps ep Ev rv hv Mv) {ar a1 : Arena} {v : U32}
    {m : certcheck_mach.path_check.Moves} {work work1 : U64}
    (h : certcheck_mach.path_check.moved_words ar ps v ep work = ok (m, a1, work1)) (fr : Fr a1 a) :
    SeedOK V (Ev ep.val) (rv ep.val) a m.first.val ∧ SeedOK V (Ev ep.val) (rv ep.val) a m.last.val := by
  unfold certcheck_mach.path_check.moved_words at h
  obtain ⟨e, he, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h; exact ⟨seedOK_nil, seedOK_nil⟩
  obtain ⟨⟨b, nodes⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  try change (if _ then _ else _) = _ at h
  split at h
  swap
  · cases Result.ok_injective h; exact ⟨seedOK_nil, seedOK_nil⟩
  obtain ⟨nodes1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hele, hcov⟩ := moved_start_le he
  unfold certcheck_mach.path_check.moved_words_loop at h
  have ⟨p1, p2⟩ := loop_success _
    (fun x : Arena × U64 × certcheck_mach.path_check.Moves × U32 =>
      e.val ≤ x.2.2.2.val ∧ x.2.2.2.val ≤ ep.val ∧ (Fr x.1 a →
        SeedProv V a ps hv rv x.2.2.2.val x.2.2.1.first.val ∧
          SeedProv V a ps hv rv x.2.2.2.val x.2.2.1.last.val))
    (fun y => Fr y.2.1 a → SeedProv V a ps hv rv ep.val y.1.first.val ∧
      SeedProv V a ps hv rv ep.val y.1.last.val) ?_ ?_ _ _
    ⟨le_rfl, hele, fun _ => ⟨seedProv_nil, seedProv_nil⟩⟩ h fr
  · exact ⟨seedProv_to_ok G le_rfl p1, seedProv_to_ok G le_rfl p2⟩
  · rintro ⟨ar0, w0, m0, e0⟩ x' ⟨ge0, le0, inv⟩ step
    unfold certcheck_mach.path_check.moved_words_loop.body at step
    try dsimp only at step ge0 le0 inv
    split at step
    swap
    · cases Result.ok_injective step
    rename_i lt
    obtain ⟨e1, h1, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨bm, hbm, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨⟨ar1, w1, m1⟩, hbranch, step⟩ := (bind_eq_ok _ _ _).mp step
    cases Result.ok_injective step
    have ev : e1.val = e0.val + 1 := BeamcProofs.CertCheck.CutWalk.add1_u32 _ _ h1
    have lt' : e0.val < ep.val := lt
    have le1 : e1.val ≤ ep.val := by omega
    refine ⟨by dsimp only; omega, le1, fun frN => ?_⟩
    cases bm
    · cases Result.ok_injective hbranch
      obtain ⟨p1, p2⟩ := inv frN
      have hng : e1 ∉ ps.gc_epochs.val := by
        rcases hcov e1 (by omega) le1 with hm | hng
        · rw [hbm] at hm; exact absurd (Result.ok_injective hm) (by decide)
        · exact hng
      exact ⟨p1.noGc_step h1 hng, p2.noGc_step h1 hng⟩
    · obtain ⟨⟨m2, ar2, w2⟩, hs, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
      cases Result.ok_injective hbranch
      obtain ⟨pf, pl⟩ := inv ((gt_moved_step _ hs).trans frN)
      exact moved_step_prov G h1 le1 (seedProv_to_ok G (by omega) pf) (seedProv_to_ok G (by omega) pl) hs frN
  · rintro ⟨ar0, w0, m0, e0⟩ y ⟨ge0, le0, inv⟩ step
    unfold certcheck_mach.path_check.moved_words_loop.body at step
    try dsimp only at step ge0 le0 inv
    split at step
    · obtain ⟨e1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨bm, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ar1, w1, m1⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i ge
      cases Result.ok_injective step
      have ge' : ¬ e0.val < ep.val := ge
      have ee : e0.val = ep.val := by omega
      rw [ee] at inv
      exact inv

/-- **`view_is`** accepts a word that represents the value where the epoch ended. -/
theorem view_is_sound (G : Epochs f V a ps ep Ev rv hv Mv) {seed : Slice (U32 × U32)}
    (sd : SeedOK V (Ev ep.val) (rv ep.val) a seed.val) {ar a1 : Arena} {v got : U32} {work work1 : U64}
    (h : certcheck_mach.path_check.view_is ar ps seed v ep got work = ok (true, a1, work1))
    (ne : got ≠ ssa_sym.sym.NONE) (fr : Fr a1 a) {x : FullVal} (hx : denote (absArena a) V v.val = some x) :
    LaneRepr (hv ep.val) (valLane x) (rv ep.val got.val) x := by
  unfold certcheck_mach.path_check.view_is at h
  obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨-, -, -, -, -, -, ee, -, -⟩ := epoch_view_spec hq
  obtain ⟨alive, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w, ar1, w1⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  try change (if _ then _ else _) = _ at h
  split at h
  · rename_i e
    cases Result.ok_injective h
    subst e
    obtain ⟨p, nv⟩ := G.pre fr
    rw [← ee] at ha hw
    exact laneRepr_mono (G.all ep le_rfl).vle (from_sound G le_rfl sd hq alive ha _ _ _ _ _ _ hw ne p nv x hx)
  · obtain ⟨⟨o, ar2, w2⟩, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, decide_eq_true_eq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact alloc_sound G le_rfl sd hq ho ne fr hx

/-- **An accepted `moved_by_name` finds a word of the value.** -/
theorem moved_by_name_sound (G : Epochs f V a ps ep Ev rv hv Mv) {ar a1 : Arena} {v got : U32} {work work1 : U64}
    (h : certcheck_mach.path_check.moved_by_name ar ps v ep got work = ok (true, a1, work1))
    (gne : got ≠ ssa_sym.sym.NONE) (fr : Fr a1 a) {x : FullVal} (hx : denote (absArena a) V v.val = some x) :
    LaneRepr (hv ep.val) (valLane x) (rv ep.val got.val) x := by
  unfold certcheck_mach.path_check.moved_by_name at h
  obtain ⟨⟨m, ar1, w1⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨b1, ar2, w2⟩, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at hv1 h
  try change (if _ then _ else _) = _ at h
  have fr2 : Fr ar2 a := by
    split at h
    · cases Result.ok_injective h; exact fr
    · obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · cases Result.ok_injective h
      · exact (gt_view_is _ h).trans fr
  obtain ⟨sf, sl⟩ := moved_words_sound G hm ((gt_view_is _ hv1).trans fr2)
  split at h
  · rename_i hb
    subst hb
    exact view_is_sound G (by rw [BeamcProofs.Ssa.deref_val]; exact sl) hv1 gne fr2 hx
  · obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · cases Result.ok_injective h
    · exact view_is_sound G (by rw [BeamcProofs.Ssa.deref_val]; exact sf) h gne fr hx

/-- **An accepted `word_carried` finds a word of the value**: one it had since the last collection
(BIFCMP-EPOCH-CARRY). -/
theorem word_carried_sound (G : Epochs f V a ps ep Ev rv hv Mv) {ar a1 : Arena} {v got : U32} {work work1 : U64}
    (h : certcheck_mach.path_check.word_carried ar ps v ep got work = ok (true, a1, work1))
    (gne : got ≠ ssa_sym.sym.NONE) (fr : Fr a1 a) {x : FullVal} (hx : denote (absArena a) V v.val = some x) :
    LaneRepr (hv ep.val) (valLane x) (rv ep.val got.val) x := by
  unfold certcheck_mach.path_check.word_carried at h
  obtain ⟨alive, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨now, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨floor, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold certcheck_mach.path_check.word_carried_loop at h
  refine loop_success _ (fun s : Arena × U64 × U32 => floor.val ≤ s.2.2.val)
    (fun r : Bool × Arena × U64 => r.1 = true → Fr r.2.1 a →
      LaneRepr (hv ep.val) (valLane x) (rv ep.val got.val) x) ?_ ?_ (ar, work, floor)
    (true, a1, work1) (show floor.val ≤ floor.val from le_rfl) h rfl fr
  · rintro ⟨ar0, w0, y⟩ x' inv step
    unfold certcheck_mach.path_check.word_carried_loop.body at step
    try dsimp only at step inv
    split at step
    swap
    · cases Result.ok_injective step
    obtain ⟨⟨w, ar2, w2⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
    try dsimp only at step
    change (if _ then _ else _) = _ at step
    split at step
    · cases Result.ok_injective step
    obtain ⟨y1, hy, step⟩ := (bind_eq_ok _ _ _).mp step
    cases Result.ok_injective step
    have := BeamcProofs.CertCheck.CutWalk.add1_u32 _ _ hy
    simp only
    omega
  · rintro ⟨ar0, w0, y⟩ r inv step
    unfold certcheck_mach.path_check.word_carried_loop.body at step
    try dsimp only at step inv
    split at step
    swap
    · cases Result.ok_injective step
      exact fun h => absurd h Bool.false_ne_true
    rename_i hlt
    obtain ⟨⟨w, ar2, w2⟩, hw, step⟩ := (bind_eq_ok _ _ _).mp step
    try dsimp only at step
    change (if _ then _ else _) = _ at step
    split at step
    swap
    · obtain ⟨y1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    rename_i e
    cases Result.ok_injective step
    subst e
    intro _ fr2
    obtain ⟨p, nv⟩ := G.pre fr2
    have hlt' : y.val < ep.val := hlt
    exact (G.all ep le_rfl).carry now alive hn ha y
      (BeamcProofs.RouteB.Cut.Word.noGc_of_floor hf inv hlt'.le) _ _ _ _ _ _ hw gne p nv x hx

/-- **An accepted `moved_is` finds a word of the value** (MOVED-OK). -/
theorem moved_is_sound (G : Epochs f V a ps ep Ev rv hv Mv) : MovedIsSound V (rv ep.val) a ps ep (hv ep.val) := by
  intro ar a1 v got work work1 h fr x hx
  obtain ⟨vne, gne, -⟩ := moved_is_leaf h
  unfold certcheck_mach.path_check.moved_is at h
  rw [if_neg vne, if_neg gne] at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  obtain ⟨⟨b1, ar1, w1⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  change (if _ then _ else _) = _ at h
  split at h
  · rename_i hb
    subst hb
    cases Result.ok_injective h
    exact moved_by_name_sound G hm gne fr hx
  · exact word_carried_sound G h gne fr hx

end Look

/-! ## From what the walk knows -/

/-- **The epochs a look at the end of `ep` reads**, from what the walk knows of the closed ones (`PastVal`) and `ep`'s
own valuation. -/
theorem epochs_of {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} {a : Arena} {q : P} {mv : List (U32 × U32 × U32)}
    {ep : U32} {npin : Nat → Option (BitVec 64)} {v hvc : HeapView} (h : PastVal f V a q mv ep npin v)
    (nov : a.overflow = false) (bd : (absArena a).length < NONE) (small : a.nodes.val.length ≤ 4294967295) {E : WEnv}
    {ρ : Nat → BitVec 64} {M : BeamcProofs.Sim.Memory} (hE : EpochAt f V a q ep E ρ hvc M) (le : v.Le E.view)
    (pins : ∀ x w, npin x = some w → ρ x = w) (sub : ∀ m ∈ q.moved.val, m.1.val ≤ ep.val → m ∈ mv) :
    ∃ Ev rv hv Mv, Epochs f V a q ep Ev rv hv Mv ∧ rv ep.val = ρ ∧ hv ep.val = hvc := by
  obtain ⟨Ev, rv, hv, Mv, hP, hm⟩ := h
  refine ⟨fun n => if n = ep.val then E else Ev n, fun n => if n = ep.val then ρ else rv n,
    fun n => if n = ep.val then hvc else hv n, fun n => if n = ep.val then M else Mv n,
    ⟨nov, bd, small, fun e he => ?_, fun m hmem h0 hle x hx => ?_, fun m hmem h0 e hme he ng x hx => ?_⟩,
    by simp only [if_true], by simp only [if_true]⟩
  · by_cases hx : e.val = ep.val
    · obtain rfl : e = ep := UScalar.eq_of_val_eq hx
      simp only [if_true]
      exact hE
    · simp only [if_neg hx]
      exact hP e (by omega)
  · have hm0 := sub m hmem hle
    have n1 : ¬ m.1.val - 1 = ep.val := by omega
    simp only [if_neg n1] at hx
    by_cases hc1 : m.1.val = ep.val
    · obtain ⟨b, hb, r⟩ := (hm m hm0 h0).2.2 hle ⟨by omega, fun _ _ => by omega⟩
      simp only [if_pos hc1]
      rw [pins _ _ hb]
      exact FullRepr.mono le (r x hx)
    · simp only [if_neg hc1]
      exact (hm m hm0 h0).1 (by omega) x hx
  · have hm0 := sub m hmem (by omega)
    have n1 : ¬ m.1.val - 1 = ep.val := by omega
    simp only [if_neg n1] at hx
    by_cases hec : e = ep.val
    · subst hec
      obtain ⟨b, hb, r⟩ := (hm m hm0 h0).2.2 (by omega) ng
      simp only [if_true]
      rw [pins _ _ hb]
      exact FullRepr.mono le (r x hx)
    · simp only [if_neg hec]
      exact (hm m hm0 h0).2.1 e hme (by omega) ng x hx

/-- **`MovedIsSound`** from the same. -/
theorem movedIsSound_of {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} {a : Arena} {q : P}
    {mv : List (U32 × U32 × U32)} {ep : U32} {npin : Nat → Option (BitVec 64)} {v hvc : HeapView}
    (h : PastVal f V a q mv ep npin v) (nov : a.overflow = false) (bd : (absArena a).length < NONE)
    (small : a.nodes.val.length ≤ 4294967295) {E : WEnv} {ρ : Nat → BitVec 64} {M : BeamcProofs.Sim.Memory}
    (hE : EpochAt f V a q ep E ρ hvc M) (le : v.Le E.view) (pins : ∀ x w, npin x = some w → ρ x = w)
    (sub : ∀ m ∈ q.moved.val, m.1.val ≤ ep.val → m ∈ mv) : MovedIsSound V ρ a q ep hvc := by
  obtain ⟨Ev, rv, hv, Mv, G, e1, e2⟩ := epochs_of h nov bd small hE le pins sub
  have r := moved_is_sound G
  rw [e1, e2] at r
  exact r

end BeamcProofs.CertCheck.MovedWords

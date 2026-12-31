import BeamcProofs.RouteB.Checker.EndLoc
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Ssa.VerifyCommon

/-!
# The contract checks at a cut's end, one location at a time (CUT-P-ENDS; LV)

At an `Edge` end `path` runs `end_loc` over the end cut's contract. `EndLocs` is that run read off the extracted loop:
for each location the node it holds and how that is its meaning's word (`EndLoc.end_loc_run`), that a named value is bound or
readable (`BoundOrReadable`, CUT-NAMED-DEFINED), and that the locations of one value were compared with one node (`wd`,
CUT-ONE-WORD). The rest of the proof reads `EndLocs` only, not the loop. Consumer: `EndReady.EdgeCheck`, for the run
clause of `CutContract` at a path's last step.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.EndLocs

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.RouteB.Checker
open BeamcProofs.SsaSym.Ext (envOf cast_usize_val none_val)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev MachLoc := BeamcCore.Opt.certfmt.MachLoc
abbrev LocMeaning := BeamcCore.Opt.certfmt.LocMeaning

/-! ## The two checks on a named value -/

/-- Value `u` has a node the walk bound, or is readable (CUT-NAMED-DEFINED, `bound_or_readable`). -/
def BoundOrReadable (ps : certcheck_mach.path_check.P) (u : Nat) : Prop :=
  (∃ i, (envOf ps)[u]? = some i ∧ i ≠ BeamcProofs.SsaSym.NONE) ∨ ps.readable.val[u]? = some true

/-- **`end_named` accepting a value**: it is bound or readable. -/
theorem end_named_val {ps : certcheck_mach.path_check.P} {lane : U8} {u : U32}
    (h : certcheck_mach.path_check.end_named ps (.Val lane (.Val u)) = ok true) : BoundOrReadable ps u.val := by
  unfold certcheck_mach.path_check.end_named at h
  dsimp only at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have iv : i.val = u.val := cast_usize_val hi
  unfold certcheck_mach.path_check.bound_or_readable at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ln, rfl⟩ := vidx_ok _ _ _ hn
  split at h
  · rename_i hne
    refine .inl ⟨(ps.env.val[i.val]'ln).val, by simp [envOf, ← iv, List.getElem?_eq_getElem ln], fun e => ?_⟩
    rw [bne_iff_ne] at hne
    exact hne (UScalar.eq_of_val_eq (by rw [e, none_val]))
  · obtain ⟨lr, hr⟩ := vidx_ok _ _ _ h
    exact .inr (by rw [← iv, List.getElem?_eq_getElem lr, ← hr])

/-- **`held_word`**: the word recorded for `u`, or `NONE` when none is. -/
theorem held_word_spec {held : Slice (U32 × U32)} {u w : U32}
    (h : certcheck_mach.path_check.held_word held u = ok w) :
    (w ≠ ssa_sym.sym.NONE → (u, w) ∈ held.val) ∧
      (w = ssa_sym.sym.NONE → ∀ p ∈ held.val, p.1 = u → p.2 = ssa_sym.sym.NONE) := by
  unfold certcheck_mach.path_check.held_word certcheck_mach.path_check.held_word_loop at h
  refine loop_success _
    (fun x => (x.1 ≠ ssa_sym.sym.NONE → (u, x.1) ∈ held.val) ∧
      (x.1 = ssa_sym.sym.NONE → ∀ p ∈ held.val.take x.2.val, p.1 = u → p.2 = ssa_sym.sym.NONE))
    (fun y => (y ≠ ssa_sym.sym.NONE → (u, y) ∈ held.val) ∧
      (y = ssa_sym.sym.NONE → ∀ p ∈ held.val, p.1 = u → p.2 = ssa_sym.sym.NONE)) ?_ ?_
    (ssa_sym.sym.NONE, 0#usize) _ ⟨fun h => absurd rfl h, fun _ p hp => by simp at hp⟩ h
  · rintro ⟨out, i⟩ ⟨out', i'⟩ ⟨-, inv⟩ step
    unfold certcheck_mach.path_check.held_word_loop.body at step
    dsimp only at step inv ⊢
    split at step
    swap
    · cases Result.ok_injective step
    split at step
    swap
    · cases Result.ok_injective step
    rename_i hout
    obtain ⟨⟨k, v⟩, hp, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨hl, hp'⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hp
    obtain ⟨o, ho, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
    have hi2' := BeamcProofs.Ssa.add1_ok _ _ hi2
    have hmem : (k, v) ∈ held.val := hp' ▸ List.getElem_mem hl
    by_cases hk : k = u
    · subst hk
      rw [if_pos rfl] at ho
      obtain rfl := Result.ok_injective ho
      refine ⟨fun _ => hmem, fun hv p hm he => ?_⟩
      rw [hi2', List.take_add_one, List.getElem?_eq_getElem hl, ← hp'] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact inv hout p hm he
      · obtain rfl : p = (k, v) := by simpa using hm
        exact hv
    · rw [if_neg hk] at ho
      obtain rfl := Result.ok_injective ho
      refine ⟨fun hne => absurd hout hne, fun _ p hm he => ?_⟩
      rw [hi2', List.take_add_one, List.getElem?_eq_getElem hl, ← hp'] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact inv hout p hm he
      · obtain rfl : p = (k, v) := by simpa using hm
        exact absurd he hk
  · rintro ⟨out, i⟩ y ⟨inv1, inv2⟩ step
    unfold certcheck_mach.path_check.held_word_loop.body at step
    dsimp only at step inv1 inv2
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · rename_i hout
        cases Result.ok_injective step
        exact ⟨inv1, fun h => absurd h hout⟩
    · rename_i hi
      cases Result.ok_injective step
      refine ⟨inv1, fun h p hm => inv2 h p ?_⟩
      have hle : held.val.length ≤ i.val := by
        have h' : ¬ i.val < (Slice.len held).val := hi
        simpa using h'
      rwa [List.take_of_length_le hle]

/-- The list `one_word` keeps: each value once per word, and no `NONE`. -/
def HeldOk (held : alloc.vec.Vec (U32 × U32)) : Prop :=
  (∀ p ∈ held.val, p.2 ≠ ssa_sym.sym.NONE) ∧ ∀ p ∈ held.val, ∀ q ∈ held.val, p.1 = q.1 → p.2 = q.2

/-- The word `wd` gives each value is the one the list records. -/
def HeldBy (wd : U32 → U32) (held : alloc.vec.Vec (U32 × U32)) : Prop := ∀ p ∈ held.val, wd p.1 = p.2

/-- **`one_word` accepting a location**: the list stays functional and only grows, and it records the location's node
for the value it names. -/
theorem one_word_run {held held' : alloc.vec.Vec (U32 × U32)} {m : LocMeaning} {got : U32} (ok1 : HeldOk held)
    (ne : got ≠ ssa_sym.sym.NONE)
    (h : certcheck_mach.path_check.one_word held m got = ok (opt_verify.VALID, held')) :
    HeldOk held' ∧ (∀ p ∈ held.val, p ∈ held'.val) ∧ ∀ lane u, m = .Val lane (.Val u) → (u, got) ∈ held'.val := by
  unfold certcheck_mach.path_check.one_word at h
  cases m with
  | EntryWord r =>
    cases Result.ok_injective h
    exact ⟨ok1, fun _ h => h, fun _ _ h => by cases h⟩
  | Val lane ve =>
    cases ve
    case Val u =>
      dsimp only at h
      obtain ⟨w, hw, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨some1, none1⟩ := held_word_spec hw
      rw [BeamcProofs.Ssa.deref_val] at some1 none1
      split at h
      · rename_i hn
        obtain ⟨held1, hp, h⟩ := (bind_eq_ok _ _ _).mp h
        cases Result.ok_injective h
        have e := BeamcProofs.Ssa.push_ok _ _ _ hp
        have noKey : ∀ p ∈ held.val, p.1 ≠ u := fun p hm he => ok1.1 p hm (none1 hn p hm he)
        have cases1 : ∀ p ∈ held'.val, p ∈ held.val ∨ p = (u, got) := fun p hm => by
          rw [e] at hm
          simpa using hm
        refine ⟨⟨fun p hm => ?_, fun p hm q hq he => ?_⟩, fun p hm => by rw [e]; simp [hm], ?_⟩
        · rcases cases1 p hm with hm | rfl
          · exact ok1.1 p hm
          · exact ne
        · rcases cases1 p hm with hm | rfl <;> rcases cases1 q hq with hq | rfl
          · exact ok1.2 p hm q hq he
          · exact absurd he (noKey p hm)
          · exact absurd he.symm (noKey q hq)
          · rfl
        · rintro _ u' h
          cases h
          rw [e]; simp
      · rename_i hn
        split at h
        · rename_i hg
          cases Result.ok_injective h
          refine ⟨ok1, fun _ h => h, ?_⟩
          rintro _ u' h
          cases h
          exact hg ▸ some1 hn
        · exact absurd (congrArg Prod.fst (Result.ok_injective h)).symm EndLoc.valid_ne_end''
    all_goals
      cases Result.ok_injective h
      exact ⟨ok1, fun _ h => h, fun _ _ h => by cases h⟩

/-! ## The run -/

/-- **The end checks of a contract's locations**, from arena `ar` and machine state `st` to the arena `arF`; `wd` is
the one node each named value's locations were compared with. -/
inductive EndLocs (f : BeamcCore.Opt.ssa.SsaFunction) (ps : certcheck_mach.path_check.P) (wd : U32 → U32) :
    List (MachLoc × LocMeaning) → Arena → certcheck_mach.MState → Arena → Prop
  | nil (ar st) : EndLocs f ps wd [] ar st ar
  | cons {l m ls ar ar1 ar2 arF st got}
      (named : ∀ lane u, m = .Val lane (.Val u) → BoundOrReadable ps u.val)
      (read : BeamcProofs.RouteB.Checker.EndLoc.EndRead ar st l got ar1)
      (ne : got ≠ ssa_sym.sym.NONE)
      (wanted : BeamcProofs.RouteB.Checker.EndLoc.WantRun f ps m st.epoch got ar1 ar2)
      (one : ∀ lane u, m = .Val lane (.Val u) → got = wd u)
      (rest : EndLocs f ps wd ls ar2 st arF) : EndLocs f ps wd ((l, m) :: ls) ar st arF

/-- Every value an accepted contract names is bound or readable. -/
theorem EndLocs.named_of {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P} {wd : U32 → U32}
    {locs : List (MachLoc × LocMeaning)} {ar arF : Arena} {st : certcheck_mach.MState}
    (h : EndLocs f ps wd locs ar st arF) :
    ∀ e ∈ locs, ∀ lane u, e.2 = .Val lane (.Val u) → BoundOrReadable ps u.val := by
  induction h with
  | nil => simp
  | cons named _ _ _ _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact named
    · exact ih e he

/-- The two loops of `path` that run the end checks are one. -/
theorem loop3_eq : @certcheck_mach.path_check.path_loop3 = @certcheck_mach.path_check.path_loop5 := rfl

/-- The two loops of `path` that bind the target block's parameters are one. -/
theorem loop2_eq : @certcheck_mach.path_check.path_loop2 = @certcheck_mach.path_check.path_loop4 := rfl

/-- **The accepted loop is `EndLocs`.** -/
theorem endLocs_of_loop {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P}
    {ek : BeamcCore.Opt.certfmt.ContractExt} {ar arF : Arena} {st : certcheck_mach.MState} {w wF : U64}
    (h : certcheck_mach.path_check.path_loop5 ar f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types w st.regs st.flags st.mem st.epoch st.epoch_regs st.stack_lo st.stack_hi st.terms st.unboxed st.raw
      st.tags st.sizes st.heap_reg st.heap0 st.room st.csr_homes st.mem_facts st.moved st.past st.ctx_slots st.ctx_rem_bounds ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
      ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided ps.term_res
      ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples ps.src_projs ps.src_proj_words ek (alloc.vec.Vec.new (U32 × U32)) opt_verify.VALID 0#usize =
        ok (opt_verify.VALID, arF, wF)) :
    ∃ wd, EndLocs f ps wd ek.mach_locs.val ar st arF := by
  classical
  unfold certcheck_mach.path_check.path_loop5 at h
  refine loop_success _
    (fun x => x.2.2.2.1 = opt_verify.VALID → HeldOk x.2.2.1 ∧ ∀ wd a, HeldBy wd x.2.2.1 →
      EndLocs f ps wd (ek.mach_locs.val.drop x.2.2.2.2.val) x.1 st a → EndLocs f ps wd ek.mach_locs.val ar st a)
    (fun y => y.1 = opt_verify.VALID → ∃ wd, EndLocs f ps wd ek.mach_locs.val ar st y.2.1) ?_ ?_
    (ar, w, alloc.vec.Vec.new (U32 × U32), opt_verify.VALID, 0#usize) _
    (fun _ => ⟨⟨fun p hp => by simp at hp, fun p hp => by simp at hp⟩, fun _ a _ ha => by simpa using ha⟩) h rfl
  · rintro ⟨ar1, w1, held1, code, i⟩ x' inv step
    unfold certcheck_mach.path_check.path_loop5.body at step
    dsimp only at step inv
    split at step
    swap
    · cases Result.ok_injective step
    rename_i hi
    split at step
    swap
    · cases Result.ok_injective step
    rename_i hv
    obtain ⟨⟨l, m⟩, hp, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨⟨c2, ar2, held2, w2⟩, he, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
    cases Result.ok_injective step
    dsimp only
    intro hc
    subst hc
    obtain ⟨hl, hp'⟩ := vidx_ok _ _ _ hp
    obtain ⟨hn, got, arW, h1, h2, h3, h4⟩ := EndLoc.end_loc_run he
    have hi2' := BeamcProofs.Ssa.add1_ok _ _ hi2
    obtain ⟨hok, inv⟩ := inv hv
    obtain ⟨hok2, sub, mem⟩ := one_word_run hok h2 h4
    refine ⟨hok2, fun wd a by2 ha => inv wd a (fun p hm => by2 p (sub p hm)) ?_⟩
    rw [hi2'] at ha
    rw [List.drop_eq_getElem_cons hl, ← hp']
    exact .cons (fun lane u e => end_named_val (lane := lane) (e ▸ hn)) h1 h2 h3
      (fun lane u e => (by2 _ (mem lane u e)).symm) ha
  · rintro ⟨ar1, w1, held1, code, i⟩ y inv step
    unfold certcheck_mach.path_check.path_loop5.body at step
    dsimp only at step inv
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · rename_i hv
        cases Result.ok_injective step
        exact fun h => absurd h hv
    · rename_i hi
      cases Result.ok_injective step
      intro hv
      obtain ⟨hok, inv⟩ := inv hv
      -- the word of each value is the one the list records
      refine ⟨fun u => if h : ∃ w, (u, w) ∈ held1.val then h.choose else ssa_sym.sym.NONE,
        inv _ _ (fun p hm => ?_) ?_⟩
      · have hex : ∃ w, (p.1, w) ∈ held1.val := ⟨p.2, hm⟩
        rw [dif_pos hex]
        exact hok.2 _ hex.choose_spec _ hm rfl
      · have : ek.mach_locs.val.length ≤ i.val := by
          have h' : ¬ i.val < (alloc.vec.Vec.len ek.mach_locs).val := hi
          simpa using h'
        rw [List.drop_eq_nil_of_le this]
        exact .nil _ _

end BeamcProofs.CertCheck.EndLocs

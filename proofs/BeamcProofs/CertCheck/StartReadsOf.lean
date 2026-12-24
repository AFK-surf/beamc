import BeamcProofs.CertCheck.StartCoh
import BeamcProofs.CertCheck.StartVals

/-!
# The preamble reads only the values its contract names (`StartReads`, START-NODES; LV)

`StartReads` says that every node the start state and the start literals reach has only `Val` leaves of readable
values. `startReads_of` proves it of a cut whose contract has simple meanings (`Val u` or an entry word: `locs_named`,
CUT-CONTRACT-NAMES), whose named values are values of the function, and whose invariant has no facts (`cut_format_ok`):

* `StartWords.startRun_words` lists what the preamble's state names: the contract's `Val u` and `Csr` nodes, the heap
  register's `Fresh`, and addresses that reach no value node; there are no literals;
* `mark_readable_marks`: every value the contract names is readable.

`mark_readable` skips the id `NONE`, so no named value is `NONE` (`named`): `locs_named` refuses that name.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.StartReadsOf

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds wArena)
open BeamcProofs.RouteB.Cut.Wexpand (prefix_get)
open BeamcProofs.CertCheck.BootCoh (wA lt_of_get)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.LiveWalk (Cov LitsRL RL ovf_of_grows rl_fresh rl_val)
open BeamcProofs.CertCheck.PendFreeStart (StartRead StartReads)
open BeamcProofs.CertCheck.StartCoh (Named)
open BeamcProofs.CertCheck.StartWords

variable {World : Type}

/-- **Every value the contract names is readable** (`mark_readable`), but for the id `NONE`. -/
theorem mark_readable_marks {f : BeamcCore.Opt.ssa.SsaFunction} {k : BeamcCore.Opt.certfmt.ContractExt}
    {rd0 rd : alloc.vec.Vec Bool} (hk : ∀ x ∈ k.mach_locs.val, SimpleMean x.2)
    (h0 : rd0.val.length = f.val_types.val.length) (h : certcheck_mach.path_check.mark_readable f k rd0 = ok rd) :
    ∀ (l : MachLoc) (lane : U8) (u : U32), (l, .Val lane (.Val u)) ∈ k.mach_locs.val →
      u.val < f.val_types.val.length → u ≠ ssa_sym.sym.NONE → rd.val[u.val]? = some true := by
  unfold certcheck_mach.path_check.mark_readable certcheck_mach.path_check.mark_readable_loop at h
  refine loop_success _
    (fun x => x.1 = f ∧ x.2.1.val.length = f.val_types.val.length ∧
      ∀ j, j < x.2.2.val → ∀ (l : MachLoc) (lane : U8) (u : U32),
        k.mach_locs.val[j]? = some (l, .Val lane (.Val u)) →
        u.val < f.val_types.val.length → u ≠ ssa_sym.sym.NONE → x.2.1.val[u.val]? = some true)
    (fun y => ∀ (l : MachLoc) (lane : U8) (u : U32), (l, .Val lane (.Val u)) ∈ k.mach_locs.val →
      u.val < f.val_types.val.length → u ≠ ssa_sym.sym.NONE → y.val[u.val]? = some true) ?_ ?_ _ _
    ⟨rfl, h0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩ h
  · rintro ⟨f1, rd1, i⟩ x' ⟨hf, hlen, inv⟩ step
    try dsimp only at hf hlen inv
    subst hf
    unfold certcheck_mach.path_check.mark_readable_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨l, m⟩, hp, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨f2, rd2⟩, hu, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step; subst step
      have e2 : i2.val = i.val + 1 := by
        have h1 := UScalar.add_equiv i 1#usize
        rw [hi2] at h1
        simp at h1
        omega
      obtain ⟨hl, hp'⟩ := vidx_ok _ _ _ hp
      have hat : k.mach_locs.val[i.val]? = some (l, m) := by rw [List.getElem?_eq_getElem hl, hp']
      have hin : (l, m) ∈ k.mach_locs.val := List.mem_of_getElem? hat
      -- what one location does: the length and the marks are kept, and a value it names is marked
      have one : f2 = f1 ∧ rd2.val.length = rd1.val.length ∧
          (∀ v : Nat, rd1.val[v]? = some true → rd2.val[v]? = some true) ∧
          ∀ lane u, m = .Val lane (.Val u) → u.val < f1.val_types.val.length → u ≠ ssa_sym.sym.NONE →
            rd2.val[u.val]? = some true := by
        rcases hk _ hin with ⟨lane, u, hm⟩ | ⟨reg, hm⟩ <;> (try dsimp only at hm) <;> subst hm
        · simp only [bind_ok] at hu
          split at hu
          · obtain ⟨iu, hiu, hu⟩ := (bind_eq_ok _ _ _).mp hu
            have eu : iu.val = u.val := by
              have e := Result.ok_injective hiu
              rw [← e]; scalar_tac
            obtain ⟨v3, hv3, hu⟩ := (bind_eq_ok _ _ _).mp hu
            ok_inj hu
            obtain ⟨hf2, rfl⟩ := hu
            split at hv3
            · obtain ⟨i4, hi4, hv3⟩ := (bind_eq_ok _ _ _).mp hv3
              have e4 : i4.val = u.val := by
                have e := Result.ok_injective hi4
                rw [← e]; scalar_tac
              obtain ⟨⟨old, back⟩, hmut, hv3⟩ := (bind_eq_ok _ _ _).mp hv3
              obtain ⟨hb, hset⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hmut
              have e3 : back true = v3 := Result.ok_injective hv3
              have hset : v3.val = rd1.val.set u.val true := by rw [← e3, ← e4]; exact hset true
              rw [e4] at hb
              refine ⟨hf2.symm, by rw [hset, List.length_set], fun v hv => ?_, fun lane' u' hm _ _ => ?_⟩
              · rw [hset]
                by_cases hvu : u.val = v
                · subst hvu; exact List.getElem?_set_self hb
                · rw [List.getElem?_set_ne hvu]; exact hv
              · cases hm
                rw [hset]; exact List.getElem?_set_self hb
            · rename_i hge
              ok_inj hv3; subst hv3
              refine ⟨hf2.symm, rfl, fun _ hv => hv, fun lane' u' hm hlt _ => ?_⟩
              cases hm
              exact absurd (show iu < alloc.vec.Vec.len f1.val_types by scalar_tac) hge
          · rename_i hnn
            ok_inj hu; obtain ⟨hf2, rfl⟩ := hu
            refine ⟨hf2.symm, rfl, fun _ hv => hv, fun lane' u' hm _ hne => ?_⟩
            cases hm
            exact absurd (by simpa using hne) hnn
        · try dsimp only at hu
          ok_inj hu; obtain ⟨hf2, rfl⟩ := hu
          exact ⟨hf2.symm, rfl, fun _ hv => hv, fun _ _ hm => by cases hm⟩
      obtain ⟨hf2, hlen2, keep, mark⟩ := one
      refine ⟨hf2, hlen2.trans hlen, fun j hj l' lane u hj' hlt hne => ?_⟩
      try dsimp only at hj
      rcases Nat.lt_or_ge j i.val with h1 | h1
      · exact keep _ (inv j h1 l' lane u hj' hlt hne)
      · obtain rfl : j = i.val := by omega
        rw [hat] at hj'
        have e := Option.some.inj hj'
        injection e with _ e
        exact mark lane u e hlt hne
    · ok_inj step
  · rintro ⟨f1, rd1, i⟩ y ⟨-, -, inv⟩ step
    try dsimp only at inv
    unfold certcheck_mach.path_check.mark_readable_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
    · rename_i hge
      ok_inj step; subst step
      intro l lane u hin hlt hne
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem hin
      exact inv j (by scalar_tac) l lane u (by rw [List.getElem?_eq_getElem hj, e]) hlt hne

/-- **`StartReads` of a cut** with a contract of named values and entry words, and an invariant without facts. -/
theorem startReads_of {X : CutCtx World} {c : Nat}
    (hk : ∀ hc : c < X.cert.contracts.val.length, ∀ x ∈ (X.cert.contracts.val[c]).mach_locs.val, SimpleMean x.2)
    (hfacts : ∀ hi : c < X.cert.cut.inv.val.length, (X.cert.cut.inv.val[c]).facts.val = [])
    (typed : ∀ hc : c < X.cert.contracts.val.length, ∀ v, Named (X.cert.contracts.val[c]).mach_locs.val v →
      ∃ t, X.f.val_types.val[v]? = some t)
    (named : ∀ hc : c < X.cert.contracts.val.length, ∀ v, Named (X.cert.contracts.val[c]).mach_locs.val v →
      v ≠ ssa_sym.sym.NONE.val) : StartReads X c := by
  intro ar0 w0 w1 ar3 st env rd lits h
  obtain ⟨hc, -, -, -, -, -, -, -, -, -, -, v14, -, -, -, -, -, -, -, -, -, -, -, -, h14, hrd, -⟩ := id h
  obtain ⟨es, -, -⟩ := startRun_words hc (hk hc) hfacts h
  have marks := mark_readable_marks (hk hc) (by
    rw [BeamcProofs.CertCheck.SegprodGcStub.resize_new_false h14, List.length_replicate]
    simp [alloc.vec.Vec.len]) hrd
  -- a contract location's node reaches only its own value, which is readable
  have node : ∀ {l m x}, (l, m) ∈ (X.cert.contracts.val[c]).mach_locs.val → MeanNode ar3 m x →
      RL (StartRead (alloc.vec.Vec.deref rd) ar3) ar3 x := by
    rintro l m x hin (⟨lane, u, rfl, hn⟩ | ⟨reg, rfl, hn⟩)
    · refine rl_val hn ⟨lt_of_get hn, fun z hz k hz' => ?_⟩
      rcases Relation.ReflTransGen.cases_head hz with rfl | ⟨_, ⟨_, _, _, ho, -⟩, -⟩
      · rw [hn] at hz'
        cases hz'
        obtain ⟨t, ht⟩ := typed hc u.val ⟨l, lane, u, hin, rfl⟩
        have hlt := (List.getElem?_eq_some_iff.mp ht).1
        rw [BeamcProofs.Ssa.deref_val]
        exact marks l lane u hin hlt fun e => named hc u.val ⟨l, lane, u, hin, rfl⟩ (congrArg UScalar.val e)
      · rw [hn] at ho
        rcases ho with ho | ho <;> cases ho
    · intro T g _ _ _
      exact LiveStep.reachL_leaf (wA (prefix_get g.1 hn)) rfl rfl
  have reg : ar3.overflow = false → ∀ r x, RegHolds st r x → RL (StartRead (alloc.vec.Vec.deref rd) ar3) ar3 x := by
    intro no r x hx
    rcases es.regs no r x hx with ⟨rg, m, hin, -, hn⟩ | ⟨-, k, hn⟩
    · exact node hin hn
    · exact rl_fresh hn
  refine ⟨fun x hx T g no sm wf => ?_, fun p hp => ?_⟩
  · have no3 := ovf_of_grows g no
    rcases hx with (⟨e, he, hx⟩ | ⟨e, he, hx⟩ | ⟨e, he, -⟩ | ⟨e, he, hx⟩ | ⟨t, ht, rfl⟩) | ⟨hf, -⟩
    · exact reg no3 e.1.val x ⟨e, he, rfl, hx⟩ T g no sm wf
    · obtain ⟨-, l, m, leaf, d, b, hin, -, hn, -, hr⟩ := es.mem e he
      rcases hx with rfl | rfl
      · exact fun y hy hv => ((hr T g.1 no3).2 y hy hv).elim
      · exact node hin (hn no3).1 T g no sm wf
    · rw [es.tags] at he; cases he
    · rw [es.eregs] at he
      exact reg no3 e.1.val x ⟨e, he, rfl, hx⟩ T g no sm wf
    · obtain ⟨l, lane, u, hin, -, hn⟩ := es.terms t ht
      exact node hin (.inl ⟨lane, u, rfl, hn no3⟩) T g no sm wf
    · exact absurd es.flags hf
  · rw [es.lits] at hp; cases hp

end BeamcProofs.CertCheck.StartReadsOf

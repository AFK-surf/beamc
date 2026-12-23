import BeamcProofs.RouteB.Checker.EndLoc
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Ssa.VerifyCommon

/-!
# The contract checks at a cut's end, one location at a time (CUT-P-ENDS; LV)

At an `Edge` end `path` runs `end_loc` over the end cut's contract. `EndLocs` is that run read off the extracted loop:
for each location the wanted node and the read that returned it (`EndLoc.end_loc_run`). The rest of the proof reads
`EndLocs` only, not the loop. Consumer: `EndReady.EdgeCheck`, for the run clause of `CutContract` at a path's last
step.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.EndLocs

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.RouteB.Checker

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev MachLoc := BeamcCore.Opt.certfmt.MachLoc
abbrev LocMeaning := BeamcCore.Opt.certfmt.LocMeaning

/-- **The end checks of a contract's locations**, from arena `ar` and machine state `st` to the arena `arF`. -/
inductive EndLocs (f : BeamcCore.Opt.ssa.SsaFunction) (ps : certcheck_mach.path_check.P) :
    List (MachLoc × LocMeaning) → Arena → certcheck_mach.MState → Arena → Prop
  | nil (ar st) : EndLocs f ps [] ar st ar
  | cons {l m ls ar ar1 ar2 arF st st2 w w1 want}
      (wanted : certcheck_mach.path_check.want_word ar f ps m st.epoch w = ok (want, ar1, w1))
      (ne : want ≠ ssa_sym.sym.NONE)
      (read : BeamcProofs.RouteB.Checker.EndLoc.EndRead ar1 st l want ar2 st2)
      (rest : EndLocs f ps ls ar2 st2 arF) : EndLocs f ps ((l, m) :: ls) ar st arF

/-- The two loops of `path` that run the end checks are one. -/
theorem loop3_eq : @certcheck_mach.path_check.path_loop3 = @certcheck_mach.path_check.path_loop5 := rfl

/-- The two loops of `path` that bind the target block's parameters are one. -/
theorem loop2_eq : @certcheck_mach.path_check.path_loop2 = @certcheck_mach.path_check.path_loop4 := rfl

/-- **The accepted loop is `EndLocs`.** -/
theorem endLocs_of_loop {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P}
    {ek : BeamcCore.Opt.certfmt.ContractExt} {ar arF : Arena} {st : certcheck_mach.MState} {w wF : U64}
    (h : certcheck_mach.path_check.path_loop5 ar f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types w st ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
      ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided ps.term_res
      ps.gc_epochs ps.alive ek opt_verify.VALID 0#usize = ok (opt_verify.VALID, arF, wF)) :
    EndLocs f ps ek.mach_locs.val ar st arF := by
  unfold certcheck_mach.path_check.path_loop5 at h
  refine loop_success _
    (fun x => x.2.2.2.1 = opt_verify.VALID → ∀ a, EndLocs f ps (ek.mach_locs.val.drop x.2.2.2.2.val) x.1 x.2.2.1 a →
      EndLocs f ps ek.mach_locs.val ar st a)
    (fun y => y.1 = opt_verify.VALID → EndLocs f ps ek.mach_locs.val ar st y.2.1) ?_ ?_
    (ar, w, st, opt_verify.VALID, 0#usize) _ (fun _ a ha => by simpa using ha) h rfl
  · rintro ⟨ar1, w1, st1, code, i⟩ x' inv step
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
    obtain ⟨⟨c2, ar2, st2, w2⟩, he, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
    cases Result.ok_injective step
    dsimp only
    intro hc a ha
    subst hc
    obtain ⟨hl, hp'⟩ := vidx_ok _ _ _ hp
    obtain ⟨want, arW, wW, h1, h2, h3⟩ := EndLoc.end_loc_run he
    have hi2' : i2.val = i.val + 1 := by
      have := UScalar.add_equiv i 1#usize
      rw [hi2] at this; simp at this; simpa using this.2.1
    rw [hi2'] at ha
    refine inv hv a ?_
    rw [List.drop_eq_getElem_cons hl, ← hp']
    exact .cons h1 h2 h3 ha
  · rintro ⟨ar1, w1, st1, code, i⟩ y inv step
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
      refine inv hv _ ?_
      have : ek.mach_locs.val.length ≤ i.val := by
        have h' : ¬ i.val < (alloc.vec.Vec.len ek.mach_locs).val := hi
        simpa using h'
      rw [List.drop_eq_nil_of_le this]
      exact .nil _ _

end BeamcProofs.CertCheck.EndLocs

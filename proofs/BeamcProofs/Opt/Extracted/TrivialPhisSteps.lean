import BeamcProofs.Opt.Extracted.RewriteSubst
import BeamcProofs.Opt.FullPassSound.Dce.IncomingEdges

/-
  Lightweight iteration decomposition and frame preservation for
  `opt.rewrite.eliminate_trivial_phis`.

  Kept separate from `TrivialPhis.lean` (which imports `ForwardStage` and
  `DceStage`) so lower-layer modules such as `Licm.Production` and
  `UnboxScalarSequence` can reference `Step`, `Steps`, and `production_steps`
  without creating an import cycle.
-/

namespace BeamcProofs.Opt.Extracted.TrivialPhis

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.Dce (IncomingEdges)
open BeamcProofs.Ssa (bind_eq_ok)

/-- One non-trivial iteration (`changed > 0`) of `opt.rewrite.eliminate_trivial_phis`. -/
structure Step (f : ssa.SsaFunction) (fx : opt.facts.Facts) (fi : Usize)
    (out : ssa.SsaFunction) where
  g : opt.cfg.Cfg
  defs : alloc.vec.Vec opt.cfg.DefSite
  edges : IncomingEdges
  preds : alloc.vec.Vec U32
  subst0 : alloc.vec.Vec ssa.ValId
  subst1 : alloc.vec.Vec ssa.ValId
  changed : U32
  mid : ssa.SsaFunction
  resolved : Slice ssa.ValId
  built : opt.cfg.build f = ok g
  defSites : opt.cfg.def_sites f = ok defs
  inEdges : opt.rewrite.in_edges f = ok edges
  predCounts : opt.rewrite.pred_counts f = ok preds
  idSubst : opt.rewrite.identity_subst f.val_types.len = ok subst0
  scanned : opt.rewrite.eliminate_trivial_phis_loop0_loop0
    f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types f.blocks f.val_types
    fx fi g defs edges preds subst0 0#u32 1#usize = ok (subst1, changed)
  changedPos : changed > 0#u32
  applied : opt.rewrite.apply_subst f subst1.slice = ok (mid, resolved)
  dced : opt.rewrite.dce mid = ok out

/-- Zero or more non-trivial iterations of `opt.rewrite.eliminate_trivial_phis`. -/
inductive Steps (fx : opt.facts.Facts) (fi : Usize) : ssa.SsaFunction → ssa.SsaFunction → Prop where
  | refl (f : ssa.SsaFunction) : Steps fx fi f f
  | step {f mid out : ssa.SsaFunction} (first : Step f fx fi mid) (rest : Steps fx fi mid out) :
      Steps fx fi f out

theorem Steps.trans {fx : opt.facts.Facts} {fi : Usize} {a b c : ssa.SsaFunction}
    (ab : Steps fx fi a b) (bc : Steps fx fi b c) : Steps fx fi a c := by
  induction ab with
  | refl _ => exact bc
  | step first _ ih => exact .step first (ih bc)

/-- Every successful run of `opt.rewrite.eliminate_trivial_phis` decomposes into `Steps`. -/
theorem production_steps {f out : ssa.SsaFunction} {fx : opt.facts.Facts} {fi : Usize} {n : U32}
    (run : opt.rewrite.eliminate_trivial_phis f fx fi = ok (n, out)) :
    Steps fx fi f out := by
  unfold opt.rewrite.eliminate_trivial_phis opt.rewrite.eliminate_trivial_phis_loop0 at run
  refine Extracted.loop_partial _
    (fun (st : ssa.SsaFunction × U32 × I32 × Bool) => Steps fx fi f st.1)
    (fun (res : U32 × ssa.SsaFunction) => Steps fx fi f res.2) ?_ _ (.refl f) _ run
  rintro ⟨cur, total, iter, progress⟩ prior
  constructor
  · intro res done
    change opt.rewrite.eliminate_trivial_phis_loop0.body fx fi cur total iter progress = ok (.done res) at done
    unfold opt.rewrite.eliminate_trivial_phis_loop0.body at done
    split at done
    · split at done
      · rw [bind_eq_ok] at done; obtain ⟨_, _, done⟩ := done
        rw [bind_eq_ok] at done; obtain ⟨_, _, done⟩ := done
        rw [bind_eq_ok] at done; obtain ⟨_, _, done⟩ := done
        rw [bind_eq_ok] at done; obtain ⟨_, _, done⟩ := done
        rw [bind_eq_ok] at done; obtain ⟨_, _, done⟩ := done
        rw [bind_eq_ok] at done; obtain ⟨_, _, done⟩ := done
        rw [bind_eq_ok] at done; obtain ⟨⟨_, changed⟩, _, done⟩ := done
        change (if changed > 0#u32 then _ else _) = _ at done
        split at done
        · simp only [lift, alloc.vec.Vec.deref_mut, bind_ok] at done
          change Std.bind (opt.rewrite.apply_subst _ _) _ = _ at done
          rw [bind_eq_ok] at done; obtain ⟨⟨_, _⟩, _, done⟩ := done
          change Std.bind (opt.rewrite.dce _) _ = _ at done
          rw [bind_eq_ok] at done; obtain ⟨_, _, done⟩ := done
          rw [bind_eq_ok] at done; obtain ⟨_, _, done⟩ := done
          cases Result.ok_injective done
        · cases Result.ok_injective done
      · cases Result.ok_injective done; exact prior
    · cases Result.ok_injective done; exact prior
  · rintro ⟨nextFn, nextTotal, nextIter, nextProg⟩ step
    change opt.rewrite.eliminate_trivial_phis_loop0.body fx fi cur total iter progress =
      ok (.cont (nextFn, nextTotal, nextIter, nextProg)) at step
    unfold opt.rewrite.eliminate_trivial_phis_loop0.body at step
    split at step
    swap
    · cases Result.ok_injective step
    split at step
    swap
    · cases Result.ok_injective step
    rw [bind_eq_ok] at step; obtain ⟨iter1, _, step⟩ := step
    rw [bind_eq_ok] at step; obtain ⟨g, built, step⟩ := step
    rw [bind_eq_ok] at step; obtain ⟨defs, defSites, step⟩ := step
    rw [bind_eq_ok] at step; obtain ⟨edges, inEdges, step⟩ := step
    rw [bind_eq_ok] at step; obtain ⟨preds, predCounts, step⟩ := step
    rw [bind_eq_ok] at step; obtain ⟨subst0, idSubst, step⟩ := step
    rw [bind_eq_ok] at step; obtain ⟨⟨subst1, changed⟩, scanned, step⟩ := step
    change (if changed > 0#u32 then _ else _) = _ at step
    split at step
    · rename_i pos
      simp only [lift, alloc.vec.Vec.deref_mut, bind_ok] at step
      change Std.bind (opt.rewrite.apply_subst cur subst1.slice) _ = _ at step
      rw [bind_eq_ok] at step; obtain ⟨⟨mid, resolved⟩, applied, step⟩ := step
      change Std.bind (opt.rewrite.dce mid) _ = _ at step
      rw [bind_eq_ok] at step; obtain ⟨f2, dced, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨total1, _, step⟩ := step
      cases (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).1
      exact prior.trans (.step ⟨g, defs, edges, preds, subst0, subst1, changed, mid, resolved,
        built, defSites, inEdges, predCounts, idSubst, scanned, pos, applied, dced⟩ (.refl nextFn))
    · cases (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).1
      exact prior

theorem Step.frame {f out : ssa.SsaFunction} {fx : opt.facts.Facts} {fi : Usize}
    (s : Step f fx fi out) :
    { out with blocks := f.blocks } = f := by
  have h1 := (RewriteSubst.apply_subst_rows s.applied).2.1
  have hdced := s.dced
  unfold opt.rewrite.dce at hdced
  rw [bind_eq_ok] at hdced; obtain ⟨_, _, hdced⟩ := hdced
  rw [bind_eq_ok] at hdced; obtain ⟨_, _, hdced⟩ := hdced
  rw [bind_eq_ok] at hdced; obtain ⟨_, _, hdced⟩ := hdced
  rw [bind_eq_ok] at hdced; obtain ⟨_, _, hdced⟩ := hdced
  rw [bind_eq_ok] at hdced; obtain ⟨⟨_, _, _⟩, _, hdced⟩ := hdced
  change Std.bind (opt.rewrite.dce_loop1 _ _ _ _) _ = _ at hdced
  rw [bind_eq_ok] at hdced; obtain ⟨⟨_, _⟩, _, hdced⟩ := hdced
  change Std.bind (opt.rewrite.dce_loop2 _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ = _ at hdced
  rw [bind_eq_ok] at hdced; obtain ⟨_, _, hdced⟩ := hdced
  rw [bind_eq_ok] at hdced; obtain ⟨_, _, hdced⟩ := hdced
  rw [bind_eq_ok] at hdced; obtain ⟨_, _, hdced⟩ := hdced
  have h2 : { out with blocks := s.mid.blocks } = s.mid :=
    congrArg (fun g => { g with blocks := s.mid.blocks }) (Result.ok_injective hdced).symm
  exact (congrArg (fun g => { g with blocks := f.blocks }) h2).trans
    (congrArg (fun g => { g with blocks := f.blocks }) h1)

theorem Steps.frame {f out : ssa.SsaFunction} {fx : opt.facts.Facts} {fi : Usize}
    (steps : Steps fx fi f out) :
    { out with blocks := f.blocks } = f := by
  induction steps with
  | refl _ => rfl
  | @step f0 _ _ first _ ih =>
    exact (congrArg (fun g => { g with blocks := f0.blocks }) ih).trans first.frame

end BeamcProofs.Opt.Extracted.TrivialPhis

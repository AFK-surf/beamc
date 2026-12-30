import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.Extracted.SpecLoop

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)

/-- Each header is read from the initial loop table, but the attempt runs
on the program left by the preceding header. A late rejection can keep
its preheader edit even when it returns no resume function. -/
structure Attempt (fi : Usize) (headers : alloc.vec.Vec U32) (index : Nat)
    (before after : ssa.SsaProgram) (created finished : List Usize) where
  header : U32
  selected : headers.val[index]? = some header
  initialFacts : opt.facts.Facts
  finalFacts : opt.facts.Facts
  worker : Option Usize
  rewritten : opt.spec.spec_one before fi initialFacts (UScalar.cast .Usize header) = ok (worker, after, finalFacts)
  ids : finished = created ++ worker.toList

private theorem attempt (fi : Usize) (loops : opt.cfg.Loops) {p q : ssa.SsaProgram}
    {facts updated : opt.facts.Facts} {created finished : alloc.vec.Vec Usize} {i j : Usize}
    (run : opt.spec.spec_loops_loop.body fi loops p facts created i = ok (.cont (q, updated, finished, j))) :
    j.val = i.val + 1 ∧ Nonempty (Attempt fi loops.headers i.val p q created.val finished.val) := by
  simp only [opt.spec.spec_loops_loop.body, lift, bind_ok] at run
  split at run
  · obtain ⟨header, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, indexed⟩ := vidx_ok _ _ _ read
    have selected := (List.getElem?_eq_getElem inside).trans (congrArg some indexed.symm)
    obtain ⟨⟨createdId, _, _⟩, rewritten, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, record, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    refine ⟨add1_ok _ _ inc, ⟨header, selected, facts, updated, createdId, rewritten, ?_⟩⟩
    cases createdId with
    | none => cases Result.ok_injective record; simp
    | some id => exact push_ok _ _ _ record
  · cases Result.ok_injective run

inductive Sequence (fi : Usize) (headers : alloc.vec.Vec U32) (source : ssa.SsaProgram) :
    Nat → ssa.SsaProgram → List Usize → Prop where
  | initial : Sequence fi headers source 0 source []
  | advance {i : Nat} {p q : ssa.SsaProgram} {ids ids' : List Usize} :
      Sequence fi headers source i p ids → Attempt fi headers i p q ids ids' →
      Sequence fi headers source (i + 1) q ids'

private theorem scan {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts} {fi : Usize}
    {loops : opt.cfg.Loops} {created : alloc.vec.Vec Usize}
    (run : opt.spec.spec_loops_loop p fi facts (alloc.vec.Vec.new Usize) loops 0#usize = ok (created, q, updated)) :
    Sequence fi loops.headers p loops.headers.val.length q created.val := by
  unfold opt.spec.spec_loops_loop at run
  refine loop_partial _ (fun (cur, _, ids, i) =>
      i.val ≤ loops.headers.val.length ∧ Sequence fi loops.headers p i.val cur ids.val)
    (fun (ids, cur, _) => Sequence fi loops.headers p loops.headers.val.length cur ids.val)
    ?_ _ ⟨Nat.zero_le _, .initial⟩ _ run
  rintro ⟨cur, known, ids, i⟩ ⟨within, prior⟩
  constructor
  · intro out stop
    simp only [opt.spec.spec_loops_loop.body, lift, bind_ok] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i beyond
      cases Result.ok_injective stop
      have complete : i.val = loops.headers.val.length := le_antisymm within (by simpa using beyond)
      exact complete ▸ prior
  · rintro ⟨_, _, _, j⟩ step
    obtain ⟨advanced, ⟨action⟩⟩ := attempt fi loops step
    have inside : i.val < loops.headers.val.length := by
      by_contra! beyond
      have stop : ¬ i < loops.headers.len := by simpa using beyond
      simp [opt.spec.spec_loops_loop.body, stop] at step
    exact ⟨by omega, advanced.symm ▸ .advance prior action⟩

/-- The actual function exclusion and NIF checks either return the original
program or run every attempt from the precomputed natural loop table. -/
theorem production_sequence {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {fi : Usize} {excluded : opt.util.BitSet} {created : alloc.vec.Vec Usize}
    (run : opt.spec.spec_loops p fi facts excluded = ok (created, q, updated)) :
    (q = p ∧ created.val = []) ∨
      ∃ (original : ssa.SsaFunction) (g : opt.cfg.Cfg) (loops : opt.cfg.Loops),
        p.functions.val[fi.val]? = some original ∧ opt.callgraph.is_nif_stub original = ok false ∧
        opt.cfg.build original = ok g ∧ opt.cfg.natural_loops original g = ok loops ∧
        Sequence fi loops.headers p loops.headers.val.length q created.val := by
  simp only [opt.spec.spec_loops] at run
  obtain ⟨skip, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases skip <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
  case true => cases Result.ok_injective run; exact .inl ⟨rfl, rfl⟩
  case false =>
    obtain ⟨original, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨nif, checked, run⟩ := (bind_eq_ok _ _ _).mp run
    cases nif <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
    · obtain ⟨g, graph, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨loops, natural, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨inside, indexed⟩ := vidx_ok _ _ _ read
      exact .inr ⟨original, g, loops,
        (List.getElem?_eq_getElem inside).trans (congrArg some indexed.symm), checked, graph, natural, scan run⟩
    · cases Result.ok_injective run
      exact .inl ⟨rfl, rfl⟩

end BeamcProofs.Opt.Extracted.SpecLoop

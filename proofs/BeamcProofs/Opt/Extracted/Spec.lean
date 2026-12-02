import BeamcCore.Opt.Funs

namespace BeamcProofs.Opt.Extracted.Spec

open Aeneas Aeneas.Std Result BeamcCore.Opt

/-- A loop header at the function entry is rejected before the pass changes
the program or its facts. -/
theorem spec_one_rejects_entry (p : ssa.SsaProgram) (fi : Usize) (fx : opt.facts.Facts) :
    opt.spec.spec_one p fi fx 0#usize = ok (none, p, fx) := by
  simp only [opt.spec.spec_one, ite_true]

/-- An excluded function never reaches the CFG or rewrite stages of the
production speculation pass. -/
theorem spec_loops_excluded {p : ssa.SsaProgram} {fx : opt.facts.Facts}
    {fi : Usize} {excluded : opt.util.BitSet}
    (skip : opt.util.BitSet.contains excluded fi = ok true) :
    opt.spec.spec_loops p fi fx excluded = ok (alloc.vec.Vec.new Usize, p, fx) := by
  simp [opt.spec.spec_loops, skip, bind_ok]

/-- NIF stubs are left untouched by the production speculation pass. -/
theorem spec_loops_nif_stub {p : ssa.SsaProgram} {fx : opt.facts.Facts}
    {fi : Usize} {excluded : opt.util.BitSet} {f : ssa.SsaFunction}
    (eligible : opt.util.BitSet.contains excluded fi = ok false)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
      p.functions fi = ok f)
    (stub : opt.callgraph.is_nif_stub f = ok true) :
    opt.spec.spec_loops p fi fx excluded = ok (alloc.vec.Vec.new Usize, p, fx) := by
  simp [opt.spec.spec_loops, eligible, read, stub, bind_ok]

/-- When production loop discovery finds no headers, the counted unroller
returns zero and leaves the original function intact. -/
theorem unroll_counted_no_headers {f : ssa.SsaFunction} {g : opt.cfg.Cfg}
    {loops : opt.cfg.Loops} {defs : alloc.vec.Vec opt.cfg.DefSite}
    (cfg : opt.cfg.build f = ok g)
    (natural : opt.cfg.natural_loops f g = ok loops)
    (sites : opt.cfg.def_sites f = ok defs)
    (empty : ¬ (0#usize < alloc.vec.Vec.len loops.headers)) :
    opt.spec.unroll_counted f = ok (0#u32, f) := by
  have scan : opt.spec.unroll_counted_loop0 f loops defs
      (alloc.vec.Vec.new opt.spec.Counted) 0#usize = ok (alloc.vec.Vec.new _) := by
    unfold opt.spec.unroll_counted_loop0
    rw [loop.eq_1]
    simp only [opt.spec.unroll_counted_loop0.body, empty, ite_false, bind_ok]
  have applyNone : opt.spec.unroll_counted_loop1 f
      (alloc.vec.Vec.new opt.spec.Counted) 0#usize = ok f := by
    have emptyVec : ¬ ((0#usize) <
        alloc.vec.Vec.len (alloc.vec.Vec.new opt.spec.Counted)) := by decide
    unfold opt.spec.unroll_counted_loop1
    rw [loop.eq_1]
    simp only [opt.spec.unroll_counted_loop1.body, emptyVec, ite_false, bind_ok]
  have zeroCast :
      UScalar.cast .U32 (alloc.vec.Vec.len (alloc.vec.Vec.new opt.spec.Counted)) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    simp [UScalar.cast_val_eq]
  simp only [opt.spec.unroll_counted, cfg, natural, sites, scan, applyNone, zeroCast, lift, bind_ok]

end BeamcProofs.Opt.Extracted.Spec

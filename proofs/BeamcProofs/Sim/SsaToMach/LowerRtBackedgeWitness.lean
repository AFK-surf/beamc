import BeamcProofs.Sim.SsaToMach.LowerRtBackedge

namespace BeamcProofs.Sim.SsaToMach.CycleReductions

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Ssa (pp spec_iff_ok cast_usize)
open BeamcProofs.Spec
open beamc_core

private def vec (xs : List α) (size : xs.length ≤ Usize.max) : alloc.vec.Vec α :=
  alloc.vec.Vec.from xs size

private def inputHeader : ssa.SsaBlock :=
  ⟨0#u32, alloc.vec.Vec.new _, alloc.vec.Vec.new _, .Jump 1#u32 (alloc.vec.Vec.new _)⟩

def header : ssa.SsaBlock :=
  { inputHeader with instrs := vec [.RedsCheck 1#u32] (by change 1 ≤ Usize.max; scalar_tac) }

def latch : ssa.SsaBlock :=
  ⟨1#u32, alloc.vec.Vec.new _, alloc.vec.Vec.new _, .Jump 0#u32 (alloc.vec.Vec.new _)⟩

def fixture : ssa.SsaFunction :=
  ⟨0#u32, 0#u32, 0#u32, 0#u16, .Boxed, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
    vec [header, latch] (by change 2 ≤ Usize.max; scalar_tac), alloc.vec.Vec.new _⟩

private def fixtureEdges : lower_rt.EdgeList :=
  ⟨vec [0#u32, 1#u32] (by change 2 ≤ Usize.max; scalar_tac),
    vec [1#u32, 0#u32] (by change 2 ≤ Usize.max; scalar_tac),
    vec [1#u32, 0#u32] (by change 2 ≤ Usize.max; scalar_tac)⟩

private theorem fixture_hoisted : Nonempty (HoistedBackedge fixture 1#u32) := by
  obtain ⟨out, placed, contents⟩ := LowerRtPlacement.hoist_reds_rows inputHeader 1#u32
    (by change 0 < Usize.max; scalar_tac)
  have same : out = header.instrs := by
    apply alloc.vec.Vec.ext
    rw [contents]
    rfl
  rw [same] at placed
  exact ⟨⟨0#u32, 1#u32, by decide, by decide, by decide, inputHeader, placed, rfl, rfl, rfl, rfl⟩⟩

private def counters (xs : List U32) (size : xs.length ≤ Usize.max := by scalar_tac) :
    alloc.vec.Vec U32 := vec xs size

private theorem append_vec (v : alloc.vec.Vec α) (value : α) (next : alloc.vec.Vec α)
    (contents : next.val = v.val ++ [value]) (space : v.val.length < Usize.max) :
    v.push value = ok next := by
  obtain ⟨out, pushed, rows⟩ := (spec_iff_ok _ _).mp (alloc.vec.Vec.push_spec v value space)
  have same : out = next := by
    apply alloc.vec.Vec.ext
    exact rows.trans contents.symm
  exact same ▸ pushed

private theorem next_cursor (i j : Usize) (successor : j.val = i.val + 1) (space : i.val < Usize.max) :
    i + 1#usize = ok j := by
  obtain ⟨next, advanced, val⟩ := (spec_iff_ok _ _).mp
    (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
  have same : next = j := UScalar.eq_of_val_eq (by simpa [successor] using val)
  exact same ▸ advanced

private theorem cursor01 : (0#usize : Usize) + 1#usize = ok 1#usize :=
  next_cursor _ _ rfl (by change 0 < Usize.max; scalar_tac)

private theorem cursor12 : (1#usize : Usize) + 1#usize = ok 2#usize :=
  next_cursor _ _ rfl (by change 1 < Usize.max; scalar_tac)

private def firstChecks : alloc.vec.Vec U32 := counters [0#u32, core.num.U32.MAX]

private theorem fixture_first :
    lower_rt.checked_first_reds fixture = ok (.Ok firstChecks) := by
  have firstHeader : lower_rt.first_reds_check header = ok 0#u32 := by
    unfold lower_rt.first_reds_check lower_rt.first_reds_check_loop
    rw [loop.eq_1]
    have step : lower_rt.first_reds_check_loop.body header 0#usize core.num.U32.MAX =
        ok (cont (1#usize, 0#u32)) := by
      have found : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
          header.instrs 0#usize = ok (.RedsCheck 1#u32) := rfl
      simp only [lower_rt.first_reds_check_loop.body, show 0#usize < header.instrs.len by decide,
        ite_true, found, bind_ok, show 0#u32 < 1#u32 by decide, cursor01]
      congr
      exact UScalar.eq_of_val_eq (by simp)
    simp only [step, bind_ok]
    rw [loop.eq_1]
    have last : lower_rt.first_reds_check_loop.body header 1#usize 0#u32 = ok (done 0#u32) := by
      simp only [lower_rt.first_reds_check_loop.body, show ¬ 1#usize < header.instrs.len by decide, ite_false]
    simp only [last, bind_ok]
  have firstLatch : lower_rt.first_reds_check latch = ok core.num.U32.MAX := by
    unfold lower_rt.first_reds_check lower_rt.first_reds_check_loop
    rw [loop.eq_1]
    simp only [lower_rt.first_reds_check_loop.body, show ¬ 0#usize < latch.instrs.len by decide, ite_false, bind_ok]
  have limit : (UScalar.cast .Usize core.num.U32.MAX).val = U32.max := by
    rw [cast_usize]
    simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
  have headerFits : ¬ header.instrs.len > UScalar.cast .Usize core.num.U32.MAX := by
    change ¬ (UScalar.cast .Usize core.num.U32.MAX).val < 1
    rw [limit]
    scalar_tac
  have latchFits : ¬ latch.instrs.len > UScalar.cast .Usize core.num.U32.MAX := by
    change ¬ (UScalar.cast .Usize core.num.U32.MAX).val < 0
    omega
  unfold lower_rt.checked_first_reds lower_rt.checked_first_reds_loop
  rw [loop.eq_1]
  have atHeader : lower_rt.checked_first_reds_loop.body fixture (alloc.vec.Vec.new _) 0#usize =
      ok (cont (counters [0#u32], 1#usize)) := by
    have row : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        fixture.blocks 0#usize = ok header := by rfl
    simp only [lower_rt.checked_first_reds_loop.body, row, firstHeader,
      show 0#usize < fixture.blocks.len by decide, ite_true, bind_ok, lift, headerFits, ite_false]
    rw [append_vec _ _ (counters [0#u32]) rfl (by change 0 < Usize.max; scalar_tac), bind_ok, cursor01, bind_ok]
  simp only [atHeader, bind_ok]
  rw [loop.eq_1]
  have atLatch : lower_rt.checked_first_reds_loop.body fixture (counters [0#u32]) 1#usize =
      ok (cont (counters [0#u32, core.num.U32.MAX], 2#usize)) := by
    have row : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        fixture.blocks 1#usize = ok latch := by rfl
    simp only [lower_rt.checked_first_reds_loop.body, row, firstLatch,
      show 1#usize < fixture.blocks.len by decide, ite_true, bind_ok, lift, latchFits, ite_false]
    rw [append_vec _ _ (counters [0#u32, core.num.U32.MAX]) rfl (by change 1 < Usize.max; scalar_tac), bind_ok, cursor12, bind_ok]
  simp only [atLatch, bind_ok]
  rw [loop.eq_1]
  simp only [lower_rt.checked_first_reds_loop.body,
    show ¬ 2#usize < fixture.blocks.len by decide, ite_false, bind_ok]
  rfl

private def zeros : alloc.vec.Vec U32 := counters [0#u32, 0#u32]
private def emptyStarts : alloc.vec.Vec U32 := counters [0#u32, 0#u32, 0#u32]
private def indegree : alloc.vec.Vec U32 := counters [1#u32, 0#u32]
private def starts : alloc.vec.Vec U32 := counters [0#u32, 0#u32, 1#u32]
private def adjacency : alloc.vec.Vec U32 := counters [0#u32]
private def skipCharged : alloc.vec.Vec Bool := vec [false] (by change 1 ≤ Usize.max; scalar_tac)
private def kept : alloc.vec.Vec Bool := vec [false, true] (by change 2 ≤ Usize.max; scalar_tac)

private theorem taken01 : (0#u32 : U32) + 1#u32 = ok 1#u32 := by
  obtain ⟨out, advanced, val⟩ := (spec_iff_ok _ _).mp
    (U32.add_spec (x := 0#u32) (y := 1#u32) (by scalar_tac))
  have same : out = 1#u32 := UScalar.eq_of_val_eq (by simpa using val)
  exact same ▸ advanced

private theorem plusZero (x : U32) : x + 0#u32 = ok x := by
  obtain ⟨out, advanced, val⟩ := (spec_iff_ok _ _).mp
    (U32.add_spec (x := x) (y := 0#u32) (by scalar_tac))
  have same : out = x := UScalar.eq_of_val_eq (by simpa using val)
  exact same ▸ advanced

private theorem subtractOne : (1#u32 : U32) - 1#u32 = ok 0#u32 := by
  obtain ⟨out, advanced, val⟩ := (spec_iff_ok _ _).mp
    (U32.sub_spec (x := 1#u32) (y := 1#u32) (by scalar_tac))
  have same : out = 0#u32 := UScalar.eq_of_val_eq (by simpa using val)
  exact same ▸ advanced

private theorem read_vec (v : alloc.vec.Vec α) (i : Usize) (x : α) (row : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x :=
  Sim.vec_index_at v i x row

private theorem edit_vec (v : alloc.vec.Vec α) (i : Usize) (x : α) (row : v.val[i.val]? = some x) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, v.set i) := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, ← alloc.vec.Vec.index_slice_index]
  change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i) _ = _
  rw [read_vec v i x row, bind_ok]

private theorem castWide (u : U32) (i : Usize) (same : u.val = i.val) : UScalar.cast .Usize u = i :=
  UScalar.eq_of_val_eq ((BeamcProofs.Ssa.cast_usize u).trans same)

private theorem castNarrow (i : Usize) (u : U32) (same : i.val = u.val) : UScalar.cast .U32 i = u := by
  apply UScalar.eq_of_val_eq
  simp [same]

private theorem zero_resize (n : Usize) (out : alloc.vec.Vec U32)
    (rows : out.val = List.replicate n.val 0#u32) :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new _) n 0#u32 = ok out := by
  obtain ⟨actual, resized, contents⟩ := (spec_iff_ok _ _).mp
    (alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32) n 0#u32 rfl)
  have same : actual = out := by
    apply alloc.vec.Vec.ext
    rw [contents, rows]
    simp [alloc.vec.Vec.new, List.resize]
  exact same ▸ resized

private theorem twoClassified :
    lower_rt.verify_cycle_reductions_loop0 firstChecks fixtureEdges zeros
      emptyStarts (alloc.vec.Vec.new _) 0#usize =
      ok (fixtureEdges.from, fixtureEdges.to, indegree, starts, kept) := by
  have step1 : lower_rt.verify_cycle_reductions_loop0.body firstChecks fixtureEdges zeros
      emptyStarts (alloc.vec.Vec.new _) 0#usize = ok (cont (zeros, emptyStarts, skipCharged, 1#usize)) := by
    simp only [lower_rt.verify_cycle_reductions_loop0.body,
      show 0#usize < fixtureEdges.from.len by decide, ite_true, lift, bind_ok,
      read_vec fixtureEdges.from 0#usize 0#u32 rfl, castWide 0#u32 0#usize rfl,
      read_vec firstChecks 0#usize 0#u32 rfl, read_vec fixtureEdges.exit 0#usize 1#u32 rfl,
      show 0#u32 < 1#u32 by decide, not_true_eq_false, cursor01]
    change Std.bind ((alloc.vec.Vec.new Bool).push false)
      (fun k => ok (cont (zeros, emptyStarts, k, 1#usize))) = _
    rw [append_vec (alloc.vec.Vec.new _) false skipCharged rfl (by change 0 < Usize.max; scalar_tac), bind_ok]
  have step2 : lower_rt.verify_cycle_reductions_loop0.body firstChecks fixtureEdges zeros
      emptyStarts skipCharged 1#usize = ok (cont (indegree, starts, kept, 2#usize)) := by
    simp only [lower_rt.verify_cycle_reductions_loop0.body,
      show 1#usize < fixtureEdges.from.len by decide, ite_true, lift, bind_ok,
      read_vec fixtureEdges.from 1#usize 1#u32 rfl, castWide 1#u32 1#usize rfl,
      read_vec firstChecks 1#usize core.num.U32.MAX rfl, read_vec fixtureEdges.exit 1#usize 0#u32 rfl,
      show ¬ core.num.U32.MAX < 0#u32 by decide, ite_false, not_false_eq_true, cursor12,
      read_vec fixtureEdges.to 1#usize 0#u32 rfl, castWide 0#u32 0#usize rfl,
      edit_vec zeros 0#usize 0#u32 rfl, edit_vec emptyStarts 2#usize 0#u32 rfl]
    change Std.bind (skipCharged.push true) (fun keep =>
      Std.bind (Std.bind ((0#u32 : U32) + 1#u32) (fun n =>
        Std.bind ((0#u32 : U32) + 1#u32) (fun m =>
          ok (zeros.set 0#usize n, emptyStarts.set 2#usize m))))
        (fun state => ok (cont (state.1, state.2, keep, 2#usize)))) = _
    rw [append_vec skipCharged true kept rfl (by change 1 < Usize.max; scalar_tac)]
    simp only [bind_ok, taken01]
    rfl
  unfold lower_rt.verify_cycle_reductions_loop0
  rw [loop.eq_1]
  simp only [step1, bind_ok]
  rw [loop.eq_1]
  simp only [step2, bind_ok]
  rw [loop.eq_1]
  simp only [lower_rt.verify_cycle_reductions_loop0.body,
    show ¬ 2#usize < fixtureEdges.from.len by decide, ite_false, bind_ok]

private theorem twoOffsets : lower_rt.verify_cycle_reductions_loop1 2#usize starts 0#usize = ok starts := by
  have update (i j : Usize) (inside : i < 2#usize)
      (advance : i + 1#usize = ok j) (previous : starts.val[i.val]? = some 0#u32)
      (n : U32) (next : starts.val[j.val]? = some n) (stable : starts.set j n = starts) :
      lower_rt.verify_cycle_reductions_loop1.body 2#usize starts i = ok (cont (starts, j)) := by
    simp only [lower_rt.verify_cycle_reductions_loop1.body, inside, ite_true, bind_ok,
      read_vec starts i 0#u32 previous, advance, edit_vec starts j n next]
    change Std.bind (n + 0#u32) (fun n' => ok (cont (starts.set j n', j))) = _
    rw [plusZero, bind_ok, stable]
  have at0 := update 0#usize 1#usize (by decide) cursor01 rfl 0#u32 rfl rfl
  have at1 := update 1#usize 2#usize (by decide) cursor12 rfl 1#u32 rfl rfl
  unfold lower_rt.verify_cycle_reductions_loop1
  rw [loop.eq_1]
  simp only [at0, bind_ok]
  rw [loop.eq_1]
  simp only [at1, bind_ok]
  rw [loop.eq_1]
  simp only [lower_rt.verify_cycle_reductions_loop1.body,
    show ¬ (2#usize : Usize) < 2#usize by decide, ite_false, bind_ok]

private theorem adjacency_filled :
    lower_rt.verify_cycle_reductions_loop2 fixtureEdges.from fixtureEdges.to starts kept 0#usize zeros adjacency =
      ok adjacency := by
  let filled := counters [0#u32, 1#u32]
  have skip : lower_rt.verify_cycle_reductions_loop2.body fixtureEdges.from fixtureEdges.to starts kept
      0#usize zeros adjacency = ok (cont (1#usize, zeros, adjacency)) := by
    simp only [lower_rt.verify_cycle_reductions_loop2.body,
      show 0#usize < fixtureEdges.from.len by decide, ite_true, bind_ok,
      read_vec kept 0#usize false rfl, Bool.false_eq_true, ite_false, cursor01]
    rfl
  have fill : lower_rt.verify_cycle_reductions_loop2.body fixtureEdges.from fixtureEdges.to starts kept
      1#usize zeros adjacency = ok (cont (2#usize, filled, adjacency)) := by
    simp only [lower_rt.verify_cycle_reductions_loop2.body,
      show 1#usize < fixtureEdges.from.len by decide, ite_true, lift, bind_ok,
      read_vec kept 1#usize true rfl, read_vec fixtureEdges.from 1#usize 1#u32 rfl,
      castWide 1#u32 1#usize rfl, read_vec fixtureEdges.to 1#usize 0#u32 rfl,
      read_vec starts 1#usize 0#u32 rfl, read_vec zeros 1#usize 0#u32 rfl,
      plusZero, castWide 0#u32 0#usize rfl, edit_vec adjacency 0#usize 0#u32 rfl,
      edit_vec zeros 1#usize 0#u32 rfl, cursor12]
    change Std.bind (Std.bind ((0#u32 : U32) + 1#u32)
      (fun n => ok (zeros.set 1#usize n, adjacency.set 0#usize 0#u32)))
      (fun state => ok (cont (2#usize, state.1, state.2))) = _
    simp only [taken01, bind_ok]
    rfl
  unfold lower_rt.verify_cycle_reductions_loop2
  rw [loop.eq_1]
  simp only [skip, bind_ok]
  rw [loop.eq_1]
  simp only [fill, bind_ok]
  rw [loop.eq_1]
  simp only [lower_rt.verify_cycle_reductions_loop2.body,
    show ¬ 2#usize < fixtureEdges.from.len by decide, ite_false, bind_ok]

private def ready : alloc.vec.Vec U32 := counters [1#u32]
private def ordered : alloc.vec.Vec U32 := counters [1#u32, 0#u32]

private theorem queue_seeded :
    lower_rt.verify_cycle_reductions_loop3 2#usize indegree (alloc.vec.Vec.new _) 0#usize = ok ready := by
  have at0 : lower_rt.verify_cycle_reductions_loop3.body 2#usize indegree (alloc.vec.Vec.new _) 0#usize =
      ok (cont (alloc.vec.Vec.new _, 1#usize)) := by
    simp only [lower_rt.verify_cycle_reductions_loop3.body, show (0#usize : Usize) < 2#usize by decide,
      ite_true, ite_false, bind_ok, read_vec indegree 0#usize 1#u32 rfl,
      show (1#u32 : U32) ≠ 0#u32 by decide, cursor01]
  have at1 : lower_rt.verify_cycle_reductions_loop3.body 2#usize indegree (alloc.vec.Vec.new _) 1#usize =
      ok (cont (ready, 2#usize)) := by
    simp only [lower_rt.verify_cycle_reductions_loop3.body, show (1#usize : Usize) < 2#usize by decide,
      ite_true, lift, bind_ok, read_vec indegree 1#usize 0#u32 rfl, castNarrow 1#usize 1#u32 rfl,
      append_vec (alloc.vec.Vec.new _) 1#u32 ready rfl (by change 0 < Usize.max; scalar_tac), cursor12]
  unfold lower_rt.verify_cycle_reductions_loop3
  rw [loop.eq_1]
  simp only [at0, bind_ok]
  rw [loop.eq_1]
  simp only [at1, bind_ok]
  rw [loop.eq_1]
  simp only [lower_rt.verify_cycle_reductions_loop3.body,
    show ¬ (2#usize : Usize) < 2#usize by decide, ite_false, bind_ok]

private theorem consume_edge :
    lower_rt.verify_cycle_reductions_loop4_loop0 indegree starts adjacency ready 1#usize 0#usize =
      ok (zeros, ordered) := by
  have added : lower_rt.verify_cycle_reductions_loop4_loop0.body starts adjacency 1#usize indegree ready 0#usize =
      ok (cont (zeros, ordered, 1#usize)) := by
    have reset : indegree.set 0#usize 0#u32 = zeros := rfl
    simp only [lower_rt.verify_cycle_reductions_loop4_loop0.body, cursor12, lift, bind_ok,
      read_vec starts 2#usize 1#u32 rfl, castWide 1#u32 1#usize rfl,
      show (0#usize : Usize) < 1#usize by decide, ite_true, read_vec adjacency 0#usize 0#u32 rfl,
      castWide 0#u32 0#usize rfl, edit_vec indegree 0#usize 1#u32 rfl]
    change Std.bind ((1#u32 : U32) - 1#u32) (fun n =>
      let degree := indegree.set 0#usize n
      Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) degree 0#usize) (fun value =>
        Std.bind (if value = 0#u32 then ready.push (UScalar.cast .U32 0#usize) else ok ready) (fun queue =>
          Std.bind ((0#usize : Usize) + 1#usize) (fun next => ok (cont (degree, queue, next)))))) = _
    simp only [subtractOne, bind_ok, reset, read_vec zeros 0#usize 0#u32 rfl, ite_true,
      castNarrow 0#usize 0#u32 rfl,
      append_vec ready 0#u32 ordered rfl (by change 1 < Usize.max; scalar_tac), cursor01]
  unfold lower_rt.verify_cycle_reductions_loop4_loop0
  rw [loop.eq_1]
  simp only [added, bind_ok]
  rw [loop.eq_1]
  simp only [lower_rt.verify_cycle_reductions_loop4_loop0.body, cursor12, lift, bind_ok,
    read_vec starts 2#usize 1#u32 rfl, castWide 1#u32 1#usize rfl,
    show ¬ (1#usize : Usize) < 1#usize by decide, ite_false]

private theorem no_edge :
    lower_rt.verify_cycle_reductions_loop4_loop0 zeros starts adjacency ordered 0#usize 0#usize =
      ok (zeros, ordered) := by
  unfold lower_rt.verify_cycle_reductions_loop4_loop0
  rw [loop.eq_1]
  simp only [lower_rt.verify_cycle_reductions_loop4_loop0.body, cursor01, lift, bind_ok,
    read_vec starts 1#usize 0#u32 rfl, castWide 0#u32 0#usize rfl,
    show ¬ (0#usize : Usize) < 0#usize by decide, ite_false]

private theorem queue_drained :
    lower_rt.verify_cycle_reductions_loop4 indegree starts adjacency ready 0#usize = ok ordered := by
  have at0 : lower_rt.verify_cycle_reductions_loop4.body starts adjacency indegree ready 0#usize =
      ok (cont (zeros, ordered, 1#usize)) := by
    simp only [lower_rt.verify_cycle_reductions_loop4.body, show 0#usize < ready.len by decide,
      ite_true, lift, bind_ok, read_vec ready 0#usize 1#u32 rfl, castWide 1#u32 1#usize rfl,
      cursor01, read_vec starts 1#usize 0#u32 rfl, castWide 0#u32 0#usize rfl, consume_edge]
    rfl
  have at1 : lower_rt.verify_cycle_reductions_loop4.body starts adjacency zeros ordered 1#usize =
      ok (cont (zeros, ordered, 2#usize)) := by
    simp only [lower_rt.verify_cycle_reductions_loop4.body, show 1#usize < ordered.len by decide,
      ite_true, lift, bind_ok, read_vec ordered 1#usize 0#u32 rfl, castWide 0#u32 0#usize rfl,
      cursor12, read_vec starts 0#usize 0#u32 rfl, no_edge]
    rfl
  unfold lower_rt.verify_cycle_reductions_loop4
  rw [loop.eq_1]
  simp only [at0, bind_ok]
  rw [loop.eq_1]
  simp only [at1, bind_ok]
  rw [loop.eq_1]
  simp only [lower_rt.verify_cycle_reductions_loop4.body,
    show ¬ 2#usize < ordered.len by decide, ite_false, bind_ok]

private def emptyEdges : lower_rt.EdgeList :=
  ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

private def headerEdges : lower_rt.EdgeList :=
  ⟨counters [0#u32], counters [1#u32], counters [1#u32]⟩

private theorem collect_jump {block : ssa.SsaBlock} {b : Usize} {src position target : U32}
    {e out : lower_rt.EdgeList}
    (source : UScalar.cast .U32 b = src) (exit : UScalar.cast .U32 block.instrs.len = position)
    (jump : block.term = .Jump target (alloc.vec.Vec.new _))
    (noSides : lower_rt.collect_block_edges_loop0 block b e 0#usize = ok (block.instrs, block.term, e))
    (fromColumn : e.from.val ++ [src] = out.from.val)
    (toColumn : e.to.val ++ [target] = out.to.val)
    (exitColumn : e.exit.val ++ [position] = out.exit.val)
    (fromSpace : e.from.val.length < Usize.max)
    (toSpace : e.to.val.length < Usize.max)
    (exitSpace : e.exit.val.length < Usize.max) :
    lower_rt.collect_block_edges block b e = ok out := by
  let targets := counters [target]
  have destinations : BeamcCore.Opt.lower_rt.term_succs block.term (alloc.vec.Vec.new _) = ok targets := by
    rw [jump, BeamcCore.Opt.lower_rt.term_succs]
    exact append_vec _ target targets rfl (by change 0 < Usize.max; scalar_tac)
  simp only [lower_rt.collect_block_edges, noSides, bind_ok]
  change Std.bind (BeamcCore.Opt.lower_rt.term_succs block.term (alloc.vec.Vec.new _))
    (fun succs => lower_rt.collect_block_edges_loop1 block.instrs b e succs 0#usize) = _
  rw [destinations, bind_ok]
  unfold lower_rt.collect_block_edges_loop1
  rw [loop.eq_1]
  have atTarget : lower_rt.collect_block_edges_loop1.body block.instrs b targets e 0#usize =
      ok (cont (out, 1#usize)) := by
    have below : (0#usize : Usize) < targets.len := by change (0 : Nat) < 1; omega
    simp only [lower_rt.collect_block_edges_loop1.body, below, ite_true, lift, source, exit, bind_ok,
      read_vec targets 0#usize target rfl, append_vec _ src out.from fromColumn.symm fromSpace,
      append_vec _ target out.to toColumn.symm toSpace, append_vec _ position out.exit exitColumn.symm exitSpace, cursor01]
  simp only [atTarget, bind_ok]
  rw [loop.eq_1]
  simp only [lower_rt.collect_block_edges_loop1.body, show ¬ 1#usize < targets.len by change ¬ (1 : Nat) < 1; omega, ite_false, bind_ok]

private theorem fixture_collected : lower_rt.collect_edges fixture = ok fixtureEdges := by
  have headerNoSides : lower_rt.collect_block_edges_loop0 header 0#usize emptyEdges 0#usize =
      ok (header.instrs, header.term, emptyEdges) := by
    unfold lower_rt.collect_block_edges_loop0
    rw [loop.eq_1]
    have first : lower_rt.collect_block_edges_loop0.body header 0#usize emptyEdges 0#usize =
        ok (cont (emptyEdges, 1#usize)) := by
      simp only [lower_rt.collect_block_edges_loop0.body, show 0#usize < header.instrs.len by decide,
        ite_true, read_vec header.instrs 0#usize (.RedsCheck 1#u32) rfl, bind_ok,
        BeamcCore.Opt.lower_rt.instr_side_exit, cursor01]
    simp only [first, bind_ok]
    rw [loop.eq_1]
    simp only [lower_rt.collect_block_edges_loop0.body, show ¬ 1#usize < header.instrs.len by decide,
      ite_false, bind_ok]
  have latchNoSides : lower_rt.collect_block_edges_loop0 latch 1#usize headerEdges 0#usize =
      ok (latch.instrs, latch.term, headerEdges) := by
    unfold lower_rt.collect_block_edges_loop0
    rw [loop.eq_1]
    simp only [lower_rt.collect_block_edges_loop0.body, show ¬ 0#usize < latch.instrs.len by decide,
      ite_false, bind_ok]
  have atHeader : lower_rt.collect_edges_loop.body fixture emptyEdges 0#usize =
      ok (cont (headerEdges, 1#usize)) := by
    have collected := collect_jump (out := headerEdges) (castNarrow 0#usize 0#u32 rfl)
      (castNarrow header.instrs.len 1#u32 rfl) rfl headerNoSides
      rfl rfl rfl (by change 0 < Usize.max; scalar_tac) (by change 0 < Usize.max; scalar_tac)
      (by change 0 < Usize.max; scalar_tac)
    simp only [lower_rt.collect_edges_loop.body, show 0#usize < fixture.blocks.len by decide,
      ite_true, read_vec fixture.blocks 0#usize header rfl, bind_ok, collected, cursor01]
  have atLatch : lower_rt.collect_edges_loop.body fixture headerEdges 1#usize =
      ok (cont (fixtureEdges, 2#usize)) := by
    have collected := collect_jump (out := fixtureEdges) (castNarrow 1#usize 1#u32 rfl)
      (castNarrow latch.instrs.len 0#u32 rfl) rfl latchNoSides
      rfl rfl rfl (by change 1 < Usize.max; scalar_tac) (by change 1 < Usize.max; scalar_tac)
      (by change 1 < Usize.max; scalar_tac)
    simp only [lower_rt.collect_edges_loop.body, show 1#usize < fixture.blocks.len by decide,
      ite_true, read_vec fixture.blocks 1#usize latch rfl, bind_ok, collected, cursor12]
  change lower_rt.collect_edges_loop fixture emptyEdges 0#usize = _
  unfold lower_rt.collect_edges_loop
  rw [loop.eq_1]
  simp only [atHeader, bind_ok]
  rw [loop.eq_1]
  simp only [atLatch, bind_ok]
  rw [loop.eq_1]
  simp only [lower_rt.collect_edges_loop.body, show ¬ 2#usize < fixture.blocks.len by decide, ite_false, bind_ok]

private def noValues : alloc.vec.Vec ssa.ValId := alloc.vec.Vec.new _
private def noDefs : alloc.vec.Vec U8 := alloc.vec.Vec.new _

private theorem empty_vals (f : ssa.SsaFunction) : lower_rt.check_vals f noValues.deref = ok true := by
  unfold lower_rt.check_vals lower_rt.check_vals_loop
  rw [loop.eq_1]
  simp only [lower_rt.check_vals_loop.body, show ¬ 0#usize < noValues.deref.len by decide, ite_false, bind_ok]

private theorem empty_parameters :
    lower_rt.verify_block_shape_loop0 noDefs.deref noValues 0#usize = ok noDefs.deref := by
  unfold lower_rt.verify_block_shape_loop0
  rw [loop.eq_1]
  simp only [lower_rt.verify_block_shape_loop0.body, show ¬ 0#usize < noValues.len by decide, ite_false, bind_ok]

private theorem empty_operand_defs :
    lower_rt.verify_block_shape_loop1_loop0 noDefs.deref noValues 0#usize = ok noDefs.deref := by
  unfold lower_rt.verify_block_shape_loop1_loop0
  rw [loop.eq_1]
  simp only [lower_rt.verify_block_shape_loop1_loop0.body,
    show ¬ 0#usize < noValues.len by decide, ite_false, bind_ok]

private theorem empty_jump_uses (target : U32) :
    BeamcCore.Opt.lower_rt.term_uses (.Jump target noValues) (alloc.vec.Vec.new _) = ok noValues := by
  simp only [BeamcCore.Opt.lower_rt.term_uses, BeamcCore.Opt.lower_rt.push_all, BeamcCore.Opt.lower_rt.push_all_loop]
  rw [loop.eq_1]
  simp only [BeamcCore.Opt.lower_rt.push_all_loop.body, show ¬ 0#usize < noValues.deref.len by decide,
    ite_false, bind_ok]
  rfl

private theorem fixture_instr_shape {blk : ssa.SsaBlock} (cases : blk = header ∨ blk = latch) :
    lower_rt.verify_block_shape_loop1 fixture.id fixture.mod_atom fixture.fun_atom fixture.arity
      fixture.conv fixture.param_types fixture.ret_types fixture.blocks fixture.val_types
      noDefs.deref blk.instrs 0#usize true = ok (noDefs.deref, true) := by
  rcases cases with rfl | rfl
  · unfold lower_rt.verify_block_shape_loop1
    rw [loop.eq_1]
    have step :
        lower_rt.verify_block_shape_loop1.body fixture.id fixture.mod_atom fixture.fun_atom fixture.arity
          fixture.conv fixture.param_types fixture.ret_types fixture.blocks fixture.val_types
          header.instrs noDefs.deref 0#usize true = ok (cont (noDefs.deref, 1#usize, true)) := by
      have defs : BeamcCore.Opt.lower_rt.instr_defs (.RedsCheck 1#u32) (alloc.vec.Vec.new _) = ok noValues := rfl
      have uses : BeamcCore.Opt.lower_rt.instr_uses (.RedsCheck 1#u32) (alloc.vec.Vec.new _) = ok noValues := rfl
      have edge : BeamcCore.Opt.lower_rt.instr_side_exit (.RedsCheck 1#u32) = ok none := rfl
      simp only [lower_rt.verify_block_shape_loop1.body, show 0#usize < header.instrs.len by decide, ite_true,
        read_vec header.instrs 0#usize (.RedsCheck 1#u32) rfl, bind_ok, defs, uses,
        empty_vals, empty_operand_defs, edge, cursor01]
    simp only [step, bind_ok]
    rw [loop.eq_1]
    simp only [lower_rt.verify_block_shape_loop1.body, show ¬ 1#usize < header.instrs.len by decide, ite_false, bind_ok]
  · unfold lower_rt.verify_block_shape_loop1
    rw [loop.eq_1]
    simp only [lower_rt.verify_block_shape_loop1.body, show ¬ 0#usize < latch.instrs.len by decide, ite_false, bind_ok]

private theorem fixture_jump {target : U32} {i : Usize} {blk : ssa.SsaBlock}
    (index : UScalar.cast .Usize target = i) (within : i < fixture.blocks.len)
    (found : fixture.blocks.val[i.val]? = some blk) (noParams : blk.params = noValues) :
    lower_rt.check_edge fixture target 0#usize = ok true := by
  simp only [lower_rt.check_edge, lift, index, bind_ok, not_le.mpr within, ite_false,
    read_vec _ _ _ found, noParams]
  rfl

private theorem fixture_block_shape {i : Usize} {blk : ssa.SsaBlock} {target : U32}
    (found : fixture.blocks.val[i.val]? = some blk) (aligned : UScalar.cast .Usize blk.id = i)
    (noParams : blk.params = noValues) (which : blk = header ∨ blk = latch)
    (jump : blk.term = .Jump target noValues) (edge : lower_rt.check_edge fixture target 0#usize = ok true) :
    lower_rt.verify_block_shape fixture i noDefs.deref = ok (core.result.Result.Ok (), noDefs.deref) := by
  simp only [lower_rt.verify_block_shape, read_vec _ _ _ found, lift, aligned, bind_ok, bne_self_eq_false,
    Bool.false_eq_true, ite_false, noParams, empty_vals, ite_true, empty_parameters,
    fixture_instr_shape which, jump, empty_jump_uses, show noValues.len = 0#usize by rfl, edge]
  rfl

private theorem fixture_shaped : lower_rt.verify_function_shape fixture = ok (.Ok ()) := by
  have atHeader := fixture_block_shape (i := 0#usize) (blk := header) (target := 1#u32)
    rfl (castWide 0#u32 0#usize rfl) rfl (Or.inl rfl) rfl
    (fixture_jump (castWide 1#u32 1#usize rfl) (by decide) (blk := latch) rfl rfl)
  have atLatch := fixture_block_shape (i := 1#usize) (blk := latch) (target := 0#u32)
    rfl (castWide 1#u32 1#usize rfl) rfl (Or.inr rfl) rfl
    (fixture_jump (castWide 0#u32 0#usize rfl) (by decide) (blk := header) rfl rfl)
  have init : alloc.vec.Vec.resize core.clone.CloneU8 (alloc.vec.Vec.new U8) fixture.val_types.len 0#u8 =
      ok noDefs := by
    obtain ⟨out, resized, contents⟩ := (spec_iff_ok _ _).mp
      (alloc.vec.Vec.resize_spec core.clone.CloneU8 (alloc.vec.Vec.new U8) fixture.val_types.len 0#u8 rfl)
    have same : out = noDefs := by
      apply alloc.vec.Vec.ext
      rw [contents]
      rfl
    exact same ▸ resized
  simp only [lower_rt.verify_function_shape, show fixture.blocks.is_empty = ok false by rfl, bind_ok,
    Bool.false_eq_true, ite_false, read_vec fixture.blocks 0#usize header rfl,
    show (header.params.len != fixture.param_types.len) = false by rfl, init]
  unfold lower_rt.verify_function_shape_loop0
  have headerStep :
      lower_rt.verify_function_shape_loop0.body fixture.id fixture.mod_atom fixture.fun_atom fixture.arity
        fixture.conv fixture.param_types fixture.ret_types fixture.blocks fixture.val_types noDefs 0#usize =
        ok (cont (noDefs, 1#usize)) := by
    simp only [lower_rt.verify_function_shape_loop0.body, show 0#usize < fixture.blocks.len by decide, ite_true,
      alloc.vec.Vec.deref_mut, lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, cursor01]
    change Std.bind (lower_rt.verify_block_shape fixture 0#usize noDefs.deref) _ = _
    rw [atHeader, bind_ok]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
    rw [bind_ok]
    rfl
  have latchStep :
      lower_rt.verify_function_shape_loop0.body fixture.id fixture.mod_atom fixture.fun_atom fixture.arity
        fixture.conv fixture.param_types fixture.ret_types fixture.blocks fixture.val_types noDefs 1#usize =
        ok (cont (noDefs, 2#usize)) := by
    simp only [lower_rt.verify_function_shape_loop0.body, show 1#usize < fixture.blocks.len by decide, ite_true,
      alloc.vec.Vec.deref_mut, lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, cursor12]
    change Std.bind (lower_rt.verify_block_shape fixture 1#usize noDefs.deref) _ = _
    rw [atLatch, bind_ok]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
    rw [bind_ok]
    rfl
  have doneParams :
      lower_rt.verify_function_shape_loop0_loop0 fixture.id fixture.mod_atom fixture.fun_atom fixture.arity
        fixture.conv fixture.param_types fixture.ret_types fixture.blocks fixture.val_types 0#usize true =
        ok true := by
    unfold lower_rt.verify_function_shape_loop0_loop0
    rw [loop.eq_1]
    simp only [lower_rt.verify_function_shape_loop0_loop0.body, show ¬ 0#usize < fixture.param_types.len by decide,
      ite_false, bind_ok]
  have doneDefs : lower_rt.verify_function_shape_loop0_loop1 noDefs true 0#usize = ok true := by
    unfold lower_rt.verify_function_shape_loop0_loop1
    rw [loop.eq_1]
    simp only [lower_rt.verify_function_shape_loop0_loop1.body, show ¬ 0#usize < noDefs.len by decide,
      ite_false, bind_ok]
  rw [loop.eq_1]
  simp only [headerStep, bind_ok]
  rw [loop.eq_1]
  simp only [latchStep, bind_ok]
  rw [loop.eq_1]
  simp only [lower_rt.verify_function_shape_loop0.body, show ¬ 2#usize < fixture.blocks.len by decide, ite_false,
    doneParams, doneDefs, bind_ok, ite_true]

private theorem candidate_accepted :
    lower_rt.verify_cycle_reductions fixture = ok (.Ok ()) := by
  have blockCount : fixture.blocks.len = 2#usize := rfl
  have width : (2#usize : Usize) + 1#usize = ok 3#usize :=
    next_cursor _ _ rfl (by change 2 < Usize.max; scalar_tac)
  simp only [lower_rt.verify_cycle_reductions, fixture_first, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    fixture_collected, blockCount,
    zero_resize 2#usize zeros rfl, width, zero_resize 3#usize emptyStarts rfl,
    twoClassified]
  change Std.bind (lower_rt.verify_cycle_reductions_loop1 2#usize starts 0#usize) (fun offsets =>
    Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) offsets 2#usize) (fun bound =>
      Std.bind (lift (UScalar.cast .Usize bound)) (fun size =>
        Std.bind (alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new _) size 0#u32) (fun graph =>
          Std.bind (lower_rt.verify_cycle_reductions_loop2 fixtureEdges.from fixtureEdges.to offsets kept
            0#usize zeros graph) (fun edges =>
            Std.bind (lower_rt.verify_cycle_reductions_loop3 2#usize indegree (alloc.vec.Vec.new _) 0#usize) (fun queue =>
              Std.bind (lower_rt.verify_cycle_reductions_loop4 indegree offsets edges queue 0#usize) (fun finished =>
                if finished.len != 2#usize then
                  Std.bind (lower_rt.err (toStr "CFG cycle without a reduction check (soft real-time violation)"
                    (by rw [String.size_toByteArray, U32.max_eq]; decide))) (fun error => ok (core.result.Result.Err error))
                else ok (core.result.Result.Ok ())))))))) = _
  simp only [bind_ok, twoOffsets, read_vec starts 2#usize 1#u32 rfl, lift,
    castWide 1#u32 1#usize rfl, zero_resize 1#usize adjacency rfl, adjacency_filled, queue_seeded, queue_drained]
  rfl

/-- The actual shape checker and cycle checker both accept the same hoisted
two-block function, and the production edge collector returns its two exits. -/
theorem hoisted_backedge_witness :
    ∃ (f : ssa.SsaFunction) (edges : lower_rt.EdgeList),
      f.blocks.val.length = 2 ∧
      lower_rt.collect_edges f = ok edges ∧
      lower_rt.verify_function_shape f = ok (.Ok ()) ∧
      lower_rt.verify_cycle_reductions f = ok (.Ok ()) ∧ Nonempty (HoistedBackedge f 1#u32) :=
  ⟨fixture, fixtureEdges, rfl, fixture_collected, fixture_shaped, candidate_accepted, fixture_hoisted⟩

/-- The accepted two-block fixture has a real, uncharged return edge. -/
theorem fixture_backedge_rank :
    ∃ (region : HoistedBackedge fixture 1#u32)
      (rank : Mach.ReductionCertificate (localPoints fixture) (functionRankBound fixture)),
      rank.rank (pp region.header.val 0) < rank.rank (pp region.latch.val 0) := by
  obtain ⟨region⟩ := fixture_hoisted
  obtain ⟨rank⟩ := verify_cycle_reduction_certificate fixture_shaped candidate_accepted
    (localPoints fixture) (fun _ _ edge => edge) (fun _ charge => charge)
  exact ⟨region, rank, region.rank_decreases rank⟩

theorem fixture_rank_bound : functionRankBound fixture = 9 := rfl

theorem x86_hoisted_backedge_witness :
    ∃ out e address,
      encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (backedgeOps 14#u8 1#u32) 2#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧ address 0 = 0 ∧ 0 < address 3 ∧
      X86Layout (backedgeOps 14#u8 1#u32).val e.buf.val address ∧
      ReachableBoundedPreemption (x86LTS e.buf.val) (x86RedsBackend e.buf.val) (backedgeCosts 1#u32)
        (backedgeBoundaries (address 3)) 9 := by
  rw [← fixture_rank_bound]
  obtain ⟨region⟩ := fixture_hoisted
  obtain ⟨rank⟩ := verify_cycle_reduction_certificate fixture_shaped candidate_accepted
    (localPoints fixture) (fun _ _ edge => edge) (fun _ charge => charge)
  exact x86_hoisted_backedge region rank

theorem a64_hoisted_backedge_witness :
    ∃ out e address pending,
      encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (backedgeOps 27#u8 1#u32) 2#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧ address 0 = 0 ∧ address 3 = 8 ∧
      A64Layout (backedgeOps 27#u8 1#u32).val e.buf.val address pending ∧
      ReachableBoundedPreemption (a64LTS e.buf.val) (a64RedsBackend e.buf.val) (backedgeCosts 1#u32)
        (backedgeBoundaries 8) 9 := by
  rw [← fixture_rank_bound]
  obtain ⟨region⟩ := fixture_hoisted
  obtain ⟨rank⟩ := verify_cycle_reduction_certificate fixture_shaped candidate_accepted
    (localPoints fixture) (fun _ _ edge => edge) (fun _ charge => charge)
  exact a64_hoisted_backedge region rank

end BeamcProofs.Sim.SsaToMach.CycleReductions

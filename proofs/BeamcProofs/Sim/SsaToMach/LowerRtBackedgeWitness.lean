import BeamcProofs.Sim.SsaToMach.LowerRtBackedge

namespace BeamcProofs.Sim.SsaToMach.CycleReductions

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Ssa (edgeOf termTargets spec_iff_ok)

private def vec (xs : List α) (size : xs.length ≤ Usize.max) : alloc.vec.Vec α :=
  alloc.vec.Vec.from xs size

private def inputHeader : ssa.SsaBlock :=
  ⟨0#u32, alloc.vec.Vec.new _, alloc.vec.Vec.new _, .Jump 1#u32 (alloc.vec.Vec.new _)⟩

private def header : ssa.SsaBlock :=
  { inputHeader with instrs := vec [.RedsCheck 1#u32] (by change 1 ≤ Usize.max; scalar_tac) }

private def latch : ssa.SsaBlock :=
  ⟨1#u32, alloc.vec.Vec.new _, alloc.vec.Vec.new _, .Jump 0#u32 (alloc.vec.Vec.new _)⟩

private def fixture : ssa.SsaFunction :=
  ⟨0#u32, 0#u32, 0#u32, 0#u16, .Boxed, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
    vec [header, latch] (by change 2 ≤ Usize.max; scalar_tac), alloc.vec.Vec.new _⟩

private def rows : List EdgeRow := [⟨0#u32, 1#u32, 1#u32⟩, ⟨1#u32, 0#u32, 0#u32⟩]

private def fixtureEdges : lower_rt.EdgeList :=
  ⟨vec [0#u32, 1#u32] (by change 2 ≤ Usize.max; scalar_tac),
    vec [1#u32, 0#u32] (by change 2 ≤ Usize.max; scalar_tac),
    vec [1#u32, 0#u32] (by change 2 ≤ Usize.max; scalar_tac)⟩

private def collectFixture (_ : ssa.SsaFunction) : Aeneas.Std.Result lower_rt.EdgeList := ok fixtureEdges

private theorem fixture_collects (edges : lower_rt.EdgeList) (returned : collectFixture fixture = ok edges) :
    ∃ rs, Collects fixture edges rs := by
  have same : fixtureEdges = edges := Result.ok_injective returned
  subst edges
  refine ⟨rows, ⟨⟨rfl, rfl, rfl⟩, ?_, ?_⟩⟩
  · intro row member
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide
  · intro src exit target block found leaves
    have size : src < 2 := getSome_lt found
    interval_cases src
    · change some header = some block at found
      cases Option.some.inj found
      rcases leaves with ⟨row, atRow, targetId, side, _⟩ | ⟨whereExit, id, which, points⟩
      · have cursor : exit < 1 := getSome_lt atRow
        have : exit = 0 := by omega
        subst exit
        cases Option.some.inj atRow
        simp [edgeOf] at side
      · change exit = 1 at whereExit
        have one : id = 1#u32 := by simpa [header, inputHeader, termTargets] using which
        subst id
        exact ⟨⟨0#u32, 1#u32, 1#u32⟩, by simp [rows], rfl, whereExit.symm, points⟩
    · change some latch = some block at found
      cases Option.some.inj found
      rcases leaves with ⟨row, atRow, _⟩ | ⟨whereExit, id, which, points⟩
      · have cursor : exit < 0 := getSome_lt atRow
        omega
      · change exit = 0 at whereExit
        have zero : id = 0#u32 := by simpa [latch, termTargets] using which
        subst id
        exact ⟨⟨1#u32, 0#u32, 0#u32⟩, by simp [rows], rfl, whereExit.symm, points⟩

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
    lower_rt.verify_cycle_reductions_loop0 fixture.blocks 2#usize (alloc.vec.Vec.new _) 0#usize =
      ok firstChecks := by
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
  unfold lower_rt.verify_cycle_reductions_loop0
  rw [loop.eq_1]
  have atHeader : lower_rt.verify_cycle_reductions_loop0.body fixture.blocks 2#usize (alloc.vec.Vec.new _) 0#usize =
      ok (cont (counters [0#u32], 1#usize)) := by
    have row : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        fixture.blocks 0#usize = ok header := by rfl
    simp only [lower_rt.verify_cycle_reductions_loop0.body, row, firstHeader,
      show (0#usize : Usize) < 2#usize by decide, ite_true, bind_ok]
    rw [append_vec _ _ (counters [0#u32]) rfl (by change 0 < Usize.max; scalar_tac), bind_ok, cursor01, bind_ok]
  simp only [atHeader, bind_ok]
  rw [loop.eq_1]
  have atLatch : lower_rt.verify_cycle_reductions_loop0.body fixture.blocks 2#usize (counters [0#u32]) 1#usize =
      ok (cont (counters [0#u32, core.num.U32.MAX], 2#usize)) := by
    have row : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        fixture.blocks 1#usize = ok latch := by rfl
    simp only [lower_rt.verify_cycle_reductions_loop0.body, row, firstLatch,
      show (1#usize : Usize) < 2#usize by decide, ite_true, bind_ok]
    rw [append_vec _ _ (counters [0#u32, core.num.U32.MAX]) rfl (by change 1 < Usize.max; scalar_tac), bind_ok, cursor12, bind_ok]
  simp only [atLatch, bind_ok]
  rw [loop.eq_1]
  simp only [lower_rt.verify_cycle_reductions_loop0.body,
    show ¬ (2#usize : Usize) < 2#usize by decide, ite_false, bind_ok]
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
    lower_rt.verify_cycle_reductions_loop1 fixtureEdges firstChecks zeros
      emptyStarts (alloc.vec.Vec.new _) 0#usize =
      ok (fixtureEdges.from, fixtureEdges.to, indegree, starts, kept) := by
  have step1 : lower_rt.verify_cycle_reductions_loop1.body fixtureEdges firstChecks zeros
      emptyStarts (alloc.vec.Vec.new _) 0#usize = ok (cont (zeros, emptyStarts, skipCharged, 1#usize)) := by
    simp only [lower_rt.verify_cycle_reductions_loop1.body,
      show 0#usize < fixtureEdges.from.len by decide, ite_true, lift, bind_ok,
      read_vec fixtureEdges.from 0#usize 0#u32 rfl, castWide 0#u32 0#usize rfl,
      read_vec firstChecks 0#usize 0#u32 rfl, read_vec fixtureEdges.exit 0#usize 1#u32 rfl,
      show 0#u32 < 1#u32 by decide, not_true_eq_false, cursor01]
    change Std.bind ((alloc.vec.Vec.new Bool).push false)
      (fun k => ok (cont (zeros, emptyStarts, k, 1#usize))) = _
    rw [append_vec (alloc.vec.Vec.new _) false skipCharged rfl (by change 0 < Usize.max; scalar_tac), bind_ok]
  have step2 : lower_rt.verify_cycle_reductions_loop1.body fixtureEdges firstChecks zeros
      emptyStarts skipCharged 1#usize = ok (cont (indegree, starts, kept, 2#usize)) := by
    simp only [lower_rt.verify_cycle_reductions_loop1.body,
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
  unfold lower_rt.verify_cycle_reductions_loop1
  rw [loop.eq_1]
  simp only [step1, bind_ok]
  rw [loop.eq_1]
  simp only [step2, bind_ok]
  rw [loop.eq_1]
  simp only [lower_rt.verify_cycle_reductions_loop1.body,
    show ¬ 2#usize < fixtureEdges.from.len by decide, ite_false, bind_ok]

private theorem twoOffsets : lower_rt.verify_cycle_reductions_loop2 2#usize starts 0#usize = ok starts := by
  have update (i j : Usize) (inside : i < 2#usize)
      (advance : i + 1#usize = ok j) (previous : starts.val[i.val]? = some 0#u32)
      (n : U32) (next : starts.val[j.val]? = some n) (stable : starts.set j n = starts) :
      lower_rt.verify_cycle_reductions_loop2.body 2#usize starts i = ok (cont (starts, j)) := by
    simp only [lower_rt.verify_cycle_reductions_loop2.body, inside, ite_true, bind_ok,
      read_vec starts i 0#u32 previous, advance, edit_vec starts j n next]
    change Std.bind (n + 0#u32) (fun n' => ok (cont (starts.set j n', j))) = _
    rw [plusZero, bind_ok, stable]
  have at0 := update 0#usize 1#usize (by decide) cursor01 rfl 0#u32 rfl rfl
  have at1 := update 1#usize 2#usize (by decide) cursor12 rfl 1#u32 rfl rfl
  unfold lower_rt.verify_cycle_reductions_loop2
  rw [loop.eq_1]
  simp only [at0, bind_ok]
  rw [loop.eq_1]
  simp only [at1, bind_ok]
  rw [loop.eq_1]
  simp only [lower_rt.verify_cycle_reductions_loop2.body,
    show ¬ (2#usize : Usize) < 2#usize by decide, ite_false, bind_ok]

private theorem adjacency_filled :
    lower_rt.verify_cycle_reductions_loop3 fixtureEdges.from fixtureEdges.to starts kept 0#usize zeros adjacency =
      ok adjacency := by
  let filled := counters [0#u32, 1#u32]
  have skip : lower_rt.verify_cycle_reductions_loop3.body fixtureEdges.from fixtureEdges.to starts kept
      0#usize zeros adjacency = ok (cont (1#usize, zeros, adjacency)) := by
    simp only [lower_rt.verify_cycle_reductions_loop3.body,
      show 0#usize < fixtureEdges.from.len by decide, ite_true, bind_ok,
      read_vec kept 0#usize false rfl, Bool.false_eq_true, ite_false, cursor01]
    rfl
  have fill : lower_rt.verify_cycle_reductions_loop3.body fixtureEdges.from fixtureEdges.to starts kept
      1#usize zeros adjacency = ok (cont (2#usize, filled, adjacency)) := by
    simp only [lower_rt.verify_cycle_reductions_loop3.body,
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
  unfold lower_rt.verify_cycle_reductions_loop3
  rw [loop.eq_1]
  simp only [skip, bind_ok]
  rw [loop.eq_1]
  simp only [fill, bind_ok]
  rw [loop.eq_1]
  simp only [lower_rt.verify_cycle_reductions_loop3.body,
    show ¬ 2#usize < fixtureEdges.from.len by decide, ite_false, bind_ok]

private def ready : alloc.vec.Vec U32 := counters [1#u32]
private def ordered : alloc.vec.Vec U32 := counters [1#u32, 0#u32]

private theorem queue_seeded :
    lower_rt.verify_cycle_reductions_loop4 2#usize 0#usize indegree (alloc.vec.Vec.new _) = ok ready := by
  have at0 : lower_rt.verify_cycle_reductions_loop4.body 2#usize indegree 0#usize (alloc.vec.Vec.new _) =
      ok (cont (1#usize, alloc.vec.Vec.new _)) := by
    simp only [lower_rt.verify_cycle_reductions_loop4.body, show (0#usize : Usize) < 2#usize by decide,
      ite_true, ite_false, bind_ok, read_vec indegree 0#usize 1#u32 rfl,
      show (1#u32 : U32) ≠ 0#u32 by decide, cursor01]
  have at1 : lower_rt.verify_cycle_reductions_loop4.body 2#usize indegree 1#usize (alloc.vec.Vec.new _) =
      ok (cont (2#usize, ready)) := by
    simp only [lower_rt.verify_cycle_reductions_loop4.body, show (1#usize : Usize) < 2#usize by decide,
      ite_true, lift, bind_ok, read_vec indegree 1#usize 0#u32 rfl, castNarrow 1#usize 1#u32 rfl,
      append_vec (alloc.vec.Vec.new _) 1#u32 ready rfl (by change 0 < Usize.max; scalar_tac), cursor12]
  unfold lower_rt.verify_cycle_reductions_loop4
  rw [loop.eq_1]
  simp only [at0, bind_ok]
  rw [loop.eq_1]
  simp only [at1, bind_ok]
  rw [loop.eq_1]
  simp only [lower_rt.verify_cycle_reductions_loop4.body,
    show ¬ (2#usize : Usize) < 2#usize by decide, ite_false, bind_ok]

private theorem consume_edge :
    lower_rt.verify_cycle_reductions_loop5_loop0 indegree starts adjacency ready 1#usize 0#usize =
      ok (zeros, ordered) := by
  have added : lower_rt.verify_cycle_reductions_loop5_loop0.body starts adjacency 1#usize indegree ready 0#usize =
      ok (cont (zeros, ordered, 1#usize)) := by
    have reset : indegree.set 0#usize 0#u32 = zeros := rfl
    simp only [lower_rt.verify_cycle_reductions_loop5_loop0.body, cursor12, lift, bind_ok,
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
  unfold lower_rt.verify_cycle_reductions_loop5_loop0
  rw [loop.eq_1]
  simp only [added, bind_ok]
  rw [loop.eq_1]
  simp only [lower_rt.verify_cycle_reductions_loop5_loop0.body, cursor12, lift, bind_ok,
    read_vec starts 2#usize 1#u32 rfl, castWide 1#u32 1#usize rfl,
    show ¬ (1#usize : Usize) < 1#usize by decide, ite_false]

private theorem no_edge :
    lower_rt.verify_cycle_reductions_loop5_loop0 zeros starts adjacency ordered 0#usize 0#usize =
      ok (zeros, ordered) := by
  unfold lower_rt.verify_cycle_reductions_loop5_loop0
  rw [loop.eq_1]
  simp only [lower_rt.verify_cycle_reductions_loop5_loop0.body, cursor01, lift, bind_ok,
    read_vec starts 1#usize 0#u32 rfl, castWide 0#u32 0#usize rfl,
    show ¬ (0#usize : Usize) < 0#usize by decide, ite_false]

private theorem queue_drained :
    lower_rt.verify_cycle_reductions_loop5 indegree starts adjacency ready 0#usize = ok ordered := by
  have at0 : lower_rt.verify_cycle_reductions_loop5.body starts adjacency indegree ready 0#usize =
      ok (cont (zeros, ordered, 1#usize)) := by
    simp only [lower_rt.verify_cycle_reductions_loop5.body, show 0#usize < ready.len by decide,
      ite_true, lift, bind_ok, read_vec ready 0#usize 1#u32 rfl, castWide 1#u32 1#usize rfl,
      cursor01, read_vec starts 1#usize 0#u32 rfl, castWide 0#u32 0#usize rfl, consume_edge]
    rfl
  have at1 : lower_rt.verify_cycle_reductions_loop5.body starts adjacency zeros ordered 1#usize =
      ok (cont (zeros, ordered, 2#usize)) := by
    simp only [lower_rt.verify_cycle_reductions_loop5.body, show 1#usize < ordered.len by decide,
      ite_true, lift, bind_ok, read_vec ordered 1#usize 0#u32 rfl, castWide 0#u32 0#usize rfl,
      cursor12, read_vec starts 0#usize 0#u32 rfl, no_edge]
    rfl
  unfold lower_rt.verify_cycle_reductions_loop5
  rw [loop.eq_1]
  simp only [at0, bind_ok]
  rw [loop.eq_1]
  simp only [at1, bind_ok]
  rw [loop.eq_1]
  simp only [lower_rt.verify_cycle_reductions_loop5.body,
    show ¬ 2#usize < ordered.len by decide, ite_false, bind_ok]

private theorem candidate_accepted :
    lower_rt.verify_cycle_reductions collectFixture fixture = ok (.Ok ()) := by
  have blockCount : fixture.blocks.len = 2#usize := rfl
  have width : (2#usize : Usize) + 1#usize = ok 3#usize :=
    next_cursor _ _ rfl (by change 2 < Usize.max; scalar_tac)
  simp only [lower_rt.verify_cycle_reductions, collectFixture, blockCount, bind_ok, fixture_first,
    zero_resize 2#usize zeros rfl, width, zero_resize 3#usize emptyStarts rfl,
    twoClassified]
  change Std.bind (lower_rt.verify_cycle_reductions_loop2 2#usize starts 0#usize) (fun offsets =>
    Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) offsets 2#usize) (fun bound =>
      Std.bind (lift (UScalar.cast .Usize bound)) (fun size =>
        Std.bind (alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new _) size 0#u32) (fun graph =>
          Std.bind (lower_rt.verify_cycle_reductions_loop3 fixtureEdges.from fixtureEdges.to offsets kept
            0#usize zeros graph) (fun edges =>
            Std.bind (lower_rt.verify_cycle_reductions_loop4 2#usize 0#usize indegree (alloc.vec.Vec.new _)) (fun queue =>
              Std.bind (lower_rt.verify_cycle_reductions_loop5 indegree offsets edges queue 0#usize) (fun finished =>
                if finished.len != 2#usize then
                  Std.bind (lower_rt.err (toStr "CFG cycle without a reduction check (soft real-time violation)"
                    (by rw [String.size_toByteArray, U32.max_eq]; decide))) (fun error => ok (core.result.Result.Err error))
                else ok (core.result.Result.Ok ())))))))) = _
  simp only [bind_ok, twoOffsets, read_vec starts 2#usize 1#u32 rfl, lift,
    castWide 1#u32 1#usize rfl, zero_resize 1#usize adjacency rfl, adjacency_filled, queue_seeded, queue_drained]
  rfl

/-- A concrete two-block cycle has exact exit columns, an accepted reduction
graph and the positive check produced by hoisting in its header. -/
theorem hoisted_backedge_witness :
    ∃ (f : ssa.SsaFunction) (collect : ssa.SsaFunction → Aeneas.Std.Result lower_rt.EdgeList),
      f.blocks.val.length = 2 ∧
      (∀ edges, collect f = ok edges → ∃ rs, Collects f edges rs) ∧
      lower_rt.verify_cycle_reductions collect f = ok (.Ok ()) ∧
      Nonempty (HoistedBackedge f 1#u32) :=
  ⟨fixture, collectFixture, rfl, fixture_collects, candidate_accepted, fixture_hoisted⟩

end BeamcProofs.Sim.SsaToMach.CycleReductions

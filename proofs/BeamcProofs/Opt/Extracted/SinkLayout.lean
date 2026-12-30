import BeamcProofs.Opt.Extracted.Sink
import BeamcProofs.Opt.Extracted.MergeBlocks

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok add1_ok push_ok cast_usize)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

abbrev Instructions := alloc.vec.Vec ssa.SsaInstr
abbrev Blocks := alloc.vec.Vec ssa.SsaBlock
abbrev Buckets := alloc.vec.Vec Instructions

inductive Movable : ssa.SsaInstr → ssa.ValId → Prop where
  | box (dst src : ssa.ValId) : Movable (.BoxI64 dst src) dst
  | float {dsts args : alloc.vec.Vec ssa.ValId} {dst : ssa.ValId} (one : dsts.val = [dst]) :
      Movable (.Prim dsts .FloatBox args none) dst
  | position {dsts args : alloc.vec.Vec ssa.ValId} {dst : ssa.ValId} (one : dsts.val = [dst]) :
      Movable (.Prim dsts .BsGetPosition args none) dst

private theorem singleton_result {dsts : alloc.vec.Vec ssa.ValId} {dst : ssa.ValId}
    (run : (if dsts.len = 1#usize then
      do
        let first ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) dsts 0#usize
        ok (some first)
      else ok none) = ok (some dst)) :
    dsts.val = [dst] := by
  split at run
  · rename_i one
    obtain ⟨first, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
    have firstDst := Option.some.inj (Result.ok_injective run)
    subst first
    have length : dsts.val.length = 1 := by simpa using congrArg UScalar.val one
    obtain ⟨oneDest, single⟩ := List.length_eq_one_iff.mp length
    obtain ⟨inside, read⟩ := vidx_ok _ _ _ indexed
    simpa [single] using congrArg (fun x => [x]) read.symm
  · cases Result.ok_injective run

/-- Invert the actual production instruction classifier, including the
single-result and side-exit checks on primitive instructions. -/
theorem movable {instr : ssa.SsaInstr} {dst : ssa.ValId}
    (run : opt.sink.sinkable_dst instr = ok (some dst)) : Movable instr dst := by
  cases instr <;> simp [opt.sink.sinkable_dst] at run
  case BoxI64 out src => rw [run]; exact .box _ _
  case Prim dsts op args fail =>
    cases fail <;> simp at run
    cases op <;> simp at run
    case FloatBox => exact .float (singleton_result run)
    case BsGetPosition => exact .position (singleton_result run)

private def acceptedDestination (f : ssa.SsaFunction) (indeg site : Slice U32)
    (b : Usize) (dst : ssa.ValId) : Result Usize := do
  let u ← Slice.index_usize site (UScalar.cast .Usize dst)
  if u != opt.sink.NO_BLOCK then
    let many ← opt.sink.MANY
    if u != many then
      let allowed ← opt.sink.only_pred_is f indeg b (UScalar.cast .Usize u)
      if allowed then ok (UScalar.cast .Usize u) else ok core.num.Usize.MAX
    else ok core.num.Usize.MAX
  else ok core.num.Usize.MAX

private theorem accepted_destination {f : ssa.SsaFunction} {indeg site : Slice U32}
    {b target : Usize} {dst : ssa.ValId} (here : target ≠ core.num.Usize.MAX)
    (run : acceptedDestination f indeg site b dst = ok target) :
    ∃ (u : U32), site.val[dst.val]? = some u ∧ target = UScalar.cast .Usize u ∧
      opt.sink.only_pred_is f indeg b target = ok true := by
  unfold acceptedDestination at run
  obtain ⟨u, read, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨allowed, checked, run⟩ := (bind_eq_ok _ _ _).mp run
      cases allowed
      · exact (here (Result.ok_injective run).symm).elim
      · have same := (Result.ok_injective run).symm
        obtain ⟨inside, looked⟩ := sidx_ok _ _ _ read
        refine ⟨u, ?_, same, same.symm ▸ checked⟩
        rw [← cast_usize dst]
        simp [looked]
    · exact (here (Result.ok_injective run).symm).elim
  · exact (here (Result.ok_injective run).symm).elim

/-- A non-sentinel decision reads an actual movable instruction and a
concrete destination row from the use table, and passes the production
single-predecessor check. -/
theorem chosen {f : ssa.SsaFunction} {indeg site : Slice U32} {b k target : Usize}
    {instrs : Slice ssa.SsaInstr} (here : target ≠ core.num.Usize.MAX)
    (run : opt.sink.sink_target f indeg site b instrs k = ok target) :
    ∃ (instr : ssa.SsaInstr) (dst : ssa.ValId) (u : U32), instrs.val[k.val]? = some instr ∧ Movable instr dst ∧
      site.val[dst.val]? = some u ∧ target = UScalar.cast .Usize u ∧
      opt.sink.only_pred_is f indeg b target = ok true := by
  unfold opt.sink.sink_target at run
  obtain ⟨instr, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dest, classified, run⟩ := (bind_eq_ok _ _ _).mp run
  cases dest with
  | none => exact (here (Result.ok_injective run).symm).elim
  | some dst =>
    obtain ⟨positions, _, run⟩ := (bind_eq_ok _ _ _).mp run
    have destination : acceptedDestination f indeg site b dst = ok target := by
      cases positions
      · simpa only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok, acceptedDestination] using run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨kept, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases kept
        · exact (here (Result.ok_injective run).symm).elim
        · simpa only [↓reduceIte, lift, bind_ok, acceptedDestination] using run
    obtain ⟨u, usedAt, same, onlyPred⟩ := accepted_destination here destination
    obtain ⟨inside, seen⟩ := sidx_ok _ _ _ read
    exact ⟨instr, dst, u, by simp [List.getElem?_eq_getElem inside, seen], movable classified,
      usedAt, same, onlyPred⟩

/-- A selected match-context read passed the production test at every
instruction after the original read. -/
theorem chosen_position_suffix {f : ssa.SsaFunction} {indeg site : Slice U32}
    {b k target : Usize} {instrs : Slice ssa.SsaInstr}
    {dsts args : alloc.vec.Vec ssa.ValId} (here : target ≠ core.num.Usize.MAX)
    (atSite : instrs.val[k.val]? = some (.Prim dsts .BsGetPosition args none))
    (run : opt.sink.sink_target f indeg site b instrs k = ok target) :
    ∀ (i : Nat), k.val < i → i < instrs.val.length → ∃ instr,
      instrs.val[i]? = some instr ∧ opt.sink.keeps_position instr = ok true := by
  unfold opt.sink.sink_target at run
  obtain ⟨instr, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, seen⟩ := sidx_ok _ _ _ read
  have same : instr = .Prim dsts .BsGetPosition args none := Option.some.inj
    ((show instrs.val[k.val]? = some instr by simp [List.getElem?_eq_getElem inside, seen]).symm.trans atSite)
  rw [same] at run
  obtain ⟨dest, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases dest with
  | none => exact (here (Result.ok_injective run).symm).elim
  | some dst =>
    simp only [bind_ok, ↓reduceIte] at run
    obtain ⟨start, increment, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨okSuffix, checked, run⟩ := (bind_eq_ok _ _ _).mp run
    cases okSuffix
    · exact (here (Result.ok_injective run).symm).elim
    · intro i after inside
      exact Sink.rest_keeps_positions_spec checked i (by rw [add1_ok _ _ increment]; omega) inside

/-- The production destination loop appends the kept instructions after
the queued instructions in their original order. -/
theorem insert_prefix {keep queued output : Instructions}
    (run : opt.sink.sink_once_loop2_loop0 queued keep 0#usize = ok output) :
    output.val = queued.val ++ keep.val := by
  unfold opt.sink.sink_once_loop2_loop0 at run
  refine loop_partial _ (fun state : Instructions × Usize =>
      state.2.val ≤ keep.val.length ∧ state.1.val = queued.val ++ keep.val.take state.2.val)
    (fun result => result.val = queued.val ++ keep.val) ?_ _ ⟨by simp, by simp⟩ _ run
  rintro ⟨current, k⟩ ⟨bounded, contents⟩
  constructor
  · intro result finished
    simp only [opt.sink.sink_once_loop2_loop0.body] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · rename_i ended
      have cursor : k.val = keep.val.length := by
        change ¬k.val < keep.val.length at ended
        change k.val ≤ keep.val.length at bounded
        omega
      cases Result.ok_injective finished
      simpa only [cursor, List.take_length] using contents
  · intro next advance
    simp only [opt.sink.sink_once_loop2_loop0.body] at advance
    split at advance
    · obtain ⟨instr, indexed, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ indexed
      rw [MergeBlocks.clone_instr, bind_ok] at advance
      obtain ⟨appended, pushed, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨following, incremented, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      simp only at contents
      refine ⟨by change following.val ≤ keep.val.length; rw [add1_ok _ _ incremented]; omega, ?_⟩
      simp only
      rw [push_ok _ _ _ pushed, contents, add1_ok _ _ incremented,
        List.take_succ_eq_append_getElem inside, List.append_assoc]
    · cases Result.ok_injective advance

abbrev PartitionState := Buckets × U32 × Instructions

/-- One row in the production scan goes to exactly one destination, or is
kept in the source. Both choices append in scan order. -/
inductive Route (f : ssa.SsaFunction) (indeg site : alloc.vec.Vec U32)
    (b : Usize) (old : Instructions) (k : Usize) : PartitionState → PartitionState → Prop where
  | kept {queued : Buckets} {count : U32} {keep kept : Instructions} {instr : ssa.SsaInstr}
      (decision : opt.sink.sink_target f indeg.deref site.deref b old.deref k = ok core.num.Usize.MAX)
      (source : old.val[k.val]? = some instr) (contents : kept.val = keep.val ++ [instr]) :
      Route f indeg site b old k (queued, count, keep) (queued, count, kept)
  | queued {queued : Buckets} {count countAfter : U32} {keep : Instructions} {instr : ssa.SsaInstr}
      {target : Usize} {prefixRow resultRow : Instructions}
      (placed : target ≠ core.num.Usize.MAX)
      (decision : opt.sink.sink_target f indeg.deref site.deref b old.deref k = ok target)
      (source : old.val[k.val]? = some instr) (oldRow : queued.val[target.val]? = some prefixRow)
      (contents : resultRow.val = prefixRow.val ++ [instr]) (increment : count + 1#u32 = ok countAfter) :
      Route f indeg site b old k (queued, count, keep) (queued.set target resultRow, countAfter, keep)

private theorem route_step {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {b k next : Usize} {old keep kept : Instructions} {queued nextQueued : Buckets} {count nextCount : U32}
    (run : opt.sink.sink_once_loop1_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types indeg site b old queued count keep k =
      ok (cont (nextQueued, nextCount, kept, next))) :
    next.val = k.val + 1 ∧ Route f indeg site b old k (queued, count, keep) (nextQueued, nextCount, kept) := by
  simp only [opt.sink.sink_once_loop1_loop0.body] at run
  split at run
  · obtain ⟨target, decided, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨outBuckets, outCount, outKeep⟩, action, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨j, advanced, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    refine ⟨add1_ok _ _ advanced, ?_⟩
    split at action
    · rename_i stays
      obtain ⟨instr, indexed, action⟩ := (bind_eq_ok _ _ _).mp action
      obtain ⟨inside, read⟩ := vidx_ok _ _ _ indexed
      rw [MergeBlocks.clone_instr, bind_ok] at action
      obtain ⟨extended, pushed, action⟩ := (bind_eq_ok _ _ _).mp action
      cases Result.ok_injective action
      exact .kept (stays ▸ decided) (by simp [List.getElem?_eq_getElem inside, read])
        (push_ok _ _ _ pushed)
    · rename_i moves
      obtain ⟨⟨current, put⟩, opened, action⟩ := (bind_eq_ok _ _ _).mp action
      obtain ⟨bucketInside, bucketRead, rfl⟩ := vidx_mut_ok _ _ _ _ opened
      obtain ⟨instr, indexed, action⟩ := (bind_eq_ok _ _ _).mp action
      obtain ⟨inside, read⟩ := vidx_ok _ _ _ indexed
      rw [MergeBlocks.clone_instr, bind_ok] at action
      obtain ⟨extended, pushed, action⟩ := (bind_eq_ok _ _ _).mp action
      obtain ⟨_, increment, action⟩ := (bind_eq_ok _ _ _).mp action
      cases Result.ok_injective action
      exact .queued moves decided (by simp [List.getElem?_eq_getElem inside, read])
        (by simp [List.getElem?_eq_getElem bucketInside, bucketRead]) (push_ok _ _ _ pushed) increment
  · cases Result.ok_injective run

/-- The history of the source scan, indexed by its actual cursor. -/
inductive Routed (f : ssa.SsaFunction) (indeg site : alloc.vec.Vec U32)
    (b : Usize) (old : Instructions) (start : PartitionState) : Nat → PartitionState → Prop where
  | initial : Routed f indeg site b old start 0 start
  | next {k : Usize} {before after : PartitionState}
      (prior : Routed f indeg site b old start k.val before)
      (action : Route f indeg site b old k before after) :
      Routed f indeg site b old start (k.val + 1) after

/-- The actual partition completes exactly one action per source
instruction, preserving the order of both kept and moved subsequences. -/
theorem partition {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {b : Usize} {old keep kept : Instructions} {queued nextQueued : Buckets} {count nextCount : U32}
    (run : opt.sink.sink_once_loop1_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types indeg site queued b count old keep 0#usize =
      ok (nextQueued, nextCount, kept)) :
    Routed f indeg site b old (queued, count, keep) old.val.length (nextQueued, nextCount, kept) := by
  unfold opt.sink.sink_once_loop1_loop0 at run
  refine loop_partial _ (fun (buckets, count', retained, cursor) =>
    cursor.val ≤ old.val.length ∧
      Routed f indeg site b old (queued, count, keep) cursor.val (buckets, count', retained))
    (fun result => Routed f indeg site b old (queued, count, keep) old.val.length result)
    ?_ (queued, count, keep, 0#usize) ⟨by simp, .initial⟩ _ run
  rintro ⟨buckets, count', retained, cursor⟩ ⟨bound, history⟩
  constructor
  · intro result done
    simp only [opt.sink.sink_once_loop1_loop0.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i finished
      cases Result.ok_injective done
      have same : cursor.val = old.val.length := by
        change ¬cursor.val < old.val.length at finished
        change cursor.val ≤ old.val.length at bound
        omega
      simpa only [same] using history
  · rintro ⟨newBuckets, newCount, newKeep, following⟩ ran
    have remaining : cursor.val < old.val.length := by
      by_contra exhausted
      have stopped : ¬cursor < old.len := exhausted
      simp only [opt.sink.sink_once_loop1_loop0.body, stopped, ↓reduceIte] at ran
      cases Result.ok_injective ran
    obtain ⟨index, action⟩ := route_step ran
    change following.val ≤ old.val.length ∧
      Routed f indeg site b old (queued, count, keep) following.val (newBuckets, newCount, newKeep)
    rw [index]
    exact ⟨by omega, history.next action⟩

private theorem read_mut {α : Type} {v : alloc.vec.Vec α} {i : Usize} {old : α}
    {write : α → alloc.vec.Vec α}
    (opened : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) v i = ok (old, write)) :
    v.val[i.val]? = some old ∧ write = v.set i ∧ i.val < v.val.length := by
  obtain ⟨inside, selected, write⟩ := vidx_mut_ok _ _ _ _ opened
  exact ⟨by simp [List.getElem?_eq_getElem inside, selected], write, inside⟩

private theorem read_vec {α : Type} {v : alloc.vec.Vec α} {i : Usize} {value : α}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v i = ok value) :
    v.val[i.val]? = some value := by
  obtain ⟨inside, same⟩ := vidx_ok _ _ _ read
  simp [List.getElem?_eq_getElem inside, same]

/-- A source-row edit is exactly the real partition against the input
function with this row's old instructions temporarily moved out. -/
structure SourceEdit (f : ssa.SsaFunction) (indeg site : alloc.vec.Vec U32)
    (b : Usize) (before after : Blocks) (queued queuedAfter : Buckets) (count countAfter : U32) where
  old : ssa.SsaBlock
  retained : Instructions
  source : before.val[b.val]? = some old
  partitioned : Routed { f with blocks := before.set b { old with instrs := alloc.vec.Vec.new _ } }
    indeg site b old.instrs (queued, count, alloc.vec.Vec.with_capacity _ old.instrs.len)
    old.instrs.val.length (queuedAfter, countAfter, retained)
  updated : after = before.set b { old with instrs := retained }

private theorem source_edit {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {b next : Usize} {before after : Blocks}
    {queued queuedAfter : Buckets} {count countAfter : U32}
    (run : opt.sink.sink_once_loop1.body f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.val_types indeg site f.blocks.len before queued b count =
      ok (cont (after, queuedAfter, next, countAfter))) :
    next.val = b.val + 1 ∧ Nonempty (SourceEdit f indeg site b before after queued queuedAfter count countAfter) := by
  simp only [opt.sink.sink_once_loop1.body] at run
  split at run
  · obtain ⟨⟨block, put⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨atSource, putRow, inside⟩ := read_mut read
    rw [putRow] at run
    simp only [core.mem.replace] at run
    let empty := { block with instrs := alloc.vec.Vec.new ssa.SsaInstr }
    let cleared := before.set b empty
    change Std.bind (opt.sink.sink_once_loop1_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types cleared f.val_types indeg site queued b count block.instrs
      (alloc.vec.Vec.with_capacity _ block.instrs.len) 0#usize) _ = _ at run
    obtain ⟨⟨moved, movedCount, keep⟩, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨present, restore⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨atCleared, restoreRow, _⟩ := read_mut opened
    have same : present = empty := Option.some.inj
      (atCleared.symm.trans (by simp [empty, alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]))
    rw [same, restoreRow] at run
    obtain ⟨index, incremented, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    have restored : (cleared.set b { empty with instrs := keep }) = before.set b { block with instrs := keep } := by
      apply alloc.vec.Vec.ext
      simp [cleared, empty, alloc.vec.Vec.set_val_eq]
    exact ⟨add1_ok _ _ incremented, ⟨⟨block, keep, atSource, partition scanned, restored⟩⟩⟩
  · cases Result.ok_injective run

abbrev SourceState := Blocks × Buckets × U32

inductive SourceScan (f : ssa.SsaFunction) (indeg site : alloc.vec.Vec U32)
    (start : SourceState) : Nat → SourceState → Prop where
  | initial : SourceScan f indeg site start 0 start
  | next {b : Usize} {previous after : Blocks} {queued queuedAfter : Buckets} {count countAfter : U32}
      (prior : SourceScan f indeg site start b.val (previous, queued, count))
      (edit : SourceEdit f indeg site b previous after queued queuedAfter count countAfter) :
      SourceScan f indeg site start (b.val + 1) (after, queuedAfter, countAfter)

theorem source_scan {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {startBuckets queued : Buckets} {kept : Blocks} {count : U32}
    (run : opt.sink.sink_once_loop1 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types indeg site f.blocks.len startBuckets 0#usize 0#u32 =
      ok (kept, queued, count)) :
    SourceScan f indeg site (f.blocks, startBuckets, 0#u32) f.blocks.val.length (kept, queued, count) := by
  unfold opt.sink.sink_once_loop1 at run
  refine loop_partial _ (fun (state : Blocks × Buckets × Usize × U32) =>
    state.2.2.1.val ≤ f.blocks.val.length ∧
      SourceScan f indeg site (f.blocks, startBuckets, 0#u32) state.2.2.1.val
        (state.1, state.2.1, state.2.2.2))
    (fun result => SourceScan f indeg site (f.blocks, startBuckets, 0#u32) f.blocks.val.length result)
    ?_ _ ⟨by simp, .initial⟩ _ run
  rintro ⟨rows, buckets, cursor, count'⟩ ⟨bounded, history⟩
  constructor
  · intro result stopped
    simp only [opt.sink.sink_once_loop1.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i exhausted
      cases Result.ok_injective stopped
      have finished : cursor.val = f.blocks.val.length := by
        change ¬cursor.val < f.blocks.val.length at exhausted
        change cursor.val ≤ f.blocks.val.length at bounded
        omega
      simpa only [finished] using history
  · rintro ⟨rows', buckets', following, count''⟩ advancing
    have remaining : cursor.val < f.blocks.val.length := by
      by_contra exhausted
      have disabled : ¬cursor < f.blocks.len := exhausted
      simp only [opt.sink.sink_once_loop1.body, disabled, ↓reduceIte] at advancing
      cases Result.ok_injective advancing
    obtain ⟨next, ⟨edit⟩⟩ := source_edit (f := f) advancing
    change following.val ≤ f.blocks.val.length ∧
      SourceScan f indeg site (f.blocks, startBuckets, 0#u32) following.val (rows', buckets', count'')
    rw [next]
    exact ⟨by omega, history.next edit⟩

/-- Control rows do not depend on the instruction placement. -/
def control (rows : Blocks) : List (ssa.BlockId × alloc.vec.Vec ssa.ValId × ssa.SsaTerm) :=
  rows.val.map fun b => (b.id, b.params, b.term)

theorem SourceScan.control_eq {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {start finish : SourceState} {limit : Nat} (scan : SourceScan f indeg site start limit finish) :
    control finish.1 = control start.1 := by
  induction scan with
  | initial => rfl
  | @next b previous after queued queuedAfter count countAfter past edit ih =>
    rw [edit.updated, ← ih]
    unfold control
    obtain ⟨inside, selected⟩ := List.getElem?_eq_some_iff.mp edit.source
    rw [alloc.vec.Vec.set_val_eq, List.map_set]
    apply List.ext_getElem?
    intro j
    by_cases same : j = b.val
    · subst j
      have mapInside : b.val < (List.map (fun row : ssa.SsaBlock => (row.id, row.params, row.term)) previous.val).length :=
        by simpa using inside
      rw [List.getElem?_set_self mapInside, List.getElem?_map, edit.source]
      rfl
    · rw [List.getElem?_set_ne (Ne.symm same)]

/-- A destination row contains its queued inputs followed by its kept
instructions; no parameter or terminator is changed. -/
def Receives (prefixRow : Instructions) (before after : ssa.SsaBlock) : Prop :=
  after = { before with instrs := after.instrs } ∧ after.instrs.val = prefixRow.val ++ before.instrs.val

private theorem destination_step {nb b next : Usize} {before after : Blocks}
    {queued queuedAfter : Buckets}
    (run : opt.sink.sink_once_loop2.body nb before queued b = ok (cont (after, queuedAfter, next))) :
    next.val = b.val + 1 ∧ after.val.length = before.val.length ∧
    (∀ j, b.val ≠ j → after.val[j]? = before.val[j]? ∧ queuedAfter.val[j]? = queued.val[j]?) ∧
    ∀ block prefixRow, before.val[b.val]? = some block → queued.val[b.val]? = some prefixRow →
      ∃ installed, after.val[b.val]? = some installed ∧ Receives prefixRow block installed := by
  simp only [opt.sink.sink_once_loop2.body] at run
  split at run
  · obtain ⟨row, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [alloc.vec.Vec.is_empty, bind_ok] at run
    split at run
    · rename_i empty
      obtain ⟨_, incremented, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      refine ⟨add1_ok _ _ incremented, rfl, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
      intro block prefixRow present got
      have same : prefixRow = row := Option.some.inj (got.symm.trans (read_vec indexed))
      have noCode : row.val = [] := List.length_eq_zero_iff.mp (by simpa using empty)
      exact ⟨block, present, rfl, by simp only [same, noCode, List.nil_append]⟩
    · obtain ⟨⟨delayed, clearQueue⟩, openedQueue, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨queuedAt, setBucket, _⟩ := read_mut openedQueue
      simp only [core.mem.replace] at run
      change Std.bind _ _ = _ at run
      obtain ⟨⟨block, remove⟩, openedBlock, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨source, removeAt, inside⟩ := read_mut openedBlock
      rw [setBucket, removeAt] at run
      let empty := { block with instrs := alloc.vec.Vec.new ssa.SsaInstr }
      let cleared := before.set b empty
      change Std.bind (opt.sink.sink_once_loop2_loop0 delayed block.instrs 0#usize) _ = _ at run
      obtain ⟨code, append, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨shell, restore⟩, openedCleared, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨clearedAt, restoreAt, _⟩ := read_mut openedCleared
      have same : shell = empty := Option.some.inj (clearedAt.symm.trans
        (by simp [empty, alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]))
      rw [same, restoreAt] at run
      obtain ⟨following, incremented, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      simp only [empty, alloc.vec.Vec.set_val_eq, List.set_set]
      refine ⟨add1_ok _ _ incremented, List.length_set, ?_, ?_⟩
      · intro j different
        simp only [List.getElem?_set_ne different, and_self]
      · intro original prefixRow originalAt prefixAt
        have oldEq : original = block := Option.some.inj (originalAt.symm.trans source)
        have prefixEq : prefixRow = delayed := Option.some.inj (prefixAt.symm.trans queuedAt)
        exact ⟨{ block with instrs := code }, List.getElem?_set_self inside,
          by rw [oldEq], by rw [oldEq, prefixEq]; exact insert_prefix append⟩
  · cases Result.ok_injective run

/-- Every valid destination observes one ordered prefix installation.
Processed destinations are never visited again. -/
theorem destination_scan {kept output : Blocks} {queued : Buckets} {nb : Usize}
    (run : opt.sink.sink_once_loop2 kept nb queued 0#usize = ok output) :
    output.val.length = kept.val.length ∧
    ∀ (j : Nat), j < nb.val → ∀ block prefixRow,
      kept.val[j]? = some block → queued.val[j]? = some prefixRow →
      ∃ installed, output.val[j]? = some installed ∧ Receives prefixRow block installed := by
  let installed (rows : Blocks) (j : Nat) := ∀ block prefixRow,
    kept.val[j]? = some block → queued.val[j]? = some prefixRow →
      ∃ result, rows.val[j]? = some result ∧ Receives prefixRow block result
  let invariant (state : Blocks × Buckets × Usize) :=
    state.1.val.length = kept.val.length ∧
    (∀ j, j < state.2.2.val → installed state.1 j) ∧
    (∀ j, state.2.2.val ≤ j →
      state.1.val[j]? = kept.val[j]? ∧ state.2.1.val[j]? = queued.val[j]?)
  unfold opt.sink.sink_once_loop2 at run
  refine loop_partial _ invariant
    (fun result => result.val.length = kept.val.length ∧ ∀ j, j < nb.val → installed result j)
    ?_ _ ⟨rfl, fun _ earlier => (Nat.not_lt_zero _ earlier).elim, fun _ _ => ⟨rfl, rfl⟩⟩ _ run
  rintro ⟨rows, buckets, cursor⟩ ⟨length, prefixDone, stillOpen⟩
  change ∀ j, j < cursor.val → installed rows j at prefixDone
  change ∀ j, cursor.val ≤ j → rows.val[j]? = kept.val[j]? ∧ buckets.val[j]? = queued.val[j]? at stillOpen
  constructor
  · intro result finished
    simp only [opt.sink.sink_once_loop2.body] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · rename_i endOfInput
      cases Result.ok_injective finished
      change ¬cursor.val < nb.val at endOfInput
      exact ⟨length, fun j earlier => prefixDone j (by omega)⟩
  · rintro ⟨rows', buckets', following⟩ advancing
    obtain ⟨index, sameLength, other, rewritten⟩ := destination_step advancing
    change rows'.val.length = kept.val.length ∧
      (∀ j, j < following.val → installed rows' j) ∧
      (∀ j, following.val ≤ j → rows'.val[j]? = kept.val[j]? ∧ buckets'.val[j]? = queued.val[j]?)
    refine ⟨sameLength.trans length, ?_, ?_⟩
    · intro j before block prefixRow oldAt queuedAt
      by_cases same : cursor.val = j
      · subst j
        have atCursor := stillOpen cursor.val (Nat.le_refl _)
        exact rewritten block prefixRow (atCursor.1.trans oldAt) (atCursor.2.trans queuedAt)
      · have earlier : j < cursor.val := by omega
        obtain ⟨result, atResult, received⟩ := prefixDone j earlier block prefixRow oldAt queuedAt
        exact ⟨result, (other j same).1.trans atResult, received⟩
    · intro j later
      have distinct : cursor.val ≠ j := by omega
      exact ⟨(other j distinct).1.trans (stillOpen j (by omega)).1,
        (other j distinct).2.trans (stillOpen j (by omega)).2⟩

private theorem initialize_buckets {n : Usize} {buckets : Buckets}
    (run : opt.sink.sink_once_loop0 n (alloc.vec.Vec.with_capacity Instructions n) 0#usize = ok buckets) :
    buckets.val = List.replicate n.val (alloc.vec.Vec.new ssa.SsaInstr) := by
  unfold opt.sink.sink_once_loop0 at run
  refine loop_partial _ (fun (state : Buckets × Usize) => state.2.val ≤ n.val ∧
      state.1.val = List.replicate state.2.val (alloc.vec.Vec.new ssa.SsaInstr))
    (fun result => result.val = List.replicate n.val (alloc.vec.Vec.new ssa.SsaInstr))
    ?_ _ ⟨by simp, by simp [alloc.vec.Vec.with_capacity]⟩ _ run
  rintro ⟨current, cursor⟩ ⟨bounded, replicated⟩
  constructor
  · intro result stopped
    simp only [opt.sink.sink_once_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i exhausted
      cases Result.ok_injective stopped
      have complete : cursor.val = n.val := by
        change ¬cursor.val < n.val at exhausted
        change cursor.val ≤ n.val at bounded
        omega
      simpa only [complete] using replicated
  · intro next advance
    simp only [opt.sink.sink_once_loop0.body] at advance
    split at advance
    · rename_i remaining
      obtain ⟨extended, pushed, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨following, incremented, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      have index := add1_ok _ _ incremented
      change cursor.val < n.val at remaining
      refine ⟨by change following.val ≤ n.val; omega, ?_⟩
      change extended.val = List.replicate following.val (alloc.vec.Vec.new ssa.SsaInstr)
      rw [push_ok _ _ _ pushed, show current.val = _ from replicated, index, List.replicate_succ']
    · cases Result.ok_injective advance

theorem Routed.bucket_count {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {b : Usize} {old : Instructions} {start finish : PartitionState} {index : Nat}
    (routed : Routed f indeg site b old start index finish) :
    finish.1.val.length = start.1.val.length := by
  induction routed with
  | initial => rfl
  | next _ action ih =>
    cases action
    · exact ih
    · exact (by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using ih)

theorem SourceScan.bucket_count {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {start finish : SourceState} {index : Nat}
    (scanned : SourceScan f indeg site start index finish) :
    finish.2.1.val.length = start.2.1.val.length := by
  induction scanned with
  | initial => rfl
  | next _ edit ih =>
    exact edit.partitioned.bucket_count.trans ih

theorem SourceScan.row_count {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {start finish : SourceState} {index : Nat}
    (scanned : SourceScan f indeg site start index finish) :
    finish.1.val.length = start.1.val.length := by
  simpa [control] using congrArg List.length scanned.control_eq

/-- The sweep uses incoming counts and use blocks calculated before any
instruction moves. It finishes with the actual bucket installation. -/
structure Sweep (before after : ssa.SsaFunction) (moves : U32) where
  indeg : alloc.vec.Vec U32
  site : alloc.vec.Vec U32
  initial : Buckets
  keep : Blocks
  queued : Buckets
  incoming : opt.sink.in_degrees before = ok indeg
  uses : opt.sink.use_blocks before = ok site
  empty : initial.val = List.replicate before.blocks.val.length (alloc.vec.Vec.new ssa.SsaInstr)
  scanned : SourceScan before indeg site (before.blocks, initial, 0#u32)
    before.blocks.val.length (keep, queued, moves)
  inserted : opt.sink.sink_once_loop2 keep before.blocks.len queued 0#usize = ok after.blocks
  metadata : after = { before with blocks := after.blocks }

theorem sweep {before after : ssa.SsaFunction} {moves : U32}
    (run : opt.sink.sink_once before = ok (moves, after)) : Nonempty (Sweep before after moves) := by
  simp only [opt.sink.sink_once] at run
  obtain ⟨indeg, incoming, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨site, uses, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨initial, initialized, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨keep, queued, count⟩, partitioned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨installed, inserted, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact ⟨⟨indeg, site, initial, keep, queued, incoming, uses, initialize_buckets initialized,
    source_scan partitioned, inserted, rfl⟩⟩

theorem Sweep.destination {before after : ssa.SsaFunction} {moves : U32}
    (sweep : Sweep before after moves) (j : Nat) (inside : j < before.blocks.val.length) :
    ∃ kept prefixRow installed,
      sweep.keep.val[j]? = some kept ∧ sweep.queued.val[j]? = some prefixRow ∧
      after.blocks.val[j]? = some installed ∧ Receives prefixRow kept installed := by
  have keptBound : j < sweep.keep.val.length := by
    rw [sweep.scanned.row_count]
    exact inside
  have queuedBound : j < sweep.queued.val.length := by
    rw [sweep.scanned.bucket_count, sweep.empty, List.length_replicate]
    exact inside
  have keptAt := List.getElem?_eq_getElem keptBound
  have queuedAt := List.getElem?_eq_getElem queuedBound
  obtain ⟨placed, atRow, receives⟩ := (destination_scan sweep.inserted).2 j inside _ _ keptAt queuedAt
  exact ⟨_, _, placed, keptAt, queuedAt, atRow, receives⟩

inductive Sweeps (start : ssa.SsaFunction) : ssa.SsaFunction → U32 → Prop where
  | initial : Sweeps start start 0#u32
  | next {before after : ssa.SsaFunction} {moves tally count : U32}
      (past : Sweeps start before tally) (sweep : Sweep before after moves)
      (sum : tally + moves = ok count) : Sweeps start after count

/-- The production fixpoint is a finite history of actual sweeps, with
the exact accumulated Rust move count. -/
theorem sweeps {before after : ssa.SsaFunction} {moves : U32}
    (run : opt.sink.sink_boxes before = ok (moves, after)) : Sweeps before after moves := by
  unfold opt.sink.sink_boxes opt.sink.sink_boxes_loop at run
  refine loop_partial _ (fun (f, count, _, _) => Sweeps before f count)
    (fun (count, f) => Sweeps before f count) ?_ _ .initial _ run
  rintro ⟨f, total, rounds, go⟩ prior
  constructor
  · intro result stopped
    simp only [opt.sink.sink_boxes_loop.body] at stopped
    split at stopped
    · split at stopped
      · simp [bind_eq_ok] at stopped
      · cases Result.ok_injective stopped
        exact prior
    · cases Result.ok_injective stopped
      exact prior
  · intro result advanced
    simp only [opt.sink.sink_boxes_loop.body] at advanced
    split at advanced
    · split at advanced
      · obtain ⟨⟨_, updated⟩, taken, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, sum, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        cases Result.ok_injective advanced
        obtain ⟨selected⟩ := sweep taken
        exact prior.next selected sum
      · cases Result.ok_injective advanced
    · cases Result.ok_injective advanced

def queuedAt (rows : Buckets) (block index : Nat) : Option ssa.SsaInstr :=
  (rows.val[block]?).bind fun row => row.val[index]?

/-- The code at an inserted slot has an original instruction and the
actual sink_target decision for it. -/
structure Origin (f : ssa.SsaFunction) (indeg site : alloc.vec.Vec U32)
    (sourceBlock : Usize) (source : Instructions) (target : Nat) (instr : ssa.SsaInstr) where
  index : Usize
  destination : Usize
  placed : destination ≠ core.num.Usize.MAX
  targetIndex : destination.val = target
  instruction : source.val[index.val]? = some instr
  decision : opt.sink.sink_target f indeg.deref site.deref sourceBlock source.deref index = ok destination

private theorem Route.origin {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {b k : Usize} {old : Instructions} {before after : PartitionState}
    (route : Route f indeg site b old k before after) {target index : Nat} {instr : ssa.SsaInstr}
    (found : queuedAt after.1 target index = some instr) :
    queuedAt before.1 target index = some instr ∨ Nonempty (Origin f indeg site b old target instr) := by
  cases route with
  | kept => exact .inl found
  | @queued buckets _ _ _ moved destination previous result placed ok source atRow appended _ =>
    unfold queuedAt at found ⊢
    simp only [alloc.vec.Vec.set_val_eq] at found
    by_cases same : destination.val = target
    · subst target
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp atRow).1, Option.bind_some, appended] at found
      by_cases prior : index < previous.val.length
      · rw [List.getElem?_append_left prior] at found
        exact .inl (by rw [atRow, Option.bind_some, found])
      · rw [List.getElem?_append_right (Nat.le_of_not_gt prior)] at found
        have isMoved : instr = moved := by simpa using List.mem_of_getElem? found
        exact .inr ⟨⟨k, destination, placed, rfl, isMoved ▸ source, ok⟩⟩
    · rw [List.getElem?_set_ne same] at found
      exact .inl found

theorem Routed.origin {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {b : Usize} {old : Instructions} {start finish : PartitionState} {cursor : Nat}
    (routed : Routed f indeg site b old start cursor finish) {target index : Nat} {instr : ssa.SsaInstr}
    (found : queuedAt finish.1 target index = some instr) :
    queuedAt start.1 target index = some instr ∨ Nonempty (Origin f indeg site b old target instr) := by
  induction routed with
  | initial => exact .inl found
  | next _ action prior =>
    rcases action.origin found with earlier | placed
    · exact prior earlier
    · exact .inr placed

theorem SourceScan.unvisited {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {start finish : SourceState} {cursor : Nat} (scanned : SourceScan f indeg site start cursor finish)
    (j : Nat) (later : cursor ≤ j) : finish.1.val[j]? = start.1.val[j]? := by
  induction scanned with
  | initial => rfl
  | next prior edit ih =>
    rw [edit.updated, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega)]
    exact ih (by omega)

theorem SourceScan.origin {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {start finish : SourceState} {cursor : Nat} (scanned : SourceScan f indeg site start cursor finish)
    {target index : Nat} {instr : ssa.SsaInstr} (found : queuedAt finish.2.1 target index = some instr) :
    queuedAt start.2.1 target index = some instr ∨
    ∃ (sourceBlock : Usize) (original : ssa.SsaBlock) (snapshot : Blocks), start.1.val[sourceBlock.val]? = some original ∧
      (snapshot.val[sourceBlock.val]?).map ssa.SsaBlock.term = some original.term ∧
      Nonempty (Origin { f with blocks := snapshot } indeg site sourceBlock original.instrs target instr) := by
  induction scanned with
  | initial => exact .inl found
  | next prior edit ih =>
    rcases edit.partitioned.origin found with earlier | origin
    · exact ih earlier
    · have original := (prior.unvisited _ (Nat.le_refl _)).symm.trans edit.source
      have inside := (List.getElem?_eq_some_iff.mp edit.source).1
      exact .inr ⟨_, edit.old, _, original, by
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]
        rfl, origin⟩

/-- The instruction at a prepended site comes from the original source
row chosen by the production partition. Its location is exact even when
earlier sources also moved instructions to this destination. -/
theorem Sweep.inserted_origin {before after : ssa.SsaFunction} {moves : U32}
    (sweep : Sweep before after moves) {target index : Nat}
    {prefixRow : Instructions} {instr : ssa.SsaInstr}
    (bucket : sweep.queued.val[target]? = some prefixRow) (inserted : prefixRow.val[index]? = some instr) :
    ∃ (sourceBlock : Usize) (original : ssa.SsaBlock) (snapshot : Blocks), before.blocks.val[sourceBlock.val]? = some original ∧
      (snapshot.val[sourceBlock.val]?).map ssa.SsaBlock.term = some original.term ∧
      Nonempty (Origin { before with blocks := snapshot } sweep.indeg sweep.site
        sourceBlock original.instrs target instr) := by
  have found : queuedAt sweep.queued target index = some instr := by
    simp [queuedAt, bucket, inserted]
  rcases sweep.scanned.origin found with initial | placed
  · unfold queuedAt at initial
    rw [sweep.empty, List.getElem?_replicate] at initial
    split at initial <;> simp [alloc.vec.Vec.new] at initial
  · exact placed

/-- A source keeps an ordered subsequence of its actual original
instruction vector. Each scan decision moves a whole instruction. -/
theorem Routed.retained_sublist {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {b : Usize} {old : Instructions} {start finish : PartitionState} {cursor : Nat}
    (scanned : Routed f indeg site b old start cursor finish) :
    List.Sublist finish.2.2.val (start.2.2.val ++ old.val.take cursor) := by
  induction scanned with
  | initial => simp
  | @next k previous after prior action ih =>
    cases action with
    | kept _ source contents =>
      have atIndex := List.getElem?_eq_some_iff.mp source
      simp only at ih ⊢
      rw [contents, List.take_succ_eq_append_getElem atIndex.1, atIndex.2, ← List.append_assoc]
      exact ih.append_right _
    | queued _ _ source _ _ _ =>
      have atIndex := List.getElem?_eq_some_iff.mp source
      simp only at ih ⊢
      rw [List.take_succ_eq_append_getElem atIndex.1, atIndex.2, ← List.append_assoc]
      exact ih.trans (List.sublist_append_left _ _)

theorem SourceEdit.retained_sublist {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {b : Usize} {before after : Blocks} {queued queuedAfter : Buckets} {count countAfter : U32}
    (edit : SourceEdit f indeg site b before after queued queuedAfter count countAfter) :
    List.Sublist edit.retained.val edit.old.instrs.val := by
  simpa [alloc.vec.Vec.with_capacity] using edit.partitioned.retained_sublist

/-- Source partition and destination installation preserve the entire
block control table, including entry parameters and all terminators. -/
theorem Sweep.control_eq {before after : ssa.SsaFunction} {moves : U32}
    (sweep : Sweep before after moves) : control after.blocks = control before.blocks := by
  have lengths : after.blocks.val.length = before.blocks.val.length :=
    (destination_scan sweep.inserted).1.trans sweep.scanned.row_count
  have keptLength : sweep.keep.val.length = before.blocks.val.length := sweep.scanned.row_count
  refine Eq.trans ?_ sweep.scanned.control_eq
  unfold control
  apply List.ext_getElem?
  intro j
  by_cases inside : j < before.blocks.val.length
  · obtain ⟨kept, _, installed, keptAt, _, placed, shape, _⟩ := sweep.destination j inside
    have id := congrArg ssa.SsaBlock.id shape
    have params := congrArg ssa.SsaBlock.params shape
    have term := congrArg ssa.SsaBlock.term shape
    simp [List.getElem?_map, keptAt, placed, id, params, term]
  · rw [List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_none (by rw [lengths]; omega), List.getElem?_eq_none (by rw [keptLength]; omega)]

end BeamcProofs.Opt.Extracted.SinkLayout

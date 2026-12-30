import BeamcCore.Opt.Stages
import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.Extracted.FactWorklist

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem clear_spec contains_eq insert_spec new_spec)
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok vidx_ok)

def pending (wl : opt.facts.Worklist) : List U32 :=
  wl.queue.val.drop wl.head.val

/-- The production worklist stores the unprocessed function IDs in its queue
suffix, with one bit for each ID in that suffix. -/
structure QueueValid (wl : opt.facts.Worklist) : Prop where
  cursor : wl.head.val ≤ wl.queue.val.length
  unique : (pending wl).Nodup
  contains : ∀ id : U32, bmem wl.in_queue id.val = true ↔ id ∈ pending wl

theorem new_valid {size : Usize} {wl : opt.facts.Worklist}
    (ran : opt.facts.Worklist.new size = ok wl) : QueueValid wl := by
  simp only [opt.facts.Worklist.new] at ran
  obtain ⟨bits, created, result⟩ := (bind_eq_ok _ _ _).mp ran
  cases Result.ok_injective result
  obtain ⟨initial, made, empty⟩ := new_spec size
  cases Result.ok_injective (created.symm.trans made)
  exact ⟨by simp [alloc.vec.Vec.new], by simp [pending, alloc.vec.Vec.new], fun id => by
    simp [pending, alloc.vec.Vec.new, empty id.val]⟩

theorem push_pending {wl next : opt.facts.Worklist} {fi : Usize}
    (valid : QueueValid wl) (fits : (UScalar.cast .U32 fi).val = fi.val)
    (ran : opt.facts.Worklist.push wl fi = ok next) :
    QueueValid next ∧ (UScalar.cast .U32 fi ∈ pending next) ∧
      ∀ id, id ∈ pending wl → id ∈ pending next := by
  obtain ⟨bits, inserted, update⟩ := insert_spec wl.in_queue fi
  simp only [opt.facts.Worklist.push, inserted, bind_ok] at ran
  by_cases present : UScalar.cast .U32 fi ∈ pending wl
  · have bit := (valid.contains _).2 present
    rw [fits] at bit
    simp only [bit, Bool.not_true] at ran
    cases Result.ok_injective ran
    refine ⟨⟨valid.cursor, valid.unique, fun id => ?_⟩, present, fun _ member => member⟩
    change bmem bits id.val = true ↔ id ∈ pending wl
    rw [update]
    by_cases same : id.val = fi.val
    · have equal : id = UScalar.cast .U32 fi := UScalar.eq_of_val_eq (same.trans fits.symm)
      subst id
      simp only [bit, fits, Bool.true_or, true_iff]
      exact present
    · simpa only [same, decide_false, Bool.or_false] using valid.contains id
  · have bit : bmem wl.in_queue fi.val = false := by
      have noBit : ¬bmem wl.in_queue fi.val = true := by
        rw [← fits]
        exact fun bit => present ((valid.contains _).1 bit)
      exact Bool.eq_false_iff.mpr noBit
    simp only [bit, Bool.not_false, lift, bind_ok] at ran
    obtain ⟨queue, pushed, returned⟩ := (bind_eq_ok _ _ _).mp ran
    cases Result.ok_injective returned
    have shape := push_ok _ _ _ pushed
    have after : pending { wl with queue, in_queue := bits } =
        pending wl ++ [UScalar.cast .U32 fi] := by
      unfold pending
      rw [shape, List.drop_append_of_le_length valid.cursor]
    refine ⟨⟨?_, ?_, fun id => ?_⟩, by simp [after], fun id member => by simp [after, member]⟩
    · change wl.head.val ≤ queue.val.length
      rw [shape, List.length_append]
      exact valid.cursor.trans (Nat.le_add_right _ _)
    · rw [after]
      exact List.nodup_append.mpr ⟨valid.unique, by simp, fun _ old _ new equal =>
        present ((equal.trans (List.mem_singleton.mp new)) ▸ old)⟩
    · change bmem bits id.val = true ↔ id ∈ pending { wl with queue, in_queue := bits }
      rw [update, after]
      simp only [Bool.or_eq_true, decide_eq_true_eq, valid.contains id, List.mem_append,
        List.mem_singleton]
      exact or_congr_right ⟨fun same => UScalar.eq_of_val_eq (same.trans fits.symm),
        fun equal => (congrArg UScalar.val equal).trans fits⟩

theorem advance_pending {wl : opt.facts.Worklist} {id : U32} {nextHead : Usize}
    {bits : opt.util.BitSet}
    (valid : QueueValid wl)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) wl.queue wl.head = ok id)
    (advanced : wl.head + 1#usize = ok nextHead)
    (cleared : opt.util.BitSet.clear_bit wl.in_queue (UScalar.cast .Usize id) = ok bits) :
    let next := { wl with head := nextHead, in_queue := bits }
    QueueValid next ∧ pending wl = id :: pending next := by
  obtain ⟨inside, readAt⟩ := vidx_ok _ _ _ read
  have nextIndex := add1_ok _ _ advanced
  have shape : pending wl = id :: pending { wl with head := nextHead, in_queue := bits } := by
    unfold pending
    change wl.queue.val.drop wl.head.val = id :: wl.queue.val.drop nextHead.val
    rw [nextIndex, List.drop_eq_getElem_cons inside, readAt]
  have unique := valid.unique
  rw [shape] at unique
  obtain ⟨absent, distinct⟩ := List.nodup_cons.mp unique
  obtain ⟨stored, set, update⟩ := clear_spec wl.in_queue (UScalar.cast .Usize id)
  cases Result.ok_injective (cleared.symm.trans set)
  refine ⟨⟨show nextHead.val ≤ wl.queue.val.length by omega, distinct, fun query => ?_⟩, shape⟩
  change bmem bits query.val = true ↔ query ∈ pending { wl with head := nextHead, in_queue := bits }
  rw [update, cast_usize]
  simp only [Bool.and_eq_true, decide_eq_true_eq, valid.contains query, shape, List.mem_cons]
  constructor
  · rintro ⟨same | present, different⟩
    · exact False.elim (different (congrArg UScalar.val same))
    · exact present
  · intro present
    exact ⟨.inr present, fun same => absent (UScalar.eq_of_val_eq same ▸ present)⟩

private theorem caller_index_roundtrip (id : U32) :
    UScalar.cast .U32 (UScalar.cast .Usize id) = id := by
  apply UScalar.eq_of_val_eq
  simp

/-- Applying one downgrade queues every live caller in the reverse-call row
and preserves the callers and other functions already pending. -/
theorem callers_requeued {callers : alloc.vec.Vec U32} {before after : opt.facts.Worklist}
    {live dirty changed : opt.util.BitSet} {start stop : Usize}
    (valid : QueueValid before)
    (ran : opt.facts.CheckRun.step_loop1_loop0 callers before live dirty start stop =
      ok (after, changed)) :
    QueueValid after ∧ (∀ id, id ∈ pending before → id ∈ pending after) ∧
      ∀ (i : Usize) id, start.val ≤ i.val → i.val < stop.val →
        callers.val[i.val]? = some id → bmem live id.val = true → id ∈ pending after := by
  unfold opt.facts.CheckRun.step_loop1_loop0 at ran
  refine loop_partial _
    (fun state : opt.facts.Worklist × opt.util.BitSet × Usize =>
      QueueValid state.1 ∧ (∀ id, id ∈ pending before → id ∈ pending state.1) ∧
        ∀ (i : Usize) id, start.val ≤ i.val → i.val < state.2.2.val →
          callers.val[i.val]? = some id → bmem live id.val = true → id ∈ pending state.1)
    (fun result => QueueValid result.1 ∧ (∀ id, id ∈ pending before → id ∈ pending result.1) ∧
      ∀ (i : Usize) id, start.val ≤ i.val → i.val < stop.val →
        callers.val[i.val]? = some id → bmem live id.val = true → id ∈ pending result.1)
    ?_ _ ⟨valid, fun _ member => member, by
      intro i _ lower upper
      change i.val < start.val at upper
      omega⟩ _ ran
  rintro ⟨queue, marked, cursor⟩ ⟨queueValid, old, prior⟩
  constructor
  · intro result stopped
    simp only [opt.facts.CheckRun.step_loop1_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok, lift, bind_ok] at stopped
    · rename_i complete
      cases Result.ok_injective stopped
      have bound : stop.val ≤ cursor.val := by simpa using complete
      exact ⟨queueValid, old, fun i id lower upper => prior i id lower (show i.val < cursor.val by omega)⟩
  · rintro ⟨next, _, nextIndex⟩ advanced
    simp only [opt.facts.CheckRun.step_loop1_loop0.body] at advanced
    split at advanced
    · obtain ⟨caller, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [lift, bind_ok] at advanced
      obtain ⟨⟨_, _⟩, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [contains_eq, cast_usize, bind_ok] at advanced
      obtain ⟨updated, queued, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      have stepIndex := add1_ok _ _ moved
      have update : QueueValid next ∧ (bmem live caller.val = true → caller ∈ pending next) ∧
          ∀ id, id ∈ pending queue → id ∈ pending next := by
        split at queued
        · obtain ⟨validNext, callerPending, keep⟩ := push_pending queueValid
            (by rw [caller_index_roundtrip, cast_usize]) queued
          exact ⟨validNext, fun _ => caller_index_roundtrip caller ▸ callerPending, keep⟩
        · rename_i inactive
          cases Result.ok_injective queued
          exact ⟨queueValid, fun active => False.elim (inactive active), fun _ member => member⟩
      refine ⟨update.1, fun id member => update.2.2 id (old id member),
        fun i id lower upper atIndex active => ?_⟩
      change i.val < nextIndex.val at upper
      by_cases same : i.val = cursor.val
      · have equal : i = cursor := UScalar.eq_of_val_eq same
        subst i
        obtain ⟨inside, atCursor⟩ := vidx_ok _ _ _ read
        rw [List.getElem?_eq_getElem inside, ← atCursor] at atIndex
        cases Option.some.inj atIndex
        exact update.2.1 active
      · exact update.2.2 id (prior i id lower (show i.val < cursor.val by omega) atIndex active)
    · cases Result.ok_injective advanced

/-- Live discovery preserves existing queue entries and queues each newly
discovered function. -/
structure LiveGrowth (beforeLive : opt.util.BitSet) (before : opt.facts.Worklist)
    (afterLive : opt.util.BitSet) (after : opt.facts.Worklist) : Prop where
  valid : QueueValid after
  keep : ∀ id, id ∈ pending before → id ∈ pending after
  monotone : ∀ id : U32, bmem beforeLive id.val = true → bmem afterLive id.val = true
  enqueue : ∀ id : U32, bmem beforeLive id.val = false → bmem afterLive id.val = true →
    id ∈ pending after

theorem LiveGrowth.refl {live : opt.util.BitSet} {wl : opt.facts.Worklist}
    (valid : QueueValid wl) : LiveGrowth live wl live wl :=
  ⟨valid, fun _ present => present, fun _ active => active, fun _ inactive active => by simp_all⟩

theorem LiveGrowth.trans {a b c : opt.util.BitSet} {w x y : opt.facts.Worklist}
    (first : LiveGrowth a w b x) (second : LiveGrowth b x c y) : LiveGrowth a w c y := by
  refine ⟨second.valid, fun id found => second.keep id (first.keep id found),
    fun id active => second.monotone id (first.monotone id active), fun id inactive active => ?_⟩
  cases intermediate : bmem b id.val
  · exact second.enqueue id intermediate active
  · exact second.keep id (first.enqueue id inactive intermediate)

private theorem grow_inserted {live liveNext : opt.util.BitSet} {wl wlNext : opt.facts.Worklist}
    {id : U32}
    (update : ∀ i, bmem liveNext i = (bmem live i || decide (i = id.val)))
    (valid : QueueValid wlNext) (keep : ∀ f, f ∈ pending wl → f ∈ pending wlNext)
    (queued : bmem live id.val = false → id ∈ pending wlNext) :
    LiveGrowth live wl liveNext wlNext := by
  refine ⟨valid, keep, fun f liveNow => by simp only [update, liveNow, Bool.true_or],
    fun f absent added => ?_⟩
  simp only [update, absent, Bool.false_or, decide_eq_true_eq] at added
  have same : f = id := UScalar.eq_of_val_eq added
  subst f
  exact queued absent

private theorem grow_scan_block {facts result : opt.facts.Facts} {count fi cursor : Usize}
    {calls : alloc.vec.Vec (U32 × U32)} {live liveNext : opt.util.BitSet}
    {wl wlNext : opt.facts.Worklist} {st stNext : opt.util.Stack U32}
    (valid : QueueValid wl)
    (ran : opt.facts.extend_live_loop0_loop0 facts live wl count st fi calls cursor =
      ok (result, liveNext, wlNext, stNext)) : LiveGrowth live wl liveNext wlNext := by
  unfold opt.facts.extend_live_loop0_loop0 at ran
  refine loop_partial _
    (fun state : opt.util.BitSet × opt.facts.Worklist × opt.util.Stack U32 × Usize =>
      LiveGrowth live wl state.1 state.2.1)
    (fun state => LiveGrowth live wl state.2.1 state.2.2.1) ?_ _ (LiveGrowth.refl valid) _ ran
  rintro ⟨active, queue, stack, i⟩ grown
  constructor
  · intro final stopped
    simp only [opt.facts.extend_live_loop0_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok, lift, bind_ok] at stopped
    · cases Result.ok_injective stopped
      exact grown
  · intro next advanced
    simp only [opt.facts.extend_live_loop0_loop0.body] at advanced
    split at advanced
    · obtain ⟨⟨_, callee⟩, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [lift, bind_ok] at advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨activeNext, queueNext, _⟩, insert, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      apply grown.trans
      split at insert
      · split at insert
        · obtain ⟨bits, marked, update⟩ := insert_spec active (UScalar.cast .Usize callee)
          simp only [cast_usize] at update
          simp only [marked, bind_ok] at insert
          obtain ⟨⟨_, _⟩, enqueued, insert⟩ := (bind_eq_ok _ _ _).mp insert
          cases Result.ok_injective insert
          split at enqueued
          · obtain ⟨_, pushed, enqueued⟩ := (bind_eq_ok _ _ _).mp enqueued
            obtain ⟨_, _, enqueued⟩ := (bind_eq_ok _ _ _).mp enqueued
            cases Result.ok_injective enqueued
            obtain ⟨result, present, keep⟩ := push_pending grown.valid
              (by rw [caller_index_roundtrip, cast_usize]) pushed
            exact grow_inserted update result keep (fun _ => caller_index_roundtrip callee ▸ present)
          · rename_i already
            cases Result.ok_injective enqueued
            exact grow_inserted update grown.valid (fun _ present => present) (fun absent =>
              False.elim (already (by simp [absent])))
        · cases Result.ok_injective insert
          exact LiveGrowth.refl grown.valid
      · cases Result.ok_injective insert
        exact LiveGrowth.refl grown.valid
    · cases Result.ok_injective advanced

theorem extend_live_growth {info : opt.facts.CallInfo} {facts : opt.facts.Facts} {root : Usize}
    {live liveNext : opt.util.BitSet} {wl wlNext : opt.facts.Worklist}
    (valid : QueueValid wl)
    (ran : opt.facts.extend_live info facts live wl root = ok (liveNext, wlNext)) :
    LiveGrowth live wl liveNext wlNext := by
  simp only [opt.facts.extend_live] at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  simp only [lift, bind_ok] at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  unfold opt.facts.extend_live_loop0 at ran
  refine loop_partial _
    (fun state : opt.facts.Facts × opt.util.BitSet × opt.facts.Worklist × opt.util.Stack U32 =>
      LiveGrowth live wl state.2.1 state.2.2.1)
    (fun result => LiveGrowth live wl result.1 result.2) ?_ _ (LiveGrowth.refl valid) _ ran
  rintro ⟨valueFacts, active, queue, stack⟩ grown
  constructor
  · intro final stopped
    simp only [opt.facts.extend_live_loop0.body] at stopped
    obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
    split at stopped
    · cases Result.ok_injective stopped
      exact grown
    · simp [bind_eq_ok, lift, bind_ok] at stopped
  · intro next advanced
    simp only [opt.facts.extend_live_loop0.body] at advanced
    obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
    split at advanced
    · cases Result.ok_injective advanced
    · obtain ⟨⟨_, _⟩, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [lift, bind_ok] at advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _, _, _⟩, scanned, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      exact grown.trans (grow_scan_block grown.valid scanned)

theorem make_live_growth {info : opt.facts.CallInfo} {facts : opt.facts.Facts} {fi : Usize}
    {live liveNext : opt.util.BitSet} {wl wlNext : opt.facts.Worklist}
    (valid : QueueValid wl) (fits : (UScalar.cast .U32 fi).val = fi.val)
    (ran : opt.facts.make_live info facts live wl fi = ok (liveNext, wlNext)) :
    LiveGrowth live wl liveNext wlNext := by
  obtain ⟨bits, marked, update⟩ := insert_spec live fi
  simp only [opt.facts.make_live, marked, bind_ok] at ran
  change (if (!bmem live fi.val) = true then do
      let queue ← opt.facts.Worklist.push wl fi
      opt.facts.extend_live info facts bits queue fi
    else ok (bits, wl)) = ok (liveNext, wlNext) at ran
  have bitsUpdate : ∀ i, bmem bits i = (bmem live i || decide (i = (UScalar.cast .U32 fi).val)) := by
    simpa only [fits] using update
  split at ran
  · obtain ⟨queue, pushed, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨queueValid, present, keep⟩ := push_pending valid fits pushed
    exact (grow_inserted bitsUpdate queueValid keep (fun _ => present)).trans
      (extend_live_growth queueValid ran)
  · rename_i already
    cases Result.ok_injective ran
    refine grow_inserted bitsUpdate valid (fun _ present => present) (fun absent => ?_)
    have bit : bmem live fi.val = false := by simpa only [fits] using absent
    exact False.elim (already (by simp [bit]))

theorem new_run_queues {p : ssa.SsaProgram} {facts : opt.facts.Facts}
    {info : opt.facts.CallInfo} {defs : alloc.vec.Vec (alloc.vec.Vec opt.cfg.DefSite)}
    {run : opt.facts.CheckRun}
    (fits : ∀ i : Usize, i.val < p.functions.val.length → (UScalar.cast .U32 i).val = i.val)
    (ran : opt.facts.CheckRun.new p facts defs info = ok run) :
    QueueValid run.wl ∧ ∀ id : U32, bmem run.live id.val = true → id ∈ pending run.wl := by
  simp only [opt.facts.CheckRun.new] at ran
  obtain ⟨queue, created, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨live, initLive, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _, _⟩, roots, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases Result.ok_injective ran
  obtain ⟨initial, made, empty⟩ := new_spec (alloc.vec.Vec.len p.functions)
  cases Result.ok_injective (initLive.symm.trans made)
  unfold opt.facts.CheckRun.new_loop at roots
  refine loop_partial _
    (fun state : opt.facts.Worklist × opt.util.BitSet × Usize =>
      QueueValid state.1 ∧ ∀ id : U32, bmem state.2.1 id.val = true → id ∈ pending state.1)
    (fun state : opt.facts.CallInfo × opt.facts.Worklist × opt.util.BitSet =>
      QueueValid state.2.1 ∧ ∀ id : U32, bmem state.2.2 id.val = true → id ∈ pending state.2.1)
    ?_ _ ⟨new_valid created, fun id active => by simp [empty id.val] at active⟩ _ roots
  rintro ⟨current, active, cursor⟩ ⟨ready, enqueued⟩
  constructor
  · intro result stopped
    simp only [opt.facts.CheckRun.new_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ⟨ready, enqueued⟩
  · intro next advanced
    simp only [opt.facts.CheckRun.new_loop.body] at advanced
    split at advanced
    · rename_i inside
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨newQueue, newLive⟩, discovered, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      split at discovered
      · obtain ⟨⟨_, _⟩, grew, discovered⟩ := (bind_eq_ok _ _ _).mp discovered
        cases Result.ok_injective discovered
        have growth := make_live_growth ready (fits cursor (by simpa using inside)) grew
        refine ⟨growth.valid, fun id isLive => ?_⟩
        cases previously : bmem active id.val
        · exact growth.enqueue id previously isLive
        · exact growth.keep id (enqueued id previously)
      · cases Result.ok_injective discovered
        exact ⟨ready, enqueued⟩
    · cases Result.ok_injective advanced

/-- A function appearing in the reverse-call row consumed by a downgrade. -/
def ReverseCaller (table : opt.facts.Callers) (callee caller : U32) : Prop :=
  ∃ first stop : U32, ∃ i : Usize,
    table.start.val[callee.val]? = some first ∧
    table.start.val[callee.val + 1]? = some stop ∧
    first.val ≤ i.val ∧ i.val < stop.val ∧ table.list.val[i.val]? = some caller

private theorem downgrade_discovers {info : opt.facts.CallInfo} {facts : opt.facts.Facts}
    {live nextLive : opt.util.BitSet} {wl next : opt.facts.Worklist} {id : U32}
    (valid : QueueValid wl)
    (ran : (if bmem live id.val = true then do
        let queue ← opt.facts.Worklist.push wl (UScalar.cast .Usize id)
        let (discovered, withNew) ← opt.facts.extend_live info facts live queue (UScalar.cast .Usize id)
        ok (withNew, discovered)
      else ok (wl, live)) = ok (next, nextLive)) :
    LiveGrowth live wl nextLive next ∧ (bmem live id.val = true → id ∈ pending next) := by
  split at ran
  · obtain ⟨queue, pushed, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _⟩, discovered, ran⟩ := (bind_eq_ok _ _ _).mp ran
    cases Result.ok_injective ran
    obtain ⟨queueValid, present, keep⟩ := push_pending valid
      (by rw [caller_index_roundtrip, cast_usize]) pushed
    have grew := extend_live_growth queueValid discovered
    refine ⟨⟨grew.valid, fun j queued => grew.keep j (keep j queued), grew.monotone, grew.enqueue⟩,
      fun _ => grew.keep id (caller_index_roundtrip id ▸ present)⟩
  · rename_i inactive
    cases Result.ok_injective ran
    exact ⟨LiveGrowth.refl valid, fun active => False.elim (inactive active)⟩

/-- A production downgrade queues its live target and its live reverse callers.
Live discovery and the reverse-call scan both preserve pending work. -/
theorem downgrade_queues_affected {p : ssa.SsaProgram} {info : opt.facts.CallInfo}
    {list : alloc.vec.Vec U32} {facts nextFacts : opt.facts.Facts}
    {wl next : opt.facts.Worklist} {live nextLive dirty nextDirty : opt.util.BitSet}
    {version nextVersion id : U32} {cursor nextIndex : Usize}
    (valid : QueueValid wl) (entry : list.val[cursor.val]? = some id)
    (accepted : bmem facts.accepted id.val = true)
    (ran : opt.facts.CheckRun.step_loop1.body info p list facts wl live version dirty cursor =
      ok (cont (nextFacts, next, nextLive, nextVersion, nextDirty, nextIndex))) :
    nextIndex.val = cursor.val + 1 ∧
    opt.facts.Facts.downgrade facts p (UScalar.cast .Usize id) = ok nextFacts ∧
    LiveGrowth live wl nextLive next ∧
      ∀ caller : U32, bmem nextLive caller.val = true →
        (caller = id ∨ ReverseCaller info.callers id caller) → caller ∈ pending next := by
  simp only [opt.facts.CheckRun.step_loop1.body] at ran
  split at ran
  · obtain ⟨actual, read, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨inside, stored⟩ := vidx_ok _ _ _ read
    rw [List.getElem?_eq_getElem inside, ← stored] at entry
    have same := Option.some.inj entry
    rw [same] at ran
    simp only [lift, contains_eq, cast_usize, accepted, bind_ok, ite_true] at ran
    obtain ⟨_, lowered, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨queued, discovered⟩, grew, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨first, readFirst, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨following, moved, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨last, readLast, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _⟩, callers, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, advanced, ran⟩ := (bind_eq_ok _ _ _).mp ran
    cases Result.ok_injective ran
    obtain ⟨discovery, selfQueued⟩ := downgrade_discovers valid grew
    obtain ⟨queueValid, keep, allCallers⟩ := callers_requeued discovery.valid callers
    refine ⟨add1_ok _ _ advanced, lowered,
      ⟨queueValid, fun j found => keep j (discovery.keep j found), discovery.monotone,
      fun j wasDead isLive => keep j (discovery.enqueue j wasDead isLive)⟩, fun caller isLive => ?_⟩
    rintro (same | ⟨startAt, stopAt, pos, starts, stops, lower, upper, listed⟩)
    · subst caller
      cases previously : bmem live id.val
      · exact keep id (discovery.enqueue id previously isLive)
      · exact keep id (selfQueued previously)
    · obtain ⟨insideStart, storedStart⟩ := vidx_ok _ _ _ readFirst
      obtain ⟨insideStop, storedStop⟩ := vidx_ok _ _ _ readLast
      have start : info.callers.start.val[id.val]? = some first := by
        simpa only [cast_usize] using (List.getElem?_eq_some_iff.mpr ⟨insideStart, storedStart.symm⟩)
      have nextPosition := add1_ok _ _ moved
      rw [cast_usize] at nextPosition
      have stop : info.callers.start.val[id.val + 1]? = some last := by
        rw [← nextPosition]
        exact List.getElem?_eq_some_iff.mpr ⟨insideStop, storedStop.symm⟩
      have startSame := Option.some.inj (starts.symm.trans start)
      have stopSame := Option.some.inj (stops.symm.trans stop)
      exact allCallers pos caller (by simpa only [cast_usize, startSame] using lower)
        (by simpa only [cast_usize, stopSame] using upper) listed isLive
  · cases Result.ok_injective ran

end BeamcProofs.Opt.Extracted.FactWorklist

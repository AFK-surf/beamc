import BeamcProofs.Opt.Extracted.FactWorklist
import BeamcProofs.Opt.Extracted.FactDowngrade
import BeamcProofs.Opt.FactsCheckSound

namespace BeamcProofs.Opt.Extracted.FactLive

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem contains_eq insert_spec new_spec)
open BeamcCore.Opt.FactsCheckProofs (Exec)
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize vidx_ok)

private abbrev Bits := opt.util.BitSet
private abbrev Stack := opt.util.Stack U32
private abbrev Queue := opt.facts.Worklist
private abbrev Calls := alloc.vec.Vec opt.facts.FunctionCalls

/-- The actual live bitmap includes the in-range direct callees of each
live function at its executable call sites. -/
def Closed (calls : Calls) (facts : opt.facts.Facts) (live : Bits) : Prop :=
  ∀ (caller : U32) row, calls.val[caller.val]? = some row → bmem live caller.val = true →
    ∀ block callee : U32, (block, callee) ∈ row.calls.val → callee.val < calls.val.length →
      Exec facts caller.val block.val → bmem live callee.val = true

private structure StackGrowth (old now : Bits) (work next : Stack) : Prop where
  bound : next.len.val ≤ next.items.val.length
  monotone : ∀ i, bmem old i = true → bmem now i = true
  keep : ∀ id, id ∈ Extracted.pending work → id ∈ Extracted.pending next
  pushed : ∀ id : U32, bmem old id.val = false → bmem now id.val = true →
    id ∈ Extracted.pending next

private theorem StackGrowth.refl {bits : Bits} {s : Stack}
    (bounded : s.len.val ≤ s.items.val.length) : StackGrowth bits bits s s :=
  ⟨bounded, fun _ active => active, fun _ found => found, fun _ absent active => by simp_all⟩

private theorem StackGrowth.trans {a b c : Bits} {s t u : Stack}
    (ab : StackGrowth a b s t) (bc : StackGrowth b c t u) : StackGrowth a c s u := by
  refine ⟨bc.bound, fun i yes => bc.monotone i (ab.monotone i yes),
    fun id found => bc.keep id (ab.keep id found), fun id absent active => ?_⟩
  cases between : bmem b id.val
  · exact bc.pushed id between active
  · exact bc.keep id (ab.pushed id absent between)

private theorem roundtrip (id : U32) : UScalar.cast .U32 (UScalar.cast .Usize id) = id := by
  apply UScalar.eq_of_val_eq
  simp

private theorem discover {old now : Bits} {s t : Stack} {q q' : Queue} {callee : U32}
    (bounded : s.len.val ≤ s.items.val.length)
    (ran : (do
      let (fresh, bits) ← old.insert (UScalar.cast .Usize callee)
      let (queue, stack) ← if fresh then do
        let added ← q.push (UScalar.cast .Usize callee)
        let pending ← opt.util.Stack.push core.marker.CopyU32 s
          (UScalar.cast .U32 (UScalar.cast .Usize callee))
        ok (added, pending)
      else ok (q, s)
      ok (bits, queue, stack)) = ok (now, q', t)) :
    StackGrowth old now s t ∧ bmem now callee.val = true := by
  obtain ⟨bits, marked, update⟩ := insert_spec old (UScalar.cast .Usize callee)
  simp only [cast_usize] at update
  simp only [marked, bind_ok, roundtrip, cast_usize] at ran
  change (do
    let (queue, stack) ← if (!bmem old callee.val) = true then do
      let added ← q.push (UScalar.cast .Usize callee)
      let pending ← opt.util.Stack.push core.marker.CopyU32 s callee
      ok (added, pending)
    else ok (q, s)
    ok (bits, queue, stack)) = ok (now, q', t) at ran
  cases prior : bmem old callee.val
  · simp only [prior, Bool.not_false, ite_true] at ran
    obtain ⟨⟨_, _⟩, pushed, ran⟩ := (bind_eq_ok _ _ _).mp ran
    cases Result.ok_injective ran
    obtain ⟨_, _, pushed⟩ := (bind_eq_ok _ _ _).mp pushed
    obtain ⟨_, pushed, equality⟩ := (bind_eq_ok _ _ _).mp pushed
    cases Result.ok_injective equality
    obtain ⟨bound, shape⟩ := stack_push_pending bounded pushed
    refine ⟨⟨bound, fun i active => by simp [update, active],
      fun id found => by simp [shape, found], fun id absent active => ?_⟩,
      by simp [update]⟩
    have same : id.val = callee.val := by simpa [update, absent] using active
    have sameId := UScalar.eq_of_val_eq same
    simp [shape, sameId]
  · simp only [prior, Bool.not_true, Bool.false_eq_true, ite_false, bind_ok] at ran
    cases Result.ok_injective ran
    refine ⟨⟨bounded, fun i active => by simp [update, active], fun _ found => found,
      fun id absent active => ?_⟩, by simp [update]⟩
    have same : id.val = callee.val := by simpa [update, absent] using active
    simp [same, prior] at absent

private def ScanPrefix (calls : List (U32 × U32)) (n caller : Nat)
    (facts : opt.facts.Facts) (bits : Bits) (cursor : Nat) : Prop :=
  ∀ i < cursor, ∀ block callee : U32, calls[i]? = some (block, callee) →
    callee.val < n → Exec facts caller block.val → bmem bits callee.val = true

private theorem scan_calls {facts result : opt.facts.Facts} {count fi : Usize}
    {calls : alloc.vec.Vec (U32 × U32)} {live liveNext : Bits}
    {wl wlNext : Queue} {st stNext : Stack}
    (bounded : st.len.val ≤ st.items.val.length)
    (ran : opt.facts.extend_live_loop0_loop0 facts live wl count st fi calls 0#usize =
      ok (result, liveNext, wlNext, stNext)) :
    result = facts ∧ StackGrowth live liveNext st stNext ∧
      ∀ block callee : U32, (block, callee) ∈ calls.val → callee.val < count.val →
        Exec facts fi.val block.val → bmem liveNext callee.val = true := by
  unfold opt.facts.extend_live_loop0_loop0 at ran
  refine loop_partial _
    (fun state : Bits × Queue × Stack × Usize =>
      StackGrowth live state.1 st state.2.2.1 ∧
      ScanPrefix calls.val count.val fi.val facts state.1 state.2.2.2.val)
    (fun out => out.1 = facts ∧ StackGrowth live out.2.1 st out.2.2.2 ∧
      ∀ block callee : U32, (block, callee) ∈ calls.val → callee.val < count.val →
        Exec facts fi.val block.val → bmem out.2.1 callee.val = true) ?_ _
      ⟨StackGrowth.refl bounded, by intro i earlier; simp at earlier⟩ _ ran
  rintro ⟨active, queue, stack, cursor⟩ ⟨growth, previous⟩
  constructor
  · intro out stopped
    simp only [opt.facts.extend_live_loop0_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok, lift, bind_ok] at stopped
    · rename_i terminal
      cases Result.ok_injective stopped
      have exhausted : calls.val.length ≤ cursor.val := by simpa using terminal
      refine ⟨rfl, growth, fun block callee member within executes => ?_⟩
      obtain ⟨i, atRow⟩ := List.mem_iff_getElem?.mp member
      exact previous i ((List.getElem?_eq_some_iff.mp atRow).1.trans_le exhausted)
        block callee atRow within executes
  · rintro ⟨nextLive, nextQueue, nextStack, nextCursor⟩ advanced
    simp only [opt.facts.extend_live_loop0_loop0.body] at advanced
    split at advanced
    · obtain ⟨⟨block, callee⟩, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [lift, bind_ok] at advanced
      obtain ⟨bits, readBits, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      rw [contains_eq, bind_ok] at advanced
      obtain ⟨⟨_, _, _⟩, updated, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      have progress := add1_ok _ _ moved
      obtain ⟨inside, pair⟩ := vidx_ok _ _ _ read
      obtain ⟨insideBits, actualBits⟩ := vidx_ok _ _ _ readBits
      have actual : ∀ e, facts.exec.val[fi.val]? = some e → bits = e := by
        intro e atRow
        rw [List.getElem?_eq_getElem insideBits, ← actualBits] at atRow
        exact Option.some.inj atRow
      have discovered : StackGrowth active nextLive stack nextStack ∧
          (callee.val < count.val → Exec facts fi.val block.val → bmem nextLive callee.val = true) := by
        split at updated
        · split at updated
          · obtain ⟨change, marked⟩ := discover (s := stack) growth.bound updated
            exact ⟨change, fun _ _ => marked⟩
          · rename_i outOfRange
            cases Result.ok_injective updated
            exact ⟨StackGrowth.refl growth.bound, fun within _ =>
              False.elim (outOfRange (by simpa only [UScalar.lt_equiv, cast_usize] using within))⟩
        · rename_i disabled
          cases Result.ok_injective updated
          refine ⟨StackGrowth.refl growth.bound, fun _ ⟨e, found, executes⟩ => ?_⟩
          exact False.elim (disabled (by simpa only [cast_usize, actual e found] using executes))
      refine ⟨growth.trans discovered.1, fun i prior b c found within executes => ?_⟩
      change i < nextCursor.val at prior
      by_cases here : i = cursor.val
      · subst i
        rw [List.getElem?_eq_getElem inside, ← pair] at found
        cases Option.some.inj found
        exact discovered.2 within executes
      · exact discovered.1.monotone c.val
          (previous i (show i < cursor.val by omega) b c found within executes)
    · cases Result.ok_injective advanced

private def Scanned (calls : Calls) (facts : opt.facts.Facts) (live : Bits) (stack : Stack) : Prop :=
  ∀ (caller : U32) row, calls.val[caller.val]? = some row → bmem live caller.val = true →
    caller ∉ Extracted.pending stack →
    ∀ block callee : U32, (block, callee) ∈ row.calls.val → callee.val < calls.val.length →
      Exec facts caller.val block.val → bmem live callee.val = true

private theorem drain_stack {calls : Calls} {facts : opt.facts.Facts}
    {live liveNext : Bits} {wl wlNext : Queue} {stack : Stack}
    (bounded : stack.len.val ≤ stack.items.val.length)
    (covers : Scanned calls facts live stack)
    (ran : opt.facts.extend_live_loop0 calls facts live wl calls.len stack = ok (liveNext, wlNext)) :
    Closed calls facts liveNext ∧ ∀ i, bmem live i = true → bmem liveNext i = true := by
  unfold opt.facts.extend_live_loop0 at ran
  refine loop_partial _
    (fun state : opt.facts.Facts × Bits × Queue × Stack =>
      state.1 = facts ∧ state.2.2.2.len.val ≤ state.2.2.2.items.val.length ∧
      Scanned calls facts state.2.1 state.2.2.2 ∧
      ∀ i, bmem live i = true → bmem state.2.1 i = true)
    (fun out => Closed calls facts out.1 ∧ ∀ i, bmem live i = true → bmem out.1 i = true)
    ?_ _ ⟨rfl, bounded, covers, fun _ active => active⟩ _ ran
  rintro ⟨currentFacts, active, queue, currentStack⟩ ⟨rfl, _, scanned, kept⟩
  constructor
  · intro out stopped
    simp only [opt.facts.extend_live_loop0.body, opt.util.Stack.is_empty, bind_ok] at stopped
    split at stopped
    · rename_i empty
      cases Result.ok_injective stopped
      have zero : currentStack.len = 0#usize := of_decide_eq_true empty
      exact ⟨fun caller row found marked => scanned caller row found marked
        (by simp [Extracted.pending, zero]), kept⟩
    · simp [bind_eq_ok, lift, bind_ok] at stopped
  · rintro ⟨nextFacts, nextLive, nextQueue, nextStack⟩ advanced
    simp only [opt.facts.extend_live_loop0.body, opt.util.Stack.is_empty, bind_ok] at advanced
    split at advanced
    · cases Result.ok_injective advanced
    · obtain ⟨⟨id, rest⟩, taken, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [lift, bind_ok] at advanced
      obtain ⟨row, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _, _, _⟩, walked, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨restBound, pending⟩ := stack_take_pending taken
      obtain ⟨rfl, grew, targets⟩ := scan_calls restBound walked
      obtain ⟨inside, actual⟩ := vidx_ok _ _ _ read
      have sourceRow : calls.val[id.val]? = some row := by
        rw [← cast_usize id]
        exact List.getElem?_eq_some_iff.mpr ⟨inside, actual.symm⟩
      refine ⟨rfl, grew.bound, ?_, fun i seen => grew.monotone i (kept i seen)⟩
      intro caller callRow found marked absent block callee call inRange executable
      by_cases source : caller = id
      · subst caller
        cases Option.some.inj (sourceRow.symm.trans found)
        exact targets block callee call (by simpa using inRange)
          (by simpa only [cast_usize] using executable)
      · have old : bmem active caller.val = true := by
          cases seen : bmem active caller.val
          · exact False.elim (absent (grew.pushed caller seen marked))
          · rfl
        have unqueued : caller ∉ Extracted.pending currentStack := by
          rw [pending, List.mem_append, List.mem_singleton]
          exact fun present => present.elim (fun oldStack => absent (grew.keep caller oldStack)) source
        exact grew.monotone callee.val (scanned caller callRow found old unqueued block callee call inRange executable)

/-- Rescan the specified function and every newly discovered callee. The
starting bitmap can already be closed everywhere except the function being
rescanned, as it is after a live function is downgraded. -/
theorem extend_closed {info : opt.facts.CallInfo} {facts : opt.facts.Facts}
    {live liveNext : Bits} {wl wlNext : Queue} {root : Usize}
    (closedElsewhere : ∀ (caller : U32) row, info.calls.val[caller.val]? = some row →
      bmem live caller.val = true → caller ≠ UScalar.cast .U32 root →
      ∀ block callee : U32, (block, callee) ∈ row.calls.val →
        callee.val < info.calls.val.length → Exec facts caller.val block.val →
        bmem live callee.val = true)
    (ran : opt.facts.extend_live info facts live wl root = ok (liveNext, wlNext)) :
    Closed info.calls facts liveNext ∧ ∀ i, bmem live i = true → bmem liveNext i = true := by
  simp only [opt.facts.extend_live, opt.util.Stack.new, bind_ok, lift] at ran
  obtain ⟨stack, started, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨bound, shape⟩ := stack_push_pending (by simp) started
  have pendingRoot : Extracted.pending stack = [UScalar.cast .U32 root] := by
    simpa [Extracted.pending] using shape
  refine drain_stack bound (fun caller row found marked unqueued => ?_) ran
  exact closedElsewhere caller row found marked (by simpa [pendingRoot] using unqueued)

private theorem make_closed {info : opt.facts.CallInfo} {facts : opt.facts.Facts}
    {live liveNext : Bits} {wl wlNext : Queue} {root : Usize}
    (closed : Closed info.calls facts live)
    (fits : (UScalar.cast .U32 root).val = root.val)
    (ran : opt.facts.make_live info facts live wl root = ok (liveNext, wlNext)) :
    Closed info.calls facts liveNext ∧ bmem liveNext root.val = true ∧
      ∀ i, bmem live i = true → bmem liveNext i = true := by
  obtain ⟨bits, inserted, update⟩ := insert_spec live root
  simp only [opt.facts.make_live, inserted, bind_ok] at ran
  change (if (!bmem live root.val) = true then do
      let queue ← opt.facts.Worklist.push wl root
      opt.facts.extend_live info facts bits queue root
    else ok (bits, wl)) = ok (liveNext, wlNext) at ran
  have marked : bmem bits root.val = true := by simp [update]
  have keeps (i : Nat) (active : bmem live i = true) : bmem bits i = true := by
    simp [update, active]
  split at ran
  · obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    have elsewhere (caller : U32) row (found : info.calls.val[caller.val]? = some row)
        (active : bmem bits caller.val = true) (different : caller ≠ UScalar.cast .U32 root)
        (block callee : U32) (member : (block, callee) ∈ row.calls.val)
        (within : callee.val < info.calls.val.length) (exec : Exec facts caller.val block.val) :
        bmem bits callee.val = true := by
      have ne : caller.val ≠ root.val := by
        intro same
        exact different (UScalar.eq_of_val_eq (same.trans fits.symm))
      simp [update, ne] at active
      exact keeps _ (closed caller row found active block callee member within exec)
    obtain ⟨covered, grown⟩ := extend_closed elsewhere ran
    exact ⟨covered, grown _ marked, fun i active => grown i (keeps i active)⟩
  · rename_i already
    have present : bmem live root.val = true := by
      cases status : bmem live root.val
      · simp [status] at already
      · rfl
    have same : ∀ i, bmem bits i = bmem live i := by
      intro i
      rw [update]
      by_cases equal : i = root.val
      · simp [equal, present]
      · simp [equal]
    cases Result.ok_injective ran
    exact ⟨fun caller row found active block callee member inside executable => by
      rw [same] at active ⊢
      exact closed caller row found active block callee member inside executable, marked, keeps⟩

/-- Initialization handles every root bit and exhausts its direct-call traversal. -/
theorem initial_closed {p : ssa.SsaProgram} {facts : opt.facts.Facts}
    {info : opt.facts.CallInfo} {defs : alloc.vec.Vec (alloc.vec.Vec opt.cfg.DefSite)}
    {run : opt.facts.CheckRun}
    (fits : ∀ i : Usize, i.val < p.functions.val.length → (UScalar.cast .U32 i).val = i.val)
    (ran : opt.facts.CheckRun.new p facts defs info = ok run) :
    run.info = info ∧ run.facts = facts ∧ Closed info.calls facts run.live ∧
      ∀ i < p.functions.val.length, bmem info.roots i = true → bmem run.live i = true := by
  simp only [opt.facts.CheckRun.new] at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨initial, initialBits, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _, _⟩, roots, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases Result.ok_injective ran
  obtain ⟨_, empty, allFalse⟩ := new_spec p.functions.len
  cases Result.ok_injective (initialBits.symm.trans empty)
  unfold opt.facts.CheckRun.new_loop at roots
  refine loop_partial _
    (fun state : Queue × Bits × Usize =>
      Closed info.calls facts state.2.1 ∧
      ∀ i < state.2.2.val, bmem info.roots i = true → bmem state.2.1 i = true)
    (fun out => out.1 = info ∧ facts = facts ∧ Closed info.calls facts out.2.2 ∧
      ∀ i < p.functions.val.length, bmem info.roots i = true → bmem out.2.2 i = true)
    ?_ _ ⟨fun caller _ _ active => by simp [allFalse caller.val] at active,
      by intro i prior; simp at prior⟩ _ roots
  rintro ⟨queue, active, cursor⟩ ⟨closed, prior⟩
  constructor
  · intro out stopped
    simp only [opt.facts.CheckRun.new_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok, contains_eq, bind_ok] at stopped
    · rename_i terminal
      cases Result.ok_injective stopped
      have bound : p.functions.val.length ≤ cursor.val := by simpa using terminal
      exact ⟨rfl, rfl, closed, fun i inside => prior i (inside.trans_le bound)⟩
  · rintro ⟨q, live, next⟩ advanced
    simp only [opt.facts.CheckRun.new_loop.body] at advanced
    split at advanced
    · rename_i inside
      rw [contains_eq, bind_ok] at advanced
      obtain ⟨⟨_, _⟩, discovered, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      have progress := add1_ok _ _ moved
      have attach (i : Nat) (before : i < next.val) (marked : bmem info.roots i = true)
          (grow : ∀ j, bmem active j = true → bmem live j = true)
          (current : i = cursor.val → bmem live i = true) : bmem live i = true := by
        by_cases isCurrent : i = cursor.val
        · exact current isCurrent
        · exact grow _ (prior i (show i < cursor.val by omega) marked)
      split at discovered
      · obtain ⟨⟨_, _⟩, ran, discovered⟩ := (bind_eq_ok _ _ _).mp discovered
        cases Result.ok_injective discovered
        obtain ⟨newClosed, marked, grown⟩ := make_closed closed (fits cursor (by simpa using inside)) ran
        exact ⟨newClosed, fun i before found => attach i before found grown (fun same => same ▸ marked)⟩
      · rename_i unmarked
        cases Result.ok_injective discovered
        exact ⟨closed, fun i before found => attach i before found (fun _ seen => seen)
          (fun same => False.elim (unmarked (same ▸ found)))⟩
    · cases Result.ok_injective advanced

private theorem after_downgrade {p : ssa.SsaProgram} {calls : Calls}
    {facts changed : opt.facts.Facts} {active : Bits} {target : U32}
    (before : Closed calls facts active)
    (lowered : opt.facts.Facts.downgrade facts p (UScalar.cast .Usize target) = ok changed)
    (caller : U32) row (found : calls.val[caller.val]? = some row)
    (live : bmem active caller.val = true) (different : caller ≠ target)
    (block callee : U32) (member : (block, callee) ∈ row.calls.val)
    (inside : callee.val < calls.val.length) (executable : Exec changed caller.val block.val) :
    bmem active callee.val = true := by
  have other : (UScalar.cast .Usize target).val ≠ caller.val := by
    rw [cast_usize]
    exact fun equal => different (UScalar.eq_of_val_eq equal.symm)
  have execEq := (FactDowngrade.downgrade_other lowered other).2.2.1
  exact before caller row found live block callee member inside (by simpa only [Exec, execEq] using executable)

private theorem apply_marks_closed {p : ssa.SsaProgram} {info nextInfo : opt.facts.CallInfo}
    {marks : alloc.vec.Vec U32} {before after : opt.facts.Facts}
    {live nextLive dirty nextDirty : Bits} {wl next : Queue} {version nextVersion : U32}
    (initial : Closed info.calls before live)
    (ran : opt.facts.CheckRun.step_loop1 before info wl live version dirty p marks 0#usize =
      ok (after, nextInfo, next, nextLive, nextVersion, nextDirty)) :
    nextInfo = info ∧ Closed info.calls after nextLive ∧
      ∀ i, bmem live i = true → bmem nextLive i = true := by
  unfold opt.facts.CheckRun.step_loop1 at ran
  refine loop_partial _
    (fun state : opt.facts.Facts × Queue × Bits × U32 × Bits × Usize =>
      Closed info.calls state.1 state.2.2.1 ∧ ∀ i, bmem live i = true → bmem state.2.2.1 i = true)
    (fun out : opt.facts.Facts × opt.facts.CallInfo × Queue × Bits × U32 × Bits =>
      out.2.1 = info ∧ Closed info.calls out.1 out.2.2.2.1 ∧
      ∀ i, bmem live i = true → bmem out.2.2.2.1 i = true)
    ?_ _ ⟨initial, fun _ yes => yes⟩ _ ran
  rintro ⟨facts, queue, active, count, dirtyNow, cursor⟩ ⟨closed, monotone⟩
  constructor
  · intro out stopped
    simp only [opt.facts.CheckRun.step_loop1.body] at stopped
    split at stopped
    · simp [bind_eq_ok, lift, bind_ok] at stopped
    · cases Result.ok_injective stopped
      exact ⟨rfl, closed, monotone⟩
  · rintro ⟨newFacts, newQueue, newActive, newCount, newDirty, nextIndex⟩ advanced
    simp only [opt.facts.CheckRun.step_loop1.body] at advanced
    split at advanced
    · obtain ⟨target, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [lift, contains_eq, bind_ok] at advanced
      split at advanced
      · obtain ⟨changed, lowered, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨⟨_, _⟩, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨⟨_, _⟩, rescanned, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨⟨_, _⟩, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        cases Result.ok_injective advanced
        split at rescanned
        · obtain ⟨_, _, rescanned⟩ := (bind_eq_ok _ _ _).mp rescanned
          obtain ⟨⟨_, _⟩, scanned, rescanned⟩ := (bind_eq_ok _ _ _).mp rescanned
          cases Result.ok_injective rescanned
          obtain ⟨nextClosed, grew⟩ := extend_closed
            (fun caller row found seen different =>
              after_downgrade closed lowered caller row found seen
                (by simpa only [roundtrip] using different)) scanned
          exact ⟨nextClosed, fun i yes => grew i (monotone i yes)⟩
        · rename_i dormant
          cases Result.ok_injective rescanned
          refine ⟨fun caller row found seen => after_downgrade closed lowered caller row found seen ?_, monotone⟩
          intro equal
          subst caller
          exact dormant (by simpa only [cast_usize] using seen)
      · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        cases Result.ok_injective advanced
        exact ⟨closed, monotone⟩
    · cases Result.ok_injective advanced

private theorem step_closed {p : ssa.SsaProgram} {a b : opt.facts.CheckRun} {advanced : Bool}
    (initial : Closed a.info.calls a.facts a.live)
    (ran : opt.facts.CheckRun.step a p none = ok (advanced, b)) :
    b.info = a.info ∧ Closed a.info.calls b.facts b.live ∧
      ∀ i, bmem a.live i = true → bmem b.live i = true := by
  simp only [opt.facts.CheckRun.step] at ran
  split at ran
  · cases Result.ok_injective ran
    exact ⟨rfl, initial, fun _ active => active⟩
  · obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    simp only [lift, bind_ok] at ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _, _, _, _, _⟩, applied, ran⟩ := (bind_eq_ok _ _ _).mp ran
    cases Result.ok_injective ran
    exact apply_marks_closed initial applied

/-- Finishing the production queue preserves all live roots and closes the
call graph over the final executable rows, including downgraded functions. -/
theorem finish_closed {p : ssa.SsaProgram} {a b : opt.facts.CheckRun}
    (initial : Closed a.info.calls a.facts a.live)
    (ran : opt.facts.CheckRun.finish_loop0 a p true = ok b) :
    b.info = a.info ∧ Closed a.info.calls b.facts b.live ∧
      ∀ i, bmem a.live i = true → bmem b.live i = true := by
  unfold opt.facts.CheckRun.finish_loop0 at ran
  refine loop_partial _
    (fun state : opt.facts.CheckRun × Bool =>
      state.1.info = a.info ∧ Closed a.info.calls state.1.facts state.1.live ∧
      ∀ i, bmem a.live i = true → bmem state.1.live i = true)
    (fun result => result.info = a.info ∧ Closed a.info.calls result.facts result.live ∧
      ∀ i, bmem a.live i = true → bmem result.live i = true)
    ?_ _ ⟨rfl, initial, fun _ seen => seen⟩ _ ran
  rintro ⟨state, more⟩ ⟨info, closed, kept⟩
  constructor
  · intro out stopped
    simp only [opt.facts.CheckRun.finish_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ⟨info, closed, kept⟩
  · rintro ⟨next, advanced⟩ stepped
    simp only [opt.facts.CheckRun.finish_loop0.body] at stepped
    split at stepped
    · obtain ⟨⟨_, _⟩, ran, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      cases Result.ok_injective stepped
      obtain ⟨same, covered, grew⟩ := step_closed (info.symm ▸ closed) ran
      exact ⟨same.trans info, info ▸ covered, fun i yes => grew i (kept i yes)⟩
    · cases Result.ok_injective stepped

end BeamcProofs.Opt.Extracted.FactLive

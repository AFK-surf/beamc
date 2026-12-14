import BeamcProofs.Top.LiftHopF0AtStop
import BeamcProofs.Top.LiftHopF0Entry
import BeamcProofs.Top.LiftHopF0EntrySetup
import BeamcProofs.Top.LiftHopF0EntrySized
import BeamcProofs.Top.LiftHopSharedFacts
import BeamcProofs.Sim.BeamToSsa.LiftEdgeLandings

/-! **`FALLTHROUGH-SITE-F0` (Front C, batch 0).** A placement standing on the end of its open block
(the label that starts the next block) takes the fall-through jump: the source runs `jump (pc + 1)`,
the target runs the block's terminator `Jump next edge_args` (`FramePlacement.stop_edge` /
`stop_fetch`), then the compacted destination row's header (at most one `RedsCheck`), and both
stand at the first instruction of the next block, a frame placement
(`LiftEdgeLandings.fallthrough_label_production`). The edge arguments reading in the target frame is
the named sub-input `FALLTHROUGH-ARGS-READ` (owner G4-bsmatch, `RegistersAgree`). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Opt.Extracted

private theorem vidx_slice_ok {T : Type} (v : alloc.vec.Vec T) (k : Usize) (hk : k.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v k = ok (v.val[k.val]'hk) := by
  obtain ⟨x, hx, hxEq⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1 (alloc.vec.Vec.index_usize_spec v k hk)
  exact hxEq ▸ hx

private theorem usize_succ_ok (x : Usize) (h : x.val + 1 ≤ Usize.max) :
    ∃ z, x + 1#usize = ok z ∧ z.val = x.val + 1 := by
  obtain ⟨z, hz, hv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1 (Usize.add_spec (x := x) (y := 1#usize) (by simpa using h))
  exact ⟨z, hz, by simpa using hv⟩

private theorem push_ok' {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  obtain ⟨v', hv', hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1 (alloc.vec.Vec.push_spec v x (by scalar_tac))
  exact ⟨v', hv', hval⟩

/-- Whether an instruction carries a mid-block edge (`instr_edge` gives a target). -/
noncomputable def hasEdge (ins : ssa.SsaInstr) : Bool :=
  @decide (∃ t, ssa.verify.instr_edge ins = ok (some t)) (Classical.dec _)

theorem hasEdge_none {ins : ssa.SsaInstr} (h : ssa.verify.instr_edge ins = ok none) : hasEdge ins = false := by
  unfold hasEdge
  refine @decide_eq_false _ (Classical.dec _) ?_
  rintro ⟨t, ht⟩
  rw [h] at ht
  cases Result.ok_injective ht

theorem hasEdge_some {ins : ssa.SsaInstr} {t : ssa.BlockId} (h : ssa.verify.instr_edge ins = ok (some t)) :
    hasEdge ins = true := by
  unfold hasEdge
  exact @decide_eq_true _ (Classical.dec _) ⟨t, h⟩

/-- The instruction scan of the verifier's `block_succs` succeeds (every `instr_edge` does), keeping
the terminator and pushing one target per edged instruction. -/
theorem verify_succs_scan_ok (b : ssa.SsaBlock) :
    ∀ (n : Nat) (out : alloc.vec.Vec U32) (i : Usize), b.instrs.val.length - i.val ≤ n →
      out.val.length + ((b.instrs.val.drop i.val).filter hasEdge).length ≤ Usize.max →
      ∃ out', ssa.verify.block_succs_loop0 b out i = ok (b.term, out') ∧
        out'.val.length = out.val.length + ((b.instrs.val.drop i.val).filter hasEdge).length := by
  intro n
  induction n with
  | zero =>
    intro out i hn _
    unfold ssa.verify.block_succs_loop0; rw [loop]
    have hnotLt : ¬ i < alloc.vec.Vec.len b.instrs := by intro h; have : i.val < b.instrs.val.length := h; omega
    refine ⟨out, by simp [ssa.verify.block_succs_loop0.body, hnotLt], ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ n ih =>
    intro out i hn hcap
    unfold ssa.verify.block_succs_loop0; rw [loop]
    by_cases hlt : i < alloc.vec.Vec.len b.instrs
    · have hiLt : i.val < b.instrs.val.length := hlt
      have dropEq : b.instrs.val.drop i.val = b.instrs.val[i.val] :: b.instrs.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hiLt
      simp only [ssa.verify.block_succs_loop0.body, hlt, ↓reduceIte]
      rw [vidx_slice_ok b.instrs i hiLt, bind_ok]
      obtain ⟨o, ho⟩ := BeamcProofs.Opt.Preserve.cd_instr_edge_ok (b.instrs.val[i.val]'hiLt)
      rw [ho, bind_ok]
      have hi1 : i.val + 1 ≤ Usize.max := by have := b.instrs.property; omega
      obtain ⟨i2, hi2, hi2Val⟩ := usize_succ_ok i hi1
      rw [dropEq] at hcap ⊢
      cases o with
      | none =>
        have notEdge : hasEdge (b.instrs.val[i.val]'hiLt) = false := hasEdge_none ho
        simp only [List.filter_cons, notEdge] at hcap ⊢
        simp only [bind_ok, hi2]
        obtain ⟨out', hout', hlen⟩ := ih out i2 (by omega) (by rw [hi2Val]; simpa using hcap)
        exact ⟨out', hout', by rw [hlen, hi2Val]; rfl⟩
      | some t =>
        have isEdge : hasEdge (b.instrs.val[i.val]'hiLt) = true := hasEdge_some ho
        simp only [List.filter_cons, isEdge, ↓reduceIte, List.length_cons] at hcap ⊢
        obtain ⟨out1, hout1, hval⟩ := push_ok' out t (by omega)
        simp only [hout1, bind_ok, hi2]
        have len1 : out1.val.length = out.val.length + 1 := by rw [hval]; simp
        obtain ⟨out', hout', hlen⟩ := ih out1 i2 (by omega) (by rw [len1, hi2Val]; omega)
        exact ⟨out', hout', by rw [hlen, len1, hi2Val]; omega⟩
    · have : ¬ i.val < b.instrs.val.length := hlt
      refine ⟨out, by simp [ssa.verify.block_succs_loop0.body, hlt], ?_⟩
      rw [List.drop_eq_nil_of_le (by omega)]; simp

/-- The target copy of the verifier's `block_succs` succeeds and keeps every remaining target. -/
theorem verify_succs_copy_ok (ts : alloc.vec.Vec (ssa.BlockId × Usize)) :
    ∀ (n : Nat) (out : alloc.vec.Vec U32) (k : Usize), ts.val.length - k.val ≤ n →
      out.val.length + (ts.val.length - k.val) ≤ Usize.max →
      ∃ out', ssa.verify.block_succs_loop1 out k ts = ok out' ∧ out.val <+: out'.val ∧
        ∀ (j : Nat) (p : ssa.BlockId × Usize), k.val ≤ j → ts.val[j]? = some p → p.1 ∈ out'.val := by
  intro n
  induction n with
  | zero =>
    intro out k hn _
    unfold ssa.verify.block_succs_loop1; rw [loop]
    have hnotLt : ¬ k < alloc.vec.Vec.len ts := by intro h; have : k.val < ts.val.length := h; omega
    refine ⟨out, by simp [ssa.verify.block_succs_loop1.body, hnotLt], List.prefix_refl _, fun j p hj found => ?_⟩
    have := (List.getElem?_eq_some_iff.mp found).1
    omega
  | succ n ih =>
    intro out k hn hcap
    unfold ssa.verify.block_succs_loop1; rw [loop]
    by_cases hlt : k < alloc.vec.Vec.len ts
    · have hkLt : k.val < ts.val.length := hlt
      simp only [ssa.verify.block_succs_loop1.body, hlt, ↓reduceIte]
      rcases hp : ts.val[k.val]'hkLt with ⟨bi, width⟩
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (ssa.BlockId × Usize)) ts k =
          ok (bi, width) := by rw [vidx_slice_ok ts k hkLt, hp]
      obtain ⟨out1, hout1, hval⟩ := push_ok' out bi (by omega)
      have hk1 : k.val + 1 ≤ Usize.max := by have := ts.property; omega
      obtain ⟨k2, hk2, hk2Val⟩ := usize_succ_ok k hk1
      have len1 : out1.val.length = out.val.length + 1 := by rw [hval]; simp
      obtain ⟨out', hout', grows, keep⟩ := ih out1 k2 (by omega) (by omega)
      have pre : out.val <+: out1.val := by rw [hval]; exact List.prefix_append _ _
      refine ⟨out', ?_, pre.trans grows, fun j p hj found => ?_⟩
      · rw [hidx, bind_ok]
        simp only [hk2]
        change (Std.bind (do let out1 ← out.push bi; let k1 ← ok k2; ok (ControlFlow.cont (out1, k1))) _) = ok out'
        rw [hout1, bind_ok, bind_ok, bind_ok]
        exact hout'
      · rcases Nat.lt_or_ge k.val j with gt | le
        · exact keep j p (by omega) found
        · have jEq : j = k.val := by omega
          subst jEq
          have pEq : p = (bi, width) := by
            rw [← hp]; exact (Option.some.inj ((List.getElem?_eq_getElem hkLt).symm.trans found)).symm
          apply grows.subset
          rw [hval, pEq]
          simp
    · have : ¬ k.val < ts.val.length := hlt
      refine ⟨out, by simp [ssa.verify.block_succs_loop1.body, hlt], List.prefix_refl _, fun j p hj found => ?_⟩
      have := (List.getElem?_eq_some_iff.mp found).1
      omega

/-- The verifier's `block_succs` that succeeded bounds the edge count: its scan pushed one target per
edged instruction, then the copy pushed every terminator target. -/
theorem succs_bound {b : ssa.SsaBlock} {ts : alloc.vec.Vec (ssa.BlockId × Usize)} {edges : alloc.vec.Vec U32}
    (tsRun : ssa.verify.term_succs b.term (alloc.vec.Vec.new (ssa.BlockId × Usize)) = ok ts)
    (run : ssa.verify.block_succs b (alloc.vec.Vec.new U32) = ok edges) :
    (b.instrs.val.filter hasEdge).length + ts.val.length ≤ Usize.max := by
  unfold ssa.verify.block_succs at run
  obtain ⟨⟨st, out⟩, scan, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  have scanned : st = b.term ∧ out.val.length = (b.instrs.val.filter hasEdge).length := by
    unfold ssa.verify.block_succs_loop0 at scan
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun state : alloc.vec.Vec U32 × Usize => state.2.val ≤ b.instrs.val.length ∧
        state.1.val.length = ((b.instrs.val.take state.2.val).filter hasEdge).length)
      (fun result => result.1 = b.term ∧ result.2.val.length = (b.instrs.val.filter hasEdge).length)
      ?_ ?_ _ _ ⟨by simp, by simp⟩ scan
    · rintro ⟨cur, j⟩ next ⟨le, held⟩ step
      simp only [ssa.verify.block_succs_loop0.body] at step
      split at step
      · rename_i lt
        have ltv : j.val < b.instrs.val.length := lt
        obtain ⟨si, siAt, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨inside, siEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ siAt
        obtain ⟨o, edge, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨cur', curRun, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨j', jRun, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        have jv := BeamcProofs.Ssa.add1_ok _ _ jRun
        refine ⟨by simp only; omega, ?_⟩
        simp only
        rw [jv, List.take_succ, List.filter_append, List.length_append, ← held,
          List.getElem?_eq_getElem ltv]
        have siIs : si = b.instrs.val[j.val] := by rw [siEq]
        subst siIs
        cases o with
        | none =>
          obtain rfl := Result.ok_injective curRun
          simp [hasEdge_none edge]
        | some t =>
          rw [BeamcProofs.Ssa.push_ok _ _ _ curRun]
          simp [hasEdge_some edge]
      · cases Result.ok_injective step
    · rintro ⟨cur, j⟩ final ⟨le, held⟩ step
      simp only [ssa.verify.block_succs_loop0.body] at step
      split at step
      · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · rename_i notLt
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        have : j.val = b.instrs.val.length := by
          have : ¬ j.val < b.instrs.val.length := notLt
          simp only at le
          omega
        refine ⟨rfl, ?_⟩
        change cur.val.length = (b.instrs.val.filter hasEdge).length
        have held' : cur.val.length = ((b.instrs.val.take j.val).filter hasEdge).length := held
        rw [held', this, List.take_length]
  obtain ⟨rfl, outLen⟩ := scanned
  obtain ⟨ts', tsRun', run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective (tsRun'.symm.trans tsRun)
  have copied : out.val.length + ts'.val.length ≤ edges.val.length := by
    unfold ssa.verify.block_succs_loop1 at run
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun state : alloc.vec.Vec U32 × Usize =>
        out.val.length + state.2.val ≤ state.1.val.length ∧ state.2.val ≤ ts'.val.length)
      (fun result => out.val.length + ts'.val.length ≤ result.val.length)
      ?_ ?_ _ _ ⟨by simp, by simp⟩ run
    · rintro ⟨cur, j⟩ next ⟨held, le⟩ step
      simp only [ssa.verify.block_succs_loop1.body] at step
      split at step
      · rename_i lt
        obtain ⟨⟨bi, n⟩, biAt, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨cur', pushed, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨j', jRun, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        have jv := BeamcProofs.Ssa.add1_ok _ _ jRun
        have ltv : j.val < ts'.val.length := lt
        refine ⟨?_, by show j'.val ≤ ts'.val.length; omega⟩
        show out.val.length + j'.val ≤ cur'.val.length
        simp only at held
        rw [BeamcProofs.Ssa.push_ok _ _ _ pushed, jv]
        simp only [List.length_append, List.length_singleton]
        omega
      · cases Result.ok_injective step
    · rintro ⟨cur, j⟩ final ⟨held, le⟩ step
      simp only [ssa.verify.block_succs_loop1.body] at step
      split at step
      · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · rename_i notLt
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        have : ¬ j.val < ts'.val.length := notLt
        simp only at held le
        omega
  have bound := edges.property
  omega

/-- A row has every target its terminator names among its verifier successors, when its edges fit. -/
theorem term_successor {blocks : alloc.vec.Vec ssa.SsaBlock} {i : Nat} {b : ssa.SsaBlock}
    {ts : alloc.vec.Vec (ssa.BlockId × Usize)} (at_ : blocks.val[i]? = some b)
    (tsRun : ssa.verify.term_succs b.term (alloc.vec.Vec.new (ssa.BlockId × Usize)) = ok ts)
    (cap : (b.instrs.val.filter hasEdge).length + ts.val.length ≤ Usize.max)
    {k : Nat} {p : ssa.BlockId × Usize} (target : ts.val[k]? = some p) :
    LiftReachability.Successor blocks i p.1.val := by
  obtain ⟨out', scan, len⟩ := verify_succs_scan_ok b _ (alloc.vec.Vec.new U32) 0#usize (le_refl _)
    (by simp; omega)
  simp at len
  obtain ⟨out2, copy, _, keep⟩ := verify_succs_copy_ok ts _ out' 0#usize (le_refl _) (by simp; omega)
  have member : p.1 ∈ out2.val := keep k p (Nat.zero_le _) target
  refine ⟨b, out2, p.1, at_, ?_, member, rfl⟩
  unfold ssa.verify.block_succs
  simp only [scan, bind_ok]
  show (do
      let ts ← ssa.verify.term_succs b.term (alloc.vec.Vec.new (ssa.BlockId × Usize))
      ssa.verify.block_succs_loop1 out' 0#usize ts) = ok out2
  rw [tsRun, bind_ok]
  exact copy

/-- `term_succs` of a `Branch` lists the then target, then the else target. -/
theorem branch_succs {cond : ssa.ValId} {yes no : ssa.BlockId} {yesArgs noArgs : alloc.vec.Vec ssa.ValId} :
    ∃ ts, ssa.verify.term_succs (.Branch cond yes yesArgs no noArgs)
        (alloc.vec.Vec.new (ssa.BlockId × Usize)) = ok ts ∧
      ts.val = [(yes, alloc.vec.Vec.len yesArgs), (no, alloc.vec.Vec.len noArgs)] := by
  simp only [ssa.verify.term_succs]
  obtain ⟨one, oneRun, oneVal⟩ := push_ok' (alloc.vec.Vec.new (ssa.BlockId × Usize)) (yes, alloc.vec.Vec.len yesArgs)
    (by simp; scalar_tac)
  obtain ⟨two, twoRun, twoVal⟩ := push_ok' one (no, alloc.vec.Vec.len noArgs) (by rw [oneVal]; simp; scalar_tac)
  refine ⟨two, by rw [oneRun, bind_ok]; exact twoRun, ?_⟩
  rw [twoVal, oneVal]
  simp [alloc.vec.Vec.new]


/-- `term_succs` of a `Jump` lists its target. -/
theorem jump_succs {id : U32} {args : alloc.vec.Vec ssa.ValId} :
    ∃ ts, ssa.verify.term_succs (.Jump id args) (alloc.vec.Vec.new (ssa.BlockId × Usize)) = ok ts ∧
      ts.val = [(id, alloc.vec.Vec.len args)] := by
  simp only [ssa.verify.term_succs]
  obtain ⟨ts, tsRun, tsVal⟩ := push_ok' (alloc.vec.Vec.new (ssa.BlockId × Usize)) (id, alloc.vec.Vec.len args)
    (by simp; scalar_tac)
  exact ⟨ts, tsRun, by simpa [alloc.vec.Vec.new] using tsVal⟩

/-- The verifier's `block_succs` that succeeded on a row ending in a jump bounds its edge count:
its scan pushed one target per edged instruction, then the copy pushed the jump target. -/
theorem jump_succs_bound {b : ssa.SsaBlock} {id : U32} {args : alloc.vec.Vec ssa.ValId}
    {edges : alloc.vec.Vec U32} (term : b.term = .Jump id args)
    (run : ssa.verify.block_succs b (alloc.vec.Vec.new U32) = ok edges) :
    (b.instrs.val.filter hasEdge).length + 1 ≤ Usize.max := by
  obtain ⟨ts, tsRun, tsVal⟩ := jump_succs (id := id) (args := args)
  rw [← term] at tsRun
  have bound := succs_bound tsRun run
  rw [tsVal] at bound
  simpa using bound

/-- A row ending in `Jump id _` has `id` among its verifier successors. -/
theorem jump_successor {blocks : alloc.vec.Vec ssa.SsaBlock} {i : Nat} {b : ssa.SsaBlock}
    {id : U32} {args : alloc.vec.Vec ssa.ValId} (at_ : blocks.val[i]? = some b)
    (term : b.term = .Jump id args) (cap : (b.instrs.val.filter hasEdge).length + 1 ≤ Usize.max) :
    LiftReachability.Successor blocks i id.val := by
  obtain ⟨ts, tsRun, tsVal⟩ := jump_succs (id := id) (args := args)
  rw [← term] at tsRun
  exact term_successor at_ tsRun (by rw [tsVal]; simpa using cap) (k := 0) (by rw [tsVal]; rfl)

end BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Opt.Extracted.LiftLayout

open Aeneas Aeneas.Std BeamcCore.Opt Result ControlFlow
open BeamcProofs.Ssa (deref_val marked marked_in_range none_val slot slot_of_lt)
open LiftCompaction LiftEdges LiftNumbering LiftReachability

/-- **A retained block's remapped row passed the verifier's successor scan.** The compactor caches
`block_succs` of every remapped row before marking loop headers, so on a successful compaction the
remapped row of every reachable block has a successor list. -/
theorem compacted_moved_succs {source output : alloc.vec.Vec ssa.SsaBlock}
    (fits : source.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok output)) :
    ∀ (i : Nat) (original : ssa.SsaBlock), source.val[i]? = some original → Reachable source i →
      ∃ (ids : alloc.vec.Vec U32) (id : U32) (moved : ssa.SsaBlock) (edges : alloc.vec.Vec U32),
        RemappedBlock ids id original moved ∧
        ssa.verify.block_succs moved (alloc.vec.Vec.new U32) = ok edges := by
  obtain ⟨visited, ids, count, results, headers, size, entry, correct, number, layout, decisions, markedBlocks⟩ :=
    compact_and_mark_loop_layout fits run
  obtain ⟨cache, _, _, _, succs, _⟩ := decisions
  have sameRank : ∀ i, i ≤ visited.val.length →
      reachableRank ids.val i = reachableRank visited.val i := by
    simpa only [deref_val] using compact_ids_same_rank number
  have total : count.val = reachableRank visited.val visited.val.length := by
    simpa only [deref_val] using (compact_ids_rank number).2.1
  intro i original atSource reachable
  have seen := (correct i).mpr reachable
  have inside := marked_in_range seen
  have nonSentinel : visited.val[i] ≠ ssa.verify.NONE := by
    simpa only [marked, slot_of_lt inside] using seen
  have insideDeref : i < (alloc.vec.Vec.deref visited).val.length := by
    simpa only [deref_val] using inside
  have presentDeref : (alloc.vec.Vec.deref visited).val[i] ≠ ssa.verify.NONE := by
    simpa only [deref_val] using nonSentinel
  have ⟨indexed, inOutput⟩ := compact_ids_reachable number insideDeref presentDeref
  rw [deref_val] at indexed inOutput
  cases idAt : ids.val[i]? with
  | none => simp [idAt] at indexed
  | some id =>
    have idRank : id.val = reachableRank visited.val i := by simpa [idAt] using indexed
    have present : id ≠ ssa.verify.NONE := by
      intro eq
      have bound : count.val ≤ U32.max := by scalar_tac
      rw [eq] at idRank
      rw [none_val] at idRank
      exact (Nat.not_lt_of_ge (idRank ▸ bound)) inOutput
    obtain ⟨moved, atMoved, remapped⟩ :=
      layout.2 i (by omega) id original idAt present atSource
    have movedInside := (List.getElem?_eq_some_iff.mp atMoved).1
    obtain ⟨edges, _, succRun⟩ := succs.2.2 _ movedInside moved atMoved
    exact ⟨ids, id, moved, edges, remapped, succRun⟩

end BeamcProofs.Opt.Extracted.LiftLayout

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Split

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)

/-- Consecutive blocks of `split_blocks` are contiguous: block `k + 1` starts where block `k` ends. -/
def Contiguous (starts ends : alloc.vec.Vec Usize) : Prop :=
  ∀ (k : Nat) (p : Usize), starts.val[k + 1]? = some p → ends.val[k]? = some p

theorem split_contiguous {self after : FnLift} {input : LiftInput} (empty : self.bend.val = [])
    (emptyStarts : self.bstart.val = [])
    (run : FnLift.split_blocks self input = ok (.Ok (), after)) :
    Contiguous after.bstart after.bend := by
  unfold FnLift.split_blocks at run
  obtain ⟨⟨status, starts, ends, marks⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨statusOk, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  subst statusOk
  unfold FnLift.split_blocks_loop at loopRun
  let Inv (state : alloc.vec.Vec Usize × alloc.vec.Vec Usize × alloc.vec.Vec U32 × Usize) : Prop :=
    state.1.val.length = state.2.1.val.length ∧ Contiguous state.1 state.2.1
  let Goal (o : core.result.Result Unit beamc_core.CompileError × alloc.vec.Vec Usize × alloc.vec.Vec Usize ×
      alloc.vec.Vec U32) : Prop :=
    o.1 = .Ok () → Contiguous o.2.1 o.2.2.1
  have result := BeamcProofs.Opt.Escape.loop_success _ Inv Goal ?step ?finish _ _ ?initial loopRun
  · exact result rfl
  case initial =>
    exact ⟨by simp [empty, emptyStarts], fun k p found => by simp [emptyStarts] at found⟩
  case step =>
    rintro ⟨cur, ends1, labels1, i⟩ next ⟨sameLen, contig⟩ step
    change cur.val.length = ends1.val.length at sameLen
    change Contiguous cur ends1 at contig
    simp only [FnLift.split_blocks_loop.body] at step
    split at step
    · obtain ⟨bi, biAt, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨ba, baAt, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨v, vRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨lab, labRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, back⟩, backRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨number, numberRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨empty?, emptyRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ends2, labels2⟩, pairRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨starts3, pushStart, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨ends3, pushEnd, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        simp only [alloc.vec.Vec.is_empty] at emptyRun
        obtain rfl := Result.ok_injective emptyRun
        have endsEq := BeamcProofs.Ssa.push_ok _ _ _ pushEnd
        have startsEq := BeamcProofs.Ssa.push_ok _ _ _ pushStart
        -- the previous last block now ends at `i`; the others are unchanged
        have mid : ends2.val.length = ends1.val.length ∧
            (∀ k, k + 1 < ends1.val.length → ends2.val[k]? = ends1.val[k]?) ∧
            (0 < ends1.val.length → ends2.val[ends1.val.length - 1]? = some i) := by
          split at pairRun
          · rename_i isEmpty
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pairRun)
            have curEmpty : cur.val.length = 0 := by simpa [alloc.vec.Vec.length] using isEmpty
            exact ⟨rfl, fun k _ => rfl, fun pos => by omega⟩
          · obtain ⟨last, lastRun, pairRun⟩ := (bind_eq_ok _ _ _).mp pairRun
            obtain ⟨⟨_, back1⟩, back1Run, pairRun⟩ := (bind_eq_ok _ _ _).mp pairRun
            obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ back1Run
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pairRun)
            have lastVal : last.val = ends1.val.length - 1 := by
              have := UScalar.sub_equiv (alloc.vec.Vec.len ends1) 1#usize
              rw [lastRun] at this
              simp [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
              omega
            refine ⟨by simp [alloc.vec.Vec.set_val_eq], fun k lt => ?_, fun pos => ?_⟩
            · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set]
              split
              · exfalso; rename_i h; omega
              · rfl
            · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set, if_pos (by omega)]
              simp
              omega
        obtain ⟨midLength, midKept, midLast⟩ := mid
        refine ⟨?_, ?_⟩
        · change starts3.val.length = ends3.val.length
          rw [startsEq, endsEq]; simp; omega
        · intro k p found
          change starts3.val[k + 1]? = some p at found
          change ends3.val[k]? = some p
          rw [startsEq] at found
          rw [endsEq, List.getElem?_append_left (by
            have := (List.getElem?_eq_some_iff.mp found).1
            simp at this; omega)]
          by_cases before : k + 1 < cur.val.length
          · rw [List.getElem?_append_left before] at found
            rw [midKept k (by omega)]
            exact contig k p found
          · have kEq : k + 1 = cur.val.length := by
              have := (List.getElem?_eq_some_iff.mp found).1
              simp at this; omega
            rw [List.getElem?_append_right (by omega), show k + 1 - cur.val.length = 0 by omega] at found
            obtain rfl := Option.some.inj found
            have := midLast (by omega)
            rw [show ends1.val.length - 1 = k by omega] at this
            exact this
      · obtain ⟨empty?, emptyRun, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          exact ⟨sameLen, contig⟩
    · cases Result.ok_injective step
  case finish =>
    rintro ⟨cur, ends1, labels1, i⟩ out ⟨sameLen, contig⟩ step
    simp only [FnLift.split_blocks_loop.body] at step
    split at step
    · obtain ⟨bi, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          intro failed
          cases failed
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      intro _
      exact contig

end BeamcProofs.Sim.BeamToSsa.LiftF0Split

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open Spec FullMachine BeamcProofs.Opt.Extracted

/-- **The compacted header is a landing path.** The compacted row `final` of a retained block is its
remapped row with at most one leading `RedsCheck` (`headerInstructions`); from the row's first PC the
target runs that header and stands `final.len - original.len` instructions in. -/
theorem header_landing {core : ssa.SsaProgram} {external : Exports} {program : LiftSsaExt.Program}
    (projected : LiftSsaExt.program core external = some program)
    {f : ssa.SsaFunction} {base : Nat} (member : f ∈ core.functions.val)
    (located : CoreToFullSsa.ModuleFunctionAt core f base)
    {dense : Nat} {final moved original : ssa.SsaBlock} {header : Bool}
    (row : f.blocks.val[dense]? = some final)
    (instrs : final.instrs.val = LiftCompaction.headerInstructions header moved.instrs.val)
    (sameLen : moved.instrs.val.length = original.instrs.val.length)
    (frame : Frame) (at_ : frame.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base dense⟩) :
    LandingPrefixAt program frame
      { frame with point := ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base dense +
        (final.instrs.val.length - original.instrs.val.length)⟩ }
      (final.instrs.val.length - original.instrs.val.length) := by
  have stay : ∀ (n : Nat), n = 0 → final.instrs.val.length - original.instrs.val.length = n →
      LandingPrefixAt program frame
        { frame with point := ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base dense +
          (final.instrs.val.length - original.instrs.val.length)⟩ }
        (final.instrs.val.length - original.instrs.val.length) := by
    intro n zero diff
    subst zero
    rw [diff, Nat.add_zero, ← at_]
    exact .done frame
  unfold LiftCompaction.headerInstructions at instrs
  split at instrs
  · split at instrs
    · exact stay 0 rfl (by rw [instrs, sameLen.symm]; rename_i h; rw [h]; simp)
    · rename_i rest
      obtain ⟨entry, _, _, _, _, rowsAt⟩ := LiftSsaExt.linked_rows_at projected member located dense final row
      obtain ⟨actual, lowered, fetchedAt⟩ := rowsAt 0 (.RedsCheck 1#u32) (by rw [instrs]; rfl)
      have body := LiftSsaExt.Program.lower_reference (target := program) (names := .ofProgram core)
        (f := f) (base := base) (entry := entry.params.val) (link := CoreToFullSsa.programLink core)
        (body := .control (.checkReductions (1#u32).val)) (instruction := .RedsCheck 1#u32) rfl rfl
      rw [body] at lowered
      obtain rfl := Option.some.inj lowered
      have one : final.instrs.val.length - original.instrs.val.length = 1 := by
        rw [instrs, ← sameLen]; simp
      rw [one]
      refine .check (cost := (1#u32).val) (by rw [at_]; simpa using fetchedAt) ?_
      have eq : { frame with point := { frame.point with pc := frame.point.pc + 1 } } =
          { frame with point := ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base dense + 1⟩ } := by
        rw [at_]
      rw [eq]
      exact .done _
  · exact stay 0 rfl (by rw [instrs, sameLen]; simp)

/-- **Blocks are contiguous.** The next block starts where the current one ends. -/
theorem FramePlacement.next_start {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {k : Nat} {stop : Usize}
    (stopAt : site.state.bend.val[k]? = some stop) (room : k + 1 < site.state.bstart.val.length) :
    site.state.bstart.val[k + 1]? = some stop := by
  obtain ⟨info, prepared⟩ := site.lifted.prepared
  obtain ⟨labels, split, _, splitRun, _, _, sameStarts, sameEnds, _, _⟩ := LiftF0Split.prepared_frame prepared
  have tables := (LiftEdgeProduction.site_tables site.lifted site.emission).trans site.lifted.startTables
  have starts : site.state.bstart = site.lifted.ready.bstart := congrArg (fun x => x.2.2.1) tables
  have ends : site.state.bend = site.lifted.ready.bend := congrArg (fun x => x.2.2.2.1) tables
  have contig := LiftF0Split.split_contiguous
    (self := LiftFunction.initialState site.lifted.input info labels) rfl rfl splitRun
  rw [starts, sameStarts] at room ⊢
  rw [ends, sameEnds] at stopAt
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (by simp [List.getElem?_eq_getElem room] : (split.bstart.val[k + 1]?).isSome)
  rw [hp, Option.some.inj ((contig k p hp).symm.trans stopAt)]

private theorem filter_length_congr {α : Type} {p q : α → Bool} :
    ∀ {l₁ l₂ : List α}, l₁.length = l₂.length →
      (∀ (k : Nat) a b, l₁[k]? = some a → l₂[k]? = some b → p a = q b) →
      (l₁.filter p).length = (l₂.filter q).length
  | [], [], _, _ => rfl
  | a :: xs, b :: ys, len, pt => by
    have head := pt 0 a b rfl rfl
    have tail := filter_length_congr (l₁ := xs) (l₂ := ys) (by simpa using len)
      (fun k x y hx hy => pt (k + 1) x y hx hy)
    simp only [List.filter_cons, head]
    split <;> simp [tail]

/-- **The placed row's edges fit the verifier's successor list.** The compactor ran `block_succs` on
the placed row's remapped copy, which has the same edged instructions; when the row ends in a jump
the list also held the jump target, so the edged instructions number below `Usize.max`. -/
theorem FramePlacement.edges_cap {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {id : U32} {arguments : alloc.vec.Vec ssa.ValId}
    (term : site.original.term = .Jump id arguments) :
    (site.original.instrs.val.filter hasEdge).length + 1 ≤ Usize.max := by
  obtain ⟨ids, newId, moved, edges, remapped, succRun⟩ :=
    LiftLayout.compacted_moved_succs site.lifted.rows site.lifted.compaction _ _ site.originalAt site.reachable
  obtain ⟨_, _, instrRun, termRun⟩ := remapped
  rw [term] at termRun
  obtain ⟨newTarget, _, movedTerm⟩ := LiftEdges.remap_jump termRun
  have bound := jump_succs_bound movedTerm succRun
  obtain ⟨width, rows⟩ := LiftEdges.remap_instructions instrRun
  have same : (site.original.instrs.val.filter hasEdge).length = (moved.instrs.val.filter hasEdge).length :=
    filter_length_congr width.symm (fun k a b ha hb => by
      obtain ⟨updated, atK, step⟩ := rows k a ha
      rw [hb] at atK
      obtain rfl := Option.some.inj atK
      rcases step.1 with ⟨noEdge, same⟩ | ⟨_, _, oldEdge, newEdge, _⟩
      · subst same; rfl
      · rw [hasEdge_some oldEdge, hasEdge_some newEdge])
  omega

/-- **The next block's row is reached.** The placed row is reachable and ends in `Jump id _`, so the
row `id` exists and is reachable. -/
theorem FramePlacement.jump_target_reached {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {id : U32} {arguments : alloc.vec.Vec ssa.ValId}
    (shape : site.original = { site.prefixRow with term := .Jump id arguments })
    {dest : Usize}
    (idAt : site.state.ssa_of.val[dest.val]? = some id) (named : id ≠ BeamcCore.Lift.ssa.program.NONE) :
    ∃ destination, site.lifted.emitted.blocks.val[id.val]? = some destination ∧
      LiftReachability.Reachable site.lifted.emitted.blocks id.val := by
  have succ := jump_successor site.originalAt (by rw [shape]) (site.edges_cap (by rw [shape]))
  have reached : LiftReachability.Reachable site.lifted.emitted.blocks id.val := .edge site.reachable succ
  have frame := site.lifted.emitsIn_frame site.emission
  have scheduled := (LiftEmissionGrowth.function_steps_grow site.lifted.schedule).2.2.length_le
  dsimp only at scheduled
  have rows := site.lifted.rows
  have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
  obtain ⟨range, _⟩ := site.lifted.startNumbers (by omega)
  have startAt : site.lifted.start.ssa_of.val[dest.val]? = some id := by rw [← frame.2.1]; exact idAt
  have below := range id (List.mem_of_getElem? startAt) named
  exact ⟨_, List.getElem?_eq_getElem (by omega), reached⟩

/-- **The next block at its start.** The block `dest` after the placed one is emitted on the
schedule; at its first body cursor (one past its label) its row `id` is still empty. -/
theorem FramePlacement.next_block_start {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {dest : Usize} {id : U32}
    (destV : dest.val = site.block.val + 1) (room : dest.val < site.state.bstart.val.length)
    (idAt : site.state.ssa_of.val[dest.val]? = some id) (named : id ≠ BeamcCore.Lift.ssa.program.NONE)
    {destination : ssa.SsaBlock} (destRow : site.lifted.emitted.blocks.val[id.val]? = some destination) :
    ∃ (destState : FnLift) (label index : Usize) (before : ssa.SsaBlock),
      site.lifted.emitsIn dest index destState ∧ index.val = label.val + 1 ∧
      destState.bstart.val[dest.val]? = some label ∧ destState.bstart = site.state.bstart ∧
      destState.ssa_of.val[dest.val]? = some id ∧
      destState.blocks.val[id.val]? = some before ∧ before.instrs.val = [] ∧
      LiftFrame.RegistersSized destState ∧ before.params = destination.params := by
  -- the schedule start and the placement share the analysis tables and numbering
  have tables := (LiftEdgeProduction.site_tables site.lifted site.emission).trans site.lifted.startTables
  have stateStarts : site.state.bstart = site.lifted.ready.bstart := congrArg (fun x => x.2.2.1) tables
  have startStarts : site.lifted.start.bstart = site.lifted.ready.bstart :=
    congrArg (fun x => x.2.2.1) site.lifted.startTables
  have frame := site.lifted.emitsIn_frame site.emission
  have startAt : site.lifted.start.ssa_of.val[dest.val]? = some id := by rw [← frame.2.1]; exact idAt
  have hi : dest.val < site.lifted.stop.val := by
    rw [site.lifted.stopAll, alloc.vec.Vec.len_val]
    simp only [alloc.vec.Vec.length]
    rw [← stateStarts]; exact room
  obtain ⟨blockIn, cursor, blockOut, next, path, blockStarted, emission, run, nextEq, suffix⟩ :=
    site.lifted.emits_block hi ⟨id, startAt, named⟩
  obtain ⟨number, label, regs, hstack, numberAt, labelAt, cursorIndex, cursorShape, _⟩ :=
    block_start_shape blockStarted
  have pathFrame := LiftEmissionEffects.function_emission_frame path
  have numberEq : id = number := by
    rw [pathFrame.numbers, startAt] at numberAt
    exact Option.some.inj numberAt
  subst numberEq
  -- sizes
  have rows := site.lifted.rows
  have noneVal : ssa.verify.NONE.val = 2 ^ 32 - 1 := by
    rw [BeamcProofs.Ssa.none_val]; simp [U32.max, U32.numBits]
  have grownAll := (LiftEmissionGrowth.function_steps_grow site.lifted.schedule).2.2
  have startSmall : site.lifted.start.blocks.val.length < 2 ^ 32 := by
    have := grownAll.length_le
    simp only at this
    omega
  have fit := site.lifted.startNumbers startSmall
  obtain ⟨startCur, freshAll, blankAll⟩ := site.lifted.startFresh
  have idPos : 1 ≤ id.val := by
    have := List.all_eq_true.mp freshAll id (List.mem_of_getElem? startAt)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact this.resolve_left named
  have idInside : id.val < site.lifted.start.blocks.val.length :=
    fit.1 id (List.mem_of_getElem? startAt) named
  obtain ⟨prefixRow, prefixAtStart⟩ : ∃ r, site.lifted.start.blocks.val[id.val]? = some r :=
    ⟨_, List.getElem?_eq_getElem idInside⟩
  have prefixBlank : prefixRow.instrs.val = [] := by
    have := List.all_eq_true.mp blankAll prefixRow (by
      rw [List.mem_iff_getElem?]
      exact ⟨id.val - 1, by rw [List.getElem?_drop, show 1 + (id.val - 1) = id.val by omega]; exact prefixAtStart⟩)
    simpa using this
  have blockInSmall : blockIn.blocks.val.length < 2 ^ 32 := by
    have g1 := (LiftEmissionGrowth.function_steps_grow (.emit .refl ⟨id, by rw [pathFrame.numbers]; exact startAt, named⟩ run nextEq :
      LiftCfgSim.FunctionEmissionSteps site.lifted.input (blockIn, dest) (blockOut, next))).2.2.length_le
    have g2 := (LiftEmissionGrowth.function_steps_grow suffix).2.2.length_le
    simp only at g1 g2
    omega
  have prefixAt : blockIn.blocks.val[id.val]? = some prefixRow := by
    refine (prefix_keeps_row path prefixAtStart (by simp [startCur]) ?_ blockInSmall).1
    intro c id' lt at' same
    subst same
    have := fit.2 c (List.getElem?_eq_some_iff.mp at').1 dest.val (List.getElem?_eq_some_iff.mp startAt).1
      (by rw [at', startAt]) (by rw [at']; intro h; exact named (Option.some.inj h))
    simp only at lt
    omega
  obtain ⟨blockLay, _, blockBlocks, _⟩ := LiftEmissionGrowth.block_start_fields blockStarted
  -- the placement's own block start, for the register width
  obtain ⟨_, siteIn, _, siteStart, _, sitePath, _, _, _, siteStarted, siteWalked, _, _⟩ := site.emission
  have siteGrows := LiftEmissionGrowth.emission_steps_grow siteWalked
  have sized := site.registerWidth
  refine ⟨cursor.1, label, cursor.2, prefixRow, emission, cursorIndex, ?_, ?_, ?_, ?_, prefixBlank, ?_, ?_⟩
  · rw [cursorShape]; exact labelAt
  · rw [cursorShape]; dsimp only
    rw [pathFrame.starts, startStarts, stateStarts]
  · rw [cursorShape]; exact numberAt
  · rw [blockBlocks]; exact prefixAt
  · unfold LiftFrame.RegistersSized at sized ⊢
    have w1 := LiftEmissionGrowth.block_start_width blockStarted
    have w2 := LiftEmissionGrowth.function_steps_width path
    have w3 := LiftEmissionGrowth.block_start_width siteStarted
    have w4 := LiftEmissionGrowth.function_steps_width sitePath
    have l1 := (LiftEmissionGrowth.function_steps_grow path).1
    have l2 := (LiftEmissionGrowth.function_steps_grow sitePath).1
    obtain ⟨siteLay, _, _, _⟩ := LiftEmissionGrowth.block_start_fields siteStarted
    simp only at w2 w4 l1 l2
    rw [w1, w2, blockLay, l1]
    rw [siteGrows.width, w3, w4, siteGrows.lay, siteLay, l2] at sized
    exact sized
  · have g1 := (LiftEmissionGrowth.function_steps_grow (.emit .refl ⟨id, by rw [pathFrame.numbers]; exact startAt, named⟩ run nextEq :
      LiftCfgSim.FunctionEmissionSteps site.lifted.input (blockIn, dest) (blockOut, next))).2.2
    have g2 := (LiftEmissionGrowth.function_steps_grow suffix).2.2
    obtain ⟨last, atLast, lastParams, _⟩ := (g1.trans g2).1 id.val prefixRow prefixAt
    simp only at atLast
    rw [destRow] at atLast
    obtain rfl := Option.some.inj atLast
    exact lastParams.symm


/-- **The block table fits `u32`.** -/
theorem FramePlacement.bstart_width {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) (fits : site.lifted.input.m.code.val.length ≤ U32.max) :
    site.state.bstart.val.length ≤ U32.max := by
  have tables := (LiftEdgeProduction.site_tables site.lifted site.emission).trans site.lifted.startTables
  have starts : site.state.bstart = site.lifted.ready.bstart := congrArg (fun x => x.2.2.1) tables
  have startStarts : site.lifted.start.bstart = site.lifted.ready.bstart :=
    congrArg (fun x => x.2.2.1) site.lifted.startTables
  rw [starts, ← startStarts]
  exact BeamcProofs.Top.LiftHopGeneric.entryLift_width site.lifted fits


/-- **`stop_fetch` with the landing data.** As `FramePlacement.stop_fetch`, and also: the compacted
destination row `finalDest` sits at the reachable rank of `id` (in the placement's own `visited`), its
instructions are the remapped row's under the loop header, the remapped row keeps the instruction
count, and the jump's arity matches the destination's parameters. -/
theorem FramePlacement.stop_fetch_landing {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {id : U32} {arguments : alloc.vec.Vec ssa.ValId}
    (shape : site.original = { site.prefixRow with term := .Jump id arguments })
    {destination : ssa.SsaBlock} (destRow : site.lifted.emitted.blocks.val[id.val]? = some destination)
    (destReached : LiftReachability.Reachable site.lifted.emitted.blocks id.val) :
    ∃ (dest : U32) (finalDest moved : ssa.SsaBlock) (header : Bool),
      dest.val = LiftNumbering.reachableRank site.visited.val id.val ∧
      site.fn.blocks.val[dest.val]? = some finalDest ∧ finalDest.params = destination.params ∧
      finalDest.instrs.val = LiftCompaction.headerInstructions header moved.instrs.val ∧
      moved.instrs.val.length = destination.instrs.val.length ∧
      destination.params.val.length = arguments.val.length ∧
      program.fetch t.point = some (.reference (.control (.condBr (.constant (.bool true))
          ⟨CoreToFullSsa.blockPc site.fn site.base dest.val, (destination.params.val.zip arguments.val).map
            (fun (d, a) => (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a))⟩
          ⟨CoreToFullSsa.blockPc site.fn site.base dest.val, (destination.params.val.zip arguments.val).map
            (fun (d, a) => (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a))⟩))) := by
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, _, finalTerm, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  have finalEq : final = site.row := by
    rw [denseEq, site.rowAt] at row
    exact (Option.some.inj row).symm
  subst finalEq
  obtain ⟨dest, movedDest, finalDest, headerDest, destId, destRank, remappedDest, finalDestRow, _, params, _,
    destInstrs⟩ := retained id.val destination destRow destReached
  have destInside := (List.getElem?_eq_some_iff.mp destRow).1
  have rankEq : dest.val = LiftNumbering.reachableRank site.visited.val id.val := by
    rw [destRank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  have movedLen : movedDest.instrs.val.length = destination.instrs.val.length :=
    (LiftLiteral.edge_remap_rows remappedDest.2.2.1).1
  have term : site.original.term = .Jump id arguments := by rw [shape]
  have remappedTerm := remapped.2.2.2
  rw [term] at remappedTerm
  obtain ⟨newId, numbered, newTerm⟩ := LiftEdges.remap_jump remappedTerm
  rw [BeamcProofs.Ssa.deref_val, destId] at numbered
  obtain rfl := Option.some.inj numbered
  obtain ⟨entry, tail, entryAt, translated, fetched, _⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  rw [finalTerm, newTerm] at translated
  by_cases arity : destination.params.val.length = arguments.val.length
  · simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, CoreToFullSsa.edge, finalDestRow, params,
      arity] at translated
    obtain rfl := translated
    refine ⟨_, finalDest, movedDest, headerDest, rankEq, finalDestRow, params, destInstrs, movedLen, arity, ?_⟩
    have instrsEq : site.original.instrs = site.prefixRow.instrs := by rw [shape]
    have offset : site.offset = site.row.instrs.val.length := by
      have lower := site.widthLower
      rw [site.offsetEq, instrsEq]
      rw [instrsEq] at lower
      omega
    rw [site.targetPc, offset]
    exact fetched
  · simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, CoreToFullSsa.edge, finalDestRow, params,
      arity] at translated

end BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted

/-- **Named sub-input `FALLTHROUGH-ARGS-READ` (owner G4-bsmatch, `RegistersAgree`: mapped ⇒ defined).**
At a placement on its block end, every argument `edge_args` passes to the next block reads in the
target frame. -/
def FallthroughArgsRead : Prop :=
  ∀ (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core] {s t : Frame}
    (site : LiftMixed.FramePlacement core s t) {stop dest : Usize}
    {arguments : alloc.vec.Vec BeamcCore.Opt.ssa.ValId},
    site.state.bend.val[site.block.val]? = some stop → site.bytecode.val = stop.val →
    BeamcCore.Lift.ssa.lift.FnLift.edge_args site.state site.lifted.input dest none stop =
      ok (.Ok arguments) →
    ∀ a ∈ arguments.val, ((CoreToFullSsa.operand site.entry.params.val a).read t.regs).isSome

/-- **Named sub-input `PLACEMENT-ENTERED` (to be discharged: an emitted, reachable block was entered
by the handler analysis).** A placement's block has a recorded entry stack. -/
def PlacementEntered : Prop :=
  ∀ (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core] {s t : Frame}
    (site : LiftMixed.FramePlacement core s t),
    ∃ st0, LiftHandlerAnalysis.Recorded site.state site.block.val st0

/-- Every operand of an edge reads, so the edge's writes exist. -/
theorem mapM_read_some {t : Frame} (entry : List BeamcCore.Opt.ssa.ValId)
    (params arguments : List BeamcCore.Opt.ssa.ValId)
    (reads : ∀ a ∈ arguments, ((CoreToFullSsa.operand entry a).read t.regs).isSome) :
    ∃ writes, ((params.zip arguments).map fun (d, a) =>
        (CoreToFullSsa.slot entry d, CoreToFullSsa.operand entry a)).mapM
        (fun (slot, value) => (value.read t.regs).map (slot, ·)) = some writes := by
  induction params generalizing arguments with
  | nil => exact ⟨[], rfl⟩
  | cons d ds ih =>
    cases arguments with
    | nil => exact ⟨[], rfl⟩
    | cons a tl =>
      obtain ⟨rest, restOk⟩ := ih tl (fun x mem => reads x (List.mem_cons_of_mem _ mem))
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (reads a List.mem_cons_self)
      exact ⟨(CoreToFullSsa.slot entry d, v) :: rest, by simp [List.mapM_cons, hv, restOk]⟩

/-- **`FALLTHROUGH-SITE-F0`.** -/
theorem fallthroughSiteF0 (argsRead : FallthroughArgsRead) (enteredAll : PlacementEntered) :
    FallthroughSiteF0 := by
  intro World runtime core _ real lifted folded s t ins stop setting allowed codeFits site code op stopAt atEnd
    fetched agree
  have rows := site.lifted.rows
  have rows32 : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
    omega
  have atEndU : site.bytecode = stop := UScalar.eq_of_val_eq atEnd
  obtain ⟨dest, id, arguments, destV, room, idAt, named, edge, shape⟩ :=
    site.stop_edge stopAt atEndU rows32
  obtain ⟨destination, destRow, destReached⟩ := site.jump_target_reached shape idAt named
  have member := site.lifted.installed
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base :=
    LiftSsaExt.module_function_at_of_callee unique site.linked
  obtain ⟨dest', finalDest, moved, header, rankEq, finalDestRow, params, finalInstrs, movedLen, arity,
    targetAt⟩ := site.stop_fetch_landing setting.links located rows shape destRow destReached
  obtain ⟨destState, label, index, before, destEmission, indexEq, labelAt, startsEq, numbered, fresh, empty,
    destSized, beforeParams⟩ := site.next_block_start destV room idAt named destRow
  have roomBlock : site.block.val + 1 < site.state.bstart.val.length := by omega
  have labelStop : label = stop := by
    have next := site.next_start stopAt roomBlock
    rw [startsEq, destV] at labelAt
    exact Option.some.inj (labelAt.symm.trans next)
  rw [labelStop] at labelAt indexEq
  have distinctParams : before.params.val.Nodup := by
    rw [beforeParams]
    refine entryLift_paramsDistinct site.lifted ?_ id.val destination destRow
    have := site.lifted.fits.1
    simp [U32.max, U32.numBits]
    omega
  -- the source side: F0 offsets are the identity
  have moduleMem := placement_module_mem setting site
  have codeF0 : ∀ ins ∈ site.lifted.input.m.code.val, LiftF0Rows.F0Instr ins := allowed _ moduleMem
  obtain ⟨i, modAt, ctxRun⟩ := site.contextOrigin _ setting.prog
  have offsets := moduleContext_offsets ctxRun
  have inside : site.bytecode.val < site.lifted.input.m.code.val.length :=
    (List.getElem?_eq_some_iff.mp code).1
  have pcEq : s.frame.point.pc = site.bytecode.val := by
    have pc := site.sourcePc
    rw [offsets, f0_offsets codeF0 (by omega)] at pc
    exact (Option.some.inj pc).symm
  have labelPc : site.context.offsets[stop.val]? = some s.frame.point.pc := by
    rw [← atEnd]; exact site.sourcePc
  have nextPc : site.context.offsets[stop.val + 1]? = some (s.frame.point.pc + 1) := by
    rw [offsets, f0_offsets codeF0 (by omega), pcEq, atEnd]
  have labelCode : site.lifted.input.m.code.val[stop.val]? = some ins := by rw [← atEnd]; exact code
  have labelOp : ins.opcode = 1#u16 := UScalar.eq_of_val_eq (by rw [op]; rfl)
  -- the edge reads
  obtain ⟨writes, readOk⟩ := mapM_read_some (t := t.frame) site.entry.params.val destination.params.val
    arguments.val (argsRead core site stopAt atEnd edge)
  -- the landing frame
  let tLanding : Frame :=
    { t.frame with
      point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dest'.val +
        (finalDest.instrs.val.length - destination.instrs.val.length)⟩
      regs := writes.foldl (fun rs (slot, value) => rs.write slot value) t.frame.regs }
  obtain ⟨st0, entered⟩ := enteredAll core site
  have pending : LiftMixed.PendingBlockLabel core s.frame tLanding :=
    LiftEdgeLandings.fallthrough_label_production site (dest := dest) (index := stop) (bytecode := index)
      (label := stop) (id := id) (destState := destState) (before := before) (original := destination)
      (instruction := ins) (writes := writes) (sLabel := s.frame) (tLanding := tLanding) (st0 := st0)
      (stop := stop) rows edge destEmission labelAt indexEq numbered fresh empty destRow destReached
      (site.bstart_width (codeFits _ moduleMem)) entered stopAt atEnd destV roomBlock destSized distinctParams
      (by rw [beforeParams]; exact arity) (by rw [beforeParams]; exact readOk) labelPc nextPc labelCode labelOp
      rfl rfl
      (by
        intro dense final rank finalAt
        have denseEq : dense = dest' := UScalar.eq_of_val_eq (by rw [rank, rankEq])
        subst denseEq
        rw [finalDestRow] at finalAt
        obtain rfl := Option.some.inj finalAt
        rfl)
      rfl rfl
  obtain ⟨site', _⟩ := pending
  have startAt : (((t.withRegs (writes.foldl (fun rs (slot, value) => rs.write slot value) t.frame.regs)).atPc
      (CoreToFullSsa.blockPc site.fn site.base dest'.val)).frame).point =
        ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dest'.val⟩ := by
    simp only [State.atPc, State.withRegs]
    rw [site.targetPc]
  have path := LiftMixed.header_landing setting.links member located finalDestRow finalInstrs movedLen _ startAt
  refine ⟨some ((finalDest.instrs.val.length - destination.instrs.val.length) + 1), .placed site
    (.jumpToLabel (count := finalDest.instrs.val.length - destination.instrs.val.length) fetched targetAt readOk ?_
      (Or.inl ⟨site'⟩))⟩
  convert path using 2
  all_goals simp only [State.atPc, State.withRegs, tLanding]

end BeamcProofs.Top.LiftHopGeneric

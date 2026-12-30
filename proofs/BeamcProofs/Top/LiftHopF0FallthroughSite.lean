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
the named sub-input `EDGE-ARGS-READ` (owner G4-bsmatch, `RegistersAgree`). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Opt.Extracted

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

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

/-! ### Terminator edges -/


/-- The edges a terminator names, with their arguments, in `term_succs` order. -/
def termEdges : ssa.SsaTerm → List (ssa.BlockId × alloc.vec.Vec ssa.ValId)
  | .Jump id args => [(id, args)]
  | .Branch _ yes yesArgs no noArgs => [(yes, yesArgs), (no, noArgs)]
  | .Switch _ _ cases default args => cases.val.map (fun c => (c.target, c.args)) ++ [(default, args)]
  | _ => []

/-- The verifier's view of edges: target and argument count. -/
def edgeCounts (edges : List (ssa.BlockId × alloc.vec.Vec ssa.ValId)) : List (ssa.BlockId × Usize) :=
  edges.map fun e => (e.1, alloc.vec.Vec.len e.2)

theorem term_succs_loop_eq (cases : alloc.vec.Vec ssa.SwitchCase) (out : alloc.vec.Vec (ssa.BlockId × Usize))
    {res : alloc.vec.Vec (ssa.BlockId × Usize)} (run : ssa.verify.term_succs_loop cases out 0#usize = ok res) :
    res.val = out.val ++ cases.val.map (fun c => (c.target, alloc.vec.Vec.len c.args)) := by
  unfold ssa.verify.term_succs_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun st : alloc.vec.Vec (ssa.BlockId × Usize) × Usize => st.2.val ≤ cases.val.length ∧
      st.1.val = out.val ++ (cases.val.take st.2.val).map (fun c => (c.target, alloc.vec.Vec.len c.args)))
    (fun r => r.val = out.val ++ cases.val.map (fun c => (c.target, alloc.vec.Vec.len c.args)))
    ?_ ?_ _ _ ⟨by simp, by simp⟩ run
  · rintro ⟨cur, k⟩ next ⟨le, held⟩ step
    simp only [ssa.verify.term_succs_loop.body] at step
    split at step
    · rename_i lt
      have ltv : k.val < cases.val.length := lt
      obtain ⟨sc, scAt, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨inside, scEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ scAt
      obtain ⟨cur', curRun, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨k', kRun, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      have kv := BeamcProofs.Ssa.add1_ok _ _ kRun
      refine ⟨by simp only; omega, ?_⟩
      simp only at held ⊢
      rw [BeamcProofs.Ssa.push_ok _ _ _ curRun, held, kv, List.take_succ, List.getElem?_eq_getElem ltv]
      subst scEq
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    · cases Result.ok_injective step
  · rintro ⟨cur, k⟩ r ⟨le, held⟩ step
    simp only [ssa.verify.term_succs_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i nlt
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      have notLt : ¬ k.val < cases.val.length := nlt
      simp only at le
      have kEq : k.val = cases.val.length := by omega
      simp only at held ⊢
      rw [held, kEq, List.take_length]

/-- `term_succs` appends the terminator's edges with their argument counts. -/
theorem term_succs_eq (term : ssa.SsaTerm) (out : alloc.vec.Vec (ssa.BlockId × Usize))
    {ts : alloc.vec.Vec (ssa.BlockId × Usize)} (run : ssa.verify.term_succs term out = ok ts) :
    ts.val = out.val ++ edgeCounts (termEdges term) := by
  cases term <;> simp only [ssa.verify.term_succs] at run
  all_goals first
    | (obtain rfl := Result.ok_injective run; simp [termEdges, edgeCounts]; done)
    | (rw [BeamcProofs.Ssa.push_ok _ _ _ run]; simp [termEdges, edgeCounts]; done)
    | (obtain ⟨o1, r1, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
       first
        | (rw [BeamcProofs.Ssa.push_ok _ _ _ run, BeamcProofs.Ssa.push_ok _ _ _ r1]
           simp [termEdges, edgeCounts]; done)
        | (rw [BeamcProofs.Ssa.push_ok _ _ _ run, term_succs_loop_eq _ _ r1]
           simp [termEdges, edgeCounts, Function.comp_def]; done))

theorem term_succs_loop_ok (cases : alloc.vec.Vec ssa.SwitchCase) :
    ∀ (n : Nat) (out : alloc.vec.Vec (ssa.BlockId × Usize)) (k : Usize), cases.val.length - k.val ≤ n →
      out.val.length + (cases.val.length - k.val) ≤ Usize.max →
      ∃ res, ssa.verify.term_succs_loop cases out k = ok res := by
  intro n
  induction n with
  | zero =>
    intro out k hn _
    unfold ssa.verify.term_succs_loop; rw [loop]
    have hnotLt : ¬ k < alloc.vec.Vec.len cases := by intro h; have : k.val < cases.val.length := h; omega
    exact ⟨out, by simp [ssa.verify.term_succs_loop.body, hnotLt]⟩
  | succ n ih =>
    intro out k hn hcap
    by_cases hlt : k < alloc.vec.Vec.len cases
    · have hkLt : k.val < cases.val.length := hlt
      have hidx := vidx_slice_ok cases k hkLt
      obtain ⟨out1, hout1, hval⟩ := push_ok' out
        ((cases.val[k.val]'hkLt).target, alloc.vec.Vec.len (cases.val[k.val]'hkLt).args) (by omega)
      have hk1 : k.val + 1 ≤ Usize.max := by have := cases.property; omega
      obtain ⟨k2, hk2, hk2Val⟩ := usize_succ_ok k hk1
      have len1 : out1.val.length = out.val.length + 1 := by rw [hval]; simp
      obtain ⟨res, hres⟩ := ih out1 k2 (by omega) (by omega)
      refine ⟨res, ?_⟩
      unfold ssa.verify.term_succs_loop; rw [loop]
      simp only [ssa.verify.term_succs_loop.body, hlt, ↓reduceIte]
      rw [hidx, bind_ok, hout1, bind_ok, hk2, bind_ok, bind_ok]
      exact hres
    · unfold ssa.verify.term_succs_loop; rw [loop]
      exact ⟨out, by simp [ssa.verify.term_succs_loop.body, hlt]⟩

/-- `term_succs` succeeds when the edges fit. -/
theorem term_succs_ok (term : ssa.SsaTerm) (out : alloc.vec.Vec (ssa.BlockId × Usize))
    (fits : out.val.length + (termEdges term).length ≤ Usize.max) :
    ∃ ts, ssa.verify.term_succs term out = ok ts := by
  cases term with
  | Jump id args =>
    simp only [termEdges, List.length_singleton] at fits
    obtain ⟨v, hv, _⟩ := push_ok' out (id, alloc.vec.Vec.len args) (by omega)
    exact ⟨v, by simp only [ssa.verify.term_succs]; exact hv⟩
  | Branch c y ya n na =>
    simp only [termEdges, List.length_cons, List.length_nil] at fits
    obtain ⟨v1, h1, e1⟩ := push_ok' out (y, alloc.vec.Vec.len ya) (by omega)
    obtain ⟨v2, h2, _⟩ := push_ok' v1 (n, alloc.vec.Vec.len na) (by rw [e1]; simp; omega)
    exact ⟨v2, by simp only [ssa.verify.term_succs]; rw [h1, bind_ok]; exact h2⟩
  | Switch v kd cs d da =>
    simp only [termEdges, List.length_append, List.length_map, List.length_singleton] at fits
    obtain ⟨r, hr⟩ := term_succs_loop_ok cs _ out 0#usize (le_refl _) (by simp; omega)
    have hrv := term_succs_loop_eq _ _ hr
    obtain ⟨v2, h2, _⟩ := push_ok' r (d, alloc.vec.Vec.len da) (by rw [hrv]; simp; omega)
    exact ⟨v2, by simp only [ssa.verify.term_succs]; rw [hr, bind_ok]; exact h2⟩
  | Return _ => exact ⟨out, rfl⟩
  | TailCallDirect _ _ => exact ⟨out, rfl⟩
  | Raise _ _ => exact ⟨out, rfl⟩
  | Unreachable => exact ⟨out, rfl⟩
  | TailCallApply _ _ _ => exact ⟨out, rfl⟩
  | TailCallFun _ _ => exact ⟨out, rfl⟩
  | TailCallBif _ _ _ => exact ⟨out, rfl⟩

/-- The compactor's terminator rewrite keeps the edges, renumbering each target. -/
theorem remap_term_edges {ids : Slice U32} {term term' : ssa.SsaTerm}
    (run : ssa.verify.remap_term term ids = ok term') :
    (termEdges term').length = (termEdges term).length ∧
      ∀ (k : Nat) (e : ssa.BlockId × alloc.vec.Vec ssa.ValId), (termEdges term)[k]? = some e →
        ∃ new, ids.val[e.1.val]? = some new ∧ (termEdges term')[k]? = some (new, e.2) := by
  cases term with
  | Jump old args =>
    obtain ⟨new, at_, rfl⟩ := LiftEdges.remap_jump run
    refine ⟨rfl, fun k e found => ?_⟩
    match k, found with
    | 0, found =>
      simp only [termEdges, List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      exact ⟨new, at_, rfl⟩
    | k + 1, found => simp [termEdges] at found
  | Branch c y ya n na =>
    obtain ⟨ny, nn, ay, an, rfl⟩ := LiftEdges.remap_branch run
    refine ⟨rfl, fun k e found => ?_⟩
    match k, found with
    | 0, found =>
      simp only [termEdges, List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      exact ⟨ny, ay, rfl⟩
    | 1, found =>
      simp only [termEdges, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      exact ⟨nn, an, rfl⟩
    | k + 2, found => simp [termEdges] at found
  | Switch v kd cs d args =>
    obtain ⟨updated, nd, rfl, dAt, len, each⟩ := LiftEdges.remap_switch run
    refine ⟨by simp [termEdges, len], fun k e found => ?_⟩
    simp only [termEdges] at found ⊢
    rcases Nat.lt_or_ge k cs.val.length with lt | ge
    · rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map] at found
      obtain ⟨orig, origAt⟩ : ∃ o, cs.val[k]? = some o := ⟨_, List.getElem?_eq_getElem lt⟩
      rw [origAt] at found
      simp only [Option.map_some, Option.some.injEq] at found
      subst found
      obtain ⟨rw', rwAt, shape, idAt⟩ := each k orig origAt
      have argsEq : rw'.args = orig.args := by rw [shape]
      refine ⟨rw'.target, idAt, ?_⟩
      rw [List.getElem?_append_left (by simp [len]; exact lt), List.getElem?_map, rwAt]
      simp [argsEq]
    · have bound : k < cs.val.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp found).1
        simpa using this
      have kEq : k = cs.val.length := by omega
      subst kEq
      rw [List.getElem?_append_right (by simp)] at found
      simp only [List.length_map, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      refine ⟨nd, dAt, ?_⟩
      rw [List.getElem?_append_right (by simp [len])]
      simp [len]
  | Return _ => obtain rfl := (Result.ok_injective run).symm; exact ⟨rfl, fun k e found => by simp [termEdges] at found⟩
  | TailCallDirect _ _ => obtain rfl := (Result.ok_injective run).symm; exact ⟨rfl, fun k e found => by simp [termEdges] at found⟩
  | Raise _ _ => obtain rfl := (Result.ok_injective run).symm; exact ⟨rfl, fun k e found => by simp [termEdges] at found⟩
  | Unreachable => obtain rfl := (Result.ok_injective run).symm; exact ⟨rfl, fun k e found => by simp [termEdges] at found⟩
  | TailCallApply _ _ _ => obtain rfl := (Result.ok_injective run).symm; exact ⟨rfl, fun k e found => by simp [termEdges] at found⟩
  | TailCallFun _ _ => obtain rfl := (Result.ok_injective run).symm; exact ⟨rfl, fun k e found => by simp [termEdges] at found⟩
  | TailCallBif _ _ _ => obtain rfl := (Result.ok_injective run).symm; exact ⟨rfl, fun k e found => by simp [termEdges] at found⟩

/-- A translated edge's target row takes as many parameters as the edge passes. -/
theorem edge_arity {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {target : ssa.BlockId}
    {args : List ssa.ValId} {x : Spec.FullSsa.Edge} (h : CoreToFullSsa.edge f base entry target args = some x) :
    ∃ row, f.blocks.val[target.val]? = some row ∧ row.params.val.length = args.length := by
  unfold CoreToFullSsa.edge at h
  cases hb : f.blocks.val[target.val]? with
  | none => simp [hb] at h
  | some row =>
    by_cases len : row.params.val.length = args.length
    · exact ⟨row, rfl, len⟩
    · simp [hb, len] at h

private theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, ∃ y, f x = some y
  | [], _, _, x, mem => by cases mem
  | a :: tl, ys, h, x, mem => by
    cases ha : f a with
    | none => simp [List.mapM_cons, ha] at h
    | some b =>
      cases hs : tl.mapM f with
      | none => simp [List.mapM_cons, ha, hs] at h
      | some rest =>
        rcases List.mem_cons.mp mem with rfl | later
        · exact ⟨b, ha⟩
        · exact mapM_some_mem hs x later

/-- **A translated terminator's edges have the target arity.** -/
theorem termBlock_edges {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {term : ssa.SsaTerm}
    {link : CoreToFullSsa.Link} {block : LiftSsaExt.Block}
    (run : LiftSsaExt.termBlock f base entry term link = some block) :
    ∀ e ∈ termEdges term, ∃ row, f.blocks.val[e.1.val]? = some row ∧ row.params.val.length = e.2.val.length := by
  intro e mem
  cases term with
  | Jump dst args =>
    simp only [termEdges, List.mem_singleton] at mem
    subst mem
    cases hd : CoreToFullSsa.edge f base entry dst args.val with
    | none => simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, hd] at run
    | some _ => exact edge_arity hd
  | Branch c y ya n na =>
    simp only [termEdges, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · cases h1 : CoreToFullSsa.edge f base entry y ya.val with
      | none => simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, h1] at run
      | some _ => exact edge_arity h1
    · cases h2 : CoreToFullSsa.edge f base entry n na.val with
      | none =>
        cases h1 : CoreToFullSsa.edge f base entry y ya.val <;>
          simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, h1, h2] at run
      | some _ => exact edge_arity h2
  | Switch v kd cs d da =>
    simp only [termEdges, List.mem_append, List.mem_map, List.mem_singleton] at mem
    cases hm : cs.val.mapM (fun c =>
        (CoreToFullSsa.edge f base entry c.target c.args.val).map (LiftSsaExt.switchKey c.key, ·)) with
    | none => simp [LiftSsaExt.termBlock, hm] at run
    | some lowered =>
      rcases mem with ⟨c, cMem, rfl⟩ | rfl
      · obtain ⟨y, hy⟩ := mapM_some_mem hm c cMem
        cases he : CoreToFullSsa.edge f base entry c.target c.args.val with
        | none => simp [he] at hy
        | some _ => exact edge_arity he
      · cases hd : CoreToFullSsa.edge f base entry d da.val with
        | none => simp [LiftSsaExt.termBlock, hm, hd] at run
        | some _ => exact edge_arity hd
  | Return _ => simp [termEdges] at mem
  | TailCallDirect _ _ => simp [termEdges] at mem
  | Raise _ _ => simp [termEdges] at mem
  | Unreachable => simp [termEdges] at mem
  | TailCallApply _ _ _ => simp [termEdges] at mem
  | TailCallFun _ _ => simp [termEdges] at mem
  | TailCallBif _ _ _ => simp [termEdges] at mem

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
    (projected : LiftSsaExt.program core external funIndex = some program)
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
        (f := f) (base := base) (entry := entry.params.val) (link := CoreToFullSsa.programLink core funIndex)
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

/-- **A placed row's edges fit its verifier successor list** (any terminator). The compactor ran
`block_succs` on the row's remapped copy, which has the same edged instructions and as many
terminator edges. Stated for any reached row of a linked lift (a placement's, a `bs_match` piece's). -/
theorem term_cap_of {core : ssa.SsaProgram} [ProgOf core] {fn : ssa.SsaFunction} {lifted : LinkedLift core fn}
    {i : Nat} {original : ssa.SsaBlock}
    (originalAt : lifted.emitted.blocks.val[i]? = some original)
    (reachable : LiftReachability.Reachable lifted.emitted.blocks i) :
    ∃ ts, ssa.verify.term_succs original.term (alloc.vec.Vec.new (ssa.BlockId × Usize)) = ok ts ∧
      (original.instrs.val.filter hasEdge).length + ts.val.length ≤ Usize.max := by
  obtain ⟨ids, newId, moved, edges, remapped, succRun⟩ :=
    LiftLayout.compacted_moved_succs lifted.rows lifted.compaction _ _ originalAt reachable
  obtain ⟨_, _, instrRun, termRun⟩ := remapped
  have movedTs : ∃ ts', ssa.verify.term_succs moved.term (alloc.vec.Vec.new (ssa.BlockId × Usize)) = ok ts' := by
    have run := succRun
    unfold ssa.verify.block_succs at run
    obtain ⟨⟨st, out⟩, scan, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨ts', tsRun', _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨out', scan', _⟩ := verify_succs_scan_ok moved _ (alloc.vec.Vec.new U32) 0#usize (le_refl _)
      (by
        have := moved.instrs.property
        have := List.length_filter_le hasEdge moved.instrs.val
        simp only [show (alloc.vec.Vec.new U32).val = [] from rfl, show (0#usize).val = 0 from rfl,
          List.drop_zero, List.length_nil, Nat.zero_add]
        omega)
    rw [scan'] at scan
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective scan)
    exact ⟨ts', tsRun'⟩
  obtain ⟨ts', tsRun'⟩ := movedTs
  have bound := succs_bound tsRun' succRun
  have e2 := term_succs_eq _ _ tsRun'
  have same := (remap_term_edges termRun).1
  have counts : ts'.val.length = (termEdges original.term).length := by
    rw [e2]; simp [edgeCounts, same, alloc.vec.Vec.new]
  obtain ⟨width, rows⟩ := LiftEdges.remap_instructions instrRun
  have sameF : (original.instrs.val.filter hasEdge).length = (moved.instrs.val.filter hasEdge).length :=
    filter_length_congr width.symm (fun k a b ha hb => by
      obtain ⟨updated, atK, step⟩ := rows k a ha
      rw [hb] at atK
      obtain rfl := Option.some.inj atK
      rcases step.1 with ⟨noEdge, same⟩ | ⟨_, _, oldEdge, newEdge, _⟩
      · subst same; rfl
      · rw [hasEdge_some oldEdge, hasEdge_some newEdge])
  have fitsOrig : (alloc.vec.Vec.new (ssa.BlockId × Usize)).val.length + (termEdges original.term).length ≤
      Usize.max := by
    simp only [show (alloc.vec.Vec.new (ssa.BlockId × Usize)).val = [] from rfl, List.length_nil, Nat.zero_add]
    omega
  obtain ⟨ts, tsRun⟩ := term_succs_ok original.term _ fitsOrig
  have e1 := term_succs_eq _ _ tsRun
  refine ⟨ts, tsRun, ?_⟩
  have : ts.val.length = (termEdges original.term).length := by
    rw [e1]; simp [edgeCounts, alloc.vec.Vec.new]
  omega

theorem FramePlacement.term_cap {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) :
    ∃ ts, ssa.verify.term_succs site.original.term (alloc.vec.Vec.new (ssa.BlockId × Usize)) = ok ts ∧
      (site.original.instrs.val.filter hasEdge).length + ts.val.length ≤ Usize.max :=
  term_cap_of site.originalAt site.reachable

/-- **Every edge target of a placed row is reached.** -/
theorem FramePlacement.term_edge_reached {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {k : Nat} {id : U32} {args : alloc.vec.Vec ssa.ValId}
    (edgeAt : (termEdges site.original.term)[k]? = some (id, args)) :
    LiftReachability.Reachable site.lifted.emitted.blocks id.val := by
  obtain ⟨ts, tsRun, cap⟩ := site.term_cap
  have e := term_succs_eq _ _ tsRun
  have target : ts.val[k]? = some (id, alloc.vec.Vec.len args) := by
    rw [e]; simp [edgeCounts, alloc.vec.Vec.new, edgeAt]
  exact .edge site.reachable (term_successor site.originalAt tsRun cap target)

/-- **A numbered block at its start.** Any numbered block `dest` of the placement's function is emitted
on the schedule; at its first body cursor (one past its label) its row `id` is still empty, with the
parameters the emitted row ends with. -/
theorem FramePlacement.next_block_start {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {dest : Usize} {id : U32}
    (room : dest.val < site.state.bstart.val.length)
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
    (projected : LiftSsaExt.program core external funIndex = some program)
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

/-- **Named sub-input `EDGE-ARGS-READ` (owner G4-bsmatch, `RegistersAgree.mapped_defined_x/_y`).**
Every argument `edge_args` computes at a placement reads in the target frame. -/
def EdgeArgsRead : Prop :=
  ∀ (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core] {s t : Frame}
    (site : LiftMixed.FramePlacement core s t) {dest index : Usize}
    {arguments : alloc.vec.Vec BeamcCore.Opt.ssa.ValId},
    BeamcCore.Lift.ssa.lift.FnLift.edge_args site.state site.lifted.input dest none index =
      ok (.Ok arguments) →
    ∀ a ∈ arguments.val, ((CoreToFullSsa.operand site.entry.params.val a).read t.regs).isSome

/-- `EDGE-ARGS-READ` holds: `FramePlacement.edge_args_read` (the F bank of `RegistersAgree`). -/
theorem edgeArgsRead : EdgeArgsRead := by
  intro core _ s t site dest index arguments edge
  exact site.edge_args_read edge

/-- **Named sub-input `PLACEMENT-ENTERED` (Front C; to be discharged: an emitted block was entered by
the handler analysis).** A placement's block has a recorded entry stack. -/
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

end BeamcProofs.Top.LiftHopGeneric

import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Ssa.VerifyDom
/-
  Definition-table bounds read off the SSA verifier.

  `ssa.verify.collect_defs` sizes its table by `val_types`, and `set_def`
  rejects an id outside the table. Every block parameter and instruction
  destination of an accepted function is therefore a `val_types` slot.
-/

namespace BeamcProofs.Opt.Extracted.VerifyBounds

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)

/-! ### 1. Lowering lists against the verifier's lists -/

private theorem list_clone_self (xs : List ssa.ValId) :
    List.clone (fun a : ssa.ValId => ok a) xs = ok ⟨xs, rfl⟩ := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    unfold List.clone at ih ⊢
    simp [List.mapM_with_length, ih, Functor.map]

private theorem listN_roundtrip {α : Type} (xs : List α) :
    (Data.ListN.ListN.fromList xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, ih]

theorem extend_val (v : alloc.vec.Vec ssa.ValId) (s : Slice ssa.ValId)
    {out : alloc.vec.Vec ssa.ValId}
    (h : alloc.vec.Vec.extend_from_slice ssa.ValId.Insts.CoreCloneClone v s = ok out) :
    out.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · have hcl : List.clone ssa.ValId.Insts.CoreCloneClone.clone s.val = ok ⟨s.val, rfl⟩ :=
      list_clone_self s.val
    rw [bind_tc_eq, hcl, bind_ok] at h
    have hout := Result.ok_injective h
    subst hout
    simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from, Slice.val, listN_roundtrip]
  · simp at h

private theorem dests_mem_defs {ins : ssa.SsaInstr} {vals : alloc.vec.Vec ssa.ValId}
    (h : ssa.verify.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok vals) :
    ∀ v ∈ CoreToFullSsa.instrDests ins, v ∈ vals.val := by
  intro v hv
  cases ins <;> simp only [ssa.verify.instr_defs, CoreToFullSsa.instrDests] at h hv
  all_goals solve
    | (simp at hv)
    | (have := push_ok _ _ _ h; rw [this]; simp [alloc.vec.Vec.new]; simpa using hv)
    | (have := extend_val _ _ h; rw [this]; simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, hv])
    | (rw [bind_eq_ok] at h; obtain ⟨o1, h1, h2⟩ := h
       have hv1 := push_ok _ _ _ h1; have hv2 := push_ok _ _ _ h2
       rw [hv2, hv1]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
       rcases hv with rfl | rfl <;> simp [alloc.vec.Vec.new])

/-! ### 2. Definition-table writes stay inside the table -/

private theorem set_def_bound {d d' : ssa.verify.Defs} {v : ssa.ValId} {node : Std.U32}
    {pos : Std.I64} (h : ssa.verify.set_def d v node pos = ok (true, d')) :
    v.val < d.node.val.length ∧ d'.node.val.length = d.node.val.length := by
  unfold ssa.verify.set_def at h
  simp only [lift, bind_ok] at h
  change (if UScalar.cast .Usize v >= alloc.vec.Vec.len d.node then _ else _) = _ at h
  split at h
  · simp at h
  · rw [bind_eq_ok] at h; obtain ⟨old, _, h⟩ := h
    split at h
    · simp at h
    · rw [bind_eq_ok] at h; obtain ⟨⟨oldNode, nodeBack⟩, hn, h⟩ := h
      change Std.bind (alloc.vec.Vec.index_mut _ d.pos _) _ = _ at h
      rw [bind_eq_ok] at h; obtain ⟨⟨oldPos, posBack⟩, hp, h⟩ := h
      obtain ⟨hni, _, rfl⟩ := vidx_mut_ok _ _ _ _ hn
      obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ hp
      have he := congrArg Prod.snd (Result.ok_injective h)
      simp only at he
      subst d'
      simp only [cast_usize] at hni
      exact ⟨hni, by simp only [alloc.vec.Vec.set_val_eq, List.length_set]⟩

private theorem set_defs_bound {d d' : ssa.verify.Defs} {vs : Slice ssa.ValId}
    {node : Std.U32} {pos : Std.I64}
    (h : ssa.verify.set_defs d vs node pos = ok (true, d')) :
    (∀ v ∈ vs.val, v.val < d.node.val.length) ∧ d'.node.val.length = d.node.val.length := by
  unfold ssa.verify.set_defs ssa.verify.set_defs_loop at h
  refine loop_success _
    (fun (s : ssa.verify.Defs × Bool × Std.Usize) => s.2.1 = true →
      s.1.node.val.length = d.node.val.length ∧
      ∀ j (hj : j < vs.val.length), j < s.2.2.val → vs.val[j].val < d.node.val.length)
    (fun (s : Bool × ssa.verify.Defs) => s.1 = true →
      (∀ v ∈ vs.val, v.val < d.node.val.length) ∧ s.2.node.val.length = d.node.val.length)
    ?_ ?_ _ _ (fun _ => ⟨rfl, fun j _ hj => by simp at hj⟩) h rfl
  · rintro ⟨current, flag, k⟩ next hinv hstep
    dsimp only at hinv
    simp only [ssa.verify.set_defs_loop.body] at hstep
    change (if k < Slice.len vs then _ else _) = _ at hstep
    split at hstep
    · rw [bind_eq_ok] at hstep; obtain ⟨⟨after, b⟩, hset, hstep⟩ := hstep
      change Std.bind (k + 1#usize) _ = _ at hstep
      rw [bind_eq_ok] at hstep; obtain ⟨k', hk', hstep⟩ := hstep
      simp at hstep
      subst next
      dsimp only
      intro htrue
      change b = true at htrue
      subst b
      split at hset
      · rename_i hflag
        obtain ⟨hlen, hprev⟩ := hinv hflag
        rw [bind_eq_ok] at hset; obtain ⟨value, hv, hset⟩ := hset
        obtain ⟨hkv, rfl⟩ := sidx_ok _ _ _ hv
        rw [bind_eq_ok] at hset; obtain ⟨⟨ok', output⟩, hout, hset⟩ := hset
        change ok (output, ok') = ok (after, true) at hset
        simp at hset
        obtain ⟨rfl, rfl⟩ := hset
        obtain ⟨hlt, hlen'⟩ := set_def_bound hout
        have hk1 := add1_ok _ _ hk'
        refine ⟨hlen'.trans hlen, fun j hj hjk => ?_⟩
        by_cases hjeq : j = k.val
        · subst hjeq; omega
        · exact hprev j hj (by omega)
      · simp_all
    · simp at hstep
  · rintro ⟨current, flag, k⟩ out hinv hdone
    dsimp only at hinv
    simp only [ssa.verify.set_defs_loop.body] at hdone
    change (if k < Slice.len vs then _ else _) = _ at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i hk
      simp at hdone
      subst out
      dsimp only
      intro htrue
      obtain ⟨hlen, hall⟩ := hinv htrue
      refine ⟨fun v hv => ?_, hlen⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have hkl : vs.val.length ≤ k.val := by
        have : ¬ k.val < (Slice.len vs).val := hk
        simpa using this
      exact hall j hj (by omega)

private theorem def_instr_bound {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    {d d' : ssa.verify.Defs} {b i : Std.Usize}
    (h : ssa.verify.def_instr f g d b i = ok (true, d')) :
    (∀ blk ins, f.blocks.val[b.val]? = some blk → blk.instrs.val[i.val]? = some ins →
      ∀ v ∈ CoreToFullSsa.instrDests ins, v.val < d.node.val.length) ∧
    d'.node.val.length = d.node.val.length := by
  unfold ssa.verify.def_instr at h
  rw [bind_eq_ok] at h; obtain ⟨blk, hb, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨ins, hi, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨defs, hv, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨segment, _, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨ins', hi', h⟩ := h
  have heq := Result.ok_injective (hi'.symm.trans hi)
  subst ins'
  rw [bind_eq_ok] at h; obtain ⟨edge, _, h⟩ := h
  obtain ⟨hblt, rfl⟩ := vidx_ok _ _ _ hb
  obtain ⟨hilt, rfl⟩ := vidx_ok _ _ _ hi
  have hset : ∃ node pos, ssa.verify.set_defs d (alloc.vec.Vec.deref defs) node pos =
      ok (true, d') := by
    cases edge with
    | none =>
      change Std.bind (alloc.vec.Vec.index _ g.base b) _ = _ at h
      rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
      simp only [lift, bind_ok] at h
      exact ⟨_, _, h⟩
    | some _ =>
      change Std.bind (alloc.vec.Vec.index _ g.base b) _ = _ at h
      rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
      exact ⟨_, _, h⟩
  obtain ⟨node, pos, hset⟩ := hset
  obtain ⟨hall, hlen⟩ := set_defs_bound hset
  refine ⟨fun blk' ins' hblk' hins' v hvd => ?_, hlen⟩
  cases Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk')
  cases Option.some.inj ((List.getElem?_eq_getElem hilt).symm.trans hins')
  exact hall v (by simpa only [deref_val] using dests_mem_defs hv v hvd)

private theorem def_block_bound {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    {d d' : ssa.verify.Defs} {b : Std.Usize}
    (h : ssa.verify.def_block f g d b = ok (true, d')) :
    (∀ blk : ssa.SsaBlock, f.blocks.val[b.val]? = some blk → ∀ (j : Nat) (ins : ssa.SsaInstr), blk.instrs.val[j]? = some ins →
      ∀ v ∈ CoreToFullSsa.instrDests ins, v.val < d.node.val.length) ∧
    d'.node.val.length = d.node.val.length := by
  unfold ssa.verify.def_block at h
  rw [bind_eq_ok] at h; obtain ⟨blk, _, h⟩ := h
  change Std.bind (alloc.vec.Vec.index _ g.base b) _ = _ at h
  rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨⟨ok', init⟩, hinit, h⟩ := h
  unfold ssa.verify.def_block_loop at h
  refine loop_success _
    (fun (s : ssa.verify.Defs × Bool × Std.Usize) => s.2.1 = true →
      s.1.node.val.length = d.node.val.length ∧
      ∀ blk : ssa.SsaBlock, f.blocks.val[b.val]? = some blk → ∀ (j : Nat) (ins : ssa.SsaInstr), j < s.2.2.val →
        blk.instrs.val[j]? = some ins →
        ∀ v ∈ CoreToFullSsa.instrDests ins, v.val < d.node.val.length)
    (fun (s : Bool × ssa.verify.Defs) => s.1 = true →
      (∀ blk : ssa.SsaBlock, f.blocks.val[b.val]? = some blk → ∀ (j : Nat) (ins : ssa.SsaInstr), blk.instrs.val[j]? = some ins →
        ∀ v ∈ CoreToFullSsa.instrDests ins, v.val < d.node.val.length) ∧
      s.2.node.val.length = d.node.val.length)
    ?_ ?_ _ _ ?_ h rfl
  · rintro ⟨current, flag, i⟩ next hinv hstep
    dsimp only at hinv
    simp only [ssa.verify.def_block_loop.body] at hstep
    rw [bind_eq_ok] at hstep; obtain ⟨block, hblock, hstep⟩ := hstep
    change (if i < alloc.vec.Vec.len block.instrs then _ else _) = _ at hstep
    split at hstep
    · rw [bind_eq_ok] at hstep; obtain ⟨⟨after, valid⟩, he, hstep⟩ := hstep
      change Std.bind (i + 1#usize) _ = _ at hstep
      rw [bind_eq_ok] at hstep; obtain ⟨i', hi', hstep⟩ := hstep
      simp at hstep
      subst next
      dsimp only
      intro htrue
      change valid = true at htrue
      subst valid
      split at he
      · rename_i hflag
        obtain ⟨hlen, hprev⟩ := hinv hflag
        rw [bind_eq_ok] at he; obtain ⟨⟨keep, result⟩, hcheck, he⟩ := he
        change ok (result, keep) = ok (after, true) at he
        simp at he
        obtain ⟨rfl, rfl⟩ := he
        change ssa.verify.def_instr f g current b i = ok (true, result) at hcheck
        obtain ⟨hnew, hlen'⟩ := def_instr_bound hcheck
        have hi1 := add1_ok _ _ hi'
        refine ⟨hlen'.trans hlen, fun blk' hblk' j ins hj hins => ?_⟩
        by_cases hjeq : j = i.val
        · subst hjeq
          intro v hv
          exact hlen ▸ hnew blk' ins hblk' hins v hv
        · exact hprev blk' hblk' j ins (by omega) hins
      · simp_all
    · simp at hstep
  · rintro ⟨current, flag, i⟩ out hinv hdone
    dsimp only at hinv
    simp only [ssa.verify.def_block_loop.body] at hdone
    rw [bind_eq_ok] at hdone; obtain ⟨block, hblock, hdone⟩ := hdone
    change (if i < alloc.vec.Vec.len block.instrs then _ else _) = _ at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i hi
      simp at hdone
      subst out
      dsimp only
      intro htrue
      obtain ⟨hlen, hall⟩ := hinv htrue
      refine ⟨fun blk' hblk' j ins hins => ?_, hlen⟩
      obtain ⟨hblt, rfl⟩ := vidx_ok _ _ _ hblock
      cases Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk')
      have hjl := (List.getElem?_eq_some_iff.mp hins).1
      have hil : (f.blocks.val[b.val]'hblt).instrs.val.length ≤ i.val := by
        have : ¬ i.val < (alloc.vec.Vec.len (f.blocks.val[b.val]'hblt).instrs).val := hi
        simpa using this
      exact hall _ hblk' j ins (by omega) hins
  · intro hok
    change ok' = true at hok
    subst ok'
    obtain ⟨_, hlen⟩ := set_defs_bound hinit
    exact ⟨hlen, fun _ _ j _ hj => by simp at hj⟩

private theorem def_block_params {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    {d d' : ssa.verify.Defs} {b : Std.Usize}
    (h : ssa.verify.def_block f g d b = ok (true, d')) :
    ∀ blk : ssa.SsaBlock, f.blocks.val[b.val]? = some blk →
      ∀ v ∈ blk.params.val, v.val < d.node.val.length := by
  unfold ssa.verify.def_block at h
  rw [bind_eq_ok] at h; obtain ⟨blk, hb, h⟩ := h
  change Std.bind (alloc.vec.Vec.index _ g.base b) _ = _ at h
  rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨⟨ok', init⟩, hinit, h⟩ := h
  unfold ssa.verify.def_block_loop at h
  have started : ok' = true := by
    refine loop_success _
      (fun (s : ssa.verify.Defs × Bool × Std.Usize) => s.2.1 = true → ok' = true)
      (fun (s : Bool × ssa.verify.Defs) => s.1 = true → ok' = true)
      ?_ ?_ _ _ (fun hok => hok) h rfl
    · rintro ⟨current, flag, i⟩ next hinv hstep
      dsimp only at hinv
      simp only [ssa.verify.def_block_loop.body] at hstep
      rw [bind_eq_ok] at hstep; obtain ⟨block, _, hstep⟩ := hstep
      change (if i < alloc.vec.Vec.len block.instrs then _ else _) = _ at hstep
      split at hstep
      · rw [bind_eq_ok] at hstep; obtain ⟨⟨after, valid⟩, he, hstep⟩ := hstep
        change Std.bind (i + 1#usize) _ = _ at hstep
        rw [bind_eq_ok] at hstep; obtain ⟨i', _, hstep⟩ := hstep
        simp at hstep
        subst next
        dsimp only
        intro htrue
        change valid = true at htrue
        subst valid
        split at he
        · rename_i hflag
          exact hinv hflag
        · simp_all
      · simp at hstep
    · rintro ⟨current, flag, i⟩ out hinv hdone
      dsimp only at hinv
      simp only [ssa.verify.def_block_loop.body] at hdone
      rw [bind_eq_ok] at hdone; obtain ⟨block, _, hdone⟩ := hdone
      change (if i < alloc.vec.Vec.len block.instrs then _ else _) = _ at hdone
      split at hdone
      · simp [bind_eq_ok] at hdone
      · simp at hdone
        subst out
        exact hinv
  subst started
  obtain ⟨hall, _⟩ := set_defs_bound hinit
  obtain ⟨hblt, rfl⟩ := vidx_ok _ _ _ hb
  intro blk' hblk' v hv
  cases Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk')
  exact hall v (by simpa only [deref_val] using hv)

private theorem resized_new {α : Type} (clone : core.clone.Clone α)
    (n : Std.Usize) (elem : α) (out : alloc.vec.Vec α)
    (hc : clone.clone elem = ok elem)
    (h : alloc.vec.Vec.resize clone (alloc.vec.Vec.new α) n elem = ok out) :
    out.val = List.replicate n.val elem := by
  have hs := alloc.vec.Vec.resize_spec clone (alloc.vec.Vec.new α) n elem hc
  rw [h] at hs
  simpa [List.resize] using (WP.spec_ok out).mp hs

theorem collect_defs_bound {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    {defs : ssa.verify.Defs} (h : ssa.verify.collect_defs f g = ok (some defs)) :
    defs.node.val.length = f.val_types.val.length ∧
    ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk → ∀ (j : Nat) (ins : ssa.SsaInstr), blk.instrs.val[j]? = some ins →
      ∀ v ∈ CoreToFullSsa.instrDests ins, v.val < f.val_types.val.length := by
  unfold ssa.verify.collect_defs at h
  change Std.bind (alloc.vec.Vec.resize _ _ _ _) _ = _ at h
  rw [bind_eq_ok] at h; obtain ⟨node, hn, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨pos, _, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨⟨d, valid⟩, hloop, h⟩ := h
  cases valid
  · simp at h
  · have hout : d = defs := by simpa using h
    subst d
    have hnodes := resized_new _ _ _ _ rfl hn
    have hinit : node.val.length = f.val_types.val.length := by
      simp [hnodes, alloc.vec.Vec.len]
    unfold ssa.verify.collect_defs_loop at hloop
    refine loop_success _
      (fun (s : ssa.verify.Defs × Bool × Std.Usize) => s.2.1 = true →
        s.1.node.val.length = f.val_types.val.length ∧
        ∀ (b : Nat) (blk : ssa.SsaBlock), b < s.2.2.val → f.blocks.val[b]? = some blk → ∀ (j : Nat) (ins : ssa.SsaInstr),
          blk.instrs.val[j]? = some ins →
          ∀ v ∈ CoreToFullSsa.instrDests ins, v.val < f.val_types.val.length)
      (fun (s : ssa.verify.Defs × Bool) => s.2 = true →
        s.1.node.val.length = f.val_types.val.length ∧
        ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk → ∀ (j : Nat) (ins : ssa.SsaInstr), blk.instrs.val[j]? = some ins →
          ∀ v ∈ CoreToFullSsa.instrDests ins, v.val < f.val_types.val.length)
      ?_ ?_ _ _ (fun _ => ⟨hinit, fun b _ hb => by simp at hb⟩) hloop rfl
    · rintro ⟨current, flag, b⟩ next hinv hstep
      dsimp only at hinv
      simp only [ssa.verify.collect_defs_loop.body] at hstep
      change (if b < alloc.vec.Vec.len f.blocks then _ else _) = _ at hstep
      split at hstep
      · rw [bind_eq_ok] at hstep; obtain ⟨⟨after, valid'⟩, hdef, hstep⟩ := hstep
        change Std.bind (b + 1#usize) _ = _ at hstep
        rw [bind_eq_ok] at hstep; obtain ⟨b', hb', hstep⟩ := hstep
        simp at hstep
        subst next
        dsimp only
        intro htrue
        change valid' = true at htrue
        subst valid'
        split at hdef
        · rename_i hflag
          obtain ⟨hlen, hprev⟩ := hinv hflag
          rw [bind_eq_ok] at hdef; obtain ⟨⟨keep, output⟩, hc, hdef⟩ := hdef
          change ok (output, keep) = ok (after, true) at hdef
          simp at hdef
          obtain ⟨rfl, rfl⟩ := hdef
          change ssa.verify.def_block f g current b = ok (true, output) at hc
          obtain ⟨hnew, hlen'⟩ := def_block_bound hc
          have hb1 := add1_ok _ _ hb'
          refine ⟨hlen'.trans hlen, fun b'' blk hb'' hblk j ins hins => ?_⟩
          by_cases hbeq : b'' = b.val
          · subst hbeq
            intro v hv
            exact hlen ▸ hnew blk hblk j ins hins v hv
          · exact hprev b'' blk (by omega) hblk j ins hins
        · simp_all
      · simp at hstep
    · rintro ⟨current, flag, b⟩ output hinv hdone
      dsimp only at hinv
      simp only [ssa.verify.collect_defs_loop.body] at hdone
      change (if b < alloc.vec.Vec.len f.blocks then _ else _) = _ at hdone
      split at hdone
      · simp [bind_eq_ok] at hdone
      · rename_i hb
        simp at hdone
        subst output
        dsimp only
        intro htrue
        obtain ⟨hlen, hall⟩ := hinv htrue
        refine ⟨hlen, fun b' blk hblk j ins hins => ?_⟩
        have hbl := (List.getElem?_eq_some_iff.mp hblk).1
        have : f.blocks.val.length ≤ b.val := by
          have : ¬ b.val < (alloc.vec.Vec.len f.blocks).val := hb
          simpa using this
        exact hall b' blk (by omega) hblk j ins hins

theorem collect_defs_params {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    {defs : ssa.verify.Defs} (h : ssa.verify.collect_defs f g = ok (some defs)) :
    ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
      ∀ v ∈ blk.params.val, v.val < f.val_types.val.length := by
  unfold ssa.verify.collect_defs at h
  change Std.bind (alloc.vec.Vec.resize _ _ _ _) _ = _ at h
  rw [bind_eq_ok] at h; obtain ⟨node, hn, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨pos, _, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨⟨d, valid⟩, hloop, h⟩ := h
  cases valid
  · simp at h
  · have hnodes := resized_new _ _ _ _ rfl hn
    have hinit : node.val.length = f.val_types.val.length := by
      simp [hnodes, alloc.vec.Vec.len]
    unfold ssa.verify.collect_defs_loop at hloop
    refine loop_success _
      (fun (s : ssa.verify.Defs × Bool × Std.Usize) => s.2.1 = true →
        s.1.node.val.length = f.val_types.val.length ∧
        ∀ (b : Nat) (blk : ssa.SsaBlock), b < s.2.2.val → f.blocks.val[b]? = some blk →
          ∀ v ∈ blk.params.val, v.val < f.val_types.val.length)
      (fun (s : ssa.verify.Defs × Bool) => s.2 = true →
        ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
          ∀ v ∈ blk.params.val, v.val < f.val_types.val.length)
      ?_ ?_ _ _ (fun _ => ⟨hinit, fun b _ hb => by simp at hb⟩) hloop rfl
    · rintro ⟨current, flag, b⟩ next hinv hstep
      dsimp only at hinv
      simp only [ssa.verify.collect_defs_loop.body] at hstep
      change (if b < alloc.vec.Vec.len f.blocks then _ else _) = _ at hstep
      split at hstep
      · rw [bind_eq_ok] at hstep; obtain ⟨⟨after, valid'⟩, hdef, hstep⟩ := hstep
        change Std.bind (b + 1#usize) _ = _ at hstep
        rw [bind_eq_ok] at hstep; obtain ⟨b', hb', hstep⟩ := hstep
        simp at hstep
        subst next
        dsimp only
        intro htrue
        change valid' = true at htrue
        subst valid'
        split at hdef
        · rename_i hflag
          obtain ⟨hlen, hprev⟩ := hinv hflag
          rw [bind_eq_ok] at hdef; obtain ⟨⟨keep, output⟩, hc, hdef⟩ := hdef
          change ok (output, keep) = ok (after, true) at hdef
          simp at hdef
          obtain ⟨rfl, rfl⟩ := hdef
          change ssa.verify.def_block f g current b = ok (true, output) at hc
          have hnew := def_block_params hc
          obtain ⟨_, hlen'⟩ := def_block_bound hc
          have hb1 := add1_ok _ _ hb'
          refine ⟨hlen'.trans hlen, fun b'' blk hb'' hblk => ?_⟩
          by_cases hbeq : b'' = b.val
          · subst hbeq
            intro v hv
            exact hlen ▸ hnew blk hblk v hv
          · exact hprev b'' blk (by omega) hblk
        · simp_all
      · simp at hstep
    · rintro ⟨current, flag, b⟩ output hinv hdone
      dsimp only at hinv
      simp only [ssa.verify.collect_defs_loop.body] at hdone
      change (if b < alloc.vec.Vec.len f.blocks then _ else _) = _ at hdone
      split at hdone
      · simp [bind_eq_ok] at hdone
      · rename_i hb
        simp at hdone
        subst output
        dsimp only
        intro htrue
        obtain ⟨_, hall⟩ := hinv htrue
        intro b' blk hblk
        have hbl := (List.getElem?_eq_some_iff.mp hblk).1
        have : f.blocks.val.length ≤ b.val := by
          have : ¬ b.val < (alloc.vec.Vec.len f.blocks).val := hb
          simpa using this
        exact hall b' blk (by omega) hblk

end BeamcProofs.Opt.Extracted.VerifyBounds

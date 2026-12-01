import BeamcProofs.Opt.Extracted.Tco
import BeamcProofs.Opt.EscapeCommon

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Extracted

open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok loop_ind add1_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private def RewritesPrefix (me : ssa.FuncId) (header : ssa.BlockId) (charges : Bool)
    (before after : alloc.vec.Vec ssa.SsaBlock) (visited : Nat) : Prop :=
  after.val.length = before.val.length ∧
  ∀ j : Nat, if j < visited then
    ∀ b, before.val[j]? = some b →
      ∃ n b', after.val[j]? = some b' ∧ TailRewrite b me header charges n b'
    else after.val[j]? = before.val[j]?

private def code (f : ssa.SsaFunction) : ssa.SsaFunction :=
  { f with val_types := alloc.vec.Vec.new _ }

private def AllocationFrame (before after : alloc.vec.Vec ssa.SsaFunction) (fi : Nat) : Prop :=
  after.val.length = before.val.length ∧
  ∀ j : Nat, if j = fi then
    (after.val[j]?).map code = (before.val[j]?).map code
    else after.val[j]? = before.val[j]?

private theorem new_val_code {f f' : ssa.SsaFunction} {facts facts' : opt.facts.Facts}
    {fi : Std.Usize} {ty : ssa.ValType} {fact : witness.ValFact} {v : ssa.ValId}
    (h : opt.rewrite.new_val f facts fi ty fact = ok (v, f', facts')) :
    code f' = code f := by
  simp only [opt.rewrite.new_val, lift, bind_ok] at h
  rw [bind_eq_ok] at h
  obtain ⟨_, _, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨_, _, h⟩ := h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl, _⟩ := h
  rfl

private theorem allocate_entry_frame (functions grown : alloc.vec.Vec ssa.SsaFunction)
    (fi : Std.Usize) (facts grownFacts : opt.facts.Facts)
    (oldParams newParams : alloc.vec.Vec ssa.ValId)
    (h : opt.tco.tco_loop1 functions fi facts oldParams (alloc.vec.Vec.with_capacity _ oldParams.len)
      0#usize = ok (grown, grownFacts, newParams)) :
    AllocationFrame functions grown fi.val := by
  unfold opt.tco.tco_loop1 at h
  refine loop_ind _ (fun (_, _, _, k) => oldParams.val.length - k.val)
    (fun (fs, _, _, _) => AllocationFrame functions fs fi.val)
    (fun (fs, _, _) => AllocationFrame functions fs fi.val) ?_ _ _
    (by simp [AllocationFrame]) h
  rintro ⟨fs, fx, np, k⟩ hframe
  constructor
  · intro out hdone
    simp only [opt.tco.tco_loop1.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · simp at hdone
      subst out
      exact hframe
  · intro next hn
    simp only [opt.tco.tco_loop1.body] at hn
    split at hn
    · rename_i hlt
      iterate 5
        rw [bind_eq_ok] at hn
        obtain ⟨_, _, hn⟩ := hn
      rw [bind_eq_ok] at hn
      obtain ⟨⟨f, put⟩, hf, hn⟩ := hn
      obtain ⟨hfi, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ hf
      change Std.bind (opt.rewrite.new_val _ fx fi _ _) _ = ok (cont next) at hn
      rw [bind_eq_ok] at hn
      obtain ⟨⟨v, f', fx'⟩, hnew, hn⟩ := hn
      change Std.bind (alloc.vec.Vec.push np v) _ = ok (cont next) at hn
      rw [bind_eq_ok] at hn
      obtain ⟨np', _, hn⟩ := hn
      rw [bind_eq_ok] at hn
      obtain ⟨k', hsucc, hn⟩ := hn
      simp at hn
      subst next
      have hval := add1_ok _ _ hsucc
      have hk : k.val < oldParams.val.length := by simpa using hlt
      refine ⟨⟨by simp [alloc.vec.Vec.set_val_eq, hframe.1], ?_⟩, ?_⟩
      swap
      · change oldParams.val.length - k'.val < oldParams.val.length - k.val
        omega
      intro j
      simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set]
      by_cases he : j = fi.val
      · subst j
        simp only [hfi, ↓reduceIte, Option.map_some, new_val_code hnew]
        simpa only [↓reduceIte, List.getElem?_eq_getElem hfi, Option.map_some] using hframe.2 fi.val
      · simpa only [he, Ne.symm he, ↓reduceIte] using hframe.2 j
    · simp at hn

/-- The last loop of the production pass applies the proved block rewrite
exactly once to each relocated block. -/
theorem tco_rewrite_blocks (me : ssa.FuncId) (header : ssa.BlockId) (charges : Bool)
    (f : ssa.SsaFunction)
    (id : ssa.FuncId) (modAtom funAtom : Std.U32) (arity : Std.U16) (conv : ssa.CallConv)
    (params rets : alloc.vec.Vec ssa.ValType) (out : alloc.vec.Vec ssa.SsaBlock)
    (types : alloc.vec.Vec ssa.ValType) (n : Std.U32)
    (h : opt.tco.tco_loop2 me 0#usize f charges header 0#u32 =
      ok (id, modAtom, funAtom, arity, conv, params, rets, out, types, n)) :
    out.val.length = f.blocks.val.length ∧
      ∀ (j : Nat) b, f.blocks.val[j]? = some b →
        ∃ count b', out.val[j]? = some b' ∧ TailRewrite b me header charges count b' := by
  unfold opt.tco.tco_loop2 at h
  refine loop_ind _ (fun (k, cur, _) => cur.blocks.val.length - k.val)
    (fun (k, cur, _) => RewritesPrefix me header charges f.blocks cur.blocks k.val)
    (fun (_, _, _, _, _, _, _, blocks, _, _) =>
      blocks.val.length = f.blocks.val.length ∧
        ∀ (j : Nat) b, f.blocks.val[j]? = some b →
          ∃ count b', blocks.val[j]? = some b' ∧ TailRewrite b me header charges count b')
    ?_ _ _ (by simp [RewritesPrefix]) h
  rintro ⟨k, cur, count⟩ ⟨hlen, hprev⟩
  constructor
  · intro y hy
    simp only [opt.tco.tco_loop2.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hdone
      have hk : cur.blocks.val.length ≤ k.val := by simpa using hdone
      simp at hy
      subst y
      refine ⟨hlen, fun j b hb => ?_⟩
      have hj := (List.getElem?_eq_some_iff.mp hb).1
      exact (ite_eq_left (show j < k.val by omega) ▸ hprev j) b hb
  · intro next hn
    simp only [opt.tco.tco_loop2.body] at hn
    split at hn
    · rw [bind_eq_ok] at hn
      obtain ⟨⟨block, put⟩, hread, hn⟩ := hn
      obtain ⟨hk, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ hread
      change Std.bind (opt.tco.rewrite_tail cur.blocks.val[k.val] me header charges) _ =
        ok (cont next) at hn
      rw [bind_eq_ok] at hn
      obtain ⟨⟨written, updated⟩, hwrite, hn⟩ := hn
      change Std.bind (count + written) _ = ok (cont next) at hn
      rw [bind_eq_ok] at hn
      obtain ⟨count', _, hn⟩ := hn
      rw [bind_eq_ok] at hn
      obtain ⟨k', hsucc, hn⟩ := hn
      simp at hn
      subst next
      have hk' := add1_ok _ _ hsucc
      refine ⟨?_, by simp [alloc.vec.Vec.set_val_eq]; omega⟩
      refine ⟨by simp [alloc.vec.Vec.set_val_eq, hlen], ?_⟩
      intro j
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set]
      by_cases he : j = k.val
      · subst j
        have hs : cur.blocks.val[k.val]? = f.blocks.val[k.val]? := by
          simpa using hprev k.val
        have hsource : f.blocks.val[k.val]? = some cur.blocks.val[k.val] :=
          hs.symm.trans (List.getElem?_eq_getElem hk)
        simp only [hk, ↓reduceIte, hk', Nat.lt_succ_self]
        intro b hb
        have hsame := Option.some.inj (hb.symm.trans hsource)
        subst b
        exact ⟨written, updated, rfl, rewrite_tail_sound _ _ _ _ hwrite⟩
      · have hne : k.val ≠ j := Ne.symm he
        have hprefix : j < k'.val ↔ j < k.val := by omega
        simpa only [hprefix, hne, ↓reduceIte] using hprev j
    · simp at hn

/-- A successful transforming call to the production TCO pass. The entry
guard inspects the source instructions, and the final loop rewrites the
relocated blocks. Other functions retain their full Rust representation. -/
structure TcoOutput (p q : ssa.SsaProgram) (fi : Std.Usize) where
  original : ssa.SsaFunction
  allocated : ssa.SsaFunction
  relocated : ssa.SsaFunction
  rewritten : ssa.SsaFunction
  header : ssa.BlockId
  charges : Bool
  params : alloc.vec.Vec ssa.ValId
  sourceFn : p.functions.val[fi.val]? = some original
  allocatedBlocks : allocated.blocks = original.blocks
  guard : ∃ entry, original.blocks.val[0]? = some entry ∧
    opt.tco.entry_charges_all_edges entry.instrs.deref = ok charges
  relocation : opt.rewrite.prepend_entry allocated params (alloc.vec.Vec.new _) params =
    ok (header, relocated)
  targetFn : q.functions.val[fi.val]? = some rewritten
  otherFns : ∀ j : Nat, j ≠ fi.val → q.functions.val[j]? = p.functions.val[j]?
  blockCount : rewritten.blocks.val.length = relocated.blocks.val.length
  blockRewrite : ∀ (j : Nat) b, relocated.blocks.val[j]? = some b →
    ∃ count b', rewritten.blocks.val[j]? = some b' ∧
      TailRewrite b original.id header charges count b'

/-- The real pass either returns its input or performs the entry relocation
and the proved per-block rewrite. -/
theorem tco_output {p q : ssa.SsaProgram} {fi : Std.Usize} {fx fx' : opt.facts.Facts}
    {count : Std.U32} (h : opt.tco.tco p fi fx = ok (count, q, fx')) :
    (count = 0#u32 ∧ q = p ∧ fx' = fx) ∨ Nonempty (TcoOutput p q fi) := by
  unfold opt.tco.tco at h
  rw [bind_eq_ok] at h
  obtain ⟨src, hsrc, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨nif, _, h⟩ := h
  split at h
  · exact .inl (by simpa using h.symm)
  · rw [bind_eq_ok] at h
    obtain ⟨has, _, h⟩ := h
    split at h
    swap
    · exact .inl (by simpa using h.symm)
    rw [hsrc, bind_ok] at h
    rw [bind_eq_ok] at h
    obtain ⟨entry, _, h⟩ := h
    rw [bind_eq_ok] at h
    obtain ⟨oldParams, _, h⟩ := h
    rw [bind_eq_ok] at h
    obtain ⟨⟨grown, grownFacts, params⟩, halloc, h⟩ := h
    change Std.bind (alloc.vec.Vec.index_mut _ grown fi) _ = ok (count, q, fx') at h
    rw [bind_eq_ok] at h
    obtain ⟨⟨allocated, put⟩, hput, h⟩ := h
    obtain ⟨hib, ha, rfl⟩ := vidx_mut_ok _ _ _ _ hput
    change Std.bind (alloc.vec.Vec.index _ allocated.blocks 0#usize) _ =
      ok (count, q, fx') at h
    rw [bind_eq_ok] at h
    obtain ⟨allocatedEntry, hae, h⟩ := h
    rw [bind_eq_ok] at h
    obtain ⟨charges, hg, h⟩ := h
    rw [val_ids_clone, bind_ok] at h
    rw [bind_eq_ok] at h
    obtain ⟨⟨header, relocated⟩, hloc, h⟩ := h
    change Std.bind (opt.tco.tco_loop2 src.id 0#usize relocated charges header 0#u32) _ =
      ok (count, q, fx') at h
    rw [bind_eq_ok] at h
    obtain ⟨⟨id, m, fn, ar, conv, pt, rt, blocks, types, n⟩, htail, h⟩ := h
    let final : ssa.SsaFunction := ⟨id, m, fn, ar, conv, pt, rt, blocks, types⟩
    have hq : q = { p with functions := grown.set fi final } := by
      exact (congrArg (fun r : Std.U32 × ssa.SsaProgram × opt.facts.Facts => r.2.1)
        (Result.ok_injective h)).symm
    have hpieces := tco_rewrite_blocks _ _ _ _ _ _ _ _ _ _ _ _ _ _ htail
    have hframe := allocate_entry_frame _ _ _ _ _ _ _ halloc
    obtain ⟨hia, hsrc'⟩ := vidx_ok _ _ _ hsrc
    have hb : allocated.blocks = src.blocks := by
      have he := hframe.2 fi.val
      simp only [↓reduceIte, List.getElem?_eq_getElem hib, List.getElem?_eq_getElem hia,
        Option.map_some, ← ha, ← hsrc', Option.some.injEq] at he
      have hcode := congrArg ssa.SsaFunction.blocks he
      exact hcode
    obtain ⟨he, heq⟩ := vidx_ok _ _ _ hae
    refine .inr ⟨{
      original := src
      allocated := allocated
      relocated := relocated
      rewritten := final
      header := header
      charges := charges
      params := params
      sourceFn := by rw [List.getElem?_eq_getElem hia, ← hsrc']
      allocatedBlocks := hb
      guard := ⟨allocatedEntry, ?_, hg⟩
      relocation := hloc
      targetFn := ?_
      otherFns := ?_
      blockCount := hpieces.1
      blockRewrite := hpieces.2
    }⟩
    · rw [← hb]
      exact (List.getElem?_eq_getElem (by simpa using he)).trans (congrArg some heq.symm)
    · simp [hq, alloc.vec.Vec.set_val_eq, hib]
    · intro j hj
      simpa [hq, alloc.vec.Vec.set_val_eq, List.getElem?_set, hj, Ne.symm hj] using hframe.2 j

/-- A rewritten tail edge from a successful call to the full Rust pass
either adds a positive charge at the tail site or relies on a positive
check reached before any side exit from the source entry. -/
theorem TcoOutput.tail_charge {p q : ssa.SsaProgram} {fi : Std.Usize}
    (run : TcoOutput p q fi) {i : Nat} {block : ssa.SsaBlock}
    {args : alloc.vec.Vec ssa.ValId}
    (hb : run.relocated.blocks.val[i]? = some block)
    (ht : block.term = .TailCallDirect run.original.id args) :
    ∃ out, run.rewritten.blocks.val[i]? = some out ∧
      out.term = .Jump run.header args ∧
      ((∃ entry, run.original.blocks.val[0]? = some entry ∧ EntryCharges entry.instrs.val) ∨
        out.instrs.val = block.instrs.val ++ [.RedsCheck 1#u32]) := by
  obtain ⟨count, out, ho, hr⟩ := run.blockRewrite i block hb
  simp only [TailRewrite, ht, ↓reduceIte] at hr
  refine ⟨out, ho, hr.2.2.2.1, ?_⟩
  obtain ⟨entry, he, hg⟩ := run.guard
  cases hc : run.charges
  · exact .inr (by simpa [hc] using hr.2.2.2.2)
  · rw [hc] at hg
    exact .inl ⟨entry, he, by
      simpa only [BeamcProofs.Ssa.deref_val] using
        entry_charges_all_edges_sound (alloc.vec.Vec.deref entry.instrs) hg⟩

end BeamcProofs.Opt.Extracted

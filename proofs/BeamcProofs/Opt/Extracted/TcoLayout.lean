import BeamcProofs.Opt.Extracted.TcoPass
import BeamcProofs.Ssa.VerifyCert

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Extracted

open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok loop_ind add1_ok push_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private theorem remap_instrs_keeps_params (map : alloc.vec.Vec Std.U32) (block : ssa.SsaBlock)
    {id : ssa.BlockId} {params : alloc.vec.Vec ssa.ValId}
    {instrs : alloc.vec.Vec ssa.SsaInstr} {term : ssa.SsaTerm}
    (h : opt.rewrite.prepend_entry_loop1_loop0 map block 0#usize =
      ok (id, params, instrs, term)) :
    params = block.params := by
  unfold opt.rewrite.prepend_entry_loop1_loop0 at h
  refine loop_ind _ (fun (b, i) => b.instrs.val.length - i.val)
    (fun (b, _) => b.params = block.params)
    (fun (_, params, _, _) => params = block.params) ?_ _ _ rfl h
  rintro ⟨cur, k⟩ hinv
  constructor
  · intro r hr
    simp only [opt.rewrite.prepend_entry_loop1_loop0.body] at hr
    split at hr
    · simp [bind_eq_ok] at hr
    · simp at hr
      subst r
      exact hinv
  · intro r hr
    simp only [opt.rewrite.prepend_entry_loop1_loop0.body] at hr
    split at hr
    · rw [bind_eq_ok] at hr
      obtain ⟨⟨ins, put⟩, hread, hr⟩ := hr
      obtain ⟨hbound, _, rfl⟩ := vidx_mut_ok _ _ _ _ hread
      change Std.bind (opt.ir.instr_remap_blocks ins map.deref) _ = _ at hr
      rw [bind_eq_ok] at hr
      obtain ⟨out, _, hr⟩ := hr
      rw [bind_eq_ok] at hr
      obtain ⟨k', hnext, hr⟩ := hr
      simp at hr
      subst r
      have hval := add1_ok _ _ hnext
      refine ⟨hinv, ?_⟩
      simp [alloc.vec.Vec.set_val_eq]
      omega
    · simp at hr

private def parameters (blocks : alloc.vec.Vec ssa.SsaBlock) : List (alloc.vec.Vec ssa.ValId) :=
  blocks.val.map (·.params)

private theorem remap_blocks_keeps_params (blocks out : alloc.vec.Vec ssa.SsaBlock)
    (map : alloc.vec.Vec Std.U32)
    (h : opt.rewrite.prepend_entry_loop1 blocks blocks.len map 0#usize = ok out) :
    parameters out = parameters blocks := by
  unfold opt.rewrite.prepend_entry_loop1 at h
  refine loop_ind _ (fun (_, k) => blocks.val.length - k.val)
    (fun (cur, _) => parameters cur = parameters blocks)
    (fun cur => parameters cur = parameters blocks) ?_ _ _ rfl h
  rintro ⟨cur, k⟩ he
  constructor
  · intro out hout
    simp only [opt.rewrite.prepend_entry_loop1.body] at hout
    split at hout
    · simp [bind_eq_ok] at hout
    · simp at hout
      subst out
      exact he
  · intro next hn
    simp only [opt.rewrite.prepend_entry_loop1.body] at hn
    split at hn
    · rename_i hlt
      rw [bind_eq_ok] at hn
      obtain ⟨⟨blk, put⟩, hr, hn⟩ := hn
      obtain ⟨hread, hblk, rfl⟩ := vidx_mut_ok _ _ _ _ hr
      change Std.bind (opt.rewrite.prepend_entry_loop1_loop0 map blk 0#usize) _ = _ at hn
      rw [bind_eq_ok] at hn
      obtain ⟨⟨id, p, instrs, term⟩, hp, hn⟩ := hn
      change Std.bind (opt.ir.term_remap_blocks term map.deref) _ = _ at hn
      rw [bind_eq_ok] at hn
      obtain ⟨t, _, hn⟩ := hn
      rw [bind_eq_ok] at hn
      obtain ⟨k', hnext, hn⟩ := hn
      simp at hn
      subst next
      have hval := add1_ok _ _ hnext
      have hbound : k.val < blocks.val.length := by simpa using hlt
      refine ⟨?_, ?_⟩
      · change parameters (cur.set k ⟨id, p, instrs, t⟩) = parameters blocks
        unfold parameters at he ⊢
        have hmap : k.val < (cur.val.map (·.params)).length := by simpa using hread
        simp only [alloc.vec.Vec.set_val_eq, List.map_set]
        rw [remap_instrs_keeps_params map blk hp, hblk,
          ← List.getElem_map ssa.SsaBlock.params (h := hmap),
          List.set_getElem_self hmap]
        exact he
      · change blocks.val.length - k'.val < blocks.val.length - k.val
        omega
    · simp at hn

/-- The production splice places the trampoline at slot zero and preserves
the old entry parameters at the logical block reached by its jump. -/
theorem prepend_entry_layout {f out : ssa.SsaFunction}
    {params args : alloc.vec.Vec ssa.ValId} {instrs : alloc.vec.Vec ssa.SsaInstr}
    {header : Std.U32} (hf : f.blocks.val.length ≤ Std.U32.max)
    (h : opt.rewrite.prepend_entry f params instrs args = ok (header, out)) :
    header.val = f.blocks.val.length ∧
    out.blocks.val[0]? = some ⟨0#u32, params, instrs, .Jump header args⟩ ∧
    (out.blocks.val[header.val]?).map (·.params) = (f.blocks.val[0]?).map (·.params) := by
  unfold opt.rewrite.prepend_entry at h
  simp only [lift, bind_ok] at h
  rw [bind_eq_ok] at h
  obtain ⟨table, _, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨blocks, hblocks, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨⟨old, put⟩, hread, h⟩ := h
  obtain ⟨hzero, hold, rfl⟩ := vidx_mut_ok _ _ _ _ hread
  let moved := UScalar.cast .U32 f.blocks.len
  let trampoline : ssa.SsaBlock := ⟨0#u32, params, instrs, .Jump moved args⟩
  change Std.bind (alloc.vec.Vec.push (blocks.set 0#usize trampoline) {old with id := moved})
    _ = ok (header, out) at h
  rw [bind_eq_ok] at h
  obtain ⟨after, hpush, h⟩ := h
  have ⟨hmoved, hout⟩ := Prod.mk.inj (Result.ok_injective h)
  subst header
  subst out
  have hcast := UScalar.cast_inBounds_spec .U32 f.blocks.len (by simpa using hf)
  have hm : moved.val = f.blocks.val.length := by simpa [moved, lift] using hcast
  have hmap := remap_blocks_keeps_params _ _ _ hblocks
  have hlen : blocks.val.length = f.blocks.val.length := by
    simpa [parameters] using congrArg List.length hmap
  have hv := push_ok _ _ _ hpush
  simp only [alloc.vec.Vec.set_val_eq] at hv
  refine ⟨hm, ?_, ?_⟩
  · change after.val[0]? = some trampoline
    rw [hv, List.getElem?_append_left (by simpa using hzero)]
    exact List.getElem?_set_self (by simpa using hzero)
  · change (after.val[moved.val]?).map (·.params) = (f.blocks.val[0]?).map (·.params)
    have hright : (blocks.val.set (0#usize).val trampoline).length ≤ moved.val := by simp [hm, hlen]
    rw [hv, List.getElem?_append_right hright]
    have hoff : moved.val - (blocks.val.set (0#usize).val trampoline).length = 0 := by simp [hm, hlen]
    rw [hoff]
    have hp := congrArg (fun ps : List (alloc.vec.Vec ssa.ValId) => ps[0]?) hmap
    simp only [parameters, List.getElem?_map] at hp
    have ho : blocks.val[0]? = some old :=
      (List.getElem?_eq_getElem (by simpa using hzero)).trans (congrArg some hold.symm)
    simpa [ho] using hp

private theorem TailRewrite.keeps_params {b out : ssa.SsaBlock} {me : ssa.FuncId}
    {header : ssa.BlockId} {charges : Bool} {fits : alloc.vec.Vec ssa.ValId → Bool} {n : Std.U32}
    (h : TailRewrite b me header charges fits n out) : out.params = b.params := by
  unfold TailRewrite at h
  cases ht : b.term <;> simp only [ht] at h <;>
    try exact congrArg ssa.SsaBlock.params h.2
  split at h
  · exact h.2.2.1
  · exact congrArg ssa.SsaBlock.params h.2

/-- In the function returned by the actual TCO call, a rewritten jump
enters the same parameter vector as the source self call. -/
theorem TcoOutput.header_params {p q : ssa.SsaProgram} {fi : Std.Usize}
    (run : TcoOutput p q fi) (hf : run.original.blocks.val.length ≤ Std.U32.max) :
    (run.rewritten.blocks.val[run.header.val]?).map (·.params) =
      (run.original.blocks.val[0]?).map (·.params) := by
  have hl := prepend_entry_layout (by simpa only [run.allocatedBlocks] using hf) run.relocation
  obtain ⟨entry, he, _⟩ := run.guard
  have heq := hl.2.2
  rw [run.allocatedBlocks, he, Option.map_some] at heq
  cases hb : run.relocated.blocks.val[run.header.val]? with
  | none => simp [hb] at heq
  | some old =>
    have hp : old.params = entry.params := by simpa [hb] using heq
    obtain ⟨_, out, hout, hrewrite⟩ := run.blockRewrite _ _ hb
    simp [hout, he, hp, TailRewrite.keeps_params hrewrite]

/-- The rewrite loop leaves the freshly spliced entry trampoline in place. -/
theorem TcoOutput.entry_trampoline {p q : ssa.SsaProgram} {fi : Std.Usize}
    (run : TcoOutput p q fi) (bound : run.original.blocks.val.length ≤ Std.U32.max) :
    run.rewritten.blocks.val[0]? =
      some ⟨0#u32, run.params, alloc.vec.Vec.new ssa.SsaInstr, .Jump run.header run.params⟩ := by
  have splice := prepend_entry_layout (by simpa only [run.allocatedBlocks] using bound)
    run.relocation
  obtain ⟨_, next, placed, untouched⟩ := run.blockRewrite 0 _ splice.2.1
  have same := untouched.2
  change next = ⟨0#u32, run.params, alloc.vec.Vec.new ssa.SsaInstr, .Jump run.header run.params⟩
    at same
  simpa only [same] using placed

/-- For the checked Rust output, the intraprocedural scheduler bound uses
the output's own edges and reduction sites. The observable trace projection
does not participate in the bound. -/
theorem TcoOutput.bounded_preemption {p q : ssa.SsaProgram} {fi : Std.Usize}
    (run : TcoOutput p q fi)
    (verified : ssa.verify.verify_code run.rewritten = ok 0#u8)
    (machine : Spec.Mach.RedsMachine)
    (edges : ∀ u v, machine.edge u v → BeamcProofs.Ssa.ppEdge run.rewritten u v)
    (checks : ∀ u, BeamcProofs.Ssa.ppReds run.rewritten u → machine.isRedsNode u)
    (contract : Spec.Mach.RedsContract machine) :
    ∃ bound, ∀ n before after, Spec.Mach.QuietRun machine n before after →
      n ≤ machine.reds before * (bound + 1) + bound :=
  BeamcProofs.Ssa.verify_bounded_preemption run.rewritten verified machine edges checks contract

end BeamcProofs.Opt.Extracted

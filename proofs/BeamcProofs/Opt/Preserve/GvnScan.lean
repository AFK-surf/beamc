import BeamcProofs.Opt.FullPassSound.Gvn.RetainedAliases
import BeamcProofs.Opt.Preserve.SubstFacts
/-
  The GVN scan, statically.

  The production scan (`opt.gvn.gvn_loop2`) visits the blocks of `cfg::rpo` in order, rewrites
  each instruction's operands with the alias table of that moment, and either records the
  instruction as a table entry or, when an earlier entry with the same key is `available`,
  marks it and sets its destination's alias row to the entry's value. `ScanInv` tracks, along
  the scan:

  * every non-identity alias row `v ↦ w` comes with its evidence: `v` is defined at a visited
    position `(r, c)` of a row listed by `rpo`, `w` is the value of a recorded entry, the two
    have the same type, and the entry's site was `available` at `(r, c)`;
  * the rows of entry values stay identities (an entry value is never marked later);
  * every marked position lies in a row listed by `rpo`;
  * every scanned instruction is the original one rewritten by a table whose rows are
    identities or rows of the current table (`AliasSub`).

  At the end the table is idempotent, so `resolve_subst` returns it unchanged, and the final
  function of GVN is the compaction (by the marks) of the input substituted by the table.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize add1_ok vidx_ok deref_val)
open BeamcProofs.Opt.FullPassSound.Gvn (GvnExecution EntryOrigin DefinesAt Marked scanShape
  verifierBlockDefinitions verifierDestinations replacementId scan_defines_at DefinesAt.unique
  production_scan_alias_update production_gvn_scan_updates_current production_new_mark
  scanShape_update scanShape_available production_key_result_slots production_initial_alias_lookup
  production_block_rpo_nodup)

/-! ### Alias tables -/

/-- Every row of `a` is an identity or a row of `b`. -/
def AliasSub (a b : List ssa.ValId) : Prop :=
  ∀ v w : ssa.ValId, a[v.val]? = some w → w = v ∨ b[v.val]? = some w

theorem AliasSub.refl (a : List ssa.ValId) : AliasSub a a := fun _ _ h => .inr h

theorem AliasSub.trans {a b c : List ssa.ValId} (h1 : AliasSub a b) (h2 : AliasSub b c) :
    AliasSub a c := fun v w h => (h1 v w h).elim .inl (fun h' => h2 v w h')

/-- The instruction at row `r`, column `c`. -/
def instrAt (blocks : List ssa.SsaBlock) (r c : Nat) : Option ssa.SsaInstr :=
  (blocks[r]?).bind (fun blk => blk.instrs.val[c]?)

/-- Why `v` may be replaced by `w`: a recorded entry with value `w`, of `v`'s type, whose site
was available at `v`'s definition `(r, c)`. -/
def AliasEvidence (f : ssa.SsaFunction) (segments : opt.cfg.SegCfg) (v w : ssa.ValId) (r c : Nat) : Prop :=
  ∃ e : opt.gvn.Entry, e.val = w ∧ EntryOrigin f e ∧ f.val_types.val[v.val]? = f.val_types.val[w.val]? ∧
    ∃ rU cU : Std.Usize, rU.val = r ∧ cU.val = c ∧
      segments.available f (.Instr e.block e.idx) (UScalar.cast .U32 rU) (UScalar.cast .U32 cU) =
        ok true

/-- The scan invariant; `pending r c` holds of the positions not yet visited. -/
structure ScanInv (f : ssa.SsaFunction) (segments : opt.cfg.SegCfg) (order : List Std.U32)
    (pending : Nat → Nat → Prop) (blocks : alloc.vec.Vec ssa.SsaBlock)
    (entries : alloc.vec.Vec opt.gvn.Entry) (aliases : alloc.vec.Vec ssa.ValId)
    (marks : alloc.vec.Vec (alloc.vec.Vec Bool)) : Prop where
  shape : scanShape blocks = scanShape f.blocks
  entrySites : ∀ e ∈ entries.val, EntryOrigin f e ∧ ¬ pending e.block.val e.idx.val
  entryRows : ∀ e ∈ entries.val, aliases.val[e.val.val]? = none ∨ aliases.val[e.val.val]? = some e.val
  rows : ∀ v w : ssa.ValId, aliases.val[v.val]? = some w → w ≠ v →
    ∃ r c, ¬ pending r c ∧ (∃ x ∈ order, x.val = r) ∧ DefinesAt f r c v ∧
      AliasEvidence f segments v w r c ∧ ∃ r' c', ¬ pending r' c' ∧ DefinesAt f r' c' w
  targetRows : ∀ v w : ssa.ValId, aliases.val[v.val]? = some w → w ≠ v →
    aliases.val[w.val]? = none ∨ aliases.val[w.val]? = some w
  markRows : ∀ r c, Marked marks r c → (∃ x ∈ order, x.val = r) ∧ ¬ pending r c
  code : ∀ r c ins, instrAt blocks.val r c = some ins →
    ∃ ins0, instrAt f.blocks.val r c = some ins0 ∧ (pending r c → ins = ins0) ∧
      (ins = ins0 ∨ ∃ s : Slice ssa.ValId, opt.ir.instr_subst_uses ins0 s = ok ins ∧
        AliasSub s.val aliases.val)

theorem ScanInv.weaken {f : ssa.SsaFunction} {segments : opt.cfg.SegCfg} {order : List Std.U32}
    {pending smaller : Nat → Nat → Prop} {blocks : alloc.vec.Vec ssa.SsaBlock}
    {entries : alloc.vec.Vec opt.gvn.Entry} {aliases : alloc.vec.Vec ssa.ValId}
    {marks : alloc.vec.Vec (alloc.vec.Vec Bool)}
    (h : ScanInv f segments order pending blocks entries aliases marks)
    (sub : ∀ r i, smaller r i → pending r i) :
    ScanInv f segments order smaller blocks entries aliases marks where
  shape := h.shape
  entrySites e he := ⟨(h.entrySites e he).1, fun p => (h.entrySites e he).2 (sub _ _ p)⟩
  entryRows := h.entryRows
  rows v w hv hne := by
    obtain ⟨r, c, np, ho, hd, hev, r', c', np', hd'⟩ := h.rows v w hv hne
    exact ⟨r, c, fun p => np (sub _ _ p), ho, hd, hev, r', c', fun p => np' (sub _ _ p), hd'⟩
  targetRows := h.targetRows
  markRows r c hm := ⟨(h.markRows r c hm).1, fun p => (h.markRows r c hm).2 (sub _ _ p)⟩
  code r c ins hi := by
    obtain ⟨ins0, h0, hp, hs⟩ := h.code r c ins hi
    exact ⟨ins0, h0, fun p => hp (sub _ _ p), hs⟩

/-! ### Reading vectors -/

theorem vec_lookup {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨inside, at_⟩ := vidx_ok _ _ _ h
  exact (List.getElem?_eq_getElem inside).trans (congrArg some at_.symm)

theorem cast_u32_val {x : Std.Usize} (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt h

/-- The site of a recorded entry defines its value. -/
theorem entry_defines {f : ssa.SsaFunction} {e : opt.gvn.Entry} (h : EntryOrigin f e)
    (hn : f.blocks.val.length < 2 ^ 32)
    (hi : ∀ blk ∈ f.blocks.val, blk.instrs.val.length < 2 ^ 32) :
    DefinesAt f e.block.val e.idx.val e.val := by
  obtain ⟨blocks, block, ins, row, index, shape, hb, hix, atB, atI, keyed⟩ := h
  have hlen : blocks.val.length = f.blocks.val.length := by
    have := congrArg List.length shape; simpa [scanShape] using this
  have hrow : row.val < blocks.val.length := (List.getElem?_eq_some_iff.mp atB).1
  have hrowv : e.block.val = row.val := by rw [hb]; exact cast_u32_val (by omega)
  obtain ⟨original, old, atOld, atInstr, _, _, _⟩ :=
    FullPassSound.Gvn.scanShape_instruction shape atB atI
  have hinsLen : index.val < block.instrs.val.length := (List.getElem?_eq_some_iff.mp atI).1
  have hsame := FullPassSound.Gvn.scanShape_instruction_count shape atB atOld
  have hold := hi original (List.mem_of_getElem? atOld)
  have hidxv : e.idx.val = index.val := by rw [hix]; exact cast_u32_val (by omega)
  rw [hrowv, hidxv]
  exact (scan_defines_at shape atB atI keyed e.val).mpr rfl

theorem instrAt_patch {blocks : alloc.vec.Vec ssa.SsaBlock} {row cursor : Std.Usize}
    {block : ssa.SsaBlock} {x : ssa.SsaInstr} (hb : blocks.val[row.val]? = some block)
    (hc : cursor.val < block.instrs.val.length) (r c : Nat) :
    instrAt (blocks.set row { block with instrs := block.instrs.set cursor x }).val r c =
      if r = row.val ∧ c = cursor.val then some x else instrAt blocks.val r c := by
  have hrow : row.val < blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
  unfold instrAt
  rw [alloc.vec.Vec.set_val_eq]
  by_cases hr : r = row.val
  · subst hr
    rw [List.getElem?_set_self hrow, hb]
    simp only [Option.bind_some, alloc.vec.Vec.set_val_eq, true_and]
    by_cases hcc : c = cursor.val
    · subst hcc; rw [List.getElem?_set_self hc]; simp
    · rw [List.getElem?_set_ne (Ne.symm hcc)]; simp [hcc]
  · rw [List.getElem?_set_ne (Ne.symm hr)]; simp [hr]

/-- Resolving a table leaves every `ValId` row whose target is a fixed point unchanged. -/
theorem resolve_subst_low {table resolved : Slice ssa.ValId}
    (hidem : ∀ (i : Nat), i < 2 ^ 32 → ∀ (x : ssa.ValId), table.val[i]? = some x →
      ∀ y, table.val[x.val]? = some y → y = x)
    (run : opt.rewrite.resolve_subst table = ok resolved) :
    ∀ i, i < 2 ^ 32 → resolved.val[i]? = table.val[i]? := by
  unfold opt.rewrite.resolve_subst opt.rewrite.resolve_subst_loop0 at run
  refine Extracted.loop_partial _
    (fun state : Slice ssa.ValId × Std.Usize => ∀ i, i < 2 ^ 32 → state.1.val[i]? = table.val[i]?)
    (fun result => ∀ i, i < 2 ^ 32 → result.val[i]? = table.val[i]?) ?_ _ (fun _ _ => rfl) resolved run
  rintro ⟨current, i⟩ hcur
  constructor
  · intro result stopped
    simp only [opt.rewrite.resolve_subst_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped; exact hcur
  · intro next advance
    simp only [opt.rewrite.resolve_subst_loop0.body] at advance
    split at advance
    · obtain ⟨start, read, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨finish, follow, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨updated, update, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      obtain ⟨inside, selected⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
      have hstartAt : current.val[i.val]? = some start := by
        rw [List.getElem?_eq_getElem inside, selected]
      obtain ⟨newTable, stored, set⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
        (Slice.update_spec current i finish inside)
      have sameTable : updated = current.set i finish :=
        (Result.ok_injective (update.symm.trans stored)).trans set
      rw [sameTable]
      intro j hj
      dsimp only
      rw [Slice.set_val_eq]
      by_cases hji : i.val = j
      · subst hji
        rw [List.getElem?_set_self inside, ← hcur _ hj, hstartAt]
        congr 1
        refine FullPassSound.Gvn.resolve_path_fixed (fun t ht => ?_) follow
        have hlow : start.val < 2 ^ 32 := by have := start.hBounds; simpa using this
        rw [hcur _ hlow] at ht
        exact hidem i.val hj start ((hcur _ hj).symm.trans hstartAt) t ht
      · rw [List.getElem?_set_ne hji]
        exact hcur j hj
    · cases Result.ok_injective advance

section Scan

variable {f : ssa.SsaFunction} {segments : opt.cfg.SegCfg} {order : List Std.U32}

/-- One scan step keeps the invariant. -/
theorem scan_inv_step
    (hn : f.blocks.val.length < 2 ^ 32)
    (hi : ∀ blk ∈ f.blocks.val, blk.instrs.val.length < 2 ^ 32)
    (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    {pending nextPending : Nat → Nat → Prop}
    {capacity row count cursor later : Std.Usize}
    {blocks next : alloc.vec.Vec ssa.SsaBlock} {table nextTable : alloc.vec.Vec Std.U32}
    {entries nextEntries : alloc.vec.Vec opt.gvn.Entry}
    {aliases nextAliases : alloc.vec.Vec ssa.ValId} {removed nextRemoved : Std.U32}
    {marks nextMarks : alloc.vec.Vec (alloc.vec.Vec Bool)}
    (inOrder : ∃ x ∈ order, x.val = row.val)
    (pendingNow : pending row.val cursor.val)
    (visitedNow : ¬ nextPending row.val cursor.val)
    (remaining : ∀ r i, nextPending r i → pending r i)
    (inv : ScanInv f segments order pending blocks entries aliases marks)
    (step : opt.gvn.gvn_loop2_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.val_types segments capacity row count blocks
      table entries aliases removed marks cursor =
        ok (cont (next, nextTable, nextEntries, nextAliases, nextRemoved, nextMarks, later))) :
    ScanInv f segments order nextPending next nextEntries nextAliases nextMarks := by
  obtain ⟨block, source, rewritten, blockAt, instrAt', rewrite, changed, _⟩ :=
    production_gvn_scan_updates_current (f := { f with blocks }) step
  have nextShape : scanShape next = scanShape f.blocks := by
    rw [changed]; exact (scanShape_update blockAt instrAt' rewrite).trans inv.shape
  have hcur : cursor.val < block.instrs.val.length := (List.getElem?_eq_some_iff.mp instrAt').1
  have patch := instrAt_patch (x := rewritten) blockAt hcur
  have curAt : instrAt blocks.val row.val cursor.val = some source := by
    simp [instrAt, blockAt, instrAt']
  obtain ⟨src0, src0At, srcPend, _⟩ := inv.code _ _ _ curAt
  have srcEq : source = src0 := srcPend pendingNow
  subst srcEq
  -- a value defined at the current position has no alias row yet
  have fresh : ∀ v w, DefinesAt f row.val cursor.val v → aliases.val[v.val]? = some w → w = v := by
    intro v w hd hw
    by_contra hne
    obtain ⟨r, c, np, _, hd', _⟩ := inv.rows v w hw hne
    obtain ⟨rfl, rfl⟩ := hd.unique unique hd'
    exact np pendingNow
  have entryNotHere : ∀ e ∈ entries.val, ∀ v, DefinesAt f row.val cursor.val v → v ≠ e.val := by
    intro e he v hd hve
    obtain ⟨origin, np⟩ := inv.entrySites e he
    have hd' := entry_defines origin hn hi
    rw [← hve] at hd'
    obtain ⟨h1, h2⟩ := hd.unique unique hd'
    rw [h1, h2] at pendingNow
    exact np pendingNow
  have codeFor (sub : AliasSub aliases.val nextAliases.val) :
      ∀ r c ins, instrAt next.val r c = some ins →
        ∃ ins0, instrAt f.blocks.val r c = some ins0 ∧ (nextPending r c → ins = ins0) ∧
          (ins = ins0 ∨ ∃ s : Slice ssa.ValId, opt.ir.instr_subst_uses ins0 s = ok ins ∧
            AliasSub s.val nextAliases.val) := by
    intro r c ins h
    rw [changed, patch] at h
    split at h
    · rename_i here
      obtain ⟨rfl, rfl⟩ := here
      cases Option.some.inj h
      exact ⟨source, src0At, fun p => absurd p visitedNow,
        .inr ⟨aliases.deref, rewrite, by simpa only [deref_val] using sub⟩⟩
    · obtain ⟨ins0, h0, hp, hs⟩ := inv.code r c ins h
      refine ⟨ins0, h0, fun p => hp (remaining _ _ p), ?_⟩
      rcases hs with e | ⟨s, hs, hsub⟩
      · exact .inl e
      · exact .inr ⟨s, hs, hsub.trans sub⟩
  rcases production_scan_alias_update (f := { f with blocks }) step with
    ⟨sameAliases, sameRemoved, afterEntries⟩ | duplicate
  · -- no deletion: at most a new entry
    subst sameAliases
    have markOld : ∀ r c, Marked nextMarks r c → Marked marks r c := by
      intro r c hm
      by_contra old
      exact (production_new_mark (f := { f with blocks }) step hm old).2.2 sameRemoved
    have newEntry : ∀ e ∈ nextEntries.val, e ∉ entries.val →
        EntryOrigin f e ∧ e.block.val = row.val ∧ e.idx.val = cursor.val ∧
          DefinesAt f row.val cursor.val e.val := by
      intro e he hold
      rcases afterEntries e he with old | ⟨hb, hix, blk, ins, atB, atI, keyed⟩
      · exact absurd old hold
      · have origin : EntryOrigin f e :=
          ⟨next, blk, ins, row, cursor, nextShape, hb, hix, vec_lookup atB, vec_lookup atI, keyed⟩
        have hd := entry_defines origin hn hi
        have hlenB : blocks.val.length = f.blocks.val.length := by
          have := congrArg List.length inv.shape; simpa [scanShape] using this
        have hrow : row.val < f.blocks.val.length := by
          have : row.val < blocks.val.length := (List.getElem?_eq_some_iff.mp blockAt).1
          omega
        have hbr : e.block.val = row.val := by rw [hb]; exact cast_u32_val (by omega)
        obtain ⟨orig, _, atOrig, _, _, _, _⟩ :=
          FullPassSound.Gvn.scanShape_instruction inv.shape blockAt instrAt'
        have hsame := FullPassSound.Gvn.scanShape_instruction_count inv.shape blockAt atOrig
        have hlt := hi orig (List.mem_of_getElem? atOrig)
        have hix' : e.idx.val = cursor.val := by rw [hix]; exact cast_u32_val (by omega)
        rw [hbr, hix'] at hd
        exact ⟨origin, hbr, hix', hd⟩
    refine ⟨nextShape, ?_, ?_, ?_, inv.targetRows, ?_, codeFor (AliasSub.refl _)⟩
    · intro e he
      by_cases old : e ∈ entries.val
      · obtain ⟨o, np⟩ := inv.entrySites e old
        exact ⟨o, fun p => np (remaining _ _ p)⟩
      · obtain ⟨o, hb, hix, _⟩ := newEntry e he old
        rw [hb, hix]
        exact ⟨o, visitedNow⟩
    · intro e he
      by_cases old : e ∈ entries.val
      · exact inv.entryRows e old
      · obtain ⟨_, _, _, hd⟩ := newEntry e he old
        cases hr : nextAliases.val[e.val.val]? with
        | none => exact .inl rfl
        | some w => exact .inr (by rw [fresh e.val w hd hr])
    · intro v w hv hne
      obtain ⟨r, c, np, ho, hd, hev, r', c', np', hd'⟩ := inv.rows v w hv hne
      exact ⟨r, c, fun p => np (remaining _ _ p), ho, hd, hev, r', c',
        fun p => np' (remaining _ _ p), hd'⟩
    · intro r c hm
      obtain ⟨ho, np⟩ := inv.markRows r c (markOld r c hm)
      exact ⟨ho, fun p => np (remaining _ _ p)⟩
  · obtain ⟨block2, ins2, key, dst, atB2, atI2, numbered, entry, here, keyEq, avail, setA,
      readDst, _, sameEntries, mk, hmk, hflag⟩ := duplicate
    subst sameEntries
    have hdDst : DefinesAt f row.val cursor.val dst :=
      (scan_defines_at nextShape (vec_lookup atB2) (vec_lookup atI2) numbered dst).mpr rfl
    have dstRow : ∀ w, aliases.val[dst.val]? = some w → w = dst := fun w hw => fresh dst w hdDst hw
    have rowsEq : ∀ v : ssa.ValId, v ≠ dst → nextAliases.val[v.val]? = aliases.val[v.val]? := by
      intro v hv
      rw [setA, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne]
      intro e
      apply hv
      apply UScalar.eq_of_val_eq
      rw [← e, cast_usize]
    have sub : AliasSub aliases.val nextAliases.val := by
      intro v w hv
      by_cases hvd : v = dst
      · subst hvd; exact .inl (dstRow w hv)
      · exact .inr (by rw [rowsEq v hvd]; exact hv)
    obtain ⟨origin, entryVisited⟩ := inv.entrySites entry here
    have notDst : ∀ w r' c', ¬ pending r' c' → DefinesAt f r' c' w → w ≠ dst := by
      intro w r' c' np hd e
      subst e
      obtain ⟨h1, h2⟩ := hdDst.unique unique hd
      rw [h1, h2] at pendingNow
      exact np pendingNow
    have entryNe : entry.val ≠ dst := fun h => entryNotHere entry here dst hdDst h.symm
    refine ⟨nextShape, fun e he => ?_, fun e he => ?_, fun v w hv hne => ?_, fun v w hv hne => ?_,
      fun r c hm => ?_, codeFor sub⟩
    · obtain ⟨o, np⟩ := inv.entrySites e he
      exact ⟨o, fun p => np (remaining _ _ p)⟩
    · have hne : e.val ≠ dst := fun h => entryNotHere e he dst hdDst h.symm
      rw [rowsEq e.val hne]
      exact inv.entryRows e he
    · by_cases hvd : v = dst
      · subst hvd
        rw [readDst] at hv
        cases Option.some.inj hv
        refine ⟨row.val, cursor.val, visitedNow, inOrder, hdDst,
          ⟨entry, rfl, origin, ?_, row, cursor, rfl, rfl, scanShape_available nextShape ?_⟩,
          entry.block.val, entry.idx.val, fun p => entryVisited (remaining _ _ p),
          entry_defines origin hn hi⟩
        · -- equal keys give equal types
          obtain ⟨blocksE, blockE, insE, rowE, idxE, shapeE, _, _, atBE, atIE, keyedE⟩ := origin
          have := production_key_result_slots numbered (keyEq ▸ keyedE)
          simpa only [deref_val] using this
        · simpa only [keyEq] using avail
      · rw [rowsEq v hvd] at hv
        obtain ⟨r, c, np, ho, hd, hev, r', c', np', hd'⟩ := inv.rows v w hv hne
        exact ⟨r, c, fun p => np (remaining _ _ p), ho, hd, hev, r', c',
          fun p => np' (remaining _ _ p), hd'⟩
    · by_cases hvd : v = dst
      · subst hvd
        rw [readDst] at hv
        cases Option.some.inj hv
        rw [rowsEq entry.val entryNe]
        exact inv.entryRows entry here
      · rw [rowsEq v hvd] at hv
        obtain ⟨_, _, _, _, _, _, r', c', np', hd'⟩ := inv.rows v w hv hne
        rw [rowsEq w (notDst w r' c' np' hd')]
        exact inv.targetRows v w hv hne
    · by_cases old : Marked marks r c
      · obtain ⟨ho, np⟩ := inv.markRows r c old
        exact ⟨ho, fun p => np (remaining _ _ p)⟩
      · obtain ⟨rfl, rfl, _⟩ := production_new_mark (f := { f with blocks }) step hm old
        exact ⟨inOrder, visitedNow⟩

private def pendingBlock (row cursor : Nat) (others : Nat → Prop) (r i : Nat) : Prop :=
  (r = row ∧ cursor ≤ i) ∨ others r

theorem scan_block_inv
    (hn : f.blocks.val.length < 2 ^ 32)
    (hi : ∀ blk ∈ f.blocks.val, blk.instrs.val.length < 2 ^ 32)
    (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    {input output : alloc.vec.Vec ssa.SsaBlock} {capacity row count start : Std.Usize}
    {table finalTable : alloc.vec.Vec Std.U32} {entries finalEntries : alloc.vec.Vec opt.gvn.Entry}
    {aliases finalAliases : alloc.vec.Vec ssa.ValId} {removed finalRemoved : Std.U32}
    {marks finalMarks : alloc.vec.Vec (alloc.vec.Vec Bool)} {others : Nat → Prop}
    (inOrder : ∃ x ∈ order, x.val = row.val)
    (otherRows : ¬ others row.val)
    (initial : ScanInv f segments order (pendingBlock row.val start.val others) input entries aliases marks)
    (run : opt.gvn.gvn_loop2_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types input f.val_types segments capacity table entries aliases removed
      marks row count start = ok (output, finalTable, finalEntries, finalAliases, finalRemoved, finalMarks)) :
    ScanInv f segments order (fun r _ => others r) output finalEntries finalAliases finalMarks := by
  unfold opt.gvn.gvn_loop2_loop0 at run
  refine Extracted.loop_partial _
    (fun (blocks, _, entries, aliases, _, marks, cursor) =>
      ScanInv f segments order (pendingBlock row.val cursor.val others) blocks entries aliases marks)
    (fun (blocks, _, entries, aliases, _, marks) =>
      ScanInv f segments order (fun r _ => others r) blocks entries aliases marks)
    ?_ _ initial _ run
  rintro ⟨blocks, table, entries, aliases, removed, marks, cursor⟩ valid
  constructor
  · intro result done
    simp only [opt.gvn.gvn_loop2_loop0.body] at done
    split at done
    · rw [bind_eq_ok] at done
      obtain ⟨⟨block, putBlock⟩, _, done⟩ := done
      change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
        block.instrs cursor) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨⟨instruction, putInstruction⟩, _, done⟩ := done
      change Std.bind (opt.ir.instr_subst_uses instruction aliases.deref) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨updated, _, done⟩ := done
      change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        (putBlock { block with instrs := putInstruction updated }) row) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨_, _, done⟩ := done
      rw [bind_eq_ok] at done
      obtain ⟨_, _, done⟩ := done
      rw [bind_eq_ok] at done
      obtain ⟨key, _, done⟩ := done
      cases key with
      | none => simp [bind_eq_ok] at done
      | some pair =>
        obtain ⟨key, _⟩ := pair
        change Std.bind (opt.gvn.hash key) _ = _ at done
        rw [bind_eq_ok] at done
        obtain ⟨_, _, done⟩ := done
        simp only [lift, bind_ok] at done
        rw [bind_eq_ok] at done
        obtain ⟨_, _, done⟩ := done
        rw [bind_eq_ok] at done
        obtain ⟨⟨_, _⟩, _, done⟩ := done
        change Std.bind _ _ = _ at done
        rw [bind_eq_ok] at done
        obtain ⟨⟨_, _, _, _, _⟩, _, done⟩ := done
        change Std.bind (cursor + 1#usize) _ = _ at done
        simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact valid.weaken (fun _ _ pending => .inr pending)
  · rintro ⟨next, nextTable, nextEntries, nextAliases, nextRemoved, nextMarks, later⟩ step
    obtain ⟨_, _, _, _, _, _, _, advances⟩ :=
      production_gvn_scan_updates_current (f := { f with blocks }) step
    have completed : ¬ pendingBlock row.val later.val others row.val cursor.val := by
      rintro (⟨_, earlier⟩ | pending)
      · omega
      · exact otherRows pending
    have subset : ∀ r i, pendingBlock row.val later.val others r i →
        pendingBlock row.val cursor.val others r i := by
      intro r i pending
      rcases pending with ⟨same, enough⟩ | other
      · exact .inl ⟨same, by omega⟩
      · exact .inr other
    exact scan_inv_step hn hi unique inOrder (.inl ⟨rfl, le_rfl⟩) completed subset valid step

private def pendingRows (order : List Std.U32) (r : Nat) : Prop :=
  ∃ row ∈ order, row.val = r

/-- The invariant at the end of the production scan. -/
theorem scan_inv
    (hn : f.blocks.val.length < 2 ^ 32)
    (hi : ∀ blk ∈ f.blocks.val, blk.instrs.val.length < 2 ^ 32)
    (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    {orderV : alloc.vec.Vec Std.U32} {capacity : Std.Usize} {table : alloc.vec.Vec Std.U32}
    {aliases finalAliases : alloc.vec.Vec ssa.ValId} {marks finalMarks : alloc.vec.Vec (alloc.vec.Vec Bool)}
    {output : alloc.vec.Vec ssa.SsaBlock} {removed : Std.U32}
    (rpo : opt.cfg.rpo f = ok orderV)
    (identity : opt.rewrite.identity_subst f.val_types.len = ok aliases)
    (noMarks : ∀ row column, ¬ Marked marks row column)
    (run : opt.gvn.gvn_loop2 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types orderV segments capacity table
      (alloc.vec.Vec.new opt.gvn.Entry) aliases 0#u32 marks 0#usize =
        ok (output, finalAliases, removed, finalMarks)) :
    ∃ entries, ScanInv f segments orderV.val (fun _ _ => False) output entries finalAliases finalMarks := by
  let future (index : Std.Usize) (r _ : Nat) := pendingRows (orderV.val.drop index.val) r
  have initial : ScanInv f segments orderV.val (future 0#usize) f.blocks
      (alloc.vec.Vec.new opt.gvn.Entry) aliases marks := by
    refine ⟨rfl, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new], ?_, ?_,
      fun r c hm => (noMarks r c hm).elim, ?_⟩
    · intro v w hv hne
      exact absurd (production_initial_alias_lookup identity hv) hne
    · intro v w hv hne
      exact absurd (production_initial_alias_lookup identity hv) hne
    · intro r c ins h
      exact ⟨ins, h, fun _ => rfl, .inl rfl⟩
  have orderUnique := production_block_rpo_nodup rpo
  unfold opt.gvn.gvn_loop2 at run
  refine Extracted.loop_partial _
    (fun (blocks, _, entries, aliases, _, marks, index) =>
      ScanInv f segments orderV.val (future index) blocks entries aliases marks)
    (fun (output, aliases, _, marks) =>
      ∃ entries, ScanInv f segments orderV.val (fun _ _ => False) output entries aliases marks)
    ?_ _ initial _ run
  rintro ⟨blocks, table, entries, aliases, removed, marks, index⟩ valid
  constructor
  · intro result done
    simp only [opt.gvn.gvn_loop2.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i finished
      cases Result.ok_injective done
      refine ⟨entries, valid.weaken ?_⟩
      intro r i h
      exact h.elim
  · intro next step
    simp only [opt.gvn.gvn_loop2.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨row, readRow, step⟩ := step
      simp only [lift, bind_ok] at step
      rw [bind_eq_ok] at step
      obtain ⟨block, _, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨⟨nextBlocks, nextTable, nextEntries, nextAliases, nextRemoved, nextMarks⟩, scanned, step⟩ := step
      change Std.bind (index + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨cursor, advances, step⟩ := step
      cases Result.ok_injective step
      obtain ⟨inside, selected⟩ := vidx_ok _ _ _ readRow
      have rest : orderV.val.drop index.val = row :: orderV.val.drop cursor.val := by
        rw [add1_ok _ _ advances, List.drop_eq_getElem_cons inside, ← selected]
      have noRevisit : ¬ pendingRows (orderV.val.drop cursor.val) (UScalar.cast .Usize row).val := by
        rintro ⟨other, later, same⟩
        rw [cast_usize] at same
        cases UScalar.eq_of_val_eq same
        have suffixUnique := orderUnique.sublist (List.drop_sublist index.val orderV.val)
        rw [rest] at suffixUnique
        exact (List.nodup_cons.mp suffixUnique).1 later
      have inOrder : ∃ x ∈ orderV.val, x.val = (UScalar.cast .Usize row).val :=
        ⟨row, List.mem_of_getElem? (by rw [List.getElem?_eq_getElem inside, selected]),
          (cast_usize row).symm⟩
      apply scan_block_inv hn hi unique inOrder noRevisit _ scanned
      apply valid.weaken
      intro r i atRow
      change pendingRows (orderV.val.drop index.val) r
      rw [rest]
      rcases atRow with ⟨rfl, _⟩ | ⟨other, member, value⟩
      · exact ⟨row, List.mem_cons_self, (cast_usize row).symm⟩
      · exact ⟨other, List.mem_cons_of_mem _ member, value⟩
    · simp at step

end Scan

end BeamcProofs.Opt.Preserve

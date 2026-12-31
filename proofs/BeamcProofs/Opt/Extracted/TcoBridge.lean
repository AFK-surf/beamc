/-
  Front A-26: Zero-Callback Concrete Bridge for `opt.tco.tco` on `CoreToFullSsa.program`

  Part 2 (`TcoBridge.lean`):
  - `TcoDefBeforeUse`: static def-before-use reachability certificate for function `fi`
    (discharged automatically from `ssa.verify.verify_code f = ok 0#u8` in `TcoDriver`).
  - `TcoEnv`: bundled static environment for a transforming `TcoConcreteEdit`.
  - `TcoFrameRel` (`.trampoline` / `.body` / `.ext`), `TcoContRel`, `TcoRel`, `tcoRank`.
  - `CoreToFullSsa` block/instruction/terminator lookup & remap commutation lemmas.
  - `tco_initial_rel` & register-preservation lemmas.
-/
import BeamcProofs.Opt.Extracted.TcoConcrete
import BeamcProofs.Opt.FullPassSound.All12.MatchProgress

namespace BeamcProofs.Opt.Extracted.TcoConcrete

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Extracted (TailRewrite)
open InstDceFull (readArguments writeArguments)

/-! ### 1. Static def-before-use reachability certificate -/

/-- Jump edge of a CoreSSA terminator (matches `CoreToFullSsa.term`). -/
def TcoTermJump : ssa.SsaTerm → ssa.BlockId → List ssa.ValId → Prop
  | .Jump dst vs, d, args => dst = d ∧ vs.val = args
  | .Branch _ t ys e ns, d, args => (t = d ∧ ys.val = args) ∨ (e = d ∧ ns.val = args)
  | _, _, _ => False

/-- Side-exit failure block of a CoreSSA instruction (matches `CoreToFullSsa.instr`). -/
def TcoInstrFail : ssa.SsaInstr → ssa.BlockId → Prop
  | .UnboxI64 _ _ fb, d | .IntDiv _ _ _ fb, d | .IntRem _ _ _ fb, d => fb = d
  | .Add _ _ _ (some fb), d | .Sub _ _ _ (some fb), d | .Mul _ _ _ (some fb), d
  | .Prim _ _ _ (some fb), d => fb = d
  | _, _ => False

/-- Static def-before-use certificate for a function `f`: tracks a predicate
`defined b pos v` of values guaranteed to be initialized when control reaches `(b, pos)`. -/
structure TcoDefBeforeUse (f : ssa.SsaFunction) : Type where
  defined : Nat → Nat → ssa.ValId → Prop
  entry_def : ∀ eb, f.blocks.val[0]? = some eb →
    ∀ v, defined 0 0 v → v ∈ eb.params.val
  step_instr : ∀ b pos blk ins v,
    f.blocks.val[b]? = some blk → blk.instrs.val[pos]? = some ins →
    defined b (pos + 1) v →
    v ∈ tcoInstrDests ins ∨ defined b pos v
  step_jump : ∀ b blk dst dstBlk args v,
    f.blocks.val[b]? = some blk → TcoTermJump blk.term dst args →
    f.blocks.val[dst.val]? = some dstBlk →
    defined dst.val 0 v →
    v ∈ dstBlk.params.val ∨ defined b blk.instrs.val.length v
  step_fail : ∀ b pos blk ins fb fbBlk v,
    f.blocks.val[b]? = some blk → blk.instrs.val[pos]? = some ins →
    TcoInstrFail ins fb → f.blocks.val[fb.val]? = some fbBlk →
    defined fb.val 0 v →
    defined b pos v
  instr_uses_def : ∀ b pos blk ins u,
    f.blocks.val[b]? = some blk → blk.instrs.val[pos]? = some ins →
    u ∈ tcoInstrOperands ins → defined b pos u
  term_uses_def : ∀ b blk u,
    f.blocks.val[b]? = some blk →
    u ∈ tcoTermOperands blk.term → defined b blk.instrs.val.length u

/-! ### 2. Bundled environment `TcoEnv` -/

/-- Bundled static environment for a transforming `TcoConcreteEdit`. -/
structure TcoEnv {p q : ssa.SsaProgram} {fi : Usize}
    {external : Exports} {source target : Program}
    (edit : TcoConcreteEdit p q fi)
    (hpwf : TcoProgramWf p fi external)
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) q external = some target) where
  info : CoreToFullSsa.ProgramReplaceInfo p q fi edit.original edit.rewritten external source target
  defUse : TcoDefBeforeUse edit.original

namespace TcoEnv

variable {p q : ssa.SsaProgram} {fi : Usize}
  {external : Exports} {source target : Program}
  {edit : TcoConcreteEdit p q fi} {hpwf : TcoProgramWf p fi external}
  {hsrc : CoreToFullSsa.program (funIndex := none) p external = some source}
  {htgt : CoreToFullSsa.program (funIndex := none) q external = some target}

abbrev base (env : TcoEnv edit hpwf hsrc htgt) : Nat := env.info.baseBefore
abbrev modAtom (_env : TcoEnv edit hpwf hsrc htgt) : Nat := edit.original.mod_atom.val
abbrev entryS (_env : TcoEnv edit hpwf hsrc htgt) : List ssa.ValId := edit.origEntry.params.val
abbrev entryT (_env : TcoEnv edit hpwf hsrc htgt) : List ssa.ValId := edit.params.val
abbrev linkS (_env : TcoEnv edit hpwf hsrc htgt) : CoreToFullSsa.Link := CoreToFullSsa.programLink (funIndex := none) p
abbrev linkT (_env : TcoEnv edit hpwf hsrc htgt) : CoreToFullSsa.Link := CoreToFullSsa.programLink (funIndex := none) q

/-- Target block index corresponding to original block index `b` (`0 ↦ N`, `b ≥ 1 ↦ b`). -/
def targetBlock (_env : TcoEnv edit hpwf hsrc htgt) (b : Nat) : Nat :=
  if b = 0 then edit.original.blocks.val.length else b

/-- PC of `(b, pos)` in `source` for function `fi`. -/
def srcPc (env : TcoEnv edit hpwf hsrc htgt) (b pos : Nat) : Nat :=
  CoreToFullSsa.blockPc edit.original env.base b + pos

/-- PC of `(tb, pos)` in `target` for function `fi`. -/
def tgtPc (env : TcoEnv edit hpwf hsrc htgt) (tb pos : Nat) : Nat :=
  CoreToFullSsa.blockPc edit.rewritten env.base tb + pos

/-- Shifted PC for code outside function `fi`. -/
def shiftPc (env : TcoEnv edit hpwf hsrc htgt) (m pcS : Nat) : Nat :=
  if m = env.modAtom then
    if pcS < env.base then pcS
    else env.base + env.info.arrT.size + (pcS - (env.base + env.info.arrS.size))
  else pcS

/-- Side-condition that `(m, pcS)` lies outside function `fi`'s code range. -/
def extPcOk (env : TcoEnv edit hpwf hsrc htgt) (m pcS : Nat) : Prop :=
  m = env.modAtom → pcS < env.base ∨ env.base + env.info.arrS.size ≤ pcS

theorem origEntry_head (_env : TcoEnv edit hpwf hsrc htgt) :
    edit.original.blocks.val.head? = some edit.origEntry := by
  cases h : edit.original.blocks.val with
  | nil => have := edit.origEntryAt; rw [h] at this; cases this
  | cons b _ =>
    have := edit.origEntryAt; rw [h] at this
    simpa using this

theorem rewEntry_head (_env : TcoEnv edit hpwf hsrc htgt) :
    edit.rewritten.blocks.val.head? =
      some ⟨0#u32, edit.params, alloc.vec.Vec.new _, .Jump edit.header edit.params⟩ := by
  cases h : edit.rewritten.blocks.val with
  | nil => have := edit.trampoline_rewritten; rw [h] at this; cases this
  | cons b _ =>
    have := edit.trampoline_rewritten; rw [h] at this
    simpa using this

theorem slotT_of_lt (_env : TcoEnv edit hpwf hsrc htgt) {v : ssa.ValId}
    (hv : v.val < edit.original.val_types.val.length) :
    CoreToFullSsa.slot edit.params.val v = edit.params.val.length + v.val := by
  unfold CoreToFullSsa.slot
  have hnot : v ∉ edit.params.val := fun hmem => by
    have := edit.paramsFresh v hmem; omega
  have hidx : edit.params.val.idxOf? v = none := List.idxOf?_eq_none_iff.mpr hnot
  rw [hidx]

theorem slot_entry_param {ps : List ssa.ValId} (hnodup : ps.Nodup) {k : Nat} {v : ssa.ValId}
    (hk : ps[k]? = some v) : CoreToFullSsa.slot ps v = k := by
  unfold CoreToFullSsa.slot
  have hlt : k < ps.length := (List.getElem?_eq_some_iff.mp hk).1
  have hget : ps[k] = v := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hk)
  have hidx : ps.idxOf? v = some k := by
    rw [List.idxOf?_eq_some_iff]
    exact ⟨hlt, by simpa using hget, fun j hj => by
      intro heq
      have hne : j ≠ k := by omega
      have hsame : ps[j] = ps[k] := by simpa [hget] using heq
      exact hne ((List.Nodup.getElem_inj_iff hnodup).mp hsame)⟩
  rw [hidx]

/-! ### 3. `CoreToFullSsa.function` block indexing helpers -/

theorem mapM_length_eq {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; cases h; rfl
  | cons x rest ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, ys', h', hy⟩ := h; cases hy; simp [ih h']

private theorem flatten_getElem_of_mapM {α β : Type} {f : α → Option (List β)}
    {xs : List α} {ys : List (List β)} (hmap : xs.mapM f = some ys)
    {b : Nat} {x : α} (hb : xs[b]? = some x) :
    ∃ bs, f x = some bs ∧ ys[b]? = some bs ∧
      (ys.take b).flatten.length = ((xs.take b).map (fun a => (f a).map List.length |>.getD 0)).sum ∧
      ∀ k (hk : k < bs.length), ys.flatten[(ys.take b).flatten.length + k]? = some (bs[k]'hk) := by
  induction xs generalizing ys b with
  | nil => simp at hb
  | cons a rest ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hmap
    obtain ⟨bs0, hbs0, ys', hmap', hysEq⟩ := hmap
    cases hysEq
    cases b with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; cases hb
      refine ⟨bs0, hbs0, rfl, by simp, fun k hk => ?_⟩
      simp only [List.take_zero, List.flatten_nil, List.length_nil, Nat.zero_add,
        List.flatten_cons, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
    | succ b' =>
      simp only [List.getElem?_cons_succ] at hb
      obtain ⟨bs, hbs, hys', hlen, hflat⟩ := ih hmap' hb
      refine ⟨bs, hbs, by simpa using hys', ?_, fun k hk => ?_⟩
      · simp only [List.take_succ_cons, List.flatten_cons, List.length_append, List.map_cons,
          List.sum_cons, hbs0, Option.map_some, Option.getD_some, hlen]
      · simp only [List.take_succ_cons, List.flatten_cons, List.length_append, Nat.add_assoc]
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hflat k hk

theorem block_len_eq {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {loc : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link} {blk : ssa.SsaBlock} {bs : List Block}
    (h : CoreToFullSsa.block f base entry loc blk link = some bs) :
    bs.length = blk.instrs.val.length + 1 := by
  unfold CoreToFullSsa.block at h
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨body, hbody, last, _, hbsEq⟩ := h
  cases hbsEq
  simp [mapM_length_eq hbody]

private theorem sum_block_lens_eq_blockPc (f : ssa.SsaFunction) (base b : Nat)
    (entry : List ssa.ValId) (loc : ssa.FuncId → Option Nat) (link : CoreToFullSsa.Link)
    {ys : List (List Block)}
    (hmap : f.blocks.val.mapM (fun blk => CoreToFullSsa.block f base entry loc blk link) = some ys) :
    base + (ys.take b).flatten.length = CoreToFullSsa.blockPc f base b := by
  unfold CoreToFullSsa.blockPc
  have hgen : ∀ (xs : List ssa.SsaBlock) (zs : List (List Block)) (k acc : Nat),
      xs.mapM (fun blk => CoreToFullSsa.block f base entry loc blk link) = some zs →
      acc + (zs.take k).flatten.length =
        (xs.take k).foldl (fun pc blk => pc + blk.instrs.val.length + 1) acc := by
    intro xs
    induction xs with
    | nil =>
      intro zs k acc hm
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
      cases hm; simp
    | cons x rest ih =>
      intro zs k acc hm
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
      obtain ⟨bs0, hbs0, zs', hm', hzsEq⟩ := hm
      cases hzsEq
      cases k with
      | zero => simp
      | succ k' =>
        simp only [List.take_succ_cons, List.flatten_cons, List.length_append, List.foldl_cons]
        rw [← Nat.add_assoc, block_len_eq hbs0, ← Nat.add_assoc]
        exact ih zs' k' (acc + x.instrs.val.length + 1) hm'
  exact hgen f.blocks.val ys b base hmap

theorem function_block_instr_at {f : ssa.SsaFunction} {base : Nat} {loc : ssa.FuncId → Option Nat}
    {link : CoreToFullSsa.Link} {arr : Array Block} {eb blk : ssa.SsaBlock} {b k : Nat}
    {ins : ssa.SsaInstr}
    (hfn : CoreToFullSsa.function f base loc link = some arr)
    (heb : f.blocks.val.head? = some eb)
    (hblk : f.blocks.val[b]? = some blk)
    (hins : blk.instrs.val[k]? = some ins) :
    ∃ (blkCode : Block) (hoff : CoreToFullSsa.blockPc f base b - base + k < arr.size),
      CoreToFullSsa.instr f base eb.params.val ins link = some blkCode ∧
      arr[CoreToFullSsa.blockPc f base b - base + k]'hoff = blkCode ∧
      base ≤ CoreToFullSsa.blockPc f base b := by
  unfold CoreToFullSsa.function at hfn
  rw [heb] at hfn
  simp only [Option.bind_some, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfn
  obtain ⟨ys, hmap, hysArr⟩ := hfn
  cases hysArr
  obtain ⟨bs, hbs, _, _, hflat⟩ := flatten_getElem_of_mapM hmap hblk
  have hpc := sum_block_lens_eq_blockPc f base b eb.params.val loc link hmap
  have hsub : CoreToFullSsa.blockPc f base b - base = (ys.take b).flatten.length := by omega
  unfold CoreToFullSsa.block at hbs
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hbs
  obtain ⟨body, hbody, last, _, hbsEq⟩ := hbs
  cases hbsEq
  have hkLt : k < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
  have hbodyLen : body.length = blk.instrs.val.length := mapM_length_eq hbody
  have hmem : ∃ bc, CoreToFullSsa.instr f base eb.params.val ins link = some bc ∧ body[k]? = some bc := by
    have hgen : ∀ (xs : List ssa.SsaInstr) (bd : List Block) (j : Nat),
        xs.mapM (fun i => CoreToFullSsa.instr f base eb.params.val i link) = some bd →
        xs[j]? = some ins →
        ∃ bc, CoreToFullSsa.instr f base eb.params.val ins link = some bc ∧ bd[j]? = some bc := by
      intro xs
      induction xs with
      | nil => intro _ _ _ hi; simp at hi
      | cons i0 rest ih =>
        intro bd j hbd hi
        simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hbd
        obtain ⟨bc0, hbc0, bd', hbd', hbdEq⟩ := hbd
        cases hbdEq
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; cases hi
          exact ⟨bc0, hbc0, rfl⟩
        | succ j' =>
          simp only [List.getElem?_cons_succ] at hi
          exact ih bd' j' hbd' hi
    exact hgen blk.instrs.val body k hbody hins
  obtain ⟨bc, hbc, hbodyAt⟩ := hmem
  have hkBs : k < (body ++ [Block.control last]).length := by simp; omega
  have hflatAt := hflat k hkBs
  have hltArr : (ys.take b).flatten.length + k < ys.flatten.toArray.size := by
    have := (List.getElem?_eq_some_iff.mp hflatAt).1; simpa using this
  have hvalEq : (body ++ [Block.control last])[k]'hkBs = bc := by
    have h1 : (body ++ [Block.control last])[k]? = some bc := by
      rw [List.getElem?_append_left (by omega)]; exact hbodyAt
    exact Option.some.inj ((List.getElem?_eq_getElem hkBs).symm.trans h1)
  refine ⟨bc, hsub ▸ hltArr, hbc, ?_, by omega⟩
  have hget : ys.flatten.toArray[(ys.take b).flatten.length + k]'hltArr = bc := by
    have h1 : ys.flatten[(ys.take b).flatten.length + k]? = some bc := hvalEq ▸ hflatAt
    have h2 : ys.flatten[(ys.take b).flatten.length + k]? = some (ys.flatten[(ys.take b).flatten.length + k]'(by simpa using hltArr)) :=
      List.getElem?_eq_getElem (by simpa using hltArr)
    exact Option.some.inj (h2.symm.trans h1)
  simpa [hsub] using hget

theorem function_block_term_at {f : ssa.SsaFunction} {base : Nat} {loc : ssa.FuncId → Option Nat}
    {link : CoreToFullSsa.Link} {arr : Array Block} {eb blk : ssa.SsaBlock} {b : Nat}
    (hfn : CoreToFullSsa.function f base loc link = some arr)
    (heb : f.blocks.val.head? = some eb)
    (hblk : f.blocks.val[b]? = some blk) :
    ∃ (tm : Term) (hoff : CoreToFullSsa.blockPc f base b - base + blk.instrs.val.length < arr.size),
      CoreToFullSsa.term f base eb.params.val loc blk.term link = some tm ∧
      arr[CoreToFullSsa.blockPc f base b - base + blk.instrs.val.length]'hoff = .control tm ∧
      base ≤ CoreToFullSsa.blockPc f base b := by
  unfold CoreToFullSsa.function at hfn
  rw [heb] at hfn
  simp only [Option.bind_some, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfn
  obtain ⟨ys, hmap, hysArr⟩ := hfn
  cases hysArr
  obtain ⟨bs, hbs, _, _, hflat⟩ := flatten_getElem_of_mapM hmap hblk
  have hpc := sum_block_lens_eq_blockPc f base b eb.params.val loc link hmap
  have hsub : CoreToFullSsa.blockPc f base b - base = (ys.take b).flatten.length := by omega
  unfold CoreToFullSsa.block at hbs
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hbs
  obtain ⟨body, hbody, last, hlast, hbsEq⟩ := hbs
  cases hbsEq
  have hbodyLen : body.length = blk.instrs.val.length := mapM_length_eq hbody
  have hkBs : blk.instrs.val.length < (body ++ [Block.control last]).length := by simp [hbodyLen]
  have hflatAt := hflat blk.instrs.val.length hkBs
  have hltArr : (ys.take b).flatten.length + blk.instrs.val.length < ys.flatten.toArray.size := by
    have := (List.getElem?_eq_some_iff.mp hflatAt).1; simpa using this
  have hvalEq : (body ++ [Block.control last])[blk.instrs.val.length]'hkBs = .control last := by
    have h1 : (body ++ [Block.control last])[blk.instrs.val.length]? = some (.control last) := by
      rw [List.getElem?_append_right (by omega), hbodyLen, Nat.sub_self]; rfl
    exact Option.some.inj ((List.getElem?_eq_getElem hkBs).symm.trans h1)
  refine ⟨last, hsub ▸ hltArr, hlast, ?_, by omega⟩
  have hget : ys.flatten.toArray[(ys.take b).flatten.length + blk.instrs.val.length]'hltArr = .control last := by
    have h1 : ys.flatten[(ys.take b).flatten.length + blk.instrs.val.length]? = some (.control last) := hvalEq ▸ hflatAt
    have h2 : ys.flatten[(ys.take b).flatten.length + blk.instrs.val.length]? =
        some (ys.flatten[(ys.take b).flatten.length + blk.instrs.val.length]'(by simpa using hltArr)) :=
      List.getElem?_eq_getElem (by simpa using hltArr)
    exact Option.some.inj (h2.symm.trans h1)
  simpa [hsub] using hget

/-! ### 4. Simulation relation `TcoFrameRel`, `TcoContRel`, `TcoRel`, `tcoRank` -/

/-- Register agreement at the trampoline entry `(0, 0)`: ABI slots `0 .. arity - 1` match. -/
def TrampRegs (_env : TcoEnv edit hpwf hsrc htgt) (rS rT : RegFile) : Prop :=
  ∀ k, k < edit.origEntry.params.val.length → rS k = rT k

/-- Register agreement inside the body of function `fi` at `(b, pos)`:
every value `v` in bounds and `defUse.defined b pos v` agrees between `slot entryS v`
and `slot entryT v`. -/
def BodyRegs (env : TcoEnv edit hpwf hsrc htgt) (b pos : Nat) (rS rT : RegFile) : Prop :=
  ∀ (v : ssa.ValId), v.val < edit.original.val_types.val.length →
    env.defUse.defined b pos v →
    rS (CoreToFullSsa.slot env.entryS v) = rT (CoreToFullSsa.slot env.entryT v)

/-- Frame correspondence between `source` and `target`. -/
inductive TcoFrameRel (env : TcoEnv edit hpwf hsrc htgt) : Frame → Frame → Prop where
  | trampoline {fS fT : Frame} :
      fS.point = ⟨env.modAtom, env.base⟩ →
      fT.point = ⟨env.modAtom, env.base⟩ →
      env.TrampRegs fS.regs fT.regs →
      fS.handlers = [] → fT.handlers = [] →
      fS.caught = none → fT.caught = none →
      TcoFrameRel env fS fT
  | body {fS fT : Frame} (b pos : Nat) (origBlk relBlk rewBlk : ssa.SsaBlock) :
      edit.original.blocks.val[b]? = some origBlk →
      edit.relocated.blocks.val[env.targetBlock b]? = some relBlk →
      edit.rewritten.blocks.val[env.targetBlock b]? = some rewBlk →
      pos ≤ origBlk.instrs.val.length →
      fS.point = ⟨env.modAtom, env.srcPc b pos⟩ →
      fT.point = ⟨env.modAtom, env.tgtPc (env.targetBlock b) pos⟩ →
      env.BodyRegs b pos fS.regs fT.regs →
      fS.handlers = [] → fT.handlers = [] →
      fS.caught = none → fT.caught = none →
      TcoFrameRel env fS fT
  | bodyAfterCharge {fS fT : Frame} (b : Nat) (origBlk relBlk rewBlk : ssa.SsaBlock)
      (args : alloc.vec.Vec ssa.ValId) :
      edit.original.blocks.val[b]? = some origBlk →
      edit.relocated.blocks.val[env.targetBlock b]? = some relBlk →
      edit.rewritten.blocks.val[env.targetBlock b]? = some rewBlk →
      origBlk.term = .TailCallDirect edit.original.id args →
      edit.fits args = true →
      edit.charges = false →
      fS.point = ⟨env.modAtom, env.srcPc b origBlk.instrs.val.length⟩ →
      fT.point = ⟨env.modAtom, env.tgtPc (env.targetBlock b) (origBlk.instrs.val.length + 1)⟩ →
      env.BodyRegs b origBlk.instrs.val.length fS.regs fT.regs →
      fS.handlers = [] → fT.handlers = [] →
      fS.caught = none → fT.caught = none →
      TcoFrameRel env fS fT
  | ext {fS fT : Frame} :
      fS.point.modAtom = fT.point.modAtom →
      env.extPcOk fS.point.modAtom fS.point.pc →
      fT.point.pc = env.shiftPc fS.point.modAtom fS.point.pc →
      fS.regs = fT.regs →
      fS.handlers = [] → fT.handlers = [] →
      fS.caught = none → fT.caught = none →
      TcoFrameRel env fS fT

/-- Saved continuation correspondence (either inside `fi` or outside `fi`). -/
inductive TcoContRel (env : TcoEnv edit hpwf hsrc htgt) : Continuation → Continuation → Prop where
  | body {cS cT : Continuation} (b pos : Nat) (origBlk relBlk rewBlk : ssa.SsaBlock)
      (dsts : List ssa.ValId) :
      edit.original.blocks.val[b]? = some origBlk →
      edit.relocated.blocks.val[env.targetBlock b]? = some relBlk →
      edit.rewritten.blocks.val[env.targetBlock b]? = some rewBlk →
      pos < origBlk.instrs.val.length →
      (∀ d ∈ dsts, d.val < edit.original.val_types.val.length) →
      (∀ v, env.defUse.defined b (pos + 1) v → v ∈ dsts ∨ env.defUse.defined b pos v) →
      cS.frame.point = ⟨env.modAtom, env.srcPc b (pos + 1)⟩ →
      cT.frame.point = ⟨env.modAtom, env.tgtPc (env.targetBlock b) (pos + 1)⟩ →
      env.BodyRegs b pos cS.frame.regs cT.frame.regs →
      cS.frame.handlers = [] → cT.frame.handlers = [] →
      cS.frame.caught = none → cT.frame.caught = none →
      cS.workerDsts.getD [cS.dst] = dsts.map (CoreToFullSsa.slot env.entryS) →
      cT.workerDsts.getD [cT.dst] = dsts.map (CoreToFullSsa.slot env.entryT) →
      cS.callHandler = none → cT.callHandler = none →
      TcoContRel env cS cT
  | ext {cS cT : Continuation} :
      cS.frame.point.modAtom = cT.frame.point.modAtom →
      env.extPcOk cS.frame.point.modAtom cS.frame.point.pc →
      cT.frame.point.pc = env.shiftPc cS.frame.point.modAtom cS.frame.point.pc →
      cS.frame.regs = cT.frame.regs →
      cS.frame.handlers = [] → cT.frame.handlers = [] →
      cS.frame.caught = none → cT.frame.caught = none →
      cS.dst = cT.dst →
      cS.workerDsts = cT.workerDsts →
      cS.callHandler = none → cT.callHandler = none →
      TcoContRel env cS cT

/-- Whole-state simulation relation for `opt.tco.tco`. -/
structure TcoRel (env : TcoEnv edit hpwf hsrc htgt) {World : Type}
    (s t : State World) : Prop where
  frame : env.TcoFrameRel s.frame t.frame
  stack : List.Forall₂ env.TcoContRel s.stack t.stack
  process : ProgramSimulation.SameProcess s.process t.process

/-- Local stutter rank (`Nat`):
- `2` at the trampoline entry `(modAtom, base)` (1 target-only jump to `header`);
- `1` at an inserted `.RedsCheck 1#u32` (1 target-only step to `bodyAfterCharge`);
- `0` everywhere else (1-to-1 lockstep). -/
noncomputable def tcoRank (env : TcoEnv edit hpwf hsrc htgt) {World : Type}
    (t _s : State World) : Nat := by
  classical
  exact if t.frame.point = ⟨env.modAtom, env.base⟩ then 2
    else if ∃ b origBlk args, edit.original.blocks.val[b]? = some origBlk ∧
      origBlk.term = .TailCallDirect edit.original.id args ∧
      edit.fits args = true ∧ edit.charges = false ∧
      t.frame.point = ⟨env.modAtom, env.tgtPc (env.targetBlock b) origBlk.instrs.val.length⟩ then 1
    else 0

/-! ### 5. Initial-state relation & register update helpers -/

theorem tco_initial_rel (env : TcoEnv edit hpwf hsrc htgt) {World : Type}
    (call : ExportedCall) (process : Process World) {s t : Point}
    (hs : call.entry source = some s) (ht : call.entry target = some t) :
    env.TcoRel (State.initial s process call.args) (State.initial t process call.args) := by
  unfold ExportedCall.entry at hs ht
  cases heid : (CoreToFullSsa.programLink (funIndex := none) p).exportId call.modAtom call.funAtom call.args.length with
  | none =>
    obtain ⟨hS, hT⟩ := env.info.exportsEqExternal call.modAtom call.funAtom call.args.length heid
    rw [hS] at hs; rw [hT] at ht
    cases hExp : external call.modAtom call.funAtom call.args.length with
    | function pc =>
      simp only [hExp] at hs ht
      split at hs <;> cases hs
      simp_all only [↓reduceIte, Option.some.injEq]
      have hneMod : call.modAtom ≠ env.modAtom := fun hEq =>
        hpwf.externalNoMod edit.original edit.sourceFn call.funAtom call.args.length pc
          (by change call.modAtom = edit.original.mod_atom.val at hEq; rw [← hEq]; exact hExp)
      subst ht
      exact ⟨.ext rfl (fun h => absurd h hneMod) (by simp [State.initial, shiftPc, hneMod])
        rfl rfl rfl rfl rfl, .nil, rfl⟩
    | builtin => simp [hExp] at hs
    | undefined => simp [hExp] at hs
  | some id =>
    obtain ⟨_, _, hfnS, _⟩ := env.info.exportsInternal call.modAtom call.funAtom call.args.length id heid
    cases hExpS : source.exports call.modAtom call.funAtom call.args.length with
    | builtin => simp [hExpS] at hs
    | undefined => simp [hExpS] at hs
    | function sp =>
      simp only [hExpS] at hs
      obtain ⟨tp, hExpT, hcases⟩ := hfnS sp hExpS
      simp only [hExpT] at ht
      split at hs <;> cases hs
      simp_all only [↓reduceIte, Option.some.injEq]
      subst ht
      rcases hcases with ⟨hm, hsp, htp, _⟩ | ⟨hout, htp⟩
      · exact ⟨.trampoline (by simp [State.initial, hm, hsp]) (by simp [State.initial, hm, htp])
          (fun _ _ => rfl) rfl rfl rfl rfl, .nil, rfl⟩
      · exact ⟨.ext rfl hout htp rfl rfl rfl rfl rfl, .nil, rfl⟩

theorem bodyRegs_write_one (env : TcoEnv edit hpwf hsrc htgt) {b pos : Nat}
    {rS rT : RegFile} {d : ssa.ValId} {val : FullVal}
    (hagree : env.BodyRegs b pos rS rT)
    (hstep : ∀ v, env.defUse.defined b (pos + 1) v → v = d ∨ env.defUse.defined b pos v) :
    env.BodyRegs b (pos + 1)
      (rS.write (CoreToFullSsa.slot env.entryS d) val)
      (rT.write (CoreToFullSsa.slot env.entryT d) val) := by
  intro v hv hdef
  by_cases hvd : v = d
  · subst hvd; simp [RegFile.write]
  · have hdef0 : env.defUse.defined b pos v := (hstep v hdef).resolve_left hvd
    have hneS : CoreToFullSsa.slot env.entryS d ≠ CoreToFullSsa.slot env.entryS v :=
      fun heq => hvd (CoreToFullSsa.slot_injective env.entryS heq).symm
    have hneT : CoreToFullSsa.slot env.entryT d ≠ CoreToFullSsa.slot env.entryT v :=
      fun heq => hvd (CoreToFullSsa.slot_injective env.entryT heq).symm
    simp only [RegFile.write, hneS, hneT, ↓reduceIte]
    exact hagree v hv hdef0

theorem bodyRegs_writeMany (env : TcoEnv edit hpwf hsrc htgt) {b pos b' pos' : Nat}
    {rS rT rS' rT' : RegFile} {ds : List ssa.ValId} {vals : List FullVal}
    (hagree : env.BodyRegs b pos rS rT)
    (hstep : ∀ v, env.defUse.defined b' pos' v → v ∈ ds ∨ env.defUse.defined b pos v)
    (hwS : rS.writeMany (ds.map (CoreToFullSsa.slot env.entryS)) vals = some rS')
    (hwT : rT.writeMany (ds.map (CoreToFullSsa.slot env.entryT)) vals = some rT') :
    env.BodyRegs b' pos' rS' rT' := by
  have hgen : ∀ (xs : List ssa.ValId) (vs : List FullVal) (aS aT aS' aT' : RegFile),
      aS.writeMany (xs.map (CoreToFullSsa.slot env.entryS)) vs = some aS' →
      aT.writeMany (xs.map (CoreToFullSsa.slot env.entryT)) vs = some aT' →
      ∀ v, (v ∈ xs ∨ aS (CoreToFullSsa.slot env.entryS v) = aT (CoreToFullSsa.slot env.entryT v)) →
        aS' (CoreToFullSsa.slot env.entryS v) = aT' (CoreToFullSsa.slot env.entryT v) := by
    intro xs
    induction xs with
    | nil =>
      intro vs aS aT aS' aT' wS wT v hv
      cases vs with
      | nil =>
        simp only [List.map_nil, RegFile.writeMany, Option.some.injEq] at wS wT
        subst wS; subst wT; exact hv.resolve_left (by simp)
      | cons _ _ => simp [RegFile.writeMany] at wS
    | cons x rest ih =>
      intro vs aS aT aS' aT' wS wT v hv
      cases vs with
      | nil => simp [RegFile.writeMany] at wS
      | cons val vs =>
        simp only [List.map_cons, RegFile.writeMany] at wS wT
        apply ih vs (aS.write (CoreToFullSsa.slot env.entryS x) val)
          (aT.write (CoreToFullSsa.slot env.entryT x) val) aS' aT' wS wT v
        by_cases hvr : v ∈ rest
        · exact .inl hvr
        · right
          by_cases hvx : v = x
          · subst hvx; simp [RegFile.write]
          · have hneS : CoreToFullSsa.slot env.entryS x ≠ CoreToFullSsa.slot env.entryS v :=
              fun heq => hvx (CoreToFullSsa.slot_injective env.entryS heq).symm
            have hneT : CoreToFullSsa.slot env.entryT x ≠ CoreToFullSsa.slot env.entryT v :=
              fun heq => hvx (CoreToFullSsa.slot_injective env.entryT heq).symm
            simp only [RegFile.write, hneS, hneT, ↓reduceIte]
            rcases hv with hmem | heq
            · simp only [List.mem_cons] at hmem
              exact False.elim (hmem.elim hvx hvr)
            · exact heq
  intro v hv hdef
  exact hgen ds vals rS rT rS' rT' hwS hwT v (match hstep v hdef with
    | .inl hmem => .inl hmem
    | .inr hd => .inr (hagree v hv hd))

theorem bodyRegs_read_operands (env : TcoEnv edit hpwf hsrc htgt) {b pos : Nat}
    {rS rT : RegFile} {us : List ssa.ValId}
    (hagree : env.BodyRegs b pos rS rT)
    (hbounds : ∀ u ∈ us, u.val < edit.original.val_types.val.length)
    (hdefs : ∀ u ∈ us, env.defUse.defined b pos u) :
    (us.map (CoreToFullSsa.operand env.entryS)).mapM (Operand.read rS) =
    (us.map (CoreToFullSsa.operand env.entryT)).mapM (Operand.read rT) := by
  induction us with
  | nil => rfl
  | cons u rest ih =>
    simp only [List.map_cons, List.mapM_cons]
    have hu : (CoreToFullSsa.operand env.entryS u).read rS =
        (CoreToFullSsa.operand env.entryT u).read rT :=
      hagree u (hbounds u (List.mem_cons_self ..)) (hdefs u (List.mem_cons_self ..))
    rw [hu, ih (fun x hx => hbounds x (List.mem_cons_of_mem _ hx))
      (fun x hx => hdefs x (List.mem_cons_of_mem _ hx))]

end TcoEnv

end BeamcProofs.Opt.Extracted.TcoConcrete

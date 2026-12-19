/-
  Front A-21: Complete `UnboxRankedSite` Coverage & Zero-Callback `FullTraceRefines`
  for `opt.unbox.unbox_floats` on `CoreToFullSsa.program`.
-/
import BeamcProofs.Opt.Extracted.UnboxFloatsBridge

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize)
open ProgramSimulation ForwardRewrite LiftCfgSimulation
open InstDceFull (readArguments writeArguments)
open FullPassSound.Dce (IncomingEdges IncomingOrigin incomingAt production_incoming_edges
  referenceArms lists_reference_arm listed_reference_arm noSwitch
  production_definitions production_definition_origin production_destinations)
open FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open FullPassSound.ExtractedPassFullTrace

section Sites

variable {World : Type}
  {p q : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts} {count : U32}
  {external : Exports} {source target : Program}
  {edit : Unbox.Rewrite p q fi facts updated count}
  {hpwf : UnboxFloatsProgramWf p fi external}
  {hsrc : CoreToFullSsa.program (funIndex := none) p external = some source}
  {htgt : CoreToFullSsa.program (funIndex := none) q external = some target}

/-! ### 1. Shared step, PC-bound, and `raise` helpers -/

theorem retained_stuck (runtime : Runtime World) (env : UnboxEnv edit hpwf hsrc htgt)
    {s t : State World} (hstuck : FullSsa.step runtime target t = .stuck) :
    UnboxRankedSite runtime source target edit (UnboxRel env) (unboxRank env) s t := by
  refine .retained ?_ ?_
  · rw [hstuck]; trivial
  · intro _ _ hstep; rw [hstuck] at hstep; cases hstep

theorem retained_done (runtime : Runtime World) (env : UnboxEnv edit hpwf hsrc htgt)
    {s t : State World} {trS trT : Trace} {final : Final}
    (hS : FullSsa.step runtime source s = .done trS final)
    (hT : FullSsa.step runtime target t = .done trT final)
    (hobs : eraseInternalEvents trS = eraseInternalEvents trT) :
    UnboxRankedSite runtime source target edit (UnboxRel env) (unboxRank env) s t := by
  refine .retained ?_ ?_
  · rw [hT]
    exact ⟨[], trS, s, .refl s, hS, by simpa only [List.nil_append] using hobs⟩
  · intro _ _ hstep; rw [hT] at hstep; cases hstep

theorem retained_step_one (runtime : Runtime World) (env : UnboxEnv edit hpwf hsrc htgt)
    {s t s' t' : State World} {trS trT : Trace}
    (hS : FullSsa.step runtime source s = .next trS s')
    (hT : FullSsa.step runtime target t = .next trT t')
    (hobs : eraseInternalEvents trS = eraseInternalEvents trT)
    (hrel : UnboxRel env s' t') :
    UnboxRankedSite runtime source target edit (UnboxRel env) (unboxRank env) s t := by
  refine .retained ?_ ?_
  · rw [hT]
    exact ⟨trS ++ [], s', .next hS (.refl _), by simpa only [List.append_nil] using hobs, hrel⟩
  · intro out tNext hstep
    rw [hT, TracedStep.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    exact ⟨1, trS ++ [], s', Segment.cons hS (.nil _), hrel,
      by simpa only [List.append_nil] using hobs, fun h => by omega⟩

theorem list_mapM_length_u {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs' ih =>
    cases ha : f a with
    | none => simp [List.mapM_cons, ha] at h
    | some b =>
      cases hxs : xs'.mapM f with
      | none => simp [List.mapM_cons, ha, hxs] at h
      | some bs =>
        simp only [List.mapM_cons, ha, hxs, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        subst h; simp [ih hxs]

private theorem foldl_block_len_mono (blks : List ssa.SsaBlock) (acc : Nat) :
    acc ≤ blks.foldl (fun pc b => pc + b.instrs.val.length + 1) acc := by
  induction blks generalizing acc with
  | nil => exact Nat.le_refl _
  | cons b rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (by omega) (ih _)

private theorem blockPc_strict_mono (f : ssa.SsaFunction) (base : Nat) {a b : Nat}
    (hab : a < b) (hb : b ≤ f.blocks.val.length) :
    CoreToFullSsa.blockPc f base a < CoreToFullSsa.blockPc f base b := by
  unfold CoreToFullSsa.blockPc
  have htake : f.blocks.val.take b =
      f.blocks.val.take a ++ (f.blocks.val.drop a).take (b - a) := by
    rw [← List.take_append_drop a (f.blocks.val.take b)]
    congr 1
    · rw [List.take_take, Nat.min_eq_left (by omega)]
    · rw [List.drop_take]
  rw [htake, List.foldl_append]
  have hne : (f.blocks.val.drop a).take (b - a) ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_take, List.length_drop, List.length_nil] at hlen
    omega
  cases hxs : (f.blocks.val.drop a).take (b - a) with
  | nil => exact absurd hxs hne
  | cons x rest =>
    simp only [List.foldl_cons]
    have hle := foldl_block_len_mono rest
      (List.foldl (fun pc b => pc + b.instrs.val.length + 1) base (f.blocks.val.take a) +
        x.instrs.val.length + 1)
    omega

private theorem blockPc_add_le_next (f : ssa.SsaFunction) (base : Nat) {b : Nat} {blk : ssa.SsaBlock}
    (hblk : f.blocks.val[b]? = some blk) :
    CoreToFullSsa.blockPc f base b + blk.instrs.val.length + 1 =
      CoreToFullSsa.blockPc f base (b + 1) := by
  unfold CoreToFullSsa.blockPc
  rw [List.take_add_one, hblk, Option.toList_some, List.foldl_append]
  rfl

theorem blockPc_backedge_iff (f : ssa.SsaFunction) (base : Nat)
    {b dst k : Nat} {blk : ssa.SsaBlock}
    (hblk : f.blocks.val[b]? = some blk) (hk : k ≤ blk.instrs.val.length)
    (hdst : dst < f.blocks.val.length) :
    CoreToFullSsa.blockPc f base dst ≤ CoreToFullSsa.blockPc f base b + k ↔ dst ≤ b := by
  have hbLt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
  constructor
  · intro hle
    by_contra hgt
    have h1 := blockPc_add_le_next f base hblk
    have h2 : CoreToFullSsa.blockPc f base (b + 1) ≤ CoreToFullSsa.blockPc f base dst := by
      by_cases heq : b + 1 = dst
      · rw [heq]
      · exact Nat.le_of_lt (blockPc_strict_mono f base (by omega) (by omega))
    omega
  · intro hle
    by_cases heq : dst = b
    · rw [heq]; omega
    · have h1 := blockPc_strict_mono f base (a := dst) (b := b) (by omega) (by omega)
      omega

theorem function_arr_size (f : ssa.SsaFunction) (base : Nat)
    {loc : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link} {arr : Array Block}
    (hfunc : CoreToFullSsa.function f base loc link = some arr) :
    arr.size = CoreToFullSsa.blockPc f 0 f.blocks.val.length := by
  unfold CoreToFullSsa.function at hfunc
  cases hent : f.blocks.val.head? with
  | none => rw [hent] at hfunc; cases hfunc
  | some eb =>
    simp only [hent, Bind.bind, Option.bind] at hfunc
    cases hmap : f.blocks.val.mapM (fun b => CoreToFullSsa.block f base eb.params.val loc b link) with
    | none => rw [hmap] at hfunc; cases hfunc
    | some blks =>
      simp only [hmap, Option.pure_def, Option.some.injEq] at hfunc
      subst hfunc
      simp only [List.size_toArray, CoreToFullSsa.blockPc, List.take_length]
      have hgen : ∀ (xs : List ssa.SsaBlock) (ys : List (List Block)) (acc : Nat),
          xs.mapM (fun b => CoreToFullSsa.block f base eb.params.val loc b link) = some ys →
          acc + ys.flatten.length = xs.foldl (fun pc b => pc + b.instrs.val.length + 1) acc := by
        intro xs
        induction xs with
        | nil =>
          intro ys acc hm
          cases hm; simp
        | cons x rest ih =>
          intro ys acc hm
          simp only [List.mapM_cons, Bind.bind, Option.bind] at hm
          cases hx : CoreToFullSsa.block f base eb.params.val loc x link with
          | none => rw [hx] at hm; cases hm
          | some y =>
            cases hr : rest.mapM (fun b => CoreToFullSsa.block f base eb.params.val loc b link) with
            | none => rw [hx, hr] at hm; cases hm
            | some yrs =>
              simp only [hx, hr, Option.pure_def, Option.some.injEq] at hm
              subst hm
              have hylen : y.length = x.instrs.val.length + 1 := by
                unfold CoreToFullSsa.block at hx
                cases hbi : x.instrs.val.mapM (fun i => CoreToFullSsa.instr f base eb.params.val i link) with
                | none => rw [hbi] at hx; cases hx
                | some body =>
                  cases htm : CoreToFullSsa.term f base eb.params.val loc x.term link with
                  | none => simp [hbi, htm] at hx
                  | some tm =>
                    simp only [hbi, htm, Bind.bind, Option.bind, Option.pure_def, Option.some.injEq] at hx
                    subst hx
                    simp [list_mapM_length_u hbi]
              simp only [List.flatten_cons, List.length_append, hylen, List.foldl_cons]
              have h1 := ih yrs (acc + x.instrs.val.length + 1) hr
              omega
      simpa only [Nat.zero_add] using hgen f.blocks.val blks 0 hmap

private theorem blockPc_add_lt_lenT (env : UnboxEnv edit hpwf hsrc htgt)
    {b k : Nat} {newBlk : ssa.SsaBlock}
    (hnew : edit.remapped.val[b]? = some newBlk)
    (hk : k ≤ newBlk.instrs.val.length) :
    CoreToFullSsa.blockPc env.after env.base b + k < env.base + env.lenT := by
  have hbLt : b < env.after.blocks.val.length := (List.getElem?_eq_some_iff.mp hnew).1
  have h1 := blockPc_add_le_next env.after env.base hnew
  have h2 : CoreToFullSsa.blockPc env.after env.base (b + 1) ≤
      CoreToFullSsa.blockPc env.after env.base env.after.blocks.val.length := by
    by_cases heq : b + 1 = env.after.blocks.val.length
    · rw [heq]
    · exact Nat.le_of_lt (blockPc_strict_mono env.after env.base (by omega) (Nat.le_refl _))
  have h3 : env.lenT = CoreToFullSsa.blockPc env.after 0 env.after.blocks.val.length :=
    function_arr_size env.after env.base env.info.funcT
  have h4 := Bsm.blockPc_eq_add_zero env.after env.base env.after.blocks.val.length
  omega

/-- Because `CoreToFullSsa.program` never installs exception handlers, `s.raise exc`
unwinds the empty-handler stack identically to `.done [.evExit exc] (.exited exc)`. -/
theorem raise_eq_done {s : State World} {exc : Exception}
    (hcur : s.frame.handlers = [])
    (hstk : ∀ c ∈ s.stack, c.frame.handlers = [] ∧ c.callHandler = none) :
    s.raise exc = .done [.evExit exc] (.exited exc) := by
  unfold State.raise
  cases s with
  | mk frame stack process =>
    dsimp only at hcur hstk ⊢
    induction stack generalizing frame with
    | nil =>
      rw [unwind, hcur]
    | cons c rest ih =>
      have hc := hstk c (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, x.frame.handlers = [] ∧ x.callHandler = none :=
        fun x hx => hstk x (List.mem_cons_of_mem c hx)
      simp only [unwind, hcur, hc.2]
      exact ih c.frame hc.1 hrest

theorem unboxFrameRel_handlers (env : UnboxEnv edit hpwf hsrc htgt) {fS fT : Frame}
    (hf : UnboxFrameRel env fS fT) : fS.handlers = [] ∧ fT.handlers = [] := by
  cases hf with
  | external h => exact ⟨h.sourceHandlers, h.targetHandlers⟩
  | boxPrologue _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ _ _ => exact ⟨h1, h2⟩
  | aligned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ _ _ => exact ⟨h1, h2⟩
  | litShadow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ _ _ => exact ⟨h1, h2⟩

theorem unboxStack_handlers (env : UnboxEnv edit hpwf hsrc htgt)
    {stkS stkT : List Continuation}
    (hstk : List.Forall₂ (UnboxContRel env) stkS stkT) :
    (∀ c ∈ stkS, c.frame.handlers = [] ∧ c.callHandler = none) ∧
      (∀ c ∈ stkT, c.frame.handlers = [] ∧ c.callHandler = none) := by
  induction hstk with
  | nil => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | @cons cS cT rS rT hhead _ ih =>
    have ⟨hS, hT⟩ : (cS.frame.handlers = [] ∧ cS.callHandler = none) ∧
        (cT.frame.handlers = [] ∧ cT.callHandler = none) := by
      cases hhead with
      | external hc =>
        exact ⟨⟨hc.frame.sourceHandlers, hc.plain.1⟩, ⟨hc.frame.targetHandlers, hc.plain.2⟩⟩
      | inFi b pos oldBlk ins ds hold hins hreach hdsEq hmk hregs _ _ _ hdsPlain hpS hpT =>
        have hregs1 : UnboxRegs env b (pos + 1) [] none cS.frame.regs cT.frame.regs := by
          simpa [writeArguments] using
            unboxRegs_write_plain_list env hregs hold hins hreach hdsEq hdsPlain (vals := [])
        have hf := hmk cS.frame.regs cT.frame.regs hregs1
        have hh := unboxFrameRel_handlers env hf
        exact ⟨⟨hh.1, hpS⟩, ⟨hh.2, hpT⟩⟩
    exact ⟨fun c hc => by rcases List.mem_cons.mp hc with rfl | hr; exact hS; exact ih.1 c hr,
           fun c hc => by rcases List.mem_cons.mp hc with rfl | hr; exact hT; exact ih.2 c hr⟩

/-! ### 2. Site Handler 1: `boxPrologue` -/

theorem unbox_site_boxPrologue (runtime : Runtime World) (env : UnboxEnv edit hpwf hsrc htgt)
    {s t : State World} (hrel : UnboxRel env s t)
    {b j : Nat} {oldBlk midBlk newBlk : ssa.SsaBlock}
    {hbr : ExactBlockRewrite edit.original.val_types.len edit.kinds edit.certain edit.shadow oldBlk midBlk}
    {htr : TerminatorRewrite edit.masks edit.shadow midBlk newBlk}
    (hold : edit.original.blocks.val[b]? = some oldBlk)
    (hnew : edit.remapped.val[b]? = some newBlk)
    (hreach : env.dom.reach b 0)
    (hj : j < hbr.boxes.val.length)
    (hpcS : s.frame.point = ⟨env.modAtom, CoreToFullSsa.blockPc edit.original env.base b⟩)
    (hpcT : t.frame.point = ⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base b + j⟩)
    (hhsS : s.frame.handlers = []) (hhsT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none)
    (hregs : UnboxRegs env b 0 (hbr.boxes.val.drop j) none s.frame.regs t.frame.regs) :
    UnboxRankedSite runtime source target edit (UnboxRel env) (unboxRank env) s t := by
  obtain ⟨pre0, suf0, hnewInstrs, hpreLen, hpreInit⟩ := alignedAt_zero hbr htr
  cases hpreInit
  have hboxAt : hbr.boxes.val[j]? = some (hbr.boxes.val[j]'hj) := List.getElem?_eq_getElem hj
  have hboxMem : hbr.boxes.val[j]'hj ∈ hbr.boxes.val := List.getElem_mem hj
  obtain ⟨v, raw, dsts, args, hinsEq, hphi, hsh, hd, ha, hvParam⟩ :=
    (parameters_props hbr.parameters).2.2 _ hboxMem
  have hnbV : ∀ r0, edit.kinds.val[v.val]? ≠ some (.Box r0) := fun r0 h => by
    rw [hphi.2.2] at h; cases h
  have hjNew : j < newBlk.instrs.val.length := by rw [hnewInstrs, List.length_append]; omega
  have hnewAt : newBlk.instrs.val[j]? = some (.Prim dsts .FloatBox args none) := by
    rw [hnewInstrs, List.getElem?_append_left hj, hboxAt, hinsEq]
  have hnewElem : newBlk.instrs.val[j]'hjNew = .Prim dsts .FloatBox args none :=
    Option.some.inj ((List.getElem?_eq_getElem hjNew).symm.trans hnewAt)
  have hmodT : t.currentModule = env.modAtom := by
    change t.frame.point.modAtom = env.modAtom; rw [hpcT]
  have hcodeT : CoreToFullSsa.codeAt target t =
      CoreToFullSsa.instr env.after env.base env.entryBlkT.params.val
        (.Prim dsts .FloatBox args none) (CoreToFullSsa.programLink (funIndex := none) q) := by
    rw [← hnewElem]
    exact Bsm.codeAt_instr_of_function env.info.funcT
      (fun off hoff => by rw [hmodT]; exact env.info.placedT off hoff)
      env.entryT hnew hjNew (by rw [hpcT])
  have hcodeT' : CoreToFullSsa.codeAt target t =
      CoreToFullSsa.instr env.after env.base env.entry
        (.Prim dsts .FloatBox args none) (CoreToFullSsa.programLink (funIndex := none) q) := by
    simpa only [env.entryParamsEq] using hcodeT
  let hplaced : Unbox.InstructionAt q env.after target t (.Prim dsts .FloatBox args none) := {
    block := newBlk
    row := b
    position := j
    base := env.base
    entry := env.entry
    blockAt := hnew
    instructionAt := hnewAt
    pc := by rw [hpcT]
    projection := hcodeT'
  }
  have hshInv := hregs.shadowInv v raw hphi.2.1 hnbV hsh
  rcases hshInv with ⟨_, hrTnone⟩ | ⟨bits, hrS, hrT⟩
  · -- Target reads `none` from `raw`, so target is `.stuck`!
    apply retained_stuck runtime env
    have hproj := hcodeT'.trans (box_projection env.after env.base env.entry
      (CoreToFullSsa.programLink (funIndex := none) q) hd ha)
    change (match CoreToFullSsa.codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block) = .stuck
    simp only [hproj, FullSsa.exec, FullSsa.execPrim, List.mapM_cons, List.mapM_nil,
      CoreToFullSsa.operand, Operand.read, hrTnone, Bind.bind, Option.bind]
  · -- Target boxes `raw = .f64 bits` into `v = .floatBits bits`!
    have hread : (CoreToFullSsa.operand hplaced.entry raw).read t.frame.regs = some (.f64 bits) := by
      simpa [CoreToFullSsa.operand, Operand.read] using hrT
    have hvLt : v.val < edit.original.val_types.val.length := (env.shadow_of_known_fresh hphi.2.1 hnbV).1
    have hdrop : hbr.boxes.val.drop j = .Prim dsts .FloatBox args none :: hbr.boxes.val.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hj, hinsEq]
    have hregs' : UnboxRegs env b 0 (hbr.boxes.val.drop (j + 1)) none s.frame.regs
        (t.frame.regs.write (CoreToFullSsa.slot env.entry v) (.floatBits bits)) :=
      unboxRegs_box_step env hold hreach (List.mem_of_mem_take hvParam) hphi.2.1 hnbV hsh hd hvLt (hdrop ▸ hregs) hrS
    have hpcT' : (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot env.entry v) (.floatBits bits))).frame.point =
        ⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base b + (j + 1)⟩ := by
      simp only [State.advance, State.withRegs, State.atPc, hpcT, Nat.add_assoc]
    have hframe' : UnboxFrameRel env s.frame
        (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot env.entry v) (.floatBits bits))).frame := by
      by_cases hjNext : j + 1 < hbr.boxes.val.length
      · exact UnboxFrameRel.boxPrologue b (j + 1) oldBlk midBlk newBlk hbr htr hold hnew hreach hjNext
          hpcS hpcT' hhsS hhsT hcS hcT hregs'
      · have hjEq : j + 1 = hbr.boxes.val.length := by omega
        have hdropNil : hbr.boxes.val.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdropNil] at hregs'
        exact UnboxFrameRel.aligned b 0 hbr.boxes.val.length oldBlk midBlk newBlk hbr htr
          hold hnew hreach (Nat.zero_le _) (alignedAt_zero hbr htr)
          (by simpa only [Nat.add_zero] using hpcS) (hjEq ▸ hpcT')
          hhsS hhsT hcS hcT hregs'
    have hltLenT := blockPc_add_lt_lenT env hnew (by omega : j ≤ newBlk.instrs.val.length)
    have hrank : unboxRank env
        (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot env.entry v) (.floatBits bits))) s <
        unboxRank env t s := by
      unfold unboxRank
      rw [hpcT', hpcT]
      dsimp only
      omega
    exact UnboxRankedSite.box hplaced hd ha hread ⟨hframe', hrel.stack, hrel.proc⟩ hrank

/-! ### 3. Site Handler 2: `litShadow` -/

theorem unbox_site_litShadow (runtime : Runtime World) (env : UnboxEnv edit hpwf hsrc htgt)
    {s t : State World} (hrel : UnboxRel env s t)
    {b pos off : Nat} {oldBlk midBlk newBlk : ssa.SsaBlock}
    {hbr : ExactBlockRewrite edit.original.val_types.len edit.kinds edit.certain edit.shadow oldBlk midBlk}
    {htr : TerminatorRewrite edit.masks edit.shadow midBlk newBlk}
    {v raw : ssa.ValId} {bits : U64}
    (hold : edit.original.blocks.val[b]? = some oldBlk)
    (hnew : edit.remapped.val[b]? = some newBlk)
    (hreach : env.dom.reach b (pos + 1))
    (hpos : pos < oldBlk.instrs.val.length)
    (haligned : AlignedAt edit.original.val_types.len edit.kinds edit.certain edit.shadow
      oldBlk newBlk hbr.boxes.val (pos + 1) (off + 2))
    (hlitAt : newBlk.instrs.val[off + 1]? = some (.ConstFloatBits raw bits))
    (hknown : Known edit.certain v)
    (hnb : ∀ r0, edit.kinds.val[v.val]? ≠ some (.Box r0))
    (hsh : edit.shadow.val[v.val]? = some raw)
    (hpcS : s.frame.point = ⟨env.modAtom, CoreToFullSsa.blockPc edit.original env.base b + (pos + 1)⟩)
    (hpcT : t.frame.point = ⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base b + (off + 1)⟩)
    (hhsS : s.frame.handlers = []) (hhsT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none)
    (hregs : UnboxRegs env b (pos + 1) [] (some (v, raw, bits)) s.frame.regs t.frame.regs) :
    UnboxRankedSite runtime source target edit (UnboxRel env) (unboxRank env) s t := by
  have hoffLt : off + 1 < newBlk.instrs.val.length := (List.getElem?_eq_some_iff.mp hlitAt).1
  have hnewElem : newBlk.instrs.val[off + 1]'hoffLt = .ConstFloatBits raw bits :=
    Option.some.inj ((List.getElem?_eq_getElem hoffLt).symm.trans hlitAt)
  have hmodT : t.currentModule = env.modAtom := by
    change t.frame.point.modAtom = env.modAtom; rw [hpcT]
  have hcodeT : CoreToFullSsa.codeAt target t =
      CoreToFullSsa.instr env.after env.base env.entry
        (.ConstFloatBits raw bits) (CoreToFullSsa.programLink (funIndex := none) q) := by
    change CoreToFullSsa.codeAt target t =
      CoreToFullSsa.instr env.after env.base env.entryBlkS.params.val
        (.ConstFloatBits raw bits) (CoreToFullSsa.programLink (funIndex := none) q)
    rw [← env.entryParamsEq, ← hnewElem]
    exact Bsm.codeAt_instr_of_function env.info.funcT
      (fun off' hoff' => by rw [hmodT]; exact env.info.placedT off' hoff')
      env.entryT hnew hoffLt (by rw [hpcT])
  let hplaced : Unbox.InstructionAt q env.after target t (.ConstFloatBits raw bits) := {
    block := newBlk
    row := b
    position := off + 1
    base := env.base
    entry := env.entry
    blockAt := hnew
    instructionAt := hlitAt
    pc := by rw [hpcT]
    projection := hcodeT
  }
  obtain ⟨_, raw', hsh', _, _, hty⟩ := env.shadow_of_known_fresh hknown hnb
  cases Option.some.inj (hsh.symm.trans hsh')
  have hregs' := unboxRegs_finish_lit env hknown hnb hsh hregs
  have hpcT' : (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot env.entry raw)
      (.f64 (UInt64.ofNat bits.val)))).frame.point =
      ⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base b + (off + 2)⟩ := by
    simp only [State.advance, State.withRegs, State.atPc, hpcT, Nat.add_assoc]
  have hframe' : UnboxFrameRel env s.frame
      (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot env.entry raw)
        (.f64 (UInt64.ofNat bits.val)))).frame :=
    UnboxFrameRel.aligned b (pos + 1) (off + 2) oldBlk midBlk newBlk hbr htr
      hold hnew hreach (by omega) haligned hpcS hpcT' hhsS hhsT hcS hcT hregs'
  have hltLenT := blockPc_add_lt_lenT env hnew (by omega : off + 1 ≤ newBlk.instrs.val.length)
  have hrank : unboxRank env
      (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot env.entry raw)
        (.f64 (UInt64.ofNat bits.val)))) s <
      unboxRank env t s := by
    unfold unboxRank
    rw [hpcT', hpcT]
    dsimp only
    omega
  exact UnboxRankedSite.literal hplaced hty ⟨hframe', hrel.stack, hrel.proc⟩ hrank

/-! ### 4. Shared Call / Return / Export Helpers & Site Handler 3: `aligned` Instruction -/

/-- Entering the optimized function `fi` at PC `env.base` with `args.length ≤ env.entry.length`
lands in `UnboxFrameRel.aligned 0 0 0` (since entry block 0 has `boxes = []`). -/
theorem unbox_entry_fi_frame (env : UnboxEnv edit hpwf hsrc htgt)
    {args : List FullVal} (hlen : args.length ≤ env.entry.length) :
    UnboxFrameRel env
      ⟨⟨env.modAtom, env.base⟩, fun i => args[i]?, [], none⟩
      ⟨⟨env.modAtom, env.base⟩, fun i => args[i]?, [], none⟩ := by
  have hold0 : edit.original.blocks.val[0]? = some env.entryBlkS := by
    simpa [List.head?_eq_getElem?] using env.entryS
  have h0Lt : 0 < edit.original.blocks.val.length := (List.getElem?_eq_some_iff.mp hold0).1
  obtain ⟨old0, mid0, new0, hold0', _, hnew0, ⟨hbr0⟩, ⟨htr0⟩⟩ := env.block_layout_exact h0Lt
  cases Option.some.inj (hold0'.symm.trans hold0)
  have hboxesNil : hbr0.boxes.val = [] := by
    obtain ⟨old0', mid0', new0', hold0'', _, hnew0', ⟨hbr0'⟩, ⟨htr0'⟩⟩ :=
      edit.block_layout (by rw [env.hgBlocks]; exact h0Lt)
    rw [env.hgBlocks] at hold0''
    cases Option.some.inj (hold0''.symm.trans hold0)
    have h1 := (entry_block_unchanged edit hpwf hold0 hnew0' hbr0' htr0').1
    -- `hbr0.parameters` and `hbr0'.parameters` both run on `old0.params`, so same `boxes`
    have hnoPhi0 : ∀ (k : Nat) (src : ssa.ValId), env.entryBlkS.params.val[k]? = some src →
        ¬ IsPhi edit.original.val_types.len edit.kinds edit.certain src := by
      intro k src hsrc0 hphi0
      have hpos := (parameters_props hbr0'.parameters).2.1 k (List.getElem?_eq_some_iff.mp hsrc0).1
      obtain ⟨s', r', e', hs', _, hp'⟩ := hpos
      cases Option.some.inj (hs'.symm.trans hsrc0)
      cases hp' with
      | keep hnot => exact hnot hphi0
      | replace hphi' hsh' hd' ha' =>
        have hmem : ∀ {m : Nat} {ps : List ssa.ValId} {bs : List ssa.SsaInstr},
            Parameters edit.original.val_types.len edit.kinds edit.certain edit.shadow env.entryBlkS.params m ps bs →
            k < m → ∃ ins ∈ bs, ins = ins := by
          intro m ps bs hpar hkm
          induction hpar with
          | initial => omega
          | @append i ps' code s0 r0 em0 _ hs0 hp0 ih =>
            by_cases hki : k < i
            · obtain ⟨ins, hins, _⟩ := ih hki
              exact ⟨ins, List.mem_append_left _ hins, rfl⟩
            · have heq : k = i := by omega
              subst heq
              cases Option.some.inj (hs0.symm.trans hsrc0)
              cases hp0 with
              | keep hnot => exact False.elim (hnot hphi0)
              | replace _ _ _ _ => exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩
        obtain ⟨ins, hins, _⟩ := hmem hbr0'.parameters (List.getElem?_eq_some_iff.mp hsrc0).1
        rw [h1] at hins; cases hins
    have hboxes0 : ∀ {m : Nat} {ps : List ssa.ValId} {bs : List ssa.SsaInstr},
        Parameters edit.original.val_types.len edit.kinds edit.certain edit.shadow env.entryBlkS.params m ps bs →
        bs = [] := by
      intro m ps bs hpar
      induction hpar with
      | initial => rfl
      | @append i _ _ s0 _ _ _ hs0 hp0 ih =>
        cases hp0 with
        | keep => simpa using ih
        | replace hphi0 => exact False.elim (hnoPhi0 i s0 hs0 hphi0)
    exact hboxes0 hbr0.parameters
  have hal0 := alignedAt_zero hbr0 htr0
  rw [hboxesNil] at hal0
  have hpc0S : CoreToFullSsa.blockPc edit.original env.base 0 + 0 = env.base := by
    simp [CoreToFullSsa.blockPc]
  have hpc0T : CoreToFullSsa.blockPc env.after env.base 0 + 0 = env.base := by
    simp [CoreToFullSsa.blockPc]
  exact UnboxFrameRel.aligned 0 0 0 env.entryBlkS mid0 new0 hbr0 htr0 hold0 hnew0 env.dom.reach_entry
    (Nat.zero_le _) (by simpa [hboxesNil] using hal0) (by rw [hpc0S]) (by rw [hpc0T]) rfl rfl rfl rfl
    (unboxRegs_entry env hlen)

/-- Entering any external function point `(m, pcS)` / `(m, pcT)` related by `env.extLayout`
lands in `UnboxFrameRel.external`. -/
theorem unbox_entry_ext_frame (env : UnboxEnv edit hpwf hsrc htgt)
    {m pcS pcT : Nat} {args : List FullVal}
    (hpts : env.extLayout.points ⟨m, pcS⟩ ⟨m, pcT⟩) :
    UnboxFrameRel env
      ⟨⟨m, pcS⟩, fun i => args[i]?, [], none⟩
      ⟨⟨m, pcT⟩, fun i => args[i]?, [], none⟩ :=
  UnboxFrameRel.external ⟨hpts, fun _ _ h => by cases Option.some.inj h; rfl, rfl, rfl, rfl, rfl⟩

/-- Calling a local target `(m, pcS)` / `(m, pcT)` classified by `Bsm.HoistCallTargetRel`. -/
theorem unbox_callee_frame (env : UnboxEnv edit hpwf hsrc htgt)
    {m pcS pcT : Nat} {args : List FullVal}
    (hrel : Bsm.HoistCallTargetRel env.modAtom env.base env.base env.lenS env.lenT env.entry.length
      m pcS pcT args.length) :
    UnboxFrameRel env
      ⟨⟨m, pcS⟩, fun i => args[i]?, [], none⟩
      ⟨⟨m, pcT⟩, fun i => args[i]?, [], none⟩ := by
  rcases hrel with ⟨rfl, rfl, rfl, hlen⟩ | hpts
  · exact unbox_entry_fi_frame env hlen
  · exact unbox_entry_ext_frame env hpts

/-- Helper: `RegFile.writeMany` on plain non-`Known` slots advances `UnboxRegs` from `(b, pos)` to `(b, pos + 1)`. -/
theorem writeMany_plain (env : UnboxEnv edit hpwf hsrc htgt)
    {b pos : Nat} {oldBlk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    {ds : List ssa.ValId} {vals : List FullVal} {regS regT outT : RegFile}
    (hold : edit.original.blocks.val[b]? = some oldBlk)
    (hins : oldBlk.instrs.val[pos]? = some ins)
    (hreach : env.dom.reach b pos)
    (hdsEq : ds = verifierDestinations ins)
    (hr : UnboxRegs env b pos [] none regS regT)
    (hpl : ∀ d ∈ ds, d.val < edit.original.val_types.val.length ∧ ¬ Known edit.certain d)
    (hb : regT.writeMany (ds.map (CoreToFullSsa.slot env.entry)) vals = some outT) :
    ∃ outS, regS.writeMany (ds.map (CoreToFullSsa.slot env.entry)) vals = some outS ∧
      UnboxRegs env b (pos + 1) [] none outS outT := by
  have hEq : ∀ (ks : List Nat) (vs : List FullVal) (r : RegFile),
      ks.length = vs.length → r.writeMany ks vs = some (writeArguments r (ks.zip vs)) := by
    intro ks
    induction ks with
    | nil => intro vs r hlen; cases vs <;> simp_all [RegFile.writeMany, writeArguments]
    | cons k rest ih =>
      intro vs r hlen
      cases vs with
      | nil => simp at hlen
      | cons v vs' =>
        simp only [RegFile.writeMany, List.zip_cons_cons, writeArguments]
        exact ih vs' (r.write k v) (by simpa using hlen)
  have hlen : (ds.map (CoreToFullSsa.slot env.entry)).length = vals.length := by
    have haux : ∀ (ks : List Nat) (vs : List FullVal) (r o : RegFile),
        r.writeMany ks vs = some o → ks.length = vs.length := by
      intro ks
      induction ks with
      | nil => intro vs r o h; cases vs <;> simp_all [RegFile.writeMany]
      | cons k rest ih =>
        intro vs r o h; cases vs with
        | nil => simp [RegFile.writeMany] at h
        | cons v vs' => simp [RegFile.writeMany] at h; simpa using ih vs' (r.write k v) o h
    exact haux _ _ _ _ hb
  have houtT : outT = writeArguments regT ((ds.map (CoreToFullSsa.slot env.entry)).zip vals) :=
    Option.some.inj (hb.symm.trans (hEq _ _ regT hlen))
  subst houtT
  exact ⟨writeArguments regS ((ds.map (CoreToFullSsa.slot env.entry)).zip vals),
    hEq _ _ regS hlen,
    unboxRegs_write_plain_list env hr hold hins hreach hdsEq hpl⟩

/-- Helper: `RegFile.writeMany` on equal register files produces equal register files. -/
theorem writeMany_eq {ds : List Nat} {vals : List FullVal} {regS regT outT : RegFile}
    (hreq : ∀ r, regS r = regT r)
    (hb : regT.writeMany ds vals = some outT) :
    ∃ outS, regS.writeMany ds vals = some outS ∧ ∀ r, outS r = outT r := by
  induction ds generalizing vals regS regT with
  | nil =>
    cases vals with
    | nil => cases hb; exact ⟨regS, rfl, hreq⟩
    | cons _ _ => simp [RegFile.writeMany] at hb
  | cons d ds' ih =>
    cases vals with
    | nil => simp [RegFile.writeMany] at hb
    | cons v vs' =>
      simp only [RegFile.writeMany] at hb ⊢
      exact ih (fun r => by unfold RegFile.write; by_cases h : d = r <;> simp [h, hreq r]) hb

/-- Unified `returnValues` step (with optional prepended trace) for both in-`fi` and external callers. -/
theorem unbox_returnValues_step (runtime : Runtime World) (env : UnboxEnv edit hpwf hsrc htgt)
    {s t s1 t1 : State World} (hrel : UnboxRel env s1 t1) {preTr : Trace} {vals : List FullVal}
    (hS : FullSsa.step runtime source s = (returnValues s1 vals).prepend preTr)
    (hT : FullSsa.step runtime target t = (returnValues t1 vals).prepend preTr) :
    UnboxRankedSite runtime source target edit (UnboxRel env) (unboxRank env) s t := by
  cases s1 with
  | mk fS stkS pS =>
  cases t1 with
  | mk fT stkT pT =>
  rcases hrel with ⟨_, hstack, hproc⟩
  dsimp only at hstack hproc
  cases hstack with
  | nil =>
    cases vals with
    | nil =>
      simp only [returnValues, TracedStep.prepend] at hT
      exact retained_stuck runtime env hT
    | cons v rest =>
      cases rest with
      | cons _ _ =>
        simp only [returnValues, TracedStep.prepend] at hT
        exact retained_stuck runtime env hT
      | nil =>
        simp only [returnValues, TracedStep.prepend] at hS hT
        exact retained_done runtime env hS hT rfl
  | @cons cS cT rS rT hhead htail =>
    cases hhead with
    | external hc =>
      have hdstsEq : cS.workerDsts.getD [cS.dst] = cT.workerDsts.getD [cT.dst] := by
        have h1 := hc.destinations
        generalize cS.workerDsts.getD [cS.dst] = lS at h1 ⊢
        generalize cT.workerDsts.getD [cT.dst] = lT at h1 ⊢
        induction h1 with
        | nil => rfl
        | cons ha _ ih => exact congrArg₂ List.cons (Option.some.inj ha) ih
      cases hwrT : cT.frame.regs.writeMany (cT.workerDsts.getD [cT.dst]) vals with
      | none =>
        simp only [returnValues, hwrT, TracedStep.prepend] at hT
        exact retained_stuck runtime env hT
      | some rT' =>
        obtain ⟨rS', hwrS, hrEq'⟩ := writeMany_eq (fun r => hc.frame.regs r r rfl) hwrT
        simp only [returnValues, hwrT, TracedStep.prepend] at hT
        simp only [returnValues, hdstsEq, hwrS, hproc, TracedStep.prepend] at hS
        refine retained_step_one runtime env hS hT rfl ⟨?_, htail, rfl⟩
        exact UnboxFrameRel.external ⟨hc.frame.location,
          fun r1 r2 hr => by cases Option.some.inj hr; exact hrEq' r1,
          hc.frame.sourceHandlers, hc.frame.targetHandlers,
          hc.frame.sourceCaught, hc.frame.targetCaught⟩
    | inFi b pos oldBlk ins ds hold hins hreach hdsEq hmk hregsC hdstEq hwdEq hdstsMap hdsPlain =>
      have hdstsEq : cT.workerDsts.getD [cT.dst] = ds.map (CoreToFullSsa.slot env.entry) := by
        rw [← hdstEq, ← hwdEq, hdstsMap]
      cases hwrT : cT.frame.regs.writeMany (cT.workerDsts.getD [cT.dst]) vals with
      | none =>
        simp only [returnValues, hwrT, TracedStep.prepend] at hT
        exact retained_stuck runtime env hT
      | some rT' =>
        obtain ⟨rS', hwrS, hregs'⟩ :=
          writeMany_plain env hold hins hreach hdsEq hregsC hdsPlain (hdstsEq ▸ hwrT)
        simp only [returnValues, hwrT, TracedStep.prepend] at hT
        simp only [returnValues, hdstsMap, hwrS, hproc, TracedStep.prepend] at hS
        exact retained_step_one runtime env hS hT rfl ⟨hmk rS' rT' hregs', htail, rfl⟩

/-- Entering a function (`enterCall`) on both sides, at points whose fresh frames are related:
one related step, whatever the mode (the continuation of a non-tail call is related by `hcont`). -/
theorem unbox_enterCall_step (runtime : Runtime World) (env : UnboxEnv edit hpwf hsrc htgt)
    {s t s1 t1 : State World} (hrel : UnboxRel env s1 t1)
    {preTr : Trace} {pS pT : Point} {args : List FullVal} {mode : CallMode}
    (hcont : match mode with
      | .tail => True
      | .keep d => UnboxContRel env ⟨s1.advance.frame, d, none, none⟩ ⟨t1.advance.frame, d, none, none⟩
      | .keepMany ds => UnboxContRel env ⟨s1.advance.frame, 0, some ds, none⟩ ⟨t1.advance.frame, 0, some ds, none⟩)
    (hS : FullSsa.step runtime source s = (enterCall s1 pS args mode).prepend preTr)
    (hT : FullSsa.step runtime target t = (enterCall t1 pT args mode).prepend preTr)
    (hfn : UnboxFrameRel env ⟨pS, fun i => args[i]?, [], none⟩ ⟨pT, fun i => args[i]?, [], none⟩) :
    UnboxRankedSite runtime source target edit (UnboxRel env) (unboxRank env) s t := by
  cases mode with
  | tail =>
    simp only [enterCall, TracedStep.prepend, hrel.proc] at hS hT
    exact retained_step_one runtime env hS hT rfl ⟨hfn, hrel.stack, rfl⟩
  | keep d =>
    simp only [enterCall, TracedStep.prepend, hrel.proc] at hS hT
    exact retained_step_one runtime env hS hT rfl ⟨hfn, .cons hcont hrel.stack, rfl⟩
  | keepMany ds =>
    simp only [enterCall, TracedStep.prepend, hrel.proc] at hS hT
    exact retained_step_one runtime env hS hT rfl ⟨hfn, .cons hcont hrel.stack, rfl⟩

/-- The non-apply part of `unbox_invokeExport_step`: a call through the export table (`invokeResolved`) for
any key and any state the relation holds at (the apply branch resolves a key after charging).
-/
theorem unbox_invokeResolved_step (runtime : Runtime World) (env : UnboxEnv edit hpwf hsrc htgt)
    {s t s1 t1 : State World} (hrel : UnboxRel env s1 t1)
    {preTr : Trace} {m n : Nat} {args : List FullVal} {mode : CallMode}
    (hmodEq : s1.currentModule = t1.currentModule)
    (hcont : match mode with
      | .tail => True
      | .keep d => UnboxContRel env ⟨s1.advance.frame, d, none, none⟩ ⟨t1.advance.frame, d, none, none⟩
      | .keepMany ds => UnboxContRel env ⟨s1.advance.frame, 0, some ds, none⟩ ⟨t1.advance.frame, 0, some ds, none⟩)
    (hS : FullSsa.step runtime source s = (invokeResolved runtime source.exports s1 m n args mode).prepend preTr)
    (hT : FullSsa.step runtime target t = (invokeResolved runtime target.exports t1 m n args mode).prepend preTr)
    (hret : ∀ val,
      match mode with
      | .tail => True
      | .keep d => UnboxFrameRel env
          (s1.advance.withRegs (s1.frame.regs.write d val)).frame
          (t1.advance.withRegs (t1.frame.regs.write d val)).frame
      | .keepMany [d] => UnboxFrameRel env
          (s1.advance.withRegs (s1.frame.regs.write d val)).frame
          (t1.advance.withRegs (t1.frame.regs.write d val)).frame
      | .keepMany _ => True) :
    UnboxRankedSite runtime source target edit (UnboxRel env) (unboxRank env) s t := by
  have hentryLenEq : edit.original.param_types.val.length = env.entry.length :=
    hpwf.entryParamLenEq edit.original env.entryBlkS edit.originalAt
      (by simpa [List.head?_eq_getElem?] using env.entryS)
  have hcallFn (pcS pcT : Nat)
      (hS' : FullSsa.step runtime source s = (enterCall s1 ⟨m, pcS⟩ args mode).prepend preTr)
      (hT' : FullSsa.step runtime target t = (enterCall t1 ⟨m, pcT⟩ args mode).prepend preTr)
      (hfn : UnboxFrameRel env ⟨⟨m, pcS⟩, fun i => args[i]?, [], none⟩
                               ⟨⟨m, pcT⟩, fun i => args[i]?, [], none⟩) :
      UnboxRankedSite runtime source target edit (UnboxRel env) (unboxRank env) s t := by
    cases mode with
    | tail =>
      simp only [enterCall, TracedStep.prepend, hrel.proc] at hS' hT'
      exact retained_step_one runtime env hS' hT' rfl ⟨hfn, hrel.stack, rfl⟩
    | keep d =>
      simp only [enterCall, TracedStep.prepend, hrel.proc] at hS' hT'
      exact retained_step_one runtime env hS' hT' rfl ⟨hfn, .cons hcont hrel.stack, rfl⟩
    | keepMany ds =>
      simp only [enterCall, TracedStep.prepend, hrel.proc] at hS' hT'
      exact retained_step_one runtime env hS' hT' rfl ⟨hfn, .cons hcont hrel.stack, rfl⟩
  have hundefStep
      (hS' : FullSsa.step runtime source s = (s1.raise ⟨.error, .atom atomUndef, .nil⟩).prepend preTr)
      (hT' : FullSsa.step runtime target t = (t1.raise ⟨.error, .atom atomUndef, .nil⟩).prepend preTr) :
      UnboxRankedSite runtime source target edit (UnboxRel env) (unboxRank env) s t := by
    have ⟨hhS, hhT⟩ := unboxFrameRel_handlers env hrel.frame
    have ⟨hsS, hsT⟩ := unboxStack_handlers env hrel.stack
    rw [raise_eq_done hhS hsS] at hS'
    rw [raise_eq_done hhT hsT] at hT'
    simp only [TracedStep.prepend] at hS' hT'
    exact retained_done runtime env hS' hT' rfl
  cases heid : (CoreToFullSsa.programLink (funIndex := none) p).exportId m n args.length with
  | none =>
    obtain ⟨hsrcExp, htgtExp⟩ := env.info.exportsEqExternal m n args.length heid
    cases hexp : external m n args.length with
    | undefined =>
      exact hundefStep
        (by simpa [invokeResolved, hsrcExp, hexp] using hS)
        (by simpa [invokeResolved, htgtExp, hexp] using hT)
    | function pc =>
      have hneMod : m ≠ env.modAtom := fun hm => by
        subst hm; exact hpwf.externalNoMod edit.original edit.originalAt n args.length pc hexp
      exact hcallFn pc pc
        (by simpa [invokeResolved, hsrcExp, hexp] using hS)
        (by simpa [invokeResolved, htgtExp, hexp] using hT)
        (unbox_entry_ext_frame env ⟨rfl, Or.inl ⟨hneMod, rfl⟩⟩)
    | builtin =>
      simp only [invokeResolved, hsrcExp, hexp, hrel.proc, hmodEq] at hS
      simp only [invokeResolved, htgtExp, hexp] at hT
      rcases hcall : runtime.callBif t1.process t1.currentModule m n args with ⟨outcome, proc', ev⟩
      rw [hcall] at hS hT
      dsimp only at hS hT
      cases outcome with
      | raised exc =>
        have ⟨hhS, hhT⟩ := unboxFrameRel_handlers env hrel.frame
        have ⟨hsS, hsT⟩ := unboxStack_handlers env hrel.stack
        have hS' : FullSsa.step runtime source s =
            TracedStep.done (preTr ++ (ev ++ [.evExit exc])) (.exited exc) := by
          have hr := raise_eq_done (s := { s1 with process := proc' }) (exc := exc) hhS hsS
          simpa [hr, TracedStep.prepend, List.append_assoc] using hS
        have hT' : FullSsa.step runtime target t =
            TracedStep.done (preTr ++ (ev ++ [.evExit exc])) (.exited exc) := by
          have hr := raise_eq_done (s := { t1 with process := proc' }) (exc := exc) hhT hsT
          simpa [hr, TracedStep.prepend, List.append_assoc] using hT
        exact retained_done runtime env hS' hT' rfl
      | returned val =>
        cases mode with
        | tail =>
          have hrel' : UnboxRel env { s1 with process := proc' } { t1 with process := proc' } :=
            ⟨hrel.frame, hrel.stack, rfl⟩
          have hpreCompose : ∀ (st : TracedStep (State World)),
              (st.prepend ev).prepend preTr = st.prepend (preTr ++ ev) := by
            intro st; cases st <;> simp [TracedStep.prepend, List.append_assoc]
          rw [hpreCompose] at hS hT
          exact unbox_returnValues_step runtime env hrel' (preTr := preTr ++ ev) (vals := [val]) hS hT
        | keep d =>
          simp only [TracedStep.prepend] at hS hT
          exact retained_step_one runtime env hS hT rfl ⟨hret val, hrel.stack, rfl⟩
        | keepMany ds =>
          cases ds with
          | nil =>
            simp only [TracedStep.prepend] at hT
            exact retained_stuck runtime env hT
          | cons d rest =>
            cases rest with
            | cons _ _ =>
              simp only [TracedStep.prepend] at hT
              exact retained_stuck runtime env hT
            | nil =>
              simp only [TracedStep.prepend] at hS hT
              exact retained_step_one runtime env hS hT rfl ⟨hret val, hrel.stack, rfl⟩
  | some id =>
    obtain ⟨⟨hnbS, _⟩, hundef, hfnS, _⟩ := env.info.exportsInternal m n args.length id heid
    cases hsrcE : source.exports m n args.length with
    | builtin => exact absurd hsrcE hnbS
    | undefined =>
      have htgtE : target.exports m n args.length = .undefined := hundef.mp hsrcE
      exact hundefStep
        (by simpa [invokeResolved, hsrcE] using hS)
        (by simpa [invokeResolved, htgtE] using hT)
    | function sp =>
      obtain ⟨tp, htgtE, hrelPc⟩ := hfnS sp hsrcE
      rcases hrelPc with ⟨rfl, rfl, rfl, hfi⟩ | ⟨hdisj, rfl⟩
      · have hlen := le_of_eq ((hpwf.exportArityFi _ n args.length id heid hfi edit.original edit.originalAt).trans hentryLenEq)
        exact hcallFn env.base env.base
          (by simpa [invokeResolved, hsrcE] using hS)
          (by simpa [invokeResolved, htgtE] using hT)
          (unbox_entry_fi_frame env hlen)
      · have hpts := Bsm.hoistExtRelocation_points_reloc
          (modAtom := env.modAtom) (baseBefore := env.base) (baseAfter := env.base)
          (lenBefore := env.lenS) (lenAfter := env.lenT) m sp hdisj
        exact hcallFn sp _
          (by simpa [invokeResolved, hsrcE] using hS)
          (by simpa [invokeResolved, htgtE] using hT)
          (unbox_entry_ext_frame env (by simpa only [UnboxEnv.extLayout, Bsm.hoistRelocPc] using hpts))

/-- Unified `invokeExport` step (with optional prepended trace and post-charge state)
for both in-`fi` and external callers. -/
theorem unbox_invokeExport_step (runtime : Runtime World) (env : UnboxEnv edit hpwf hsrc htgt)
    {s t s1 t1 : State World} (hrel : UnboxRel env s1 t1)
    {preTr : Trace} {m n : Nat} {args : List FullVal} {mode : CallMode}
    (hmodEq : s1.currentModule = t1.currentModule)
    (hS : FullSsa.step runtime source s = (invokeExport runtime source.exports source.funs s1 m n args mode).prepend preTr)
    (hT : FullSsa.step runtime target t = (invokeExport runtime target.exports target.funs t1 m n args mode).prepend preTr)
    (hcont : match mode with
      | .tail => True
      | .keep d => UnboxContRel env ⟨s1.advance.frame, d, none, none⟩ ⟨t1.advance.frame, d, none, none⟩
      | .keepMany ds => UnboxContRel env ⟨s1.advance.frame, 0, some ds, none⟩ ⟨t1.advance.frame, 0, some ds, none⟩)
    (hret : ∀ val,
      match mode with
      | .tail => True
      | .keep d => UnboxFrameRel env
          (s1.advance.withRegs (s1.frame.regs.write d val)).frame
          (t1.advance.withRegs (t1.frame.regs.write d val)).frame
      | .keepMany [d] => UnboxFrameRel env
          (s1.advance.withRegs (s1.frame.regs.write d val)).frame
          (t1.advance.withRegs (t1.frame.regs.write d val)).frame
      | .keepMany _ => True) :
    UnboxRankedSite runtime source target edit (UnboxRel env) (unboxRank env) s t := by
  have hentryLenEq : edit.original.param_types.val.length = env.entry.length :=
    hpwf.entryParamLenEq edit.original env.entryBlkS edit.originalAt
      (by simpa [List.head?_eq_getElem?] using env.entryS)
  cases hApply : runtime.isApply m n args.length with
  | false =>
    rw [invokeExport_of_not_apply _ _ _ _ _ hApply] at hS hT
    exact unbox_invokeResolved_step runtime env hrel hmodEq (by cases mode <;> exact hcont) hS hT hret
  | true =>
    rw [invokeExport_of_apply _ _ _ _ _ hApply] at hS hT
    have hpreC : ∀ (tr1 tr2 : Trace) (st : TracedStep (State World)),
        (st.prepend tr2).prepend tr1 = st.prepend (tr1 ++ tr2) := by
      intro tr1 tr2 st; cases st <;> simp [TracedStep.prepend, List.append_assoc]
    have hch : ∀ cost, (s1.charge runtime cost).1 = (t1.charge runtime cost).1 := by
      intro cost; simp [State.charge, hrel.proc]
    have hrelC : ∀ cost, UnboxRel env (s1.charge runtime cost).2 (t1.charge runtime cost).2 :=
      fun cost => ⟨hrel.frame, hrel.stack, by simp [State.charge, hrel.proc]⟩
    have ⟨hhS, hhT⟩ := unboxFrameRel_handlers env hrel.frame
    have ⟨hsS, hsT⟩ := unboxStack_handlers env hrel.stack
    cases hu : unwrapApply runtime m n args with
    | call m' f' xs evs cost =>
      rw [hu] at hS hT
      dsimp only at hS hT
      rw [hpreC, hpreC] at hS hT
      rw [← hch cost] at hT
      exact unbox_invokeResolved_step runtime env (s1 := (s1.charge runtime cost).2) (t1 := (t1.charge runtime cost).2)
        (hrelC cost) hmodEq (by cases mode <;> exact hcont) hS hT hret
    | raise exc evs cost =>
      rw [hu] at hS hT
      dsimp only at hS hT
      rw [raise_eq_done (s := (s1.charge runtime cost).2) hhS hsS] at hS
      rw [raise_eq_done (s := (t1.charge runtime cost).2) hhT hsT] at hT
      rw [← hch cost] at hT
      simp only [TracedStep.prepend] at hS hT
      exact retained_done runtime env hS hT rfl
    | localFun funVal m' index arity captures xs evs cost =>
      rw [hu] at hS hT
      dsimp only at hS hT
      rw [hpreC, hpreC] at hS hT
      rw [← hch cost] at hT
      unfold enterLocalFun at hS hT
      by_cases har : xs.length ≠ arity
      · rw [if_pos har] at hS hT
        rw [raise_eq_done (s := (s1.charge runtime cost).2) hhS hsS] at hS
        rw [raise_eq_done (s := (t1.charge runtime cost).2) hhT hsT] at hT
        simp only [TracedStep.prepend] at hS hT
        exact retained_done runtime env hS hT rfl
      · rw [if_neg har] at hS hT
        cases hft : target.funs m' index with
        | none =>
          have hfsNone : source.funs m' index = none := by
            cases found : source.funs m' index with
            | none => rfl
            | some se =>
              obtain ⟨te, hte, _⟩ := env.info.funsRelS m' index se found
              rw [hft] at hte
              cases hte
          simp only [hft] at hT
          simp only [hfsNone] at hS
          rw [raise_eq_done (s := (s1.charge runtime cost).2) hhS hsS] at hS
          rw [raise_eq_done (s := (t1.charge runtime cost).2) hhT hsT] at hT
          simp only [TracedStep.prepend] at hS hT
          exact retained_done runtime env hS hT rfl
        | some te =>
          obtain ⟨se, hfs, hsig, hrelPc⟩ := env.info.funsRelT m' index te hft
          simp only [hfs, hsig] at hS
          simp only [hft] at hT
          by_cases hsigOk : te.signature = ⟨arity, captures.length⟩
          · simp only [hsigOk, ↓reduceIte] at hS hT
            have hlenApp : (xs ++ captures).length = te.signature.arity + te.signature.captures := by
              have haEq : xs.length = arity := Classical.not_not.mp har
              rw [List.length_append, haEq, hsigOk]
            have hfnFrame : UnboxFrameRel env
                ⟨⟨m', se.pc⟩, fun i => (xs ++ captures)[i]?, [], none⟩
                ⟨⟨m', te.pc⟩, fun i => (xs ++ captures)[i]?, [], none⟩ := by
              rcases hrelPc with ⟨rfl, hpcSe, hpcTe, _, hsum⟩ | ⟨hdisj, hpcTe⟩
              · rw [hpcSe, hpcTe]
                exact unbox_entry_fi_frame env (le_of_eq (hlenApp.trans (hsum.trans hentryLenEq)))
              · have hpts := Bsm.hoistExtRelocation_points_reloc
                  (modAtom := env.modAtom) (baseBefore := env.base) (baseAfter := env.base)
                  (lenBefore := env.lenS) (lenAfter := env.lenT) m' se.pc hdisj
                exact unbox_entry_ext_frame env (by simpa only [UnboxEnv.extLayout, Bsm.hoistRelocPc, ← hpcTe] using hpts)
            exact unbox_enterCall_step runtime env (hrelC cost) (by cases mode <;> exact hcont) hS hT hfnFrame
          · simp only [hsigOk, ↓reduceIte] at hS hT
            rw [raise_eq_done (s := (s1.charge runtime cost).2) hhS hsS] at hS
            rw [raise_eq_done (s := (t1.charge runtime cost).2) hhT hsT] at hT
            simp only [TracedStep.prepend] at hS hT
            exact retained_done runtime env hS hT rfl

/-- Any destination `d ∈ verifierDestinations ins` of a `copied` instruction in `orig`
(whose `opt.ir.instr_defs` succeeds) is in bounds and is either NOT `Known edit.certain`
or is a single-destination `.FloatBox` instruction with `kinds[d] = some (.Box raw)`. -/
theorem copied_dests_not_known (env : UnboxEnv edit hpwf hsrc htgt)
    {b pos : Nat} {oldBlk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    (hold : edit.original.blocks.val[b]? = some oldBlk)
    (hins : oldBlk.instrs.val[pos]? = some ins)
    {vals : alloc.vec.Vec ssa.ValId}
    (hdefsRun : opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok vals)
    (hnot : ∀ defs result bits,
      opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok defs →
      defs.len = 1#usize → defs.val[0]? = some result →
      UScalar.cast .Usize result < edit.original.val_types.len →
      opt.util.BitSet.contains edit.certain (UScalar.cast .Usize result) = ok true →
      edit.kinds.val[result.val]? = some (.Lit bits) → False) :
    ∀ d ∈ verifierDestinations ins,
      d.val < edit.original.val_types.val.length ∧
      (¬ Known edit.certain d ∨
        ∃ raw dsts args, ins = .Prim dsts .FloatBox args none ∧
          dsts.val = [d] ∧ args.val = [raw] ∧ edit.kinds.val[d.val]? = some (.Box raw)) := by
  intro d hd
  have hdMemBlock : d ∈ verifierBlockDefinitions oldBlk :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨ins, List.mem_of_getElem? hins, hd⟩)
  have hdLt : d.val < edit.original.val_types.val.length :=
    hpwf.defsInBounds edit.original edit.originalAt d
      (List.mem_flatMap.mpr ⟨oldBlk, List.mem_of_getElem? hold, hdMemBlock⟩)
  refine ⟨hdLt, ?_⟩
  by_cases hknown : Known edit.certain d
  · right
    have hbmem : bmem edit.certain d.val = true := by
      have h := hknown; unfold Known at h; rw [contains_eq, cast_usize] at h
      exact Result.ok_injective h
    obtain ⟨_, knd, hkndAt, hneNo⟩ := classification_known_props env.cls d.val hbmem
    have horig := env.cls.origin d.val knd hkndAt
    have hdefsEq : env.cls.defs = edit.defs :=
      Result.ok_injective (env.cls.defined.symm.trans edit.definitions)
    have hpd := production_definitions (hpwf.defsUnique edit.original edit.originalAt)
      (hpwf.defsInBounds edit.original edit.originalAt) edit.definitions
    have hbLt : b < 2 ^ 32 := by
      have := (List.getElem?_eq_some_iff.mp hold).1
      have := hpwf.blocksBound edit.original edit.originalAt; omega
    have hposLt : pos < 2 ^ 32 := by
      have := (List.getElem?_eq_some_iff.mp hins).1
      have := hpwf.instrsBound edit.original edit.originalAt oldBlk (List.mem_of_getElem? hold); omega
    let bU : U32 := ⟨BitVec.ofNat 32 b⟩
    let posU : U32 := ⟨BitVec.ofNat 32 pos⟩
    have hbU : bU.val = b := by change (BitVec.ofNat 32 b).toNat = b; simp; omega
    have hposU : posU.val = pos := by change (BitVec.ofNat 32 pos).toNat = pos; simp; omega
    have hdVals : d ∈ vals.val := by rwa [production_destinations hdefsRun]
    have hdefExact : edit.defs.val[d.val]? = some (.Instr bU posU) :=
      hpd.instr (row := bU) (index := posU) (hbU ▸ hold) (hposU ▸ hins) hdefsRun hdVals
    cases horig with
    | no => exact False.elim (hneNo rfl)
    | @parameter _ _ _ _ hdefAt _ _ _ _ =>
      rw [hdefsEq] at hdefAt
      have heq := Option.some.inj (hdefAt.symm.trans hdefExact)
      cases heq
    | @instruction blkIdx insIdx blk' ins' _ _ hdefAt hblk' hins' hio =>
      rw [hdefsEq] at hdefAt
      have heq := Option.some.inj (hdefAt.symm.trans hdefExact)
      have hblkEq : blkIdx = bU := by injection heq
      have hinsIdxEq : insIdx = posU := by injection heq
      subst hblkEq; subst hinsIdxEq
      rw [hbU] at hblk'; cases Option.some.inj (hblk'.symm.trans hold)
      rw [hposU] at hins'; cases Option.some.inj (hins'.symm.trans hins)
      cases hio with
      | no => exact False.elim (hneNo rfl)
      | @box dsts args raw hlenD hlenA h0A =>
        have hdsLen : dsts.val.length = 1 := by
          have := congrArg UScalar.val hlenD; simpa using this
        have hasLen : args.val.length = 1 := by
          have := congrArg UScalar.val hlenA; simpa using this
        cases hdvs : dsts.val with
        | nil => simp [hdvs] at hdsLen
        | cons d0 drest =>
          cases drest with
          | cons _ _ => simp [hdvs] at hdsLen
          | nil =>
            cases havs : args.val with
            | nil => simp [havs] at hasLen
            | cons a0 arest =>
              cases arest with
              | cons _ _ => simp [havs] at hasLen
              | nil =>
                rw [havs] at h0A
                simp only [List.getElem?_cons_zero, Option.some.injEq] at h0A
                subst h0A
                simp only [verifierDestinations, hdvs, List.mem_singleton] at hd
                subst hd
                exact ⟨a0, dsts, args, rfl, hdvs, havs, hkndAt⟩
      | bits dst bits =>
        have hvalsEq : vals.val = [dst] := production_destinations hdefsRun
        rw [hvalsEq] at hdVals
        cases List.mem_singleton.mp hdVals
        have hlen1 : vals.len = 1#usize := UScalar.eq_of_val_eq (by simp [hvalsEq])
        have h0 : vals.val[0]? = some d := by simp [hvalsEq]
        have hdLtU : UScalar.cast .Usize d < edit.original.val_types.len := by
          simp only [UScalar.lt_equiv, cast_usize, alloc.vec.Vec.len_val]; exact hdLt
        exact False.elim (hnot vals d bits hdefsRun hlen1 h0 hdLtU hknown hkndAt)
      | @literal dst litId bits _ =>
        have hvalsEq : vals.val = [dst] := production_destinations hdefsRun
        rw [hvalsEq] at hdVals
        cases List.mem_singleton.mp hdVals
        have hlen1 : vals.len = 1#usize := UScalar.eq_of_val_eq (by simp [hvalsEq])
        have h0 : vals.val[0]? = some d := by simp [hvalsEq]
        have hdLtU : UScalar.cast .Usize d < edit.original.val_types.len := by
          simp only [UScalar.lt_equiv, cast_usize, alloc.vec.Vec.len_val]; exact hdLt
        exact False.elim (hnot vals d bits hdefsRun hlen1 h0 hdLtU hknown hkndAt)
  · exact Or.inl hknown

end Sites

end BeamcProofs.Opt.Extracted.Unbox


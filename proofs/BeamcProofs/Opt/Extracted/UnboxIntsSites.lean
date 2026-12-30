/-
  Front A-23: Concrete Zero-Callback Bridge for `opt.unbox.unbox_ints` on `CoreToFullSsa.program`

  Part 3 (`UnboxIntsSites.lean`):
  - `IntRankedStep`: unified ranked-step certificate (`stuck`, `done`, `stepOne`, `targetSilent`),
    giving both `MatchStep` (for `IntegerSite.retained`) and `PairedStepProgress` (for `InfiniteTraceRefinesAt`).
  - Shared helpers: `unboxIntsRegs_write_plain_list`, `unboxInts_callee_rel_fi`,
    `unboxInts_entry_fi_frame`, `unboxInts_entry_ext_frame`, `unboxInts_callee_frame`,
    `unboxIntsStack_handlers`, `unboxInts_return_step`, `unboxInts_invokeExport_step`,
    `unboxInts_parameterless_block_frame`.
  - Site Handlers 1–4a: `boxPrologue`, `constShadow`, `arithBox`, `aligned_instr`.
-/
import BeamcProofs.Opt.Extracted.UnboxIntsBridge
import BeamcProofs.Opt.Extracted.UnboxFloatsComplete
import BeamcProofs.Opt.Extracted.UnboxScalarRefinement

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize)
open ProgramSimulation ForwardRewrite LiftCfgSimulation
open InstDceFull (readArguments writeArguments)
open FullPassSound.Dce (production_definitions)
open FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open FullPassSound.ExtractedPassFullTrace
open BeamcProofs.Opt.Extracted.Unbox (allInstrOperands allTermOperands list_mapM_length_u
  blockPc_backedge_iff function_arr_size raise_eq_done)
open UnboxIntsEnv (intTargetOffset intTargetOffset_zero intTargetOffset_succ intTargetOffset_end intTargetOffset_getElem)

/-! ### 1. Unified Ranked Step Certificate (`IntRankedStep`) -/

/-- A ranked single-step match between `FullSsa.step runtime source s` and
`FullSsa.step runtime target t`: covers stuck, done, 1-for-1 step, and target-only
rank-decreasing silent step. Directly produces both `MatchStep` (for `IntegerLink`)
and `PairedStepProgress` (for `InfiniteTraceRefinesAt`). -/
structure IntRankedStep {World : Type} (runtime : Runtime World) (source target : Program)
    (related : State World → State World → Prop)
    (rank : State World → State World → Nat) (s t : State World) : Prop where
  matched : MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t)
  progress : ∀ {output t'}, FullSsa.step runtime target t = .next output t' →
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      related s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents output ∧
      (n = 0 → rank t' s' < rank t s)

section Sites

variable {World : Type}
  {p q : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts} {count : U32}
  {external : Exports} {source target : Program}
  {edit : IntRewrite p q fi facts updated count}
  {hpwf : UnboxIntsProgramCoreWf p fi facts external}
  {hsrc : CoreToFullSsa.program (funIndex := none) p external = some source}
  {htgt : CoreToFullSsa.program (funIndex := none) q external = some target}

theorem intStep_stuck (runtime : Runtime World) (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {s t : State World} (hstuck : FullSsa.step runtime target t = .stuck) :
    IntRankedStep runtime source target (env.UnboxIntsRel runtime) (env.unboxIntsRank) s t :=
  ⟨by rw [hstuck]; trivial, fun hstep => by rw [hstuck] at hstep; cases hstep⟩

theorem intStep_done (runtime : Runtime World) (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {s t : State World} {trS trT : Trace} {final : Final}
    (hS : FullSsa.step runtime source s = .done trS final)
    (hT : FullSsa.step runtime target t = .done trT final)
    (hobs : eraseInternalEvents trS = eraseInternalEvents trT) :
    IntRankedStep runtime source target (env.UnboxIntsRel runtime) (env.unboxIntsRank) s t :=
  ⟨by rw [hT]; exact ⟨[], trS, s, .refl s, hS, by simpa only [List.nil_append] using hobs⟩,
   fun hstep => by rw [hT] at hstep; cases hstep⟩

theorem intStep_one (runtime : Runtime World) (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {s t s' t' : State World} {trS trT : Trace}
    (hS : FullSsa.step runtime source s = .next trS s')
    (hT : FullSsa.step runtime target t = .next trT t')
    (hobs : eraseInternalEvents trS = eraseInternalEvents trT)
    (hrel : env.UnboxIntsRel runtime s' t') :
    IntRankedStep runtime source target (env.UnboxIntsRel runtime) (env.unboxIntsRank) s t :=
  ⟨by rw [hT]; exact ⟨trS ++ [], s', .next hS (.refl _), by simpa only [List.append_nil] using hobs, hrel⟩,
   fun hstep => by
     rw [hT, TracedStep.next.injEq] at hstep
     obtain ⟨rfl, rfl⟩ := hstep
     exact ⟨1, trS ++ [], s', Segment.cons hS (.nil _), hrel,
       by simpa only [List.append_nil] using hobs, fun h => by omega⟩⟩

theorem intStep_targetSilent (runtime : Runtime World) (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {s t t' : State World} {trT : Trace}
    (hT : FullSsa.step runtime target t = .next trT t')
    (hobs : eraseInternalEvents trT = [])
    (hrel : env.UnboxIntsRel runtime s t')
    (hrank : env.unboxIntsRank t' s < env.unboxIntsRank t s) :
    IntRankedStep runtime source target (env.UnboxIntsRel runtime) (env.unboxIntsRank) s t :=
  ⟨by rw [hT]; exact ⟨[], s, .refl s, by rw [hobs]; rfl, hrel⟩,
   fun hstep => by
     rw [hT, TracedStep.next.injEq] at hstep
     obtain ⟨rfl, rfl⟩ := hstep
     exact ⟨0, [], s, Segment.nil s, hrel, by rw [hobs]; rfl, fun _ => hrank⟩⟩

/-! ### 2. Shared Helpers: PC bounds, register lists, stack/return/call -/

theorem blockPc_add_lt_lenT (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {b k : Nat} {newBlk : ssa.SsaBlock}
    (hnew : edit.remapped.val[b]? = some newBlk)
    (hk : k ≤ newBlk.instrs.val.length) :
    CoreToFullSsa.blockPc env.after env.base b + k < env.base + env.lenT := by
  have hbLt : b < env.after.blocks.val.length := (List.getElem?_eq_some_iff.mp hnew).1
  have h1 : CoreToFullSsa.blockPc env.after env.base b + newBlk.instrs.val.length + 1 =
      CoreToFullSsa.blockPc env.after env.base (b + 1) := by
    unfold CoreToFullSsa.blockPc
    rw [List.take_add_one, hnew, Option.toList_some, List.foldl_append]; rfl
  have h2 : CoreToFullSsa.blockPc env.after env.base (b + 1) ≤
      CoreToFullSsa.blockPc env.after env.base env.after.blocks.val.length := by
    unfold CoreToFullSsa.blockPc
    have htake : env.after.blocks.val.take env.after.blocks.val.length =
        env.after.blocks.val.take (b + 1) ++ env.after.blocks.val.drop (b + 1) := by
      rw [List.take_length, List.take_append_drop]
    rw [htake, List.foldl_append]
    have hmono : ∀ (xs : List ssa.SsaBlock) (acc : Nat),
        acc ≤ xs.foldl (fun pc blk => pc + blk.instrs.val.length + 1) acc := by
      intro xs; induction xs with
      | nil => intro acc; exact le_rfl
      | cons x r ih => intro acc; simp only [List.foldl_cons]; exact le_trans (by omega) (ih _)
    exact hmono _ _
  have h3 : env.lenT = CoreToFullSsa.blockPc env.after 0 env.after.blocks.val.length :=
    function_arr_size env.after env.base env.info.funcT
  have h4 := Bsm.blockPc_eq_add_zero env.after env.base env.after.blocks.val.length
  omega

theorem unboxIntsRegs_read_orig_list (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {b pos : Nat} {rS rT : RegFile} (hregs : env.UnboxIntsRegs b pos rS rT)
    {us : List ssa.ValId} (hus : ∀ u ∈ us, u.val < edit.analysis.original.val_types.val.length) :
    (us.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read rS) =
      (us.map (CoreToFullSsa.operand env.entry)).mapM (Operand.read rT) := by
  induction us with
  | nil => rfl
  | cons u rest ih =>
    simp only [List.map_cons, List.mapM_cons]
    rw [env.operand_read_agree hregs (hus u (List.mem_cons_self ..)),
        ih (fun x hx => hus x (List.mem_cons_of_mem u hx))]

/-- Writing a list of plain (non-`Known`) destinations of a non-BoxI64 instruction preserves
`UnboxIntsRegs` across `(b, pos) -> (b, pos + 1)`. -/
theorem unboxIntsRegs_write_plain_list (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {b pos : Nat} {blk : ssa.SsaBlock} {ins : ssa.SsaInstr} {rS rT : RegFile}
    {ds : List ssa.ValId} {vals : List FullVal}
    (hblk : edit.analysis.original.blocks.val[b]? = some blk)
    (hins : blk.instrs.val[pos]? = some ins)
    (hnoBox : ∀ v raw, ins ≠ .BoxI64 v raw)
    (hdsSub : ∀ d ∈ ds, d ∈ verifierDestinations ins)
    (hdsPlain : ∀ d ∈ ds, d.val < edit.analysis.original.val_types.val.length ∧
      ¬ Known edit.analysis.live d)
    (hi64List : ∀ ind, env.factsInd = some ind →
      ∀ d v, (d, v) ∈ ds.zip vals → ∀ a : Int64, v = .i64 a →
        ∀ vf lo hi, opt.facts.Facts.val facts fi d = ok vf →
          opt.facts.int_range vf = ok (some (lo, hi)) →
          lo.val ≤ a.toInt ∧ a.toInt ≤ hi.val)
    (hregs : env.UnboxIntsRegs b pos rS rT) :
    env.UnboxIntsRegs b (pos + 1)
      (writeArguments rS ((ds.map (CoreToFullSsa.slot env.entry)).zip vals))
      (writeArguments rT ((ds.map (CoreToFullSsa.slot env.entry)).zip vals)) := by
  -- First step from `(b, pos)` to `(b, pos + 1)` with noop, then write each `(slot d, v)` preserving `(b, pos + 1)`!
  have hbase := env.unboxIntsRegs_step_noop hblk hins hnoBox hregs
  have huniq := hpwf.defsUnique _ edit.analysis.originalAt
  have hhold0 : edit.analysis.original.blocks.val[0]? = some env.entryBlkS := by
    simpa [List.head?_eq_getElem?] using env.entryS
  have hentryNodup : env.entry.Nodup :=
    (List.nodup_append.mp ((List.nodup_flatMap.mp huniq).1 env.entryBlkS (List.mem_of_getElem? hhold0))).1
  have hwrite1 : ∀ {sR tR : RegFile} {d : ssa.ValId} {v : FullVal},
      d ∈ verifierDestinations ins →
      d.val < edit.analysis.original.val_types.val.length →
      ¬ Known edit.analysis.live d →
      (∀ ind, env.factsInd = some ind →
        ∀ a : Int64, v = .i64 a →
          ∀ vf lo hi, opt.facts.Facts.val facts fi d = ok vf →
            opt.facts.int_range vf = ok (some (lo, hi)) →
            lo.val ≤ a.toInt ∧ a.toInt ≤ hi.val) →
      env.UnboxIntsRegs b (pos + 1) sR tR →
      env.UnboxIntsRegs b (pos + 1)
        (sR.write (CoreToFullSsa.slot env.entry d) v)
        (tR.write (CoreToFullSsa.slot env.entry d) v) := by
    intro sR tR d val hdIn hdLt hdNotKn hi64V hr
    have hslotNe : ∀ (w raw : ssa.ValId), Known edit.analysis.live w →
        (∀ r, edit.analysis.kinds.val[w.val]? ≠ some (.Box r)) →
        edit.shadow.val[w.val]? = some raw →
        CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry d :=
      fun w raw hkn hnb hraw => env.shadow_slot_ne_orig hkn hnb hraw hdLt
    have hwNe : ∀ w, Known edit.analysis.live w →
        CoreToFullSsa.slot env.entry w ≠ CoreToFullSsa.slot env.entry d :=
      fun w hkn heq => hdNotKn (slot_inj hentryNodup heq ▸ hkn)
    have hrawNeBox : ∀ w raw, Known edit.analysis.live w →
        edit.analysis.kinds.val[w.val]? = some (.Box raw) →
        env.dom.avail b (pos + 1) w →
        CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry d := by
      intro w raw hkn hkBox hav heq
      obtain ⟨hwLt, _, _, _⟩ := env.known_kind hkn
      have hbd := env.boxDef_of_kind_box hwLt hkBox
      have hrawNotIn := (env.dom.step_nonbox_kill b pos blk ins w raw hblk hins hregs.reach hbd (hnoBox w raw) hav).2
      exact hrawNotIn (slot_inj hentryNodup heq ▸ hdIn)
    refine ⟨hr.reach, ?_, ?_, ?_, ?_⟩
    · intro s hs
      by_cases hsd : s = CoreToFullSsa.slot env.entry d
      · subst hsd; simp [RegFile.write]
      · simp [RegFile.write, Ne.symm hsd, hr.agree s hs]
    · intro w raw hkn hnb hraw
      simp [RegFile.write, Ne.symm (hslotNe w raw hkn hnb hraw), Ne.symm (hwNe w hkn)]
      exact hr.shadowInv w raw hkn hnb hraw
    · intro w raw hkn hkBox hav
      simp [RegFile.write, Ne.symm (hrawNeBox w raw hkn hkBox hav), Ne.symm (hwNe w hkn)]
      exact hr.boxShadowInv w raw hkn hkBox hav
    · intro ind hind
      have hsf := hr.staticFacts ind hind
      refine ⟨hsf.exec, ?_, ?_⟩
      · intro w raw a hkn hraw hav ht
        obtain ⟨hwLt, k, hkAt, _⟩ := env.known_kind hkn
        cases k with
        | Box r =>
          have hrEq : raw = r := Option.some.inj (hraw.symm.trans (env.shadow_of_known_box hkn hkAt))
          subst hrEq
          simp [RegFile.write, Ne.symm (hrawNeBox w raw hkn hkAt (hav raw hkAt))] at ht
          exact hsf.rangeInv w raw a hkn hraw hav ht
        | No | Const _ | Arith _ _ _ | Div _ _ | Rem _ _ | Param | BitBin _ _ _ | BitUn _ _ | Fix =>
          have hnb : ∀ r, edit.analysis.kinds.val[w.val]? ≠ some (.Box r) := by
            intro r h; rw [hkAt] at h; cases h
          simp [RegFile.write, Ne.symm (hslotNe w raw hkn hnb hraw)] at ht
          exact hsf.rangeInv w raw a hkn hraw hav ht
      · intro w a hs vf lo hi hvf hrg
        by_cases hwd : w = d
        · subst hwd
          simp [RegFile.write] at hs
          exact hi64V ind hind a hs vf lo hi hvf hrg
        · have hne : CoreToFullSsa.slot env.entry w ≠ CoreToFullSsa.slot env.entry d :=
            fun h => hwd (slot_inj hentryNodup h)
          simp [RegFile.write, Ne.symm hne] at hs
          exact hsf.i64RangeInv w a hs vf lo hi hvf hrg
  clear hregs
  induction ds generalizing vals rS rT with
  | nil => simpa [writeArguments] using hbase
  | cons d rest ih =>
    cases vals with
    | nil => simpa [writeArguments] using hbase
    | cons val vrest =>
      simp only [List.map_cons, List.zip_cons_cons, writeArguments]
      have hdIn := hdsSub d (List.mem_cons_self ..)
      have ⟨hdLt, hdNotKn⟩ := hdsPlain d (List.mem_cons_self ..)
      have hd64 : ∀ ind, env.factsInd = some ind →
          ∀ a : Int64, val = .i64 a →
            ∀ vf lo hi, opt.facts.Facts.val facts fi d = ok vf →
              opt.facts.int_range vf = ok (some (lo, hi)) →
              lo.val ≤ a.toInt ∧ a.toInt ≤ hi.val :=
        fun ind hind => hi64List ind hind d val (List.mem_cons_self ..)
      exact ih (fun x hx => hdsSub x (List.mem_cons_of_mem d hx))
        (fun x hx => hdsPlain x (List.mem_cons_of_mem d hx))
        (fun ind hind x v hxv => hi64List ind hind x v (List.mem_cons_of_mem (d, val) hxv))
        (hwrite1 hdIn hdLt hdNotKn hd64 hbase)

/-- `bindResults` agrees with `writeArguments (zip reps results)`. -/
theorem bindResults_eq_writeArguments (regs : RegFile) (reps : List Nat) (results : List FullVal)
    {out : RegFile} (h : bindResults regs reps results = some out) :
    out = writeArguments regs (reps.zip results) := by
  unfold bindResults at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem unboxInts_entry_fi_frame (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {args : List FullVal} (hlen : args.length ≤ env.entry.length) :
    env.UnboxIntsFrameRel
      ⟨⟨env.modAtom, env.base⟩, fun i => args[i]?, [], none⟩
      ⟨⟨env.modAtom, env.base⟩, fun i => args[i]?, [], none⟩ := by
  have hold0 : edit.analysis.original.blocks.val[0]? = some env.entryBlkS := by
    simpa [List.head?_eq_getElem?] using env.entryS
  have h0Lt : 0 < edit.analysis.original.blocks.val.length :=
    (List.getElem?_eq_some_iff.mp hold0).1
  obtain ⟨old0, mid0, new0, hold0', hmid0, hnew0, ⟨hbm0⟩, ⟨htr0⟩⟩ := env.block_layout_exact h0Lt
  cases Option.some.inj (hold0'.symm.trans hold0)
  have hboxesNil : hbm0.boxes = [] := by
    have huniq := hpwf.defsUnique _ edit.analysis.originalAt
    have hdefInB := hpwf.defsInBounds _ edit.analysis.originalAt
    have hvtB := hpwf.valTypesBound _ edit.analysis.originalAt
    have hdefSites := production_definitions huniq hdefInB edit.analysis.definitionSites
    have hnoEntry : ∀ p ∈ env.entryBlkS.params.val,
        p.val < edit.analysis.original.val_types.val.length →
        Known edit.analysis.live p → edit.analysis.kinds.val[p.val]? ≠ some .Param := by
      intro pv hpMem hpLt _ hkP
      obtain ⟨idx, hidxLt, hidxEq⟩ := List.getElem_of_mem hpMem
      have hpLenLt := Unbox.block_params_len_lt huniq hdefInB hvtB (List.mem_of_getElem? hold0)
      have hidxLt32 : idx < 2 ^ 32 := by omega
      let idxU : U32 := UScalar.ofNatCore idx hidxLt32
      have hidxUEq : idxU.val = idx := rfl
      have hdef0 := hdefSites.param (row := 0#u32) (index := idxU) hold0
        (by rw [hidxUEq, List.getElem?_eq_getElem hidxLt, hidxEq])
      obtain ⟨k, hkAt, hcl⟩ := env.hkindCl (UScalar.cast .Usize pv) (by rw [cast_usize]; exact hpLt)
      rw [cast_usize] at hkAt; cases Option.some.inj (hkAt.symm.trans hkP)
      obtain ⟨_, b', _, hdefAt, hbNe0⟩ := classify_int_value_ne_no hcl (by intro h; cases h)
      rw [cast_usize] at hdefAt
      cases Option.some.inj (hdefAt.symm.trans hdef0)
      exact hbNe0 rfl
    exact (hbm0.paramEmit.entry_unchanged hnoEntry).2
  exact UnboxIntsEnv.UnboxIntsFrameRel.aligned 0 0 env.entryBlkS mid0 new0 hbm0 htr0
    rfl rfl hold0 hmid0 hnew0 (Nat.zero_le _)
    (by simp [CoreToFullSsa.blockPc])
    (by simp [CoreToFullSsa.blockPc, intTargetOffset, hboxesNil])
    (env.unboxIntsRegs_entry args hlen) rfl rfl rfl rfl

theorem unboxInts_entry_ext_frame (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {sp tp : Point} {args : List FullVal}
    (hpts : env.extLayout.points sp tp) :
    env.UnboxIntsFrameRel ⟨sp, fun i => args[i]?, [], none⟩ ⟨tp, fun i => args[i]?, [], none⟩ :=
  UnboxIntsEnv.UnboxIntsFrameRel.external
    ⟨hpts, fun _ _ hr => by cases Option.some.inj hr; rfl, rfl, rfl, rfl, rfl⟩

theorem unboxInts_callee_frame (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {sp tp : Point} {args : List FullVal}
    (htgtC : Bsm.HoistCallTargetRel env.modAtom env.base env.base env.lenS env.lenT env.entry.length
      sp.modAtom sp.pc tp.pc args.length)
    (hmodEq : tp.modAtom = sp.modAtom) :
    env.UnboxIntsFrameRel ⟨sp, fun i => args[i]?, [], none⟩ ⟨tp, fun i => args[i]?, [], none⟩ := by
  rcases sp with ⟨sM, sPc⟩; rcases tp with ⟨tM, tPc⟩
  dsimp only at htgtC hmodEq; subst hmodEq
  rcases htgtC with ⟨hmod, hpcS, hpcT, hlen⟩ | hpts
  · subst hmod; subst hpcS; subst hpcT
    exact unboxInts_entry_fi_frame env hlen
  · exact unboxInts_entry_ext_frame env (by simpa only [UnboxIntsEnv.extLayout] using hpts)

theorem unboxInts_callee_rel_fi (env : UnboxIntsEnv edit hpwf hsrc htgt) :
    ∀ id fS pcS, (CoreToFullSsa.programLink (funIndex := none) p).callee id = some (fS, pcS) →
      ∃ fT pcT, (CoreToFullSsa.programLink (funIndex := none) q).callee id = some (fT, pcT) ∧
        fT.mod_atom = fS.mod_atom ∧ fT.fun_atom = fS.fun_atom ∧
        fT.conv = fS.conv ∧ fT.param_types = fS.param_types ∧ fT.ret_types = fS.ret_types ∧
        (fS.mod_atom.val = env.modAtom →
          Bsm.HoistCallTargetRel env.modAtom env.base env.base env.lenS env.lenT env.entry.length
            env.modAtom pcS pcT fS.param_types.val.length) := by
  have hentryLenEq : edit.analysis.original.param_types.val.length = env.entry.length :=
    hpwf.entryParamLenEq edit.analysis.original env.entryBlkS edit.analysis.originalAt
      (by simpa [List.head?_eq_getElem?] using env.entryS)
  intro id fS pcS hcS
  rcases env.info.calleeRel id fS pcS hcS with ⟨_, rfl, rfl, hcT⟩ | ⟨_, hdisj, hcT⟩
  · refine ⟨env.after, env.base, hcT, env.after_modAtom, env.after_funAtom, env.after_conv,
      env.after_paramTypes, env.after_retTypes, fun _ => Or.inl ⟨rfl, rfl, rfl, le_of_eq hentryLenEq⟩⟩
  · refine ⟨fS, _, hcT, rfl, rfl, rfl, rfl, rfl, fun hm => Or.inr ?_⟩
    have hpts := Bsm.hoistExtRelocation_points_reloc
      (modAtom := env.modAtom) (baseBefore := env.base) (baseAfter := env.base)
      (lenBefore := env.lenS) (lenAfter := env.lenT) env.modAtom pcS (fun _ => hdisj hm)
    simpa only [hm, Bsm.hoistRelocPc] using hpts

theorem unboxIntsFrameRel_handlers (env : UnboxIntsEnv edit hpwf hsrc htgt) {fS fT : Frame}
    (hf : env.UnboxIntsFrameRel fS fT) : fS.handlers = [] ∧ fT.handlers = [] := by
  cases hf with
  | external h => exact ⟨h.sourceHandlers, h.targetHandlers⟩
  | aligned => exact ⟨by assumption, by assumption⟩
  | constShadow => exact ⟨by assumption, by assumption⟩
  | arithBox => exact ⟨by assumption, by assumption⟩
  | boxPrologue => exact ⟨by assumption, by assumption⟩

theorem unboxIntsStack_handlers (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {stkS stkT : List Continuation}
    (hstk : List.Forall₂ env.UnboxIntsContRel stkS stkT) :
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
      | inFi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ _ _ _ _ hp1 hp2 =>
        exact ⟨⟨h1, hp1⟩, ⟨h2, hp2⟩⟩
    exact ⟨fun c hc => by rcases List.mem_cons.mp hc with rfl | hr; exact hS; exact ih.1 c hr,
           fun c hc => by rcases List.mem_cons.mp hc with rfl | hr; exact hT; exact ih.2 c hr⟩

/-- Helper: `RegFile.writeMany` agrees with `writeArguments` when lengths match. -/
private theorem writeMany_eq_writeArguments (ks : List Nat) (vs : List FullVal) (r out : RegFile)
    (h : r.writeMany ks vs = some out) :
    ks.length = vs.length ∧ out = writeArguments r (ks.zip vs) := by
  induction ks generalizing vs r with
  | nil =>
    cases vs with
    | nil => simp [RegFile.writeMany, writeArguments] at h ⊢; exact h.symm
    | cons _ _ => simp [RegFile.writeMany] at h
  | cons k rest ih =>
    cases vs with
    | nil => simp [RegFile.writeMany] at h
    | cons v vrest =>
      simp only [RegFile.writeMany, List.zip_cons_cons, writeArguments] at h ⊢
      obtain ⟨hlen, hout⟩ := ih vrest (r.write k v) h
      exact ⟨by simp [hlen], hout⟩

private theorem writeMany_of_length (ks : List Nat) (vs : List FullVal) (r : RegFile)
    (hlen : ks.length = vs.length) :
    r.writeMany ks vs = some (writeArguments r (ks.zip vs)) := by
  induction ks generalizing vs r with
  | nil => cases vs <;> simp_all [RegFile.writeMany, writeArguments]
  | cons k rest ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vrest =>
      simp only [RegFile.writeMany, List.zip_cons_cons, writeArguments]
      exact ih vrest (r.write k v) (by simpa using hlen)

/-- Returning a list of values `vals` to matched stacks preserves `UnboxIntsRel` / produces `.done`. -/
theorem unboxInts_return_step (runtime : Runtime World) (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {s s1 t t1 : State World} (hsReach : ProgramReachable runtime source s)
    (hstk : List.Forall₂ (env.UnboxIntsContRel) s1.stack t1.stack)
    (hproc : t1.process = s1.process)
    {vals : List FullVal} {tr : Trace}
    (hS : FullSsa.step runtime source s = (returnValues s1 vals).prepend tr)
    (hT : FullSsa.step runtime target t = (returnValues t1 vals).prepend tr) :
    IntRankedStep runtime source target (env.UnboxIntsRel runtime) env.unboxIntsRank s t := by
  rcases s1 with ⟨fS1, stkS1, procS1⟩; rcases t1 with ⟨fT1, stkT1, procT1⟩
  dsimp only at hstk hproc hS hT
  cases hstk with
  | nil =>
    cases vals with
    | nil =>
      apply intStep_stuck runtime env
      simp only [hT, returnValues, TracedStep.prepend]
    | cons v vrest =>
      cases vrest with
      | nil =>
        simp only [returnValues, TracedStep.prepend] at hS hT
        exact intStep_done runtime env hS hT rfl
      | cons _ _ =>
        apply intStep_stuck runtime env
        simp only [hT, returnValues, TracedStep.prepend]
  | @cons cS cT rS rT hhead htail =>
    cases hhead with
    | external hca =>
      have hdstEq : cS.workerDsts.getD [cS.dst] = cT.workerDsts.getD [cT.dst] := by
        have h1 := hca.destinations
        have hlen := List.Forall₂.length_eq h1
        apply List.ext_getElem hlen
        intro i hi1 hi2
        have hrelI := List.forall₂_iff_get.mp h1 |>.2 i hi1 hi2
        exact Option.some.inj hrelI
      have hregsEq : cS.frame.regs = cT.frame.regs := funext fun r => hca.frame.regs r r rfl
      simp only [returnValues, hdstEq, hregsEq] at hS hT
      cases hbr : cT.frame.regs.writeMany (cT.workerDsts.getD [cT.dst]) vals with
      | none =>
        apply intStep_stuck runtime env
        simp only [hT, hbr, TracedStep.prepend]
      | some regs' =>
        simp only [hbr, TracedStep.prepend] at hS hT
        refine intStep_one runtime env hS hT rfl ⟨?_, htail, hproc, hsReach.next hS⟩
        exact UnboxIntsEnv.UnboxIntsFrameRel.external
          ⟨hca.frame.location, fun r r' hr => by cases Option.some.inj hr; rfl,
           hca.frame.sourceHandlers, hca.frame.targetHandlers,
           hca.frame.sourceCaught, hca.frame.targetCaught⟩
    | inFi b pos oldBlk midBlk newBlk hbm htr ins hmodS hmodT hold hmid hnew hins hch hdsPlain hnoBox
        hnoConst hnoUnbox hnoArith hpcS hpcT hregs hhsS hhsT hcS hcT hdstEq hwdEq hdstsIn =>
      have hdstListEq : cT.workerDsts.getD [cT.dst] = cS.workerDsts.getD [cS.dst] := by
        rw [hdstEq, hwdEq]
      simp only [returnValues, hdstListEq] at hS hT
      have hexDs : ∃ ds : List ssa.ValId,
          cS.workerDsts.getD [cS.dst] = ds.map (CoreToFullSsa.slot env.entry) ∧
          (∀ d ∈ ds, d ∈ verifierDestinations ins) := by
        have hgen : ∀ (xs : List Nat),
            (∀ d ∈ xs, ∃ vd, vd ∈ verifierDestinations ins ∧ d = CoreToFullSsa.slot env.entry vd) →
            ∃ ds : List ssa.ValId, xs = ds.map (CoreToFullSsa.slot env.entry) ∧
              (∀ d ∈ ds, d ∈ verifierDestinations ins) := by
          intro xs
          induction xs with
          | nil => intro _; exact ⟨[], rfl, fun _ h => by cases h⟩
          | cons x xr ih =>
            intro hall
            obtain ⟨vd, hvdIn, hxEq⟩ := hall x (List.mem_cons_self ..)
            obtain ⟨dsr, hdsrEq, hdsrIn⟩ := ih (fun y hy => hall y (List.mem_cons_of_mem x hy))
            refine ⟨vd :: dsr, by simp [hxEq, hdsrEq], fun d hd => ?_⟩
            rcases List.mem_cons.mp hd with rfl | hr
            · exact hvdIn
            · exact hdsrIn d hr
        exact hgen _ hdstsIn
      obtain ⟨ds, hdsMap, hdsSub⟩ := hexDs
      rw [hdsMap] at hS hT
      cases hbrT : cT.frame.regs.writeMany (ds.map (CoreToFullSsa.slot env.entry)) vals with
      | none =>
        apply intStep_stuck runtime env
        simp only [hT, hbrT, TracedStep.prepend]
      | some rT' =>
        obtain ⟨hlen, hrTEq⟩ := writeMany_eq_writeArguments _ _ _ _ hbrT
        have hbrS := writeMany_of_length _ _ cS.frame.regs hlen
        simp only [hbrS, TracedStep.prepend] at hS
        simp only [hbrT, TracedStep.prepend] at hT
        have hregs' : env.UnboxIntsRegs b (pos + 1)
            (writeArguments cS.frame.regs ((ds.map (CoreToFullSsa.slot env.entry)).zip vals)) rT' := by
          rw [hrTEq]
          exact unboxIntsRegs_write_plain_list env hold hins hnoBox hdsSub
            (fun d hd => hdsPlain d (hdsSub d hd))
            (fun ind hind d _ hmem _ _ vf lo hi hvf hrg => False.elim <|
              ind.i64OtherNoRange b oldBlk ins hold (hregs.staticFacts ind hind).exec (List.mem_of_getElem? hins)
                hnoConst hnoUnbox hnoBox (fun op d' l' r' heq _ => hnoArith op d' l' r' heq)
                d (hdsSub d (List.of_mem_zip hmem).1) vf lo hi hvf hrg) hregs
        have hposLt : pos < oldBlk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
        have hoffNext : intTargetOffset hbm.boxes hbm.chunks (pos + 1) =
            intTargetOffset hbm.boxes hbm.chunks pos + 1 := by
          rw [intTargetOffset_succ hch]; rfl
        refine intStep_one runtime env hS hT rfl ⟨?_, htail, hproc, hsReach.next hS⟩
        exact UnboxIntsEnv.UnboxIntsFrameRel.aligned b (pos + 1) oldBlk midBlk newBlk hbm htr
          hmodS hmodT hold hmid hnew (by omega) hpcS (by rw [hoffNext]; exact hpcT) hregs' hhsS hhsT hcS hcT

/-- The non-apply part of `unboxInts_invokeExport_step`: a call through the export table
(`invokeResolved`) for any key and any state the relation holds at (the apply branch resolves a
key after charging). -/
theorem unboxInts_invokeResolved_step (runtime : Runtime World) (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {s s1 t t1 : State World} (hsReach : ProgramReachable runtime source s)
    (hframe1 : env.UnboxIntsFrameRel s1.frame t1.frame)
    (hstk1 : List.Forall₂ (env.UnboxIntsContRel) s1.stack t1.stack)
    (hproc1 : t1.process = s1.process)
    {cm cn : Nat} {vals : List FullVal} {mode : CallMode} {tr : Trace}
    (hmodEq : s1.currentModule = t1.currentModule)
    (hcont : match mode with
      | .tail => True
      | .keep d => env.UnboxIntsContRel ⟨s1.advance.frame, d, none, none⟩ ⟨t1.advance.frame, d, none, none⟩
      | .keepMany dsts => env.UnboxIntsContRel ⟨s1.advance.frame, 0, some dsts, none⟩ ⟨t1.advance.frame, 0, some dsts, none⟩)
    (hS : FullSsa.step runtime source s = (invokeResolved runtime source.exports s1 cm cn vals mode).prepend tr)
    (hT : FullSsa.step runtime target t = (invokeResolved runtime target.exports t1 cm cn vals mode).prepend tr)
    (hret1 : ∀ val, match mode with
      | .tail => True
      | .keep d => env.UnboxIntsFrameRel (s1.advance.withRegs (s1.frame.regs.write d val)).frame
          (t1.advance.withRegs (t1.frame.regs.write d val)).frame
      | .keepMany dsts => match dsts with
        | [d] => env.UnboxIntsFrameRel (s1.advance.withRegs (s1.frame.regs.write d val)).frame
            (t1.advance.withRegs (t1.frame.regs.write d val)).frame
        | _ => True) :
    IntRankedStep runtime source target (env.UnboxIntsRel runtime) env.unboxIntsRank s t := by
  have ⟨hhsS1, hhsT1⟩ := unboxIntsFrameRel_handlers env hframe1
  have ⟨hstkS1, hstkT1⟩ := unboxIntsStack_handlers env hstk1
  have hretImport : ∀ (val : FullVal) (proc' : Process World) (trImp : Trace),
      FullSsa.step runtime source s = (match mode with
        | .tail => returnValues { s1 with process := proc' } [val]
        | .keep d => .next [] ({ s1 with process := proc' }.advance.withRegs (s1.frame.regs.write d val))
        | .keepMany dsts => match dsts with
          | [d] => .next [] ({ s1 with process := proc' }.advance.withRegs (s1.frame.regs.write d val))
          | _ => .stuck).prepend (tr ++ trImp) →
      FullSsa.step runtime target t = (match mode with
        | .tail => returnValues { t1 with process := proc' } [val]
        | .keep d => .next [] ({ t1 with process := proc' }.advance.withRegs (t1.frame.regs.write d val))
        | .keepMany dsts => match dsts with
          | [d] => .next [] ({ t1 with process := proc' }.advance.withRegs (t1.frame.regs.write d val))
          | _ => .stuck).prepend (tr ++ trImp) →
      IntRankedStep runtime source target (env.UnboxIntsRel runtime) env.unboxIntsRank s t := by
    intro val proc' trImp hS' hT'
    cases mode with
    | tail =>
      exact unboxInts_return_step runtime env hsReach
        (s1 := { s1 with process := proc' }) (t1 := { t1 with process := proc' })
        hstk1 rfl hS' hT'
    | keep d =>
      simp only [TracedStep.prepend] at hS' hT'
      exact intStep_one runtime env hS' hT' rfl ⟨hret1 val, hstk1, rfl, hsReach.next hS'⟩
    | keepMany dsts =>
      cases dsts with
      | nil => apply intStep_stuck runtime env; simp only [hT', TracedStep.prepend]
      | cons d0 drest =>
        cases drest with
        | nil =>
          simp only [TracedStep.prepend] at hS' hT'
          exact intStep_one runtime env hS' hT' rfl ⟨hret1 val, hstk1, rfl, hsReach.next hS'⟩
        | cons _ _ => apply intStep_stuck runtime env; simp only [hT', TracedStep.prepend]
  have hpreC : ∀ (tr1 tr2 : Trace) (st : TracedStep (State World)),
      (st.prepend tr2).prepend tr1 = st.prepend (tr1 ++ tr2) := by
    intro tr1 tr2 st; cases st <;> simp [TracedStep.prepend, List.append_assoc]
  cases heid : (CoreToFullSsa.programLink (funIndex := none) p).exportId cm cn vals.length with
  | none =>
    obtain ⟨heS, heT⟩ := env.info.exportsEqExternal cm cn vals.length heid
    simp only [invokeResolved, heS] at hS; simp only [invokeResolved, heT] at hT
    cases hev : external cm cn vals.length with
    | function pc =>
      simp only [hev, enterCall, TracedStep.prepend] at hS hT
      have hneMod : cm ≠ env.modAtom := fun hm =>
        hpwf.externalNoMod edit.analysis.original edit.analysis.originalAt cn vals.length pc
          (by dsimp only [UnboxIntsEnv.modAtom] at hm; rw [← hm]; exact hev)
      have hfnF := unboxInts_entry_ext_frame env (sp := ⟨cm, pc⟩) (tp := ⟨cm, pc⟩) (args := vals)
        ⟨rfl, Or.inl ⟨hneMod, rfl⟩⟩
      cases mode with
      | tail => exact intStep_one runtime env hS hT rfl ⟨hfnF, hstk1, hproc1, hsReach.next hS⟩
      | keep d => exact intStep_one runtime env hS hT rfl ⟨hfnF, .cons hcont hstk1, hproc1, hsReach.next hS⟩
      | keepMany dsts => exact intStep_one runtime env hS hT rfl ⟨hfnF, .cons hcont hstk1, hproc1, hsReach.next hS⟩
    | builtin =>
      simp only [hev, ← hproc1, hmodEq] at hS
      simp only [hev] at hT
      rcases hcall : runtime.callBif t1.process t1.currentModule cm cn vals with ⟨outcome, proc', ev⟩
      rw [hcall] at hS hT
      dsimp only at hS hT
      cases outcome with
      | raised exc =>
        have hS' : FullSsa.step runtime source s =
            TracedStep.done (tr ++ (ev ++ [.evExit exc])) (.exited exc) := by
          have hr := raise_eq_done (s := { s1 with process := proc' }) (exc := exc) hhsS1 hstkS1
          simpa [hr, TracedStep.prepend, List.append_assoc] using hS
        have hT' : FullSsa.step runtime target t =
            TracedStep.done (tr ++ (ev ++ [.evExit exc])) (.exited exc) := by
          have hr := raise_eq_done (s := { t1 with process := proc' }) (exc := exc) hhsT1 hstkT1
          simpa [hr, TracedStep.prepend, List.append_assoc] using hT
        exact intStep_done runtime env hS' hT' rfl
      | returned val =>
        have hS' : FullSsa.step runtime source s =
            (match mode with
              | .tail => returnValues { s1 with process := proc' } [val]
              | .keep d => .next [] ({ s1 with process := proc' }.advance.withRegs (s1.frame.regs.write d val))
              | .keepMany dsts => match dsts with
                | [d] => .next [] ({ s1 with process := proc' }.advance.withRegs (s1.frame.regs.write d val))
                | _ => .stuck).prepend (tr ++ ev) := by
          rw [hpreC] at hS
          cases mode with
          | tail => exact hS
          | keep d => exact hS
          | keepMany dsts => cases dsts with
            | nil => exact hS
            | cons d0 drest => cases drest with
              | nil => exact hS
              | cons _ _ => exact hS
        have hT' : FullSsa.step runtime target t =
            (match mode with
              | .tail => returnValues { t1 with process := proc' } [val]
              | .keep d => .next [] ({ t1 with process := proc' }.advance.withRegs (t1.frame.regs.write d val))
              | .keepMany dsts => match dsts with
                | [d] => .next [] ({ t1 with process := proc' }.advance.withRegs (t1.frame.regs.write d val))
                | _ => .stuck).prepend (tr ++ ev) := by
          rw [hpreC] at hT
          cases mode with
          | tail => exact hT
          | keep d => exact hT
          | keepMany dsts => cases dsts with
            | nil => exact hT
            | cons d0 drest => cases drest with
              | nil => exact hT
              | cons _ _ => exact hT
        exact hretImport val proc' ev hS' hT'
    | undefined =>
      simp only [hev] at hS hT
      rw [raise_eq_done hhsS1 hstkS1] at hS
      rw [raise_eq_done hhsT1 hstkT1] at hT
      simp only [TracedStep.prepend] at hS hT
      exact intStep_done runtime env hS hT rfl
  | some id =>
    obtain ⟨⟨hnbS, _⟩, hundef, hfnS, _⟩ := env.info.exportsInternal cm cn vals.length id heid
    cases hsE : source.exports cm cn vals.length with
    | builtin => exact absurd hsE hnbS
    | function pcS =>
      obtain ⟨pcT, htE, hrelPc⟩ := hfnS pcS hsE
      simp only [invokeResolved, hsE, enterCall, TracedStep.prepend] at hS
      simp only [invokeResolved, htE, enterCall, TracedStep.prepend] at hT
      have hfnF : env.UnboxIntsFrameRel
          ⟨⟨cm, pcS⟩, fun i => vals[i]?, [], none⟩ ⟨⟨cm, pcT⟩, fun i => vals[i]?, [], none⟩ := by
        rcases hrelPc with ⟨hmodC, rfl, rfl, hfiId⟩ | ⟨hdisj, rfl⟩
        · have harity := hpwf.exportArityFi cm cn vals.length id heid hfiId
            edit.analysis.original edit.analysis.originalAt
          have hentryLen := hpwf.entryParamLenEq edit.analysis.original env.entryBlkS edit.analysis.originalAt
            (by simpa [List.head?_eq_getElem?] using env.entryS)
          simpa only [hmodC] using unboxInts_entry_fi_frame env (le_of_eq (harity.trans hentryLen))
        · have hpts := Bsm.hoistExtRelocation_points_reloc
            (modAtom := env.modAtom) (baseBefore := env.base) (baseAfter := env.base)
            (lenBefore := env.lenS) (lenAfter := env.lenT) cm pcS hdisj
          exact unboxInts_entry_ext_frame env (by simpa only [UnboxIntsEnv.extLayout, Bsm.hoistRelocPc] using hpts)
      cases mode with
      | tail => exact intStep_one runtime env hS hT rfl ⟨hfnF, hstk1, hproc1, hsReach.next hS⟩
      | keep d => exact intStep_one runtime env hS hT rfl ⟨hfnF, .cons hcont hstk1, hproc1, hsReach.next hS⟩
      | keepMany dsts => exact intStep_one runtime env hS hT rfl ⟨hfnF, .cons hcont hstk1, hproc1, hsReach.next hS⟩
    | undefined =>
      have htE : target.exports cm cn vals.length = .undefined := hundef.mp hsE
      simp only [invokeResolved, hsE] at hS; simp only [invokeResolved, htE] at hT
      rw [raise_eq_done hhsS1 hstkS1] at hS
      rw [raise_eq_done hhsT1 hstkT1] at hT
      simp only [TracedStep.prepend] at hS hT
      exact intStep_done runtime env hS hT rfl

/-- Invoking an export (`invokeExport`) from matched states preserves `UnboxIntsRel`. -/
theorem unboxInts_invokeExport_step (runtime : Runtime World) (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {s s1 t t1 : State World} (hsReach : ProgramReachable runtime source s)
    (hframe1 : env.UnboxIntsFrameRel s1.frame t1.frame)
    (hstk1 : List.Forall₂ (env.UnboxIntsContRel) s1.stack t1.stack)
    (hproc1 : t1.process = s1.process)
    {cm cn : Nat} {vals : List FullVal} {mode : CallMode} {tr : Trace}
    (hmodEq : s1.currentModule = t1.currentModule)
    (hS : FullSsa.step runtime source s = (invokeExport runtime source.exports source.funs s1 cm cn vals mode).prepend tr)
    (hT : FullSsa.step runtime target t = (invokeExport runtime target.exports target.funs t1 cm cn vals mode).prepend tr)
    (hcont : match mode with
      | .tail => True
      | .keep d => env.UnboxIntsContRel ⟨s1.advance.frame, d, none, none⟩ ⟨t1.advance.frame, d, none, none⟩
      | .keepMany dsts => env.UnboxIntsContRel ⟨s1.advance.frame, 0, some dsts, none⟩ ⟨t1.advance.frame, 0, some dsts, none⟩)
    (hret1 : ∀ val, match mode with
      | .tail => True
      | .keep d => env.UnboxIntsFrameRel (s1.advance.withRegs (s1.frame.regs.write d val)).frame
          (t1.advance.withRegs (t1.frame.regs.write d val)).frame
      | .keepMany dsts => match dsts with
        | [d] => env.UnboxIntsFrameRel (s1.advance.withRegs (s1.frame.regs.write d val)).frame
            (t1.advance.withRegs (t1.frame.regs.write d val)).frame
        | _ => True) :
    IntRankedStep runtime source target (env.UnboxIntsRel runtime) env.unboxIntsRank s t := by
  have ⟨hhsS1, hhsT1⟩ := unboxIntsFrameRel_handlers env hframe1
  have ⟨hstkS1, hstkT1⟩ := unboxIntsStack_handlers env hstk1
  have hpreC : ∀ (tr1 tr2 : Trace) (st : TracedStep (State World)),
      (st.prepend tr2).prepend tr1 = st.prepend (tr1 ++ tr2) := by
    intro tr1 tr2 st; cases st <;> simp [TracedStep.prepend, List.append_assoc]
  have hch : ∀ cost, (s1.charge runtime cost).1 = (t1.charge runtime cost).1 := by
    intro cost; simp [State.charge, hproc1]
  have hprocC : ∀ cost, (t1.charge runtime cost).2.process = (s1.charge runtime cost).2.process := by
    intro cost; simp [State.charge, hproc1]
  cases hApply : runtime.isApply cm cn vals.length with
  | false =>
    rw [invokeExport_of_not_apply _ _ _ _ _ hApply] at hS hT
    exact unboxInts_invokeResolved_step runtime env hsReach hframe1 hstk1 hproc1 hmodEq (by cases mode <;> exact hcont) hS hT hret1
  | true =>
    rw [invokeExport_of_apply _ _ _ _ _ hApply] at hS hT
    cases hu : unwrapApply runtime cm cn vals with
    | call m' f' xs evs cost =>
      rw [hu] at hS hT
      dsimp only at hS hT
      rw [hpreC, hpreC] at hS hT
      rw [← hch cost] at hT
      exact unboxInts_invokeResolved_step runtime env hsReach
        (s1 := (s1.charge runtime cost).2) (t1 := (t1.charge runtime cost).2)
        hframe1 hstk1 (hprocC cost) hmodEq (by cases mode <;> exact hcont) hS hT hret1
    | raise exc evs cost =>
      rw [hu] at hS hT
      dsimp only at hS hT
      rw [raise_eq_done (s := (s1.charge runtime cost).2) hhsS1 hstkS1] at hS
      rw [raise_eq_done (s := (t1.charge runtime cost).2) hhsT1 hstkT1] at hT
      rw [← hch cost] at hT
      simp only [TracedStep.prepend] at hS hT
      exact intStep_done runtime env hS hT rfl
    | localFun funVal m' index arity captures xs evs cost =>
      rw [hu] at hS hT
      dsimp only at hS hT
      rw [hpreC, hpreC] at hS hT
      rw [← hch cost] at hT
      unfold enterLocalFun at hS hT
      by_cases har : xs.length ≠ arity
      · rw [if_pos har] at hS hT
        rw [raise_eq_done (s := (s1.charge runtime cost).2) hhsS1 hstkS1] at hS
        rw [raise_eq_done (s := (t1.charge runtime cost).2) hhsT1 hstkT1] at hT
        simp only [TracedStep.prepend] at hS hT
        exact intStep_done runtime env hS hT rfl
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
          rw [raise_eq_done (s := (s1.charge runtime cost).2) hhsS1 hstkS1] at hS
          rw [raise_eq_done (s := (t1.charge runtime cost).2) hhsT1 hstkT1] at hT
          simp only [TracedStep.prepend] at hS hT
          exact intStep_done runtime env hS hT rfl
        | some te =>
          obtain ⟨se, hfs, hsig, hrelPc⟩ := env.info.funsRelT m' index te hft
          simp only [hfs, hsig] at hS
          simp only [hft] at hT
          by_cases hsigOk : te.signature = ⟨arity, captures.length⟩
          · simp only [hsigOk, ↓reduceIte, enterCall, TracedStep.prepend] at hS hT
            have hlenApp : (xs ++ captures).length = te.signature.arity + te.signature.captures := by
              have haEq : xs.length = arity := Classical.not_not.mp har
              rw [List.length_append, haEq, hsigOk]
            have hentryLen := hpwf.entryParamLenEq edit.analysis.original env.entryBlkS
              edit.analysis.originalAt (by simpa [List.head?_eq_getElem?] using env.entryS)
            have hfnF : env.UnboxIntsFrameRel
                ⟨⟨m', se.pc⟩, fun i => (xs ++ captures)[i]?, [], none⟩
                ⟨⟨m', te.pc⟩, fun i => (xs ++ captures)[i]?, [], none⟩ := by
              rcases hrelPc with ⟨hmodC, hpcSe, hpcTe, _, hsum⟩ | ⟨hdisj, hpcTe⟩
              · rw [hpcSe, hpcTe]
                simpa only [hmodC] using
                  unboxInts_entry_fi_frame env (le_of_eq (hlenApp.trans (hsum.trans hentryLen)))
              · have hpts := Bsm.hoistExtRelocation_points_reloc
                  (modAtom := env.modAtom) (baseBefore := env.base) (baseAfter := env.base)
                  (lenBefore := env.lenS) (lenAfter := env.lenT) m' se.pc hdisj
                exact unboxInts_entry_ext_frame env
                  (by simpa only [UnboxIntsEnv.extLayout, Bsm.hoistRelocPc, ← hpcTe] using hpts)
            cases mode with
            | tail => exact intStep_one runtime env hS hT rfl ⟨hfnF, hstk1, hprocC cost, hsReach.next hS⟩
            | keep d => exact intStep_one runtime env hS hT rfl ⟨hfnF, .cons hcont hstk1, hprocC cost, hsReach.next hS⟩
            | keepMany dsts => exact intStep_one runtime env hS hT rfl ⟨hfnF, .cons hcont hstk1, hprocC cost, hsReach.next hS⟩
          · simp only [hsigOk, ↓reduceIte] at hS hT
            rw [raise_eq_done (s := (s1.charge runtime cost).2) hhsS1 hstkS1] at hS
            rw [raise_eq_done (s := (t1.charge runtime cost).2) hhsT1 hstkT1] at hT
            simp only [TracedStep.prepend] at hS hT
            exact intStep_done runtime env hS hT rfl

theorem unboxInts_parameterless_block_frame (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {fb : Nat} {oldFb : ssa.SsaBlock} {rS rT : RegFile}
    (hfb : edit.analysis.original.blocks.val[fb]? = some oldFb)
    (hemp : oldFb.params.val = [])
    (hregs : env.UnboxIntsRegs fb 0 rS rT) :
    env.UnboxIntsFrameRel
      ⟨⟨env.modAtom, CoreToFullSsa.blockPc edit.analysis.original env.base fb⟩, rS, [], none⟩
      ⟨⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base fb⟩, rT, [], none⟩ := by
  have hfbLt : fb < edit.analysis.original.blocks.val.length := (List.getElem?_eq_some_iff.mp hfb).1
  obtain ⟨oldFb', midFb, newFb, hfb', hmidFb, hnewFb, ⟨hbmFb⟩, ⟨htrFb⟩⟩ := env.block_layout_exact hfbLt
  cases Option.some.inj (hfb'.symm.trans hfb)
  have hboxesNil : hbmFb.boxes = [] := by
    cases hbx : hbmFb.boxes with
    | nil => rfl
    | cons ins rest =>
      obtain ⟨p, _, _, hpMem, _, _, _, _⟩ := hbmFb.paramEmit.boxes_origin (by rw [hbx]; exact List.mem_cons_self ..)
      rw [hemp] at hpMem; cases hpMem
  exact UnboxIntsEnv.UnboxIntsFrameRel.aligned fb 0 oldFb midFb newFb hbmFb htrFb
    rfl rfl hfb hmidFb hnewFb (Nat.zero_le _)
    (by simp) (by simp [intTargetOffset, hboxesNil]) hregs rfl rfl rfl rfl

/-- Helper: in `fi`, `codeAt` for a source instruction at `(b, pos)`. -/
theorem codeAt_source_instr (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {s : State World} {b pos : Nat} {oldBlk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    (hmod : s.frame.point.modAtom = env.modAtom)
    (hold : edit.analysis.original.blocks.val[b]? = some oldBlk)
    (hins : oldBlk.instrs.val[pos]? = some ins)
    (hpc : s.frame.point.pc = CoreToFullSsa.blockPc edit.analysis.original env.base b + pos) :
    CoreToFullSsa.codeAt source s =
      CoreToFullSsa.instr edit.analysis.original env.base env.entry ins (CoreToFullSsa.programLink (funIndex := none) p) := by
  have hposLt : pos < oldBlk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
  have hinsEq : oldBlk.instrs.val[pos]'hposLt = ins :=
    Option.some.inj ((List.getElem?_eq_getElem hposLt).symm.trans hins)
  have hcode := Bsm.codeAt_instr_of_function (program := source) (s := s)
    env.info.funcS (fun off hoff => by
      change (source.blocks s.frame.point.modAtom)[env.base + off]? = some (env.info.arrS[off]'hoff)
      rw [hmod]; exact env.info.placedS off hoff)
    env.entryS hold hposLt hpc
  rw [hinsEq] at hcode; exact hcode

/-- Helper: in `fi`, `codeAt` for a target instruction at `(b, off)`. -/
theorem codeAt_target_instr (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {t : State World} {b off : Nat} {newBlk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    (hmod : t.frame.point.modAtom = env.modAtom)
    (hnew : edit.remapped.val[b]? = some newBlk)
    (hins : newBlk.instrs.val[off]? = some ins)
    (hpc : t.frame.point.pc = CoreToFullSsa.blockPc env.after env.base b + off) :
    CoreToFullSsa.codeAt target t =
      CoreToFullSsa.instr env.after env.base env.entry ins (CoreToFullSsa.programLink (funIndex := none) q) := by
  have hoffLt : off < newBlk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
  have hinsEq : newBlk.instrs.val[off]'hoffLt = ins :=
    Option.some.inj ((List.getElem?_eq_getElem hoffLt).symm.trans hins)
  have hcode := Bsm.codeAt_instr_of_function (program := target) (s := t)
    env.info.funcT (fun o ho => by
      change (target.blocks t.frame.point.modAtom)[env.base + o]? = some (env.info.arrT[o]'ho)
      rw [hmod]; exact env.info.placedT o ho)
    env.entryT hnew hoffLt hpc
  rw [env.entryParamsEq, hinsEq] at hcode; exact hcode

/-! ### 3. Site Handler 1: `boxPrologue` (target-only silent `.BoxI64` step) -/

theorem unboxInts_site_boxPrologue (runtime : Runtime World) (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {s t : State World} (hrel : env.UnboxIntsRel runtime s t)
    {b j : Nat} {oldBlk midBlk newBlk : ssa.SsaBlock}
    {hbm : IntBlockMap edit.analysis.original.val_types.val.length
      edit.analysis.kinds edit.analysis.live edit.shadow oldBlk midBlk}
    {htr : Unbox.TerminatorRewrite edit.masks edit.shadow midBlk newBlk}
    (hmodS : s.frame.point.modAtom = env.modAtom)
    (hmodT : t.frame.point.modAtom = env.modAtom)
    (hold : edit.analysis.original.blocks.val[b]? = some oldBlk)
    (hmid : edit.rewritten.val[b]? = some midBlk)
    (hnew : edit.remapped.val[b]? = some newBlk)
    (hjLt : j < hbm.boxes.length)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc edit.analysis.original env.base b)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc env.after env.base b + j)
    (hp : env.UnboxIntsPrologueRegs b hbm.boxes j s.frame.regs t.frame.regs)
    (hhsS : s.frame.handlers = []) (hhsT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none) :
    IntRankedStep runtime source target (env.UnboxIntsRel runtime) env.unboxIntsRank s t := by
  let insBox := hbm.boxes[j]'hjLt
  have hgetJ : hbm.boxes[j]? = some insBox := List.getElem?_eq_getElem hjLt
  obtain ⟨pv, raw, hinsEq, _, _, _, _, _⟩ := hbm.paramEmit.boxes_origin (List.mem_of_getElem? hgetJ)
  rw [hinsEq] at hgetJ
  have hnewIns : newBlk.instrs.val[j]? = some (.BoxI64 pv raw) := by
    have hcode := congrArg (fun v => v.val) htr.code
    rw [hcode, hbm.instrsEq, List.getElem?_append_left hjLt]; exact hgetJ
  have hcodeT := codeAt_target_instr env hmodT hnew hnewIns hpcT
  have hcodeT' : CoreToFullSsa.codeAt target t = some (Block.prim
      { op := .boxI64, args := [CoreToFullSsa.operand env.entry raw],
        replacements := [CoreToFullSsa.slot env.entry pv], failBlock := none }) := hcodeT
  cases hreadT : t.frame.regs (CoreToFullSsa.slot env.entry raw) with
  | none =>
    apply intStep_stuck runtime env
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some blk => exec runtime target t blk) = .stuck
    rw [hcodeT']; simp only [exec, execPrim, List.mapM_cons, List.mapM_nil, CoreToFullSsa.operand, Operand.read, hreadT, Option.bind_eq_bind, Option.bind_none]
  | some vr =>
    cases vr with
    | i64 a =>
      have hsAtP := hp.pendingReady j pv raw le_rfl hgetJ a hreadT
      obtain ⟨trT, hstepT, hobsT⟩ := (SpecLoop.box_step (runtime := runtime) (program := target) (s := t) hcodeT
          (by simpa [CoreToFullSsa.operand, Operand.read] using hreadT)).transition
      have hpNext := env.unboxIntsPrologue_step hold hbm hjLt hgetJ hreadT hsAtP hp
      have hrank : env.unboxIntsRank (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot env.entry pv) (.int a.toInt))) s <
          env.unboxIntsRank t s := by
        have hlt := blockPc_add_lt_lenT env hnew (k := j) (by
          have hcode := congrArg (fun v => v.val) htr.code
          rw [hcode, hbm.instrsEq, List.length_append]; omega)
        simp only [UnboxIntsEnv.unboxIntsRank, State.advance, State.withRegs, State.atPc, hpcT]
        omega
      refine intStep_targetSilent runtime env hstepT hobsT ⟨?_, hrel.stack, hrel.proc, hrel.sReach⟩ hrank
      by_cases hdone : j + 1 = hbm.boxes.length
      · have hregs0 := env.unboxIntsPrologue_done (hdone ▸ hpNext)
        exact UnboxIntsEnv.UnboxIntsFrameRel.aligned b 0 oldBlk midBlk newBlk hbm htr
          hmodS hmodT hold hmid hnew (Nat.zero_le _)
          (by simp [hpcS])
          (by simp [State.advance, State.withRegs, State.atPc, hpcT, intTargetOffset, hdone, Nat.add_assoc])
          hregs0 hhsS hhsT hcS hcT
      · exact UnboxIntsEnv.UnboxIntsFrameRel.boxPrologue b (j + 1) oldBlk midBlk newBlk hbm htr
          hmodS hmodT hold hmid hnew (by omega) hpcS
          (by simp [State.advance, State.withRegs, State.atPc, hpcT, Nat.add_assoc])
          hpNext hhsS hhsT hcS hcT
    | _ =>
      apply intStep_stuck runtime env
      change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some blk => exec runtime target t blk) = .stuck
      rw [hcodeT']; simp only [exec, execPrim, List.mapM_cons, List.mapM_nil, CoreToFullSsa.operand, Operand.read, hreadT, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl

/-! ### 4. Site Handler 2: `constShadow` (target-only silent `.ConstSmall raw c` step) -/

theorem unboxInts_site_constShadow (runtime : Runtime World) (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {s t : State World} (hrel : env.UnboxIntsRel runtime s t)
    {b pos : Nat} {oldBlk midBlk newBlk : ssa.SsaBlock}
    {hbm : IntBlockMap edit.analysis.original.val_types.val.length
      edit.analysis.kinds edit.analysis.live edit.shadow oldBlk midBlk}
    {htr : Unbox.TerminatorRewrite edit.masks edit.shadow midBlk newBlk}
    {dst raw : ssa.ValId} {c : I64} {sRegs0 tRegs0 : RegFile}
    (hmodS : s.frame.point.modAtom = env.modAtom)
    (hmodT : t.frame.point.modAtom = env.modAtom)
    (hold : edit.analysis.original.blocks.val[b]? = some oldBlk)
    (hmid : edit.rewritten.val[b]? = some midBlk)
    (hnew : edit.remapped.val[b]? = some newBlk)
    (hins : oldBlk.instrs.val[pos]? = some (.ConstSmall dst c))
    (hch : hbm.chunks[pos]? = some [.ConstSmall dst c, .ConstSmall raw c])
    (hdLt : dst.val < edit.analysis.original.val_types.val.length)
    (hknD : Known edit.analysis.live dst)
    (hkD : edit.analysis.kinds.val[dst.val]? = some (.Const c))
    (hrawD : edit.shadow.val[dst.val]? = some raw)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc edit.analysis.original env.base b + (pos + 1))
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc env.after env.base b +
      (intTargetOffset hbm.boxes hbm.chunks pos + 1))
    (hr0 : env.UnboxIntsRegs b pos sRegs0 tRegs0)
    (hrS : s.frame.regs = sRegs0.write (CoreToFullSsa.slot env.entry dst) (.int c.val))
    (hrT : t.frame.regs = tRegs0.write (CoreToFullSsa.slot env.entry dst) (.int c.val))
    (hhsS : s.frame.handlers = []) (hhsT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none) :
    IntRankedStep runtime source target (env.UnboxIntsRel runtime) env.unboxIntsRank s t := by
  have hnbD : ∀ r, edit.analysis.kinds.val[dst.val]? ≠ some (.Box r) := by
    intro r h; rw [hkD] at h; cases h
  obtain ⟨r', hr', _, _, hrawTy⟩ := env.shadow_of_known_fresh hknD hnbD
  cases Option.some.inj (hrawD.symm.trans hr')
  have hnewIns : newBlk.instrs.val[intTargetOffset hbm.boxes hbm.chunks pos + 1]? = some (.ConstSmall raw c) := by
    have hcode := congrArg (fun v => v.val) htr.code
    rw [hcode, hbm.instrsEq]
    exact intTargetOffset_getElem hch (k := 1) rfl
  have hcodeT := codeAt_target_instr env hmodT hnew hnewIns hpcT
  have hcodeT' : CoreToFullSsa.codeAt target t =
      some (.prim ⟨.move, [.constant (.i64 (Int64.ofInt c.val))], [CoreToFullSsa.slot env.entry raw], none⟩) := by
    rw [hcodeT]; exact raw_const_projection (f := env.after) env.base env.entry _ _ hrawTy
  obtain ⟨trT, hstepT, hobsT⟩ := (DualAbi.conversion_step (runtime := runtime) (program := target) hcodeT' rfl rfl rfl).transition
  have hregsNext := env.unboxIntsRegs_const_pair hold hins hdLt hknD hkD hrawD hr0
  have hposLt : pos < oldBlk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
  have hoffNext : intTargetOffset hbm.boxes hbm.chunks (pos + 1) =
      intTargetOffset hbm.boxes hbm.chunks pos + 2 := by
    rw [intTargetOffset_succ hch]; rfl
  have hrank : env.unboxIntsRank (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot env.entry raw) (.i64 (Int64.ofInt c.val)))) s <
      env.unboxIntsRank t s := by
    have hlt := blockPc_add_lt_lenT env hnew (k := intTargetOffset hbm.boxes hbm.chunks pos + 1)
      (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hnewIns).1)
    simp only [UnboxIntsEnv.unboxIntsRank, State.advance, State.withRegs, State.atPc, hpcT]
    omega
  refine intStep_targetSilent runtime env hstepT hobsT ⟨?_, hrel.stack, hrel.proc, hrel.sReach⟩ hrank
  exact UnboxIntsEnv.UnboxIntsFrameRel.aligned b (pos + 1) oldBlk midBlk newBlk hbm htr
    hmodS hmodT hold hmid hnew (by omega) hpcS
    (by simp [State.advance, State.withRegs, State.atPc, hpcT, hoffNext, Nat.add_assoc])
    (by simpa [State.advance, State.withRegs, State.atPc, hrS, hrT] using hregsNext)
    hhsS hhsT hcS hcT

/-! ### 5. Site Handler 3: `arithBox` (1-for-1: source `arithmeticRow op dst l r` + target `.BoxI64 dst raw`) -/

theorem unboxInts_site_arithBox (runtime : Runtime World) (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {s t : State World} (hrel : env.UnboxIntsRel runtime s t)
    {b pos : Nat} {oldBlk midBlk newBlk : ssa.SsaBlock}
    {hbm : IntBlockMap edit.analysis.original.val_types.val.length
      edit.analysis.kinds edit.analysis.live edit.shadow oldBlk midBlk}
    {htr : Unbox.TerminatorRewrite edit.masks edit.shadow midBlk newBlk}
    {op : U8} {dst l r raw : ssa.ValId} {a bVal : Int64}
    {af : ArithmeticFacts facts fi op l r} {tRegs0 : RegFile}
    (hmodS : s.frame.point.modAtom = env.modAtom)
    (hmodT : t.frame.point.modAtom = env.modAtom)
    (hold : edit.analysis.original.blocks.val[b]? = some oldBlk)
    (hmid : edit.rewritten.val[b]? = some midBlk)
    (hnew : edit.remapped.val[b]? = some newBlk)
    (hins : oldBlk.instrs.val[pos]? = some (arithmeticRow op dst l r))
    (hchEx : ∃ sl sr, hbm.chunks[pos]? = some [arithmeticRow op raw sl sr, .BoxI64 dst raw])
    (hdLt : dst.val < edit.analysis.original.val_types.val.length)
    (hknD : Known edit.analysis.live dst)
    (hkD : edit.analysis.kinds.val[dst.val]? = some (.Arith op l r))
    (hrawD : edit.shadow.val[dst.val]? = some raw)
    (hloA : af.leftRange.1.val ≤ a.toInt) (hhiA : a.toInt ≤ af.leftRange.2.val)
    (hloB : af.rightRange.1.val ≤ bVal.toInt) (hhiB : bVal.toInt ≤ af.rightRange.2.val)
    (hreadL : s.frame.regs (CoreToFullSsa.slot env.entry l) = some (.int a.toInt))
    (hreadR : s.frame.regs (CoreToFullSsa.slot env.entry r) = some (.int bVal.toInt))
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc edit.analysis.original env.base b + pos)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc env.after env.base b +
      (intTargetOffset hbm.boxes hbm.chunks pos + 1))
    (hr0 : env.UnboxIntsRegs b pos s.frame.regs tRegs0)
    (hrT : t.frame.regs = tRegs0.write (CoreToFullSsa.slot env.entry raw)
      (.i64 (Int64.ofInt ((SpecLoop.arithmeticOp op).eval a.toInt bVal.toInt))))
    (hhsS : s.frame.handlers = []) (hhsT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none) :
    IntRankedStep runtime source target (env.UnboxIntsRel runtime) env.unboxIntsRank s t := by
  obtain ⟨sl, sr, hch⟩ := hchEx
  have hcodeS := codeAt_source_instr env hmodS hold hins hpcS
  have hnewIns : newBlk.instrs.val[intTargetOffset hbm.boxes hbm.chunks pos + 1]? = some (.BoxI64 dst raw) := by
    have hcode := congrArg (fun v => v.val) htr.code
    rw [hcode, hbm.instrsEq]
    exact intTargetOffset_getElem hch (k := 1) rfl
  have hcodeT := codeAt_target_instr env hmodT hnew hnewIns hpcT
  -- Destination type in `orig` is `.Term` (from `classify_int_value_ne_no`)
  have hdstTerm : edit.analysis.original.val_types.val[dst.val]? = some .Term := by
    obtain ⟨k, hkAt, hcl⟩ := env.hkindCl (UScalar.cast .Usize dst) (by rw [cast_usize]; exact hdLt)
    rw [cast_usize] at hkAt; cases Option.some.inj (hkAt.symm.trans hkD)
    have hty := (classify_int_value_ne_no hcl (by intro h; cases h)).1
    rwa [cast_usize] at hty
  have hprojS := boxed_arithmetic_projection (f := edit.analysis.original) env.base env.entry
    (CoreToFullSsa.programLink (funIndex := none) p) (SpecLoop.arithmeticOp op) (dst := dst) (lhs := l) (rhs := r) hdstTerm
  rw [← arithmeticRow_eq] at hprojS
  have hcodeS' := hcodeS.trans hprojS
  let resInt : Int := (SpecLoop.arithmeticOp op).eval a.toInt bVal.toInt
  have hbounds := af.bounds hloA hhiA hloB hhiB
  have hresToInt : (Int64.ofInt resInt).toInt = resInt := by
    have h1 : Int64.minValue.toInt = -(2 ^ 63 : Int) := by decide
    have h2 : Int64.maxValue.toInt = 2 ^ 63 - 1 := by decide
    exact Int64.toInt_ofInt_of_le (by omega) (by omega)
  obtain ⟨trS, hstepS, hobsS⟩ := (boxed_arithmetic_step (runtime := runtime) (program := source) (s := s) hcodeS'
      (by simpa [CoreToFullSsa.operand, Operand.read] using hreadL)
      (by simpa [CoreToFullSsa.operand, Operand.read] using hreadR)).transition
  have hreadRaw : t.frame.regs (CoreToFullSsa.slot env.entry raw) = some (.i64 (Int64.ofInt resInt)) := by
    rw [hrT]; simp [RegFile.write, resInt]
  obtain ⟨trT, hstepT, hobsT⟩ := (SpecLoop.box_step (runtime := runtime) (program := target) (s := t) hcodeT
      (by simpa [CoreToFullSsa.operand, Operand.read] using hreadRaw)).transition
  rw [hresToInt] at hstepT
  have hregsNext := env.unboxIntsRegs_arith_pair hold hins hdLt hknD hkD hrawD af hloA hhiA hloB hhiB hr0
  have hposLt : pos < oldBlk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
  have hoffNext : intTargetOffset hbm.boxes hbm.chunks (pos + 1) =
      intTargetOffset hbm.boxes hbm.chunks pos + 2 := by
    rw [intTargetOffset_succ hch]; rfl
  refine intStep_one runtime env hstepS hstepT (by rw [hobsS, hobsT]) ⟨?_, hrel.stack, hrel.proc, hrel.sReach.next hstepS⟩
  exact UnboxIntsEnv.UnboxIntsFrameRel.aligned b (pos + 1) oldBlk midBlk newBlk hbm htr
    hmodS hmodT hold hmid hnew (by omega)
    (by simp [State.advance, State.withRegs, State.atPc, hpcS, Nat.add_assoc])
    (by simp [State.advance, State.withRegs, State.atPc, hpcT, hoffNext, Nat.add_assoc])
    (by simpa [State.advance, State.withRegs, State.atPc, hrT, resInt] using hregsNext)
    hhsS hhsT hcS hcT

/-! ### 6. Site Handler 4a: `aligned` instruction (`pos < oldBlk.instrs.val.length`) -/

/-- For a kept non-`BoxI64` instruction at `(b, pos)`, every destination `d` satisfies
`d.val < nv0` and `¬ Known edit.analysis.live d`. -/
theorem kept_nonbox_dests_plain (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {b pos : Nat} {oldBlk midBlk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    (hbm : IntBlockMap edit.analysis.original.val_types.val.length
      edit.analysis.kinds edit.analysis.live edit.shadow oldBlk midBlk)
    (hold : edit.analysis.original.blocks.val[b]? = some oldBlk)
    (hins : oldBlk.instrs.val[pos]? = some ins)
    (hch : hbm.chunks[pos]? = some [ins])
    (hnot : (∀ d c, ins = .ConstSmall d c → ¬ (Known edit.analysis.live d ∧ edit.analysis.kinds.val[d.val]? = some (.Const c))) ∧
            (∀ op d l r, ins = arithmeticRow op d l r → ¬ (Known edit.analysis.live d ∧ edit.analysis.kinds.val[d.val]? = some (.Arith op l r))))
    (hnoBox : ∀ v raw, ins ≠ .BoxI64 v raw) :
    ∀ d ∈ verifierDestinations ins, d.val < edit.analysis.original.val_types.val.length ∧
      ¬ Known edit.analysis.live d := by
  intro d hdIn
  have hdLt : d.val < edit.analysis.original.val_types.val.length :=
    hpwf.defsInBounds _ edit.analysis.originalAt d (List.mem_flatMap.mpr
      ⟨oldBlk, List.mem_of_getElem? hold, List.mem_append_right _
        (List.mem_flatMap.mpr ⟨ins, List.mem_of_getElem? hins, hdIn⟩)⟩)
  refine ⟨hdLt, fun hkn => ?_⟩
  obtain ⟨_, k, hkAt, hkNe⟩ := env.known_kind hkn
  obtain ⟨k', hk', hcl⟩ := env.hkindCl (UScalar.cast .Usize d) (by rw [cast_usize]; exact hdLt)
  rw [cast_usize] at hk'; cases Option.some.inj (hk'.symm.trans hkAt)
  have huniq := hpwf.defsUnique _ edit.analysis.originalAt
  have hdefInB := hpwf.defsInBounds _ edit.analysis.originalAt
  have hdefSites := production_definitions huniq hdefInB edit.analysis.definitionSites
  have hbLt : b < edit.analysis.original.blocks.val.length := (List.getElem?_eq_some_iff.mp hold).1
  have hpLt : pos < oldBlk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
  have hblksB := hpwf.blocksBound _ edit.analysis.originalAt
  have hinsB := hpwf.instrsBound _ edit.analysis.originalAt oldBlk (List.mem_of_getElem? hold)
  have hbLt32 : b < 2 ^ 32 := by omega
  have hpLt32 : pos < 2 ^ 32 := by omega
  let bU : U32 := UScalar.ofNatCore b hbLt32
  let pU : U32 := UScalar.ofNatCore pos hpLt32
  obtain ⟨_, hcls⟩ := classify_int_value_ne_no hcl hkNe
  -- Obtain `defs[d] = some (.Instr bU pU)` from `production_definitions`
  have hdefHere : edit.analysis.defs.val[d.val]? = some (.Instr bU pU) := by
    -- Helper: `opt.ir.push_all xs.deref (Vec.new _) = ok xs`
    have hpushAll : ∀ (xs : alloc.vec.Vec ssa.ValId),
        opt.ir.push_all xs.deref (alloc.vec.Vec.new ssa.ValId) = ok xs := by
      intro xs
      have hloop : ∀ (i : Usize) (acc : alloc.vec.Vec ssa.ValId),
          i.val ≤ xs.val.length → acc.val = xs.val.take i.val →
          opt.ir.push_all_loop xs.deref acc i = ok xs := by
        intro i
        induction hrem : xs.val.length - i.val generalizing i with
        | zero =>
          intro acc hi hacc
          unfold opt.ir.push_all_loop; rw [loop]; unfold opt.ir.push_all_loop.body
          dsimp only
          have hnot : ¬ (i < Slice.len xs.deref) := by
            have hl : (Slice.len xs.deref).val = xs.val.length := by simp [Slice.len, BeamcProofs.Ssa.deref_val]
            change ¬ (i.val < (Slice.len xs.deref).val); omega
          rw [ite_eq_right hnot]; simp only [bind_ok]
          congr 1; apply alloc.vec.Vec.ext
          rw [hacc, List.take_of_length_le (by omega)]
        | succ m ih =>
          intro acc hi hacc
          unfold opt.ir.push_all_loop; rw [loop]; unfold opt.ir.push_all_loop.body
          dsimp only
          have hlt : i < Slice.len xs.deref := by
            have hl : (Slice.len xs.deref).val = xs.val.length := by simp [Slice.len, BeamcProofs.Ssa.deref_val]
            change i.val < (Slice.len xs.deref).val; omega
          rw [ite_eq_left hlt]
          have hiLt : i.val < xs.val.length := by omega
          have hget : Slice.index_usize xs.deref i = ok (xs.val[i.val]'hiLt) := by
            simp only [Slice.index_usize, Slice.getElem?_Usize_eq, BeamcProofs.Ssa.deref_val, List.getElem?_eq_getElem hiLt]
          rw [hget, bind_ok]
          have haccLen : acc.val.length < Usize.max := by
            have := xs.property; rw [hacc, List.length_take]; omega
          obtain ⟨acc1, hpush1, hval1⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
            (alloc.vec.Vec.push_spec acc (xs.val[i.val]'(by omega)) haccLen)
          rw [hpush1, bind_ok]
          obtain ⟨i1, hi1, hi1Val⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
            (UScalar.add_spec (x := i) (y := 1#usize) (by have := xs.property; scalar_tac))
          have h1u : (1#usize : Usize).val = 1 := rfl
          rw [hi1, bind_ok]; simp only [bind_ok]
          exact ih i1 (by omega) acc1 (by omega)
            (by rw [hval1, hacc, hi1Val, h1u, List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp)
      unfold opt.ir.push_all
      exact hloop 0#usize (alloc.vec.Vec.new ssa.ValId) (Nat.zero_le _) (by simp [alloc.vec.Vec.new])
    have hdefsOk : ∃ vs, opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok vs ∧ d ∈ vs.val := by
      cases ins with
      | ConstSmall dst _ | ConstFloatBits dst _ | ConstAtom dst _ | ConstNil dst
      | ConstLiteral dst _ | BoxI64 dst _ | UnboxI64 dst _ _
      | Add dst _ _ _ | Sub dst _ _ _ | Mul dst _ _ _ | IntDiv dst _ _ _ | IntRem dst _ _ _
      | CmpEq dst _ _ | CmpLt dst _ _ | Send dst _ _ _ | MakeTuple dst _ _ | MakeFun dst _ _
      | CallBif dst _ _ _ _ | CallFun dst _ _ _ | CallApply dst _ _ _ _
      | TupleGet dst _ _ | MakeCons dst _ _ | ConsHead dst _ | ConsTail dst _ =>
        simp only [verifierDestinations, List.mem_singleton] at hdIn
        subst hdIn
        obtain ⟨v', hv', hval'⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
          (alloc.vec.Vec.push_spec (alloc.vec.Vec.new ssa.ValId) d (by simp [alloc.vec.Vec.new]; scalar_tac))
        exact ⟨v', by simpa [opt.ir.instr_defs] using hv', by rw [hval']; simp [alloc.vec.Vec.new]⟩
      | RecvPeek d1 d2 =>
        obtain ⟨v1, hv1, hval1⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
          (alloc.vec.Vec.push_spec (alloc.vec.Vec.new ssa.ValId) d1 (by simp [alloc.vec.Vec.new]; scalar_tac))
        obtain ⟨v2, hv2, hval2⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
          (alloc.vec.Vec.push_spec v1 d2 (by rw [hval1]; simp [alloc.vec.Vec.new]; scalar_tac))
        refine ⟨v2, ?_, ?_⟩
        · simp [opt.ir.instr_defs, hv1, hv2]
        · rw [hval2, hval1]; simp only [alloc.vec.Vec.new]
          simpa [verifierDestinations] using hdIn
      | Prim dsts _ _ _ | CallDirect dsts _ _ _ =>
        simp only [verifierDestinations] at hdIn
        exact ⟨dsts, by simpa [opt.ir.instr_defs] using hpushAll dsts, hdIn⟩
      | RecvWait _ _ | RecvRemove | HeapCheck _ | RedsCheck _ | Line _ =>
        simp [verifierDestinations] at hdIn
    obtain ⟨vs, hvs, hdVs⟩ := hdefsOk
    exact hdefSites.instr (row := bU) (index := pU) (value := d) hold hins hvs hdVs
  cases k with
  | No => exact hkNe rfl
  | BitBin op l r => exact absurd rfl ((env.hnoBitOrFix d.val _ hkAt).1 op l r)
  | BitUn op x => exact absurd rfl ((env.hnoBitOrFix d.val _ hkAt).2.1 op x)
  | Fix => exact absurd rfl (env.hnoBitOrFix d.val _ hkAt).2.2.1
  | Div l r => exact absurd rfl ((env.hnoBitOrFix d.val _ hkAt).2.2.2.1 l r)
  | Rem l r => exact absurd rfl ((env.hnoBitOrFix d.val _ hkAt).2.2.2.2 l r)
  | Param =>
    obtain ⟨_, _, hdefAt, _⟩ := hcls; rw [cast_usize] at hdefAt
    cases Option.some.inj (hdefAt.symm.trans hdefHere)
  | Const c =>
    obtain ⟨b', idx', blk', w, hdefAt, hblk', hins'⟩ := hcls; rw [cast_usize] at hdefAt
    cases Option.some.inj (hdefAt.symm.trans hdefHere)
    cases Option.some.inj (hold.symm.trans hblk')
    have hinsEq := Option.some.inj (hins.symm.trans hins')
    rw [hinsEq] at hdIn; simp only [verifierDestinations, List.mem_singleton] at hdIn; subst hdIn
    exact hnot.1 d c hinsEq ⟨hkn, hkAt⟩
  | Box raw =>
    obtain ⟨b', idx', blk', w, hdefAt, hblk', hins'⟩ := hcls; rw [cast_usize] at hdefAt
    cases Option.some.inj (hdefAt.symm.trans hdefHere)
    cases Option.some.inj (hold.symm.trans hblk')
    exact hnoBox w raw (Option.some.inj (hins.symm.trans hins'))
  | Arith op l r =>
    obtain ⟨b', idx', blk', w, hdefAt, hblk', hins', _⟩ := hcls; rw [cast_usize] at hdefAt
    cases Option.some.inj (hdefAt.symm.trans hdefHere)
    cases Option.some.inj (hold.symm.trans hblk')
    have hinsEq := Option.some.inj (hins.symm.trans hins')
    have hwEq : d = w := by
      rw [hinsEq] at hdIn
      unfold arithmeticRow at hdIn
      split at hdIn
      · simp only [verifierDestinations, List.mem_singleton] at hdIn; exact hdIn
      · split at hdIn <;> (simp only [verifierDestinations, List.mem_singleton] at hdIn; exact hdIn)
    subst hwEq
    exact hnot.2 op d l r hinsEq ⟨hkn, hkAt⟩

theorem unboxInts_step_prim_inFi (runtime : Runtime World) (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {s t : State World} (hrel : env.UnboxIntsRel runtime s t)
    {b pos : Nat} {oldBlk midBlk newBlk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    {hbm : IntBlockMap edit.analysis.original.val_types.val.length
      edit.analysis.kinds edit.analysis.live edit.shadow oldBlk midBlk}
    {htr : Unbox.TerminatorRewrite edit.masks edit.shadow midBlk newBlk}
    {pbS pbT : PrimBlock} {ds : List ssa.ValId}
    (hmodS : s.frame.point.modAtom = env.modAtom)
    (hmodT : t.frame.point.modAtom = env.modAtom)
    (hold : edit.analysis.original.blocks.val[b]? = some oldBlk)
    (hmid : edit.rewritten.val[b]? = some midBlk)
    (hnew : edit.remapped.val[b]? = some newBlk)
    (hins : oldBlk.instrs.val[pos]? = some ins)
    (hch : hbm.chunks[pos]? = some [ins])
    (hnoBox : ∀ v raw, ins ≠ .BoxI64 v raw)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc edit.analysis.original env.base b + pos)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc env.after env.base b +
      intTargetOffset hbm.boxes hbm.chunks pos)
    (hhsS : s.frame.handlers = []) (hhsT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none)
    (hregs : env.UnboxIntsRegs b pos s.frame.regs t.frame.regs)
    (hcodeS : CoreToFullSsa.codeAt source s = some (.prim pbS))
    (hcodeT : CoreToFullSsa.codeAt target t = some (.prim pbT))
    (hop : pbS.op = pbT.op)
    (hargsEq : pbS.args.mapM (Operand.read s.frame.regs) = pbT.args.mapM (Operand.read t.frame.regs))
    (hrepS : pbS.replacements = ds.map (CoreToFullSsa.slot env.entry))
    (hrepT : pbT.replacements = ds.map (CoreToFullSsa.slot env.entry))
    (hdsSub : ∀ d ∈ ds, d ∈ verifierDestinations ins)
    (hdsPlain : ∀ d ∈ ds, d.val < edit.analysis.original.val_types.val.length ∧
      ¬ Known edit.analysis.live d)
    (hi64Eval : ∀ (vals results : List FullVal) (proc' : Process World) (tr : Trace),
      pbS.args.mapM (Operand.read s.frame.regs) = some vals →
      pbS.op.eval runtime s.currentModule s.process vals = .values results proc' tr →
      ∀ ind, env.factsInd = some ind →
      ∀ d v, (d, v) ∈ ds.zip results → ∀ a : Int64, v = .i64 a →
        ∀ vf lo hi, opt.facts.Facts.val facts fi d = ok vf →
          opt.facts.int_range vf = ok (some (lo, hi)) →
          lo.val ≤ a.toInt ∧ a.toInt ≤ hi.val)
    (hfail : match pbS.failBlock, pbT.failBlock with
      | none, none => True
      | some fS, some fT => ∃ (fb : ssa.BlockId) (oldFb : ssa.SsaBlock),
          Bsm.InstrFailBlock ins fb ∧
          edit.analysis.original.blocks.val[fb.val]? = some oldFb ∧
          oldFb.params.val = [] ∧
          fS = CoreToFullSsa.blockPc edit.analysis.original env.base fb.val ∧
          fT = CoreToFullSsa.blockPc env.after env.base fb.val
      | _, _ => False) :
    IntRankedStep runtime source target (env.UnboxIntsRel runtime) env.unboxIntsRank s t := by
  have hstepS : FullSsa.step runtime source s = execPrim runtime s pbS := by
    change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some b => exec runtime source s b) = _
    rw [hcodeS]; rfl
  have hstepT : FullSsa.step runtime target t = execPrim runtime t pbT := by
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some b => exec runtime target t b) = _
    rw [hcodeT]; rfl
  cases hreadT : pbT.args.mapM (Operand.read t.frame.regs) with
  | none =>
    apply intStep_stuck runtime env; simp only [hstepT, execPrim, hreadT]
  | some vals =>
    have hreadS : pbS.args.mapM (Operand.read s.frame.regs) = some vals := hargsEq.trans hreadT
    have hevalEq : pbS.op.eval runtime s.currentModule s.process vals =
        pbT.op.eval runtime t.currentModule t.process vals := by
      change pbS.op.eval runtime s.frame.point.modAtom s.process vals =
        pbT.op.eval runtime t.frame.point.modAtom t.process vals
      rw [hop, hmodS, hmodT, hrel.proc]
    cases hevalT : pbT.op.eval runtime t.currentModule t.process vals with
    | malformed =>
      apply intStep_stuck runtime env; simp only [hstepT, execPrim, hreadT, hevalT]
    | values results proc' tr =>
      have hevalS := hevalEq.trans hevalT
      have hbindIff : ∀ (r1 r2 : RegFile) (reps : List Nat) (vs : List FullVal),
          (bindResults r1 reps vs).isSome = (bindResults r2 reps vs).isSome := by
        intro r1 r2 reps vs; simp only [bindResults]; split <;> rfl
      cases hwrT : bindResults t.frame.regs (ds.map (CoreToFullSsa.slot env.entry)) results with
      | none =>
        apply intStep_stuck runtime env; simp only [hstepT, execPrim, hreadT, hevalT, hrepT, hwrT]
      | some rT' =>
        have hwrSEx : (bindResults s.frame.regs (ds.map (CoreToFullSsa.slot env.entry)) results).isSome = true := by
          rw [hbindIff s.frame.regs t.frame.regs, hwrT]; rfl
        obtain ⟨rS', hwrS⟩ := Option.isSome_iff_exists.mp hwrSEx
        simp only [execPrim, hreadS, hevalS, hrepS, hwrS] at hstepS
        simp only [execPrim, hreadT, hevalT, hrepT, hwrT] at hstepT
        have hposLt : pos < oldBlk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
        have hoffNext : intTargetOffset hbm.boxes hbm.chunks (pos + 1) =
            intTargetOffset hbm.boxes hbm.chunks pos + 1 := by
          rw [intTargetOffset_succ hch]; rfl
        have hregs' : env.UnboxIntsRegs b (pos + 1) rS' rT' := by
          rw [bindResults_eq_writeArguments _ _ _ hwrS, bindResults_eq_writeArguments _ _ _ hwrT]
          exact unboxIntsRegs_write_plain_list env hold hins hnoBox hdsSub hdsPlain
            (hi64Eval vals results proc' tr hreadS hevalS) hregs
        refine intStep_one runtime env hstepS hstepT rfl ⟨?_, hrel.stack, rfl, hrel.sReach.next hstepS⟩
        exact UnboxIntsEnv.UnboxIntsFrameRel.aligned b (pos + 1) oldBlk midBlk newBlk hbm htr
          hmodS hmodT hold hmid hnew (by omega)
          (by simp [State.advance, State.withRegs, State.atPc, hpcS, Nat.add_assoc])
          (by simp [State.advance, State.withRegs, State.atPc, hpcT, hoffNext, Nat.add_assoc])
          hregs' hhsS hhsT hcS hcT
    | failed exc proc' tr =>
      have hevalS := hevalEq.trans hevalT
      simp only [execPrim, hreadS, hevalS] at hstepS
      simp only [execPrim, hreadT, hevalT] at hstepT
      cases hfS : pbS.failBlock <;> cases hfT : pbT.failBlock <;> simp only [hfS, hfT] at hfail hstepS hstepT
      · have ⟨hstkS, hstkT⟩ := unboxIntsStack_handlers env hrel.stack
        rw [raise_eq_done (s := { s with process := proc' }) hhsS hstkS] at hstepS
        rw [raise_eq_done (s := { t with process := proc' }) hhsT hstkT] at hstepT
        simp only [TracedStep.prepend] at hstepS hstepT
        exact intStep_done runtime env hstepS hstepT rfl
      · rename_i fS fT
        obtain ⟨fb, oldFb, hfbPred, hfbAt, hempFb, rfl, rfl⟩ := hfail
        have hregsFb : env.UnboxIntsRegs fb.val 0 s.frame.regs t.frame.regs := by
          refine ⟨env.dom.reach_step_fail b pos oldBlk ins fb oldFb hold hins hfbPred hfbAt hregs.reach,
            hregs.agree, hregs.shadowInv, ?_, ?_⟩
          · intro v raw hkn hkBox hav
            obtain ⟨hvLt, _, _, _⟩ := env.known_kind hkn
            have hprev := env.dom.step_fail b pos oldBlk ins fb oldFb v raw hold hins hfbPred hfbAt hregs.reach
              (env.boxDef_of_kind_box hvLt hkBox) hav
            exact hregs.boxShadowInv v raw hkn hkBox hprev
          · intro ind hind
            have hsf := hregs.staticFacts ind hind
            refine ⟨ind.execFail b pos oldBlk ins fb hold hsf.exec hins hfbPred, ?_, hsf.i64RangeInv⟩
            intro v raw a hkn hraw hav ht
            refine hsf.rangeInv v raw a hkn hraw (fun r hkBox => ?_) ht
            obtain ⟨hvLt, _, _, _⟩ := env.known_kind hkn
            exact env.dom.step_fail b pos oldBlk ins fb oldFb v r hold hins hfbPred hfbAt hregs.reach
              (env.boxDef_of_kind_box hvLt hkBox) (hav r hkBox)
        have hfbLt : fb.val < edit.analysis.original.blocks.val.length :=
          (List.getElem?_eq_some_iff.mp hfbAt).1
        have hbackIff : CoreToFullSsa.blockPc edit.analysis.original env.base fb.val ≤ s.frame.point.pc ↔
            CoreToFullSsa.blockPc env.after env.base fb.val ≤ t.frame.point.pc := by
          have hposLt : pos < oldBlk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
          have hoffLe : intTargetOffset hbm.boxes hbm.chunks pos ≤ newBlk.instrs.val.length := by
            have hcode := congrArg (fun v => v.val) htr.code
            have hget := intTargetOffset_getElem (boxes := hbm.boxes) (chunks := hbm.chunks) hch (k := 0) rfl
            have := (List.getElem?_eq_some_iff.mp hget).1
            rw [hcode, hbm.instrsEq]; omega
          have hfbLtT : fb.val < env.after.blocks.val.length := by
            obtain ⟨_, _, _, _, _, hnewFb, _, _⟩ := env.block_layout_exact hfbLt
            exact (List.getElem?_eq_some_iff.mp hnewFb).1
          rw [hpcS, hpcT,
            blockPc_backedge_iff edit.analysis.original env.base hold (Nat.le_of_lt hposLt) hfbLt,
            blockPc_backedge_iff env.after env.base hnew hoffLe hfbLtT]
        have hframeFb := unboxInts_parameterless_block_frame env hfbAt hempFb hregsFb
        by_cases hle : CoreToFullSsa.blockPc edit.analysis.original env.base fb.val ≤ s.frame.point.pc
        · simp only [jump, State.atPc, State.charge, hle, hbackIff.mp hle, ↓reduceIte,
            TracedStep.prepend] at hstepS hstepT
          refine intStep_one runtime env hstepS hstepT rfl ⟨?_, hrel.stack, rfl, hrel.sReach.next hstepS⟩
          simpa only [hmodS, hmodT, hhsS, hhsT, hcS, hcT] using hframeFb
        · simp only [jump, State.atPc, hle, mt hbackIff.mpr hle, ↓reduceIte,
            TracedStep.prepend] at hstepS hstepT
          refine intStep_one runtime env hstepS hstepT rfl ⟨?_, hrel.stack, rfl, hrel.sReach.next hstepS⟩
          simpa only [hmodS, hmodT, hhsS, hhsT, hcS, hcT] using hframeFb

end Sites

end BeamcProofs.Opt.Extracted.UnboxScalar

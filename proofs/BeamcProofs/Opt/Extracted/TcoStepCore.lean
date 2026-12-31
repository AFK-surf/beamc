/-
  Front A-26: Zero-Callback Concrete Bridge for `opt.tco.tco` on `CoreToFullSsa.program`

  Part 3a (`TcoStepCore.lean`):
  - `TcoStepResult`: unified single-step finite + stuttering-progress bundle.
  - `blockPc` monotonicity & PC-separation lemmas.
  - Edge argument read/write helpers (`read_params_of_nodup`, `writeArguments_zip_slots`,
    `readArguments_zip_eq`, `readArguments_none_of_mapM_none`).
  - `tco_trampoline_step`: target-only trampoline jump (`rank 2 → 0/1`).
-/
import BeamcProofs.Opt.Extracted.TcoBridge

namespace BeamcProofs.Opt.Extracted.TcoConcrete

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Opt.Extracted (TailRewrite)
open ProgramSimulation (MatchStep Steps SameProcess)
open InstDceFull (readArguments writeArguments)

namespace TcoEnv

variable {p q : ssa.SsaProgram} {fi : Usize}
  {external : Exports} {source target : Program}
  {edit : TcoConcreteEdit p q fi} {hpwf : TcoProgramWf p fi external}
  {hsrc : CoreToFullSsa.program (funIndex := none) p external = some source}
  {htgt : CoreToFullSsa.program (funIndex := none) q external = some target}

/-! ### 1. Unified single-step bundle `TcoStepResult` -/

/-- Bundles finite `MatchStep` and stuttering-progress for a single target step. -/
structure TcoStepResult {World : Type} (runtime : Runtime World)
    (env : TcoEnv edit hpwf hsrc htgt) (s t : State World) : Prop where
  matched : MatchStep (FullSsa.step runtime source) env.TcoRel s (FullSsa.step runtime target t)
  progress : ∀ {obs t'}, FullSsa.step runtime target t = .next obs t' →
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      env.TcoRel s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents obs ∧
      (n = 0 → env.tcoRank t' s' < env.tcoRank t s)

theorem TcoStepResult.of_stuck {World : Type} {runtime : Runtime World}
    {env : TcoEnv edit hpwf hsrc htgt} {s t : State World}
    (ht : FullSsa.step runtime target t = .stuck) :
    TcoStepResult runtime env s t :=
  ⟨by rw [ht]; trivial, fun h => by rw [ht] at h; cases h⟩

theorem TcoStepResult.of_lockstep_next {World : Type} {runtime : Runtime World}
    {env : TcoEnv edit hpwf hsrc htgt} {s t s' t' : State World} {trS trT : Trace}
    (hs : FullSsa.step runtime source s = .next trS s')
    (ht : FullSsa.step runtime target t = .next trT t')
    (hev : eraseInternalEvents trS = eraseInternalEvents trT)
    (hrel : env.TcoRel s' t') :
    TcoStepResult runtime env s t :=
  ⟨by rw [ht]; exact ⟨trS, s', by simpa using Steps.next hs (.refl s'), hev, hrel⟩,
   fun h => by
     rw [ht] at h; cases h
     exact ⟨1, trS ++ [], s', .cons hs (.nil s'), hrel, by simpa using hev, fun h0 => by omega⟩⟩

theorem TcoStepResult.of_lockstep_done {World : Type} {runtime : Runtime World}
    {env : TcoEnv edit hpwf hsrc htgt} {s t : State World} {trS trT : Trace} {fin : Final}
    (hs : FullSsa.step runtime source s = .done trS fin)
    (ht : FullSsa.step runtime target t = .done trT fin)
    (hev : eraseInternalEvents trS = eraseInternalEvents trT) :
    TcoStepResult runtime env s t :=
  ⟨by rw [ht]; exact ⟨[], trS, s, .refl s, hs, by simpa using hev⟩,
   fun h => by rw [ht] at h; cases h⟩

theorem TcoStepResult.of_lockstep_blocked {World : Type} {runtime : Runtime World}
    {env : TcoEnv edit hpwf hsrc htgt} {s t s' t' : State World} {trS trT : Trace}
    (hs : FullSsa.step runtime source s = .blocked trS s')
    (ht : FullSsa.step runtime target t = .blocked trT t')
    (hev : eraseInternalEvents trS = eraseInternalEvents trT)
    (hrel : env.TcoRel s' t') :
    TcoStepResult runtime env s t :=
  ⟨by rw [ht]; exact ⟨[], trS, s, s', .refl s, hs, by simpa using hev, hrel⟩,
   fun h => by rw [ht] at h; cases h⟩

theorem TcoStepResult.of_stutter_next {World : Type} {runtime : Runtime World}
    {env : TcoEnv edit hpwf hsrc htgt} {s t t' : State World} {trT : Trace}
    (ht : FullSsa.step runtime target t = .next trT t')
    (hsilent : eraseInternalEvents trT = [])
    (hrel : env.TcoRel s t')
    (hrank : env.tcoRank t' s < env.tcoRank t s) :
    TcoStepResult runtime env s t :=
  ⟨by rw [ht]; exact ⟨[], s, .refl s, hsilent.symm, hrel⟩,
   fun h => by
     rw [ht] at h; cases h
     exact ⟨0, [], s, .nil s, hrel, hsilent.symm, fun _ => hrank⟩⟩

theorem charge_erase_eq {World : Type} (runtime : Runtime World) (reds cost : Nat) :
    eraseInternalEvents (Spec.charge runtime.sliceReds reds cost).1 = [] := by
  unfold Spec.charge
  split <;> simp [eraseInternalEvents, yieldTrace]

theorem sameProcess_charge {World : Type} (runtime : Runtime World)
    {pS pT : Process World} (hp : SameProcess pS pT) (cS cT : Nat) :
    SameProcess ({ pS with reds := (Spec.charge runtime.sliceReds pS.reds cS).2 })
      ({ pT with reds := (Spec.charge runtime.sliceReds pT.reds cT).2 }) := by
  dsimp only [SameProcess] at hp ⊢; exact hp

/-! ### 2. `blockPc` helpers & PC-separation lemmas -/

theorem blockPc_zero (f : ssa.SsaFunction) (base : Nat) :
    CoreToFullSsa.blockPc f base 0 = base := by
  simp [CoreToFullSsa.blockPc]

theorem blockPc_succ (f : ssa.SsaFunction) (base b : Nat) {blk : ssa.SsaBlock}
    (hb : f.blocks.val[b]? = some blk) :
    CoreToFullSsa.blockPc f base (b + 1) =
      CoreToFullSsa.blockPc f base b + blk.instrs.val.length + 1 := by
  unfold CoreToFullSsa.blockPc
  rw [List.take_add_one, hb]; simp

theorem blockPc_strict_mono (f : ssa.SsaFunction) (base : Nat) {b1 b2 : Nat}
    (hlt : b1 < b2) (hbound : b2 ≤ f.blocks.val.length) :
    CoreToFullSsa.blockPc f base b1 < CoreToFullSsa.blockPc f base b2 := by
  induction b2 with
  | zero => omega
  | succ k ih =>
    have hkLt : k < f.blocks.val.length := by omega
    have hbk : f.blocks.val[k]? = some (f.blocks.val[k]'hkLt) := List.getElem?_eq_getElem hkLt
    rw [blockPc_succ f base k hbk]
    by_cases h1 : b1 < k
    · have := ih h1 (by omega); omega
    · have h1e : b1 = k := by omega
      subst h1e; omega

theorem header_pc_gt_base (env : TcoEnv edit hpwf hsrc htgt) :
    env.base < env.tgtPc (env.targetBlock 0) 0 := by
  unfold tgtPc targetBlock
  simp only [↓reduceIte, Nat.add_zero]
  have hpos : 0 < edit.original.blocks.val.length :=
    (List.getElem?_eq_some_iff.mp edit.origEntryAt).1
  have hbound : edit.original.blocks.val.length ≤ edit.rewritten.blocks.val.length := by
    rw [edit.rewrittenLen, edit.relocatedLen]; omega
  rw [← blockPc_zero edit.rewritten env.base]
  exact blockPc_strict_mono edit.rewritten env.base hpos hbound

theorem body_after_charge_pc_ne_base (env : TcoEnv edit hpwf hsrc htgt)
    {b : Nat} {origBlk : ssa.SsaBlock}
    (hb : edit.original.blocks.val[b]? = some origBlk) :
    env.tgtPc (env.targetBlock b) (origBlk.instrs.val.length + 1) ≠ env.base := by
  unfold tgtPc
  have hlt : 0 < env.targetBlock b := by
    unfold targetBlock
    split
    · exact (List.getElem?_eq_some_iff.mp edit.origEntryAt).1
    · omega
  have hbound : env.targetBlock b ≤ edit.rewritten.blocks.val.length := by
    unfold targetBlock
    have := (List.getElem?_eq_some_iff.mp hb).1
    rw [edit.rewrittenLen, edit.relocatedLen]
    split <;> omega
  have hgt := blockPc_strict_mono edit.rewritten env.base hlt hbound
  rw [blockPc_zero] at hgt
  omega

theorem body_after_charge_not_charge_pc (env : TcoEnv edit hpwf hsrc htgt)
    {b : Nat} {origBlk : ssa.SsaBlock} {args : alloc.vec.Vec ssa.ValId}
    (hb : edit.original.blocks.val[b]? = some origBlk)
    (htm : origBlk.term = .TailCallDirect edit.original.id args)
    (hfit : edit.fits args = true)
    {b' : Nat} {origBlk' : ssa.SsaBlock} {args' : alloc.vec.Vec ssa.ValId}
    (hb' : edit.original.blocks.val[b']? = some origBlk')
    (htm' : origBlk'.term = .TailCallDirect edit.original.id args')
    (hfit' : edit.fits args' = true)
    (hch : edit.charges = false) :
    env.tgtPc (env.targetBlock b) (origBlk.instrs.val.length + 1) ≠
      env.tgtPc (env.targetBlock b') origBlk'.instrs.val.length := by
  intro heq
  unfold tgtPc at heq
  have hrewLen : ∀ x ob a, edit.original.blocks.val[x]? = some ob →
      ob.term = .TailCallDirect edit.original.id a →
      edit.fits a = true →
      ∃ rb, edit.rewritten.blocks.val[env.targetBlock x]? = some rb ∧
        rb.instrs.val.length = ob.instrs.val.length + 1 := by
    intro x ob a hxo hxt hxf
    obtain ⟨relB, hrelAt, _, hrelILen, _, hrelT⟩ := edit.blockRel x ob hxo
    obtain ⟨_, rewB, hrewAt, htr⟩ := edit.blockRewrite _ relB hrelAt
    have hrelTm : relB.term = .TailCallDirect edit.original.id a := by
      rw [hxt] at hrelT; simp [opt.ir.term_remap_blocks] at hrelT; exact hrelT.symm
    unfold TailRewrite at htr
    simp only [hrelTm, hxf, and_self, ↓reduceIte, hch, Bool.false_eq_true] at htr
    exact ⟨rewB, hrewAt, by simp [htr.2.2.2.2, hrelILen]⟩
  obtain ⟨rewB, hrewB, hrewBLen⟩ := hrewLen b origBlk args hb htm hfit
  obtain ⟨rewB', hrewB', hrewBLen'⟩ := hrewLen b' origBlk' args' hb' htm' hfit'
  by_cases hcmp : env.targetBlock b = env.targetBlock b'
  · have hbe : b = b' := by
      unfold targetBlock at hcmp
      have h1 := (List.getElem?_eq_some_iff.mp hb).1
      have h2 := (List.getElem?_eq_some_iff.mp hb').1
      by_cases hb0 : b = 0 <;> by_cases hb'0 : b' = 0 <;> simp_all
    subst hbe
    cases Option.some.inj (hb.symm.trans hb')
    omega
  · by_cases hlt : env.targetBlock b < env.targetBlock b'
    · have hsucc := blockPc_succ edit.rewritten env.base (env.targetBlock b) hrewB
      have hle : CoreToFullSsa.blockPc edit.rewritten env.base (env.targetBlock b + 1) ≤
          CoreToFullSsa.blockPc edit.rewritten env.base (env.targetBlock b') := by
        by_cases he : env.targetBlock b + 1 = env.targetBlock b'
        · rw [he]
        · have hb'Lt : env.targetBlock b' ≤ edit.rewritten.blocks.val.length := by
            have := (List.getElem?_eq_some_iff.mp hrewB').1; omega
          exact Nat.le_of_lt (blockPc_strict_mono edit.rewritten env.base (by omega) hb'Lt)
      omega
    · have hgt : env.targetBlock b' < env.targetBlock b := by omega
      have hsucc := blockPc_succ edit.rewritten env.base (env.targetBlock b') hrewB'
      have hle : CoreToFullSsa.blockPc edit.rewritten env.base (env.targetBlock b' + 1) ≤
          CoreToFullSsa.blockPc edit.rewritten env.base (env.targetBlock b) := by
        by_cases he : env.targetBlock b' + 1 = env.targetBlock b
        · rw [he]
        · have hbLt : env.targetBlock b ≤ edit.rewritten.blocks.val.length := by
            have := (List.getElem?_eq_some_iff.mp hrewB).1; omega
          exact Nat.le_of_lt (blockPc_strict_mono edit.rewritten env.base (by omega) hbLt)
      omega

/-! ### 3. Edge argument read/write helpers -/

theorem read_params_of_nodup (ps : List ssa.ValId) (hnodup : ps.Nodup) (regs : RegFile) :
    ∀ vals, (ps.map (CoreToFullSsa.operand ps)).mapM (Operand.read regs) = some vals →
      vals.length = ps.length ∧ ∀ k, k < ps.length → regs k = vals[k]? := by
  have hgen : ∀ (xs : List ssa.ValId) (off : Nat) (vals : List FullVal),
      (∀ j, j < xs.length → ∃ v, xs[j]? = some v ∧ CoreToFullSsa.slot ps v = off + j) →
      (xs.map (CoreToFullSsa.operand ps)).mapM (Operand.read regs) = some vals →
      vals.length = xs.length ∧ ∀ j, j < xs.length → regs (off + j) = vals[j]? := by
    intro xs
    induction xs with
    | nil =>
      intro off vals _ hm
      simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
      cases hm; exact ⟨rfl, fun _ hj => by simp at hj⟩
    | cons x rest ih =>
      intro off vals hslots hm
      simp only [List.map_cons, List.mapM_cons, Option.pure_def, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at hm
      obtain ⟨v0, hv0, vs, hvs, hvalsEq⟩ := hm
      cases hvalsEq
      obtain ⟨x', hx', hsl0⟩ := hslots 0 (by simp)
      cases Option.some.inj hx'
      have hrestSlots : ∀ j, j < rest.length → ∃ v, rest[j]? = some v ∧ CoreToFullSsa.slot ps v = (off + 1) + j := by
        intro j hj
        obtain ⟨v, hv, hsl⟩ := hslots (j + 1) (by simp; omega)
        exact ⟨v, by simpa using hv, by omega⟩
      obtain ⟨hlen, hrest⟩ := ih (off + 1) vs hrestSlots hvs
      refine ⟨by simp [hlen], fun j hj => ?_⟩
      cases j with
      | zero => simpa [CoreToFullSsa.operand, Operand.read, hsl0] using hv0
      | succ j' =>
        have := hrest j' (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this
  intro vals hm
  have hslots : ∀ j, j < ps.length → ∃ v, ps[j]? = some v ∧ CoreToFullSsa.slot ps v = 0 + j := by
    intro j hj
    refine ⟨ps[j]'hj, List.getElem?_eq_getElem hj, ?_⟩
    simpa using slot_entry_param hnodup (List.getElem?_eq_getElem hj)
  obtain ⟨hlen, hregs⟩ := hgen ps 0 vals hslots hm
  exact ⟨hlen, fun k hk => by simpa using hregs k hk⟩

theorem writeArguments_zip_slots {ps : List ssa.ValId} (hnodup : ps.Nodup)
    (entry : List ssa.ValId) {vals : List FullVal} (hlen : ps.length = vals.length)
    (regs : RegFile) :
    ∀ (k : Nat) (v : ssa.ValId), ps[k]? = some v →
      writeArguments regs ((ps.map (CoreToFullSsa.slot entry)).zip vals)
        (CoreToFullSsa.slot entry v) = vals[k]? := by
  have hslotsNodup : (ps.map (CoreToFullSsa.slot entry)).Nodup :=
    hnodup.map (fun _ _ h => CoreToFullSsa.slot_injective entry h)
  have hgen : ∀ (slots : List Nat) (vs : List FullVal) (r : RegFile),
      slots.Nodup → slots.length = vs.length →
      ∀ (k s : Nat), slots[k]? = some s → writeArguments r (slots.zip vs) s = vs[k]? := by
    intro slots
    induction slots with
    | nil => intro _ _ _ _ _ _ hs; simp at hs
    | cons d rest ih =>
      intro vs r hnd hl k s hs
      cases vs with
      | nil => simp at hl
      | cons val vs =>
        obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        have hl' : rest.length = vs.length := by simpa using hl
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hs; cases hs
          have hnotMem : ∀ (xs : List Nat) (ys : List FullVal) (r0 : RegFile),
              d ∉ xs → writeArguments r0 (xs.zip ys) d = r0 d := by
            intro xs
            induction xs with
            | nil => intro _ _ _; rfl
            | cons x xs ihx =>
              intro ys r0 hnm
              cases ys with
              | nil => rfl
              | cons y ys =>
                have hne : x ≠ d := fun h => hnm (h ▸ List.mem_cons_self ..)
                have hnm' : d ∉ xs := fun h => hnm (List.mem_cons_of_mem _ h)
                change writeArguments (r0.write x y) (xs.zip ys) d = r0 d
                rw [ihx ys (r0.write x y) hnm']
                simp [RegFile.write, hne]
          change writeArguments (r.write d val) (rest.zip vs) d = some val
          rw [hnotMem rest vs (r.write d val) hnot]
          simp [RegFile.write]
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hs
          exact ih vs (r.write d val) hnd' hl' k' s hs
  intro k v hk
  have hmapAt : (ps.map (CoreToFullSsa.slot entry))[k]? = some (CoreToFullSsa.slot entry v) := by
    rw [List.getElem?_map, hk]; rfl
  exact hgen (ps.map (CoreToFullSsa.slot entry)) vals regs hslotsNodup (by simp [hlen]) k _ hmapAt

theorem readArguments_zip_eq (slots : List Nat) (ops : List Operand) (regs : RegFile)
    (vals : List FullVal) (hlen : slots.length = ops.length)
    (hread : ops.mapM (Operand.read regs) = some vals) :
    readArguments regs (slots.zip ops) = some (slots.zip vals) := by
  induction slots generalizing ops vals with
  | nil =>
    cases ops with
    | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hread
      cases hread; rfl
    | cons _ _ => simp at hlen
  | cons d rest ih =>
    cases ops with
    | nil => simp at hlen
    | cons op ops =>
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hread
      obtain ⟨v, hv, vs, hvs, hveq⟩ := hread
      cases hveq
      have htail := ih ops vs (by simpa using hlen) hvs
      simp only [List.zip_cons_cons, readArguments, List.mapM_cons, hv, Option.pure_def,
        Option.bind_eq_bind]
      rw [show (List.zip rest ops).mapM (fun (dst, operand) => (operand.read regs).map (dst, ·)) =
          some (rest.zip vs) from htail]
      rfl

theorem readArguments_none_of_mapM_none (slots : List Nat) (ops : List Operand) (regs : RegFile)
    (hlen : slots.length = ops.length) (hnone : ops.mapM (Operand.read regs) = none) :
    readArguments regs (slots.zip ops) = none := by
  cases hra : readArguments regs (slots.zip ops) with
  | none => rfl
  | some bs =>
    exfalso
    have hgen : ∀ (ss : List Nat) (os : List Operand), ss.length = os.length →
        (readArguments regs (ss.zip os)).isSome → (os.mapM (Operand.read regs)).isSome := by
      intro ss
      induction ss with
      | nil => intro os hl _; cases os with | nil => rfl | cons _ _ => simp at hl
      | cons _ ss ih =>
        intro os hl hsome
        cases os with
        | nil => simp at hl
        | cons op os =>
          simp only [List.zip_cons_cons, readArguments, List.mapM_cons, Option.pure_def,
            Option.bind_eq_bind] at hsome ⊢
          cases hro : op.read regs with
          | none => simp [hro] at hsome
          | some _ =>
            simp only [hro, Option.map_some, Option.bind_some] at hsome ⊢
            cases hrt : (ss.zip os).mapM (fun (d, o) => (o.read regs).map (d, ·)) with
            | none => simp [hrt] at hsome
            | some _ =>
              have := ih os (by simpa using hl) (by simp [readArguments, hrt])
              cases hmo : os.mapM (Operand.read regs) with
              | none => simp [hmo] at this
              | some _ => rfl
    have hsome := hgen slots ops hlen (by simp [hra])
    simp [hnone] at hsome

theorem zip_map_pair {α β γ δ : Type} (f : α → γ) (g : β → δ) (xs : List α) (ys : List β) :
    (xs.zip ys).map (fun x => (f x.1, g x.2)) = (xs.map f).zip (ys.map g) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [ih]

theorem jump_eq_charge {World : Type} (runtime : Runtime World) (s : State World) (dst : Nat) :
    jump runtime s dst =
      let cost := if dst ≤ s.frame.point.pc then 1 else 0
      .next (Spec.charge runtime.sliceReds s.process.reds cost).1
        { (s.atPc dst) with process := { s.process with reds := (Spec.charge runtime.sliceReds s.process.reds cost).2 } } := by
  unfold jump
  split
  · simp [State.charge, State.atPc]
  · simp [Spec.charge, State.atPc]

theorem read_const_bool_true (regs : RegFile) :
    Operand.read regs (.constant (.bool true)) = some (.bool true) := rfl

/-! ### 4. Trampoline step -/

/-- Target-only trampoline step: `(modAtom, base)` jumps to `header` (`targetBlock 0`),
installing `origEntry.params` into `slot entryT` and dropping `tcoRank` from `2` to `≤ 1`. -/
theorem tco_trampoline_step {World : Type} (runtime : Runtime World)
    (env : TcoEnv edit hpwf hsrc htgt) {s t : State World}
    (hsPt : s.frame.point = ⟨env.modAtom, env.base⟩)
    (htPt : t.frame.point = ⟨env.modAtom, env.base⟩)
    (htrampRegs : env.TrampRegs s.frame.regs t.frame.regs)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none)
    (hstack : List.Forall₂ env.TcoContRel s.stack t.stack)
    (hproc : SameProcess s.process t.process) :
    TcoStepResult runtime env s t := by
  have htramp := edit.trampoline_rewritten
  obtain ⟨tmT, hoffT, htmT, harrT, _⟩ :=
    function_block_term_at env.info.funcT env.rewEntry_head htramp
  have hplacedT := env.info.placedT (CoreToFullSsa.blockPc edit.rewritten env.base 0 - env.base + 0) hoffT
  simp only [blockPc_zero, Nat.sub_self, Nat.add_zero, alloc.vec.Vec.new] at hplacedT harrT htmT
  have hcodeT : (target.blocks t.currentModule)[t.frame.point.pc]? = some (.control tmT) := by
    simp only [State.currentModule, htPt, harrT ▸ hplacedT]
  obtain ⟨rel0, hrel0, hrel0Par, _, _, _⟩ := edit.blockRel 0 edit.origEntry edit.origEntryAt
  obtain ⟨_, rew0, hrew0, htr0⟩ := edit.blockRewrite _ rel0 hrel0
  have hrew0Par : rew0.params = edit.origEntry.params := by
    have h1 : rew0.params = rel0.params := by
      unfold TailRewrite at htr0
      split at htr0
      · split at htr0
        · exact htr0.2.2.1
        · rw [htr0.2]
      · rw [htr0.2]
    exact h1.trans hrel0Par
  have hhdrAt : edit.rewritten.blocks.val[edit.header.val]? = some rew0 := by
    rw [edit.headerVal]; simpa using hrew0
  simp only [CoreToFullSsa.term, CoreToFullSsa.edge, hhdrAt, Option.bind_eq_bind,
    Option.bind_some, hrew0Par, edit.paramsLen, ↓reduceIte, Option.pure_def, Option.some.injEq] at htmT
  subst tmT
  cases hread : (edit.params.val.map (CoreToFullSsa.operand edit.params.val)).mapM
      (Operand.read t.frame.regs) with
  | none =>
    have hstepT : FullSsa.step runtime target t = .stuck := by
      unfold FullSsa.step; rw [hcodeT]
      simp only [exec, execTerm, read_const_bool_true, ↓reduceIte, execEdge, zip_map_pair]
      have hnone := readArguments_none_of_mapM_none
        (edit.origEntry.params.val.map (CoreToFullSsa.slot edit.params.val))
        (edit.params.val.map (CoreToFullSsa.operand edit.params.val))
        t.frame.regs (by simp [edit.paramsLen]) hread
      unfold readArguments at hnone
      rw [hnone]
    exact TcoStepResult.of_stuck hstepT
  | some vals =>
    obtain ⟨hvalsLen, htRegsEq⟩ := read_params_of_nodup edit.params.val edit.paramsNodup t.frame.regs vals hread
    have hvalsLenS : vals.length = edit.origEntry.params.val.length := hvalsLen.trans edit.paramsLen
    let regs' := writeArguments t.frame.regs
      ((edit.origEntry.params.val.map (CoreToFullSsa.slot edit.params.val)).zip vals)
    have hnodupS := hpwf.entryParamsNodup edit.original edit.origEntry edit.sourceFn edit.origEntryAt
    have hbodyRegs : env.BodyRegs 0 0 s.frame.regs regs' := by
      intro v _ hdef
      have hvMem : v ∈ edit.origEntry.params.val := env.defUse.entry_def edit.origEntry edit.origEntryAt v hdef
      obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hvMem
      have hkAt : edit.origEntry.params.val[k]? = some v := by rw [List.getElem?_eq_getElem hkLt, hkEq]
      have hslS : CoreToFullSsa.slot env.entryS v = k := slot_entry_param hnodupS hkAt
      rw [hslS, htrampRegs k hkLt, htRegsEq k (by omega)]
      exact (writeArguments_zip_slots hnodupS edit.params.val hvalsLenS.symm t.frame.regs k v hkAt).symm
    have hra := readArguments_zip_eq
      (edit.origEntry.params.val.map (CoreToFullSsa.slot edit.params.val))
      (edit.params.val.map (CoreToFullSsa.operand edit.params.val))
      t.frame.regs vals (by simp [edit.paramsLen]) hread
    set cost := if CoreToFullSsa.blockPc edit.rewritten env.base edit.header.val ≤ t.frame.point.pc then 1 else 0
    let tBase := (t.withRegs regs').atPc (CoreToFullSsa.blockPc edit.rewritten env.base edit.header.val)
    let tNext : State World := { tBase with process := { t.process with reds := (Spec.charge runtime.sliceReds t.process.reds cost).2 } }
    have hstepT' : FullSsa.step runtime target t =
        .next (Spec.charge runtime.sliceReds t.process.reds cost).1 tNext := by
      unfold FullSsa.step; rw [hcodeT]
      simp only [exec, execTerm, read_const_bool_true, ↓reduceIte, execEdge, zip_map_pair]
      unfold readArguments at hra
      rw [hra]
      simp only [jump_eq_charge, State.withRegs, regs', writeArguments, tNext, tBase, cost, base]
    have hgtBase : env.base < env.tgtPc (env.targetBlock 0) 0 := env.header_pc_gt_base
    have hrelNext : env.TcoRel s tNext := by
      refine ⟨.body 0 0 edit.origEntry rel0 rew0 edit.origEntryAt (by simpa [targetBlock] using hrel0)
        (by simpa [targetBlock] using hrew0) (Nat.zero_le _) (by simpa [srcPc, blockPc_zero] using hsPt)
        ?_ hbodyRegs hhS hhT hcS hcT, hstack, sameProcess_charge runtime hproc 0 cost⟩
      simp only [tNext, tBase, State.atPc, State.withRegs, tgtPc, targetBlock, ↓reduceIte, Nat.add_zero, edit.headerVal]
      have : t.frame.point.modAtom = env.modAtom := by rw [htPt]
      rw [this]
    have hrankDrop : env.tcoRank tNext s < env.tcoRank t s := by
      unfold tcoRank
      simp only [htPt, ↓reduceIte]
      have hne : tNext.frame.point ≠ ⟨env.modAtom, env.base⟩ := by
        intro heq
        have hpcEq := congrArg Point.pc heq
        have : env.tgtPc (env.targetBlock 0) 0 = env.base := by
          simpa [tNext, tBase, State.atPc, State.withRegs, tgtPc, targetBlock, edit.headerVal] using hpcEq
        omega
      simp only [hne, ↓reduceIte]
      split <;> omega
    exact TcoStepResult.of_stutter_next hstepT' (charge_erase_eq runtime t.process.reds cost) hrelNext hrankDrop

end TcoEnv

end BeamcProofs.Opt.Extracted.TcoConcrete

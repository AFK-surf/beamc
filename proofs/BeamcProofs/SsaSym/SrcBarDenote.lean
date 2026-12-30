import BeamcProofs.SsaSym.SrcRowBarrier

/-!
# The src environment after a paired barrier (EVENT-STEP's src side; LV)

`envDenote_bar`: when the row that pairs a barrier has returned, with its value `v` written to the row's
destination, the walk's environment at the next row denotes the registers. The row defines at most one
value (`bar_row_dests`; `GetException` defines three: `envDenote_writes`); the walk binds it to the barrier's result, a node that denotes `v`.
-/

namespace BeamcProofs.SsaSym.Ext

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations)

private theorem baseRecipe_ne_effect {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat}
    {ds : List ssa.ValId} (hcd : ∀ d fn a e, ins ≠ .CallDirect d fn a e) :
    baseRecipe f ins args ≠ .effect ds := by
  cases ins with
  | CallDirect d fn a e => exact absurd rfl (hcd d fn a e)
  | Prim _ pop _ _ => cases pop <;> (simp only [baseRecipe]; (repeat' split) <;> simp)
  | _ => simp only [baseRecipe] <;> (repeat' split) <;> simp

private theorem extRecipe_ne_effect {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat}
    {ds : List ssa.ValId} (hcd : ∀ d fn a e, ins ≠ .CallDirect d fn a e) :
    extRecipe f ins args ≠ .effect ds := by
  cases ins with
  | Prim dsts pop pargs fl =>
    cases pop <;> simp only [extRecipe] <;> (repeat' split) <;>
      first | (simp; done) | exact baseRecipe_ne_effect hcd
  | _ =>
    simp only [extRecipe]
    exact baseRecipe_ne_effect hcd

theorem recipe_effect_dests {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat}
    {ds : List ssa.ValId} (h : recipe f ins args = .effect ds) :
    verifierDestinations ins = ds ∧
      ((∀ d a x, ins ≠ .Prim d .GetException a x) →
        (∀ d a x, ins ≠ .Prim d .MapGetElements a x) → ds.length ≤ 1) ∧
      ∀ d n, baseRecipe f ins [] ≠ .pure d (.leaf n) := by
  cases ins with
  | Prim dsts pop pargs fl =>
    have hcd : ∀ d fn a e, ssa.SsaInstr.Prim dsts pop pargs fl ≠ .CallDirect d fn a e :=
      fun _ _ _ _ h => by cases h
    cases pop <;> simp only [recipe] at h
    all_goals try exact absurd h (extRecipe_ne_effect hcd)
    case IsFunctionArity | HasMapFields | MapPutAssoc | MapPutExact =>
      by_cases hc : fl.isNone && decide (dsts.val.length = 1)
      · simp only [hc, ↓reduceIte, Recipe.effect.injEq] at h
        subst h
        have hlen : dsts.val.length = 1 := by simp_all
        refine ⟨by simp [verifierDestinations], fun _ _ => by omega,
          fun d n => by simp only [baseRecipe]; (repeat' split) <;> simp_all⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
    case MapGetElements =>
      by_cases hc : decide (2 ≤ pargs.val.length ∧ dsts.val.length = pargs.val.length - 1)
      · simp only [hc, ↓reduceIte] at h
        cases fl with
        | none =>
          simp only [Recipe.effect.injEq] at h; subst h
          exact ⟨by simp [verifierDestinations], fun _ nm => absurd rfl (nm _ _ _),
            fun d n => by simp only [baseRecipe]; (repeat' split) <;> simp_all⟩
        | some e => cases h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
    case GetException =>
      by_cases hc : fl.isNone && decide (dsts.val.length = 3)
      · simp only [hc, ↓reduceIte, Recipe.effect.injEq] at h
        subst h
        exact ⟨by simp [verifierDestinations], fun ng _ => absurd rfl (ng _ _ _),
          fun d n => by simp only [baseRecipe]; (repeat' split) <;> simp_all⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
    case ReRaise =>
      by_cases hc : fl.isNone && decide (dsts.val.length = 0)
      · simp only [hc, ↓reduceIte, Recipe.effect.injEq] at h
        subst h
        have hlen : dsts.val.length = 0 := by simp_all
        refine ⟨by simp [verifierDestinations], fun _ _ => by omega,
          fun d n => by simp only [baseRecipe]; (repeat' split) <;> simp_all⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | CallDirect dsts fn pargs exc =>
    simp only [recipe, extRecipe, baseRecipe] at h
    by_cases hc : exc.isSome || decide (dsts.val.length > 1)
    · simp only [hc, ↓reduceIte] at h; cases h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Recipe.effect.injEq] at h
      subst h
      refine ⟨by simp [verifierDestinations], fun _ _ => ?_,
        fun d n => by simp only [baseRecipe]; (repeat' split) <;> simp⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hc
      exact hc.2
  | CallBif dst _ _ _ fl =>
    cases fl <;> simp only [recipe] at h <;> try cases h
    exact ⟨by simp [verifierDestinations], fun _ _ => by simp, fun d n => by simp [baseRecipe]⟩
  | CallApply dst _ _ _ fl =>
    cases fl <;> simp only [recipe] at h
    · simp only [Recipe.effect.injEq] at h; subst h
      exact ⟨by simp [verifierDestinations], fun _ _ => by simp, fun d n => by simp [baseRecipe]⟩
    · exact absurd h (extRecipe_ne_effect (fun _ _ _ _ he => by cases he))
  | CallFun dst _ _ fl =>
    cases fl <;> simp only [recipe] at h
    · simp only [Recipe.effect.injEq] at h; subst h
      exact ⟨by simp [verifierDestinations], fun _ _ => by simp, fun d n => by simp [baseRecipe]⟩
    · exact absurd h (extRecipe_ne_effect (fun _ _ _ _ he => by cases he))
  | Send dst _ _ _ =>
    simp only [recipe, Recipe.effect.injEq] at h; subst h
    exact ⟨by simp [verifierDestinations], fun _ _ => by simp, fun d n => by simp [baseRecipe]⟩
  | MakeFun dst _ _ =>
    simp only [recipe, Recipe.effect.injEq] at h; subst h
    exact ⟨by simp [verifierDestinations], fun _ _ => by simp, fun d n => by simp [baseRecipe]⟩
  | _ =>
    simp only [recipe] at h
    exact absurd h (extRecipe_ne_effect (fun _ _ _ _ he => by cases he))

theorem recipe_raising_dests {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat} {d t u}
    (h : recipe f ins args = .raising d t u) :
    verifierDestinations ins = [d] ∧ ∀ d' n, baseRecipe f ins [] ≠ .pure d' (.leaf n) := by
  obtain ⟨lhs, rhs, rfl | rfl | rfl, -⟩ := recipe_raising_arith h <;>
    refine ⟨by simp [verifierDestinations], fun d' n => ?_⟩ <;>
    simp only [baseRecipe] <;> (repeat' split) <;> simp

/-- **A row that pairs a barrier defines at most one value** (`GetException`: three), what the walk binds, and is no
constant. An `Add` / `Sub` grows its nodes, every other such row none. -/
theorem bar_row_dests {ar1 ar2 : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr}
    {args : Slice U32} {s3 : ssa_sym.ssa.InstrSym} {key}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2))
    (nov : ar2.overflow = false) (bound : (absArena ar2).length < NONE)
    (hk : s3.kind = .Raising ∨ s3.kind = .Effect)
    (hkey : BeamcCore.CertCheck.certcheck_mach.path_check.barrier_key ins = ok (some key)) :
    s3.defs.val.map (·.1) = verifierDestinations ins ∧
      ((∀ d a x, ins ≠ .Prim d .GetException a x) →
        (∀ d a x, ins ≠ .Prim d .MapGetElements a x) → (verifierDestinations ins).length ≤ 1) ∧
      absArena ar1 <+: absArena ar2 ∧ ∀ d n, baseRecipe f ins [] ≠ .pure d (.leaf n) := by
  have rel := instr_sym_realizes h nov bound
  have RR := rel.2.resolve_left (by rcases hk with hk | hk <;> simp [absInstrSym, absKind, hk])
  cases hrc : recipe f ins (args.val.map (·.val)) <;> rw [hrc] at RR <;> simp only [RecipeR] at RR
  case effect ds =>
    obtain ⟨h1, h2, h3⟩ := recipe_effect_dests hrc
    refine ⟨?_, by rw [h1]; exact h2, rel.1, h3⟩
    have e2 := congrArg InstrSym.defs RR.2
    simp only [absInstrSym] at e2
    have e3 := congrArg (List.map Prod.fst) e2
    simp only [List.map_map] at e3
    rw [h1]
    simpa [Function.comp_def] using e3
  case raising d t u =>
    obtain ⟨h1, h3⟩ := recipe_raising_dests hrc
    obtain ⟨_, i, _, -, -, e⟩ := RR
    refine ⟨?_, by rw [h1]; simp, rel.1, h3⟩
    have e2 := congrArg InstrSym.defs e
    simp only [absInstrSym] at e2
    have e3 := congrArg (List.map Prod.fst) e2
    simp only [List.map_map] at e3
    rw [h1]
    simpa [Function.comp_def] using e3
  case effectExit d x =>
    -- a `CallBif` with an exception edge (U1)
    obtain ⟨m, fn, xs, rfl⟩ := recipe_effectExit hrc
    refine ⟨?_, fun _ _ => by simp [verifierDestinations], rel.1, fun d' n h => by simp [baseRecipe] at h⟩
    have e2 := congrArg InstrSym.defs RR.2
    simp only [absInstrSym] at e2
    have e3 := congrArg (List.map Prod.fst) e2
    simp only [List.map_map] at e3
    simpa [Function.comp_def, verifierDestinations] using e3
  case effectExits ds x =>
    -- `MapGetElements` with an exception edge
    obtain ⟨dvec, avec, rfl⟩ := recipe_effectExits hrc
    have h1 : ds = dvec.val := by
      simp only [recipe] at hrc
      split at hrc <;> cases hrc
      rfl
    refine ⟨?_, fun _ hnm => absurd rfl (hnm dvec avec _), by rw [RR.1], fun d' n h => by simp [baseRecipe] at h⟩
    have e2 := congrArg InstrSym.defs RR.2
    simp only [absInstrSym] at e2
    have e3 := congrArg (List.map Prod.fst) e2
    simp only [List.map_map] at e3
    simpa [Function.comp_def, verifierDestinations, h1] using e3
  all_goals (exfalso; rcases hk with hk | hk <;> simp_all [absInstrSym, absKind, InstrSym.other])

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **`EnvDenote` after a paired barrier's row**, whose results the walk bound to the row's
destinations (`Binds`): the destination's register holds the value the barrier's result denotes. -/
theorem envDenote_bar {ar ar' : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {ps ps1 ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {regs regs' : RegFile} {b k : Nat}
    {blk : ssa.SsaBlock} {ins : ssa.SsaInstr} {rs : List U32}
    (env : EnvDenote ar E f entry ps regs (b, k)) (pre : ar <+: ar')
    (hb : f.blocks.val[b]? = some blk) (hk : blk.instrs.val[k]? = some ins) (uniq : UniqueDefs f)
    (one : (verifierDestinations ins).length ≤ 1) (len : (verifierDestinations ins).length = rs.length)
    (nc : ∀ d n, baseRecipe f ins [] ≠ .pure d (.leaf n))
    (same : envOf ps1 = envOf ps ∧ ps1.readable = ps.readable)
    (bind : Binds ps1 ps' (verifierDestinations ins) rs)
    -- the row's one value, if it has one: its node, its register
    (val : ∀ d r, verifierDestinations ins = [d] → rs = [r] → ∃ v, r.val < ar'.length ∧ r.val ≠ NONE ∧
      denote ar' E r.val = some v ∧ (laneOf f ar' r.val).map valTypeCode = (valType f d).map valTypeCode ∧
      regs' = regs.write (slot entry d) v)
    (none' : verifierDestinations ins = [] → regs' = regs) (rf : RawFlow f)
    (ng : ∀ d a x, ins ≠ .Prim d .GetException a x) :
    EnvDenote ar' E f entry ps' regs' (b, k + 1) := by
  obtain ⟨b1, b2⟩ := bind
  have hread : ps'.readable = ps.readable := by rw [b2]; exact same.2
  rcases hd : verifierDestinations ins with _ | ⟨d, _ | ⟨d2, t⟩⟩
  · rw [none' hd]
    refine envDenote_skip env pre hb hk hd ?_ hread
    rw [b1, hd]; simpa using same.1
  · rw [hd] at len
    obtain ⟨r, rfl⟩ : ∃ r, rs = [r] := List.length_eq_one_iff.mp (by simpa using len.symm)
    obtain ⟨v, h1, h2, h3, h4, rfl⟩ := val d r hd rfl
    refine envDenote_define env pre hb hk hd uniq h1 h3 h2 ?_ hread (fun n hn => absurd hn (nc d n)) h4
      (rf.dst blk (List.mem_of_getElem? hb) ins (List.mem_of_getElem? hk) ng d (by rw [hd]; simp))
    rw [b1, hd]
    simp [same.1]
  · rw [hd] at one; simp at one

/-- The register file after the writes `vs` to the destinations `ds`, in order. -/
def writesOf (entry : List ssa.ValId) (ds : List ssa.ValId) (vs : List FullVal) (regs : RegFile) : RegFile :=
  (ds.zip vs).foldl (fun g p => g.write (slot entry p.1) p.2) regs

/-- **A value after a row's writes**: no destination, and untouched on both sides; or one, with some write's symbol and
that write's value. -/
theorem writes_at (entry : List ssa.ValId) (w : ssa.ValId) : ∀ (ds : List ssa.ValId) (rs : List U32) (vs : List FullVal)
    (e : List Nat) (regs : RegFile), ds.length = rs.length → ds.length = vs.length →
    (w ∉ ds ∧ ((ds.zip rs).foldl (fun e p => e.set p.1.val p.2.val) e)[w.val]? = e[w.val]? ∧
      writesOf entry ds vs regs (slot entry w) = regs (slot entry w)) ∨
    ∃ (j : Nat) (r : U32) (v : FullVal), ds[j]? = some w ∧ rs[j]? = some r ∧ vs[j]? = some v ∧
      writesOf entry ds vs regs (slot entry w) = some v ∧
      ∀ i, ((ds.zip rs).foldl (fun e p => e.set p.1.val p.2.val) e)[w.val]? = some i → i = r.val := by
  intro ds
  induction ds with
  | nil => exact fun _ _ _ _ _ _ => .inl ⟨by simp, rfl, rfl⟩
  | cons d ds ih =>
    intro rs vs e regs h1 h2
    cases rs with
    | nil => simp at h1
    | cons r rs =>
    cases vs with
    | nil => simp at h2
    | cons v vs =>
    have h1 : ds.length = rs.length := by simpa using h1
    have h2 : ds.length = vs.length := by simpa using h2
    rcases ih rs vs (e.set d.val r.val) (regs.write (slot entry d) v) h1 h2 with ⟨a, b, c⟩ | ⟨j, r', v', a, b, c, x, y⟩
    · by_cases hw : w = d
      · subst hw
        refine .inr ⟨0, r, v, rfl, rfl, rfl, c.trans (by simp [RegFile.write]), fun i hi => ?_⟩
        have hi : (e.set w.val r.val)[w.val]? = some i := b.symm.trans hi
        by_cases hl : w.val < e.length
        · simp [hl] at hi
          exact hi.symm
        · simp [hl] at hi
      · have hv : w.val ≠ d.val := fun h => hw (UScalar.eq_of_val_eq h)
        refine .inl ⟨by simp [hw, a], b.trans (List.getElem?_set_ne hv.symm), c.trans ?_⟩
        simp only [RegFile.write]
        rw [if_neg (fun h => hw (slot_injective entry h).symm)]
    · exact .inr ⟨j + 1, r', v', a, b, c, x, y⟩

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs Defines) in
/-- **`EnvDenote` after a paired barrier's row with any number of destinations** (`GetException`: three). `vals`: each
result's node denotes what the row wrote to its destination, or for the raw stack trace the tuple that it is in memory
(EXC-RAW). -/
theorem envDenote_writes {ar ar' : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {ps ps1 ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {regs : RegFile} {b k : Nat}
    {blk : ssa.SsaBlock} {ins : ssa.SsaInstr} {rs : List U32} {vs : List FullVal}
    (env : EnvDenote ar E f entry ps regs (b, k)) (pre : ar <+: ar')
    (hb : f.blocks.val[b]? = some blk) (hk : blk.instrs.val[k]? = some ins) (uniq : UniqueDefs f)
    (len : (verifierDestinations ins).length = rs.length) (lenV : (verifierDestinations ins).length = vs.length)
    (nc : ∀ d n, baseRecipe f ins [] ≠ .pure d (.leaf n))
    (same : envOf ps1 = envOf ps ∧ ps1.readable = ps.readable)
    (bind : Binds ps1 ps' (verifierDestinations ins) rs)
    (vals : ∀ (j : Nat) d r v, (verifierDestinations ins)[j]? = some d → rs[j]? = some r → vs[j]? = some v →
      r.val < ar'.length ∧ r.val ≠ NONE ∧ RegIs E (RawId f d) (denote ar' E r.val) (some v) ∧
      (laneOf f ar' r.val).map valTypeCode = (valType f d).map valTypeCode) :
    EnvDenote ar' E f entry ps' (writesOf entry (verifierDestinations ins) vs regs) (b, k + 1) := by
  obtain ⟨b1, b2⟩ := bind
  have hread : ps'.readable = ps.readable := by rw [b2]; exact same.2
  rw [same.1] at b1
  obtain ⟨e1, e2, e3, e4, e5⟩ := envDenote_prefix env pre
  have at_ := fun w => writes_at entry w (verifierDestinations ins) rs vs (envOf ps) regs len lenV
  rw [← b1] at at_
  refine ⟨fun w i hw ni => ?_, fun w hw r => ?_, ?_, fun w i hw ni => ?_, fun w i hw ni => ?_⟩
  · rcases at_ w with ⟨-, h1, h2⟩ | ⟨j, r, v, hd, hr, hv, h1, h2⟩
    · rw [h1] at hw
      rw [h2]
      exact e1 w i hw ni
    · obtain rfl := h2 i hw
      obtain ⟨a, -, c, -⟩ := vals j w r v hd hr hv
      rw [h1]
      exact ⟨a, c⟩
  · rcases at_ w with ⟨-, h1, h2⟩ | ⟨j, r', v, hd, hr, hv, -, h2⟩
    · rw [h1] at hw
      rw [h2]
      exact e2 w hw (by rw [← hread]; exact r)
    · exact absurd (h2 _ hw).symm (vals j w r' v hd hr hv).2.1
  · intro blk' ins' w n mb mi hr dom
    have absent : w ∉ verifierDestinations ins := by
      intro mem
      obtain ⟨bi, hbi, ebi⟩ := List.getElem_of_mem mb
      obtain ⟨ki, hki, eki⟩ := List.getElem_of_mem mi
      have d1 : Defines f w b (some k) := ⟨blk, ins, hb, hk, mem⟩
      have d2 : Defines f w bi (some ki) :=
        ⟨blk', ins', by rw [List.getElem?_eq_getElem hbi, ebi], by rw [List.getElem?_eq_getElem hki, eki],
          recipe_dst_mem hr⟩
      obtain ⟨rfl, hkk⟩ := BeamcProofs.Opt.Extracted.SinkLayout.Defines.unique uniq d1 d2
      cases hkk
      have e1' : blk' = blk := by
        rw [← ebi]; rw [List.getElem?_eq_getElem hbi] at hb; exact Option.some.inj hb
      subst e1'
      have e2' : ins' = ins := by
        rw [← eki]; rw [List.getElem?_eq_getElem hki] at hk; exact Option.some.inj hk
      subst e2'
      exact nc _ _ hr
    rcases at_ w with ⟨-, -, h2⟩ | ⟨j, _, _, hd, -⟩
    · rw [h2]
      exact e3 blk' ins' w n mb mi hr ((defDominates_back hb hk dom).resolve_left absent)
    · exact absurd (List.mem_of_getElem? hd) absent
  · rcases at_ w with ⟨-, h1, -⟩ | ⟨j, r, v, hd, hr, hv, -, h2⟩
    · rw [h1] at hw
      exact e4 w i hw ni
    · obtain rfl := h2 i hw
      exact (vals j w r v hd hr hv).2.2.2
  · rcases at_ w with ⟨-, h1, h2⟩ | ⟨j, r, v, -, -, -, h1, -⟩
    · rw [h1] at hw
      rw [h2]
      exact e5 w i hw ni
    · exact ⟨v, h1⟩

end BeamcProofs.SsaSym.Ext

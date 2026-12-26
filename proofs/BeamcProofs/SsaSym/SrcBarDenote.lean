import BeamcProofs.SsaSym.SrcRowBarrier

/-!
# The src environment after a paired barrier (EVENT-STEP's src side; LV)

`envDenote_bar`: when the row that pairs a barrier has returned, with its value `v` written to the row's
destination, the walk's environment at the next row denotes the registers. The row defines at most one
value (`bar_row_dests`; `GetException` defines three and is not this theorem's); the walk binds it to the barrier's result, a node that denotes `v`, or, for a
`Send`, to the message's own node (`envDenote_send`).
-/

namespace BeamcProofs.SsaSym.Ext

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations)

theorem recipe_effect_dests {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat}
    {ds : List ssa.ValId} (h : recipe f ins args = .effect ds) :
    verifierDestinations ins = ds ∧ ((∀ d a x, ins ≠ .Prim d .GetException a x) → ds.length ≤ 1) ∧
      ∀ d n, baseRecipe f ins [] ≠ .pure d (.leaf n) := by
  cases ins <;> simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
    first
      | (exfalso; simp_all; done)
      | (simp only [Recipe.effect.injEq] at h
         subst h
         refine ⟨by simp_all [verifierDestinations], ?_, fun d n => ?_⟩
         · intro ng
           first
             | exact absurd rfl (ng _ _ _)
             | (clear ng; first | (simp; done) | (simp_all; done) | (simp_all; omega))
         · simp only [baseRecipe]; (repeat' split) <;> simp)

theorem recipe_raising_nokey {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat} {d t u}
    (h : recipe f ins args = .raising d t u) (na : addSub ins = false) :
    BeamcCore.CertCheck.certcheck_mach.path_check.barrier_key ins = ok none := by
  obtain ⟨lhs, rhs, rfl | rfl | rfl, -⟩ := recipe_raising_arith h
  · cases na
  · cases na
  · rfl

/-- **A row that pairs a barrier and is no `Add` / `Sub` defines at most one value** (`GetException`: three), what the walk binds;
it grows no node and is no constant. -/
theorem bar_row_dests {ar1 ar2 : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr}
    {args : Slice U32} {s3 : ssa_sym.ssa.InstrSym} {key}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2))
    (nov : ar2.overflow = false) (bound : (absArena ar2).length < NONE)
    (hk : s3.kind = .Raising ∨ s3.kind = .Effect)
    (hkey : BeamcCore.CertCheck.certcheck_mach.path_check.barrier_key ins = ok (some key)) (na : addSub ins = false) :
    s3.defs.val.map (·.1) = verifierDestinations ins ∧
      ((∀ d a x, ins ≠ .Prim d .GetException a x) → (verifierDestinations ins).length ≤ 1) ∧
      absArena ar2 = absArena ar1 ∧ ∀ d n, baseRecipe f ins [] ≠ .pure d (.leaf n) := by
  have rel := instr_sym_realizes h nov bound
  have RR := rel.2.resolve_left (by rcases hk with hk | hk <;> simp [absInstrSym, absKind, hk])
  cases hrc : recipe f ins (args.val.map (·.val)) <;> rw [hrc] at RR <;> simp only [RecipeR] at RR
  case effect ds =>
    obtain ⟨h1, h2, h3⟩ := recipe_effect_dests hrc
    refine ⟨?_, by rw [h1]; exact h2, RR.1, h3⟩
    have e2 := congrArg InstrSym.defs RR.2
    simp only [absInstrSym] at e2
    have e3 := congrArg (List.map Prod.fst) e2
    simp only [List.map_map] at e3
    rw [h1]
    simpa [Function.comp_def] using e3
  case raising d t u =>
    rw [recipe_raising_nokey hrc na] at hkey
    have := Result.ok_injective hkey
    cases this
  case effectExit d x =>
    -- a `CallBif` with an exception edge (U1)
    obtain ⟨m, fn, xs, rfl⟩ := recipe_effectExit hrc
    refine ⟨?_, fun _ => by simp [verifierDestinations], RR.1, fun d' n h => by simp [baseRecipe] at h⟩
    have e2 := congrArg InstrSym.defs RR.2
    simp only [absInstrSym] at e2
    have e3 := congrArg (List.map Prod.fst) e2
    simp only [List.map_map] at e3
    simpa [Function.comp_def, verifierDestinations] using e3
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

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **`EnvDenote` after a paired `Send`**: the walk binds the row's destination to the message's own
node, and the register holds the message (`Send` returns it). `sendT`: the two have one type. -/
theorem envDenote_send {ar ar3 ar' : ssa_sym.sym.Arena} {E : Env} {f : ssa.SsaFunction}
    {entry : List ssa.ValId} {ps ps1 ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {regs : RegFile} {b k : Nat} {blk : ssa.SsaBlock} {dst dest msg : ssa.ValId} {reds : Bool} {v : U32}
    {x : FullVal} (env : EnvDenote (absArena ar) E f entry ps regs (b, k))
    (pre : absArena ar <+: absArena ar3)
    (hb : f.blocks.val[b]? = some blk) (hk : blk.instrs.val[k]? = some (.Send dst dest msg reds))
    (uniq : UniqueDefs f) (dsafe : DstSafe f) (dom : DefDominates f msg (b, k))
    (same : envOf ps1 = envOf ps ∧ ps1.readable = ps.readable)
    (hv : BeamcCore.CertCheck.certcheck_mach.path_check.src_val ar3 f ps1 msg = ok (v, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (ne : v ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE)
    (upd : envOf ps' = (envOf ps1).set dst.val v.val) (hps : ps' = { ps1 with env := ps'.env })
    (sendT : (valType f msg).map valTypeCode = (valType f dst).map valTypeCode)
    (hx : regs (slot entry msg) = some x) (rf : RawFlow f) :
    EnvDenote (absArena ar') E f entry ps' (regs.write (slot entry dst) x) (b, k + 1) := by
  have ne' : v.val ≠ NONE := fun h => ne (UScalar.eq_of_val_eq (h.trans none_val.symm))
  have env3 : EnvDenote (absArena ar3) E f entry ps1 regs (b, k) :=
    envDenote_keep (envDenote_prefix env pre) same.1 same.2
  obtain ⟨p1, h1, h2⟩ := src_val_sound hv nov bound env3 dom ne' rf
    (rf.row blk (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hk) (by intros; simp) msg
      (by simp [symOperands, instrOperands]))
  obtain ⟨-, h3⟩ := src_val_lane hv nov bound (fun w j hw nj => (env3.1 w j hw nj).1) env3.2.2.2.1
    (fun ins' d n h => dsafe ins' [] d _ (.inl (const_recipe h []))) ne'
  refine envDenote_define env (pre.trans p1) hb hk rfl uniq h1 (by rw [h2, hx]) ne' ?_
    (by rw [hps]; exact same.2) (fun n hn => by simp [baseRecipe] at hn) (h3.trans sendT)
    (rf.dst blk (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hk) (by intros; simp) dst
      (by simp [verifierDestinations]))
  rw [upd, same.1]

end BeamcProofs.SsaSym.Ext

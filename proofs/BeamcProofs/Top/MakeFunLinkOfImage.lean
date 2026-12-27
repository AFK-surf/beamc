import BeamcProofs.Top.ClosureLambda
import BeamcProofs.Top.ImageFuns
import BeamcProofs.Top.FunIndexTop
import BeamcProofs.Top.CutEntryTerms
import BeamcProofs.Top.CutNparams
import BeamcProofs.RouteB.E2.T14MakeFunSource
import BeamcProofs.Sim.F0.CertBridgeAssemble
import BeamcProofs.Sim.F0.MakeFun
import BeamcProofs.Sim.FullReprAlloc

/-!
# The image link of a compiled `MakeFun` (`FUNINDEX-OF-IMAGE`)

`Sim.F0.MakeFunLink` says what the image must have for a `MakeFun` of function `callee`: the callee's
x-entry symbol resolves to the callee, its module and FunT index are the closure's, and the image's
lambda table has the closure at that x-entry with its arity and capture count. Here all four fields
follow from what a certified compile run checked.

* `machClosure_of_makeFun`: every `CallRt MakeFun` of the selected program has a site
  (`make_fun_counts` fails closed on one without), so it is a `MachClosure`; the site's user arity plus
  its capture count is the callee's `nparams`.
* `sel_nparams`: a selected function's `nparams` is its lowered function's parameter count, on the
  strict and on the CUT build.
* `closure_params`: for a `MachClosure` of function `fid` with `n` captures, the lifted function `fid`
  has the closure's module, the run's FunT table names it with `n` captures, `n` is at most its
  parameter count, and the image's arity of `fid` (`cf.arity`) is that parameter count. So `cf.arity` is
  the closure's arity plus its captures, the premise of `ClosureLambda.lambdaCode_of_closure`.
* `makeFunLink_of_image`: the link from the object's tables, for any program of the image
  (`ProgOfImage`) whose constants resolve the callee's x-entry symbol to its x-entry.
* `makeFunLink_compiled`, `makeFunLink_of_op`: the link of every closure, and of every `CallRt MakeFun`,
  of a compile run.
* `instX86_makeFunLink`: the same for the x86-64 instance, whose constants do resolve the symbol so.
* `makeFunLink_nondegenerate` (R10): the premises of `makeFunLink_of_image` hold together, on an object
  whose one lambda row is made up (`objF0Lam`). `Top/MakeFunObject.lean` `link_mk` has them on an object the
  compiler wrote. There is no such witness yet for the premises about a compile run that makes a closure.

There is no AArch64 instance: `makeFunLink_compiled` asks its constants for the same fact (`syms`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.MakeFunLinkOfImage

open BeamcProofs.Spec FullMachine BeamcProofs.Top
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top.ImageFuns
open BeamcProofs.Top.Orch.LocalFuns (MachClosure)

/-! ## Every `CallRt MakeFun` is a closure site -/

section Sites
open ControlFlow
open BeamcCore.Mach
open BeamcProofs.Top.Orch (loop_ind bind_eq_ok)
open private agrees_check from BeamcProofs.Top.OrchLocalFuns

/-- What `make_fun_counts` read at op `j` of `pf`, a `MakeFun`: a site naming callee `g`, user arity `u`
and capture count `n`, which split the parameters of function `g`. -/
def SiteFits (prog : mach.PhysMachProgram) (args : Std.U8 × Std.U8 × Std.U8) (pf : mach.PhysMachFunction)
    (j : Std.Usize) : Prop :=
  ∃ (g u n : Std.U32) (f : mach.PhysMachFunction),
    BeamcCore.Orch.closure_rows.make_fun_site (alloc.vec.Vec.deref pf.ops) j args =
      ok (some (g, u, n)) ∧
    prog.functions.val[g.val]? = some f ∧ u.val + n.val = f.nparams.val

/-- Every `MakeFun` among the first `fi` functions, and function `fi`'s first `k` ops, has a site that
splits its callee's parameters. -/
def SitesBefore (prog : mach.PhysMachProgram) (args : Std.U8 × Std.U8 × Std.U8) (fi k : Nat) : Prop :=
  ∀ (fj : Nat) (pf : mach.PhysMachFunction) (j : Std.Usize) (op : beamc_core.mach.MachOp),
    prog.functions.val[fj]? = some pf → pf.ops.val[j.val]? = some op →
    BeamcCore.Orch.closure_rows.is_make_fun op = ok true → (fj < fi ∨ (fj = fi ∧ j.val < k)) →
    SiteFits prog args pf j

/-- The inner loop of `make_fun_counts` (function `fi`'s ops), ending `true`. -/
theorem sites_inner (prog : mach.PhysMachProgram) (args : Std.U8 × Std.U8 × Std.U8)
    (fi : Std.Usize) (pf : mach.PhysMachFunction) (hpf : prog.functions.val[fi.val]? = some pf)
    (counts : alloc.vec.Vec Std.U32) (ok1 : Bool) (counts' : alloc.vec.Vec Std.U32) (ok' : Bool)
    (hinv : ok1 = true → SitesBefore prog args fi.val 0)
    (h : BeamcCore.Orch.closure_rows.make_fun_counts_loop0_loop0 prog.functions
      (alloc.vec.Vec.len prog.functions) args counts ok1 pf.ops 0#usize = ok (counts', ok')) :
    ok' = true → SitesBefore prog args (fi.val + 1) 0 := by
  unfold BeamcCore.Orch.closure_rows.make_fun_counts_loop0_loop0 at h
  refine loop_ind _ (fun (z : alloc.vec.Vec Std.U32 × Bool × Std.Usize) => pf.ops.val.length + 1 - z.2.2.val)
    (fun z => z.2.2.val ≤ pf.ops.val.length ∧ (z.2.1 = true → SitesBefore prog args fi.val z.2.2.val))
    (fun (y : alloc.vec.Vec Std.U32 × Bool) => y.2 = true → SitesBefore prog args (fi.val + 1) 0)
    ?_ (counts, ok1, 0#usize) (counts', ok') ⟨by simp, hinv⟩ h
  rintro ⟨cs, o, k⟩ ⟨hk, hI⟩
  dsimp only at hk hI
  simp only [BeamcCore.Orch.closure_rows.make_fun_counts_loop0_loop0.body]
  constructor
  · intro y hy
    by_cases hlt : k < alloc.vec.Vec.len pf.ops
    · simp only [hlt, ↓reduceIte] at hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · simp only [hlt, ↓reduceIte] at hy
      cases Result.ok_injective hy
      have hke : pf.ops.val.length ≤ k.val := by
        have : ¬ k.val < pf.ops.val.length := fun c => hlt (by simpa [alloc.vec.Vec.len] using c)
        omega
      intro ho fj pf' j op h1 h2 h3 hb
      refine hI ho fj pf' j op h1 h2 h3 ?_
      rcases hb with hb | ⟨-, hb⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | hb
        · exact Or.inl hb
        · subst hb
          rw [hpf] at h1; cases h1
          have := (List.getElem?_eq_some_iff.mp h2).1
          exact Or.inr ⟨rfl, by omega⟩
      · exact absurd hb (Nat.not_lt_zero _)
  · intro x' hx
    by_cases hlt : k < alloc.vec.Vec.len pf.ops
    · simp only [hlt, ↓reduceIte] at hx
      have hkv : k.val < pf.ops.val.length := by simpa [alloc.vec.Vec.len] using hlt
      obtain ⟨mo, hmo, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hmol, hmov⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hmo
      have hmo' : pf.ops.val[k.val]? = some mo := by rw [hmov]; exact List.getElem?_eq_getElem hmol
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨⟨cs1, o1⟩, hstep, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := BeamcProofs.Ssa.add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      dsimp only
      refine ⟨⟨by omega, fun ho1 => ?_⟩, by omega⟩
      -- the step keeps `true` only from `true`, and at a `MakeFun` only with a site that fits
      have key : o = true ∧ (b = true → SiteFits prog args pf k) := by
        subst ho1
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hstep
          cases Result.ok_injective hstep
          exact ⟨rfl, fun e => by cases e⟩
        | true =>
          simp only [↓reduceIte] at hstep
          obtain ⟨site, hsite, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          cases site with
          | none => cases Result.ok_injective hstep
          | some t =>
            obtain ⟨callee, user, free⟩ := t
            dsimp only at hstep
            obtain ⟨g, hg, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
            have hgv : g.val = callee.val := by
              have e : UScalar.cast .Usize callee = g := by simpa [lift] using hg
              rw [← e]; scalar_tac
            split at hstep
            · obtain ⟨i1, hi1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
              obtain ⟨i2, hi2, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
              obtain ⟨i3, hi3, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
              obtain ⟨pmf, hpmf, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
              obtain ⟨i4, hi4, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
              split at hstep
              · rename_i hsum
                obtain ⟨hpl, hpv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hpmf
                have hf : prog.functions.val[callee.val]? = some pmf := by
                  rw [← hgv, hpv]; exact List.getElem?_eq_getElem hpl
                have e1 : i1.val = user.val := by
                  rw [← Result.ok_injective hi1]; exact core.convert.num.FromU64U32.from_val_eq user
                have e2 : i2.val = free.val := by
                  rw [← Result.ok_injective hi2]; exact core.convert.num.FromU64U32.from_val_eq free
                have e4 : i4.val = pmf.nparams.val := by
                  rw [← Result.ok_injective hi4]
                  exact core.convert.num.FromU64U32.from_val_eq pmf.nparams
                have e3 : i3.val = i1.val + i2.val := by
                  have := UScalar.add_equiv i1 i2
                  rw [hi3] at this; simp at this; exact this.2.1
                have fits : SiteFits prog args pf k :=
                  ⟨callee, user, free, pmf, hsite, hf, by rw [← e4, ← hsum, e3, e1, e2]⟩
                refine ⟨?_, fun _ => fits⟩
                obtain ⟨_, -, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
                split at hstep
                · obtain ⟨⟨_, _⟩, -, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
                  have e := Result.ok_injective hstep
                  simp only [Prod.mk.injEq] at e
                  exact e.2
                · have e := Result.ok_injective hstep
                  simp only [Prod.mk.injEq, Bool.and_eq_true] at e
                  exact e.2.1
              · cases Result.ok_injective hstep
            · cases Result.ok_injective hstep
      intro fj pf' j op h1 h2 h3 hbef
      rcases hbef with hbef | ⟨hfj, hj⟩
      · exact hI key.1 fj pf' j op h1 h2 h3 (Or.inl hbef)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp (show j.val < k.val + 1 by omega) with hj | hj
        · exact hI key.1 fj pf' j op h1 h2 h3 (Or.inr ⟨hfj, hj⟩)
        · subst hfj
          rw [hpf] at h1; cases h1
          obtain rfl : j = k := UScalar.eq_of_val_eq hj
          rw [hmo'] at h2; cases h2
          rw [hb] at h3
          exact key.2 (Result.ok_injective h3)
    · simp only [hlt, ↓reduceIte] at hx
      cases Result.ok_injective hx

/-- **`make_fun_counts` returning `some` read every `MakeFun`**: each has a site that splits
its callee's parameters. -/
theorem make_fun_counts_sites (prog : mach.PhysMachProgram) (target : BeamcCore.Opt.Target)
    (counts : alloc.vec.Vec Std.U32)
    (h : BeamcCore.Orch.closure_rows.make_fun_counts prog target = ok (some counts)) :
    ∃ args, BeamcCore.Orch.closure_rows.make_fun_args target = ok args ∧
      SitesBefore prog args prog.functions.val.length 0 := by
  unfold BeamcCore.Orch.closure_rows.make_fun_counts at h
  obtain ⟨args, hargs, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c0, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨c1, o1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  refine ⟨args, hargs, ?_⟩
  change (if o1 = true then ok (some c1) else ok none) = ok (some counts) at h
  split at h
  · rename_i ho
    unfold BeamcCore.Orch.closure_rows.make_fun_counts_loop0 at hl
    refine loop_ind _ (fun (z : alloc.vec.Vec Std.U32 × Bool × Std.Usize) =>
        prog.functions.val.length + 1 - z.2.2.val)
      (fun z => z.2.2.val ≤ prog.functions.val.length ∧ (z.2.1 = true → SitesBefore prog args z.2.2.val 0))
      (fun (y : alloc.vec.Vec Std.U32 × Bool) => y.2 = true →
        SitesBefore prog args prog.functions.val.length 0)
      ?_ (c0, true, 0#usize) (c1, o1) ⟨by simp, fun _ => ?_⟩ hl ho
    · rintro ⟨cs, o, fi⟩ ⟨hfi, hI⟩
      dsimp only at hfi hI
      simp only [BeamcCore.Orch.closure_rows.make_fun_counts_loop0.body]
      constructor
      · intro y hy
        by_cases hlt : fi < alloc.vec.Vec.len prog.functions
        · simp only [hlt, ↓reduceIte] at hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases Result.ok_injective hy
        · simp only [hlt, ↓reduceIte] at hy
          cases Result.ok_injective hy
          have hfe : fi.val = prog.functions.val.length := by
            have : ¬ fi.val < prog.functions.val.length :=
              fun c => hlt (by simpa [alloc.vec.Vec.len] using c)
            omega
          rw [← hfe]; exact hI
      · intro x' hx
        by_cases hlt : fi < alloc.vec.Vec.len prog.functions
        · simp only [hlt, ↓reduceIte] at hx
          obtain ⟨pmf, hpmf, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨hpl, hpv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hpmf
          obtain ⟨⟨cs1, o1'⟩, hin, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨fi1, hfi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
          have hfi1v := BeamcProofs.Ssa.add1_ok _ _ hfi1
          have hx' := Result.ok_injective hx
          simp only [cont.injEq] at hx'
          subst hx'
          have := sites_inner prog args fi pmf (by rw [hpv]; exact List.getElem?_eq_getElem hpl) cs o
            cs1 o1' hI hin
          have hle : fi1.val ≤ prog.functions.val.length := by omega
          refine ⟨⟨hle, by rw [hfi1v]; exact this⟩, ?_⟩
          show prog.functions.val.length + 1 - fi1.val < prog.functions.val.length + 1 - fi.val
          omega
        · simp only [hlt, ↓reduceIte] at hx
          cases Result.ok_injective hx
    · intro fj pf j op _ _ _ hb
      rcases hb with hb | ⟨-, hb⟩
      · exact absurd hb (Nat.not_lt_zero _)
      · exact absurd hb (Nat.not_lt_zero _)
  · cases Result.ok_injective h

/-- **Every `CallRt MakeFun` of an accepted program builds a `MachClosure`**: op `j` of function `fj`
has a site (`make_fun_site`: the argument loads right before it, naming the callee `g`, the user arity
`u` and the capture count `n`), `g` is a function `f` of the program, and `u + n` is `f`'s `nparams`. -/
theorem machClosure_of_makeFun {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    (m : mach.PhysMachProgram) (target : BeamcCore.Opt.Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1))
    {fj : Nat} {pf : mach.PhysMachFunction} {j : Std.Usize} {safepoint : Std.U32}
    (hpf : m.functions.val[fj]? = some pf)
    (hop : pf.ops.val[j.val]? = some (.CallRt .MakeFun safepoint)) :
    ∃ (args : Std.U8 × Std.U8 × Std.U8) (g u n : Std.U32) (f : mach.PhysMachFunction),
      BeamcCore.Orch.closure_rows.make_fun_args target = ok args ∧
      BeamcCore.Orch.closure_rows.make_fun_site (alloc.vec.Vec.deref pf.ops) j args =
        ok (some (g, u, n)) ∧
      m.functions.val[g.val]? = some f ∧ u.val + n.val = f.nparams.val ∧
      MachClosure m target f.mod_atom.val g.val n.val := by
  obtain ⟨out, _, tail, lf, hag, htarget, -⟩ :=
    BeamcProofs.Top.Orch.LocalFuns.finish_checked_agrees ends e0 e1 m target c img h
  have hchk := agrees_check hag
  unfold BeamcCore.Orch.closure_rows.check_local_funs at hchk
  dsimp only at hchk
  split at hchk
  · cases Result.ok_injective hchk
  obtain ⟨o, ho, hchk⟩ := (bind_eq_ok _ _ _).mp hchk
  cases o with
  | none => cases Result.ok_injective hchk
  | some counts =>
    rw [htarget] at ho
    obtain ⟨args, hargs, hsites⟩ := make_fun_counts_sites m target counts ho
    have hmk : BeamcCore.Orch.closure_rows.is_make_fun (.CallRt .MakeFun safepoint) = ok true := by
      simp [BeamcCore.Orch.closure_rows.is_make_fun]
    obtain ⟨g, u, n, f, hsite, hf, hsum⟩ :=
      hsites fj pf j _ hpf hop hmk (Or.inl (List.getElem?_eq_some_iff.mp hpf).1)
    exact ⟨args, g, u, n, f, hargs, hsite, hf, hsum, f, hf, rfl, args, g, u, n, hargs, rfl, rfl,
      fj, pf, j, _, hpf, hop, hmk, hsite⟩

end Sites

/-! ## The closure's arity plus its captures is the image's arity -/

section Params
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFunIndex (funIndexOf_some)

set_option maxHeartbeats 1600000 in
/-- **The function a FunT entry names**: of the entry's module, boxed, with the entry's arity as its
parameter count, which its free count does not exceed (the narrow check, `TablesNarrow.funFree`).
`ImageFuns.closure_entry_params` gives the parameter count alone. -/
theorem funT_entry_params {beam : BeamcCore.Lift.beam.BeamProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ()))
    {k : Nat} {m : beamc_core.beam.BeamModule} {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (atModule : beam.modules.val[k]? = some m) (atMc : plan.ctx.mods.val[k]? = some mc)
    {fe : beamc_core.beam.FunEntry} (entry : fe ∈ m.funs.val)
    {callee : BeamcCore.Opt.ssa.FuncId} (labelAt : mc.label_func.val[fe.label.val]? = some callee) :
    ∃ g : BeamcCore.Opt.ssa.SsaFunction, core.functions.val[callee.val]? = some g ∧ g.id = callee ∧
      g.mod_atom = mc.mod_atom ∧ g.conv = .Boxed ∧ g.param_types.val.length = fe.arity.val ∧
      fe.num_free.val ≤ fe.arity.val := by
  have mMem := List.mem_of_getElem? atModule
  have hk := (List.getElem?_eq_some_iff.mp atModule).1
  obtain ⟨_, _, few, ranges⟩ := Narrow.check_narrow_ok narrow
  obtain ⟨_, _, t, ht, tge, -⟩ := Narrow.check_narrow_ok' narrow
  have tab : DecodeProj.TablesNarrow m := by
    have := (DecodeProj.first_untabled_module_ok ht tge k hk).1
    rwa [(List.getElem?_eq_some_iff.mp atModule).2] at this
  have freeFits := tab.funFree fe entry
  obtain ⟨bytes, dm, decodedRun, rfl⟩ := decoded _ mMem
  have valid := Frontend.decode_module_validated decodedRun
  obtain ⟨dv, labelsChecked⟩ : ∃ dv, beamc_core.beam.validate.check_labels dm = ok (.Ok dv) := by
    obtain ⟨_, hc⟩ := Frontend.validate_module_code valid
    obtain ⟨dv, hl, _⟩ := Frontend.check_code_instrs hc
    exact ⟨dv, hl⟩
  have defsD := Frontend.check_labels_defs labelsChecked
  obtain ⟨fi, insF, w, i1, lab, insAt, fop, arg2, next, labelOf, lv, wv⟩ :=
    DecodeProj.funs_func_info_of_decoded decodedRun entry
  have labelOfStrip : beamc_core.beam.validate.label_of (stripReflection dm) i1 = ok (some lab) := by
    rw [← labelOf]; rfl
  obtain ⟨callee', g, calleeAt, _, row, same, module, boxed, params⟩ :=
    LiftFunTEntry.funT_entry_function lifts prepares (LiftFunctionCount.lift_program_ids_nodup lifts)
      atModule atMc (by omega) defsD (ranges _ mMem).1 insAt fop arg2 next labelOfStrip
      (by rw [wv]; exact fe.arity.hBounds)
  rw [lv, labelAt] at calleeAt
  obtain rfl := Option.some.inj calleeAt
  exact ⟨g, row, same, module, boxed, by rw [params, wv], freeFits⟩

private theorem decodedMember {rs : List (Slice Std.U8)} {ms : List beamc_core.beam.BeamModule}
    (h : List.Forall₂ (fun r m => ∃ decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
      m = stripReflection decoded) rs ms) :
    ∀ m ∈ ms, ∃ r decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
      m = stripReflection decoded := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    intro m inside
    rcases List.mem_cons.mp inside with rfl | later
    · obtain ⟨decoded, ok, rfl⟩ := head
      exact ⟨_, decoded, ok, rfl⟩
    · exact ih m later

/-- **A compiled closure's function**: for a `MachClosure` of function `fid` of module `mod` with `n`
captures, `k` its FunT index in the image. The lifted function `fid` is `g`, of that module, and the
lowered one is `lf`, with as many parameters; the run's FunT table has `(k, n)` for it; the captures are
among its parameters; and the image's arity is the parameter count: the closure's arity
(`params - n`) plus its captures. -/
theorem closure_params {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (spec : CompileSpec bm raw target witness extra st)
    {E : Type} {ends : BeamcCore.Orch.PipelineEnds E} {eR e1 : E}
    {out : BeamcCore.Verify.encode.CompiledProgram}
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach target true = ok (.Ok out, e1))
    (linked : LinkedRowsChecked st.beam st.mach out)
    {mod fid n : Nat} (hmc : MachClosure st.mach target mod fid n) :
    ∃ (g : BeamcCore.Opt.ssa.SsaFunction) (lf : BeamcCore.Mach.lower_rt.LowFunction)
      (cf : BeamcCore.Verify.encode.CompiledFunc) (k : Nat),
      st.core.functions.val[fid]? = some g ∧ g.id.val = fid ∧ g.mod_atom.val = mod ∧
      g.conv = .Boxed ∧
      st.low.functions.val[fid]? = some lf ∧ lf.ssa.id.val = fid ∧ lf.ssa.mod_atom.val = mod ∧
      lf.ssa.param_types.val.length = g.param_types.val.length ∧
      out.funcs.val[fid]? = some cf ∧ (Image.ofProgram out).funIndexOf fid = some k ∧
      st.funIndex mod fid = some (k, n) ∧ n ≤ g.param_types.val.length ∧
      cf.arity.val = (g.param_types.val.length - n) + n := by
  -- the closure's row in the image
  obtain ⟨plan, hplan, fi, ff, hchk, hfun⟩ := linked_funIndexOf linked
  obtain ⟨cf, k, hcf, hk, hmem, -⟩ :=
    Orch.LocalFuns.closure_row_funIndex ends eR e1 st.mach target true out hfin hchk hmc
  obtain ⟨tail, first, rows, hL, -, -, hlinked⟩ :=
    Orch.LocalFuns.finish_checked_linked_rows ends eR e1 st.mach target true out hfin
  have hloc : (Image.ofProgram out).localFuns =
      (rowsOf tail.val first.val rows.val).zip (rowIndicesOf tail.val first.val rows.val) := by
    simp [Image.ofProgram, hL]
  rw [hloc] at hmem
  obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hmem
  rw [List.getElem?_zip_eq_some] at hr
  obtain ⟨hr1, hr2⟩ := hr
  simp only [rowsOf, List.getElem?_map] at hr1
  simp only [rowIndicesOf, List.getElem?_map] at hr2
  obtain ⟨r1, hr1, e1'⟩ := Option.map_eq_some_iff.mp hr1
  obtain ⟨r2, hr2, e2'⟩ := Option.map_eq_some_iff.mp hr2
  obtain ⟨hrlt, hrv1⟩ := List.getElem?_eq_some_iff.mp hr1
  obtain ⟨_, hrv2⟩ := List.getElem?_eq_some_iff.mp hr2
  rw [List.getElem_range] at hrv1 hrv2
  subst hrv1; subst hrv2
  rw [List.length_range] at hrlt
  simp only [Prod.mk.injEq] at e1'
  obtain ⟨hx, hn, -⟩ := e1'
  have e2 : rdv tail.val (first.val + 28 * r + 20) = k := e2'
  -- its FunT index and free count are the run's table's
  obtain ⟨-, hrl⟩ := hlinked (alloc.vec.Vec.deref fi) (alloc.vec.Vec.deref ff) hchk r hrlt
  obtain ⟨⟨i, hi, hno, hiv⟩, ⟨f, hf, -, hfv⟩⟩ := hrl fid cf hcf hx.symm
  rw [FunIndexTableSem.deref_val] at hi hf
  obtain ⟨mf, hmf, hkey⟩ := hfun fid i f hi hf hno
  obtain ⟨mf', hmf', hmod, -⟩ := hmc
  rw [hmf] at hmf'
  obtain rfl := Option.some.inj hmf'
  rw [hiv, e2, hfv, hn] at hkey
  -- the headers along the chain, at the same index `fid`
  obtain ⟨gBound, lf, hlf, hidl, harl⟩ := sel_header spec fid mf hmf
  obtain ⟨fc, hfc, hidc, hmc', harc⟩ :=
    lowered_header (CertMode.lowerRt (mode := bm)) spec.lowered fid lf hlf
  have hgid : fc.id.val = fid := spec.optimizedIds fid fc hfc
  have opt := spec.optimized
  simp only [OptimizeStep, (CertMode.certified (mode := bm)), ↓reduceIte] at opt
  rw [opt.2] at hfc
  have hparams := core_arity spec.lifted fid fc hfc
  have hmid : mf.id.val = fid := by rw [hidl, hidc]; exact hgid
  have hlow : lf.ssa.param_types.val.length = lf.ssa.arity.val :=
    (BeamcProofs.Ssa.verify_struct lf.ssa
      (CutEntryTerms.recheck_code (spec.rechecked (CertMode.certified (mode := bm))) fid lf hlf)).1.2.2.2.1
  -- the FunT entry the table names
  have hkey' := hkey
  obtain ⟨p, M, mc, atK, hmcm, -, fe, entry, callee, named, hcallee, -, hfeF⟩ := funIndexOf_some hkey
  obtain ⟨plan', prepared', planProg, -, -⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables spec.lifted
  obtain rfl : plan = plan' := by
    have e := hplan.symm.trans prepared'
    exact Std.core.result.Result.Ok.inj (Result.ok_injective e)
  rw [List.getElem?_zip_eq_some, planProg] at atK
  obtain ⟨atModule, atMc⟩ := atK
  have narrow : BeamcCore.Lift.ssa.program.check_narrow st.beam st.core true = ok (.Ok ()) := by
    have e := spec.narrow
    rw [(CertMode.certified (mode := bm))] at e
    exact e
  have decoded : ∀ m ∈ st.beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d :=
    fun m' mem => decodedMember spec.decoded m' (by rw [← spec.program]; exact mem)
  obtain ⟨g, hg, -, hgm, hgb, hgp, hle⟩ :=
    funT_entry_params spec.lifted prepared' decoded narrow atModule atMc entry named
  rw [hcallee, hmid, hfc] at hg
  obtain rfl := Option.some.inj hg
  have hgmod : fc.mod_atom.val = mod := by rw [hgm, hmcm, hmod]
  -- the image's arity is the selected function's
  obtain ⟨out0, w, x, hv, -, hfeq⟩ :=
    Orch.finish_checked_layout ends eR e1 st.mach target true out hfin
  obtain ⟨c0, hc0, hca⟩ := BeamcProofs.EncodeVerify.Rows.layout_arity st.mach out0 w x hv fid mf hmf
  rw [hfeq, hc0] at hcf
  obtain rfl := Option.some.inj hcf
  have hnle : n ≤ fc.param_types.val.length := by rw [hgp, ← hfeF]; exact hle
  refine ⟨fc, lf, c0, k, hfc, hgid, hgmod, hgb, hlf, by rw [hidc]; exact hgid, by rw [hmc']; exact hgmod,
    by rw [hlow, harc, hparams], by rw [hfeq]; exact hc0, hk, ?_, hnle, ?_⟩
  · rw [Stages.funIndex_of_prepared prepared', ← hmod]
    rw [hmid] at hkey'
    exact hkey'
  · rw [Nat.sub_add_cancel hnle, hca, harl, harc, hparams]

/-- **A selected function's `nparams`** is its lowered function's parameter count: the certificate
check of the strict build (`nparams_of_strict`), or `check_program_cut`'s first loop. -/
theorem sel_nparams {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (spec : CompileSpec bm raw target witness extra st)
    {g : Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction} {lf : BeamcCore.Mach.lower_rt.LowFunction}
    (hmf : st.mach.functions.val[g]? = some mf) (hlf : st.low.functions.val[g]? = some lf) :
    mf.nparams.val = lf.ssa.param_types.val.length := by
  have certified := CertMode.certified (mode := bm)
  have ver := CutEntryTerms.recheck_code (spec.rechecked certified) g lf hlf
  obtain ⟨hg, hgv⟩ := List.getElem?_eq_some_iff.mp hmf
  cases hs : cutSwitch bm with
  | false =>
    obtain ⟨mc, -, strict⟩ := spec.strictChecked certified hs
    obtain ⟨lf', b0, hlf', hb0, hn, -⟩ := BeamcProofs.Sim.F0.CertBridge.nparams_of_strict strict hg
    rw [hlf] at hlf'
    obtain rfl := Option.some.inj hlf'
    obtain ⟨h0, -, hp, hpt, -⟩ := (BeamcProofs.Ssa.verify_struct lf.ssa ver).1
    rw [List.getElem?_eq_getElem h0] at hb0
    obtain rfl := Option.some.inj hb0
    rw [← hgv, hn, hp, hpt]
  | true =>
    obtain ⟨fi, code, h, hv⟩ := spec.cutChecked certified hs
    have e : code = BeamcCore.CertCheck.opt_verify.VALID := by
      revert hv
      unfold BeamcCore.Orch.opt_verify.VALID BeamcCore.CertCheck.opt_verify.VALID
      simp
    subst e
    change BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut _ _ _ _ = _ at h
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut at h
    try dsimp only at h
    split at h
    · exact absurd (congrArg Prod.snd (Result.ok_injective h)) CutCtxOf.valid_ne_noSegments
    obtain ⟨⟨sg, bad⟩, hl0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if bad < alloc.vec.Vec.len st.mach.functions then _ else _) = _ at h
    split at h
    · exact absurd (congrArg Prod.snd (Result.ok_injective h)) CutCtxOf.valid_ne_abi
    rename_i hbad
    obtain ⟨lf', mf', np, hlf', hmf', hnp, e⟩ :=
      CutNparams.nparams_of_loop0 hl0 hbad g (by simpa [alloc.vec.Vec.len] using hg)
    rw [hmf] at hmf'; rw [hlf] at hlf'
    obtain rfl := Option.some.inj hmf'
    obtain rfl := Option.some.inj hlf'
    rw [e]
    exact BeamcProofs.RouteB.E2.entry_params_verified ver hnp

end Params

/-! ## The link -/

/-- **`MakeFunLink` from the object's tables**: on a program of the image, a function `fid` with x-entry
`x`, of module `mod`, that the object's lambda table has as the closure `(mod, k)` of `a` arguments and
`n` captures, is linked in every function whose constants resolve `fid`'s x-entry symbol to `x`. -/
theorem makeFunLink_of_image {W : Type} {arch : Arch} {obj : Image} {literals : ConstArea}
    {bootRet : BitVec 64} {prog : Prog} {tbl : AbiTable W}
    (image : ProgOfImage arch obj literals bootRet prog tbl)
    (lambdas : literals.lambda = obj.lambdaCode)
    {caller fid mod k a n x params : Nat} (small : x < 2 ^ 64)
    (func : obj.funcs[fid]? = some (x, mod, params))
    (lambda : obj.lambdaCode mod k a n = some (UInt64.ofNat x))
    (index : obj.funIndexOf fid = some k)
    (syms : ∀ cg : Std.U32, cg.val = fid →
      (prog.consts caller).syms (.XEntry cg) = BitVec.ofNat 64 x) :
    BeamcProofs.Sim.F0.MakeFunLink prog caller fid mod k a n where
  xentry cg h := by
    rw [syms cg h]; exact image.funcAt fid x (by rw [func]; rfl)
  lambda cg h := by
    rw [syms cg h, wordU_ofNat_small small, image.literals, lambdas]; exact lambda
  modAtom := by rw [image.modAtom fid, func]; rfl
  funIndex := by rw [image.funIndexAt fid]; exact index

/-- **The link of every closure of a compile run** (`FUNINDEX-OF-IMAGE`): for a `MachClosure` of
function `fid` of module `mod` with `n` captures, on a program of the object the driver wrote for the
run's output, in every function whose constants resolve an x-entry symbol to the function's x-entry. The
closure's key is the run's FunT index of `fid`, its arity `g`'s parameters less the captures, as the
source's `MakeFun` names it (`CoreToFullSsa.instr_makeFun_funIndex`). -/
theorem makeFunLink_compiled {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (spec : CompileSpec bm raw target witness extra st)
    {E : Type} {ends : BeamcCore.Orch.PipelineEnds E} {eR e1 : E}
    {out : BeamcCore.Verify.encode.CompiledProgram}
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach target true = ok (.Ok out, e1))
    (linked : LinkedRowsChecked st.beam st.mach out)
    {W : Type} {arch : Arch} {obj : Image} (driver : DriverAgrees obj (Image.ofProgram out))
    {literals : ConstArea} {bootRet : BitVec 64} {prog : Prog} {tbl : AbiTable W}
    (image : ProgOfImage arch obj literals bootRet prog tbl)
    (lambdas : literals.lambda = obj.lambdaCode) {caller : Nat}
    (syms : ∀ (cg : Std.U32) (cf : BeamcCore.Verify.encode.CompiledFunc),
      out.funcs.val[cg.val]? = some cf →
      (prog.consts caller).syms (.XEntry cg) = BitVec.ofNat 64 cf.xentry.val)
    {mod fid n : Nat} (hmc : MachClosure st.mach target mod fid n) :
    ∃ (g : BeamcCore.Opt.ssa.SsaFunction) (lf : BeamcCore.Mach.lower_rt.LowFunction) (k : Nat),
      st.core.functions.val[fid]? = some g ∧ g.id.val = fid ∧ g.mod_atom.val = mod ∧
      g.conv = .Boxed ∧
      st.low.functions.val[fid]? = some lf ∧ lf.ssa.id.val = fid ∧ lf.ssa.mod_atom.val = mod ∧
      lf.ssa.param_types.val.length = g.param_types.val.length ∧
      st.funIndex mod fid = some (k, n) ∧ n ≤ g.param_types.val.length ∧
      BeamcProofs.Sim.F0.MakeFunLink prog caller fid mod k (g.param_types.val.length - n) n := by
  obtain ⟨g, lf, cf, k, hg, hgi, hgm, hgb, hlf, hli, hlm, hlp, hcf, hk, hkey, hle, har⟩ :=
    closure_params spec hfin linked hmc
  obtain ⟨cf', k', hcf', hk', hlam⟩ :=
    ClosureLambda.lambdaCode_of_closure ends eR e1 st.mach target true out hfin linked hmc
  rw [hcf] at hcf'
  obtain rfl := Option.some.inj hcf'
  rw [hk] at hk'
  obtain rfl := Option.some.inj hk'
  obtain ⟨-, -, -, -, -, -, -, hfu, -, -, -, hlo, -⟩ := driver
  have hfunc : obj.funcs[fid]? = some (cf.xentry.val, cf.mod_atom.val, cf.arity.val) := by
    rw [hfu]
    simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hcf]
  have hlam' : obj.lambdaCode mod k (g.param_types.val.length - n) n =
      some (UInt64.ofNat cf.xentry.val) := by
    rw [← hlam _ har]; unfold Image.lambdaCode; rw [hfu, hlo]
  have hidx : obj.funIndexOf fid = some k := by
    rw [← hk]; unfold Image.funIndexOf; rw [hfu, hlo]
  -- the image's module of `fid` is the closure's: the lambda table found it there
  have hmod : cf.mod_atom.val = mod := by
    obtain ⟨f, hf, hfm, -⟩ := hmc
    obtain ⟨out0, w, ⟨sites, addrs, rets⟩, hlay, -, hfuncs⟩ :=
      Orch.finish_checked_layout ends eR e1 st.mach target true out hfin
    obtain ⟨-, -, hall⟩ := ProgOfImageX86.layout_tables hlay
    obtain ⟨f', cf', hf', hcf', e⟩ := hall fid (List.getElem?_eq_some_iff.mp hf).1
    rw [hf] at hf'; rw [← hfuncs, hcf] at hcf'
    cases hf'; cases hcf'
    rw [e]; exact hfm
  rw [hmod] at hfunc
  exact ⟨g, lf, k, hg, hgi, hgm, hgb, hlf, hli, hlm, hlp, hkey, hle,
    makeFunLink_of_image image lambdas (by scalar_tac) hfunc hlam' hidx
      (fun cg h => syms cg cf (by rw [h]; exact hcf))⟩

/-- **The link of every `CallRt MakeFun` of a compile run**: op `j` of function `caller` has a site
naming a callee `f`, a user arity `u` and a capture count `n`, and `f` is linked as the closure of its own
module and FunT index, with `u` arguments and `n` captures. `u` is the lifted function's parameters less `n`,
the arity the source's `MakeFun` names, and the site's word for the call's arity register. The
lowered function `lf` has the same module and parameter count, as `MakeFunSource.link` states it. -/
theorem makeFunLink_of_op {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (spec : CompileSpec bm raw target witness extra st)
    {E : Type} {ends : BeamcCore.Orch.PipelineEnds E} {eR e1 : E}
    {out : BeamcCore.Verify.encode.CompiledProgram}
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach target true = ok (.Ok out, e1))
    (linked : LinkedRowsChecked st.beam st.mach out)
    {W : Type} {arch : Arch} {obj : Image} (driver : DriverAgrees obj (Image.ofProgram out))
    {literals : ConstArea} {bootRet : BitVec 64} {prog : Prog} {tbl : AbiTable W}
    (image : ProgOfImage arch obj literals bootRet prog tbl)
    (lambdas : literals.lambda = obj.lambdaCode) {caller : Nat}
    (syms : ∀ (cg : Std.U32) (cf : BeamcCore.Verify.encode.CompiledFunc),
      out.funcs.val[cg.val]? = some cf →
      (prog.consts caller).syms (.XEntry cg) = BitVec.ofNat 64 cf.xentry.val)
    {pf : BeamcCore.Mach.mach.PhysMachFunction} {j : Std.Usize} {safepoint : Std.U32}
    (hpf : st.mach.functions.val[caller]? = some pf)
    (hop : pf.ops.val[j.val]? = some (.CallRt .MakeFun safepoint)) :
    ∃ (args : Std.U8 × Std.U8 × Std.U8) (f u n : Std.U32) (g : BeamcCore.Opt.ssa.SsaFunction)
      (lf : BeamcCore.Mach.lower_rt.LowFunction) (k : Nat),
      BeamcCore.Orch.closure_rows.make_fun_args target = ok args ∧
      BeamcCore.Orch.closure_rows.make_fun_site (alloc.vec.Vec.deref pf.ops) j args =
        ok (some (f, u, n)) ∧
      st.core.functions.val[f.val]? = some g ∧
      st.low.functions.val[f.val]? = some lf ∧ lf.ssa.id.val = f.val ∧
      lf.ssa.mod_atom.val = g.mod_atom.val ∧
      lf.ssa.param_types.val.length = g.param_types.val.length ∧
      st.funIndex g.mod_atom.val f.val = some (k, n.val) ∧ n.val ≤ g.param_types.val.length ∧
      u.val = g.param_types.val.length - n.val ∧
      BeamcProofs.Sim.F0.MakeFunLink prog caller f.val g.mod_atom.val k u.val n.val := by
  obtain ⟨args, f, u, n, mf, hargs, hsite, hmf, hsum, hmc⟩ :=
    machClosure_of_makeFun ends eR e1 st.mach target true out hfin hpf hop
  obtain ⟨g, lf, k, hg, -, hgm, -, hlf, hli, hlm, hlp, hkey, hle, link⟩ :=
    makeFunLink_compiled spec hfin linked driver image lambdas syms hmc
  rw [← hgm] at hlm hkey link
  have hu : u.val = g.param_types.val.length - n.val := by
    have := sel_nparams spec hmf hlf
    omega
  exact ⟨args, f, u, n, g, lf, k, hargs, hsite, hg, hlf, hli, hlm, hlp, hkey, hle, hu, by rw [hu]; exact link⟩

/-- **The x86-64 instance** (`instX86`): its constants resolve the x-entry symbol of a function to the
function's x-entry in the encoder's output `enc` (`x86XSymAddr`), whose functions are the run's
output's. `ProgOfImageX86.instX86_progOfImage` gives `image`. -/
theorem instX86_makeFunLink {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (spec : CompileSpec bm raw target witness extra st)
    {E : Type} {ends : BeamcCore.Orch.PipelineEnds E} {eR e1 : E}
    {out enc : BeamcCore.Verify.encode.CompiledProgram}
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach target true = ok (.Ok out, e1))
    (linked : LinkedRowsChecked st.beam st.mach out) (funcs : out.funcs = enc.funcs)
    {W : Type} {obj : Image} (driver : DriverAgrees obj (Image.ofProgram out))
    {w : BeamcCore.Verify.encode.EncodeWitness} {addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32)}
    {literals : ConstArea} {bootRet : BitVec 64} {bifOfKey : Nat → Option (Nat × Nat × Nat)}
    {dataAddr : String → Option (BitVec 64)}
    (image : ProgOfImage Arch.x86 obj literals bootRet
      (instX86 st (Image.ofProgram out) enc w addrs bootRet literals bifOfKey dataAddr).prog
      ((instX86 st (Image.ofProgram out) enc w addrs bootRet literals bifOfKey dataAddr).tbl W))
    (lambdas : literals.lambda = obj.lambdaCode) (caller : Nat)
    {mod fid n : Nat} (hmc : MachClosure st.mach target mod fid n) :
    ∃ (g : BeamcCore.Opt.ssa.SsaFunction) (lf : BeamcCore.Mach.lower_rt.LowFunction) (k : Nat),
      st.core.functions.val[fid]? = some g ∧ g.id.val = fid ∧ g.mod_atom.val = mod ∧
      g.conv = .Boxed ∧
      st.low.functions.val[fid]? = some lf ∧ lf.ssa.id.val = fid ∧ lf.ssa.mod_atom.val = mod ∧
      lf.ssa.param_types.val.length = g.param_types.val.length ∧
      st.funIndex mod fid = some (k, n) ∧ n ≤ g.param_types.val.length ∧
      BeamcProofs.Sim.F0.MakeFunLink
        (instX86 st (Image.ofProgram out) enc w addrs bootRet literals bifOfKey dataAddr).prog
        caller fid mod k (g.param_types.val.length - n) n := by
  refine makeFunLink_compiled spec hfin linked driver image lambdas (fun cg cf hcf => ?_) hmc
  show BitVec.ofNat 64 (((enc.funcs.val[cg.val]?).map (·.xentry.val)).getD 0) = _
  rw [← funcs, hcf]; rfl

/-! ## The premises of `makeFunLink_of_image` hold together (R10) -/

open BeamcProofs.Top.LoadsImageWitness BeamcProofs.Top.LinkDataWitness BeamcProofs.Top.ClosureLambda

/-- `progLam` with constants: an x-entry symbol is its function's x-entry in `objF0Lam`. -/
noncomputable def progLamSyms : Prog :=
  { progLam with
    consts := fun _ =>
      { syms := fun
          | .XEntry g => BitVec.ofNat 64 (((objF0Lam.funcs[g.val]?).map (·.1)).getD 0)
          | _ => 0 } }

/-- `ProgOfImage` reads nothing of the constants. -/
theorem progLamSyms_image : ProgOfImage Arch.x86 objF0Lam (litsOf objF0Lam.lambdaCode) bootRetBV
    progLamSyms tblLam :=
  let h := progLam_image
  ⟨h.table, h.stackRoots, h.frameSize, h.csrMask, h.walked, h.safepoint, h.atomName, h.atomCount, h.bifFirst,
    h.literals, h.entryRet, h.funcCount, h.funcAt, h.modAtom, h.funIndexAt, h.primOf, h.bifOfKey, h.xret⟩

/-- **`makeFunLink_of_image` is not vacuous (R10)**: function 2 of `objF0Lam`, the lambda `(31, 0)` of no
argument and one capture at x-entry 368, is linked. The object's lambda row is made up. -/
theorem makeFunLink_nondegenerate :
    BeamcProofs.Sim.F0.MakeFunLink progLamSyms 0 2 31 0 0 1 :=
  makeFunLink_of_image (x := 368) (params := 1) progLamSyms_image loadsImage_lam.lambdas (by decide)
    (by rw [objF0Lam_funcs]; rfl) objF0Lam_lambdaCode
    (by unfold Image.funIndexOf; rw [objF0Lam_funcs, objF0Lam_localFuns]; rfl)
    (fun cg h => by
      show BitVec.ofNat 64 (((objF0Lam.funcs[cg.val]?).map (·.1)).getD 0) = _
      rw [h, objF0Lam_funcs]; rfl)

end BeamcProofs.Top.MakeFunLinkOfImage

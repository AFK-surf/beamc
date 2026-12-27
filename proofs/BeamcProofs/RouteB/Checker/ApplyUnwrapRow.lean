import BeamcProofs.CertCheck.SameRequest
import BeamcProofs.CertCheck.TailVals

/-!
# A dynamic apply's row at any argument count (APPLY-ERLANG-STUB)

`RowSem.applyMfa .terms` reads a call of `erlang:apply/2,3` by what it unwraps to (`resolveUnwrapped`) and any other by
the MFA loop (`resolveMfa`). The source's `invokeExport` reads both by `unwrapApply`, which leaves any other call as it
is. Here the row is put in the source's form, so that its consumers have one case:

* `isApply_eq_of_table`: the program's `erlang:apply/2,3` is the runtime's, over one atom table;
* `resolveUnwrapped_of_terms`: at two atoms, whatever the count, the row says `resolveUnwrapped` of what the source
  unwraps the call to;
* `unwrapped_shown`: the values of the unwrapped call are represented where the call's own are (`Shown`): they are the
  elements of a list among them, or a local fun among them;
* `ApplyStep`, `unwrapApplyBy_cost`, `applyStep_unwrapped`: the source's step at a dynamic apply is one charge, events
  that are erased, and `run` of what the call unwraps to, whether it is `erlang:apply/2,3` or not;
* `run_undefined`, `run_function`, `run_badarity`, `run_local`: what `run` does with each unwrapped call.
-/

namespace BeamcProofs.RouteB.Checker.ApplyUnwrapRow

open BeamcProofs.CertCheck.WorldAhead (argsRepr_functional)
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (heapView ArgsRepr xWord)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **The program's `erlang:apply/2,3` is the runtime's** when both read one atom table (`ApplyNamesAgree` has one
direction). An atom outside the table has no name on either side. -/
theorem isApply_eq_of_table {prog : MachEv.Prog} {table : List String}
    (atomName : ∀ n, prog.atomName n = table.getD n "") {runtime : Runtime World} (names : runtime.atomNames = table) :
    prog.isApply = runtime.isApply := by
  have named : ∀ (n : Nat) (s : String), s ≠ "" → (prog.atomName n = s ↔ table[n]? = some s) := by
    intro n s ne
    rw [atomName, List.getD_eq_getElem?_getD]
    cases table[n]? with
    | none => simpa using Ne.symm ne
    | some t => simp
  funext m f n
  rw [Bool.eq_iff_iff, MachEv.Prog.isApply_iff, named m "erlang" (by decide), named f "apply" (by decide)]
  unfold Runtime.isApply
  rw [names]
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, and_assoc]

/-- **A call that is no `erlang:apply/2,3` unwraps to itself.** -/
theorem unwrapApplyBy_of_not {isApply : Nat → Nat → Nat → Bool} {m f : Nat} {args : List FullVal}
    (h : isApply m f args.length = false) : unwrapApplyBy isApply m f args = .call m f args [] 0 := by
  rw [unwrapApplyBy.eq_def, if_neg (by rw [h]; exact Bool.false_ne_true)]

/-- The MFA loop on the x registers of the call, whose values are `vals`, is the loop on `vals`. -/
theorem resolveVals_of_resolveMfa {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {runtime : Runtime World}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s s' : MachEv.State World} {tr : Trace} {w₁ : World} {a f : Nat}
    {vals : List FullVal}
    (repr : ArgsRepr (heapView arch prog s) ((List.range vals.length).map (fun i => xWord abi s i)) vals)
    (h : MachEv.resolveMfa arch abi prog runtime exportOf s tr w₁ s' a f vals.length) :
    MachEv.resolveVals arch abi prog runtime exportOf s tr w₁ s' a f vals := by
  obtain ⟨nif, -, h⟩ := h
  refine ⟨nif, ?_⟩
  split at h
  · rename_i adm
    rw [if_pos adm]
    obtain ⟨vals', outcome, repr', call, step, h⟩ := h
    obtain rfl : vals = vals' := argsRepr_functional repr repr'
    exact ⟨outcome, call, step, h⟩
  · rename_i adm
    rw [if_neg adm]
    split at h
    · rename_i entry he
      rw [he]
      obtain ⟨h1, h2, h3, keep⟩ := h
      refine ⟨h1, h2, h3, ?_⟩
      obtain ⟨len, at'⟩ := List.forall₂_iff_get.mp repr
      refine List.forall₂_iff_get.mpr ⟨by simp, fun i hi hi' => ?_⟩
      have old := at' i (by simpa using hi') hi'
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at old ⊢
      exact keep i hi' _ old
    · rename_i he
      rw [he]
      exact h

/-- **The row of a dynamic apply at two atoms, in the source's form**: whatever the argument count, it is
`resolveUnwrapped` of what the source unwraps the call to. `vals`: the values of the `n` arguments. -/
theorem resolveUnwrapped_of_terms {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {runtime : Runtime World}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s s' : MachEv.State World} {tr : Trace} {w₁ : World}
    (h : MachEv.RowSem.holds arch abi prog runtime (.applyMfa .terms exportOf) s tr w₁ s') {a f : Nat}
    (rm : FullRepr (heapView arch prog s) (arch.arg s.m 1) (.atom a))
    (rf : FullRepr (heapView arch prog s) (arch.arg s.m 2) (.atom f)) {vals : List FullVal}
    (arity : (arch.arg s.m 3).toNat = vals.length) (small : vals.length < abi.xMax)
    (repr : ArgsRepr (heapView arch prog s) ((List.range vals.length).map (fun i => xWord abi s i)) vals) :
    MachEv.resolveUnwrapped arch abi prog runtime exportOf s tr w₁ s' (unwrapApplyBy prog.isApply a f vals) := by
  simp only [MachEv.RowSem.holds, arity] at h
  obtain ⟨vm, vf, rm', rf', h⟩ := h
  obtain rfl : FullVal.atom a = vm := FullRepr.functional rm rm'
  obtain rfl : FullVal.atom f = vf := FullRepr.functional rf rf'
  simp only [if_pos small] at h
  split at h
  · obtain ⟨-, vals', repr', h⟩ := h
    obtain rfl : vals = vals' := argsRepr_functional repr repr'
    exact h
  · rename_i no
    rw [unwrapApplyBy_of_not (Bool.eq_false_iff.mpr no)]
    exact ⟨h.1, resolveVals_of_resolveMfa repr h.2⟩

/-! ## The unwrapped call's values -/

/-- Some word represents `v`. -/
def Shown (h : HeapView) (v : FullVal) : Prop := ∃ w, FullRepr h w v

theorem shown_of_args {h : HeapView} {ws : List (BitVec 64)} {vs : List FullVal} (r : ArgsRepr h ws vs) :
    ∀ x ∈ vs, Shown h x := by
  unfold ArgsRepr at r
  induction r with
  | nil => simp
  | cons hw _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, hw⟩
    · exact ih x hx

/-- Values that are each represented have one word each. -/
theorem words_of_shown {h : HeapView} {xs : List FullVal} (sh : ∀ x ∈ xs, Shown h x) :
    ∃ argWord : Nat → BitVec 64, ArgsRepr h ((List.range xs.length).map argWord) xs := by
  unfold ArgsRepr
  induction xs with
  | nil => exact ⟨fun _ => 0, List.Forall₂.nil⟩
  | cons x xs ih =>
    obtain ⟨w, hw⟩ := sh x (by simp)
    obtain ⟨aw, ha⟩ := ih fun y hy => sh y (List.mem_cons_of_mem _ hy)
    refine ⟨fun i => match i with
      | 0 => w
      | i + 1 => aw i, ?_⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    exact List.Forall₂.cons hw ha

/-- The elements of a represented list are represented. -/
theorem properList_shown {h : HeapView} :
    ∀ (v : FullVal) {w : BitVec 64} {xs : List FullVal}, FullRepr h w v → v.properList? = some xs →
      ∀ x ∈ xs, Shown h x
  | .nil, _, xs, _, e => by
    simp only [FullVal.properList?, Option.some.injEq] at e
    subst e
    simp
  | .cons hd tl, _, xs, r, e => by
    simp only [FullVal.properList?, Option.map_eq_some_iff] at e
    obtain ⟨xs', e', rfl⟩ := e
    obtain ⟨wh, wt, rh, rt⟩ : ∃ wh wt, FullRepr h wh hd ∧ FullRepr h wt tl := by
      cases r with
      | legacy _ hc => simp [isCell] at hc
      | cons _ _ _ _ rh rt => exact ⟨_, _, rh, rt⟩
      | entity _ _ e => cases e
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, rh⟩
    · exact properList_shown tl rt e' x hx
  | .int _, _, _, _, e | .floatBits _, _, _, _, e | .atom _, _, _, _, e | .tuple _, _, _, _, e
  | .bitstring _, _, _, _, e | .map _, _, _, _, e | .fn _ _, _, _, _, e | .record _ _ _ _, _, _, _, e
  | .pid _, _, _, _, e | .port _, _, _, _, e | .ref _, _, _, _, e | .matchCtx _, _, _, _, e
  | .rawStacktrace _ _, _, _, _, e | .i64 _, _, _, _, e | .f64 _, _, _, _, e | .bool _, _, _, _, e => by
    simp [FullVal.properList?] at e

/-- What an unwrapped call passes on is represented: the arguments, and of a local fun the fun itself. -/
def UnwrapShown (h : HeapView) : Unwrapped → Prop
  | .call _ _ xs _ _ => ∀ x ∈ xs, Shown h x
  | .localFun fv m index arity caps xs _ _ =>
    fv = .fn (.local m index arity) caps ∧ Shown h fv ∧ ∀ x ∈ xs, Shown h x
  | .raise _ _ _ => True

theorem UnwrapShown.after {h : HeapView} {u : Unwrapped} (hu : UnwrapShown h u) (evs : Trace) (c : Nat) :
    UnwrapShown h (u.after evs c) := by
  cases u <;> exact hu

private theorem unwrapped_shown_aux {h : HeapView} (isApply : Nat → Nat → Nat → Bool) :
    ∀ (n m f : Nat) (args : List FullVal), sizeOf args < n → (∀ x ∈ args, Shown h x) →
      UnwrapShown h (unwrapApplyBy isApply m f args)
  | 0, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, m, f, args, hn, sh => by
    rw [unwrapApplyBy.eq_def]
    split
    · split
      · rename_i modVal funVal argsVal _
        have hav : Shown h argsVal := sh _ (by simp)
        split
        · rename_i xs hxs
          have hxs' : ∀ x ∈ xs, Shown h x := hav.elim fun _ r => properList_shown argsVal r hxs
          split
          · split
            · exact UnwrapShown.after (unwrapped_shown_aux isApply n _ _ xs (by
                have := FullVal.properList?_sizeOf _ _ hxs
                simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec] at hn
                omega) hxs') _ _
            · split <;> exact True.intro
          · exact True.intro
        · split
          · split <;> exact True.intro
          · exact True.intro
      · rename_i funVal argsVal _
        have hfv : Shown h funVal := sh _ (by simp)
        have hav : Shown h argsVal := sh _ (by simp)
        split
        · rename_i xs hxs
          have hxs' : ∀ x ∈ xs, Shown h x := hav.elim fun _ r => properList_shown argsVal r hxs
          split
          · split
            · split
              · exact UnwrapShown.after (unwrapped_shown_aux isApply n _ _ xs (by
                  have := FullVal.properList?_sizeOf _ _ hxs
                  simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec] at hn
                  omega) hxs') _ _
              · exact True.intro
            · exact ⟨rfl, hfv, hxs'⟩
            · exact True.intro
            · exact True.intro
          · split
            · split <;> exact True.intro
            · exact True.intro
        · split <;> exact True.intro
      · exact sh
    · exact sh

/-- **The values of the unwrapped call are represented where the call's own are.** -/
theorem unwrapped_shown {h : HeapView} (isApply : Nat → Nat → Nat → Bool) (m f : Nat) {args : List FullVal}
    (sh : ∀ x ∈ args, Shown h x) : UnwrapShown h (unwrapApplyBy isApply m f args) :=
  unwrapped_shown_aux isApply _ m f args (Nat.lt_succ_self _) sh

/-! ## The source's step -/

/-- **The source's step is a dynamic apply** of `vm`, `vf` and `vs`, which answers as `mode` says. -/
def ApplyStep (X : BeamcProofs.CertCheck.CutWalk.CutCtx World) (σ : State World) (vm vf : FullVal) (vs : List FullVal)
    (mode : CallMode) : Prop :=
  FullSsa.step X.runtime X.code σ = apply X.runtime X.code.exports X.code.funs σ vm vf vs mode

/-- The call of two atoms: the charge, the call's event, and the export table's answer. -/
theorem apply_atoms (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World) (a f : Nat)
    (args : List FullVal) (mode : CallMode) :
    apply runtime exports funs s (.atom a) (.atom f) args mode =
      TracedStep.prepend (s.charge runtime 1).1 (TracedStep.prepend [.evApply a f args]
        (invokeExport runtime exports funs (s.charge runtime 1).2 a f args mode)) := rfl

/-- The reductions the unwrapping charges. -/
def cost : Unwrapped → Nat
  | .call _ _ _ _ c | .localFun _ _ _ _ _ _ _ c | .raise _ _ c => c

/-- **The unwrapping is free**: the call into `apply` was charged. -/
theorem unwrapApplyBy_cost (isApply : Nat → Nat → Nat → Bool) (m f : Nat) (args : List FullVal) :
    cost (unwrapApplyBy isApply m f args) = 0 := by
  have after : ∀ (evs : Trace) (u : Unwrapped), cost u = 0 → cost (u.after evs 0) = 0 := by
    intro evs u h
    cases u <;> simpa [cost, Unwrapped.after] using h
  fun_induction unwrapApplyBy isApply m f args
  all_goals first
    | exact after _ _ ‹_›
    | rfl

/-- A charge of nothing changes nothing. -/
theorem charge_zero (s : State World) (runtime : Runtime World) : s.charge runtime 0 = ([], s) := by
  simp [State.charge, Spec.charge]

/-- The events of an unwrapping are not observed. -/
theorem erase_unwrap {evs : Trace} (h : ∀ e ∈ evs, e.IsUnwrap) :
    BeamcProofs.Opt.FullPassSound.eraseInternalEvents evs = [] := by
  unfold BeamcProofs.Opt.FullPassSound.eraseInternalEvents
  rw [List.filter_eq_nil_iff]
  intro e he
  have := h e he
  cases e <;> simp_all [Event.IsUnwrap]

/-- What the source does with an unwrapped call. -/
def run (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World) (mode : CallMode) :
    Unwrapped → TracedStep (State World)
  | .call m f xs _ _ => invokeResolved runtime exports s m f xs mode
  | .localFun fv m index arity caps xs _ _ => enterLocalFun runtime funs s fv m index arity caps xs mode
  | .raise e _ _ => s.raise e

/-- A name the export table does not have is `undef`. -/
theorem run_undefined {runtime : Runtime World} {exports : Exports} {funs : FunEntries} {m f c : Nat}
    {xs : List FullVal} {evs : Trace} (undefined : exports m f xs.length = .undefined) (s : State World)
    (mode : CallMode) :
    run runtime exports funs s mode (.call m f xs evs c) = s.raise ⟨.error, .atom atomUndef, .nil⟩ := by
  simp only [run, invokeResolved, undefined]

/-- An exported function is entered with the arguments. -/
theorem run_function {runtime : Runtime World} {exports : Exports} {funs : FunEntries} {m f c pc : Nat}
    {xs : List FullVal} {evs : Trace} (function : exports m f xs.length = .function pc) (s : State World)
    (mode : CallMode) :
    run runtime exports funs s mode (.call m f xs evs c) = enterCall s ⟨m, pc⟩ xs mode := by
  simp only [run, invokeResolved, function]

/-- A local fun called with another number of arguments than it takes is `badarity`. -/
theorem run_badarity {runtime : Runtime World} {exports : Exports} {funs : FunEntries} {fv : FullVal}
    {m index arity c : Nat} {caps xs : List FullVal} {evs : Trace} (ne : arity ≠ xs.length) (s : State World)
    (mode : CallMode) :
    run runtime exports funs s mode (.localFun fv m index arity caps xs evs c) =
      s.raise ⟨.error, .tuple [.atom atomBadarity, .tuple [fv, xs.foldr FullVal.cons .nil]], .nil⟩ := by
  show enterLocalFun runtime funs s fv m index arity caps xs mode = _
  unfold enterLocalFun
  rw [if_pos (Ne.symm ne)]

/-- A local fun the image has is entered with the arguments, then its captures. -/
theorem run_local {runtime : Runtime World} {exports : Exports} {funs : FunEntries} {fv : FullVal}
    {m index c pc : Nat} {caps xs : List FullVal} {evs : Trace}
    (entry : funs m index = some ⟨pc, ⟨xs.length, caps.length⟩⟩) (s : State World) (mode : CallMode) :
    run runtime exports funs s mode (.localFun fv m index xs.length caps xs evs c) =
      enterCall s ⟨m, pc⟩ (xs ++ caps) mode := by
  show enterLocalFun runtime funs s fv m index xs.length caps xs mode = _
  unfold enterLocalFun
  rw [if_neg fun h => h rfl, entry]
  exact if_pos rfl

theorem prepend_nil (t : TracedStep (State World)) : t.prepend [] = t := by
  cases t <;> rfl

/-- **A call of `M:F(Args)` is its unwrapped call**, after events that are not observed. -/
theorem invokeExport_unwrapped (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World)
    (m f : Nat) (args : List FullVal) (mode : CallMode) :
    invokeExport runtime exports funs s m f args mode =
      (run runtime exports funs s mode (unwrapApply runtime m f args)).prepend (unwrapApply runtime m f args).events := by
  cases h : runtime.isApply m f args.length with
  | false =>
    rw [invokeExport_of_not_apply _ _ _ _ _ h, show unwrapApply runtime m f args = _ from unwrapApplyBy_of_not h]
    exact (prepend_nil _).symm
  | true =>
    rw [invokeExport_of_apply _ _ _ _ _ h]
    have free : cost (unwrapApply runtime m f args) = 0 := unwrapApplyBy_cost _ m f args
    cases hu : unwrapApply runtime m f args <;> rw [hu] at free <;> simp only [cost] at free <;> subst free <;>
      simp only [charge_zero, prepend_nil, run, Unwrapped.events]

/-- **The source's step at a dynamic apply of two atoms**: one charge, events that are not observed, and the unwrapped
call. Its consumers read the call the row reads (`resolveUnwrapped_of_terms`, `isApply_eq_of_table`). -/
theorem applyStep_unwrapped {X : BeamcProofs.CertCheck.CutWalk.CutCtx World} {σ : State World} {a f : Nat}
    {vs : List FullVal} {mode : CallMode} (step : ApplyStep X σ (.atom a) (.atom f) vs mode) :
    ∃ trs, BeamcProofs.Opt.FullPassSound.eraseInternalEvents trs = [] ∧
      FullSsa.step X.runtime X.code σ =
        (run X.runtime X.code.exports X.code.funs (σ.charge X.runtime 1).2 mode
          (unwrapApply X.runtime a f vs)).prepend trs := by
  refine ⟨(σ.charge X.runtime 1).1 ++ ([.evApply a f vs] ++ (unwrapApply X.runtime a f vs).events), ?_, ?_⟩
  · rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append,
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, BeamcProofs.CertCheck.TailVals.charge_erase σ 1,
      erase_unwrap (unwrapApply_events X.runtime a f vs)]
    rfl
  · rw [show FullSsa.step X.runtime X.code σ = _ from step, apply_atoms, invokeExport_unwrapped]
    cases run X.runtime X.code.exports X.code.funs (σ.charge X.runtime 1).2 mode (unwrapApply X.runtime a f vs) <;>
      simp only [TracedStep.prepend, List.append_assoc]

end BeamcProofs.RouteB.Checker.ApplyUnwrapRow

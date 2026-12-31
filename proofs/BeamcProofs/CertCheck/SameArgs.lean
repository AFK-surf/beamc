import BeamcProofs.CertCheck.SameRequest
import BeamcProofs.RouteB.Checker.Rule6Args
import BeamcProofs.CertCheck.BarrierReady
import BeamcProofs.CertCheck.BifCmpEff
import BeamcProofs.SsaSym.Typed
import BeamcProofs.RouteB.E2.Barrier
import BeamcProofs.CertCheck.SegprodSound
import BeamcProofs.CertCheck.XregWrites

/-!
# The source's arguments are what the machine's argument words represent (SAME-REQUEST; LV)

`BifReturn.callBif_both`'s premise `same`. An accepted pair says that each argument node of the barrier
represents the source's operand (`Rule6Args.BarArgsDenote`), and the barrier's argument nodes hold the machine's
argument words (`words`, from the producer's step: argument `j` is the leaf of the register the call reads it from).
A builtin's operands are `Term`s, so the source's argument list is the one the words represent.

`words_of`: the walk step that stops at the barrier resolves the step's argument nodes (`stop_args`), each to a node
with the word the producer's node has at the machine (`resolveAll_good`, `Rebuild.good_word`), and none is `NONE`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.SameArgs

open BeamcCore.CertCheck
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim (HeapView LaneRepr FullRepr)
open BeamcProofs.Sim.MachEv (ArgsRepr)
open BeamcProofs.SsaSym (valLane)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Cut.Word (WexpandSound)
open BeamcProofs.RouteB.Checker.Rule6Args (BarArgsDenote MovedIsSound)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot operand)

/-- The values a list of operands reads, one by one. -/
theorem reads_at {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} :
    ∀ {us : List BeamcCore.Opt.ssa.ValId} {vs : List FullVal},
      (us.map (operand entry)).mapM (Operand.read regs) = some vs →
      vs.length = us.length ∧ ∀ i (hi : i < us.length) (hv : i < vs.length), regs (slot entry us[i]) = some vs[i]
  | [], vs, h => by
    simp at h
    subst h
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | u :: us, vs, h => by
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, vs', hvs, rfl⟩ := h
    obtain ⟨hl, hall⟩ := reads_at hvs
    refine ⟨by simp [hl], fun i hi hv' => ?_⟩
    cases i with
    | zero => exact hv
    | succ i => exact hall i (by simpa using hi) (by simpa using hv')

/-- **`same`, from an accepted pair.** `words`: the barrier's argument nodes hold the row's argument words. -/
theorem same_of_args {V : BeamcProofs.SsaSym.Env} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {ls : certcheck_word.Lits} {alive : Slice Std.U32} {ep : Std.U32}
    {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} {us : List BeamcCore.Opt.ssa.ValId} {args : List Std.U32}
    (den : BarArgsDenote V ar ps ls alive ep entry regs us args) {Ew : WEnv} {ρ : Nat → BitVec 64}
    (sound : WexpandSound V Ew ρ ar ls alive ep) (live : ∀ u ∈ alive.val, Ew.live u.val)
    {hv : HeapView} (le : Ew.view.Le hv) (ms : MovedIsSound V ρ ar ps ep hv)
    {vs : List FullVal} (reads : (us.map (operand entry)).mapM (Operand.read regs) = some vs)
    (lanes : ∀ v ∈ vs, valLane v = .Term) {argWord : Nat → BitVec 64}
    (words : ∀ j (hj : j < args.length), ρ args[j].val = argWord j) :
    ArgsRepr hv ((List.range us.length).map argWord) vs := by
  obtain ⟨hlen, hall⟩ := den
  obtain ⟨hvl, hr⟩ := reads_at reads
  unfold ArgsRepr
  rw [List.forall₂_iff_get]
  refine ⟨by simp; omega, fun i h1 h2 => ?_⟩
  have hu : i < us.length := by simpa using h1
  have ha : i < args.length := by omega
  obtain ⟨-, -, hw⟩ := hall i hu ha
  have h := hw Ew ρ hv sound live le ms vs[i] (hr i hu h2)
  rw [lanes _ (List.getElem_mem h2), words i ha] at h
  change FullRepr hv (argWord i) vs[i] at h
  simpa using h

/-! ## `lanes`, and the destination's type

`wf` accepts every function of the lowered program again in a certified build (`recheck_lowered`,
`Top/RecheckFacts.lean` `program_loop`), and an accepted function is `WfTyped`
(`TypedWf.wfTyped_of_check_function`). So a builtin's operands and result are `Term`s. -/

open BeamcProofs.SsaSym (AllTy WfTyped Sigs) in
/-- **A `CallBif` row's destination and operands are `Term`s** (`CallReturned.callBack_callBif`'s `term`). -/
theorem callBif_types {sigs : Sigs} {f : BeamcCore.Opt.ssa.SsaFunction} (wf : WfTyped sigs f) {b k : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} (hb : f.blocks.val[b]? = some sb) {dst : BeamcCore.Opt.ssa.ValId}
    {m fn : Std.U32} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {exc}
    (hk : sb.instrs.val[k]? = some (.CallBif dst m fn args exc)) :
    f.val_types.val[dst.val]? = some .Term ∧ AllTy f args.val .Term :=
  (wf.2 b sb hb).1 _ (List.mem_of_getElem? hk)

open BeamcProofs.SsaSym (AllTy TyIs WfTyped Sigs) in
/-- **A `CallApply` row's destination, module, function and arguments are `Term`s.** -/
theorem callApply_types {sigs : Sigs} {f : BeamcCore.Opt.ssa.SsaFunction} (wf : WfTyped sigs f) {b k : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} (hb : f.blocks.val[b]? = some sb) {dst m fn : BeamcCore.Opt.ssa.ValId}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {exc}
    (hk : sb.instrs.val[k]? = some (.CallApply dst m fn args exc)) :
    f.val_types.val[dst.val]? = some .Term ∧ AllTy f (m :: fn :: args.val) .Term := by
  have h : TyIs f dst .Term ∧ TyIs f m .Term ∧ TyIs f fn .Term ∧ AllTy f args.val .Term :=
    (wf.2 b sb hb).1 _ (List.mem_of_getElem? hk)
  obtain ⟨hd, hm, hf, ha⟩ := h
  refine ⟨hd, fun u hu => ?_⟩
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hm
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hf
  · exact ha u hu

open BeamcProofs.SsaSym (AllTy TyIs WfTyped Sigs) in
/-- **A `CallFun` row's destination, function and arguments are `Term`s.** -/
theorem callFun_types {sigs : Sigs} {f : BeamcCore.Opt.ssa.SsaFunction} (wf : WfTyped sigs f) {b k : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} (hb : f.blocks.val[b]? = some sb) {dst fn : BeamcCore.Opt.ssa.ValId}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {exc}
    (hk : sb.instrs.val[k]? = some (.CallFun dst fn args exc)) :
    f.val_types.val[dst.val]? = some .Term ∧ AllTy f (fn :: args.val) .Term := by
  have h : TyIs f dst .Term ∧ TyIs f fn .Term ∧ AllTy f args.val .Term :=
    (wf.2 b sb hb).1 _ (List.mem_of_getElem? hk)
  obtain ⟨hd, hf, ha⟩ := h
  refine ⟨hd, fun u hu => ?_⟩
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hf
  · exact ha u hu

open BeamcProofs.SsaSym (AllTy WfTyped Sigs) in
/-- **A `TailCallBif`'s operands are `Term`s.** -/
theorem tailBif_types {sigs : Sigs} {f : BeamcCore.Opt.ssa.SsaFunction} (wf : WfTyped sigs f) {b : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} (hb : f.blocks.val[b]? = some sb) {m fn : Std.U32}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (hbif : sb.term = .TailCallBif m fn args) :
    AllTy f args.val .Term := by
  have h := (wf.2 b sb hb).2
  rw [hbif] at h
  exact h

open BeamcProofs.SsaSym (AllTy WfTyped Sigs) in
/-- **A `TailCallApply`'s module, function and arguments are `Term`s.** -/
theorem tailApply_types {sigs : Sigs} {f : BeamcCore.Opt.ssa.SsaFunction} (wf : WfTyped sigs f) {b : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} (hb : f.blocks.val[b]? = some sb) {m fn : BeamcCore.Opt.ssa.ValId}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (happ : sb.term = .TailCallApply m fn args) :
    AllTy f (m :: fn :: args.val) .Term := by
  have h := (wf.2 b sb hb).2
  rw [happ] at h
  obtain ⟨hm, hf, ha⟩ := h
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hm
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hf
  · exact ha u hu

open BeamcProofs.SsaSym (EnvTyped AllTy TypedOps denote laneOf valType valTypeCode) in
/-- **`lanes`**: operands of type `Term` read `Term`-lane values. `node`: an operand has a node of its type's lane that
denotes its register's value (the row's own `src_val` runs: `src_val_sound`, `src_val_lane`). The environment itself
gives no value to an operand that has a node. -/
theorem lanes_of_types {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env} (envT : EnvTyped f V)
    {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} {us : List BeamcCore.Opt.ssa.ValId}
    (ty : AllTy f us .Term)
    (node : ∀ u ∈ us, ∀ x, regs (slot entry u) = some x → ∃ A i, TypedOps f A ∧ denote A V i = some x ∧
      (laneOf f A i).map valTypeCode = (valType f u).map valTypeCode)
    {vs : List FullVal} (reads : (us.map (operand entry)).mapM (Operand.read regs) = some vs) :
    ∀ v ∈ vs, valLane v = .Term := by
  obtain ⟨hl, hr⟩ := reads_at reads
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hu : i < us.length := by omega
  have hm : us[i] ∈ us := List.getElem_mem hu
  obtain ⟨A, n, tA, den, lane⟩ := node _ hm _ (hr i hu hi)
  have ht : valType f us[i] = some .Term := ty _ hm
  rw [ht] at lane
  cases hln : laneOf f A n with
  | none => rw [hln] at lane; simp at lane
  | some t =>
    rw [hln] at lane
    obtain rfl : t = .Term := by cases t <;> simp [valTypeCode] at lane ⊢
    exact (BeamcProofs.SsaSym.denote_laneValue envT tA n _ _ hln den).1

section
open BeamcProofs.RouteB.Checker.Rule6Args (ArgRun bar_args_ok_runs fr_down)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.SsaSym (NONE TypedOps denote laneOf valType valTypeCode denote_prefix)
open BeamcProofs.SsaSym.Ext (absArena EnvDenote DefDominates DstSafe src_val_sound src_val_lane envDenote_prefix laneOf_prefix
  const_recipe)

/-- **An accepted pair's operand runs**, one `arg_ok` per operand. -/
theorem pair_barrier_runs {f : BeamcCore.Opt.ssa.SsaFunction} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : certcheck_mach.path_check.P}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {work work' : Std.U64} {res : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key work = ok (some res, ar', ps', work')) :
    ∃ bar, ps.bars.val[ps.next_bar.val]? = some bar ∧ ∀ j < key.2.2.val.length,
      ArgRun f ps key.2.2.val bar.args.val bar.epoch ar ar' j := by
  obtain ⟨kop, kimm, kvs⟩ := key
  unfold certcheck_mach.path_check.pair_barrier at h
  simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  obtain ⟨⟨ts, ss⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨bar, hbarIdx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨blt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbarIdx
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  obtain ⟨bimm, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  obtain ⟨sa, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨al, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  obtain ⟨⟨b1, ar1, work1⟩, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  simp only [uncurry_apply_pair] at h
  split at h
  · rename_i b1t
    obtain ⟨res', -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i5, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i6, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, Option.some.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    have hbar : ps.bars.val[ps.next_bar.val]? = some ps.bars.val[ps.next_bar.val] :=
      List.getElem?_eq_getElem blt
    obtain ⟨-, runs⟩ := bar_args_ok_runs hbar (b1t ▸ hb)
    exact ⟨_, hbar, fun j hj => by
      simpa [alloc.vec.Vec.deref] using runs j (by simpa [alloc.vec.Vec.deref] using hj)⟩
  · cases Result.ok_injective h

/-- **`lanes_of_types`' `node`, from an operand's run**: at the end arena `a` the operand has a node of its type's
lane that denotes its register's value. -/
theorem argRun_node {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ps : certcheck_mach.path_check.P} {us : List BeamcCore.Opt.ssa.ValId} {args : List Std.U32} {ep : Std.U32}
    {ar a : BeamcCore.Opt.ssa_sym.sym.Arena} {j : Nat} (run : ArgRun f ps us args ep ar a j)
    (nov : a.overflow = false) (bd : (absArena a).length < NONE)
    {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote (absArena ar) V f entry ps regs pos) (dsafe : DstSafe f) (hj : j < us.length)
    (dom : DefDominates f us[j] pos) (rf : BeamcProofs.SsaSym.Ext.RawFlow f)
    (nr : ¬ BeamcProofs.SsaSym.Ext.RawId f us[j]) :
    ∃ i, denote (absArena a) V i = regs (slot entry us[j]) ∧
      (laneOf f (absArena a) i).map valTypeCode = (valType f us[j]).map valTypeCode := by
  obtain ⟨a0, arA, vn, f0, hv, vne, f1⟩ := run.src hj
  obtain ⟨nov0, pre0⟩ := fr_down ((BeamcProofs.RouteB.Checker.Rule6Args.gt_src_val _ hv).trans f1) nov bd
  have bd0 : (absArena a0).length < NONE := Nat.lt_of_le_of_lt pre0.length_le bd
  have env0 := envDenote_prefix env (fr_down f0 nov0 bd0).2
  obtain ⟨novA, preA⟩ := fr_down f1 nov bd
  have bdA : (absArena arA).length < NONE := Nat.lt_of_le_of_lt preA.length_le bd
  have vne' : vn.val ≠ NONE := fun e => vne (UScalar.eq_of_val_eq (by rw [e, BeamcProofs.SsaSym.Ext.none_val]))
  obtain ⟨-, inA, den⟩ := src_val_sound hv novA bdA env0 dom vne' rf nr
  obtain ⟨-, lane⟩ := src_val_lane hv novA bdA (fun w i hw hn => (env0.1 w i hw hn).1) env0.2.2.2.1
    (fun ins' d n hr => dsafe ins' [] d _ (.inl (const_recipe hr []))) vne'
  exact ⟨vn.val, by rw [denote_prefix V preA vn.val inA, den], by rw [laneOf_prefix preA inA]; exact lane⟩

end

open BeamcProofs.RouteB.Checker.Rule6Args (pair_barrier_args) in
open BeamcProofs.SsaSym (NONE TypedOps EnvTyped AllTy) in
open BeamcProofs.SsaSym.Ext (absArena EnvDenote DefDominates) in
/-- **`same`, from the walk's acceptance of the pair**: the source's values of the row's operands are what the words
`argWord` represent. `words`: the barrier's argument nodes hold them (`bifDirect_words`, `resolver_words`); `ty`: the
operands are `Term`s (`callBif_types`, `tailBif_types`); `tyA`: the walk's arena is typed (SRC-TYPED). -/
theorem same_of_pair {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {work work' : Std.U64} {res : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key work = ok (some res, ar', ps', work'))
    (nov : ar'.overflow = false) (bd : (absArena ar').length < NONE)
    {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote (absArena ar) V f entry ps regs pos) (dom : ∀ u ∈ key.2.2.val, DefDominates f u pos)
    (envT : EnvTyped f V) (tyA : TypedOps f (absArena ar')) (ty : AllTy f key.2.2.val .Term)
    {bar : certcheck_mach.path_check.Bar} (hbar : ps.bars.val[ps.next_bar.val]? = some bar)
    {alive : alloc.vec.Vec Std.U32} {ls : certcheck_word.Lits}
    (hal : certcheck_mach.path_check.alive_at ps bar.epoch = ok alive)
    (hls : certcheck_mach.path_check.lits_at ps bar.epoch = ok ls) {Ew : WEnv} {ρ : Nat → BitVec 64}
    (sound : WexpandSound V Ew ρ ar' ls (alloc.vec.Vec.deref alive) bar.epoch)
    (live : ∀ u ∈ (alloc.vec.Vec.deref alive).val, Ew.live u.val) {hv : BeamcProofs.Sim.HeapView}
    (le : Ew.view.Le hv) (ms : MovedIsSound V ρ ar' ps bar.epoch hv) {vs : List FullVal}
    (reads : (key.2.2.val.map (operand entry)).mapM (Operand.read regs) = some vs) {argWord : Nat → BitVec 64}
    (words : ∀ j (hj : j < bar.args.val.length), ρ bar.args.val[j].val = argWord j)
    (rf : BeamcProofs.SsaSym.Ext.RawFlow f) (nr : ∀ u ∈ key.2.2.val, ¬ BeamcProofs.SsaSym.Ext.RawId f u) :
    ArgsRepr hv ((List.range key.2.2.val.length).map argWord) vs := by
  obtain ⟨-, -, -, -, bar1, hb1, -, -, -, hden⟩ := pair_barrier_args h nov bd env dom rf nr
  obtain rfl := Option.some.inj (hb1.symm.trans hbar)
  obtain ⟨bar2, hb2, runs⟩ := pair_barrier_runs h
  obtain rfl := Option.some.inj (hb2.symm.trans hbar)
  refine same_of_args (hden alive ls hal hls) sound live le ms reads (lanes_of_types envT ty (fun u hu x hx => ?_) reads) words
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨i, den, lane⟩ := argRun_node (runs j hj) nov bd env (BeamcProofs.SsaSym.Ext.dstSafe f) hj (dom _ hu)
    rf (nr _ hu)
  exact ⟨_, i, tyA, den.trans hx, lane⟩

/-! ## `words` -/

open ControlFlow
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState (substS)
open BeamcProofs.CertCheck.EvalStable (evalC)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.Ssa (bind_eq_ok)

/-- **`resolve_all`**: one result per node, each `Good` for its node when it is not `NONE`. -/
theorem resolveAll_good (R : Reads) {ar ar' : Arena} {st st' : certcheck_mach.MState} {xs : Slice Std.U32}
    {out : alloc.vec.Vec Std.U32} (h : certcheck_mach.resolve_all ar st xs = ok (out, ar', st')) :
    out.val.length = xs.val.length ∧ ∀ j (hj : j < out.val.length) (hx : j < xs.val.length),
      out.val[j] ≠ ssa_sym.sym.NONE → Good R ar' st' xs.val[j] out.val[j] := by
  unfold certcheck_mach.resolve_all certcheck_mach.resolve_all_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × certcheck_mach.MState × alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.resolve_all_loop.body xs x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => x.2.2.1.val.length = x.2.2.2.val ∧ x.2.2.2.val ≤ xs.val.length ∧
      ∀ j (hj : j < x.2.2.1.val.length) (hx : j < xs.val.length), x.2.2.1.val[j] ≠ ssa_sym.sym.NONE →
        Good R x.1 x.2.1 xs.val[j] x.2.2.1.val[j])
    (fun y => y.1.val.length = xs.val.length ∧ ∀ j (hj : j < y.1.val.length) (hx : j < xs.val.length),
      y.1.val[j] ≠ ssa_sym.sym.NONE → Good R y.2.1 y.2.2 xs.val[j] y.1.val[j]) ?_ ?_ _ _
    ⟨rfl, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ h
  · rintro ⟨ar1, st1, out1, i⟩ ⟨ar2, st2, out2, i2⟩ ⟨l1, l2, g⟩ step
    unfold certcheck_mach.resolve_all_loop.body at step
    dsimp only at step l1 l2 g ⊢
    split at step
    · obtain ⟨y, hy, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, ar3, st3⟩, hs, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o, ho, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k, hk, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hy
      have ho' := BeamcProofs.CertCheck.SubstMemo.vec_push_ok ho
      have hk' : k.val = i.val + 1 := by
        have := UScalar.add_equiv i 1#usize; rw [hk] at this; simp at this; omega
      obtain ⟨s1, g1⟩ := substS R hs
      refine ⟨by rw [ho']; simp; omega, by omega, fun j hj hx hne => ?_⟩
      simp only [ho'] at hj hne ⊢
      by_cases hjl : j < out1.val.length
      · rw [List.getElem_append_left hjl] at hne ⊢
        exact good_mono R _ _ _ _ _ _ s1.1 (g j hjl hx hne)
      · have hji : j = out1.val.length := by simp at hj; omega
        subst hji
        rw [List.getElem_append_right (Nat.le_refl _)] at hne ⊢
        simp only [Nat.sub_self, List.getElem_singleton] at hne ⊢
        have : xs.val[out1.val.length] = xs.val[i.val] := by congr 1
        rw [this]
        exact g1 hne
    · exact absurd (Result.ok_injective step) (by simp)
  · rintro ⟨ar1, st1, out1, i⟩ ⟨o, ar2, st2⟩ ⟨l1, l2, g⟩ step
    unfold certcheck_mach.resolve_all_loop.body at step
    dsimp only at step l1 l2 g ⊢
    split at step
    · obtain ⟨y, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, ar3, st3⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o', -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j, -, step⟩ := (bind_eq_ok _ _ _).mp step
      exact absurd (Result.ok_injective step) (by simp)
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have : ¬ (i < Slice.len xs) := hge
      simp [Slice.len] at this
      exact ⟨by omega, g⟩

/-- `any_none` answering `false`: no entry is `NONE`. -/
theorem anyNone_false {xs : Slice Std.U32} (h : certcheck_mach.any_none xs = ok false) :
    ∀ j (hj : j < xs.val.length), xs.val[j] ≠ ssa_sym.sym.NONE := by
  unfold certcheck_mach.any_none certcheck_mach.any_none_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Std.Usize × Bool) => certcheck_mach.any_none_loop.body xs x.1 x.2)
    (fun x => x.2 = false → ∀ j (hj : j < xs.val.length), j < x.1.val → xs.val[j] ≠ ssa_sym.sym.NONE)
    (fun b => b = false → ∀ j (hj : j < xs.val.length), xs.val[j] ≠ ssa_sym.sym.NONE) ?_ ?_ _ _
    (fun _ j _ hj => absurd hj (Nat.not_lt_zero _)) h rfl
  · rintro ⟨i, f⟩ ⟨i', f'⟩ inv step
    unfold certcheck_mach.any_none_loop.body at step
    dsimp only at step inv ⊢
    split at step
    · obtain ⟨x, hx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨f1, hf1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k, hk, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
      have hk' : k.val = i.val + 1 := by
        have := UScalar.add_equiv i 1#usize; rw [hk] at this; simp at this; omega
      intro hf j hj hji
      by_cases hn : xs.val[i.val] = ssa_sym.sym.NONE
      · rw [if_pos hn] at hf1
        rw [← Result.ok_injective hf1] at hf
        cases hf
      · rw [if_neg hn] at hf1
        by_cases hjl : j < i.val
        · exact inv ((Result.ok_injective hf1).trans hf) j hj hjl
        · obtain rfl : j = i.val := by omega
          exact hn
    · exact absurd (Result.ok_injective step) (by simp)
  · rintro ⟨i, f⟩ b inv step
    unfold certcheck_mach.any_none_loop.body at step
    dsimp only at step inv ⊢
    split at step
    · obtain ⟨x, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨f1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k, -, step⟩ := (bind_eq_ok _ _ _).mp step
      exact absurd (Result.ok_injective step) (by simp)
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      have : ¬ (i < Slice.len xs) := hge
      simp [Slice.len] at this
      exact fun hf j hj => inv hf j hj (by omega)

theorem clone_u64_val {v w : alloc.vec.Vec Std.U64}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU64 v = ok w) : w.val = v.val := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, h⟩ := (bind_eq_ok _ _ _).mp h
  have sp := Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := v.slice) (fun _ _ => rfl)
  rw [hs] at sp
  have e := (Aeneas.Std.WP.spec_ok _).mp sp
  subst e
  rw [← Result.ok_injective h]

set_option maxHeartbeats 1000000 in
/-- **The walk step that stops at a barrier** has the barrier's own operation and immediates, and resolves the
arguments of its step; none is `NONE`. -/
theorem stop_args {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {ar ar' : Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {step op imm args} {stp : opt_verify.seg.SymStep}
    {op0 : Std.U32} {imm0 : alloc.vec.Vec Std.U64} {xs : alloc.vec.Vec Std.U32}
    {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', .Barrier step op imm args, false)))
    (hstp : s.steps.val[cur.step.val]? = some stp) (hk : stp.kind = .Barrier op0 imm0 xs ro) :
    (op = op0 ∧ imm.val = imm0.val) ∧
      certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref xs) = ok (args, ar', st') ∧
      ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
  obtain ⟨stp', hidx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est, hk] at h
  dsimp only at h
  rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
  simp only [decide_eq_true_eq] at h
  split at h
  · -- `B_BIFCMP` is no `Barrier` event
    obtain ⟨⟨a, ar0, st0⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hb, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
    -- CMP-OPERANDS: both operands are terms
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    swap
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
    obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', _, false)) at h
    split at h
    · obtain ⟨carry, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨st2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨st3, -, h⟩ := (bind_eq_ok _ _ _).mp h
      (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
  obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
  rename_i hbf
  obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
  obtain ⟨_, himm, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [ControlFlow.cont.injEq, Prod.mk.injEq, certcheck_mach.Ev.Barrier.injEq] at e
  obtain ⟨rfl, rfl, -, ⟨-, rfl, rfl, rfl⟩, -⟩ := e
  have hbf' : b = false := by simpa using hbf
  subst hbf'
  refine ⟨⟨rfl, clone_u64_val himm⟩, hr, fun j hj => ?_⟩
  have e : ∀ v : alloc.vec.Vec Std.U32, (alloc.vec.Vec.deref v).val = v.val := fun v => by simp [alloc.vec.Vec.deref]
  have hn := anyNone_false hb j (by rw [e]; exact hj)
  simpa only [e] using hn

/-- **`words`**: the barrier's resolved argument nodes hold the words `argWord` that the producer's argument nodes
are written with at the machine. -/
theorem words_of (R : Reads) {Zn : BeamcProofs.CertCheck.Region.Zones} {ar ar' : Arena} {st st' : certcheck_mach.MState}
    {xs : Slice Std.U32} {args : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.resolve_all ar st xs = ok (args, ar', st'))
    (ne : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} (hc : Coh Zn R ar' st' E ρ φ) {argWord : Nat → BitVec 64}
    (wr : ∀ j (hj : j < xs.val.length),
      BeamcProofs.RouteB.Checker.MachStepEffect.Writes (wArena ar') E R xs.val[j] (argWord j)) :
    ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j := by
  obtain ⟨hl, hg⟩ := resolveAll_good R h
  intro j hj
  have hx : j < xs.val.length := hl ▸ hj
  rw [BeamcProofs.CertCheck.Rebuild.good_word (hg j hj hx (ne j hj)) (wr j hx).tree (wr j hx).not_flags hc]
  exact (wr j hx).eval hc.pv

/-! ## `words` at a direct builtin call -/

open BeamcProofs.CertCheck.AddSound (Grows grows_refl)
open BeamcProofs.CertCheck.LiveWalk (grows_trans ovf_of_grows)
open BeamcProofs.CertCheck.SegprodSound (WFC PinInv reg_writes)
open BeamcProofs.RouteB.Checker.MachStepEffect (Writes)

/-- **The argument nodes of `call_bif_direct`** are written with the words of the argument registers `2, 3, …`. -/
theorem bifArgs_writes {p : mach_verify.segprod.Prod} {s : Std.I64} {ar ar' : Arena} {args : List Std.U32}
    (h : BeamcProofs.RouteB.E2.BifArgs p s ar ar' args) {T : Arena} (wf : WFC T)
    (pre : ar'.nodes.val <+: T.nodes.val) (no : ar'.overflow = false) (sm : T.nodes.val.length ≤ 4294967295)
    {E : WEnv} {ρ : Nat → BitVec 64} {m : BeamcProofs.Sim.MState} (pv : PathVal (wArena T) E ρ)
    (pin : PinInv p E m s) : ∀ j (hj : j < args.length), ∃ ra, p.ri.args.val[2 + j]? = some ra ∧
      Writes (wArena T) E (Reads.ofState m) args[j] (m.regs ra.val) := by
  obtain ⟨arenas, -, -, hlast, step⟩ := h
  have tail : ∀ n, n ≤ args.length → ∀ a, arenas[args.length - n]? = some a → Grows a ar' := by
    intro n
    induction n with
    | zero =>
      intro _ a ha
      rw [Nat.sub_zero, hlast] at ha
      cases ha
      exact grows_refl _
    | succ n ih =>
      intro hn a ha
      obtain ⟨ra, a', b, -, ha', hb, hr⟩ := step (args.length - (n + 1)) (by omega)
      obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
      have e : args.length - (n + 1) + 1 = args.length - n := by omega
      rw [e] at hb
      exact grows_trans (reg_writes hr).1 (ih (by omega) b hb)
  intro j hj
  obtain ⟨ra, a, b, hra, -, hb, hr⟩ := step j hj
  have g : Grows b ar' := tail (args.length - (j + 1)) (by omega) b (by
    rw [show args.length - (args.length - (j + 1)) = j + 1 by omega]; exact hb)
  exact ⟨ra, hra, (reg_writes hr).2 T wf (g.1.trans pre) (ovf_of_grows g no) sm E ρ m pv pin⟩

/-- **`words` at `CallBifDirect`**: argument node `j` of the barrier holds the word of C argument `2 + j`, the
`argWord` of `BifReturn.bifDirect_back`. `hri`: the producer's argument registers are the machine's
(`CutArgLoc.reg_info_args`). -/
theorem bifDirect_words {arch : BeamcProofs.Sim.MachEv.Arch} {p : mach_verify.segprod.Prod} {s : Std.I64}
    {arP arP' : Arena} {xs : Slice Std.U32} (hb : BeamcProofs.RouteB.E2.BifArgs p s arP arP' xs.val)
    (hri : p.ri.args.val.map (fun x : Std.U8 => x.val) = arch.cArgs)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {ar ar' : Arena} {st st' : certcheck_mach.MState}
    {args : alloc.vec.Vec Std.U32} (h : certcheck_mach.resolve_all ar st xs = ok (args, ar', st'))
    (ne : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) (wf : WFC ar')
    (pre : arP'.nodes.val <+: ar'.nodes.val) (no : arP'.overflow = false)
    (sm : ar'.nodes.val.length ≤ 4294967295) {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    {m : BeamcProofs.Sim.MState} (hc : Coh Zn (Reads.ofState m) ar' st' E ρ φ) (pin : PinInv p E m s) :
    ∀ j (hj : j < args.val.length), ρ args.val[j].val = arch.arg m (2 + j) := by
  refine words_of (Reads.ofState m) h ne hc (argWord := fun j => arch.arg m (2 + j)) fun j hj => ?_
  obtain ⟨ra, hra, wr⟩ := bifArgs_writes hb wf pre no sm hc.pv pin j hj
  have hr : arch.cArgs[2 + j]? = some ra.val := by rw [← hri, List.getElem?_map, hra]; rfl
  have e : arch.arg m (2 + j) = m.regs ra.val := by unfold BeamcProofs.Sim.MachEv.Arch.arg; rw [hr]
  show Writes _ _ _ _ (arch.arg m (2 + j))
  rw [e]
  exact wr

/-! ## `words` at the packed resolver -/

open BeamcProofs.CertCheck.SegprodSound (xreg_words_writes)
open BeamcProofs.CertCheck.CutArgLoc (ctxOffXRegs)
open BeamcProofs.Sim.MachEv (Abi xWord xWord_lt ctxWord)

/-- **`words` at the packed resolver** (tail or not): argument node `j` of the barrier holds x register `j`, the
`argWord` of `BifReturn.resolve_back`. `xr` / `off`: the ABI has the 16 context x registers at the compiled offsets
(`CutArgLoc.ctxOffXRegs`, both by `rfl` at `abiReal`). -/
theorem resolver_words {World : Type} {mabi : Abi} {s : BeamcProofs.Sim.MachEv.State World} (xr : 16 ≤ mabi.xRegs)
    (off : ∀ i < 16, mabi.ctxOff (.xReg i) = ctxOffXRegs + 8 * i) {arP arP' : Arena} {n : Std.U32}
    {xs : alloc.vec.Vec Std.U32} (hx : mach_verify.segprod.xreg_words arP n = ok (.Ok xs, arP'))
    {Zn : BeamcProofs.CertCheck.Region.Zones} {ar ar' : Arena} {st st' : certcheck_mach.MState}
    {args : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref xs) = ok (args, ar', st'))
    (ne : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) (wf : WFC ar')
    (pre : arP'.nodes.val <+: ar'.nodes.val) (no : arP'.overflow = false)
    (sm : ar'.nodes.val.length ≤ 4294967295) {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : Coh Zn (Reads.ofState s.m) ar' st' E ρ φ) (hctx : E.ctx = s.proc.ctxAddr) :
    ∀ j (hj : j < args.val.length), ρ args.val[j].val = xWord mabi s j := by
  obtain ⟨hlen, hn, wr⟩ := xreg_words_writes hx
  refine words_of (Reads.ofState s.m) h ne hc (argWord := fun j => xWord mabi s j) fun j hj => ?_
  have hj' : j < xs.val.length := by simpa [alloc.vec.Vec.deref] using hj
  have j16 : j < 16 := by omega
  have w := wr E ρ ar' ⟨wf, sm, hc.pv⟩ pre no s.m j hj'
  have e : xWord mabi s j = s.m.mem.readSized (E.ctx + BitVec.ofNat 64 (ctxOffXRegs + 8 * j)) 8 := by
    rw [xWord_lt (Nat.lt_of_lt_of_le j16 xr), hctx, ← off j j16]
    rfl
  show Writes _ _ _ _ (xWord mabi s j)
  rw [e]
  simpa [alloc.vec.Vec.deref] using w

end BeamcProofs.CertCheck.SameArgs

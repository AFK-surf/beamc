import BeamcProofs.RouteB.Checker.WexpandRows

/-!
# `FRESH-EFFECT`: the `Fresh` row of `wexpand` (V2)

`WexpandSideAt`'s `RowSem IsFresh` (`WexpandRows.lean`) asks: a `Fresh k` node, which `row` keeps as
its own word, has a word that represents its value-layer meaning. The word is `E.fresh k`
(`PathVal.fresh`); the meaning is `V.fresh k` (`denote` of `absArena`'s `.fresh k`). So the row is
exactly the **effect correspondence** `FreshEffect T E V`: for every `Fresh` key of the arena that
the value layer gives a meaning, the environment's word for that key represents it.

Quantified over every `T` / `E` / `V`, as `WexpandSide` was, it is false: `V` is one global source
denotation (P1 12-15 13:15) and nothing ties an arbitrary `E.fresh` to it. It is a fact of a run:
`rowSem_fresh_of` reduces the row to it for one run's `T` / `E` / `V`.

**Where the run's `Fresh` keys come from.** In the cut route's arena every `Fresh` node is made by
the target walk (`certcheck_mach`): a clobber (`Write.val == NONE`), a `reg_get` of an unknown
register, a collection's rebuild, the flags / compare operands, and an **unpaired** barrier result
(`tgt_event`'s `Ev::Barrier`: `ar.fresh()` when `bar_res` has no entry for the step). Source values,
paired barrier results included, enter as `Val u` (`pair_results`, #1616), whose meaning is
`V.val u`, never `V.fresh`. The source `Fresh` effect outputs (`opt_verify::sim`'s `Role::G`) belong
to the SSA → SSA checker, not to this arena. So the global value layer `V` (the source denotation,
P1) needs no `Fresh` meanings: **`SrcFreshNone`** (`V.fresh = fun _ => none`, for every key, since
the target's keys are counters a numeric source key could equal), a named premise under P1's global
`V` / EVENT-STEP row (lead 12-19 17:19), met by P1 defining the cut route's `V` with `fresh`'s
default. With it `FreshEffect` holds
vacuously (`freshEffect_of_srcFreshNone`), whatever words `E.fresh` gives the target's keys
(`Extend.Ex`'s `fv`: the register word, the call's returned word). BAR-RES-REPR (LV, #1986) carries
the paired results through their `Val` nodes, so no `Fresh` key needs it.
-/

namespace BeamcProofs.RouteB.Cut.Wexpand

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)

/-- **`FRESH-EFFECT`** (one run's arena `T`, environment `E`, value layer `V`): every `Fresh k` of
`T` that `V` gives a meaning `v` has, in `E`, a word that represents `v` in its lane. -/
def FreshEffect (T : Arena) (E : WEnv) (V : BeamcProofs.SsaSym.Env) : Prop :=
  ∀ (i : Nat) (k : U32) (v : BeamcProofs.Spec.FullVal), T.nodes.val[i]? = some (.Fresh k) →
    V.fresh k.val = some v →
    ∀ w, E.fresh k.val = some w → LaneRepr E.view (BeamcProofs.SsaSym.valLane v) w v

/-- **The `Fresh` row from the effect correspondence.** -/
theorem rowSem_fresh_of {T : Arena} {E : WEnv} {V : BeamcProofs.SsaSym.Env} {ρ : Nat → BitVec 64}
    (hp : PathVal (wArena T) E ρ) (h : FreshEffect T E V) {lits : certcheck_word.Lits} {alive : Slice U32} {epoch : U32} :
    @RowSem T E V ρ L lits alive epoch IsFresh := by
  intro ar memo top r ar' n hn hP hrow hr _ _
  cases n <;> simp only [IsFresh] at hP
  rename_i k
  unfold certcheck_word.row at hrow
  obtain ⟨n1, hn1, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
  have hn' := BeamcProofs.CertCheck.ArenaOk.get_ok hn1
  rw [hn] at hn'
  cases hn'
  dsimp only at hrow
  obtain ⟨i, hi, hrow⟩ := (bind_eq_ok _ _ _).mp hrow
  ok_inj hrow; obtain ⟨rfl, rfl⟩ := hrow
  rcases alive_leaf_cases hi with e | e
  swap
  · exact absurd e hr
  subst i
  intro hg _ v hv
  have hT : T.nodes.val[top.val]? = some (.Fresh k) := prefix_get hg.1 hn
  have hw : (wArena T)[top.val]? = some (.Fresh k) := by rw [wArena_get, hT]; rfl
  have hd : V.fresh k.val = some v := by
    simpa [BeamcProofs.SsaSym.denote, BeamcProofs.SsaSym.Ext.absArena, hT,
      BeamcProofs.SsaSym.Ext.absNode] using hv
  exact h _ _ _ hT hd _ (hp.fresh _ _ hw)

/-- **`SrcFreshNone`** (named premise, P1's global `V` / EVENT-STEP row): the cut route's value layer
has no `Fresh` meanings at all, `V.fresh = fun _ => none` (`SsaSym.Env.fresh`'s default). Stated for
every key, not only the arena's: the target's `Fresh` keys are `ar.fresh()` counters, and a `V` that
gave meanings to some numeric keys (the SSA → SSA checker's `Role::G` outputs) could collide with them
(reviewer B P2 on #1997). The cut route needs none: its source values, paired barrier results
included, are `Val u` (meaning `V.val u`), and the result of a tail BIF, a `Fresh` node, is known by its pinned
word instead (`CutInv.SrcLeft`, `LeftWord`). -/
def SrcFreshNone (V : BeamcProofs.SsaSym.Env) : Prop :=
  ∀ n, V.fresh n = none

/-- **`FRESH-EFFECT` on a run of the cut route**: vacuous under `SrcFreshNone`. -/
theorem freshEffect_of_srcFreshNone {T : Arena} {E : WEnv} {V : BeamcProofs.SsaSym.Env}
    (h : SrcFreshNone V) : FreshEffect T E V := by
  intro i k v _ hv
  rw [h k.val] at hv
  cases hv

/-- **`WexpandSideAt`'s `Fresh` row on a run of the cut route.** -/
theorem rowSem_fresh_of_run {T : Arena} {E : WEnv} {V : BeamcProofs.SsaSym.Env}
    {ρ : Nat → BitVec 64} {L : Nat → Prop} (hp : PathVal (wArena T) E ρ) (h : SrcFreshNone V)
    {lits : certcheck_word.Lits} {alive : Slice U32} {epoch : U32} : @RowSem T E V ρ L lits alive epoch IsFresh :=
  rowSem_fresh_of hp (freshEffect_of_srcFreshNone h)

/-- **A run's `WexpandSideAt` from its other three side facts**: on the cut route
the `Fresh` row is `rowSem_fresh_of_run`; `SideOf.wexpandSideAt_of` supplies LITC, LOAD and NOOVF. -/
theorem wexpandSideAt_of_run {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {E : WEnv} {ρ : Nat → BitVec 64} {T : Arena} {lits : certcheck_word.Lits} {alive : Slice U32} {ep : U32}
    (hp : PathVal (wArena T) E ρ) (h : SrcFreshNone V)
    (litc : @RowSem T E V ρ E.live lits alive ep IsLitC) (load : @RowSem T E V ρ E.live lits alive ep IsLoadOp)
    (novf : @NoOvfSem T E ρ lits) : WexpandSideAt f V E ρ T lits alive ep :=
  ⟨litc, rowSem_fresh_of_run hp h, load, novf⟩

end BeamcProofs.RouteB.Cut.Wexpand

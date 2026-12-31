import BeamcProofs.SsaSym.DenoteW
import BeamcProofs.SsaSym.Extracted
import BeamcProofs.CertCheck.ArenaOk
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.RouteB.Checker.MachInv
import BeamcProofs.CertCheck.Live

/-! # Rule 9: word rules (`word_rule`) are sound (B3, CUT-SWITCH; signature P1 12-14 19:05)

`certcheck_mach.path_check.word_rule … rule cond holds lit pol ep … = ok (true, …)` accepts a src
decision `cond` (an `Op` or `Fails` value node) as having truth value `holds`, from the target
literal `lit` (a `SetCC` node with polarity `pol`), the path premises `pre` and the operand words
`wexpand` builds from the epoch's path literals (`lits_at ps ep`). `RuleSound r` is what that acceptance gives:
when the literal and the premises are true on the run, the src condition has the value `holds`.

The chain of each rule: the operand words represent the operand values (`wexpand`, `WexpandSound`
below) ⇒ the word fact the literal states (`lit_says_true`) ⇒ the value fact (`ValSem`, the value
layer's `denote` / `denoteFails` on `absArena`). Words are read through one coherent valuation ρ
per path (`MachInv.PathVal` over `MachInv.wArena`, P1 12-14 20:49): the checker compares node ids,
and `Arena::add` cancels `x - x`, which a relational denotation would not justify.

Premises beyond P1's 19:05 signature (P1 12-14 19:00 / 19:37 rulings): `ValSem` (the value layer
gives `WEnv.valNode`'s meaning; the arena is typed, `TypedOps`, so an operand the `!holds` rules read
as a small has a term value), `LitsTrue … now` for `lits_at ps ep = ok now` (`wexpand` reads the path literals), and
`ar'.overflow = false` (an overflowed arena returns node `0` from `intern`, so an index compare
means nothing; the checker rejects an overflowed arena).

Status (Draft): the vocabulary, `RuleSound`, the dispatch `word_rule_sound_of` (every code; codes
`word_rule` does not handle are vacuous), the literal lemma `lit_says_true`, and `W_I64_CMP`.
`WexpandSoundThm` / `WexpandFrameThm` state `wexpand`'s soundness and frame. `WexpandRows` proves
`WexpandFrameThm` outright and `WexpandSoundThm Wexpand.WexpandSideAt` (`Wexpand.wexpandSoundThm`;
liveness is `LiveVals`, from `vlkLive`, not the false `AddLive`). Every premise is per run:
`RuleSound Side` takes the run's `ArenaWF` (which gives the arena size bound) and the run's side facts
`Side` for `lits_at ps ep` and `pre` (instantiated by `WexpandSideAt`: the `LitC` / `Fresh` / load rows, the
`no_ovf` flag literal); `WordRules` proves `W_UNBOX`, `W_I64_ARITH` and `W_TERM_ORDER` on top. `WexpandSound` asks `ar1.overflow = false` of
the run it reads (a prefix alone does not carry overflow). Liveness (P1 12-15 01:30, V2's
`WEnv.live`): `PathVal.value` speaks only about live value nodes, so `RuleSound` takes the literal
subgraphs it reads as live (`LiveSub … lit`, `LitsLive … pre`, `LitsLive … now`; V2 supplies it
with `walk_coh`'s `LitsTrue`), and `WexpandSound` the word subgraph of the run's result.

Named obligation of `RuleSound`'s caller: `(E.valNode cond).isSome` (the src condition was evaluated
on the run). `ValSem.sem` reads `valNode` one way only (defined ⇒ the value layer's meaning), so the
src walk (rule 8, where it shows the decision row ran) or V2's `WEnv` instantiation supplies it.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Cut.Word

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)

/-! ## Vocabulary -/

theorem wArena_get (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (i : Nat) :
    (wArena ar)[i]? = (ar.nodes.val[i]?).map ofExtractedLeaf := by
  simp [wArena]

/-- A target literal `(l, pol)` is true on the run: its word is `boolWord pol`. -/
def LitTrue (ρ : Nat → BitVec 64) (l : Nat) (pol : Bool) : Prop :=
  ρ l = boolWord pol

/-- Every literal of `pre` is true. -/
def LitsTrue (ρ : Nat → BitVec 64) (pre : certcheck_word.Lits) : Prop :=
  ∀ p ∈ pre.v.val, LitTrue ρ p.1.val p.2

/-- The source condition `cond` has the value `holds` (lane `.Bool`). -/
def CondIs (E : WEnv) (cond : Nat) (holds : Bool) : Prop :=
  E.valNode cond = some (.Bool, .bool holds)

/-- `W_LIT_SAME`'s code (U1: the condition is the target literal itself). `word_rule` tests it
before any other rule. -/
theorem W_LIT_SAME_eq : certcheck_word.W_LIT_SAME = 29#u16 := by
  unfold certcheck_word.W_LIT_SAME; rfl

/-- A dummy raw-word entry installed by `ExcVn.excVn` on an unvalued result of a branch-only
`MapGetElements` miss (either a `.Val u` with `V.val u.val = none`, or a `.Fresh k` with `V.fresh k.val = none`):
it lets `PathVal.value` hold for an arbitrary garbage word without claiming a `denote` equality. -/
def DeadRaw (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (V : BeamcProofs.SsaSym.Env) (i : Nat)
    (t : BeamcCore.Opt.ssa.ValType) (v : BeamcProofs.Spec.FullVal) : Prop :=
  t = .I64 ∧ (∃ w, v = .i64 w) ∧
    ((∃ u, ar.nodes.val[i]? = some (.Val u) ∧ V.val u.val = none) ∨
      ∃ k, ar.nodes.val[i]? = some (.Fresh k) ∧ V.fresh k.val = none)

/-- The value-layer meaning of `WEnv.valNode` (P1 12-14 19:00 / 19:37): a value node's `valNode` is
what the value layer (`denote` / `denoteFails` on `absArena`, environment `V`) gives it, in the lane
of its shape (`valLane`); the arena is typed (`TypedOps`, P2's operand lanes per code) and the value
layer respects the static lanes (`denoteTyped`, from P2's `denoteTyped_of_envTyped` under `EnvTyped`). V2 discharges `sem` where it instantiates `WEnv`; P2
discharges `typed` and `denoteTyped` with rule 8 (`instr_sym` builds every `Op` / `Fails` node of a
validated function). -/
structure ValSem (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env)
    (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (E : WEnv) : Prop where
  sem : ∀ i t v, E.valNode i = some (t, v) → t = BeamcProofs.SsaSym.valLane v ∧
    ((∃ o a b, ar.nodes.val[i]? = some (.Fails o a b)) →
      ∃ b, v = .bool b ∧ BeamcProofs.SsaSym.denoteFails (BeamcProofs.SsaSym.Ext.absArena ar) V i = some b) ∧
    ((¬ ∃ o a b, ar.nodes.val[i]? = some (.Fails o a b)) →
      BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena ar) V i = some v ∨ DeadRaw ar V i t v)
  typed : BeamcProofs.SsaSym.TypedOps f (BeamcProofs.SsaSym.Ext.absArena ar)
  denoteTyped : ∀ i t v, BeamcProofs.SsaSym.laneOf f (BeamcProofs.SsaSym.Ext.absArena ar) i = some t →
    BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena ar) V i = some v → BeamcProofs.SsaSym.valLane v = t

/-- **`LiveSub E T r`** (P1 12-15 01:30): every value node in the word subgraph of `r`
(`Live.Reaches`, through machine children; it stops at value nodes) is live, so `PathVal.value`
speaks about it. -/
def LiveSub (E : WEnv) (T : BeamcCore.Opt.ssa_sym.sym.Arena) (r : Std.U32) : Prop :=
  ∀ z, BeamcProofs.CertCheck.Live.Reaches (wArena T) r.val z →
    ((wArena T)[z]?.any BeamcProofs.SsaSym.W.isValueNode) = true → E.live z

/-- `c` is a value operand of the value node `x` (an operand of `Op` / `Fails`): the edges of
`push_value_operands`, which `value_leaves_kept` walks. -/
def VKid (T : BeamcCore.Opt.ssa_sym.sym.Arena) (x c : Nat) : Prop :=
  ∃ o a b, (T.nodes.val[x]? = some (.Op o a b) ∨ T.nodes.val[x]? = some (.Fails o a b)) ∧
    (c = a.val ∨ c = b.val)

/-- Every `Val` leaf reachable from `x` through value operands satisfies `L`. -/
def LiveBy (L : Nat → Prop) (T : BeamcCore.Opt.ssa_sym.sym.Arena) (x : Std.U32) : Prop :=
  ∀ z, Relation.ReflTransGen (VKid T) x.val z → ∀ k, T.nodes.val[z]? = some (.Val k) → L z

theorem LiveBy.op2 {L : Nat → Prop} {T : BeamcCore.Opt.ssa_sym.sym.Arena} {x a b : Std.U32}
    {o : Std.U16} (h : LiveBy L T x) (hx : T.nodes.val[x.val]? = some (.Op o a b)) :
    LiveBy L T a ∧ LiveBy L T b :=
  ⟨fun z hz k hk => h z (.head ⟨o, a, b, .inl hx, .inl rfl⟩ hz) k hk,
   fun z hz k hk => h z (.head ⟨o, a, b, .inl hx, .inr rfl⟩ hz) k hk⟩

/-- **The value leaves of `x` are live** (P1 12-15 04:27, replaces the false `AddLive`): every
`Val` leaf reachable from `x` through value operands is live. `wexpand`'s soundness takes it for
the expanded node, so word-level cancellation in `Arena::add` (`x - x` is `Imm 0`) does not matter;
a rule obtains it from its literals' `LiveSub` and `value_leaves_kept` (`VlkLive`). -/
def LiveVals (E : WEnv) (T : BeamcCore.Opt.ssa_sym.sym.Arena) (x : Std.U32) : Prop :=
  ∀ z, Relation.ReflTransGen (VKid T) x.val z → ∀ k, T.nodes.val[z]? = some (.Val k) → E.live z

theorem LiveVals.op2 {E : WEnv} {T : BeamcCore.Opt.ssa_sym.sym.Arena} {x a b : Std.U32}
    {o : Std.U16} (h : LiveVals E T x) (hx : T.nodes.val[x.val]? = some (.Op o a b)) :
    LiveVals E T a ∧ LiveVals E T b :=
  ⟨fun z hz k hk => h z (.head ⟨o, a, b, .inl hx, .inl rfl⟩ hz) k hk,
   fun z hz k hk => h z (.head ⟨o, a, b, .inl hx, .inr rfl⟩ hz) k hk⟩

/-- The arena's value operands are earlier nodes (`absArena` is `WF`, rule 8's invariant:
`instr_sym` interns operands first) and the arena names no node `NONE`. A run invariant (`Ok`). -/
def ArenaWF (T : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  BeamcProofs.SsaSym.Arena.WF (BeamcProofs.SsaSym.Ext.absArena T) ∧
    T.nodes.val.length ≤ 4294967295

/-- **`value_leaves_kept`'s liveness** (P1 12-15 04:27; proved as `vlkLive` in `VlkLive.lean`, on the
extracted `certcheck_word.value_leaves_kept`): an accepted check of the operands `a` / `b` of a
value node `x` of `ar2` passes the operand words' `LiveSub` (in an `ArenaWF` extension `T`) to the
value operands' `LiveVals`. -/
def VlkLive : Prop :=
  ∀ (E : WEnv) (T ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (a b wa wb : Std.U32) (x : Nat),
    certcheck_word.value_leaves_kept ar2 a b wa wb = ok true →
    ar2.nodes.val <+: T.nodes.val → ArenaWF T → VKid ar2 x a.val → VKid ar2 x b.val →
    LiveSub E T wa → (wb ≠ ssa_sym.sym.NONE → LiveSub E T wb) → LiveVals E T a ∧ LiveVals E T b

/-- The operands of an `Op` node of a prefix are its value operands in `ar2`. -/
theorem vkid_op {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {c : Std.U32} {o : Std.U16} {a b : Std.U32}
    (h : ar.nodes.val[c.val]? = some (.Op o a b)) (pre : ar.nodes.val <+: ar2.nodes.val) :
    VKid ar2 c.val a.val ∧ VKid ar2 c.val b.val := by
  have h2 : ar2.nodes.val[c.val]? = some (.Op o a b) :=
    BeamcProofs.CertCheck.AddSound.prefix_getElem? pre h
  exact ⟨⟨o, a, b, .inl h2, .inl rfl⟩, ⟨o, a, b, .inl h2, .inr rfl⟩⟩

/-- The operands of a `Fails` node of a prefix are its value operands in `ar2`. -/
theorem vkid_fails {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {c : Std.U32} {o : Std.U16} {a b : Std.U32}
    (h : ar.nodes.val[c.val]? = some (.Fails o a b)) (pre : ar.nodes.val <+: ar2.nodes.val) :
    VKid ar2 c.val a.val ∧ VKid ar2 c.val b.val := by
  have h2 : ar2.nodes.val[c.val]? = some (.Fails o a b) :=
    BeamcProofs.CertCheck.AddSound.prefix_getElem? pre h
  exact ⟨⟨o, a, b, .inr h2, .inl rfl⟩, ⟨o, a, b, .inr h2, .inr rfl⟩⟩

/-- The literals a rule reads have live subgraphs (P1 12-15 01:30; V2 supplies it with
`walk_coh`'s `LitsTrue`). -/
def LitsLive (E : WEnv) (T : BeamcCore.Opt.ssa_sym.sym.Arena) (lits : certcheck_word.Lits) : Prop :=
  ∀ p ∈ lits.v.val, LiveSub E T p.1

/-- A machine child of a non-value node inherits `LiveSub`. -/
theorem LiveSub.kid {E : WEnv} {T : BeamcCore.Opt.ssa_sym.sym.Arena} {r c : Std.U32}
    (h : LiveSub E T r) {w : BeamcProofs.SsaSym.W.WNode} (hw : (wArena T)[r.val]? = some w)
    (hv : BeamcProofs.SsaSym.W.isValueNode w = false)
    (hc : c ∈ BeamcProofs.CertCheck.EvalStable.kidsW w) : LiveSub E T c :=
  fun z hz hzv => h z (Relation.ReflTransGen.head ⟨w, hw, hv, c, hc, rfl⟩ hz) hzv

/-- A leaf that is not a value node has a vacuous `LiveSub`. -/
theorem LiveSub.leaf {E : WEnv} {T : BeamcCore.Opt.ssa_sym.sym.Arena} {x : Std.U32}
    {w : BeamcProofs.SsaSym.W.WNode} (hw : (wArena T)[x.val]? = some w)
    (hk : BeamcProofs.CertCheck.EvalStable.kidsW w = [])
    (hv : BeamcProofs.SsaSym.W.isValueNode w = false) : LiveSub E T x := by
  intro z hz hzv
  rcases Relation.ReflTransGen.cases_head hz with e | ⟨c, ⟨w', hw', -, k, hk', -⟩, -⟩
  · subst e; rw [hw] at hzv; simp [hv] at hzv
  · rw [hw] at hw'; cases hw'; rw [hk] at hk'; cases hk'

/-- The per-run side facts a word rule's `wexpand` calls rest on, for the run's arena `T`, literals
`lits` and epoch `ep` (instantiated by `Wexpand.WexpandSideAt`, `WexpandRows.lean`). A parameter
here because their definitions live downstream of this file. -/
abbrev SideT : Type :=
  BeamcCore.Opt.ssa.SsaFunction → BeamcProofs.SsaSym.Env → WEnv → (Nat → BitVec 64) →
    BeamcCore.Opt.ssa_sym.sym.Arena → certcheck_word.Lits → Slice Std.U32 → Std.U32 → Prop

/-- **What `word_rule … r … = true` gives** (one rule code, all inputs, under the run's side facts
`Side`). -/
def RuleSound (Side : SideT) (r : Std.U16) : Prop :=
  ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : certcheck_mach.path_check.P)
    (pre : certcheck_word.Lits) (cond lit : Std.U32) (holds pol : Bool) (ep : Std.U32)
    (work : Std.U64) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena) (work' : Std.U64)
    (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env) (E : WEnv)
    (ρ : Nat → BitVec 64),
    certcheck_mach.path_check.word_rule ar ps pre r cond holds lit pol ep work
      = ok (true, ar', work') →
    ar'.overflow = false →
    PathVal (wArena ar') E ρ →
    E.epoch = ep.val →
    ValSem f V ar' E →
    LitsTrue ρ pre →
    (∀ now, certcheck_mach.path_check.lits_at ps ep = ok now → LitsTrue ρ now) →
    LitTrue ρ lit.val pol →
    (E.valNode cond.val).isSome →
    LiveSub E ar' lit → LitsLive E ar' pre →
    (∀ now, certcheck_mach.path_check.lits_at ps ep = ok now → LitsLive E ar' now) →
    ArenaWF ar' →
    (∀ alv, certcheck_mach.path_check.alive_at ps ep = ok alv →
      ∀ now, certcheck_mach.path_check.lits_at ps ep = ok now →
      Side f V E ρ ar' now (alloc.vec.Vec.deref alv) ep) →
    (∀ alv, certcheck_mach.path_check.alive_at ps ep = ok alv →
      Side f V E ρ ar' pre (alloc.vec.Vec.deref alv) ep) →
    CondIs E cond.val holds

/-- What `wexpand`'s soundness states for one run of it: the word of the node it returns represents
the value the expanded node denotes. -/
def WexpandSound (V : BeamcProofs.SsaSym.Env) (E : WEnv) (ρ : Nat → BitVec 64)
    (ar' : BeamcCore.Opt.ssa_sym.sym.Arena) (lits : certcheck_word.Lits) (alive : Slice Std.U32)
    (ep : Std.U32) : Prop :=
  ∀ (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (n : Std.U32) (work : Std.U64) (wn : Std.U32)
    (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena) (work1 : Std.U64),
    certcheck_word.wexpand ar0 lits alive n ep work = ok (wn, ar1, work1) →
    wn ≠ ssa_sym.sym.NONE →
    ar1.nodes.val <+: ar'.nodes.val → ar1.overflow = false → LiveVals E ar' n →
    ∀ v, BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena ar') V n.val = some v →
      LaneRepr E.view (BeamcProofs.SsaSym.valLane v) (ρ wn.val) v

/-- The statement of `wexpand`'s soundness for one run: under the run's `ArenaWF` and side facts
`Side` (`Wexpand.WexpandSideAt`; the load rows' memory agreement is in its `RowSem IsLoadOp`).
Proved: `Wexpand.wexpandSoundThm`. -/
def WexpandSoundThm (Side : SideT) : Prop :=
  ∀ (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env) (E : WEnv)
    (ρ : Nat → BitVec 64) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena)
    (lits : certcheck_word.Lits) (alive : Slice Std.U32) (ep : Std.U32),
    ar'.overflow = false → PathVal (wArena ar') E ρ → E.epoch = ep.val → ValSem f V ar' E →
    LitsTrue ρ lits → ArenaWF ar' → Side f V E ρ ar' lits alive ep →
      WexpandSound V E ρ ar' lits alive ep


/-! ## Facts the rules share -/

theorem boolWord_inj {r s : Bool} (h : boolWord r = boolWord s) : r = s := by
  cases r <;> cases s <;> simp_all [boolWord]

theorem prefix_get {α} {l l' : List α} (p : l <+: l') {i : Nat} {x : α} (h : l[i]? = some x) :
    l'[i]? = some x := by
  obtain ⟨t, rfl⟩ := p
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

/-- The compare conditions `negate` pairs are defined on every pair of words. -/
theorem cmpCond_total {k : Nat} (hk : k ≤ 11) {cond : beamc_core.mach.Cond}
    (hc : condOfCode k = some cond) (a b : BitVec 64) : ∃ r, cmpCond cond a b = some r := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first
    | omega
    | (simp only [condOfCode, Option.some.injEq] at hc; subst hc; exact ⟨_, rfl⟩)

/-! ### `negate` -/

/-- The negated-condition pairs of `negate` (cond codes). -/
def negPairs : List (Nat × Nat) :=
  [(0, 1), (1, 0), (2, 5), (5, 2), (3, 4), (4, 3), (6, 9), (9, 6), (7, 8), (8, 7), (10, 11), (11, 10)]

theorem arr_index_mem {α} {n : Std.Usize} {v : Std.Array α n} {i : Std.Usize} {x : α}
    (h : Std.Array.index_usize v i = ok x) : x ∈ v.val := by
  unfold Std.Array.index_usize at h
  split at h
  · simp at h
  · rename_i y hy
    ok_inj h; subst h
    rw [Std.Array.getElem?_Usize_eq] at hy
    exact List.mem_of_getElem? hy

theorem cond_code_val (c : beamc_core.mach.Cond) {k : Std.U8} (h : ssa_sym.sym.cond_code c = ok k) :
    k.val = match c with
      | .Eq => 0 | .Ne => 1 | .Lt => 2 | .Le => 3 | .Gt => 4 | .Ge => 5 | .Ult => 6 | .Ule => 7
      | .Ugt => 8 | .Uge => 9 | .Ovf => 10 | .NoOvf => 11 | .MulOvf => 12 | .Unord => 13
      | .Ord => 14 := by
  cases c <;> (simp only [ssa_sym.sym.cond_code] at h; ok_inj h; subst h; rfl)

/-- `negate c` is `255` or the code of the negated condition. -/
theorem negate_spec {c nc : Std.U8} (h : certcheck_mach.path_check.negate c = ok nc) :
    nc = 255#u8 ∨ (c.val, nc.val) ∈ negPairs := by
  unfold certcheck_mach.path_check.negate certcheck_mach.path_check.negate_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Std.U8 × Std.Usize) => x.1 = 255#u8 ∨ (c.val, x.1.val) ∈ negPairs)
    (fun r => r = 255#u8 ∨ (c.val, r.val) ∈ negPairs) ?_ ?_ _ _ (.inl rfl) h
  · rintro ⟨out, i⟩ x' inv step
    unfold certcheck_mach.path_check.negate_loop.body at step
    peel_bind step
    split at step
    · peel_bind step as ⟨c1, c2⟩ with hp
      have hm := arr_index_mem hp
      peel_bind step as i2 with hi2
      peel_bind step as out1 with ho
      peel_bind step
      ok_inj step; subst step
      have key : ∀ k1 k2 : Std.U8, ssa_sym.sym.cond_code c1 = ok k1 → ssa_sym.sym.cond_code c2 = ok k2 →
          (k1.val, k2.val) ∈ negPairs ∧ (k2.val, k1.val) ∈ negPairs := by
        intro k1 k2 h1 h2
        have e1 := cond_code_val _ h1
        have e2 := cond_code_val _ h2
        simp [Std.Array.make] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only at e1 e2 <;> rw [e1, e2] <;> decide
      split at ho
      · rename_i he
        obtain ⟨k2, hk2⟩ : ∃ k2, ssa_sym.sym.cond_code c2 = ok k2 := ⟨out1, ho⟩
        right
        have := (key i2 out1 hi2 ho).1
        rw [he] at this; exact this
      · peel_bind ho as i3 with hi3
        split at ho
        · rename_i he
          right
          have := (key out1 i3 ho hi3).2
          rw [he] at this; exact this
        · ok_inj ho; subst ho; exact inv
    · simp at step
  · rintro ⟨out, i⟩ y inv step
    unfold certcheck_mach.path_check.negate_loop.body at step
    peel_bind step
    split at step
    · peel_bind step; peel_bind step; peel_bind step; peel_bind step; simp at step
    · ok_inj step; subst step; exact inv

/-- A negated pair of codes means the negated compare. -/
theorem negPairs_sem {c nc : Nat} (hp : (c, nc) ∈ negPairs) {cond cond' : beamc_core.mach.Cond}
    (hc : condOfCode c = some cond) (hc' : condOfCode nc = some cond') (a b : BitVec 64) :
    cmpCond cond' a b = (cmpCond cond a b).map (!·) := by
  simp only [negPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  (simp only [condOfCode, Option.some.injEq] at hc hc'; subst hc hc'
   simp only [cmpCond, Option.map_some, BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule]
   (try congr 1)
   (try simp)
   (try omega))

/-! ### `lit_says` -/

/-- `lit_says` keeps `overflow` set. -/
theorem lit_says_sticky {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {lit : Std.U32} {pol : Bool}
    {c : Std.U8} {a b : Std.U32} {holds r : Bool}
    (h : certcheck_mach.path_check.lit_says ar lit pol c a b holds = ok (r, ar1))
    (ho : ar.overflow = true) : ar1.overflow = true := by
  unfold certcheck_mach.path_check.lit_says at h
  -- a `NONE` operand: refused, the arena unchanged (`2f09121e`)
  split at h
  · ok_inj h; obtain ⟨-, rfl⟩ := h; exact ho
  split at h
  · ok_inj h; obtain ⟨-, rfl⟩ := h; exact ho
  peel_bind h as ⟨x, arx⟩ with hx
  peel_bind h as nc with hnc
  have ox := (BeamcProofs.CertCheck.ArenaOk.intern_ok hx).2.2 ho
  have tail : ∀ y ary, ssa_sym.sym.Arena.intern arx (.SetCC nc a b) = ok (y, ary) →
      ary.overflow = true :=
    fun y ary hy => (BeamcProofs.CertCheck.ArenaOk.intern_ok hy).2.2 ox
  split at h
  · split at h
    · ok_inj h; obtain ⟨-, rfl⟩ := h; exact ox
    · split at h
      · peel_bind h as ⟨y, ary⟩ with hy
        change (ite _ _ _) = _ at h
        split at h <;> (ok_inj h; obtain ⟨-, rfl⟩ := h; exact tail _ _ hy)
      · ok_inj h; obtain ⟨-, rfl⟩ := h; exact ox
  · split at h
    · peel_bind h as ⟨y, ary⟩ with hy
      change (ite _ _ _) = _ at h
      split at h <;> (ok_inj h; obtain ⟨-, rfl⟩ := h; exact tail _ _ hy)
    · ok_inj h; obtain ⟨-, rfl⟩ := h; exact ox

/-- What an accepted `lit_says` leaves in the arena: the literal is the `SetCC` of `a`, `b` under
`c` with polarity `holds`, or under the negation of `c` with the other polarity. -/
theorem lit_says_spec {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {lit : Std.U32} {pol : Bool}
    {c : Std.U8} {a b : Std.U32} {holds : Bool}
    (h : certcheck_mach.path_check.lit_says ar lit pol c a b holds = ok (true, ar1))
    (hov : ar1.overflow = false) :
    ar.nodes.val <+: ar1.nodes.val ∧ ∃ c' : Std.U8,
      ar1.nodes.val[lit.val]? = some (.SetCC c' a b) ∧
      ((c' = c ∧ pol = holds) ∨ ((c.val, c'.val) ∈ negPairs ∧ pol ≠ holds)) := by
  unfold certcheck_mach.path_check.lit_says at h
  -- a `NONE` operand: refused (`2f09121e`), so not this accepted call
  split at h
  · simp at h
  split at h
  · simp at h
  peel_bind h as ⟨x, arx⟩ with hx
  peel_bind h as nc with hnc
  obtain ⟨px, gx, ox⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hx
  have neg := negate_spec hnc
  -- the second intern, when there is one
  have second : ∀ y ary, ssa_sym.sym.Arena.intern arx (.SetCC nc a b) = ok (y, ary) →
      ary.overflow = false → nc ≠ 255#u8 → lit = y → pol ≠ holds →
      ar.nodes.val <+: ary.nodes.val ∧ ∃ c' : Std.U8,
        ary.nodes.val[lit.val]? = some (.SetCC c' a b) ∧
        ((c' = c ∧ pol = holds) ∨ ((c.val, c'.val) ∈ negPairs ∧ pol ≠ holds)) := by
    intro y ary hy hov' hne hly hpol
    obtain ⟨py, gy, _⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hy
    refine ⟨px.trans py, nc, ?_, .inr ⟨neg.resolve_left hne, hpol⟩⟩
    rw [hly]; rcases gy with g | g
    · rw [hov'] at g; cases g
    · exact g
  split at h
  · rename_i hlx
    split at h
    · rename_i hph
      ok_inj h; obtain ⟨-, rfl⟩ := h
      refine ⟨px, c, ?_, .inl ⟨rfl, hph⟩⟩
      rw [hlx]; rcases gx with g | g
      · rw [hov] at g; cases g
      · exact g
    · rename_i hph
      split at h
      · rename_i hne
        peel_bind h as ⟨y, ary⟩ with hy
        change (ite _ _ _) = _ at h
        split at h
        · rename_i hly
          ok_inj h; obtain ⟨hb, rfl⟩ := h
          exact second y _ hy hov (by simpa using hne) hly (by simpa using hb)
        · simp at h
      · simp at h
  · split at h
    · rename_i hne
      peel_bind h as ⟨y, ary⟩ with hy
      change (ite _ _ _) = _ at h
      split at h
      · rename_i hly
        ok_inj h; obtain ⟨hb, rfl⟩ := h
        exact second y _ hy hov (by simpa using hne) hly (by simpa using hb)
      · simp at h
    · simp at h

/-- **An accepted `lit_says` on a true literal**: the operand words compare to `holds` under `c`. -/
theorem lit_says_true {ar ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {lit : Std.U32} {pol : Bool}
    {c : Std.U8} {a b : Std.U32} {holds : Bool} {E : WEnv} {ρ : Nat → BitVec 64}
    {cond : beamc_core.mach.Cond}
    (h : certcheck_mach.path_check.lit_says ar lit pol c a b holds = ok (true, ar1))
    (hov : ar1.overflow = false) (pre : ar1.nodes.val <+: ar'.nodes.val)
    (hp : PathVal (wArena ar') E ρ) (hck : c.val ≤ 11)
    (hc : condOfCode c.val = some cond) (hlit : LitTrue ρ lit.val pol) :
    cmpCond cond (ρ a.val) (ρ b.val) = some holds := by
  obtain ⟨-, c', hn, hcase⟩ := lit_says_spec h hov
  have hn' : (wArena ar')[lit.val]? = some (.SetCC c' a b) := by
    rw [wArena_get, prefix_get pre hn]; rfl
  -- the literal's condition and its compare
  have hc'k : ∃ cond', condOfCode c'.val = some cond' ∧ c'.val ≤ 11 := by
    rcases hcase with ⟨rfl, -⟩ | ⟨hp', -⟩
    · exact ⟨cond, hc, hck⟩
    · have hm : c'.val ≤ 11 := by
        simp only [negPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp'
        omega
      rcases hk : c'.val with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      all_goals first | (rw [hk] at hm; omega) | exact ⟨_, rfl, by omega⟩
  obtain ⟨cond', hc', hk'⟩ := hc'k
  obtain ⟨r, hr⟩ := cmpCond_total hk' hc' (ρ a.val) (ρ b.val)
  have hw := hp.setCC _ _ _ _ _ _ hn' hc' hr
  unfold LitTrue at hlit
  have hrp : r = pol := boolWord_inj (hw.symm.trans hlit)
  subst hrp
  rcases hcase with ⟨rfl, hph⟩ | ⟨hp', hne⟩
  · rw [hc] at hc'; cases hc'; rw [hr, hph]
  · have e := negPairs_sem hp' hc hc' (ρ a.val) (ρ b.val)
    rw [hr] at e
    cases hcm : cmpCond cond (ρ a.val) (ρ b.val) with
    | none => rw [hcm] at e; simp at e
    | some r' =>
      rw [hcm] at e; simp only [Option.map_some, Option.some.injEq] at e
      congr 1
      revert e hne; cases r' <;> cases r <;> cases holds <;> decide

/-! ### The value layer at an `Op` node -/

theorem denote_op_some {arA : BeamcProofs.SsaSym.Arena} {V : BeamcProofs.SsaSym.Env} {i o a b : Nat}
    {v : BeamcProofs.Spec.FullVal} (hn : arA[i]? = some (.op o a b)) (h : BeamcProofs.SsaSym.denote arA V i = some v) :
    ∃ va, BeamcProofs.SsaSym.denote arA V a = some va ∧
      ((b = BeamcProofs.SsaSym.NONE ∧ BeamcProofs.SsaSym.evalOpX V.names o va none = some v) ∨
       (b ≠ BeamcProofs.SsaSym.NONE ∧ ∃ vb, BeamcProofs.SsaSym.denote arA V b = some vb ∧
          BeamcProofs.SsaSym.evalOpX V.names o va (some vb) = some v)) := by
  rw [BeamcProofs.SsaSym.denote.eq_def, hn] at h
  dsimp only at h
  split at h
  · split at h
    · simp at h
    · rename_i va hva
      refine ⟨va, hva, ?_⟩
      split at h
      · exact .inl ⟨‹_›, h⟩
      · rename_i hb
        split at h
        · split at h
          · simp at h
          · rename_i vb hvb
            exact .inr ⟨hb, vb, hvb, h⟩
        · simp at h
  · simp at h

theorem absArena_op {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {i : Nat} {o : Std.U16} {a b : Std.U32}
    (hn : ar.nodes.val[i]? = some (.Op o a b)) (h14 : o.val ≠ 14) :
    (BeamcProofs.SsaSym.Ext.absArena ar)[i]? = some (.op o.val a.val b.val) := by
  rw [BeamcProofs.SsaSym.Ext.absArena_get, hn]
  simp [BeamcProofs.SsaSym.Ext.absNode, h14]

/-- `I64` words: the lane value of word `w` determines `w`. -/
theorem i64_toBitVec (w : BitVec 64) : (Int64.ofInt w.toInt).toBitVec = w := by
  simp

/-! ## `wexpand`'s frame (the arena grows; B3, with `WexpandSoundThm`) -/

def WexpandFrameThm : Prop :=
  ∀ (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (lits : certcheck_word.Lits) (alive : Slice Std.U32)
    (n ep : Std.U32)
    (work : Std.U64) (wn : Std.U32) (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena) (work1 : Std.U64),
    certcheck_word.wexpand ar0 lits alive n ep work = ok (wn, ar1, work1) →
    ar0.nodes.val <+: ar1.nodes.val ∧ (ar0.overflow = true → ar1.overflow = true)


/-! ## `W_I64_CMP` -/

theorem or_hi_ne {x k : Std.U16} (hk : k.val < 32768) : (x ||| 32768#u16) ≠ k := by
  intro e
  have h1 : (x ||| 32768#u16).val = x.val ||| 32768 := UScalar.val_or _ _
  rw [e] at h1
  have t1 : Nat.testBit (x.val ||| 32768) 15 = true := by
    rw [Nat.testBit_or]; exact Bool.or_eq_true_iff.mpr (.inr (by decide))
  rw [← h1, Nat.testBit_lt_two_pow (by simpa using hk)] at t1
  cases t1

/-- The shared core of the two `I64` compares: a word compare `c` of the expanded operands is the
value of `Op(op, a, b)`. -/
theorem i64cmp_core {ar ar1 ar2 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {now : certcheck_word.Lits} {a b wa wb cond lit ep : Std.U32} {work work1 : Std.U64}
    {holds pol : Bool} {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env} {E : WEnv}
    {ρ : Nat → BitVec 64} {op : Std.U16} {al : Slice Std.U32}
    {i : Std.U8} {c : beamc_core.mach.Cond} {Side : SideT}
    (hfr : WexpandFrameThm) (hwx : WexpandSoundThm Side) (hvl : VlkLive)
    (h14 : op.val ≠ 14) (hik : i.val ≤ 11) (hci : condOfCode i.val = some c)
    (hnone : ∀ va, BeamcProofs.SsaSym.evalOpX V.names op.val va none = none)
    (hop : ∀ va vb v, BeamcProofs.SsaSym.evalOpX V.names op.val va (some vb) = some v →
      ∃ x y, va = .i64 x ∧ vb = .i64 y ∧ ∀ wx wy r, x = Int64.ofInt wx.toInt →
        y = Int64.ofInt wy.toInt → cmpCond c wx wy = some r → v = .bool r)
    (hget : ar.nodes.val[cond.val]? = some (.Op op a b))
    (hwa : certcheck_word.wexpand ar now al a ep work = ok (wa, ar1, work1))
    (hwa_ne : wa ≠ ssa_sym.sym.NONE)
    (hwb : b = ssa_sym.sym.NONE ∨ (b ≠ ssa_sym.sym.NONE ∧ wb ≠ ssa_sym.sym.NONE ∧
      ∃ work2, certcheck_word.wexpand ar1 now al b ep work1 = ok (wb, ar2, work2)))
    (h12 : ar1.nodes.val <+: ar2.nodes.val) (o12 : ar1.overflow = true → ar2.overflow = true)
    (hls : certcheck_mach.path_check.lit_says ar2 lit pol i wa wb holds = ok (true, ar'))
    (hov : ar'.overflow = false) (hp : PathVal (wArena ar') E ρ) (hep : E.epoch = ep.val)
    (vs : ValSem f V ar' E) (hlits : LitsTrue ρ now)
    (hlit : LitTrue ρ lit.val pol) (hsome : (E.valNode cond.val).isSome)
    (hll : LiveSub E ar' lit)
    (hvk : certcheck_word.value_leaves_kept ar2 a b wa wb = ok true)
    (hawf : ArenaWF ar') (hsP : Side f V E ρ ar' now al ep) :
    CondIs E cond.val holds := by
  have p01 := (hfr _ _ _ _ _ _ _ _ _ hwa).1
  have p2' := (lit_says_spec hls hov).1
  have hget' : ar'.nodes.val[cond.val]? = some (.Op op a b) := prefix_get (p01.trans (h12.trans p2')) hget
  obtain ⟨⟨t, v⟩, hv⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨ht, -, hden⟩ := vs.sem _ _ _ hv
  have hden := (hden (by rintro ⟨o, a', b', e⟩; rw [hget'] at e; cases e)).resolve_right
    fun ⟨_, _, h⟩ => by rcases h with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> (rw [hget'] at e; cases e)
  obtain ⟨va, hva, hcase⟩ := denote_op_some (absArena_op hget' h14) hden
  have WX := hwx f V E ρ ar' now al ep hov hp hep vs hlits hawf hsP
  rcases hcase with ⟨hbn, he⟩ | ⟨hbn, vb, hvb, he⟩
  · rw [hnone] at he; cases he
  · have hbne : b ≠ ssa_sym.sym.NONE := by
      intro e; apply hbn; rw [e, BeamcProofs.SsaSym.Ext.none_val]
    obtain ⟨-, hwb_ne, work2, hwb⟩ := hwb.resolve_left hbne
    obtain ⟨x, y, rfl, rfl, hsem⟩ := hop _ _ _ he
    have hcmp := lit_says_true hls hov (List.prefix_refl _) hp hik hci hlit
    have ov2 : ar2.overflow = false := by
      cases e : ar2.overflow
      · rfl
      · have := lit_says_sticky hls e; rw [hov] at this; cases this
    have ov1 : ar1.overflow = false := by
      cases e : ar1.overflow
      · rfl
      · have := o12 e; rw [ov2] at this; cases this
    obtain ⟨-, c', hlitn, -⟩ := lit_says_spec hls hov
    have hlitw : (wArena ar')[lit.val]? = some (.SetCC c' wa wb) := by
      rw [wArena_get, hlitn]; rfl
    have la : LiveSub E ar' wa := LiveSub.kid hll hlitw rfl (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])
    have lb : LiveSub E ar' wb := LiveSub.kid hll hlitw rfl (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])
    have lv := hvl E ar' ar2 a b wa wb cond.val hvk p2' hawf (vkid_op hget (p01.trans h12)).1
      (vkid_op hget (p01.trans h12)).2 la (fun _ => lb)
    have ra := WX ar a work wa ar1 work1 hwa hwa_ne (h12.trans p2') ov1 lv.1 _ hva
    have rb := WX ar1 b work1 wb ar2 work2 hwb hwb_ne p2' ov2 lv.2 _ hvb
    simp only [BeamcProofs.SsaSym.valLane, LaneRepr, BeamcProofs.Spec.FullVal.i64.injEq] at ra rb
    have hvv := hsem _ _ holds ra rb hcmp
    subst hvv
    simp only [BeamcProofs.SsaSym.valLane] at ht
    subst ht
    exact hv

theorem evalOp_eqI64 (names : List String) (va vb v : BeamcProofs.Spec.FullVal)
    (h : BeamcProofs.SsaSym.evalOpX names 5 va (some vb) = some v) :
    ∃ x y, va = .i64 x ∧ vb = .i64 y ∧ ∀ wx wy r, x = Int64.ofInt wx.toInt →
      y = Int64.ofInt wy.toInt → cmpCond .Eq wx wy = some r → v = .bool r := by
  rw [BeamcProofs.SsaSym.evalOpX_of_opRow (r := (_, [va, vb])) rfl] at h
  cases va <;> cases vb <;>
    simp [BeamcProofs.SsaSym.evalOp, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.pureEval] at h
  rename_i x y
  refine ⟨x, y, rfl, rfl, fun wx wy r hx hy hr => ?_⟩
  subst h hx hy
  simp only [cmpCond, Option.some.injEq] at hr
  subst hr
  congr 1
  have : ∀ w w' : BitVec 64, (Int64.ofInt w.toInt == Int64.ofInt w'.toInt) = decide (w = w') := by
    intro w w'
    by_cases e : w = w'
    · subst e; simp
    · simp [e]
      intro e'; exact e (by simpa using congrArg Int64.toBitVec e')
  exact this wx wy

theorem evalOp_ltI64 (names : List String) (va vb v : BeamcProofs.Spec.FullVal)
    (h : BeamcProofs.SsaSym.evalOpX names 6 va (some vb) = some v) :
    ∃ x y, va = .i64 x ∧ vb = .i64 y ∧ ∀ wx wy r, x = Int64.ofInt wx.toInt →
      y = Int64.ofInt wy.toInt → cmpCond .Lt wx wy = some r → v = .bool r := by
  rw [BeamcProofs.SsaSym.evalOpX_of_opRow (r := (_, [va, vb])) rfl] at h
  cases va <;> cases vb <;>
    simp [BeamcProofs.SsaSym.evalOp, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.pureEval] at h
  rename_i x y
  refine ⟨x, y, rfl, rfl, fun wx wy r hx hy hr => ?_⟩
  subst h hx hy
  simp only [cmpCond, Option.some.injEq] at hr
  subst hr
  congr 1
  have bx1 := BitVec.le_toInt wx; have bx2 := BitVec.toInt_lt (x := wx)
  have by1 := BitVec.le_toInt wy; have by2 := BitVec.toInt_lt (x := wy)
  norm_num at bx1 bx2 by1 by2
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, BitVec.slt_iff_toInt_lt, Int64.lt_iff_toInt_lt,
    Int64.toInt_ofInt_of_le bx1 bx2, Int64.toInt_ofInt_of_le by1 by2]

/-- **`W_I64_CMP`**: `EQ_I64` / `LT_I64` of two `I64` values is the word compare the literal
states. -/
theorem rule_sound_W_I64_CMP {Side : SideT} (hfr : WexpandFrameThm) (hwx : WexpandSoundThm Side)
    (hvl : VlkLive) : RuleSound Side certcheck_word.W_I64_CMP := by
  intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h hov hp hep vs _ hlits hlit hsome hll _ _ hawf hsP _
  unfold certcheck_mach.path_check.word_rule at h
  rw [if_neg (by rw [W_LIT_SAME_eq]; unfold certcheck_word.W_I64_CMP; decide)] at h
  rw [if_neg (by unfold certcheck_word.W_I64_CMP certcheck_word.W_PRIM_BOOL; decide)] at h
  peel_bind h as n with hn
  have hget := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  have c5 : ssa_sym.ssa.OP_EQ_I64 = 5#u16 := by unfold ssa_sym.ssa.OP_EQ_I64; rfl
  have c6 : ssa_sym.ssa.OP_LT_I64 = 6#u16 := by unfold ssa_sym.ssa.OP_LT_I64; rfl
  have ceq : condOfCode 0 = some .Eq := rfl
  have clt : condOfCode 2 = some .Lt := rfl
  cases n with
  | Op op a b =>
    simp only at h
    rw [if_neg (by unfold certcheck_word.W_I64_CMP certcheck_word.W_TERM_CMP; decide)] at h
    peel_bind h as alv with halv
    peel_bind h as now with hnow
    peel_bind h as ⟨wa, ar1, work1⟩ with hwa
    peel_bind h as ⟨ar2, work2, wb⟩ with hwb
    have hwbS : (b = ssa_sym.sym.NONE ∧ ar2 = ar1 ∧ wb = ssa_sym.sym.NONE) ∨
        (b ≠ ssa_sym.sym.NONE ∧ ∃ w3, certcheck_word.wexpand ar1 now (alloc.vec.Vec.deref alv) b ep work1 = ok (wb, ar2, w3)) := by
      split at hwb
      · ok_inj hwb; exact .inl ⟨‹_›, hwb.1.symm, hwb.2.2.symm⟩
      · rename_i hb
        peel_bind hwb as ⟨wb1, ar3, work3⟩ with he
        change ok (ar3, work3, wb1) = ok (ar2, work2, wb) at hwb
        ok_inj hwb; obtain ⟨rfl, rfl, rfl⟩ := hwb
        exact .inr ⟨hb, _, he⟩
    have h12 : ar1.nodes.val <+: ar2.nodes.val := by
      rcases hwbS with ⟨-, rfl, -⟩ | ⟨-, w3, he⟩
      · exact List.prefix_refl _
      · exact (hfr _ _ _ _ _ _ _ _ _ he).1
    have o12 : ar1.overflow = true → ar2.overflow = true := by
      rcases hwbS with ⟨-, rfl, -⟩ | ⟨-, w3, he⟩
      · exact id
      · exact (hfr _ _ _ _ _ _ _ _ _ he).2
    change (ite _ _ _) = _ at h
    by_cases hwa0 : wa = ssa_sym.sym.NONE
    · rw [if_pos hwa0] at h; simp at h
    rw [if_neg hwa0] at h
    have hwa_ne := hwa0
    -- the operands: `b` present with a word, or absent
    have go : ∀ (i : Std.U8) (cc : beamc_core.mach.Cond), i.val ≤ 11 → condOfCode i.val = some cc →
        (op.val = 5 ∧ cc = .Eq ∨ op.val = 6 ∧ cc = .Lt) →
        certcheck_mach.path_check.lit_says ar2 lit pol i wa wb holds = ok (true, ar') →
        (b = ssa_sym.sym.NONE ∨ wb ≠ ssa_sym.sym.NONE) →
        certcheck_word.value_leaves_kept ar2 a b wa wb = ok true →
        CondIs E cond.val holds := by
      intro i cc hik hci hop hls hb hvk
      have hwb' : b = ssa_sym.sym.NONE ∨ (b ≠ ssa_sym.sym.NONE ∧ wb ≠ ssa_sym.sym.NONE ∧
          ∃ w3, certcheck_word.wexpand ar1 now (alloc.vec.Vec.deref alv) b ep work1 = ok (wb, ar2, w3)) := by
        rcases hwbS with ⟨hb0, -, -⟩ | ⟨hb0, w3, he⟩
        · exact .inl hb0
        · exact .inr ⟨hb0, hb.resolve_left hb0, w3, he⟩
      rcases hop with ⟨ho, rfl⟩ | ⟨ho, rfl⟩
      · exact i64cmp_core (hawf := hawf) (hsP := hsP alv halv now hnow) hfr hwx hvl (by omega) hik hci
          (fun va => by rw [ho]; cases va <;> rfl)
          (fun va vb v e => evalOp_eqI64 V.names va vb v (ho ▸ e))
          hget hwa hwa_ne hwb' h12 o12 hls hov hp hep vs (hlits now hnow) hlit hsome hll hvk
      · exact i64cmp_core (hawf := hawf) (hsP := hsP alv halv now hnow) hfr hwx hvl (by omega) hik hci
          (fun va => by rw [ho]; cases va <;> rfl)
          (fun va vb v e => evalOp_ltI64 V.names va vb v (ho ▸ e))
          hget hwa hwa_ne hwb' h12 o12 hls hov hp hep vs (hlits now hnow) hlit hsome hll hvk
    -- the two copies of the rule body (`b` present / absent)
    by_cases hbn : (b != ssa_sym.sym.NONE) = true
    · rw [if_pos hbn] at h
      by_cases hwbn : wb = ssa_sym.sym.NONE
      · rw [if_pos hwbn] at h; simp at h
      rw [if_neg hwbn] at h
      peel_bind h as vk with hvk
      rcases vk with _ | _
      · simp at h
      first | rw [if_pos rfl] at h | rw [if_pos trivial] at h
      by_cases ho : op = ssa_sym.ssa.OP_EQ_I64
      · rw [if_pos ho] at h
        peel_bind h as i with hi
        peel_bind h as ⟨b1, ar3⟩ with hls
        change ok (b1, ar3, work2) = _ at h
        ok_inj h; obtain ⟨rfl, rfl, -⟩ := h
        have hi0 : i = 0#u8 := by simp only [ssa_sym.sym.cond_code] at hi; ok_inj hi; exact hi.symm
        subst hi0
        exact go 0#u8 .Eq (by decide) rfl (.inl ⟨by rw [ho, c5]; rfl, rfl⟩) hls (.inr hwbn) hvk
      rw [if_neg ho] at h
      by_cases ho6 : op = ssa_sym.ssa.OP_LT_I64
      · rw [if_pos ho6] at h
        peel_bind h as i with hi
        peel_bind h as ⟨b1, ar3⟩ with hls
        change ok (b1, ar3, work2) = _ at h
        ok_inj h; obtain ⟨rfl, rfl, -⟩ := h
        have hi2 : i = 2#u8 := by simp only [ssa_sym.sym.cond_code] at hi; ok_inj hi; exact hi.symm
        subst hi2
        exact go 2#u8 .Lt (by decide) rfl (.inr ⟨by rw [ho6, c6]; rfl, rfl⟩) hls (.inr hwbn) hvk
      rw [if_neg ho6] at h; simp at h
    · rw [if_neg hbn] at h
      peel_bind h as vk with hvk
      rcases vk with _ | _
      · simp at h
      first | rw [if_pos rfl] at h | rw [if_pos trivial] at h
      by_cases ho : op = ssa_sym.ssa.OP_EQ_I64
      · rw [if_pos ho] at h
        peel_bind h as i with hi
        peel_bind h as ⟨b1, ar3⟩ with hls
        change ok (b1, ar3, work2) = _ at h
        ok_inj h; obtain ⟨rfl, rfl, -⟩ := h
        have hi0 : i = 0#u8 := by simp only [ssa_sym.sym.cond_code] at hi; ok_inj hi; exact hi.symm
        subst hi0
        exact go 0#u8 .Eq (by decide) rfl (.inl ⟨by rw [ho, c5]; rfl, rfl⟩) hls (.inl (by simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hbn; exact hbn)) hvk
      rw [if_neg ho] at h
      by_cases ho6 : op = ssa_sym.ssa.OP_LT_I64
      · rw [if_pos ho6] at h
        peel_bind h as i with hi
        peel_bind h as ⟨b1, ar3⟩ with hls
        change ok (b1, ar3, work2) = _ at h
        ok_inj h; obtain ⟨rfl, rfl, -⟩ := h
        have hi2 : i = 2#u8 := by simp only [ssa_sym.sym.cond_code] at hi; ok_inj hi; exact hi.symm
        subst hi2
        exact go 2#u8 .Lt (by decide) rfl (.inr ⟨by rw [ho6, c6]; rfl, rfl⟩) hls (.inl (by simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hbn; exact hbn)) hvk
      rw [if_neg ho6] at h; simp at h
  | Fails op a b =>
    simp only at h
    peel_bind h as op1 with hop1
    have hop1' : op1 = op ||| 32768#u16 := by simp only [lift] at hop1; ok_inj hop1; exact hop1.symm
    subst hop1'
    have n5 : (op ||| 32768#u16) ≠ ssa_sym.ssa.OP_EQ_I64 := by rw [c5]; exact or_hi_ne (by decide)
    have n6 : (op ||| 32768#u16) ≠ ssa_sym.ssa.OP_LT_I64 := by rw [c6]; exact or_hi_ne (by decide)
    rw [if_neg (by unfold certcheck_word.W_I64_CMP certcheck_word.W_TERM_CMP; decide)] at h
    peel_bind h as alv
    peel_bind h as now
    peel_bind h as ⟨wa, ar1, work1⟩
    peel_bind h as ⟨ar2, work2, wb⟩
    change (ite _ _ _) = _ at h
    by_cases hwa0 : wa = ssa_sym.sym.NONE
    · rw [if_pos hwa0] at h; simp at h
    rw [if_neg hwa0] at h
    by_cases hbn : (b != ssa_sym.sym.NONE) = true
    · rw [if_pos hbn] at h
      by_cases hwbn : wb = ssa_sym.sym.NONE
      · rw [if_pos hwbn] at h; simp at h
      rw [if_neg hwbn] at h
      peel_bind h as vk with hvk
      rcases vk with _ | _
      · simp at h
      first | rw [if_pos rfl] at h | rw [if_pos trivial] at h
      rw [if_neg n5, if_neg n6] at h; simp at h
    · rw [if_neg hbn] at h
      peel_bind h as vk with hvk
      rcases vk with _ | _
      · simp at h
      first | rw [if_pos rfl] at h | rw [if_pos trivial] at h
      rw [if_neg n5, if_neg n6] at h; simp at h
  | _ => simp at h

/-! ## The dispatch -/

theorem W_codes :
    certcheck_word.W_TERM_ADD = 1#u16 ∧ certcheck_word.W_I64_CMP = 6#u16 ∧
    certcheck_word.W_EXACT_EQ_IMM = 11#u16 ∧ certcheck_word.W_UNBOX = 18#u16 ∧
    certcheck_word.W_TERM_ORDER = 20#u16 ∧ certcheck_word.W_I64_ARITH = 23#u16 ∧
    certcheck_word.W_HDR_ARITY = 26#u16 ∧ certcheck_word.W_TYPE_SET = 27#u16 ∧
    certcheck_word.W_TERM_CMP = 28#u16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | rfl
  | (unfold certcheck_word.W_TERM_ADD; rfl)
  | (unfold certcheck_word.W_I64_CMP; rfl)
  | (unfold certcheck_word.W_EXACT_EQ_IMM; rfl)
  | (unfold certcheck_word.W_UNBOX; rfl)
  | (unfold certcheck_word.W_TERM_ORDER; rfl)
  | (unfold certcheck_word.W_I64_ARITH; rfl)
  | (unfold certcheck_word.W_HDR_ARITY; rfl)
  | (unfold certcheck_word.W_TYPE_SET; rfl)
  | (unfold certcheck_word.W_TERM_CMP; rfl)

/-- The codes `word_rule` handles. -/
def handled : List Std.U16 := [1#u16, 6#u16, 11#u16, 18#u16, 20#u16, 23#u16, 26#u16, 27#u16, 28#u16, 29#u16, 30#u16, 31#u16]

set_option maxHeartbeats 1000000 in
/-- A code `word_rule` does not handle is never accepted. -/
theorem word_rule_unhandled {ar ps pre r cond holds lit pol ep work ar' work'}
    (hr : r ∉ handled)
    (h : certcheck_mach.path_check.word_rule ar ps pre r cond holds lit pol ep work
      = ok (true, ar', work')) : False := by
  obtain ⟨c1, c6, c11, c18, c20, c23, c26, c27, c28⟩ := W_codes
  have c30 : certcheck_word.W_PRIM_BOOL = 30#u16 := by unfold certcheck_word.W_PRIM_BOOL; rfl
  have c31 : certcheck_word.W_FUN_ARITY = 31#u16 := by unfold certcheck_word.W_FUN_ARITY; rfl
  have n1 : r ≠ 1#u16 := fun e => hr (by simp [handled, e])
  have n6 : r ≠ 6#u16 := fun e => hr (by simp [handled, e])
  have n11 : r ≠ 11#u16 := fun e => hr (by simp [handled, e])
  have n18 : r ≠ 18#u16 := fun e => hr (by simp [handled, e])
  have n20 : r ≠ 20#u16 := fun e => hr (by simp [handled, e])
  have n23 : r ≠ 23#u16 := fun e => hr (by simp [handled, e])
  have n26 : r ≠ 26#u16 := fun e => hr (by simp [handled, e])
  have n27 : r ≠ 27#u16 := fun e => hr (by simp [handled, e])
  have n28 : r ≠ 28#u16 := fun e => hr (by simp [handled, e])
  have n29 : r ≠ 29#u16 := fun e => hr (by simp [handled, e])
  have n30 : r ≠ 30#u16 := fun e => hr (by simp [handled, e])
  have n31 : r ≠ 31#u16 := fun e => hr (by simp [handled, e])
  unfold certcheck_mach.path_check.word_rule at h
  simp only [c1, c6, c11, c18, c20, c23, c26, c27, c28, c30, c31, W_LIT_SAME_eq, n1, n6, n11, n18, n20, n23,
    n26, n27, n28, n29, n30, n31, if_false] at h
  obtain ⟨n, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases n with
  | Op op a b =>
    simp only at h
    obtain ⟨alv, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨now, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨wa, ar1, work1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar2, work2, wb⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    -- every rule `if` is false: both arms of the `value_leaves_kept` gate are `ok false`
    simp only [ite_self] at h
    split at h
    · simp at h
    · split at h
      · change (if wb = ssa_sym.sym.NONE then ok (false, ar2, work2) else
          (do let _ ← certcheck_word.value_leaves_kept ar2 a b wa wb; ok (false, ar2, work2))) = _ at h
        split at h
        · simp at h
        · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  | Fails op a b =>
    simp only at h
    obtain ⟨op1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨alv, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨now, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨wa, ar1, work1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar2, work2, wb⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    -- every rule `if` is false: both arms of the `value_leaves_kept` gate are `ok false`
    simp only [ite_self] at h
    split at h
    · simp at h
    · split at h
      · change (if wb = ssa_sym.sym.NONE then ok (false, ar2, work2) else
          (do let _ ← certcheck_word.value_leaves_kept ar2 a b wa wb; ok (false, ar2, work2))) = _ at h
        split at h
        · simp at h
        · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  | _ => simp at h

/-- `lit_same` accepts only a word-layer condition: its node abstracts to `.word` (no src value). -/
theorem lit_same_word {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {cond lit : Std.U32} {holds pol : Bool}
    (h : certcheck_mach.path_check.lit_same ar cond holds lit pol = ok true) :
    ∃ n, ar.nodes.val[cond.val]? = some n ∧ ∃ w, BeamcProofs.SsaSym.Ext.absNode n = .word w := by
  unfold certcheck_mach.path_check.lit_same at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  refine ⟨n, BeamcProofs.CertCheck.ArenaOk.get_ok hn, ?_⟩
  cases n <;> first | exact ⟨_, rfl⟩ | (simp at h; done)

/-- **`W_LIT_SAME`** (U1): the rule accepts only a word-layer condition (`lit_same_word`), which
has no src value (`denote` is `none` on a `.word` node), so `ValSem` refutes `valNode cond`. The
word-layer case is `JustifiesWord`'s (U1-EXC-TGT-WORD), not a src condition's. -/
theorem rule_sound_W_LIT_SAME {Side : SideT} : RuleSound Side certcheck_word.W_LIT_SAME := by
  intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h _ _ _ vs _ _ _ hsome
  intros
  unfold certcheck_mach.path_check.word_rule at h
  rw [if_pos rfl] at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  obtain ⟨n, hget, w, hw⟩ := lit_same_word hb
  exfalso
  obtain ⟨⟨t, v⟩, hv⟩ := Option.isSome_iff_exists.mp hsome
  have notFails : ¬ ∃ o a b, ar.nodes.val[cond.val]? = some (.Fails o a b) := by
    rintro ⟨o, a, b, e⟩
    rw [hget] at e
    cases e
    simp [BeamcProofs.SsaSym.Ext.absNode] at hw
  have hd := ((vs.sem _ _ _ hv).2.2 notFails).resolve_right fun ⟨_, _, h⟩ => by
    rcases h with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> (rw [hget] at e; cases e; simp [BeamcProofs.SsaSym.Ext.absNode] at hw)
  unfold BeamcProofs.SsaSym.denote at hd
  simp [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hget, hw] at hd

/-- **The dispatch**: `RuleSound` for every code, from the nine rule lemmas (and `W_LIT_SAME`'s,
`rule_sound_W_LIT_SAME`, which needs none). -/
theorem word_rule_sound_of {Side : SideT}
    (s1 : RuleSound Side certcheck_word.W_TERM_ADD) (s6 : RuleSound Side certcheck_word.W_I64_CMP)
    (s11 : RuleSound Side certcheck_word.W_EXACT_EQ_IMM) (s18 : RuleSound Side certcheck_word.W_UNBOX)
    (s20 : RuleSound Side certcheck_word.W_TERM_ORDER) (s23 : RuleSound Side certcheck_word.W_I64_ARITH)
    (s26 : RuleSound Side certcheck_word.W_HDR_ARITY) (s27 : RuleSound Side certcheck_word.W_TYPE_SET)
    (s28 : RuleSound Side certcheck_word.W_TERM_CMP)
    (s30 : RuleSound Side certcheck_word.W_PRIM_BOOL)
    (s31 : RuleSound Side certcheck_word.W_FUN_ARITY) (r : Std.U16) : RuleSound Side r := by
  obtain ⟨c1, c6, c11, c18, c20, c23, c26, c27, c28⟩ := W_codes
  have c30 : certcheck_word.W_PRIM_BOOL = 30#u16 := by unfold certcheck_word.W_PRIM_BOOL; rfl
  have c31 : certcheck_word.W_FUN_ARITY = 31#u16 := by unfold certcheck_word.W_FUN_ARITY; rfl
  by_cases hr : r ∈ handled
  · simp only [handled, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← c1]; exact s1
    · rw [← c6]; exact s6
    · rw [← c11]; exact s11
    · rw [← c18]; exact s18
    · rw [← c20]; exact s20
    · rw [← c23]; exact s23
    · rw [← c26]; exact s26
    · rw [← c27]; exact s27
    · rw [← c28]; exact s28
    · rw [← W_LIT_SAME_eq]; exact rule_sound_W_LIT_SAME
    · rw [← c30]; exact s30
    · rw [← c31]; exact s31
  · intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h
    exact (word_rule_unhandled hr h).elim

end BeamcProofs.RouteB.Cut.Word

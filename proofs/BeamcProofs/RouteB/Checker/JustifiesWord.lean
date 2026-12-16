import BeamcProofs.RouteB.Checker.WordRule

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)

/-! ## `JustifiesWord` (rule 9's word-layer conjunct, lead ruling 12-16 11:36, owner B3)

`JustifiesFails` speaks about `denote`, which is `none` on a machine-word node (`absNode … = .word`).
A decision on such a node (U1-NV's `raised := SetCC(Eq, res₀, NONVALUE)`) is read at the word layer:
under any valuation `(Ew, ρ)` of the decision's epoch that is coherent over the output arena
(`PathVal`), with every path literal of that epoch true and `ValSem`, the node's word is
`boolWord holds`, and `justifies` only appended to the arena (LV 11:41: the `raised` / `nv` nodes
live in the arena before the call, `PathVal` is over the arena after it). -/

/-- The epoch of a decision's literal (`Derive` / `FromTgtWord` read it with `lit_ep_of ps step`;
the other decisions have none and leave `ep` free). -/
def DecisionEpoch (ps : certcheck_mach.path_check.P) : certfmt.Decision → Std.U32 → Prop
  | .FromTgtWord step _ _ _, ep => ∃ l pol, certcheck_mach.path_check.lit_ep_of ps step = ok (some (l, pol, ep))
  | .Derive step _ _, ep => ∃ l pol, certcheck_mach.path_check.lit_ep_of ps step = ok (some (l, pol, ep))
  | _, _ => True

/-- The node at `i` is a machine-word node (`absNode` maps it to `.word`). -/
def IsWordNode (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (i : Nat) : Prop :=
  ∃ n w, ar.nodes.val[i]? = some n ∧ BeamcProofs.SsaSym.Ext.absNode n = .word w

/-- A decided / fact entry `(c, b)` is true: for a value-layer node at the value layer
(`denoteFails` / `denote` of `c`), for a machine-word node at the word layer (`ρ c = boolWord b`).
`derive_sound`'s `σ` for rule 9 (Fable 12:17: the word reading is guarded by `IsWordNode`). -/
def CondTrue (V : BeamcProofs.SsaSym.Env) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ρ : Nat → BitVec 64) (c : Nat) (b : Bool) : Prop :=
  (¬ IsWordNode ar c ∧
    (BeamcProofs.SsaSym.denoteFails (BeamcProofs.SsaSym.Ext.absArena ar) V c = some b ∨
      BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena ar) V c = some (.bool b))) ∨
  (IsWordNode ar c ∧ ρ c = BeamcProofs.Sim.boolWord b)

/-- A leaf the checker counts as alive in epoch `ep`: in some entry of R3's `P.alive` for `ep`
(WORD-ALIVE, #1818; an entry is pushed when an epoch opens: the cut start, a GC, a barrier, collecting
or not). `alive_at` returns the last entry for `ep`; `PAlive` covers every entry for `ep`, so
`AliveLive` is at least as strong as what `alive_at` needs. -/
def PAlive (ps : certcheck_mach.path_check.P) (ep : Std.U32) (u : Nat) : Prop :=
  ∃ e ∈ ps.alive.val, e.1 = ep ∧ ∃ x ∈ e.2.val, x.val = u

/-- **`AliveLive`** (Fable #1799 P1-2, lead ruling 16:08 option (b)): every leaf the checker counts as
alive in `ep` is live in the valuation's environment. `wexpand`'s `Val` / `Fresh` arms refuse a leaf
outside `alive_at ps ep` (WORD-ALIVE), so every leaf whose word a row reads is pinned by
`PathVal.value`. -/
def AliveLive (ps : certcheck_mach.path_check.P) (ep : Std.U32) (Ew : WEnv) : Prop :=
  ∀ u, PAlive ps ep u → Ew.live u

/-- **`ViewAgrees T Ew ρ`** (row `DERIVE-VIEW-AGREE`; Fable #1819 P1-1, #1821 question): at the
address of every load of the current epoch in `T`, the heap view's stable word is the epoch's entry
memory word. The header rows (`row_hdr`, `row_hdr_inv`) move a fact from a loaded header word
(`PathVal.load`: `memAt ep`) to a value (`PathVal.value`: `view`); without this, a view showing a
tuple where `memAt ep` holds another header satisfies every other premise. Only the loaded addresses:
an object allocated in the epoch is in the view but not in the entry memory, and no `Load(_, ep)`
reads it (the checker forwards stores to it), so a run with live in-epoch allocations meets it,
which the whole-view agreement (`ViewAgreesYoung` / `ViewAgreesOld`, `TypeSetRun`) does not.
Implied by the latter (`viewAgrees_of_young_old`). -/
def ViewAgrees (T : BeamcCore.Opt.ssa_sym.sym.Arena) (Ew : WEnv) (ρ : Nat → BitVec 64) : Prop :=
  ∃ m, Ew.memAt Ew.epoch = some m ∧ ∀ (i : Nat) (a e : Std.U32), (wArena T)[i]? = some (WNode.Load a e) → u e = Ew.epoch →
    ∀ x, Ew.view.stable (ρ (u a)).toNat = some x →
      BeamcProofs.Sim.Memory.words m (ρ (u a)).toNat = some x

/-- The whole-view agreement (`TypeSetRun`'s) implies the per-load one. -/
theorem viewAgrees_of_young_old {T : BeamcCore.Opt.ssa_sym.sym.Arena} {Ew : WEnv}
    {ρ : Nat → BitVec 64} {lo top : Nat} (hy : Ew.ViewAgreesYoung lo top)
    (ho : Ew.ViewAgreesOld lo top) : ViewAgrees T Ew ρ := by
  obtain ⟨m1, hm1, hy⟩ := hy
  obtain ⟨m2, hm2, ho⟩ := ho
  rw [hm1] at hm2
  simp only [Option.some.injEq] at hm2
  subst hm2
  refine ⟨m1, hm1, fun _ a _ _ _ x hx => ?_⟩
  by_cases hr : lo ≤ (ρ (u a)).toNat ∧ (ρ (u a)).toNat + 8 ≤ top
  · exact hy _ x hr.1 hr.2 hx
  · exact ho _ x hr hx

/-- **`JustifiesWord`** (rule 9, word layer). The premises are `derive_run`'s Γ: the epoch's
literals (`ps.lit_at` entries `(step, lit, pol, ep)`), and the value entries `ps.decided` (Fable
review 12-16 11:42, P1; source 4 / `ps.facts` removed on R3's base). `ρ` is a valuation of `ar'`, the arena after `justifies`
interned its derivation nodes; the consumer carries its valuation across with its own extension. -/
def JustifiesWord (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env) : Prop :=
  ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
    certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
    ar'.overflow = false → IsWordNode ar node.val →
    ∀ (Ew : WEnv) (ρ : Nat → BitVec 64) (ep : Std.U32),
      DecisionEpoch ps d ep →
      PathVal (wArena ar') Ew ρ → Ew.epoch = ep.val → ValSem f V ar' Ew → ViewAgrees ar' Ew ρ →
      AliveLive ps ep Ew →
      (∀ e ∈ ps.lit_at.val, e.2.2.2 = ep → LitTrue ρ e.2.1.val e.2.2.1) →
      (∀ p ∈ ps.decided.val, CondTrue V ar' ρ p.1.val p.2) →
      ar.nodes.val <+: ar'.nodes.val ∧ ρ node.val = BeamcProofs.Sim.boolWord holds

/-! ## Vacuous branches -/

/-- What an accepted `word_rule` looked at: `W_LIT_SAME` (P2's #1712, permanent per lead 12-16 16:37:
the decision literal is the condition itself, same polarity), or an `Op` / `Fails`
condition (the head `match`; `certcheck_mach.rs` `word_rule`, `_ => return false`). -/
theorem word_rule_cond {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {pre : certcheck_word.Lits} {r : Std.U16} {cond lit ep : Std.U32} {holds pol : Bool}
    {w w' : Std.U64}
    (h : certcheck_mach.path_check.word_rule ar ps pre r cond holds lit pol ep w = ok (true, ar', w')) :
    (lit = cond ∧ pol = holds ∧ ar' = ar) ∨
    ∃ n, ar.nodes.val[cond.val]? = some n ∧
      ((∃ o a b, n = .Op o a b) ∨ (∃ o a b, n = .Fails o a b)) := by
  unfold certcheck_mach.path_check.word_rule at h
  by_cases hr : r = certcheck_word.W_LIT_SAME
  · rw [if_pos hr] at h
    by_cases hl : lit = cond
    · rw [if_pos hl] at h
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, decide_eq_true_eq] at h'
      exact .inl ⟨hl, h'.1, h'.2.1.symm⟩
    · rw [if_neg hl] at h; simp at h
  · rw [if_neg hr] at h
    right
    obtain ⟨n, hn, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hg := BeamcProofs.CertCheck.ArenaOk.get_ok hn
    cases n with
    | Op o a b => exact ⟨_, hg, .inl ⟨o, a, b, rfl⟩⟩
    | Fails o a b => exact ⟨_, hg, .inr ⟨o, a, b, rfl⟩⟩
    | _ => simp at h

theorem not_word_of_op_fails {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (hk : (∃ o a b, n = .Op o a b) ∨ (∃ o a b, n = .Fails o a b)) :
    ∀ w, BeamcProofs.SsaSym.Ext.absNode n ≠ .word w := by
  intro w ha
  rcases hk with ⟨o, a, b, rfl⟩ | ⟨o, a, b, rfl⟩
  · simp only [BeamcProofs.SsaSym.Ext.absNode] at ha
    split at ha <;> cases ha
  · simp only [BeamcProofs.SsaSym.Ext.absNode] at ha
    cases ha

theorem getElem?_of_prefix {α} {l l' : List α} (p : l <+: l') {i : Nat} {x : α}
    (h : l[i]? = some x) : l'[i]? = some x := by
  obtain ⟨t, rfl⟩ := p
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem?_append_left hi]; exact h

/-- **`FromTgtWord` on a word node:** only `W_LIT_SAME` accepts it, and then the
condition is the decision literal itself, with `holds` its polarity, the arena unchanged. -/
theorem justifies_fromTgtWord_word
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {px : certfmt.PathExt} {step first count : Std.U32} {rule : Std.U16} {node : Std.U32}
    {holds : Bool} {w w' : Std.U64}
    (h : certcheck_mach.path_check.justifies ar ps px (.FromTgtWord step rule first count) node holds w
      = ok (true, ar', w'))
    (hw : IsWordNode ar node.val) :
    ar' = ar ∧ ∃ ep, certcheck_mach.path_check.lit_ep_of ps step = ok (some (node, holds, ep)) := by
  unfold certcheck_mach.path_check.justifies at h
  obtain ⟨o, ho, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases o with
  | none => simp at h
  | some x =>
    obtain ⟨lit, pol, ep⟩ := x
    try dsimp only at h
    obtain ⟨o1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases o1 with
    | none => simp at h
    | some l =>
      rcases word_rule_cond h with ⟨rfl, rfl, rfl⟩ | ⟨n, hn, hk⟩
      · exact ⟨rfl, ep, ho⟩
      · exfalso
        obtain ⟨n', wd, hn', ha⟩ := hw
        rw [hn] at hn'
        cases hn'
        exact not_word_of_op_fails hk wd ha

/-- **`Const` is vacuous for `JustifiesWord`:** the condition is a `BoolC`, not a word node. -/
theorem justifies_const_not_word {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {px : certfmt.PathExt} {node : Std.U32} {holds : Bool}
    {w w' : Std.U64}
    (h : certcheck_mach.path_check.justifies ar ps px .Const node holds w = ok (true, ar', w')) :
    ¬ IsWordNode ar node.val := by
  unfold certcheck_mach.path_check.justifies at h
  obtain ⟨n, hn, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hg := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  cases n with
  | BoolC b =>
    rintro ⟨n', wd, hn', ha⟩
    rw [hg] at hn'; cases hn'
    simp [BeamcProofs.SsaSym.Ext.absNode] at ha
  | _ => simp at h

end BeamcProofs.RouteB.Cut.Word

import BeamcProofs.RouteB.Checker.WexpandRows

/-! # An accepted `wexpand` read only alive leaves (P1; WORD-ALIVE)

`certcheck_word.wexpand` returns a `Val` leaf only if it is in the epoch's `alive` list, expands every
value operand of an `Op` node (`TUPLE_GET`'s index excepted, whose row asks an `Int` node), and has no
row for `Fails`. So when it returns a word for `n`, every `Val` leaf reachable from `n` through value
operands is in `alive` (`wexpand_alive`), and an environment in which the alive nodes are live gives
`LiveVals` of `n` (`liveVals_of_alive`): the user of an expansion needs no fact about `n` itself.
-/

namespace BeamcProofs.RouteB.Cut.Wexpand

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Cut.Word (VKid LiveVals)
open BeamcProofs.SsaSym.W (WEnv)

/-- **`alive_leaf` returns a leaf only if it is alive.** -/
theorem alive_leaf_mem {alive : Slice U32} {n r : U32}
    (h : certcheck_word.alive_leaf alive n = ok r) (hr : r ≠ ssa_sym.sym.NONE) : n ∈ alive.val := by
  unfold certcheck_word.alive_leaf at h
  obtain ⟨found, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  case isFalse => ok_inj h; exact absurd h.symm hr
  rename_i ft
  unfold certcheck_word.alive_leaf_loop at hf
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Bool × Usize) => st.1 = true → n ∈ alive.val) (fun (r : Bool) => r = true → n ∈ alive.val)
    ?_ ?_ _ _ (by intro e; cases e) hf ft
  · rintro ⟨found, i⟩ ⟨found', i'⟩ inv hb
    unfold certcheck_word.alive_leaf_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · split at hb
      · ok_inj hb
      · obtain ⟨y, hy, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hy
        obtain ⟨i3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
        obtain ⟨rfl, rfl⟩ := hb
        intro ht
        have he := of_decide_eq_true ht
        rw [← he]; exact List.getElem_mem hlt
    · ok_inj hb
  · rintro ⟨found, i⟩ r inv hb
    unfold certcheck_word.alive_leaf_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · split at hb
      · ok_inj hb; subst hb; exact inv
      · obtain ⟨y, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
    · ok_inj hb; subst hb; exact inv

/-- Every `Val` leaf reachable from `x` in `T` is in `alive` (once the arena has grown into `T`): the
walk's per-entry invariant. -/
def LeavesAlive (T : Arena) (alive : Slice U32) (ar : Arena) (x _r : U32) : Prop :=
  Grows ar T → ∀ z, Relation.ReflTransGen (VKid T) x.val z → ∀ k, T.nodes.val[z]? = some (.Val k) →
    ∃ u ∈ alive.val, u.val = z

variable {T : Arena}

/-- A node that is neither `Op` nor `Fails` reaches only itself. -/
theorem reach_leaf {x z : Nat} {n : BeamcCore.Opt.ssa_sym.sym.Node} (hx : T.nodes.val[x]? = some n)
    (h1 : ∀ o a b, n ≠ .Op o a b) (h2 : ∀ o a b, n ≠ .Fails o a b)
    (hz : Relation.ReflTransGen (VKid T) x z) : x = z := by
  rcases Relation.ReflTransGen.cases_head hz with e | ⟨c, ⟨o, a, b, e, -⟩, -⟩
  · exact e
  · rcases e with e | e <;> rw [hx] at e <;> have e' := Option.some.inj e
    · exact absurd e' (h1 _ _ _)
    · exact absurd e' (h2 _ _ _)

/-- An operand the row reads through the memo has only alive leaves; `NONE` names no node. -/
theorem operand_alive (small : T.nodes.val.length ≤ 4294967295) {alive : Slice U32} {ar : Arena}
    {memo : Slice (U32 × U32)} {top c : U32} {kids : Array U32 2#usize} {j : Nat}
    (hm : ∀ p ∈ memo.val, LeavesAlive T alive ar p.1 p.2) (hk : KidsDone ar memo top)
    (hkids : certcheck_word.kids ar top = ok kids) (hj : j < kids.val.length)
    (hc : kids.val[j] = c) (gT : Grows ar T) {z : Nat} (hz : Relation.ReflTransGen (VKid T) c.val z)
    {k : U32} (hzk : T.nodes.val[z]? = some (.Val k)) : ∃ u ∈ alive.val, u.val = z := by
  by_cases h0 : c = ssa_sym.sym.NONE
  · have hn : T.nodes.val[c.val]? = none := by
      rw [h0, none_val]; exact List.getElem?_eq_none (by omega)
    rcases Relation.ReflTransGen.cases_head hz with e | ⟨d, ⟨o, a, b, e, -⟩, -⟩
    · rw [← e, hn] at hzk; cases hzk
    · rcases e with e | e <;> rw [hn] at e <;> cases e
  · obtain ⟨v, hv, hvn⟩ := hk kids hkids j hj (by rw [hc]; exact h0)
    rw [hc] at hv
    exact hm _ (memo_get_mem hv hvn) gT z hz k hzk

set_option maxHeartbeats 800000 in
/-- **Every row keeps `LeavesAlive`.** -/
theorem row_alive (small : T.nodes.val.length ≤ 4294967295) {lits : certcheck_word.Lits}
    {alive : Slice U32} {epoch : U32} : RowSound lits alive epoch (LeavesAlive T alive) := by
  intro ar memo top r ar' h
  refine ⟨row_grows h, fun hr hm hk gT z hz k hzk => ?_⟩
  have g := (row_grows h).trans gT
  unfold certcheck_word.row at h
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hnT : T.nodes.val[top.val]? = some n1 :=
    prefix_get g.1 (BeamcProofs.CertCheck.ArenaOk.get_ok hn1)
  have none_ne : ∀ {a : Arena}, (ok (ssa_sym.sym.NONE, a) : Result (U32 × Arena)) = ok (r, ar') → False := by
    intro a h; ok_inj h; exact hr h.1.symm
  cases n1
  case Val v =>
    dsimp only at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    ok_inj h
    have e := reach_leaf hnT (by intros; simp) (by intros; simp) hz
    exact ⟨top, alive_leaf_mem hi (by rw [h.1]; exact hr), e⟩
  case Fails o a b => exact (none_ne h).elim
  case Op o a0 b0 =>
    have hkids := kids_of_op hn1
    rcases Relation.ReflTransGen.cases_head hz with e | ⟨c, ⟨o', a', b', e, hc⟩, hcz⟩
    · rw [← e, hnT] at hzk; cases hzk
    rcases e with e | e <;> rw [hnT] at e <;> cases e
    rcases hc with rfl | rfl
    · exact operand_alive small hm hk hkids (j := 0) (by show 0 < 2; decide) rfl g hcz hzk
    by_cases ht : o = ssa_sym.ssa.OP_TUPLE_GET
    · -- the index of `TUPLE_GET` is not expanded, but its row asks an `Int` node
      subst ht
      have nop : ∀ {c : U16} {m : Nat}, c.val = m → m ≠ 7 → ¬ ssa_sym.ssa.OP_TUPLE_GET = c := by
        intro c m hc hm e; rw [← e, c7] at hc; exact hm hc.symm
      dsimp only at h
      obtain ⟨a, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
      rw [if_neg (nop c3 (by decide)), if_neg (nop c19 (by decide)), if_neg (nop c4 (by decide)),
        if_neg (nop c20 (by decide)), if_neg (nop c1 (by decide)), if_neg (nop c2 (by decide)),
        if_neg (nop c5 (by decide)), if_neg (nop c6 (by decide)), if_pos rfl] at h
      obtain ⟨n2, hn2, h⟩ := (bind_eq_ok _ _ _).mp h
      have hbT : T.nodes.val[b0.val]? = some n2 :=
        prefix_get g.1 (BeamcProofs.CertCheck.ArenaOk.get_ok hn2)
      cases n2 <;> try exact (none_ne h).elim
      have e := reach_leaf hbT (by intros; simp) (by intros; simp) hcz
      rw [← e, hbT] at hzk; cases hzk
    · rw [if_neg ht] at hkids
      exact operand_alive small hm hk hkids (j := 1) (by show 1 < 2; decide) rfl g hcz hzk
  all_goals
    have e := reach_leaf hnT (by intros; simp) (by intros; simp) hz
    rw [← e, hnT] at hzk; cases hzk

/-- **An accepted `wexpand` read only alive leaves**: every `Val` leaf reachable from the expanded
node through value operands, in any small arena the run grew into, is in `alive`. -/
theorem wexpand_alive (small : T.nodes.val.length ≤ 4294967295) {ar ar1 : Arena}
    {lits : certcheck_word.Lits} {alive : Slice U32} {n w ep : U32} {work work1 : U64}
    (h : certcheck_word.wexpand ar lits alive n ep work = ok (w, ar1, work1))
    (hw : w ≠ ssa_sym.sym.NONE) (g : Grows ar1 T) :
    ∀ z, Relation.ReflTransGen (VKid T) n.val z → ∀ k, T.nodes.val[z]? = some (.Val k) →
      ∃ u ∈ alive.val, u.val = z :=
  (wexpand_sound_of (Good := LeavesAlive T alive) (fun _ _ _ _ g x g' => x (g.trans g'))
    (row_alive small) h).2 hw g

/-- **`LiveVals` of an expanded node from the alive nodes' liveness.** -/
theorem liveVals_of_alive (small : T.nodes.val.length ≤ 4294967295) {ar ar1 : Arena}
    {lits : certcheck_word.Lits} {alive : Slice U32} {n w ep : U32} {work work1 : U64}
    (h : certcheck_word.wexpand ar lits alive n ep work = ok (w, ar1, work1))
    (hw : w ≠ ssa_sym.sym.NONE) (g : Grows ar1 T) {E : WEnv}
    (live : ∀ u ∈ alive.val, E.live u.val) : LiveVals E T n := by
  intro z hz k hzk
  obtain ⟨u, hu, rfl⟩ := wexpand_alive small h hw g z hz k hzk
  exact live u hu

end BeamcProofs.RouteB.Cut.Wexpand

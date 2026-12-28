import BeamcProofs.CertCheck.CutStartOb
import BeamcProofs.CertCheck.PairedVal
import BeamcProofs.CertCheck.CohRevalue
import BeamcProofs.RouteB.Checker.WordRule

/-!
# The returned values at the path start (EVENT-STEP; LV)

The cut walk's invariant gives a pending paired result its value from the start of the path
(`PendPin.PendVal`): the value its call will return, a prophecy of the run like its word. The start
contract says nothing of such a value, so `inv0` puts the prophecy in, on both sides: `retEnv` in the
source valuation, `retVn` in the walk's value map.

This changes nothing the start holds: a paired result is a value the start contract does not name
(`paired_results`' `seen`), and what the start's state and literals reach, down through the operands of
value nodes, names only values it does (`StartReads`, `StartRead`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.PendFreeStart

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.PendPin
open BeamcProofs.CertCheck.AddSound (Grows)
open BeamcProofs.RouteB.Cut.Word (VKid)
open BeamcProofs.SsaSym (Env EnvTyped denote valLane LaneValue)
open BeamcProofs.SsaSym.Ext (absArena absNode EnvDenote envOf)

variable {World : Type}

/-- Node `i` is an old node of `ar` (below its length), and every `Val k` leaf below it, through the
operands of value nodes, names a value the start contract names (`rd[k]`). -/
def StartRead (rd : Slice Bool) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (i : Nat) : Prop :=
  i < ar.nodes.val.length ∧
    ∀ z, Relation.ReflTransGen (VKid ar) i z →
      ∀ k, ar.nodes.val[z]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val k) → rd.val[k.val]? = some true

/-- **START-NODES' read piece** (owner LV, under OPEN `START-NODES`): the preamble's state and
literals reach only old nodes whose `Val` leaves are values the start contract names
(`mark_readable` keeps every value `val_expr` builds on readable; `start_facts` reads them). -/
def StartReads (X : CutCtx World) (c : Nat) : Prop :=
  ∀ ar0 w0 w1 ar3 st env rd lits,
    StartRun X.f X.cert X.abi X.bifs c ar0 w0 w1 ar3 st env rd lits →
    BeamcProofs.CertCheck.LiveWalk.Cov (StartRead (alloc.vec.Vec.deref rd) ar3) ar3 st ∧
      BeamcProofs.CertCheck.LiveWalk.LitsRL (StartRead (alloc.vec.Vec.deref rd) ar3) ar3 lits

/-- An old node a start contract value names is no paired result. -/
theorem startRead_notPend {ar3 ar4 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {rd : Slice Bool} {br : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    {ps : certcheck_mach.path_check.P} (hbr : ps.bar_res = br)
    (hpr : certcheck_mach.path_check.paired_results ar3 f pc px rd = ok (some br, ar4))
    (nov : ar4.overflow = false) :
    ∀ i, StartRead rd ar3 i → ¬ BeamcProofs.CertCheck.PendPin.Pend ps i := by
  obtain ⟨g, fr⟩ := PairedVal.paired_results_fresh hpr
  rintro i ⟨hlt, hrd⟩ ⟨e, he, -, v, hv, rfl⟩
  rw [hbr] at he
  rcases fr e he v hv with ho | ⟨k, hk, hn⟩ | ⟨-, -, hge⟩
  · rw [nov] at ho; cases ho
  · have h3 : ar3.nodes.val[v.val]? = some ar3.nodes.val[v.val] := List.getElem?_eq_getElem hlt
    have h4 := BeamcProofs.CertCheck.AddSound.prefix_getElem? g.1 h3
    rw [hk] at h4
    exact hn (hrd _ .refl k (by rw [h3, ← h4]))
  · omega

/-- A pending result at the start is the leaf of a value the start contract does not name. -/
theorem pend_leaf {ar3 ar4 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {rd : Slice Bool} {br : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    {ps : certcheck_mach.path_check.P} (hbr : ps.bar_res = br)
    (hpr : certcheck_mach.path_check.paired_results ar3 f pc px rd = ok (some br, ar4))
    (nov : ar4.overflow = false) {y : Nat} (h : Pend ps y) :
    (∃ k : Std.U32, ar4.nodes.val[y]? = some (.Val k) ∧ rd.val[k.val]? ≠ some true) ∨
      ∃ j, ar4.nodes.val[y]? = some (.Fresh j) := by
  obtain ⟨-, fr⟩ := PairedVal.paired_results_fresh hpr
  obtain ⟨e, he, -, v, hv, rfl⟩ := h
  rw [hbr] at he
  rcases fr e he v hv with ho | ⟨k, hk, hn⟩ | ⟨j, hj, -⟩
  · rw [nov] at ho; cases ho
  · exact .inl ⟨k, hk, hn⟩
  · exact .inr ⟨j, hj⟩

/-! ## A node's value reads its `Val` leaves only -/

theorem absNode_op {n : BeamcCore.Opt.ssa_sym.sym.Node} {o a b : Nat}
    (h : absNode n = .op o a b) : ∃ o' x y, n = .Op o' x y ∧ (a = x.val ∨ a = y.val) ∧
      (b = x.val ∨ b = y.val) := by
  cases n with
  | Op o' x y =>
    simp only [absNode] at h
    split_ifs at h <;> simp only [BeamcProofs.SsaSym.Node.op.injEq] at h
    · exact ⟨o', x, y, rfl, .inr h.2.1.symm, .inl h.2.2.symm⟩
    · exact ⟨o', x, y, rfl, .inl h.2.1.symm, .inr h.2.2.symm⟩
  | _ => simp [absNode] at h

theorem absNode_val {n : BeamcCore.Opt.ssa_sym.sym.Node} {k : Nat}
    (h : absNode n = .val k) : ∃ k', n = .Val k' ∧ k'.val = k := by
  cases n with
  | Val k' => simp only [absNode, BeamcProofs.SsaSym.Node.val.injEq] at h; exact ⟨k', rfl, h⟩
  | Op o' a' b' => simp only [absNode] at h; split_ifs at h
  | _ => simp [absNode] at h

/-- **`denote` depends on the `Val` leaves below the node only.** -/
theorem denote_congr {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {E E' : Env}
    (hl : E'.literal = E.literal) (hf : E'.fresh = E.fresh) (hn : E'.names = E.names) :
    ∀ i, (∀ z, Relation.ReflTransGen (VKid ar) i z → ∀ k : Std.U32,
      ar.nodes.val[z]? = some (.Val k) → E'.val k.val = E.val k.val) →
      denote (absArena ar) E' i = denote (absArena ar) E i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro h
    have node : ∀ {m}, (absArena ar)[i]? = some m → ∃ n, ar.nodes.val[i]? = some n ∧ absNode n = m := by
      intro m hm
      simp only [absArena, List.getElem?_map] at hm
      cases hx : ar.nodes.val[i]? with
      | none => simp [hx] at hm
      | some n => exact ⟨n, rfl, by simpa [hx] using hm⟩
    rw [denote.eq_def, denote.eq_def]
    cases hg : (absArena ar)[i]? with
    | none => rfl
    | some m =>
      cases m with
      | val v =>
        obtain ⟨n, h1, h2⟩ := node hg
        obtain ⟨k', rfl, rfl⟩ := absNode_val h2
        exact h i .refl k' h1
      | litC n => show E'.literal n = E.literal n; rw [hl]
      | fresh k => show E'.fresh k = E.fresh k; rw [hf]
      | op o a b =>
        obtain ⟨n, h1, h2⟩ := node hg
        obtain ⟨o', x, y, rfl, hx, hy⟩ := absNode_op h2
        have ka : VKid ar i a := ⟨o', x, y, .inl h1, hx⟩
        have kb : VKid ar i b := ⟨o', x, y, .inl h1, hy⟩
        have ea : a < i → denote (absArena ar) E' a = denote (absArena ar) E a :=
          fun lt => ih _ lt fun z hz => h z (.head ka hz)
        have eb : b < i → denote (absArena ar) E' b = denote (absArena ar) E b :=
          fun lt => ih _ lt fun z hz => h z (.head kb hz)
        dsimp only
        by_cases la : a < i
        · rw [ite_eq_left la, ite_eq_left la, ea la, hn]
          by_cases lb : b < i
          · rw [eb lb]
          · simp only [ite_eq_right lb]
        · rw [ite_eq_right la, ite_eq_right la]
      | _ => rfl

/-! ## The prophecy put in at the start -/

open Classical in
/-- The source valuation with the pending results' returned values. -/
noncomputable def retEnv (pw : Rets) (ps : certcheck_mach.path_check.P)
    (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (Es : Env) : Env :=
  { Es with val := fun k => if ∃ y, Pend ps y ∧ ValAt ar y k then pw.val k else Es.val k }

open Classical in
/-- The walk's value map with the pending results' returned values, and no meaning for a node that is
not the start contract's. -/
noncomputable def retVn (pw : Rets) (ps : certcheck_mach.path_check.P)
    (ar3 ar : BeamcCore.Opt.ssa_sym.sym.Arena) (rd : Slice Bool)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)) (i : Nat) :
    Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal) :=
  if Pend ps i then
    match ar.nodes.val[i]? with
    | some (.Val k) => (pw.val k.val).map fun v => (valLane v, v)
    | _ => none
  else if StartRead rd ar3 i then vn i else none

/-- The map with the returned values keeps the lane tags. -/
theorem vnLane_ret {pw : Rets} {ps : certcheck_mach.path_check.P} {ar3 ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {rd : Slice Bool} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    (h : BeamcProofs.CertCheck.VnLane.VnLane vn) :
    BeamcProofs.CertCheck.VnLane.VnLane (retVn pw ps ar3 ar rd vn) := by
  intro i t v hi
  unfold retVn at hi
  split at hi
  · split at hi
    · obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.mp hi
      cases e; rfl
    · cases hi
  · split at hi
    · exact h i t v hi
    · cases hi

/-- The returned values are of their SSA values' types. -/
def RetsTyped (f : BeamcCore.Opt.ssa.SsaFunction) (pw : Rets) : Prop :=
  ∀ (k : Nat) t x, f.val_types.val[k]? = some t → pw.val k = some x → LaneValue t x

section
variable {ar3 ar4 : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
  {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt} {rd : Slice Bool}
  {br : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)} {ps : certcheck_mach.path_check.P}
  {pw : Rets} {Es : Env}

theorem retEnv_named (hbr : ps.bar_res = br)
    (hpr : certcheck_mach.path_check.paired_results ar3 f pc px rd = ok (some br, ar4))
    (nov : ar4.overflow = false) {k : Nat} (hk : rd.val[k]? = some true) :
    (retEnv pw ps ar4 Es).val k = Es.val k := by
  unfold retEnv
  simp only
  rw [ite_eq_right]
  rintro ⟨y, hy, v, hv, rfl⟩
  rcases pend_leaf hbr hpr nov hy with ⟨k', h1, h2⟩ | ⟨j, hj⟩
  · rw [hv] at h1
    cases h1
    exact h2 hk
  · rw [hv] at hj
    cases hj

theorem retEnv_typed (typed : RetsTyped f pw) (h : EnvTyped f Es) : EnvTyped f (retEnv pw ps ar4 Es) := by
  refine ⟨fun v t x ht hx => ?_, h.2⟩
  unfold retEnv at hx
  simp only at hx
  split at hx
  · exact typed v t x ht hx
  · exact h.1 v t x ht hx

/-- A start node's value is the same. -/
theorem retEnv_denote (hbr : ps.bar_res = br)
    (hpr : certcheck_mach.path_check.paired_results ar3 f pc px rd = ok (some br, ar4))
    (nov : ar4.overflow = false) {i : Nat} (h : StartRead rd ar3 i) :
    denote (absArena ar3) (retEnv pw ps ar4 Es) i = denote (absArena ar3) Es i :=
  denote_congr (E := Es) (E' := retEnv pw ps ar4 Es) rfl rfl rfl i fun z hz k hk => retEnv_named hbr hpr nov (h.2 z hz k hk)

theorem retVn_start (hbr : ps.bar_res = br)
    (hpr : certcheck_mach.path_check.paired_results ar3 f pc px rd = ok (some br, ar4))
    (nov : ar4.overflow = false) {vn} {i : Nat} (h : StartRead rd ar3 i) :
    retVn pw ps ar3 ar4 rd vn i = vn i := by
  unfold retVn
  rw [ite_eq_right (startRead_notPend hbr hpr nov i h), ite_eq_left h]

/-- The start's value map names nodes of its arena only. -/
theorem retVn_in (hbr : ps.bar_res = br)
    (hpr : certcheck_mach.path_check.paired_results ar3 f pc px rd = ok (some br, ar4))
    (nov : ar4.overflow = false) {vn} {i : Nat} {x} (h : retVn pw ps ar3 ar4 rd vn i = some x) :
    i < ar4.nodes.val.length := by
  unfold retVn at h
  by_cases hp : Pend ps i
  · rcases pend_leaf hbr hpr nov hp with ⟨k, h1, -⟩ | ⟨j, h1⟩
    · exact (List.getElem?_eq_some_iff.mp h1).1
    · exact (List.getElem?_eq_some_iff.mp h1).1
  · rw [ite_eq_right hp] at h
    by_cases hr : StartRead rd ar3 i
    · exact Nat.lt_of_lt_of_le hr.1 (PairedVal.paired_results_fresh hpr).1.1.length_le
    · rw [ite_eq_right hr] at h; cases h

/-- **`PendVal` at the start.** -/
theorem pendVal_ret (hbr : ps.bar_res = br)
    (hpr : certcheck_mach.path_check.paired_results ar3 f pc px rd = ok (some br, ar4))
    (nov : ar4.overflow = false) {vn} : PendVal pw ar4 ps (retVn pw ps ar3 ar4 rd vn) (retEnv pw ps ar4 Es) := by
  intro y hy
  rcases pend_leaf hbr hpr nov hy with ⟨k, h1, -⟩ | ⟨j, hj⟩
  · refine .inr ⟨k.val, ⟨k, h1, rfl⟩, ?_, ?_⟩
    · unfold retEnv
      simp only
      rw [ite_eq_left ⟨y, hy, k, h1, rfl⟩]
    · unfold retVn
      rw [ite_eq_left hy, h1]
  · exact .inl ⟨j, hj⟩

/-- **The two sides meet** (`ValLinkV`) with the returned values in, over any arena past the start's. -/
theorem valLink_ret (hbr : ps.bar_res = br)
    (hpr : certcheck_mach.path_check.paired_results ar3 f pc px rd = ok (some br, ar4))
    (nov : ar4.overflow = false) {arS : BeamcCore.Opt.ssa_sym.sym.Arena} {vn}
    (pre3 : ar3.nodes.val <+: arS.nodes.val) (pre4 : ar4.nodes.val <+: arS.nodes.val)
    (link : ∀ i t v, i < ar3.nodes.val.length → vn i = some (t, v) →
      denote (absArena ar3) Es i = some v) :
    ValLinkV arS arS (retVn pw ps ar3 ar4 rd vn) (retEnv pw ps ar4 Es) := by
  intro i t v _ hv
  by_cases hp : Pend ps i
  · rcases pend_leaf hbr hpr nov hp with ⟨k, h1, -⟩ | ⟨j, hj⟩
    · unfold retVn at hv
      rw [ite_eq_left hp, h1] at hv
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hv
      obtain ⟨x, hx, -, rfl⟩ := hv
      have hS : (absArena arS)[i]? = some (.val k.val) := by
        simp only [absArena, List.getElem?_map,
          BeamcProofs.CertCheck.AddSound.prefix_getElem? pre4 h1, Option.map_some, absNode]
      left
      rw [denote.eq_def, hS]
      show (retEnv pw ps ar4 Es).val k.val = some x
      unfold retEnv
      simp only
      rw [ite_eq_left ⟨i, hp, k, h1, rfl⟩, hx]
    · unfold retVn at hv
      rw [ite_eq_left hp, hj] at hv
      cases hv
  · unfold retVn at hv
    rw [ite_eq_right hp] at hv
    split at hv
    · rename_i hsr
      have hi : i < (absArena ar3).length := by simpa [absArena] using hsr.1
      have preA : absArena ar3 <+: absArena arS := by unfold absArena; exact pre3.map _
      left
      rw [BeamcProofs.SsaSym.denote_prefix _ preA i hi, retEnv_denote hbr hpr nov hsr]
      exact link i t v hsr.1 hv
    · cases hv

/-- A constant row's leaf is no `Val`, nor an operation. -/
theorem leaf_const {f' : BeamcCore.Opt.ssa.SsaFunction} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {v : BeamcCore.Opt.ssa.ValId} {n : BeamcProofs.SsaSym.Node}
    (hr : BeamcProofs.SsaSym.Ext.baseRecipe f' ins [] = .pure v (.leaf n)) :
    (∀ k, n ≠ .val k) ∧ ∀ o a b, n ≠ .op o a b := by
  cases ins <;> simp only [BeamcProofs.SsaSym.Ext.baseRecipe, BeamcProofs.SsaSym.Ext.boxT] at hr <;>
    (repeat' split at hr) <;> simp_all <;> (try (obtain ⟨-, rfl⟩ := hr; simp))

/-- The start's registers read the same through the changed valuation. -/
theorem envDenote_ret {ar : BeamcProofs.SsaSym.Arena} {q : certcheck_mach.path_check.P} {entry regs pos}
    (hbr : ps.bar_res = br)
    (hpr : certcheck_mach.path_check.paired_results ar3 f pc px rd = ok (some br, ar4))
    (nov : ar4.overflow = false) (hq : ∀ i ∈ q.env.val, i = ssa_sym.sym.NONE)
    (hrd : q.readable.val = rd.val) {f' : BeamcCore.Opt.ssa.SsaFunction}
    (h : EnvDenote ar Es f' entry q regs pos) : EnvDenote ar (retEnv pw ps ar4 Es) f' entry q regs pos := by
  have none : ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat),
      (envOf q)[v.val]? = some i → i = BeamcProofs.SsaSym.NONE := by
    intro v i hv
    unfold envOf at hv
    rw [List.getElem?_map] at hv
    cases hx : q.env.val[v.val]? with
    | none => simp [hx] at hv
    | some n =>
      simp only [hx, Option.map_some, Option.some.injEq] at hv
      rw [← hv, hq n (List.mem_of_getElem? hx)]
      exact BeamcProofs.SsaSym.Ext.none_val
  refine ⟨fun v i hv hne => absurd (none v i hv) hne, fun v hv hr => ?_, ?_,
    fun v i hv hne => absurd (none v i hv) hne, fun v i hv hne => absurd (none v i hv) hne⟩
  · rw [retEnv_named hbr hpr nov (by rw [← hrd]; exact hr)]
    exact h.2.1 v hv hr
  · intro blk ins v n hb hi hr hd
    rw [h.2.2.1 blk ins v n hb hi hr hd]
    -- a constant row's leaf is no `Val`
    have key : ∀ m : BeamcProofs.SsaSym.Node, (∀ k, m ≠ .val k) → (∀ o a b, m ≠ .op o a b) →
        denote [m] Es 0 = denote [m] (retEnv pw ps ar4 Es) 0 := by
      intro m hv ho
      rw [denote.eq_def, denote.eq_def]
      cases m with
      | val k => exact absurd rfl (hv k)
      | op o a b => exact absurd rfl (ho o a b)
      | _ => rfl
    exact key n (leaf_const hr).1 (leaf_const hr).2
end

end BeamcProofs.CertCheck.PendFreeStart

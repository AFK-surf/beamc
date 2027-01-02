import BeamcProofs.CertCheck.SegprodLand
import BeamcProofs.RouteB.Checker.EmptyWire

/-!
# The op of a silent step's call (EVENT-STEP, SRC-MOVE; P4)

A silent step of the walk (`Float`, `Stutter`, `Join`) is of a call at an op that falls through, or moves the frame
(`LandPrem.adv`), but in two cases (`silent_call`): a tail resolver's `Float` (`TailRes`), and the empty first step of a
call that collects (`LeadCall`). The other ops push `End`s only (`SegprodInner.one_op_ie`) and hand back a `Barrier`
(`callFunc_bar`, `callRt_bar`) or no step.

At a macro step (`k.2 = R.E k.1`) the empty first step is behind the walk (`EmptyArrive.lead_gone`), so there only the
tail resolver is left: `silent_op`, `PlainStay`'s premise `sil`.
-/

namespace BeamcProofs.RouteB.Checker.SilentOp

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutChecked (EmptyPos RunAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.JccSteps (call_shape kinds adds_clobbers)
open BeamcProofs.CertCheck.SegprodLand (AdvOp)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptyArrive
open BeamcProofs.RouteB.Checker.EmptyInner (pushed_step)
open BeamcProofs.RouteB.Checker.EmptyMoved
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.EmptyWire
open BeamcProofs.RouteB.Checker.EventTgt (kind_at rt_answer tailRes_of)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim

/-! ## What a `CallRt` hands back -/

section Bar
variable {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}

set_option maxHeartbeats 1000000 in
theorem prim_query_call_bar {pos : Usize} {s : I64} {row : mach_verify.linear.table.AdmittedPrim}
    {key : alloc.vec.Vec U64} {n : U32} {bo : Bool}
    {x : core.result.Result mach_verify.segprod.Op U16 × BeamcCore.Opt.ssa_sym.sym.Arena}
    (hx : mach_verify.segprod.prim_query_call p mf ar pos s row key n bo = ok x) : StepBar x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.prim_query_call at h
  repeat' (first
    | bar_leaf
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))

theorem rt_row_call_bar {pos : Usize} {s : I64} {sym : beamc_core.mach.RtSym}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : mach_verify.segprod.rt_row_call p mf sigs ar pos s sym = ok x) : StepBar x.1 := by
  obtain ⟨r, p', ar'⟩ := x
  intro k ws hr
  dsimp only at hr
  subst hr
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := BeamcProofs.RouteB.E2.rt_row_call_ok h
  rcases h with ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩⟩ |
    ⟨_, _, h⟩
  · cases h
    exact ⟨_, _, _, _, rfl⟩
  · exact prim_query_call_bar h k ws rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, h⟩ :=
      BeamcProofs.RouteB.E2.arith_call_ok h
    cases h
    exact ⟨_, _, _, _, rfl⟩

set_option maxHeartbeats 3000000 in
/-- **What a `CallRt` hands back is a `Barrier`**, but at a collection. -/
theorem callRt_bar {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {sym : beamc_core.mach.RtSym} {n : U32} (hy : sym ≠ .Yield)
    (hg : sym ≠ .GcAlloc)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt sym n) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : StepBar r := by
  unfold mach_verify.segprod.one_op at h
  cases sym with
  | Yield => exact absurd rfl hy
  | GcAlloc => exact absurd rfl hg
  | BsStartMatch | BsMatch =>
    obtain ⟨⟨_, _⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, -⟩ := e
    intro k ws hr
    have step : ∀ {mf : BeamcCore.Mach.mach.PhysMachFunction} {p : mach_verify.segprod.Prod}
        {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {collects : Bool}
        {r : core.result.Result mach_verify.segprod.Op U16},
        mach_verify.segprod.bs_call p mf ar pos s op collects = ok (r, ar') →
        r = .Ok (.Step k ws) → ∃ op imm args roots, k = .Barrier op imm args roots := by
      intro mf p ar ar' pos s op collects r hx hr
      have body : ∀ {r}, (do
        let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 1#usize
        let (ms, ar1) ← mach_verify.segprod.reg p ar i s
        if collects then do
          let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 2#usize
          let o ← mach_verify.segprod.const_before mf pos i1
          match o with
          | none => ok (core.result.Result.Err mach_verify.segprod.ERR_CALLRT, ar1)
          | some c1 => do
            let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 4#usize
            let o1 ← mach_verify.segprod.const_before mf pos i2
            match o1 with
            | none => ok (core.result.Result.Err mach_verify.segprod.ERR_CALLRT, ar1)
            | some f => do
              let imm ← alloc.vec.Vec.push (alloc.vec.Vec.new U64) c1
              let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 3#usize
              let o2 ← mach_verify.segprod.const_before mf pos i3
              let (ar2, imm1, args) ←
                match o2 with
                | none => do
                  let (i4, ar3) ← mach_verify.segprod.reg p ar1 i3 s
                  let args1 ← alloc.vec.Vec.push (alloc.vec.Vec.new U32) i4
                  ok (ar3, imm, args1)
                | some bits => do
                  let imm2 ← alloc.vec.Vec.push imm bits
                  ok (ar1, imm2, alloc.vec.Vec.new U32)
              let imm2 ← alloc.vec.Vec.push imm1 f
              let args1 ← alloc.vec.Vec.push args ms
              let cret ← lift (UScalar.cast .U32 p.ri.cret)
              let s1 ← lift (Array.to_slice (Array.make 1#usize [cret]))
              let (ws1, ar3) ← mach_verify.segprod.call_clobbers p ar2 s1
              if collects then do
                let (roots, ar4) ← mach_verify.segprod.call_roots p mf ar3 pos s
                ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
                  (opt_verify.seg.StepKind.Barrier op imm2 args1 roots) ws1), ar4)
              else
                ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
                  (opt_verify.seg.StepKind.Barrier op imm2 args1
                    (alloc.vec.Vec.new opt_verify.seg.Loc)) ws1), ar3)
        else do
          let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 2#usize
          let (i2, ar2) ← mach_verify.segprod.reg p ar1 i1 s
          let args ← alloc.vec.Vec.push (alloc.vec.Vec.new U32) i2
          let args1 ← alloc.vec.Vec.push args ms
          let cret ← lift (UScalar.cast .U32 p.ri.cret)
          let s1 ← lift (Array.to_slice (Array.make 1#usize [cret]))
          let (ws1, ar3) ← mach_verify.segprod.call_clobbers p ar2 s1
          if collects then do
            let (roots, ar4) ← mach_verify.segprod.call_roots p mf ar3 pos s
            ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
              (opt_verify.seg.StepKind.Barrier op (alloc.vec.Vec.new U64) args1 roots) ws1), ar4)
          else
            ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
              (opt_verify.seg.StepKind.Barrier op (alloc.vec.Vec.new U64) args1
                (alloc.vec.Vec.new opt_verify.seg.Loc)) ws1), ar3)) = ok (r, ar') →
          r = .Ok (.Step k ws) → ∃ op imm args roots, k = .Barrier op imm args roots := by
        intro r hb hst
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases collects
        · simp only [Bool.false_eq_true, ↓reduceIte] at hb
          obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'
          cases (e'.1.trans hst); exact ⟨_, _, _, _, rfl⟩
        · simp only [↓reduceIte] at hb
          obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨o, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          cases o with
          | none => have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'; cases (e'.1.trans hst)
          | some c1 =>
            obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨o1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            cases o1 with
            | none => have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'; cases (e'.1.trans hst)
            | some f =>
              obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'
              cases (e'.1.trans hst); exact ⟨_, _, _, _, rfl⟩
      unfold mach_verify.segprod.bs_call at hx
      split at hx
      · split at hx
        · have e' := Result.ok_injective hx; simp only [Prod.mk.injEq] at e'; cases (e'.1.trans hr)
        · exact body hx hr
      · exact body hx hr
    exact step h1 hr
  | _ =>
    try simp only at h
    repeat' (first
      | bar_leaf
      | (rw [bind_eq_ok] at h
         obtain ⟨x, hx, h2⟩ := h
         (first
           | (have hso := rt_row_call_bar hx)
           | (have hso := apply_mfa_tail_bar hx)
           | (have hso := apply_mfa_call_bar hx)
           | skip)
         (try simp only [uncurry_eq] at h2)
         (try simp only at h2)
         have h := h2
         clear h2)
      | (split at h <;> try subst_vars)
      | (simp only [uncurry_eq] at h)
      | (simp only at h)
      | (dsimp only at h))

end Bar

/-! ## The call of a silent step -/

/-- The kinds the walk goes over with no event (`CovIter.iter_run_kind`). -/
def Sil : opt_verify.seg.StepKind → Prop
  | .Float => True
  | .Stutter => True
  | .Join => True
  | _ => False

theorem sil_of_skel {k k' : opt_verify.seg.StepKind} (h : skel k = skel k') (s : Sil k') : Sil k := by
  have e : ∀ x, Sil (skel x) = Sil x := fun x => by cases x <;> rfl
  rw [← e, h, e]
  exact s

theorem StepBar.not_sil {r : core.result.Result mach_verify.segprod.Op U16} (h : StepBar r) :
    ∀ k ws, r = .Ok (.Step k ws) → ¬ Sil k := by
  intro k ws hr s
  obtain ⟨_, _, _, _, rfl⟩ := h k ws hr
  exact s

section Producer
variable {W : SegCalls} {ci : Usize} {steps : List SymStep} {c : Call W.mf W.sigs W.atoms}
  (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) {j : Nat} {a : SymStep}
  (ha : steps[j]? = some a) (hk : Sil a.kind) (hc : W.C ci j = some c)
include I ha hk hc

/-- A silent step is none of a call that pushes `End`s only and hands back no silent step. -/
theorem no_silent (np : ¬ PairOp c.op) (hs : ∀ k ws, c.r = .Ok (.Step k ws) → ¬ Sil k) : False := by
  obtain ⟨c1, h1, o, -⟩ := I.get j a ha
  rw [hc] at h1
  cases h1
  cases o with
  | stepped hr _ same _ => exact hs _ _ hr (sil_of_skel same.1 hk)
  | @inCall lo b hb same _ =>
    have h := sil_of_skel same.1 hk
    rw [isEnd_skel ((one_op_ie np c.eq).new j b lo hb).2] at h
    exact h

/-- A collection's silent step is its first: the call pushed one step, and hands back its `Gc`. -/
theorem collect_first {sp : U32} {roots lv : alloc.vec.Vec opt_verify.seg.Loc} {room : U32}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step (.Gc sp roots lv room) ws))
    (hp : ∃ keep, mach_verify.segprod.push_rt_clobbers c.pB c.first c.prev keep =
      ok (.Ok (), c.pA, c.first', c.prev')) : j = c.pB.steps.val.length := by
  obtain ⟨keep, hp⟩ := hp
  obtain ⟨c1, h1, o, -⟩ := I.get j a ha
  rw [hc] at h1
  cases h1
  cases o with
  | stepped hr' _ same _ =>
    rw [hr] at hr'
    cases hr'
    have h := sil_of_skel same.1 hk
    exact False.elim h
  | @inCall lo b hb _ _ =>
    have hlt := (List.getElem?_eq_some_iff.mp hb).1
    rcases adds_clobbers hp with ⟨n, -⟩ | ⟨-, ad⟩
    · exact absurd rfl (n ())
    · have := ad.length
      simp only [List.length_cons, List.length_nil] at this
      omega

/-- A `Jcc`'s silent step is its cold stub's `Float`, the call's first step. -/
theorem jcc_first {cond : beamc_core.mach.Cond} {l : U32} (hop : c.op = .Jcc cond l) :
    LeadCall c ∧ j = c.pB.steps.val.length := by
  obtain ⟨lo, b, hb, same⟩ := pushed_step I (jcc_noStep hop) ha hc
  have hsb := sil_of_skel same.1 hk
  have at_ : ∀ {L : List opt_verify.seg.StepKind}, kinds c.pA = kinds c.pB ++ L →
      ∃ (m : Nat) (k : opt_verify.seg.StepKind), j = c.pB.steps.val.length + m ∧ L[m]? = some k ∧ Sil k := by
    intro L k1
    obtain ⟨m, hj, hm⟩ := kind_at lo hb k1
    exact ⟨m, _, hj, hm, hsb⟩
  -- a branch's steps are none of them silent
  have none_ : ∀ {L : List opt_verify.seg.StepKind}, kinds c.pA = kinds c.pB ++ L → (∀ k ∈ L, ¬ Sil k) → False := by
    intro L k1 h
    obtain ⟨m, k, -, hm, s⟩ := at_ k1
    exact h k (List.mem_of_getElem? hm) s
  -- a stub's only silent step is the first
  have first_ : ∀ {k0 : opt_verify.seg.StepKind} {L : List opt_verify.seg.StepKind},
      kinds c.pA = kinds c.pB ++ k0 :: L → (∀ k ∈ L, ¬ Sil k) → j = c.pB.steps.val.length := fun k1 h => by
    obtain ⟨m, k, hj, hm, s⟩ := at_ k1
    cases m with
    | zero => exact hj
    | succ m =>
      rw [List.getElem?_cons_succ] at hm
      exact absurd s (h k (List.mem_of_getElem? hm))
  obtain ⟨o, hst⟩ := jcc_stub c hop
    (Nat.lt_of_le_of_lt lo (List.getElem?_eq_some_iff.mp hb).1)
  rcases call_shape c hop with ⟨-, -, h3, h4⟩ |
    ⟨-, l', ks, ⟨_, _, ⟨k1, -⟩, -⟩, ⟨-, -, _, _, _, rfl⟩ | ⟨sb, hs, -, _, _, _, _, rfl⟩⟩
  · cases o with
    | none =>
      obtain ⟨ks, k1, rfl | ⟨_, _, _, rfl⟩⟩ := h4 hst
      · exact (none_ k1 (by simp)).elim
      · exact (none_ k1 (by simp [Sil])).elim
    | some sb =>
      refine ⟨.inr (.inr (.inr ⟨cond, l, sb, hop, hst⟩)), ?_⟩
      obtain ⟨ks, k1, ⟨_, _, _, _, rfl⟩ | ⟨-, rfl | rfl⟩⟩ := h3 ⟨sb, hst⟩
      · exact first_ k1 (by simp [Sil])
      · exact (none_ k1 (by simp)).elim
      · exact first_ k1 (by simp)
  · exact (none_ k1 (by simp [Sil])).elim
  · refine ⟨.inr (.inr (.inr ⟨cond, l, sb, hop, hs⟩)), ?_⟩
    rw [List.cons_append] at k1
    exact first_ k1 (by simp [Sil])

/-- **The call of a silent step** is at an op that falls through or moves the frame, or the step is the empty first one
of a call that collects, or a tail resolver's. -/
theorem silent_call (ne : NoErr (W.C ci)) (nt : ¬ TailRes W c) :
    ((∀ f, c.op ≠ .FrameEnter f) → (∀ f, c.op ≠ .FrameExit f) → AdvOp c.op = true) ∨
      (LeadCall c ∧ j = c.pB.steps.val.length) := by
  have nE : a.kind ≠ .End := fun h => by
    rw [h] at hk
    exact hk
  have e := c.eq
  -- the call was not refused
  have ans : ∀ (ops : (∃ sym k, c.op = .CallRt sym k ∧ sym ≠ .Raise) ∨ ∃ n, c.op = .GrowStack n),
      ∃ o, c.r = .Ok o := fun ops => by
    rcases rt_answer hc ne (ops.imp_right .inl) with ⟨kind, ws, hr⟩ | ⟨hr, -⟩ <;> exact ⟨_, hr⟩
  have hs := no_silent I ha hk hc
  have first_ := @collect_first _ _ _ _ I _ _ ha hk hc
  have jcc_ := @jcc_first _ _ _ _ I _ _ ha hk hc
  have jump_ := jump_end I ne ha hc
  have np : ∀ {op}, c.op = op → ¬ PairOp op → ¬ PairOp c.op := fun h n => by rw [h]; exact n
  cases hop : c.op with
  | FrameEnter f => exact .inl fun h _ => absurd rfl (h f)
  | FrameExit f => exact .inl fun _ h => absurd rfl (h f)
  | Jmp l => exact (nE (jump_ (.inl ⟨l, hop⟩))).elim
  | TailJmpFunc g => exact (nE (jump_ (.inr (.inl ⟨g, hop⟩)))).elim
  | TailJmpInd r => exact (nE (jump_ (.inr (.inr ⟨r, hop⟩)))).elim
  | Ret =>
    refine (hs (np hop (by simp [PairOp])) fun k ws hr => ?_).elim
    rw [hr, hop] at e
    cases (BeamcProofs.RouteB.E2.one_op_ret e).1
  | Trap =>
    refine (hs (np hop (by simp [PairOp])) fun k ws hr => ?_).elim
    rw [hr, hop] at e
    cases (BeamcProofs.RouteB.E2.one_op_trap e).1
  | CallInd r n =>
    refine (hs (np hop (by simp [PairOp])) fun k ws hr => ?_).elim
    rw [hr, hop] at e
    rcases call_ind_cases (BeamcProofs.RouteB.E2.one_op_callInd e).2.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
  | Jcc cond l => exact .inr (jcc_ hop)
  | GrowStack n =>
    obtain ⟨o, hr⟩ := ans (.inr ⟨n, hop⟩)
    rw [hr, hop] at e
    obtain ⟨⟨roots, ho⟩, hp⟩ := BeamcProofs.RouteB.E2.one_op_growStack_pair e
    subst ho
    exact .inr ⟨.inl ⟨n, hop⟩, first_ hr hp⟩
  | CallFunc f n =>
    rcases rt_answer hc ne (.inr (.inr ⟨f, n, hop⟩)) with ⟨kind, ws, hr⟩ | ⟨hr, ho⟩
    · exfalso
      rw [hop] at e
      have hlen := one_op_len_CallFunc e _ hr (fun h => by cases h)
      obtain ⟨c1, h1, o, -⟩ := I.get j a ha
      rw [hc] at h1
      cases h1
      cases o with
      | stepped hr' _ same _ => exact StepBar.not_sil (callFunc_bar e) _ _ hr' (sil_of_skel same.1 hk)
      | @inCall lo b hb _ _ =>
        have hlt := (List.getElem?_eq_some_iff.mp hb).1
        rw [hlen] at hlt
        omega
    · exact (nt (tailRes_of hr ho)).elim
  | CallRt sym n =>
    by_cases hy : sym = .Yield
    · subst hy
      obtain ⟨o, hr⟩ := ans (.inl ⟨_, n, hop, fun h => by cases h⟩)
      rw [hr, hop] at e
      obtain ⟨⟨roots, ho⟩, hp⟩ := BeamcProofs.RouteB.E2.one_op_yield_pair e
      subst ho
      exact .inr ⟨.inr (.inl ⟨n, hop⟩), first_ hr hp⟩
    by_cases hg : sym = .GcAlloc
    · subst hg
      obtain ⟨o, hr⟩ := ans (.inl ⟨_, n, hop, fun h => by cases h⟩)
      rw [hr, hop] at e
      obtain ⟨⟨roots, ho⟩, hp⟩ := BeamcProofs.RouteB.E2.one_op_gcAlloc_pair e
      subst ho
      exact .inr ⟨.inr (.inr (.inl ⟨n, hop⟩)), first_ hr hp⟩
    by_cases hm : sym = .ApplyMfa
    · subst hm
      rcases rt_answer hc ne (.inl ⟨_, n, hop, nofun⟩) with ⟨kind, ws, hr⟩ | ⟨hr, ho⟩
      · exfalso
        rw [hr, hop] at e
        obtain ⟨-, -, hp, -, args, roots, ho⟩ := one_op_applyMfa_step e
        cases ho
        have hlen : c.pA.steps = c.pB.steps := by rw [hp]
        obtain ⟨c1, h1, o, -⟩ := I.get j a ha
        rw [hc] at h1
        cases h1
        cases o with
        | stepped hr' _ same _ =>
          exact StepBar.not_sil (r := c.r) (fun _ _ h => by rw [hr] at h; cases h; exact ⟨_, _, _, _, rfl⟩) _ _ hr'
            (sil_of_skel same.1 hk)
        | @inCall lo b hb _ _ =>
          have hlt := (List.getElem?_eq_some_iff.mp hb).1
          rw [hlen] at hlt
          omega
      · exact (nt (tailRes_of hr ho)).elim
    by_cases hf : sym = .ApplyFun
    · subst hf
      rcases rt_answer hc ne (.inl ⟨_, n, hop, nofun⟩) with ⟨kind, ws, hr⟩ | ⟨hr, ho⟩
      · exfalso
        rw [hr, hop] at e
        obtain ⟨-, -, hp, -, args, roots, ho⟩ := one_op_applyFun_step e
        cases ho
        have hlen : c.pA.steps = c.pB.steps := by rw [hp]
        obtain ⟨c1, h1, o, -⟩ := I.get j a ha
        rw [hc] at h1
        cases h1
        cases o with
        | stepped hr' _ same _ =>
          exact StepBar.not_sil (r := c.r) (fun _ _ h => by rw [hr] at h; cases h; exact ⟨_, _, _, _, rfl⟩) _ _ hr'
            (sil_of_skel same.1 hk)
        | @inCall lo b hb _ _ =>
          have hlt := (List.getElem?_eq_some_iff.mp hb).1
          rw [hlen] at hlt
          omega
      · exact (nt (tailRes_of hr ho)).elim
    rw [hop] at e
    exact (hs (np hop (by simp [PairOp, hy, hg, hm, hf])) (StepBar.not_sil (callRt_bar hy hg e))).elim
  | _ => exact .inl fun _ _ => rfl

end Producer

/-! ## At a macro step -/

variable {World : Type}

/-- **At a macro step the op of a silent step's call falls through or moves the frame**, but at a tail resolver's:
`PlainStay.plain_stay`'s premise `sil` (`SilOp`, `LandPrem.adv`). `run`: the first part of its `mac`. -/
theorem silent_op {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi} (hRB : R.B = B P R.T.st)
    (hC : R.Cut = CutAt P R.T.st) (hE : R.E = E P R.T.st R.T.len) (h0 : (R.T.st 0).frames = [])
    (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (F : FnFacts P g) (T : TableOf P g) (E0 : EntryLabel P g) {k k' : Nat × Nat}
    {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') {eC : Nat → BitVec 64} {pin : EntryPin}
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {c : Nat} {π π' : Nat → Nat} {i : Nat} {σs : State World}
    (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k)
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin cm ma pw (P.W g) c π i σs (R.T.st k.1))
    (same : ∀ j < i, π' j = π j) (run : k.2 = R.E k.1 → BranchRun P R.T.st k.1) :
    k.2 = R.E k.1 → ∀ pi ci ar0 w0 tr, RunAt (P.X g) c π' i pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length) y psT lits y' cl,
      TgtAt (P.X g) pi ci ar0 w0 i y psT lits → Iter (P.X g).segs.val[ci.val]
        (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y y' → y'.2.2.2.2 = true →
      (P.W g).C ci y.2.2.1.step.val = some cl → ¬ TailRes (P.W g) cl →
      (∀ f, cl.op ≠ .FrameEnter f) → (∀ f, cl.op ≠ .FrameExit f) → AdvOp cl.op = true := by
  intro he pi ci ar0 w0 tr hr hpc hs y psT lits y' cl hT hi hy' hc nt
  have run := run he
  have I := T.inv ci hs
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨hcc, hA, ht, hlt', hch⟩ := hr
  have hp : InvPath (P.X g) c π i pi ci ar0 w0 tr :=
    ⟨hcc, hA, ht, by omega, fun j hj => (hch j (by omega)).trans (same j hj)⟩
  obtain ⟨stp, hstp⟩ : ∃ stp, (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some stp :=
    ⟨_, List.getElem?_eq_getElem (I.lt hc)⟩
  have hk : Sil stp.kind := by
    rcases y with ⟨ar, st, cur, ev, r⟩
    rcases y' with ⟨ar', st', cur', ev', r'⟩
    simp only at hy hy'
    subst hy hy'
    rcases BeamcProofs.CertCheck.CovIter.iter_run_kind _ _ _ hi hstp with h | h | h <;> (rw [h]; exact trivial)
  rcases silent_call I hstp hk hc (T.noErr ci hs) nt with h | ⟨lc, hfst⟩
  · exact h
  exfalso
  -- the walk is past the call's empty first step
  obtain ⟨fa, vu⟩ := facts_at hA ht (by omega) hT hy
  have tpc : TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ :=
      hI pi ci ar0 w0 tr hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 y psT lits hT fa vu hy
    exact h
  obtain ⟨ch, hstep⟩ : ∃ ch, tr[i]? = some (y.2.2.1.step.val, ch) := by
    rcases step_of_trace hT ht hy with h | h
    · exact h
    · have := I.lt hc
      have := I.cap
      omega
  obtain ⟨k, e⟩ := k
  obtain ⟨k', e'⟩ := k'
  rcases hop with ⟨h, -⟩ | ⟨-, -, hlt, hB, nB, hlen, -⟩
  · exact absurd he (Nat.ne_of_lt h)
  have hin : InLen R.T.len k' := fun n h => by
    have h1 : k < k' := hlt
    have := hlen (k' - 1) (by show k' - 1 < k'; omega) n h
    omega
  have ep' : EmptyPos (P.X g) (P.W g) (CutAt P R.T.st) c π i (k, E P R.T.st R.T.len k) := by
    have h1 : e = E P R.T.st R.T.len k := by rw [← hE]; exact he
    rw [← hC, ← h1]
    exact ep
  rw [hRB] at hB nB
  exact lead_gone (τ := trajOf R) h0 hz thunk T (cutLabels_of F E0) hlt hin hB nB run F.func tpc hc lc
    (fun a b => ((ep' pi ci ar0 w0 tr hp _ ch cl hstep hc).2 a b).1) hfst

end BeamcProofs.RouteB.Checker.SilentOp

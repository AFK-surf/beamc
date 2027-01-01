import BeamcProofs.CertCheck.BranchFactsOf
import BeamcProofs.CertCheck.CtxSlotsSub
import BeamcProofs.CertCheck.GcTgtOf
import BeamcProofs.CertCheck.InArenaWalk
import BeamcProofs.CertCheck.OpenSide
import BeamcProofs.CertCheck.StartUnboxed

/-!
# GC-TGT: the checker's half at a collection step of an accepted path (LV)

`gcTgt_of_site` asks for the walk's facts and, at each valuation, for the collection's site. `gcTgt_walk` proves the
former from the accepted path, and gives the latter's proof what the checker knows of the roots:

* `termLane_of_out`: a register or slot the collection keeps as a root holds a `Term` value (`TermVal`: `is_term_value`
  accepted it), whose meaning is of the `Term` lane (`termVal_lane`: the source walk's arena is typed);
* `unbVal_lane` (UNBOXED-LANE at the collected base): a value node marked unboxed is not of that lane;
* `rootsOk_tree`: `check_segment` accepts a root slot only at a machine tree.

Named premises of `gcTgt_walk`: `s8` (the producer's root slots are 8 bytes wide), `chk` (`check_segment` accepted the
segment in an arena the walk extends), and the machine's half: `memOpen` and `mach`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.GcTgtWalk

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.AddSound (prefix_getElem?)
open BeamcProofs.CertCheck.ApplyGc (TermVal ubS)
open BeamcProofs.CertCheck.ApplyGcSpec (GcOut)
open BeamcProofs.CertCheck.Coh (Coh Good wArena_prefix)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.EvalStable (MachTree)
open BeamcProofs.CertCheck.Extend (NoNewVal)
open BeamcProofs.CertCheck.GcMachProd (GcSite)
open BeamcProofs.CertCheck.HeapZoneOf (TermLane)
open BeamcProofs.CertCheck.VnLane (VnLane)
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.CertCheck.WalkGcStep (HeapPrem Slots8)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.SsaSym (Env EnvTyped TypedOps denote laneOf opSig)
open BeamcProofs.SsaSym.Ext (absArena absNode)
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine

variable {World : Type}

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

/-! ## Term values -/

/-- The two sides of an `if` with a known value. -/
theorem ite_cases {α : Type} {c : Prop} [Decidable c] {a b v : α} (h : (if c then a else b) = v) :
    (c ∧ a = v) ∨ (¬ c ∧ b = v) := by
  by_cases hc : c
  · exact .inl ⟨hc, by rw [← h, if_pos hc]⟩
  · exact .inr ⟨hc, by rw [← h, if_neg hc]⟩

/-- **A code whose result `term_result_op` takes for a term has a `Term` result.** -/
theorem termOp_sig {op : U16} (h : certcheck_mach.term_result_op op = ok true) :
    (opSig op.val).map (·.2) = some BeamcCore.Opt.ssa.ValType.Term := by
  have key : op.val = 1 ∨ op.val = 2 ∨ op.val = 13 ∨ op.val = 7 ∨ op.val = 8 ∨ op.val = 9 ∨ op.val = 14 ∨
      op.val = 15 ∨ op.val = 17 ∨ op.val = 22 ∨ op.val = 30 := by
    unfold certcheck_mach.term_result_op at h
    simp only [ssa_sym.ssa.OP_ADD_TERM, ssa_sym.ssa.OP_SUB_TERM, ssa_sym.ssa.OP_MUL_TERM, ssa_sym.ssa.OP_TUPLE_GET,
      ssa_sym.ssa.OP_CONS_HEAD, ssa_sym.ssa.OP_CONS_TAIL, ssa_sym.ssa.OP_MAKE_TUPLE, ssa_sym.ssa.OP_MAKE_CONS,
      ssa_sym.ssa.OP_BOX_I64, ssa_sym.ssa.OP_FLOAT_BOX, ssa_sym.ssa.OP_BOX_BOOL] at h
    repeat' (replace h := ite_cases h; rcases h with ⟨e, h⟩ | ⟨_, h⟩)
    all_goals first
      | (subst e; decide)
      | (subst e; simp; done)
      | (have e : op = 30#u16 := by simpa using h
         subst e
         first | decide | simp)
  rcases key with e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> simp [opSig]

/-- **A term value has a `Term` meaning**: its node is a constant term, a code with a `Term` result, or a base of
`st.terms`, a `Term`-typed value's leaf. -/
theorem termVal_lane {f : BeamcCore.Opt.ssa.SsaFunction} {ar arS : Arena} {Es : Env} {T : List U32}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} (envT : EnvTyped f Es) (typed : TypedOps f (absArena arS))
    (link : ValLinkV arS arS vn Es) (lane : VnLane vn) (pre : ar.nodes.val <+: arS.nodes.val)
    (leaf : ∀ b ∈ T, (∃ u, ar.nodes.val[b.val]? = some (.Val u) ∧ f.val_types.val[u.val]? = some .Term) ∨
      WordNode ar b.val)
    {x : U32} (h : TermVal ar T x) {l : BeamcCore.Opt.ssa.ValType} {v : FullVal} (hvn : vn x.val = some (l, v))
    (notDead : ¬ BeamcProofs.RouteB.Cut.Word.DeadRaw arS Es x.val l v) :
    l = .Term := by
  obtain ⟨n, hn, h⟩ := h
  have hS := prefix_getElem? pre hn
  have hd := (link x.val l v (List.getElem?_eq_some_iff.mp hS).1 hvn).resolve_right notDead
  have ha : (absArena arS)[x.val]? = some (absNode n) := by
    simp only [absArena, List.getElem?_map, hS, Option.map_some]
  have hl : laneOf f (absArena arS) x.val = some .Term := by
    unfold laneOf
    rw [ha]
    cases n
    case Val u =>
      rcases leaf x h with ⟨u', hu, ty⟩ | ⟨k, hk⟩ | ⟨a, e, hk⟩
      · rw [hn] at hu
        cases hu
        exact ty
      · rw [hn] at hk
        cases hk
      · rw [hn] at hk
        cases hk
    case Op op a b =>
      have sg := termOp_sig h
      by_cases e : op.val = 14
      · have e' : absNode (.Op op a b) = .op 14 b.val a.val := by simp only [absNode, if_pos e]
        rw [e']
        rw [e] at sg
        exact sg
      · have e' : absNode (.Op op a b) = .op op.val a.val b.val := by simp only [absNode, if_neg e]
        rw [e']
        exact sg
    all_goals first | rfl | exact False.elim h
  exact (lane _ _ _ hvn).trans (BeamcProofs.SsaSym.denote_laneValue envT typed _ _ _ hl hd).1

/-- **A term value is a node of the arena before**, where no value node was added since. -/
theorem termVal_back {A ar3 ar : Arena} {T : List U32} {x : U32} (nnv : NoNewVal (wArena A) (wArena ar))
    (p1 : A.nodes.val <+: ar3.nodes.val) (p2 : ar3.nodes.val <+: ar.nodes.val) (h : TermVal ar3 T x) :
    TermVal A T x := by
  obtain ⟨n, hn, h⟩ := h
  have hN := prefix_getElem? p2 hn
  have hv : ∃ w, (wArena ar)[x.val]? = some w ∧ isValueNode w = true := by
    cases n <;> first
      | exact False.elim h
      | exact ⟨_, BeamcProofs.CertCheck.Rebuild.w_plain hN rfl, rfl⟩
  have hlt : x.val < A.nodes.val.length := by
    by_contra hge
    obtain ⟨w, hw, hv⟩ := hv
    have := nnv x.val w (by simpa [wArena] using Nat.le_of_not_lt hge) hw
    rw [this] at hv
    cases hv
  refine ⟨n, ?_, h⟩
  obtain ⟨t, ht⟩ := p1
  rw [← ht, List.getElem?_append_left hlt] at hn
  exact hn

/-- **`TermLane` of the collected state**, when every term value has a `Term` meaning: a root register or slot keeps a
term value; what the collection keeps otherwise is no value node. -/
theorem termLane_of_out {R : Reads} {lits : certcheck_word.Lits} {ar ar1 ar2 arF : Arena}
    {st st1 st2 stF : certcheck_mach.MState} {roots kept saved : Slice opt_verify.seg.Loc} {room : U32} {en : Bool}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    (out : GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF) (no2 : ar2.overflow = false)
    (term : ∀ x, TermVal ar2 st1.terms.val x → ((wArena ar2)[x.val]?.any isValueNode) = true →
      ∀ t v, vn x.val = some (t, v) → t = .Term) :
    TermLane ar2 roots st2.regs.val st2.mem.val vn := by
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, rfl, -, -, -, -, hcar, g12, hlen, hreg, -⟩ := out
  have no1 := BeamcProofs.CertCheck.WalkGcStep.no_back g12.2.1 no2
  -- a node that is no value node
  have nov : ∀ {i : Nat} {w : WNode} {G : Prop}, (wArena ar2)[i]? = some w → isValueNode w = false →
      ((wArena ar2)[i]?.any isValueNode) = true → G := by
    intro i w G hw h0 hv
    rw [hw, Option.any_some, h0] at hv
    cases hv
  refine ⟨fun e he hr hv t x hx => ?_, fun e he hv t x hx => ?_⟩
  · obtain ⟨e0, -, -, ⟨-, hk⟩ | hf⟩ := BeamcProofs.CertCheck.WalkGcStep.regOK_of_mem hlen hreg he
    · rcases hk with ⟨k, hk, -⟩ | ⟨-, _, -, -, ht⟩ | ⟨-, c, hc, -⟩ | ⟨-, hn, -⟩
      · exact nov hk rfl hv
      · exact term _ ht hv t x hx
      · exact nov hc rfl hv
      · exact absurd (Result.ok_injective (hn.symm.trans hr)) (by decide)
    · obtain ⟨-, k, hk⟩ := hf no2
      exact nov (BeamcProofs.CertCheck.Rebuild.w_plain hk rfl) rfl hv
  · rcases hcar e he with ⟨-, -, -, ad, -, -, w, -, -, ht⟩ | ⟨-, -, ⟨r, -, -, hn⟩, -⟩ | ⟨-, -, -, -, -, -, -, hvs⟩ | ⟨-, -, -, -, hfr⟩
    · exact term _ (ht.mono g12.1) hv t x hx
    · exact nov (prefix_getElem? (wArena_prefix g12.1) (hn no1)) rfl hv
    · rcases hvs no1 with ⟨-, htv⟩ | ⟨hst, hnf⟩
      · exact term _ (htv.mono g12.1) hv t x hx
      · obtain ⟨w, hw, -⟩ := hst _ .refl
        have hnv : isValueNode w = false := by rw [hw] at hnf; simpa using hnf
        exact nov (prefix_getElem? (wArena_prefix g12.1) hw) hnv hv
    · obtain ⟨-, -, f, hf⟩ := hfr no2
      exact nov (BeamcProofs.CertCheck.Rebuild.w_plain hf rfl) rfl hv

/-- **The arenas and the kept tables along a collection.** -/
theorem gcOut_mid {R : Reads} {lits : certcheck_word.Lits} {ar ar1 ar2 arF : Arena}
    {st st1 st2 stF : certcheck_mach.MState} {roots kept saved : Slice opt_verify.seg.Loc} {room : U32} {en : Bool}
    (out : GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF) :
    ar.nodes.val <+: ar1.nodes.val ∧ ar1.nodes.val <+: ar2.nodes.val ∧ ar2.nodes.val <+: arF.nodes.val ∧
      (ar2.overflow = true → arF.overflow = true) ∧ st1.terms = st.terms ∧ st1.unboxed = st.unboxed := by
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, -, -, ch, -, hub, -, g12, -, -, -, -, -, -, -, -, fin⟩ := out
  refine ⟨ch.1.1.1, g12.1, ?_, ?_, ch.1.2.2.2.2.2.2.2.1, hub⟩
  · rcases fin with ⟨e, -⟩ | ⟨-, -, i6, st4, hg, -, -⟩
    · rw [e]
    · exact (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1.1.1
  · rcases fin with ⟨e, -⟩ | ⟨-, -, i6, st4, hg, -, -⟩
    · rw [e]; exact id
    · exact (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1.1.2

/-- An unboxed value node is a value node. -/
theorem unbVal_value {ub : Nat → Bool} {w : WNode} (h : BeamcProofs.CertCheck.Collect.unbVal ub w = true) :
    isValueNode w = true := by
  cases w <;> first | rfl | exact absurd h (by simp [BeamcProofs.CertCheck.Collect.unbVal])

/-! ## Root slots -/

/-- **`roots_ok` checks each root's location** (`loc_tree_ok`). -/
theorem rootsOk_loc {ar : Arena} {locs : Slice opt_verify.seg.Loc} (h : opt_verify.seg.roots_ok ar locs = ok true) :
    ∀ l ∈ locs.val, opt_verify.seg.loc_tree_ok ar l = ok true := by
  unfold opt_verify.seg.roots_ok opt_verify.seg.roots_ok_loop at h
  have post := BeamcProofs.Opt.Escape.loop_success
    (fun (x : Bool × Usize) => opt_verify.seg.roots_ok_loop.body ar locs x.1 x.2)
    (fun x => x.1 = true → ∀ j (_ : j < x.2.val) (hj' : j < locs.val.length),
      opt_verify.seg.loc_tree_ok ar locs.val[j] = ok true)
    (fun y => y = true → ∀ j (hj : j < locs.val.length), opt_verify.seg.loc_tree_ok ar locs.val[j] = ok true)
    (by
      rintro ⟨g, i⟩ ⟨g', i'⟩ I step
      dsimp only at I ⊢
      unfold opt_verify.seg.roots_ok_loop.body at step
      dsimp only at step
      split at step
      · split at step
        · rename_i hg
          obtain ⟨l, hl, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨g1, hg1, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
          have e := Result.ok_injective step
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have ei := BeamcProofs.Ssa.add1_ok _ _ hi2
          obtain ⟨hil, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hl
          intro hg1t j hj hj'
          rw [ei] at hj
          rcases Nat.lt_or_ge j i.val with hj2 | hj2
          · exact I hg j hj2 hj'
          · have : j = i.val := by omega
            subst this
            cases b with
            | true => exact hb
            | false =>
              rw [if_neg (by decide)] at hg1
              rw [← Result.ok_injective hg1] at hg1t
              cases hg1t
        · have e := Result.ok_injective step
          simp at e
      · have e := Result.ok_injective step
        simp at e)
    (by
      rintro ⟨g, i⟩ y I step
      dsimp only at I ⊢
      unfold opt_verify.seg.roots_ok_loop.body at step
      dsimp only at step
      split at step
      · split at step
        · obtain ⟨l, hl, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨g1, hg1, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
          have e := Result.ok_injective step
          simp at e
        · rename_i hg
          have e := Result.ok_injective step
          simp only [ControlFlow.done.injEq] at e
          subst e
          intro hy
          exact absurd hy hg
      · rename_i hge
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e
        intro hy j hj
        have : ¬ i.val < locs.val.length := by simpa [Slice.len] using hge
        exact I hy j (by omega) hj)
  have hall := post _ _ (fun _ j hj => by simp at hj) h rfl
  intro l hm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  exact hall j hj

/-- `check_segment` checks a collection step's roots. -/
theorem gcRoots_ok {arC : Arena} {s : opt_verify.seg.Segment}
    (chk : opt_verify.seg.check_segment arC s = ok true) {j : Nat} {stp : opt_verify.seg.SymStep}
    (hs : s.steps.val[j]? = some stp) {sp rm : U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : stp.kind = .Gc sp ro ke rm) : opt_verify.seg.roots_ok arC (alloc.vec.Vec.deref ro) = ok true := by
  have h := (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps chk j stp hs).2
  unfold opt_verify.seg.step_tree_ok at h
  obtain ⟨ok1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hn : ok2 = true
  · rw [if_pos hn, hk] at h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b with
    | true => exact hb
    | false => simp at h
  · rw [if_neg hn] at h
    exact absurd (Result.ok_injective h) hn

/-- **`roots_unwritten`**: no write is at a root. -/
theorem rootsUnwritten_loc {roots : Slice opt_verify.seg.Loc} {ws : Slice opt_verify.seg.Write}
    (h : opt_verify.seg.roots_unwritten roots ws = ok true) :
    ∀ w ∈ ws.val, certcheck_mach.loc_in roots w.loc = ok false := by
  unfold opt_verify.seg.roots_unwritten opt_verify.seg.roots_unwritten_loop at h
  have post := BeamcProofs.Opt.Escape.loop_success
    (fun (x : Bool × Usize) => opt_verify.seg.roots_unwritten_loop.body roots ws x.1 x.2)
    (fun x => x.1 = true → ∀ j (_ : j < x.2.val) (hj' : j < ws.val.length),
      certcheck_mach.loc_in roots ws.val[j].loc = ok false)
    (fun y => y = true → ∀ j (hj : j < ws.val.length), certcheck_mach.loc_in roots ws.val[j].loc = ok false)
    (by
      rintro ⟨g, i⟩ ⟨g', i'⟩ I step
      dsimp only at I ⊢
      unfold opt_verify.seg.roots_unwritten_loop.body at step
      dsimp only at step
      split at step
      · cases g with
        | false =>
          rw [if_neg (by decide)] at step
          have e := Result.ok_injective step
          simp at e
        | true =>
        rw [if_pos rfl] at step
        obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have ei := BeamcProofs.Ssa.add1_ok _ _ hi2
        obtain ⟨hil, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hw
        intro hg1t j hj hj'
        cases b with
        | true => simp at hg1t
        | false =>
          rw [ei] at hj
          rcases Nat.lt_or_ge j i.val with hj2 | hj2
          · exact I rfl j hj2 hj'
          · have : j = i.val := by omega
            subst this
            exact hb
      · have e := Result.ok_injective step
        simp at e)
    (by
      rintro ⟨g, i⟩ y I step
      dsimp only at I ⊢
      unfold opt_verify.seg.roots_unwritten_loop.body at step
      dsimp only at step
      split at step
      · cases g with
        | false =>
          intro hy
          rw [if_neg (by decide)] at step
          have e := Result.ok_injective step
          simp only [ControlFlow.done.injEq] at e
          rw [← e] at hy
          cases hy
        | true =>
          rw [if_pos rfl] at step
          obtain ⟨w, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
          have e := Result.ok_injective step
          simp at e
      · rename_i hge
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e
        intro hy j hj
        have : ¬ i.val < ws.val.length := by simpa [Slice.len] using hge
        exact I hy j (by omega) hj)
  have hall := post _ _ (fun _ j hj => by simp at hj) h rfl
  intro w hm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  exact hall j hj

/-- `step_tree_ok` checks a barrier's roots, and that it writes none of them (ROOTS-UNWRITTEN). -/
theorem step_tree_bar {ar : Arena} {st : opt_verify.seg.SymStep}
    (h : opt_verify.seg.step_tree_ok ar st = ok true) {op : U32} {imm : alloc.vec.Vec U64}
    {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : st.kind = .Barrier op imm args roots) :
    opt_verify.seg.roots_ok ar (alloc.vec.Vec.deref roots) = ok true ∧
      ∀ w ∈ st.writes.val, certcheck_mach.loc_in (alloc.vec.Vec.deref roots) w.loc = ok false := by
  unfold opt_verify.seg.step_tree_ok at h
  obtain ⟨ok1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hn : ok2 = true
  · rw [if_pos hn, hk] at h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b with
    | true =>
      rw [if_pos rfl] at h
      obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b1 with
      | true =>
        rw [if_pos rfl] at h
        exact ⟨hb1, fun w hw => rootsUnwritten_loc h w (by rw [BeamcProofs.Ssa.deref_val]; exact hw)⟩
      | false => simp at h
    | false => simp at h
  · rw [if_neg hn] at h
    exact absurd (Result.ok_injective h) hn

theorem step_tree_roots {ar : Arena} {st : opt_verify.seg.SymStep}
    (h : opt_verify.seg.step_tree_ok ar st = ok true) {op : U32} {imm : alloc.vec.Vec U64}
    {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : st.kind = .Barrier op imm args roots) :
    opt_verify.seg.roots_ok ar (alloc.vec.Vec.deref roots) = ok true := (step_tree_bar h hk).1

/-- **Root slots `roots_ok` accepted are at machine trees**, in every arena over the one it accepted them in. -/
theorem rootsOk_tree {arC A : Arena} (wfA : Arena.WF (wArena A)) (pre : arC.nodes.val <+: A.nodes.val)
    {ro : Slice opt_verify.seg.Loc} (hr : opt_verify.seg.roots_ok arC ro = ok true) :
    ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ ro.val → ad.val < A.nodes.val.length ∧
      MachTree (wArena A) ad.val ∧ isFlagsLeaf ((wArena A)[ad.val]?) = false := by
  have preW := wArena_prefix pre
  have wf : Arena.WF (wArena arC) := fun i n hi => wfA i n (prefix_getElem? preW hi)
  intro ad w hm
  obtain ⟨-, mt, fl⟩ := BeamcProofs.CertCheck.SegCheckSound.loc_tree_good wf (rootsOk_loc hr _ hm) ad w rfl
  have hlt : ad.val < (wArena arC).length := by
    cases mt with
    | mk hx _ _ _ _ => exact (List.getElem?_eq_some_iff.mp hx).1
  refine ⟨Nat.lt_of_lt_of_le (by simpa [wArena] using hlt) pre.length_le, mt.mono preW, ?_⟩
  rw [BeamcProofs.CertCheck.Extend.old_at preW hlt]
  exact fl

/-- **A collection step's root slots are at machine trees**, in every arena over the one `check_segment` accepted the
segment in. -/
theorem gcRoots_tree {arC A : Arena} (wfA : Arena.WF (wArena A)) (pre : arC.nodes.val <+: A.nodes.val)
    {s : opt_verify.seg.Segment} (chk : opt_verify.seg.check_segment arC s = ok true) {j : Nat}
    {stp : opt_verify.seg.SymStep} (hs : s.steps.val[j]? = some stp) {sp rm : U32}
    {ro ke : alloc.vec.Vec opt_verify.seg.Loc} (hk : stp.kind = .Gc sp ro ke rm) :
    ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ (alloc.vec.Vec.deref ro).val → ad.val < A.nodes.val.length ∧
      MachTree (wArena A) ad.val ∧ isFlagsLeaf ((wArena A)[ad.val]?) = false :=
  rootsOk_tree wfA pre (gcRoots_ok chk hs hk)

/-- **A barrier's root slots are at machine trees**, likewise. -/
theorem barRoots_tree {arC A : Arena} (wfA : Arena.WF (wArena A)) (pre : arC.nodes.val <+: A.nodes.val)
    {s : opt_verify.seg.Segment} (chk : opt_verify.seg.check_segment arC s = ok true) {j : Nat}
    {stp : opt_verify.seg.SymStep} (hs : s.steps.val[j]? = some stp) {op : U32} {imm : alloc.vec.Vec U64}
    {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc} (hk : stp.kind = .Barrier op imm args ro) :
    ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ (alloc.vec.Vec.deref ro).val → ad.val < A.nodes.val.length ∧
      MachTree (wArena A) ad.val ∧ isFlagsLeaf ((wArena A)[ad.val]?) = false :=
  rootsOk_tree wfA pre (step_tree_roots (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps chk j stp hs).2 hk)

/-! ## The step -/

set_option maxHeartbeats 3000000 in
/-- **What the checker knows of a collection's roots**, at a valuation of the walk: a register or slot kept as a root is
of the `Term` lane, and a value node marked unboxed at the base is not. -/
theorem gcOut_lanes (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {σs : State World}
    {hv : BeamcProofs.Sim.HeapView} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat} (hlt : i + 1 < tr.length) {y : WState}
    {psT : certcheck_mach.path_check.P} {lits lits' : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {k}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa : Facts ar)
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {pr : BeamcProofs.CertCheck.PendPin.Rets}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {Zn : BeamcProofs.CertCheck.Region.Zones}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {npin : Nat → Option (BitVec 64)}
    (vo : ValOf X c σs hv pi ci ar0 w0 pr y psT vn npin)
    (coh : BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV X entryCsr pin ma Zn npin y psT) Zn R hv cm ma vn npin psT.lits (y.1, y.2.1))
    {roots kept saved : Slice opt_verify.seg.Loc} {room : U32} {en : Bool} {ar1 ar3 : Arena}
    {st1 st3 : certcheck_mach.MState}
    (out : GcOut R lits' y.1 y.2.1 roots kept room en saved ar1 st1 ar3 st3 ar st) :
    TermLane ar3 roots st3.regs.val st3.mem.val vn ∧
      ∀ i w, (wArena ar1)[i]? = some w → BeamcProofs.CertCheck.Collect.unbVal (ubS st1) w = true →
        ∀ v, vn i ≠ some (.Term, v) := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have nnv := (BeamcProofs.CertCheck.NoNewValue.event_noNew R hA ct hlt ht hpc hsg hi hte).1
  have hub : certcheck_mach.path_check.unboxed_lanes X.f = ok y.2.1.unboxed := by
    unfold TgtAt at ht
    obtain ⟨_, _, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, _, _, _, hsm, _, _, hasp, -, hw⟩ := ht
    obtain ⟨-, -, ⟨_, _, _, hst2s⟩, -⟩ := apply_src_projs_fields hasp
    have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
    rw [BeamcProofs.CertCheck.RegsIn.unboxed_run R hw (.inl hr), hst2s]
    dsimp only
    rw [show stM.unboxed = st0.unboxed by unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf; rw [hmf]]
    exact BeamcProofs.CertCheck.StartUnboxed.startRun_unboxed hsr
  obtain ⟨arS, Es, preS, typed, envT, link, hnd⟩ := BranchFactsOf.vals_linked_dead R gcG hA ht hr vo.1
  have lane : VnLane vn := vo.2.2.2.1
  have leaf : ∀ b ∈ y.2.1.terms.val, (∃ u, y.1.nodes.val[b.val]? = some (.Val u) ∧
      X.f.val_types.val[u.val]? = some .Term) ∨ WordNode y.1 b.val := by
    obtain ⟨-, -, -, -, E, _, _, -, -, -, -, -, -, -, -, -, -, -, hP⟩ := coh
    intro b hm
    have kn : ViewFacts X.f Zn npin y.1 y.2.1 E.view := hP.2.known.1
    rcases kn.2 b hm with h | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
  obtain ⟨p01, p12, p23, ov, hterms, hunb⟩ := gcOut_mid out
  have tl : TermLane ar3 roots st3.regs.val st3.mem.val vn :=
    termLane_of_out out (BeamcProofs.CertCheck.WalkGcStep.no_back ov fa.2.2.1) fun x hx hv t v hv' =>
      termVal_lane envT typed link lane preS leaf (termVal_back nnv (p01.trans p12) p23 (hterms ▸ hx)) hv'
        (fun hdr => by
          rcases hdr.2.2 with ⟨u, hu, -⟩ | ⟨k, hk, -⟩
          · exact hnd x.val t v hdr hv' u hu
          · rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?] at hv
            obtain ⟨nd, hnd', hval⟩ := (by simpa [Option.any_eq_true, Option.map_eq_some_iff] using hv :
              ∃ nd, ar3.nodes.val[x.val]? = some nd ∧ isValueNode (ofExtractedLeaf nd) = true)
            have hlt : x.val < y.1.nodes.val.length := by
              by_contra hge
              have h0 := nnv x.val (ofExtractedLeaf nd) (by simpa [wArena] using Nat.le_of_not_lt hge)
                (prefix_getElem? (wArena_prefix p23) (by rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hnd']; rfl))
              rw [hval] at h0; cases h0
            have hy_nd : y.1.nodes.val[x.val]? = some nd := by
              have := prefix_getElem? (p01.trans p12) (List.getElem?_eq_getElem hlt)
              rw [this] at hnd'; exact Option.some.inj hnd' ▸ List.getElem?_eq_getElem hlt
            have hS := prefix_getElem? preS hy_nd
            rw [hS] at hk
            obtain rfl := Option.some.inj hk
            simp [ofExtractedLeaf, decodeLeaf, ofExtracted, isValueNode] at hval)
  have ub : ∀ i w, (wArena ar1)[i]? = some w → BeamcProofs.CertCheck.Collect.unbVal (ubS st1) w = true →
      ∀ v, vn i ≠ some (.Term, v) := by
    intro j w hw hu v
    have hwF := prefix_getElem? (wArena_prefix (p12.trans p23)) hw
    have hl : j < (wArena y.1).length := by
      by_contra hge
      have h0 := nnv j w (Nat.le_of_not_lt hge) hwF
      rw [unbVal_value hu] at h0
      cases h0
    have hw0 : (wArena y.1)[j]? = some w := by
      rw [← BeamcProofs.CertCheck.Extend.old_at (wArena_prefix p01) hl]
      exact hw
    refine BeamcProofs.CertCheck.UnboxedLane.unbLane_vn hub link lane envT preS hw0 ?_ v
    rw [← hunb]
    exact hu
  exact ⟨tl, ub⟩

set_option maxHeartbeats 3000000 in
/-- **`GcTgt` at a collection step of an accepted path, from the machine's site** (GC-TGT, the checker's half). -/
theorem gcTgt_walk (gcG : GcGrows) {X : CutCtx World} {entryCsr entryCsr' : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat} (hlt : i + 1 < tr.length) {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {k}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2)
    {stp : opt_verify.seg.SymStep} {sp rm : U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some stp) (hk : stp.kind = .Gc sp ro ke rm)
    {arC : Arena} (pre : arC.nodes.val <+: y.1.nodes.val)
    (chk : opt_verify.seg.check_segment arC X.segs.val[ci.val] = ok true)
    (s8 : Slots8 (alloc.vec.Vec.deref ro)) 
    (memOpen : (ma pi ar0 w0).Opens st.epoch.val σt'.m.mem (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt'))
    (mach : ∀ Zn vn npin,
      ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT vn npin →
      BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn
        (Reads.ofState (seen X W ci σt y).m) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt)
        (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits (y.1, y.2.1) →
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn → ∃ Zn', ∃ mv : Nat → Option (BitVec 64),
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' Zn' ∧
      (∀ x w, mv x = some w → (∃ e ∈ st2.mem.val, e.2.2.val = x) ∧
        ∀ E ρ φ, Coh Zn'
          (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
          ar2 st2 E ρ φ → E.spEntry = pin.sp → ρ x = w) ∧
      ∀ saved ar1 st1 ar3 st3, GcOut (Reads.ofState (seen X W ci σt y).m) ps'.lits y.1 y.2.1 (alloc.vec.Vec.deref ro)
          (alloc.vec.Vec.deref ke) rm (sp != ssa_sym.sym.NONE) saved ar1 st1 ar3 st3 ar st →
        TermLane ar3 (alloc.vec.Vec.deref ro) st3.regs.val st3.mem.val vn →
        (∀ i w, (wArena ar1)[i]? = some w → BeamcProofs.CertCheck.Collect.unbVal (ubS st1) w = true →
          ∀ v, vn i ≠ some (.Term, v)) →
        (∃ csrW, GcSite Zn Zn' (Reads.ofState (seen X W ci σt y).m)
          (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
          (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (pin := npin) vn
          (alloc.vec.Vec.deref ro) saved ar1 st1 st3 csrW (sp != ssa_sym.sym.NONE)
          (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT)
          (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn'
            (gcPinH ps' npin st2
              (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv)
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')) ∧
        (∀ b k w, 0 < w.val → BeamcProofs.CertCheck.Region.TermWord b k w st3 →
          (∃ ep' w' tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w', b) ∈ st3.moved.val ∧
            ∃ known, certcheck_mach.known_terms y.1 y.2.1 = ok known ∧ (w', tag, sz) ∈ known.val) →
          ∀ reg ∈ st3.regs.val, reg.2 = b →
            ((Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m).reg reg.1.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
            Zn'.heap ((Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m).reg reg.1.val + k.bv).toNat w.val) ∧
        (∀ E ρ φ, Coh Zn (Reads.ofState (seen X W ci σt y).m) ar1 st1 E ρ φ →
          CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT E → E.valNode = vn →
          ∀ b k w, 0 < w.val → BeamcProofs.CertCheck.Region.TermWord b k w st3 →
            (∃ ep' w' tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w', b) ∈ st3.moved.val ∧
              ∃ known, certcheck_mach.known_terms y.1 y.2.1 = ok known ∧ (w', tag, sz) ∈ known.val) →
            ∀ u, BeamcProofs.CertCheck.ApplyGcMem.UncarriedSlot (Reads.ofState (seen X W ci σt y).m) ar1 st1 st1.epoch.val (ubS st1) (alloc.vec.Vec.deref ro) u →
            (u.1, 8#u8, b) ∈ st3.mem.val → ar1.nodes.val.length ≤ b.val →
              ((Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m).mem.read64 (ρ u.1.val) + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
              Zn'.heap ((Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m).mem.read64 (ρ u.1.val) + k.bv).toNat w.val) ∧
        (∀ E ρ φ, Coh Zn (Reads.ofState (seen X W ci σt y).m) ar1 st1 E ρ φ →
          CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT E → E.valNode = vn →
          ∀ e ∈ st3.mem.val, e.2.1 = 8#u8 →
            (∃ ad, opt_verify.seg.Loc.Mem ad 8#u8 ∈ (alloc.vec.Vec.deref ro).val ∧
              Good (Reads.ofState (seen X W ci σt y).m) ar1 st1 ad e.1) →
            (ρ e.1.val).toNat + 8 ≤ 2 ^ 64 ∧ Zn.stack (ρ e.1.val).toNat 8) ∧
        ((st1.heap_reg != ssa_sym.sym.NONE) = true → rm > 0#u32 →
          ∀ i6 st4, certcheck_mach.reg_get ar3 st3 st1.heap_reg = ok (i6, ar, st4) → HeapPrem Zn'
            (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
            ar st4 st)) :
    GcTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
      X entryCsr entryCsr' pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps' := by
  obtain ⟨_, _, _, coh0, -, -, -, ⟨pf, -⟩, -⟩ := hb
  let R : Reads := Reads.ofState (seen X W ci σt y).m
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have fa : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2))
    (tgt_event_grow (barGrows gcG) hte) fa2
  have fy : Facts y.1 := BeamcProofs.CertCheck.Walk.facts_back' (a := (y.1, y.2.1)) (b := (ar, st))
    (iter_grow hi (good_of_event hte)) fa
  have nnv := (BeamcProofs.CertCheck.NoNewValue.event_noNew R hA ct hlt ht hpc hsg hi hte).1
  have hz : TgtAt X pi ci ar0 w0 (i + 1) (ar, st, cur, .Gc k, false) psT lits := by
    unfold TgtAt at ht ⊢
    obtain ⟨h1, h2, h3, w1, ar3, st0, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, a, b, c, d, m, f, g, h, hsmf0, hw⟩ := ht
    exact ⟨h1, h2, h3, w1, ar3, st0, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, a, b, c, d, m, f, g, h, hsmf0, .iter hw hi⟩
  have sia := (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R gcG hz (.inr fun _ h => by cases h) fa).1
  obtain ⟨arH, hom⟩ := BeamcProofs.CertCheck.StartGrows.homesInv_tgtAt' R gcG ht (.inl hr)
  obtain ⟨rv, -⟩ := BeamcProofs.CertCheck.PendBarrier.res_at gcG R ht hr fy.2.2.1
  have hcs := BeamcProofs.CertCheck.CtxSlotsSub.not_pend_ctx_tgtAt R gcG ht hr fy pf
    (fun x hx => by
      obtain ⟨e, he, -, v, hv, rfl⟩ := hx
      exact rv e he v hv)
  intro Zn vn npin vo coh hzi
  refine gcTgt_of_site (Vo := fun vn' npin' => vn' = vn ∧ npin' = npin) hi hte hstp hk fa nnv sia hom fy.2.2.1 coh0.1 pf hcs
    (fun x hx => by
      obtain ⟨e, he, -, v, hv, rfl⟩ := hx
      exact rv e he v hv)
    (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo R ht hr).1
    coh0.2.2.2.1 s8 (gcRoots_tree fy.1 pre chk hstp hk) memOpen ?_ Zn vn npin ⟨rfl, rfl⟩ coh hzi
  intro Zn2 vn' npin' e hco2 hz2
  rw [e.1, e.2] at hco2 ⊢
  obtain ⟨Zn', mv, hz', hmvF, m⟩ := mach Zn2 vn npin vo hco2 hz2
  refine ⟨Zn', mv, hz', hmvF, fun saved ar1 st1 ar3 st3 out => ?_⟩
  obtain ⟨tl, ub⟩ := gcOut_lanes R gcG hA ct hlt ht hpc hsg hi hte fa vo coh out
  exact ⟨tl, ub, m _ _ _ _ _ out tl ub⟩

end BeamcProofs.CertCheck.GcTgtWalk

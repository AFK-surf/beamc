import BeamcProofs.CertCheck.SegprodOrigin

/-!
# E2 `SegSound`, layer 3: the links (P4)

Inside one `one_op` call the producer links only what the call itself pushed: the walk's pending
step `prev` (pushed before the call) may get its `next` set to a step of the call, and the call's
own steps link and branch only to steps of the call (`Good`). The `prev` the call hands back is the
old one or one of its own steps (`V`). Together with the walk's bookkeeping this gives every
`next` / branch arm of a produced segment as either a step of the same call or the first step of
a later call reached from the step's call over calls that push nothing and only move the walk
(`Absorb`: a non-cut `Label`, a non-cut `Jmp`, a folded `Jcc`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.SubstMemo (vec_push_ok vec_index_mut_ok)

abbrev Prod' := mach_verify.segprod.Prod

/-- A link target: none, or an index in `[lo, hi)`. -/
def Tgt (lo hi : Nat) (x : U32) : Prop := x = opt_verify.seg.NONE ∨ (lo ≤ x.val ∧ x.val < hi)

theorem Tgt.mono {lo hi hi' : Nat} {x : U32} (t : Tgt lo hi x) (h : hi ≤ hi') : Tgt lo hi' x := by
  rcases t with t | ⟨a, b⟩
  · exact .inl t
  · exact .inr ⟨a, by omega⟩

/-- The arms a call gives a branch it pushes: `then` a target in `[lo, hi)` (the cut edge a `Jcc` pushes itself);
`else` unset, for the walk sets it when it runs that arm's task. -/
def ArmsIn (lo hi : Nat) : StepKind → Prop
  | .Branch _ t e => Tgt lo hi t ∧ e = opt_verify.seg.NONE
  | _ => True

theorem ArmsIn.mono {lo hi hi' : Nat} {k : StepKind} (a : ArmsIn lo hi k) (h : hi ≤ hi') :
    ArmsIn lo hi' k := by
  cases k <;> simp only [ArmsIn] at a ⊢
  exact ⟨a.1.mono h, a.2⟩

/-- A kind as `push_step` pushes it: a branch's arms unset. -/
def Bare : StepKind → Prop
  | .Branch _ t e => t = opt_verify.seg.NONE ∧ e = opt_verify.seg.NONE
  | _ => True

theorem Bare.arms {k : StepKind} (b : Bare k) (lo hi : Nat) : ArmsIn lo hi k := by
  cases k <;> simp only [Bare, ArmsIn] at b ⊢
  exact ⟨.inl b.1, b.2⟩

/-- **The link discipline of one call**, from its start `(p0, f0, v0)` to `(p, f)`: the old steps
keep their kinds and `next`s except that the pending step `v0` may now link to the call's first new
step; the new steps link and branch only to new steps; the first step is kept, or set to the call's
first new step. So a call is entered at the first step it pushes (`Inv.ent`). -/
structure Good (p0 : Prod') (f0 v0 : U32) (p : Prod') (f : U32) : Prop where
  len : p0.steps.val.length ≤ p.steps.val.length
  old : ∀ j b0, j < p0.steps.val.length → p0.steps.val[j]? = some b0 →
    ∃ b, p.steps.val[j]? = some b ∧ b.kind = b0.kind ∧
      (b.next = b0.next ∨
        (j = v0.val ∧ v0 ≠ opt_verify.seg.NONE ∧ b.next.val = p0.steps.val.length ∧
          p0.steps.val.length < p.steps.val.length))
  new : ∀ j b, p0.steps.val.length ≤ j → p.steps.val[j]? = some b →
    Tgt p0.steps.val.length p.steps.val.length b.next ∧
      ArmsIn p0.steps.val.length p.steps.val.length b.kind
  first : (f0 ≠ opt_verify.seg.NONE → f = f0) ∧
    (f0 = opt_verify.seg.NONE → f = opt_verify.seg.NONE ∨
      (f.val = p0.steps.val.length ∧ p0.steps.val.length < p.steps.val.length))
  /-- No step gets the index `NONE` (`push_step`'s `MAX_STEPS`; SEG-SMALL). -/
  cap : p0.steps.val.length ≤ opt_verify.seg.NONE.val → p.steps.val.length ≤ opt_verify.seg.NONE.val

/-- An index other than `NONE` is below it. -/
theorem lt_none {i : U32} (h : i ≠ opt_verify.seg.NONE) : i.val < opt_verify.seg.NONE.val := by
  have upper : opt_verify.seg.NONE.val = 2 ^ 32 - 1 := by
    unfold opt_verify.seg.NONE core.num.U32.MAX
    rfl
  have h1 : i.val < 2 ^ 32 := by
    have := i.hBounds
    simpa [UScalarTy.numBits] using this
  have h2 : i.val ≠ opt_verify.seg.NONE.val := fun e => h (UScalar.eq_of_val_eq e)
  omega

/-- A pending step the call may hand back: the old one or a new one. -/
def V (p0 : Prod') (v0 : U32) (p : Prod') (v : U32) : Prop :=
  v = v0 ∨ (p0.steps.val.length ≤ v.val ∧ v.val < p.steps.val.length)

theorem good_refl (p : Prod') (f v : U32) : Good p f v p f := by
  refine ⟨le_refl _, fun j b0 _ h => ⟨b0, h, rfl, .inl rfl⟩, fun j b hj h => ?_, ⟨fun _ => rfl,
    fun h => .inl h⟩, fun h => h⟩
  have := (List.getElem?_eq_some_iff.mp h).1
  omega

/-- Appending a step with no `next` and unset arms. -/
theorem Good.append {p0 p p' : Prod'} {f0 v0 f : U32} (g : Good p0 f0 v0 p f) {x : SymStep}
    (hs : p'.steps.val = p.steps.val ++ [x]) (hn : x.next = opt_verify.seg.NONE) (hb : Bare x.kind)
    (hc : p.steps.val.length < opt_verify.seg.NONE.val) : Good p0 f0 v0 p' f := by
  have hl : p'.steps.val.length = p.steps.val.length + 1 := by rw [hs]; simp
  refine ⟨by have := g.len; omega, fun j b0 hj h => ?_, fun j b hj h => ?_, ⟨g.first.1, fun h =>
    (g.first.2 h).imp id fun t => ⟨t.1, by have := t.2; omega⟩⟩, fun _ => by omega⟩
  · obtain ⟨b, hb', hk, hn'⟩ := g.old j b0 hj h
    refine ⟨b, ?_, hk, ?_⟩
    · rw [hs, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hb').1; omega)]
      exact hb'
    · rcases hn' with e | ⟨e1, e0, e2⟩
      · exact .inl e
      · exact .inr ⟨e1, e0, e2.1, by have := e2.2; omega⟩
  · by_cases hj' : j < p.steps.val.length
    · rw [hs, List.getElem?_append_left hj'] at h
      obtain ⟨t, a⟩ := g.new j b hj h
      exact ⟨t.mono (by omega), a.mono (by omega)⟩
    · have hj2 : j = p.steps.val.length := by
        have := (List.getElem?_eq_some_iff.mp h).1; omega
      subst hj2
      rw [hs] at h
      simp at h
      subst h
      exact ⟨.inl hn, hb.arms _ _⟩

/-- `from_residual` of any residual is an error. -/
theorem from_residual_ne {T : Type} {res : core.result.Result Never U16} {r : core.result.Result T U16}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame U16) res = ok r) : ∀ x, r ≠ .Ok x := by
  cases res with
  | Ok n => cases n
  | Err e => exact from_residual_err h

theorem err_of_ne_ok {T : Type} {r : core.result.Result T U16} (h : ∀ x, r ≠ .Ok x) :
    ∃ e, r = .Err e := by
  cases r with
  | Ok x => exact absurd rfl (h x)
  | Err e => exact ⟨e, rfl⟩

/-- A step `kind`'s steps all keep their arms unset (`Good` only needs this of a pushed step). -/
theorem Good.steps_eq {p0 p q : Prod'} {f0 v0 f : U32} (g : Good p0 f0 v0 p f)
    (h : q.steps = p.steps) : Good p0 f0 v0 q f :=
  ⟨by rw [h]; exact g.len, fun j b0 hj h0 => by rw [h]; exact g.old j b0 hj h0,
    fun j b hj h0 => by rw [h] at h0 ⊢; exact g.new j b hj h0, by rw [h]; exact g.first,
    by rw [h]; exact g.cap⟩

/-- A result that is never a `Goto` and only bare steps. -/
abbrev StepOnly (r : core.result.Result mach_verify.segprod.Op U16) : Prop :=
  (∀ q, r ≠ .Ok (.Goto q)) ∧ (∀ k ws, r = .Ok (.Step k ws) → Bare k)

set_option hygiene false in
macro "so_auto" : tactic => `(tactic| (
  repeat' (first
    | (have e := Result.ok_injective h
       simp only [Prod.mk.injEq] at e
       obtain ⟨rfl, rfl⟩ := e
       exact ⟨fun q hq => by first | (cases hq; done) | exact absurd hq (from_residual_ne ‹_› _),
         fun k ws hk => by
           first
             | (cases hk; done)
             | exact absurd hk (from_residual_ne ‹_› _)
             | (cases hk; first | trivial | exact And.intro rfl rfl)⟩)
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

theorem float_un_so {p : Prod'} {ar ar' : XA} {code : U32} {dst src : U8} {s : I64}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.float_un p ar code dst src s = ok (r, ar')) : StepOnly r := by
  unfold mach_verify.segprod.float_un at h
  so_auto

set_option maxHeartbeats 1000000 in
theorem call_bif_direct_so {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {atoms : Slice String} {ar ar' : XA} {pos : Usize} {s : I64}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.call_bif_direct p mf atoms ar pos s = ok (r, ar')) : StepOnly r := by
  unfold mach_verify.segprod.call_bif_direct at h
  so_auto

set_option maxHeartbeats 1000000 in
/-- **`prim_query_call`** (#1750's `PrimDispatch` arm of `rt_row_call`) yields an error or a
`Barrier` step, never a `Goto`. -/
theorem prim_query_call_so {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar : XA}
    {pos : Usize} {s : I64} {row : mach_verify.linear.table.AdmittedPrim} {key : alloc.vec.Vec U64}
    {n : U32} {bo : Bool} {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.prim_query_call p mf ar pos s row key n bo = ok x) : StepOnly x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.prim_query_call at h
  so_auto

set_option maxHeartbeats 1000000 in
/-- **`arith_call`** (the slow path of a term `+` / `-`) yields an error or a `Barrier` step, never a
`Goto`. -/
theorem arith_call_so {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar : XA}
    {pos : Usize} {s : I64} {row : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.arith_call p mf ar pos s row = ok x) : StepOnly x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.arith_call at h
  so_auto

set_option maxHeartbeats 2000000 in
/-- **`rt_row_call`** (#1771: `CallRt`'s runtime-row barrier) yields an error or a `Barrier` step,
never a `Goto`. Peeled like `rt_row_call_p`. -/
theorem rt_row_call_so {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {ar : XA} {pos : Usize} {s : I64} {sym : beamc_core.mach.RtSym}
    {x : core.result.Result mach_verify.segprod.Op U16 × Prod' × XA}
    (hx : mach_verify.segprod.rt_row_call p mf sigs ar pos s sym = ok x) : StepOnly x.1 := by
  have so_err : ∀ e : U16, StepOnly (core.result.Result.Err e) := fun _ =>
    And.intro (fun _ h => by cases h) (fun _ _ h => by cases h)
  unfold mach_verify.segprod.rt_row_call at hx
  obtain ⟨nt, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  obtain ⟨o, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  cases o with
  | none => cases Result.ok_injective hx; exact so_err _
  | some r =>
  dsimp only at hx
  obtain ⟨na, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  by_cases hbar : r.barrier = 0#u32
  · rw [if_pos hbar] at hx; cases Result.ok_injective hx; exact so_err _
  rw [if_neg hbar] at hx
  by_cases hsus : r.suspends = true
  · rw [if_pos hsus] at hx
    obtain ⟨b, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    by_cases hb : b = true
    · rw [if_pos hb] at hx; cases Result.ok_injective hx; exact so_err _
    rw [if_neg hb] at hx
    by_cases hna0 : na = 0#usize
    · rw [if_pos hna0] at hx; cases Result.ok_injective hx; exact so_err _
    rw [if_neg hna0] at hx
    try dsimp only at hx
    by_cases hlen : na ≥ alloc.vec.Vec.len p.ri.args
    · rw [if_pos hlen] at hx; cases Result.ok_injective hx; exact so_err _
    rw [if_neg hlen] at hx
    cases hr : r.result with
    | Own | Resolver =>
      rw [hr] at hx; cases Result.ok_injective hx; exact so_err _
    | Fresh | PrimDispatch =>
      rw [hr] at hx
      repeat' (first
        | (rw [bind_eq_ok] at hx; obtain ⟨_, _, hx⟩ := hx)
        | (split at hx)
        | (simp only [uncurry_eq] at hx))
      all_goals first
        | (simp at hx; done)
        | (cases Result.ok_injective hx
           dsimp only
           first | exact prim_query_call_so ‹_› | exact arith_call_so ‹_›)
        | (cases Result.ok_injective hx
           dsimp only
           exact ⟨fun q hq => (by first
                    | exact absurd hq (from_residual_ne ‹_› _)
                    | cases hq),
                  fun k ws hk => (by first
                    | exact absurd hk (from_residual_ne ‹_› _)
                    | (cases hk <;> trivial))⟩)
    | Arith =>
      rw [hr] at hx
      obtain ⟨⟨r2, ar1⟩, har, hx⟩ := (bind_eq_ok _ _ _).mp hx
      cases Result.ok_injective hx
      exact arith_call_so har
  · rw [if_neg hsus] at hx
    repeat' (first
      | (rw [bind_eq_ok] at hx; obtain ⟨_, _, hx⟩ := hx)
      | (split at hx)
      | (simp only [uncurry_eq] at hx))
    all_goals first
      | (simp at hx; done)
      | (cases Result.ok_injective hx
         dsimp only
         first | exact prim_query_call_so ‹_› | exact arith_call_so ‹_›)
      | (cases Result.ok_injective hx
         dsimp only
         exact ⟨fun q hq => (by first
                  | exact absurd hq (from_residual_ne ‹_› _)
                  | cases hq),
                fun k ws hk => (by first
                  | exact absurd hk (from_residual_ne ‹_› _)
                  | (cases hk <;> trivial))⟩)

set_option maxHeartbeats 3000000 in
/-- **What `apply_call` hands back** (`CallRt ApplyMfa`/`ApplyFun` before a `CallInd`): a refusal with the producer
as it was, or the `op` barrier, with the resolver recorded and no step pushed. -/
theorem apply_mfa_call_cases {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_call p mf ar pos s op lead = ok (r, p', ar')) :
    ((∃ e, r = .Err e) ∧ p' = p) ∨ ∃ args roots ws,
      r = .Ok (.Step (.Barrier op (alloc.vec.Vec.new Std.U64) args roots) ws) ∧
        p' = { p with resolved := none, resolver_pos := pos } := by
  unfold mach_verify.segprod.apply_call at h
  repeat' (first
    | (have e := Result.ok_injective h
       simp only [Prod.mk.injEq] at e
       obtain ⟨rfl, rfl, -⟩ := e
       first
         | exact .inl ⟨⟨_, rfl⟩, rfl⟩
         | exact .inr ⟨_, _, _, rfl, rfl⟩
         | exact .inl ⟨err_of_ne_ok (from_residual_ne ‹_›), rfl⟩)
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))

/-- **`apply_call`** hands its barrier back or is refused. -/
theorem apply_mfa_call_so {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : XA} {pos : Usize} {s : I64} {op : U32} {lead : Usize}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA}
    (hx : mach_verify.segprod.apply_call p mf ar pos s op lead = ok x) : StepOnly x.1 := by
  obtain ⟨r, p', ar'⟩ := x
  rcases apply_mfa_call_cases hx with ⟨⟨e, rfl⟩, -⟩ | ⟨_, _, _, rfl, -⟩
  · exact ⟨nofun, nofun⟩
  · exact ⟨nofun, fun k ws hk => by cases hk; trivial⟩

set_option maxHeartbeats 3000000 in
/-- **`apply_tail`** (`CallRt ApplyMfa`/`ApplyFun` before a tail jump) ends the walk or is refused. -/
theorem apply_mfa_tail_so {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : XA} {pos : Usize} {s : I64} {first prev : U32} {op : U32} {lead : Usize}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA × U32 × U32}
    (hx : mach_verify.segprod.apply_tail p mf ar pos s first prev op lead = ok x) : StepOnly x.1 := by
  obtain ⟨r, p', ar', first', prev'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.apply_tail at h
  repeat' (first
    | (have e := ok_fst h
       subst e
       exact ⟨fun q hq => by first | (cases hq; done) | exact absurd hq (from_residual_ne ‹_› _),
         fun k ws hk => by first | (cases hk; done) | exact absurd hk (from_residual_ne ‹_› _)⟩)
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))

set_option maxHeartbeats 1000000 in
/-- **`call_ind`** (#1771: `CallInd` through the resolver): an error with the producer unchanged,
or a `Goto` past the call with only the resolver record cleared. -/
theorem call_ind_cases {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Usize}
    {reg : U8} {x : core.result.Result mach_verify.segprod.Op U16 × Prod'}
    (hx : mach_verify.segprod.call_ind p mf pos reg = ok x) :
    (∃ e, x = (.Err e, p)) ∨
      ∃ i, x = (.Ok (.Goto i),
        { p with resolved := none, resolver_pos := mach_verify.segprod.NOPOS, last_callind := pos }) := by
  unfold mach_verify.segprod.call_ind at hx
  repeat' (first
    | (rw [bind_eq_ok] at hx; obtain ⟨_, _, hx⟩ := hx)
    | (split at hx))
  all_goals first
    | (simp at hx; done)
    | (cases Result.ok_injective hx
       first
         | exact .inl ⟨_, rfl⟩
         | exact .inr ⟨_, rfl⟩)

/-- A pushed step's index is never `NONE` (`MAX_STEPS` bounds the steps). -/
theorem push_step_none {p p' : Prod'} {kind : StepKind}
    {writes : alloc.vec.Vec opt_verify.seg.Write} {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_step p kind writes = ok (r, p')) :
    ∀ i, r = .Ok i → i ≠ opt_verify.seg.NONE := by
  intro i hi
  unfold mach_verify.segprod.push_step at h
  by_cases hlt : alloc.vec.Vec.len p.steps ≥ mach_verify.segprod.MAX_STEPS
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨e1, -⟩ := ok_pair h
    rw [← e1] at hi; cases hi
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨v, hv, h1⟩ := (bind_eq_ok _ _ _).mp h
    have hval := vec_push_ok hv
    obtain ⟨i2, hi2, h2⟩ := (bind_eq_ok _ _ _).mp h1
    obtain ⟨i3, hi3, h3⟩ := (bind_eq_ok _ _ _).mp h2
    obtain ⟨er, -⟩ := ok_pair h3
    rw [← er] at hi
    simp only [core.result.Result.Ok.injEq] at hi
    subst hi
    have hmax : p.steps.val.length < 20000 := by
      have c : ¬ (alloc.vec.Vec.len p.steps ≥ mach_verify.segprod.MAX_STEPS) := hlt
      simp [mach_verify.segprod.MAX_STEPS] at c
      simpa using c
    have i2v : i2.val = p.steps.val.length := by
      have a := UScalar.sub_equiv (alloc.vec.Vec.len v) 1#usize
      rw [hi2] at a
      simp [hval] at a
      omega
    have i3v : i3.val = i2.val := by
      simp only [lift] at hi3
      rw [← Result.ok_injective hi3]
      exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    intro c
    have := congrArg UScalar.val c
    have upper : opt_verify.seg.NONE.val = 2 ^ 32 - 1 := by
      unfold opt_verify.seg.NONE core.num.U32.MAX
      rfl
    rw [upper] at this
    omega

/-- **`push_step`** of a bare kind keeps `Good`; on success the new index is fresh. -/
theorem good_push_step {p0 p p' : Prod'} {f0 v0 f : U32} {kind : StepKind}
    {writes : alloc.vec.Vec opt_verify.seg.Write} {r : core.result.Result U32 U16}
    (g : Good p0 f0 v0 p f) (h : mach_verify.segprod.push_step p kind writes = ok (r, p'))
    (hb : Bare kind) :
    Good p0 f0 v0 p' f ∧
      ((r = .Err mach_verify.segprod.ERR_SEGMENT_SIZE ∧ p' = p) ∨
       (∃ i : U32, r = .Ok i ∧ i.val = p.steps.val.length ∧ p0.steps.val.length ≤ i.val ∧ i.val < p'.steps.val.length ∧
         p'.steps.val.length = p.steps.val.length + 1 ∧ i ≠ opt_verify.seg.NONE)) := by
  have hN := push_step_none h
  rcases push_step_ok h with ⟨e1, e2⟩ | ⟨i, e1, hiv, hs, -, -⟩
  · subst e2
    exact ⟨g, .inl ⟨e1, rfl⟩⟩
  · have hc : p.steps.val.length < opt_verify.seg.NONE.val := by rw [← hiv]; exact lt_none (hN i e1)
    refine ⟨g.append hs rfl hb hc, .inr ⟨i, e1, by omega, by have := g.len; omega, ?_, ?_, hN i e1⟩⟩ <;>
      (rw [hs]; simp; try omega)

/-- **`push_end`** keeps `Good`; on success the new index is fresh. -/
theorem good_push_end {p0 p p' : Prod'} {f0 v0 f : U32} {e : opt_verify.seg.SegEnd}
    {r : core.result.Result U32 U16}
    (g : Good p0 f0 v0 p f) (h : mach_verify.segprod.push_end p e = ok (r, p')) :
    Good p0 f0 v0 p' f ∧
      (((∀ x, r ≠ .Ok x) ∧ p' = p) ∨
       (∃ i : U32, r = .Ok i ∧ i.val = p.steps.val.length ∧ p0.steps.val.length ≤ i.val ∧ i.val < p'.steps.val.length ∧
         p'.steps.val.length = p.steps.val.length + 1 ∧ i ≠ opt_verify.seg.NONE)) := by
  have hN : ∀ i, r = .Ok i → i ≠ opt_verify.seg.NONE := by
    unfold mach_verify.segprod.push_end at h
    obtain ⟨⟨r1, p1⟩, hp, h1⟩ := (bind_eq_ok _ _ _).mp h
    have hN1 := push_step_none hp
    intro i hi
    subst hi
    obtain ⟨cf, hcf, h1a⟩ := (bind_eq_ok _ _ _).mp h1
    cases r1 with
    | Ok j =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      cases Result.ok_injective hcf
      obtain ⟨v, -, h2⟩ := (bind_eq_ok _ _ _).mp h1a
      have e := ok_fst h2
      cases e
      exact hN1 _ rfl
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      cases Result.ok_injective hcf
      obtain ⟨r2, hr2, h2⟩ := (bind_eq_ok _ _ _).mp h1a
      have e := ok_fst h2
      subst e
      exact absurd rfl (from_residual_err hr2 i)
  rcases push_end_ok h with ⟨e1, e2⟩ | ⟨i, e1, hiv, hs, -, -⟩
  · subst e2
    exact ⟨g, .inl ⟨e1, rfl⟩⟩
  · have hc : p.steps.val.length < opt_verify.seg.NONE.val := by rw [← hiv]; exact lt_none (hN i e1)
    refine ⟨g.append hs rfl trivial hc, .inr ⟨i, e1, by omega, by have := g.len; omega, ?_, ?_, hN i e1⟩⟩ <;>
      (rw [hs]; simp; try omega)

/-- **`link`** of a pending step to a fresh one keeps `Good`: a link from the step that was pending
at the call's start, or one that sets the walk's first step, goes to the call's first new step
(`hi0`, `hif`). -/
theorem good_link {p0 p p' : Prod'} {f0 v0 f f' v i : U32}
    (g : Good p0 f0 v0 p f) (hv : V p0 v0 p v)
    (hi1 : p0.steps.val.length ≤ i.val) (hi2 : i.val < p.steps.val.length)
    (hiN : i ≠ opt_verify.seg.NONE)
    (hi0 : v.val < p0.steps.val.length → i.val = p0.steps.val.length)
    (hif : f = opt_verify.seg.NONE → i.val = p0.steps.val.length)
    (h : mach_verify.segprod.link p f v i = ok (p', f')) :
    Good p0 f0 v0 p' f' ∧ p'.steps.val.length = p.steps.val.length ∧ f' ≠ opt_verify.seg.NONE := by
  obtain ⟨hf, -, -, hn, hs⟩ := link_ok h
  have hfN : f' ≠ opt_verify.seg.NONE := by
    rw [hf]; split <;> assumption
  have hfirst : (f0 ≠ opt_verify.seg.NONE → f' = f0) ∧
      (f0 = opt_verify.seg.NONE → f' = opt_verify.seg.NONE ∨
        (f'.val = p0.steps.val.length ∧ p0.steps.val.length < p.steps.val.length)) := by
    refine ⟨fun c => ?_, fun c => ?_⟩
    · have e := g.first.1 c
      rw [hf, e, if_neg c]
    · rw [hf]
      by_cases c2 : f = opt_verify.seg.NONE
      · rw [if_pos c2]; exact .inr ⟨hif c2, by omega⟩
      · rw [if_neg c2]; exact g.first.2 c
  by_cases hp : v = opt_verify.seg.NONE
  · have e := hn hp
    have hl : p'.steps.val.length = p.steps.val.length := by rw [e]
    refine ⟨⟨by omega, fun j b0 hj h0 => ?_, fun j b hj h0 => ?_, ?_, by rw [hl]; exact g.cap⟩, hl, hfN⟩
    · obtain ⟨b, hb, hk, hn'⟩ := g.old j b0 hj h0
      exact ⟨b, by rw [e]; exact hb, hk, by first | (rw [hl]; exact hn') | exact hn'⟩
    · rw [e] at h0; rw [hl]; exact g.new j b hj h0
    · rw [hl]; exact hfirst
  · obtain ⟨hlt, e⟩ := hs hp
    have hl : p'.steps.val.length = p.steps.val.length := by rw [e]; simp
    refine ⟨⟨by omega, fun j b0 hj h0 => ?_, fun j b hj h0 => ?_, ?_, by rw [hl]; exact g.cap⟩, hl, hfN⟩
    · obtain ⟨b, hb, hk, hn'⟩ := g.old j b0 hj h0
      by_cases hjv : j = v.val
      · subst hjv
        rw [e, List.getElem?_set_self hlt]
        refine ⟨_, rfl, ?_, ?_⟩
        · rw [List.getElem?_eq_getElem hlt] at hb; cases hb; exact hk
        · rcases hv with hv | ⟨hv1, -⟩
          · subst hv; exact .inr ⟨rfl, hp, hi0 hj, by first | (simp only [List.length_set]; omega) | (rw [hl]; omega) | omega⟩
          · omega
      · rw [e, List.getElem?_set_ne (Ne.symm hjv)]
        exact ⟨b, hb, hk, by first | (simp only [List.length_set]; exact hn') | (rw [hl]; exact hn') | exact hn'⟩
    · by_cases hjv : j = v.val
      · subst hjv
        rw [e, List.getElem?_set_self hlt] at h0
        cases h0
        obtain ⟨-, a⟩ := g.new v.val _ hj (List.getElem?_eq_getElem hlt)
        rw [hl]
        exact ⟨.inr ⟨hi1, hi2⟩, a⟩
      · rw [e, List.getElem?_set_ne (Ne.symm hjv)] at h0
        rw [hl]; exact g.new j b hj h0
    · rw [hl]; exact hfirst

theorem V.mono {p0 p p' : Prod'} {v0 v : U32} (hv : V p0 v0 p v)
    (h : p.steps.val.length ≤ p'.steps.val.length) : V p0 v0 p' v := by
  rcases hv with e | ⟨a, b⟩
  · exact .inl e
  · exact .inr ⟨a, by omega⟩

/-- **`push_rt_clobbers`** keeps `Good` and hands back a pending step, on success one it pushed. -/
theorem good_rt_clobbers {p0 p p' : Prod'} {f0 v0 f f' v v' : U32} {keep : Slice U32}
    {r : core.result.Result Unit U16}
    (g : Good p0 f0 v0 p f) (hv : V p0 v0 p v)
    (h0 : v.val < p0.steps.val.length → p.steps.val.length = p0.steps.val.length)
    (hf0 : f = opt_verify.seg.NONE → p.steps.val.length = p0.steps.val.length)
    (h : mach_verify.segprod.push_rt_clobbers p f v keep = ok (r, p', f', v')) :
    Good p0 f0 v0 p' f' ∧ V p0 v0 p' v' ∧ p.steps.val.length ≤ p'.steps.val.length ∧
      (∀ u, r = .Ok u → p0.steps.val.length ≤ v'.val ∧ v'.val < p'.steps.val.length ∧
        f' ≠ opt_verify.seg.NONE) := by
  unfold mach_verify.segprod.push_rt_clobbers at h
  obtain ⟨ws, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  clear h
  obtain ⟨w, -, h2⟩ := (bind_eq_ok _ _ _).mp h1
  obtain ⟨ws1, -, h3⟩ := (bind_eq_ok _ _ _).mp h2
  obtain ⟨⟨r1, p1⟩, hp1, h4⟩ := (bind_eq_ok _ _ _).mp h3
  clear h1 h2 h3
  obtain ⟨g1, hr⟩ := good_push_step g hp1 trivial
  rcases hr with ⟨er, ep⟩ | ⟨i, er, hiv, hi1, hi2, hl, hiN⟩
  · subst er
    obtain ⟨cf, hcf, h4a⟩ := (bind_eq_ok _ _ _).mp h4
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have hcf' := Result.ok_injective hcf
    subst hcf'
    obtain ⟨r2, hr2, h5⟩ := (bind_eq_ok _ _ _).mp h4a
    have e := Result.ok_injective h5
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    rw [ep] at g1 ⊢
    exact ⟨g1, hv, le_refl _, fun u hu => absurd hu (from_residual_ne hr2 u)⟩
  · subst er
    obtain ⟨cf, hcf, h4a⟩ := (bind_eq_ok _ _ _).mp h4
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have hcf' := Result.ok_injective hcf
    subst hcf'
    obtain ⟨⟨p2, f2⟩, hp2, h5⟩ := (bind_eq_ok _ _ _).mp h4a
    have e := Result.ok_injective h5
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, rfl⟩ := e
    obtain ⟨g2, hl2, hfN⟩ := good_link g1 (hv.mono (by omega)) hi1 hi2 hiN
      (fun hv0 => hiv.trans (h0 hv0)) (fun hf => hiv.trans (hf0 hf)) hp2
    exact ⟨g2, .inr ⟨hi1, by omega⟩, by omega, fun _ _ => ⟨hi1, by omega, hfN⟩⟩


/-- The primitives' facts for a state given up to a field outside the steps. -/
theorem good_push_end' {p0 pg p p' : Prod'} {f0 v0 f : U32} {e : opt_verify.seg.SegEnd}
    {r : core.result.Result U32 U16}
    (g : Good p0 f0 v0 pg f) (h : mach_verify.segprod.push_end p e = ok (r, p'))
    (hs : p.steps = pg.steps) :
    Good p0 f0 v0 p' f ∧
      (((∀ x, r ≠ .Ok x) ∧ p' = p) ∨
       (∃ i : U32, r = .Ok i ∧ i.val = p.steps.val.length ∧ p0.steps.val.length ≤ i.val ∧ i.val < p'.steps.val.length ∧
         p'.steps.val.length = p.steps.val.length + 1 ∧ i ≠ opt_verify.seg.NONE)) :=
  good_push_end (g.steps_eq hs) h

/-- **`push_edge`** keeps `Good`: a frame mismatch returns an error and the state, otherwise it is
`push_end`. -/
theorem good_push_edge {p0 p p' : Prod'} {f0 v0 f : U32} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {block : U32} {s : I64} {r : core.result.Result U32 U16}
    (g : Good p0 f0 v0 p f) (h : mach_verify.segprod.push_edge p mf block s = ok (r, p')) :
    Good p0 f0 v0 p' f ∧
      (((∀ x, r ≠ .Ok x) ∧ p' = p) ∨
       (∃ i : U32, r = .Ok i ∧ i.val = p.steps.val.length ∧ p0.steps.val.length ≤ i.val ∧ i.val < p'.steps.val.length ∧
         p'.steps.val.length = p.steps.val.length + 1 ∧ i ≠ opt_verify.seg.NONE)) := by
  unfold mach_verify.segprod.push_edge at h
  obtain ⟨i, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  split at h1
  · have e := Result.ok_injective h1
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨g, .inl ⟨fun x hx => (by cases hx), rfl⟩⟩
  · exact good_push_end g h1

theorem good_push_edge' {p0 pg p p' : Prod'} {f0 v0 f : U32} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {block : U32} {s : I64} {r : core.result.Result U32 U16}
    (g : Good p0 f0 v0 pg f) (h : mach_verify.segprod.push_edge p mf block s = ok (r, p'))
    (hs : p.steps = pg.steps) :
    Good p0 f0 v0 p' f ∧
      (((∀ x, r ≠ .Ok x) ∧ p' = p) ∨
       (∃ i : U32, r = .Ok i ∧ i.val = p.steps.val.length ∧ p0.steps.val.length ≤ i.val ∧ i.val < p'.steps.val.length ∧
         p'.steps.val.length = p.steps.val.length + 1 ∧ i ≠ opt_verify.seg.NONE)) :=
  good_push_edge (g.steps_eq hs) h

theorem good_push_step' {p0 pg p p' : Prod'} {f0 v0 f : U32} {kind : StepKind}
    {writes : alloc.vec.Vec opt_verify.seg.Write} {r : core.result.Result U32 U16}
    (g : Good p0 f0 v0 pg f) (h : mach_verify.segprod.push_step p kind writes = ok (r, p'))
    (hb : Bare kind) (hs : p.steps = pg.steps) :
    Good p0 f0 v0 p' f ∧
      ((r = .Err mach_verify.segprod.ERR_SEGMENT_SIZE ∧ p' = p) ∨
       (∃ i : U32, r = .Ok i ∧ i.val = p.steps.val.length ∧ p0.steps.val.length ≤ i.val ∧ i.val < p'.steps.val.length ∧
         p'.steps.val.length = p.steps.val.length + 1 ∧ i ≠ opt_verify.seg.NONE)) :=
  good_push_step (g.steps_eq hs) h hb

theorem good_link' {p0 pg p p' : Prod'} {f0 v0 f f' v i : U32}
    (g : Good p0 f0 v0 pg f) (h : mach_verify.segprod.link p f v i = ok (p', f'))
    (hs : p.steps = pg.steps) (hv : V p0 v0 p v)
    (hi1 : p0.steps.val.length ≤ i.val) (hi2 : i.val < p.steps.val.length)
    (hiN : i ≠ opt_verify.seg.NONE)
    (hi0 : v.val < p0.steps.val.length → i.val = p0.steps.val.length)
    (hif : f = opt_verify.seg.NONE → i.val = p0.steps.val.length) :
    Good p0 f0 v0 p' f' ∧ p'.steps.val.length = p.steps.val.length ∧ f' ≠ opt_verify.seg.NONE :=
  good_link (g.steps_eq hs) hv hi1 hi2 hiN hi0 hif h

theorem good_rt_clobbers' {p0 pg p p' : Prod'} {f0 v0 f f' v v' : U32} {keep : Slice U32}
    {r : core.result.Result Unit U16}
    (g : Good p0 f0 v0 pg f)
    (h : mach_verify.segprod.push_rt_clobbers p f v keep = ok (r, p', f', v'))
    (hs : p.steps = pg.steps) (hv : V p0 v0 p v)
    (h0 : v.val < p0.steps.val.length → p.steps.val.length = p0.steps.val.length)
    (hf0 : f = opt_verify.seg.NONE → p.steps.val.length = p0.steps.val.length) :
    Good p0 f0 v0 p' f' ∧ V p0 v0 p' v' ∧ p.steps.val.length ≤ p'.steps.val.length ∧
      (∀ u, r = .Ok u → p0.steps.val.length ≤ v'.val ∧ v'.val < p'.steps.val.length ∧
        f' ≠ opt_verify.seg.NONE) :=
  good_rt_clobbers (g.steps_eq hs) hv h0 hf0 h

/-! ## One `one_op` call -/

/-- The label position the producer's `label_at` reads. -/
def labelAt (p : Prod') (l : U32) : Nat :=
  match p.label_pos.val[l.val]? with
  | some x => x.val
  | none => mach_verify.segprod.NOPOS.val

/-- A task a call hands to `run_tasks`: an arm of a branch the call pushed, starting where the
branch's `Jcc` goes on that arm, at the call's stack offset. -/
structure TaskOK (p p' : Prod') (op : beamc_core.mach.MachOp) (pos : Usize) (sp : I64)
    (t : mach_verify.segprod.Task) : Prop where
  lo : p.steps.val.length ≤ t.fix_step.val
  hi : t.fix_step.val < p'.steps.val.length
  sp : t.sp = sp
  pos : ∃ cond label, op = .Jcc cond label ∧
    t.pos.val = if t.fix_then then labelAt p label else pos.val + 1
  ne : t.fix_step ≠ opt_verify.seg.NONE
  start : t.start = mach_verify.segprod.NOPOS
  armNone : ∀ b cd th el, t.fix_then = true → p'.steps.val[t.fix_step.val]? = some b →
    b.kind = .Branch cd th el → th = opt_verify.seg.NONE

/-- A call after which the walk goes on (`Goto`, or `Step`, before the walk pushes its step) pushed
nothing and keeps the pending step and the first one, or hands back one of its own steps as the
pending one (and then the first step is set). -/
abbrev GotoOk (p : Prod') (first prev : U32) (r : core.result.Result mach_verify.segprod.Op U16)
    (p' : Prod') (first' prev' : U32) : Prop :=
  ∀ o, r = .Ok o → o ≠ .Done →
    (p'.steps.val.length = p.steps.val.length ∧ prev' = prev ∧ first' = first) ∨
    (p.steps.val.length ≤ prev'.val ∧ prev'.val < p'.steps.val.length ∧
      first' ≠ opt_verify.seg.NONE)

/-- **What one call does to the links**: `Good`, the pending step handed back (`V`), the tasks it
adds (`TaskOK`), and `GotoOk`. -/
abbrev Lk (p : Prod') (first prev : U32) (op : beamc_core.mach.MachOp) (pos : Usize) (sp : I64)
    (r : core.result.Result mach_verify.segprod.Op U16) (p' : Prod') (first' prev' : U32)
    (sub sub' : alloc.vec.Vec mach_verify.segprod.Task) : Prop :=
  Good p first prev p' first' ∧ V p prev p' prev' ∧
    (∃ ts, sub'.val = sub.val ++ ts ∧ ∀ t ∈ ts, TaskOK p p' op pos sp t) ∧
    GotoOk p first prev r p' first' prev' ∧ (∀ k ws, r = .Ok (.Step k ws) → Bare k)

set_option hygiene false in
macro "lk_vtac" : tactic => `(tactic| (
  first
    | exact Or.inl rfl
    | (exact V.mono ‹_› (by (try dsimp only); omega))
    | exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩))

set_option hygiene false in
/-- Record the `Good` fact of a producer call `hx` on the current state. -/
macro "lk_step" : tactic => `(tactic| (
  first
    | (revert hx
       refine fun (hx : mach_verify.segprod.push_end _ _ = _) => ?_
       obtain ⟨r0, p1⟩ := x
       obtain ⟨hg, hpr⟩ := good_push_end' hg hx rfl
       rcases hpr with ⟨hr, hpe⟩ | ⟨i, hr, hiv, hi1, hi2, hl, hiN⟩ <;>
         (try dsimp only at hiv) <;>
         first
           | subst hr
           | (obtain ⟨e, rfl⟩ := err_of_ne_ok hr
              subst hpe))
    | (revert hx
       refine fun (hx : mach_verify.segprod.push_edge _ _ _ _ = _) => ?_
       obtain ⟨r0, p1⟩ := x
       obtain ⟨hg, hpr⟩ := good_push_edge' hg hx rfl
       rcases hpr with ⟨hr, hpe⟩ | ⟨i, hr, hiv, hi1, hi2, hl, hiN⟩ <;>
         (try dsimp only at hiv) <;>
         first
           | subst hr
           | (obtain ⟨e, rfl⟩ := err_of_ne_ok hr
              subst hpe))
    | (revert hx
       refine fun (hx : mach_verify.segprod.push_step _ _ _ = _) => ?_
       obtain ⟨r0, p1⟩ := x
       obtain ⟨hg, hpr⟩ := good_push_step' hg hx (by first | trivial | exact And.intro rfl rfl) rfl
       rcases hpr with ⟨hr, hpe⟩ | ⟨i, hr, hiv, hi1, hi2, hl, hiN⟩ <;>
         (try dsimp only at hiv) <;>
         (subst hr; try subst hpe))
    | (revert hx
       refine fun (hx : mach_verify.segprod.link _ _ _ _ = _) => ?_
       obtain ⟨p1, f1⟩ := x
       obtain ⟨hg, hl, hfN⟩ := good_link' hg hx rfl (by lk_vtac) (by (try dsimp only); omega)
         (by (try dsimp only); omega) (by assumption) (by (try dsimp only); intro _; omega)
         (by (try dsimp only)
             intro h0
             first | omega | exact absurd h0 (by assumption)))
    | (revert hx
       refine fun (hx : mach_verify.segprod.push_rt_clobbers _ _ _ _ = _) => ?_
       obtain ⟨r0, p1, f1, v1⟩ := x
       obtain ⟨hg, hv1, hl, hok⟩ := good_rt_clobbers' hg hx rfl (by lk_vtac)
         (by (try dsimp only); intro _; first | rfl | omega)
         (by (try dsimp only); intro _; first | rfl | omega)
       rcases r0 with u0 | e0 <;>
         first
           | (obtain ⟨hv2, hv3, hfN⟩ := hok _ rfl)
           | skip)
    | (revert hx
       refine fun (hx : mach_verify.segprod.float_un _ _ _ _ _ _ = _) => ?_
       have hso := float_un_so hx)
    | (revert hx
       refine fun (hx : mach_verify.segprod.call_bif_direct _ _ _ _ _ _ = _) => ?_
       have hso := call_bif_direct_so hx)
    | (revert hx
       refine fun (hx : mach_verify.segprod.rt_row_call _ _ _ _ _ _ _ = _) => ?_
       have hso := rt_row_call_so hx
       have hp1 := rt_row_call_p hx
       obtain ⟨r0, p1, a1⟩ := x
       dsimp only at hso hp1
       subst hp1)
    | (revert hx
       refine fun (hx : mach_verify.segprod.call_ind _ _ _ _ = _) => ?_
       rcases call_ind_cases hx with ⟨e0, rfl⟩ | ⟨i0, rfl⟩)
    | (revert hx
       refine fun (hx : core.result.Result.Insts.CoreOpsTry.branch _ = _) => ?_
       simp only [core.result.Result.Insts.CoreOpsTry.branch] at hx
       have ehx := Result.ok_injective hx
       subst ehx)
    | skip))

set_option hygiene false in
macro "lk_peel" : tactic => `(tactic| (
  rw [bind_eq_ok] at h
  obtain ⟨x, hx, h2⟩ := h
  lk_step <;>
    (try simp only [uncurry_eq] at h2
     try simp only at h2
     have h := h2
     clear h2)))

set_option hygiene false in
macro "lk_leaf" : tactic => `(tactic| (
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  refine ⟨hg.steps_eq rfl, ?_, ⟨[], by simp, by simp⟩, ?_, ?_⟩
  · lk_vtac
  · intro o hq hd
    first
      | (cases hq; done)
      | (cases hq; exact absurd rfl hd)
      | exact absurd hq (from_residual_ne ‹_› _)
      | exact .inl ⟨rfl, rfl, rfl⟩
      | exact .inr ⟨by omega, by omega, by assumption⟩
  · intro k ws hk
    first
      | (cases hk; done)
      | exact absurd hk (from_residual_ne ‹_› _)
      | exact (‹StepOnly _›).2 k ws hk
      | (cases hk; first | trivial | exact And.intro rfl rfl)))

set_option hygiene false in
macro "lk_auto" : tactic => `(tactic| (
  have hg := good_refl p first prev
  repeat' (first
    | lk_leaf
    | lk_peel
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))


set_option hygiene false in
macro "lk_leaf6" : tactic => `(tactic| (
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  refine ⟨hg.steps_eq rfl, ?_, ⟨[], by simp, by simp⟩, ?_, ?_⟩
  · lk_vtac
  · intro o hq hd
    first
      | (cases hq; done)
      | (cases hq; exact absurd rfl hd)
      | exact absurd hq (from_residual_ne ‹_› _)
      | exact .inl ⟨rfl, rfl, rfl⟩
      | exact .inr ⟨by omega, by omega, by assumption⟩
  · intro k ws hk
    first
      | (cases hk; done)
      | exact absurd hk (from_residual_ne ‹_› _)
      | exact (‹StepOnly _›).2 k ws hk
      | (cases hk; first | trivial | exact And.intro rfl rfl)))

set_option hygiene false in
macro "lk_auto6" : tactic => `(tactic| (
  have hg := good_refl p first prev
  repeat' (first
    | lk_leaf6
    | lk_peel
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option hygiene false in
macro "lk_leaf5" : tactic => `(tactic| (
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  refine ⟨hg.steps_eq rfl, ?_, ⟨[], by simp, by simp⟩, ?_, ?_⟩
  · lk_vtac
  · intro o hq hd
    first
      | (cases hq; done)
      | (cases hq; exact absurd rfl hd)
      | exact absurd hq (from_residual_ne ‹_› _)
      | exact .inl ⟨rfl, rfl, rfl⟩
      | exact .inr ⟨by omega, by omega, by assumption⟩
  · intro k ws hk
    first
      | (cases hk; done)
      | exact absurd hk (from_residual_ne ‹_› _)
      | exact (‹StepOnly _›).2 k ws hk
      | (cases hk; first | trivial | exact And.intro rfl rfl)))

set_option hygiene false in
macro "lk_auto5" : tactic => `(tactic| (
  have hg := good_refl p first prev
  repeat' (first
    | lk_leaf5
    | lk_peel
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

/-! ### `apply_mfa_tail` -/

set_option maxHeartbeats 3000000 in
/-- It hands no step back. -/
theorem apply_mfa_tail_nst {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {first prev first' prev' : U32} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_tail p mf ar pos s first prev op lead = ok (r, p', ar', first', prev')) :
    ∀ k ws, r ≠ .Ok (.Step k ws) := by
  unfold mach_verify.segprod.apply_tail at h
  repeat' (first
    | (have e := ok_fst h
       subst e
       intro k ws hk
       first | (cases hk; done) | exact absurd hk (from_residual_ne ‹_› _))
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))

set_option maxHeartbeats 3000000 in
/-- **`apply_tail`**: a barrier, the frame exit's `Float` and an `End`, linked in a row after the pending step. -/
theorem apply_mfa_tail_lk {op : beamc_core.mach.MachOp} {sub : alloc.vec.Vec mach_verify.segprod.Task}
    {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {first prev first' prev' : U32} {bar : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_tail p mf ar pos s first prev bar lead = ok (r, p', ar', first', prev')) :
    Lk p first prev op pos s r p' first' prev' sub sub := by
  unfold mach_verify.segprod.apply_tail at h
  lk_auto5

/-- What `apply_handler_call` returns: an error leaving `p`, or the `B_CALL_APPLY` barrier with `imm = [1]` and `resolver_pos := pos`. -/
theorem apply_handler_call_cases {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {bar : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_handler_call p mf ar pos s bar lead = ok (r, p', ar')) :
    ((∃ e, r = .Err e) ∧ p' = p) ∨
      ∃ args v roots ws, r = .Ok (.Step (.Barrier bar v args roots) ws) ∧
        p' = { p with resolved := none, resolver_pos := pos } := by
  unfold mach_verify.segprod.apply_handler_call at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl ⟨⟨_, rfl⟩, rfl⟩
  | some k =>
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .inl ⟨⟨_, rfl⟩, rfl⟩
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨r0, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
        cases cf with
        | Break res =>
          obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
          cases r0 <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          subst hcf
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hr1
          subst hr1
          exact .inl ⟨⟨_, rfl⟩, rfl⟩
        | Continue args =>
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨ws, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨roots, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
          exact .inr ⟨args, v, roots, ws, rfl, rfl⟩
      · obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
        exact .inl ⟨⟨_, rfl⟩, rfl⟩

/-- **`apply_handler_call`** pushes no step: the pending one and the first stay. -/
theorem apply_handler_call_lk {op : beamc_core.mach.MachOp} {first prev : U32}
    {sub : alloc.vec.Vec mach_verify.segprod.Task} {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {bar : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_handler_call p mf ar pos s bar lead = ok (r, p', ar')) :
    Lk p first prev op pos s r p' first prev sub sub := by
  have so : StepOnly r := by
    rcases apply_handler_call_cases h with ⟨⟨_, rfl⟩, -⟩ | ⟨_, _, _, _, rfl, -⟩
    · exact ⟨nofun, nofun⟩
    · exact ⟨nofun, fun _ _ hk => by cases hk; trivial⟩
  have same : p'.steps = p.steps := by
    rcases apply_handler_call_cases h with ⟨-, rfl⟩ | ⟨_, _, _, _, -, rfl⟩ <;> rfl
  exact ⟨(good_refl p first prev).steps_eq same, .inl rfl, ⟨[], by simp, by simp⟩,
    fun _ _ _ => .inl ⟨by rw [same], rfl, rfl⟩, so.2⟩

/-- **`apply_call`** pushes no step: the pending one and the first stay. -/
theorem apply_mfa_call_lk {op : beamc_core.mach.MachOp} {first prev : U32}
    {sub : alloc.vec.Vec mach_verify.segprod.Task} {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {bar : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_call p mf ar pos s bar lead = ok (r, p', ar')) :
    Lk p first prev op pos s r p' first prev sub sub := by
  have so := apply_mfa_call_so h
  have same : p'.steps = p.steps := by
    rcases apply_mfa_call_cases h with ⟨-, rfl⟩ | ⟨_, _, _, -, rfl⟩ <;> rfl
  exact ⟨(good_refl p first prev).steps_eq same, .inl rfl, ⟨[], by simp, by simp⟩,
    fun _ _ _ => .inl ⟨by rw [same], rfl, rfl⟩, so.2⟩

section
variable {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
  {atoms : Slice String} {ar ar' : XA} {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
  {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {k : U32}

/-- **A `CallRt ApplyMfa` that hands a step back** is a dynamic call's (normal or `try/catch` handler): its step is the
`B_CALL_APPLY` barrier, and the call pushed nothing itself. -/
theorem one_op_applyMfa_step {kind : StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .ApplyMfa k) pos sp start onPath first prev sub =
      ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    (mach_verify.segprod.resolver_call_at p mf pos = ok true ∨
      mach_verify.segprod.resolver_handler_call_at p mf pos = ok true) ∧
      p' = { p with resolved := none, resolver_pos := pos } ∧ sp' = sp ∧
      ∃ imm args roots, mach_verify.segprod.Op.Step kind ws =
        .Step (.Barrier mach_verify.segprod.B_CALL_APPLY imm args roots) ws := by
  obtain ⟨⟨-, -, h1⟩ | ⟨-, hh, h1, -, -⟩ | ⟨hb, h1, -, -⟩, hs, -, -⟩ := one_op_applyMfa h
  · exact absurd rfl (apply_mfa_tail_nst h1 _ _)
  · rcases apply_handler_call_cases h1 with ⟨⟨_, e⟩, -⟩ | ⟨args, v, roots, ws', e, hp⟩
    · cases e
    · cases e
      exact ⟨.inr hh, hp, hs, v, args, roots, rfl⟩
  · rcases apply_mfa_call_cases h1 with ⟨⟨_, e⟩, -⟩ | ⟨args, roots, ws', e, hp⟩
    · cases e
    · cases e
      exact ⟨.inl hb, hp, hs, alloc.vec.Vec.new Std.U64, args, roots, rfl⟩

/-- **A `CallRt ApplyMfa` that ends the walk** is a tail call's. -/
theorem one_op_applyMfa_done
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .ApplyMfa k) pos sp start onPath first prev sub =
      ok (.Ok .Done, p', ar', sp', onPath', first', prev', sub')) :
    mach_verify.segprod.apply_tail p mf ar pos sp first prev mach_verify.segprod.B_TAIL_APPLY 2#usize =
      ok (.Ok .Done, p', ar', first', prev') ∧
      sp' = sp ∧ onPath' = onPath ∧ sub' = sub := by
  obtain ⟨⟨-, -, h1⟩ | ⟨-, -, h1, -, -⟩ | ⟨-, h1, -, -⟩, hs⟩ := one_op_applyMfa h
  · exact ⟨h1, hs⟩
  · rcases apply_handler_call_cases h1 with ⟨⟨_, e⟩, -⟩ | ⟨_, _, _, _, e, -⟩ <;> cases e
  · rcases apply_mfa_call_cases h1 with ⟨⟨_, e⟩, -⟩ | ⟨_, _, _, e, -⟩ <;> cases e

/-- **A `CallRt ApplyFun` that hands a step back** is a dynamic call's: its step is the `B_CALL_FUN` barrier. -/
theorem one_op_applyFun_step {kind : StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .ApplyFun k) pos sp start onPath first prev sub =
      ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    mach_verify.segprod.resolver_call_at p mf pos = ok true ∧
      mach_verify.segprod.apply_call p mf ar pos sp mach_verify.segprod.B_CALL_FUN 1#usize =
        ok (.Ok (.Step kind ws), p', ar') ∧
      p' = { p with resolved := none, resolver_pos := pos } ∧ sp' = sp ∧
      ∃ args roots, mach_verify.segprod.Op.Step kind ws =
        .Step (.Barrier mach_verify.segprod.B_CALL_FUN (alloc.vec.Vec.new Std.U64) args roots) ws := by
  obtain ⟨⟨-, h1⟩ | ⟨hb, h1, -, -⟩, hs, -, -⟩ := one_op_applyFun h
  · exact absurd rfl (apply_mfa_tail_nst h1 _ _)
  · rcases apply_mfa_call_cases h1 with ⟨⟨_, e⟩, -⟩ | ⟨args, roots, ws', e, hp⟩
    · cases e
    · cases e
      exact ⟨hb, h1, hp, hs, args, roots, rfl⟩

/-- **A `CallRt ApplyFun` that ends the walk** is a tail call's. -/
theorem one_op_applyFun_done
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .ApplyFun k) pos sp start onPath first prev sub =
      ok (.Ok .Done, p', ar', sp', onPath', first', prev', sub')) :
    mach_verify.segprod.apply_tail p mf ar pos sp first prev mach_verify.segprod.B_TAIL_FUN 1#usize =
      ok (.Ok .Done, p', ar', first', prev') ∧
      sp' = sp ∧ onPath' = onPath ∧ sub' = sub := by
  obtain ⟨⟨-, h1⟩ | ⟨-, h1, -, -⟩, hs⟩ := one_op_applyFun h
  · exact ⟨h1, hs⟩
  · rcases apply_mfa_call_cases h1 with ⟨⟨_, e⟩, -⟩ | ⟨_, _, _, e, -⟩ <;> cases e

end

/-! ### `jcc` -/

theorem label_at_val {p : Prod'} {l : U32} {x : Usize}
    (h : mach_verify.segprod.label_at p l = ok x) (hx : x ≠ mach_verify.segprod.NOPOS) :
    x.val = labelAt p l := by
  unfold mach_verify.segprod.label_at at h
  obtain ⟨i, hi, h1⟩ := (bind_eq_ok _ _ _).mp h
  have hiv : i.val = l.val := by
    simp only [lift] at hi
    rw [← Result.ok_injective hi]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  by_cases c : i < alloc.vec.Vec.len p.label_pos
  · rw [if_pos c] at h1
    obtain ⟨i2, hi2, h2⟩ := (bind_eq_ok _ _ _).mp h1
    have hi2v : i2 = i := by
      simp only [lift] at hi hi2
      rw [← Result.ok_injective hi, ← Result.ok_injective hi2]
    subst hi2v
    obtain ⟨hlt, hv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h2
    unfold labelAt
    rw [← hiv, List.getElem?_eq_getElem hlt, hv]
  · rw [if_neg c] at h1
    exact absurd (Result.ok_injective h1).symm hx

/-- Rewriting a new step's kind to one whose arms are new steps keeps `Good`. -/
theorem good_setKind {p0 p : Prod'} {f0 v0 f : U32} (g : Good p0 f0 v0 p f) {i : Usize}
    {ss : SymStep} {back : SymStep → alloc.vec.Vec SymStep}
    (hidx : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice SymStep) p.steps i =
      ok (ss, back))
    (hi : p0.steps.val.length ≤ i.val) {sk : StepKind}
    (ha : ArmsIn p0.steps.val.length p.steps.val.length sk) :
    Good p0 f0 v0 { p with steps := back { ss with kind := sk } } f := by
  obtain ⟨hlt, hss, hset⟩ := index_mut_elem hidx
  have e : (back { ss with kind := sk }).val = p.steps.val.set i.val { ss with kind := sk } :=
    hset _
  have hl : (back { ss with kind := sk }).val.length = p.steps.val.length := by rw [e]; simp
  refine ⟨?_, fun j b0 hj h0 => ?_, fun j b hj h0 => ?_, ?_, fun h => ?_⟩
  rotate_right
  · show (back _).val.length ≤ _; rw [hl]; exact g.cap h
  · show _ ≤ (back _).val.length; rw [hl]; exact g.len
  · obtain ⟨b, hb, hk, hn⟩ := g.old j b0 hj h0
    show ∃ b, (back _).val[j]? = some b ∧ _
    rw [e, List.getElem?_set_ne (by omega), List.length_set]
    exact ⟨b, hb, hk, hn⟩
  · show Tgt _ (back _).val.length _ ∧ ArmsIn _ (back _).val.length _
    change (back _).val[j]? = some b at h0
    rw [hl]
    by_cases hj' : j = i.val
    · subst hj'
      rw [e, List.getElem?_set_self hlt] at h0
      cases h0
      obtain ⟨t, -⟩ := g.new i.val ss hj (by rw [hss]; exact List.getElem?_eq_getElem hlt)
      exact ⟨t, ha⟩
    · rw [e, List.getElem?_set_ne (Ne.symm hj')] at h0
      exact g.new j b hj h0
  · show _ ∧ (_ → _ ∨ (_ ∧ _ < (back _).val.length))
    rw [hl]; exact g.first

theorem good_setNext {p0 p : Prod'} {f0 v0 f : U32} (g : Good p0 f0 v0 p f) {i : Usize}
    {ss : SymStep} {back : SymStep → alloc.vec.Vec SymStep}
    (hidx : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice SymStep) p.steps i =
      ok (ss, back))
    (hi : p0.steps.val.length ≤ i.val) {nx : U32}
    (ht : Tgt p0.steps.val.length p.steps.val.length nx) :
    Good p0 f0 v0 { p with steps := back { ss with next := nx } } f := by
  obtain ⟨hlt, hss, hset⟩ := index_mut_elem hidx
  have e : (back { ss with next := nx }).val = p.steps.val.set i.val { ss with next := nx } :=
    hset _
  have hl : (back { ss with next := nx }).val.length = p.steps.val.length := by rw [e]; simp
  refine ⟨?_, fun j b0 hj h0 => ?_, fun j b hj h0 => ?_, ?_, fun h => ?_⟩
  rotate_right
  · show (back _).val.length ≤ _; rw [hl]; exact g.cap h
  · show _ ≤ (back _).val.length; rw [hl]; exact g.len
  · obtain ⟨b, hb, hk, hn⟩ := g.old j b0 hj h0
    show ∃ b, (back _).val[j]? = some b ∧ _
    rw [e, List.getElem?_set_ne (by omega), List.length_set]
    exact ⟨b, hb, hk, hn⟩
  · show Tgt _ (back _).val.length _ ∧ ArmsIn _ (back _).val.length _
    change (back _).val[j]? = some b at h0
    rw [hl]
    by_cases hj' : j = i.val
    · subst hj'
      rw [e, List.getElem?_set_self hlt] at h0
      cases h0
      obtain ⟨-, ha⟩ := g.new i.val ss hj (by rw [hss]; exact List.getElem?_eq_getElem hlt)
      exact ⟨ht, ha⟩
    · rw [e, List.getElem?_set_ne (Ne.symm hj')] at h0
      exact g.new j b hj h0
  · show _ ∧ (_ → _ ∨ (_ ∧ _ < (back _).val.length))
    rw [hl]; exact g.first

set_option maxHeartbeats 3000000 in
/-- **`jcc`**: a T6 stub (one clobber, one `Gc`, then an edge or a `Goto`), a folded check
(`Goto (pos + 1)`, nothing pushed), or one branch linked after the pending step whose arms are
the cut edge it pushes or the two tasks it hands back. -/
theorem jcc_lk {p p' : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {sp : I64} {cond : beamc_core.mach.Cond} {label : U32}
    {onPath : alloc.vec.Vec U32} {first prev first' prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.jcc p mf ar pos sp cond label onPath first prev sub =
      ok (r, p', ar', first', prev', sub')) :
    Lk p first prev (.Jcc cond label) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  clear h
  cases o with
  | some stub =>
    simp only at h1
    have h := h1
    clear h1
    lk_auto6
  | none =>
    simp only at h1
    obtain ⟨tp, htp, h2⟩ := (bind_eq_ok _ _ _).mp h1
    clear h1
    by_cases c : tp = mach_verify.segprod.NOPOS
    · rw [if_pos c] at h2
      have h := h2
      clear h2
      lk_auto6
    · rw [if_neg c] at h2
      obtain ⟨x, hp1, h3⟩ := (bind_eq_ok _ _ _).mp h2
      clear h2
      have e1 : x.1 = p := by
        obtain ⟨p1, mf1, fold⟩ := x
        by_cases c1 : pos > 0#usize
        · rw [if_pos c1] at hp1
          obtain ⟨b, -, hp2⟩ := (bind_eq_ok _ _ _).mp hp1
          by_cases c2 : b = true
          · rw [if_pos c2] at hp2
            obtain ⟨_, -, hp3⟩ := (bind_eq_ok _ _ _).mp hp2
            obtain ⟨mo, -, hp4⟩ := (bind_eq_ok _ _ _).mp hp3
            obtain ⟨⟨p2, b1⟩, hmo, hp5⟩ := (bind_eq_ok _ _ _).mp hp4
            have e := ok_fst hp5
            subst e
            cases mo <;> simp only at hmo <;>
              first
                | exact (ok_fst hmo).symm
                | (obtain ⟨_, -, hmo'⟩ := (bind_eq_ok _ _ _).mp hmo; exact (ok_fst hmo').symm)
          · rw [if_neg c2] at hp2
            exact (ok_fst hp2).symm
        · rw [if_neg c1] at hp1
          exact (ok_fst hp1).symm
      obtain ⟨p1, mf1, fold⟩ := x
      simp only at e1
      have e1' : p = p1 := e1.symm
      subst e1'
      clear hp1
      simp only [uncurry_eq] at h3
      by_cases hf : fold = true
      · rw [if_pos hf] at h3
        have h := h3
        clear h3
        lk_auto6
      · rw [if_neg hf] at h3
        obtain ⟨exc, -, h4⟩ := (bind_eq_ok _ _ _).mp h3
        obtain ⟨n, -, h5⟩ := (bind_eq_ok _ _ _).mp h4
        obtain ⟨⟨fl, ar1⟩, -, h6⟩ := (bind_eq_ok _ _ _).mp h5
        simp only [uncurry_eq] at h6
        obtain ⟨ci, -, h7⟩ := (bind_eq_ok _ _ _).mp h6
        obtain ⟨⟨cn, ar2⟩, -, h8⟩ := (bind_eq_ok _ _ _).mp h7
        simp only [uncurry_eq] at h8
        obtain ⟨⟨r0, p2⟩, hp2, h9⟩ := (bind_eq_ok _ _ _).mp h8
        simp only [uncurry_eq] at h9
        clear h3 h4 h5 h6 h7 h8
        obtain ⟨g2, hpr⟩ := good_push_step (good_refl p first prev) hp2 (And.intro rfl rfl)
        rcases hpr with ⟨hr, hpe⟩ | ⟨b, hr, hb0, hb1, hb2, hl2, hbN⟩
        · subst hr
          rw [hpe] at h9
          have h := h9
          clear h9
          lk_auto6
        · subst hr
          obtain ⟨cf, hcf, h10⟩ := (bind_eq_ok _ _ _).mp h9
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          cases Result.ok_injective hcf
          simp only at h10
          obtain ⟨p3, hp3, h11⟩ := (bind_eq_ok _ _ _).mp h10
          have hs3 : p3.steps = p2.steps := by
            split at hp3
            · obtain ⟨v, -, hp3'⟩ := (bind_eq_ok _ _ _).mp hp3
              rw [← Result.ok_injective hp3']
            · rw [← Result.ok_injective hp3]
          have g3 : Good p first prev p3 first := g2.steps_eq hs3
          have hl3 : p3.steps.val.length = p2.steps.val.length := by rw [hs3]
          obtain ⟨⟨p4, f4⟩, hp4, h12⟩ := (bind_eq_ok _ _ _).mp h11
          simp only [uncurry_eq] at h12
          obtain ⟨g4, hl4, -⟩ := good_link g3 (Or.inl rfl) hb1 (by omega) hbN
            (fun _ => hb0) (fun _ => hb0) hp4
          obtain ⟨bc, -, h13⟩ := (bind_eq_ok _ _ _).mp h12
          clear h9 h10 h11 h12
          by_cases hcut : (bc != opt_verify.seg.NONE) = true
          · rw [if_pos hcut] at h13
            obtain ⟨⟨mf2, hj⟩, -, h14⟩ := (bind_eq_ok _ _ _).mp h13
            simp only [uncurry_apply_pair] at h14
            by_cases hhj : hj = true
            · rw [if_pos hhj] at h14
              obtain ⟨i1, -, h14⟩ := (bind_eq_ok _ _ _).mp h14
              obtain ⟨v, -, h14⟩ := (bind_eq_ok _ _ _).mp h14
              obtain ⟨⟨r1, p5⟩, hp5, h14⟩ := (bind_eq_ok _ _ _).mp h14
              simp only [uncurry_apply_pair] at h14
              obtain ⟨g5, hr1⟩ := good_push_step g4 hp5 (by simp [Bare])
              rcases hr1 with ⟨hr1e, hp5e⟩ | ⟨val1, hr1e, hcl1, hcl2, hcl3, hcl4, hclN⟩
              · subst hr1e hp5e
                rw [hp5] at h14
                simp only [Std.bind_ok, uncurry_apply_pair] at h14
                obtain ⟨cf1, hcf1, h15⟩ := (bind_eq_ok _ _ _).mp h14
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
                cases Result.ok_injective hcf1
                simp only at h15
                obtain ⟨r2, hr2, h16⟩ := (bind_eq_ok _ _ _).mp h15
                have e := Result.ok_injective h16
                simp only [Prod.mk.injEq] at e
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
                exact ⟨g5, .inl rfl, ⟨[], by simp, by simp⟩,
                  fun q hq _ => absurd hq (from_residual_ne hr2 _),
                  fun k ws hk => absurd hk (from_residual_ne hr2 _)⟩
              · subst hr1e
                rw [show core.result.Result.Insts.CoreOpsTry.branch
                  (core.result.Result.Ok val1 : core.result.Result U32 U16) =
                  ok (core.ops.control_flow.ControlFlow.Continue val1) from rfl] at h14
                simp only [Std.bind_ok] at h14
                obtain ⟨⟨r2, p6⟩, hp6, h14⟩ := (bind_eq_ok _ _ _).mp h14
                simp only [uncurry_apply_pair] at h14
                obtain ⟨g6, hpr6⟩ := good_push_edge g5 hp6
                rcases hpr6 with ⟨hr2, hpe6⟩ | ⟨e, hr2, -, he1, he2, hl6, -⟩
                · subst hpe6
                  cases r2 with
                  | Ok i => exact absurd rfl (hr2 i)
                  | Err er =>
                    obtain ⟨cf2, hcf2, h15⟩ := (bind_eq_ok _ _ _).mp h14
                    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
                    cases Result.ok_injective hcf2
                    simp only at h15
                    obtain ⟨r3, hr3, h16⟩ := (bind_eq_ok _ _ _).mp h15
                    have e := Result.ok_injective h16
                    simp only [Prod.mk.injEq] at e
                    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
                    exact ⟨g6, .inl rfl, ⟨[], by simp, by simp⟩,
                      fun q hq _ => absurd hq (from_residual_ne hr3 _),
                      fun k ws hk => absurd hk (from_residual_ne hr3 _)⟩
                · subst hr2
                  obtain ⟨cf2, hcf2, h15⟩ := (bind_eq_ok _ _ _).mp h14
                  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
                  cases Result.ok_injective hcf2
                  simp only at h15
                  obtain ⟨i2, hi2, h16⟩ := (bind_eq_ok _ _ _).mp h15
                  have hi2v : i2.val = val1.val := by
                    simp only [lift] at hi2
                    rw [← Result.ok_injective hi2]
                    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
                  obtain ⟨⟨ssc, backc⟩, hmc, h16⟩ := (bind_eq_ok _ _ _).mp h16
                  obtain ⟨i3, hi3, h16⟩ := (bind_eq_ok _ _ _).mp h16
                  have hi3v : i3.val = b.val := by
                    simp only [lift] at hi3
                    rw [← Result.ok_injective hi3]
                    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
                  obtain ⟨⟨ss1, back1⟩, hm1, h16⟩ := (bind_eq_ok _ _ _).mp h16
                  obtain ⟨sk, hsk, h16⟩ := (bind_eq_ok _ _ _).mp h16
                  obtain ⟨i4, hi4, h16⟩ := (bind_eq_ok _ _ _).mp h16
                  obtain ⟨v, -, h16⟩ := (bind_eq_ok _ _ _).mp h16
                  obtain ⟨sub1, hsub1, h16⟩ := (bind_eq_ok _ _ _).mp h16
                  have ee := Result.ok_injective h16
                  simp only [Prod.mk.injEq] at ee
                  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := ee
                  have g6c := good_setNext g6 hmc (by omega) (nx := e) (.inr ⟨he1, he2⟩)
                  have hlc : (backc { ssc with next := e }).val.length = p6.steps.val.length := by
                    rw [(index_mut_elem hmc).2.2 { ssc with next := e }, List.length_set]
                  obtain ⟨hlt1, hss1, hset1⟩ := index_mut_elem hm1
                  have ha0 : ArmsIn p.steps.val.length (backc { ssc with next := e }).val.length ss1.kind :=
                    (g6c.new i3.val ss1 (by omega) (by rw [List.getElem?_eq_getElem hlt1, ← hss1])).2
                  rw [hlc] at ha0
                  have ha : ArmsIn p.steps.val.length (backc { ssc with next := e }).val.length sk := by
                    rw [hlc]
                    generalize ss1.kind = k at hsk ha0
                    cases k <;> simp only at hsk <;> (have e' := Result.ok_injective hsk; subst e') <;>
                      simp only [ArmsIn] at ha0 ⊢ <;> first | trivial | exact ⟨.inr ⟨by omega, by omega⟩, ha0.2⟩
                  refine ⟨good_setKind g6c hm1 (by omega) ha, .inl rfl, ⟨_, vec_push_ok hsub1, ?_⟩,
                    fun q hq hd => (by cases hq; exact absurd rfl hd), fun k ws hk => (by cases hk)⟩
                  intro t ht
                  simp only [List.mem_singleton] at ht
                  subst ht
                  have hi4v : i4.val = pos.val + 1 := by
                    have := UScalar.add_equiv pos 1#usize
                    rw [hi4] at this; simp at this; omega
                  refine ⟨hb1, ?_, rfl, ⟨cond, label, rfl, ?_⟩, hbN, rfl⟩
                  · show b.val < (back1 _).val.length
                    simp only [hset1, List.length_set]
                    omega
                  · simp [hi4v]
                  · intro _ _ _ _ hft; cases hft
            · rw [if_neg hhj] at h14
              obtain ⟨⟨r1, p5⟩, hp5, h14⟩ := (bind_eq_ok _ _ _).mp h14
              simp only [uncurry_eq] at h14
              obtain ⟨g5, hpr5⟩ := good_push_edge g4 hp5
              rcases hpr5 with ⟨hr1, hpe5⟩ | ⟨e, hr1, -, he1, he2, hl5, -⟩
              · subst hpe5
                cases r1 with
                | Ok i => exact absurd rfl (hr1 i)
                | Err er =>
                  obtain ⟨cf, hcf, h15⟩ := (bind_eq_ok _ _ _).mp h14
                  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
                  cases Result.ok_injective hcf
                  simp only at h15
                  obtain ⟨r3, hr3, h16⟩ := (bind_eq_ok _ _ _).mp h15
                  have e := Result.ok_injective h16
                  simp only [Prod.mk.injEq] at e
                  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
                  exact ⟨g5, .inl rfl, ⟨[], by simp, by simp⟩,
                    fun q hq _ => absurd hq (from_residual_ne hr3 _),
                    fun k ws hk => absurd hk (from_residual_ne hr3 _)⟩
              · subst hr1
                obtain ⟨cf, hcf, h15⟩ := (bind_eq_ok _ _ _).mp h14
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
                cases Result.ok_injective hcf
                simp only at h15
                obtain ⟨i1, hi1, h16⟩ := (bind_eq_ok _ _ _).mp h15
                have hi1v : i1.val = b.val := by
                  simp only [lift] at hi1
                  rw [← Result.ok_injective hi1]
                  exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
                obtain ⟨⟨ss, back⟩, hidx, h17⟩ := (bind_eq_ok _ _ _).mp h16
                simp only [uncurry_eq] at h17
                obtain ⟨sk, hsk, h18⟩ := (bind_eq_ok _ _ _).mp h17
                obtain ⟨i2, hi2, h19⟩ := (bind_eq_ok _ _ _).mp h18
                obtain ⟨v, -, h20⟩ := (bind_eq_ok _ _ _).mp h19
                obtain ⟨sub1, hsub1, h21⟩ := (bind_eq_ok _ _ _).mp h20
                have e := Result.ok_injective h21
                simp only [Prod.mk.injEq] at e
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
                obtain ⟨hlt, hss, -⟩ := index_mut_elem hidx
                have ha0 : ArmsIn p.steps.val.length p5.steps.val.length ss.kind :=
                  (g5.new i1.val ss (by omega) (by rw [hss]; exact List.getElem?_eq_getElem hlt)).2
                have ha : ArmsIn p.steps.val.length p5.steps.val.length sk := by
                  generalize ss.kind = k at hsk ha0
                  cases k <;> simp only at hsk <;> (have e := Result.ok_injective hsk; subst e) <;>
                    simp only [ArmsIn] at ha0 ⊢ <;> first | trivial | exact ⟨.inr ⟨he1, he2⟩, ha0.2⟩
                refine ⟨good_setKind g5 hidx (by omega) ha, .inl rfl, ⟨_, vec_push_ok hsub1, ?_⟩,
                  fun q hq hd => (by cases hq; exact absurd rfl hd), fun k ws hk => (by cases hk)⟩
                intro t ht
                simp only [List.mem_singleton] at ht
                subst ht
                have hi2v : i2.val = pos.val + 1 := by
                  have := UScalar.add_equiv pos 1#usize
                  rw [hi2] at this; simp at this; omega
                refine ⟨hb1, ?_, rfl, ⟨cond, label, rfl, ?_⟩, hbN, rfl⟩
                · show b.val < (back _).val.length
                  obtain ⟨-, -, hset⟩ := index_mut_elem hidx
                  simp only [hset, List.length_set]; omega
                · simp [hi2v]
                · intro _ _ _ _ hft; cases hft
          · rw [if_neg hcut] at h13
            obtain ⟨v, -, h14⟩ := (bind_eq_ok _ _ _).mp h13
            obtain ⟨sub1, hsub1, h15⟩ := (bind_eq_ok _ _ _).mp h14
            obtain ⟨i1, hi1, h16⟩ := (bind_eq_ok _ _ _).mp h15
            obtain ⟨sub2, hsub2, h17⟩ := (bind_eq_ok _ _ _).mp h16
            have e := Result.ok_injective h17
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
            have hi1v : i1.val = pos.val + 1 := by
              have := UScalar.add_equiv pos 1#usize
              rw [hi1] at this; simp at this; omega
            have htpv := label_at_val htp c
            refine ⟨g4, .inl rfl, ⟨_, by rw [vec_push_ok hsub2, vec_push_ok hsub1]; exact List.append_assoc _ _ _, ?_⟩,
              fun q hq hd => (by cases hq; exact absurd rfl hd), fun k ws hk => (by cases hk)⟩
            intro t ht
            simp only [List.mem_append, List.mem_singleton] at ht
            have hb_none : ∀ st cd th el, p4.steps.val[b.val]? = some st →
                st.kind = .Branch cd th el → th = opt_verify.seg.NONE := by
              intro st cd th el hst hkb
              have hb2_kind : ∀ st2, p2.steps.val[b.val]? = some st2 → st2.kind = .Branch cond opt_verify.seg.NONE opt_verify.seg.NONE := by
                intro st2 hst2
                rcases push_step_ok hp2 with ⟨_, e2⟩ | ⟨i', hi', hi'v, hs2, -, -⟩
                · cases hr
                · have hbv : b.val = p.steps.val.length := by rw [← Result.ok_injective hi' ▸ hr]; exact hi'v
                  rw [hs2, hbv, List.getElem?_append_right (le_refl _)] at hst2
                  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hst2
                  rw [← hst2]
              obtain ⟨-, -, -, hn4, hs4⟩ := link_ok hp4
              by_cases hpv : prev = opt_verify.seg.NONE
              · rw [hn4 hpv, hs3] at hst
                have hk := hb2_kind st hst; rw [hk] at hkb; cases hkb; rfl
              · obtain ⟨hlt4, hset4⟩ := hs4 hpv
                rw [hset4] at hst
                by_cases hbeq : b.val = prev.val
                · rw [hbeq, List.getElem?_set_self hlt4] at hst
                  cases hst
                  have hst3 : p3.steps.val[prev.val]? = some p3.steps.val[prev.val] := List.getElem?_eq_getElem hlt4
                  rw [hs3, ← hbeq] at hst3
                  have hk := hb2_kind _ hst3
                  dsimp only at hkb; rw [hk] at hkb; cases hkb; rfl
                · rw [List.getElem?_set_ne hbeq, hs3] at hst
                  have hk := hb2_kind st hst; rw [hk] at hkb; cases hkb; rfl
            rcases ht with rfl | rfl
            · exact ⟨hb1, by dsimp only; omega, rfl, ⟨cond, label, rfl, by simp [htpv]⟩, hbN, rfl,
                fun st cd th el _ hst hkb => hb_none st cd th el hst hkb⟩
            · exact ⟨hb1, by dsimp only; omega, rfl, ⟨cond, label, rfl, by simp [hi1v]⟩, hbN, rfl,
                fun _ _ _ _ hft => by cases hft⟩

set_option maxHeartbeats 1000000 in
theorem one_op_lk_Jcc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jcc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.Jcc x0 x1) pos sp r p' first' prev' sub sub' := by
  rcases one_op_jcc_split h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, hr⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, _, _, _, _, hr⟩ | ⟨h1, rfl, rfl⟩
  · exact ⟨good_refl _ _ _, .inl rfl, ⟨[], by simp, fun t ht => by simp at ht⟩, fun _ _ _ => .inl ⟨rfl, rfl, rfl⟩,
      fun k ws hk => absurd hk (past_check_noStep hr k ws)⟩
  · exact ⟨good_refl _ _ _, .inl rfl, ⟨[], by simp, fun t ht => by simp at ht⟩, fun _ _ _ => .inl ⟨rfl, rfl, rfl⟩,
      fun k ws hk => by rw [hr] at hk; cases hk⟩
  · exact jcc_lk h1

set_option maxHeartbeats 1000000 in
theorem one_op_lk_Label {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Label x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.Label x0) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_MovRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.MovRR x0 x1) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_MovRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.MovRI x0 x1) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_Load {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Load x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.Load x0 x1 x2) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_Store {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Store x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.Store x0 x1 x2) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_Lea {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Lea x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.Lea x0 x1 x2) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_AluRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRR x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.AluRR x0 x1 x2) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_AluRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRI x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.AluRI x0 x1 x2) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_MulOvf {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MulOvf x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.MulOvf x0 x1) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_Shift {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Shift x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.Shift x0 x1 x2) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_CmpRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.CmpRR x0 x1) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_CmpRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.CmpRI x0 x1) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_SetCC {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.SetCC x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.SetCC x0 x1) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_Jmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jmp x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.Jmp x0) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_DivRem {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.DivRem x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.DivRem x0) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
/-- **`packed_export_call`** leaves the producer unchanged and emits only a `Barrier` step (`Bare`). -/
theorem packed_export_call_res {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {atoms : Slice String} {m f n : U32}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.packed_export_call p mf ar pos s atoms m f n = ok (r, p', ar')) :
    p' = p ∧ ∀ k ws, r = .Ok (.Step k ws) → Bare k := by
  unfold mach_verify.segprod.packed_export_call at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hm : i ≥ atoms.len
  · rw [if_pos hm] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    exact ⟨e.2.1.symm, fun _ _ hk => by rw [← e.1] at hk; cases hk⟩
  rw [if_neg hm] at h
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hf : i2 ≥ atoms.len
  · rw [if_pos hf] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    exact ⟨e.2.1.symm, fun _ _ hk => by rw [← e.1] at hk; cases hk⟩
  rw [if_neg hf] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ba, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases ha : ba = true
  · rw [if_pos ha] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    exact ⟨e.2.1.symm, fun _ _ hk => by rw [← e.1] at hk; cases hk⟩
  rw [if_neg ha] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o_arg, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases harg : core.option.Option.is_some o_arg = true
  · rw [if_pos harg] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    exact ⟨e.2.1.symm, fun _ _ hk => by rw [← e.1] at hk; cases hk⟩
  rw [if_neg harg] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb : b = true
  swap
  · rw [if_neg hb] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    exact ⟨e.2.1.symm, fun _ _ hk => by rw [← e.1] at hk; cases hk⟩
  rw [if_pos hb] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases cf with
  | Continue val =>
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    exact ⟨e.2.1.symm, fun k ws hk => by rw [← e.1] at hk; cases hk; trivial⟩
  | Break res =>
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    refine ⟨e.2.1.symm, fun k ws hk => ?_⟩
    rw [← e.1] at hk
    exact absurd hk (from_residual_ne hr1 _)

set_option maxHeartbeats 3000000 in
theorem one_op_lk_CallFunc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.CallFunc x0 x1) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto
  cases Result.ok_injective h
  obtain ⟨hp, hb⟩ := packed_export_call_res hx
  rw [hp]
  exact ⟨⟨le_refl _, fun j b0 _ h => ⟨b0, h, rfl, .inl rfl⟩,
    fun j b hj h => by have := (List.getElem?_eq_some_iff.mp h).1; dsimp only at this; omega,
    ⟨fun _ => rfl, .inl⟩, id⟩, Or.inl rfl, ⟨[], by simp, by simp⟩,
    fun _ _ hk => by simp [hk], hb⟩


set_option maxHeartbeats 3000000 in
theorem one_op_lk_CallRt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.CallRt x0 x1) pos sp r p' first' prev' sub sub' := by
  cases x0 with
  | ApplyMfa =>
    obtain ⟨⟨-, -, h1⟩ | ⟨-, -, h1, rfl, rfl⟩ | ⟨-, h1, rfl, rfl⟩, rfl, -, rfl⟩ := one_op_applyMfa h
    · exact apply_mfa_tail_lk h1
    · exact apply_handler_call_lk h1
    · exact apply_mfa_call_lk h1
  | ApplyFun =>
    obtain ⟨⟨-, h1⟩ | ⟨-, h1, rfl, rfl⟩, rfl, -, rfl⟩ := one_op_applyFun h
    · exact apply_mfa_tail_lk h1
    · exact apply_mfa_call_lk h1
  | _ =>
    unfold mach_verify.segprod.one_op at h
    simp only at h
    lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_TailJmpFunc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpFunc x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.TailJmpFunc x0) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_GrowStack {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.GrowStack x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.GrowStack x0) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_FrameEnter {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameEnter x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.FrameEnter x0) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_FrameExit {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameExit x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.FrameExit x0) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_Ret {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} 
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Ret pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev .Ret pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_Trap {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} 
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Trap pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev .Trap pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_LeaSym {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LeaSym x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.LeaSym x0 x1) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_PrimDesc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.PrimDesc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.PrimDesc x0 x1) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_CallInd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallInd x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.CallInd x0 x1) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_TailJmpInd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpInd x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.TailJmpInd x0) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_LoadIdx {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LoadIdx x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.LoadIdx x0 x1 x2 x3) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_Bswap {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Bswap x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.Bswap x0 x1) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_RorRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.RorRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.RorRI x0 x1) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_FloatBin {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatBin x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.FloatBin x0 x1 x2 x3) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_FloatSqrt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatSqrt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.FloatSqrt x0 x1) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_FloatNeg {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatNeg x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.FloatNeg x0 x1) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_IntToFloat {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.IntToFloat x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.IntToFloat x0 x1) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_FloatToInt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatToInt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.FloatToInt x0 x1) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto


set_option maxHeartbeats 1000000 in
theorem one_op_lk_FloatCmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatCmp x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev (.FloatCmp x0 x1) pos sp r p' first' prev' sub sub' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  lk_auto

/-- **`one_op`'s links**, whatever the op. -/
theorem one_op_lk {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {op : beamc_core.mach.MachOp}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    Lk p first prev op pos sp r p' first' prev' sub sub' := by
  cases op
  · exact one_op_lk_Label h
  · exact one_op_lk_MovRR h
  · exact one_op_lk_MovRI h
  · exact one_op_lk_Load h
  · exact one_op_lk_Store h
  · exact one_op_lk_Lea h
  · exact one_op_lk_AluRR h
  · exact one_op_lk_AluRI h
  · exact one_op_lk_MulOvf h
  · exact one_op_lk_Shift h
  · exact one_op_lk_CmpRR h
  · exact one_op_lk_CmpRI h
  · exact one_op_lk_SetCC h
  · exact one_op_lk_Jmp h
  · exact one_op_lk_Jcc h
  · exact one_op_lk_DivRem h
  · exact one_op_lk_CallFunc h
  · exact one_op_lk_CallRt h
  · exact one_op_lk_TailJmpFunc h
  · exact one_op_lk_GrowStack h
  · exact one_op_lk_FrameEnter h
  · exact one_op_lk_FrameExit h
  · exact one_op_lk_Ret h
  · exact one_op_lk_Trap h
  · exact one_op_lk_LeaSym h
  · exact one_op_lk_PrimDesc h
  · exact one_op_lk_CallInd h
  · exact one_op_lk_TailJmpInd h
  · exact one_op_lk_LoadIdx h
  · exact one_op_lk_Bswap h
  · exact one_op_lk_RorRI h
  · exact one_op_lk_FloatBin h
  · exact one_op_lk_FloatSqrt h
  · exact one_op_lk_FloatNeg h
  · exact one_op_lk_IntToFloat h
  · exact one_op_lk_FloatToInt h
  · exact one_op_lk_FloatCmp h

end BeamcProofs.CertCheck.SegprodTrace

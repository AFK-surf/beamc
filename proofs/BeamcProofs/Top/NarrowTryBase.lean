import BeamcProofs.Top.NarrowTryBsMatchCmd

/-!
# `GoodE` preservation tactic & worker lemmas (`NarrowTryBase`)

Mirrors `NarrowRowsBase` for `NarrowRawTryEdges.GoodE`:
1. `GoodELen m s after`: `blocks.val.length` does not shrink and `GoodE m` is preserved whenever
   `after.blocks.val.length < 2 ^ 32`.
2. `HoldsG action post pre`: `∀ out, pre → action = ok out → post out`.
3. `WorkerE.*` / `FinishE.*`: registrations of all already-proved `NarrowTry*` lemmas plus the
   pure/non-edged helpers (`emit`, `clobber_x`, `new_val`, `terminate`, `finish_*`, etc.).
4. `try_effects`: walks `FnLift.*` definitions in O(N), automatically threading `GoodELen` and
   `after.blocks.val.length < 2 ^ 32`.
-/

namespace BeamcProofs.Top.NarrowTryBase

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.NarrowRawTryEdges (GoodE)
open BeamcProofs.Top.NarrowTryEdgesOk (emit_none_goodE emit_in_unreach_goodE new_val_goodE
  new_block_goodE terminate_block_goodE)
open BeamcProofs.Top.NarrowTryEdgesWalk (edgeOk_none exc_edge_edgeOk fail_edge_zero_edgeOk
  terminate_goodE finish_return_goodE finish_raise_goodE finish_jump_goodE finish_switch_goodE
  finish_tail_call_goodE prim0_goodE raise_error_goodE)
open BeamcProofs.Top.NarrowTryCallSites (prim1_goodE emit_constant_goodE push_lit_goodE
  const_small_goodE const_atom_g_goodE read_goodE lift_fun_call_goodE)
open BeamcProofs.Top.NarrowTryRuntimeSites (write_goodE lift_runtime_goodE)
open BeamcProofs.Top.NarrowTryOtherSites (emit_blocks_len read_list_goodE read_record_fields_goodE
  call_target_goodE lift_apply_or_make_fun_goodE)
open BeamcProofs.Top.NarrowTryRecordBifSites (lift_update_record_goodE lift_bif_goodE
  lift_named_call_goodE)
open BeamcProofs.Top.NarrowTryBsMatch (new_block_goodE_len finish_branch_goodE branch_on_goodE
  test_goodE prim0_blocks_len prim1_blocks_len write_blocks_len exc_edge_len_le exc_edge_goodE_len)
open BeamcProofs.Top.NarrowTryBsMatchCmd (lift_bs_match_command_holdsOk)

/-- Monotonic `blocks.val.length` plus conditional `GoodE m` preservation. -/
def GoodELen (m : beam.BeamModule) (s after : FnLift) : Prop :=
  s.blocks.val.length ≤ after.blocks.val.length ∧
  (after.blocks.val.length < 2 ^ 32 → GoodE m s → GoodE m after)

theorem goodELen_refl (m : beam.BeamModule) (s : FnLift) : GoodELen m s s :=
  ⟨Nat.le_refl _, fun _ hg => hg⟩

theorem goodELen_trans {m : beam.BeamModule} {s1 s2 s3 : FnLift}
    (h1 : GoodELen m s1 s2) (h2 : GoodELen m s2 s3) : GoodELen m s1 s3 :=
  ⟨Nat.le_trans h1.1 h2.1, fun hfits hg =>
    have := h2.1
    h2.2 hfits (h1.2 (by omega) hg)⟩

theorem goodELen_of_fields {m : beam.BeamModule} {s1 s2 : FnLift}
    (hb : s2.blocks = s1.blocks) (hc : s2.cur = s1.cur)
    (hssa : s2.ssa_of = s1.ssa_of) (hstk : s2.hstack = s1.hstack)
    (hlb : s2.label_block = s1.label_block := by rfl) :
    GoodELen m s1 s2 := by
  refine ⟨by rw [hb], fun _ ⟨hp, hcur, hs⟩ => ?_⟩
  refine ⟨?_, ?_, by rw [hstk]; exact hs⟩
  · intro k blk atK ins hins raw htry hraw
    rw [hb] at atK
    obtain ⟨tramp, dst, args, b, lab, hpush, hlab, hdst, hne, ht, hpar, hinsT, hterm⟩ :=
      hp k blk atK ins hins raw htry hraw
    exact ⟨tramp, dst, args, b, lab, hpush,
      by simpa only [LiftHandlerAnalysis.LabelBlock, hlb] using hlab,
      by rw [hssa]; exact hdst, hne,
      by rw [hb]; exact ht, hpar, hinsT, hterm⟩
  · intro c hcc
    rw [hc] at hcc
    obtain ⟨blk, hat, hun⟩ := hcur c hcc
    exact ⟨blk, by rw [hb]; exact hat, hun⟩

/-- Generic `Result` Hoare triple for `try_effects`. -/
def HoldsG {α : Type} (action : Result α) (post : α → Prop) (pre : Prop) : Prop :=
  ∀ out, pre → action = ok out → post out

theorem holdsG_ok {α : Type} {val : α} {post : α → Prop} {pre : Prop}
    (h : pre → post val) : HoldsG (ok val) post pre :=
  fun _ hp eq => Result.ok_injective eq ▸ h hp

theorem holdsG_fail {α : Type} {e : Error} {post : α → Prop} {pre : Prop} :
    HoldsG (fail e) post pre :=
  fun _ _ eq => by simp at eq

theorem holdsG_lift {α : Type} {val : α} {post : α → Prop} {pre : Prop}
    (h : pre → post val) : HoldsG (lift val) post pre :=
  holdsG_ok h

theorem holdsG_mono {α : Type} {action : Result α} {post : α → Prop} {pre pre' : Prop}
    (h : HoldsG action post pre') (imp : pre → pre') : HoldsG action post pre :=
  fun out hp run => h out (imp hp) run

theorem holdsG_ite {α : Type} {c : Prop} [Decidable c] {t e : Result α} {post : α → Prop}
    {pre : Prop} (ht : HoldsG t post (pre ∧ c)) (he : HoldsG e post (pre ∧ ¬ c)) :
    HoldsG (if c then t else e) post pre := by
  intro out hp run
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at run; exact ht out ⟨hp, hc⟩ run
  · simp only [hc, ↓reduceIte] at run; exact he out ⟨hp, hc⟩ run

theorem holdsG_dite {α : Type} {c : Prop} [Decidable c] {t : c → Result α} {e : ¬ c → Result α}
    {post : α → Prop} {pre : Prop}
    (ht : ∀ h : c, HoldsG (t h) post (pre ∧ c))
    (he : ∀ h : ¬ c, HoldsG (e h) post (pre ∧ ¬ c)) :
    HoldsG (if h : c then t h else e h) post pre := by
  intro out hp run
  by_cases hc : c
  · simp only [hc, ↓reduceDIte] at run; exact ht hc out ⟨hp, hc⟩ run
  · simp only [hc, ↓reduceDIte] at run; exact he hc out ⟨hp, hc⟩ run

theorem holdsG_bind {α β : Type} {first : Result α} {next : α → Result β}
    {post : β → Prop} {pre : Prop}
    (hnext : ∀ val, first = ok val → HoldsG (next val) post pre) :
    HoldsG (first >>= next) post pre := by
  intro out hp run
  obtain ⟨val, h1, h2⟩ := (bind_eq_ok _ _ _).mp run
  exact hnext val h1 out hp h2

theorem holdsG_bind_mid {α β : Type} {first : Result α} {next : α → Result β}
    {mid : α → Prop} {post : β → Prop} {pre : Prop}
    (hfirst : HoldsG first mid pre)
    (hnext : ∀ val, first = ok val → HoldsG (next val) post (mid val)) :
    HoldsG (first >>= next) post pre := by
  intro out hp run
  obtain ⟨val, h1, h2⟩ := (bind_eq_ok _ _ _).mp run
  exact hnext val h1 out (hfirst val hp h1) h2

theorem holdsG_transport {α β : Type} {x y : α} {eq : y = x} {motive : α → Result β}
    {post : β → Prop} {pre : Prop} (h : HoldsG (motive x) post pre) :
    HoldsG (eq.ndrec_symm (motive := fun _z => Result β) (motive x)) post pre := by
  subst eq; exact h

theorem holdsG_loop {α β : Type} {body : α → Result (ControlFlow α β)}
    {cursor : α → Prop} {post : β → Prop}
    (step : ∀ c, HoldsG (body c) (fun cf => match cf with | cont c' => cursor c' | done r => post r)
      (cursor c))
    {start : α} :
    HoldsG (loop body start) post (cursor start) := by
  intro out hstart run
  exact BeamcProofs.Opt.Escape.loop_success body cursor post
    (fun c c' hc sr => step c (cont c') hc sr)
    (fun c r hc dr => step c (done r) hc dr)
    start out hstart run

def flowGoodG {α β : Type} (inv : α → Prop) (fin : β → Prop) : ControlFlow α β → Prop
  | cont c => inv c
  | done r => fin r

private theorem vec_deref_eq_slice {α : Type} (v : alloc.vec.Vec α) : v.deref = v.slice := by
  apply Slice.ext
  show (Slice.from v.val v.property).val = v.slice.val
  rw [Slice.from_val]
  rfl

private theorem terminate_block_len {blocks : Slice ssa.SsaBlock} {cur : Option U32}
    {term : ssa.SsaTerm} {out : Slice ssa.SsaBlock × Option U32}
    (run : ssa.lift.terminate_block blocks cur term = ok out) :
    out.1.val.length = blocks.val.length := by
  cases cur with
  | none =>
    simp [ssa.lift.terminate_block] at run
    rw [← (Prod.mk.inj run).1]
  | some c =>
    unfold ssa.lift.terminate_block at run
    simp only [lift, bind_ok] at run
    obtain ⟨⟨_, _⟩, idx1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨sb1, back1⟩, idx2, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨h1, _⟩ := Prod.mk.inj (Result.ok_injective run)
    unfold Slice.index_mut_usize at idx1 idx2
    obtain ⟨_, _, idx1⟩ := (bind_eq_ok _ _ _).mp idx1
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective idx1)
    obtain ⟨_, _, idx2⟩ := (bind_eq_ok _ _ _).mp idx2
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective idx2)
    rw [← h1]
    simp [Slice.set_val_eq]

private theorem new_val_len (self after : FnLift) {t : ssa.ValType} {d : ssa.ValId}
    (run : FnLift.new_val self t = ok (d, after)) : after.blocks = self.blocks := by
  unfold FnLift.new_val at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); rfl

private theorem new_val_fields (self after : FnLift) {t : ssa.ValType} {d : ssa.ValId}
    (run : FnLift.new_val self t = ok (d, after)) :
    after.blocks = self.blocks ∧ after.cur = self.cur ∧
    after.ssa_of = self.ssa_of ∧ after.hstack = self.hstack ∧
    after.label_block = self.label_block := by
  unfold FnLift.new_val at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem emit_constant_len (self after : FnLift) (c : ssa.lift.TermConstant)
    {d : ssa.ValId} (run : FnLift.emit_constant self c = ok (d, after)) :
    after.blocks.val.length = self.blocks.val.length := by
  unfold FnLift.emit_constant at run
  obtain ⟨⟨_, s1⟩, nv, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨s2, em, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rw [emit_blocks_len s1 s2 _ em, new_val_len self s1 nv]

private theorem push_lit_fields (self after : FnLift) (ln : ssa.LitNode) {l : U32}
    (run : FnLift.push_lit self ln = ok (l, after)) :
    after.blocks = self.blocks ∧ after.cur = self.cur ∧
    after.ssa_of = self.ssa_of ∧ after.hstack = self.hstack ∧
    after.label_block = self.label_block := by
  unfold FnLift.push_lit at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem const_small_len (self after : FnLift) (v : I64) {d : ssa.ValId}
    (run : FnLift.const_small self v = ok (d, after)) :
    after.blocks.val.length = self.blocks.val.length := by
  unfold FnLift.const_small at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · exact emit_constant_len self after _ run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, s1⟩, pl, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [emit_constant_len s1 after _ run, (push_lit_fields self s1 _ pl).1]

private theorem read_len (self after : FnLift) (input : LiftInput) (a : beam.BeamArg)
    (idx : Usize) {r : core.result.Result ssa.ValId beamc_core.CompileError}
    (run : FnLift.read self input a idx = ok (r, after)) :
    after.blocks.val.length = self.blocks.val.length := by
  unfold FnLift.read at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | some _ =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); rfl
  | none =>
    cases a <;> simp only [] at run
    case LiteralInt =>
      obtain ⟨⟨_, s1⟩, h, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_small_len self s1 _ h
    case BigInt =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s1⟩, pRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s2⟩, eRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      rw [emit_constant_len s1 s2 _ eRun, (push_lit_fields self s1 _ pRun).1]
    case Atom =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s1⟩, h, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant_len self s1 _ h
    case LiteralRef =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s1⟩, eRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant_len self s1 _ eRun
    case FloatBits =>
      obtain ⟨⟨_, s1⟩, pRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s2⟩, eRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      rw [emit_constant_len s1 s2 _ eRun, (push_lit_fields self s1 _ pRun).1]
    case Unsigned =>
      simp only [lift, bind_ok] at run
      split at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); rfl
      · obtain ⟨⟨_, s1⟩, h, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact const_small_len self s1 _ h
    case Nil =>
      obtain ⟨⟨_, s1⟩, eRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant_len self s1 _ eRun
    case Char =>
      simp only [lift, bind_ok] at run
      obtain ⟨⟨_, s1⟩, h, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_small_len self s1 _ h
    all_goals
      (obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
       obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); rfl)

private theorem clobber_x_fields (self after : FnLift)
    (run : FnLift.clobber_x self = ok after) :
    after.blocks = self.blocks ∧ after.cur = self.cur ∧
    after.ssa_of = self.ssa_of ∧ after.hstack = self.hstack ∧
    after.label_block = self.label_block := by
  unfold FnLift.clobber_x FnLift.clobber_x_loop at run
  obtain ⟨out, lpRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  exact BeamcProofs.Opt.Escape.loop_success _
    (fun c : FnLift × U32 => c.1.blocks = self.blocks ∧ c.1.cur = self.cur ∧
      c.1.ssa_of = self.ssa_of ∧ c.1.hstack = self.hstack ∧
      c.1.label_block = self.label_block)
    (fun o => o.2.2.2.2.2.2.2.2.2.2.2.2.1 = self.blocks ∧
      o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = self.cur ∧
      o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = self.ssa_of ∧
      o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = self.hstack ∧
      o.2.2.2.2.2.2.2.2.1 = self.label_block)
    (by
      rintro ⟨s, r⟩ ⟨s1, r1⟩ h step
      unfold FnLift.clobber_x_loop.body at step
      dsimp only at step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
        exact h
      · cases Result.ok_injective step)
    (by
      rintro ⟨s, r⟩ o h step
      unfold FnLift.clobber_x_loop.body at step
      dsimp only at step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
        exact h)
    (self, 0#u32) out ⟨rfl, rfl, rfl, rfl, rfl⟩ lpRun

namespace WorkerE

theorem emit {m : beam.BeamModule} (self : FnLift) (ins : ssa.SsaInstr)
    (noEdge : ssa.verify.instr_edge ins = ok none) :
    HoldsG (FnLift.emit self ins) (GoodELen m self) True :=
  fun after _ run => ⟨by rw [emit_blocks_len self after ins run],
    fun _ hg => emit_none_goodE self ins noEdge hg after run⟩

theorem new_val {m : beam.BeamModule} (self : FnLift) (t : ssa.ValType) :
    HoldsG (FnLift.new_val self t) (fun out => GoodELen m self out.2) True :=
  fun ⟨_, after⟩ _ run =>
    let ⟨hb, hc, hs, hstk, hlb⟩ := new_val_fields self after run
    goodELen_of_fields hb hc hs hstk hlb

theorem emit_constant {m : beam.BeamModule} (self : FnLift) (c : ssa.lift.TermConstant) :
    HoldsG (FnLift.emit_constant self c) (fun out => GoodELen m self out.2) True :=
  fun ⟨d, after⟩ _ run =>
    ⟨by rw [emit_constant_len self after c run],
     fun _ hg => (emit_constant_goodE self c hg (d, after) run).1⟩

theorem const_atom_g {m : beam.BeamModule} (self : FnLift) (g : U32) :
    HoldsG (FnLift.const_atom_g self g) (fun out => GoodELen m self out.2) True := by
  intro ⟨d, after⟩ _ run
  unfold FnLift.const_atom_g at run
  exact emit_constant self _ (d, after) trivial run

theorem push_lit {m : beam.BeamModule} (self : FnLift) (ln : ssa.LitNode) :
    HoldsG (FnLift.push_lit self ln) (fun out => GoodELen m self out.2) True :=
  fun ⟨_, after⟩ _ run =>
    let ⟨hb, hc, hs, hstk, hlb⟩ := push_lit_fields self after ln run
    goodELen_of_fields hb hc hs hstk hlb

theorem const_small {m : beam.BeamModule} (self : FnLift) (v : I64) :
    HoldsG (FnLift.const_small self v) (fun out => GoodELen m self out.2) True :=
  fun ⟨d, after⟩ _ run =>
    ⟨by rw [const_small_len self after v run],
     fun _ hg => (const_small_goodE self v hg (d, after) run).1⟩

theorem new_block {m : beam.BeamModule} (self : FnLift) :
    HoldsG (FnLift.new_block self) (fun out => GoodELen m self out.2) True := by
  intro ⟨t, after⟩ _ run
  have hlen : after.blocks.val.length = self.blocks.val.length + 1 := by
    unfold FnLift.new_block at run
    simp only [lift, bind_ok] at run
    obtain ⟨eb, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    simp [BeamcProofs.Ssa.push_ok _ _ _ pushed]
  exact ⟨by change self.blocks.val.length ≤ after.blocks.val.length; omega,
    fun hfits hg =>
      have hfits' : after.blocks.val.length < 2 ^ 32 := hfits
      (new_block_goodE_len self (by omega) run).2 hg⟩

theorem read {m : beam.BeamModule} (self : FnLift) (input : LiftInput) (a : beam.BeamArg)
    (idx : Usize) (hm : m = input.m) :
    HoldsG (FnLift.read self input a idx) (fun out => GoodELen m self out.2) True := by
  subst hm
  exact fun ⟨r, after⟩ _ run =>
    ⟨by rw [read_len self after input a idx run],
     fun _ hg => (read_goodE self input a idx hg (r, after) run).1⟩

theorem write {m : beam.BeamModule} (self : FnLift) (input : LiftInput) (a : beam.BeamArg)
    (v : ssa.ValId) (idx : Usize) (hm : m = input.m) :
    HoldsG (FnLift.write self input a v idx) (fun out => GoodELen m self out.2) True := by
  subst hm
  exact fun ⟨r, after⟩ _ run =>
    ⟨by rw [write_blocks_len self after input a v idx run],
     fun _ hg => write_goodE self input a v idx hg (r, after) run⟩

theorem clobber_x {m : beam.BeamModule} (self : FnLift) :
    HoldsG (FnLift.clobber_x self) (GoodELen m self) True :=
  fun after _ run =>
    let ⟨hb, hc, hs, hstk, hlb⟩ := clobber_x_fields self after run
    goodELen_of_fields hb hc hs hstk hlb

theorem terminate {m : beam.BeamModule} (self : FnLift) (term : ssa.SsaTerm) :
    HoldsG (FnLift.terminate self term) (GoodELen m self) True := by
  intro after _ run
  have hlen : after.blocks.val.length = self.blocks.val.length := by
    unfold FnLift.terminate at run
    simp only [lift, bind_ok] at run
    obtain ⟨out, tr, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    have := terminate_block_len tr
    change out.1.val.length = self.blocks.val.length
    rw [this]; rfl
  exact ⟨by omega, fun _ hg => terminate_goodE self term hg after run⟩

theorem prim0_none {m : beam.BeamModule} (self : FnLift) (op : ssa.PrimOp)
    (args : alloc.vec.Vec ssa.ValId) :
    HoldsG (FnLift.prim0 self op args none) (GoodELen m self) True :=
  fun after _ run =>
    ⟨by rw [prim0_blocks_len self after op args none run],
     fun _ hg => prim0_goodE self op args none (edgeOk_none m self) hg after run⟩

theorem prim1_none {m : beam.BeamModule} (self : FnLift) (op : ssa.PrimOp)
    (args : alloc.vec.Vec ssa.ValId) (t : ssa.ValType) :
    HoldsG (FnLift.prim1 self op args t none) (fun out => GoodELen m self out.2) True :=
  fun ⟨d, after⟩ _ run =>
    ⟨by rw [prim1_blocks_len self after op args t none run],
     fun _ hg => prim1_goodE self op args t none (edgeOk_none m self) hg (d, after) run⟩

theorem branch_on {m : beam.BeamModule} (self : FnLift) (input : LiftInput)
    (cond : ssa.ValId) (fail_lab : U32) (idx : Usize) (hm : m = input.m) :
    HoldsG (FnLift.branch_on self input cond fail_lab idx)
      (fun out => ∀ u, out.1 = .Ok u → GoodELen m self out.2) True := by
  subst hm
  exact fun ⟨_, after⟩ _ run _ hr => by
    subst hr; exact branch_on_goodE self input cond fail_lab idx run

theorem test {m : beam.BeamModule} (self : FnLift) (input : LiftInput)
    (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId) (fail_lab : U32) (idx : Usize)
    (hm : m = input.m) :
    HoldsG (FnLift.test self input op args fail_lab idx)
      (fun out => ∀ u, out.1 = .Ok u → GoodELen m self out.2) True := by
  subst hm
  exact fun ⟨_, after⟩ _ run _ hr => by subst hr; exact test_goodE self input op args fail_lab idx run

theorem call_target {m : beam.BeamModule} (self : FnLift) (callee : ssa.program.Callee) :
    HoldsG (FnLift.call_target self callee) (fun out => GoodELen m self out.2) True := by
  intro ⟨t, after⟩ _ run
  have hlen : after.blocks.val.length = self.blocks.val.length := by
    unfold FnLift.call_target at run
    cases callee with
    | Direct _ =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); rfl
    | Bif _ _ =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); rfl
    | Apply _ =>
      obtain ⟨⟨_, s1⟩, a1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s2⟩, a2, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have h1 : s1.blocks.val.length = self.blocks.val.length := by
        unfold FnLift.const_atom_g at a1; exact emit_constant_len self s1 _ a1
      have h2 : s2.blocks.val.length = s1.blocks.val.length := by
        unfold FnLift.const_atom_g at a2; exact emit_constant_len s1 s2 _ a2
      omega
  exact ⟨by change self.blocks.val.length ≤ after.blocks.val.length; omega,
    fun _ hg => (call_target_goodE self callee hg (t, after) run).1⟩

theorem exc_edge {m : beam.BeamModule} (self : FnLift) (input : LiftInput) (idx : Usize)
    (hm : m = input.m) (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins) :
    HoldsG (FnLift.exc_edge self input idx)
      (fun out => ∀ e, out.1 = .Ok e → GoodELen m self out.2) True := by
  subst hm
  exact fun ⟨_, after⟩ _ run e hr => by
    subst hr
    have ⟨hle, hge⟩ := exc_edge_goodE_len code run
    exact ⟨hle, fun hfits hg => (hge hfits hg).1⟩

theorem lift_bs_match_command {m : beam.BeamModule} (self : FnLift) (input : LiftInput)
    (l : Slice beam.BeamArg) (k : Usize) (ctx_v : ssa.ValId) (fail_lab : U32) (idx : Usize)
    (hm : m = input.m) (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins) :
    HoldsG (FnLift.lift_bs_match_command self input l k ctx_v fail_lab idx)
      (fun out => ∀ v, out.1 = .Ok v → GoodELen m self out.2) True := by
  subst hm
  exact fun ⟨_, after⟩ _ run v hr => by
    subst hr
    exact lift_bs_match_command_holdsOk self input l k ctx_v fail_lab idx code v after run

end WorkerE

namespace FinishE

theorem terminate_block {m : beam.BeamModule} (self : FnLift) (term : ssa.SsaTerm)
    (out : Slice ssa.SsaBlock × Option U32)
    (run : ssa.lift.terminate_block self.blocks.deref self.cur term = ok out) :
    GoodELen m self { self with blocks := { slice := out.1 }, cur := out.2 } :=
  ⟨by change self.blocks.val.length ≤ out.1.val.length
      have := terminate_block_len run; rw [deref_val] at this; omega,
   fun _ hg => terminate_block_goodE self term out hg run⟩

theorem finish_return {m : beam.BeamModule} (self : FnLift) (val : ssa.ValId)
    (out : Slice ssa.SsaBlock × Option U32)
    (run : ssa.lift.finish_return self.blocks.deref self.cur val = ok out) :
    GoodELen m self { self with blocks := { slice := out.1 }, cur := out.2 } := by
  unfold ssa.lift.finish_return at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact terminate_block self _ out run

theorem finish_raise {m : beam.BeamModule} (self : FnLift) (cls : U64) (reason : ssa.ValId)
    (out : Slice ssa.SsaBlock × Option U32)
    (run : ssa.lift.finish_raise self.blocks.deref self.cur cls reason = ok out) :
    GoodELen m self { self with blocks := { slice := out.1 }, cur := out.2 } :=
  terminate_block self _ out run

theorem finish_jump {m : beam.BeamModule} (self : FnLift) (target : ssa.BlockId)
    (args : alloc.vec.Vec ssa.ValId) (out : Slice ssa.SsaBlock × Option U32)
    (run : ssa.lift.finish_jump self.blocks.deref self.cur target args = ok out) :
    GoodELen m self { self with blocks := { slice := out.1 }, cur := out.2 } :=
  terminate_block self _ out run

theorem finish_branch {m : beam.BeamModule} (self : FnLift) (cond : ssa.ValId)
    (tb fb : ssa.BlockId) (fargs : alloc.vec.Vec ssa.ValId)
    (htbUnreach : ∃ blk, self.blocks.val[tb.val]? = some blk ∧ blk.term = .Unreachable)
    (hneq : ∀ c, self.cur = some c → c.val ≠ tb.val)
    (out : Slice ssa.SsaBlock × Option U32)
    (run : ssa.lift.finish_branch self.blocks.deref self.cur cond tb fb fargs = ok out) :
    GoodELen m self { self with blocks := { slice := out.1 }, cur := out.2 } := by
  obtain ⟨hlen, hge⟩ := finish_branch_goodE self cond tb fb fargs htbUnreach hneq run
  exact ⟨by change self.blocks.val.length ≤ out.1.val.length; omega, fun _ hg => hge hg⟩

theorem finish_switch {m : beam.BeamModule} (self : FnLift) (val : ssa.ValId)
    (kind : ssa.SwitchKind) (cases : alloc.vec.Vec ssa.SwitchCase)
    (target : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId)
    (out : Slice ssa.SsaBlock × Option U32)
    (run : ssa.lift.finish_switch self.blocks.deref self.cur val kind cases target args = ok out) :
    GoodELen m self { self with blocks := { slice := out.1 }, cur := out.2 } :=
  terminate_block self _ out run

theorem finish_tail_call {m : beam.BeamModule} (self : FnLift)
    (target : ssa.lift.CallTarget) (args : alloc.vec.Vec ssa.ValId)
    (out : Slice ssa.SsaBlock × Option U32)
    (run : ssa.lift.finish_tail_call self.blocks.deref self.cur target args = ok out) :
    GoodELen m self { self with blocks := { slice := out.1 }, cur := out.2 } := by
  unfold ssa.lift.finish_tail_call at run
  obtain ⟨term, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact terminate_block self term out run

end FinishE

end BeamcProofs.Top.NarrowTryBase
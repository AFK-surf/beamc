/-
`beamc_core::opt::regcheck::check_interference`: soundness of the SSA interference and call-spill
checks of `validate_function` (parts in `Opt/Interf/*`), proved on the Aeneas extraction.
-/
import BeamcProofs.Opt.Interf.Instr

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.InterfProofs
open BeamcCore.Opt

/-! ## Blocks -/

/-- Union of the live-in sets of the successors `succ`. -/
def unionAt (live_in : List opt.util.BitSet) (succ : List ssa.BlockId) (j : Nat) : Bool :=
  succ.any (fun s => bsAt live_in s.val j)

theorem live_out_ok (f : ssa.SsaFunction) (b : Std.Usize) (live_in : Slice opt.util.BitSet) (s : opt.util.BitSet)
    (h : opt.regcheck.live_out f b live_in = ok s) :
    ∃ hb : b.val < f.blocks.val.length, ∃ succ, opt.ir.term_succs (f.blocks.val[b.val]).term (alloc.vec.Vec.new ssa.BlockId) = ok succ ∧
      ∀ j, bmem s j = unionAt live_in.val succ.val j := by
  unfold opt.regcheck.live_out at h
  dsimp only at h
  obtain ⟨s0, hs0, hs0v⟩ := new_spec (alloc.vec.Vec.len f.val_types)
  rw [hs0, bind_ok] at h
  rw [bind_eq_ok] at h; obtain ⟨sb, hsb, h⟩ := h
  obtain ⟨hbl, hsb'⟩ := vidx_ok _ _ _ hsb
  subst hsb'
  rw [bind_eq_ok] at h; obtain ⟨succ, hsucc, h⟩ := h
  refine ⟨hbl, succ, hsucc, ?_⟩
  unfold opt.regcheck.live_out_loop at h
  refine loop_ind _ (fun (z : opt.util.BitSet × Std.Usize) => succ.val.length - z.2.val)
    (fun z => z.2.val ≤ succ.val.length ∧ ∀ j, bmem z.1 j = unionAt live_in.val (succ.val.take z.2.val) j)
    (fun (r : opt.util.BitSet) => ∀ j, bmem r j = unionAt live_in.val succ.val j)
    ?_ _ _ ⟨by simp, fun j => by simp [hs0v, unionAt]⟩ h
  rintro ⟨st, k⟩ ⟨hk, hinv⟩
  simp only at hk hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.live_out_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok, lift] at hy
    · rename_i hge; simp at hy; subst hy
      have : k.val = succ.val.length := by scalar_tac
      rw [this, List.take_length] at hinv; exact hinv
  · intro x' hx'
    simp only [opt.regcheck.live_out_loop.body] at hx'
    split at hx'
    · rename_i hlt
      have hkl : k.val < succ.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨bi, hbi, hx'⟩ := hx'
      obtain ⟨hbil, hbi'⟩ := vidx_ok _ _ _ hbi
      simp only [lift, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨bs, hbs, hx'⟩ := hx'
      obtain ⟨htl, hbs'⟩ := sidx_ok _ _ _ hbs
      rw [cast_usize] at htl
      obtain ⟨ch, s2, hu, hus⟩ := union_spec st bs
      rw [hu, bind_ok] at hx'
      simp only [uncurry_apply_pair] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      refine ⟨⟨by simp; omega, fun j => ?_⟩, by simp; omega⟩
      simp only
      rw [hus, hinv, hk1v, List.take_add_one, List.getElem?_eq_getElem hkl]
      simp only [unionAt, Option.toList_some, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      congr 1
      rw [hbs', bsAt]; subst hbi'; simp [cast_usize, htl]
    · simp at hx'


/-! ## The specification: live sets along a block -/

open Classical in
/-- Side exit of an instruction (`ir::instr_side_exit`). -/
noncomputable def sideOf (ins : ssa.SsaInstr) : Option ssa.BlockId :=
  if h : ∃ s, opt.ir.instr_side_exit ins = ok s then h.choose else none

open Classical in
/-- Values defined by an instruction (`ir::instr_defs`). -/
noncomputable def defsOf (ins : ssa.SsaInstr) : List Nat :=
  if h : ∃ ds, opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok ds then dsN h.choose else []

open Classical in
/-- Values used by an instruction (`ir::instr_uses`). -/
noncomputable def usesOf (ins : ssa.SsaInstr) : List Nat :=
  if h : ∃ us, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us then dsN h.choose else []

theorem ok_choose {α} {m : Result α} {x : α} (h : m = ok x) (h' : ∃ y, m = ok y) : h'.choose = x := by
  have hs : m = ok h'.choose := h'.choose_spec
  have := h.symm.trans hs; simp at this; exact this.symm

theorem sideOf_eq {ins s} (h : opt.ir.instr_side_exit ins = ok s) : sideOf ins = s := by
  unfold sideOf; rw [dite_eq_left_of_eq_true (eq_true ⟨s, h⟩)]; exact ok_choose h _
theorem defsOf_eq {ins ds} (h : opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok ds) : defsOf ins = dsN ds := by
  unfold defsOf; rw [dite_eq_left_of_eq_true (eq_true ⟨ds, h⟩), ok_choose h]
theorem usesOf_eq {ins us} (h : opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us) : usesOf ins = dsN us := by
  unfold usesOf; rw [dite_eq_left_of_eq_true (eq_true ⟨us, h⟩), ok_choose h]

/-- The live set before instruction `ins`, from the live set `S` after it: defs leave, uses
and (values `< nv` of) the side exit's live-in enter. -/
noncomputable def stepSet (nv : Nat) (live_in : List opt.util.BitSet) (ins : ssa.SsaInstr) (S : Nat → Bool) :
    Nat → Bool :=
  fun j => (S j && decide (j ∉ defsOf ins)) || decide (j ∈ usesOf ins) ||
    (decide (j < nv) && sideIn live_in (sideOf ins) j)

/-- `walk … k`: the live set just before instruction `k` (`S` at and past the end). -/
noncomputable def walk (nv : Nat) (live_in : List opt.util.BitSet) (instrs : List ssa.SsaInstr) (S : Nat → Bool) :
    Nat → Nat → Bool
  | k => if h : k < instrs.length then stepSet nv live_in instrs[k] (walk nv live_in instrs S (k + 1)) else S
termination_by k => instrs.length - k

theorem walk_end (nv live_in instrs S) (k : Nat) (h : instrs.length ≤ k) : walk nv live_in instrs S k = S := by
  rw [walk]; simp [show ¬ k < instrs.length by omega]

theorem walk_step (nv live_in instrs S) (k : Nat) (h : k < instrs.length) :
    walk nv live_in instrs S k = stepSet nv live_in instrs[k] (walk nv live_in instrs S (k + 1)) := by
  rw [walk]; simp [h]

/-- No two values of `S` share a location. -/
def Inj (loc : List Std.U32) (S : Nat → Bool) : Prop :=
  ∀ x y l, S x = true → S y = true → locOf loc x = some l → locOf loc y = some l → x = y

theorem Inv.inj' {loc occ live} (h : Inv loc occ live) : Inj loc (bmem live) :=
  fun x y l hx hy hlx hly => h.inj x y l hx hy hlx hly

/-- What the checker guarantees at instruction `ins` with live-after set `A` (on the located
values): its definitions clobber no other value live after it or live into its side exit,
distinct results get distinct locations, and across a call-like instruction every value that
stays live is spilled. -/
def InstrSafe (nv : Nat) (loc : List Std.U32) (is_spill : List Bool) (live_in : List opt.util.BitSet)
    (ins : ssa.SsaInstr) (call : Bool) (A : Nat → Bool) : Prop :=
  (∀ d l, d ∈ defsOf ins → locOf loc d = some l →
    (∀ v, A v = true → v ≠ d → locOf loc v ≠ some l) ∧
    (∀ x, sideIn live_in (sideOf ins) x = true → x ≠ d → locOf loc x ≠ some l)) ∧
  (∀ i j (hi : i < (defsOf ins).length) (hj : j < (defsOf ins).length), i < j →
    locOf loc (defsOf ins)[i] = none ∨ locOf loc (defsOf ins)[j] ≠ locOf loc (defsOf ins)[i]) ∧
  (call = true → ∀ x, x < nv → (A x || sideIn live_in (sideOf ins) x) = true → x ∉ defsOf ins →
    ∃ hx : x < is_spill.length, is_spill[x] = true)


theorem locOf_val {loc : List Std.U32} {x l : Nat} (h : locOf loc x = some l) :
    ∃ hx : x < loc.length, loc[x].val = l ∧ l ≠ U32.max := by
  unfold locOf at h
  split at h
  · rename_i hx; split at h
    · simp at h
    · simp at h; exact ⟨hx, h, by rw [← h]; assumption⟩
  · simp at h

theorem instr_sem (f : ssa.SsaFunction) (ins : ssa.SsaInstr) (loc : Slice Std.U32) (is_spill : Slice Bool)
    (live_in : Slice opt.util.BitSet) (call : Bool) (live : opt.util.BitSet) (occ : Slice Std.U32)
    (hll : loc.val.length ≤ U32.max) (hnv : f.val_types.val.length ≤ U32.max + 1)
    (live' : opt.util.BitSet) (occ' : Slice Std.U32)
    (h : opt.regcheck.check_instr f ins loc is_spill live_in call live occ = ok (0#u8, live', occ'))
    (hinv : Inv loc.val occ.val live) :
    InstrSafe f.val_types.val.length loc.val is_spill.val live_in.val ins call (bmem live) ∧
    bmem live' = stepSet f.val_types.val.length live_in.val ins (bmem live) ∧
    Inv loc.val occ'.val live' ∧ occ'.val.length = occ.val.length := by
  obtain ⟨side, ds, uses, hs, hd, hu, hdef, hcall, hm, hl, hi⟩ := check_instr_ok f ins loc is_spill live_in call
    live occ hll hnv 0#u8 live' occ' h rfl
  unfold InstrSafe stepSet
  simp only [sideOf_eq hs]
  have hdN := defsOf_eq hd
  have huN := usesOf_eq hu
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hi hinv, hl⟩
  · intro d l hdm hld
    rw [hdN] at hdm
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hdm
    simp only [dsN, List.getElem_map] at hld ⊢
    have hil : i < ds.val.length := by simpa [dsN] using hi'
    obtain ⟨hv, hrest⟩ := hdef i hil
    obtain ⟨hx, hlv, hlne⟩ := locOf_val hld
    have hn : loc.val[ds.val[i].val].val ≠ U32.max := by rw [hlv]; exact hlne
    obtain ⟨⟨hol, hocc⟩, hside, -⟩ := hrest hn
    refine ⟨fun v hvl hne hlv' => ?_, fun x hx' hne hlx => ?_⟩
    · have hvlt := (locOf_val hlv').1
      subst hlv
      obtain ⟨h1, e⟩ := hinv.2 v _ hvl hlv'
      rcases hocc with ho | ho
      · rw [e] at ho; omega
      · rw [e] at ho; exact hne ho
    · cases side with
      | none => simp [sideIn] at hx'
      | some t =>
        obtain ⟨ht, hcol⟩ := hside t rfl
        simp [sideIn, bsAt, ht] at hx'
        obtain ⟨hxl, hxv, -⟩ := locOf_val hlx
        apply hcol x hxl hne hx'
        apply UScalar.eq_of_val_eq; rw [hxv, hlv]
  · rw [hdN]
    intro i j hi'' hj'' hij
    have hi' : i < ds.val.length := by simpa [dsN] using hi''
    have hj' : j < ds.val.length := by simpa [dsN] using hj''
    simp only [dsN, List.getElem_map]
    obtain ⟨hv, hrest⟩ := hdef i hi'
    by_cases hn : loc.val[ds.val[i].val].val = U32.max
    · left; simp [locOf, hv, hn]
    · right
      obtain ⟨-, -, hdd⟩ := hrest hn
      obtain ⟨hv', hne⟩ := hdd j hj' hij
      rw [locOf_some hv hn]
      intro e
      obtain ⟨hx2, e2, -⟩ := locOf_val e
      exact hne (UScalar.eq_of_val_eq e2)
  · intro hc x hx hA hnd
    rw [hdN] at hnd
    exact hcall hc x hx hA hnd
  · funext j
    rw [hm j, hdN, huN]


/-- **A block's instructions, last to first.** -/
theorem check_instrs_ok (f : ssa.SsaFunction) (instrs : Slice ssa.SsaInstr) (loc : Slice Std.U32)
    (is_spill : Slice Bool) (live_in : Slice opt.util.BitSet) (calls : Slice Bool)
    (live : opt.util.BitSet) (occ : Slice Std.U32)
    (hll : loc.val.length ≤ U32.max) (hnv : f.val_types.val.length ≤ U32.max + 1)
    (live' : opt.util.BitSet) (occ' : Slice Std.U32)
    (h : opt.regcheck.check_instrs f instrs loc is_spill live_in calls live occ = ok (0#u8, live', occ'))
    (hinv : Inv loc.val occ.val live) :
    let W := walk f.val_types.val.length live_in.val instrs.val (bmem live)
    (∀ k (hk : k < instrs.val.length), ∃ hc : k < calls.val.length,
      InstrSafe f.val_types.val.length loc.val is_spill.val live_in.val instrs.val[k] calls.val[k] (W (k + 1))) ∧
    (∀ k, k ≤ instrs.val.length → Inj loc.val (W k)) ∧
    bmem live' = W 0 ∧ Inv loc.val occ'.val live' := by
  intro W
  unfold opt.regcheck.check_instrs opt.regcheck.check_instrs_loop at h
  dsimp only at h
  rw [c_ok] at h
  have hWn : W instrs.val.length = bmem live := walk_end _ _ _ _ _ le_rfl
  refine loop_ind _ (fun (z : opt.util.BitSet × Slice Std.U32 × Std.U8 × Std.Usize) => z.2.2.2.val)
    (fun z => z.2.2.2.val ≤ instrs.val.length ∧ (z.2.2.1 = 0#u8 →
      bmem z.1 = W z.2.2.2.val ∧ Inv loc.val z.2.1.val z.1 ∧
      (∀ k (hk : k < instrs.val.length), z.2.2.2.val ≤ k → ∃ hc : k < calls.val.length,
        InstrSafe f.val_types.val.length loc.val is_spill.val live_in.val instrs.val[k] calls.val[k] (W (k + 1))) ∧
      (∀ k, z.2.2.2.val ≤ k → k ≤ instrs.val.length → Inj loc.val (W k))))
    (fun (y : Std.U8 × opt.util.BitSet × Slice Std.U32) => y.1 = 0#u8 →
      (∀ k (hk : k < instrs.val.length), ∃ hc : k < calls.val.length,
        InstrSafe f.val_types.val.length loc.val is_spill.val live_in.val instrs.val[k] calls.val[k] (W (k + 1))) ∧
      (∀ k, k ≤ instrs.val.length → Inj loc.val (W k)) ∧ bmem y.2.1 = W 0 ∧ Inv loc.val y.2.2.val y.2.1)
    ?_ _ _ ⟨by simp, fun _ => ⟨by simp [hWn], hinv, fun k hk hk2 => by simp at hk2; omega,
      fun k hk1 hk2 => by simp at hk1; rw [show k = instrs.val.length by omega, hWn]; exact hinv.inj'⟩⟩ h rfl
  rintro ⟨l1, o1, e1, i⟩ ⟨hi, hinv1⟩
  simp only at hi hinv1
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instrs_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
      obtain ⟨_, _, hy⟩ := hy
      split at hy <;> simp [bind_tc_eq, bind_eq_ok, uncurry_apply_pair] at hy
    · rename_i hz; simp at hy; subst hy
      have hz' : i.val = 0 := by scalar_tac
      intro h0
      obtain ⟨a, b, c, d⟩ := hinv1 h0
      rw [hz'] at a c d
      exact ⟨fun k hk => c k hk (Nat.zero_le _), fun k hk => d k (Nat.zero_le _) hk, a, b⟩
  · intro x' hx'
    simp only [opt.regcheck.check_instrs_loop.body] at hx'
    split at hx'
    · rename_i hpos
      rw [bind_eq_ok] at hx'; obtain ⟨i1, hi1, hx'⟩ := hx'
      have hi1v : i1.val = i.val - 1 := by
        have := (spec_iff_ok _ _).1 (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
        obtain ⟨z, hz, hzv⟩ := this; rw [hz] at hi1; simp at hi1; subst hi1; simp at hzv; exact hzv.1
      have hipos : 0 < i.val := by scalar_tac
      split at hx'
      · rename_i he1
        rw [c_ok] at he1
        rw [bind_eq_ok] at hx'; obtain ⟨si, hsi, hx'⟩ := hx'
        obtain ⟨hsil, hsi'⟩ := sidx_ok _ _ _ hsi
        rw [bind_eq_ok] at hx'; obtain ⟨cb, hcb, hx'⟩ := hx'
        obtain ⟨hcbl, hcb'⟩ := sidx_ok _ _ _ hcb
        rw [bind_eq_ok] at hx'; obtain ⟨⟨e2, l2, o2⟩, hci, hx'⟩ := hx'
        simp only [uncurry_apply_pair] at hx'
        simp at hx'; subst hx'
        refine ⟨⟨by simp; omega, fun h0 => ?_⟩, by simp; omega⟩
        simp only at h0 ⊢
        subst h0
        obtain ⟨a, b, c, d⟩ := hinv1 he1
        obtain ⟨isafe, hstep, hinv2, -⟩ := instr_sem f si loc is_spill live_in cb l1 o1 hll hnv l2 o2 hci b
        have hWi : W i1.val = stepSet f.val_types.val.length live_in.val instrs.val[i1.val] (W (i1.val + 1)) :=
          walk_step _ _ _ _ _ (by omega)
        have hi1' : i1.val + 1 = i.val := by omega
        rw [hi1'] at hWi
        have hW2 : W i1.val = bmem l2 := by rw [hWi, ← hsi', ← a, ← hstep]
        refine ⟨hW2.symm, hinv2, fun k hk hk2 => ?_, fun k hk1 hk2 => ?_⟩
        · by_cases e : k = i1.val
          · subst e; refine ⟨hcbl, ?_⟩; rw [← hcb', ← hsi', hi1', ← a]; exact isafe
          · exact c k hk (by omega)
        · by_cases e : k = i1.val
          · subst e; rw [hW2]; exact hinv2.inj'
          · exact d k (by omega) hk2
      · rename_i he1
        simp at hx'; subst hx'
        refine ⟨⟨by simp; omega, fun h0 => absurd h0 (by rw [c_ok] at he1; exact he1)⟩, by simp; omega⟩
    · simp at hx'


/-- What `check_params` guarantees at block entry (live set `A`). -/
def ParamsSafe (loc : List Std.U32) (params : List ssa.ValId) (A : Nat → Bool) : Prop :=
  ∀ i (hi : i < params.length) l, locOf loc params[i].val = some l →
    (∀ v, A v = true → v ≠ params[i].val → locOf loc v ≠ some l) ∧
    (∀ q (hq : q < params.length), i < q → locOf loc params[q].val ≠ some l)

theorem params_sem (params : Slice ssa.ValId) (loc occ : Slice Std.U32) (live : opt.util.BitSet)
    (hll : loc.val.length ≤ U32.max) (hinv : Inv loc.val occ.val live) (h : opt.regcheck.check_params params loc occ = ok 0#u8) :
    ParamsSafe loc.val params.val (bmem live) := by
  intro i hi l hl
  obtain ⟨hv, hrest⟩ := check_params_ok params loc occ _ h rfl i hi
  obtain ⟨hx, hlv, hlne⟩ := locOf_val hl
  obtain ⟨⟨hol, hocc⟩, hdd⟩ := hrest (by rw [hlv]; exact hlne)
  refine ⟨fun v hvl hne hlv' => ?_, fun q hq hiq hlq => ?_⟩
  · have hvlt := (locOf_val hlv').1
    subst hlv
    obtain ⟨h1, e⟩ := hinv.2 v _ hvl hlv'
    rcases hocc with ho | ho
    · rw [e] at ho; omega
    · rw [e] at ho; exact hne ho
  · obtain ⟨hv', hne⟩ := hdd q hq hiq
    obtain ⟨hq2, e2, -⟩ := locOf_val hlq
    exact hne (UScalar.eq_of_val_eq (by rw [e2, hlv]))

/-- **Soundness of one block's check.** If `check_block` accepts block `b` (= `blk`), then with
`LO` the union of the successors' live-in sets and `A_T = LO ∪ uses(terminator)`, and `W k` the
live set before instruction `k` (backward dataflow from `A_T`): no two values live out of the
block share a location, no two values live at any program point share a location, every
instruction satisfies `InstrSafe` (definitions never clobber a live value or a value live into
its side exit, results are pairwise distinct, values live across a call are spilled), and the
block parameters satisfy `ParamsSafe`. -/
theorem check_block_ok (f : ssa.SsaFunction) (blk : ssa.SsaBlock) (b nlocs : Std.Usize) (loc : Slice Std.U32)
    (is_spill : Slice Bool) (live_in : Slice opt.util.BitSet) (calls : Slice Bool)
    (hll : loc.val.length ≤ U32.max) (hnv : f.val_types.val.length ≤ U32.max + 1)
    (h : opt.regcheck.check_block f blk b nlocs loc is_spill live_in calls = ok 0#u8) :
    ∃ hb : b.val < f.blocks.val.length, ∃ succ tu,
      opt.ir.term_succs (f.blocks.val[b.val]).term (alloc.vec.Vec.new ssa.BlockId) = ok succ ∧
      opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok tu ∧
      let LO := unionAt live_in.val succ.val
      let W := walk f.val_types.val.length live_in.val blk.instrs.val (fun j => LO j || decide (j ∈ dsN tu))
      Inj loc.val LO ∧
      (∀ k (hk : k < blk.instrs.val.length), ∃ hc : k < calls.val.length,
        InstrSafe f.val_types.val.length loc.val is_spill.val live_in.val blk.instrs.val[k] calls.val[k] (W (k + 1))) ∧
      (∀ k, k ≤ blk.instrs.val.length → Inj loc.val (W k)) ∧
      ParamsSafe loc.val blk.params.val (W 0) := by
  unfold opt.regcheck.check_block at h
  rw [bind_eq_ok] at h; obtain ⟨occ, hocc, h⟩ := h
  have hoccv : occ.val = List.replicate nlocs.val opt.regcheck.LOC_NONE := by
    obtain ⟨o, ho, hov⟩ := (spec_iff_ok _ _).1 (alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) nlocs opt.regcheck.LOC_NONE rfl)
    rw [hocc] at ho; simp at ho; subst ho; rw [hov]; simp [List.resize]
  rw [bind_eq_ok] at h; obtain ⟨live, hlive, h⟩ := h
  obtain ⟨hb, succ, hsucc, hlo⟩ := live_out_ok f b live_in live hlive
  simp only [lift, bind_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair] at h
  rw [bind_eq_ok] at h; obtain ⟨⟨b1, s1⟩, hoa, h⟩ := h
  obtain ⟨hs1l, hs1i⟩ := occupy_all_ok live loc occ.slice hll (fun l hl => by
    have : occ.slice.val = occ.val := rfl
    simp only [this, hoccv, List.getElem_replicate, none_val]) b1 s1 hoa
  simp only [uncurry_apply_pair] at h
  rw [bind_eq_ok] at h; obtain ⟨⟨e, occ1⟩, he, h⟩ := h
  simp only [uncurry_apply_pair] at h
  rw [bind_eq_ok] at h; obtain ⟨tmp, htmp, h⟩ := h
  try simp only [lift, bind_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair] at h
  rw [bind_eq_ok] at h; obtain ⟨⟨tok, live1, s4⟩, hal, h⟩ := h
  obtain ⟨am, al, ai⟩ := add_live_ok _ _ _ _ hll _ _ _ hal
  simp only [uncurry_apply_pair] at h
  rw [bind_eq_ok] at h; obtain ⟨⟨e1, occ2, live2⟩, he1, h⟩ := h
  simp only [uncurry_apply_pair] at h
  rw [bind_eq_ok] at h; obtain ⟨⟨e2, occ3⟩, he2, h⟩ := h
  simp only [uncurry_apply_pair] at h
  split at h
  · rename_i he20
    rw [c_ok] at he20; subst he20
    -- every earlier stage passed
    have hb1 : b1 = true ∧ e = 0#u8 ∧ occ1.slice = s1 := by
      split at he
      · simp at he; obtain ⟨rfl, rfl⟩ := he; rename_i hb1; exact ⟨hb1, by rw [c_ok], rfl⟩
      · simp at he; obtain ⟨rfl, rfl⟩ := he
        exfalso
        split at he1
        · simp at he1; obtain ⟨rfl, -, -⟩ := he1
          split at he2
          · rw [c_ok, c_live_out] at *; simp_all
          · rw [c_live_out] at he2; simp at he2
        · rw [bind_eq_ok] at he1; obtain ⟨⟨i, v⟩, hiv, he1⟩ := he1; simp at he1; obtain ⟨rfl, -, -⟩ := he1
          split at hiv
          · rw [c_ok, c_live_out] at *; simp_all
          · simp at hiv; obtain ⟨rfl, -⟩ := hiv
            split at he2
            · rw [c_ok, c_live_out] at *; simp_all
            · rw [c_live_out] at he2; simp at he2
    obtain ⟨hb1, rfl, hocc1⟩ := hb1
    have hI0 := hs1i hb1
    -- the terminator operands were accepted
    have hterm : tok = true ∧ e1 = 0#u8 ∧ occ2.slice = s4 ∧ live2 = live1 := by
      split at he1
      · simp at he1; obtain ⟨rfl, rfl, rfl⟩ := he1; rename_i ht; exact ⟨ht, rfl, rfl, rfl⟩
      · exfalso
        rw [bind_eq_ok] at he1; obtain ⟨⟨i, v⟩, hiv, he1⟩ := he1; simp at he1; obtain ⟨rfl, -, -⟩ := he1
        split at hiv
        · simp at hiv; obtain ⟨rfl, -⟩ := hiv
          split at he2
          · rw [c_ok, c_term] at *; simp_all
          · rw [c_term] at he2; simp at he2
        · rename_i hne; rw [c_ok] at hne; exact hne rfl
    obtain ⟨htok, rfl, hocc2, rfl⟩ := hterm
    rw [iteT (by rw [c_ok])] at he2
    try simp only [lift, bind_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair] at he2
    rw [bind_eq_ok] at he2; obtain ⟨⟨e3, l3, s7⟩, hci, he2⟩ := he2
    simp only [uncurry_apply_pair] at he2
    simp at he2; obtain ⟨rfl, rfl⟩ := he2
    rw [hocc2] at hci
    have hinv1 : Inv loc.val s4.val live2 := ai htok (by rw [← hocc1] at hI0; exact hI0)
    obtain ⟨isafe, inj, hwalk, hinv3⟩ := check_instrs_ok f (alloc.vec.Vec.deref blk.instrs) loc is_spill live_in calls
      live2 s4 hll hnv l3 s7 hci hinv1
    have hAT : bmem live2 = fun j => unionAt live_in.val succ.val j || decide (j ∈ dsN tmp) := by
      funext j; rw [am, hlo]; simp [dsN]
    refine ⟨hb, succ, tmp, hsucc, htmp, ?_, ?_, ?_, ?_⟩
    · have := hI0.inj'; rw [show bmem live = unionAt live_in.val succ.val from funext hlo] at this
      exact this
    · intro k hk
      have := isafe k (by simpa using hk)
      simpa [hAT] using this
    · intro k hk
      have := inj k (by simpa using hk)
      simpa [hAT] using this
    · have hp := params_sem (alloc.vec.Vec.deref blk.params) loc (alloc.vec.Vec.deref { slice := s7 }) l3 hll
        (by rw [deref_val]; exact hinv3) h
      rw [hwalk] at hp
      simpa [hAT] using hp
  · rename_i hne; simp at h; rw [c_ok] at hne; exact absurd h hne


theorem check_interference_blocks (f : ssa.SsaFunction) (nlocs : Std.Usize) (loc : Slice Std.U32)
    (is_spill : Slice Bool) (live_in : Slice opt.util.BitSet) (rpo : Slice Std.U32)
    (calls : Slice (alloc.vec.Vec Bool))
    (h : opt.regcheck.check_interference f nlocs loc is_spill live_in rpo calls = ok 0#u8) :
    ∀ r (hr : r < rpo.val.length), ∃ hb : rpo.val[r].val < f.blocks.val.length,
      ∃ hc : rpo.val[r].val < calls.val.length,
      opt.regcheck.check_block f f.blocks.val[rpo.val[r].val] (UScalar.cast .Usize rpo.val[r])
        nlocs loc is_spill live_in (alloc.vec.Vec.deref calls.val[rpo.val[r].val]) = ok 0#u8 := by
  unfold opt.regcheck.check_interference opt.regcheck.check_interference_loop at h
  rw [c_ok] at h
  let P := fun r (hr : r < rpo.val.length) => ∃ hb : rpo.val[r].val < f.blocks.val.length,
      ∃ hc : rpo.val[r].val < calls.val.length,
      opt.regcheck.check_block f f.blocks.val[rpo.val[r].val] (UScalar.cast .Usize rpo.val[r])
        nlocs loc is_spill live_in (alloc.vec.Vec.deref calls.val[rpo.val[r].val]) = ok 0#u8
  refine loop_ind _ (fun (z : ssa.SsaFunction × Std.U8 × Std.Usize) => rpo.val.length - z.2.2.val)
    (fun z => z.1 = f ∧ (z.2.1 = 0#u8 → ∀ r (hr : r < rpo.val.length), r < z.2.2.val → P r hr))
    (fun e => e = 0#u8 → ∀ r (hr : r < rpo.val.length), P r hr)
    ?_ _ _ ⟨rfl, fun _ r _ h => by simp at h⟩ h rfl
  rintro ⟨f1, e1, r⟩ ⟨hf, hinv⟩
  simp only at hf hinv
  subst hf
  constructor
  · intro y hy
    simp only [opt.regcheck.check_interference_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok, uncurry_apply_pair] at hy
    · rename_i hge; simp at hy; subst hy
      intro h0 r' hr'; exact hinv h0 r' hr' (by scalar_tac)
  · intro x' hx'
    simp only [opt.regcheck.check_interference_loop.body] at hx'
    split at hx'
    · rename_i hlt
      have hrl : r.val < rpo.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨⟨f2, e2⟩, hm, hx'⟩ := hx'
      simp only [uncurry_apply_pair] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨r1, hr1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hr1v := add1_ok _ _ hr1
      split at hm
      · rename_i he1
        rw [sidx _ _ hrl, bind_ok] at hm
        simp only [lift, bind_ok] at hm
        rw [bind_eq_ok] at hm; obtain ⟨sb, hsb, hm⟩ := hm
        obtain ⟨hbl, hsb'⟩ := vidx_ok _ _ _ hsb
        rw [bind_eq_ok] at hm; obtain ⟨v, hv, hm⟩ := hm
        obtain ⟨hvl, hv'⟩ := sidx_ok _ _ _ hv
        rw [bind_eq_ok] at hm; obtain ⟨e3, he3, hm⟩ := hm
        simp at hm; obtain ⟨rfl, rfl⟩ := hm
        refine ⟨⟨rfl, fun h0 r' hr' hr2 => ?_⟩, by simp; omega⟩
        simp only at h0 hr2
        rw [c_ok] at he1
        rw [hr1v] at hr2
        by_cases e : r' = r.val
        · subst e
          rw [cast_usize] at hbl hvl
          refine ⟨hbl, hvl, ?_⟩
          subst h0
          rw [hsb', hv'] at he3
          simpa [cast_usize] using he3
        · exact hinv he1 r' hr' (by omega)
      · rename_i he1
        simp at hm; obtain ⟨rfl, rfl⟩ := hm
        refine ⟨⟨rfl, fun h0 => absurd h0 (by rw [c_ok] at he1; exact he1)⟩, by simp; omega⟩
    · simp at hx'


/-- **Zero-TCB register-allocation interference soundness.** If `check_interference` (the
interference stage of `validate_function`) returns `INTERF_OK`, then for every block `b` of the
reverse post-order, relative to the given block live-in sets (`live_in`) and call-like flags
(`calls[b]`): with `LO` the union of the successors' live-in sets, `A_T = LO ∪ uses(term)` and
`W k` the live set before instruction `k`,
* no two values live out of `b` share a location (`Inj LO`);
* no two values live at any program point of `b` share a location (`Inj (W k)`);
* every instruction is `InstrSafe`: its definitions never clobber another value live after it
  or live into its side exit, its results get pairwise distinct locations, and every value live
  across a call-like instruction is in a spill slot;
* the block parameters never share a location with another value live at block entry, nor with
  each other (`ParamsSafe`). -/
theorem check_interference_sound (f : ssa.SsaFunction) (nlocs : Std.Usize) (loc : Slice Std.U32)
    (is_spill : Slice Bool) (live_in : Slice opt.util.BitSet) (rpo : Slice Std.U32)
    (calls : Slice (alloc.vec.Vec Bool))
    (hll : loc.val.length ≤ U32.max) (hnv : f.val_types.val.length ≤ U32.max + 1)
    (h : opt.regcheck.check_interference f nlocs loc is_spill live_in rpo calls = ok 0#u8) :
    ∀ r (hr : r < rpo.val.length),
      ∃ hb : rpo.val[r].val < f.blocks.val.length, ∃ hc : rpo.val[r].val < calls.val.length,
      ∃ succ tu,
      opt.ir.term_succs (f.blocks.val[rpo.val[r].val]).term (alloc.vec.Vec.new ssa.BlockId) = ok succ ∧
      opt.ir.term_uses (f.blocks.val[rpo.val[r].val]).term (alloc.vec.Vec.new ssa.ValId) = ok tu ∧
      let blk := f.blocks.val[rpo.val[r].val]
      let LO := unionAt live_in.val succ.val
      let W := walk f.val_types.val.length live_in.val blk.instrs.val (fun j => LO j || decide (j ∈ dsN tu))
      Inj loc.val LO ∧
      (∀ k (hk : k < blk.instrs.val.length), ∃ hc' : k < (calls.val[rpo.val[r].val]).val.length,
        InstrSafe f.val_types.val.length loc.val is_spill.val live_in.val blk.instrs.val[k]
          (calls.val[rpo.val[r].val]).val[k] (W (k + 1))) ∧
      (∀ k, k ≤ blk.instrs.val.length → Inj loc.val (W k)) ∧
      ParamsSafe loc.val blk.params.val (W 0) := by
  intro r hr
  obtain ⟨hb, hc, hblk⟩ := check_interference_blocks f nlocs loc is_spill live_in rpo calls h r hr
  obtain ⟨hb', succ, tu, hs, ht, rest⟩ := check_block_ok f _ _ nlocs loc is_spill live_in _ hll hnv hblk
  simp only [cast_usize] at hs
  refine ⟨hb, hc, succ, tu, hs, ht, ?_⟩
  simpa using rest

end BeamcCore.Opt.InterfProofs

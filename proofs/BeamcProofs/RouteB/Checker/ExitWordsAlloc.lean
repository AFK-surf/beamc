import BeamcProofs.RouteB.Checker.ExitWords

/-! # `W-ALLOC-SOUND` (R3): L3, the field words, and the top assembly -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.ExitWords

open BeamcCore.CertCheck
open BeamcProofs.SsaSym BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (absArena ext_prefix)
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.Sim (LaneRepr HeapView FullRepr)
open BeamcProofs.RouteB.Checker.U1Frame (Fr GT gt_vword_at)
open BeamcProofs.RouteB.Checker.Rule6Args (fr_down)

/-! ### L3: the field words represent the fields -/

/-- `l` denotes a proper list with elements `vs`. -/
def ListDen (A : BeamcProofs.SsaSym.Arena) (V : BeamcProofs.SsaSym.Env) (l : Nat)
    (vs : List BeamcProofs.Spec.FullVal) : Prop :=
  ∃ lv, denote A V l = some lv ∧ BeamcProofs.SsaSym.listVals lv = some vs

/-- One `OP_LIST` cell of a denoted list. -/
theorem listDen_step {A : BeamcProofs.SsaSym.Arena} {V : BeamcProofs.SsaSym.Env} {l h r : Nat}
    {vs : List BeamcProofs.Spec.FullVal}
    (hget : A[l]? = some (.op 16 h r)) (hd : ListDen A V l vs) :
    ∃ vh vs', vs = vh :: vs' ∧ denote A V h = some vh ∧
      (r = BeamcProofs.SsaSym.NONE → vs' = []) ∧
      (r ≠ BeamcProofs.SsaSym.NONE → ListDen A V r vs') := by
  obtain ⟨lv, hl, hlv⟩ := hd
  rw [denote.eq_def, hget] at hl
  simp only at hl
  by_cases hlt : h < l
  · rw [_root_.if_pos hlt] at hl
    cases hh : denote A V h with
    | none => rw [hh] at hl; simp at hl
    | some vh =>
      rw [hh] at hl
      simp only at hl
      by_cases hr : r = BeamcProofs.SsaSym.NONE
      · rw [_root_.if_pos hr, BeamcProofs.SsaSym.Ext.evalOpX_16_none] at hl
        cases Option.some.inj hl
        simp only [BeamcProofs.SsaSym.listVals, Option.map_some] at hlv
        cases Option.some.inj hlv
        exact ⟨vh, [], rfl, rfl, fun _ => rfl, fun e => absurd hr e⟩
      · rw [_root_.if_neg hr] at hl
        by_cases hrl : r < l
        · rw [_root_.if_pos hrl] at hl
          cases hrr : denote A V r with
          | none => rw [hrr] at hl; simp at hl
          | some vr =>
            rw [hrr] at hl
            simp only [BeamcProofs.SsaSym.Ext.evalOpX_16_some] at hl
            cases Option.some.inj hl
            simp only [BeamcProofs.SsaSym.listVals] at hlv
            cases ht : BeamcProofs.SsaSym.listVals vr with
            | none => rw [ht] at hlv; simp at hlv
            | some ts =>
              rw [ht] at hlv
              simp only [Option.map_some] at hlv
              cases Option.some.inj hlv
              exact ⟨vh, ts, rfl, rfl, fun e => absurd e hr, fun _ => ⟨vr, hrr, ht⟩⟩
        · rw [_root_.if_neg hrl] at hl; simp at hl
  · rw [_root_.if_neg hlt] at hl; simp at hl

theorem f2_append {α β : Type} {R : α → β → Prop} :
    ∀ {a : List α} {b : List β} {c : List α} {d : List β},
      List.Forall₂ R a b → List.Forall₂ R c d → List.Forall₂ R (a ++ c) (b ++ d)
  | _, _, _, _, .nil, h => by simpa using h
  | _, _, _, _, .cons r t, h => .cons r (f2_append t h)

/-- **`list_items`** reads a denoted `OP_LIST` chain: the items it collects denote the list's
elements, in order. -/
theorem list_items_den {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (pre : ar.nodes.val <+: ar'.nodes.val) {V : BeamcProofs.SsaSym.Env} {l : Std.U32}
    {out items : alloc.vec.Vec Std.U32}
    (h : ssa_sym.ssa.list_items_loop ar l out = ok (true, items))
    (hl : l ≠ ssa_sym.sym.NONE) :
    ∃ xs, items.val = out.val ++ xs ∧ ∀ vs, ListDen (absArena ar') V l.val vs →
      List.Forall₂ (fun (x : Std.U32) v => denote (absArena ar') V x.val = some v ∧
        ∃ (j r : Nat), (absArena ar')[j]? = some (BeamcProofs.SsaSym.Node.op 16 x.val r)) xs vs := by
  unfold ssa_sym.ssa.list_items_loop at h
  have Q := BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Std.U32 × alloc.vec.Vec Std.U32) => ∃ xs, x.2.val = out.val ++ xs ∧
      ∀ vs, ListDen (absArena ar') V l.val vs → ∃ vs1 vs2, vs = vs1 ++ vs2 ∧
        List.Forall₂ (fun (x : Std.U32) v => denote (absArena ar') V x.val = some v ∧
          ∃ (j r : Nat), (absArena ar')[j]? = some (BeamcProofs.SsaSym.Node.op 16 x.val r)) xs vs1 ∧
        (x.1 = ssa_sym.sym.NONE → vs2 = []) ∧
        (x.1 ≠ ssa_sym.sym.NONE → ListDen (absArena ar') V x.1.val vs2))
    (fun (y : Bool × alloc.vec.Vec Std.U32) => y.1 = true → ∃ xs, y.2.val = out.val ++ xs ∧
      ∀ vs, ListDen (absArena ar') V l.val vs →
        List.Forall₂ (fun (x : Std.U32) v => denote (absArena ar') V x.val = some v ∧
          ∃ (j r : Nat), (absArena ar')[j]? = some (BeamcProofs.SsaSym.Node.op 16 x.val r)) xs vs)
    ?_ ?_ _ _ ⟨[], by simp, fun vs hd => ⟨[], vs, rfl, List.Forall₂.nil, fun e => absurd e hl,
      fun _ => hd⟩⟩ h
  · exact Q rfl
  · rintro ⟨l1, out1⟩ x' ⟨xs, hxs, inv⟩ step
    unfold ssa_sym.ssa.list_items_loop.body at step
    dsimp only at step hxs inv
    by_cases hn : l1 = ssa_sym.sym.NONE
    · subst hn
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at step
      have e := Result.ok_injective step
      cases e
    · rw [_root_.if_pos (by simpa using hn)] at step
      obtain ⟨nd, hg, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases nd <;> dsimp only at step <;> try (have e := Result.ok_injective step; cases e; done)
      rename_i o hd rest
      revert step
      split
      swap
      · intro step; have e := Result.ok_injective step; cases e
      · intro step
        obtain ⟨out2, hp, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at e
        subst e
        have hpv : out2.val = out1.val ++ [hd] := by
          exact BeamcProofs.CertCheck.ArenaOk.vec_push_val hp
        have hget : (absArena ar')[l1.val]? = some (.op 16 hd.val rest.val) := by
          rw [BeamcProofs.SsaSym.Ext.absArena_get,
            BeamcProofs.CertCheck.AddSound.prefix_getElem? pre (BeamcProofs.CertCheck.ArenaFacts.get_ok hg)]
          first
            | rfl
            | (simp only [Option.map_some]; rfl)
            | (simp [BeamcProofs.SsaSym.Ext.absNode]; decide)
        refine ⟨xs ++ [hd], by rw [hpv, hxs]; simp, fun vs hd0 => ?_⟩
        obtain ⟨vs1, vs2, hv, f2, -, hd2⟩ := inv vs hd0
        obtain ⟨vh, vs', rfl, hvh, hr1, hr2⟩ := listDen_step hget (hd2 hn)
        refine ⟨vs1 ++ [vh], vs', by simp [hv], ?_,
          fun e => hr1 (by
            have e2 : rest = ssa_sym.sym.NONE := e
            rw [e2, BeamcProofs.CertCheck.AddSound.none_val]; rfl),
          fun e => hr2 (by
            intro e'; exact e (by
              show rest = ssa_sym.sym.NONE
              apply UScalar.eq_of_val_eq; rw [e', BeamcProofs.CertCheck.AddSound.none_val]; rfl))⟩
        exact f2_append f2 (List.Forall₂.cons ⟨hvh, _, _, hget⟩ List.Forall₂.nil)
  · rintro ⟨l1, out1⟩ ⟨b, it⟩ ⟨xs, hxs, inv⟩ step hb
    dsimp only at hb
    subst hb
    unfold ssa_sym.ssa.list_items_loop.body at step
    dsimp only at step hxs inv
    by_cases hn : l1 = ssa_sym.sym.NONE
    · have e : out1 = it := by
        simp [hn] at step
        first | exact step | exact step.symm | simpa using step
      subst e
      refine ⟨xs, hxs, fun vs hd0 => ?_⟩
      obtain ⟨vs1, vs2, hv, f2, h1, -⟩ := inv vs hd0
      rw [h1 hn, List.append_nil] at hv
      exact hv ▸ f2
    · rw [_root_.if_pos (by simpa using hn)] at step
      obtain ⟨nd, hg, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases nd <;> dsimp only at step <;> try (have e := Result.ok_injective step; cases e; done)
      revert step
      split
      all_goals intro step
      all_goals first
        | (have e := Result.ok_injective step; cases e; done)
        | (have e := Result.ok_injective step; simp at e; done)
        | (obtain ⟨out2, hp, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
           have e := Result.ok_injective step; cases e)

/-- A field word `w` of the src node `x`: a live word of a term value of `x` represents it. -/
def FWord (V : BeamcProofs.SsaSym.Env) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena) (Ew : WEnv)
    (ρ : Nat → BitVec 64) (hv : HeapView) (x w : Std.U32) : Prop :=
  ∀ xv, denote (absArena ar') V x.val = some xv → valLane xv = .Term → LiveSub Ew ar' w →
    FullRepr hv (ρ w.val) xv

/-- `alloc_word` at `depth` is sound (the induction's statement). -/
def AWok (V : BeamcProofs.SsaSym.Env) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps : certcheck_mach.path_check.P) (ρ : Nat → BitVec 64) (hv : HeapView) (depth : Std.U32) :
    Prop :=
  ∀ (ar a1 : BeamcCore.Opt.ssa_sym.sym.Arena) (v w : Std.U32) (work work1 : Std.U64),
    certcheck_mach.path_check.alloc_word ar ps v depth work = ok (w, a1, work1) →
    w ≠ ssa_sym.sym.NONE → Fr a1 ar' →
    ∀ x, denote (absArena ar') V v.val = some x → valLane x = .Term ∧ FullRepr hv (ρ w.val) x

/-- `field_word` at `depth`: its word is a field word of the node. -/
theorem fw_sound (wsound : WexpandSoundThm)
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {Ew : WEnv} {ρ : Nat → BitVec 64} {hv : HeapView}
    (nov : ar'.overflow = false) (bd : (absArena ar').length < NONE)
    (pv : PathVal (wArena ar') Ew ρ) (hep : Ew.epoch = ps.epoch.val)
    (vsem : ValSem f V ar' Ew) (lt : LitsTrue ρ ps.lits) (vle : Ew.view.Le hv)
    {depth : Std.U32}
    (sAWn : ∀ i, depth + 1#u32 = ok i → AWok V ar' ps ρ hv i)
    {ar a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {x w : Std.U32} {work work1 : Std.U64}
    (h : certcheck_mach.path_check.field_word ar ps x depth work = ok (w, a1, work1))
    (ne : w ≠ ssa_sym.sym.NONE) (fin : Fr a1 ar') : FWord V ar' Ew ρ hv x w := by
  unfold certcheck_mach.path_check.field_word at h
  obtain ⟨alive, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w0, arW, workW⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h
    obtain ⟨novW, preW⟩ := fr_down fin nov bd
    intro xv hx hl live
    have r := laneRepr_mono vle (wsound f V Ew ρ ar' ps.lits ps.epoch nov pv hep vsem lt _ ar x work
      _ _ _ hw ne (ext_prefix preW) novW live xv hx)
    rw [hl] at r
    exact r
  · obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    intro xv hx _ _
    exact (sAWn i hi _ _ _ _ _ _ h ne fin xv hx).2

/-- `field_words` from item `i`: the words it appends are field words of the items, one each. -/
theorem fws_sound {V : BeamcProofs.SsaSym.Env} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {Ew : WEnv} {ρ : Nat → BitVec 64} {hv : HeapView}
    {depth : Std.U32}
    (sFW : ∀ (ar a1 : BeamcCore.Opt.ssa_sym.sym.Arena) (x w : Std.U32) (work work1 : Std.U64),
      certcheck_mach.path_check.field_word ar ps x depth work = ok (w, a1, work1) →
      w ≠ ssa_sym.sym.NONE → Fr a1 ar' → FWord V ar' Ew ρ hv x w) :
    ∀ (n : Nat) (ar a2 : BeamcCore.Opt.ssa_sym.sym.Arena) (items : Slice Std.U32) (i : Std.Usize)
      (work work2 : Std.U64) (want ws : alloc.vec.Vec Std.U32),
      (Slice.len items).val - i.val ≤ n → i.val ≤ items.val.length →
      certcheck_mach.path_check.field_words ar ps items i depth work want = ok (some ws, a2, work2) →
      Fr a2 ar' →
      ∃ zs, ws.val = want.val ++ zs ∧ i.val + zs.length = items.val.length ∧
        ∀ k (hk : k < zs.length), ∃ x,
        items.val[i.val + k]? = some x ∧ zs[k] ≠ ssa_sym.sym.NONE ∧ FWord V ar' Ew ρ hv x zs[k] := by
  intro n
  induction n with
  | zero =>
    intro ar a2 items i work work2 want ws hn hil h _
    unfold certcheck_mach.path_check.field_words at h
    have hc : i ≥ Slice.len items := by scalar_tac
    dsimp only at h
    rw [_root_.if_pos hc] at h
    cases Result.ok_injective h
    have := Slice.len_val items
    exact ⟨[], by simp, by simp; scalar_tac, fun k hk => absurd hk (by simp)⟩
  | succ n ih =>
    intro ar a2 items i work work2 want ws hn hil h fin
    unfold certcheck_mach.path_check.field_words at h
    dsimp only at h
    have lv := Slice.len_val items
    by_cases hc : i ≥ Slice.len items
    · rw [_root_.if_pos hc] at h
      cases Result.ok_injective h
      exact ⟨[], by simp, by simp; scalar_tac, fun k hk => absurd hk (by simp)⟩
    · rw [_root_.if_neg hc] at h
      obtain ⟨it, hit, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨w1, ar1, work1⟩, hw1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      try simp only [uncurry_apply_pair] at h
      split at h
      · simp at h
      · rename_i wne
        obtain ⟨want1, hp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨i3, hi3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e3 := BeamcProofs.Ssa.add1_ok _ _ hi3
        have fr2 : Fr ar1 a2 := (BeamcProofs.RouteB.Checker.U1Frame.aw_all (9 - depth.val) depth le_rfl).2.2
          ar1 ps items i3 work1 want1 _ h
        have hcl : i.val < items.val.length := by scalar_tac
        obtain ⟨zs, hzs, hlen, hk⟩ := ih ar1 a2 items i3 work1 work2 want1 ws (by scalar_tac)
          (by omega) h fin
        have hpv := BeamcProofs.CertCheck.ArenaOk.vec_push_val hp
        have wne' : w1 ≠ ssa_sym.sym.NONE := by simpa using wne
        have fw1 := sFW _ _ _ _ _ _ hw1 wne' (fr2.trans fin)
        obtain ⟨hlt, hite⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hit
        refine ⟨w1 :: zs, by rw [hzs, hpv]; simp, by simp; omega, fun k hk' => ?_⟩
        rcases k with _ | k
        · exact ⟨it, by rw [hite]; simp, wne', fw1⟩
        · obtain ⟨x, hx, ne2, fw2⟩ := hk k (by simpa using hk')
          exact ⟨x, by rw [← hx, e3]; congr 1; omega, ne2, fw2⟩

/-! ### Small facts for the assembly -/

theorem hdr_tuple_ok : abi.HDR_TUPLE = ok 0#u64 := by
  unfold abi.HDR_TUPLE
  rw [BeamcProofs.ushl_ok _ _ (by decide) (by decide)]
  rfl

/-- `make_header(HDR_TUPLE, n)` is `n · 64`. -/
theorem make_header_tuple (arity : Std.U64) (ha : arity.val < 2 ^ 58) :
    ∃ h, abi.make_header 0#u64 arity = ok h ∧ h.val = arity.val * 64 := by
  refine ⟨⟨arity.bv <<< 6⟩, ?_, ?_⟩
  · unfold abi.make_header
    simp (disch := decide) only [abi.HDR_ARITY_SHIFT, abi.HDR_SUBTAG_MASK,
      abi.TAG_PRIMARY_HEADER, BeamcProofs.ushl_u_ok, lift, bind_ok]
    congr 1
    apply UScalar.eq_of_val_eq
    show (((arity.bv <<< 6) ||| (0#64 &&& 60#64)) ||| 0#64).toNat = (arity.bv <<< 6).toNat
    simp
  · show (arity.bv <<< 6).toNat = arity.val * 64
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have : arity.bv.toNat = arity.val := rfl
    rw [this, Nat.mod_eq_of_lt (by omega)]

/-- Consecutive stable words, each representing its element. -/
theorem elems_of {hv : HeapView} :
    ∀ (es : List BeamcProofs.Spec.FullVal) (a : Nat),
      (∀ k (hk : k < es.length), ∃ w, hv.stable (a + 8 * k) = some w ∧
        FullRepr hv (BitVec.ofNat 64 w.toNat) es[k]) →
      BeamcProofs.Sim.FullReprElems hv a es
  | [], _, _ => .nil
  | e :: es, a, h => by
    obtain ⟨w, hw, hr⟩ := h 0 (by simp)
    refine .cons (by simpa using hw) (by simpa using hr) (elems_of es (a + 8) (fun k hk => ?_))
    obtain ⟨w', hw', hr'⟩ := h (k + 1) (by simp; omega)
    exact ⟨w', by rw [← hw']; congr 1; omega, by simpa using hr'⟩

/-- The word of `ρ x` stored and read back. -/
theorem word_roundtrip (x : BitVec 64) : BitVec.ofNat 64 (UInt64.ofNat x.toNat).toNat = x := by
  apply BitVec.eq_of_toNat_eq
  simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

/-- `list_items` from `NONE`: nothing. -/
theorem list_items_none {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {out items : alloc.vec.Vec Std.U32}
    {b : Bool} (h : ssa_sym.ssa.list_items_loop ar ssa_sym.sym.NONE out = ok (b, items)) :
    items = out := by
  unfold ssa_sym.ssa.list_items_loop at h
  have Q := BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Std.U32 × alloc.vec.Vec Std.U32) => x = (ssa_sym.sym.NONE, out))
    (fun (y : Bool × alloc.vec.Vec Std.U32) => y.2 = out) ?_ ?_ _ _ rfl h
  · exact Q
  · rintro x x' rfl step
    unfold ssa_sym.ssa.list_items_loop.body at step
    dsimp only at step
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at step
    have e := Result.ok_injective step
    cases e
  · rintro x y rfl step
    unfold ssa_sym.ssa.list_items_loop.body at step
    dsimp only at step
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at step
    have e := Result.ok_injective step
    cases e
    rfl

/-- What `AwCand` gives besides the words: every wanted word is a value the epoch wrote. -/
theorem aw_written {ar0 ar3 T : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {want : alloc.vec.Vec Std.U32} {size : Std.I64} {found : Std.U32} {ρ : Nat → BitVec 64}
    (c : AwCand ar0 ar3 ps want size found)
    (hvT : BeamcProofs.CertCheck.AddSound.SumVal ρ T) (pre : ar3.nodes.val <+: T.nodes.val)
    (no : ar3.overflow = false) (w8 : ∀ e ∈ ps.mem.val, e.2.1 = 8#u8) :
    ∀ k (hk : k < want.val.length), ∃ e ∈ ps.mem.val, e.2.2 = want.val[k] := by
  obtain ⟨arc, ar2, c, hc, h, off, t0, tf, w0, p1, p2, p3, o1, o2, hw0, hmc, hbf, hb0, hbh, r0, r8,
    rroom, rtop, hat⟩ := c
  have ok1 := alloc_at_ok hat hvT (p3.trans pre) (ovf_false_of o2 no) w8
  intro k hk
  obtain ⟨pre', x, post, hm, hx, -⟩ := ok1 k (by simpa [alloc.vec.Vec.deref] using hk)
  exact ⟨x, by rw [hm]; simp, by simpa [alloc.vec.Vec.deref] using hx⟩

/-- The common premises of the assembly (the exit state, as `alloc_word_sound` gets them). -/
structure AwCtx (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env)
    (ar' : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : certcheck_mach.path_check.P) (Ew : WEnv)
    (ρ : Nat → BitVec 64) (hv : HeapView) : Prop where
  nov : ar'.overflow = false
  bd : (absArena ar').length < NONE
  pv : PathVal (wArena ar') Ew ρ
  hep : Ew.epoch = ps.epoch.val
  vsem : ValSem f V ar' Ew
  lt : LitsTrue ρ ps.lits
  mlive : MemLive Ew ar' ps
  vle : Ew.view.Le hv
  mem : AllocExitMem ps ρ hv
  w8 : ∀ e ∈ ps.mem.val, e.2.1 = 8#u8
  roomb : ps.room.val < 2 ^ 32

theorem AwCtx.sum {f V ar' ps Ew ρ hv} (C : AwCtx f V ar' ps Ew ρ hv) :
    BeamcProofs.CertCheck.AddSound.SumVal ρ ar' :=
  BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal C.pv (by
    have := C.bd; simp [absArena] at this; unfold NONE at this; omega)

/-- A node of a framed arena is the same node in the exit arena. -/
theorem AwCtx.get {f V ar' ps Ew ρ hv} (C : AwCtx f V ar' ps Ew ρ hv)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} (fr : Fr ar ar') {x : Std.U32}
    {n : BeamcCore.Opt.ssa_sym.sym.Node} (h : ssa_sym.sym.Arena.get ar x = ok n) :
    (absArena ar')[x.val]? = some (BeamcProofs.SsaSym.Ext.absNode n) := by
  obtain ⟨-, pre⟩ := fr_down fr C.nov C.bd
  rw [BeamcProofs.SsaSym.Ext.absArena_get,
    BeamcProofs.CertCheck.AddSound.prefix_getElem? (ext_prefix pre)
      (BeamcProofs.CertCheck.ArenaFacts.get_ok h)]
  rfl

/-- A term-lane operand of an `Op` node of the exit arena has a term value. -/
theorem AwCtx.lane {f V ar' ps Ew ρ hv} (C : AwCtx f V ar' ps Ew ρ hv) {j o a b : Nat}
    (hj : (absArena ar')[j]? = some (.op o a b)) (sig : BeamcProofs.SsaSym.opSig o =
      some ([some BeamcCore.Opt.ssa.ValType.Term, some BeamcCore.Opt.ssa.ValType.Term],
        BeamcCore.Opt.ssa.ValType.Term))
    {va : BeamcProofs.Spec.FullVal} (hd : denote (absArena ar') V a = some va) :
    valLane va = .Term := by
  obtain ⟨ins, out, hs, hm⟩ := C.vsem.typed j o a b (Or.inl hj)
  rw [sig] at hs
  cases hs
  obtain ⟨la, -⟩ := hm
  simp only [BeamcProofs.SsaSym.LaneFits] at la
  cases hl : BeamcProofs.SsaSym.laneOf f (absArena ar') a with
  | none => rw [hl] at la; simp at la
  | some t =>
    rw [hl] at la
    have := C.vsem.denoteTyped a t va hl hd
    rw [this]
    cases t <;> simp_all [BeamcProofs.SsaSym.valTypeCode]

/-- A term-lane second operand of an `Op` node of the exit arena has a term value. -/
theorem AwCtx.lane2 {f V ar' ps Ew ρ hv} (C : AwCtx f V ar' ps Ew ρ hv) {j o a b : Nat}
    (hj : (absArena ar')[j]? = some (.op o a b)) (sig : BeamcProofs.SsaSym.opSig o =
      some ([some BeamcCore.Opt.ssa.ValType.Term, some BeamcCore.Opt.ssa.ValType.Term],
        BeamcCore.Opt.ssa.ValType.Term))
    (hbn : b ≠ BeamcProofs.SsaSym.NONE)
    {vb : BeamcProofs.Spec.FullVal} (hd : denote (absArena ar') V b = some vb) :
    valLane vb = .Term := by
  obtain ⟨ins, out, hs, hm⟩ := C.vsem.typed j o a b (Or.inl hj)
  rw [sig] at hs
  cases hs
  obtain ⟨-, lb⟩ := hm
  rcases lb with e | lb
  · exact absurd e hbn
  simp only [BeamcProofs.SsaSym.LaneFits] at lb
  cases hl : BeamcProofs.SsaSym.laneOf f (absArena ar') b with
  | none => rw [hl] at lb; simp at lb
  | some t =>
    rw [hl] at lb
    have := C.vsem.denoteTyped b t vb hl hd
    rw [this]
    cases t <;> simp_all [BeamcProofs.SsaSym.valTypeCode]

/-- The object's pointer: `found + tag` represents the object `FullRepr` builds at `found`. -/
theorem tagged_ptr {ρ : Nat → BitVec 64} {found : Std.U32} (tag : Nat) (htag : tag < 8)
    (al : (ρ found.val).toNat % 8 = 0) :
    ρ found.val + BitVec.ofNat 64 tag = BitVec.ofNat 64 ((ρ found.val).toNat + tag) := by
  apply BitVec.eq_of_toNat_eq
  have := (ρ found.val).isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := tag) (by omega)]
  all_goals omega

/-- The tag word and the pointer: `imm tag` then `add found t`, valued `ρ found + tag`. -/
theorem tag_add {ar3 ar4 ar5 T : BeamcCore.Opt.ssa_sym.sym.Arena} {ρ : Nat → BitVec 64}
    {found t r : Std.U32} {c : Std.U64}
    (hi : ssa_sym.sym.Arena.imm ar3 c = ok (t, ar4))
    (ha : ssa_sym.sym.Arena.add ar4 found t false = ok (r, ar5))
    (hvT : BeamcProofs.CertCheck.AddSound.SumVal ρ T) (pre : ar5.nodes.val <+: T.nodes.val)
    (no : ar5.overflow = false) :
    ρ r.val = ρ found.val + c.bv ∧ ar3.nodes.val <+: ar5.nodes.val ∧
      (ar3.overflow = true → ar5.overflow = true) := by
  obtain ⟨p45, o45, hr⟩ := BeamcProofs.CertCheck.AddSound.add_sound (ρ := ρ) ha
  obtain ⟨p34, o34⟩ := BeamcProofs.CertCheck.AddSound.imm_grow hi
  have no4 : ar4.overflow = false := ovf_false_of o45 no
  obtain ⟨hc, -, -, -⟩ := BeamcProofs.CertCheck.AddSound.imm_node (ρ := ρ) hi (p45.trans pre) no4 hvT
  refine ⟨?_, p34.trans p45, fun e => o45 (o34 e)⟩
  rw [hr T hvT pre no, hc]
  rfl

/-- A denoted `MakeTuple` node (`op 14 (Int n) list` in the mirror). -/
theorem tuple_den {A : BeamcProofs.SsaSym.Arena} {V : BeamcProofs.SsaSym.Env} {i a b : Nat} {n : Int}
    {x : BeamcProofs.Spec.FullVal}
    (hi : A[i]? = some (.op 14 a b)) (ha : A[a]? = some (.int n)) (hx : denote A V i = some x) :
    ∃ vs, x = .tuple vs ∧ (vs.length : Int) = n ∧
      ((b = BeamcProofs.SsaSym.NONE ∧ vs = []) ∨
        (b ≠ BeamcProofs.SsaSym.NONE ∧ ListDen A V b vs)) := by
  rw [denote.eq_def, hi] at hx
  simp only at hx
  have da : denote A V a = some (.int n) := by rw [denote.eq_def, ha]
  by_cases hlt : a < i
  · rw [_root_.if_pos hlt, da] at hx
    simp only at hx
    by_cases hb : b = BeamcProofs.SsaSym.NONE
    · rw [_root_.if_pos hb, BeamcProofs.SsaSym.Ext.evalOpX_14_none] at hx
      by_cases hn : n = 0
      · rw [_root_.if_pos hn] at hx
        cases Option.some.inj hx
        exact ⟨[], rfl, by simp [hn], Or.inl ⟨hb, rfl⟩⟩
      · rw [_root_.if_neg hn] at hx; simp at hx
    · rw [_root_.if_neg hb] at hx
      by_cases hbl : b < i
      · rw [_root_.if_pos hbl] at hx
        cases db : denote A V b with
        | none => rw [db] at hx; simp at hx
        | some lv =>
          rw [db] at hx
          simp only [BeamcProofs.SsaSym.Ext.evalOpX_14_some] at hx
          cases hl : BeamcProofs.SsaSym.listVals lv with
          | none => rw [hl] at hx; simp at hx
          | some xs =>
            rw [hl] at hx
            simp only [Option.bind_some] at hx
            by_cases hn : (xs.length : Int) = n
            · rw [_root_.if_pos hn] at hx
              cases Option.some.inj hx
              exact ⟨xs, rfl, hn, Or.inr ⟨hb, lv, db, hl⟩⟩
            · rw [_root_.if_neg hn] at hx; simp at hx
      · rw [_root_.if_neg hbl] at hx; simp at hx
  · rw [_root_.if_neg hlt] at hx; simp at hx

/-- A denoted `MakeCons` node. -/
theorem cons_den {A : BeamcProofs.SsaSym.Arena} {V : BeamcProofs.SsaSym.Env} {i a b : Nat}
    {x : BeamcProofs.Spec.FullVal}
    (hi : A[i]? = some (.op 15 a b)) (hx : denote A V i = some x) :
    ∃ va vb, x = .cons va vb ∧ denote A V a = some va ∧ denote A V b = some vb := by
  rw [denote.eq_def, hi] at hx
  simp only at hx
  by_cases hlt : a < i
  · rw [_root_.if_pos hlt] at hx
    cases da : denote A V a with
    | none => rw [da] at hx; simp at hx
    | some va =>
      rw [da] at hx
      simp only at hx
      by_cases hb : b = BeamcProofs.SsaSym.NONE
      · rw [_root_.if_pos hb] at hx
        have : BeamcProofs.SsaSym.evalOpX V.names 15 va none = none := by cases va <;> rfl
        rw [this] at hx; simp at hx
      · rw [_root_.if_neg hb] at hx
        by_cases hbl : b < i
        · rw [_root_.if_pos hbl] at hx
          cases db : denote A V b with
          | none => rw [db] at hx; simp at hx
          | some vb =>
            rw [db] at hx
            simp only [BeamcProofs.SsaSym.Ext.evalOpX_15] at hx
            cases Option.some.inj hx
            exact ⟨va, vb, rfl, rfl, rfl⟩
        · rw [_root_.if_neg hbl] at hx; simp at hx
  · rw [_root_.if_neg hlt] at hx; simp at hx

/-- **One level of `alloc_word`** (tuple and cons), given its field words. -/
theorem aw_step {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {Ew : WEnv} {ρ : Nat → BitVec 64} {hv : HeapView} (C : AwCtx f V ar' ps Ew ρ hv)
    {depth : Std.U32}
    (sFW : ∀ (ar a1 : BeamcCore.Opt.ssa_sym.sym.Arena) (x w : Std.U32) (work work1 : Std.U64),
      certcheck_mach.path_check.field_word ar ps x depth work = ok (w, a1, work1) →
      w ≠ ssa_sym.sym.NONE → Fr a1 ar' → FWord V ar' Ew ρ hv x w) :
    AWok V ar' ps ρ hv depth := by
  intro ar a1 v w work work1 h ne fin x hx
  have frA : Fr ar a1 := BeamcProofs.RouteB.Checker.U1Frame.gt_alloc_word _ h
  have frT : Fr ar ar' := frA.trans fin
  have hvT := C.sum
  unfold certcheck_mach.path_check.alloc_word at h
  by_cases h1 : depth > 8#u32
  · rw [_root_.if_pos h1] at h; cases Result.ok_injective h; exact absurd rfl ne
  rw [_root_.if_neg h1] at h
  by_cases h2 : ps.heap = ssa_sym.sym.NONE
  · rw [_root_.if_pos h2] at h; cases Result.ok_injective h; exact absurd rfl ne
  rw [_root_.if_neg h2] at h
  by_cases hne0' : ps.heap0 = ssa_sym.sym.NONE
  · rw [_root_.if_pos hne0'] at h; cases Result.ok_injective h; exact absurd rfl ne
  rw [_root_.if_neg hne0'] at h
  have hne0 : ps.heap0 ≠ ssa_sym.sym.NONE := hne0'
  by_cases hroom : ps.room <= 0#i64
  · rw [_root_.if_pos hroom] at h; cases Result.ok_injective h; exact absurd rfl ne
  rw [_root_.if_neg hroom] at h
  have hroom' : 0 < ps.room.val := by
    have : ¬ ps.room.val ≤ 0 := fun e => hroom (by scalar_tac)
    omega
  obtain ⟨nd, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hvget := C.get frT hnd
  cases nd
  all_goals first
    | (cases Result.ok_injective h; exact absurd rfl ne)
    | skip
  rename_i op l n1
  dsimp only at h
  by_cases hop : op = ssa_sym.ssa.OP_MAKE_TUPLE
  · -- a tuple
    rw [_root_.if_pos hop] at h
    obtain ⟨n2, hn2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hn2get := C.get frT hn2
    cases n2
    all_goals first
      | (cases Result.ok_injective h; exact absurd rfl ne)
      | skip
    rename_i k
    dsimp only at h
    by_cases hk0 : k >= 0#i64
    swap
    · rw [_root_.if_neg hk0] at h; cases Result.ok_injective h; exact absurd rfl ne
    rw [_root_.if_pos hk0] at h
    obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i1, hi1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    by_cases hii : i < i1
    swap
    · rw [_root_.if_neg hii] at h; cases Result.ok_injective h; exact absurd rfl ne
    rw [_root_.if_pos hii] at h
    obtain ⟨arity, harity, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨b, items⟩, hli, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    try simp only [uncurry_apply_pair] at h
    by_cases hb : b = true
    swap
    · rw [_root_.if_neg hb] at h; cases Result.ok_injective h; exact absurd rfl ne
    rw [_root_.if_pos hb] at h
    obtain ⟨i3, hi3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    by_cases hne3 : (i3 != arity) = true
    · rw [_root_.if_pos hne3] at h; cases Result.ok_injective h; exact absurd rfl ne
    rw [_root_.if_neg hne3] at h
    by_cases hmax : alloc.vec.Vec.len items > certcheck_mach.path_check.MAX_ALLOC_FIELDS
    · rw [_root_.if_pos hmax] at h; cases Result.ok_injective h; exact absurd rfl ne
    rw [_root_.if_neg hmax] at h
    obtain ⟨i5, hi5, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i6, hi6, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨i7, ar1⟩, hi7, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨want, hwant, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨o, ar2, work2⟩, hfw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    try simp only [uncurry_apply_pair] at h
    cases o with
    | none => cases Result.ok_injective h; exact absurd rfl ne
    | some ws =>
    dsimp only at h
    obtain ⟨i9, hi9, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨size, hsize, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar3, work3, found⟩, hloop, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    try simp only [uncurry_apply_pair] at h
    by_cases hfound : found = ssa_sym.sym.NONE
    · rw [_root_.if_pos hfound] at h; cases Result.ok_injective h; exact absurd rfl ne
    rw [_root_.if_neg hfound] at h
    obtain ⟨⟨t, ar4⟩, ht, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨⟨i10, ar5⟩, hadd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    try simp only [uncurry_apply_pair] at h
    cases Result.ok_injective h
    -- frames
    obtain ⟨novA, preA⟩ := fr_down fin C.nov C.bd
    have preA' := ext_prefix preA
    obtain ⟨hw, p35, o35⟩ := tag_add (ρ := ρ) ht hadd hvT preA' novA
    have no3 : ar3.overflow = false := ovf_false_of o35 novA
    have pre3 : ar3.nodes.val <+: ar'.nodes.val := p35.trans preA'
    have fr23 : Fr ar2 ar3 := BeamcProofs.RouteB.Checker.U1Frame.gt_awl0 _ hloop
    have fr3 : Fr ar3 ar' := (Fr.of_grows ⟨p35, o35⟩).trans fin
    have cand := aw_loop0 hloop (by simpa using hfound)
    -- the field words
    have hpv := BeamcProofs.CertCheck.ArenaOk.vec_push_val hwant
    obtain ⟨zs, hzs, hzl, hzk⟩ := fws_sound sFW _ ar1 ar2 (alloc.vec.Vec.deref items) 0#usize work work2
      want ws (le_refl _) (by simp) hfw (fr23.trans fr3)
    -- the sizes
    have nlen : (alloc.vec.Vec.len items).val = items.val.length := alloc.vec.Vec.len_val items
    have dlen : (alloc.vec.Vec.deref items).val = items.val := by simp [alloc.vec.Vec.deref]
    rw [dlen] at hzl hzk
    have z0 : (0#usize : Std.Usize).val = 0 := rfl
    simp only [z0, zero_add] at hzl hzk
    -- the lengths: `items` has `arity` elements, at most `MAX_ALLOC_FIELDS`
    have i3E : i3 = UScalar.cast .U64 (alloc.vec.Vec.len items) := (Result.ok_injective hi3).symm
    have hmx : items.val.length ≤ 256 := by
      have : ¬ (alloc.vec.Vec.len items > certcheck_mach.path_check.MAX_ALLOC_FIELDS) := hmax
      simp only [certcheck_mach.path_check.MAX_ALLOC_FIELDS] at this
      scalar_tac
    have i3v : i3.val = items.val.length := by
      rw [i3E, UScalar.cast_val_eq]; simp [nlen]; omega
    have ar3E : i3 = arity := UScalar.eq_of_val_eq (by simpa using hne3)
    have arv : arity.val = items.val.length := by rw [← ar3E, i3v]
    -- the value
    have hv14 : (absArena ar')[v.val]? = some (.op 14 n1.val l.val) := by
      rw [hvget]; simp [BeamcProofs.SsaSym.Ext.absNode, hop, ssa_sym.ssa.OP_MAKE_TUPLE]
    have hn1 : (absArena ar')[n1.val]? = some (.int k.val) := by
      rw [hn2get]; rfl
    obtain ⟨vs, rfl, vlen, hvs⟩ := tuple_den hv14 hn1 hx
    refine ⟨rfl, ?_⟩
    -- the items denote the elements
    have fr1 : Fr ar ar' := frT
    have preT : ar.nodes.val <+: ar'.nodes.val := ext_prefix (fr_down frT C.nov C.bd).2
    have den : List.Forall₂ (fun (x : Std.U32) v => denote (absArena ar') V x.val = some v ∧
        ∃ (j r : Nat), (absArena ar')[j]? = some (BeamcProofs.SsaSym.Node.op 16 x.val r)) items.val vs := by
      rcases hvs with ⟨hl, hvn⟩ | ⟨hl, hld⟩
      · have hl' : l = ssa_sym.sym.NONE := by
          apply UScalar.eq_of_val_eq; rw [hl, BeamcProofs.CertCheck.AddSound.none_val]; rfl
        subst hl'
        have := list_items_none hli
        subst this
        rw [hvn]; exact List.Forall₂.nil
      · have hl' : l ≠ ssa_sym.sym.NONE := fun e => hl (by rw [e, BeamcProofs.CertCheck.AddSound.none_val]; rfl)
        rw [hb] at hli
        obtain ⟨xs, hxs, hf⟩ := list_items_den preT hli hl'
        have : items.val = xs := by rw [hxs]; simp [alloc.vec.Vec.new]
        rw [this]
        exact hf vs hld
    have vsl : vs.length = items.val.length := den.length_eq.symm
    -- the object's words
    have wsl : ws.val = i7 :: zs := by rw [hzs, hpv]; simp [alloc.vec.Vec.new]
    have hi9 : i9 = UScalar.hcast .I64 (alloc.vec.Vec.len ws) := (Result.ok_injective hi9).symm
    have wslen : ws.val.length = items.val.length + 1 := by rw [wsl]; simp; omega
    have hsz : size.val = 8 * ws.val.length := by
      have m := IScalar.mul_equiv 8#i64 i9
      have hsz' : IScalar.mul 8#i64 i9 = ok size := hsize
      rw [hsz'] at m
      try simp only at m
      have h8 : (8#i64 : Std.I64).val = 8 := by decide
      have i9v : i9.val = ws.val.length := by
        have nlw : (alloc.vec.Vec.len ws).val = ws.val.length := alloc.vec.Vec.len_val ws
        rw [hi9, UScalar.hcast_val_eq, nlw, Int.bmod_def]
        simp only [IScalarTy.numBits, show (2:Int) ^ 64 = 18446744073709551616 by norm_num]
        split <;> omega
      rw [m.2.2.1, h8, i9v]
    obtain ⟨al, words⟩ := aw_mem cand hsz hvT pre3 no3 C.w8 C.mem hne0 hroom' C.roomb
    have wr := aw_written cand hvT pre3 no3 C.w8
    -- the header word
    have hi5' : i5 = 0#u64 := by rw [hdr_tuple_ok] at hi5; exact (Result.ok_injective hi5).symm
    subst hi5'
    obtain ⟨hh, hhE, hhv⟩ := make_header_tuple arity (by omega)
    rw [hhE] at hi6
    cases Result.ok_injective hi6
    have fr12 : Fr ar1 ar2 := (BeamcProofs.RouteB.Checker.U1Frame.aw_all (9 - depth.val) depth le_rfl).2.2
      ar1 ps _ _ _ _ _ hfw
    obtain ⟨no1, pre1⟩ := fr_down (fr12.trans (fr23.trans fr3)) C.nov C.bd
    obtain ⟨h7, -, -, -⟩ := BeamcProofs.CertCheck.AddSound.imm_node (ρ := ρ) hi7 (ext_prefix pre1) no1 hvT
    -- the representation
    rw [hw]
    have hb2 : (abi.TAG_PRIMARY_BOXED).bv = BitVec.ofNat 64 2 := by
      simp only [abi.TAG_PRIMARY_BOXED]; rfl
    rw [hb2, tagged_ptr 2 (by decide) al]
    have plt := (ρ found.val).isLt
    refine FullRepr.tuple al (by omega) (by omega) ?_ ?_
    · have w0 := words 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at w0
      rw [w0]
      congr 1
      have e0 : ws.val[0] = i7 := by simp [wsl]
      rw [e0, h7]
      unfold BeamcProofs.Spec.makeHeader BeamcProofs.Spec.hdrTuple
      rw [vsl, ← arv]
      congr 1
      all_goals (show hh.val = _; rw [hhv]; try ring)
    · refine elems_of vs _ (fun j hj => ?_)
      have wj := words (j + 1) (by omega)
      have ej : ws.val[j + 1] = zs[j]'(by omega) := by simp [wsl]
      refine ⟨_, by rw [← wj]; congr 1; omega, ?_⟩
      rw [ej, word_roundtrip]
      obtain ⟨xj, hxj, -, fwj⟩ := hzk j (by omega)
      obtain ⟨dj, jj, rj, hjj⟩ := (List.forall₂_iff_get.mp den).2 j (by omega) (by omega)
      have hxj' : items.val[j] = xj := by
        rw [List.getElem?_eq_some_iff] at hxj; exact hxj.2
      subst hxj'
      have lane := C.lane hjj rfl dj
      obtain ⟨e, he, hev⟩ := wr (j + 1) (by omega)
      have live := C.mlive e he
      rw [hev, ej] at live
      exact fwj _ dj lane live
  · rw [_root_.if_neg hop] at h
    have hnt := hop
    by_cases hcons : op = ssa_sym.ssa.OP_MAKE_CONS
    · -- a cons
      rw [_root_.if_pos hcons] at h
      obtain ⟨⟨a, arA, workA⟩, haw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      try simp only [uncurry_apply_pair] at h
      obtain ⟨⟨b, arB, workB⟩, hbw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      try simp only [uncurry_apply_pair] at h
      by_cases hane : a = ssa_sym.sym.NONE
      · rw [_root_.if_pos hane] at h; cases Result.ok_injective h; exact absurd rfl ne
      rw [_root_.if_neg hane] at h
      by_cases hbne : b = ssa_sym.sym.NONE
      · rw [_root_.if_pos hbne] at h; cases Result.ok_injective h; exact absurd rfl ne
      rw [_root_.if_neg hbne] at h
      obtain ⟨want, hwant, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨want1, hwant1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨size, hsize, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar3, work3, found⟩, hloop, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      try simp only [uncurry_apply_pair] at h
      by_cases hfound : found = ssa_sym.sym.NONE
      · rw [_root_.if_pos hfound] at h; cases Result.ok_injective h; exact absurd rfl ne
      rw [_root_.if_neg hfound] at h
      obtain ⟨⟨t, ar4⟩, ht, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      try simp only [uncurry_apply_pair] at h
      obtain ⟨⟨i10, ar5⟩, hadd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      try simp only [uncurry_apply_pair] at h
      cases Result.ok_injective h
      obtain ⟨novA, preA⟩ := fr_down fin C.nov C.bd
      have preA' := ext_prefix preA
      obtain ⟨hw, p35, o35⟩ := tag_add (ρ := ρ) ht hadd hvT preA' novA
      have no3 : ar3.overflow = false := ovf_false_of o35 novA
      have pre3 : ar3.nodes.val <+: ar'.nodes.val := p35.trans preA'
      have frB3 : Fr arB ar3 := BeamcProofs.RouteB.Checker.U1Frame.gt_awl1 _ hloop
      have fr3 : Fr ar3 ar' := (Fr.of_grows ⟨p35, o35⟩).trans fin
      have frAB : Fr arA arB := (BeamcProofs.RouteB.Checker.U1Frame.aw_all (9 - depth.val) depth le_rfl).2.1
        arA ps _ _ _ hbw
      have fwa := sFW _ _ _ _ _ _ haw (by simpa using hane) (frAB.trans (frB3.trans fr3))
      have fwb := sFW _ _ _ _ _ _ hbw (by simpa using hbne) (frB3.trans fr3)
      have cand := aw_loop1 hloop (by simpa using hfound)
      have hpv := BeamcProofs.CertCheck.ArenaOk.vec_push_val hwant
      have hpv1 := BeamcProofs.CertCheck.ArenaOk.vec_push_val hwant1
      have wsl : want1.val = [a, b] := by rw [hpv1, hpv]; simp [alloc.vec.Vec.new]
      have hsz : size.val = 8 * want1.val.length := by
        have hi1' : i1 = UScalar.hcast .I64 (alloc.vec.Vec.len want1) := (Result.ok_injective hi1).symm
        have m := IScalar.mul_equiv 8#i64 i1
        have hsz' : IScalar.mul 8#i64 i1 = ok size := hsize
        rw [hsz'] at m
        try simp only at m
        have h8 : (8#i64 : Std.I64).val = 8 := by decide
        have l2 : want1.val.length = 2 := by simp [wsl]
        have i1v : i1.val = want1.val.length := by
          have nlw : (alloc.vec.Vec.len want1).val = want1.val.length := alloc.vec.Vec.len_val want1
          rw [hi1', UScalar.hcast_val_eq, nlw, Int.bmod_def]
          simp only [IScalarTy.numBits, show (2:Int) ^ 64 = 18446744073709551616 by norm_num]
          split <;> omega
        rw [m.2.2.1, h8, i1v]
      obtain ⟨al, words⟩ := aw_mem cand hsz hvT pre3 no3 C.w8 C.mem hne0 hroom' C.roomb
      have wr := aw_written cand hvT pre3 no3 C.w8
      have hv15 : (absArena ar')[v.val]? = some (.op 15 l.val n1.val) := by
        rw [hvget]
        have h14 : ¬ op.val = 14 := fun e => hnt (by
          apply UScalar.eq_of_val_eq; rw [e]; unfold ssa_sym.ssa.OP_MAKE_TUPLE; rfl)
        have h15 : op.val = 15 := by rw [hcons]; unfold ssa_sym.ssa.OP_MAKE_CONS; rfl
        simp [BeamcProofs.SsaSym.Ext.absNode, h14, h15]
      obtain ⟨va, vb, rfl, da, db⟩ := cons_den hv15 hx
      refine ⟨rfl, ?_⟩
      have la := C.lane hv15 rfl da
      rw [hw]
      have hb1 : (abi.TAG_PRIMARY_LIST).bv = BitVec.ofNat 64 1 := by
        simp only [abi.TAG_PRIMARY_LIST]; rfl
      rw [hb1, tagged_ptr 1 (by decide) al]
      have plt := (ρ found.val).isLt
      have w0 := words 0 (by simp [wsl])
      have w1 := words 1 (by simp [wsl])
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at w0 w1
      refine FullRepr.cons al (by omega) w0 w1 ?_ ?_
      · rw [word_roundtrip]
        have e0 : want1.val[0]'(by simp [wsl]) = a := by simp [wsl]
        rw [e0]
        obtain ⟨e, he, hev⟩ := wr 0 (by simp [wsl])
        have live := C.mlive e he
        rw [hev, e0] at live
        exact fwa _ da la live
      · rw [word_roundtrip]
        have e1 : want1.val[1]'(by simp [wsl]) = b := by simp [wsl]
        rw [e1]
        obtain ⟨e, he, hev⟩ := wr 1 (by simp [wsl])
        have live := C.mlive e he
        rw [hev, e1] at live
        have hn1 : n1.val ≠ BeamcProofs.SsaSym.NONE := by
          intro e
          rw [denote.eq_def] at db
          have : (absArena ar')[n1.val]? = none := by
            rw [e]; apply List.getElem?_eq_none; have := C.bd; unfold NONE at *; omega
          rw [this] at db; simp at db
        exact fwb _ db (C.lane2 hv15 rfl hn1 db) live
    · rw [_root_.if_neg hcons] at h; cases Result.ok_injective h; exact absurd rfl ne

/-- Past depth 8 `alloc_word` answers `NONE`. -/
theorem aw_big_sound {V ar' ps ρ hv} {depth : Std.U32} (hd : depth > 8#u32) :
    AWok V ar' ps ρ hv depth := by
  intro ar a1 v w work work1 h ne
  unfold certcheck_mach.path_check.alloc_word at h
  rw [_root_.if_pos hd] at h
  cases Result.ok_injective h
  exact absurd rfl ne

/-- Every depth, by induction on `9 - depth`. -/
theorem aw_all_sound (wsound : WexpandSoundThm) {f V ar' ps Ew ρ hv}
    (C : AwCtx f V ar' ps Ew ρ hv) :
    ∀ (k : Nat) (depth : Std.U32), 9 - depth.val ≤ k → AWok V ar' ps ρ hv depth := by
  have step : ∀ depth : Std.U32, (∀ i, depth + 1#u32 = ok i → AWok V ar' ps ρ hv i) →
      AWok V ar' ps ρ hv depth := fun depth sAWn =>
    aw_step C (fun _ _ _ _ _ _ h ne fin =>
      fw_sound wsound C.nov C.bd C.pv C.hep C.vsem C.lt C.vle sAWn h ne fin)
  intro k
  induction k with
  | zero =>
    intro depth hd
    refine step depth (fun i hi => aw_big_sound ?_)
    have := BeamcProofs.RouteB.Checker.U1Frame.add1_u32 hi
    scalar_tac
  | succ k ih =>
    intro depth hd
    refine step depth (fun i hi => ?_)
    have := BeamcProofs.RouteB.Checker.U1Frame.add1_u32 hi
    by_cases hb : i > 8#u32
    · exact aw_big_sound hb
    · exact ih i (by scalar_tac)

/-- **`W-ALLOC-SOUND`** (R3, 12-17): an accepted `alloc_word` of the exit state represents the
src value in `hv`. Premises beyond the 07:00 statement: every epoch write is 8 bytes wide (`w8`,
`MemW8`) and the room is below `2^32` (`roomb`; the `Gc` step's room is a `u32` byte count). -/
theorem alloc_word_sound (wsound : WexpandSoundThm)
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {Ew : WEnv} {ρ : Nat → BitVec 64} {hv : HeapView}
    (nov : ar'.overflow = false) (bd : (absArena ar').length < NONE)
    (pv : PathVal (wArena ar') Ew ρ) (hep : Ew.epoch = ps.epoch.val)
    (vsem : ValSem f V ar' Ew) (lt : LitsTrue ρ ps.lits)
    (llive : LitsLive Ew ar' ps.lits) (mlive : MemLive Ew ar' ps)
    (vle : Ew.view.Le hv) (mem : AllocExitMem ps ρ hv)
    (w8 : ∀ e ∈ ps.mem.val, e.2.1 = 8#u8) (roomb : ps.room.val < 2 ^ 32) :
    AllocWordSound V ps ρ ar' hv := by
  have C : AwCtx f V ar' ps Ew ρ hv := ⟨nov, bd, pv, hep, vsem, lt, mlive, vle, mem, w8, roomb⟩
  intro ar a1 v w work work1 h ne fin x hx
  obtain ⟨hl, r⟩ := aw_all_sound wsound C 9 0#u32 (by simp) ar a1 v w work work1 h ne fin x hx
  rw [hl]
  exact r

end BeamcProofs.RouteB.Checker.ExitWords

import BeamcProofs.RouteB.Checker.WordRuleHdr
import BeamcProofs.RouteB.Derive.DeriveReads
import BeamcProofs.RouteB.Derive.ReplayInv

/-! # What the value rows conclude (DECIDE-SOUND (b); B3)

The four value rows (`row_type`, `row_type_inv`, `row_hdr`, `row_cmp`) read words of the replay state
and record a truth value for a source test. This file holds the value side, which does not look at
the extracted rows: what a recorded truth value means (`ValTrue`), the run facts the rows rest on
(`RowCtx`), and one verdict per test, from facts about the operand's word, its header, its size and
flag words, or a resolved comparison's result.
-/

namespace BeamcProofs.RouteB.Derive

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.ReprRules
open BeamcProofs.SsaSym (denote denoteFails evalOpX typeTestVal laneOf LaneFits opSig)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.SsaSym.W (WEnv)
open BeamcProofs.RouteB.Cut
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)
open BeamcProofs.RouteB.E2.TermCmp (termCmpCode termCmpEpochs termCmpWrites)
open BeamcProofs.Sim.ReprRules.TypeShape (and3_iff fullRepr_boxed_header tsTable type_shape_table
  typeShape_sound u64_and60)
open BeamcProofs.Sim.ReprRules.BinaryShape (binary_not_boxed binary_refc binary_heap binary_sub
  binary_other add_toNat_of_lt)

/-! ## A recorded truth value -/

section Val

variable {V : BeamcProofs.SsaSym.Env} {T : BeamcCore.Opt.ssa_sym.sym.Arena}

/-- The truth value recorded for node `n` is the source's, whenever the node has a value (an `Op`
whose instruction raised has none). -/
def ValTrue (V : BeamcProofs.SsaSym.Env) (T : BeamcCore.Opt.ssa_sym.sym.Arena) (n : Nat) (b : Bool) :
    Prop :=
  (∀ v, denote (absArena T) V n = some v → v = .bool b) ∧
    (∀ c, denoteFails (absArena T) V n = some c → c = b) ∧
    ∀ t v, ¬ Word.DeadRaw T V n t v

/-- A src decision the run made: a condition with that value (`Cut.Word.DecidedTrue`). -/
def ValIs (V : BeamcProofs.SsaSym.Env) (T : BeamcCore.Opt.ssa_sym.sym.Arena) (n : Nat) (b : Bool) :
    Prop :=
  denoteFails (absArena T) V n = some b ∨ denote (absArena T) V n = some (.bool b)

theorem denote_fails_absurd {A : BeamcProofs.SsaSym.Arena} {n : Nat} {c : Bool} {v : FullVal}
    (hf : denoteFails A V n = some c) (hv : denote A V n = some v) : False := by
  unfold denoteFails at hf
  cases hn : A[n]? with
  | none => rw [hn] at hf; simp at hf
  | some nd =>
    cases nd <;> first
      | (rw [hn] at hf; simp at hf; done)
      | (rw [denote.eq_def, hn] at hv; simp at hv)

theorem ValIs.true {n : Nat} {b : Bool} (h : ValIs V T n b) : ValTrue V T n b := by
  have noDead : ∀ t v, ¬ Word.DeadRaw T V n t v := by
    rintro t v ⟨-, -, ⟨u, hu, hnone⟩ | ⟨k, hk, hnone⟩⟩
    · have hA : (absArena T)[n]? = some (.val u.val) := by
        simp only [absArena, List.getElem?_map, hu, Option.map_some]; rfl
      rcases h with hf | hd
      · unfold denoteFails at hf; rw [hA] at hf; simp at hf
      · rw [denote.eq_def, hA] at hd; dsimp only at hd; rw [hnone] at hd; cases hd
    · have hA : (absArena T)[n]? = some (.fresh k.val) := by
        simp only [absArena, List.getElem?_map, hk, Option.map_some]; rfl
      rcases h with hf | hd
      · unfold denoteFails at hf; rw [hA] at hf; simp at hf
      · rw [denote.eq_def, hA] at hd; dsimp only at hd; rw [hnone] at hd; cases hd
  rcases h with hf | hd
  · exact ⟨fun v hv => (denote_fails_absurd hf hv).elim, fun c hc => Option.some.inj (hc.symm.trans hf), noDead⟩
  · exact ⟨fun v hv => Option.some.inj (hv.symm.trans hd), fun c hc => (denote_fails_absurd hc hd).elim, noDead⟩

theorem ValTrue.of_op {n o a b : Nat} {h : Bool} (hA : (absArena T)[n]? = some (.op o a b))
    (hd : ∀ v, denote (absArena T) V n = some v → v = .bool h) : ValTrue V T n h :=
  ⟨hd, fun c hc => by unfold denoteFails at hc; rw [hA] at hc; simp at hc, by
    rintro t v ⟨-, -, ⟨u, hu, -⟩ | ⟨k, hk, -⟩⟩
    · simp only [absArena, List.getElem?_map, hu, Option.map_some] at hA; cases hA
    · simp only [absArena, List.getElem?_map, hk, Option.map_some] at hA; cases hA⟩

/-- On an `Op` node a decision of the run is its value. -/
theorem ValIs.of_op {n o a b : Nat} {h : Bool} (hA : (absArena T)[n]? = some (.op o a b))
    (hd : ValIs V T n h) : denote (absArena T) V n = some (.bool h) := by
  rcases hd with hf | hd
  · unfold denoteFails at hf; rw [hA] at hf; simp at hf
  · exact hd

/-- A row's verdict never contradicts a decision of the run. -/
theorem no_contra {n o a b : Nat} {h : Bool} (hA : (absArena T)[n]? = some (.op o a b))
    (hv : ValTrue V T n h) (hd : ValIs V T n (!h)) : False := by
  have := hv.1 _ (hd.of_op hA)
  cases h <;> simp at this

end Val

/-! ## The run -/

/-- **What the value rows read of the run**, over the replay's final arena `T`. -/
structure RowCtx (Side : Word.SideT) (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env)
    (E : WEnv) (ρ : Nat → BitVec 64) (T : BeamcCore.Opt.ssa_sym.sym.Arena)
    (g : certcheck_derive.Gamma) : Prop where
  hp : PathVal (wArena T) E ρ
  hov : T.overflow = false
  hep : E.epoch = g.epoch.val
  vs : Word.ValSem f V T E
  lits : Word.LitsTrue ρ g.lits
  wf : Word.ArenaWF T
  side : Side f V E ρ T g.lits (alloc.vec.Vec.deref g.alive) g.epoch
  live : ∀ u ∈ (alloc.vec.Vec.deref g.alive).val, E.live u.val
  view : Wexpand.ViewAgreesAll E
  /-- The resolved comparisons below `Γ`'s literals. -/
  cmp : ∀ (i : Nat) (k a b : U32) (e n x : Nat), LitReach T g i →
    (wArena T)[i]? = some (.Opaque k a b) → k.val = termCmpCode e n x → x < 2 → e < termCmpEpochs →
    n < termCmpWrites → g.floor.val ≤ e → e ≤ g.epoch.val →
    ∀ va vb, FullRepr E.view (ρ a.val) va → FullRepr E.view (ρ b.val) vb →
      BifCmpResult V.names (decide (x ≠ 0)) va vb (ρ i)
  /-- `Γ`'s value facts are decisions of the run. -/
  vals : ∀ p ∈ g.vals.val, ValIs V T p.1.val p.2

section Ctx

variable {Side : Word.SideT} {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
  {E : WEnv} {ρ : Nat → BitVec 64} {T : BeamcCore.Opt.ssa_sym.sym.Arena} {g : certcheck_derive.Gamma}

theorem RowCtx.sem (c : RowCtx Side f V E ρ T g) {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    (gr : Wexpand.Grows ar T) : Sem ρ ar := (sem_of_pathVal c.hp).mono gr.1

theorem RowCtx.lt (c : RowCtx Side f V E ρ T g) (n : Nat) (y : UInt64)
    (h : E.view.stable n = some y) : n < 2 ^ 64 := Wexpand.stable_lt c.view h

/-- **The operand's word represents its value.** -/
theorem RowCtx.opnd (c : RowCtx Side f V E ρ T g) (hwx : Word.WexpandSoundThm Side)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {v w : U32} {work work' : U64}
    (h : certcheck_derive.word ar g v work = ok (w, ar', work')) (hw : w ≠ ssa_sym.sym.NONE)
    (gr : Wexpand.Grows ar' T) (fx : LaneFits (some .Term) (laneOf f (absArena T) v.val)) {va : FullVal}
    (hv : denote (absArena T) V v.val = some va) : FullRepr E.view (ρ w.val) va := by
  obtain ⟨w1, hx⟩ := word_ok h hw
  exact Word.opnd_repr hwx c.hov c.hp c.hep c.vs c.lits c.wf c.side c.live hx hw gr fx hv

/-- **A load a row found** holds the stable word at its address. -/
theorem RowCtx.load (c : RowCtx Side f V E ρ T g) {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {x w : U32}
    {off : I64} (gr : Wexpand.Grows ar T) (h : LoadAt ar g x w off) {y : UInt64}
    (hs : E.view.stable (ρ w.val + off.bv).toNat = some y) : ρ x.val = BitVec.ofNat 64 y.toNat := by
  obtain ⟨a, hx, ha⟩ := h
  exact Wexpand.load_view c.hp c.view (Wexpand.word_node hx gr rfl) c.hep
    (by rw [ha ρ (c.sem gr).ws]; exact hs)

/-- The header word, at `w - 2`. -/
theorem RowCtx.load_hdr (c : RowCtx Side f V E ρ T g) {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {x w : U32}
    (gr : Wexpand.Grows ar T) (h : LoadAt ar g x w (-2)#i64) {y : UInt64}
    (hs : E.view.stable (ρ w.val - 2#64).toNat = some y) : ρ x.val = BitVec.ofNat 64 y.toNat :=
  c.load gr h (by rw [Word.add_m2]; exact hs)

/-- A field word, at `w + k`. -/
theorem RowCtx.load_fld (c : RowCtx Side f V E ρ T g) {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {x w : U32}
    {off : I64} {k : Nat} (hk : off.bv = BitVec.ofNat 64 k) (gr : Wexpand.Grows ar T)
    (h : LoadAt ar g x w off) {y : UInt64} (hs : E.view.stable ((ρ w.val).toNat + k) = some y) :
    ρ x.val = BitVec.ofNat 64 y.toNat := by
  refine c.load gr h ?_
  rw [hk, add_toNat_of_lt (c.lt _ _ hs)]; exact hs

/-- **A one-operand test node** has the verdict's value. -/
theorem RowCtx.op1 (c : RowCtx Side f V E ρ T g) {n : Nat} {op : U16} {a : U32}
    (hget : T.nodes.val[n]? = some (.Op op a ssa_sym.sym.NONE)) (h1 : 100 ≤ op.val) (h2 : op.val < 200)
    {b : Bool} (dec : ∀ va bb, LaneFits (some .Term) (laneOf f (absArena T) a.val) →
      denote (absArena T) V a.val = some va → typeTestVal (op.val - 100) va = some bb → bb = b) :
    ValTrue V T n b := by
  have hT := Word.absArena_op hget (by omega)
  refine ValTrue.of_op hT fun v hd => ?_
  obtain ⟨va, hva, hcase⟩ := Word.denote_op_some hT hd
  have hev : evalOpX V.names op.val va none = some v := by
    rcases hcase with ⟨-, he⟩ | ⟨-, vb, -, he⟩
    · exact he
    · exact absurd (Word.evalOpX_tt h1 h2 he).1 (by simp)
  obtain ⟨-, bb, ht, rfl⟩ := Word.evalOpX_tt h1 h2 hev
  obtain ⟨ins, out, hs, hm⟩ := c.vs.typed n op.val a.val _ (.inl hT)
  have hsig : opSig op.val = some ([some .Term], .Bool) := by
    unfold opSig; rw [if_pos ⟨h1, h2⟩]
  rw [hsig] at hs
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  rw [dec va bb hm.1 hva ht]

/-- The operand's value of a one-operand test the run found `b`. -/
theorem RowCtx.op1_inv (c : RowCtx Side f V E ρ T g) {n : Nat} {op : U16} {a : U32}
    (hget : T.nodes.val[n]? = some (.Op op a ssa_sym.sym.NONE)) (h1 : 100 ≤ op.val) (h2 : op.val < 200)
    {b : Bool} (hd : ValIs V T n b) :
    ∃ va, LaneFits (some .Term) (laneOf f (absArena T) a.val) ∧
      denote (absArena T) V a.val = some va ∧ typeTestVal (op.val - 100) va = some b := by
  have hT := Word.absArena_op hget (by omega)
  obtain ⟨va, hva, hcase⟩ := Word.denote_op_some hT (hd.of_op hT)
  have hev : evalOpX V.names op.val va none = some (.bool b) := by
    rcases hcase with ⟨-, he⟩ | ⟨-, vb, -, he⟩
    · exact he
    · exact absurd (Word.evalOpX_tt h1 h2 he).1 (by simp)
  obtain ⟨-, bb, ht, e⟩ := Word.evalOpX_tt h1 h2 hev
  have eb : b = bb := by simpa using e
  subst eb
  obtain ⟨ins, out, hs, hm⟩ := c.vs.typed n op.val a.val _ (.inl hT)
  have hsig : opSig op.val = some ([some .Term], .Bool) := by
    unfold opSig; rw [if_pos ⟨h1, h2⟩]
  rw [hsig] at hs
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  exact ⟨va, hm.1, hva, ht⟩

/-- **A two-operand test node** has the verdict's value. -/
theorem RowCtx.op2 (c : RowCtx Side f V E ρ T g) {n : Nat} {op : U16} {a b : U32}
    (hget : T.nodes.val[n]? = some (.Op op a b)) (h14 : op.val ≠ 14)
    (hsig : opSig op.val = some ([some .Term, some .Term], .Bool)) (hbn : b ≠ ssa_sym.sym.NONE)
    {holds : Bool} (dec : ∀ va vb v, LaneFits (some .Term) (laneOf f (absArena T) a.val) →
      LaneFits (some .Term) (laneOf f (absArena T) b.val) → denote (absArena T) V a.val = some va →
      denote (absArena T) V b.val = some vb → evalOpX V.names op.val va (some vb) = some v →
      v = .bool holds) : ValTrue V T n holds := by
  have hT := Word.absArena_op hget h14
  have hbv : b.val ≠ BeamcProofs.SsaSym.NONE := fun e =>
    hbn (UScalar.eq_of_val_eq (by rw [e, BeamcProofs.SsaSym.Ext.none_val]))
  refine ValTrue.of_op hT fun v hd => ?_
  obtain ⟨va, hva, hcase⟩ := Word.denote_op_some hT hd
  rcases hcase with ⟨e, -⟩ | ⟨-, vb, hvb, he⟩
  · exact absurd e hbv
  obtain ⟨ins, out, hs, hm⟩ := c.vs.typed n op.val a.val b.val (.inl hT)
  rw [hsig] at hs
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  obtain ⟨fa, fb⟩ := hm
  exact dec va vb v fa (fb.resolve_left hbv) hva hvb he

/-- An `Int` operand node lies in the arena, so it is not `NONE`, and denotes its constant. -/
theorem RowCtx.int_opnd (c : RowCtx Side f V E ρ T g) {b : U32} {n : I64}
    (hget : T.nodes.val[b.val]? = some (.Int n)) :
    b ≠ ssa_sym.sym.NONE ∧ denote (absArena T) V b.val = some (.int n.val) := by
  constructor
  · rintro rfl
    have h1 := (List.getElem?_eq_some_iff.mp hget).1
    have e : (ssa_sym.sym.NONE : U32).val = 4294967295 := by
      unfold ssa_sym.sym.NONE; first | rfl | decide
    have := c.wf.2
    omega
  · have hA : (absArena T)[b.val]? = some (.int n.val) := by
      rw [BeamcProofs.SsaSym.Ext.absArena_get, hget]; rfl
    rw [denote.eq_def, hA]

end Ctx

/-! ## Comparisons -/

section Cmp

variable {names : List String} {op : U16} {holds : Bool} {h : HeapView} {wa wb : BitVec 64}
  {va vb : FullVal}

/-- `AX_WEQ`: equal words. -/
theorem dec_weq (hc : op.val - 200 ≤ 3)
    (heq : decide (op.val - 200 = 0 ∨ op.val - 200 = 2) = holds) (hw : wa = wb)
    (ra : FullRepr h wa va) (rb : FullRepr h wb vb) : Word.Decides names op va vb holds := by
  intro cop r hcc hr
  have et : eqWordTruth cop = some holds := by
    rw [← heq]
    rcases (by omega : op.val - 200 = 0 ∨ op.val - 200 = 1 ∨ op.val - 200 = 2 ∨ op.val - 200 = 3)
      with d | d | d | d <;> rw [d] at hcc ⊢ <;>
      simp only [BeamcProofs.SsaSym.cmpOfCode, Option.some.injEq] at hcc <;> subst hcc <;> rfl
  subst hw
  exact eq_word_sound ra rb et hr

/-- `AX_IMM_NE`: different words, one an immediate. -/
theorem dec_imm_ne (hc : op.val - 200 ≤ 1)
    (heq : decide (op.val - 200 = 0 ∨ op.val - 200 = 2) = !holds) (hw : wa ≠ wb)
    (imm : wa &&& 3#64 = 3#64 ∨ wb &&& 3#64 = 3#64)
    (ra : FullRepr h wa va) (rb : FullRepr h wb vb) : Word.Decides names op va vb holds := by
  intro cop r hcc hr
  have et : exactFalseTruth cop = some holds := by
    have hh : holds = !decide (op.val - 200 = 0 ∨ op.val - 200 = 2) := by rw [heq]; simp
    rw [hh]
    rcases (by omega : op.val - 200 = 0 ∨ op.val - 200 = 1) with d | d <;> rw [d] at hcc ⊢ <;>
      simp only [BeamcProofs.SsaSym.cmpOfCode, Option.some.injEq] at hcc <;> subst hcc <;> rfl
  have ef : va.exactEq vb = false := by
    cases e : va.exactEq vb
    · rfl
    · exact absurd ((imm_exactEq_iff ra rb imm).mp e) hw
  exact exact_false_sound ef et hr

/-- `AX_TERMCMP`: the runtime comparison's result word against 0. -/
theorem dec_term_cmp {r0 : BitVec 64} (hc : op.val - 200 ≤ 5)
    (row : BifCmpResult names (decide (op.val - 200 ≤ 1)) va vb r0)
    (hlt : op.val - 200 = 4 → r0.slt 0#64 = holds) (hge : op.val - 200 = 5 → r0.slt 0#64 = !holds)
    (heq : op.val - 200 = 0 ∨ op.val - 200 = 2 → (r0 == 0#64) = holds)
    (hne : op.val - 200 = 1 ∨ op.val - 200 = 3 → (r0 == 0#64) = !holds)
    (_ra : FullRepr h wa va) (_rb : FullRepr h wb vb) :
    Word.Decides names op va vb holds := by
  intro cop r hcc hr
  have dec := term_cmp_sound (op := cop) (by rw [Word.cmpExact_code hcc]; exact row) hr
  rw [dec]
  rcases (by omega : op.val - 200 = 0 ∨ op.val - 200 = 1 ∨ op.val - 200 = 2 ∨ op.val - 200 = 3 ∨
    op.val - 200 = 4 ∨ op.val - 200 = 5) with d | d | d | d | d | d <;> rw [d] at hcc <;>
    simp only [BeamcProofs.SsaSym.cmpOfCode, Option.some.injEq] at hcc <;> subst hcc <;>
    simp only [termCmpDecision]
  · exact heq (.inl d)
  · rw [hne (.inl d), Bool.not_not]
  · exact heq (.inr d)
  · rw [hne (.inr d), Bool.not_not]
  · exact hlt d
  · rw [hge d, Bool.not_not]

end Cmp

/-! ## Tuple headers -/

section Hdr

variable {names : List String} {holds : Bool} {h : HeapView} {w : BitVec 64} {va v : FullVal}

/-- `TEST_ARITY`, from the header word. -/
theorem test_arity_verdict {n : Int} (lt : ∀ n y, h.stable n = some y → n < 2 ^ 64)
    (r : FullRepr h w va) (hn : 0 ≤ n)
    (yes : holds = true → ∀ y, h.stable (w - 2#64).toNat = some y → y.toNat = n.toNat * 64)
    (no : holds = false → ∀ y, h.stable (w - 2#64).toNat = some y → y.toNat ≠ n.toNat * 64)
    (hev : evalOpX names 10 va (some (.int n)) = some v) : v = .bool holds := by
  rw [show evalOpX names 10 va (some (.int n)) = BeamcProofs.SsaSym.ext10 va (some (.int n)) from rfl]
    at hev
  cases va with
  | tuple es =>
    simp only [BeamcProofs.SsaSym.ext10, if_pos hn, Option.some.injEq] at hev
    subst hev
    obtain ⟨-, -, ⟨y, hy, hyv⟩, -⟩ := Word.tuple_words r lt
    congr 1
    cases holds
    · have := no rfl y hy
      have ne : es.length ≠ n.toNat := fun e => this (by rw [hyv, e])
      simpa using ne
    · have := yes rfl y hy
      have e : es.length = n.toNat := by omega
      simpa using e
  | _ => simp [BeamcProofs.SsaSym.ext10] at hev

/-- `IS_TAGGED_TUPLE`, from the tag, the header word and the first field. -/
theorem tagged_verdict {p : Int} (lt : ∀ n y, h.stable n = some y → n < 2 ^ 64)
    (r : FullRepr h w va) (hpos : (BeamcProofs.SsaSym.unpackTag p).1 ≠ 0)
    (yes : holds = true → w &&& 3#64 = 2#64 ∧
      (∀ y, h.stable (w - 2#64).toNat = some y →
        y.toNat = (BeamcProofs.SsaSym.unpackTag p).1 * 64) ∧
      ∀ y, h.stable (w + Std.I64.bv 6#i64).toNat = some y →
        y.toNat = (BeamcProofs.SsaSym.unpackTag p).2 * 64 + 11)
    (no : holds = false → w &&& 3#64 ≠ 2#64 ∨
      (∀ y, h.stable (w - 2#64).toNat = some y →
        y.toNat ≠ (BeamcProofs.SsaSym.unpackTag p).1 * 64) ∨
      ∀ y, h.stable (w + Std.I64.bv 6#i64).toNat = some y →
        y.toNat ≠ (BeamcProofs.SsaSym.unpackTag p).2 * 64 + 11)
    (hev : evalOpX names 11 va (some (.int p)) = some v) : v = .bool holds := by
  rw [show evalOpX names 11 va (some (.int p)) = BeamcProofs.SsaSym.ext11 va (some (.int p)) from rfl]
    at hev
  simp only [BeamcProofs.SsaSym.ext11, Option.map_eq_some_iff] at hev
  obtain ⟨q, hq, rfl⟩ := hev
  have ck := Word.check_tagged hq
  congr 1
  cases holds
  · cases q
    · rfl
    exfalso
    obtain ⟨rest, rfl, hl⟩ := ck.mp rfl
    obtain ⟨hb, -, ⟨y, hy, hyv⟩, hf⟩ := Word.tuple_words r lt
    obtain ⟨z, hz, rz⟩ := hf _ _ rfl
    have ez := (Word.atom_word_iff rz _).mp rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt z.toNat_lt] at ez
    rcases no rfl with n | n | n
    · exact n ((and3_iff _).mpr hb)
    · exact n y hy (by rw [hyv, List.length_cons, hl])
    · exact n z hz ez
  · obtain ⟨h3, hh, hf⟩ := yes rfl
    apply ck.mpr
    obtain ⟨y, hy, ht⟩ := Word.tuple_of_header r lt ((and3_iff _).mp h3)
    have ey := hh y hy
    obtain ⟨es, rfl, hes⟩ := ht (by omega)
    cases es with
    | nil => simp only [List.length_nil] at hes; omega
    | cons e rest =>
      obtain ⟨-, -, -, hfe⟩ := Word.tuple_words r lt
      obtain ⟨z, hz, rz⟩ := hfe _ _ rfl
      have ea : e = .atom (BeamcProofs.SsaSym.unpackTag p).2 := (Word.atom_word_iff rz _).mpr (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt z.toNat_lt, hf z hz])
      rw [List.length_cons] at hes
      exact ⟨rest, by rw [ea], by omega⟩

end Hdr

/-! ## Type tests -/

section Shape

variable {holds : Bool} {h : HeapView} {w : BitVec 64} {v : FullVal} {code : U16}
  {imms : Slice (U64 × U64)} {subs : Slice U64}

/-- Every tag of the table lies under its mask, every subtag under `HDR_SUBTAG_MASK`. -/
theorem tsTable_norm : ∀ row ∈ tsTable, (∀ q ∈ row.2.1, q.2 &&& q.1 = q.2) ∧
    ∀ s ∈ row.2.2, s &&& 60 = s := by
  first
    | decide
    | (simp only [tsTable, TypeShape.NOT64, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, false_imp_iff, implies_true, and_true, true_and]; decide)

theorem shape_norm (hs : certcheck_word.type_shape code = ok (some (imms, subs))) :
    (∀ p ∈ imms.val, p.2.bv &&& p.1.bv = p.2.bv) ∧ ∀ s ∈ subs.val, s.bv &&& 60#64 = s.bv := by
  obtain ⟨h1, h2⟩ := tsTable_norm _ (type_shape_table hs)
  constructor
  · intro p hp
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact h1 (p.1.val, p.2.val) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · intro s hs'
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact h2 s.val (List.mem_map.mpr ⟨s, hs', rfl⟩)

/-- The masked header word, as `typeShape_sound` states it. -/
theorem hdr60 (hd : UInt64) (s : U64) :
    BitVec.ofNat 64 hd.toNat &&& 60#64 = s.bv ↔ (hd &&& 60).toNat = s.val := by
  rw [u64_and60]
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simpa [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd.toNat_lt] using this
  · intro e
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd.toNat_lt] using e

/-- **A table type test**, from the masks and the header subtag. -/
theorem shape_verdict (hs : certcheck_word.type_shape code = ok (some (imms, subs)))
    (r : FullRepr h w v) {b : Bool} (ht : typeTestVal code.val v = some b)
    (yes : holds = true → (∃ p ∈ imms.val, w &&& p.1.bv = p.2.bv &&& p.1.bv) ∨
      (w &&& 3#64 = 2#64 ∧ ∃ s ∈ subs.val, ∀ y, h.stable (w - 2#64).toNat = some y →
        BitVec.ofNat 64 y.toNat &&& 60#64 = s.bv &&& 60#64))
    (no : holds = false → (∀ p ∈ imms.val, w &&& p.1.bv ≠ p.2.bv &&& p.1.bv) ∧
      (subs.val = [] ∨ w &&& 3#64 ≠ 2#64 ∨ ∀ s ∈ subs.val, ∀ y,
        h.stable (w - 2#64).toNat = some y → BitVec.ofNat 64 y.toNat &&& 60#64 ≠ s.bv &&& 60#64)) :
    b = holds := by
  obtain ⟨n1, n2⟩ := shape_norm hs
  have hiff := typeShape_sound hs r ht
  cases holds
  · obtain ⟨hi, hb⟩ := no rfl
    cases b
    · rfl
    exfalso
    rcases hiff.mp rfl with ⟨p, hp, e⟩ | ⟨h3, s, hs', y, hy, e⟩
    · exact hi p hp (by rw [n1 p hp]; exact e)
    · rcases hb with e0 | e0 | e0
      · rw [e0] at hs'; cases hs'
      · exact e0 h3
      · exact e0 s hs' y hy (by rw [n2 s hs']; exact (hdr60 y s).mpr e)
  · rcases yes rfl with ⟨p, hp, e⟩ | ⟨h3, s, hs', e⟩
    · exact hiff.mpr (.inl ⟨p, hp, by rw [← n1 p hp]; exact e⟩)
    · obtain ⟨y, hy⟩ := fullRepr_boxed_header r h3
      exact hiff.mpr (.inr ⟨h3, s, hs', y, hy, (hdr60 y s).mp (by rw [← n2 s hs']; exact e y hy)⟩)

/-- **What a true table type test says of the word** (`AX_TYPE_INV`). -/
theorem shape_inv (hs : certcheck_word.type_shape code = ok (some (imms, subs)))
    (r : FullRepr h w v) (ht : typeTestVal code.val v = some true) :
    (∀ p, imms.val = [p] → subs.val = [] → w &&& p.1.bv = p.2.bv &&& p.1.bv) ∧
    ∀ s, imms.val = [] → subs.val = [s] → w &&& 3#64 = 2#64 ∧
      ∀ y, h.stable (w - 2#64).toNat = some y → BitVec.ofNat 64 y.toNat &&& 60#64 = s.bv &&& 60#64 := by
  obtain ⟨n1, n2⟩ := shape_norm hs
  have hw := (typeShape_sound hs r ht).mp rfl
  constructor
  · intro p hi hb
    rcases hw with ⟨q, hq, e⟩ | ⟨-, s, hs', -⟩
    · rw [hi, List.mem_singleton] at hq
      subst hq
      rw [n1 q (by rw [hi]; exact List.mem_singleton.mpr rfl)]; exact e
    · rw [hb] at hs'; cases hs'
  · intro s hi hb
    rcases hw with ⟨q, hq, -⟩ | ⟨h3, t, ht', y, hy, e⟩
    · rw [hi] at hq; cases hq
    · rw [hb, List.mem_singleton] at ht'
      subst ht'
      refine ⟨h3, fun y' hy' => ?_⟩
      rw [hy] at hy'
      obtain rfl := Option.some.inj hy'
      rw [n2 t (by rw [hb]; exact List.mem_singleton.mpr rfl)]
      exact (hdr60 y t).mpr e

/-- Known bits from a masked equality. -/
theorem KB.of_mask {x m t : BitVec 64} (e : x &&& m = t &&& m) : KB (m &&& ~~~t) (t &&& m) x := by
  rw [KB_bit]; intro i
  have a := bit e i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not] at a ⊢
  bcases [x.getLsbD i, m.getLsbD i, t.getLsbD i]

theorem KB.boxed {x : BitVec 64} (e : x &&& 3#64 = 2#64) : KB 1#64 2#64 x := by
  have k := KB.of_mask (x := x) (m := 3#64) (t := 2#64) (e.trans (by decide))
  rw [show 3#64 &&& ~~~2#64 = 1#64 by decide, show 2#64 &&& 3#64 = 2#64 by decide] at k
  exact k

/-- `top` with known bits. -/
theorem bits_gam {d : certcheck_derive.Dom} (hd : certcheck_derive.top = ok d) {z o : U64}
    {x : BitVec 64} (k : KB z.bv o.bv x) : (absD { d with z := z, o := o }).gam x :=
  ⟨k, (top_gam hd x).2⟩

end Shape

/-! ## `is_binary` / `is_bitstring` -/

section Bin

variable {holds : Bool} {h : HeapView} {w : BitVec 64} {v : FullVal}

/-- The header's subtag is `c`. -/
def SubIs (h : HeapView) (w : BitVec 64) (c : Nat) : Prop :=
  ∀ y, h.stable (w - 2#64).toNat = some y → y.toNat &&& 60 = c

/-- The header's subtag is no binary's. -/
def SubOther (h : HeapView) (w : BitVec 64) : Prop :=
  ∀ y, h.stable (w - 2#64).toNat = some y →
    y.toNat &&& 60 ≠ 32 ∧ y.toNat &&& 60 ≠ 36 ∧ y.toNat &&& 60 ≠ 40

/-- The word at `w + 14` has bit 62 set: a match context. -/
def FlagSet (h : HeapView) (w : BitVec 64) : Prop :=
  ∀ y, h.stable (w.toNat + 14) = some y → (y.toNat >>> 62) % 2 = 1

/-- What a row takes for "no bitstring". -/
def NotBits (h : HeapView) (w : BitVec 64) : Prop :=
  w &&& 3#64 ≠ 2#64 ∨ (w &&& 3#64 = 2#64 ∧ (SubOther h w ∨ (SubIs h w 40 ∧ FlagSet h w)))

theorem not_bits (r : FullRepr h w v) (nb : NotBits h w) (s : BitSlice) : v ≠ .bitstring s := by
  rcases nb with n | ⟨h3, ho | ⟨h40, hf⟩⟩
  · exact binary_not_boxed r (fun e => n ((and3_iff _).mpr e)) s
  · obtain ⟨y, hy⟩ := fullRepr_boxed_header r h3
    exact binary_other r ((and3_iff _).mp h3) hy (ho y hy) s
  · intro _
    obtain ⟨y, hy⟩ := fullRepr_boxed_header r h3
    obtain ⟨-, -, ⟨x, hx, hc⟩, -⟩ := binary_sub r ((and3_iff _).mp h3) hy (h40 y hy)
    have := hf x hx
    omega

theorem refc_bits (r : FullRepr h w v) (h3 : w &&& 3#64 = 2#64) (hh : SubIs h w 32) :
    ∃ s, v = .bitstring s ∧ s.bits.length % 8 = 0 := by
  obtain ⟨y, hy⟩ := fullRepr_boxed_header r h3
  exact binary_refc r ((and3_iff _).mp h3) hy (hh y hy)

theorem sized_bits (r : FullRepr h w v) (h3 : w &&& 3#64 = 2#64) (hh : SubIs h w 36 ∨ SubIs h w 40) :
    ∃ s, v = .bitstring s ∧ h.stable (w.toNat + 6) = some (UInt64.ofNat s.bits.length) := by
  obtain ⟨y, hy⟩ := fullRepr_boxed_header r h3
  rcases hh with hh | hh
  · exact binary_heap r ((and3_iff _).mp h3) hy (hh y hy)
  · obtain ⟨s, e, -, hz⟩ := binary_sub r ((and3_iff _).mp h3) hy (hh y hy)
    exact ⟨s, e, hz⟩

theorem size_mod8 (n : Nat) : (UInt64.ofNat n).toNat % 8 = n % 8 := by
  rw [UInt64.toNat_ofNat']; omega

/-- `is_binary`. -/
theorem binary_verdict (r : FullRepr h w v) {b : Bool} (ht : typeTestVal 8 v = some b)
    (yes : holds = true → w &&& 3#64 = 2#64 ∧ (SubIs h w 32 ∨ ((SubIs h w 36 ∨ SubIs h w 40) ∧
      ∀ y, h.stable (w.toNat + 6) = some y → y.toNat % 8 = 0)))
    (no : holds = false → NotBits h w ∨ (w &&& 3#64 = 2#64 ∧ (SubIs h w 36 ∨ SubIs h w 40) ∧
      ∀ y, h.stable (w.toNat + 6) = some y → y.toNat % 8 ≠ 0)) : b = holds := by
  have e := Option.some.inj (ht.symm.trans (Wexpand.check_binary v))
  rw [e]
  cases holds
  · rcases no rfl with nb | ⟨h3, hh, odd⟩
    · have nb' := not_bits r nb
      cases v <;> first | rfl | exact absurd rfl (nb' _)
    · obtain ⟨s, rfl, hs⟩ := sized_bits r h3 hh
      have := odd _ hs
      rw [size_mod8] at this
      simpa using this
  · obtain ⟨h3, hh | ⟨hh, whole⟩⟩ := yes rfl
    · obtain ⟨s, rfl, hs⟩ := refc_bits r h3 hh
      simpa using hs
    · obtain ⟨s, rfl, hs⟩ := sized_bits r h3 hh
      have := whole _ hs
      rw [size_mod8] at this
      simpa using this

/-- `is_bitstring`. -/
theorem bitstring_verdict (r : FullRepr h w v) {b : Bool} (ht : typeTestVal 9 v = some b)
    (yes : holds = true → w &&& 3#64 = 2#64 ∧ (SubIs h w 32 ∨ SubIs h w 36 ∨ SubIs h w 40))
    (no : holds = false → NotBits h w) : b = holds := by
  have e := Option.some.inj (ht.symm.trans (Wexpand.check_bitstring v))
  rw [e]
  cases holds
  · have nb' := not_bits r (no rfl)
    cases v <;> first | rfl | exact absurd rfl (nb' _)
  · obtain ⟨h3, hh | hh⟩ := yes rfl
    · obtain ⟨s, rfl, -⟩ := refc_bits r h3 hh; rfl
    · obtain ⟨s, rfl, -⟩ := sized_bits r h3 hh; rfl

end Bin

end BeamcProofs.RouteB.Derive

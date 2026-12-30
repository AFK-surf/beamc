import BeamcProofs.CertCheck.CutInv
import BeamcProofs.CertCheck.SegprodAbsorbStep
import BeamcProofs.RouteB.E2.Control

/-! # Where the producer's segments start is where the cuts are (CUT-POS, SEGPROD, P4)

A cut's first component is a label (`CutCert.cuts`; `cut_labels_match` compares it with the producer's
`cut_labels`), and `CutContract.cutPc` is the op that label starts at. Two facts tie the producer to it,
from its label and cut tables (`SegprodTrace.CutTab`):

* `starts_cutPc`: segment `c` starts at `cutPc X c` (`StartsOf`, so `SegLink`'s start);
* `cutLabel_pos`: a `Label` a segment has a step for is a cut's, and its call is at that cut's `cutPc`.

Both take the function's labels to be below its label count and bound once (`LabelsBelow`,
`LabelsUnique`: E2-SEGSOUND-PREMISES (1) and (2), from `produce`'s acceptance with #2071), and the
code at `X.func` to be the producer's. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutPos

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.CutWalk (labelIx labelStart cutPc CutCtx)
open BeamcProofs.Ssa (bind_eq_ok)

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
  {atoms : Slice String}

/-! ## `labelIx` / `labelStart` -/

/-- What `labelIx` found is a `Label` with that id. -/
theorem labelIx_label {ops : List beamc_core.mach.MachOp} {l k : Nat} (h : labelIx ops l = some k) :
    ∃ x : U32, ops[k]? = some (.Label x) ∧ x.val = l := by
  unfold labelIx at h
  have hp := List.find?_some h
  split at hp
  · rename_i x hx
    exact ⟨x, hx, by simpa using hp⟩
  · cases hp

/-- A bound label has an index. -/
theorem labelIx_isSome {ops : List beamc_core.mach.MachOp} {k : Nat} {x : U32}
    (h : ops[k]? = some (.Label x)) : ∃ k', labelIx ops x.val = some k' := by
  cases hc : labelIx ops x.val with
  | some k' => exact ⟨k', rfl⟩
  | none =>
    exfalso
    unfold labelIx at hc
    have hk : k ∈ (List.range ops.length).reverse := by
      rw [List.mem_reverse, List.mem_range]
      exact (List.getElem?_eq_some_iff.mp h).1
    have hn := List.find?_eq_none.mp hc k hk
    simp [h] at hn

/-- With labels bound once, `labelIx` is the label's position. -/
theorem labelIx_eq {ops : List beamc_core.mach.MachOp} (uniq : BeamcProofs.Sim.F0.LabelsUnique ops)
    {k : Nat} {x : U32} (h : ops[k]? = some (.Label x)) : labelIx ops x.val = some k := by
  obtain ⟨k', hk'⟩ := labelIx_isSome h
  obtain ⟨x', hx', e⟩ := labelIx_label hk'
  obtain rfl : x' = x := UScalar.eq_of_val_eq e
  rw [hk', uniq x' k' k hx' h]

/-- **`labelStart` of a cut label** (`CutTab`'s two cases): the position of its own `Label`, or, for
the id past every label, of `Label 0`. -/
theorem labelStart_eq (below : LabelsBelow mf) (uniq : BeamcProofs.Sim.F0.LabelsUnique mf.ops.val)
    {nl l k : Nat} {x : U32} (hnl : mf.num_labels.val ≤ nl) (hl : l ≠ 0)
    (h : mf.ops.val[k]? = some (.Label x)) (hx : x.val = l ∨ (l = nl ∧ x.val = 0)) :
    labelStart mf.ops.val l = k := by
  unfold labelStart
  rw [if_neg hl]
  have hi := labelIx_eq uniq h
  rcases hx with e | ⟨e, e0⟩
  · rw [← e, hi]
    rfl
  · have hn : labelIx mf.ops.val l = none := by
      cases hc : labelIx mf.ops.val l with
      | none => rfl
      | some k' =>
        obtain ⟨x', hx', e'⟩ := labelIx_label hc
        have := below k' x' hx'
        omega
    rw [e0] at hi
    rw [hn, hi]
    rfl

/-! ## The certificate's cut labels -/

/-- **`cut_labels_match`**: the cuts' first components are the producer's cut labels, in order. -/
theorem cut_labels_match_ok {cuts : Slice (U32 × U32)} {labels : Slice U32}
    (h : certcheck_mach.path_check.cut_labels_match cuts labels = ok true) :
    cuts.val.length = labels.val.length ∧
      ∀ (k : Nat) (c : U32 × U32), cuts.val[k]? = some c → labels.val[k]? = some c.1 := by
  unfold certcheck_mach.path_check.cut_labels_match at h
  simp only at h
  split at h
  · cases Result.ok_injective h
  · rename_i hne
    have hlen : cuts.val.length = labels.val.length := by simpa using hne
    refine ⟨hlen, ?_⟩
    unfold certcheck_mach.path_check.cut_labels_match_loop at h
    refine BeamcProofs.Opt.Escape.loop_success
      (fun (x : Bool × Usize) =>
        certcheck_mach.path_check.cut_labels_match_loop.body cuts labels x.1 x.2)
      (fun x => x.1 = true → ∀ (k : Nat) (c : U32 × U32), k < x.2.val → cuts.val[k]? = some c →
        labels.val[k]? = some c.1)
      (fun y => y = true → ∀ (k : Nat) (c : U32 × U32), cuts.val[k]? = some c →
        labels.val[k]? = some c.1) ?_ ?_ (true, 0#usize) true
      (fun _ k c hk => absurd hk (by simp)) h rfl
    · rintro ⟨b, i⟩ ⟨b', i'⟩ inv hb
      dsimp only at inv hb ⊢
      unfold certcheck_mach.path_check.cut_labels_match_loop.body at hb
      simp only at hb
      split at hb
      · obtain ⟨⟨c1, c2⟩, hc, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only [uncurry_eq] at hb
        obtain ⟨l, hl, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i1, hi1, hb⟩ := (bind_eq_ok _ _ _).mp hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨hc1, hcv⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hc
        obtain ⟨hl1, hlv⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hl
        have hi1v : i1.val = i.val + 1 := usize_succ hi1
        intro hs k c hk hkc
        obtain ⟨hs1, hs2⟩ : b = true ∧ c1 = l := by simpa using hs
        by_cases hki : k < i.val
        · exact inv hs1 k c hki hkc
        · obtain rfl : k = i.val := by omega
          rw [List.getElem?_eq_getElem hc1, ← hcv] at hkc
          obtain rfl := Option.some.inj hkc
          rw [List.getElem?_eq_getElem hl1, ← hlv]
          exact congrArg some hs2.symm
      · cases Result.ok_injective hb
    · rintro ⟨b, i⟩ y inv hb
      dsimp only at inv hb ⊢
      unfold certcheck_mach.path_check.cut_labels_match_loop.body at hb
      simp only at hb
      split at hb
      · obtain ⟨⟨_, _⟩, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only [uncurry_eq] at hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases Result.ok_injective hb
      · rename_i hge
        have e := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e
        subst e
        intro hs k c hkc
        refine inv hs k c ?_ hkc
        have hk := (List.getElem?_eq_some_iff.mp hkc).1
        have hge' : ¬ i.val < (Slice.len cuts).val := hge
        have hl : (Slice.len cuts).val = cuts.val.length := by simp
        omega

/-! ## CUT-POS -/

variable {World : Type}

/-- `cutPc` at cut `k`, from its label. -/
theorem cutPc_eq {X : CutCtx World} (hops : X.prog.funcs[X.func]? = some mf.ops.val) {k : Nat}
    {c : U32 × U32} (hc : X.cert.cut.cuts.val[k]? = some c) :
    cutPc X k = labelStart mf.ops.val c.1.val := by
  unfold cutPc
  rw [hops, hc]
  rfl

/-- **CUT-POS, the starts**: segment `k` starts at the op its cut is at, `starts[k] = cutPc X k`. -/
theorem starts_cutPc {X : CutCtx World} (hops : X.prog.funcs[X.func]? = some mf.ops.val)
    (below : LabelsBelow mf) (uniq : BeamcProofs.Sim.F0.LabelsUnique mf.ops.val)
    {nl : Nat} {lp : List Usize} {co cl : List U32} {fr : I64} {starts : List Usize} {sps : List I64}
    (tab : CutTab mf nl lp co cl) (st : StartsOf lp cl fr starts sps)
    (labels : ∀ (k : Nat) (c : U32 × U32), X.cert.cut.cuts.val[k]? = some c → cl[k]? = some c.1)
    {k : Nat} (hk : k < X.cert.cut.cuts.val.length) :
    ∃ a : Usize, starts[k]? = some a ∧ a.val = cutPc X k := by
  have hc := List.getElem?_eq_getElem hk
  generalize X.cert.cut.cuts.val[k] = c at hc
  have hl := labels k c hc
  rw [cutPc_eq hops hc]
  obtain ⟨z, nz⟩ := st.2.2 k c.1 hl
  by_cases h0 : c.1.val = 0
  · refine ⟨_, (z h0).1, ?_⟩
    unfold labelStart
    rw [if_pos h0]
    simp
  · obtain ⟨x, hx, hs, -⟩ := nz h0
    obtain ⟨x', l', hx', hop, he⟩ := tab.pos c.1 (List.mem_of_getElem? hl) h0
    rw [hx] at hx'
    obtain rfl := Option.some.inj hx'
    exact ⟨x, hs, (labelStart_eq below uniq tab.below h0 hop he).symm⟩

/-- **A `Label` call either ends the segment at a cut or pushes nothing.** -/
theorem label_call (c : Call mf sigs atoms) {l : U32} (hop : c.op = .Label l) :
    c.pA = c.pB ∨ ∃ cc, mach_verify.segprod.cut_of c.pB l = ok cc ∧ cc ≠ opt_verify.seg.NONE := by
  have h := c.eq
  rw [hop] at h
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨cc, hcc, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hn : cc = opt_verify.seg.NONE
  · left
    have hb : (cc != opt_verify.seg.NONE) = false := by simp [hn]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, ite_self] at h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · exact (ok_snd h).symm
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      exact (ok_snd h).symm
  · exact .inr ⟨cc, hcc, hn⟩

/-- `cut_of` reads the producer's cut table. -/
theorem cut_of_get {p : mach_verify.segprod.Prod} {l cc : U32}
    (h : mach_verify.segprod.cut_of p l = ok cc) (hn : cc ≠ opt_verify.seg.NONE) :
    p.cut_of.val[l.val]? = some cc := by
  have hv : (UScalar.cast .Usize l : Usize).val = l.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  unfold mach_verify.segprod.cut_of at h
  simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨hlt, e⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h
    rw [e, ← hv]
    exact List.getElem?_eq_getElem hlt
  · exact absurd (Result.ok_injective h).symm hn

/-- **A `Label` with a step is not the call's `start`** (`one_op`'s `Label`: at `start` it is absorbed). -/
theorem label_not_start {p0 : mach_verify.segprod.Prod} {steps : List SymStep} {ar : XA}
    {C : Nat → Option (Call mf sigs atoms)} (I : Inv mf sigs atoms p0 steps ar C) {j : Nat}
    {c : Call mf sigs atoms} (hc : C j = some c) {l : U32} (hop : c.op = .Label l) : c.pos.val ≠ c.start.val := by
  intro he
  have he : c.pos = c.start := UScalar.eq_of_val_eq he
  obtain ⟨c', hc', o, -⟩ := I.get j _ (List.getElem?_eq_getElem (I.lt hc))
  rw [hc] at hc'
  cases hc'
  cases o with
  | stepped hr _ _ _ =>
    have h := c.eq
    rw [hr, hop] at h
    obtain ⟨-, -, h | ⟨_, h, -⟩⟩ := BeamcProofs.RouteB.E2.one_op_label h
    · cases h.1
    · cases h
  | inCall lo hb _ _ =>
    have hp : c.pA = c.pB := by
      have h := c.eq
      rw [hop, he] at h
      unfold mach_verify.segprod.one_op at h
      try dsimp only at h
      obtain ⟨cc, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have hb : (c.start != c.start) = false := by simp
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · exact (ok_snd h).symm
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        exact (ok_snd h).symm
    have := (List.getElem?_eq_some_iff.mp hb).1
    rw [hp] at this
    omega

/-- **CUT-POS, the cut `Label`s**: a `Label` some step of the segment was pushed at is a cut's, and its
call is at that cut's `cutPc`. -/
theorem cutLabel_pos {X : CutCtx World} (hops : X.prog.funcs[X.func]? = some mf.ops.val)
    (below : LabelsBelow mf) (uniq : BeamcProofs.Sim.F0.LabelsUnique mf.ops.val)
    {nl : Nat} {p0 : mach_verify.segprod.Prod} {cl : List U32}
    (tab : CutTab mf nl p0.label_pos.val p0.cut_of.val cl)
    (hlen : X.cert.cut.cuts.val.length = cl.length)
    (labels : ∀ (k : Nat) (c : U32 × U32), X.cert.cut.cuts.val[k]? = some c → cl[k]? = some c.1)
    {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) {j : Nat} {c : Call mf sigs atoms} (hc : C j = some c)
    {l : U32} (hop : c.op = .Label l) :
    ∃ e, e < X.cert.cut.cuts.val.length ∧ c.pos.val = cutPc X e := by
  have hat : mf.ops.val[c.pos.val]? = some (.Label l) := by rw [c.atOp, hop]
  rcases label_call c hop with hp | ⟨cc, hcc, hn⟩
  · -- a call that pushed nothing has no step
    exfalso
    have hj := List.getElem?_eq_getElem (I.lt hc)
    obtain ⟨c', hc', o, -⟩ := I.get j _ hj
    rw [hc] at hc'
    cases hc'
    cases o with
    | stepped hr _ _ _ =>
      have h := c.eq
      rw [hr, hop] at h
      obtain ⟨-, -, h | ⟨_, h, -⟩⟩ := BeamcProofs.RouteB.E2.one_op_label h
      · cases h.1
      · cases h
    | inCall lo hb _ _ =>
      have := (List.getElem?_eq_some_iff.mp hb).1
      rw [hp] at this
      omega
  · have hg : p0.cut_of.val[l.val]? = some cc := by
      rw [← (I.lp j c hc).2.isCut]
      exact cut_of_get hcc hn
    obtain ⟨hm, h0, he, -⟩ := tab.of l.val cc hg hn
    obtain ⟨e, hel, hev⟩ := List.mem_iff_getElem.mp hm
    have hlt : e < X.cert.cut.cuts.val.length := by omega
    refine ⟨e, hlt, ?_⟩
    have hcut := List.getElem?_eq_getElem hlt
    generalize X.cert.cut.cuts.val[e] = q at hcut
    have hq : q.1 = cc := by
      have h1 := labels e q hcut
      rw [List.getElem?_eq_getElem hel, hev] at h1
      exact (Option.some.inj h1).symm
    rw [cutPc_eq hops hcut, hq]
    refine (labelStart_eq below uniq tab.below h0 hat ?_).symm
    rcases he with he | ⟨h1, h2⟩
    · exact .inl he.symm
    · exact .inr ⟨h1, h2⟩

/-- **CUT-POS, the cut an edge leads to**: a label the producer has the cut `cc` for is bound at the `cutPc` of every
cut of the certificate with that label. -/
theorem cutEdge_at {X : CutCtx World} (hops : X.prog.funcs[X.func]? = some mf.ops.val)
    (below : LabelsBelow mf) (uniq : BeamcProofs.Sim.F0.LabelsUnique mf.ops.val)
    {nl : Nat} {p0 p : mach_verify.segprod.Prod} {cl : List U32}
    (tab : CutTab mf nl p0.label_pos.val p0.cut_of.val cl) (r : Rest p0 p) {l cc : U32}
    (hcc : mach_verify.segprod.cut_of p l = ok cc) (hn : cc ≠ opt_verify.seg.NONE) {e : Nat} {q : U32 × U32}
    (hcut : X.cert.cut.cuts.val[e]? = some q) (hq : q.1 = cc) : labelAt p l = cutPc X e := by
  have hg : p0.cut_of.val[l.val]? = some cc := by
    rw [← r.isCut]
    exact cut_of_get hcc hn
  obtain ⟨hm, h0, -, hlp⟩ := tab.of l.val cc hg hn
  obtain ⟨x, l', hx, hop, he⟩ := tab.pos cc hm h0
  rw [cutPc_eq hops hcut, hq, labelStart_eq below uniq tab.below h0 hop he]
  unfold labelAt
  rw [r.labelPos, hlp, hx]

/-- **CUT-POS, the cut edges**: a label the producer has a cut for is bound at that cut's `cutPc`. -/
theorem cutEdge_pos {X : CutCtx World} (hops : X.prog.funcs[X.func]? = some mf.ops.val)
    (below : LabelsBelow mf) (uniq : BeamcProofs.Sim.F0.LabelsUnique mf.ops.val)
    {nl : Nat} {p0 p : mach_verify.segprod.Prod} {cl : List U32}
    (tab : CutTab mf nl p0.label_pos.val p0.cut_of.val cl)
    (hlen : X.cert.cut.cuts.val.length = cl.length)
    (labels : ∀ (k : Nat) (c : U32 × U32), X.cert.cut.cuts.val[k]? = some c → cl[k]? = some c.1)
    (r : Rest p0 p) {l cc : U32} (hcc : mach_verify.segprod.cut_of p l = ok cc)
    (hn : cc ≠ opt_verify.seg.NONE) :
    ∃ e, e < X.cert.cut.cuts.val.length ∧ labelAt p l = cutPc X e := by
  have hg : p0.cut_of.val[l.val]? = some cc := by
    rw [← r.isCut]
    exact cut_of_get hcc hn
  obtain ⟨hm, h0, -, hlp⟩ := tab.of l.val cc hg hn
  obtain ⟨x, l', hx, hop, he⟩ := tab.pos cc hm h0
  obtain ⟨e, hel, hev⟩ := List.mem_iff_getElem.mp hm
  have hlt : e < X.cert.cut.cuts.val.length := by omega
  refine ⟨e, hlt, ?_⟩
  have hcut := List.getElem?_eq_getElem hlt
  generalize X.cert.cut.cuts.val[e] = q at hcut
  have hq : q.1 = cc := by
    have h1 := labels e q hcut
    rw [List.getElem?_eq_getElem hel, hev] at h1
    exact (Option.some.inj h1).symm
  rw [cutPc_eq hops hcut, hq, labelStart_eq below uniq tab.below h0 hop he]
  unfold labelAt
  rw [r.labelPos, hlp, hx]

/-- `cut_of` reads the producer's cut table (`cut_of_get`'s converse). -/
theorem isCut_of_get {p : mach_verify.segprod.Prod} {l c : U32} (h : p.cut_of.val[l.val]? = some c)
    (hn : c ≠ opt_verify.seg.NONE) : IsCut p l := by
  have hv : (UScalar.cast .Usize l : Usize).val = l.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨c, ?_, hn⟩
  unfold mach_verify.segprod.cut_of
  simp only [lift, bind_ok]
  rw [if_pos (by
    show (UScalar.cast .Usize l : Usize).val < (alloc.vec.Vec.len p.cut_of).val
    rw [hv]
    simpa using hlt), alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  have e2 : p.cut_of[(UScalar.cast .Usize l : Usize).val]? = p.cut_of.val[l.val]? := by rw [hv]; rfl
  rw [e2, h]

/-- **CUT-POS, the converse** (CUT-LABELS): a cut not at op 0 is at a `Label`, and the producer has a cut for it. -/
theorem cut_label_at {X : CutCtx World} (hops : X.prog.funcs[X.func]? = some mf.ops.val)
    (below : LabelsBelow mf) (uniq : BeamcProofs.Sim.F0.LabelsUnique mf.ops.val)
    {nl : Nat} {p0 : mach_verify.segprod.Prod} {cl : List U32}
    (tab : CutTab mf nl p0.label_pos.val p0.cut_of.val cl) (hnl : nl ≠ opt_verify.seg.NONE.val)
    (labels : ∀ (k : Nat) (c : U32 × U32), X.cert.cut.cuts.val[k]? = some c → cl[k]? = some c.1)
    {e : Nat} (he : e < X.cert.cut.cuts.val.length) (h0 : cutPc X e ≠ 0) :
    ∃ l, mf.ops.val[cutPc X e]? = some (.Label l) ∧ IsCut p0 l := by
  have hc := List.getElem?_eq_getElem he
  generalize X.cert.cut.cuts.val[e] = q at hc
  have hm := List.mem_of_getElem? (labels e q hc)
  have hq := cutPc_eq hops hc
  have hq0 : q.1.val ≠ 0 := fun h => h0 (by rw [hq, h]; rfl)
  obtain ⟨x, l, hx, hop, hl⟩ := tab.pos q.1 hm hq0
  rw [hq, labelStart_eq below uniq tab.below hq0 hop hl]
  obtain ⟨c, h1, h2⟩ := tab.rev hnl q.1 hm hq0 x l hx hop
  exact ⟨l, hop, isCut_of_get h1 h2⟩

/-- **A cut label's table entry is where the function binds it** (EDGE-AT-PC): with the labels below the label
count and bound once, the producer's position of a label it has a cut for is the position of its `Label`. The two
renamed cases of `CutTab` (the id past every label for `Label 0`) agree with it. -/
theorem edge_labelAt (below : LabelsBelow mf) (uniq : BeamcProofs.Sim.F0.LabelsUnique mf.ops.val)
    {nl : Nat} {p0 p : mach_verify.segprod.Prod} {cl : List U32}
    (tab : CutTab mf nl p0.label_pos.val p0.cut_of.val cl) (r : Rest p0 p) {l cc : U32}
    (hcc : mach_verify.segprod.cut_of p l = ok cc) (hn : cc ≠ opt_verify.seg.NONE) {k : Nat}
    (hk : mf.ops.val[k]? = some (.Label l)) : labelAt p l = k := by
  have hg : p0.cut_of.val[l.val]? = some cc := by
    rw [← r.isCut]
    exact cut_of_get hcc hn
  obtain ⟨hm, h0, hc, hlp⟩ := tab.of l.val cc hg hn
  obtain ⟨x, l', hx, hop, he⟩ := tab.pos cc hm h0
  have b1 := below k l hk
  have b2 := below x.val l' hop
  have b3 := tab.below
  have e : l' = l := UScalar.eq_of_val_eq (by
    rcases he with e1 | ⟨e1, e2⟩ <;> rcases hc with e3 | ⟨e3, e4⟩ <;> omega)
  rw [e] at hop
  have hxk : x.val = k := uniq l _ _ hop hk
  unfold labelAt
  rw [r.labelPos, hlp, hx]
  exact hxk

end BeamcProofs.CertCheck.CutPos

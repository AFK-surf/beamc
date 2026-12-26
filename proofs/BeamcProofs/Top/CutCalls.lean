import BeamcProofs.CertCheck.BootAccept
import BeamcProofs.CertCheck.CutPos
import BeamcProofs.Top.CutCtxOf

/-!
# The call table of an accepted function's segments (SEGPROD into the cut walk; LV)

`CutWalk.InvBody` and the lemmas on it read, for each segment, the `one_op` calls that pushed its steps
(`SegCalls.C`). `callsOf_accepts`: a function `check_function_cut` accepted has such a table, taken from its own
`produce` run (`SegprodTrace.produce_link_scan`), one table for all its segments, with

* `inv`: every step has its call, its origin and its links, and every call reads `produce`'s state `p0`;
* `ends`: the segment's ends are those its calls pushed (`EndsInv`, what `NoTrap` reads);
* `start`: the first step's call is reached from the cut's own position `cutPc`, at offset 0 at the function's
  entry and at the framed offset elsewhere, and is no `Label` there (a segment does not end where it starts);
* `cutLabel`: a call at a `Label` is at a cut's position (CUT-POS);
* `cutOf`: the certificate's cut with the number the producer has for a label is at that label;
* `edgeCut` / `edgePc`: a label the producer has a cut for is bound at that cut, and the producer's position of it is
  the position of its `Label` (EDGE-AT-PC);
* `cutAt`: a cut not at op 0 is at a `Label` the producer has a cut for (CUT-LABELS);
* `noErr`: no call of it was refused;
* `entryLabel`: op 0 is no `Label` the producer has no cut for (CUT-LABELS; `produce` refuses the others);
* `scan` / `frame` / `high`: `p0`'s label table is the scan's, its frame the first `FrameEnter`'s, and no label past the
  blocks has a cut (`SegprodTrace.produce_link_scan`; CALL-PROP-CHECK).

Premises: `ops`, the machine program's code of the function is the producer's; `below` / `uniq`, its labels are
below its label count and bound once (E2-SEGSOUND-PREMISES (1) and (2)); `na`, it has no `CallRt BifAdd`/`BifSub`
(CUT-UNADMITTED-ROWS). That blocks and labels are fewer than
`2 ^ 32 - 1` (the last `u32` is the producer's `NONE`) is the producer's own check (`produce_small`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutCalls

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.Top.CutCtxOf

variable {World : Type}

/-- **`W` is the producer's call table of `X`'s segments.** -/
structure CallsOf (X : CutCtx World) (target : BeamcCore.Opt.Target) (W : SegCalls) : Prop where
  ri : ∃ ri, BeamcCore.CertCheck.mach.reg_info target = ok ri ∧ mach_verify.segprod.regs_of ri = ok W.p0.ri
  inv : ∀ (ci : Usize) (h : ci.val < X.segs.val.length),
    Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci)
  ends : ∀ (ci : Usize) (h : ci.val < X.segs.val.length),
    EndsInv (W.C ci) X.segs.val[ci.val].steps.val X.segs.val[ci.val].ends.val
  start : ∃ fr : I64, FramedOf W.mf W.p0 fr ∧ ∀ (ci : Usize), ci.val < X.segs.val.length →
    ∃ (l : U32 × U32) (b : I64) (c0 : Call W.mf W.sigs W.atoms), X.cert.cut.cuts.val[ci.val]? = some l ∧
      (l.1.val = 0 → b = 0#i64) ∧ (l.1.val ≠ 0 → b = fr) ∧ W.C ci 0 = some c0 ∧
      Absorb W.mf W.sigs W.atoms W.p0 (cutPc X ci.val, b) c0.entry ∧ ∀ l, c0.op = .Label l → c0.pos.val ≠ cutPc X ci.val
  cutLabel : ∀ (ci : Usize), ci.val < X.segs.val.length → ∀ (j : Nat) (c : Call W.mf W.sigs W.atoms) (l : U32),
    W.C ci j = some c → c.op = .Label l → ∃ e, e < X.cert.cut.cuts.val.length ∧ c.pos.val = cutPc X e
  edgeCut : ∀ (ci : Usize), ci.val < X.segs.val.length → ∀ (j : Nat) (c : Call W.mf W.sigs W.atoms) (l cc : U32),
    W.C ci j = some c → mach_verify.segprod.cut_of c.pB l = ok cc → cc ≠ opt_verify.seg.NONE →
      ∃ e, e < X.cert.cut.cuts.val.length ∧ labelAt c.pB l = cutPc X e
  edgePc : ∀ (ci : Usize), ci.val < X.segs.val.length → ∀ (j : Nat) (c : Call W.mf W.sigs W.atoms) (l cc : U32) (k : Nat),
    W.C ci j = some c → mach_verify.segprod.cut_of c.pB l = ok cc → cc ≠ opt_verify.seg.NONE →
      W.mf.ops.val[k]? = some (.Label l) → labelAt c.pB l = k
  cutOf : ∀ (ci : Usize), ci.val < X.segs.val.length → ∀ (j : Nat) (c : Call W.mf W.sigs W.atoms) (l cc r : U32),
    W.C ci j = some c → mach_verify.segprod.cut_of c.pB l = ok cc → cc ≠ opt_verify.seg.NONE →
      opt_verify.cut.find_cut (alloc.vec.Vec.deref X.cert.cut.cuts) cc = ok r → r ≠ opt_verify.cut.NONE →
      labelAt c.pB l = cutPc X r.val
  cutAt : ∀ e, e < X.cert.cut.cuts.val.length → cutPc X e ≠ 0 →
    ∃ l, W.mf.ops.val[cutPc X e]? = some (.Label l) ∧ IsCut W.p0 l
  noErr : ∀ (ci : Usize), ci.val < X.segs.val.length → NoErr (W.C ci)
  entryLabel : ∀ l, W.mf.ops.val[0]? = some (.Label l) → IsCut W.p0 l
  scan : ScanTab W.mf W.p0.label_pos.val
  frame : mach_verify.segprod.produce_loop2 W.mf.ops none 0#usize = ok W.p0.frame
  high : ∀ (l : Nat) (c : U32), (alloc.vec.Vec.len X.f.blocks).val ≤ l → W.p0.cut_of.val[l]? = some c →
    c = opt_verify.seg.NONE

/-- **An accepted function has the producer's call table**, over the arena the producer left (`d.arP`), with calls of
its own segments only. -/
theorem callsOf_accepts {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert}
    {sigs : Slice (Std.U32 × Std.U32)} {g : Nat} {d : CutFnData} (hd : d.Accepts low target mach certs sigs g)
    (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable)
    (ops : E.prog.funcs[g]? = some d.mf.ops.val) (below : LabelsBelow d.mf)
    (uniq : BeamcProofs.Sim.F0.LabelsUnique d.mf.ops.val) (na : NoArith d.mf) :
    ∃ W : SegCalls, W.mf = d.mf ∧ W.sigs = sigs ∧ W.atoms = alloc.vec.Vec.deref low.atom_table ∧ W.arF = d.arP ∧
      (∀ ci n c, W.C ci n = some c → ci.val < d.segs.val.length) ∧ CallsOf (cutCtxOf E p t g d) target W := by
  classical
  obtain ⟨_, out, -, hprod, hsegs, hmatch⟩ := hd.segs
  obtain ⟨small, smallL⟩ := produce_small hprod
  obtain ⟨hcuts, hlen, -⟩ := checkMachListed_meta hd.listed
  obtain ⟨p0, starts, sps, fr, hri, hfr, hst, -, hat, htab, hel, hscan, hframe,
    hhigh⟩ := (produce_link_scan hprod).2 na
  obtain ⟨nl, hor, tab⟩ := htab (by omega)
  have hnl : nl ≠ opt_verify.seg.NONE.val := by
    have hN := seg_none_u32
    omega
  obtain ⟨hcl, hlab⟩ := BeamcProofs.CertCheck.CutPos.cut_labels_match_ok hmatch
  rw [vec_deref_val, vec_deref_val] at hcl
  have labels : ∀ (k : Nat) (c : U32 × U32), d.cert.cut.cuts.val[k]? = some c →
      out.cut_labels.val[k]? = some c.1 := by
    intro k c hk
    have h := hlab k c (by rw [vec_deref_val]; exact hk)
    rw [vec_deref_val] at h
    exact h
  have hsv : d.segs.val = out.segs.val := by rw [hsegs, vec_deref_val]
  have at' := hat (by rw [← hsv]; exact hlen.trans hcl)
  rw [← hsv] at at'
  let C : Usize → Nat → Option (Call d.mf sigs (alloc.vec.Vec.deref low.atom_table)) := fun ci =>
    if h : ci.val < d.segs.val.length then
      (at' ci.val _ (List.getElem?_eq_getElem h)).choose_spec.choose_spec.2.2.choose
    else fun _ => none
  have hC : ∀ (ci : Usize) (h : ci.val < d.segs.val.length), ∃ (a : Usize) (b : I64),
      starts.val[ci.val]? = some a ∧ sps.val[ci.val]? = some b ∧
      Inv d.mf sigs (alloc.vec.Vec.deref low.atom_table) p0 d.segs.val[ci.val].steps.val d.arP (C ci) ∧
      (∃ c0, C ci 0 = some c0 ∧ Absorb d.mf sigs (alloc.vec.Vec.deref low.atom_table) p0 (a.val, b) c0.entry ∧ c0.start.val = a.val) ∧
      EndsInv (C ci) d.segs.val[ci.val].steps.val d.segs.val[ci.val].ends.val ∧ NoErr (C ci) := by
    intro ci h
    have hs := (at' ci.val _ (List.getElem?_eq_getElem h)).choose_spec.choose_spec
    have e : C ci = hs.2.2.choose := dif_pos h
    rw [e]
    exact ⟨_, _, hs.1, hs.2.1, hs.2.2.choose_spec⟩
  have hopsX : (cutCtxOf E p t g d).prog.funcs[(cutCtxOf E p t g d).func]? = some d.mf.ops.val := ops
  have hdom : ∀ ci n c, C ci n = some c → ci.val < d.segs.val.length := by
    intro ci n c hc
    by_contra hn
    rw [show C ci = fun _ => none from dif_neg hn] at hc
    cases hc
  refine ⟨⟨d.mf, sigs, alloc.vec.Vec.deref low.atom_table, d.arP, p0, C⟩, rfl, rfl, rfl, rfl, hdom, ?_⟩
  refine ⟨hri, fun ci h => ?_, fun ci h => ?_, ⟨fr, hfr, fun ci h => ?_⟩, fun ci h j c l hc hop => ?_,
    fun ci h j c l cc hc hcc hn => ?_, fun ci h j c l cc k hc hcc hn hk => ?_,
    fun ci h j c l cc r hc hcc hn hf hr => ?_,
    fun e he h0 => BeamcProofs.CertCheck.CutPos.cut_label_at (X := cutCtxOf E p t g d) hopsX below uniq tab hnl labels
      he h0,
    fun ci h => ?_, fun l hl => ?_, hscan, hframe, hhigh (by omega)⟩
  · obtain ⟨_, _, -, -, I, -, -⟩ := hC ci h
    exact I
  · obtain ⟨_, _, -, -, -, -, en, -⟩ := hC ci h
    exact en
  · obtain ⟨a, b, ha, hb, I0, ⟨c0, h0, habs, hs0⟩, -⟩ := hC ci h
    have hk : ci.val < d.cert.cut.cuts.val.length := by
      have h' : ci.val < d.segs.val.length := h
      omega
    obtain ⟨a', ha', epc⟩ := BeamcProofs.CertCheck.CutPos.starts_cutPc (X := cutCtxOf E p t g d) hopsX below uniq
      tab hst labels hk
    rw [ha] at ha'
    obtain rfl := Option.some.inj ha'
    have hc := List.getElem?_eq_getElem hk
    obtain ⟨z, nz⟩ := hst.2.2 ci.val _ (labels ci.val _ hc)
    refine ⟨_, b, c0, hc, fun e => ?_, fun e => ?_, h0, by rw [← epc]; exact habs,
      fun l hl => by rw [← epc, ← hs0]; exact BeamcProofs.CertCheck.CutPos.label_not_start I0 h0 hl⟩
    · exact Option.some.inj (hb.symm.trans (z e).2)
    · obtain ⟨_, -, -, hb'⟩ := nz e
      exact Option.some.inj (hb.symm.trans hb')
  · obtain ⟨_, _, -, -, I, -, -⟩ := hC ci h
    exact BeamcProofs.CertCheck.CutPos.cutLabel_pos (X := cutCtxOf E p t g d) hopsX below uniq tab hcl labels I hc
      hop
  · obtain ⟨_, _, -, -, I, -, -⟩ := hC ci h
    exact BeamcProofs.CertCheck.CutPos.cutEdge_pos (X := cutCtxOf E p t g d) hopsX below uniq tab hcl labels
      (I.ok _ _ hc).pb.2 hcc hn
  · obtain ⟨_, _, -, -, I, -, -⟩ := hC ci h
    exact BeamcProofs.CertCheck.CutPos.edge_labelAt below uniq tab (I.ok _ _ hc).pb.2 hcc hn hk
  · obtain ⟨_, _, -, -, I, -, -⟩ := hC ci h
    rcases BeamcProofs.CertCheck.BootAccept.find_cut_some (by rw [vec_deref_val]; exact hcuts) hf with h1 | ⟨y, hy⟩
    · exact absurd h1 hr
    · rw [vec_deref_val] at hy
      exact BeamcProofs.CertCheck.CutPos.cutEdge_at (X := cutCtxOf E p t g d) hopsX below uniq tab
        (I.ok _ _ hc).pb.2 hcc hn hy rfl
  · obtain ⟨_, _, -, -, -, -, -, ne⟩ := hC ci h
    exact ne
  · obtain ⟨_, h1, h2⟩ := hel l hl
    exact BeamcProofs.CertCheck.CutPos.isCut_of_get h1 h2

end BeamcProofs.Top.CutCalls

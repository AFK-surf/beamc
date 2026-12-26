import BeamcProofs.CertCheck.SegprodAbsorbStep

/-!
# The producer's label table at a jump (SEGPROD `LabelPosOK`, P4)

Every call the walk records reads `produce`'s table, which meets `LP` (SegprodLinkWalk:
`produce_label_lp`, carried by `Inv.lp` and `Absorb.goto`'s `ok`). With the function's labels
below its label count (`LabelsBelow`: the certificate checker's `ProgOk.labels` check, `cert.rs`
why 54), the table's entry for a label the function binds is that label's position
(`labelPosOK_of_lp`), the premise of `absorb_jmp_step`.
-/

open Aeneas Aeneas.Std
open BeamcCore.CertCheck

namespace BeamcProofs.CertCheck.SegprodTrace

/-- **`LP` gives `LabelPosOK`** for a function whose labels are below its label count. -/
theorem labelPosOK_of_lp {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (h : LP mf p.label_pos) (below : LabelsBelow mf) (l : U32) : LabelPosOK p mf l := by
  intro hne ⟨k, hk⟩
  unfold labelAt at hne ⊢
  split at hne
  · rename_i x hx
    have hne' : x ≠ mach_verify.segprod.NOPOS := fun e => hne (congrArg _ e)
    obtain ⟨l', hl', hv⟩ := h.2 l.val x hx hne'
    have hlb := below k l hk
    have hlen : l.val < p.label_pos.val.length := (List.getElem?_eq_some_iff.mp hx).1
    rcases hv with hv | hv
    · have : l' = l := UScalar.eq_of_val_eq hv
      subst this
      exact hl'
    · have := h.1
      omega
  · exact absurd rfl hne

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}

variable (mf sigs atoms) (p0 : mach_verify.segprod.Prod) in
/-- **An absorption over `Label` / `Jmp` calls only** (`Absorb` without the folded `Jcc` and the
`CallInd` it also crosses): the shape of a silent walk step's absorbed prefix (lead ruling 12-19
20:40). -/
inductive AbsorbLJ : Pt → Pt → Prop
  | refl (x : Pt) : AbsorbLJ x x
  | goto (c : Call mf sigs atoms) {x y : Pt} {q : Usize} (hx : c.entry = x)
      (hr : c.r = .Ok (.Goto q)) (np : c.pA.steps.val.length = c.pB.steps.val.length)
      (ok : CallOk p0 c)
      (nc : ∀ l, mf.ops.val[q.val]? = some (.Label l) → IsCut p0 l → y = (q.val, c.sp'))
      (lj : (∃ l, c.op = .Label l) ∨ (∃ l, c.op = .Jmp l))
      (rest : AbsorbLJ (q.val, c.sp') y) : AbsorbLJ x y

theorem AbsorbLJ.absorb {p0 : mach_verify.segprod.Prod} {x y : Pt}
    (a : AbsorbLJ mf sigs atoms p0 x y) : Absorb mf sigs atoms p0 x y := by
  induction a with
  | refl x => exact .refl x
  | goto c hx hr np ok nc _ _ ih => exact .goto c hx hr np ok nc ih

/-- **An absorbed `Label` / `Jmp` call's machine side** (`GotoStep`): `absorb_label_step` / `absorb_jmp_step`, the
`Jmp`'s landing by `labelPosOK_of_lp` (labels below the label count, cert why 54) and the function's unique labels. -/
theorem gotoStep_of_lj {W : Type} {arch : BeamcProofs.Sim.MachEv.Arch} {abi : BeamcProofs.Sim.MachEv.Abi}
    {prog : BeamcProofs.Sim.MachEv.Prog} {tbl : BeamcProofs.Sim.MachEv.AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {p0 : mach_verify.segprod.Prod} (c : Call mf sigs atoms) {q : Usize}
    (hr : c.r = .Ok (.Goto q)) (ok : CallOk p0 c) (lj : (∃ l, c.op = .Label l) ∨ (∃ l, c.op = .Jmp l))
    (below : LabelsBelow mf) (uniq : BeamcProofs.Sim.F0.LabelsUnique mf.ops.val) :
    GotoStep arch abi prog tbl runtime c q := by
  have e := c.eq
  rw [hr] at e
  refine ⟨?_, fun s s' tr hfun hpc hs => ?_⟩
  · rcases lj with ⟨l, hl⟩ | ⟨l, hl⟩
    · rw [hl] at e; exact (BeamcProofs.RouteB.E2.one_op_label e).2.1
    · rw [hl] at e; exact (BeamcProofs.RouteB.E2.one_op_jmp e).2.1
  · have hop := call_opAt c hfun hpc
    rcases lj with ⟨l, hl⟩ | ⟨l, hl⟩
    · obtain ⟨h1, h2, -⟩ := absorb_label_step c hr hl hs hop hpc
      exact ⟨h1, h2⟩
    · obtain ⟨h1, h2, -⟩ := absorb_jmp_step c hr hl (labelPosOK_of_lp ok.pb.1 below l) uniq hfun hs hop
      exact ⟨h1, h2⟩

/-- **A `Label` / `Jmp` absorption is silent** (`AbsorbS`): each call's machine step is `gotoStep_of_lj`. -/
theorem AbsorbLJ.silent {W : Type} {arch : BeamcProofs.Sim.MachEv.Arch} {abi : BeamcProofs.Sim.MachEv.Abi}
    {prog : BeamcProofs.Sim.MachEv.Prog} {tbl : BeamcProofs.Sim.MachEv.AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {p0 : mach_verify.segprod.Prod} {x y : Pt}
    (a : AbsorbLJ mf sigs atoms p0 x y)
    (below : LabelsBelow mf) (uniq : BeamcProofs.Sim.F0.LabelsUnique mf.ops.val) :
    ∃ n, AbsorbS arch abi prog tbl runtime mf sigs atoms x y n := by
  induction a with
  | refl x => exact ⟨0, .refl x⟩
  | goto c hx hr np ok nc lj rest ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .goto c hx hr (gotoStep_of_lj c hr ok lj below uniq) h⟩

/-- **E2-SEGSOUND-PREMISES (1) and (2) from an accepted `produce`** (its labels check,
`ERR_LABELS`, `produce_labels`): `LabelsBelow mf` and `F0.LabelsUnique mf.ops`. -/
theorem produce_labels_below_unique {ar arF : XA} {target : BeamcCore.Opt.Target} {nb : Usize}
    {cuts : Slice (U32 × U32)}
    {out : mach_verify.segprod.SegOut}
    (h : mach_verify.segprod.produce ar mf target nb cuts sigs atoms = .ok (.Ok out, arF)) :
    LabelsBelow mf ∧ BeamcProofs.Sim.F0.LabelsUnique mf.ops.val :=
  have hl := produce_labels h
  ⟨fun k l hk => hl.1 k l hk, fun l k k' hk hk' => hl.2 l k k' hk hk'⟩

end BeamcProofs.CertCheck.SegprodTrace

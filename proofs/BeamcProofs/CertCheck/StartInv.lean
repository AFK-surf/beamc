import BeamcProofs.CertCheck.StartNodes
import BeamcProofs.CertCheck.StartReadsOf
import BeamcProofs.CertCheck.PendFreeStart
import BeamcProofs.CertCheck.SrcToNext

/-!
# `Inv` at index 0 with its `lift` proved (`CUT-P-START`; P1)

`StartLift.cohAtP_start` at the preamble's state (`StartNodes.startShape_of_startRun`) gives `inv0`'s
`lift`; `srcStartBlock_of` gives its `srcStartBlock` from `src_walk`'s own check. What is left of the `lift` is the run's: the memory prophecy of epoch 0 is the machine's memory at the
cut (`hma`; `MemAtProphecy.memAtOf_start`), and the call prophecy has a word for every paired result
(`pwAll`). `CmpProphecyAt` is not needed here: the start takes `cm` as it is, and evaluates the
arena's comparison nodes under it (`cmpInv_whole`).
-/

namespace BeamcProofs.CertCheck.CutWalk

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Walk
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- The call prophecy `pw`, keyed by the source value, has a word for the value of every paired result
of every path of cut `c`. -/
def PairedWords (X : CutCtx World) (c : Nat) (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) : Prop :=
  ∀ (pi ci : Std.Usize) ar0 w0 (y : BeamcProofs.RouteB.Checker.Walk.WState) psT lits, ci.val = c →
    Accepted X pi ci ar0 w0 → TgtAt X pi ci ar0 w0 0 y psT lits →
    ∀ v (k : Std.U32), BeamcProofs.CertCheck.PendPin.Pend psT v → y.1.nodes.val[v]? = some (.Val k) →
      ∃ w, (pw pi ar0 w0).word k.val = some w

/-- **`inv0`'s `lift`**, from the run's prophecies. -/
theorem startLift_of {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {σt : BeamcProofs.Sim.MachEv.State World}
    -- the start's epoch opens with the machine's memory and the entry view (`StartSide.mem`)
    (hma : ∀ pi ci ar0 w0 y psT lits, ci.val = c → Accepted X pi ci ar0 w0 →
      TgtAt X pi ci ar0 w0 0 y psT lits → (ma pi ar0 w0).Opens y.2.1.epoch.val σt.m.mem pin.view)
    (pwAll : PairedWords X c pw) :
    StartLiftOb X entryCsr pin c cm ma pw σt := by
  intro pi ci ar0 w0 y psT lits hci hacc ht fa pf Zn E ρ φ hco hcsr hsp hctx hsy evw hvw
  have words := pwAll pi ci ar0 w0 y psT lits hci hacc ht
  have hm := hma pi ci ar0 w0 y psT lits hci hacc ht
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, al, bar_cont, smf_allow, hsr, hal, hpr, htr, hsm, hbf, hbc, hsmf, hw⟩ := ht
  obtain ⟨rfl, rfl⟩ := WalkRun.zero hw rfl
  have no : ar4.overflow = false := fa.2.2.1
  have vals := BeamcProofs.CertCheck.PendFreeStart.resVal_start (ps := startP env rd lits bf br tr al)
    rfl hpr no
  have sh := BeamcProofs.CertCheck.StartNodes.startShape_of_startRun hsr (paired_results_grow hpr) no
  have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
  have hstM_ep : stM.epoch = st.epoch := by
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf; rw [hmf]
  have hbelow := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_below hsm
  have shM : BeamcProofs.CertCheck.StartLift.StartShape ar4 stM lits := by
    refine ⟨by rw [hmf]; exact sh.flags, by rw [hmf]; exact sh.epoch,
      by rw [hmf]; exact sh.facts, by rw [hmf]; exact sh.room, ?_, sh.lits⟩
    intro x hx
    apply sh.named x
    rw [hmf] at hx
    rcases hx with hx | hf
    · rcases hx with hr | hm | ⟨e, he, rfl⟩ | her | ht
      · exact .inl (.inl hr)
      · exact .inl (.inr (.inl hm))
      · rcases hbelow.2.1 e he with h | ⟨htm, _⟩
        · exact .inl (.inr (.inr (.inl ⟨e, h, rfl⟩)))
        · exact .inl (.inr (.inr (.inr (.inr ⟨e.1, htm, rfl⟩))))
      · exact .inl (.inr (.inr (.inr (.inl her))))
      · exact .inl (.inr (.inr (.inr (.inr ht))))
    · exact .inr hf
  simp only at hm
  rw [hstM_ep, sh.epoch] at hm
  exact BeamcProofs.CertCheck.StartLift.cohAtP_start
    (P := fun E' => WalkEnv entryCsr pin.sp pin.ctx X.syms E' ∧ E'.view = E.view)
    (fun E1 E2 a h => ⟨frameStable_walkEnv entryCsr pin.sp pin.ctx X.syms E1 E2 a h.1, a.2.1.trans h.2⟩)
    (cm pi ar0 w0) (ma pi ar0 w0) _ (pw pi ar0 w0).word hco fa shM pf
    (fun v ⟨e, he, _, u, hu, hv⟩ => hv ▸ vals e he u hu) words (evw ▸ hm)
    (fun k wa wb _ => by rw [hsy.2.1]; rfl) (evw ▸ hvw) ⟨⟨⟨hcsr, hsp, hctx⟩, hsy⟩, rfl⟩

/-- `src_walk` starts at the start cut's src block, or refuses (`CC_FORMAT`; R3 #1707). -/
theorem src_walk_start {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {cert : BeamcCore.Opt.certfmt.Cert} {ci : Std.Usize} {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {ps : certcheck_mach.path_check.P} {w : Std.U64}
    {fo : certcheck_mach.path_check.SrcOut} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps' : certcheck_mach.path_check.P} {w' : Std.U64}
    (h : certcheck_mach.path_check.src_walk ar f cert ci px pc ps w = ok (fo, ar', ps', w'))
    (good : ∀ c, fo = .Bad c → c = opt_verify.VALID) {b : Std.U32}
    (hb : pc.f_blocks.val[0]? = some b) :
    ∃ p, cert.cut.cuts.val[ci.val]? = some p ∧ b = p.2 := by
  have ne : certcheck.CC_FORMAT ≠ opt_verify.VALID := by
    unfold opt_verify.VALID certcheck.CC_FORMAT; decide
  unfold certcheck_mach.path_check.src_walk at h
  dsimp only at h
  split at h
  · ok_inj h; exact absurd (good _ h.1.symm) ne
  split at h
  · ok_inj h; exact absurd (good _ h.1.symm) ne
  obtain ⟨⟨g0, start⟩, hc, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, hce⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hc
  try dsimp only at h
  obtain ⟨e, he, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hee : e = false := by
    unfold alloc.vec.Vec.is_empty at he
    have := Result.ok_injective he
    rw [← this]
    cases hl : pc.f_blocks.val with
    | nil => rw [hl] at hb; simp at hb
    | cons x xs => simp [hl]
  subst hee
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i3, hi3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨h0, e3⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi3
  have eb : b = i3 := by
    have : pc.f_blocks.val[0]? = some i3 := by
      rw [e3]; exact List.getElem?_eq_getElem h0
    rw [hb] at this; exact Option.some.inj this
  split at h
  · ok_inj h; exact absurd (good _ h.1.symm) ne
  · rename_i hs
    exact ⟨(g0, start), by rw [hce]; exact List.getElem?_eq_getElem hlt, by
      rw [eb]; exact UScalar.eq_of_val_eq (by simpa using hs)⟩

/-- **`srcStartBlock`**: an accepted path's src walk starts at its cut's src block. -/
theorem srcStartBlock_of {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    (hpc : pi.val < X.cert.cut.paths.val.length) (hacc : Accepted X pi ci ar0 w0) (b : Std.U32)
    (hb : X.cert.cut.paths.val[pi.val].f_blocks.val[0]? = some b) : b.val = cutBlock X ci.val := by
  obtain ⟨_, _, _, _, _, fo, _, _, _, _, hwalk, good, _⟩ := src_walk_of_accepted hacc
  obtain ⟨p, hp, e⟩ := src_walk_start hwalk good hb
  simp [cutBlock, hp, e]

/-- Soundness of `src_must_facts` for every cut-entry source state meeting `CutContract`'s
position and safety conditions. -/
abbrev SmSound (X : CutCtx World) (c : Nat) : Prop :=
  ∀ (σs : State World),
    σs.currentModule = X.m →
    σs.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base (cutBlock X c) →
    BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σs →
    ∀ ci ar0 w0 w1 ar3 ar4 st stM env rd lits (Es : BeamcProofs.SsaSym.Env),
      ci.val = c →
      StartRun X.f X.cert X.abi X.bifs c ar0 w0 w1 ar3 st env rd lits →
      ar3.overflow = false →
      ar3.nodes.val <+: ar4.nodes.val →
      (∀ ps : certcheck_mach.path_check.P, ps.env = env → ps.readable = rd →
        BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena ar3) Es X.f X.entry ps
          σs.frame.regs (cutBlock X c, 0)) →
      BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 X.f X.cert ci st = ok stM →
      BeamcProofs.CertCheck.SrcMustFacts.TagsSound ar4 st (fun ov => Es.val ov.val) stM.tags.val ∧
      BeamcProofs.CertCheck.SrcMustFacts.SizesSound ar4 st (fun ov => Es.val ov.val) stM.sizes.val

/-- **`Inv` at index 0**, its `lift`, `srcStartBlock` and `pf0` proved: from the contract, the producer's machine
position (`tpc`), the preamble's reads (`StartReads`) and the run's prophecies. -/
theorem inv0_start {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {π : Nat → Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hC : CutContract X entryCsr pin c σs σt) (R : Reads) (gcG : GcGrows)
    (sd : StartSide X c pin cm ma σt) (pwAll : PairedWords X c pw)
    (pwT : ∀ pi ar0 w0, BeamcProofs.CertCheck.PendFreeStart.RetsTyped X.f (pw pi ar0 w0))
    (tpc : ∀ pi ci ar0 w0 y psT lits, ci.val = c → Accepted X pi ci ar0 w0 →
      TgtAt X pi ci ar0 w0 0 y psT lits → TgtPc X W pin ci σt y)
    (reads : BeamcProofs.CertCheck.PendFreeStart.StartReads X c)
    (smSound : SmSound X c) :
    Inv X entryCsr pin cm ma pw W c π 0 σs σt :=
  inv0 hC R gcG (fun _ _ _ _ hpc hci hacc b hb => by
    rw [← hci]; exact srcStartBlock_of hpc hacc b hb) sd
    (startLift_of sd.mem pwAll) tpc reads pwT
    (smSound σs hC.2.1 hC.2.2.1 hC.2.2.2.2.2.2.1)

/-! ## General soundness of `src_must_facts` from `SafeFrom` and `RowsAt` -/

section SmSoundProof

open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.SsaSym.Ext (EnvDenote RawFlow RawId RowsAt envOf)
open BeamcProofs.CertCheck.SrcMustFacts (PrefixSound SizesSound TagsSound srcMustStep_sound)

/-- Resolve an alias chain by taking the last matching binding in `aliases`. -/
def smResolve (aliases : List (Std.U32 × Std.U32)) (v : Std.U32) : Std.U32 :=
  match aliases.reverse.find? (fun p => p.1 == v) with
  | some (_, ov) => ov
  | none => v

private theorem smResolve_append_none (aliases : List (Std.U32 × Std.U32)) (dst v : Std.U32) :
    smResolve (aliases ++ [(dst, ssa_sym.sym.NONE)]) v =
      if v = dst then ssa_sym.sym.NONE else smResolve aliases v := by
  unfold smResolve
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
  by_cases h : v = dst
  · subst h
    simp
  · have hne : (dst == v) = false := by
      rw [beq_eq_false_iff_ne]
      exact Ne.symm h
    simp [hne, h]

private theorem smResolve_append_find_none {aliases added : List (Std.U32 × Std.U32)} {v : Std.U32}
    (hf : added.reverse.find? (fun p => p.1 == v) = none) :
    smResolve (aliases ++ added) v = smResolve aliases v := by
  unfold smResolve
  rw [List.reverse_append, List.find?_append, hf]
  rfl

private theorem smResolve_append_find_some {aliases added : List (Std.U32 × Std.U32)} {v ov : Std.U32}
    (hf : added.reverse.find? (fun p => p.1 == v) = some (v, ov)) :
    smResolve (aliases ++ added) v = ov := by
  unfold smResolve
  rw [List.reverse_append, List.find?_append, hf]
  rfl

private theorem safeFrom_of_next {S : Type} {step : BeamcProofs.Opt.FullPassSound.StepFn S}
    {s t : S} {tr : BeamcProofs.Spec.Trace}
    (hs : BeamcProofs.Top.SafeFrom step s) (hn : step s = .next tr t) :
    BeamcProofs.Top.SafeFrom step t := by
  intro n trace u seg
  exact hs (n + 1) (tr ++ trace) u (.cons (BeamcProofs.Top.resumeStep_next hn) seg)

private theorem bodyExt_length {ctx : ExtCtx} {f : BeamcCore.Opt.ssa.SsaFunction}
    {base : Nat} {entry : List BeamcCore.Opt.ssa.ValId} {link : Link}
    {resume : Option FullSsa.Edge} :
    ∀ {ins : List BeamcCore.Opt.ssa.SsaInstr} {rows : List FullSsa.Block},
      bodyExt ctx f base entry link resume ins = some rows →
      rows.length = ins.length
  | [], rows, h => by
    simp [bodyExt] at h; subst h; rfl
  | i :: rest, rows, h => by
    unfold bodyExt at h
    cases h1 : instrExt ctx f base entry i link (if rest = [] then resume else none) with
    | none => simp [List.isEmpty_iff, h1] at h
    | some row =>
      cases h2 : bodyExt ctx f base entry link resume rest with
      | none => simp [List.isEmpty_iff, h1, h2] at h
      | some rows' =>
        simp [List.isEmpty_iff, h1, h2] at h
        subst h
        simp [bodyExt_length h2]

private theorem bodyExt_get {ctx : ExtCtx} {f : BeamcCore.Opt.ssa.SsaFunction}
    {base : Nat} {entry : List BeamcCore.Opt.ssa.ValId} {link : Link}
    {resume : Option FullSsa.Edge} :
    ∀ {ins : List BeamcCore.Opt.ssa.SsaInstr} {rows : List FullSsa.Block}
      {idx : Nat} {si : BeamcCore.Opt.ssa.SsaInstr},
      bodyExt ctx f base entry link resume ins = some rows →
      ins[idx]? = some si →
      ∃ row, rows[idx]? = some row ∧
        instrExt ctx f base entry si link
          (if idx + 1 = ins.length then resume else none) = some row
  | [], _, _, _, _, hi => by cases hi
  | i :: rest, rows, 0, si, h, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
    unfold bodyExt at h
    cases h1 : instrExt ctx f base entry i link (if rest = [] then resume else none) with
    | none => simp [List.isEmpty_iff, h1] at h
    | some row =>
      cases h2 : bodyExt ctx f base entry link resume rest with
      | none => simp [List.isEmpty_iff, h1, h2] at h
      | some rows' =>
        simp [List.isEmpty_iff, h1, h2] at h
        subst h
        refine ⟨row, rfl, ?_⟩
        have : (0 + 1 = (i :: rest).length) ↔ rest = [] := by
          cases rest <;> simp
        simpa [this] using h1
  | i :: rest, rows, idx + 1, si, h, hi => by
    simp only [List.getElem?_cons_succ] at hi
    unfold bodyExt at h
    cases h1 : instrExt ctx f base entry i link (if rest = [] then resume else none) with
    | none => simp [List.isEmpty_iff, h1] at h
    | some row0 =>
      cases h2 : bodyExt ctx f base entry link resume rest with
      | none => simp [List.isEmpty_iff, h1, h2] at h
      | some rows' =>
        simp [List.isEmpty_iff, h1, h2] at h
        subst h
        obtain ⟨row, hrow, hins⟩ := bodyExt_get h2 hi
        refine ⟨row, by simpa using hrow, ?_⟩
        have : (idx + 1 + 1 = (i :: rest).length) ↔ (idx + 1 = rest.length) := by
          simp [Nat.add_right_cancel_iff]
        simpa [this] using hins

private theorem rowsAt_instr {names : ExtCtx} {code : FullSsa.Program} {m : Nat}
    {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat} {entry : List BeamcCore.Opt.ssa.ValId}
    {link : Link} {blk idx : Nat} {b : BeamcCore.Opt.ssa.SsaBlock}
    {si : BeamcCore.Opt.ssa.SsaInstr}
    (hr : RowsAt names code m f base entry link blk)
    (hb : f.blocks.val[blk]? = some b) (hi : b.instrs.val[idx]? = some si) :
    ∃ row, (code.blocks m)[blockPc f base blk + idx]? = some row ∧
      instrExt names f base entry si link
        (if idx + 1 = b.instrs.val.length then resumeEdge f base entry b.term else none) = some row := by
  obtain ⟨b', rows, hb', hblk, hcode⟩ := hr
  rw [hb] at hb'; cases hb'
  unfold blockExt at hblk
  cases hbody : bodyExt names f base entry link (resumeEdge f base entry b.term) b.instrs.val with
  | none => simp [hbody] at hblk
  | some body =>
    cases htail : termBlockExt f base entry b.term link (blockPc f base blk + b.instrs.val.length) with
    | none => simp [hbody, htail] at hblk
    | some tail =>
      simp [hbody, htail] at hblk
      subst hblk
      obtain ⟨row, hrow, hins⟩ := bodyExt_get hbody hi
      have hlen : body.length = b.instrs.val.length := bodyExt_length hbody
      have hlt : idx < body.length := by
        rw [hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
      refine ⟨row, hcode idx row (by rw [List.getElem?_append_left hlt]; exact hrow), hins⟩

private theorem rowsAt_tail {names : ExtCtx} {code : FullSsa.Program} {m : Nat}
    {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat} {entry : List BeamcCore.Opt.ssa.ValId}
    {link : Link} {blk : Nat} {b : BeamcCore.Opt.ssa.SsaBlock}
    (hr : RowsAt names code m f base entry link blk)
    (hb : f.blocks.val[blk]? = some b) :
    ∃ tail, (code.blocks m)[blockPc f base blk + b.instrs.val.length]? = some tail ∧
      termBlockExt f base entry b.term link (blockPc f base blk + b.instrs.val.length) = some tail := by
  obtain ⟨b', rows, hb', hblk, hcode⟩ := hr
  rw [hb] at hb'; cases hb'
  unfold blockExt at hblk
  cases hbody : bodyExt names f base entry link (resumeEdge f base entry b.term) b.instrs.val with
  | none => simp [hbody] at hblk
  | some body =>
    cases htail : termBlockExt f base entry b.term link (blockPc f base blk + b.instrs.val.length) with
    | none => simp [hbody, htail] at hblk
    | some tail =>
      simp [hbody, htail] at hblk
      subst hblk
      have hlen : body.length = b.instrs.val.length := bodyExt_length hbody
      refine ⟨tail, hcode b.instrs.val.length tail ?_, rfl⟩
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      rfl

private theorem foldl_write_spec {entry : List BeamcCore.Opt.ssa.ValId} :
    ∀ (pairs : List (Std.U32 × Std.U32)) (vals : List (Nat × FullVal))
      (regs0 regs : RegFile) (w : Std.U32),
      List.Forall₂ (fun (p : Std.U32 × Std.U32) (q : Nat × FullVal) =>
        q.1 = slot entry p.1 ∧ regs0 (slot entry p.2) = some q.2) pairs vals →
      (vals.foldl (fun r (dst, val) => r.write dst val) regs) (slot entry w) =
        match pairs.reverse.find? (fun p => p.1 == w) with
        | some (_, av) => regs0 (slot entry av)
        | none => regs (slot entry w)
  | [], [], _, regs, _, .nil => rfl
  | (pk, av) :: ps, (dst, val) :: vs, regs0, regs, w, .cons ⟨hdst, hval⟩ hrest => by
    subst hdst
    simp only [List.foldl_cons, List.reverse_cons, List.find?_append]
    rw [foldl_write_spec ps vs regs0 (regs.write (slot entry pk) val) w hrest]
    cases hf : ps.reverse.find? (fun p => p.1 == w) with
    | some p => simp
    | none =>
      simp only [List.find?_cons, List.find?_nil]
      by_cases hw : pk = w
      · subst hw
        simp [RegFile.write, hval]
      · have hne : (pk == w) = false := by rw [beq_eq_false_iff_ne]; exact hw
        have hsn : slot entry pk ≠ slot entry w := fun h => hw (slot_injective entry h)
        simp [hne, RegFile.write, hsn]

private theorem forall₂_app {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₁' : List α} {l₂ l₂' : List β},
      List.Forall₂ R l₁ l₂ → List.Forall₂ R l₁' l₂' → List.Forall₂ R (l₁ ++ l₁') (l₂ ++ l₂')
  | _, _, _, _, .nil, h2 => h2
  | _, _, _, _, .cons hr h1, h2 => .cons hr (forall₂_app h1 h2)

private theorem forall₂_rev {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ R l₁.reverse l₂.reverse
  | _, _, .nil => .nil
  | _, _, .cons hr hrest => by
    rw [List.reverse_cons, List.reverse_cons]
    exact forall₂_app (forall₂_rev hrest) (.cons hr .nil)

private theorem foldl_write_regs {entry : List BeamcCore.Opt.ssa.ValId}
    {pairs : List (Std.U32 × Std.U32)} {vals : List (Nat × FullVal)}
    {regs : RegFile} {w : Std.U32}
    (h : List.Forall₂ (fun (p : Std.U32 × Std.U32) (q : Nat × FullVal) =>
      q.1 = slot entry p.1 ∧ regs (slot entry p.2) = some q.2) pairs vals) :
    (vals.foldl (fun r (dst, val) => r.write dst val) regs) (slot entry w) =
      match pairs.reverse.find? (fun p => p.1 == w) with
      | some (_, av) => regs (slot entry av)
      | none => regs (slot entry w) :=
  foldl_write_spec pairs vals regs regs w h

/-- Step invariant for straight-line source prefix facts filtered by `keep`. -/
def SmAtP (X : CutCtx World) (keep : Std.U32 → Prop)
    (Es : BeamcProofs.SsaSym.Env) (blk idx : Nat) (aliases : List (Std.U32 × Std.U32)) : Prop :=
  ∃ (σ : State World) (b : BeamcCore.Opt.ssa.SsaBlock),
    X.f.blocks.val[blk]? = some b ∧
    idx ≤ b.instrs.val.length ∧
    σ.currentModule = X.m ∧
    σ.frame.point.pc = blockPc X.f X.base blk + idx ∧
    BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ ∧
    (∀ v ov, smResolve aliases v = ov →
      ov ≠ ssa_sym.sym.NONE →
      keep ov →
      ¬ RawId X.f ov →
      σ.frame.regs (slot X.entry v) = Es.val ov.val) ∧
    (∀ v ov, smResolve aliases v = ov →
      ov ≠ ssa_sym.sym.NONE →
      (RawId X.f v ↔ RawId X.f ov))

/-- Step invariant for `src_must_facts`'s straight-line source prefix. -/
def SmAt (X : CutCtx World) (rd : alloc.vec.Vec Bool) (env : alloc.vec.Vec Std.U32)
    (Es : BeamcProofs.SsaSym.Env) (blk idx : Nat) (aliases : List (Std.U32 × Std.U32)) : Prop :=
  SmAtP X (fun ov => rd.val[ov.val]? = some true ∧ env.val[ov.val]? = some ssa_sym.sym.NONE)
    Es blk idx aliases

/-- **General `PrefixSound` construction** from `RowsAt`, `RawFlow`, and any entry-value filter
`keep` (reused by cut-start `src_must_facts` and post-barrier `src_must_facts_at`). -/
def prefixSound_of_rows_pred {X : CutCtx World}
    (rows : ∀ b, b < X.f.blocks.val.length → RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (rf : RawFlow X.f) (keep : Std.U32 → Prop) [DecidablePred keep] (Es : BeamcProofs.SsaSym.Env) :
    PrefixSound X.f (fun ov => if ov ≠ ssa_sym.sym.NONE ∧ keep ov then Es.val ov.val else none) := by
  let ev (ov : Std.U32) : Option FullVal :=
    if ov ≠ ssa_sym.sym.NONE ∧ keep ov then Es.val ov.val else none
  have hstep_prim_one : ∀ {blk idx : Nat} {b : BeamcCore.Opt.ssa.SsaBlock}
      {aliases : List (Std.U32 × Std.U32)} {σ : State World} {op : BeamcProofs.Spec.Prim}
      {args : List FullSsa.Operand} {dst : Std.U32},
      SmAtP X keep Es blk idx aliases →
      X.f.blocks.val[blk]? = some b →
      idx < b.instrs.val.length →
      σ.currentModule = X.m →
      σ.frame.point.pc = blockPc X.f X.base blk + idx →
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ →
      (∀ v ov, smResolve aliases v = ov → ov ≠ ssa_sym.sym.NONE →
        keep ov → ¬ RawId X.f ov → σ.frame.regs (slot X.entry v) = Es.val ov.val) →
      (∀ v ov, smResolve aliases v = ov → ov ≠ ssa_sym.sym.NONE →
        (RawId X.f v ↔ RawId X.f ov)) →
      (X.code.blocks X.m)[blockPc X.f X.base blk + idx]? =
        some (.prim ⟨op, args, [slot X.entry dst], none⟩) →
      (∀ vs exc proc tr, op.eval X.runtime X.m σ.process vs ≠ .failed exc proc tr) →
      SmAtP X keep Es blk (idx + 1) (aliases ++ [(dst, ssa_sym.sym.NONE)]) := by
    intro blk idx b aliases σ op args dst _ hb hlt hmod' hpc' hsafe' hregs' hraw' hcode hnf
    have hns : FullSsa.step X.runtime X.code σ ≠ .stuck := hsafe' 0 [] σ (.nil _)
    simp only [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execPrim] at hns ⊢
    cases hread : args.mapM (FullSsa.Operand.read σ.frame.regs) with
    | none => simp [hread] at hns
    | some vs =>
      cases heval : op.eval X.runtime X.m σ.process vs with
      | malformed => simp [hread, heval] at hns
      | failed exc proc tr => exact absurd heval (hnf vs exc proc tr)
      | values defs proc tr =>
        cases hbind : FullSsa.bindResults σ.frame.regs [slot X.entry dst] defs with
        | none => simp [hread, heval, hbind] at hns
        | some regs' =>
          have hstep : FullSsa.step X.runtime X.code σ =
              .next tr ({ σ with process := proc }.advance.withRegs regs') := by
            simp [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execPrim, hread, heval, hbind]
          have hreg_other : ∀ r, r ≠ slot X.entry dst → regs' r = σ.frame.regs r := by
            intro r hr
            unfold FullSsa.bindResults at hbind
            split at hbind
            · simp only [Option.some.injEq] at hbind
              cases defs with
              | nil => cases ‹1 = 0›
              | cons d ds =>
                cases ds with
                | nil =>
                  rw [← hbind]
                  simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
                    RegFile.write]
                  exact ite_eq_right hr.symm
                | cons _ _ => simp at ‹1 = _›
            · cases hbind
          refine ⟨{ σ with process := proc }.advance.withRegs regs', b, hb, by omega,
            hmod', by simp only [State.withRegs, State.advance, State.atPc, hpc']; omega, safeFrom_of_next hsafe' hstep, ?_, ?_⟩
          · intro v ov hr hne hkp hnr
            rw [smResolve_append_none] at hr
            split at hr
            · exact absurd hr.symm hne
            · rename_i hvd
              simp only [State.withRegs, State.advance]
              rw [hreg_other (slot X.entry v) (fun h => hvd (slot_injective X.entry h))]
              exact hregs' v ov hr hne hkp hnr
          · intro v ov hr hne
            rw [smResolve_append_none] at hr
            split at hr
            · exact absurd hr.symm hne
            · exact hraw' v ov hr hne
  have hstep_silent : ∀ {blk idx : Nat} {b : BeamcCore.Opt.ssa.SsaBlock}
      {aliases : List (Std.U32 × Std.U32)},
      SmAtP X keep Es blk idx aliases →
      X.f.blocks.val[blk]? = some b →
      idx < b.instrs.val.length →
      (∃ cost, (X.code.blocks X.m)[blockPc X.f X.base blk + idx]? = some (.control (.checkReductions cost))) ∨
      (∃ op args, (X.code.blocks X.m)[blockPc X.f X.base blk + idx]? = some (.prim ⟨op, args, [], none⟩) ∧
        ∀ proc vs exc proc' tr, op.eval X.runtime X.m proc vs ≠ .failed exc proc' tr) →
      SmAtP X keep Es blk (idx + 1) aliases := by
    intro blk idx b aliases hat hb hlt hform
    obtain ⟨σ, b', hb', -, hmod', hpc', hsafe', hregs', hraw'⟩ := hat
    rw [hb] at hb'; cases hb'
    have hns : FullSsa.step X.runtime X.code σ ≠ .stuck := hsafe' 0 [] σ (.nil _)
    rcases hform with ⟨cost, hcode⟩ | ⟨op, args, hcode, hnf⟩
    · have hstep : FullSsa.step X.runtime X.code σ =
          .next (σ.charge X.runtime cost).1 (σ.charge X.runtime cost).2.advance := by
        simp [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execTerm]
      refine ⟨(σ.charge X.runtime cost).2.advance, b, hb, by omega,
        by simp only [State.advance, State.atPc, State.charge]; exact hmod',
        by simp only [State.advance, State.atPc, State.charge]; rw [hpc']; omega,
        safeFrom_of_next hsafe' hstep,
        fun v ov hr hne hkp hnr => by
          simp only [State.advance, State.charge]
          exact hregs' v ov hr hne hkp hnr, hraw'⟩
    · simp only [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execPrim] at hns
      cases hread : args.mapM (FullSsa.Operand.read σ.frame.regs) with
      | none => simp [hread] at hns
      | some vs =>
        cases heval : op.eval X.runtime X.m σ.process vs with
        | malformed => simp [hread, heval] at hns
        | failed exc proc tr => exact absurd heval (hnf σ.process vs exc proc tr)
        | values defs proc tr =>
          cases hbind : FullSsa.bindResults σ.frame.regs [] defs with
          | none => simp [hread, heval, hbind] at hns
          | some regs' =>
            have hregs_eq : regs' = σ.frame.regs := by
              unfold FullSsa.bindResults at hbind
              split at hbind
              · cases defs with
                | nil => simp at hbind; exact hbind.symm
                | cons _ _ => simp at ‹0 = _›
              · cases hbind
            subst hregs_eq
            have hstep : FullSsa.step X.runtime X.code σ =
                .next tr ({ σ with process := proc }.advance.withRegs σ.frame.regs) := by
              simp [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execPrim, hread, heval, hbind]
            exact ⟨{ σ with process := proc }.advance.withRegs σ.frame.regs, b, hb, by omega,
              hmod', by simp only [State.withRegs, State.advance, State.atPc, hpc']; omega, safeFrom_of_next hsafe' hstep,
              fun v ov hr hne hkp hnr => by
                simp only [State.withRegs, State.advance]
                exact hregs' v ov hr hne hkp hnr, hraw'⟩
  let ps : PrefixSound X.f ev := {
    At := SmAtP X keep Es
    tupleGet := by
      intro blk idx b dst tuple tidx aliases ov hb hi hat hov
      have hblt : blk < X.f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
      have hilt : idx < b.instrs.val.length := (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨row, hcode, hins⟩ := rowsAt_instr (rows blk hblt) hb hi
      simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins
      cases hins
      obtain ⟨σ, b', hb', -, hmod', hpc', hsafe', hregs', hraw'⟩ := hat
      rw [hb] at hb'; cases hb'
      refine ⟨fun val hev => ?_, ?_⟩
      · simp only [ev] at hev
        split_ifs at hev with hcond
        obtain ⟨hne, hkp⟩ := hcond
        have hr_eq : smResolve aliases tuple = ov := by
          unfold smResolve
          cases hfind : aliases.reverse.find? (fun p => p.1 == tuple) with
          | none => simp only [hfind] at hov; exact hov.symm
          | some p => simp only [hfind] at hov; exact hov.symm
        have hnr_t : ¬ RawId X.f tuple :=
          rf.row b (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hi) (by intro d a x h; cases h)
            tuple (by simp [BeamcProofs.SsaSym.Ext.symOperands, instrOperands])
        have hnr : ¬ RawId X.f ov := fun h => hnr_t ((hraw' tuple ov hr_eq hne).mpr h)
        have hreg := hregs' tuple ov hr_eq hne hkp hnr
        have hns : FullSsa.step X.runtime X.code σ ≠ .stuck := hsafe' 0 [] σ (.nil _)
        simp only [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execPrim,
          List.mapM_cons, List.mapM_nil, FullSsa.Operand.read, operand, hreg, hev,
          Option.pure_def, Option.bind_some, Option.bind_eq_bind] at hns
        cases val with
        | tuple es =>
          have hge_eval : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process
              (BeamcProofs.Spec.Prim.tupleGet tidx.val) [.tuple es] =
              match es[tidx.val]? with | some v => .values [v] σ.process | none => .malformed := rfl
          rw [hge_eval] at hns
          cases hge : es[tidx.val]? with
          | none => simp only [hge] at hns; exact absurd rfl hns
          | some _ => exact ⟨es, rfl, (List.getElem?_eq_some_iff.mp hge).1⟩
        | int x | atom x | nil | bool x | floatBits x | matchCtx x | rawStacktrace x | i64 x | f64 x
        | cons _ _ | bitstring x | map x | fn _ _ | record _ _ | pid x | port x | ref x =>
          simp only [BeamcProofs.Spec.Prim.eval] at hns
          exact absurd rfl hns
      · exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs exc proc tr h => by
            cases vs with
            | nil =>
              have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process
                  (BeamcProofs.Spec.Prim.tupleGet tidx.val) [] = .malformed := rfl
              rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | cons v2 vs'' =>
                cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h
              | nil =>
                cases v1 with
                | tuple es =>
                  have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process
                      (BeamcProofs.Spec.Prim.tupleGet tidx.val) [.tuple es] =
                      match es[tidx.val]? with | some v => .values [v] σ.process | none => .malformed := rfl
                  rw [this] at h
                  cases hge : es[tidx.val]? <;> rw [hge] at h <;> cases h
                | _ =>
                  simp only [BeamcProofs.Spec.Prim.eval] at h
                  cases h)
    consHead := by
      intro blk idx b dst list aliases ov hb hi hat hov
      have hblt : blk < X.f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
      have hilt : idx < b.instrs.val.length := (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨row, hcode, hins⟩ := rowsAt_instr (rows blk hblt) hb hi
      simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins
      cases hins
      obtain ⟨σ, b', hb', -, hmod', hpc', hsafe', hregs', hraw'⟩ := hat
      rw [hb] at hb'; cases hb'
      refine ⟨fun val hev => ?_, ?_⟩
      · simp only [ev] at hev
        split_ifs at hev with hcond
        obtain ⟨hne, hkp⟩ := hcond
        have hr_eq : smResolve aliases list = ov := by
          unfold smResolve
          cases hfind : aliases.reverse.find? (fun p => p.1 == list) with
          | none => simp only [hfind] at hov; exact hov.symm
          | some p => simp only [hfind] at hov; exact hov.symm
        have hnr_l : ¬ RawId X.f list :=
          rf.row b (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hi) (by intro d a x h; cases h)
            list (by simp [BeamcProofs.SsaSym.Ext.symOperands, instrOperands])
        have hnr : ¬ RawId X.f ov := fun h => hnr_l ((hraw' list ov hr_eq hne).mpr h)
        have hreg := hregs' list ov hr_eq hne hkp hnr
        have hns : FullSsa.step X.runtime X.code σ ≠ .stuck := hsafe' 0 [] σ (.nil _)
        simp only [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execPrim,
          List.mapM_cons, List.mapM_nil, FullSsa.Operand.read, operand, hreg, hev,
          Option.pure_def, Option.bind_some, Option.bind_eq_bind] at hns
        cases val with
        | cons h t => exact ⟨h, t, rfl⟩
        | _ =>
          simp only [BeamcProofs.Spec.Prim.eval] at hns
          exact absurd rfl hns
      · exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs exc proc tr h => by
            cases vs with
            | nil =>
              have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process
                  BeamcProofs.Spec.Prim.consHead [] = .malformed := rfl
              rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | cons v2 vs'' =>
                cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h
              | nil =>
                cases v1 with
                | cons hd tl =>
                  have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process
                      BeamcProofs.Spec.Prim.consHead [.cons hd tl] = .values [hd] σ.process := rfl
                  rw [this] at h; cases h
                | _ =>
                  simp only [BeamcProofs.Spec.Prim.eval] at h
                  cases h)
    consTail := by
      intro blk idx b dst list aliases ov hb hi hat hov
      have hblt : blk < X.f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
      have hilt : idx < b.instrs.val.length := (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨row, hcode, hins⟩ := rowsAt_instr (rows blk hblt) hb hi
      simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins
      cases hins
      obtain ⟨σ, b', hb', -, hmod', hpc', hsafe', hregs', hraw'⟩ := hat
      rw [hb] at hb'; cases hb'
      refine ⟨fun val hev => ?_, ?_⟩
      · simp only [ev] at hev
        split_ifs at hev with hcond
        obtain ⟨hne, hkp⟩ := hcond
        have hr_eq : smResolve aliases list = ov := by
          unfold smResolve
          cases hfind : aliases.reverse.find? (fun p => p.1 == list) with
          | none => simp only [hfind] at hov; exact hov.symm
          | some p => simp only [hfind] at hov; exact hov.symm
        have hnr_l : ¬ RawId X.f list :=
          rf.row b (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hi) (by intro d a x h; cases h)
            list (by simp [BeamcProofs.SsaSym.Ext.symOperands, instrOperands])
        have hnr : ¬ RawId X.f ov := fun h => hnr_l ((hraw' list ov hr_eq hne).mpr h)
        have hreg := hregs' list ov hr_eq hne hkp hnr
        have hns : FullSsa.step X.runtime X.code σ ≠ .stuck := hsafe' 0 [] σ (.nil _)
        simp only [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execPrim,
          List.mapM_cons, List.mapM_nil, FullSsa.Operand.read, operand, hreg, hev,
          Option.pure_def, Option.bind_some, Option.bind_eq_bind] at hns
        cases val with
        | cons h t => exact ⟨h, t, rfl⟩
        | _ =>
          simp only [BeamcProofs.Spec.Prim.eval] at hns
          exact absurd rfl hns
      · exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs exc proc tr h => by
            cases vs with
            | nil =>
              have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process
                  BeamcProofs.Spec.Prim.consTail [] = .malformed := rfl
              rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | cons v2 vs'' =>
                cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h
              | nil =>
                cases v1 with
                | cons hd tl =>
                  have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process
                      BeamcProofs.Spec.Prim.consTail [.cons hd tl] = .values [tl] σ.process := rfl
                  rw [this] at h; cases h
                | _ =>
                  simp only [BeamcProofs.Spec.Prim.eval] at h
                  cases h)
    silent := by
      intro blk idx b si aliases hb hi hkind hat
      have hblt : blk < X.f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
      have hilt : idx < b.instrs.val.length := (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨row, hcode, hins⟩ := rowsAt_instr (rows blk hblt) hb hi
      cases si <;> simp only at hkind hins
      case RedsCheck cost =>
        cases hins; exact hstep_silent hat hb hilt (.inl ⟨cost.val, hcode⟩)
      case HeapCheck words =>
        simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins
        cases hins; exact hstep_silent hat hb hilt (.inr ⟨.gcSafepoint words.val, [], hcode,
          fun _ vs _ _ _ h => by
            cases vs <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h⟩)
      case Line _ =>
        simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins
        cases hins; exact hstep_silent hat hb hilt (.inr ⟨.discard, [.constant .nil], hcode,
          fun _ vs _ _ _ h => by
            cases vs with
            | nil => simp only [BeamcProofs.Spec.Prim.eval] at h; cases h
            | cons _ vs' => cases vs' <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h⟩)
    pureDef := by
      intro blk idx b si dst aliases hb hi hkind hat
      have hblt : blk < X.f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
      have hilt : idx < b.instrs.val.length := (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨row, hcode, hins⟩ := rowsAt_instr (rows blk hblt) hb hi
      obtain ⟨σ, b', hb', -, hmod', hpc', hsafe', hregs', hraw'⟩ := hat
      rw [hb] at hb'; cases hb'
      cases si <;> simp only at hkind hins
      case ConstSmall d n =>
        subst hkind
        have hrow_eq : ∃ v, row = .prim ⟨.move, [.constant v], [slot X.entry d], none⟩ := by
          simp only [instrExt, callEdge] at hins
          have h_def : instr X.f X.base X.entry (.ConstSmall d n) X.link = none ∨
              ∃ v, instr X.f X.base X.entry (.ConstSmall d n) X.link =
                some (.prim ⟨.move, [.constant v], [slot X.entry d], none⟩) := by
            unfold instr
            simp only [Bind.bind, Option.bind]
            split
            · exact .inl rfl
            · rename_i v _; exact .inr ⟨v, rfl⟩
          rcases h_def with hnone | ⟨v, hsome⟩
          · simp [hnone] at hins
          · simp [hsome, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins
            exact ⟨v, hins.symm⟩
        obtain ⟨v, hrow_v⟩ := hrow_eq; subst hrow_v
        exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs _ _ _ h => by
            cases vs with
            | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [] = .malformed := rfl; rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [v1] = .values [v1] σ.process := rfl; rw [this] at h; cases h
              | cons _ _ => cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h)
      case ConstAtom d a =>
        subst hkind; simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins; cases hins
        exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs _ _ _ h => by
            cases vs with
            | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [] = .malformed := rfl; rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [v1] = .values [v1] σ.process := rfl; rw [this] at h; cases h
              | cons _ _ => cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h)
      case ConstNil d =>
        subst hkind; simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins; cases hins
        exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs _ _ _ h => by
            cases vs with
            | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [] = .malformed := rfl; rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [v1] = .values [v1] σ.process := rfl; rw [this] at h; cases h
              | cons _ _ => cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h)
      case ConstFloatBits d bits =>
        subst hkind
        have hrow_eq : ∃ v, row = .prim ⟨.move, [.constant v], [slot X.entry d], none⟩ := by
          cases hi' : instr X.f X.base X.entry (.ConstFloatBits d bits) X.link with
          | none => simp only [instrExt, hi'] at hins; cases hins
          | some act =>
            rcases instr_floatBits_shape hi' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
              (simp only [instrExt, hi', primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins; exact ⟨_, (Option.some.inj hins).symm⟩)
        obtain ⟨v, hrow_v⟩ := hrow_eq; subst hrow_v
        exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs _ _ _ h => by
            cases vs with
            | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [] = .malformed := rfl; rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [v1] = .values [v1] σ.process := rfl; rw [this] at h; cases h
              | cons _ _ => cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h)
      case ConstLiteral d id =>
        subst hkind
        have hrow_eq : ∃ v, row = .prim ⟨.move, [.constant v], [slot X.entry d], none⟩ := by
          cases hi' : instr X.f X.base X.entry (.ConstLiteral d id) X.link with
          | none => simp only [instrExt, hi'] at hins; cases hins
          | some act =>
            obtain ⟨_, v, _, rfl⟩ := instr_literal_shape hi'
            simp only [instrExt, hi', primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins
            exact ⟨v, (Option.some.inj hins).symm⟩
        obtain ⟨v, hrow_v⟩ := hrow_eq; subst hrow_v
        exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs _ _ _ h => by
            cases vs with
            | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [] = .malformed := rfl; rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [v1] = .values [v1] σ.process := rfl; rw [this] at h; cases h
              | cons _ _ => cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h)
      case BoxI64 d src =>
        subst hkind; simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins; cases hins
        exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs _ _ _ h => by
            cases vs with
            | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .boxI64 [] = .malformed := rfl; rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | cons _ _ => cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h
              | nil =>
                cases v1 with
                | i64 x => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .boxI64 [.i64 x] = .values [.int x.toInt] σ.process := rfl; rw [this] at h; cases h
                | _ => simp only [BeamcProofs.Spec.Prim.eval] at h; cases h)
      case MakeTuple d args _ =>
        subst hkind; simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins; cases hins
        exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs _ _ _ h => by
            have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .makeTuple vs = .values [.tuple vs] σ.process := rfl
            rw [this] at h; cases h)
      case MakeCons d hd tl =>
        subst hkind; simp only [instrExt] at hins; cases hins
        have hns : FullSsa.step X.runtime X.code σ ≠ .stuck := hsafe' 0 [] σ (.nil _)
        simp only [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execExt,
          FullSsa.execExtPrimitive, List.mapM_cons, List.mapM_nil] at hns
        cases h1 : (operand X.entry hd).read σ.frame.regs with
        | none => simp [h1] at hns
        | some v1 =>
          cases h2 : (operand X.entry tl).read σ.frame.regs with
          | none => simp [h1, h2] at hns
          | some v2 =>
            have hregs'eq : FullSsa.bindResults σ.frame.regs [slot X.entry d] [.cons v1 v2] =
                some (σ.frame.regs.write (slot X.entry d) (.cons v1 v2)) := by
              simp [FullSsa.bindResults]
            have hstep : FullSsa.step X.runtime X.code σ =
                .next [] (σ.advance.withRegs (σ.frame.regs.write (slot X.entry d) (.cons v1 v2))) := by
              simp [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execExt,
                FullSsa.execExtPrimitive, h1, h2, FullSsa.ExtPrim.eval, hregs'eq]
              rfl
            refine ⟨σ.advance.withRegs (σ.frame.regs.write (slot X.entry d) (.cons v1 v2)),
              b, hb, by omega, hmod', by simp only [State.withRegs, State.advance, State.atPc, hpc']; omega,
              safeFrom_of_next hsafe' hstep, ?_, ?_⟩
            · intro v ov hr hne hkp hnr
              rw [smResolve_append_none] at hr
              split at hr
              · exact absurd hr.symm hne
              · rename_i hvd
                simp only [State.withRegs, State.advance, RegFile.write]
                rw [ite_eq_right (fun h => hvd (slot_injective X.entry h).symm)]
                exact hregs' v ov hr hne hkp hnr
            · intro v ov hr hne
              rw [smResolve_append_none] at hr
              split at hr
              · exact absurd hr.symm hne
              · exact hraw' v ov hr hne
    jump := by
      intro blk idx b target args nb aliases aliases' hb hge hterm hnb hlen hat ⟨added, hal_eq, hadd_len, hadd_all⟩
      have hblt : blk < X.f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
      obtain ⟨σ, b', hb', hle, hmod', hpc', hsafe', hregs', hraw'⟩ := hat
      rw [hb] at hb'; cases hb'
      have hidx_eq : idx = b.instrs.val.length := by omega
      subst hidx_eq
      obtain ⟨tail, hcode, htail⟩ := rowsAt_tail (rows blk hblt) hb
      simp only [termBlockExt, hterm, termExt, term, edge, hnb, hlen.symm, ite_true,
        Bind.bind, Option.bind, Option.pure_def, Option.map] at htail
      cases htail
      have hns : FullSsa.step X.runtime X.code σ ≠ .stuck := hsafe' 0 [] σ (.nil _)
      let eargs := (nb.params.val.zip args.val).map (fun (dst, arg) => (slot X.entry dst, operand X.entry arg))
      cases hm : eargs.mapM (fun (dst, op) => (op.read σ.frame.regs).map (dst, ·)) with
      | none =>
        exfalso
        exact hns (by
          simp only [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execTerm,
            FullSsa.execEdge]
          have hc : FullSsa.Operand.read σ.frame.regs (FullSsa.Operand.constant (FullVal.bool true)) =
              some (FullVal.bool true) := rfl
          rw [hc]
          simp only [ite_true]
          change (match eargs.mapM (fun (dst, op) => (op.read σ.frame.regs).map (dst, ·)) with
            | none => _ | some _ => _) = _
          rw [hm])
      | some vals =>
        let regs' := vals.foldl (fun r (dst, val) => r.write dst val) σ.frame.regs
        let tr_j := if blockPc X.f X.base target.val ≤ σ.frame.point.pc
          then (State.charge (σ.withRegs regs') X.runtime 1).1 else []
        let σ_j := (if blockPc X.f X.base target.val ≤ σ.frame.point.pc
          then (State.charge (σ.withRegs regs') X.runtime 1).2 else σ.withRegs regs').atPc (blockPc X.f X.base target.val)
        have hstep : FullSsa.step X.runtime X.code σ = .next tr_j σ_j := by
          simp only [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execTerm,
            FullSsa.execEdge]
          have hc : FullSsa.Operand.read σ.frame.regs (FullSsa.Operand.constant (FullVal.bool true)) =
              some (FullVal.bool true) := rfl
          rw [hc]
          simp only [ite_true]
          change (match eargs.mapM (fun (dst, op) => (op.read σ.frame.regs).map (dst, ·)) with
            | none => _ | some _ => _) = _
          rw [hm]
          simp only [jump, regs', tr_j, σ_j, State.withRegs]
          by_cases hbe : blockPc X.f X.base target.val ≤ σ.frame.point.pc <;>
            simp only [hbe, ite_true, ite_false]
        have hfa : List.Forall₂ (fun (p : Std.U32 × Std.U32) (q : Nat × FullVal) =>
            q.1 = slot X.entry p.1 ∧ σ.frame.regs (slot X.entry p.2) = some q.2)
            (nb.params.val.zip args.val) vals := by
          have := List.mapM_eq_some_iff_forall₂.mp hm
          exact (List.forall₂_map_left_iff.mp this).imp fun _ _ h => by
            simp only [Option.map_eq_some_iff, FullSsa.Operand.read, operand] at h
            obtain ⟨v, hv, hq⟩ := h
            subst hq
            exact ⟨rfl, by simpa using hv⟩
        have hadd_f2 : List.Forall₂ (fun (p : Std.U32 × Std.U32) (a : Std.U32 × Std.U32) =>
            a.1 = p.1 ∧ a.2 = smResolve aliases p.2) (nb.params.val.zip args.val) added := by
          refine List.forall₂_iff_get.mpr ⟨by simp [hadd_len, hlen], fun j hj1 hj2 => ?_⟩
          have hj : j < nb.params.val.length := by simpa [hadd_len] using hj2
          obtain ⟨pk, av, hpk, hav, hadd⟩ := hadd_all j hj
          have h1 : (nb.params.val.zip args.val)[j] = (pk, av) := by
            simp only [List.getElem_zip]
            have hpk' : nb.params.val[j] = pk := by
              rw [List.getElem?_eq_getElem hj] at hpk; exact Option.some.inj hpk
            have hav' : args.val[j] = av := by
              rw [List.getElem?_eq_getElem (by omega)] at hav; exact Option.some.inj hav
            exact Prod.ext hpk' hav'
          have hadd' : added[j] = (pk, smResolve aliases av) := by
            rw [List.getElem?_eq_getElem hj2] at hadd; exact Option.some.inj hadd
          simp [h1, hadd']
        have hregs_after := fun w => foldl_write_regs (w := w) hfa
        refine ⟨σ_j,
          nb, hnb, Nat.zero_le _,
          by dsimp only [σ_j]; split_ifs <;> (simp [State.atPc, State.charge, State.withRegs]; exact hmod'),
          by simp [σ_j, State.atPc],
          safeFrom_of_next hsafe' hstep, ?_, ?_⟩
        · intro w ov hr hne hkp hnr
          subst hal_eq
          have hσ_j_regs : σ_j.frame.regs = regs' := by
            dsimp only [σ_j]; split_ifs <;> simp [State.atPc, State.charge, State.withRegs]
          rw [hσ_j_regs]
          rw [show regs' (slot X.entry w) = _ from hregs_after w]
          cases hf : (nb.params.val.zip args.val).reverse.find? (fun p => p.1 == w) with
          | none =>
            have hfa_none : added.reverse.find? (fun p => p.1 == w) = none := by
              rw [List.find?_eq_none] at hf ⊢
              intro a ha
              have ha' := List.mem_reverse.mp ha
              have hmem_ex : ∀ {zs : List (Std.U32 × Std.U32)} {ad : List (Std.U32 × Std.U32)},
                  List.Forall₂ (fun (p : Std.U32 × Std.U32) (b : Std.U32 × Std.U32) =>
                    b.1 = p.1 ∧ b.2 = smResolve aliases p.2) zs ad →
                  a ∈ ad → ∃ p ∈ zs, a.1 = p.1 ∧ a.2 = smResolve aliases p.2 := by
                intro zs ad hrel ham
                induction hrel with
                | nil => cases ham
                | cons h0 _ ih =>
                  rcases List.mem_cons.mp ham with rfl | hrest
                  · exact ⟨_, List.mem_cons_self, h0.1, h0.2⟩
                  · obtain ⟨p, hp, h1, h2⟩ := ih hrest
                    exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩
              obtain ⟨p, hp, h1, -⟩ := hmem_ex hadd_f2 ha'
              rw [h1]; exact hf p (List.mem_reverse.mpr hp)
            rw [smResolve_append_find_none hfa_none] at hr
            exact hregs' w ov hr hne hkp hnr
          | some p =>
            obtain ⟨pk, av⟩ := p
            have hpk_w : pk = w := by
              have := List.find?_some hf; exact eq_of_beq this
            subst hpk_w
            have hfa_some : added.reverse.find? (fun p => p.1 == pk) = some (pk, smResolve aliases av) := by
              have hrev := forall₂_rev hadd_f2
              have hfind_ex : ∀ {zs ad : List (Std.U32 × Std.U32)},
                  List.Forall₂ (fun (p : Std.U32 × Std.U32) (b : Std.U32 × Std.U32) =>
                    b.1 = p.1 ∧ b.2 = smResolve aliases p.2) zs ad →
                  zs.find? (fun p => p.1 == pk) = some (pk, av) →
                  ad.find? (fun p => p.1 == pk) = some (pk, smResolve aliases av) := by
                intro zs ad hrel hfs
                induction hrel with
                | nil => cases hfs
                | cons h0 _ ih =>
                  simp only [List.find?_cons] at hfs ⊢
                  rw [h0.1]
                  cases hb : _ == pk <;> simp [hb] at hfs ⊢
                  · exact ih hfs
                  · cases hfs; exact Prod.ext h0.1 h0.2
              exact hfind_ex hrev hf
            rw [smResolve_append_find_some hfa_some] at hr
            exact hregs' av ov hr hne hkp hnr
        · intro w ov hr hne
          subst hal_eq
          cases hf : (nb.params.val.zip args.val).reverse.find? (fun p => p.1 == w) with
          | none =>
            have hfa_none : added.reverse.find? (fun p => p.1 == w) = none := by
              rw [List.find?_eq_none] at hf ⊢
              intro a ha
              have ha' := List.mem_reverse.mp ha
              have hmem_ex : ∀ {zs ad : List (Std.U32 × Std.U32)},
                  List.Forall₂ (fun (p : Std.U32 × Std.U32) (b : Std.U32 × Std.U32) =>
                    b.1 = p.1 ∧ b.2 = smResolve aliases p.2) zs ad →
                  a ∈ ad → ∃ p ∈ zs, a.1 = p.1 ∧ a.2 = smResolve aliases p.2 := by
                intro zs ad hrel ham
                induction hrel with
                | nil => cases ham
                | cons h0 _ ih =>
                  rcases List.mem_cons.mp ham with rfl | hrest
                  · exact ⟨_, List.mem_cons_self, h0.1, h0.2⟩
                  · obtain ⟨p, hp, h1, h2⟩ := ih hrest
                    exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩
              obtain ⟨p, hp, h1, -⟩ := hmem_ex hadd_f2 ha'
              rw [h1]; exact hf p (List.mem_reverse.mpr hp)
            rw [smResolve_append_find_none hfa_none] at hr
            exact hraw' w ov hr hne
          | some p =>
            obtain ⟨pk, av⟩ := p
            have hpk_w : pk = w := by
              have := List.find?_some hf; exact eq_of_beq this
            subst hpk_w
            have hfa_some : added.reverse.find? (fun p => p.1 == pk) = some (pk, smResolve aliases av) := by
              have hrev := forall₂_rev hadd_f2
              have hfind_ex : ∀ {zs ad : List (Std.U32 × Std.U32)},
                  List.Forall₂ (fun (p : Std.U32 × Std.U32) (b : Std.U32 × Std.U32) =>
                    b.1 = p.1 ∧ b.2 = smResolve aliases p.2) zs ad →
                  zs.find? (fun p => p.1 == pk) = some (pk, av) →
                  ad.find? (fun p => p.1 == pk) = some (pk, smResolve aliases av) := by
                intro zs ad hrel hfs
                induction hrel with
                | nil => cases hfs
                | cons h0 _ ih =>
                  simp only [List.find?_cons] at hfs ⊢
                  rw [h0.1]
                  cases hb : _ == pk <;> simp [hb] at hfs ⊢
                  · exact ih hfs
                  · cases hfs; exact Prod.ext h0.1 h0.2
              exact hfind_ex hrev hf
            rw [smResolve_append_find_some hfa_some] at hr
            have hm_zip : (pk, av) ∈ nb.params.val.zip args.val :=
              List.mem_reverse.mp (List.mem_of_find?_eq_some hf)
            obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem hm_zip
            simp only [List.getElem_zip] at hq_eq
            have hq_p : q < nb.params.val.length := by simp at hq_lt; omega
            have hq_a : q < args.val.length := by simp at hq_lt; omega
            have hpq : nb.params.val[q]? = some pk := by
              rw [List.getElem?_eq_getElem hq_p]
              exact congrArg some (congrArg Prod.fst hq_eq)
            have haq : args.val[q]? = some av := by
              rw [List.getElem?_eq_getElem hq_a]
              exact congrArg some (congrArg Prod.snd hq_eq)
            have hiff := rf.edge b (List.mem_of_getElem? hb) target args.val nb
              (by rw [hterm]; exact ⟨rfl, rfl⟩) hnb q av pk haq hpq
            exact hiff.symm.trans (hraw' av ov hr hne)
  }
  exact ps

/-- Cut-start specialization of `prefixSound_of_rows_pred`. -/
def prefixSound_of_rows {X : CutCtx World}
    (rows : ∀ b, b < X.f.blocks.val.length → RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (rf : RawFlow X.f) (rd : alloc.vec.Vec Bool) (env : alloc.vec.Vec Std.U32) (Es : BeamcProofs.SsaSym.Env) :
    PrefixSound X.f (fun ov =>
      if ov ≠ ssa_sym.sym.NONE ∧ rd.val[ov.val]? = some true ∧
         env.val[ov.val]? = some ssa_sym.sym.NONE
      then Es.val ov.val
      else none) :=
  prefixSound_of_rows_pred rows rf
    (fun ov => rd.val[ov.val]? = some true ∧ env.val[ov.val]? = some ssa_sym.sym.NONE) Es

/-- **General soundness of `src_must_facts`** from `SafeFrom`, `RowsAt`, `RawFlow`, and `StartRun`:
no new TCB and no new premise at `Top/CutFollowedProg.lean`. -/
theorem smSound_of_rows {X : CutCtx World} {c : Nat}
    (rows : ∀ b, b < X.f.blocks.val.length → RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (rf : RawFlow X.f)
    (mean : ∀ d (hd : d < X.cert.contracts.val.length), ∀ x ∈ (X.cert.contracts.val[d]).mach_locs.val,
      BeamcProofs.CertCheck.StartWords.SimpleMean x.2)
    (facts : ∀ d (hd : d < X.cert.cut.inv.val.length), (X.cert.cut.inv.val[d]).facts.val = [])
    (typed : ∀ d (hd : d < X.cert.contracts.val.length), ∀ v,
      BeamcProofs.CertCheck.StartCoh.Named (X.cert.contracts.val[d]).mach_locs.val v →
        ∃ t, X.f.val_types.val[v]? = some t)
    (named : ∀ d (hd : d < X.cert.contracts.val.length), ∀ v,
      BeamcProofs.CertCheck.StartCoh.Named (X.cert.contracts.val[d]).mach_locs.val v →
        v ≠ ssa_sym.sym.NONE.val) :
    SmSound X c := by
  intro σs hmod hpc hsafe ci ar0 w0 w1 ar3 ar4 st stM env rd lits Es hci hsr hno3 hpre henv hsmust
  subst hci
  let ev (ov : Std.U32) : Option FullVal :=
    if ov ≠ ssa_sym.sym.NONE ∧ rd.val[ov.val]? = some true ∧
       env.val[ov.val]? = some ssa_sym.sym.NONE
    then Es.val ov.val
    else none
  let ps : PrefixSound X.f ev := prefixSound_of_rows rows rf rd env Es
  -- Handle out-of-range cut block without needing `b0`
  by_cases hcb_in : ∀ hci : ci.val < X.cert.cut.cuts.val.length,
      X.cert.cut.cuts.val[ci.val].2.val < X.f.blocks.val.length
  swap
  · push Not at hcb_in
    obtain ⟨hci, hge⟩ := hcb_in
    unfold BeamcProofs.CertCheck.SrcMustFacts.srcMustStep at hsmust
    have hci_u : ci < alloc.vec.Vec.len X.cert.cut.cuts := by
      change ci.val < X.cert.cut.cuts.val.length; exact hci
    rw [if_pos hci_u] at hsmust
    rw [BeamcProofs.Ssa.bind_eq_ok] at hsmust; obtain ⟨⟨_, i4⟩, hi4, hsmust⟩ := hsmust
    obtain ⟨_, heq4⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi4
    change (do let i5 ← lift (UScalar.cast .Usize i4); certcheck_mach.path_check.src_must_facts ar4 X.f st i5) = ok stM at hsmust
    rw [BeamcProofs.Ssa.bind_eq_ok] at hsmust; obtain ⟨i5, hi5, hsmust⟩ := hsmust
    have hi5_val : i5.val = X.cert.cut.cuts.val[ci.val].2.val := by
      have := Result.ok_injective hi5; subst this
      rw [BeamcProofs.Ssa.cast_usize i4]
      exact congrArg (fun p => p.2.val) heq4
    unfold certcheck_mach.path_check.src_must_facts at hsmust
    unfold certcheck_mach.path_check.src_must_facts_at at hsmust
    rw [BeamcProofs.Ssa.bind_eq_ok] at hsmust; obtain ⟨sEmpty, -, hsmust⟩ := hsmust
    unfold certcheck_mach.path_check.src_must_facts_at_in at hsmust
    unfold certcheck_mach.path_check.src_must_facts_at_in_loop0 at hsmust
    have hblk_ge : ¬ (i5 < alloc.vec.Vec.len X.f.blocks) := by
      intro hlt; have : i5.val < X.f.blocks.val.length := hlt; omega
    have hst_eq : stM = st := by
      refine BeamcProofs.Opt.Escape.loop_success
        (fun (x : certcheck_mach.MState × Std.Usize × Std.Usize ×
            alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize × Std.Usize × Bool) =>
          certcheck_mach.path_check.src_must_facts_at_in_loop0.body ar4 X.f false sEmpty x.1 x.2.1 x.2.2.1 x.2.2.2.1
            x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
        (fun x => x.1 = st ∧ x.2.1 = i5)
        (fun r => r = st)
        ?_ ?_ (st, i5, 0#usize, alloc.vec.Vec.new _, 0#usize, 0#usize, false) stM
        ⟨rfl, rfl⟩ hsmust
      · rintro ⟨s1, b1, i1, al1, sp1, jp1, d1⟩ ⟨s2, b2, i2, al2, sp2, jp2, d2⟩ ⟨rfl, rfl⟩ step
        unfold certcheck_mach.path_check.src_must_facts_at_in_loop0.body at step
        dsimp only at step
        cases d1
        · simp only [Bool.false_eq_true, ite_false] at step
          by_cases hsp : sp1 < 256#usize
          · by_cases hjp : jp1 < 64#usize
            · simp [hsp, hjp, hblk_ge] at step
            · simp [hsp, hjp] at step
          · simp [hsp] at step
        · simp only [ite_true] at step
          cases Result.ok_injective step
      · rintro ⟨s1, b1, i1, al1, sp1, jp1, d1⟩ r ⟨rfl, rfl⟩ done
        unfold certcheck_mach.path_check.src_must_facts_at_in_loop0.body at done
        dsimp only at done
        cases d1
        · simp only [Bool.false_eq_true, ite_false] at done
          by_cases hsp : sp1 < 256#usize
          · by_cases hjp : jp1 < 64#usize
            · simp [hsp, hjp, hblk_ge] at done
              exact done.symm
            · simp [hsp, hjp] at done
              exact done.symm
          · simp [hsp] at done
            exact done.symm
        · simp only [ite_true] at done
          exact (ControlFlow.done.inj (Result.ok_injective done)).symm
    subst hst_eq
    exact ⟨BeamcProofs.CertCheck.SrcMustFacts.TagsSound.init _ _ _,
      BeamcProofs.CertCheck.SrcMustFacts.SizesSound.init _ _ _⟩
  -- Initial `SmAt` at `(cutBlock X ci.val, 0)` with `aliases = []`
  have hat0 : ∀ hci : ci.val < X.cert.cut.cuts.val.length,
      ps.At (X.cert.cut.cuts.val[ci.val].2.val) 0 [] := by
    intro hci
    have hcb : cutBlock X ci.val = X.cert.cut.cuts.val[ci.val].2.val := by
      simp [cutBlock, hci]
    have hblt0 : cutBlock X ci.val < X.f.blocks.val.length := by rw [hcb]; exact hcb_in hci
    rw [← hcb]
    have hpc0 : σs.frame.point.pc = blockPc X.f X.base (cutBlock X ci.val) + 0 := by simpa using hpc
    refine ⟨σs, X.f.blocks.val[cutBlock X ci.val], List.getElem?_eq_getElem hblt0, Nat.zero_le _, hmod, hpc0, hsafe, ?_, fun v ov hr _ => by
      simp [smResolve] at hr; subst hr; rfl⟩
    intro v ov hr hne hkp hnr
    obtain ⟨hrd, henv'⟩ := hkp
    simp only [smResolve, List.reverse_nil, List.find?_nil] at hr
    subst hr
    let ps0 : certcheck_mach.path_check.P :=
      { env := env, readable := rd, lits := lits, lit_at := alloc.vec.Vec.new _,
        lits_ep := alloc.vec.Vec.new _, bars := alloc.vec.Vec.new _,
        next_bar := 0#usize, next_pair := 0#usize, next_dec := 0#usize,
        step := 0#u32, epoch := 0#u32, bifs := alloc.vec.Vec.new _,
        mem := alloc.vec.Vec.new _, heap := ssa_sym.sym.NONE, heap0 := ssa_sym.sym.NONE,
        room := 0#i64, bar_res := alloc.vec.Vec.new _, decided := alloc.vec.Vec.new _,
        term_res := alloc.vec.Vec.new _, gc_epochs := alloc.vec.Vec.new _,
        stack_lo := 0#i64, stack_hi := 0#i64,
        alive := alloc.vec.Vec.new _, moved := alloc.vec.Vec.new _,
        past := alloc.vec.Vec.new _, seed := alloc.vec.Vec.new _ }
    have henv0 := (henv ps0 rfl rfl).2.1 v
    have h1 : (envOf ps0)[v.val]? = some BeamcProofs.SsaSym.NONE := by
      simp only [envOf, ps0, List.getElem?_map, henv', Option.map_some]
      simp [BeamcProofs.SsaSym.NONE, ssa_sym.sym.NONE, core.num.U32.MAX, Std.U32.rMax]
    have h2 : ps0.readable.val[v.val]? = some true := hrd
    exact ((henv0 h1 h2).1 hnr).symm
  -- Run `srcMustStep_sound` on `ev`
  have ⟨ht_ev, hz_ev⟩ := srcMustStep_sound ps hat0 hsmust
  -- Upgrade `ev` back to `fun ov => Es.val ov.val` using `StartWords` + `mark_readable_marks` + `StartRun`
  have hupgrade : ∀ (w ov : Std.U32),
      w ∈ st.terms.val → ar4.nodes.val[w.val]? = some (.Val ov) →
      ov ≠ ssa_sym.sym.NONE → st.raw.val[ov.val]? ≠ some true →
      ev ov = Es.val ov.val := by
    intro w ov hwm hnode hne _
    have hsr' := hsr
    obtain ⟨hc_lt, _, _, _, _, _, _, _, _, _, _, v14, _, _,
      _, _, _, _, _, _, _, _, _, henv_res, hv14_res, hmr_res, _⟩ := hsr'
    have hsw := (BeamcProofs.CertCheck.StartWords.startRun_words hc_lt (mean ci.val hc_lt)
      (fun hi => facts ci.val hi) hsr).1
    obtain ⟨l, lane, u, hmem_loc, hty_u, har3_node⟩ := hsw.terms w hwm
    have hov_eq : u = ov := by
      have hsub := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre (har3_node hno3)
      rw [hnode] at hsub; cases hsub; rfl
    subst hov_eq
    have hu_lt : u.val < X.f.val_types.val.length := (List.getElem?_eq_some_iff.mp hty_u).1
    have hlen_v14 : v14.val.length = X.f.val_types.val.length := by
      rw [BeamcProofs.CertCheck.SegprodGcStub.resize_new_false hv14_res, List.length_replicate]; rfl
    have hrd_u : rd.val[u.val]? = some true :=
      BeamcProofs.CertCheck.StartReadsOf.mark_readable_marks (mean ci.val hc_lt) hlen_v14
        hmr_res l lane u hmem_loc hu_lt hne
    have henv_u : env.val[u.val]? = some ssa_sym.sym.NONE := by
      have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
        (alloc.vec.Vec.len X.f.val_types) ssa_sym.sym.NONE rfl
      rw [henv_res] at spec
      have content : env.val = List.replicate X.f.val_types.val.length ssa_sym.sym.NONE := by
        simpa [List.resize] using (WP.spec_ok env).mp spec
      rw [content, List.getElem?_replicate, ite_eq_left hu_lt]
    simp [ev, hne, hrd_u, henv_u]
    intro h; exact absurd (UScalar.eq_of_val_eq h) hne
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · rcases ht_ev e he with h | ⟨hm, ov, hn, hne, hnr, hf⟩
    · exact .inl h
    · exact .inr ⟨hm, ov, hn, hne, hnr, fun v hv => hf v (by rw [hupgrade e.1 ov hm hn hne hnr]; exact hv)⟩
  · rcases hz_ev e he with h | ⟨hm, ov, hn, hne, hnr, hf⟩
    · exact .inl h
    · exact .inr ⟨hm, ov, hn, hne, hnr, fun v hv => hf v (by rw [hupgrade e.1 ov hm hn hne hnr]; exact hv)⟩

end SmSoundProof

end BeamcProofs.CertCheck.CutWalk

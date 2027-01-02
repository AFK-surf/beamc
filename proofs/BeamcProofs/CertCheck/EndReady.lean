import BeamcProofs.CertCheck.BarrierReady
import BeamcProofs.CertCheck.GcClose
import BeamcProofs.CertCheck.EndLocs
import BeamcProofs.CertCheck.SrcOff

/-!
# Both sides come to a path's end (DEAD-NO-TRAP, and the exits of SRC-MOVE; LV)

`barrier_ready` brings the source to the row a target barrier is paired with. This file is the same for the
path's last step, the walk's `End` event:

* `src_walk_end`: what an accepted path's src walk returns goes with the segment end its target walk stops at
  (`EndPairs`: `exit_ok` for an exit, `raise_ok` for a raise, a cut's `Edge` for an edge), and at a raise what
  `csr_raise_ok` accepted (`RaiseCsr`);
* `walk_to_end`: from a sync point with every pair consumed the src walk runs silently (`Sil`) to the
  terminator that exits;
* `ok_at_end`: the run invariant `Ok` there. The last epoch is still open, so its literals are those the target
  walk holds (`litsAt_open`);
* `end_ready`: so the source runs, with no observable event, to that terminator;
* `no_unreachable`: at the segment end `Unreachable` the source would be stuck at its own `Unreachable`, which
  `SafeFrom` excludes: the target walk of a running activation never stops there.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts CohAtP AliveIn)
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.CertCheck.PathRank (path_loop0_k bne_false)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.Ssa (vidx_ok)
open BeamcProofs.SsaSym (Env EnvTyped valLane NONE)
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (absArena Log ResVia Quiet src_row_pair src_row_taken_ne_next src_row_not_left
  src_taken_cursors src_term_edge src_term_pair src_term_left src_term_exit)
open BeamcProofs.Spec FullMachine

variable {World : Type}

local macro "isplit " h:ident : tactic =>
  `(tactic| (rw [ite_eq_iff] at $h:ident; rcases $h:ident with ⟨_, $h:ident⟩ | ⟨_, $h:ident⟩))

local syntax "pb " ident (" as " rcasesPat)? (" with " ident)? : tactic

macro_rules
  | `(tactic| pb $h:ident as $p:rcasesPat with $e:ident) =>
    `(tactic| (obtain ⟨$p, $e:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident
               try (first | change (ite _ _ _) = _ at $h:ident | change (Std.bind _ _) = _ at $h:ident)))
  | `(tactic| pb $h:ident as $p:rcasesPat) =>
    `(tactic| (obtain ⟨$p, _, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident
               try (first | change (ite _ _ _) = _ at $h:ident | change (Std.bind _ _) = _ at $h:ident)))
  | `(tactic| pb $h:ident with $e:ident) =>
    `(tactic| (obtain ⟨_, $e:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident
               try (first | change (ite _ _ _) = _ at $h:ident | change (Std.bind _ _) = _ at $h:ident)))
  | `(tactic| pb $h:ident) =>
    `(tactic| (obtain ⟨_, _, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident
               try (first | change (ite _ _ _) = _ at $h:ident | change (Std.bind _ _) = _ at $h:ident)))

/-! ## The two walks' ends go together -/

/-- **The target walk of path `pi` stops at the segment end `e`**, in the arena `arE` and machine state `stE`. -/
def TgtEndAt (X : CutCtx World) (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (e : opt_verify.seg.SegEnd) (arE : BeamcCore.Opt.ssa_sym.sym.Arena) (stE : certcheck_mach.MState) : Prop :=
  ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hs : ci.val < X.segs.val.length),
∃ w1 ar3 st stM env rd lits ar4 br bf tr sp ar4s st2s ps0 al smf0 n curE stp psE qE,
    StartRun X.f X.cert X.abi X.bifs ci.val ar0 w0 w1 ar3 st env rd lits ∧
    AliveRun X.f X.cert X.abi ci.val ar0 al ∧
    certcheck_mach.path_check.paired_results ar3 X.f X.cert.cut.paths.val[pi.val]
      X.cert.paths.val[pi.val] (alloc.vec.Vec.deref rd) = ok (some br, ar4) ∧
    certcheck_mach.path_check.term_results ar4 X.f (alloc.vec.Vec.deref br) = ok tr ∧
    BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 X.f X.cert ci st = ok stM ∧
    alloc.slice.Slice.to_vec (BuiltinClone (Std.U32 × Std.U32 × Std.Usize)) X.bifs = ok bf ∧
    certcheck_mach.path_check.src_projs X.f X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] = ok sp ∧
    certcheck_mach.path_check.apply_src_projs ar4 stM { startP env rd lits bf br tr al X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp } ssa_sym.sym.NONE = ok (ar4s, st2s, ps0) ∧
    certcheck_mach.path_check.smf_cur_init ar4s X.f st2s (startBlkOf X.cert ci)
      X.cert.cut.paths.val[pi.val] = ok smf0 ∧
    WalkRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
      { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
      (ar4s, st2s, { step := 0#u32, choice := 0#u32 },
        certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
      ps0 (smf0, w1) n
      (arE, stE, curE, .End stp e, false) psE qE

/-- **The segment end the target walk of path `pi` stops at.** -/
def TgtEnd (X : CutCtx World) (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (e : opt_verify.seg.SegEnd) : Prop :=
  ∃ arE stE, TgtEndAt X pi ci ar0 w0 e arE stE

/-- **The state the end checks read**: the target walk's last `(arE, stE)` once `path` has read the heap register and
the bump's words, as `SrcStart` does. -/
def EndSt (X : CutCtx World) (arE : BeamcCore.Opt.ssa_sym.sym.Arena) (stE : certcheck_mach.MState)
    (ar6 : BeamcCore.Opt.ssa_sym.sym.Arena) (st6 : certcheck_mach.MState) : Prop :=
  ∃ st4 heap st5 heap0 room,
    (if X.abi.heap_reg = ssa_sym.sym.NONE then Result.ok (arE, stE, ssa_sym.sym.NONE)
      else do
        let (i8, ar8, st5) ← certcheck_mach.reg_get arE stE X.abi.heap_reg
        Result.ok (ar8, st5, i8)) = Result.ok (ar6, st4, heap) ∧
    (if X.abi.heap_reg = ssa_sym.sym.NONE then Result.ok (st4, ssa_sym.sym.NONE)
      else do
        let i7 ← if st4.room <= 0#i64 then Result.ok ssa_sym.sym.NONE else Result.ok st4.heap0
        Result.ok (st4, i7)) = Result.ok (st5, heap0) ∧
    (if heap0 = ssa_sym.sym.NONE then Result.ok (st5, 0#i64) else Result.ok (st5, st5.room)) =
      Result.ok (st6, (room : Std.I64))

/-- **An exit's callee-saved registers**: the check that each holds its entry leaf (`csr_exit_ok`), at the target
walk's last state. For the callee's contract at its return (`RetMach.ret_into`'s `back`). -/
def ExitCsr (X : CutCtx World) (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (e : opt_verify.seg.SegEnd) (ts : ssa_sym.ssa.TermSym) : Prop :=
  ∃ arT stT ar6 st6 arC ar7 st7, TgtEndAt X pi ci ar0 w0 e arT stT ∧ EndSt X arT stT ar6 st6 ∧ Fr ar6 arC ∧
    certcheck_mach.path_check.csr_exit_ok arC st6 ts = ok (opt_verify.VALID, ar7, st7) ∧ EndFacts X.f X.linked ar7

/-- **A cut's end, checked** (rule 11): the segment end's block is the cut `ec`, whose source block `t` the src walk's
edge goes to; `v16` binds `t`'s parameters to the edge's arguments, and every location of the cut's contract holds its
meaning (`EndLocs`), read at the target walk's last state. For the contract at the next cut (`CutContract`). -/
def EdgeCheck (X : CutCtx World) (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (e : opt_verify.seg.SegEnd) (arE : BeamcCore.Opt.ssa_sym.sym.Arena) (psE : certcheck_mach.path_check.P)
    (t : Std.U32) (a : alloc.vec.Vec Std.U32) : Prop :=
  ∃ block args ec sb v16 ek arT stT ar6 st6 arF,
    e = .Edge block args ∧
    opt_verify.cut.find_cut (alloc.vec.Vec.deref X.cert.cut.cuts) block = ok ec ∧ ec ≠ ssa_sym.sym.NONE ∧
    (∃ hpc : pi.val < X.cert.cut.paths.val.length, (X.cert.cut.paths.val[pi.val]).«end» = .Block t) ∧
    (∃ he : ec.val < X.cert.cut.cuts.val.length, (X.cert.cut.cuts.val[ec.val]).2 = t) ∧
    X.f.blocks.val[t.val]? = some sb ∧ sb.params.val.length = a.val.length ∧
    certcheck_mach.path_check.path_loop4 psE.env a sb.params 0#usize = ok v16 ∧
    X.cert.contracts.val[ec.val]? = some ek ∧
    TgtEndAt X pi ci ar0 w0 e arT stT ∧ EndSt X arT stT ar6 st6 ∧ Fr ar6 arE ∧
    (∃ wd, BeamcProofs.CertCheck.EndLocs.EndLocs X.f { psE with env := v16 } wd ek.mach_locs.val arE st6 arF) ∧
    EndFacts X.f X.linked arF

/-- **A raise's callee-saved registers**: where the src walk ends in the raise `(cl, r)`, the arena `ar` the raise's
words were compared in (`raise_ok`) and the check that each register's home holds its entry leaf there
(`csr_raise_ok`), at the target walk's last state. For the registers the propagation code hands the caller
(`RaiseHomes.homes_end`). -/
def RaiseCsr (X : CutCtx World) (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (e : opt_verify.seg.SegEnd) (arE : BeamcCore.Opt.ssa_sym.sym.Arena) (psE : certcheck_mach.path_check.P)
    (wE cl : Std.U64) (r : Std.U32) : Prop :=
  ∃ arT stT ar6 st6 ar w, TgtEndAt X pi ci ar0 w0 e arT stT ∧ EndSt X arT stT ar6 st6 ∧
    certcheck_mach.path_check.raise_ok arE psE cl r e wE = ok (opt_verify.VALID, ar, w) ∧
    certcheck_mach.path_check.csr_raise_ok ar st6 = ok opt_verify.VALID

/-- **`path`'s last check**: what the src walk returned, against the segment end. The arena an exit's words were
compared in has the facts of the path's last one (`EndFacts`). -/
def EndPairs (f : BeamcCore.Opt.ssa.SsaFunction) (S : Nat → Prop) (arE : BeamcCore.Opt.ssa_sym.sym.Arena)
    (psE : certcheck_mach.path_check.P) (wE : Std.U64) (e : opt_verify.seg.SegEnd) :
    certcheck_mach.path_check.SrcOut → Prop
  | .Edge _ _ => ∃ b a, e = .Edge b a
  | .Exit t => ∃ ar w, certcheck_mach.path_check.exit_ok arE psE t e wE = ok (opt_verify.VALID, ar, w) ∧
      EndFacts f S ar
  | .Raise c r => ∃ ar w, certcheck_mach.path_check.raise_ok arE psE c r e wE = ok (opt_verify.VALID, ar, w) ∧
      EndFacts f S ar
  | .Bad _ => True

set_option maxHeartbeats 2000000 in
/-- **An accepted path's two walks end together.** -/
theorem src_walk_end {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) :
    ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
      (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena) (psS0 : certcheck_mach.path_check.P) (wS0 : Std.U64)
      (fo : certcheck_mach.path_check.SrcOut) (arE : BeamcCore.Opt.ssa_sym.sym.Arena)
      (psE : certcheck_mach.path_check.P) (wE : Std.U64) (e : opt_verify.seg.SegEnd),
      SrcStart X pi ci ar0 w0 arS0 psS0 wS0 ∧
      certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE) ∧
      TgtEnd X pi ci ar0 w0 e ∧ EndPairs X.f X.linked arE psE wE e fo ∧
      (∀ ts, fo = .Exit ts → ExitCsr X pi ci ar0 w0 e ts) ∧
      (∀ t a, fo = .Edge t a → EdgeCheck X pi ci ar0 w0 e arE psE t a) ∧
      ∀ cl r, fo = .Raise cl r → RaiseCsr X pi ci ar0 w0 e arE psE wE cl r := by
  obtain ⟨a, w, h, hE, -⟩ := hA
  have h0 := h
  obtain ⟨hpcl, hpxl, hsegl, hkl, ar4, w1, st, stM, env, rd, lits, bf, ar3, br, ar5, w2, st3, ps, cur,
    tend, mem, -, -, -, -, -, -, -, -, trs, al, hsr, hal, hsm, hloop, -, -, -, hbf, hpr, htr, hmem, -⟩ :=
    path_valid_start h0
  unfold certcheck_mach.path_check.path at h
  pb h as pc with hpc
  pb h as px with hpx
  obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hpc
  obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hpx
  pb h as k with hk
  obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hk
  pb h as seg with hseg
  obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hseg
  pb h as st0 with hst0
  pb h as vub with hvub
  pb h as vraw with hvraw
  pb h as ⟨homes, ar1⟩ with hhomes
  pb h as ⟨alive0, ar1a⟩ with hal0
  pb h as ⟨ar2, work1, v5, v6, v7, v8, v9, mc, v10, st1, code⟩ with h1
  obtain ⟨_, _, _, _, e1⟩ := path_loop0_k h1
  simp only [Prod.mk.injEq] at e1
  obtain ⟨-, -, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, -⟩ := e1
  isplit h
  · ok_inj h; rename_i hne; simp [h.1] at hne
  rename_i hcode
  have hcode' := bne_false hcode
  subst hcode'
  pb h as ⟨ar3', st2⟩ with hheap
  pb h as v11 with hv11
  pb h as l with hl
  pb h as v12 with hv12
  pb h as lt with hlt
  rw [BeamcProofs.CertCheck.BootRun.vec_clone_id (fun _ => rfl)] at hlt
  have hlt_eq := (Result.ok_injective hlt).symm
  subst hlt_eq
  pb h as al' with hal'
  pb h as v13 with hv13
  pb h as v14 with hv14
  pb h as v15 with hv15
  pb h as ci1 with hci1
  obtain ⟨hil, rfl⟩ := vidx_ok _ _ _ hci1
  pb h as ⟨ar40, l1⟩ with hsf
  pb h as ⟨o, ar4'⟩ with hpr'
  rcases o with _ | br'
  · change ok _ = _ at h; ok_inj h; exact absurd h.1 valid_ne_sync'.symm
  pb h as tr' with htr'
  pb h as stM' with hsm'
  pb h as sp' with hsp'
  pb h as ⟨ar4s', st2s', ps0'⟩ with hasp'
  pb h as i5sb with hi5sb
  have hsb_eq : i5sb = startBlkOf X.cert ci := by
    unfold startBlkOf
    by_cases hci_lt : ci.val < X.cert.cut.cuts.val.length
    · rw [dif_pos hci_lt]
      rw [if_pos (by simpa [alloc.vec.Vec.len] using hci_lt)] at hi5sb
      obtain ⟨⟨_, i6⟩, hidx, hi5sb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi5sb
      obtain ⟨_, hval⟩ := vidx_ok _ _ _ hidx
      have := Result.ok_injective hi5sb
      rw [← this]
      have : i6 = (X.cert.cut.cuts.val[ci.val]'hci_lt).2 := by
        have := congrArg Prod.snd hval; exact this
      rw [this]
    · rw [dif_neg hci_lt]
      rw [if_neg (by simpa [alloc.vec.Vec.len] using hci_lt)] at hi5sb
      exact (Result.ok_injective hi5sb).symm
  pb h as smf0 with hsmf0
  rw [hsb_eq] at hsmf0
  pb h as ⟨ar5', work2, pc1, st3', code1, ps', cur', tend'⟩ with hloop'
  have hpc1 := BeamcProofs.CertCheck.PathRank.path_loop1_pc hloop'
  simp only at hpc1
  subst hpc1
  isplit h
  · ok_inj h; rename_i hne; simp [h.1] at hne
  rename_i hcode1
  have hcode1' := bne_false hcode1
  subst hcode1'
  pb h as i5 with hi5
  isplit h
  · ok_inj h; exact absurd h.1 valid_ne_sync'.symm
  pb h as v16 with hv16
  pb h as ⟨ar7, stH, hpv⟩ with hh1
  pb h as ⟨stH2, hp0⟩ with hh2
  pb h as ⟨stH3, rm⟩ with hh3
  pb h as mv with hmv
  pb h as pst with hpst
  obtain ⟨rfl, rfl⟩ := handed_moved hh1 hh2 hh3 hmv hpst
  pb h as ⟨fo, ar8, ps1, work3⟩ with hsrc
  have hstart : StartRun X.f X.cert X.abi X.bifs ci.val ar0 w0 work1 ar40
      { st2 with epoch_regs := v11 } v13 v15 l1 :=
    ⟨hkl, hil, st0, st1, st2, ar1, ar2, ar3', vub, homes, v11, v14, l, v12, hst0, hvub, hhomes,
      ⟨alive0, ar1a, hal0, vraw, hvraw, h1⟩, hheap, hv11, rfl, hl, hv12, hv13, hv14, hv15, hsf⟩
  have halive : AliveRun X.f X.cert X.abi ci.val ar0 al' := ⟨hkl, homes, ar1, alive0, ar1a, hhomes, hal0, hal'⟩
  obtain ⟨n, stp, e, qE, rfl, hw⟩ := path_loop1_walk hloop'
  have hte : TgtEndAt X pi ci ar0 w0 e ar5' st3' :=
    ⟨hpcl, hpxl, hsegl, work1, ar40, _, stM', v13, v15, l1, ar4', br', v12, tr', sp', ar4s', st2s', ps0', al', smf0, n, cur', stp, ps', qE,
      hstart, halive, hpr', htr', hsm', hv12, hsp', hasp', hsmf0, hw⟩
  refine ⟨hpcl, hpxl, ar7, _, work2, fo, ar8, ps1, work3, e,
    ⟨hpcl, hpxl, hsegl, work1, ar40, _, stM', v13, v15, l1, ar4', br', v12, tr', sp', ar4s', st2s', ps0', ar5', st3', ps', cur', some e,
      v16, ar7, stH, hpv, stH2, hp0, st0, stH3, rm, al', hstart, halive, hpr', htr', hsm', hv12, hsp', hasp', ⟨smf0, hsmf0, hloop'⟩, hv16, hh1,
      hst0, hh2, hh3, rfl, rfl⟩, hsrc,
    ⟨ar5', st3', hte⟩, ?_⟩
  have key : ∀ {c1 : Std.U8} {k1 : Result (Std.U8 × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64)},
      c1 = certcheck.CC_SYNC →
      (if (ps1.next_bar != alloc.vec.Vec.len ps1.bars) = true then ok (c1, ar8, work3) else
        if (ps1.next_dec != alloc.vec.Vec.len (X.cert.paths.val[pi.val]).decisions) = true then
          ok (c1, ar8, work3) else
        if (ps1.next_pair != alloc.vec.Vec.len (X.cert.paths.val[pi.val]).pairs) = true then
          ok (c1, ar8, work3) else k1) = ok (opt_verify.VALID, a, w) →
      k1 = ok (opt_verify.VALID, a, w) := by
    intro c1 k1 hc h
    subst hc
    isplit h
    · ok_inj h; exact absurd h.1 valid_ne_sync'.symm
    isplit h
    · ok_inj h; exact absurd h.1 valid_ne_sync'.symm
    isplit h
    · ok_inj h; exact absurd h.1 valid_ne_sync'.symm
    exact h
  have ne : certcheck.CC_END ≠ opt_verify.VALID := BeamcProofs.CertCheck.PathRank.valid_ne_end.symm
  cases fo with
  | Bad _ => exact ⟨trivial, fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => by cases h⟩
  | Edge t a' =>
    have h2 := key rfl h
    cases e with
    | Edge block args =>
      refine ⟨⟨block, args, rfl⟩, fun _ h => (by cases h), fun t1 a1 hta => ?_, fun _ _ h => by cases h⟩
      obtain ⟨rfl, rfl⟩ : t = t1 ∧ a' = a1 := by cases hta; exact ⟨rfl, rfl⟩
      have hst : EndSt X ar5' st3' ar7 stH3 := ⟨stH, hpv, stH2, hp0, rm, hh1, hh2, hh3⟩
      have fr : Fr ar7 ar8 := PathGrows.gt_src_walk _ hsrc
      change (Std.bind _ _) = _ at h2
      pb h2 as ec with hfc
      isplit h2
      · ok_inj h2; exact absurd h2.1 ne
      rename_i hecn
      rcases hend : (X.cert.cut.paths.val[pi.val]).«end» with b | _ | _ | _ <;> rw [hend] at h2
      · change (Std.bind _ _) = _ at h2
        pb h2 as ec0 with hcast
        pb h2 as ⟨cb, cs⟩ with hcut
        have hc0 : ec0 = UScalar.cast .Usize ec := (Result.ok_injective hcast).symm
        rw [hc0] at hcut
        obtain ⟨hecl, hcuteq⟩ := vidx_ok _ _ _ hcut
        rw [BeamcProofs.Ssa.cast_usize] at hecl
        simp only [BeamcProofs.Ssa.cast_usize] at hcuteq
        isplit h2
        · ok_inj h2; exact absurd h2.1 ne
        rename_i hcs
        isplit h2
        · ok_inj h2; exact absurd h2.1 ne
        rename_i htb
        have hcs' : cs = b := UScalar.eq_of_val_eq (by simpa using hcs)
        have htb' : t = b := UScalar.eq_of_val_eq (by simpa using htb)
        have h4 := h2
        subst hcs' htb'
        -- both arms bind the parameters and run the contract's checks
        have fin : ∀ {k1 : Result (Std.U8 × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64)},
            k1 = ok (opt_verify.VALID, a, w) →
            (k1 = (do
              let i13 ← lift (UScalar.cast .Usize t)
              let sb ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.SsaBlock)
                X.f.blocks i13
              if alloc.vec.Vec.len sb.params != alloc.vec.Vec.len a' then ok (certcheck.CC_END, ar8, work3)
              else do
                let v16 ← certcheck_mach.path_check.path_loop4 ps1.env a' sb.params 0#usize
                let i16 ← lift (UScalar.cast .Usize ec)
                let ek ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  BeamcCore.Opt.certfmt.ContractExt) X.cert.contracts i16
                certcheck_mach.path_check.path_loop5 ar8 X.f.id X.f.mod_atom X.f.fun_atom X.f.arity X.f.conv
                  X.f.param_types X.f.ret_types X.f.blocks X.f.val_types work3 stH3.regs stH3.flags stH3.mem
                  stH3.epoch stH3.epoch_regs stH3.stack_lo stH3.stack_hi stH3.terms stH3.unboxed stH3.raw stH3.tags stH3.sizes
                  stH3.heap_reg stH3.heap0 stH3.room stH3.csr_homes stH3.mem_facts stH3.moved stH3.past stH3.ctx_slots stH3.ctx_rem_bounds
                  v16 ps1.readable ps1.lits
                  ps1.lit_at ps1.lits_ep ps1.bars ps1.next_bar ps1.next_pair ps1.next_dec ps1.step ps1.epoch
                  ps1.bifs ps1.mem ps1.heap ps1.heap0 ps1.room ps1.bar_res ps1.decided ps1.term_res ps1.gc_epochs
                  ps1.stack_lo ps1.stack_hi ps1.alive ps1.moved ps1.past ps1.seed ps1.lit_tuples ps1.src_projs ps1.src_proj_words ek (alloc.vec.Vec.new (Std.U32 × Std.U32)) opt_verify.VALID 0#usize)) →
            EdgeCheck X pi ci ar0 w0 (.Edge block args) ar8 ps1 t a' := by
          intro k1 h3 hk
          rw [hk] at h3
          pb h3 as i2 with hcast2
          have hc2 : i2 = UScalar.cast .Usize t := (Result.ok_injective hcast2).symm
          pb h3 as sb with hsb
          rw [hc2] at hsb
          obtain ⟨hbl, hsb'⟩ := vidx_ok _ _ _ hsb
          simp only [BeamcProofs.Ssa.cast_usize] at hbl hsb'
          isplit h3
          · ok_inj h3; exact absurd h3.1 ne
          rename_i hlen
          pb h3 as v17 with hv17
          pb h3 as i3 with hcast3
          have hc3 : i3 = UScalar.cast .Usize ec := (Result.ok_injective hcast3).symm
          pb h3 as ek with hek
          rw [hc3] at hek
          obtain ⟨hkl', hek'⟩ := vidx_ok _ _ _ hek
          simp only [BeamcProofs.Ssa.cast_usize] at hkl' hek'
          refine ⟨block, args, ec, sb, v17, ek, ar5', st3', ar7, stH3, a, rfl, hfc, hecn, ⟨hpcl, hend⟩,
            ⟨hecl, by rw [← hcuteq]⟩, by rw [hsb']; exact List.getElem?_eq_getElem hbl, ?_, hv17,
            by rw [hek']; exact List.getElem?_eq_getElem hkl', hte, hst, fr,
            BeamcProofs.CertCheck.EndLocs.endLocs_of_loop (ps := { ps1 with env := v17 }) h3, hE⟩
          simpa using congrArg UScalar.val (bne_false hlen)
        pb h4 as b1 with hemp
        cases b1 with
        | true =>
          rw [if_pos rfl] at h4
          pb h4
          pb h4
          pb h4
          isplit h4
          · ok_inj h4; exact absurd h4.1 BeamcProofs.CertCheck.PathRank.valid_ne_rank.symm
          exact fin h4 rfl
        | false =>
          rw [if_neg Bool.false_ne_true] at h4
          exact fin h4 rfl
      all_goals (change ok _ = _ at h2; ok_inj h2; exact absurd h2.1 ne)
    | _ => (change ok _ = _ at h2; ok_inj h2; exact absurd h2.1 ne)
  | Exit t =>
    have h2 := key rfl h
    change (Std.bind _ _) = _ at h2
    obtain ⟨⟨c, ar10, w4⟩, hex, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
    change (ite _ _ _) = _ at h2
    rw [ite_eq_iff] at h2
    rcases h2 with ⟨hc, h2⟩ | ⟨hc, h2⟩
    · subst hc
      change (Std.bind _ _) = _ at h2
      obtain ⟨⟨c1, ar11, st7⟩, hcs, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
      change ok _ = _ at h2
      ok_inj h2
      obtain ⟨rfl, rfl, -⟩ := h2
      refine ⟨⟨ar10, w4, hex, PathGrows.endFacts_down (PathGrows.gt_csr_exit_ok _ hcs) hE⟩, fun ts hts => ?_,
        fun _ _ h => (by cases h), fun _ _ h => by cases h⟩
      cases hts
      exact ⟨ar5', st3', ar7, stH3, ar10, _, st7, hte, ⟨stH, hpv, stH2, hp0, rm, hh1, hh2, hh3⟩,
        (PathGrows.gt_src_walk _ hsrc).trans (PathGrows.gt_exit_ok _ hex), hcs, hE⟩
    · ok_inj h2; exact absurd h2.1 hc
  | Raise c r =>
    have h2 := key rfl h
    change (Std.bind _ _) = _ at h2
    obtain ⟨⟨c1, ar10, w4⟩, hex, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
    change (ite _ _ _) = _ at h2
    rw [ite_eq_iff] at h2
    rcases h2 with ⟨hc, h2⟩ | ⟨hc, h2⟩
    · subst hc
      change (Std.bind _ _) = _ at h2
      obtain ⟨c2, hc2, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
      change ok _ = _ at h2
      ok_inj h2
      obtain ⟨rfl, rfl, -⟩ := h2
      refine ⟨⟨_, w4, hex, hE⟩, fun _ h => (by cases h), fun _ _ h => (by cases h), fun cl r1 hts => ?_⟩
      cases hts
      exact ⟨ar5', st3', ar7, stH3, _, w4, hte, ⟨stH, hpv, stH2, hp0, rm, hh1, hh2, hh3⟩, hex, hc2⟩
    · ok_inj h2; exact absurd h2.1 hc

/-- The target walk stops at one end: the `End` event a walk state's next iteration raises is the path's, with the
arena and machine state it raises it in. -/
theorem TgtEndAt.of_iter {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {e e' : opt_verify.seg.SegEnd} {arE : BeamcCore.Opt.ssa_sym.sym.Arena}
    {stE : certcheck_mach.MState} (h : TgtEndAt X pi ci ar0 w0 e arE stE) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {stp}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e', false)) :
    e' = e ∧ ar = arE ∧ st = stE := by
  obtain ⟨_, _, _, w1, ar3, st0, stM0, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hsmf0, hw⟩ := ht
  obtain ⟨_, _, _, w1', ar3', st0', stM0', env', rd', lits', ar4', br', bf', tr', sp', ar4s', st2s', ps0', al', smf0', n, curE, stpE, psE, qE, hsr', hal', hpr', htr', hsm', hbf', hsp', hasp', hsmf0', hw'⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := startRun_det hsr' hsr
  obtain rfl := AliveRun.det hal hal'
  rw [hpr] at hpr'
  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr'
  obtain ⟨rfl, rfl⟩ := hpr'
  rw [htr] at htr'; obtain rfl := Result.ok_injective htr'
  rw [hsm] at hsm'; obtain rfl := Result.ok_injective hsm'
  rw [hbf] at hbf'; obtain rfl := Result.ok_injective hbf'
  rw [hsp] at hsp'; obtain rfl := Result.ok_injective hsp'
  rw [hasp] at hasp'
  have easp := Result.ok_injective hasp'
  simp only [Prod.mk.injEq] at easp
  obtain ⟨rfl, rfl, rfl⟩ := easp
  rw [hsmf0] at hsmf0'; obtain rfl := Result.ok_injective hsmf0'
  have rest := rtg_rest ((rtg_of_walkRun hw).tail (.iter hi)) (rtg_of_walkRun hw') end_stuck
  rcases Relation.ReflTransGen.cases_head rest with h | ⟨d, h, -⟩
  · simp only [Prod.mk.injEq, certcheck_mach.Ev.End.injEq] at h
    exact ⟨h.1.2.2.2.1.2, h.1.1, h.1.2.1⟩
  · exact absurd h (end_stuck d)

theorem TgtEnd.of_iter {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {e e' : opt_verify.seg.SegEnd} (h : TgtEnd X pi ci ar0 w0 e) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {stp}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e', false)) :
    e' = e :=
  let ⟨_, _, h⟩ := h
  (h.of_iter ht hpc hsg hi).1

/-! ## The src walk's pair counter only grows -/

section Mono

variable {Ls : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
  {pc : BeamcCore.Opt.opt_verify.cut.PathCert}

theorem cursors_le {p q : certcheck_mach.path_check.P} (h : BeamcProofs.SsaSym.Ext.Cursors p q) :
    p.next_pair.val ≤ q.next_pair.val := by
  rcases h.2 with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1]
  · omega

theorem kept_pair {p q : certcheck_mach.path_check.P} (h : BeamcProofs.SsaSym.Ext.Kept p q) :
    q.next_pair = p.next_pair := (Prod.mk.inj h).1

theorem rows_pair_le {b : Std.Usize} {fr : Std.U32} {n : Std.Usize} {x y : BState}
    (ch : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) x y)
    (nb : ∀ e, y.2.2.2.2 ≠ some (.Bad e)) : x.2.1.next_pair.val ≤ y.2.1.next_pair.val := by
  induction ch using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | @head x c hs rest ih =>
    refine le_trans ?_ ih
    obtain ⟨ar, ps, w, k, left⟩ := x
    obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1, k1, -, hrow, hleft, -, -, rfl⟩ := blk_cont hs
    cases r with
    | Next =>
      cases takes with
      | true => exact absurd hrow src_row_taken_ne_next
      | false => exact (cursors_le (src_row_pair hrow) : ps.next_pair.val ≤ ps1.next_pair.val)
    | Left t a =>
      cases takes with
      | false => exact absurd hrow src_row_not_left
      | true => exact (cursors_le (src_taken_cursors hrow) : ps.next_pair.val ≤ ps1.next_pair.val)
    | Bad e =>
      simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
      subst hleft
      rcases Relation.ReflTransGen.cases_head rest with e2 | ⟨d, h2, -⟩
      · subst e2; exact absurd rfl (nb _)
      · exact absurd (blk_cont h2).2.1 (by simp)

/-- A block's terminator and its edge do not lower the pair counter. -/
theorem tail_pair_le {bi : Std.Usize} {ar1 arR : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps1 psR ps2 : certcheck_mach.path_check.P} {w1 wR : Std.U64} {o : certcheck_mach.path_check.SrcOut}
    {more : Bool} {left : Option certcheck_mach.path_check.SrcOut} {bu : Std.Usize}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {arm nfail : Std.U32} {Q : Prop} (nb1 : ∀ e, o ≠ .Bad e)
    (hsb : f.blocks.val[bu.val]? = some sb)
    (tl : (left = some o ∧ ar1 = arR ∧ ps2 = psR ∧ w1 = wR) ∨
      (left = none ∧ ¬ arm < nfail ∧ ∃ ps3 st3,
        (∃ i2, arm - nfail = ok i2 ∧
            certcheck_mach.path_check.src_term arR f px psR bu i2 wR = ok (o, ar1, ps3, w1)) ∧
        ps3.step + 1#u32 = ok st3 ∧ ps2 = { ps3 with step := st3 }))
    (after : (∃ t a, o = .Edge t a ∧
        ((more = true ∧ ∃ (_ : bi.val + 1 < pc.f_blocks.val.length),
              pc.f_blocks.val[bi.val + 1] = t ∧
              certcheck_mach.path_check.bind_params f ps2 t (alloc.vec.Vec.deref a) =
                ok (true, ps1)) ∨
           (more = false ∧ pc.f_blocks.val.length ≤ bi.val + 1 ∧ ps1 = ps2))) ∨
      (Q ∧ more = false ∧ ps1 = ps2)) :
    psR.next_pair.val ≤ ps1.next_pair.val := by
  have h2 : psR.next_pair.val ≤ ps2.next_pair.val := by
    rcases tl with ⟨-, -, rfl, -⟩ | ⟨-, -, ps3, st3, ⟨i2, -, ht⟩, -, rfl⟩
    · exact le_rfl
    · rcases src_term_pair ht hsb nb1 with hq | ⟨h1, -⟩
      · have e := kept_pair hq
        simp only
        rw [e]
      · simp only
        omega
  refine h2.trans ?_
  rcases after with ⟨t, a, -, ⟨-, -, -, hbp⟩ | ⟨-, -, rfl⟩⟩ | ⟨-, -, rfl⟩
  · rw [bind_params_pair hbp]
  · exact le_rfl
  · exact le_rfl

theorem walk_pair_le {x xe : WSt} (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe)
    (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e) : x.2.1.next_pair.val ≤ xe.2.1.next_pair.val := by
  induction ch using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | @head x x1 hs rest ih =>
    have nb1 := step_nb hs rest nb
    refine le_trans ?_ ih
    obtain ⟨ar, ps, w, out, bi, going⟩ := x
    obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, -, rfl⟩ := walk_cont hs
    obtain ⟨bu, ps2, ⟨hbi, arm, sb, fr, nfail, arR, psR, wR, left, k1, -, -, hsb, -, -, chR, -, tl⟩,
      after⟩ := src_block_spec hblk nb1
    refine (rows_pair_le chR ?_).trans (tail_pair_le nb1 hsb tl after)
    intro e he
    simp only at he
    rcases tl with ⟨hl, -⟩ | ⟨hl, -⟩
    · rw [he] at hl; exact nb1 e (Option.some.inj hl).symm
    · rw [he] at hl; cases hl

/-! ## The src walk's end -/

/-- **The src walk leaves the function at `z`**: the block's terminator, no `LeftTerm`, exits or raises, as the
walk's result `fo` says; its arena is one the walk's last extends. -/
def ExitsAt (f : BeamcCore.Opt.ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt)
    (sb : BeamcCore.Opt.ssa.SsaBlock) (bu : Std.Usize) (z : BState) (arE : BeamcCore.Opt.ssa_sym.sym.Arena)
    (psE : certcheck_mach.path_check.P) (fo : certcheck_mach.path_check.SrcOut) : Prop :=
  z.2.2.2.1.val = sb.instrs.val.length ∧ ¬ BeamcProofs.SsaSym.Ext.LeftTerm sb.term ∧
    ∃ arm ar' ps' w', certcheck_mach.path_check.src_term z.1 f px z.2.1 bu arm z.2.2.1 =
      ok (fo, ar', ps', w') ∧ Fr ar' arE ∧ ps'.env = psE.env ∧ ps'.readable = psE.readable

/-- A walk state whose block runs, as the walk's last state, is absurd: it would go on. -/
theorem last_not_going {xe : WSt} {ye} (last : walkBody f px pc xe = ok (done ye)) {b : Nat}
    (hg : xe.2.2.2.2.2 = true) (hbk : (pc.f_blocks.val[xe.2.2.2.2.1.val]?.map (·.val)) = some b) : False := by
  obtain ⟨ar, ps, w, out, bi, going⟩ := xe
  simp only at hg hbk
  subst hg
  have hlt : bi < alloc.vec.Vec.len pc.f_blocks := by
    cases hq : pc.f_blocks.val[bi.val]? with
    | none => rw [hq] at hbk; simp at hbk
    | some v =>
      have := (List.getElem?_eq_some_iff.mp hq).1
      scalar_tac
  unfold walkBody certcheck_mach.path_check.src_walk_loop1.body at last
  dsimp only at last
  rw [if_pos rfl, if_pos hlt] at last
  peel_bind last as ⟨⟨o, more⟩, ar1, ps1, w1⟩
  peel_bind last
  simp at last

/-- A row state of block `b` has the block's own data. -/
theorem rowAt_block {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P} {w : Std.U64}
    {out : certcheck_mach.path_check.SrcOut} {bi : Std.Usize} {going : Bool} {z : BState} {bu : Std.Usize}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {fr arm : Std.U32} (hg : going = true)
    (hbk : (pc.f_blocks.val[bi.val]?.map (·.val)) = some bu.val) (hsb : f.blocks.val[bu.val]? = some sb)
    (harm : pc.f_arms.val[bi.val]? = some arm) (hfr : opt_verify.cut.failure_row sb arm = ok fr)
    (hz : z = (ar, ps, w, 0#usize, none) ∨
      ∃ sb bu' fr, RowAt f px pc (ar, ps, w, out, bi, going) bu.val sb bu' fr z) :
    RowAt f px pc (ar, ps, w, out, bi, going) bu.val sb bu fr z := by
  rcases hz with rfl | ⟨sb', bu', fr', h⟩
  · exact ⟨hg, hbk, rfl, hsb, ⟨arm, harm, hfr⟩, .refl, rfl⟩
  · have e1 : bu' = bu := UScalar.eq_of_val_eq h.hbu
    have e2 : sb' = sb := Option.some.inj (h.hsb.symm.trans hsb)
    subst e1 e2
    obtain ⟨arm', ha', hf'⟩ := h.harm
    have e3 : arm' = arm := Option.some.inj (ha'.symm.trans harm)
    subst e3
    have e4 : fr' = fr := Result.ok_injective (hf'.symm.trans hfr)
    subst e4
    exact h

/-! ## A last block left by a raise (U1) -/

/-- A `CallBif` with an exception edge has an effect's symbols: no failure condition of its own. -/
theorem callBif_sym_kind {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {d : BeamcCore.Opt.ssa.ValId} {m fn : Std.U32}
    {xs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : BeamcCore.Opt.ssa.BlockId} {args : Slice Std.U32}
    {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (h : certcheck_mach.path_check.instr_sym ar f (.CallBif d m fn xs (some t)) args = ok (s3, ar2)) :
    s3.kind = .Effect := by
  unfold certcheck_mach.path_check.instr_sym at h
  simp only [Std.bind_ok] at h
  obtain ⟨defs, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
  rfl

/-- A pair is consumed only with a barrier recorded. -/
theorem pair_barrier_bars {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps1 : certcheck_mach.path_check.P} {key}
    {w w1 : Std.U64} {r : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key w = ok (some r, ar1, ps1, w1)) :
    ps.bars.val ≠ [] := by
  intro he
  unfold certcheck_mach.path_check.pair_barrier at h
  have bad : ∀ {a a' : BeamcCore.Opt.ssa_sym.sym.Arena} {q q' : certcheck_mach.path_check.P} {d d' : Std.U64},
      ok (none, a, q, d) ≠ ok (some r, a', q', d') := fun e => by have e' := Result.ok_injective e; simp at e'
  by_cases c1 : ps.next_pair >= alloc.vec.Vec.len px.pairs
  · exact absurd (BeamcProofs.SsaSym.Ext.iteP_t c1 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteP_f c1 h
  have hl : (alloc.vec.Vec.len ps.bars).val = 0 := by
    show ps.bars.val.length = 0
    rw [he]; rfl
  have c2 : ps.next_bar >= alloc.vec.Vec.len ps.bars := by
    show (alloc.vec.Vec.len ps.bars).val ≤ ps.next_bar.val
    omega
  exact absurd (BeamcProofs.SsaSym.Ext.iteP_t c2 h) bad

theorem callDirect_sym_kind {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fn : Std.U32}
    {xs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : BeamcCore.Opt.ssa.BlockId} {args : Slice Std.U32}
    {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (h : certcheck_mach.path_check.instr_sym ar f (.CallDirect ds fn xs (some t)) args = ok (s3, ar2)) :
    s3.kind = .Effect ∨ s3.kind = .Unsupported := by
  have hdef : certcheck_mach.path_check.instr_sym ar f (.CallDirect ds fn xs (some t)) args =
      (if alloc.vec.Vec.len ds = 1#usize
       then (do
         let v ← certcheck_mach.path_check.unnamed_defs (alloc.vec.Vec.deref ds)
         ok ({ kind := BeamcCore.Opt.ssa_sym.ssa.Kind.Effect, defs := v,
               fails := ssa_sym.sym.NONE, exit := some t }, ar))
       else ssa_sym.ssa.instr_sym_ext ar f (.CallDirect ds fn xs (some t)) args) := by
    unfold certcheck_mach.path_check.instr_sym
    simp only [Std.bind_ok]
    rfl
  rw [hdef] at h
  by_cases hlen : alloc.vec.Vec.len ds = 1#usize
  · simp only [hlen, ↓reduceIte] at h
    obtain ⟨v, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl rfl
  · simp only [hlen, ↓reduceIte, ssa_sym.ssa.instr_sym_ext, ssa_sym.ssa.instr_sym,
      core.option.Option.is_some, ssa_sym.ssa.other, Std.bind_ok] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inr rfl

theorem mapGet_sym_kind {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : BeamcCore.Opt.ssa.BlockId} {args : Slice Std.U32}
    {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (h : certcheck_mach.path_check.instr_sym ar f (.Prim ds .MapGetElements pa (some t)) args = ok (s3, ar2)) :
    s3.kind = .Effect ∨ s3.kind = .Unsupported := by
  have his : ssa_sym.ssa.instr_sym ar f (.Prim ds .MapGetElements pa (some t)) args = ok (s3, ar2) →
      s3.kind = .Effect ∨ s3.kind = .Unsupported := by
    intro hs
    unfold ssa_sym.ssa.instr_sym at hs
    simp only [core.option.Option.is_some, ite_true, Std.bind_ok, ssa_sym.ssa.other] at hs
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hs); exact .inr rfl
  have hother : ssa_sym.ssa.instr_sym_ext ar f (.Prim ds .MapGetElements pa (some t)) args = ok (s3, ar2) →
      s3.kind = .Effect ∨ s3.kind = .Unsupported := by
    intro hs
    unfold ssa_sym.ssa.instr_sym_ext at hs
    dsimp only at hs
    split at hs
    · split at hs
      · exact his hs
      · exact his hs
    · exact his hs
  unfold certcheck_mach.path_check.instr_sym at h
  dsimp only at h
  simp only [Std.bind_ok, ite_true] at h
  obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact hother h
  · simp only [↓reduceIte] at h
    obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases b2
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact hother h
    · obtain ⟨v, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .inl rfl

/-- **The row that raised**: a step out of a block whose failure row is a `CallBif` or branch-only `MapGetElements`
consumes a pair. -/
theorem raise_row {b : Std.Usize} {fr : Std.U32} {n : Std.Usize} {u y : BState}
    (hs : ContStep (blkBody f px b fr n) u y) (hl : y.2.2.2.2 ≠ none) (nb : ∀ e, y.2.2.2.2 ≠ some (.Bad e))
    {sb : BeamcCore.Opt.ssa.SsaBlock} (hsb : f.blocks.val[b.val]? = some sb) {t : BeamcCore.Opt.ssa.BlockId}
    (hi : (∃ d m fn xs, sb.instrs.val[fr.val]? = some (.CallBif d m fn xs (some t))) ∨
      (∃ ds fn xs, sb.instrs.val[fr.val]? = some (.CallDirect ds fn xs (some t))) ∨
      (∃ ds pa, sb.instrs.val[fr.val]? = some (.Prim ds .MapGetElements pa (some t))) ∨
      (∃ d m fn xs, sb.instrs.val[fr.val]? = some (.CallApply d m fn xs (some t)))) :
    y.2.1.next_pair.val = u.2.1.next_pair.val + 1 ∧ u.2.1.bars.val ≠ [] := by
  obtain ⟨ar, ps, w, k, left⟩ := u
  obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1, k1, htk, hrow, hleft, -, -, rfl⟩ := blk_cont hs
  simp only at hl nb ⊢
  cases r with
  | Next =>
    simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
    exact absurd hleft.symm hl
  | Bad e =>
    simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
    exact absurd hleft.symm (nb e)
  | Left t' a =>
    cases takes with
    | false => exact absurd hrow src_row_not_left
    | true =>
      obtain ⟨blk, ins, uses, args, ara, hb, hins, -, -, -, -, -, s3, arb, hq, -, tk, -⟩ :=
        BeamcProofs.SsaSym.Ext.src_row_taken hrow
      obtain rfl : sb = blk := Option.some.inj (hsb.symm.trans hb)
      rw [(htk.mp rfl).2] at hi
      rcases tk with ⟨hk, -⟩ | tk | tk
      · rcases hi with ⟨d, m, fn, xs, hi⟩ | ⟨ds, fn, xs, hi⟩ | ⟨ds, pa, hi⟩ | ⟨d, m, fn, xs, hi⟩
        · obtain rfl := Option.some.inj (hins.symm.trans hi)
          rw [callBif_sym_kind hq] at hk
          rcases hk with hk | ⟨hk, -⟩ <;> cases hk
        · obtain rfl := Option.some.inj (hins.symm.trans hi)
          rcases callDirect_sym_kind hq with he | he <;> (rw [he] at hk; rcases hk with hk | ⟨hk, -⟩ <;> cases hk)
        · obtain rfl := Option.some.inj (hins.symm.trans hi)
          rcases mapGet_sym_kind hq with he | he <;> (rw [he] at hk; rcases hk with hk | ⟨hk, -⟩ <;> cases hk)
        · obtain rfl := Option.some.inj (hins.symm.trans hi)
          unfold certcheck_mach.path_check.instr_sym at hq
          simp only [Std.bind_ok] at hq
          obtain ⟨defs, -, hq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hq
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hq)
          rcases hk with hk | ⟨hk, -⟩ <;> cases hk
      · refine ⟨BeamcProofs.SsaSym.Ext.takenExc_next tk, ?_⟩
        obtain ⟨-, -, key, r, ar3, ps2, w2, ps3, -, hp, -⟩ := tk
        exact pair_barrier_bars hp
      · obtain ⟨-, -, key, r, ar3, ps2, w2, -, hp, -, -, hbo⟩ := tk
        refine ⟨?_, pair_barrier_bars hp⟩
        have hnp1 := BeamcProofs.SsaSym.Ext.pair_barrier_next hp
        unfold certcheck_mach.path_check.prim_bo_row at hbo
        obtain ⟨i2, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
        split at hbo
        · exact absurd (Result.ok_injective hbo) (by simp)
        · obtain ⟨⟨zero, ar1'⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨i3, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨i4, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨⟨raised, ar2'⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          change (if ar2'.overflow = true then _ else _) = _ at hbo
          split at hbo
          · exact absurd (Result.ok_injective hbo) (by simp)
          · obtain ⟨⟨o, ps3⟩, hnd, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
            cases o with
            | none => exact absurd (Result.ok_injective hbo) (by simp)
            | some x =>
              obtain ⟨b', -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
              split at hbo
              · obtain ⟨⟨j, ar4', w3⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                change (if ar4'.overflow = true then _ else _) = _ at hbo
                split at hbo
                · exact absurd (Result.ok_injective hbo) (by simp)
                · split at hbo
                  · obtain ⟨s, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                    obtain ⟨b1, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                    split at hbo
                    · obtain ⟨ps4, hcl, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                      have heq := Result.ok_injective hbo
                      obtain ⟨_, hnd_eq⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
                      obtain ⟨⟨_, _, hcl_ps⟩, -⟩ := BeamcProofs.SsaSym.Ext.clear_defs_ok hcl
                      have hcl_eq : ps4.next_pair = ps3.next_pair := by rw [hcl_ps]
                      have heq_np := congrArg (fun x => x.2.2.1.next_pair.val) heq
                      dsimp only at heq_np
                      rw [← heq_np, hcl_eq, hnd_eq, hnp1]
                    · exact absurd (Result.ok_injective hbo) (by simp)
                  · exact absurd (Result.ok_injective hbo) (by simp)
              · exact absurd (Result.ok_injective hbo) (by simp)

/-- No row past the failure row runs in the block. -/
theorem rows_before_raise {b : Std.Usize} {fr : Std.U32} {n : Std.Usize} {x y : BState}
    (ch : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) x y) (hfr : fr ≠ ssa_sym.sym.NONE)
    (hx : x.2.2.2.1.val ≤ fr.val) (hl : y.2.2.2.2 = none) : y.2.2.2.1.val ≤ fr.val := by
  induction ch with
  | refl => exact hx
  | @tail u v _ hs ih =>
    obtain ⟨ar, ps, w, k, left⟩ := u
    obtain ⟨-, h0, takes, r, ar1, ps1, w1, left1, st1, k1, htk, hrow, hleft, -, hk1, rfl⟩ := blk_cont hs
    have hk := ih h0
    simp only at hl hk ⊢
    subst hl
    obtain rfl := row_left_none hleft
    have hne : fr.val ≠ k.val := by
      intro e
      obtain rfl := htk.mpr ⟨hfr, e⟩
      exact src_row_taken_ne_next hrow
    have hk1v : k1.val = k.val + 1 := by
      have := UScalar.add_equiv k 1#usize
      rw [hk1] at this; simp at this; simpa using this.2.1
    omega

/-- **On a path whose last block a raise leaves every row is before a pair**: the walk's last step out of its blocks
is the raise, which consumes one. So the path has passed a barrier. -/
theorem raise_pair_lt {x xe : WSt} (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe) {ye}
    (last : walkBody f px pc xe = ok (done ye)) (hr : RaiseEnd f pc) {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (hx : xe.2.2.2.1 = .Edge t a) :
    ∀ (z : BState) (b : Nat), x.2.2.2.2.2 = true →
      (pc.f_blocks.val[x.2.2.2.2.1.val]?.map (·.val)) = some b →
      (z = (x.1, x.2.1, x.2.2.1, 0#usize, none) ∨ ∃ sb bu fr, RowAt f px pc x b sb bu fr z) →
      z.2.1.next_pair.val < xe.2.1.next_pair.val ∧ xe.2.1.bars.val ≠ [] := by
  have nb : ∀ e, xe.2.2.2.1 ≠ .Bad e := by intro e; rw [hx]; simp
  induction ch using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun z b hg hbk _ => (last_not_going last hg hbk).elim
  | @head x x1 hs rest ih =>
    intro z b hg hbk hz
    have nb1 := step_nb hs rest nb
    have logE := (walk_cursors (.head hs rest) nb).log
    obtain ⟨ar, ps, w, out, bi, going⟩ := x
    obtain ⟨-, hbilt, o, more, ar1, ps1, w1, bi1, hblk, hbi1, rfl⟩ := walk_cont hs
    simp only at hbk hz hg logE nb1
    have hbi1v : bi1.val = bi.val + 1 := by
      have := UScalar.add_equiv bi 1#usize
      rw [hbi1] at this; simp at this; simpa using this.2.1
    have leE : ps1.next_pair.val ≤ xe.2.1.next_pair.val := walk_pair_le rest nb
    obtain ⟨bu, ps2, ⟨hbi, arm, sb, fr, nfail, arR, psR, wR, left, k1, hbu, harm, hsb, hfr, hnf, chR,
      stop, tl⟩, after⟩ := src_block_spec hblk nb1
    have hbb : bu.val = b := by
      rw [List.getElem?_eq_getElem hbi] at hbk
      simp only [Option.map_some, Option.some.injEq] at hbk
      rw [hbu]; exact hbk
    subst hbb
    have hzR : RowAt f px pc (ar, ps, w, out, bi, going) bu.val sb bu fr z :=
      rowAt_block hg hbk hsb harm hfr hz
    have chz := rtg_to_last hzR.rows chR (blk_stop stop)
    have nbR : ∀ e, left ≠ some (.Bad e) := by
      intro e he
      rcases tl with ⟨hl, -⟩ | ⟨hl, -⟩
      · rw [he] at hl; exact nb1 e (Option.some.inj hl).symm
      · rw [he] at hl; cases hl
    have leT : psR.next_pair.val ≤ ps1.next_pair.val := tail_pair_le nb1 hsb tl after
    have leZ : z.2.1.next_pair.val ≤ psR.next_pair.val := rows_pair_le chz nbR
    rcases after with ⟨t', a', -, ⟨hm, h1, h2, -⟩ | ⟨-, hlen, -⟩⟩ | ⟨h, hm, -⟩
    · -- a later block
      subst hm
      have h3 := ih (ar1, ps1, w1, 0#usize, none) t'.val rfl
        (by simp only [hbi1v]; rw [List.getElem?_eq_getElem h1, h2]; rfl) (.inl rfl)
      simp only at h3
      exact ⟨by omega, h3.2⟩
    · -- the last block: its failure row is the `CallBif`, `CallDirect`, or branch-only `MapGetElements`
      obtain ⟨b0, arm0, fr0, sb0, t0, hb0, harm0, hsb0, hfr0, hfn, hi⟩ := hr
      have hbl : pc.f_blocks.val.length - 1 = bi.val := by omega
      rw [hbl] at hb0 harm0
      obtain rfl : arm = arm0 := Option.some.inj (harm.symm.trans harm0)
      have hbv : b0.val = bu.val := by
        rw [List.getElem?_eq_getElem hbi] at hb0
        rw [hbu, Option.some.inj hb0]
      rw [hbv] at hsb0
      obtain rfl : sb = sb0 := Option.some.inj (hsb.symm.trans hsb0)
      obtain rfl : fr = fr0 := Result.ok_injective (hfr.symm.trans hfr0)
      have hfl : fr.val < sb.instrs.val.length := by
        rcases hi with ⟨_, _, _, _, hi⟩ | ⟨_, _, _, hi⟩ | ⟨_, _, hi⟩ | ⟨_, _, _, _, hi⟩ <;> exact (List.getElem?_eq_some_iff.mp hi).1
      have hl : left ≠ none := by
        intro hl
        have h4 : k1.val ≤ fr.val := rows_before_raise chR hfn (Nat.zero_le _) hl
        rcases stop with h | h
        · have h5 : sb.instrs.val.length ≤ k1.val := h
          omega
        · exact h hl
      rcases Relation.ReflTransGen.cases_tail chz with e | ⟨u, hu, hstep⟩
      · have := hzR.left
        rw [← e] at this
        exact absurd this hl
      obtain ⟨hq, hbars⟩ := raise_row hstep hl nbR hsb hi
      have hul : u.2.2.2.2 = none := by
        obtain ⟨a0, p0, w0, k0, l0⟩ := u
        exact (blk_cont hstep).2.1
      have nbu : ∀ e, u.2.2.2.2 ≠ some (.Bad e) := by intro e; rw [hul]; simp
      have leU := rows_pair_le hu nbu
      have logU := (rows_cursors (hzR.rows.trans hu) nbu).log
      simp only at hq logU
      refine ⟨by omega, ?_⟩
      have e1 : xe.2.1.bars = u.2.1.bars := (congrArg (·.1) logE).trans (congrArg (·.1) logU).symm
      rw [e1]
      exact hbars
    · -- the walk does not exit
      exfalso
      subst hm
      rcases Relation.ReflTransGen.cases_head rest with e | ⟨x2, h2, -⟩
      · rw [← e] at hx
        simp only at hx
        rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> (rw [h] at hx; cases hx)
      · cases (walk_cont h2).1

/-- **The src walk's edge out of the path**, taken at the walk's last state `xe`: from row `z` of block `b` the walk
runs silently to the row that leaves for the edge's block `t`, and to row 0 of `t` once its parameters are bound to
`a`; or `t` is the entry block and the
block's terminator is the function's direct tail call to itself (`self_tail_entry`). -/
def EdgesAt (f : BeamcCore.Opt.ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt) (b : Nat) (z : BState) (xe : WSt)
    (t : Std.U32) (a : alloc.vec.Vec Std.U32) : Prop :=
  (∀ q, certcheck_mach.path_check.bind_params f xe.2.1 t (alloc.vec.Vec.deref a) = ok (true, q) →
    ∃ b1 k1 st1, Sil Ls f px b z.2.2.2.1.val (z.1, z.2.1, z.2.2.1) b1 k1 st1 ∧
      SilEdge Ls f px b1 k1 st1 t.val (xe.1, q, xe.2.2.1)) ∨
  ∃ (bu : Std.Usize) (sb : BeamcCore.Opt.ssa.SsaBlock) (z' : BState) (ps' : certcheck_mach.path_check.P)
    (n arm : Std.U32) (args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
    f.blocks.val[bu.val]? = some sb ∧ sb.term = .TailCallDirect f.id args ∧
    Sil Ls f px b z.2.2.2.1.val (z.1, z.2.1, z.2.2.1) bu.val sb.instrs.val.length (z'.1, z'.2.1, z'.2.2.1) ∧
    certcheck_mach.path_check.src_term z'.1 f px z'.2.1 bu arm z'.2.2.1 = ok (.Edge t a, xe.1, ps', xe.2.2.1) ∧
    xe.2.1 = { ps' with step := n }

/-- **From a row of the src walk to its end**, given that the accepted walk consumes no pair after it: the row of the
terminator that exits or raises, or the edge out of the path. -/
theorem walk_to_last (gR : RowFr f px) (gT : TermFr f px) {x xe : WSt}
    (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe)
    {ye} (last : walkBody f px pc xe = ok (done ye)) (fin : ArOK Ls xe.1) {fo : certcheck_mach.path_check.SrcOut}
    (hx : xe.2.2.2.1 = fo) (nbad : ∀ e, fo ≠ .Bad e) :
    ∀ (z : BState) (b : Nat), x.2.2.2.2.2 = true →
      (pc.f_blocks.val[x.2.2.2.2.1.val]?.map (·.val)) = some b →
      (z = (x.1, x.2.1, x.2.2.1, 0#usize, none) ∨ ∃ sb bu fr, RowAt f px pc x b sb bu fr z) →
      z.2.1.next_pair.val = xe.2.1.next_pair.val →
      ((∀ t a, fo ≠ .Edge t a) ∧ ∃ x' b' sb bu fr z', Relation.ReflTransGen (ContStep (walkBody f px pc)) x x' ∧
        RowAt f px pc x' b' sb bu fr z' ∧
        Sil Ls f px b z.2.2.2.1.val (z.1, z.2.1, z.2.2.1) b' z'.2.2.2.1.val (z'.1, z'.2.1, z'.2.2.1) ∧
        z'.2.1.next_pair = z.2.1.next_pair ∧ ExitsAt f px sb bu z' xe.1 xe.2.1 fo) ∨
      ∃ t a, fo = .Edge t a ∧ EdgesAt (Ls := Ls) f px b z xe t a := by
  have nb : ∀ e, xe.2.2.2.1 ≠ .Bad e := by rw [hx]; exact nbad
  induction ch using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun z b hg hbk _ _ => (last_not_going last hg hbk).elim
  | @head x x1 hs rest ih =>
    intro z b hg hbk hz heq
    have nb1 := step_nb hs rest nb
    have hs0 := hs
    obtain ⟨ar, ps, w, out, bi, going⟩ := x
    obtain ⟨-, hbilt, o, more, ar1, ps1, w1, bi1, hblk, hbi1, rfl⟩ := walk_cont hs
    simp only at hbk hz hg
    have hbi1v : bi1.val = bi.val + 1 := by
      have := UScalar.add_equiv bi 1#usize
      rw [hbi1] at this; simp at this; simpa using this.2.1
    have frE : Fr ar1 xe.1 := walk_fr gR gT rest nb
    have fin1 : ArOK Ls ar1 := arOK_down frE fin
    have leE : ps1.next_pair.val ≤ xe.2.1.next_pair.val := walk_pair_le rest nb
    obtain ⟨bu, ps2, ⟨hbi, arm, sb, fr, nfail, arR, psR, wR, left, k1, hbu, harm, hsb, hfr, hnf, chR,
      stop, tl⟩, after⟩ := src_block_spec hblk nb1
    have hbb : bu.val = b := by
      rw [List.getElem?_eq_getElem hbi] at hbk
      simp only [Option.map_some, Option.some.injEq] at hbk
      rw [hbu]; exact hbk
    subst hbb
    have ltb : bu.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hsb).1
    have hzR : RowAt f px pc (ar, ps, w, out, bi, going) bu.val sb bu fr z :=
      rowAt_block hg hbk hsb harm hfr hz
    have chz := rtg_to_last hzR.rows chR (blk_stop stop)
    have finR : ArOK Ls arR := by
      refine arOK_down ?_ fin1
      rcases tl with ⟨-, rfl, -, -⟩ | ⟨-, -, ps3, st3, ⟨i2, -, ht⟩, -, -⟩
      · exact Fr.refl _
      · exact gT _ _ _ _ _ _ _ _ _ ht
    have nbR : ∀ e, left ≠ some (.Bad e) := by
      intro e he
      rcases tl with ⟨hl, -⟩ | ⟨hl, -⟩
      · rw [he] at hl; exact nb1 e (Option.some.inj hl).symm
      · rw [he] at hl; cases hl
    have leT : psR.next_pair.val ≤ xe.2.1.next_pair.val := (tail_pair_le nb1 hsb tl after).trans leE
    -- a block that ends the walk hands over its own result
    have stopE : more = false → (ar1, ps1, w1, o, bi1, more) = xe := by
      intro hm
      subst hm
      rcases Relation.ReflTransGen.cases_head rest with e | ⟨x2, h2, -⟩
      · exact e
      · have := (walk_cont h2).1
        cases this
    have goOn : ∀ (t : Std.U32) (a : alloc.vec.Vec Std.U32), o = .Edge t a →
        ps2.next_pair = z.2.1.next_pair →
        (∀ {q}, certcheck_mach.path_check.bind_params f ps2 t (alloc.vec.Vec.deref a) = ok (true, q) →
          ∃ b1 k1 st1, Sil Ls f px bu.val z.2.2.2.1.val (z.1, z.2.1, z.2.2.1) b1 k1 st1 ∧
            SilEdge Ls f px b1 k1 st1 t.val (ar1, q, w1)) →
        ((∀ t a, fo ≠ .Edge t a) ∧ ∃ x' b' sb bu' fr z', Relation.ReflTransGen (ContStep (walkBody f px pc))
            (ar, ps, w, out, bi, going) x' ∧ RowAt f px pc x' b' sb bu' fr z' ∧
          Sil Ls f px bu.val z.2.2.2.1.val (z.1, z.2.1, z.2.2.1) b' z'.2.2.2.1.val
            (z'.1, z'.2.1, z'.2.2.1) ∧
          z'.2.1.next_pair = z.2.1.next_pair ∧ ExitsAt f px sb bu' z' xe.1 xe.2.1 fo) ∨
          ∃ t a, fo = .Edge t a ∧ EdgesAt (Ls := Ls) f px bu.val z xe t a := by
      intro t a ho hp hedge
      subst ho
      have hsil : ∀ {q b' k' st'}, certcheck_mach.path_check.bind_params f ps2 t (alloc.vec.Vec.deref a) =
          ok (true, q) → Sil Ls f px t.val 0 (ar1, q, w1) b' k' st' →
          Sil Ls f px bu.val z.2.2.2.1.val (z.1, z.2.1, z.2.2.1) b' k' st' := by
        intro q b' k' st' hb h
        obtain ⟨_, _, _, h1, h2⟩ := hedge hb
        exact h1.trans (h2.sil h)
      rcases after with ⟨t', a', e, ⟨hm, h1, h2, h3⟩ | ⟨hm, -, hps⟩⟩ | ⟨h, -⟩
      · cases e
        subst hm
        have hpp : ps1.next_pair = z.2.1.next_pair := (bind_params_pair h3).trans hp
        rcases ih (ar1, ps1, w1, 0#usize, none) t.val rfl
            (by simp only [hbi1v]; rw [List.getElem?_eq_getElem h1, h2]; rfl) (.inl rfl)
            (by simp only [hpp]; exact heq) with
          ⟨ne, x', b', sb', bu', fr', z', c1, c2, c3, c4, c5⟩ | ⟨t1, a1, hfo, h⟩
        · exact .inl ⟨ne, x', b', sb', bu', fr', z', .head hs0 c1, c2, hsil h3 c3, c4.trans hpp, c5⟩
        · refine .inr ⟨t1, a1, hfo, ?_⟩
          rcases h with h | ⟨bu1, sb1, z1, ps', n, arm1, args, e1, e2, e3, e4, e5⟩
          · refine .inl fun q hq => ?_
            obtain ⟨b1, k1, st1, r1, r2⟩ := h q hq
            exact ⟨b1, k1, st1, hsil h3 r1, r2⟩
          · exact .inr ⟨bu1, sb1, z1, ps', n, arm1, args, e1, e2, hsil h3 e3, e4, e5⟩
      · have e := stopE hm
        rw [← e] at hx
        refine .inr ⟨t, a, hx.symm, .inl fun q hq => ?_⟩
        rw [← e] at hq ⊢
        simp only [hps] at hq
        exact hedge hq
      · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    rcases rows_to_pair ltb chz gR finR nbR hzR.left with
      ⟨z1, z2, c1, c2, l1, l2, hsil, e1, e2⟩ | ⟨hl, hp, hsil⟩ |
        ⟨z1, t, a, p1, s1, -, -, -, hz1, hl, e2, hp, hrow, hsil⟩
    · -- a pair consumed after `z` is one too many
      exfalso
      have le2 := rows_pair_le (rtg_to_last (c1.tail c2) chz (blk_stop stop)) nbR
      simp only at le2
      rw [e1] at e2
      omega
    · -- the terminator
      simp only at hl hp hsil
      subst hl
      have hk : k1.val = sb.instrs.val.length := by
        have h1 := rows_k_le chR (Nat.zero_le _)
        have h2 : alloc.vec.Vec.len sb.instrs ≤ k1 := by
          rcases stop with h | h
          · exact h
          · exact absurd rfl h
        have h2' : sb.instrs.val.length ≤ k1.val := h2
        have h1' : k1.val ≤ sb.instrs.val.length := h1
        omega
      rcases tl with ⟨hl, -⟩ | ⟨-, hnf', ps3, st3, ⟨i2, hi2, hterm⟩, hst, hps2⟩
      · cases hl
      have np2 : ps2.next_pair = ps3.next_pair := by rw [hps2]
      have le3 : ps3.next_pair.val ≤ xe.2.1.next_pair.val := by
        refine le_trans ?_ leE
        rw [← np2]
        rcases after with ⟨t', a', -, ⟨-, -, -, hbp⟩ | ⟨-, -, rfl⟩⟩ | ⟨-, -, rfl⟩
        · rw [bind_params_pair hbp]
        · exact le_rfl
        · exact le_rfl
      have nbif : ¬ BeamcProofs.SsaSym.Ext.LeftTerm sb.term := by
        intro hbif
        cases o with
        | Bad e => exact nb1 e rfl
        | Edge t a =>
          rcases (src_term_edge hterm hsb).2 with (⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩) | ⟨_, _, _, _, _, h⟩ | ⟨_, h⟩ <;>
            (rw [h] at hbif; rcases hbif with ⟨_, _, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h')
        | Raise c r =>
          obtain ⟨_, _, _, h, -⟩ := BeamcProofs.SsaSym.Ext.src_term_raise hterm hsb
          rw [h] at hbif
          rcases hbif with ⟨_, _, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h'
        | Exit ts =>
          obtain ⟨_, _, _, _, _, _, hpb, -⟩ := src_term_left hterm hsb hbif
          have := BeamcProofs.SsaSym.Ext.pair_barrier_next hpb
          rw [hp] at this
          omega
      rcases src_term_pair hterm hsb nb1 with hq | ⟨hq, -⟩
      swap
      · exfalso
        rw [hp] at hq
        omega
      replace hq := kept_pair hq
      by_cases hed : ∃ t a, o = .Edge t a
      · obtain ⟨t, a, ho⟩ := hed
        subst ho
        have key : EdgeTerm sb.term → _ := fun het =>
          goOn t a rfl (np2.trans (hq.trans hp)) (fun hb => ⟨_, _, _, hsil, by
            rw [hk]
            rw [hps2] at hb
            exact .term bu st3 i2 hsb het hterm hb fin1⟩)
        rcases (src_term_edge hterm hsb).2 with h | h | ⟨args, h⟩
        · exact key (.inl h)
        · exact key (.inr h)
        cases hm : more with
        | true =>
          rw [hm] at hblk
          have hnt : ∀ args, sb.term ≠ .TailCallDirect f.id args := by
            refine src_block_term hblk hzR.blk hsb harm hfr (ar1 := arR) (ps1 := psR) (w1 := wR) ?_
            unfold certcheck_mach.path_check.src_block_loop
            exact loop_of_chain chR (blk_stop stop)
          exact absurd h (hnt args)
        | false =>
          have e := stopE hm
          rw [← e] at hx
          have hps : ps1 = ps2 := by
            rcases after with ⟨t', a', -, ⟨hm', -⟩ | ⟨-, -, h⟩⟩ | ⟨-, -, h⟩
            · rw [hm] at hm'; cases hm'
            · exact h
            · exact h
          refine .inr ⟨t, a, hx.symm, .inr ⟨bu, sb, (arR, psR, wR, k1, none), ps3, st3, i2, args, hsb, h, ?_, ?_, ?_⟩⟩
          · rw [← hk]; exact hsil
          · rw [← e]; exact hterm
          · rw [← e]; exact hps.trans hps2
      · have hm : more = false := by
          rcases after with ⟨t', a', h, -⟩ | ⟨-, h, -⟩
          · exact absurd ⟨t', a', h⟩ hed
          · exact h
        have e := stopE hm
        rw [← e] at hx
        have ho : o = fo := hx
        subst ho
        have hps : ps1 = ps2 := by
          rcases after with ⟨t', a', -, ⟨hm', -⟩ | ⟨-, -, h⟩⟩ | ⟨-, -, h⟩
          · rw [hm] at hm'; cases hm'
          · exact h
          · exact h
        exact .inl ⟨fun t a h => hed ⟨t, a, h⟩, _, _, sb, bu, fr, (arR, psR, wR, k1, none), .refl,
          ⟨hzR.going, hzR.blk, hzR.hbu, hzR.hsb, hzR.harm, chR, rfl⟩, hsil, hp,
          hk, nbif, i2, _, _, _, hterm, frE, by rw [← e]; dsimp only; rw [hps, hps2],
          by rw [← e]; dsimp only; rw [hps, hps2]⟩
    · -- the taken failure row
      rcases hp with hp | hp
      swap
      · -- a raised `CallBif` consumes a pair: one too many
        exfalso
        simp only at hp
        omega
      simp only at hl e2 hp hrow
      subst hl
      rcases tl with ⟨ho, rfl, rfl, rfl⟩ | ⟨h, -⟩
      swap
      · cases h
      have ho' : o = .Edge t a := (Option.some.inj ho).symm
      refine goOn t a ho' hp (fun hb => ⟨_, _, _, hsil, ?_⟩)
      have np1 : p1.next_pair = z1.2.1.next_pair := by
        rw [e2] at hp
        exact hp.trans hz1.symm
      rw [e2] at hb
      exact .taken bu z1.2.2.2.1 s1 ltb hrow np1 hb finR

/-- **From a row of the src walk to its exit or raise**, given that the accepted walk consumes no pair after it. -/
theorem walk_to_end (gR : RowFr f px) (gT : TermFr f px) {x xe : WSt}
    (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe)
    {ye} (last : walkBody f px pc xe = ok (done ye)) (fin : ArOK Ls xe.1) {fo : certcheck_mach.path_check.SrcOut}
    (hx : xe.2.2.2.1 = fo) (nbad : ∀ e, fo ≠ .Bad e) (nedge : ∀ t a, fo ≠ .Edge t a) (z : BState) (b : Nat)
    (hg : x.2.2.2.2.2 = true) (hbk : (pc.f_blocks.val[x.2.2.2.2.1.val]?.map (·.val)) = some b)
    (hz : z = (x.1, x.2.1, x.2.2.1, 0#usize, none) ∨ ∃ sb bu fr, RowAt f px pc x b sb bu fr z)
    (heq : z.2.1.next_pair.val = xe.2.1.next_pair.val) :
    ∃ x' b' sb bu fr z', Relation.ReflTransGen (ContStep (walkBody f px pc)) x x' ∧
      RowAt f px pc x' b' sb bu fr z' ∧
      Sil Ls f px b z.2.2.2.1.val (z.1, z.2.1, z.2.2.1) b' z'.2.2.2.1.val (z'.1, z'.2.1, z'.2.2.1) ∧
      z'.2.1.next_pair = z.2.1.next_pair ∧ ExitsAt f px sb bu z' xe.1 xe.2.1 fo := by
  rcases walk_to_last gR gT ch last fin hx nbad z b hg hbk hz heq with h | ⟨t, a, h, -⟩
  · exact h.2
  · exact absurd h (nedge t a)

/-- **At a block's terminator the walk goes on through it**: some `src_term` of it gives the walk's result, or an
edge. -/
theorem walk_at_term {x xe : WSt} (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe)
    {ye} (last : walkBody f px pc xe = ok (done ye)) {ts : ssa_sym.ssa.TermSym} (hx : xe.2.2.2.1 = .Exit ts)
    {z : BState} {bu : Std.Usize} {sb : BeamcCore.Opt.ssa.SsaBlock} (hg : x.2.2.2.2.2 = true)
    (hbk : (pc.f_blocks.val[x.2.2.2.2.1.val]?.map (·.val)) = some bu.val)
    (hz : z = (x.1, x.2.1, x.2.2.1, 0#usize, none) ∨ ∃ sb bu' fr, RowAt f px pc x bu.val sb bu' fr z)
    (hsb : f.blocks.val[bu.val]? = some sb) (hk : z.2.2.2.1.val = sb.instrs.val.length) :
    ∃ arm o ar' ps' w', certcheck_mach.path_check.src_term z.1 f px z.2.1 bu arm z.2.2.1 = ok (o, ar', ps', w') ∧
      (o = .Exit ts ∨ ∃ t a, o = .Edge t a) := by
  have nb : ∀ e, xe.2.2.2.1 ≠ .Bad e := by rw [hx]; intro e h; cases h
  rcases Relation.ReflTransGen.cases_head ch with rfl | ⟨x1, hs, rest⟩
  · exact (last_not_going last hg hbk).elim
  have nb1 := step_nb hs rest nb
  obtain ⟨ar, ps, w, out, bi, going⟩ := x
  obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, -, rfl⟩ := walk_cont hs
  simp only at hbk hz hg
  obtain ⟨bu1, ps2, ⟨hbi, arm, sb1, fr, nfail, arR, psR, wR, left, k1, hbu, harm, hsb1, hfr, -, chR,
    stop, tl⟩, after⟩ := src_block_spec hblk nb1
  have hbb : bu1 = bu := by
    apply UScalar.eq_of_val_eq
    rw [List.getElem?_eq_getElem hbi] at hbk
    simp only [Option.map_some, Option.some.injEq] at hbk
    rw [hbu]; exact hbk
  subst hbb
  obtain rfl : sb1 = sb := Option.some.inj (hsb1.symm.trans hsb)
  have hzR : RowAt f px pc (ar, ps, w, out, bi, going) bu1.val sb1 bu1 fr z :=
    rowAt_block hg hbk hsb harm hfr hz
  have chz := rtg_to_last hzR.rows chR (blk_stop stop)
  have ez : z = (arR, psR, wR, k1, left) := by
    rcases Relation.ReflTransGen.cases_head chz with e | ⟨d, h, -⟩
    · exact e
    · exfalso
      obtain ⟨a0, p0, w0, k0, l0⟩ := z
      have h1 : k0.val < (alloc.vec.Vec.len sb1.instrs).val := (blk_cont h).1
      have h2 : (alloc.vec.Vec.len sb1.instrs).val = sb1.instrs.val.length := rfl
      simp only at hk
      omega
  subst ez
  have hl : left = none := hzR.left
  rcases tl with ⟨h, -⟩ | ⟨-, -, ps3, st3, ⟨i2, -, ht⟩, -, -⟩
  · rw [hl] at h; cases h
  refine ⟨i2, o, _, _, _, ht, ?_⟩
  rcases after with ⟨t, a, rfl, -⟩ | ⟨-, hm, -⟩
  · exact .inr ⟨t, a, rfl⟩
  · subst hm
    rcases Relation.ReflTransGen.cases_head rest with e | ⟨x2, h2, -⟩
    · rw [← e] at hx; exact .inl hx
    · have := (walk_cont h2).1
      cases this

end Mono

/-! ## The target walk's end -/

/-- **The target walk's record at its end**: the src walk's log is the record held, and what it says of the open
epoch is what the target holds. -/
theorem end_epochs (R : Reads) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {stp : Std.U32} {e : opt_verify.seg.SegEnd}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false)) :
    Log psS0 = Log psT ∧ ar.nodes.val <+: arS0.nodes.val ∧ RecOk y.2.1.epoch.val psT ∧
      psS0.next_bar.val = psS0.next_pair.val := by
  obtain ⟨_, hpx, _, arE, stE, curE, stpE, eE, psE, qT, qE, run, hlog, preE, rk, hnb⟩ :=
    tgt_rest R ht (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hs
  have rest : Relation.ReflTransGen (MStep X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
      { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] })
      ((ar, st, cur, .End stp e, false), psT, qT) ((arE, stE, curE, .End stpE eE, false), psE, qE) := by
    rcases Relation.ReflTransGen.cases_head run with h | ⟨⟨m1, p1, q1⟩, h1, r1⟩
    · have : y.2.2.2.2 = false := congrArg (fun z => z.1.2.2.2.2) h
      rw [BeamcProofs.RouteB.Checker.Walk.iter_running hi] at this; cases this
    · cases h1 with
      | iter hi1 =>
        have hdet : m1 = (ar, st, cur, .End stp e, false) :=
          ControlFlow.cont.inj (Result.ok_injective (hi1.symm.trans hi))
        subst hdet
        exact r1
      | event _ _ =>
        have := BeamcProofs.RouteB.Checker.Walk.iter_running hi; cases this
  rcases Relation.ReflTransGen.cases_head rest with h | ⟨d, h, -⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, -⟩, rfl, -⟩ := h
    exact ⟨hlog, preE, rk, hnb⟩
  · exact absurd h (end_stuck d)

/-- **`Ok` at the path's end**: from the completed epochs (`EpsOk`) and the target's valuation of the open one,
at the walk state before the `End`. -/
theorem ok_at_end (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {stp : Std.U32} {e : opt_verify.seg.SegEnd}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false))
    {Zn : BeamcProofs.CertCheck.Region.Zones} {RT : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)} {P : WEnv → Prop}
    (coh : CohAtP P Zn RT hv cm ma vn npin psT.lits (y.1, y.2.1)) (fa : Facts y.1)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr hv .Term w v → valLane v = .Term)
    {b0 b k : Nat} {arS : BeamcCore.Opt.ssa_sym.sym.Arena} {psS : certcheck_mach.path_check.P} {Es : Env}
    (sy : SrcSync X pi b0 arS0 psS0 wS0 b k arS psS)
    (hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [])
    (side : ∀ E, P E → E.epoch = y.2.1.epoch.val ∧ EnvSpan X.linked Es psT.gc_epochs.val E ∧
      ∀ alv, certcheck_mach.path_check.alive_at psT y.2.1.epoch = ok alv → ∀ u ∈ alv.val,
        ((wArena y.1)[u.val]?.any isValueNode) = true → E.live u.val)
    (aliveLt : ∀ alv, certcheck_mach.path_check.alive_at psT y.2.1.epoch = ok alv →
      ∀ u ∈ alv.val, u.val < y.1.nodes.val.length)
    (envT : EnvTyped X.f Es) (link : ValLinkV arS arS vn Es)
    (noDeadVal : ∀ i t v, BeamcProofs.RouteB.Cut.Word.DeadRaw arS Es i t v → vn i = some (t, v) →
      ∀ u, arS.nodes.val[i]? ≠ some (.Val u))
    (eps : EpsOk X.linked X.f Es arS psS y.2.1.epoch.val)
    (typed : BeamcProofs.SsaSym.TypedOps X.f (absArena arS))
    (ltOk : ∀ ps : certcheck_mach.path_check.P, ps.lit_tuples = X.abi.lit_tuples →
      BeamcProofs.RouteB.Cut.Word.LitTuplesOk Es ps) :
    Ok X.linked X.f Es arS psS := by
  obtain ⟨hlog, pre0, rk, hnb⟩ := end_epochs R ht hs hpc hsg hi
  obtain ⟨okS, preS, hlS, -, -⟩ := src_sync_facts_of hA hs sy hnb (fun _ he => absurd he hne)
  have prey : y.1.nodes.val <+: ar.nodes.val := by
    obtain ⟨_, hpx, _, _, _, _, _, _, _, qT, _, -, -, -, -, -⟩ :=
      tgt_rest R ht (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hs
    exact rtg_grow R gcG (cfg := { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] })
      (b := ((ar, st, cur, certcheck_mach.Ev.End stp e, false), psT, qT))
      (Relation.ReflTransGen.single (.iter (ps := psT) (q := qT) hi)) (.inr fun _ h => by cases h)
  have pre := (prey.trans pre0).trans preS
  have hl := hlS.trans hlog
  simp only [Prod.mk.injEq] at hl
  obtain ⟨nov, bd, fu⟩ := okS
  obtain ⟨kidsS, wfS, linS⟩ := fu _ (List.prefix_refl _)
  obtain ⟨-, -, -, lb, E, ρ, φ, hc, -, -, lt, ll, vw, ci, -, -, evn, -, hP⟩ := coh
  obtain ⟨hE, es, hlv⟩ := side E hP
  have sameA : ∀ ep, certcheck_mach.path_check.alive_at psS ep = certcheck_mach.path_check.alive_at psT ep :=
    fun ep => BeamcProofs.RouteB.Cut.Word.alive_at_congr hl.2.2.2.2.1 ep
  have sameL : certcheck_mach.path_check.lits_at psS y.2.1.epoch =
      certcheck_mach.path_check.lits_at psT y.2.1.epoch := by
    simp only [certcheck_mach.path_check.lits_at, hl.2.1, hl.2.2.2.1]
  obtain ⟨arE, preSE, hvtE⟩ := prim_query_bar_bool_of_accepted hA hs
  have cur : EpochOk X.linked X.f Es arS psS y.2.1.epoch := by
    refine epochOk_of_coh_val pre (fu _ pre).1 kidsS wfS typed envT hc.pv hE ?_ ?_ lt ?_ lb ?_ ?_
      (es.sub fun g hg => by rw [hl.2.2.2.2.2.1]; exact hg)
      (fun alv ha u hu => ⟨aliveLt alv (sameA _ ▸ ha) u hu, hlv alv (sameA _ ▸ ha) u hu⟩) hc.fv ci.1
      (ltOk psS ((congrArg (·.2.2.2.2.2.2) hlS).trans (srcStart_litTuples hs)))
      (primBoolRun_of_valTypes pre hc.pv
        (fun j t v hj hv => by rw [evn] at hv; exact link j t v (Nat.lt_of_lt_of_le hj pre.length_le) hv)
        (fun j t v hd hv u => by rw [evn] at hv; exact noDeadVal j t v hd hv u)
        (fun w v hr => termL w v (BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono vw hr))
        envT
        (fun b cond v hb hop _ hres himm hvc =>
          hvtE b cond v (by rwa [← show psS.bars = psS0.bars from congrArg (·.1) hlS])
            hop hres himm
            (BeamcProofs.CertCheck.AddSound.prefix_getElem? ((prey.trans pre0).trans preSE) hvc)))
    · intro j t v hj hv
      rw [evn] at hv
      exact link j t v (Nat.lt_of_lt_of_le hj pre.length_le) hv
    · intro w v hr
      exact termL w v (BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono vw hr)
    · intro p hp
      exact ll p hp y.1 ⟨List.prefix_refl _, id⟩ fa.2.2.1 fa.2.2.2.1 fa.1
    · intro now hn p hp
      rw [sameL] at hn
      rw [litsAt_open rfl rk hn] at hp
      exact hp
    · intro step lit pol hm
      rw [hl.2.2.1] at hm
      exact (rk.1 _ hm).2 rfl
  refine ⟨kidsS, wfS, linS, eps.1, fun step0 lit0 pol0 ep hq _ => ?_⟩
  have hm := lit_ep_mem hq
  rw [hl.2.2.1] at hm
  rcases Nat.lt_or_eq_of_le (rk.1 _ hm).1 with h | h
  · exact eps.2 step0 lit0 pol0 ep hq h
  · obtain rfl : ep = y.2.1.epoch := UScalar.eq_of_val_eq h
    exact cur

/-! ## Both sides at the end -/

/-- **Both walks at the end of the path.** The source is at the walk's position of its last sync point; from there the
walk runs silently, with no barrier left to pair, to the terminator that exits or raises, which the source reaches, or
to the edge out of the path (`EdgesAt`), and the source has not moved. -/
theorem last_ready (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    {arS0 arE : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 psE : certcheck_mach.path_check.P} {wS0 wE : Std.U64}
    {fo : certcheck_mach.path_check.SrcOut} (nb : ∀ e, fo ≠ .Bad e)
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hwalk : certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE))
    (hsg : ci.val < X.segs.val.length) {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {stp : Std.U32} {e : opt_verify.seg.SegEnd}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false))
    {Es : Env} {Zn : BeamcProofs.CertCheck.Region.Zones} {RT : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)} {P : WEnv → Prop}
    (coh : CohAtP P Zn RT hv cm ma vn npin psT.lits (y.1, y.2.1)) (fa : Facts y.1)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr hv .Term w v → valLane v = .Term)
    (side : ∀ E, P E → E.epoch = y.2.1.epoch.val ∧ EnvSpan X.linked Es psT.gc_epochs.val E ∧
      ∀ alv, certcheck_mach.path_check.alive_at psT y.2.1.epoch = ok alv → ∀ u ∈ alv.val,
        ((wArena y.1)[u.val]?.any isValueNode) = true → E.live u.val)
    (aliveLt : ∀ alv, certcheck_mach.path_check.alive_at psT y.2.1.epoch = ok alv →
      ∀ u ∈ alv.val, u.val < y.1.nodes.val.length)
    {b0 b k : Nat} {arS : BeamcCore.Opt.ssa_sym.sym.Arena} {psS : certcheck_mach.path_check.P}
    {σs : State World} (sy : SrcRows X pi b0 arS0 psS0 wS0 b k arS psS)
    (hnp : psS.next_pair.val = psT.bars.val.length) (hmod : σs.currentModule = X.m)
    (hpcσ : σs.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + k)
    (env : BeamcProofs.SsaSym.Ext.EnvDenote (absArena arS) Es X.f X.entry psS σs.frame.regs (b, k))
    (S : Statics X Es) (link : ValLinkV arS arS vn Es)
    (noDeadVal : ∀ i t v, BeamcProofs.RouteB.Cut.Word.DeadRaw arS Es i t v → vn i = some (t, v) →
      ∀ u, arS.nodes.val[i]? ≠ some (.Val u))
    (eps : EpsOk X.linked X.f Es arS psS y.2.1.epoch.val)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach X.f (b, k))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σs)
    (typed : BeamcProofs.SsaSym.TypedOps X.f (absArena arS))
    (ltOk : ∀ ps : certcheck_mach.path_check.P, ps.lit_tuples = X.abi.lit_tuples →
      BeamcProofs.RouteB.Cut.Word.LitTuplesOk Es ps) :
    (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] →
    ((∀ t a, fo ≠ .Edge t a) ∧ ∃ (b' : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (bu : Std.Usize) (z : BState)
      (σ1 : State World) (tr : BeamcProofs.Spec.Trace),
      bu.val = b' ∧ X.f.blocks.val[b']? = some sb ∧
      ExitsAt X.f X.cert.paths.val[pi.val] sb bu z arE psE fo ∧ ArOK X.linked arE ∧
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr = [] ∧
      SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1 ∧
      BeamcProofs.SsaSym.Ext.ProcKeep σs σ1 ∧ ReadableSub z.2.1 psS) ∨
    ∃ (t : Std.U32) (a : alloc.vec.Vec Std.U32) (wS : Std.U64) (kk bi : Std.Usize) (gE : Bool),
      fo = .Edge t a ∧ kk.val = k ∧ ¬ RaiseEnd X.f X.cert.cut.paths.val[pi.val] ∧
      EdgesAt (Ls := X.linked) X.f X.cert.paths.val[pi.val] b (arS, psS, wS, kk, none) (arE, psE, wE, fo, bi, gE) t a ∧ ArOK X.linked arE ∧
      SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b k arS psS σs := by
  obtain ⟨hlog, -, -, hnb⟩ := end_epochs R ht hs hpc hsg hi
  intro hne
  have ok0 := ok_at_end R gcG hA ht hs hpc hsg hi coh fa termL (.inl sy) hne side aliveLt S.envT link noDeadVal eps typed ltOk
  have finE := fin_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalk
  -- every barrier was paired when the walk ended
  obtain ⟨_, _, arS0', psS0', wS0', fo', arE', psE', wE', hs', hwalk', -, hall⟩ := src_walk_of_accepted hA
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
  have ew := Result.ok_injective (hwalk.symm.trans hwalk')
  simp only [Prod.mk.injEq] at ew
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ew
  obtain ⟨hbar, -⟩ := hall nb
  obtain ⟨biE, gE, chE, last⟩ := src_walk_trace hwalk nb hne
  have hsyn := walk_cursors chE nb
  have hend : psS.next_pair.val = psE.next_pair.val := by
    have h1 := hsyn.2 hnb
    have h2 : psE.bars = psS0'.bars := congrArg (·.1) hsyn.log
    have h3 : psE.next_bar.val = psS0'.bars.val.length := by rw [hbar, h2]; rfl
    have h4 : psS0'.bars = psT.bars := congrArg (·.1) hlog
    simp only at h1
    rw [hnp, ← h1, h3, h4]
  obtain ⟨_, _, ⟨he, -⟩ | ⟨arB, psB, wB, out, bi, chB, hbk, hpos⟩⟩ := sy
  · exact absurd he hne
  have rest := rtg_to_last chB chE last
  obtain ⟨wS, kk, hkk, hz⟩ : ∃ (wS : Std.U64) (kk : Std.Usize), kk.val = k ∧
      (((arS, psS, wS, kk, none) : BState) = (arB, psB, wB, 0#usize, none) ∨
        ∃ sb bu fr, RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]
          (arB, psB, wB, out, bi, true) b sb bu fr (arS, psS, wS, kk, none)) := by
    rcases hpos with ⟨rfl, rfl, rfl⟩ | ⟨wS, kk, sb, arm, fr, bu, hbu, hsb, harm, hfr, chR, rfl⟩
    · exact ⟨wB, 0#usize, rfl, .inl rfl⟩
    · exact ⟨wS, kk, rfl, .inr ⟨sb, bu, fr, ⟨rfl, hbk, hbu, hsb, ⟨arm, harm, hfr⟩, chR, rfl⟩⟩⟩
  subst hkk
  rcases walk_to_last (rowFr _ _) (termFr _ _) rest last finE rfl nb (arS, psS, wS, kk, none) b rfl hbk hz hend with
    ⟨ne, x', b', sb, bu, fr, z, -, h2, h3, -, h5⟩ | ⟨t, a, hfo, h⟩
  · obtain ⟨σ1, tr, st1, er1, at1, pk1⟩ := sil_quiet S h3 σs ⟨hmod, hpcσ, env, reach, ok0, safe⟩
    exact .inl ⟨ne, b', sb, bu, z, σ1, tr, h2.hbu, h2.hsb, h5, finE, st1, er1, at1, pk1, sil_readableSub h3⟩
  · have nr : ¬ RaiseEnd X.f X.cert.cut.paths.val[pi.val] := fun hr => by
      have := (raise_pair_lt rest last hr hfo (arS, psS, wS, kk, none) b rfl hbk hz).1
      simp only at this
      omega
    exact .inr ⟨t, a, wS, kk, biE, gE, hfo, rfl, nr, h, finE, ⟨hmod, hpcσ, env, reach, ok0, safe⟩⟩

/-- **The source at its exit.** At a target step that raises the walk's `End`, with the source in the function
and the accepted src walk ending in an exit or a raise `fo`: the source runs, with no observable event, to the
terminator that leaves, no `LeftTerm`, where the walk's position and `Ok` hold. -/
theorem end_ready (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    {arS0 arE : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 psE : certcheck_mach.path_check.P} {wS0 wE : Std.U64}
    {fo : certcheck_mach.path_check.SrcOut} (nb : ∀ e, fo ≠ .Bad e) (nedge : ∀ t a, fo ≠ .Edge t a)
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hwalk : certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE))
    (hsg : ci.val < X.segs.val.length) {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {stp : Std.U32} {e : opt_verify.seg.SegEnd}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false))
    {Es : Env} {Zn : BeamcProofs.CertCheck.Region.Zones} {RT : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)} {P : WEnv → Prop}
    (coh : CohAtP P Zn RT hv cm ma vn npin psT.lits (y.1, y.2.1)) (fa : Facts y.1)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr hv .Term w v → valLane v = .Term)
    (side : ∀ E, P E → E.epoch = y.2.1.epoch.val ∧ EnvSpan X.linked Es psT.gc_epochs.val E ∧
      ∀ alv, certcheck_mach.path_check.alive_at psT y.2.1.epoch = ok alv → ∀ u ∈ alv.val,
        ((wArena y.1)[u.val]?.any isValueNode) = true → E.live u.val)
    (aliveLt : ∀ alv, certcheck_mach.path_check.alive_at psT y.2.1.epoch = ok alv →
      ∀ u ∈ alv.val, u.val < y.1.nodes.val.length)
    {b0 b k : Nat} {arS : BeamcCore.Opt.ssa_sym.sym.Arena} {psS : certcheck_mach.path_check.P}
    {σs : State World} (sy : SrcSync X pi b0 arS0 psS0 wS0 b k arS psS)
    (hnp : psS.next_pair.val = psT.bars.val.length) (hmod : σs.currentModule = X.m)
    (hpcσ : σs.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + k)
    (env : BeamcProofs.SsaSym.Ext.EnvDenote (absArena arS) Es X.f X.entry psS σs.frame.regs (b, k))
    (S : Statics X Es) (link : ValLinkV arS arS vn Es)
    (noDeadVal : ∀ i t v, BeamcProofs.RouteB.Cut.Word.DeadRaw arS Es i t v → vn i = some (t, v) →
      ∀ u, arS.nodes.val[i]? ≠ some (.Val u))
    (eps : EpsOk X.linked X.f Es arS psS y.2.1.epoch.val)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach X.f (b, k))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σs)
    (typed : BeamcProofs.SsaSym.TypedOps X.f (absArena arS))
    (ltOk : ∀ ps : certcheck_mach.path_check.P, ps.lit_tuples = X.abi.lit_tuples →
      BeamcProofs.RouteB.Cut.Word.LitTuplesOk Es ps) :
    ∃ (b' : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (bu : Std.Usize) (z : BState) (σ1 : State World)
      (tr : BeamcProofs.Spec.Trace),
      bu.val = b' ∧ X.f.blocks.val[b']? = some sb ∧
      ExitsAt X.f X.cert.paths.val[pi.val] sb bu z arE psE fo ∧ ArOK X.linked arE ∧
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr = [] ∧
      SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1 ∧
      BeamcProofs.SsaSym.Ext.ProcKeep σs σ1 ∧ ReadableSub z.2.1 psS := by
  have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
    intro he
    rcases BeamcProofs.RouteB.Checker.CutPathsOf.src_walk_empty hwalk he with ⟨_, _, h, -⟩ | ⟨_, h, -⟩
    · exact nedge _ _ h
    · exact nb _ h
  rcases sy with sy | ov
  swap
  · obtain ⟨t, a, h, -⟩ := src_over_end ov hwalk nb
    exact absurd h (nedge t a)
  rcases last_ready R gcG hA ht nb hs hpc hpx hwalk hsg hi coh fa termL side aliveLt sy hnp hmod hpcσ env S link noDeadVal eps
    reach safe typed ltOk hne with h | ⟨t, a, _, _, _, _, h, -⟩
  · exact h.2
  · exact absurd h (nedge t a)

/-! ## `Unreachable` -/

/-- `exit_ok` pairs the segment end `Unreachable` with the source's only. -/
theorem exit_ok_unreachable {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {t : ssa_sym.ssa.TermSym} {w w' : Std.U64}
    (h : certcheck_mach.path_check.exit_ok ar ps t .Unreachable w = ok (opt_verify.VALID, ar', w')) :
    t = .Unreachable := by
  have ne : certcheck.CC_END ≠ opt_verify.VALID := BeamcProofs.CertCheck.PathRank.valid_ne_end.symm
  unfold certcheck_mach.path_check.exit_ok at h
  cases t with
  | Unreachable => rfl
  | _ => (simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, Result.ok.injEq,
      Prod.mk.injEq] at h; exact absurd h.1 ne)

/-- `raise_ok` refuses it. -/
theorem raise_ok_unreachable {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {c : Std.U64} {r : Std.U32} {w w' : Std.U64}
    (h : certcheck_mach.path_check.raise_ok ar ps c r .Unreachable w = ok (opt_verify.VALID, ar', w')) : False := by
  have ne : certcheck.CC_END ≠ opt_verify.VALID := BeamcProofs.CertCheck.PathRank.valid_ne_end.symm
  unfold certcheck_mach.path_check.raise_ok at h
  simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, Result.ok.injEq,
    Prod.mk.injEq] at h
  exact ne h.1

/-- **The source is stuck at an `Unreachable` terminator.** -/
theorem unreachable_stuck {runtime : Runtime World} {code : FullSsa.Program}
    {names : BeamcProofs.Opt.Extracted.CoreToFullSsa.ExtCtx} {f : BeamcCore.Opt.ssa.SsaFunction} {base m : Nat}
    {entry : List BeamcCore.Opt.ssa.ValId} {link : BeamcProofs.Opt.Extracted.CoreToFullSsa.Link} {b : Nat}
    {blk : BeamcCore.Opt.ssa.SsaBlock} {s : State World}
    (rows : BeamcProofs.SsaSym.Ext.RowsAt names code m f base entry link b)
    (hb : f.blocks.val[b]? = some blk) (ht : blk.term = .Unreachable) (md : s.currentModule = m)
    (hpc : s.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc f base b + blk.instrs.val.length) :
    FullSsa.step runtime code s = .stuck := by
  obtain ⟨blk', rws, hb', hbe, hcode⟩ := rows
  rw [hb] at hb'
  cases hb'
  obtain ⟨hrl, -, back⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨row, hrow⟩ : ∃ row, rws[blk.instrs.val.length]? = some row :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have htb : BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt f base entry blk.term link
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc f base b + blk.instrs.val.length) = some row := by
    rcases back _ row hrow with ⟨i, hi, -⟩ | ⟨-, htb⟩
    · simp at hi
    · exact htb
  rw [ht] at htb
  simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.termExt,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.term, Option.map_some, Option.some.injEq] at htb
  subst htb
  rw [BeamcProofs.SsaSym.Ext.step_at (by rw [md, hpc]; exact hcode _ _ hrow)]
  rfl

/-- **The target walk of a running activation never stops at `Unreachable`**: its path pairs it with the source's
own `Unreachable`, where the source, safe, cannot be. -/
theorem no_unreachable (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {stp : Std.U32}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp .Unreachable, false))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT) (fa : Facts y.1)
    (lk : X.LinkOk) (lf : X.LitFacts)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) .Term w v →
      valLane v = .Term)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es) : False := by
  obtain ⟨_, hpx, arS0, psS0, wS0, fo, arE, psE, wE, e, hs, hwalk, hte, hp, -⟩ := src_walk_end hA
  obtain rfl := hte.of_iter ht hpc hsg hi
  -- the src walk exits with `Unreachable`
  obtain rfl : fo = .Exit .Unreachable := by
    cases fo with
    | Bad x =>
      exfalso
      obtain ⟨_, _, arS0', psS0', wS0', fo', arE', psE', wE', hs', hwalk', hbad, -⟩ := src_walk_of_accepted hA
      obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
      have ew := Result.ok_injective (hwalk.symm.trans hwalk')
      simp only [Prod.mk.injEq] at ew
      obtain ⟨rfl, -⟩ := ew
      have := hbad x rfl
      subst this
      exact src_walk_nv hwalk rfl
    | Edge t a => obtain ⟨b, a', h⟩ := hp; cases h
    | Exit t => obtain ⟨_, _, h, -⟩ := hp; rw [exit_ok_unreachable h]
    | Raise c r => obtain ⟨_, _, h, -⟩ := hp; exact (raise_ok_unreachable h).elim
  obtain ⟨Zn, vn, npin, coh, -, -, -, ⟨-, al⟩, src, -⟩ := hb
  replace src := BeamcProofs.CertCheck.CutWalk.srcPart_of_stop R ht hpc hsg hi (.inl ⟨_, _, rfl⟩) src
  rcases src arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, σp, sil, sy, hnp, hmod, hpcσ, env, envT, hlit,
    hnames, ⟨link, -⟩, hnd, -, eps, reach, safe⟩ |
    ⟨hpx', bu, sb, arZ, arS, psZ, psS, arm, w, w', rs, r, Es, hsb, ⟨sy, -, -⟩, hterm, hrs, -⟩
  · -- the source is in the function: it comes to the `Unreachable`
    have S := stat Es envT hlit hnames
    obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma pi ar0 w0)
      (Vw := ViewFacts X.f Zn npin y.1 y.2.1) rfl al (List.prefix_refl _) hlit hnames
    obtain ⟨b', sb, bu, z, σ1, tr, hbu, hsb, ⟨hk, nbif, arm, ar', ps', w', hterm, -⟩, -, -, -, at1, -, -⟩ :=
      end_ready R gcG hA ht (fun _ h => by cases h) (fun _ _ h => by cases h) hs hpc hpx hwalk hsg hi coh fa termL
        side aliveLt sy hnp hmod hpcσ env S link (fun i t v hd hv u => (hnd i t v hd hv).2 u) eps reach safe.1
        (typed_of_accepted hA _ _ _ hs _ _ _ _ sy)
        (fun _ h => litTuplesOk_of_facts lf hlit hnames.1 h)
    subst hbu
    obtain ⟨uses, ops, -, -, -, -, hts, -, hsh⟩ := src_term_exit hterm hsb nbif
    have hrt : sb.term = .Unreachable := by
      have h := BeamcProofs.SsaSym.Ext.term_sym_eq hts
      generalize sb.term = t at h ⊢
      cases t <;> simp_all [BeamcProofs.SsaSym.Ext.absTermSym, BeamcProofs.SsaSym.termSym]
    exact BeamcProofs.SsaSym.Ext.safeFrom_now at1.safe
      (unreachable_stuck (S.rows _ (List.getElem?_eq_some_iff.mp hsb).1) hsb hrt at1.md (by rw [at1.pc, hk]))
  · -- the source has left by a tail BIF: the walk exits with its result, no `Unreachable`
    have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
      intro he
      rcases BeamcProofs.RouteB.Checker.CutPathsOf.src_walk_empty hwalk he with ⟨_, _, h, -⟩ | ⟨_, h, -⟩ <;> cases h
    have nb : ∀ e, (certcheck_mach.path_check.SrcOut.Exit .Unreachable) ≠ .Bad e := by intro e h; cases h
    obtain ⟨biE, gE, chE, last⟩ := src_walk_trace hwalk nb hne
    obtain ⟨_, _, ⟨he, -⟩ | ⟨arB, psB, wB, out, bi, chB, hbk, hpos⟩⟩ := sy
    · exact absurd he hne
    have rest := rtg_to_last chB chE last
    obtain ⟨wS, kk, hkk, hz⟩ : ∃ (wS : Std.U64) (kk : Std.Usize), kk.val = sb.instrs.val.length ∧
        (((arZ, psZ, wS, kk, none) : BState) = (arB, psB, wB, 0#usize, none) ∨
          ∃ sb bu' fr, RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]
            (arB, psB, wB, out, bi, true) bu.val sb bu' fr (arZ, psZ, wS, kk, none)) := by
      rcases hpos with ⟨h0, rfl, rfl⟩ | ⟨wS, kk, sb', arm', fr, bu', hbu, hsb', harm, hfr, chR, hk⟩
      · exact ⟨wB, 0#usize, by rw [h0]; rfl, .inl rfl⟩
      · exact ⟨wS, kk, hk, .inr ⟨sb', bu', fr, ⟨rfl, hbk, hbu, hsb', ⟨arm', harm, hfr⟩, chR, rfl⟩⟩⟩
    obtain ⟨arm2, o, ar2, ps2, w2, hterm2, ho⟩ := walk_at_term rest last rfl rfl hbk hz hsb hkk
    simp only at hterm2
    -- the block's terminator returns
    by_cases hbif : BeamcProofs.SsaSym.Ext.LeftTerm sb.term
    · rcases ho with rfl | ⟨t, a', rfl⟩
      · obtain ⟨_, _, _, _, _, _, -, -, h, -⟩ := src_term_left hterm2 hsb hbif
        simp [BeamcProofs.SsaSym.Ext.absTermSym] at h
      · rcases (src_term_edge hterm2 hsb).2 with (⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩) | ⟨_, _, _, _, _, h⟩ | ⟨_, h⟩ <;>
          (rw [h] at hbif; rcases hbif with ⟨_, _, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h')
    · have nbif := hbif
      obtain ⟨_, ops, -, -, -, -, hts, -⟩ := src_term_exit hterm hsb nbif
      have h := BeamcProofs.SsaSym.Ext.term_sym_eq hts
      rcases ho with rfl | ⟨t, a', rfl⟩
      · obtain ⟨_, ops2, -, -, -, -, hts2, -⟩ := src_term_exit hterm2 hsb nbif
        have h2 := BeamcProofs.SsaSym.Ext.term_sym_eq hts2
        generalize sb.term = t at h h2
        cases t <;> simp_all [BeamcProofs.SsaSym.Ext.absTermSym, BeamcProofs.SsaSym.termSym]
      · rcases (src_term_edge hterm2 hsb).2 with (⟨_, _, h'⟩ | ⟨_, _, _, _, _, h'⟩) | ⟨_, _, _, _, _, h'⟩ | ⟨_, h'⟩ <;>
          (rw [h'] at h; simp [BeamcProofs.SsaSym.Ext.absTermSym, BeamcProofs.SsaSym.termSym] at h)

end BeamcProofs.CertCheck.CutWalk

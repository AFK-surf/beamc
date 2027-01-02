import BeamcProofs.CertCheck.CutStart
import BeamcProofs.CertCheck.SrcTrace
import BeamcProofs.CertCheck.SegprodLinkWalk
import BeamcProofs.CertCheck.TailEntry
import BeamcProofs.RouteB.E2.Unentered
import BeamcProofs.CertCheck.PendPin
import BeamcProofs.CertCheck.FactDefs
import BeamcProofs.CertCheck.WalkSide
import BeamcProofs.CertCheck.RegsIn
import BeamcProofs.CertCheck.MovedDefs
import BeamcProofs.RouteB.Checker.EpochOk
import BeamcProofs.RouteB.Checker.SrcSilent
import BeamcProofs.RouteB.Checker.SideOf

/-! # The cut walk invariant (LV, CUT-SWITCH `Checked.Inv`)

`Inv X entryCsr pin c π i σs σt`: for **every accepted path** of cut `c` that made the choices `π`
before its step `i` (its arm trace `tr`, rule 3), the run's walk state at index `i` is coherent
with the two states:

* tgt: the target walk after `i` iterations (`WalkRun`, from the run's `StartRun` and
  `paired_results`) satisfies V2's `CohAtE` with the reads of `σt.m`, the entry CSRs being
  `entryCsr`, the entry stack pointer and `ctx` word those of `pin`, its heap view below `σt`'s
  (`HeapView.Le`; the view itself changes at each collection, so only the contract pins it);
* src: the src walk of the same run has reached the row boundary after the barrier pairs the tgt
  walk recorded so far (`SrcSync`), whose environment denotes the registers of the path's source state, `σs` or one
  a silent run further (`Lag`; `EnvDenote`, P2),
  is typed, linked to the tgt valuation (`ValLink`), satisfies the decision invariant `Ok` (B3),
  and that state is at that row (`PReach`, `SafeFrom`).

As the contract, it quantifies over runs: each path reruns the walk in its own arena, and, as the
contract, it assumes `Facts` of the run's arena (`arena_facts_ok` checks the final arena of one
`check_mach` run; its prefixes inherit it, an arbitrary accepted start arena does not). -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.SsaSym
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc Link)
open BeamcProofs.CertCheck.ArmsReach (ArmRun)
open BeamcProofs.CertCheck.CutShape (choiceAt)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.RouteB.Checker.MachInv

variable {World : Type}

/-- What `check_mach` checks of the arena a listed path ends in (`arena_facts_ok` on the run's last arena, which
the path's arena is a prefix of: `CheckMachAll`), with room for the source walk's fresh nodes; every
operation node's operands have its code's lanes (SRC-TYPED); no value has two leaves (`ValUniq`); and every
literal address in it is one of `S`, the literals the image has an address for (LITS-IN; `X.linked`). -/
def EndFacts (f : BeamcCore.Opt.ssa.SsaFunction) (S : Nat → Prop) (a : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  BeamcProofs.CertCheck.Walk.Facts a ∧ a.nodes.val.length + 4 < 4294967295 ∧
    BeamcProofs.SsaSym.TypedOps f (absArena a) ∧ BeamcProofs.CertCheck.Walk.ValUniq a ∧
    BeamcProofs.RouteB.Cut.Word.LitsIn S a ∧ a.nodes.val.length ≤ 2 ^ 20

/-- **Certificate path `pi` starts at cut `ci`** (rule 4: `path_of_cut`, the cut `find_cut` gives for its block).
`path` itself takes `ci` as given; `check_mach` runs it at this one only, so a path has one cut and its run's
prophecies are of one walk (`RunProph.CutOfPath.unique`). -/
def CutOfPath (X : CutCtx World) (pi ci : Std.Usize) : Prop :=
  certcheck_mach.path_check.path_of_cut X.cert.cut pi ci = ok true ∧ ci.val < 2 ^ 32

/-- Certificate path `pi`, started at its cut `ci`, is accepted from arena `ar0` and work `w0`, `ar0` grew out of the
producer's arena (`X.arP`, in which the segments' nodes are: `check_mach` starts from it), and the arena it ends
in is well formed, in bounds and typed, with linked literals only (`EndFacts`), every register it reads being a role
(`reg_leaves_ok` on `check_mach`'s last arena). -/
def Accepted (X : CutCtx World) (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (w0 : Std.U64) : Prop :=
  ∃ ar' w', certcheck_mach.path_check.path ar0 X.f X.segs X.cert pi ci X.bifs X.abi w0 =
    ok (opt_verify.VALID, ar', w') ∧ EndFacts X.f X.linked ar' ∧ X.arP.nodes.val <+: ar0.nodes.val ∧
    CutOfPath X pi ci ∧
    BeamcProofs.CertCheck.RegsIn.LeavesIn (fun r => ∃ q ∈ (alloc.vec.Vec.deref X.abi.reg_roles).val, q.val = r) ar'

/-- The path's arm trace (rule 3, `ArmsReach.ArmRun`): its step index and choice per step. -/
def PathTrace (X : CutCtx World) (pi ci : Std.Usize) (tr : List (Nat × Nat)) : Prop :=
  ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length),
    ArmRun X.segs.val[ci.val] 0 (X.cert.cut.paths.val[pi.val]).g_arms.val tr

/-- `apply_src_projs` only grows the arena, updates `terms`/`tags`/`sizes` on `MState`, and updates
`src_proj_words` on `P`. -/
theorem apply_src_projs_fields {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st1 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P} {at_ : Std.U32}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar1, st1, ps1)) :
    ar.nodes.val <+: ar1.nodes.val ∧ (ar.overflow = true → ar1.overflow = true) ∧
    (∃ ts tg sz, st1 = { st with terms := ts, tags := tg, sizes := sz }) ∧
    (∃ ws, ps1 = { ps with src_proj_words := ws }) := by
  unfold certcheck_mach.path_check.apply_src_projs at h
  obtain ⟨⟨a', s', w'⟩, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  refine ⟨?_, ?_, ?_, ⟨w', rfl⟩⟩
  · unfold certcheck_mach.path_check.apply_src_projs_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun y => ar.nodes.val <+: y.1.nodes.val)
      (fun y => ar.nodes.val <+: y.1.nodes.val) ?_ ?_ _ _ (List.prefix_refl _) hl
    · rintro ⟨a, s, ws, kl, j⟩ x' p step
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
      split at step
      · peel_bind step as q; peel_bind step as ⟨a1, s1, ws1, kl1⟩ with hbr; peel_bind step as j1
        ok_inj step; subst step
        split at hbr
        · peel_bind hbr as bk; peel_bind hbr as ⟨s2, w1⟩
          change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a1, s1, ws1, kl1) at hbr
          split at hbr
          · peel_bind hbr as b'; peel_bind hbr as v3; peel_bind hbr as b1'; peel_bind hbr as v4
            peel_bind hbr as v5; peel_bind hbr as i1'
            obtain ⟨⟨k, a2⟩, himm, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨⟨ad, a3⟩, hadd, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨⟨l, a4⟩, hint, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            peel_bind hbr as v6
            have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3
            exact p.trans ((BeamcProofs.CertCheck.AddSound.imm_grows himm).1.trans
              ((BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) hadd).1.trans
                (BeamcProofs.CertCheck.AddSound.intern_grows hint).1))
          · peel_bind hbr as kl2
            have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3; exact p
        · have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3; exact p
      · simp at step
    · rintro ⟨a, s, ws, kl, j⟩ y p step
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
      split at step
      · peel_bind step as q; peel_bind step as ⟨a1, s1, ws1, kl1⟩; peel_bind step as j1; simp at step
      · ok_inj step; subst step; exact p
  · unfold certcheck_mach.path_check.apply_src_projs_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun y => ar.overflow = true → y.1.overflow = true)
      (fun y => ar.overflow = true → y.1.overflow = true) ?_ ?_ _ _ id hl
    · rintro ⟨a, s, ws, kl, j⟩ x' ho step
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
      split at step
      · peel_bind step as q; peel_bind step as ⟨a1, s1, ws1, kl1⟩ with hbr; peel_bind step as j1
        ok_inj step; subst step
        split at hbr
        · peel_bind hbr as bk; peel_bind hbr as ⟨s2, w1⟩
          change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a1, s1, ws1, kl1) at hbr
          split at hbr
          · peel_bind hbr as b'; peel_bind hbr as v3; peel_bind hbr as b1'; peel_bind hbr as v4
            peel_bind hbr as v5; peel_bind hbr as i1'
            obtain ⟨⟨k, a2⟩, himm, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨⟨ad, a3⟩, hadd, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨⟨l, a4⟩, hint, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            peel_bind hbr as v6
            have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3
            exact fun h => (BeamcProofs.CertCheck.AddSound.intern_grows hint).2
              ((BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) hadd).2.1
                ((BeamcProofs.CertCheck.AddSound.imm_grows himm).2 (ho h)))
          · peel_bind hbr as kl2
            have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3; exact ho
        · have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3; exact ho
      · simp at step
    · rintro ⟨a, s, ws, kl, j⟩ y ho step
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
      split at step
      · peel_bind step as q; peel_bind step as ⟨a1, s1, ws1, kl1⟩; peel_bind step as j1; simp at step
      · ok_inj step; subst step; exact ho
  · unfold certcheck_mach.path_check.apply_src_projs_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun y => ∃ ts tg sz, y.2.1 = { st with terms := ts, tags := tg, sizes := sz })
      (fun y => ∃ ts tg sz, y.2.1 = { st with terms := ts, tags := tg, sizes := sz })
      ?_ ?_ _ _ ⟨st.terms, st.tags, st.sizes, by cases st; rfl⟩ hl
    · rintro ⟨a, s, ws, kl, j⟩ x' ⟨ts, tg, sz, hs⟩ step
      dsimp only at hs
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
      split at step
      · peel_bind step as q; peel_bind step as ⟨a1, s1, ws1, kl1⟩ with hbr; peel_bind step as j1
        ok_inj step; subst step
        split at hbr
        · peel_bind hbr as bk; peel_bind hbr as ⟨s2, w1⟩ with hw1
          have es2 : s2 = s := by
            split at hw1
            · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
            · peel_bind hw1 as w_p
              split at hw1
              · peel_bind hw1 as w2; exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
              · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
          change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a1, s1, ws1, kl1) at hbr
          split at hbr
          · peel_bind hbr as b'; peel_bind hbr as v3
            peel_bind hbr as b1'; peel_bind hbr as v4
            peel_bind hbr as v5; peel_bind hbr as i1'
            peel_bind hbr as ⟨k, a2⟩; peel_bind hbr as ⟨ad, a3⟩; peel_bind hbr as ⟨l, a4⟩
            peel_bind hbr as v6
            have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
            exact ⟨v3, v4, v5, by rw [es2, hs]⟩
          · peel_bind hbr as kl2
            have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
            exact ⟨ts, tg, sz, by rw [es2, hs]⟩
        · have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
          exact ⟨ts, tg, sz, hs⟩
      · simp at step
    · rintro ⟨a, s, ws, kl, j⟩ y hI step
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
      split at step
      · peel_bind step as q; peel_bind step as ⟨a1, s1, ws1, kl1⟩; peel_bind step as j1; simp at step
      · ok_inj step; subst step; exact hI

/-- The source start block passed to `smf_cur_init` for cut `ci`. -/
def startBlkOf (cert : BeamcCore.Opt.certfmt.Cert) (ci : Std.Usize) : Std.Usize :=
  if h : ci.val < cert.cut.cuts.val.length then
    UScalar.cast .Usize (cert.cut.cuts.val[ci.val].2)
  else core.num.Usize.MAX

/-- **The tgt walk of path `pi` from `(ar0, w0)` at index `i`**: state `y` and record `psT` after
`i` walk iterations from the run's start (`StartRun`, then `paired_results`, `term_results`,
`src_projs`, `apply_src_projs`), with the deterministic `SmfCtx` and `SmfState` cursor/work state. -/
def TgtAt (X : CutCtx World) (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (w0 : Std.U64) (i : Nat) (y : BeamcProofs.RouteB.Checker.Walk.WState)
    (psT : certcheck_mach.path_check.P) (lits : certcheck_word.Lits) : Prop :=
  ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hs : ci.val < X.segs.val.length),
  ∃ w1 ar3 st stM env rd ar4 br bf tr sp ar4s st2s ps0 al smf0 q,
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
      ps0 (smf0, w1) i y psT q

/-- **The src walk's start in path `pi`'s run from `(ar0, w0)`**: `path` runs the tgt walk to its end
(`path_loop1`), reads the heap register, takes the young-generation start `heap0` (when room is
left) and the room from the tgt state (W_ALLOC-ROOM), and starts `src_walk` from the end's `P` with
the tgt epoch, memory, heap words and room, as main's `path` does. (`st0` / `MState.new` is kept
from the former second read and constrains nothing.) -/
def SrcStart (X : CutCtx World) (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (w0 : Std.U64) (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena) (psS0 : certcheck_mach.path_check.P)
    (wS0 : Std.U64) : Prop :=
  ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hs : ci.val < X.segs.val.length),
  ∃ w1 ar3 st stM env rd lits ar4 br bf tr sp ar4s st2s ps0 ar5 st3 ps cur tend mem ar6 st4 heap st5 heap0 st0 st6 room al,
    StartRun X.f X.cert X.abi X.bifs ci.val ar0 w0 w1 ar3 st env rd lits ∧
    AliveRun X.f X.cert X.abi ci.val ar0 al ∧
    certcheck_mach.path_check.paired_results ar3 X.f X.cert.cut.paths.val[pi.val]
      X.cert.paths.val[pi.val] (alloc.vec.Vec.deref rd) = ok (some br, ar4) ∧
    certcheck_mach.path_check.term_results ar4 X.f (alloc.vec.Vec.deref br) = ok tr ∧
    BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 X.f X.cert ci st = ok stM ∧
    alloc.slice.Slice.to_vec (BuiltinClone (Std.U32 × Std.U32 × Std.Usize)) X.bifs = ok bf ∧
    certcheck_mach.path_check.src_projs X.f X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] = ok sp ∧
    certcheck_mach.path_check.apply_src_projs ar4 stM { startP env rd lits bf br tr al X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp } ssa_sym.sym.NONE = ok (ar4s, st2s, ps0) ∧
    (∃ smf,
      certcheck_mach.path_check.smf_cur_init ar4s X.f st2s (startBlkOf X.cert ci)
        X.cert.cut.paths.val[pi.val] = ok smf ∧
      certcheck_mach.path_check.path_loop1 ar4s X.f.id X.f.mod_atom X.f.fun_atom X.f.arity X.f.conv
        X.f.param_types X.f.ret_types X.f.blocks X.f.val_types w1 X.cert.cut.paths.val[pi.val]
        X.cert.paths.val[pi.val] X.segs.val[ci.val] st2s
        opt_verify.VALID ps0 smf { step := 0#u32, choice := 0#u32 } none true =
        ok (ar5, wS0, X.cert.cut.paths.val[pi.val], st3, opt_verify.VALID, ps, cur, tend)) ∧
    alloc.vec.CloneVec.clone (BuiltinClone (Std.U32 × Std.U8 × Std.U32)) st3.mem = ok mem ∧
    (if X.abi.heap_reg = ssa_sym.sym.NONE then Result.ok (ar5, st3, ssa_sym.sym.NONE)
      else do
        let (i8, ar8, st5) ← certcheck_mach.reg_get ar5 st3 X.abi.heap_reg
        Result.ok (ar8, st5, i8)) = Result.ok (ar6, st4, heap) ∧
    certcheck_mach.MState.new = Result.ok st0 ∧
    (if X.abi.heap_reg = ssa_sym.sym.NONE then Result.ok (st4, ssa_sym.sym.NONE)
      else do
        let i7 ← if st4.room <= 0#i64 then Result.ok ssa_sym.sym.NONE else Result.ok st4.heap0
        Result.ok (st4, i7)) = Result.ok (st5, heap0) ∧
    (if heap0 = ssa_sym.sym.NONE then Result.ok (st5, 0#i64) else Result.ok (st5, st5.room)) =
      Result.ok (st6, (room : Std.I64)) ∧
    arS0 = ar6 ∧
    psS0 = { ps with epoch := st3.epoch, mem := mem, heap := heap, heap0 := heap0, room := room,
                       moved := st3.moved, past := st3.past }

/-- **The src walk of path `pi` at a row boundary**: after `src_walk`'s start `(arS0, psS0, wS0)`
(the run's, from `path`), blocks `0 … bi-1` and rows `0 … k-1` of block `bi`, in state
`(arS, psS)`. -/
def SrcRows (X : CutCtx World) (pi : Std.Usize) (b0 : Nat) (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (psS0 : certcheck_mach.path_check.P) (wS0 : Std.U64) (b k : Nat)
    (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (psS : certcheck_mach.path_check.P) : Prop :=
  ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length),
    -- a path without src blocks: the src stays at row `0` of the start cut's block
    (X.cert.cut.paths.val[pi.val].f_blocks.val = [] ∧ b = b0 ∧ k = 0 ∧ arS = arS0 ∧ psS = psS0) ∨
    ∃ arB psB wB out bi,
      Relation.ReflTransGen
        (ContStep (walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]))
        (arS0, psS0, wS0, certcheck_mach.path_check.SrcOut.Bad certcheck.CC_END, 0#usize, true)
        (arB, psB, wB, out, bi, true) ∧
      (X.cert.cut.paths.val[pi.val].f_blocks.val[bi.val]?.map (·.val)) = some b ∧
      -- at the block's start
      ((k = 0 ∧ arS = arB ∧ psS = psB) ∨
      -- or after its rows `0 … k-1`
       ∃ wS kk, ∃ (sb : BeamcCore.Opt.ssa.SsaBlock), ∃ arm fr bu,
        bu.val = b ∧ X.f.blocks.val[b]? = some sb ∧
        X.cert.cut.paths.val[pi.val].f_arms.val[bi.val]? = some arm ∧
        opt_verify.cut.failure_row sb arm = ok fr ∧
        Relation.ReflTransGen
          (ContStep (blkBody X.f X.cert.paths.val[pi.val] bu fr (alloc.vec.Vec.len sb.instrs)))
          (arB, psB, wB, 0#usize, none) (arS, psS, wS, kk, none) ∧ kk.val = k)

/-- **The src walk of path `pi` is over, by a raise** (U1): its last block was left at a `CallBif` along the exception
edge (`RaiseEnd`), which takes no argument. The source is in the edge's block `t` already, at row 0, and the target path
still has its branch on the call's answer, and what follows, to run to its end cut. -/
def SrcOver (X : CutCtx World) (pi : Std.Usize) (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (psS0 : certcheck_mach.path_check.P) (wS0 : Std.U64) (b k : Nat)
    (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (psS : certcheck_mach.path_check.P) : Prop :=
  ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (w : Std.U64) (t : Std.U32) (a : alloc.vec.Vec Std.U32) (bi : Std.Usize) (going : Bool),
    Relation.ReflTransGen
      (ContStep (walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]))
      (arS0, psS0, wS0, certcheck_mach.path_check.SrcOut.Bad certcheck.CC_END, 0#usize, true)
      (arS, psS, w, certcheck_mach.path_check.SrcOut.Edge t a, bi, going) ∧
    walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]
      (arS, psS, w, certcheck_mach.path_check.SrcOut.Edge t a, bi, going) =
      ok (done (certcheck_mach.path_check.SrcOut.Edge t a, arS, psS, w)) ∧
    a.val = [] ∧ RaiseEnd X.f X.cert.cut.paths.val[pi.val] ∧ b = t.val ∧ k = 0

/-- **Where the src walk of path `pi` is**: at a row boundary of the path (`SrcRows`), or past its last block, which a
raise left (`SrcOver`). -/
def SrcSync (X : CutCtx World) (pi : Std.Usize) (b0 : Nat) (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (psS0 : certcheck_mach.path_check.P) (wS0 : Std.U64) (b k : Nat)
    (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (psS : certcheck_mach.path_check.P) : Prop :=
  SrcRows X pi b0 arS0 psS0 wS0 b k arS psS ∨ SrcOver X pi arS0 psS0 wS0 b k arS psS

/-- `ValLink` over a value-node meaning `vn` (the valuation's `valNode`, P1 / LV 12-19),
allowing `DeadRaw` dummy raw-word entries on unvalued `MapGetElements` miss slots. -/
def ValLinkV (arT arS : BeamcCore.Opt.ssa_sym.sym.Arena)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)) (Es : Env) : Prop :=
  ∀ i t v, i < arT.nodes.val.length → vn i = some (t, v) →
    denote (absArena arS) Es i = some v ∨ BeamcProofs.RouteB.Cut.Word.DeadRaw arS Es i t v

/-- The value nodes `vn` gives a meaning are nodes of `ar`. -/
def VnIn (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)) : Prop :=
  ∀ i x, vn i = some x → i < ar.nodes.val.length

/-- Node `x` is a result of a `MapGetElements` barrier recorded in `ps.bars`. -/
def IsMapGetRes (ps : certcheck_mach.path_check.P) (x : Nat) : Prop :=
  ∃ bar ∈ ps.bars.val, bar.op = certcheck_mach.path_check.B_PRIM ∧
    bar.imm.val[0]? = some 11#u64 ∧ ∃ r ∈ bar.results.val, r.val = x

/-- Every `DeadRaw` entry in `vn` belongs to a `MapGetElements` barrier result and is never a `.Val u` leaf. -/
def DeadIsMapGet (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (_psS psT : certcheck_mach.path_check.P)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)) (Es : Env) : Prop :=
  ∀ i t v, BeamcProofs.RouteB.Cut.Word.DeadRaw arS Es i t v → vn i = some (t, v) →
    IsMapGetRes psT i ∧ ∀ u, arS.nodes.val[i]? ≠ some (.Val u)

/-- `DeadRaw` contradicts `denote = some v'`. -/
theorem deadRaw_not_denote {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {Es : Env} {i : Nat}
    {t : BeamcCore.Opt.ssa.ValType} {v v' : BeamcProofs.Spec.FullVal}
    (hd : BeamcProofs.RouteB.Cut.Word.DeadRaw ar Es i t v)
    (heq : denote (absArena ar) Es i = some v') : False := by
  obtain ⟨-, -, ⟨u, hu, hn⟩ | ⟨k, hk, hn⟩⟩ := hd
  · rw [denote.eq_def] at heq
    simp only [absArena, List.getElem?_map, hu, Option.map_some, BeamcProofs.SsaSym.Ext.absNode] at heq
    simp [hn] at heq
  · rw [denote.eq_def] at heq
    simp only [absArena, List.getElem?_map, hk, Option.map_some, BeamcProofs.SsaSym.Ext.absNode] at heq
    simp [hn] at heq

/-- `DeadIsMapGet` survives arena extension and unchanged `psS` / `psT` bar list. -/
theorem DeadIsMapGet.grow {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {psS psT : certcheck_mach.path_check.P}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {Es : Env}
    (pre : ar.nodes.val <+: ar'.nodes.val) (hin : VnIn ar vn) (h : DeadIsMapGet ar psS psT vn Es) :
    DeadIsMapGet ar' psS psT vn Es := by
  intro i t v hd hv
  have hi : i < ar.nodes.val.length := hin i _ hv
  have hd0 : BeamcProofs.RouteB.Cut.Word.DeadRaw ar Es i t v := by
    obtain ⟨ht, hw, ⟨u, hu, hnl⟩ | ⟨k, hk, hfn⟩⟩ := hd
    · have hl : ar.nodes.val[i]? = some (.Val u) := by
        have h0 := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre (List.getElem?_eq_getElem hi)
        rw [h0] at hu
        rw [List.getElem?_eq_getElem hi, Option.some.inj hu]
      exact ⟨ht, hw, .inl ⟨u, hl, hnl⟩⟩
    · have hl : ar.nodes.val[i]? = some (.Fresh k) := by
        have h0 := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre (List.getElem?_eq_getElem hi)
        rw [h0] at hk
        rw [List.getElem?_eq_getElem hi, Option.some.inj hk]
      exact ⟨ht, hw, .inr ⟨k, hl, hfn⟩⟩
  obtain ⟨hmg, hleaf⟩ := h i t v hd0 hv
  refine ⟨hmg, fun u hu => hleaf u ?_⟩
  have h0 := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre (List.getElem?_eq_getElem hi)
  rw [h0] at hu
  rw [List.getElem?_eq_getElem hi, Option.some.inj hu]

/-- Over a longer src arena the link stays: `vn` names no new node. -/
theorem ValLinkV.grow {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {Es : Env}
    (pre : ar.nodes.val <+: ar'.nodes.val) (hin : VnIn ar vn) (h : ValLinkV ar ar vn Es) :
    ValLinkV ar' ar' vn Es ∧ VnIn ar' vn := by
  have pa : absArena ar <+: absArena ar' := by
    obtain ⟨t, ht⟩ := pre
    exact ⟨t.map BeamcProofs.SsaSym.Ext.absNode, by simp [absArena, ← ht]⟩
  refine ⟨fun i t v _ hv => ?_, fun i x hv => Nat.lt_of_lt_of_le (hin i x hv) pre.length_le⟩
  have hi := hin i _ hv
  rcases h i t v hi hv with hd | ⟨ht, hw, ⟨u, hu, hnl⟩ | ⟨k, hk, hfn⟩⟩
  · left; rw [denote_prefix Es pa i (by simpa [absArena] using hi)]; exact hd
  · right; exact ⟨ht, hw, .inl ⟨u, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hu, hnl⟩⟩
  · right; exact ⟨ht, hw, .inr ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk, hfn⟩⟩

/-- **The producer's calls** (SEGPROD, P4; reviewer B P1 on #1989, 12-19 18:00): the machine
function the producer read and, per segment, the call that pushed each step (`SegprodTrace.Inv`'s
`C`, from `produce_link`). A static prophecy fixed by the caller like `E` / `cm` / `ma`: `Inv`
does not determine `C`, so the machine position and the empty-step count are stated for this one
table. -/
structure SegCalls where
  mf : BeamcCore.Mach.mach.PhysMachFunction
  sigs : Slice (Std.U32 × Std.U32)
  atoms : Slice String
  arF : BeamcCore.Opt.ssa_sym.sym.Arena
  /-- `produce`'s state (`produce_link`'s `p0`): every call of the table reads its register roles,
  label table, cuts and frame (`SegprodTrace.Inv.lp`). -/
  p0 : mach_verify.segprod.Prod
  C : Std.Usize → Nat → Option (BeamcProofs.CertCheck.SegprodTrace.Call mf sigs atoms)

/-- The ops that end the activation (`Ret`, a tail jump): the only ops after a `FrameExit`
(`segprod.rs` `ends_after_exit`), where `Unent` need not hold (the CSRs were restored, `entered`
stays set). -/
def EndOp : beamc_core.mach.MachOp → Prop
  | .Ret | .TailJmpFunc _ | .TailJmpInd _ => True
  | _ => False

/-- **A tail resolver call** (`segprod.rs` `TailMfa`, `tail_mfa_at`): `CallFunc` on the packed
resolver thunk, or `CallRt ApplyMfa`, followed by `CmpRI cret, 0; Jcc Eq prop; FrameExit; TailJmpInd cret`; the call
pushes its `Barrier`, the `FrameExit`'s `Float` and `End Return`, and returns `Done`. -/
def TailRes (W : SegCalls) (c : BeamcProofs.CertCheck.SegprodTrace.Call W.mf W.sigs W.atoms) : Prop :=
  c.r = .Ok .Done ∧ BeamcProofs.RouteB.E2.ResOp c.op ∧ ∃ (l n : Std.U32),
    W.mf.ops.val[c.pos.val + 1]? = some (.CmpRI c.pB.ri.cret 0#i32) ∧
    W.mf.ops.val[c.pos.val + 2]? = some (.Jcc .Eq l) ∧
    W.mf.ops.val[c.pos.val + 3]? = some (.FrameExit n) ∧
    W.mf.ops.val[c.pos.val + 4]? = some (.TailJmpInd c.pB.ri.cret)

/-- Its shape, as the producer checked it. -/
theorem tailRes_mfa {W : SegCalls} {c : BeamcProofs.CertCheck.SegprodTrace.Call W.mf W.sigs W.atoms} (h : TailRes W c) :
    mach_verify.segprod.tail_mfa_at c.pB W.mf c.pos = ok true := by
  have e := c.eq
  rw [h.1] at e
  exact (BeamcProofs.RouteB.E2.one_op_tailRes h.2.1 e).1

/-- **The walk at a step a tail resolver call pushed after its `Barrier`** (its `Float`, its
`End Return`; LV 12-22): the return register holds the resolver's answer, `beamc_xret` with the result still in
`x_regs[0]`, or an exported function's x-entry. -/
def TailStep (W : SegCalls) (ci : Std.Usize) (y : BeamcProofs.RouteB.Checker.Walk.WState) : Prop :=
  ∃ c, W.C ci y.2.2.1.step.val = some c ∧ TailRes W c ∧ c.pB.steps.val.length < y.2.2.1.step.val

/-- **The word a tail resolver's call returns, as the walk reads it** (its `End Return` names one). The resolver ran a
builtin (it answered `beamc_xret`): the result, in `x_regs[0]`. It found an export: nothing is returned here, the jump
enters that function, and the walk reads a term that stands for no value of the run (`[]`); `x_regs[0]` is the
function's first argument then, or no term where it takes none. -/
def tailResult (X : CutCtx World) (σ : BeamcProofs.Sim.MachEv.State World) : BitVec 64 :=
  if σ.m.regs X.arch.retReg = X.prog.xret then BeamcProofs.Sim.MachEv.ctxWord X.mabi σ (.xReg 0)
  else BitVec.ofNat 64 termNil.toNat

/-- Where the resolver ran a builtin it is the result. -/
theorem tailResult_xret {X : CutCtx World} {σ : BeamcProofs.Sim.MachEv.State World}
    (h : σ.m.regs X.arch.retReg = X.prog.xret) :
    tailResult X σ = BeamcProofs.Sim.MachEv.ctxWord X.mabi σ (.xReg 0) := if_pos h

/-- `σ` with the resolver's result in the return register, as `TailJmpInd` to `beamc_xret` puts
it (`MachEv.xret`'s `RetPost` on `s.m.set retReg (ctxWord abi s (.xReg 0))`). -/
def resultIn (X : CutCtx World) (σ : BeamcProofs.Sim.MachEv.State World) :
    BeamcProofs.Sim.MachEv.State World :=
  { σ with m := σ.m.set X.arch.retReg (tailResult X σ) }

open Classical in
/-- **The machine as the walk reads it** (LV 12-22): `σ` itself, but at a tail resolver's `Float` /
`End Return` the resolver's result in the return register (`resultIn`). Only the walk's
register and memory reads (`CohAtW`'s `Reads`) go through it; the heap view, the zones and
`TgtPc` read `σ`. -/
noncomputable def seen (X : CutCtx World) (W : SegCalls) (ci : Std.Usize)
    (σ : BeamcProofs.Sim.MachEv.State World) (y : BeamcProofs.RouteB.Checker.Walk.WState) :
    BeamcProofs.Sim.MachEv.State World :=
  if TailStep W ci y then resultIn X σ else σ

/-- At step 0 (a path's start) the walk reads the machine as it is: no call's step past its first
is step 0. -/
theorem seen_zero {X : CutCtx World} {W : SegCalls} {ci : Std.Usize}
    {σ : BeamcProofs.Sim.MachEv.State World} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    (h : y.2.2.1.step.val = 0) : seen X W ci σ y = σ :=
  if_neg fun ⟨_, _, _, lt⟩ => by omega

/-- **The machine in a tail resolver's exit** (LV / P4 / Fable / B 12-22, MACRO-FACTS `Resolved`,
tail form): the call pushes `Barrier`, `Float`, `End Return` at `n`, `n + 1`, `n + 2` (`n` its
start's step count, TAIL-BARRIER-FIRST); the walk at its `Float` with the machine at its `FrameExit`
(`c.pos + 3`, the frame standing, offset `d` the call's), or at its `End Return` with the machine at
its `TailJmpInd` (`c.pos + 4`, offset 0). Each of the two is one machine hop (no empty step inside
the call, Fable 12-22). -/
def TailAt (W : SegCalls) (c : BeamcProofs.CertCheck.SegprodTrace.Call W.mf W.sigs W.atoms)
    (σt : BeamcProofs.Sim.MachEv.State World) (d : Std.I64)
    (y : BeamcProofs.RouteB.Checker.Walk.WState) : Prop :=
  TailRes W c ∧
    ((y.2.2.1.step.val = c.pB.steps.val.length + 1 ∧ σt.m.pc = c.pos.val + 3 ∧ d = c.sp) ∨
      (y.2.2.1.step.val = c.pB.steps.val.length + 2 ∧ σt.m.pc = c.pos.val + 4 ∧ d.val = 0))

/-- Where the cut edge a `Jcc` to `l` pushes in its own call leads (`segprod.rs` `jcc`): `l` itself, or
for a cold stub at `l` (T6) the label the stub jumps back to. -/
def EdgeLabel (W : SegCalls) (c : BeamcProofs.CertCheck.SegprodTrace.Call W.mf W.sigs W.atoms)
    (l l' : Std.U32) : Prop :=
  (mach_verify.segprod.stub_at c.pB W.mf l = ok none ∧ l' = l) ∨
    ∃ sb, mach_verify.segprod.stub_at c.pB W.mf l = ok (some sb) ∧ l' = sb.back

/-- **Step `j` is the `End Edge` a `Jcc` call pushed**: the branch's label, or a cold stub's `back`,
is a cut, so the call pushes the edge after its `Branch` or its `Gc`, and returns `Done`. -/
def EdgeStep (W : SegCalls) (c : BeamcProofs.CertCheck.SegprodTrace.Call W.mf W.sigs W.atoms)
    (j : Nat) : Prop :=
  c.r = .Ok .Done ∧ (∃ cond l, c.op = .Jcc cond l) ∧
    ∃ b, c.pA.steps.val[j]? = some b ∧ b.kind = .End

/-- **Step `j` is the `Float [Reg cret := NONE]` clobber a `handler_jcc` `Jcc` call pushed right
before its `End Edge`** (`Branch` at `len`, `Float` at `len + 1`, `End Edge` at `len + 2`). -/
def HandlerClobStep (W : SegCalls) (c : BeamcProofs.CertCheck.SegprodTrace.Call W.mf W.sigs W.atoms)
    (j : Nat) : Prop :=
  c.r = .Ok .Done ∧ (∃ cond l, c.op = .Jcc cond l) ∧
    j = c.pB.steps.val.length + 1 ∧
    ∃ b b', c.pA.steps.val[j]? = some b ∧ b.kind = .Float ∧
      c.pA.steps.val[j + 1]? = some b' ∧ b'.kind = .End

/-- **The machine past a `Jcc` whose cut edge is still to walk** (EMPTY-STEPS, LV / P4 12-22): the
branch was taken to a cut, or the run is past a cold stub whose `back` is one: back from the stub, or on
the hot path, where the call's `Gc` is walked too and the ops go on at `pos + 1` with `Label back` or
`Jmp back` (`segprod.rs` `falls_to`). The machine is at the cut's `Label` (so the step that comes here
has run that `Jmp`: `pos + 1` is no boundary then), the walk at the `End Edge` (or, on a `handler_jcc`,
the preceding `Float [Reg cret := NONE]` clobber) of the same call, at the call's offset. -/
def EdgeAt (W : SegCalls) (c : BeamcProofs.CertCheck.SegprodTrace.Call W.mf W.sigs W.atoms)
    (σt : BeamcProofs.Sim.MachEv.State World) (d : Std.I64)
    (y : BeamcProofs.RouteB.Checker.Walk.WState) : Prop :=
  (EdgeStep W c y.2.2.1.step.val ∨ HandlerClobStep W c y.2.2.1.step.val) ∧ d = c.sp ∧
    ∃ cond l l', c.op = .Jcc cond l ∧ EdgeLabel W c l l' ∧
      σt.m.pc = BeamcProofs.CertCheck.SegprodTrace.labelAt c.pB l'

/-- **The machine side of the walk position** (SEGPROD, P4; lead ruling (A) 12-19 13:48): `σt`
runs `X`'s compiled function; its op reaches, over ops the producer absorbs (`Absorb`: a cut
`Label`, a non-splitting `Jmp`, a `Goto`-returning call), the call that produced the walk's
current step `y`, at the producer's stack offset `d`; the pinned SP / `ctx` hold the entry words
moved by `d` (`PinInv`), and `d` is related to `entered` both ways (`EnterInv`, `Unent`, except
at the op that ends the activation after a `FrameExit`, `EndOp`). The
segments are the producer's (`segprod.produce` on the function's ops) by `cutChecked`'s
premise.
After a tail resolver's call (`TailAt`, LV / P4 12-22) the position is instead its `FrameExit`
(the walk at the call's `Float`) or its `TailJmpInd` (at its `End Return`): the machine past the
window MACRO-FACTS makes one hop. Before the call the walk is at its `Barrier`, the call's first
step (`SegprodTrace.Inv.ent`: another call's step links to no later one).
After a `Jcc` to a cut, or past a cold stub whose `back` is one (the stub run or not), the walk still has the call's
`End Edge` to take, with the machine at the cut's `Label` (`EdgeAt`). A path that arrives at a cut `Label` ends there
(`Stop`): only the path that starts at it goes over it, to its first call. -/
def TgtPc (X : CutCtx World) (W : SegCalls) (pin : EntryPin) (ci : Std.Usize)
    (σt : BeamcProofs.Sim.MachEv.State World) (y : BeamcProofs.RouteB.Checker.Walk.WState) : Prop :=
  σt.func = X.func ∧ ∃ (hs : ci.val < X.segs.val.length)
      (c : BeamcProofs.CertCheck.SegprodTrace.Call W.mf W.sigs W.atoms) (d : Std.I64),
    X.prog.funcs[X.func]? = some W.mf.ops.val ∧
    BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci) ∧
    W.C ci y.2.2.1.step.val = some c ∧
    ((BeamcProofs.CertCheck.SegprodTrace.Absorb W.mf W.sigs W.atoms W.p0 (σt.m.pc, d) c.entry ∧
        (TailRes W c → y.2.2.1.step.val = c.pB.steps.val.length) ∧
        -- at a cut `Label` the walk is at its call, unless it is still in its first call (a `Jcc`'s cut edge is
        -- `EdgeAt`'s alone: the machine is past the branch there)
        (BeamcProofs.CertCheck.SegprodTrace.Stop W.mf W.p0 (σt.m.pc, d) c.entry ∨
          (W.C ci 0 = some c ∧ ¬ EdgeStep W c y.2.2.1.step.val ∧ ¬ HandlerClobStep W c y.2.2.1.step.val))) ∨
      TailAt W c σt d y ∨ EdgeAt W c σt d y) ∧
    σt.m.regs c.pB.ri.ctx.val = pin.ctx ∧ σt.m.regs c.pB.ri.sp.val = pin.sp + d.bv ∧
    BeamcProofs.RouteB.E2.EnterInv W.mf.frame_size.val σt d.val ∧
    (BeamcProofs.RouteB.E2.Unent (X.prog.saved X.arch X.func) σt d.val ∨ EndOp c.op ∨
      TailAt W c σt d y)

/-- **The source's next step returns `v`** from the checked function by a tail BIF: the source waits at its
`TailCallBif` row, whose step pops the frame to the caller with `v`, or, in the run's outermost function, ends the
run with `v`. That step is owed until the target's own `Return` (its events are owed too: `CutWhole.oweW`), so the
two stacks have the same height while the target runs its frame exit. `σ0` is the source with the BIF's effects. -/
def SrcGone (X : CutCtx World) (σs : State World) (v : FullVal) : Prop :=
  (∃ evs, ∃ σ0 σ' : State World, FullSsa.step X.runtime X.code σs = .next evs σ' ∧ σ0.stack = σs.stack ∧
      returnValue σ0 v = .next [] σ') ∨
    σs.stack = [] ∧ ∃ evs, FullSsa.step X.runtime X.code σs = .done (evs ++ [.evReturn v]) (.returned v)

/-- The state at the callee's entry after a tail call: its frame, the caller's own callers, one reduction charged. -/
def _root_.BeamcProofs.CertCheck.TailVals.entered (runtime : Runtime World) (s : State World) (m pc : Nat)
    (vs : List FullVal) : State World :=
  ⟨⟨⟨m, pc⟩, fun n => vs[n]?, [], none⟩, s.stack, (s.charge runtime 1).2.process⟩

/-- **The source's next step enters** the function at `(m, pc)` with the arguments `vs`, in the place of the running
one: a dynamic tail call (`TailCallApply`) of an exported function. -/
def SrcEnters (X : CutCtx World) (σs : State World) (m pc : Nat) (vs : List FullVal) : Prop :=
  ∃ evs, FullSsa.step X.runtime X.code σs = .next evs (BeamcProofs.CertCheck.TailVals.entered X.runtime σs m pc vs)

/-- **How the source leaves the function at its last row** (`LeftTerm`): its next step returns a value of which `q`
holds, or enters an exported function. -/
def SrcLeaves (X : CutCtx World) (σs : State World) (q : FullVal → Prop) : Prop :=
  (∃ v, SrcGone X σs v ∧ q v) ∨ ∃ m pc vs, SrcEnters X σs m pc vs

theorem SrcLeaves.imp {X : CutCtx World} {σs : State World} {q q' : FullVal → Prop} (h : SrcLeaves X σs q)
    (le : ∀ v, q v → q' v) : SrcLeaves X σs q' :=
  h.imp_left fun ⟨v, g, hv⟩ => ⟨v, g, le v hv⟩

/-- A step that returns enters no function: it pops the caller's frame. -/
theorem SrcGone.not_enters {X : CutCtx World} {σs : State World} {v : FullVal} (h : SrcGone X σs v) {m pc : Nat}
    {vs : List FullVal} : ¬ SrcEnters X σs m pc vs := by
  rintro ⟨evs, he⟩
  rcases h with ⟨_, σ0, σ', h, hs0, hr⟩ | ⟨-, _, h⟩
  · rw [he] at h
    cases h
    unfold returnValue returnValues at hr
    split at hr
    · cases hr
    · rename_i hst
      split at hr
      · have := congrArg State.stack (TracedStep.next.inj hr).2
        rw [hs0] at hst
        simp only [BeamcProofs.CertCheck.TailVals.entered, hst] at this
        exact absurd (congrArg List.length this) (by simp)
      · cases hr
  · rw [he] at h
    cases h

/-- **The source runs from `σs` to `σp` without a call**: `Quiet` steps that emit nothing and keep the process. -/
def SilTo (X : CutCtx World) (σs σp : State World) : Prop :=
  ∃ tr, BeamcProofs.SsaSym.Ext.ResVia (BeamcProofs.SsaSym.Ext.Quiet X.f X.base X.m) X.runtime X.code σs tr σp ∧
    BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr = [] ∧ BeamcProofs.SsaSym.Ext.ProcKeep σs σp

theorem SilTo.refl {X : CutCtx World} (σs : State World) : SilTo X σs σs := ⟨[], .refl _, rfl, .refl _⟩

/-- A silent run from the state the path is at, taken from the one the target is paired with. -/
theorem SilTo.andThen {X : CutCtx World} {σs σp σ1 : State World} (h : SilTo X σs σp) {tr : BeamcProofs.Spec.Trace}
    (run : BeamcProofs.SsaSym.Ext.ResVia (BeamcProofs.SsaSym.Ext.Quiet X.f X.base X.m) X.runtime X.code σp tr σ1)
    (er : BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr = []) (pk : BeamcProofs.SsaSym.Ext.ProcKeep σp σ1) :
    ∃ tr', BeamcProofs.SsaSym.Ext.ResVia (BeamcProofs.SsaSym.Ext.Quiet X.f X.base X.m) X.runtime X.code σs tr' σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr' = [] ∧ BeamcProofs.SsaSym.Ext.ProcKeep σs σ1 := by
  obtain ⟨tr0, r0, e0, k0⟩ := h
  exact ⟨tr0 ++ tr, r0.trans run, by
    rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, e0, er]; rfl, k0.trans pk⟩

theorem SilTo.trans {X : CutCtx World} {σs σp σ1 : State World} (h : SilTo X σs σp) (h' : SilTo X σp σ1) :
    SilTo X σs σ1 := by
  obtain ⟨tr, r, e, k⟩ := h'
  exact h.andThen r e k

/-- **How far the path's own source state `σp` is ahead of the machine's `σs`.** The rows of an arithmetic call
(`B_ADD`, `B_SUB`) are `Quiet`: two accepted paths can pair one call with different `Add` rows, so after it `σs` is a
state all of them have before them, and each path's `σp` a silent run further. Such a path has source blocks, is
at one of their rows and has passed a pair; every other path is at `σs` itself. -/
def Lag (X : CutCtx World) (pi : Std.Usize) (b0 : Nat) (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (psS0 : certcheck_mach.path_check.P) (wS0 : Std.U64) (b k : Nat)
    (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (psS : certcheck_mach.path_check.P) (σs σp : State World) : Prop :=
  SilTo X σs σp ∧ (σp = σs ∨ (SrcRows X pi b0 arS0 psS0 wS0 b k arS psS ∧
    (∀ hpc : pi.val < X.cert.cut.paths.val.length, X.cert.cut.paths.val[pi.val].f_blocks.val ≠ []) ∧
    0 < psS.next_pair.val))

theorem Lag.refl {X : CutCtx World} {pi : Std.Usize} {b0 : Nat} {arS0 arS : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 psS : certcheck_mach.path_check.P} {wS0 : Std.U64} {b k : Nat} (σs : State World) :
    Lag X pi b0 arS0 psS0 wS0 b k arS psS σs σs := ⟨.refl _, .inl rfl⟩

/-- **The word a tail BIF returned**: node `r` is pinned to a word that represents `v` in the machine's heap
view. -/
def LeftWord (hv : BeamcProofs.Sim.HeapView) (npin : Nat → Option (BitVec 64)) (r : Std.U32) (v : FullVal) :
    Prop :=
  ∃ w, npin r.val = some w ∧ BeamcProofs.Sim.LaneRepr hv .Term w v

/-- Node `r` is in the alive table of epoch `ep` (WORD-ALIVE): only then does a word rule read it. -/
def AliveNode (ps : certcheck_mach.path_check.P) (ep : Nat) (r : Std.U32) : Prop :=
  ∃ (e : Std.U32) (alv : alloc.vec.Vec Std.U32), e.val = ep ∧
    certcheck_mach.path_check.alive_at ps e = ok alv ∧ r ∈ alv.val

/-- Full denotation agreement between `smf.env` and `σ.frame.regs` under `E : SsaSym.Env`
(for non-raw SSA values, since `RawId` holds the memory tuple in `E` and `.rawStacktrace` in `regs`). -/
def EnvDenoteSmf (f : BeamcCore.Opt.ssa.SsaFunction) (entry : List BeamcCore.Opt.ssa.ValId)
    (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (E : BeamcProofs.SsaSym.Env)
    (env : List Std.U32)
    (regs : BeamcProofs.Spec.FullMachine.RegFile) : Prop :=
  ∀ (u : Std.U32) (w : Std.U32), env[u.val]? = some w → w ≠ ssa_sym.sym.NONE →
    w.val < ar.nodes.val.length ∧
    (¬ BeamcProofs.SsaSym.Ext.RawId f u →
      denote (BeamcProofs.SsaSym.Ext.absArena ar) E w.val = regs (slot entry u))

/-- Concrete denotation-preserving execution invariant carried across `advance_smf_after_branch`. -/
structure SmfDenoteAt (runtime : BeamcProofs.Spec.Runtime World)
    (p : BeamcProofs.Spec.FullSsa.Program) (m : Nat)
    (f : BeamcCore.Opt.ssa.SsaFunction) (base : Nat) (entry : List BeamcCore.Opt.ssa.ValId)
    (pc : BeamcCore.Opt.opt_verify.cut.PathCert)
    (E : BeamcProofs.SsaSym.Env)
    (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (sm : certcheck_mach.path_check.SmfCur) : Prop where
  envIn : ∀ (u : Nat) (w : Std.U32), sm.env.val[u]? = some w → w ≠ ssa_sym.sym.NONE →
    w.val < ar.nodes.val.length
  atDone : sm.done = false →
    ∃ (blk : Std.U32) (b : BeamcCore.Opt.ssa.SsaBlock) (σ : State World),
      pc.f_blocks.val[sm.bi.val]? = some blk ∧
      f.blocks.val[blk.val]? = some b ∧
      σ.currentModule = m ∧
      σ.frame.point.pc = blockPc f base blk.val + sm.idx.val ∧
      BeamcProofs.Top.SafeFrom (BeamcProofs.Spec.FullSsa.step runtime p) σ ∧
      EnvDenoteSmf f entry ar E sm.env.val σ.frame.regs

/-- Growing the arena by prefix preserves `EnvDenoteSmf`. -/
theorem EnvDenoteSmf.mono_prefix {f : BeamcCore.Opt.ssa.SsaFunction} {entry : List BeamcCore.Opt.ssa.ValId}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {E : BeamcProofs.SsaSym.Env}
    {env : List Std.U32} {regs : BeamcProofs.Spec.FullMachine.RegFile}
    (hpre : ar.nodes.val <+: ar'.nodes.val) (h : EnvDenoteSmf f entry ar E env regs) :
    EnvDenoteSmf f entry ar' E env regs := by
  intro u w hw hwne
  obtain ⟨hlt, hden⟩ := h u w hw hwne
  have hpreA : BeamcProofs.SsaSym.Ext.absArena ar <+: BeamcProofs.SsaSym.Ext.absArena ar' := by
    obtain ⟨t, ht⟩ := hpre
    exact ⟨t.map BeamcProofs.SsaSym.Ext.absNode, by simp [BeamcProofs.SsaSym.Ext.absArena, ← ht]⟩
  have hlt_abs : w.val < (BeamcProofs.SsaSym.Ext.absArena ar).length := by
    simp [BeamcProofs.SsaSym.Ext.absArena, hlt]
  refine ⟨Nat.lt_of_lt_of_le hlt hpre.length_le, fun hnr => ?_⟩
  rw [denote_prefix E hpreA w.val hlt_abs]
  exact hden hnr

/-- Growing the arena by prefix preserves `SmfDenoteAt`. -/
theorem SmfDenoteAt.mono_prefix {runtime : BeamcProofs.Spec.Runtime World}
    {p : BeamcProofs.Spec.FullSsa.Program} {m : Nat}
    {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat} {entry : List BeamcCore.Opt.ssa.ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {E : BeamcProofs.SsaSym.Env}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {sm : certcheck_mach.path_check.SmfCur}
    (hpre : ar.nodes.val <+: ar'.nodes.val)
    (h : SmfDenoteAt runtime p m f base entry pc E ar sm) :
    SmfDenoteAt runtime p m f base entry pc E ar' sm where
  envIn u w hw hwne := Nat.lt_of_lt_of_le (h.envIn u w hw hwne) hpre.length_le
  atDone hd := by
    obtain ⟨blk, b, σ, h1, h2, h3, h4, h5, h6⟩ := h.atDone hd
    exact ⟨blk, b, σ, h1, h2, h3, h4, h5, h6.mono_prefix hpre⟩

/-- `SmfCur` denotation invariant tied directly to `SrcPart`'s `Es` (single `Es` SSOT). -/
def SmfForEs (X : CutCtx World) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (psT : certcheck_mach.path_check.P) (Es : Env) : Prop :=
  ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hs : ci.val < X.segs.val.length) (lits : certcheck_word.Lits)
    (y : BeamcProofs.RouteB.Checker.Walk.WState) (q : SmfState),
    (∃ w1 ar3 st0 stM env rd ar4 br bf trs sp ar4s st2s ps0 al smf0 n,
      StartRun X.f X.cert X.abi X.bifs ci.val ar0 w0 w1 ar3 st0 env rd lits ∧
      AliveRun X.f X.cert X.abi ci.val ar0 al ∧
      certcheck_mach.path_check.paired_results ar3 X.f X.cert.cut.paths.val[pi.val]
        X.cert.paths.val[pi.val] (alloc.vec.Vec.deref rd) = ok (some br, ar4) ∧
      certcheck_mach.path_check.term_results ar4 X.f (alloc.vec.Vec.deref br) = ok trs ∧
      BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 X.f X.cert ci st0 = ok stM ∧
      alloc.slice.Slice.to_vec (BuiltinClone (Std.U32 × Std.U32 × Std.Usize)) X.bifs = ok bf ∧
      certcheck_mach.path_check.src_projs X.f X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] = ok sp ∧
      certcheck_mach.path_check.apply_src_projs ar4 stM
        { startP env rd lits bf br trs al X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp }
        ssa_sym.sym.NONE = ok (ar4s, st2s, ps0) ∧
      certcheck_mach.path_check.smf_cur_init ar4s X.f st2s (startBlkOf X.cert ci)
        X.cert.cut.paths.val[pi.val] = ok smf0 ∧
      WalkRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
        (ar4s, st2s, { step := 0#u32, choice := 0#u32 },
          certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
        ps0 (smf0, w1) n y psT q) →
    y.2.2.2.2 = true →
    SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry X.cert.cut.paths.val[pi.val] Es y.1 q.1

/-- **The src side after a barrier paired with a `TailCallBif`** (SRC-TAIL-LEFT): the walk is at its exit `Return r`
(the accepted src walk's own end: `src_walk`'s answer and arena), every barrier pair consumed, and the source waits at
that `TailCallBif`, whose step returns `r`'s value `v` (`SrcGone`), or at a `TailCallApply` whose step enters an
exported function
(`SrcEnters`); the target still has its frame exit and return to
run. A tail call's result has no SSA value, so `r` is a `Fresh` node, without a meaning in `Es` (`SrcFreshNone`); that
its word represents `v` is `rv` (`LeftWord`), known while `r` is alive: a barrier that does not collect keeps it, and
after a collection (which may move the value) no `Fresh` node is alive (`gc_fresh_dead`), so the checker no longer
accepts it. -/
def SrcLeft (X : CutCtx World) (c : Nat) (σs : State World) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena) (psS0 : certcheck_mach.path_check.P) (wS0 : Std.U64)
    (psT : certcheck_mach.path_check.P)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)) (pw : BeamcProofs.CertCheck.PendPin.Rets)
    (ep : Nat) (rv : Std.U32 → FullVal → Prop) : Prop :=
  ∃ (hpx : pi.val < X.cert.paths.val.length) (bu : Std.Usize) (sb : BeamcCore.Opt.ssa.SsaBlock)
    (arZ arS : BeamcCore.Opt.ssa_sym.sym.Arena) (psZ psS : certcheck_mach.path_check.P) (arm : Std.U32)
    (w w' : Std.U64) (rs : alloc.vec.Vec Std.U32) (r : Std.U32) (Es : Env),
    X.f.blocks.val[bu.val]? = some sb ∧
    (SrcRows X pi (cutBlock X c) arS0 psS0 wS0 bu.val sb.instrs.val.length arZ psZ ∧
      BeamcProofs.SsaSym.Ext.LeftTerm sb.term ∧
      ∀ hpc : pi.val < X.cert.cut.paths.val.length, X.cert.cut.paths.val[pi.val].f_blocks.val ≠ []) ∧
    certcheck_mach.path_check.src_term arZ X.f X.cert.paths.val[pi.val] psZ bu arm w =
      ok (.Exit (.Return rs), arS, psS, w') ∧ rs.val = [r] ∧
    psS.next_pair.val = psT.bars.val.length ∧ psS.next_pair.val = psS.bars.val.length ∧
    0 < psT.bars.val.length ∧
    BeamcProofs.RouteB.Cut.Word.ArOK X.linked arS ∧ arS0.nodes.val <+: arS.nodes.val ∧
    BeamcProofs.SsaSym.Ext.Log psS = BeamcProofs.SsaSym.Ext.Log psS0 ∧
    BeamcProofs.SsaSym.TypedOps X.f (absArena arS) ∧
    (∃ k, arS.nodes.val[r.val]? = some (.Fresh k)) ∧ SrcLeaves X σs (fun v => AliveNode psT ep r → rv r v) ∧
    EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ (ValLinkV arS arS vn Es ∧ VnIn arS vn) ∧
    DeadIsMapGet arS psS psT vn Es ∧
    BeamcProofs.CertCheck.PendPin.PendVal pw arS psT vn Es ∧
    BeamcProofs.RouteB.Cut.Word.EpsOk X.linked X.f Es arS psS ep ∧
    BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σs ∧ X.SrcNames Es ∧
    σs.frame.point.pc = blockPc X.f X.base bu.val + sb.instrs.val.length ∧
    (∀ (hpc : pi.val < X.cert.cut.paths.val.length) fo arE psE wE,
      certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]
        psS0 wS0 = ok (fo, arE, psE, wE) →
        fo = .Exit (.Return rs) ∧ arE = arS ∧ psE.env = psS.env ∧ psE.readable = psS.readable) ∧
    SmfForEs X pi ci ar0 w0 psT Es

/-- **The src side of `Inv`** for path `pi`'s run from `(ar0, w0)` whose tgt walk recorded the barrier pairs of `psT`,
the tgt valuation `Ew`: the src walk is at the row boundary after those pairs, its environment denotes the registers
of the path's own source state `σp` (`σs`, or a silent run further after an arithmetic call: `Lag`), and the value nodes' tgt meanings are their src denotations (`ValLink` over the src arena, which extends
every tgt arena of the run). The pending paired results already mean the values their calls return (`PendVal`), so
`Es` and `vn` stay the same along the path. `ep` is the tgt walk's epoch (after a tail BIF the source waits to leave
the function, `SrcLeft`): every epoch before it that a recorded literal is of has a valuation at which the epoch's
literals are true (`EpsOk`, the part of `Ok` the run has completed; the current epoch's is `CohAtW`). -/
abbrev SrcPart (X : CutCtx World) (c : Nat) (σs : State World) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (psT : certcheck_mach.path_check.P)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)) (pw : BeamcProofs.CertCheck.PendPin.Rets)
    (ep : Nat) (rv : Std.U32 → FullVal → Prop) : Prop :=
  ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
    (∃ b k arS psS, ∃ (Es : Env) (σp : State World),
      Lag X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS σs σp ∧
      SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS ∧
      psS.next_pair.val = psT.bars.val.length ∧
      σp.currentModule = X.m ∧ σp.frame.point.pc = blockPc X.f X.base b + k ∧
      BeamcProofs.SsaSym.Ext.EnvDenote (absArena arS) Es X.f X.entry psS σp.frame.regs (b, k) ∧
      EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
      (ValLinkV arS arS vn Es ∧ VnIn arS vn) ∧
      DeadIsMapGet arS psS psT vn Es ∧
      BeamcProofs.CertCheck.PendPin.PendVal pw arS psT vn Es ∧
      BeamcProofs.RouteB.Cut.Word.EpsOk X.linked X.f Es arS psS ep ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach X.f (b, k) ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σp ∧
      SmfForEs X pi ci ar0 w0 psT Es) ∨
    SrcLeft X c σs pi ci ar0 w0 arS0 psS0 wS0 psT vn pw ep rv

/-- **The path claims the other outcome of the call it passed last** (U1, SRC-OFF): the source row of the epoch's
barrier has an exception edge, and the path's arm there is not the call's outcome. The checker takes such a path only
with a literal of the epoch the barrier opened that says so (`checks_last_call`): the finished record still has it to
come (`A`: no literal of the epoch before it), it compares the result node `r` with `THE_NON_VALUE`, and its polarity
is false of the word the call returned, which `r` is pinned to. So this path is not the one the machine takes: the
branch that pushes the literal goes the other way, and no barrier, collection or end comes before that branch
(`SrcOff.srcPart_of_stop`, `srcPart_of_branch`). The nodes are read in `arF`, the arena the source walk has when it
takes the decision. -/
def SrcOff (X : CutCtx World) (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (psT : certcheck_mach.path_check.P) (ep : Nat) (npin : Nat → Option (BitVec 64)) : Prop :=
  ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
    ∃ (A B : List (Std.U32 × Std.U32 × Bool × Std.U32)) (stp c r nv e : Std.U32) (i : Std.U8) (tk : Bool)
      (sent : Std.U64) (w : BitVec 64) (arF : BeamcCore.Opt.ssa_sym.sym.Arena),
      psS0.lit_at.val = psT.lit_at.val ++ (A ++ (stp, c, tk, e) :: B) ∧ (∀ x ∈ A, x.2.2.2.val ≠ ep) ∧
      e.val = ep ∧ arS0.nodes.val <+: arF.nodes.val ∧ arF.nodes.val[c.val]? = some (.SetCC i r nv) ∧
      ssa_sym.sym.cond_code beamc_core.mach.Cond.Eq = ok i ∧
      arF.nodes.val[nv.val]? = some (.Imm sent) ∧ npin r.val = some w ∧
      tk ≠ decide (w = BitVec.ofNat 64 sent.val)

/-- `SrcOff` for pins that keep the old ones. -/
theorem SrcOff.mono_pin {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {psT : certcheck_mach.path_check.P} {ep : Nat} {npin npin' : Nat → Option (BitVec 64)}
    (h : SrcOff X pi ci ar0 w0 psT ep npin) (le : ∀ x w, npin x = some w → npin' x = some w) :
    SrcOff X pi ci ar0 w0 psT ep npin' := by
  intro arS0 psS0 wS0 hs
  obtain ⟨A, B, stp, c, r, nv, e, i, tk, sent, w, arF, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h arS0 psS0 wS0 hs
  exact ⟨A, B, stp, c, r, nv, e, i, tk, sent, w, arF, h1, h2, h3, h4, h5, h6, h7, le _ _ h8, h9⟩

/-- `SrcPart` for a weaker reading of the left result's word. -/
theorem SrcPart.mono_rv {X : CutCtx World} {c : Nat} {σs : State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {psT : certcheck_mach.path_check.P}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {pw : BeamcProofs.CertCheck.PendPin.Rets}
    {ep : Nat} {rv rv' : Std.U32 → FullVal → Prop} (h : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv)
    (le : ∀ r v, rv r v → rv' r v) : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv' := by
  intro arS0 psS0 wS0 hs
  rcases h arS0 psS0 wS0 hs with h | ⟨hpx, bu, sb, arZ, arS, psZ, psS, arm, w, w', rs, r, Es, g1, g2, g3, g4,
    g5, g6, g7, g8, g9, g10, g11, g12, g13, hnd, g14⟩
  · exact .inl h
  · exact .inr ⟨hpx, bu, sb, arZ, arS, psZ, psS, arm, w, w', rs, r, Es, g1, g2, g3, g4, g5, g6, g7, g8, g9,
      g10, g11, g12, g13.imp fun v h a => le r v (h a), hnd, g14⟩

/-- **A word the walk names by a node of its own**: a call's raw result (`Fresh`), or a word read from an object
(`Load`; in `st.terms`, a field of a term: `name_field`). -/
def WordNode (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (t : Nat) : Prop :=
  (∃ k, ar.nodes.val[t]? = some (.Fresh k)) ∨ ∃ a e, ar.nodes.val[t]? = some (.Load a e)

theorem WordNode.mono {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} (pre : ar.nodes.val <+: ar'.nodes.val) {t : Nat}
    (h : WordNode ar t) : WordNode ar' t :=
  h.imp (fun ⟨k, h⟩ => ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre h⟩)
    fun ⟨a, e, h⟩ => ⟨a, e, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre h⟩

/-- **What the walk knows of its epoch's heap view** `v` at the state `(ar, st)` (ZONE-ALLOC (2), BRANCH-FACTS):
the heap zone has every word `v` reads, so every word of an object a term named when the epoch opened
(`ZonesIn.ZonesAt`); and each base in `st.terms` is the leaf of a `Term`-typed value (whose word represents its
value, `PathVal`) or a `WordNode` pinned to a word that represents some term in `v` (a barrier's unpaired
result, a field of a term, or a moved node), of which the state's tag and size facts are true (`ObjFacts`; for a
value's leaf `NodeFacts` says so). A branch's tag or size fact is about such a base. -/
def ViewFacts (f : BeamcCore.Opt.ssa.SsaFunction) (Zn : BeamcProofs.CertCheck.Region.Zones) (npin : Nat → Option (BitVec 64))
    (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st : certcheck_mach.MState) (v : BeamcProofs.Sim.HeapView) : Prop :=
  (∀ a x, v.stable a = some x → Zn.heap a 8) ∧
    ∀ t ∈ st.terms.val, (∃ u, ar.nodes.val[t.val]? = some (.Val u) ∧ f.val_types.val[u.val]? = some .Term) ∨
      WordNode ar t.val ∧
        (∃ w x, npin t.val = some w ∧ BeamcProofs.Sim.LaneRepr v .Term w x ∧
            BeamcProofs.CertCheck.FactDefs.ObjFacts st t x)

/-- `ViewFacts` moves inside an epoch: the arena grows, the terms and the pins stay, and no fact is added. -/
theorem ViewFacts.keep {f : BeamcCore.Opt.ssa.SsaFunction} {Zn : BeamcProofs.CertCheck.Region.Zones} {npin npin' : Nat → Option (BitVec 64)}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState} {v : BeamcProofs.Sim.HeapView}
    (h : ViewFacts f Zn npin ar st v) (pre : ar.nodes.val <+: ar'.nodes.val) (ht : st'.terms = st.terms)
    (hp : ∀ x, npin' x = npin x) (hf : BeamcProofs.CertCheck.FactDefs.FactsKept st st') :
    ViewFacts f Zn npin' ar' st' v := by
  refine ⟨h.1, fun t hm => ?_⟩
  rw [ht] at hm
  rcases h.2 t hm with ⟨u, hu, ty⟩ | ⟨hk, w, x, hw, hr, ho⟩
  · exact .inl ⟨u, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hu, ty⟩
  · exact .inr ⟨hk.mono pre, w, x, (hp _).trans hw, hr, ho.keep hf⟩

/-- `ViewFacts` under more pins. -/
theorem ViewFacts.pins {f : BeamcCore.Opt.ssa.SsaFunction} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {npin npin' : Nat → Option (BitVec 64)} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {v : BeamcProofs.Sim.HeapView} (h : ViewFacts f Zn npin ar st v)
    (more : ∀ x w, npin x = some w → npin' x = some w) :
    ViewFacts f Zn npin' ar st v := by
  refine ⟨h.1, fun t hm => ?_⟩
  rcases h.2 t hm with h | ⟨k, w, x, hw, hr⟩
  · exact .inl h
  · exact .inr ⟨k, w, x, more _ _ hw, hr⟩

/-- **What the walk's environment satisfies** at the walk state `y` (record `psT`) of an activation
(`WalkEnvS`): the activation's words, and the facts of `y`'s epoch: the run's memories `ma`, a view held
by the epoch's memory that reads the constant area, what is known of that view (`Vw`: `ViewFacts`), the memories
since the last collection holding it too (`SpanMem`), and the alive value nodes live. The current epoch's
`EpochOk` comes from it when the epoch closes. -/
abbrev CutEnv (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin)
    (ma : BeamcProofs.SsaSym.W.Openings) (Vw : BeamcProofs.Sim.HeapView → Prop)
    (y : BeamcProofs.RouteB.Checker.Walk.WState) (psT : certcheck_mach.path_check.P) : WEnv → Prop :=
  BeamcProofs.CertCheck.Walk.WalkEnvS entryCsr pin.sp pin.ctx X.syms X.prog.literals
    (BeamcProofs.CertCheck.Walk.AliveVal y.1 psT y.2.1.epoch) y.2.1.epoch.val ma
    fun v => Vw v ∧ BeamcProofs.RouteB.Cut.Word.SpanMem ma psT.gc_epochs.val y.2.1.epoch.val v

/-- `CutEnv` over the walk's zones `Zn` and node pins `npin`: what it knows of the epoch's view is `ViewFacts`. -/
abbrev CutEnvV (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin)
    (ma : BeamcProofs.SsaSym.W.Openings) (Zn : BeamcProofs.CertCheck.Region.Zones)
    (npin : Nat → Option (BitVec 64)) (y : BeamcProofs.RouteB.Checker.Walk.WState)
    (psT : certcheck_mach.path_check.P) : WEnv → Prop :=
  CutEnv X entryCsr pin ma (ViewFacts X.f Zn npin y.1 y.2.1) y psT

/-- **The memory prophecy is right at the walk's slot** (SLOT-MEM-SAME, CMPMEM-PROPHECY): `cm`'s entry at the epoch and
the number of writes of `st` is the machine's memory. -/
def SlotMem (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (st : certcheck_mach.MState)
    (σt : BeamcProofs.Sim.MachEv.State World) : Prop :=
  cm st.epoch.val st.mem.val.length = some σt.m.mem

/-- **What the walk knows of the values its collections moved** (MOVED-OK) at a state of epoch `cur` whose names are
`mv`, in the machine's view `hv`: at every arena the src walk of this run goes on in, with the record it carries, the
closed epochs have valuations at which the names are right (`PastVal`), the epoch's own at the pins. Its view is `hv`
where it reads the epoch's memory (`trim`). -/
def MovedInv (X : CutCtx World) (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (mv : List (Std.U32 × Std.U32 × Std.U32)) (cur : Std.U32) (npin : Nat → Option (BitVec 64))
    (hv : BeamcProofs.Sim.HeapView) (ma : BeamcProofs.SsaSym.W.Openings) : Prop :=
  ∀ m, ma cur.val = some m → ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
    ∀ (a : BeamcCore.Opt.ssa_sym.sym.Arena) (q : certcheck_mach.path_check.P) (Es : Env), EndFacts X.f X.linked a →
      arS0.nodes.val <+: a.nodes.val → BeamcProofs.SsaSym.Ext.Held q = BeamcProofs.SsaSym.Ext.Held psS0 →
      EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → ValLinkV ar a vn Es →
      BeamcProofs.CertCheck.MovedWords.PastVal X.f Es a q mv cur npin
        (BeamcProofs.CertCheck.MovedWords.trim hv m) hv ma (fun n => some (X.syms.literal n))

/-- `MovedInv` moves inside an epoch: the arena and the view grow, the names and the pins stay. -/
theorem MovedInv.keep {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {mv mv' : List (Std.U32 × Std.U32 × Std.U32)} {cur cur' : Std.U32}
    {npin npin' : Nat → Option (BitVec 64)} {hv hv' : BeamcProofs.Sim.HeapView}
    {ma : BeamcProofs.SsaSym.W.Openings} (h : MovedInv X pi ci ar0 w0 vn ar mv cur npin hv ma)
    (pre : ar.nodes.val <+: ar'.nodes.val) (em : mv' = mv) (ec : cur' = cur) (hp : ∀ x, npin' x = npin x)
    (le : hv.Le hv') : MovedInv X pi ci ar0 w0 vn ar' mv' cur' npin' hv' ma := by
  subst em ec
  intro m hm arS0 psS0 wS0 hs a q Es fF preS hq envT lit names link
  exact (h m hm arS0 psS0 wS0 hs a q Es fF preS hq envT lit names
    fun i t v hi hv => link i t v (Nat.lt_of_lt_of_le hi pre.length_le) hv).keep hp
      (BeamcProofs.CertCheck.MovedWords.trim_mono le) le

/-- `MovedInv` under more pins. -/
theorem MovedInv.pins {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {mv : List (Std.U32 × Std.U32 × Std.U32)} {cur : Std.U32}
    {npin npin' : Nat → Option (BitVec 64)} {hv : BeamcProofs.Sim.HeapView}
    {ma : BeamcProofs.SsaSym.W.Openings} (h : MovedInv X pi ci ar0 w0 vn ar mv cur npin hv ma)
    (more : ∀ x w, npin x = some w → npin' x = some w) : MovedInv X pi ci ar0 w0 vn ar mv cur npin' hv ma :=
  fun m hm arS0 psS0 wS0 hs a q Es fF preS hq envT lit names link =>
    (h m hm arS0 psS0 wS0 hs a q Es fF preS hq envT lit names link).pins more

/-- `MovedInv` at a value map that says more: the src walk's links at it are links at the old one. -/
theorem MovedInv.of_le {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {vn vn' : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {mv : List (Std.U32 × Std.U32 × Std.U32)} {cur : Std.U32}
    {npin : Nat → Option (BitVec 64)} {hv : BeamcProofs.Sim.HeapView}
    {ma : BeamcProofs.SsaSym.W.Openings} (h : MovedInv X pi ci ar0 w0 vn ar mv cur npin hv ma)
    (le : ∀ x p, vn x = some p → vn' x = some p) : MovedInv X pi ci ar0 w0 vn' ar mv cur npin hv ma :=
  fun m hm arS0 psS0 wS0 hs a q Es fF preS hq envT lit names link =>
    h m hm arS0 psS0 wS0 hs a q Es fF preS hq envT lit names fun i t v hi hv => link i t v hi (le _ _ hv)

/-- The current epoch's `alive` leaves and `heap0` (when `room > 0`) are pinned in `npin`, so closing it across a
non-collecting boundary preserves them in `PastVal.hpin`. -/
def CurPinned (ps : certcheck_mach.path_check.P) (st : certcheck_mach.MState)
    (npin : Nat → Option (BitVec 64)) : Prop :=
  (∀ alv, certcheck_mach.path_check.alive_at ps st.epoch = ok alv →
    ∀ z ∈ alv.val, ∃ b, npin z.val = some b) ∧
  (st.room > 0#i64 → st.heap0 ≠ ssa_sym.sym.NONE → ∃ b, npin st.heap0.val = some b)

theorem CurPinned.mono {ps : certcheck_mach.path_check.P} {st : certcheck_mach.MState}
    {npin npin' : Nat → Option (BitVec 64)} (h : CurPinned ps st npin)
    (more : ∀ x w, npin x = some w → npin' x = some w) : CurPinned ps st npin' :=
  ⟨fun alv ha z hz => let ⟨b, hb⟩ := h.1 alv ha z hz; ⟨b, more _ _ hb⟩,
   fun hpos hne => let ⟨b, hb⟩ := h.2 hpos hne; ⟨b, more _ _ hb⟩⟩

open Classical in
/-- Pin every node in `alive_at ps st.epoch` and `st.heap0` (when `room > 0 ∧ ≠ NONE`) to `ρ`. -/
noncomputable def pinCur (ps : certcheck_mach.path_check.P) (st : certcheck_mach.MState)
    (ρ : Nat → BitVec 64) (npin : Nat → Option (BitVec 64)) (x : Nat) : Option (BitVec 64) :=
  (npin x).or (if (∃ alv, certcheck_mach.path_check.alive_at ps st.epoch = ok alv ∧
        ∃ z ∈ alv.val, z.val = x) ∨ (st.room > 0#i64 ∧ st.heap0 ≠ ssa_sym.sym.NONE ∧ st.heap0.val = x)
      then some (ρ x) else none)

theorem pinCur_of {ps : certcheck_mach.path_check.P} {st : certcheck_mach.MState}
    {ρ : Nat → BitVec 64} {npin : Nat → Option (BitVec 64)} {x : Nat} {w : BitVec 64}
    (h : npin x = some w) : pinCur ps st ρ npin x = some w := by
  simp only [pinCur, h, Option.some_or]

theorem curPinned_pinCur {ps : certcheck_mach.path_check.P} {st : certcheck_mach.MState}
    {ρ : Nat → BitVec 64} {npin : Nat → Option (BitVec 64)} :
    CurPinned ps st (pinCur ps st ρ npin) := by
  refine ⟨fun alv ha z hz => ?_, fun hpos hne => ?_⟩
  · cases h0 : npin z.val with
    | some b => exact ⟨b, pinCur_of h0⟩
    | none =>
      refine ⟨ρ z.val, ?_⟩
      simp only [pinCur, h0, Option.none_or]
      rw [ite_eq_left (Or.inl ⟨alv, ha, z, hz, rfl⟩)]
  · cases h0 : npin st.heap0.val with
    | some b => exact ⟨b, pinCur_of h0⟩
    | none =>
      refine ⟨ρ st.heap0.val, ?_⟩
      simp only [pinCur, h0, Option.none_or]
      rw [ite_eq_left (Or.inr ⟨hpos, hne, rfl⟩)]

/-- Extend `npin` with `pinCur` at the witness `(E, ρ, φ)` of `CohAtP`. -/
theorem cohAtP_pinCur {P : WEnv → Prop} {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads}
    {hv : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {ps : certcheck_mach.path_check.P}
    (hco : BeamcProofs.CertCheck.Walk.CohAtP P Zn R hv cm ma vn npin lits (ar, st))
    (hal : BeamcProofs.CertCheck.Walk.AliveIn ar ps st.epoch)
    {P' : (Nat → Option (BitVec 64)) → WEnv → Prop}
    (hP : ∀ npin', (∀ x w, npin x = some w → npin' x = some w) → ∀ E, P E → P' npin' E) :
    ∃ npin', (∀ x w, npin x = some w → npin' x = some w) ∧
      CurPinned ps st npin' ∧
      BeamcProofs.CertCheck.Walk.CohAtP (P' npin') Zn R hv cm ma vn npin' lits (ar, st) := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hPE⟩ := hco
  let npin' := pinCur ps st ρ npin
  have more : ∀ x w, npin x = some w → npin' x = some w := fun _ _ h => pinCur_of h
  have pn' : BeamcProofs.CertCheck.Walk.Pinned npin' ar.nodes.val.length ρ := by
    intro x w hw
    cases h0 : npin x with
    | some w0 =>
      dsimp only [npin'] at hw
      rw [pinCur_of h0] at hw
      cases hw
      exact pn x w h0
    | none =>
      simp only [npin', pinCur, h0, Option.none_or] at hw
      split at hw
      · rename_i hor
        cases hw
        refine ⟨?_, rfl⟩
        rcases hor with ⟨alv, ha, z, hz, rfl⟩ | ⟨hpos, _, rfl⟩
        · exact (hal alv ha z hz).1
        · exact rb.1 hpos
      · cases hw
  exact ⟨npin', more, curPinned_pinCur,
    ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn', hP npin' more E hPE⟩⟩

/-- **`Inv`'s conclusion at one walk state** `y` (record `psT`) of path `pi`, with the literals the
record holds (`psT.lits`: those the branches taken so far gave, less the ones a collection dropped; the
start contract's own are empty on an accepted certificate, `check_mach_listed` refuses facts):
P1's `CohAtP` at `CutEnv` (the full `CohAt` of #1806 at the activation's frame and the run's constants `X.syms`, with
the run's prophecies `cm pi ar0 w0` / `ma pi ar0 w0` of path `pi` from the start arena `ar0`, as parameters, lead ruling
(b) 12-19 14:03; the value meaning `vn` and the node pins `npin` per hop), the pending paired results pinned to the run's prophecy words `(pw pi ar0 w0).word` (`PendPinned`,
BAR-RES-REPR, LV / P1), no state node or literal reaching a pending result (`PendFree`, LV; P1's
`PendOK` at a collection) and none alive (`AliveIn`), the zones the machine's (`ZonesIn`) and the pinned `ctx` word its `ctx`
address, the src side reading the same `vn`, whose lane tags are the values' own (`VnLane`, P1), the prophecy `cm` right
at the state's own slot (`SlotMem`), the tag and size facts true of the values `vn` gives (`NodeFacts`, BRANCH-FACTS), the names of moved values right
(`MovedInv`, MOVED-OK), and the machine position (`TgtPc`, last). -/
abbrev InvBody (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls)
    (σs : State World) (σt : BeamcProofs.Sim.MachEv.State World) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (y : BeamcProofs.RouteB.Checker.Walk.WState) (psT : certcheck_mach.path_check.P) : Prop :=
  ∃ (Zn : BeamcProofs.CertCheck.Region.Zones)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (npin : Nat → Option (BitVec 64)),
    BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn
        (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits
      (y.1, y.2.1) ∧
    BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn ∧
    (pin.ctx = σt.proc.ctxAddr ∧ BeamcProofs.CertCheck.VnLane.VnLane vn ∧ SlotMem (cm pi ar0 w0) y.2.1 σt ∧
      BeamcProofs.CertCheck.FactDefs.NodeFacts y.1 y.2.1 vn ∧
      MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (ma pi ar0 w0) ∧
      CurPinned psT y.2.1 npin) ∧
    BeamcProofs.CertCheck.PendPin.PendPinned (pw pi ar0 w0).word y.1 psT npin ∧
    (BeamcProofs.CertCheck.PendPin.PendFree psT psT.lits (y.1, y.2.1) ∧
      BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch) ∧
    (SrcPart X c σs pi ci ar0 w0 psT vn (pw pi ar0 w0) y.2.1.epoch.val
        (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) npin) ∨
      SrcOff X pi ci ar0 w0 psT y.2.1.epoch.val npin) ∧
    TgtPc X W pin ci σt y

/-- The antecedents of `Inv` for path `pi` at index `i`. -/
abbrev InvPath (X : CutCtx World) (c : Nat) (π : Nat → Nat) (i : Nat) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (tr : List (Nat × Nat)) : Prop :=
  ci.val = c ∧ Accepted X pi ci ar0 w0 ∧ PathTrace X pi ci tr ∧ i < tr.length ∧
    ∀ j < i, choiceAt tr j = π j

/-- `SmfCur` denotation invariant at step `i` of an accepted cut-walk path. -/
def SmfInvAt (X : CutCtx World) (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (i : Nat) (y : BeamcProofs.RouteB.Checker.Walk.WState) (psT : certcheck_mach.path_check.P) : Prop :=
  ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hs : ci.val < X.segs.val.length) (lits : certcheck_word.Lits) (q : SmfState),
    (∃ w1 ar3 st0 stM env rd ar4 br bf trs sp ar4s st2s ps0 al smf0,
      StartRun X.f X.cert X.abi X.bifs ci.val ar0 w0 w1 ar3 st0 env rd lits ∧
      AliveRun X.f X.cert X.abi ci.val ar0 al ∧
      certcheck_mach.path_check.paired_results ar3 X.f X.cert.cut.paths.val[pi.val]
        X.cert.paths.val[pi.val] (alloc.vec.Vec.deref rd) = ok (some br, ar4) ∧
      certcheck_mach.path_check.term_results ar4 X.f (alloc.vec.Vec.deref br) = ok trs ∧
      BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 X.f X.cert ci st0 = ok stM ∧
      alloc.slice.Slice.to_vec (BuiltinClone (Std.U32 × Std.U32 × Std.Usize)) X.bifs = ok bf ∧
      certcheck_mach.path_check.src_projs X.f X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] = ok sp ∧
      certcheck_mach.path_check.apply_src_projs ar4 stM
        { startP env rd lits bf br trs al X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp }
        ssa_sym.sym.NONE = ok (ar4s, st2s, ps0) ∧
      certcheck_mach.path_check.smf_cur_init ar4s X.f st2s (startBlkOf X.cert ci)
        X.cert.cut.paths.val[pi.val] = ok smf0 ∧
      WalkRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
        (ar4s, st2s, { step := 0#u32, choice := 0#u32 },
          certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
        ps0 (smf0, w1) i y psT q) →
    ∃ (E : Env),
      SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry X.cert.cut.paths.val[pi.val] E y.1 q.1 ∧
      E.literal = X.link.literal ∧ EnvTyped X.f E ∧ X.SrcNames E

/-- **The cut walk invariant**, for the run's prophecies `cm` / `ma` / `pw` (per path). `Facts` and `ValUniq`
(no value has two leaves) are antecedents: `arena_facts_ok` checks them on the final arena of one
`check_mach` run, so they hold of that run's arenas (`ValUniq.of_prefix`), not of every start arena `ar0`. -/
def Inv (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls) (c : Nat) (π : Nat → Nat) (i : Nat)
    (σs : State World) (σt : BeamcProofs.Sim.MachEv.State World) : Prop :=
  ∀ pi ci ar0 w0 tr, ci.val = c → Accepted X pi ci ar0 w0 → PathTrace X pi ci tr →
    i < tr.length → (∀ j < i, choiceAt tr j = π j) →
    ∀ y psT lits, TgtAt X pi ci ar0 w0 i y psT lits →
      BeamcProofs.CertCheck.Walk.Facts y.1 → BeamcProofs.CertCheck.Walk.ValUniq y.1 → y.2.2.2.2 = true →
      InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT ∧
      SmfInvAt X pi ci ar0 w0 i y psT

end BeamcProofs.CertCheck.CutWalk

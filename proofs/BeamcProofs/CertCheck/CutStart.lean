import BeamcProofs.CertCheck.CutContract
import BeamcProofs.CertCheck.PathRank
import BeamcProofs.CertCheck.Source4

/-! # `path_valid` with the walk preamble exposed (LV, CUT-SWITCH)

`PathRank.path_valid` (main) with one more conjunct: the run's walk start comes from a
`StartRun` of its cut (`CutContract.StartRun`), so a cut contract, quantified over every preamble
run, applies to every accepted path of the cut. The proof is `path_valid`'s with the preamble's
binds named. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.CertCheck.PathRank

/-- Case on an `if` at the head of an `= ok` hypothesis without `split` (which runs `simp` over
the whole continuation). -/
local macro "isplit " h:ident : tactic =>
  `(tactic| (rw [ite_eq_iff] at $h:ident; rcases $h:ident with ⟨_, $h:ident⟩ | ⟨_, $h:ident⟩))

/-- `peel_bind` whose continuation is exposed by `change` (an `if` or a bind) rather than by
`dsimp`, which does not reduce `path`'s tuple `match`es. -/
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

/-- The walk's starting `P` (`path`'s record after `source4_facts` and `start_facts`: the src
facts `sf`, the start literals, the paired results). -/
def startP (env : alloc.vec.Vec Std.U32) (rd : alloc.vec.Vec Bool) (lits : certcheck_word.Lits)
    (bf : alloc.vec.Vec (Std.U32 × Std.U32 × Std.Usize))
    (br : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32))
    (sf : alloc.vec.Vec (Std.U32 × Bool)) : certcheck_mach.path_check.P :=
  { env := env, readable := rd, lits := lits,
    lit_at := alloc.vec.Vec.new (Std.U32 × Std.U32 × Bool × Std.U32),
    bars := alloc.vec.Vec.new certcheck_mach.path_check.Bar,
    next_bar := 0#usize, next_pair := 0#usize, next_dec := 0#usize, step := 0#u32,
    epoch := 0#u32, bifs := bf, mem := alloc.vec.Vec.new (Std.U32 × Std.U8 × Std.U32),
    heap := ssa_sym.sym.NONE, heap0 := ssa_sym.sym.NONE, bar_res := br,
    decided := alloc.vec.Vec.new (Std.U32 × Bool), facts := sf }

theorem path_valid_start {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {segs : Slice opt_verify.seg.Segment} {cert : certfmt.Cert} {pi ci : Std.Usize}
    {bifs : Slice (Std.U32 × Std.U32 × Std.Usize)} {abi : certcheck_mach.path_check.Abi}
    {vals : Slice BeamcCore.Opt.witness.ValFact}
    {work : Std.U64} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {work' : Std.U64}
    (h : certcheck_mach.path_check.path ar f vals segs cert pi ci bifs abi work =
      ok (opt_verify.VALID, ar', work')) :
    ∃ (hpc : pi.val < cert.cut.paths.val.length) (hpx : pi.val < cert.paths.val.length)
      (hseg : ci.val < segs.val.length) (hk : ci.val < cert.contracts.val.length),
      ∃ (ar4 : BeamcCore.Opt.ssa_sym.sym.Arena) (w1 : Std.U64) (st : certcheck_mach.MState)
        (env : alloc.vec.Vec Std.U32) (rd : alloc.vec.Vec Bool) (sf : alloc.vec.Vec (Std.U32 × Bool))
        (lits : certcheck_word.Lits)
        (bf : alloc.vec.Vec (Std.U32 × Std.U32 × Std.Usize))
        (ar3 : BeamcCore.Opt.ssa_sym.sym.Arena)
        (br : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32))
        (ar5 : BeamcCore.Opt.ssa_sym.sym.Arena) (w2 : Std.U64) (st3 : certcheck_mach.MState)
        (ps : certcheck_mach.path_check.P) (cur : certcheck_mach.Cursor)
        (tend : Option opt_verify.seg.SegEnd) (mem : alloc.vec.Vec (Std.U32 × Std.U8 × Std.U32))
        (heap heap0 : Std.U32) (ar7 : BeamcCore.Opt.ssa_sym.sym.Arena)
        (fo : certcheck_mach.path_check.SrcOut) (ar8 : BeamcCore.Opt.ssa_sym.sym.Arena)
        (ps1 : certcheck_mach.path_check.P) (w3 : Std.U64),
      StartRun f cert abi bifs vals ci.val ar work w1 ar3 st env rd sf lits ∧
      certcheck_mach.path_check.path_loop1 ar4 w1 cert.cut.paths.val[pi.val] segs.val[ci.val] st
          opt_verify.VALID (startP env rd lits bf br sf)
          { step := 0#u32, choice := 0#u32 } none true =
        ok (ar5, w2, cert.cut.paths.val[pi.val], st3, opt_verify.VALID, ps, cur, tend) ∧
      UScalar.cast .Usize cur.choice = alloc.vec.Vec.len cert.cut.paths.val[pi.val].g_arms ∧
      alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
        (alloc.vec.Vec.len f.val_types) ssa_sym.sym.NONE = ok env ∧
      (∃ v14, alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool)
          (alloc.vec.Vec.len f.val_types) false = ok v14 ∧
        certcheck_mach.path_check.mark_readable f cert.contracts.val[ci.val] v14 = ok rd) ∧
      alloc.slice.Slice.to_vec (BuiltinClone (Std.U32 × Std.U32 × Std.Usize)) bifs = ok bf ∧
      certcheck_mach.path_check.paired_results ar3 f cert.cut.paths.val[pi.val]
        cert.paths.val[pi.val] = ok (some br, ar4) ∧
      alloc.vec.CloneVec.clone (BuiltinClone (Std.U32 × Std.U8 × Std.U32)) st3.mem = ok mem ∧
      certcheck_mach.path_check.src_walk ar7 f cert ci cert.paths.val[pi.val]
        cert.cut.paths.val[pi.val]
        { ps with epoch := st3.epoch, mem := mem, heap := heap, heap0 := heap0 } w2 =
        ok (fo, ar8, ps1, w3) ∧
      ((∃ t, fo = .Exit t) ∨ (∃ c r, fo = .Raise c r) ∨ fo = .Bad opt_verify.VALID ∨
       ∃ t a, fo = .Edge t a ∧ cert.cut.paths.val[pi.val].«end» = .Block t ∧
         ∃ (ec : Nat) (hec : ec < cert.cut.cuts.val.length), (cert.cut.cuts.val[ec]).2 = t ∧
           (cert.cut.paths.val[pi.val].f_blocks.val = [] →
             ∃ (h1 : ec < cert.cut_rank.val.length) (h2 : ci.val < cert.cut_rank.val.length),
               (cert.cut_rank.val[ec]).val < (cert.cut_rank.val[ci.val]).val)) := by
  unfold certcheck_mach.path_check.path at h
  pb h as pc with hpc
  pb h as px with hpx
  obtain ⟨hpcl, rfl⟩ := vidx_ok _ _ _ hpc
  obtain ⟨hpxl, rfl⟩ := vidx_ok _ _ _ hpx
  pb h as k with hk
  obtain ⟨hkl, rfl⟩ := vidx_ok _ _ _ hk
  pb h as seg with hseg
  obtain ⟨hsegl, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hseg
  refine ⟨hpcl, hpxl, hsegl, hkl, ?_⟩
  pb h as st0 with hst0
  pb h as vub with hvub
  pb h as ⟨ar1, work1, v5, v6, v7, v8, v9, mc, v10, st1, code⟩ with h1
  obtain ⟨_, _, _, _, e1⟩ := path_loop0_k h1
  simp only [Prod.mk.injEq] at e1
  obtain ⟨-, -, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, -⟩ := e1
  isplit h
  · ok_inj h; rename_i hne; simp [h.1] at hne
  rename_i hcode
  have hcode' := bne_false hcode
  subst hcode'
  pb h as ⟨ar2, st2⟩ with hheap
  pb h as v11 with hv11
  pb h as l with hl
  pb h as v12 with hv12
  pb h as v13 with hv13
  pb h as v14 with hv14
  pb h as v15 with hv15
  pb h as ⟨ar3, ps0⟩ with hs4
  pb h as ci1 with hci1
  obtain ⟨hil, rfl⟩ := vidx_ok _ _ _ hci1
  pb h as ⟨ar40, l1⟩ with hsf
  pb h as ⟨o, ar4⟩ with hpr
  rcases o with _ | br
  · change ok _ = _ at h; ok_inj h; exact absurd h.1 valid_ne_sync.symm
  pb h as ⟨ar5, work2, pc1, st3, code1, ps, cur, tend⟩ with hloop
  have hpc1 := path_loop1_pc hloop
  simp only at hpc1
  subst hpc1
  isplit h
  · ok_inj h; rename_i hne; simp [h.1] at hne
  rename_i hcode1
  have hcode1' := bne_false hcode1
  subst hcode1'
  pb h as i5 with hi5
  isplit h
  · ok_inj h; exact absurd h.1 valid_ne_sync.symm
  rename_i hch
  have hch' := bne_false hch
  have hi5' := Result.ok_injective hi5
  subst hi5'
  pb h as v16 with hv16
  pb h as ⟨ar6, st4, i7⟩
  pb h as ⟨ar7, st5, i8⟩
  pb h as ⟨fo, ar8, ps1, work3⟩ with hsrc
  have hps := (BeamcProofs.CertCheck.Source4.source4_facts_spec hs4).2
  have hstart : StartRun f cert abi bifs vals ci.val ar work work1 ar40 { st2 with epoch_regs := v11 }
      v13 v15 ps0.facts l1 :=
    ⟨hkl, hil, st0, st1, st2, ar1, ar2, ar3, v11, v14, l, v12, ps0, vub, hst0, hvub, h1, hheap, hv11,
      rfl, hl, hv12, hv13, hv14, hv15, hs4, rfl, hsf⟩
  have hl0 : ps0.lits = l := by rw [hps]
  rw [hps] at hloop
  refine ⟨_, _, _, v13, v15, ps0.facts, l1, v12, ar40, br, ar5, work2, st3, ps, cur, tend, v16, i7,
    i8, ar7, fo, ar8, ps1, work3, hstart, hloop, hch', hv13, ⟨v14, hv14, hv15⟩, hv12, hpr, hv16,
    hsrc, ?_⟩
  rcases fo with ⟨t, a⟩ | ⟨t⟩ | ⟨c, r⟩ | ⟨x⟩
  · -- `Edge t a`
    change (ite _ _ _) = _ at h
    isplit h
    · ok_inj h; exact absurd h.1 valid_ne_sync.symm
    isplit h
    · ok_inj h; exact absurd h.1 valid_ne_sync.symm
    isplit h
    · ok_inj h; exact absurd h.1 valid_ne_sync.symm
    rcases tend with _ | se
    · change ok _ = _ at h; ok_inj h; exact absurd h.1 valid_ne_end.symm
    rcases se with ⟨block, _⟩ | _ | _ | _ | _
    · change (Std.bind _ _) = _ at h
      pb h as ec
      isplit h
      · ok_inj h; exact absurd h.1 valid_ne_end.symm
      rename_i hec_none
      rcases hend : (cert.cut.paths.val[pi.val]).«end» with b | _ | _ | _ <;>
        rw [hend] at h
      · change (Std.bind _ _) = _ at h
        pb h with hcast
        pb h as ⟨cb, cs⟩ with hcut
        obtain ⟨hecl, hcuteq⟩ := vidx_ok _ _ _ hcut
        isplit h
        · ok_inj h; exact absurd h.1 valid_ne_end.symm
        rename_i hcs
        isplit h
        · ok_inj h; exact absurd h.1 valid_ne_end.symm
        rename_i htb
        have hcs' : cs = b := UScalar.eq_of_val_eq (by simpa using hcs)
        have htb' : t = b := UScalar.eq_of_val_eq (by simpa using htb)
        subst hcs' htb'
        refine .inr (.inr (.inr ⟨_, a, rfl, rfl, _, hecl, ?_, ?_⟩))
        · rw [← hcuteq]
        · intro hfb
          pb h as b1 with hemp
          have hb1 : b1 = true := by
            unfold alloc.vec.Vec.is_empty at hemp
            have := Result.ok_injective hemp
            rw [← this]; simp [hfb]
          subst hb1
          rw [ite_eq_iff] at h
          obtain ⟨-, h⟩ := h.resolve_right (fun ⟨hn, _⟩ => hn rfl)
          pb h with hcast2
          pb h as r1 with hr1
          pb h as r2 with hr2
          obtain ⟨h1, rfl⟩ := vidx_ok _ _ _ hr1
          obtain ⟨h2, rfl⟩ := vidx_ok _ _ _ hr2
          isplit h
          · ok_inj h; exact absurd h.1 valid_ne_rank.symm
          rename_i hlt
          have hc1 := Result.ok_injective hcast
          have hc2 := Result.ok_injective hcast2
          subst hc1 hc2
          have hlt' := hlt
          simp only [ge_iff_le, UScalar.le_equiv, not_le] at hlt'
          exact ⟨h1, h2, hlt'⟩
      all_goals (change ok _ = _ at h; ok_inj h; exact absurd h.1 valid_ne_end.symm)
    all_goals (change ok _ = _ at h; ok_inj h; exact absurd h.1 valid_ne_end.symm)
  · exact .inl ⟨t, rfl⟩
  · exact .inr (.inl ⟨c, r, rfl⟩)
  · change ok _ = _ at h; ok_inj h; exact .inr (.inr (.inl (by rw [h.1])))

end BeamcProofs.CertCheck.CutWalk

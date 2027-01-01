import BeamcCore.CertCheck.Funs
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.CertCheck.Tactics

/-! # Rule 2: the rank comparison of an accepted path (LV, CUT-SWITCH)

`RULES.md` rule 2: on `VALID`, the `CC_RANK` comparison of the extracted
`certcheck_mach.path_check.path` gives `RankOk`'s `empty_desc` (`RouteB/CutRank.lean`): a path
that ends at a cut and walks no src block (`f_blocks` empty) ends at a cut of strictly lower
`cut_rank` than its start cut. `RankOk.len_lt` is not a checker rule: the composition takes `M`
above every path length (`Checked.M`, the walk interface).

`path_valid` reads an accepted `path` run off `= ok`: the run it reads (the tgt walk with its
initial state, consuming every arm, and the src walk on the function and the certificate's own
path, `path_loop0_k` / `path_loop1_pc`), the src walk's result, and, when it ends
at a block edge, the end cut and the rank comparison. The src walk ends in one of four ways:

* `Exit` / `Raise`: an exit path (rule 10); its `RankOk` comes from the src walk taking the exit
  row (src progress, rule 8), not from `cut_rank`;
* `Edge t a`: the path's certificate end is `Block t`, `cuts[ec].2 = t` for the end cut `ec`
  (`find_cut` of the tgt end label), and with no src block `cut_rank[ec] < cut_rank[ci]`;
* `Bad VALID`: the src walk passes its code through; every `SrcOut::Bad` it builds carries a
  rejection constant (`certcheck_mach.rs` `src_walk` / `src_block` / `src_row`), which the src
  walk lemma (rule 8) states.

The tgt walk (`path_loop1`) hands back the path certificate it was given (`path_loop1_pc`), so the
src walk and the comparison read the certificate's own path. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.PathRank

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)

/-- The tgt walk loop returns the path certificate it was given. -/
theorem path_loop1_pc {ar fi ma fa arity cc pt rt blks vts work pc px seg st code ps smf cur e running}
    {r : BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64 × BeamcCore.Opt.opt_verify.cut.PathCert ×
      certcheck_mach.MState × Std.U8 × certcheck_mach.path_check.P × certcheck_mach.Cursor ×
      Option opt_verify.seg.SegEnd}
    (h : certcheck_mach.path_check.path_loop1 ar fi ma fa arity cc pt rt blks vts work pc px seg st code ps smf cur e running = ok r) :
    r.2.2.1 = pc := by
  unfold certcheck_mach.path_check.path_loop1 at h
  refine loop_success _ (fun _ => True) (fun r => r.2.2.1 = pc) (fun _ _ _ _ => trivial) ?_ _ _
    trivial h
  rintro ⟨ar1, work1, st1, code1, ps1, smf1, cur1, end1, running1⟩ y - step
  unfold certcheck_mach.path_check.path_loop1.body at step
  dsimp only at step
  split at step
  · split at step
    · peel_bind step as ⟨ev, ar2, st2, cur2⟩
      peel_bind step
      peel_bind step
      peel_bind step as ⟨⟨c2, e2⟩, ar3, st3, ps2, cur3⟩
      peel_bind step
      peel_bind step as ⟨st4, smf2, work2⟩
      rcases e2 with _ | _ <;> simp at step
    · ok_inj step; subst step; rfl
  · ok_inj step; subst step; rfl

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

theorem valid_ne_sync : opt_verify.VALID ≠ certcheck.CC_SYNC := by
  unfold opt_verify.VALID certcheck.CC_SYNC; decide

theorem valid_ne_end : opt_verify.VALID ≠ certcheck.CC_END := by
  unfold opt_verify.VALID certcheck.CC_END; decide

theorem valid_ne_rank : opt_verify.VALID ≠ certcheck.CC_RANK := by
  unfold opt_verify.VALID certcheck.CC_RANK; decide

/-- The start-contract loop returns the contract's own fields. -/
theorem path_loop0_k {f : BeamcCore.Opt.ssa.SsaFunction} {k : BeamcCore.Opt.certfmt.ContractExt} {ar work st alive0 code i r}
    (h : certcheck_mach.path_check.path_loop0 ar f work k st alive0 code i = ok r) :
    ∃ ar' w' st' c', r = (ar', w', k.copies, k.claims, k.pending, k.avail, k.live, k.mach,
      k.mach_locs, st', c') := by
  unfold certcheck_mach.path_check.path_loop0 at h
  refine loop_success _ (fun _ => True) (fun r => ∃ ar' w' st' c', r = (ar', w', k.copies, k.claims,
    k.pending, k.avail, k.live, k.mach, k.mach_locs, st', c'))
    (fun _ _ _ _ => trivial) ?_ _ _ trivial h
  rintro ⟨ar1, w1, st1, c1, j⟩ y - step
  unfold certcheck_mach.path_check.path_loop0.body at step
  dsimp only at step
  split at step
  · split at step
    · peel_bind step
      peel_bind step as ⟨c2, ar2, st2, w2⟩
      peel_bind step
      simp at step
    · ok_inj step; subst step; exact ⟨_, _, _, _, rfl⟩
  · ok_inj step; subst step; exact ⟨_, _, _, _, rfl⟩

theorem bne_false {α} [BEq α] [LawfulBEq α] {a b : α} (h : ¬ (a != b) = true) : a = b := by
  simpa using h

/-- **Rule 2**, with the run it reads: an accepted `path` run for path `pi` from cut `ci`. The
conclusion names what `path` builds before the src walk, so the src walk lemma (rule 8) and the
walk interface apply to the same run: the tgt walk (`path_loop1`) from the start state `st` on
segment `segs[ci]` with the certificate's arms, its initial `P` (env all `NONE`, `readable` from
`mark_readable` of the start contract, start-fact literals `lits`, no barriers, no decided
conditions, the paired barrier results `br` from `paired_results`, the start's alive set `al`,
cursors at 0),
consuming every arm; and the src walk on `f`, the certificate's own path, from the tgt walk's `P`
with its epoch, memory and heap words. -/
theorem path_valid {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {segs : Slice opt_verify.seg.Segment} {cert : BeamcCore.Opt.certfmt.Cert} {pi ci : Std.Usize}
    {bifs : Slice (Std.U32 × Std.U32 × Std.Usize)} {abi : certcheck_mach.path_check.Abi}
    {work : Std.U64} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {work' : Std.U64}
    (h : certcheck_mach.path_check.path ar f segs cert pi ci bifs abi work =
      ok (opt_verify.VALID, ar', work')) :
    ∃ (hpc : pi.val < cert.cut.paths.val.length) (hpx : pi.val < cert.paths.val.length)
      (hseg : ci.val < segs.val.length) (hk : ci.val < cert.contracts.val.length),
      ∃ (ar4 : BeamcCore.Opt.ssa_sym.sym.Arena) (w1 : Std.U64) (st : certcheck_mach.MState)
        (env : alloc.vec.Vec Std.U32) (rd : alloc.vec.Vec Bool) (lits : certcheck_word.Lits)
        (bf : alloc.vec.Vec (Std.U32 × Std.U32 × Std.Usize))
        (ar3 : BeamcCore.Opt.ssa_sym.sym.Arena)
        (br : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32))
        (ar5 : BeamcCore.Opt.ssa_sym.sym.Arena) (w2 : Std.U64) (st3 : certcheck_mach.MState)
        (ps : certcheck_mach.path_check.P) (cur : certcheck_mach.Cursor)
        (tend : Option opt_verify.seg.SegEnd) (mem : alloc.vec.Vec (Std.U32 × Std.U8 × Std.U32))
        (heap heap0 : Std.U32) (room : Std.I64) (ar7 : BeamcCore.Opt.ssa_sym.sym.Arena)
        (fo : certcheck_mach.path_check.SrcOut) (ar8 : BeamcCore.Opt.ssa_sym.sym.Arena)
        (ps1 : certcheck_mach.path_check.P) (w3 : Std.U64) (tr : alloc.vec.Vec Std.U32)
        (al : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32))
        (mv : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (pst : alloc.vec.Vec certcheck_mach.Past)
        (lt : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U64))
        (sps : alloc.vec.Vec certcheck_mach.path_check.SrcProj)
        (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (stS : certcheck_mach.MState)
        (ps0 : certcheck_mach.path_check.P)
        (smf : certcheck_mach.path_check.SmfCur),
      certcheck_mach.path_check.src_projs f cert.cut.paths.val[pi.val] cert.paths.val[pi.val] = ok sps ∧
      certcheck_mach.path_check.apply_src_projs ar4 st
        { env := env, readable := rd, lits := lits,
          lit_at := alloc.vec.Vec.new (Std.U32 × Std.U32 × Bool × Std.U32),
          lits_ep := alloc.vec.Vec.new (Std.U32 × alloc.vec.Vec (Std.U32 × Bool)),
          bars := alloc.vec.Vec.new certcheck_mach.path_check.Bar,
          next_bar := 0#usize, next_pair := 0#usize, next_dec := 0#usize, step := 0#u32,
          epoch := 0#u32, bifs := bf, mem := alloc.vec.Vec.new (Std.U32 × Std.U8 × Std.U32),
          heap := ssa_sym.sym.NONE, heap0 := ssa_sym.sym.NONE, room := 0#i64, bar_res := br,
          decided := alloc.vec.Vec.new (Std.U32 × Bool), term_res := tr,
          gc_epochs := alloc.vec.Vec.new Std.U32,
          stack_lo := abi.stack_lo, stack_hi := abi.stack_hi, alive := al,
          moved := alloc.vec.Vec.new (Std.U32 × Std.U32 × Std.U32),
          past := alloc.vec.Vec.new certcheck_mach.Past, seed := alloc.vec.Vec.new (Std.U32 × Std.U32),
          lit_tuples := lt,
          src_projs := sps,
          src_proj_words := alloc.vec.Vec.new (Std.U32 × Std.U32) } ssa_sym.sym.NONE =
        ok (arS, stS, ps0) ∧
      certcheck_mach.path_check.smf_cur_init arS f stS
        (if h : ci.val < cert.cut.cuts.val.length then UScalar.cast .Usize (cert.cut.cuts.val[ci.val].2)
         else core.num.Usize.MAX) cert.cut.paths.val[pi.val] = ok smf ∧
      certcheck_mach.path_check.path_loop1 arS f.id f.mod_atom f.fun_atom f.arity f.conv
          f.param_types f.ret_types f.blocks f.val_types w1 cert.cut.paths.val[pi.val]
          cert.paths.val[pi.val] segs.val[ci.val] stS
          opt_verify.VALID ps0 smf { step := 0#u32, choice := 0#u32 } none true =
        ok (ar5, w2, cert.cut.paths.val[pi.val], st3, opt_verify.VALID, ps, cur, tend) ∧
      UScalar.cast .Usize cur.choice = alloc.vec.Vec.len cert.cut.paths.val[pi.val].g_arms ∧
      alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
        (alloc.vec.Vec.len f.val_types) ssa_sym.sym.NONE = ok env ∧
      (∃ v14, alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool)
          (alloc.vec.Vec.len f.val_types) false = ok v14 ∧
        certcheck_mach.path_check.mark_readable f cert.contracts.val[ci.val] v14 = ok rd) ∧
      alloc.slice.Slice.to_vec (BuiltinClone (Std.U32 × Std.U32 × Std.Usize)) bifs = ok bf ∧
      certcheck_mach.path_check.paired_results ar3 f cert.cut.paths.val[pi.val]
        cert.paths.val[pi.val] (alloc.vec.Vec.deref rd) = ok (some br, ar4) ∧
      certcheck_mach.path_check.term_results ar4 f (alloc.vec.Vec.deref br) = ok tr ∧
      alloc.vec.CloneVec.clone (BuiltinClone (Std.U32 × Std.U8 × Std.U32)) st3.mem = ok mem ∧
      certcheck_mach.path_check.src_walk ar7 f cert ci cert.paths.val[pi.val]
        cert.cut.paths.val[pi.val]
        { ps with epoch := st3.epoch, mem := mem, heap := heap, heap0 := heap0, room := room,
                  moved := mv, past := pst } w2 =
        ok (fo, ar8, ps1, w3) ∧
      ((∃ t, fo = .Exit t) ∨ (∃ c r, fo = .Raise c r) ∨ fo = .Bad opt_verify.VALID ∨
       ∃ t a, fo = .Edge t a ∧ cert.cut.paths.val[pi.val].«end» = .Block t ∧
         ∃ (ec : Nat) (hec : ec < cert.cut.cuts.val.length), (cert.cut.cuts.val[ec]).2 = t ∧
           (∃ (gb : Std.U32) (ws : alloc.vec.Vec Std.U32) (ecU : Std.U32),
             tend = some (.Edge gb ws) ∧
             opt_verify.cut.find_cut (alloc.vec.Vec.deref cert.cut.cuts) gb = ok ecU ∧
             ec = (UScalar.cast .Usize ecU).val) ∧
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
  pb h
  pb h as vub
  pb h as vraw
  pb h as ⟨homes, ar0⟩
  pb h as ⟨alive0, ar0a⟩
  pb h as ⟨ar1, work1, v5, v6, v7, v8, v9, mc, v10, st1, code⟩ with h1
  obtain ⟨_, _, _, _, e1⟩ := path_loop0_k h1
  simp only [Prod.mk.injEq] at e1
  obtain ⟨-, -, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, -⟩ := e1
  isplit h
  · ok_inj h; rename_i hne; simp [h.1] at hne
  rename_i hcode
  have hcode' := bne_false hcode
  subst hcode'
  pb h as ⟨ar2, st2⟩
  pb h as v11
  pb h as l
  pb h as v12 with hv12
  pb h as lt
  pb h as al
  pb h as v13 with hv13
  pb h as v14 with hv14
  pb h as v15 with hv15
  pb h as ci1
  pb h as ⟨ar40, l1⟩
  pb h as ⟨o, ar4⟩ with hpr
  rcases o with _ | br
  · change ok _ = _ at h; ok_inj h; exact absurd h.1 valid_ne_sync.symm
  pb h as tr with htr
  pb h as stM with hsm
  pb h as sps with hsps
  pb h as ⟨arS, stS, ps0⟩ with hap
  pb h as startBlk with hsb
  have hsb_eq : startBlk =
      if h : ci.val < cert.cut.cuts.val.length then UScalar.cast .Usize (cert.cut.cuts.val[ci.val].2)
      else core.num.Usize.MAX := by
    by_cases hci : ci.val < cert.cut.cuts.val.length
    · rw [dif_pos hci]
      rw [if_pos (by simpa [alloc.vec.Vec.len] using hci)] at hsb
      obtain ⟨⟨_, c0⟩, hc0, hsb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsb
      have hc0_eq := (BeamcProofs.Ssa.vidx_ok _ _ _ hc0).2
      rw [hc0_eq] at hsb
      exact (Result.ok_injective hsb).symm
    · rw [dif_neg hci]
      rw [if_neg (by simpa [alloc.vec.Vec.len] using hci)] at hsb
      exact (Result.ok_injective hsb).symm
  pb h as smf with hsmf
  rw [hsb_eq] at hsmf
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
  pb h as ⟨st5, i8⟩
  pb h as ⟨st6, i9⟩
  pb h as mv
  pb h as pst
  pb h as ⟨fo, ar8, ps1, work3⟩ with hsrc
  refine ⟨_, _, _, v13, v15, l1, v12, ar40, br, ar5, work2, st3, ps, cur, tend, v16, i7, i8, i9, ar6,
    fo, ar8, ps1, work3, tr, al, mv, pst, lt, sps, arS, stS, ps0, smf, hsps, hap, hsmf, hloop, hch', hv13, ⟨v14, hv14, hv15⟩, hv12, hpr, htr, hv16, hsrc, ?_⟩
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
    rcases se with ⟨block, wsE⟩ | _ | _ | _ | _
    · change (Std.bind _ _) = _ at h
      pb h as ec with hfc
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
        refine .inr (.inr (.inr ⟨_, a, rfl, rfl, _, hecl, ?_, ⟨block, wsE, ec, rfl, hfc, by
          have hc0 := Result.ok_injective hcast; rw [← hc0]⟩, ?_⟩))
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

end BeamcProofs.CertCheck.PathRank

import BeamcProofs.CertCheck.CutContract
import BeamcProofs.CertCheck.PathRank
import BeamcProofs.CertCheck.BootRun
import BeamcProofs.CertCheck.SrcMustFacts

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

/-- The walk's starting `P` (`path`'s record after `start_facts`: the start literals, the paired
results `br` and their term results `tr`). -/
def startP (env : alloc.vec.Vec Std.U32) (rd : alloc.vec.Vec Bool) (lits : certcheck_word.Lits)
    (bf : alloc.vec.Vec (Std.U32 × Std.U32 × Std.Usize))
    (br : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32))
    (tr : alloc.vec.Vec Std.U32) (al : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32))
    (stack_lo : Std.I64 := 0#i64) (stack_hi : Std.I64 := 0#i64)
    (lt : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U64) :=
      alloc.vec.Vec.new (Std.U32 × alloc.vec.Vec Std.U64)) :
    certcheck_mach.path_check.P :=
  { env := env, readable := rd, lits := lits,
    lit_at := alloc.vec.Vec.new (Std.U32 × Std.U32 × Bool × Std.U32),
    lits_ep := alloc.vec.Vec.new (Std.U32 × alloc.vec.Vec (Std.U32 × Bool)),
    bars := alloc.vec.Vec.new certcheck_mach.path_check.Bar,
    next_bar := 0#usize, next_pair := 0#usize, next_dec := 0#usize, step := 0#u32,
    epoch := 0#u32, bifs := bf, mem := alloc.vec.Vec.new (Std.U32 × Std.U8 × Std.U32),
    heap := ssa_sym.sym.NONE, heap0 := ssa_sym.sym.NONE, room := 0#i64, bar_res := br,
    decided := alloc.vec.Vec.new (Std.U32 × Bool), term_res := tr,
    gc_epochs := alloc.vec.Vec.new Std.U32,
    stack_lo := stack_lo, stack_hi := stack_hi, alive := al,
    moved := alloc.vec.Vec.new (Std.U32 × Std.U32 × Std.U32), past := alloc.vec.Vec.new certcheck_mach.Past,
    seed := alloc.vec.Vec.new (Std.U32 × Std.U32),
    lit_tuples := lt,
    src_projs := alloc.vec.Vec.new certcheck_mach.path_check.SrcProj,
    src_proj_words := alloc.vec.Vec.new (Std.U32 × Std.U32) }

/-- **The walk's initial alive table** (WORD-ALIVE, #1818): `path` computes the start contract's
leaves (`start_alive`, after `csr_home_nodes`) and the walk starts with them as epoch 0's entry. -/
def AliveRun (f : BeamcCore.Opt.ssa.SsaFunction) (cert : BeamcCore.Opt.certfmt.Cert)
    (abi : certcheck_mach.path_check.Abi) (c : Nat) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (al : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)) : Prop :=
  ∃ (hk : c < cert.contracts.val.length) (homes : alloc.vec.Vec (Std.U32 × Std.U32))
    (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena) (alive0 : alloc.vec.Vec Std.U32)
    (arA : BeamcCore.Opt.ssa_sym.sym.Arena),
    certcheck_mach.csr_home_nodes ar0 (alloc.vec.Vec.deref abi.csr_slots) = ok (homes, ar1) ∧
    certcheck_mach.path_check.start_alive ar1 f cert.contracts.val[c] = ok (alive0, arA) ∧
    alloc.vec.Vec.push (alloc.vec.Vec.new (Std.U32 × alloc.vec.Vec Std.U32)) (0#u32, alive0) = ok al

/-- `AliveRun` is a function of its inputs. -/
theorem AliveRun.det {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {c : Nat} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {al al' : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h1 : AliveRun f cert abi c ar0 al) (h2 : AliveRun f cert abi c ar0 al') : al' = al := by
  obtain ⟨hk, homes, ar1, a0, arA, e1, e2, e3⟩ := h1
  obtain ⟨hk', homes', ar1', a0', arA', e1', e2', e3'⟩ := h2
  rw [e1] at e1'
  simp only [Result.ok.injEq, Prod.mk.injEq] at e1'
  obtain ⟨rfl, rfl⟩ := e1'
  rw [e2] at e2'
  simp only [Result.ok.injEq, Prod.mk.injEq] at e2'
  obtain ⟨rfl, rfl⟩ := e2'
  rw [e3] at e3'
  exact (Result.ok_injective e3').symm

/-- The initial table is of epoch 0. -/
theorem AliveRun.epoch_le {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {c : Nat} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {al : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)} (h : AliveRun f cert abi c ar0 al) {e : Nat} :
    ∀ x ∈ al.val, x.1.val ≤ e := by
  obtain ⟨-, homes, ar1, a0, arA, -, -, h3⟩ := h
  rw [BeamcProofs.Ssa.push_ok _ _ _ h3]
  intro x hx
  simp at hx
  subst hx
  simp

/-- `reg_get` keeps the moved names and the closed epochs. -/
theorem reg_get_moved {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState} {r x : Std.U32}
    (h : certcheck_mach.reg_get ar st r = ok (x, ar', st')) : st'.moved = st.moved ∧ st'.past = st.past := by
  have ins : ∀ (i : Std.Usize), (do
        let (x, ar1) ← ssa_sym.sym.Arena.impl.fresh ar
        let v ← certcheck_word.insert_pair st.regs i (r, x)
        ok (x, ar1, { st with regs := v })) = ok (x, ar', st') → st'.moved = st.moved ∧ st'.past = st.past := by
    intro i h
    obtain ⟨⟨x1, a1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2]
    exact ⟨rfl, rfl⟩
  unfold certcheck_mach.reg_get at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · obtain ⟨⟨k, v⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if k = r then _ else _) = _ at h
    split at h
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      rw [← e.2.2]
      exact ⟨rfl, rfl⟩
    · exact ins _ h
  · exact ins _ h

/-- A closed epoch's clone is the epoch. -/
theorem past_clone (p : certcheck_mach.Past) : certcheck_mach.Past.Insts.CoreCloneClone.clone p = ok p := by
  unfold certcheck_mach.Past.Insts.CoreCloneClone.clone
  rw [BeamcProofs.CertCheck.BootRun.vec_clone_id (fun _ => rfl)]
  cases p
  simp only [Aeneas.Std.lift, core.clone.impls.CloneU32.clone, core.clone.impls.CloneI64.clone, Aeneas.Std.bind_ok]

/-- **What `path` hands the src walk of the collections' names**: the target walk's last state's, which reading the
heap register keeps. -/
theorem handed_moved {hreg : Std.U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st4 st5 st6 : certcheck_mach.MState}
    {heap heap0 : Std.U32} {room : Std.I64} {mv : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)}
    {pst : alloc.vec.Vec certcheck_mach.Past}
    (h1 : (if hreg = ssa_sym.sym.NONE then Result.ok (ar, st, ssa_sym.sym.NONE)
      else do
        let (i8, ar8, st5) ← certcheck_mach.reg_get ar st hreg
        Result.ok (ar8, st5, i8)) = Result.ok (ar', st4, heap))
    (h2 : (if hreg = ssa_sym.sym.NONE then Result.ok (st4, ssa_sym.sym.NONE)
      else do
        let i7 ← if st4.room <= 0#i64 then Result.ok ssa_sym.sym.NONE else Result.ok st4.heap0
        Result.ok (st4, i7)) = Result.ok (st5, heap0))
    (h3 : (if heap0 = ssa_sym.sym.NONE then Result.ok (st5, 0#i64) else Result.ok (st5, st5.room)) =
      Result.ok (st6, room))
    (hm : alloc.vec.CloneVec.clone (BuiltinClone (Std.U32 × Std.U32 × Std.U32)) st6.moved = ok mv)
    (hp : alloc.vec.CloneVec.clone certcheck_mach.Past.Insts.CoreCloneClone st6.past = ok pst) :
    mv = st.moved ∧ pst = st.past := by
  have e1 : st4.moved = st.moved ∧ st4.past = st.past := by
    split at h1
    · have e := Result.ok_injective h1
      simp only [Prod.mk.injEq] at e
      rw [← e.2.1]
      exact ⟨rfl, rfl⟩
    · obtain ⟨⟨i, a, s⟩, hg, h1⟩ := (bind_eq_ok _ _ _).mp h1
      have e := Result.ok_injective h1
      simp only [Prod.mk.injEq] at e
      rw [← e.2.1]
      exact reg_get_moved hg
  have e2 : st5 = st4 := by
    split at h2
    · exact (congrArg Prod.fst (Result.ok_injective h2)).symm
    · obtain ⟨i7, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
      exact (congrArg Prod.fst (Result.ok_injective h2)).symm
  have e3 : st6 = st5 := by
    split at h3 <;> exact (congrArg Prod.fst (Result.ok_injective h3)).symm
  rw [BeamcProofs.CertCheck.BootRun.vec_clone_id (fun _ => rfl)] at hm
  rw [BeamcProofs.CertCheck.BootRun.vec_clone_id past_clone] at hp
  rw [← Result.ok_injective hm, ← Result.ok_injective hp, e3, e2]
  exact e1

theorem path_valid_start {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {segs : Slice opt_verify.seg.Segment} {cert : BeamcCore.Opt.certfmt.Cert} {pi ci : Std.Usize}
    {bifs : Slice (Std.U32 × Std.U32 × Std.Usize)} {abi : certcheck_mach.path_check.Abi}
    {work : Std.U64} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {work' : Std.U64}
    (h : certcheck_mach.path_check.path ar f segs cert pi ci bifs abi work =
      ok (opt_verify.VALID, ar', work')) :
    ∃ (hpc : pi.val < cert.cut.paths.val.length) (hpx : pi.val < cert.paths.val.length)
      (hseg : ci.val < segs.val.length) (hk : ci.val < cert.contracts.val.length),
      ∃ (ar4 : BeamcCore.Opt.ssa_sym.sym.Arena) (w1 : Std.U64) (st stM : certcheck_mach.MState)
        (env : alloc.vec.Vec Std.U32) (rd : alloc.vec.Vec Bool)
        (lits : certcheck_word.Lits)
        (bf : alloc.vec.Vec (Std.U32 × Std.U32 × Std.Usize))
        (ar3 : BeamcCore.Opt.ssa_sym.sym.Arena)
        (br : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32))
        (ar5 : BeamcCore.Opt.ssa_sym.sym.Arena) (w2 : Std.U64) (st3 : certcheck_mach.MState)
        (ps : certcheck_mach.path_check.P) (cur : certcheck_mach.Cursor)
        (sp : alloc.vec.Vec certcheck_mach.path_check.SrcProj)
        (ar4s : BeamcCore.Opt.ssa_sym.sym.Arena) (st2s : certcheck_mach.MState)
        (ps0 : certcheck_mach.path_check.P)
        (tend : Option opt_verify.seg.SegEnd) (mem : alloc.vec.Vec (Std.U32 × Std.U8 × Std.U32))
        (heap heap0 : Std.U32) (room : Std.I64) (ar7 : BeamcCore.Opt.ssa_sym.sym.Arena)
        (fo : certcheck_mach.path_check.SrcOut) (ar8 : BeamcCore.Opt.ssa_sym.sym.Arena)
        (ps1 : certcheck_mach.path_check.P) (w3 : Std.U64) (tr : alloc.vec.Vec Std.U32)
        (al : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)),
      StartRun f cert abi bifs ci.val ar work w1 ar3 st env rd lits ∧
      AliveRun f cert abi ci.val ar al ∧
      BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 f cert ci st = ok stM ∧
      certcheck_mach.path_check.src_projs f cert.cut.paths.val[pi.val] cert.paths.val[pi.val] = ok sp ∧
      certcheck_mach.path_check.apply_src_projs ar4 stM { startP env rd lits bf br tr al abi.stack_lo abi.stack_hi abi.lit_tuples with src_projs := sp } ssa_sym.sym.NONE = ok (ar4s, st2s, ps0) ∧
      (∃ smf,
        certcheck_mach.path_check.smf_cur_init ar4s f st2s
          (if h : ci.val < cert.cut.cuts.val.length then UScalar.cast .Usize (cert.cut.cuts.val[ci.val].2)
           else core.num.Usize.MAX) cert.cut.paths.val[pi.val] = ok smf ∧
        certcheck_mach.path_check.path_loop1 ar4s f.id f.mod_atom f.fun_atom f.arity f.conv
          f.param_types f.ret_types f.blocks f.val_types w1 cert.cut.paths.val[pi.val]
          cert.paths.val[pi.val] segs.val[ci.val] st2s
          opt_verify.VALID ps0
          smf { step := 0#u32, choice := 0#u32 } none true =
        ok (ar5, w2, cert.cut.paths.val[pi.val], st3, opt_verify.VALID, ps, cur, tend)) ∧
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
                  moved := st3.moved, past := st3.past } w2 =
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
  pb h as ⟨ar3, st2⟩ with hheap
  pb h as v11 with hv11
  pb h as l with hl
  pb h as v12 with hv12
  pb h as lt with hlt
  rw [BeamcProofs.CertCheck.BootRun.vec_clone_id (fun _ => rfl)] at hlt
  have hlt_eq := (Result.ok_injective hlt).symm
  subst hlt_eq
  pb h as al with hal
  pb h as v13 with hv13
  pb h as v14 with hv14
  pb h as v15 with hv15
  pb h as ci1 with hci1
  obtain ⟨hil, rfl⟩ := vidx_ok _ _ _ hci1
  pb h as ⟨ar40, l1⟩ with hsf
  pb h as ⟨o, ar4⟩ with hpr
  rcases o with _ | br
  · change ok _ = _ at h; ok_inj h; exact absurd h.1 valid_ne_sync.symm
  pb h as tr with htr
  pb h as stM with hsm
  pb h as sp with hsp
  pb h as ⟨ar4s, st2s, ps0⟩ with haps
  pb h as startBlk with hsb
  have hsb_eq : startBlk =
      if h : ci.val < cert.cut.cuts.val.length then UScalar.cast .Usize (cert.cut.cuts.val[ci.val].2)
      else core.num.Usize.MAX := by
    by_cases hci : ci.val < cert.cut.cuts.val.length
    · rw [dif_pos hci]
      rw [if_pos (by simpa [alloc.vec.Vec.len] using hci)] at hsb
      pb hsb as ⟨_, i6⟩ with hidx
      obtain ⟨_, heq⟩ := vidx_ok _ _ _ hidx
      rw [← heq]; exact (Result.ok_injective hsb).symm
    · rw [dif_neg hci]
      rw [if_neg (by simpa [alloc.vec.Vec.len] using hci)] at hsb
      exact (Result.ok_injective hsb).symm
  subst hsb_eq
  pb h as smf with hsmf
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
  pb h as ⟨ar7, stH, hpv⟩ with hh1
  pb h as ⟨stH2, hp0⟩ with hh2
  pb h as ⟨stH3, rm⟩ with hh3
  pb h as mv with hmv
  pb h as pst with hpst
  obtain ⟨rfl, rfl⟩ := handed_moved hh1 hh2 hh3 hmv hpst
  pb h as ⟨fo, ar8, ps1, work3⟩ with hsrc
  have hstart : StartRun f cert abi bifs ci.val ar work work1 ar40 { st2 with epoch_regs := v11 }
      v13 v15 l1 :=
    ⟨hkl, hil, st0, st1, st2, ar1, ar2, ar3, vub, homes, v11, v14, l, v12, hst0, hvub, hhomes,
      ⟨alive0, ar1a, hal0, vraw, hvraw, h1⟩, hheap, hv11, rfl, hl, hv12, hv13, hv14, hv15, hsf⟩
  refine ⟨_, _, _, _, v13, v15, l1, v12, ar40, br, ar5, work2, st3, ps, cur, sp, ar4s, st2s, ps0, tend, v16, hpv,
    hp0, rm, ar7, fo, ar8, ps1, work3, tr, al, hstart, ⟨hkl, homes, ar1, alive0, ar1a, hhomes, hal0, hal⟩, hsm, hsp, haps, ⟨smf, hsmf, hloop⟩, hch', hv13, ⟨v14, hv14, hv15⟩, hv12, hpr, htr,
    hv16, hsrc, ?_⟩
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

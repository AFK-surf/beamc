import BeamcProofs.CertCheck.StructFacts
import BeamcProofs.CertCheck.SegprodLinkWalk
import BeamcProofs.Sim.F0.TailDirectRow
import BeamcProofs.Top.CertifiedSame
import BeamcProofs.Top.CutEntryTerms
import BeamcProofs.Top.CutProg
import BeamcProofs.Top.EntriesRun
import BeamcProofs.Top.ImageFuns
import BeamcProofs.Top.NativeAheadInstX86
import BeamcProofs.Top.NativeXRetFactsX86

/-!
# The CUT build's whole program at the x86-64 instance: the instance's half (P3)

`CutProg` proves the static facts of the whole program of an accepted `check_program_cut` over an environment `E`
(`CutEnv`), from named premises. This file gives those that are facts of the run and of its instance `instX86`:

* `instEnv`, `linkedX86_inst`: the environment, and `LinkedX86` of it;
* `small_of_cut`, `smallL_of_cut`: `exists_data`'s bounds, which the segment producer refuses past (`ERR_LABELS`); the
  acceptance itself is `CutGuardX86.check_of_compileSpec`;
* `hp_lowOf`, `wfTyped_lowOf`, `exports_lowOf`: `progStat_of`'s facts of the source program;
* `ver_of_accepts`, `fits_of_accepts`, `linkOk_inst`, `litFacts_inst`: the fields of `FnOwes` of the same names;
* `packedSem_inst`, `unpackMfa_fields`, `atomName_inst`: the fields `sem`, `unpack` and `atoms` of `ResolverKey.Keys`.

The environment gives no literal an address: the cut route refuses every literal `LeaSym` (reason 69, `noLit`).
Premise of `exports_lowOf`: the runtime reads the lowered program's atom names (`names`), which the composition has
from the loader (`RuntimeAtomsAgree.names`, as `compose_all`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutInst

open BeamcCore.Opt BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace (seg_none_u32)
open BeamcProofs.Opt.FullPassSound.Gvn (instructionCount)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt programLink ExtCtx)
open BeamcProofs.Ssa (bind_eq_ok add1_ok vidx_ok)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.CutCtxOf BeamcProofs.Top.CutProg
open BeamcProofs.Top.EntriesRun (export_function_of_lift)
open BeamcProofs.Top.ImageFuns (lowered_header)

variable {World : Type}

/-! ## The structural check's prelude: the module (reason 59) and the row count (reason 60) -/

/-- A row count that fits: the block's instructions and its terminator are added. -/
theorem row_step_true {n n2 : U32} {add : Usize} (h : mach_verify.cert.row_step n add = ok (n2, true)) :
    n2.val = n.val + add.val + 1 := by
  unfold mach_verify.cert.row_step at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases ite_eq_iff.mp h with ⟨hlt, h⟩ | ⟨-, h⟩
  · obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
    have e1 : i1.val = i.val := by
      rw [← Result.ok_injective hi1]; exact U32.cast_Usize_val_eq _
    have hlt : add.val < i1.val := hlt
    have hib : i.val < 2 ^ 32 := by scalar_tac
    have e2 : i2.val = add.val := by
      rw [← Result.ok_injective hi2, UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by simp; omega)
    have e3 : i3.val = n.val + i2.val := by
      have e := UScalar.add_equiv n i2
      rw [hi3] at e; simp at e; exact e.2.1
    have e4 : i4.val = i3.val + 1 := by
      have e := UScalar.add_equiv i3 1#u32
      rw [hi4] at e; simp at e; exact e.2.1
    have e5 : i4 = n2 := congrArg Prod.fst (Result.ok_injective h)
    rw [← e5]
    omega
  · exact absurd (congrArg Prod.snd (Result.ok_injective h)) (by simp)

/-- The instructions of one more block. -/
theorem count_take_succ {bs : List ssa.SsaBlock} {b : Nat} (hb : b < bs.length) :
    instructionCount (bs.take (b + 1)) = instructionCount (bs.take b) + bs[b].instrs.val.length := by
  unfold instructionCount
  rw [List.take_succ_eq_append_getElem hb, List.map_append, List.sum_append]
  simp

/-- The row loop accepting: the instructions and the blocks together are below `2 ^ 32`. -/
theorem rows_loop_true {v : alloc.vec.Vec ssa.SsaBlock} {r : alloc.vec.Vec U32 × Bool}
    (h : mach_verify.cert.check_func_struct_loop0 v (alloc.vec.Vec.new U32) 0#u32 0#usize true = ok r)
    (hr : r.2 = true) : instructionCount v.val + v.val.length < 2 ^ 32 := by
  unfold mach_verify.cert.check_func_struct_loop0 at h
  have post := BeamcProofs.Opt.Extracted.loop_partial _
    (fun (x : alloc.vec.Vec U32 × U32 × Usize × Bool) => x.2.2.2 = true →
      x.2.2.1.val ≤ v.val.length ∧ x.2.1.val = instructionCount (v.val.take x.2.2.1.val) + x.2.2.1.val)
    (fun (y : alloc.vec.Vec U32 × Bool) => y.2 = true → instructionCount v.val + v.val.length < 2 ^ 32)
    ?_ (alloc.vec.Vec.new U32, 0#u32, 0#usize, true) (fun _ => by simp [instructionCount]) _ h
  · exact post hr
  rintro ⟨br, n, b, ok1⟩ hI
  dsimp only at hI ⊢
  constructor
  · intro y hy hyt
    unfold mach_verify.cert.check_func_struct_loop0.body at hy
    dsimp only at hy
    rcases ite_eq_iff.mp hy with ⟨hlt, hy⟩ | ⟨hge, hy⟩
    · rcases ite_eq_iff.mp hy with ⟨-, hy⟩ | ⟨hf, hy⟩
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨⟨n2, ft⟩, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · cases Result.ok_injective hy
        exact absurd hyt hf
    · cases Result.ok_injective hy
      obtain ⟨hle, hn⟩ := hI hyt
      have hge : v.val.length ≤ b.val := by
        have := hge
        simp only [alloc.vec.Vec.len, UScalar.lt_equiv, not_lt] at this
        simpa using this
      have e : b.val = v.val.length := by omega
      rw [e, List.take_length] at hn
      have : n.val < 2 ^ 32 := by scalar_tac
      omega
  · intro x' hx' hxt
    unfold mach_verify.cert.check_func_struct_loop0.body at hx'
    dsimp only at hx'
    rcases ite_eq_iff.mp hx' with ⟨hlt, hx'⟩ | ⟨-, hx'⟩
    · rcases ite_eq_iff.mp hx' with ⟨ht, hx'⟩ | ⟨-, hx'⟩
      · obtain ⟨_, -, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨sb, hsb, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨⟨n2, ft⟩, hstep, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨b1, hb1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        cases Result.ok_injective hx'
        dsimp only at hxt ⊢
        subst hxt
        obtain ⟨-, hn⟩ := hI ht
        obtain ⟨hb, rfl⟩ := vidx_ok _ _ _ hsb
        have e := row_step_true hstep
        have el : (alloc.vec.Vec.len v.val[b.val].instrs).val = v.val[b.val].instrs.val.length := by
          simp [alloc.vec.Vec.len]
        rw [el] at e
        rw [add1_ok _ _ hb1, count_take_succ hb]
        exact ⟨hb, by omega⟩
      · cases Result.ok_injective hx'
    · cases Result.ok_injective hx'

/-- **`check_func_struct` accepting**: the selected function's module is its source function's (59), and the source's
rows fit a `u32` (60). -/
theorem prelude_of_struct {low : BeamcCore.Mach.lower_rt.LowProgram} {fi : Usize} {target : Target}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (h : mach_verify.cert.check_func_struct low fi target mf = ok (.Ok ())) :
    ∃ lf, low.functions.val[fi.val]? = some lf ∧ mf.mod_atom = lf.ssa.mod_atom ∧
      instructionCount lf.ssa.blocks.val + lf.ssa.blocks.val.length < 2 ^ 32 := by
  unfold mach_verify.cert.check_func_struct at h
  dsimp only at h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  obtain ⟨lf, hlf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hl, elf⟩ := vidx_ok _ _ _ hlf
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨hmod, h⟩
  · simp at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨⟨block_row, rows_ok⟩, hrows, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  rcases ite_eq_iff.mp h with ⟨hok, -⟩ | ⟨_, h⟩
  swap
  · simp at h
  exact ⟨lf, by rw [elf]; exact List.getElem?_eq_getElem hl, UScalar.eq_of_val_eq (by simpa using hmod),
    rows_loop_true hrows hok⟩

/-! ## The segment producer's bound on labels and blocks (`ERR_LABELS`) -/

/-- The table size `nl`, the larger of the two counts, is below `NONE`. -/
theorem counts_of_nl {l : U32} {nb i nl i1 : Usize} (h1 : lift (UScalar.cast .Usize l) = ok i)
    (h2 : (if i > nb then ok (UScalar.cast .Usize l) else ok nb) = ok nl)
    (h3 : lift (UScalar.cast .Usize BeamcCore.CertCheck.opt_verify.seg.NONE) = ok i1) (h4 : ¬ nl ≥ i1) :
    l.val + 1 < 2 ^ 32 ∧ nb.val + 1 < 2 ^ 32 := by
  have e1 : i.val = l.val := by
    rw [← Result.ok_injective h1]; exact U32.cast_Usize_val_eq _
  have e3 : i1.val = 4294967295 := by
    rw [← Result.ok_injective h3, U32.cast_Usize_val_eq]; exact seg_none_u32
  have h4 : nl.val < i1.val := by scalar_tac
  rcases ite_eq_iff.mp h2 with ⟨hg, h2⟩ | ⟨hg, h2⟩
  · have hg : nb.val < i.val := by scalar_tac
    have e : nl.val = l.val := by
      rw [← Result.ok_injective h2]; exact U32.cast_Usize_val_eq _
    omega
  · have hg : i.val ≤ nb.val := by scalar_tac
    have e : nl.val = nb.val := by rw [← Result.ok_injective h2]
    omega

/-- A refusing arm of `produce` does not accept. -/
theorem err_ne_ok {why : U16} {ar arF : ssa_sym.sym.Arena} {out : mach_verify.segprod.SegOut}
    (h : (ok (core.result.Result.Err why, ar) :
      Result (core.result.Result mach_verify.segprod.SegOut U16 × ssa_sym.sym.Arena)) =
        ok (.Ok out, arF)) : False := by
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  cases e.1

set_option maxHeartbeats 3000000 in
/-- **`produce` accepting**: the label count and the block count are below `NONE`. The tests before the table size are
taken one at a time; the four arms that reach it read the same. -/
theorem counts_of_produce {ar arF : ssa_sym.sym.Arena} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {target : Target} {nb : Usize} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {out : mach_verify.segprod.SegOut}
    (h : mach_verify.segprod.produce ar mf target nb sigs atoms = ok (.Ok out, arF)) :
    mf.num_labels.val + 1 < 2 ^ 32 ∧ nb.val + 1 < 2 ^ 32 := by
  unfold mach_verify.segprod.produce at h
  rw [bind_eq_ok] at h
  obtain ⟨_, -, h⟩ := h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact (err_ne_ok h).elim
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact (err_ne_ok h).elim
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact (err_ne_ok h).elim
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · rw [bind_eq_ok] at h
      obtain ⟨_, -, h⟩ := h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      swap
      · exact (err_ne_ok h).elim
      rw [bind_eq_ok] at h
      obtain ⟨i, hi, h⟩ := h
      rw [bind_eq_ok] at h
      obtain ⟨nl, hnl, h⟩ := h
      rw [bind_eq_ok] at h
      obtain ⟨i1, hi1, h⟩ := h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨hge, -⟩
      · exact (err_ne_ok h).elim
      · exact counts_of_nl hi hnl hi1 hge
    · rw [bind_eq_ok] at h
      obtain ⟨i, hi, h⟩ := h
      rw [bind_eq_ok] at h
      obtain ⟨nl, hnl, h⟩ := h
      rw [bind_eq_ok] at h
      obtain ⟨i1, hi1, h⟩ := h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨hge, -⟩
      · exact (err_ne_ok h).elim
      · exact counts_of_nl hi hnl hi1 hge
  · rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · rw [bind_eq_ok] at h
      obtain ⟨_, -, h⟩ := h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      swap
      · exact (err_ne_ok h).elim
      rw [bind_eq_ok] at h
      obtain ⟨i, hi, h⟩ := h
      rw [bind_eq_ok] at h
      obtain ⟨nl, hnl, h⟩ := h
      rw [bind_eq_ok] at h
      obtain ⟨i1, hi1, h⟩ := h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨hge, -⟩
      · exact (err_ne_ok h).elim
      · exact counts_of_nl hi hnl hi1 hge
    · rw [bind_eq_ok] at h
      obtain ⟨i, hi, h⟩ := h
      rw [bind_eq_ok] at h
      obtain ⟨nl, hnl, h⟩ := h
      rw [bind_eq_ok] at h
      obtain ⟨i1, hi1, h⟩ := h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨hge, -⟩
      · exact (err_ne_ok h).elim
      · exact counts_of_nl hi hnl hi1 hge

/-! ## What an accepted program gives -/

section
variable {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
  {certs : Slice certfmt.Cert} {k : Usize} {target : Target} {sigs : Slice (U32 × U32)}

/-- `FnOwes.fits`. -/
theorem fits_of_accepts {g : Nat} {d : CutFnData} (hd : d.Accepts low target mach' certs sigs g) :
    instructionCount d.lf.ssa.blocks.val < 2 ^ 32 := by
  obtain ⟨fi, rfl, hs⟩ := hd.struct
  obtain ⟨lf, hlf, -, hn⟩ := prelude_of_struct hs
  obtain rfl : lf = d.lf := Option.some.inj (hlf.symm.trans hd.lf)
  omega

/-- The selected function's module is its source function's. -/
theorem modAtom_of_accepts {g : Nat} {d : CutFnData} (hd : d.Accepts low target mach' certs sigs g) :
    d.mf.mod_atom = d.lf.ssa.mod_atom := by
  obtain ⟨fi, rfl, hs⟩ := hd.struct
  obtain ⟨lf, hlf, hm, -⟩ := prelude_of_struct hs
  obtain rfl : lf = d.lf := Option.some.inj (hlf.symm.trans hd.lf)
  exact hm

/-- The producer's bounds on an accepted function. -/
theorem counts_of_accepts {g : Nat} {d : CutFnData} (hd : d.Accepts low target mach' certs sigs g) :
    d.mf.num_labels.val + 1 < 2 ^ 32 ∧ (alloc.vec.Vec.len d.lf.ssa.blocks).val + 1 < 2 ^ 32 := by
  obtain ⟨_, _, -, hprod, -⟩ := hd.segs
  exact counts_of_produce hprod

/-- `CutProg.exists_data`'s `small`. -/
theorem small_of_cut (h : certcheck_mach.path_check.check_program_cut low target mach' certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID)) :
    ∀ (g : Nat) (lf : BeamcCore.Mach.lower_rt.LowFunction), low.functions.val[g]? = some lf →
      (alloc.vec.Vec.len lf.ssa.blocks).val + 1 < 2 ^ 32 := by
  intro g lf hlf
  obtain ⟨-, len, -⟩ := CutHeader.cut_header_of_cut h rfl
  obtain ⟨_, -, hall⟩ := accepts_of_checkProgramCut h
  obtain ⟨d, hd⟩ := hall g (by have := (List.getElem?_eq_some_iff.mp hlf).1; omega)
  obtain rfl : lf = d.lf := Option.some.inj (hlf.symm.trans hd.lf)
  exact (counts_of_accepts hd).2

/-- `CutProg.exists_data`'s `smallL`. -/
theorem smallL_of_cut (h : certcheck_mach.path_check.check_program_cut low target mach' certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID)) :
    ∀ (g : Nat) (mf : BeamcCore.Mach.mach.PhysMachFunction), mach'.functions.val[g]? = some mf →
      mf.num_labels.val + 1 < 2 ^ 32 := by
  intro g mf hmf
  obtain ⟨_, -, hall⟩ := accepts_of_checkProgramCut h
  obtain ⟨d, hd⟩ := hall g (List.getElem?_eq_some_iff.mp hmf).1
  obtain rfl : mf = d.mf := Option.some.inj (hmf.symm.trans hd.mf)
  exact (counts_of_accepts hd).1

end

/-! ## The instance's environment -/

/-- **The environment of the instance `i`'s whole program**: the lowered program's names, no literal address. -/
noncomputable def instEnv (i : MachEvInst) (runtime : Runtime World) (lowered : FullSsa.Program) (st : Stages) :
    CutEnv World where
  runtime := runtime
  code := lowered
  names := ExtCtx.ofProgram (lowOf st)
  arch := i.arch
  prog := i.prog
  tbl := i.tbl World
  litAddr := fun _ => none

section
variable {i : MachEvInst} {runtime : Runtime World} {lowered : FullSsa.Program} {st : Stages}
  {p : ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- `FnOwes.link`: only the module is left to show, no literal having an address. -/
theorem linkOk_inst (mod : ∀ g, i.prog.modAtom g = ((st.mach.functions.val[g]?).map (·.mod_atom.val)).getD 0)
    {low : BeamcCore.Mach.lower_rt.LowProgram} {target : Target} {certs : Slice certfmt.Cert}
    {sigs : Slice (U32 × U32)} {g : Nat} {d : CutFnData} (hd : d.Accepts low target st.mach certs sigs g) :
    (cutCtxOf (instEnv i runtime lowered st) p t g d).LinkOk where
  modm := by
    show i.prog.modAtom g = d.lf.ssa.mod_atom.val
    rw [mod, hd.mf, ← modAtom_of_accepts hd]
    rfl
  lit := fun _ _ h => by cases h

/-- `FnOwes.lits`: no literal has an address. -/
theorem litFacts_inst {g : Nat} {d : CutFnData} :
    (cutCtxOf (instEnv i runtime lowered st) p t g d).LitFacts where
  index := fun _ h => by cases h
  repr := fun _ _ _ h => by cases h

end

/-! ## The resolver's row and names (`ResolverKey.Keys`) -/

/-- `Keys.sem`: the packed resolver's row reads the instance's own decoding and exports. -/
theorem packedSem_inst (i : MachEvInst) (runtime : Runtime World) (lowered : FullSsa.Program) (st : Stages) :
    ((instEnv i runtime lowered st).tbl.row (.thunk .applyMfaPacked)).sem = .applyMfa (.packed i.unpack) i.exportOf :=
  rfl

/-- `Keys.unpack`, at `instX86`'s decoding. -/
theorem unpackMfa_fields (w : BitVec 64) :
    unpackMfa w = some (w.toNat % 65536, w.toNat / 65536 % 65536, w.toNat / 4294967296 % 65536) := rfl

/-- `Keys.atoms`: the producer reads the lowered program's atom table, whose names are the selected program's. -/
theorem atomName_inst {mode : U64} {raw : List (Slice Std.U8)} {target : Target}
    {wit : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (cs : CompileSpec mode raw target wit extra st) (cert : certified mode = true) {i : MachEvInst}
    (atomName : ∀ n, i.prog.atomName n = st.mach.atom_table.val.getD n "") {n : Nat} {s : String}
    (hs : (alloc.vec.Vec.deref st.low.atom_table).val[n]? = some s) : i.prog.atomName n = s := by
  rw [BeamcProofs.Ssa.deref_val, ← (atomsEq_of_compileSpec cs cert).1] at hs
  rw [atomName, List.getD_eq_getElem?_getD, hs, Option.getD_some]

/-- **`LinkedX86` at a finished encoding of the run.** -/
theorem linkedX86_inst {obj : Image} {st : Stages} {bootRet : BitVec 64} {literals : ConstArea}
    {addrOf : String → Option (BitVec 64)} {final out : BeamcCore.Verify.encode.CompiledProgram}
    {w : BeamcCore.Verify.encode.EncodeWitness} {sites steps rets}
    (enc : EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets)
    (runtime : Runtime World) (lowered : FullSsa.Program) :
    LinkedX86 (instEnv (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf)
      runtime lowered st) st.mach where
  arch := rfl
  funcs := rfl
  frame := fun _ => rfl
  mask := fun _ => rfl
  roots := fun _ _ => rfl
  xret := (XRetFactsX86.xret_facts (certified_layout_same _ _ _ _ enc.layout) st.mach.functions.val.length).1
  tbl := ⟨_, _, rfl⟩

/-! ## The run's facts -/

section
variable {mode : U64} {raw : List (Slice Std.U8)} {target : Target} {wit : BeamcCore.Opt.witness.ProgramWitness}
  {extra : Slice ssa.FuncId} {st : Stages}

/-- `progStat_of`'s `hp`. -/
theorem hp_lowOf : (lowOf st).functions.val = st.low.functions.val.map (·.ssa) := by
  simp [lowOf, loweredProgram]

/-- `FnOwes.ver`: the certified build verified every lowered function again. -/
theorem ver_of_accepts (cs : CompileSpec mode raw target wit extra st) (cert : certified mode = true)
    {tg : Target} {mach' : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice certfmt.Cert}
    {sigs : Slice (U32 × U32)} {g : Nat} {d : CutFnData} (hd : d.Accepts st.low tg mach' certs sigs g) :
    BeamcProofs.Opt.Preserve.VerifiedFacts d.lf.ssa :=
  .of_verify (CutEntryTerms.recheck_code (cs.rechecked cert) g d.lf hd.lf)

/-- **Every lowered function is typed** by the optimizer's own rules: the certified build ran `check_function` on it
again. (`check_program`'s whole-program part is not run on the lowered program.) -/
theorem wfTyped_lowOf (cs : CompileSpec mode raw target wit extra st) (cert : certified mode = true) :
    ∀ (g : Nat) (f : ssa.SsaFunction), (lowOf st).functions.val[g]? = some f →
      BeamcProofs.SsaSym.WfTyped (BeamcProofs.SsaSym.sigsOf (lowOf st)) f := by
  intro g f hf
  obtain ⟨q, hq, checks⟩ := RecheckFacts.recheck_checks (cs.rechecked cert)
  have hs : BeamcProofs.SsaSym.sigsOf (lowOf st) = BeamcProofs.SsaSym.sigsOf q := by
    unfold BeamcProofs.SsaSym.sigsOf
    rw [hp_lowOf, hq]
  have hf : q.functions.val[g]? = some f := by rw [hq, ← hp_lowOf]; exact hf
  let gu : Usize := UScalar.ofNatCore g (by
    have := (List.getElem?_eq_some_iff.mp hf).1
    have := q.functions.property
    scalar_tac)
  have hgu : gu.val = g := by simp [gu]
  rw [hs]
  exact BeamcProofs.SsaSym.wfTyped_of_check_function
    (checks gu (by rw [hgu]; exact (List.getElem?_eq_some_iff.mp hf).1)) (by rw [hgu]; exact hf)

/-- **`progStat_of`'s `exports`** (EXPORTS-NOT-BUILTIN): an export the program link resolves is that function in the
linked code, and the runtime does not read its name as `erlang:apply`. -/
theorem exports_lowOf [CertMode mode] (cs : CompileSpec mode raw target wit extra st)
    {link : BeamcProofs.Frontend.Linkage} {lowered : FullSsa.Program}
    {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    (built : programExt (lowOf st) (linkExternal link) t = some lowered) {runtime : Runtime World}
    (names : runtime.atomNames = (alloc.vec.Vec.deref (lowOf st).atom_table).val) :
    ∀ m n a id cf pc, (programLink (lowOf st) t).exportId m n a = some id →
      (programLink (lowOf st) t).callee id = some (cf, pc) →
      lowered.exports m n a = .function pc ∧ runtime.isApply m n a = false := by
  intro m n a id cf pc hx hc
  have cert : certified mode = true := CertMode.certified
  have hx : (programLink (funIndex := none) (lowOf st)).exportId m n a = some id := hx
  have hc : (programLink (funIndex := none) (lowOf st)).callee id = some (cf, pc) := hc
  have hq : st.optimized = st.core := optimized_eq_core cs.optimized cert
  -- the export's function has the export's module, in the lifted program and so in the lowered one
  have hxc : (programLink (funIndex := none) st.core).exportId m n a = some id := by
    rw [BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink_exportId] at hx ⊢
    rw [← hq]
    exact hx
  obtain ⟨f, hf, -, hm⟩ := export_function_of_lift cs.lifted hxc
  obtain ⟨hcf, -, -⟩ := programLink_callee_parts hc
  rw [hp_lowOf, List.getElem?_map, Option.map_eq_some_iff] at hcf
  obtain ⟨lf, hlf, rfl⟩ := hcf
  obtain ⟨f', hf', -, hm', -⟩ := lowered_header (CertMode.lowerRt (mode := mode)) cs.lowered id.val lf hlf
  rw [hq, hf] at hf'
  cases Option.some.inj hf'
  have hmod : lf.ssa.mod_atom.val = m := by rw [hm']; exact hm
  subst hmod
  have e := BeamcProofs.Sim.F0.programExt_exports_callee built hc hx
  exact ⟨e, exportsApplyFree_of_compileSpec cs cert built names _ _ _ _ e⟩

end

end BeamcProofs.Top.CutInst

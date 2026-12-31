import BeamcProofs.CertCheck.ArithFrom
import BeamcProofs.CertCheck.StructFacts
import BeamcProofs.RouteB.Checker.EmptyArrive
import BeamcProofs.Sim.F0.TailDirectRow
import BeamcProofs.Top.CertifiedSame
import BeamcProofs.Top.CutEntryTerms
import BeamcProofs.Top.CutProg
import BeamcProofs.Top.EntriesRun
import BeamcProofs.Top.ImageFuns
import BeamcProofs.Top.LitAddr
import BeamcProofs.Top.NativeAheadInstX86
import BeamcProofs.Top.NativeXRetFactsX86

/-!
# The CUT build's whole program at the x86-64 instance: the instance's half (P3)

`CutProg` proves the static facts of the whole program of an accepted `check_program_cut` over an environment `E`
(`CutEnv`), from named premises. This file gives those that are facts of the run and of its instance `instX86`:

* `instEnv`, `linkedX86_inst`: the environment, and `LinkedX86` of it;
* `hp_lowOf`, `wfTyped_lowOf`, `exports_lowOf`: `progStat_of`'s facts of the source program;
* `ver_of_accepts`, `fits_of_accepts`, `linkOk_inst`, `litFacts_inst`, `takes_inst`: the fields
  of `FnOwes` of the same names;
* `packedSem_inst`, `unpackMfa_fields`, `atomName_inst`: the fields `sem`, `unpack` and `atoms` of `ResolverKey.Keys`.

The environment gives each literal the code names its linked address (`General.litAddr`).
Premise of `exports_lowOf`: the runtime reads the lowered program's atom names (`names`), which the composition has
from the loader (`RuntimeAtomsAgree.names`, as `compose_all`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutInst

open BeamcCore.Opt BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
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

/-! ## What an accepted program gives -/

section
variable {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
  {certs : Slice certfmt.Cert} {target : Target} {sigs : Slice (U32 × U32)}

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

end

/-! ## The instance's environment -/

/-- **The environment of the instance `i`'s whole program**: the lowered program's names, and the linked addresses of
the literals the code names (`General.litAddr`). -/
noncomputable def instEnv (i : MachEvInst) (runtime : Runtime World) (lowered : FullSsa.Program) (st : Stages)
    (dataAddr : String → Option (BitVec 64)) : CutEnv World where
  runtime := runtime
  code := lowered
  names := ExtCtx.ofProgram (lowOf st)
  arch := i.arch
  prog := i.prog
  tbl := i.tbl World
  litAddr := litAddr st dataAddr

section
variable {i : MachEvInst} {runtime : Runtime World} {lowered : FullSsa.Program} {st : Stages}
  {dataAddr : String → Option (BitVec 64)}
  {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- `FnOwes.link`: the module and the word a literal's `LeaSym` writes (`litAddr_syms` at `instX86`). -/
theorem linkOk_inst (mod : ∀ g, i.prog.modAtom g = ((st.mach.functions.val[g]?).map (·.mod_atom.val)).getD 0)
    (syms : ∀ g (n : U32) a, litAddr st dataAddr n.val = some a → (i.prog.consts g).syms (.Literal n) = a)
    {p : ssa.SsaProgram}
    {low : BeamcCore.Mach.lower_rt.LowProgram} {target : Target} {certs : Slice certfmt.Cert}
    {sigs : Slice (U32 × U32)} {g : Nat} {d : CutFnData} (hd : d.Accepts low target st.mach certs sigs g) :
    (cutCtxOf (instEnv i runtime lowered st dataAddr) p t g d).LinkOk where
  modm := by
    show i.prog.modAtom g = d.lf.ssa.mod_atom.val
    rw [mod, hd.mf, ← modAtom_of_accepts hd]
    rfl
  lit := fun n a h => syms g n a h

private theorem nat_mul_pow2_or_lt (a n k : Nat) (hk : k < 2 ^ n) :
    (a * 2 ^ n) ||| k = a * 2 ^ n + k := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_or]
  by_cases hj : j < n
  · have hmul : a * 2 ^ n = 2 ^ j * (a * 2 ^ (n - j)) := by
      have : n = j + (n - j) := by omega
      conv_lhs => rw [this]
      rw [Nat.pow_add, Nat.mul_left_comm]
    have hlow : (a * 2 ^ n).testBit j = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hmul, Nat.mul_div_right _ (Nat.pow_pos (by decide))]
      rw [show n - j = (n - j - 1) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
      simp [Nat.mul_mod_right]
    have hrhs : (a * 2 ^ n + k).testBit j = k.testBit j := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          hmul, Nat.mul_add_div (Nat.pow_pos (by decide))]
      rw [show n - j = (n - j - 1) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
      simp [Nat.add_mod, Nat.mul_mod_right]
    rw [hlow, hrhs, Bool.false_or]
  · have hnj : n ≤ j := Nat.le_of_not_lt hj
    have hlt_kj : k < 2 ^ j := Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hnj)
    have hkn : k.testBit j = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt_kj]
      simp
    have hdiv : (a * 2 ^ n + k) / 2 ^ j = (a * 2 ^ n) / 2 ^ j := by
      have hj_eq : j = n + (j - n) := by omega
      rw [hj_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.mul_comm a (2 ^ n), Nat.mul_add_div (Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt hk, Nat.add_zero, Nat.mul_div_right _ (Nat.pow_pos (by decide))]
    rw [hkn, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]

private theorem nat_mod_or_lt (a k : Nat) (hk : k < 2 ^ 64) :
    (a % 2 ^ 64) ||| k = (a ||| k) % 2 ^ 64 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_or]
  by_cases hj : j < 64
  · simp [hj]
  · have h64j : 64 ≤ j := Nat.le_of_not_lt hj
    have hlt_kj : k < 2 ^ j := Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) h64j)
    have : k.testBit j = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt_kj]
      simp
    simp [hj, this]

private theorem nat_or_and_self (a b : Nat) : (a ||| b) &&& b = b := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.testBit_or]
  cases b.testBit j <;> simp

private theorem lit_immed_word_sound {node : ssa.LitNode} {w : Std.U64}
    (h : certcheck_mach.path_check.lit_immed_word node = ok (some w)) :
    (∀ pre, ∃ v : FullVal,
      BeamcProofs.Top.LitValue.litNodeVal pre node = some v ∧
      (∀ hv : HeapView, FullRepr hv (BitVec.ofNat 64 w.val) v) ∧
      (w.val &&& 15 ≠ 15 → (∃ id, v = .atom id) ∨ v = .nil)) := by
  unfold certcheck_mach.path_check.lit_immed_word at h
  cases node with
  | Small n =>
    unfold BeamcCore.CertCheck.abi.encode_small at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨mn, hmn, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨mx, hmx, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨hge, h⟩
    · simp at h
    · rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨hle, h⟩
      · simp at h
      · obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
        have hw : w = i3 := Option.some.inj (Result.ok_injective h).symm
        have hival : i.val = (2 ^ 59 : Int) := by
          have : (1#i64 <<< 59#i32) = ok (⟨(1#i64).bv <<< (59#i32).toNat⟩ : Std.I64) := by
            show IScalar.shiftLeft_IScalar 1#i64 59#i32 = _
            unfold IScalar.shiftLeft_IScalar IScalar.shiftLeft
            simp
          rw [this] at hi
          have e := Result.ok_injective hi
          rw [← e]; decide
        have hmnval : mn.val = -(2 ^ 59 : Int) := by
          obtain ⟨r, hr, hrv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
            (IScalar.neg_step i (by rw [hival]; simp [IScalar.min_def]))
          have e := Result.ok_injective (hmn.symm.trans hr)
          rw [e, hrv, hival]
        have hmxval : mx.val = (2 ^ 59 : Int) - 1 := by
          have hsub := IScalar.sub_equiv i 1#i64
          rw [hmx] at hsub
          simp [hival] at hsub
          omega
        have hfix : IsFixnum n.val := by
          unfold IsFixnum fixMin fixMax
          have : ¬ n.val < mn.val := by simpa using hge
          have : ¬ n.val > mx.val := by simpa using hle
          omega
        have hi3val : i3.val = (encodeSmall n.val).toNat := by
          have hi1_val : i1.val = (n.val % 2 ^ 64).toNat := by
            have e := Result.ok_injective hi1
            rw [← e, IScalar.hcast_val_eq]; rfl
          have hsh : i1 <<< BeamcCore.CertCheck.abi.SMALL_SHIFT =
              ok ⟨i1.bv <<< BeamcCore.CertCheck.abi.SMALL_SHIFT.val⟩ := by
            show UScalar.shiftLeft_UScalar i1 BeamcCore.CertCheck.abi.SMALL_SHIFT = _
            unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
            simp [BeamcCore.CertCheck.abi.SMALL_SHIFT]
          rw [hsh] at hi2
          have hi2_val : i2.val = (i1.val * 16) % 2 ^ 64 := by
            have e := Result.ok_injective hi2
            rw [← e]; unfold BeamcCore.CertCheck.abi.SMALL_SHIFT
            change (i1.bv <<< 4).toNat = _
            rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]
          have hi3_eq : i3 = i2 ||| BeamcCore.CertCheck.abi.TAG_SMALL := (Result.ok_injective hi3).symm
          have hi3_val : i3.val = (i1.val * 16 + 15) % 2 ^ 64 := by
            rw [hi3_eq]; unfold BeamcCore.CertCheck.abi.TAG_SMALL
            rw [UScalar.val_or, hi2_val]
            have h15 : (15#u64).val = 15 := by decide
            rw [h15, nat_mod_or_lt (i1.val * 16) 15 (by decide)]
            rw [show i1.val * 16 = i1.val * 2 ^ 4 by rfl, nat_mul_pow2_or_lt i1.val 4 15 (by decide)]
          rw [hi3_val, hi1_val]
          have hbv_eq : (BitVec.ofInt 64 n.val * 16#64 + 15#64) = BitVec.ofInt 64 (n.val * 16 + 15) := by
            simp only [BitVec.ofInt_add, BitVec.ofInt_mul]; rfl
          have htoNat := congrArg BitVec.toNat hbv_eq
          rw [BitVec.toNat_add, BitVec.toNat_mul] at htoNat
          have hlhs : (BitVec.ofInt 64 n.val).toNat = (n.val % 2 ^ 64).toNat := by
            rw [BitVec.toNat_ofInt]; rfl
          rw [hlhs] at htoNat
          have hrhs : (BitVec.ofInt 64 (n.val * 16 + 15)).toNat = (encodeSmall n.val).toNat := by
            unfold encodeSmall UInt64.ofInt
            rw [BitVec.toNat_ofInt]
            have hlt : ((n.val * 16 + 15) % 2 ^ 64).toNat < 2 ^ 64 := by
              have := Int.emod_lt_of_pos (n.val * 16 + 15) (by decide : (0 : Int) < 2 ^ 64)
              have := Int.emod_nonneg (n.val * 16 + 15) (by decide : (2 ^ 64 : Int) ≠ 0)
              omega
            exact (Nat.mod_eq_of_lt hlt).symm
          rw [← hrhs, ← htoNat]
          simp
        have htag : i3.val &&& 15 = 15 := by
          have hi3_eq : i3 = i2 ||| BeamcCore.CertCheck.abi.TAG_SMALL := (Result.ok_injective hi3).symm
          rw [hi3_eq]; unfold BeamcCore.CertCheck.abi.TAG_SMALL
          rw [UScalar.val_or]
          have h15 : (15#u64).val = 15 := by decide
          rw [h15]
          exact nat_or_and_self i2.val 15
        intro pre
        refine ⟨.int n.val, rfl, fun hv => ?_, fun hne => absurd (hw ▸ htag) hne⟩
        rw [hw, hi3val]
        exact fullRepr_small hfix
  | Atom id =>
    obtain ⟨w', hw', h⟩ := (bind_eq_ok _ _ _).mp h
    have hw : w = w' := Option.some.inj (Result.ok_injective h).symm
    unfold BeamcCore.CertCheck.abi.encode_atom at hw'
    obtain ⟨i, hi, hw'⟩ := (bind_eq_ok _ _ _).mp hw'
    obtain ⟨i1, hi1, hw'⟩ := (bind_eq_ok _ _ _).mp hw'
    have heq : w' = i1 ||| BeamcCore.CertCheck.abi.TAG_ATOM := (Result.ok_injective hw').symm
    have hid_lt : id.val < 2 ^ 32 := by scalar_tac
    have hval : w'.val = (encodeAtom id.val).toNat := by
      have hi_val : i.val = id.val := by
        have e := Result.ok_injective hi
        rw [← e]; simp [UScalar.cast_val_eq]
        try exact Nat.mod_eq_of_lt (by scalar_tac)
        try scalar_tac
      have hsh : i <<< BeamcCore.CertCheck.abi.IMMED2_SHIFT =
          ok ⟨i.bv <<< BeamcCore.CertCheck.abi.IMMED2_SHIFT.val⟩ := by
        show UScalar.shiftLeft_UScalar i BeamcCore.CertCheck.abi.IMMED2_SHIFT = _
        unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
        simp [BeamcCore.CertCheck.abi.IMMED2_SHIFT]
      rw [hsh] at hi1
      have hi1_eq : i1 = ⟨i.bv <<< 6⟩ := by
        have e := Result.ok_injective hi1
        rw [← e]; unfold BeamcCore.CertCheck.abi.IMMED2_SHIFT; rfl
      have hval_eq : w'.val = i.val * 64 + 11 := by
        rw [heq, hi1_eq]; unfold BeamcCore.CertCheck.abi.TAG_ATOM
        rw [UScalar.val_or]
        have h11 : (11#u64).val = 11 := by decide
        rw [h11]
        change (i.bv <<< 6).toNat ||| 11 = _
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        have hi_lt : i.val < 4294967296 := by rw [hi_val]; exact hid_lt
        change i.val * 2 ^ 6 % 2 ^ 64 ||| 11 = i.val * 64 + 11
        rw [Nat.mod_eq_of_lt (by omega : i.val * 2 ^ 6 < 2 ^ 64)]
        exact nat_mul_pow2_or_lt i.val 6 11 (by decide)
      rw [hval_eq, hi_val]
      unfold encodeAtom
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : id.val * 64 + 11 < 2 ^ 64)]
    intro pre
    refine ⟨.atom id.val, rfl, fun hv => ?_, fun _ => .inl ⟨id.val, rfl⟩⟩
    rw [hw, hval]
    exact fullRepr_atom hid_lt
  | Nil =>
    have hw : w = BeamcCore.CertCheck.abi.TERM_NIL := Option.some.inj (Result.ok_injective h).symm
    subst hw
    intro pre
    refine ⟨.nil, rfl, fun hv => ?_, fun _ => .inr rfl⟩
    have : BeamcCore.CertCheck.abi.TERM_NIL.val = termNil.toNat := by
      unfold BeamcCore.CertCheck.abi.TERM_NIL termNil; decide
    rw [this]
    exact fullRepr_nil
  | _ => simp at h

private theorem collect_tuple_words_loop_sound {p : ssa.SsaProgram}
    {lits : Slice ssa.LitNode} (hlits : lits.val = p.literals.val)
    {ch : Slice Std.U32} {ws0 ws : alloc.vec.Vec Std.U64} {ok0 ok1 : Bool} {j0 : Std.Usize}
    (hloop : certcheck_mach.path_check.collect_tuple_words_loop lits ch ws0 ok0 j0 = ok (ws, ok1))
    (hinv0 : ok0 = true →
      ws0.val.length = j0.val ∧ j0.val ≤ ch.val.length ∧
      ∀ (k : Nat) (hk : k < j0.val) (hkw : k < ws0.val.length),
        ∃ (ci : Nat) (v : FullVal),
          (ch.val[k]?.map (·.val)) = some ci ∧
          ci < p.literals.val.length ∧
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.literalTable p)[ci]? = some (some v) ∧
          (∀ hv : HeapView, FullRepr hv (BitVec.ofNat 64 (ws0.val[k]'hkw).val) v) ∧
          ((ws0.val[k]'hkw).val &&& 15 ≠ 15 → (∃ id, v = .atom id) ∨ v = .nil)) :
    ok1 = true →
      ws.val.length = ch.val.length ∧
      ∀ (k : Nat) (hk : k < ch.val.length) (hkw : k < ws.val.length),
        ∃ (ci : Nat) (v : FullVal),
          (ch.val[k]?.map (·.val)) = some ci ∧
          ci < p.literals.val.length ∧
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.literalTable p)[ci]? = some (some v) ∧
          (∀ hv : HeapView, FullRepr hv (BitVec.ofNat 64 (ws.val[k]'hkw).val) v) ∧
          ((ws.val[k]'hkw).val &&& 15 ≠ 15 → (∃ id, v = .atom id) ∨ v = .nil) := by
  unfold certcheck_mach.path_check.collect_tuple_words_loop at hloop
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s => s.2.1 = true →
      s.1.val.length = s.2.2.val ∧ s.2.2.val ≤ ch.val.length ∧
      ∀ (k : Nat) (hk : k < s.2.2.val) (hkw : k < s.1.val.length),
        ∃ (ci : Nat) (v : FullVal),
          (ch.val[k]?.map (·.val)) = some ci ∧
          ci < p.literals.val.length ∧
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.literalTable p)[ci]? = some (some v) ∧
          (∀ hv : HeapView, FullRepr hv (BitVec.ofNat 64 (s.1.val[k]'hkw).val) v) ∧
          ((s.1.val[k]'hkw).val &&& 15 ≠ 15 → (∃ id, v = .atom id) ∨ v = .nil))
    (fun r => r.2 = true →
      r.1.val.length = ch.val.length ∧
      ∀ (k : Nat) (hk : k < ch.val.length) (hkw : k < r.1.val.length),
        ∃ (ci : Nat) (v : FullVal),
          (ch.val[k]?.map (·.val)) = some ci ∧
          ci < p.literals.val.length ∧
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.literalTable p)[ci]? = some (some v) ∧
          (∀ hv : HeapView, FullRepr hv (BitVec.ofNat 64 (r.1.val[k]'hkw).val) v) ∧
          ((r.1.val[k]'hkw).val &&& 15 ≠ 15 → (∃ id, v = .atom id) ∨ v = .nil))
    ?_ ?_ (ws0, ok0, j0) (ws, ok1) hinv0 hloop
  · rintro ⟨w, b, j⟩ ⟨w1, b1, j1⟩ hinv step
    unfold certcheck_mach.path_check.collect_tuple_words_loop.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨hj, step⟩ | ⟨_, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨hb, step⟩ | ⟨_, step⟩
      · subst hb
        obtain ⟨hlj, hle, hk0⟩ := hinv rfl
        obtain ⟨i1, hi1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨ci, hci, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨w2, b2⟩, hinner, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j1', hj1, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        have hj1val : j1'.val = j.val + 1 := add1_ok j j1' hj1
        dsimp only
        intro hb2
        subst hb2
        rw [ite_eq_iff] at hinner
        rcases hinner with ⟨_, hinner⟩ | ⟨_, hinner⟩
        · obtain ⟨ln, hln, hinner⟩ := (bind_eq_ok _ _ _).mp hinner
          obtain ⟨o, ho, hinner⟩ := (bind_eq_ok _ _ _).mp hinner
          cases o with
          | none =>
            have e := Result.ok_injective hinner
            simp only [Prod.mk.injEq] at e
            cases e.2
          | some word =>
            obtain ⟨ws2, hpush, hinner⟩ := (bind_eq_ok _ _ _).mp hinner
            have e := Result.ok_injective hinner
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, -⟩ := e
            have hpushv : ws2.val = w.val ++ [word] := BeamcProofs.Ssa.push_ok _ _ _ hpush
            have hcival : ci.val = i1.val := by
              have e := Result.ok_injective hci
              rw [← e]; scalar_tac
            have hi1eq : ch.val[j.val]? = some i1 := by
              obtain ⟨hjlt', heq'⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi1
              rw [List.getElem?_eq_getElem hjlt', heq']
            have hlneq : p.literals.val[ci.val]? = some ln := by
              rw [← hlits]
              obtain ⟨hclt', heq'⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hln
              rw [List.getElem?_eq_getElem hclt', heq']
            have hlt_ci : ci.val < p.literals.val.length := (List.getElem?_eq_some_iff.mp hlneq).1
            obtain ⟨E, -, hE⟩ := BeamcProofs.Top.LitValue.literalTable_at p hlneq
            obtain ⟨v, hv, hrepr, htag⟩ := lit_immed_word_sound ho E
            have hjlt : j.val < ch.val.length := by simpa [Slice.len] using hj
            have hlen_ws2 : ws2.val.length = j.val + 1 := by rw [hpushv]; simp [hlj]
            refine ⟨by rw [hlen_ws2, hj1val], by omega, fun k hk hkw => ?_⟩
            by_cases hkl : k < j.val
            · have hkw0 : k < w.val.length := by rw [hlj]; exact hkl
              obtain ⟨ck, vk, hck, hltck, htabck, hrepck, htagck⟩ := hk0 k hkl hkw0
              refine ⟨ck, vk, hck, hltck, htabck, ?_, ?_⟩
              · have helem : ws2.val[k]'hkw = w.val[k]'hkw0 := by
                  simp [hpushv, List.getElem_append_left hkw0]
                simpa [helem] using hrepck
              · have helem : ws2.val[k]'hkw = w.val[k]'hkw0 := by
                  simp [hpushv, List.getElem_append_left hkw0]
                simpa [helem] using htagck
            · have hkeq : k = j.val := by omega
              subst hkeq
              have helem : ws2.val[j.val]'hkw = word := by
                simp [hpushv, hlj]
              refine ⟨ci.val, v, by simp [hi1eq, hcival], hlt_ci, ?_, by simpa [helem] using hrepr,
                by simpa [helem] using htag⟩
              rw [hE, hv]
        · have e := Result.ok_injective hinner
          simp only [Prod.mk.injEq] at e
          cases e.2
      · simp at step
    · simp at step
  · rintro ⟨w, b, j⟩ ⟨w', b'⟩ hinv step
    unfold certcheck_mach.path_check.collect_tuple_words_loop.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨hj, step⟩ | ⟨hge, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨hb, step⟩ | ⟨hbf, step⟩
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
      · have e := ControlFlow.done.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        dsimp only
        intro htrue; exact absurd htrue hbf
    · have e := ControlFlow.done.inj (Result.ok_injective step)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      dsimp only at hinv ⊢
      intro hb
      obtain ⟨hlj, hle, hk0⟩ := hinv hb
      have heq : j.val = ch.val.length := by
        have : ¬ j.val < ch.val.length := by simpa [Slice.len] using hge
        omega
      exact ⟨hlj.trans heq, fun k hk hkw => hk0 k (by omega) (by omega)⟩

private theorem collect_lit_tuples_sound {p : ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {lts : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U64)}
    (h : certcheck_mach.path_check.collect_lit_tuples (alloc.vec.Vec.deref p.literals) = ok lts) :
    ∀ (litId : Std.U32) (elems : alloc.vec.Vec Std.U64),
      (litId, elems) ∈ lts.val →
      ∀ v, (programLink p t).literal litId.val = some v →
        ∃ vs : List FullVal, v = .tuple vs ∧
          ∃ hlen : vs.length = elems.val.length,
          elems.val.length < 2 ^ 58 ∧
          ∀ (k : Nat) (hk : k < elems.val.length),
            (∀ hv : HeapView, FullRepr hv (BitVec.ofNat 64 elems.val[k].val) (vs[k]'(by omega))) ∧
            (elems.val[k].val &&& 15 ≠ 15 →
              (∃ id, vs[k]'(by omega) = .atom id) ∨ vs[k]'(by omega) = .nil) := by
  unfold certcheck_mach.path_check.collect_lit_tuples certcheck_mach.path_check.collect_lit_tuples_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s => ∀ (litId : Std.U32) (elems : alloc.vec.Vec Std.U64),
      (litId, elems) ∈ s.1.val →
      ∀ v, (programLink p t).literal litId.val = some v →
        ∃ vs : List FullVal, v = .tuple vs ∧
          ∃ hlen : vs.length = elems.val.length,
          elems.val.length < 2 ^ 58 ∧
          ∀ (k : Nat) (hk : k < elems.val.length),
            (∀ hv : HeapView, FullRepr hv (BitVec.ofNat 64 elems.val[k].val) (vs[k]'(by omega))) ∧
            (elems.val[k].val &&& 15 ≠ 15 →
              (∃ id, vs[k]'(by omega) = .atom id) ∨ vs[k]'(by omega) = .nil))
    (fun out => ∀ (litId : Std.U32) (elems : alloc.vec.Vec Std.U64),
      (litId, elems) ∈ out.val →
      ∀ v, (programLink p t).literal litId.val = some v →
        ∃ vs : List FullVal, v = .tuple vs ∧
          ∃ hlen : vs.length = elems.val.length,
          elems.val.length < 2 ^ 58 ∧
          ∀ (k : Nat) (hk : k < elems.val.length),
            (∀ hv : HeapView, FullRepr hv (BitVec.ofNat 64 elems.val[k].val) (vs[k]'(by omega))) ∧
            (elems.val[k].val &&& 15 ≠ 15 →
              (∃ id, vs[k]'(by omega) = .atom id) ∨ vs[k]'(by omega) = .nil))
    ?_ ?_ _ _ (fun _ _ hm => by simp at hm) h
  · rintro ⟨out, idx⟩ ⟨out', idx'⟩ hinv step
    unfold certcheck_mach.path_check.collect_lit_tuples_loop.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨hidx, step⟩ | ⟨_, step⟩
    · obtain ⟨i1, hi1_max, step⟩ := (bind_eq_ok _ _ _).mp step
      rw [ite_eq_iff] at step
      rcases step with ⟨_, step⟩ | ⟨hnot_gt, step⟩
      · simp at step
      · obtain ⟨o, ho, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨out1, hout1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨idx1, hidx1, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -⟩ := e
        cases o with
        | none =>
          have heq : out1 = out := (Result.ok_injective hout1).symm
          subst heq; exact hinv
        | some elems =>
          obtain ⟨i2, hi2, hout1⟩ := (bind_eq_ok _ _ _).mp hout1
          have hpushv : out1.val = out.val ++ [(i2, elems)] := BeamcProofs.Ssa.push_ok _ _ _ hout1
          intro litId el hmem v hval
          rw [hpushv] at hmem
          simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with hold | ⟨rfl, rfl⟩
          · exact hinv litId el hold v hval
          · unfold certcheck_mach.path_check.lit_tuple_at at ho
            obtain ⟨ln, hln, ho⟩ := (bind_eq_ok _ _ _).mp ho
            cases ln with
            | Tuple ch =>
              unfold certcheck_mach.path_check.collect_tuple_words at ho
              obtain ⟨isEmp, hisEmp, ho⟩ := (bind_eq_ok _ _ _).mp ho
              rw [ite_eq_iff] at ho
              rcases ho with ⟨_, ho⟩ | ⟨_, ho⟩
              · simp at ho
              · rw [ite_eq_iff] at ho
                rcases ho with ⟨_, ho⟩ | ⟨hle4, ho⟩
                · simp at ho
                · obtain ⟨⟨ws, ok1⟩, hloop, ho⟩ := (bind_eq_ok _ _ _).mp ho
                  cases ok1 with
                  | false => simp at ho
                  | true =>
                    have heq : el = ws := Option.some.inj (Result.ok_injective ho).symm
                    subst heq
                    obtain ⟨hlen_eq, hks⟩ := collect_tuple_words_loop_sound (p := p)
                      (by simp [alloc.vec.Vec.deref]) hloop
                      (fun _ => ⟨by simp, Nat.zero_le _, fun _ hk _ => absurd hk (Nat.not_lt_zero _)⟩) rfl
                    have hlen_lt58 : el.val.length < 2 ^ 58 := by
                      have hclen : ch.val.length ≤ 4 := by
                        have : ¬ (Slice.len (alloc.vec.Vec.deref ch)) > 4#usize := by simpa using hle4
                        simp [Slice.len, alloc.vec.Vec.deref] at this
                        omega
                      have hch_eq : el.val.length = ch.val.length := by
                        rw [hlen_eq]; simp [alloc.vec.Vec.deref]
                      omega
                    have hidx_lt : idx.val < 2 ^ 32 := by
                      have hi1_max_val : i1.val ≤ core.num.U32.MAX.val := by
                        have := Result.ok_injective hi1_max
                        rw [← this]; simp [UScalar.cast_val_eq]
                        exact Nat.mod_le _ _
                      have hmax_lt : core.num.U32.MAX.val < 2 ^ 32 := by
                        simp [core.num.U32.MAX, U32.rMax]
                      have hle : idx.val ≤ i1.val := by
                        have : ¬ (idx.val > i1.val) := by simpa using hnot_gt
                        omega
                      omega
                    have hi1val : litId.val = idx.val := by
                      have := Result.ok_injective hi2
                      rw [← this]; simp [UScalar.cast_val_eq]
                      exact hidx_lt
                    have hlneq : p.literals.val[litId.val]? = some (ssa.LitNode.Tuple ch) := by
                      rw [hi1val]
                      have := BeamcProofs.Ssa.sidx_ok _ _ _ hln
                      exact this.2 ▸ (by simp [this.1, alloc.vec.Vec.deref])
                    obtain ⟨E, hEagree, hE⟩ := BeamcProofs.Top.LitValue.literalTable_at p hlneq
                    have htab : (BeamcProofs.Opt.Extracted.CoreToFullSsa.literalTable p)[litId.val]? = some (some v) := by
                      simp only [programLink] at hval
                      cases e0 : (BeamcProofs.Opt.Extracted.CoreToFullSsa.literalTable p)[litId.val]? with
                      | none => rw [e0] at hval; cases hval
                      | some o0 => rw [e0] at hval; simp at hval; subst hval; rfl
                    rw [hE] at htab
                    have hvnode : BeamcProofs.Top.LitValue.litNodeVal E (.Tuple ch) = some v := by
                      injection htab
                    unfold BeamcProofs.Top.LitValue.litNodeVal at hvnode
                    dsimp only at hvnode
                    cases hmapM : List.mapM (fun id : Std.U32 => E[id.val]?.join) ch.val with
                    | none => rw [hmapM] at hvnode; simp at hvnode
                    | some vs =>
                    rw [hmapM] at hvnode
                    have hv_eq : FullVal.tuple vs = v := Option.some.inj (by simpa using hvnode)
                    subst hv_eq
                    have hvs_len : vs.length = ch.val.length :=
                      List.mapM_eq_some_iff_forall₂.mp hmapM |>.length_eq.symm
                    have hch_d : (alloc.vec.Vec.deref ch).val.length = ch.val.length := by
                      simp [alloc.vec.Vec.deref]
                    have hch_len_d : (alloc.vec.Vec.deref ch).length = ch.val.length := by
                      simp [Slice.len, alloc.vec.Vec.deref]
                    refine ⟨vs, rfl, by omega, hlen_lt58, fun k hk => ?_⟩
                    obtain ⟨ci, vk, hck, hltci, htabci, hrepk, htagk⟩ := hks k (by omega) hk
                    have hci_eq : (ch.val[k]'(by omega)).val = ci := by
                      have := hck
                      rw [List.getElem?_eq_getElem (by omega)] at this
                      simpa using this
                    have hvk_eq : vs[k]'(by omega) = vk := by
                      have hchild : E[ci]?.join = some (vs[k]'(by omega)) := by
                        have haux : ∀ {l1 : List Std.U32} {l2 : List FullVal},
                            List.mapM (fun id : Std.U32 => E[id.val]?.join) l1 = some l2 →
                            ∀ (j : Nat) (hj1 : j < l1.length) (hj2 : j < l2.length),
                              E[l1[j].val]?.join = some l2[j] := by
                          intro l1
                          induction l1 with
                          | nil => intro l2 _ j hj1; exact absurd hj1 (Nat.not_lt_zero _)
                          | cons a tl ih =>
                            intro l2 hm j hj1 hj2
                            simp only [List.mapM_cons] at hm
                            cases ha : E[a.val]?.join with
                            | none => simp [ha] at hm
                            | some v0 =>
                              cases hrest : List.mapM (fun id : Std.U32 => E[id.val]?.join) tl with
                              | none => simp [ha, hrest] at hm
                              | some vs0 =>
                                simp [ha, hrest] at hm
                                subst hm
                                cases j with
                                | zero => simpa using ha
                                | succ j' => exact ih hrest j' (by simpa using hj1) (by simpa using hj2)
                        simpa [hci_eq] using haux hmapM k (by omega) (by omega)
                      by_cases hcj : ci < litId.val
                      · rw [hEagree ci, if_pos hcj, htabci] at hchild
                        simpa using hchild.symm
                      · rw [hEagree ci, if_neg hcj] at hchild
                        simp at hchild
                    rw [hvk_eq]
                    exact ⟨hrepk, htagk⟩
            | _ => simp at ho
    · simp at step
  · rintro ⟨out, idx⟩ out' hinv step
    unfold certcheck_mach.path_check.collect_lit_tuples_loop.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      rw [ite_eq_iff] at step
      rcases step with ⟨_, step⟩ | ⟨_, step⟩
      · have e := ControlFlow.done.inj (Result.ok_injective step)
        subst e
        exact hinv
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
    · have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      exact hinv

/-- `FnOwes.lits`: the run's own literal facts (`LitSeesOfRun`, `LitPtrOfRun`, `litTotal_of_cut`). -/
theorem litFacts_inst {literals : ConstArea} (area : i.prog.literals = literals)
    (sees : LitSeesOfRun st dataAddr literals) (ptr : LitPtrOfRun st dataAddr)
    (total : ∀ n, LeaLit st n → ∃ v, (programLink (lowOf st) t).literal n.val = some v)
    (namesNodup : (ExtCtx.ofProgram (lowOf st)).names.Nodup)
    {g : Nat} {d : CutFnData}
    {low : BeamcCore.Mach.lower_rt.LowProgram} {target : Target} {certs : Slice certfmt.Cert}
    {sigs : Slice (U32 × U32)} (hd : d.Accepts low target st.mach certs sigs g)
    (hlit_eq : low.literals = (lowOf st).literals) :
    (cutCtxOf (instEnv i runtime lowered st dataAddr) (lowOf st) t g d).LitFacts where
  index := fun _ h => litAddr_lt h
  repr := fun _ _ _ h val _ view => litAddr_repr sees h (by rw [← area]; exact view) val
  ptr := fun _ _ h => litAddr_ptr ptr h
  value := fun n h => by
    obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp h
    exact total n (litAddr_some ha).1
  litTuples := ⟨namesNodup, fun litId elems hmem v hval => by
    have hlt : certcheck_mach.path_check.collect_lit_tuples (alloc.vec.Vec.deref (lowOf st).literals) =
        ok d.abi.lit_tuples := by
      rw [← hlit_eq]; exact hd.litTuples_eq
    exact collect_lit_tuples_sound hlt litId elems hmem v hval⟩

/-- `FnOwes.takes`: every literal the code takes the address of is linked, its kinds covered. -/
theorem takes_inst {literals : ConstArea} (kinds : LitKindsX86 st) (sees : LitSeesOfRun st dataAddr literals)
    {low : BeamcCore.Mach.lower_rt.LowProgram} {target : Target} {certs : Slice certfmt.Cert}
    {sigs : Slice (U32 × U32)} {g : Nat} {d : CutFnData} (hd : d.Accepts low target st.mach certs sigs g) (n : U32)
    (h : BeamcProofs.RouteB.Checker.LitLeaves.TakesLit d.mf n) :
    ((instEnv i runtime lowered st dataAddr).litAddr n.val).isSome = true := by
  obtain ⟨r, hm⟩ := h
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
  exact litAddr_isSome sees ⟨⟨g, d.mf, k, r, hd.mf, hk⟩, kinds g d.mf hd.mf k r n hk⟩

end

/-! ## The resolver's row and names (`ResolverKey.Keys`) -/

/-- `Keys.sem`: the packed resolver's row reads the instance's own decoding and exports. -/
theorem packedSem_inst (i : MachEvInst) (runtime : Runtime World) (lowered : FullSsa.Program) (st : Stages)
    (dataAddr : String → Option (BitVec 64)) :
    ((instEnv i runtime lowered st dataAddr).tbl.row (.thunk .applyMfaPacked)).sem =
      .applyMfa (.packed i.unpack) i.exportOf :=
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
      runtime lowered st addrOf) st.mach where
  arch := rfl
  funcs := rfl
  frame := fun _ => rfl
  mask := fun _ => rfl
  nparams := fun _ => rfl
  roots := fun _ _ => rfl
  xret := (XRetFactsX86.xret_facts (certified_layout_same _ _ _ _ enc.layout) st.mach.functions.val.length).1
  tbl := ⟨_, _, rfl⟩
  flags := fun _ => ⟨rfl, rfl⟩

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

/-- An export's function has the export's module: in the lifted program, and so in the lowered one. -/
theorem export_mod [CertMode mode] (cs : CompileSpec mode raw target wit extra st) {m n a : Nat} {id : ssa.FuncId}
    (hx : (programLink (funIndex := none) (lowOf st)).exportId m n a = some id)
    {lf : BeamcCore.Mach.lower_rt.LowFunction} (hlf : st.low.functions.val[id.val]? = some lf) : lf.ssa.mod_atom.val = m := by
  have hq : st.optimized = st.core := optimized_eq_core cs.optimized CertMode.certified
  have hxc : (programLink (funIndex := none) st.core).exportId m n a = some id := by
    rw [BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink_exportId] at hx ⊢
    rw [← hq]
    exact hx
  obtain ⟨f, hf, -, hm⟩ := export_function_of_lift cs.lifted hxc
  obtain ⟨f', hf', -, hm', -⟩ := lowered_header (CertMode.lowerRt (mode := mode)) cs.lowered id.val lf hlf
  rw [hq, hf] at hf'
  cases Option.some.inj hf'
  rw [hm']
  exact hm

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
  obtain ⟨hcf, -, -⟩ := programLink_callee_parts hc
  rw [hp_lowOf, List.getElem?_map, Option.map_eq_some_iff] at hcf
  obtain ⟨lf, hlf, rfl⟩ := hcf
  have hmod : lf.ssa.mod_atom.val = m := export_mod cs hx hlf
  subst hmod
  have e := BeamcProofs.Sim.F0.programExt_exports_callee built hc hx
  exact ⟨e, exportsApplyFree_of_compileSpec cs cert built names _ _ _ _ e⟩

end

end BeamcProofs.Top.CutInst

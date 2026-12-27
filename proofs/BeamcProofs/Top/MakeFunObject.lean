import BeamcProofs.Top.MakeFunData
import BeamcProofs.Top.MakeFunLinkOfImage
import BeamcProofs.Top.F0.ComposeWitness

/-!
# The object of a program that makes a closure, and the link of its `MakeFun` (`CUT-WITNESS`, R10, x86-64)

The sample (`crates/beamc-driver/tests/fixtures/closure.erl`, OTP 29 `erlc +deterministic`):

```erlang
-module(closure).
-export([make/1]).
make(X) -> fun(_) -> X end.
```

`objMk` is the object the production driver writes for it with `--certified --cut-switch`, read back from its bytes
(`Top/MakeFunData.lean`, generated and checked by `crates/beamc-driver/tests/f0_compiled_data.rs`), with the local fun
row beamrt finds in it at start-up. Its lambda table is not empty (`lambdaCode_mk`), and the row is the compiler's:
`LinkDataWitness.objF0Lam`'s is made up.

* `progOfImage_mk`: the object describes a program, `progMk`, whose functions are the selected ones (`machMk`).
* `makeFun_op`, `makeFun_site`: op 9 of `make/1` is the `CallRt MakeFun`; `closure_rows.make_fun_site`, the look-back
  the certified build runs, reads there the lambda (function 3), its one argument and its one capture; and the object
  has a stack-map row where that call returns, byte 37.
* `link_mk`: the call's `MakeFunLink`, by `makeFunLink_of_image`.

## What it does not show

* `machMk` is the Rust compiler's output of `cargo run -p beamc-bench --example cut_dump --
  crates/beamc-driver/tests/fixtures/closure.beam`, written here by a script. The output's sha256 is
  `ce7a138587e62e16aba5b8e0dfa36cadb06d1f682526f6c87401fac19c332ead`. No check compares `machMk` with that output
  again, and that the object's code was encoded from it is not proved. The return addresses are read off the object's
  stack map, and `ProgOfImage` checks each clause against the object's own row there.
* The premises of `makeFunLink_of_op` about the compile run (`CompileSpec`, `finish_checked`, `LinkedRowsChecked`) are
  not instantiated: no compile run is evaluated in Lean here. What that theorem concludes of a run, the site and the
  link, is proved of this object directly.
-/

namespace BeamcProofs.Top.MakeFunObject

open Aeneas Aeneas.Std Result
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top.LoadsImageWitness (bootRetBV noLiterals)
open BeamcProofs.Ssa (spec_iff_ok)
open BeamcProofs.Top.ProgOfImageF0 (spCall spCall_of spCall_lt)
open BeamcProofs.Top.F0.RunData (vec)
open BeamcProofs.Top.MakeFunData (tablesMk tablesObjMk viewObjMk localFunsMk)

set_option maxRecDepth 100000

/-! ## The selected program -/

/-- `make/1`, selected for x86-64. -/
def mach0 : BeamcCore.Mach.mach.PhysMachFunction :=
  .mk 0#u32 31#u32 32#u32 1#u16 1#u32 1#u32 8#u32 0#u8 7#u32
    (vec (α := beamc_core.mach.MachOp) [.FrameEnter 8#u32, .MovRR 0#u8 7#u8,
      .AluRI .Sub 14#u8 1#i32, .Jcc .Le 5#u32, .Label 6#u32, .Store 0#u8 15#u8 104#i32,
      .LeaSym 6#u8 (.XEntry 3#u32), .MovRI 2#u8 1#u64, .MovRR 1#u8 2#u8, .CallRt .MakeFun 1#u32,
      .FrameExit 8#u32, .Ret, .Trap, .Label 5#u32, .Store 0#u8 4#u8 0#i32, .MovRR 7#u8 15#u8,
      .CallRt .Yield 0#u32, .Load 0#u8 4#u8 0#i32, .Jmp 6#u32])
    (vec [])
    (vec (α := BeamcCore.Mach.mach.MachSafepoint)
      [.mk 0#u32 (vec [.mk .StackSlot .TaggedTerm 0#i16]), .mk 0#u32 (vec [])])
    (.mk 0#u32 0#u32 (vec (α := BeamcCore.Opt.ssa.ValId × BeamcCore.Opt.witness.PhysLoc)
      [(0#u32, .Reg 0#u8), (1#u32, .Reg 0#u8), (3#u32, .Reg 0#u8)]))
    .BaselineAfterRejectedWitness (vec [])

/-- `module_info/0`, selected for x86-64. -/
def mach1 : BeamcCore.Mach.mach.PhysMachFunction :=
  .mk 1#u32 31#u32 33#u32 0#u16 0#u32 1#u32 8#u32 0#u8 7#u32
    (vec (α := beamc_core.mach.MachOp) [.FrameEnter 8#u32, .AluRI .Sub 14#u8 1#i32,
      .Jcc .Le 5#u32, .Label 6#u32, .MovRI 0#u8 1995#u64, .Store 0#u8 15#u8 104#i32,
      .MovRI 6#u8 4297195545#u64, .CallFunc 4294967292#u32 1#u32, .CmpRI 0#u8 0#i32,
      .Jcc .Eq 2#u32, .FrameExit 8#u32, .TailJmpInd 0#u8, .Trap, .Label 5#u32, .MovRR 7#u8 15#u8,
      .CallRt .Yield 0#u32, .Jmp 6#u32, .Label 2#u32, .MovRI 0#u8 19#u64, .FrameExit 8#u32, .Ret])
    (vec [])
    (vec (α := BeamcCore.Mach.mach.MachSafepoint)
      [.mk 0#u32 (vec []), .mk 0#u32 (vec [])])
    (.mk 1#u32 0#u32 (vec (α := BeamcCore.Opt.ssa.ValId × BeamcCore.Opt.witness.PhysLoc)
      [(1#u32, .Reg 0#u8)]))
    .Witness (vec [])

/-- `module_info/1`, selected for x86-64. -/
def mach2 : BeamcCore.Mach.mach.PhysMachFunction :=
  .mk 2#u32 31#u32 33#u32 1#u16 1#u32 1#u32 8#u32 0#u8 7#u32
    (vec (α := beamc_core.mach.MachOp) [.FrameEnter 8#u32, .MovRR 0#u8 7#u8,
      .AluRI .Sub 14#u8 1#i32, .Jcc .Le 5#u32, .Label 6#u32, .MovRI 1#u8 1995#u64,
      .Store 1#u8 15#u8 104#i32, .Store 0#u8 15#u8 112#i32, .MovRI 6#u8 8592162841#u64,
      .CallFunc 4294967292#u32 1#u32, .CmpRI 0#u8 0#i32, .Jcc .Eq 2#u32, .FrameExit 8#u32,
      .TailJmpInd 0#u8, .Trap, .Label 5#u32, .Store 0#u8 4#u8 0#i32, .MovRR 7#u8 15#u8,
      .CallRt .Yield 0#u32, .Load 0#u8 4#u8 0#i32, .Jmp 6#u32, .Label 2#u32, .MovRI 0#u8 19#u64,
      .FrameExit 8#u32, .Ret])
    (vec [])
    (vec (α := BeamcCore.Mach.mach.MachSafepoint)
      [.mk 0#u32 (vec [.mk .StackSlot .TaggedTerm 0#i16]), .mk 0#u32 (vec [])])
    (.mk 2#u32 0#u32 (vec (α := BeamcCore.Opt.ssa.ValId × BeamcCore.Opt.witness.PhysLoc)
      [(0#u32, .Reg 0#u8), (1#u32, .Reg 0#u8), (3#u32, .Reg 1#u8)]))
    .BaselineAfterRejectedWitness (vec [])

/-- The lambda `fun(_) -> X end`, selected for x86-64. -/
def mach3 : BeamcCore.Mach.mach.PhysMachFunction :=
  .mk 3#u32 31#u32 35#u32 2#u16 2#u32 1#u32 0#u32 0#u8 5#u32
    (vec (α := beamc_core.mach.MachOp) [.MovRR 0#u8 7#u8, .MovRR 1#u8 6#u8, .MovRR 0#u8 1#u8,
      .Ret, .Trap])
    (vec [])
    (vec (α := BeamcCore.Mach.mach.MachSafepoint)
      [])
    (.mk 3#u32 0#u32 (vec (α := BeamcCore.Opt.ssa.ValId × BeamcCore.Opt.witness.PhysLoc)
      [(0#u32, .Reg 0#u8), (1#u32, .Reg 1#u8), (2#u32, .Reg 0#u8)]))
    .BaselineAfterRejectedWitness (vec [])

/-- The selected program. -/
def machMk : BeamcCore.Mach.mach.PhysMachProgram :=
  .mk (vec ["false", "true", "ok", "error", "undefined", "badarg", "badarith", "badmatch", "function_clause",
      "case_clause", "if_clause", "undef", "badarity", "badfun", "badmap", "badkey", "badrecord", "system_limit",
      "normal", "kill", "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled", "erlang", "!", "try_clause",
      "all", "error_handler", "undefined_function", "closure", "make", "module_info", "get_module_info",
      "-make/1-fun-0-"])
    (vec [mach0, mach1, mach2, mach3])
    (vec [(31#u32, (33#u32, (1#u32, 2#u32))), (31#u32, (33#u32, (0#u32, 1#u32))), (31#u32, (32#u32, (1#u32, 0#u32)))])
    (vec []) (vec []) (vec [])

/-! ## The object -/

/-- The object the driver writes for `closure.beam` with `--certified --cut-switch`, as `R10.CutObject.objR10`, with
its local fun row (`localFunsMk`). -/
noncomputable def objMk : Image :=
  { Image.ofCompiled tablesObjMk with
    redsSites := (Image.ofCompiled tablesMk).redsSites
    funcs := (Image.ofCompiled tablesMk).funcs
    localFuns := localFunsMk
    dataSyms := (Image.ofProgram viewObjMk).dataSyms
    litProg := some viewObjMk }

theorem objMk_funcs : objMk.funcs = [(422, 31, 1), (431, 31, 0), (436, 31, 1), (445, 31, 2)] := rfl

theorem objMk_localFuns : objMk.localFuns = [((445, 1, 31), 0)] := rfl

/-- **The object's lambda table is not empty**: the lambda `(31, 0)`, of one argument and one capture, is at x-entry
445. -/
theorem lambdaCode_mk : objMk.lambdaCode 31 0 1 1 = some 445 := by
  unfold Image.lambdaCode
  rw [objMk_funcs, objMk_localFuns]
  rfl

theorem funIndexOf_mk : objMk.funIndexOf 3 = some 0 := by
  unfold Image.funIndexOf
  rw [objMk_funcs, objMk_localFuns]
  rfl

/-- The runtime call of `make/1` is `beamrt_make_fun_thunk`'s. -/
theorem reloc_makeFun : RelocAtX86 objMk.relocs 33 "beamrt_make_fun_thunk" :=
  ⟨_, List.mem_cons_self .., rfl, rfl, rfl, rfl⟩

/-- The constant area: no word, and the object's lambdas. -/
noncomputable def litsMk : ConstArea := { noLiterals with lambda := objMk.lambdaCode }

/-! ## The program -/

/-- Per function, the return addresses of its two calls with a safepoint: the runtime call, and the yield. -/
def rowsMk : List (Nat × Nat) := [(37, 56), (96, 118), (171, 197)]

/-- The return address of the op before `k` of `g`, when that is a call with a safepoint. -/
def retMk (g k : Nat) : Nat :=
  match rowsMk[g]?, (machMk.functions.val[g]?).bind (·.ops.val[k - 1]?) with
  | some row, some (.CallRt .Yield _) => row.2
  | some row, _ => row.1
  | none, _ => 0

/-- The sample's `MachEv` program as `objMk` describes it; its constants resolve an x-entry symbol to the function's
x-entry in the object, as `instX86`'s do. -/
noncomputable def progMk : Prog where
  funcs := machMk.functions.val.map (·.ops.val)
  consts := fun _ => { F0.ComposeWitness.x86C with
    syms := fun
      | .XEntry g => BitVec.ofNat 64 (((objMk.funcs[g.val]?).map (·.1)).getD 0)
      | _ => 0 }
  savedCsrMask g := ((machMk.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0
  frameSize g := ((machMk.functions.val[g]?).map (·.frame_size.val)).getD 0
  funcAt := fun e => objMk.funcs.findIdx? (fun f => f.1 == e.toNat)
  xret := BitVec.ofNat 64 464
  retAddr g k := BitVec.ofNat 64 (retMk g k)
  entryRet := bootRetBV
  literals := litsMk
  stackRoots g k := machStackRoots Arch.x86.csrs machMk g k
  modAtom g := ((objMk.funcs[g]?).map (·.2.1)).getD 0
  bifOfKey := directBifKey objMk
  atomName := fun n => objMk.atoms.getD n ""
  atomCount := objMk.atoms.length
  bifFirst := BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.BifFirstN objMk.atoms
  nparams g := ((machMk.functions.val[g]?).map (·.nparams.val)).getD 0
  funIndexAt := objMk.funIndexOf

/-- The runtime table `ProgOfImage.table` names for `objMk`. -/
noncomputable abbrev tblMk (W : Type) : AbiTable W :=
  abiTable Arch.x86 reservedThunk unpackMfa (fun m f a => (objMk.entries m f a).map (BitVec.ofNat 64))

/-- What `ProgOfImage` asks at the return point of op `k` of `g`, as a `Bool`; every call with a safepoint of the
sample has a row. -/
noncomputable def rowOk (g k : Nat) : Bool :=
  match (Image.ofCompiled tablesObjMk).stackMap (BitVec.ofNat 64 (retMk g (k + 1))).toNat with
  | some e =>
    (match machStackRoots Arch.x86.csrs machMk g (k + 1) with
      | some l => decide (l.Perm (stackMapRoots Arch.x86 e))
      | none => false) &&
      (e.frame_size.val == ((machMk.functions.val[g]?).map (·.frame_size.val)).getD 0) &&
      decide (savedCsrs Arch.x86.csrs (rowCsrMask e) = progMk.saved Arch.x86 g) &&
      (progMk.saved Arch.x86 g).isEmpty
  | none => false

/-- Every call with a safepoint of the sample passes `rowOk`. -/
theorem rows_mk : ∀ g, g < progMk.funcs.length → ∀ k, k < ((progMk.funcs[g]?).getD []).length →
    spCall progMk g k = true → rowOk g k = true := by
  decide +kernel

/-- The object's row at the return point of a call with a safepoint, and the clauses there. -/
theorem row_of {g k : Nat} (h : SafepointCallAt progMk g k) :
    ∃ e l, objMk.stackMap (progMk.retAddr g (k + 1)).toNat = some e ∧
      progMk.stackRoots g (k + 1) = some l ∧ l.Perm (stackMapRoots Arch.x86 e) ∧
      e.frame_size.val = progMk.frameSize g ∧
      savedCsrs Arch.x86.csrs (rowCsrMask e) = progMk.saved Arch.x86 g ∧ progMk.saved Arch.x86 g = [] := by
  have hs := spCall_of h
  obtain ⟨hg, hk⟩ := spCall_lt hs
  have r := rows_mk g hg k hk hs
  unfold rowOk at r
  split at r
  · next e he =>
    split at r
    · next l hl =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff] at r
      exact ⟨e, l, he, hl, r.1.1.1, r.1.1.2, r.1.2, r.2⟩
    · simp at r
  · cases r

theorem funcAt_mk : ∀ g, g < objMk.funcs.length →
    progMk.funcAt (BitVec.ofNat 64 (((objMk.funcs[g]?).map (·.1)).getD 0)) = some g := by
  decide +kernel

/-- **`ProgOfImage` on `objMk`**: `progMk` with `tblMk` is a program the object describes. -/
theorem progOfImage_mk (W : Type) : ProgOfImage Arch.x86 objMk litsMk bootRetBV progMk (tblMk W) where
  table := rfl
  stackRoots g k e hsp he := by
    obtain ⟨e', l, he', hl, perm, -⟩ := row_of hsp
    obtain rfl := Option.some.inj (he.symm.trans he')
    exact ⟨l, hl, perm⟩
  frameSize g k e hsp he := by
    obtain ⟨e', l, he', -, -, frame, -⟩ := row_of hsp
    obtain rfl := Option.some.inj (he.symm.trans he')
    exact frame
  csrMask g k e hsp he := by
    obtain ⟨e', l, he', -, -, -, saved, none⟩ := row_of hsp
    obtain rfl := Option.some.inj (he.symm.trans he')
    exact ⟨saved, fun ne => (ne none).elim⟩
  walked g k hsp _ hnone := by
    obtain ⟨e, l, he, -⟩ := row_of hsp
    rw [he] at hnone
    cases hnone
  safepoint _ _ h := machStackRoots_safepoint rfl h
  atomName _ := rfl
  atomCount := Nat.le_refl _
  bifFirst := rfl
  literals := rfl
  entryRet := rfl
  funcCount := by decide +kernel
  funcAt g e he := by
    have hg := (List.getElem?_eq_some_iff.mp (Option.map_eq_some_iff.mp he).choose_spec.1).1
    have := funcAt_mk g hg
    rw [he, Option.getD_some] at this
    exact this
  modAtom _ := rfl
  funIndexAt _ := rfl
  primOf _ := rfl
  bifOfKey := rfl
  xret := rfl

/-! ## The call -/

/-- **`make/1` calls `MakeFun`** at op 9, with a safepoint, and the object has a stack-map row where the call returns,
byte 37. -/
theorem makeFun_op :
    progMk.opAt 0 9 = some (.CallRt .MakeFun 1#u32) ∧ SafepointCallAt progMk 0 9 ∧
      (progMk.retAddr 0 10).toNat = 37 ∧ (objMk.stackMap 37).isSome = true := by
  have op : progMk.opAt 0 9 = some (.CallRt .MakeFun 1#u32) := rfl
  exact ⟨op, .inr (.inr ⟨_, _, op, by decide⟩), by decide +kernel, by decide +kernel⟩

theorem slice_at {α : Type} (s : Slice α) (i : Usize) (x : α) (h : s.val[i.val]? = some x) :
    Slice.index_usize s i = ok x := by
  unfold Slice.index_usize
  have e : s[i]? = s.val[i.val]? := rfl
  rw [e, h]

theorem array_at {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α) (h : a.val[i.val]? = some x) :
    Array.index_usize a i = ok x := by
  unfold Array.index_usize
  have e : a[i]? = a.val[i.val]? := rfl
  rw [e, h]

theorem usize_sub {x y z : Usize} (h : y.val ≤ x.val) (hz : z.val = x.val - y.val) : x - y = ok z := by
  obtain ⟨w, hw, hv⟩ := (spec_iff_ok _ _).1 (Usize.sub_spec (x := x) (y := y) h)
  have : w = z := UScalar.eq_of_val_eq (by scalar_tac)
  rw [hw, this]

/-- The look-back of the certified build (`closure_rows.make_fun_site`) at that call: the lambda is function 3, of one
argument and one capture. -/
theorem makeFun_site :
    ∃ args, BeamcCore.Orch.closure_rows.make_fun_args .LinuxX86_64 = ok args ∧
      BeamcCore.Orch.closure_rows.make_fun_site (alloc.vec.Vec.deref mach0.ops) 9#usize args =
        ok (some (3#u32, 1#u32, 1#u32)) := by
  refine ⟨(6#u8, 2#u8, 1#u8), ?_, ?_⟩
  · unfold BeamcCore.Orch.closure_rows.make_fun_args
    dsimp only
    rw [array_at BeamcCore.Orch.mach.X86_ARGS 1#usize 6#u8 (by unfold BeamcCore.Orch.mach.X86_ARGS; rfl), bind_ok,
      array_at BeamcCore.Orch.mach.X86_ARGS 2#usize 2#u8 (by unfold BeamcCore.Orch.mach.X86_ARGS; rfl), bind_ok,
      array_at BeamcCore.Orch.mach.X86_ARGS 3#usize 1#u8 (by unfold BeamcCore.Orch.mach.X86_ARGS; rfl), bind_ok]
  · have s6 : (9#usize - 3#usize : Result Usize) = ok 6#usize := usize_sub (by simp) (by simp)
    have s7 : (9#usize - 2#usize : Result Usize) = ok 7#usize := usize_sub (by simp) (by simp)
    have s8 : (9#usize - 1#usize : Result Usize) = ok 8#usize := usize_sub (by simp) (by simp)
    have o6 := slice_at (alloc.vec.Vec.deref mach0.ops) 6#usize (.LeaSym 6#u8 (.XEntry 3#u32)) rfl
    have o7 := slice_at (alloc.vec.Vec.deref mach0.ops) 7#usize (.MovRI 2#u8 1#u64) rfl
    have o8 := slice_at (alloc.vec.Vec.deref mach0.ops) 8#usize (.MovRR 1#u8 2#u8) rfl
    have c1 : UScalar.cast .U32 (1#u64) = 1#u32 := UScalar.eq_of_val_eq (by simp)
    have lt3 : ¬ (9#usize : Usize) < 3#usize := by scalar_tac
    have small : (1#u64 : U64) < 4294967296#u64 := by decide
    have real : ¬ (3#u32 : U32) = BeamcCore.Orch.closure_rows.NO_COUNT := by
      unfold BeamcCore.Orch.closure_rows.NO_COUNT; decide
    unfold BeamcCore.Orch.closure_rows.make_fun_site
    rw [if_neg lt3]
    simp only [s6, s7, s8, o6, o7, o8, bind_ok, BeamcCore.Orch.closure_rows.xentry_load,
      BeamcCore.Orch.closure_rows.imm_load, BeamcCore.Orch.closure_rows.reg_copy, lift, c1, small, real,
      decide_true, Bool.and_self, ↓reduceIte]
    simp [real]

/-- **The `MakeFun` of `make/1` is linked**: the lambda's x-entry symbol resolves to function 3, whose module and FunT
index are the closure's, and the object's lambda table has it at that x-entry with one argument and one capture. -/
theorem link_mk : BeamcProofs.Sim.F0.MakeFunLink progMk 0 3 31 0 1 1 :=
  MakeFunLinkOfImage.makeFunLink_of_image (x := 445) (params := 2) (progOfImage_mk Unit) rfl (by decide)
    (by rw [objMk_funcs]; rfl) lambdaCode_mk funIndexOf_mk
    (fun cg h => by
      show BitVec.ofNat 64 (((objMk.funcs[cg.val]?).map (·.1)).getD 0) = _
      rw [h, objMk_funcs]; rfl)

end BeamcProofs.Top.MakeFunObject

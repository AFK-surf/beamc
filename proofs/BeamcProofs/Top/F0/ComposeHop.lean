/-
# R10 (ii): the second hop of `f0:module_info()`, `GuardLC` on every related state

`compose_hop_f0`: on the instance `iF0` of the F0 run (`ComposeWitness`), the live hop from the
`MachBoot` state `sR` of `module_info/0` (`machSim_live_glc`), whose related states all satisfy
`GuardLC` over the object's rows. No `CertifiedRun`: the hop's `Checked` comes from the Lean
mirror of `check_func_cert` accepting a check context for each function of `stF0.mach`
(`MirrorF0`), through the program-level reading `progChecked_of_run` and `checked_of_prog`.

The guard is exercised, not only vacuous: `path_to_yield` reaches, from `sR` by `MachEvStep`
(`FrameEnter`, the reductions `Sub`, the `Jcc Le` to the cold path, its `Label`, `MovRR`), the
`CallRt Yield` of `module_info/0`, a collecting runtime call, and the replayed hop relates that
state: there `GuardLC`'s call-site clause has a true antecedent, and its `ChainHere` walks the
chain, whose base case reads the object's row at the boot landing (`entryNoRow_f0`).

What F0 does not exercise: arguments (`module_info/0` has none), a non-empty mailbox, off-heap
words and binaries (`proc0` has none), literals (`noLiterals`), and caller frames (the hop runs in
the entry activation only: `RootsInStack` and the walk past its base case are vacuous). The named
state is the `Yield` call, reached because `sR` has no reductions left (`r14 = 0`); the
`apply_mfa_packed` call site of `module_info/0` is covered by the `∀` over related states, with
no named state reaching it.
-/
import BeamcProofs.Top.F0.ComposeWitness
import BeamcProofs.Top.F0.MirrorF0

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.F0.ComposeHop

open BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.MachRel
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.Narrow BeamcProofs.Sim.F0.CertCheck
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.F0.RunData (objF0 imgF0 stF0)
open BeamcProofs.Top.F0.ComposeWitness
open BeamcProofs.Top.F0.MirrorF0
open BeamcProofs.Sim.F0.WitnessStF0 (fnA fnB fnC opsA opsB opsC)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt programLink blockPc)
open BeamcProofs.Top.LoadsImageWitness (bootRetBV noLiterals)

set_option maxRecDepth 100000

/-! ## Each check context fits `iF0`'s program -/

theorem fns_eq : fnsOf stF0 = [fnA, fnB, fnC] := by
  rw [← lowOf_functions]; exact WitnessStF0.functions_eq

theorem len3 : stF0.mach.functions.val.length = 3 := by decide

theorem mfInR (g : Nat) (hg : g < stF0.mach.functions.val.length) :
    BeamcProofs.Sim.F0.CertBridge.MfIn Arch.x86.csrs iF0.prog g stF0.mach.functions.val[g] :=
  mfIn_of_fields instanceOf_f0.vals.funcs instanceOf_f0.vals.frameSize
    instanceOf_f0.vals.savedCsrMask instanceOf_f0.vals.stackRoots hg

/-- The label table of `ops`, from two `Bool` checks. -/
theorem labelsOf_of {ops : List beamc_core.mach.MachOp} {labels : List Nat}
    (hs : (List.range labels.length).all (fun l =>
      decide (CertCheck.labelPos labels l = NONE) ||
        (match ops[CertCheck.labelPos labels l]? with
          | some (.Label l') => decide (l'.val = l)
          | _ => false)) = true)
    (hc : (List.range ops.length).all (fun q =>
      match ops[q]? with
      | some (.Label l) => decide (CertCheck.labelPos labels l.val = q)
      | _ => true) = true) :
    LabelsOf ops labels where
  sound l q h hq := by
    subst h
    have hl : l < labels.length := by
      by_contra hc'
      apply hq
      simp [CertCheck.labelPos, List.getElem?_eq_none (Nat.le_of_not_lt hc')]
    have := List.all_eq_true.mp hs l (List.mem_range.mpr hl)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h1 | h1
    · exact absurd h1 hq
    · split at h1
      · rename_i l' hop
        exact ⟨l', by simpa using h1, hop⟩
      · cases h1
  complete l q h := by
    have hq : q < ops.length := (List.getElem?_eq_some_iff.mp h).1
    have := List.all_eq_true.mp hc q (List.mem_range.mpr hq)
    rw [h] at this
    simpa using this

/-- A check context whose ops and StackMap rows are machine function `mf`'s reads `mf`'s rows. -/
theorem rootsAfter_eq {fx : Fx} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hops : fx.ops = mf.ops.val)
    (hsp : fx.safepoints = mf.safepoints.val.map
      (fun s => s.roots.val.filterMap (BeamcProofs.Sim.F0.CertBridge.rootAbs Arch.x86.csrs)))
    (k : Nat) : fx.rootsAfter k = BeamcProofs.Sim.F0.CertBridge.rootsAfterMf Arch.x86.csrs mf k := by
  unfold Fx.rootsAfter BeamcProofs.Sim.F0.CertBridge.rootsAfterMf
  rw [hops, hsp]
  rfl

/-- A check context fits `iF0`'s program as function `g` when it reads that machine function. -/
theorem fitsR (g : Nat) (hg : g < stF0.mach.functions.val.length) (fx : Fx)
    (hops : fx.ops = (stF0.mach.functions.val[g]).ops.val)
    (hframe : (stF0.mach.functions.val[g]).frame_size.val = fx.frame)
    (hsave : saveBytes Arch.x86 iF0.prog g = fx.save) (hlab : LabelsOf fx.ops fx.labels)
    (harch : fx.arch = Arch.x86)
    (hsp : fx.safepoints = (stF0.mach.functions.val[g]).safepoints.val.map
      (fun s => s.roots.val.filterMap (BeamcProofs.Sim.F0.CertBridge.rootAbs Arch.x86.csrs)))
    (hsmall : fx.ops.length + 3 ≤ NONE)
    (hbr : ∀ b, b < fx.f.blocks.val.length → fx.blockRow[b]? = some (blockPc fx.f 0 b)) :
    Fits fx iF0.prog g where
  hops := by rw [(mfInR g hg).hops, hops]
  frame := by rw [(mfInR g hg).frame, hframe]
  save := by rw [harch]; exact hsave
  labels := hlab
  real := .inl harch
  roots k rs h := (mfInR g hg).roots k rs (by rw [← rootsAfter_eq hops hsp]; exact h)
  rootsFrom k rs h := by rw [hsp]; exact (mfInR g hg).rootsFrom k rs h
  small := hsmall
  blockRow := hbr

theorem blockRow2 {fx : Fx} (hb : fx.f.blocks.val.length = 2)
    (h : fx.blockRow[0]? = some (blockPc fx.f 0 0) ∧ fx.blockRow[1]? = some (blockPc fx.f 0 1)) :
    ∀ b, b < fx.f.blocks.val.length → fx.blockRow[b]? = some (blockPc fx.f 0 b) := by
  intro b hlt
  rw [hb] at hlt
  interval_cases b
  exacts [h.1, h.2]

theorem fitsA : Fits fxA iF0.prog 0 :=
  fitsR 0 (by decide) fxA (by rfl) (by rfl) (by decide) (labelsOf_of (by decide) (by decide)) rfl
    (by rfl) (by decide) (blockRow2 (by rfl) ⟨rfl, rfl⟩)

theorem fitsB : Fits fxB iF0.prog 1 :=
  fitsR 1 (by decide) fxB (by rfl) (by rfl) (by decide) (labelsOf_of (by decide) (by decide)) rfl
    (by rfl) (by decide) (blockRow2 (by rfl) ⟨rfl, rfl⟩)

theorem fitsC : Fits fxC iF0.prog 2 :=
  fitsR 2 (by decide) fxC (by rfl) (by rfl) (by decide) (labelsOf_of (by decide) (by decide)) rfl
    (by rfl) (by decide) (blockRow2 (by rfl) ⟨rfl, rfl⟩)

/-- **The Bridge on F0, without the run**: every function of `stF0.mach` has a check context that
fits `iF0`'s program and that the mirror accepts. -/
theorem mirrorF0 : StrictMirror .LinuxX86_64 stF0 iF0 := by
  intro g hg
  rw [len3] at hg
  interval_cases g
  · exact ⟨fxA, rfl, fitsA, checkFunc_A, by rw [fns_eq]; rfl, by simp [fxA, fxR, vA]⟩
  · exact ⟨fxB, rfl, fitsB, checkFunc_B, by rw [fns_eq]; rfl, by simp [fxB, fxR, vB]⟩
  · exact ⟨fxC, rfl, fitsC, checkFunc_C, by rw [fns_eq]; rfl, by simp [fxC, fxR, vC]⟩

/-! ## The program-level facts -/

theorem idsF0 : Opt.FullPassSound.Gvn.FunctionIds (lowOf stF0) := by
  intro j g h
  rw [lowOf_functions, fns_eq] at h
  have hj : j < 3 := by simpa using (List.getElem?_eq_some_iff.mp h).1
  interval_cases j <;> simp at h <;> subst h <;> rfl

theorem sameLenF0 : stF0.mach.functions.val.length = stF0.low.functions.val.length := by decide

theorem selHeaderF0 : ∀ (g : Nat) (mf : BeamcCore.Mach.mach.PhysMachFunction)
    (lf : BeamcCore.Mach.lower_rt.LowFunction),
    stF0.mach.functions.val[g]? = some mf → stF0.low.functions.val[g]? = some lf →
    mf.mod_atom = lf.ssa.mod_atom := by
  intro g mf lf h1 h2
  have hg : g < 3 := by have := (List.getElem?_eq_some_iff.mp h1).1; rw [len3] at this; exact this
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp h2
  interval_cases g <;> rfl

theorem tailTargetsF0 : ∀ (g : Nat) (f : ssa.SsaFunction), (fnsOf stF0)[g]? = some f →
    ∀ (row : Nat) (blk : ssa.SsaBlock) (id : ssa.FuncId) (args : alloc.vec.Vec ssa.ValId),
    f.blocks.val[row]? = some blk → blk.term = .TailCallDirect id args →
    id.val < (fnsOf stF0).length := by
  intro g f hf row blk id args hrow hterm
  rw [fns_eq] at hf
  have hg : g < 3 := by simpa using (List.getElem?_eq_some_iff.mp hf).1
  interval_cases g <;> simp at hf <;> subst hf <;> simp only [vA, vB, vC] at hrow <;>
    (have hr : row < 2 := by simpa using (List.getElem?_eq_some_iff.mp hrow).1
     interval_cases row <;> simp at hrow <;> subst hrow <;>
      simp [jA0, jB0, jC0, WitnessStF0.blkA1, WitnessStF0.blkB1, WitnessStF0.blkC1] at hterm)

theorem fnsSmallF0 : (fnsOf stF0).length ≤ 2 ^ 32 - 5 := by rw [fns_eq]; decide

/-- An atom name of the table names one index. -/
theorem getD_unique {l : List String} {s : String} (hs : s ≠ "") {k : Nat}
    (h : ∀ m, m < l.length → l[m]? = some s → m = k) : ∀ m, l.getD m "" = s → m = k := by
  intro m hm
  by_cases hl : m < l.length
  · exact h m hl (by rw [List.getElem?_eq_getElem hl]; simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hl] at hm; rw [hm])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ m)] at hm
    exact absurd hm hs

theorem not_getD {l : List String} {s : String} (hs : s ≠ "")
    (h : ∀ m, m < l.length → l[m]? ≠ some s) : ∀ m, l.getD m "" ≠ s := by
  intro m hm
  by_cases hl : m < l.length
  · exact h m hl (by rw [List.getElem?_eq_getElem hl]; simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hl] at hm; rw [hm])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ m)] at hm
    exact absurd hm hs

/-- The F0 builtins the program can name are builtins of `loweredLive`. -/
theorem hexpF0 : ∀ m f n, F0Builtin (iF0.prog.atomName m) (iF0.prog.atomName f) n →
    loweredLive.exports m f n = .builtin := by
  intro m f n hb
  change F0Builtin (objF0.atoms.getD m "") (objF0.atoms.getD f "") n at hb
  have km := getD_unique (l := objF0.atoms) (s := "erlang") (k := 25) (by decide) (by decide)
  have kf := getD_unique (l := objF0.atoms) (s := "get_module_info") (k := 34) (by decide)
    (by decide)
  have kd := not_getD (l := objF0.atoms) (s := "display") (by decide) (by decide)
  have kh := not_getD (l := objF0.atoms) (s := "halt") (by decide) (by decide)
  have kl := not_getD (l := objF0.atoms) (s := "load_nif") (by decide) (by decide)
  have kn := not_getD (l := objF0.atoms) (s := "nif_error") (by decide) (by decide)
  have kx := getD_unique (l := objF0.atoms) (s := "exit") (k := 21) (by decide) (by decide)
  have kt := not_getD (l := objF0.atoms) (s := "monotonic_time") (by decide) (by decide)
  have kets := not_getD (l := objF0.atoms) (s := "ets") (by decide) (by decide)
  have kal := not_getD (l := objF0.atoms) (s := "alias") (by decide) (by decide)
  have kos := not_getD (l := objF0.atoms) (s := "os") (by decide) (by decide)
  have kmaps := not_getD (l := objF0.atoms) (s := "maps") (by decide) (by decide)
  have kpt := not_getD (l := objF0.atoms) (s := "persistent_term") (by decide) (by decide)
  have kwh := not_getD (l := objF0.atoms) (s := "whereis") (by decide) (by decide)
  have kge := not_getD (l := objF0.atoms) (s := "get") (by decide) (by decide)
  have kno := not_getD (l := objF0.atoms) (s := "node") (by decide) (by decide)
  have kns := not_getD (l := objF0.atoms) (s := "nodes") (by decide) (by decide)
  have kba := not_getD (l := objF0.atoms) (s := "band") (by decide) (by decide)
  have kbo := not_getD (l := objF0.atoms) (s := "bor") (by decide) (by decide)
  have kbx := not_getD (l := objF0.atoms) (s := "bxor") (by decide) (by decide)
  have ke := getD_unique (l := objF0.atoms) (s := "error") (k := 3) (by decide) (by decide)
  have kth := getD_unique (l := objF0.atoms) (s := "throw") (k := 22) (by decide) (by decide)
  have kal2 := not_getD (l := objF0.atoms) (s := "atom_to_list") (by decide) (by decide)
  have keq := not_getD (l := objF0.atoms) (s := "=:=") (by decide) (by decide)
  have kne := not_getD (l := objF0.atoms) (s := "=/=") (by decide) (by decide)
  have kapp := not_getD (l := objF0.atoms) (s := "++") (by decide) (by decide)
  have klists := not_getD (l := objF0.atoms) (s := "lists") (by decide) (by decide)
  have klen := not_getD (l := objF0.atoms) (s := "length") (by decide) (by decide)
  have kitl := not_getD (l := objF0.atoms) (s := "integer_to_list") (by decide) (by decide)
  have ksub := not_getD (l := objF0.atoms) (s := "--") (by decide) (by decide)
  have kbsl := not_getD (l := objF0.atoms) (s := "bsl") (by decide) (by decide)
  have kbsr := not_getD (l := objF0.atoms) (s := "bsr") (by decide) (by decide)
  have kdiv := not_getD (l := objF0.atoms) (s := "div") (by decide) (by decide)
  have kbtl := not_getD (l := objF0.atoms) (s := "binary_to_list") (by decide) (by decide)
  have kltb := not_getD (l := objF0.atoms) (s := "list_to_binary") (by decide) (by decide)
  have khd := not_getD (l := objF0.atoms) (s := "hd") (by decide) (by decide)
  have kse := not_getD (l := objF0.atoms) (s := "self") (by decide) (by decide)
  have klta := not_getD (l := objF0.atoms) (s := "list_to_atom") (by decide) (by decide)
  have kisa := not_getD (l := objF0.atoms) (s := "is_atom") (by decide) (by decide)
  have kbsz := not_getD (l := objF0.atoms) (s := "byte_size") (by decide) (by decide)
  have kneg := not_getD (l := objF0.atoms) (s := "-") (by decide) (by decide)
  have kftl := not_getD (l := objF0.atoms) (s := "float_to_list") (by decide) (by decide)
  have kerts := not_getD (l := objF0.atoms) (s := "erts_internal") (by decide) (by decide)
  have kmkr := not_getD (l := objF0.atoms) (s := "make_ref") (by decide) (by decide)
  have krem := not_getD (l := objF0.atoms) (s := "rem") (by decide) (by decide)
  have kiob := not_getD (l := objF0.atoms) (s := "iolist_to_binary") (by decide) (by decide)
  have kelem := not_getD (l := objF0.atoms) (s := "element") (by decide) (by decide)
  have kmget := not_getD (l := objF0.atoms) (s := "map_get") (by decide) (by decide)
  have kge2 := not_getD (l := objF0.atoms) (s := ">=") (by decide) (by decide)
  have kimk := not_getD (l := objF0.atoms) (s := "is_map_key") (by decide) (by decide)
  have kmsz := not_getD (l := objF0.atoms) (s := "map_size") (by decide) (by decide)
  have ktsz := not_getD (l := objF0.atoms) (s := "tuple_size") (by decide) (by decide)
  have kmax := not_getD (l := objF0.atoms) (s := "max") (by decide) (by decide)
  have kmin := not_getD (l := objF0.atoms) (s := "min") (by decide) (by decide)
  have kplus := not_getD (l := objF0.atoms) (s := "+") (by decide) (by decide)
  have kmul := not_getD (l := objF0.atoms) (s := "*") (by decide) (by decide)
  have knot := not_getD (l := objF0.atoms) (s := "not") (by decide) (by decide)
  have ksb := not_getD (l := objF0.atoms) (s := "split_binary") (by decide) (by decide)
  have kabs := not_getD (l := objF0.atoms) (s := "abs") (by decide) (by decide)
  have kmt0 := not_getD (l := objF0.atoms) (s := "monotonic_time") (by decide) (by decide)
  have ktl := not_getD (l := objF0.atoms) (s := "tl") (by decide) (by decide)
  have kbits := not_getD (l := objF0.atoms) (s := "bit_size") (by decide) (by decide)
  have ksetel := not_getD (l := objF0.atoms) (s := "setelement") (by decide) (by decide)
  have kbnot := not_getD (l := objF0.atoms) (s := "bnot") (by decide) (by decide)
  have kand := not_getD (l := objF0.atoms) (s := "and") (by decide) (by decide)
  have kor := not_getD (l := objF0.atoms) (s := "or") (by decide) (by decide)
  have kxor := not_getD (l := objF0.atoms) (s := "xor") (by decide) (by decide)
  have kflt := not_getD (l := objF0.atoms) (s := "float") (by decide) (by decide)
  have ktrunc := not_getD (l := objF0.atoms) (s := "trunc") (by decide) (by decide)
  have kround := not_getD (l := objF0.atoms) (s := "round") (by decide) (by decide)
  have kceil := not_getD (l := objF0.atoms) (s := "ceil") (by decide) (by decide)
  have kfloor := not_getD (l := objF0.atoms) (s := "floor") (by decide) (by decide)
  have ksize := not_getD (l := objF0.atoms) (s := "size") (by decide) (by decide)
  have keq2 := not_getD (l := objF0.atoms) (s := "==") (by decide) (by decide)
  have kne2 := not_getD (l := objF0.atoms) (s := "/=") (by decide) (by decide)
  have klt2 := not_getD (l := objF0.atoms) (s := "<") (by decide) (by decide)
  have kle2 := not_getD (l := objF0.atoms) (s := "=<") (by decide) (by decide)
  have kgt2 := not_getD (l := objF0.atoms) (s := ">") (by decide) (by decide)
  have kibin := not_getD (l := objF0.atoms) (s := "is_binary") (by decide) (by decide)
  have kibit := not_getD (l := objF0.atoms) (s := "is_bitstring") (by decide) (by decide)
  have kibool := not_getD (l := objF0.atoms) (s := "is_boolean") (by decide) (by decide)
  have kiflt := not_getD (l := objF0.atoms) (s := "is_float") (by decide) (by decide)
  have kifun := not_getD (l := objF0.atoms) (s := "is_function") (by decide) (by decide)
  have kiint := not_getD (l := objF0.atoms) (s := "is_integer") (by decide) (by decide)
  have kilst := not_getD (l := objF0.atoms) (s := "is_list") (by decide) (by decide)
  have kimap := not_getD (l := objF0.atoms) (s := "is_map") (by decide) (by decide)
  have kinum := not_getD (l := objF0.atoms) (s := "is_number") (by decide) (by decide)
  have kipid := not_getD (l := objF0.atoms) (s := "is_pid") (by decide) (by decide)
  have kiport := not_getD (l := objF0.atoms) (s := "is_port") (by decide) (by decide)
  have kiref := not_getD (l := objF0.atoms) (s := "is_reference") (by decide) (by decide)
  have kitup := not_getD (l := objF0.atoms) (s := "is_tuple") (by decide) (by decide)
  have kirec := not_getD (l := objF0.atoms) (s := "is_record") (by decide) (by decide)
  have kfdiv := not_getD (l := objF0.atoms) (s := "/") (by decide) (by decide)
  have kbpart := not_getD (l := objF0.atoms) (s := "binary_part") (by decide) (by decide)
  have kinsel := not_getD (l := objF0.atoms) (s := "insert_element") (by decide) (by decide)
  have kdelel := not_getD (l := objF0.atoms) (s := "delete_element") (by decide) (by decide)
  have kbinary := not_getD (l := objF0.atoms) (s := "binary") (by decide) (by decide)
  have kmath := not_getD (l := objF0.atoms) (s := "math") (by decide) (by decide)
  have kftb := not_getD (l := objF0.atoms) (s := "float_to_binary") (by decide) (by decide)
  have kbtf := not_getD (l := objF0.atoms) (s := "binary_to_float") (by decide) (by decide)
  have kltf := not_getD (l := objF0.atoms) (s := "list_to_float") (by decide) (by decide)
  have kitb := not_getD (l := objF0.atoms) (s := "integer_to_binary") (by decide) (by decide)
  have katb := not_getD (l := objF0.atoms) (s := "atom_to_binary") (by decide) (by decide)
  have kbta := not_getD (l := objF0.atoms) (s := "binary_to_atom") (by decide) (by decide)
  have kbtea := not_getD (l := objF0.atoms) (s := "binary_to_existing_atom") (by decide) (by decide)
  have kltea := not_getD (l := objF0.atoms) (s := "list_to_existing_atom") (by decide) (by decide)
  have kuni := not_getD (l := objF0.atoms) (s := "unicode") (by decide) (by decide)
  have ksyst := not_getD (l := objF0.atoms) (s := "system_time") (by decide) (by decide)
  have kts := not_getD (l := objF0.atoms) (s := "timestamp") (by decide) (by decide)
  have ktoff := not_getD (l := objF0.atoms) (s := "time_offset") (by decide) (by decide)
  have kios := not_getD (l := objF0.atoms) (s := "iolist_size") (by decide) (by decide)
  have kioiov := not_getD (l := objF0.atoms) (s := "iolist_to_iovec") (by decide) (by decide)
  have kbitl := not_getD (l := objF0.atoms) (s := "bitstring_to_list") (by decide) (by decide)
  have kmd5 := not_getD (l := objF0.atoms) (s := "md5") (by decide) (by decide)
  have kcrc32 := not_getD (l := objF0.atoms) (s := "crc32") (by decide) (by decide)
  have kadler := not_getD (l := objF0.atoms) (s := "adler32") (by decide) (by decide)
  have kttl := not_getD (l := objF0.atoms) (s := "tuple_to_list") (by decide) (by decide)
  have kui := not_getD (l := objF0.atoms) (s := "unique_integer") (by decide) (by decide)
  have kmtup := not_getD (l := objF0.atoms) (s := "make_tuple") (by decide) (by decide)
  have kph2 := not_getD (l := objF0.atoms) (s := "phash2") (by decide) (by decide)
  have kph := not_getD (l := objF0.atoms) (s := "phash") (by decide) (by decide)
  have kes := not_getD (l := objF0.atoms) (s := "external_size") (by decide) (by decide)
  have katomics := not_getD (l := objF0.atoms) (s := "atomics") (by decide) (by decide)
  have kae := not_getD (l := objF0.atoms) (s := "append_element") (by decide) (by decide)
  have kdp := not_getD (l := objF0.atoms) (s := "decode_packet") (by decide) (by decide)
  have kttb := not_getD (l := objF0.atoms) (s := "term_to_binary") (by decide) (by decide)
  have ktti := not_getD (l := objF0.atoms) (s := "term_to_iovec") (by decide) (by decide)
  simp only [F0Builtin, BeamcProofs.Spec.f0Builtins, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hb
  rcases hb with ⟨hm, hf, rfl⟩ | ⟨hm, hf, rfl⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨hm, hf, rfl⟩ | ⟨-, hf, -⟩ |
    ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨-, hf, -⟩ | ⟨hm, -, -⟩ |
    ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨hm, hf, rfl⟩ | ⟨hm, hf, rfl⟩ | ⟨hm, hf, rfl⟩ | ⟨hm, hf, rfl⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨hm, -, -⟩ |
    ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨hm, -, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨hm, -, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨hm, -, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨hm, -, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨hm, -, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨hm, -, -⟩ |
    ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨hm, -, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨hm, -, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨hm, -, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨-, hf, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ |
    ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨hm, -, -⟩ | ⟨hm, -, -⟩ |
    ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨-, hf, -⟩
  · rw [km m hm, kf f hf]; exact gmiBuiltin
  · rw [km m hm, kf f hf]; exact gmiBuiltin2
  · exact absurd hf (kd f)
  · exact absurd hf (kh f)
  · exact absurd hf (kl f)
  · exact absurd hf (kn f)
  · rw [km m hm, kx f hf]; exact exitBuiltin
  · exact absurd hf (kt f)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hf (kal f)
  · exact absurd hm (kos m)
  · exact absurd hm (kmaps m)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hm (kpt m)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hm (kpt m)
  · exact absurd hm (kpt m)
  · exact absurd hf (kwh f)
  · exact absurd hf (kge f)
  · exact absurd hf (kno f)
  · exact absurd hf (kns f)
  · exact absurd hf (kno f)
  · exact absurd hf (kba f)
  · exact absurd hf (kbo f)
  · exact absurd hf (kbx f)
  · rw [km m hm, ke f hf]; exact errorBuiltin1
  · rw [km m hm, ke f hf]; exact errorBuiltin2
  · rw [km m hm, ke f hf]; exact errorBuiltin3
  · rw [km m hm, kth f hf]; exact throwBuiltin
  · exact absurd hf (kal2 f)
  · exact absurd hf (keq f)
  · exact absurd hf (kne f)
  · exact absurd hf (kapp f)
  · exact absurd hm (klists m)
  · exact absurd hm (klists m)
  · exact absurd hm (klists m)
  · exact absurd hf (klen f)
  · exact absurd hf (kitl f)
  · exact absurd hf (ksub f)
  · exact absurd hf (kbsl f)
  · exact absurd hf (kbsr f)
  · exact absurd hf (kdiv f)
  · exact absurd hm (kmaps m)
  · exact absurd hm (klists m)
  · exact absurd hf (kbtl f)
  · exact absurd hf (kltb f)
  · exact absurd hf (khd f)
  · exact absurd hf (kse f)
  · exact absurd hf (klta f)
  · exact absurd hf (kisa f)
  · exact absurd hf (kbsz f)
  · exact absurd hf (kneg f)
  · exact absurd hf (kneg f)
  · exact absurd hf (kftl f)
  · exact absurd hm (kerts m)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hf (kmkr f)
  · exact absurd hf (krem f)
  · exact absurd hf (kiob f)
  · exact absurd hf (kitl f)
  · exact absurd hm (kmaps m)
  · exact absurd hm (kmaps m)
  · exact absurd hm (klists m)
  · exact absurd hf (kelem f)
  · exact absurd hf (kmget f)
  · exact absurd hf (kge2 f)
  · exact absurd hm (kmaps m)
  · exact absurd hf (kimk f)
  · exact absurd hf (kmsz f)
  · exact absurd hm (kmaps m)
  · exact absurd hf (ktsz f)
  · exact absurd hf (kmax f)
  · exact absurd hf (kmin f)
  · exact absurd hm (kmaps m)
  · exact absurd hf (kplus f)
  · exact absurd hf (kmul f)
  · exact absurd hf (knot f)
  · exact absurd hf (ksb f)
  · exact absurd hm (kets m)
  · exact absurd hf (kabs f)
  · exact absurd hf (kmt0 f)
  · exact absurd hm (kets m)
  · exact absurd hf (ktl f)
  · exact absurd hf (kbits f)
  · exact absurd hf (ksetel f)
  · exact absurd hm (kmaps m)
  · exact absurd hm (kmaps m)
  · exact absurd hf (kbnot f)
  · exact absurd hf (kand f)
  · exact absurd hf (kor f)
  · exact absurd hf (kxor f)
  · exact absurd hf (kflt f)
  · exact absurd hf (ktrunc f)
  · exact absurd hf (kround f)
  · exact absurd hf (kceil f)
  · exact absurd hf (kfloor f)
  · exact absurd hf (ksize f)
  · exact absurd hf (keq2 f)
  · exact absurd hf (kne2 f)
  · exact absurd hf (klt2 f)
  · exact absurd hf (kle2 f)
  · exact absurd hf (kgt2 f)
  · exact absurd hf (kibin f)
  · exact absurd hf (kibit f)
  · exact absurd hf (kibool f)
  · exact absurd hf (kiflt f)
  · exact absurd hf (kifun f)
  · exact absurd hf (kiint f)
  · exact absurd hf (kilst f)
  · exact absurd hf (kimap f)
  · exact absurd hf (kinum f)
  · exact absurd hf (kipid f)
  · exact absurd hf (kiport f)
  · exact absurd hf (kiref f)
  · exact absurd hf (kitup f)
  · exact absurd hf (kifun f)
  · exact absurd hf (kirec f)
  · exact absurd hf (kirec f)
  · exact absurd hf (kiint f)
  · exact absurd hf (kplus f)
  · exact absurd hf (kfdiv f)
  · exact absurd hf (kbpart f)
  · exact absurd hf (kinsel f)
  · exact absurd hf (kdelel f)
  · exact absurd hm (kmaps m)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kerts m)
  · exact absurd hm (kmath m)
  · exact absurd hm (kmath m)
  · exact absurd hm (kmath m)
  · exact absurd hm (kmath m)
  · exact absurd hm (kmath m)
  · exact absurd hm (kmath m)
  · exact absurd hm (kmath m)
  · exact absurd hm (kmath m)
  · exact absurd hf (kbpart f)
  · exact absurd hf (kftb f)
  · exact absurd hf (kftb f)
  · exact absurd hf (kftl f)
  · exact absurd hf (kbtf f)
  · exact absurd hf (kltf f)
  · exact absurd hm (kerts m)
  · exact absurd hm (kerts m)
  · exact absurd hf (kitb f)
  · exact absurd hf (kitb f)
  · exact absurd hf (katb f)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kuni m)
  · exact absurd hf (kbta f)
  · exact absurd hf (kbtea f)
  · exact absurd hf (kltea f)
  · exact absurd hf (ksyst f)
  · exact absurd hf (ksyst f)
  · exact absurd hm (kos m)
  · exact absurd hf (kts f)
  · exact absurd hf (ktoff f)
  · exact absurd hf (ktoff f)
  · exact absurd hm (kos m)
  · exact absurd hm (kos m)
  · exact absurd hf (kios f)
  · exact absurd hf (kioiov f)
  · exact absurd hm (kbinary m)
  · exact absurd hf (kbtl f)
  · exact absurd hf (kbitl f)
  · exact absurd hm (kmaps m)
  · exact absurd hf (kmd5 f)
  · exact absurd hf (kcrc32 f)
  · exact absurd hf (kcrc32 f)
  · exact absurd hf (kadler f)
  · exact absurd hf (kadler f)
  · exact absurd hf (kttl f)
  · exact absurd hf (kui f)
  · exact absurd hf (kge f)
  · exact absurd hm (kets m)
  · exact absurd hm (kmaps m)
  · exact absurd hf (kmtup f)
  · exact absurd hf (kmtup f)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kbinary m)
  · exact absurd hf (kph2 f)
  · exact absurd hf (kph2 f)
  · exact absurd hf (kph f)
  · exact absurd hf (kes f)
  · exact absurd hf (kes f)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hm (katomics m)
  · exact absurd hm (katomics m)
  · exact absurd hm (katomics m)
  · exact absurd hm (katomics m)
  · exact absurd hm (katomics m)
  · exact absurd hm (kerts m)
  · exact absurd hm (kerts m)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hm (kets m)
  · exact absurd hm (kerts m)
  · exact absurd hm (kerts m)
  · exact absurd hf (kui f)
  · exact absurd hf (kae f)
  · exact absurd hf (kdp f)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kbinary m)
  · exact absurd hm (kets m)
  · exact absurd hf (kttb f)
  · exact absurd hf (kttb f)
  · exact absurd hf (ktti f)
  · exact absurd hf (ktti f)

/-- **`LitSees` on the F0 run**: its programs have no literals (`stF0_literals`), so no literal
lookup succeeds. -/
theorem litSeesF0 : LitSees stF0 iF0.prog := by
  intro g mf hmf k d lit hop h sees v hv
  have e : (loweredProgram stF0.optimized stF0.low).literals.val = [] := by
    first | rfl | decide | simp [loweredProgram, stF0]
  have hs : (BeamcProofs.Opt.Extracted.CoreToFullSsa.literalTable
      (loweredProgram stF0.optimized stF0.low)).size = 0 := by
    rw [BeamcProofs.Opt.Extracted.CoreToFullSsa.literalTable_size, e]; rfl
  have hn : (BeamcProofs.Opt.Extracted.CoreToFullSsa.literalTable
      (loweredProgram stF0.optimized stF0.low))[lit.val]? = none :=
    Array.getElem?_eq_none (by omega)
  simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink, hn] at hv
  cases hv

/-- **`ProgChecked` on the F0 run**, from the mirror (no `CertifiedRun`). -/
theorem progCheckedF0 :
    ProgChecked (archOf .LinuxX86_64) iF0.prog (certOf mirrorF0 (lowOf stF0)) (lowOf stF0)
      loweredLive stF0.mach.atom_table.val (fnsOf stF0) iF0.thunkOf iF0.unpack :=
  progChecked_of_run instanceOf_f0.vals mirrorF0 idsF0 sameLenF0 selHeaderF0 tailTargetsF0
    fnsSmallF0 hexpF0
    (BeamcProofs.Sim.MachEv.Prog.denseAt_none_of fun _ _ => rfl) litSeesF0

theorem checkedF0 (W : Type) :
    Checked W iF0.arch iF0.abi iF0.prog (certOf mirrorF0 (lowOf stF0)) (lowOf stF0) none loweredLive
      iF0.thunkOf iF0.unpack iF0.exportOf :=
  checked_of_prog loweredLive_eq progCheckedF0

/-! ## The program facts of `machSim_live_glc` -/

theorem inFrameF0 : ∀ g, RootsInFrame iF0.arch iF0.prog g := fun g =>
  WitnessStF0.rootsInFrameS (er := bootRetBV) (lits := noLiterals) g

theorem entryNoRowF0 : objRows iF0.arch objF0 bootRetBV.toNat = none := entryNoRow_f0

/-! ## The boot of `module_info/0` in the certificate -/

theorem hg1 : 1 < stF0.mach.functions.val.length := by decide

theorem fx1_f : (fxOf mirrorF0 1 hg1).f = fnB := by
  have h := (fxOf_spec mirrorF0 hg1).2.2.2.1
  rw [fns_eq] at h
  exact (Option.some.inj h).symm

theorem baseB : baseOf (lowOf stF0) fnB = 4 := by
  have row : (lowOf stF0).functions.val[1]? = some fnB := by rw [lowOf_functions, fns_eq]; rfl
  have h := (baseOf_spec idsF0 row).2
  change (fnB, _) ∈ [(fnA, 0), (fnB, 4), (fnC, 8)] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨h1, -⟩ | ⟨-, h⟩ | ⟨h1, -⟩
  · exact absurd (congrArg (fun f : ssa.SsaFunction => f.id.val) h1) (by decide)
  · exact h
  · exact absurd (congrArg (fun f : ssa.SsaFunction => f.id.val) h1) (by decide)

/-- The certificate of `module_info/0`. -/
noncomputable def fcR : FuncCert :=
  toFuncCert (fxOf mirrorF0 1 hg1).f (fxOf mirrorF0 1 hg1).f.mod_atom.val
    (baseOf (lowOf stF0) (fxOf mirrorF0 1 hg1).f) (entryOf (fxOf mirrorF0 1 hg1).f)
    (fxOf mirrorF0 1 hg1).rows

theorem hfcR : (certOf mirrorF0 (lowOf stF0)).funcs sR.func = some fcR :=
  certOf_at mirrorF0 (lowOf stF0) hg1

theorem fcR_point : (⟨fcR.modAtom, fcR.base⟩ : Point) = ⟨31, 4⟩ := by
  simp only [fcR, toFuncCert, fx1_f, baseB]
  rfl

theorem fcR_entry : fcR.entry = [] := by
  simp only [fcR, toFuncCert, fx1_f]
  rfl

theorem bootR (runtime : Runtime Bool) : BootOk iF0.arch iF0.abi iF0.prog runtime sR fcR processMI [] where
  count := by rw [fcR_entry]; rfl
  argsRepr _ _ _ _ hv := by simp at hv
  typed id x h := by
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand, FullSsa.Operand.read, fcR_entry] at h
  -- At boot the machine is no fetch ahead (`pending = []`).
  ahead := ⟨[], .done _, by
    show List.Forall₂ _ [] ((processMI.mailbox.messages).map (·.value) ++ [])
    exact List.Forall₂.nil⟩

/-! ## A related state at the runtime call of `module_info/0` -/

section path
open BeamcProofs.Sim.F0.WitnessStF0 (opsB)

/-- From `sR` to `CallRt Yield` (op 15 of function 1): `FrameEnter 8`, the reductions `Sub` (the
boot state has none left), the `Jcc Le` to the cold path, its `Label`, and `MovRR 7 15`. -/
theorem path_to_yield (runtime : Runtime Bool) : ∃ s5 : MachEv.State Bool,
    RelSeg (MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Bool) runtime) sR 5 [] s5 ∧
    s5.func = 1 ∧ s5.m.pc = 15 ∧ s5.outcome = .running := by
  obtain ⟨m1, post⟩ := Sim.F0.frameEnterTotal_x86 (WitnessStF0.frameFitsS (er := bootRetBV) (lits := noLiterals)) 1 sR.m
    (by decide)
  have pc1 : m1.pc = 1 := post.2.2.2.2.2.1
  have r14 : m1.regs 14 = 0 := by rw [post.2.1 14 (by decide)]; rfl
  let s1 : MachEv.State Bool := { sR with m := m1, entered := true }
  have st1 : MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Bool) runtime sR [] s1 :=
    .frameEnter rfl opR (by decide) (by decide) post
  let m2 := (m1.alu .Sub 14 (m1.regs 14) ((1#i32 : Std.I32).bv.signExtend 64)).adv
  have st2 : MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Bool) runtime s1 [] { s1 with m := m2 } :=
    .localOp rfl opsR (.aluRI (op := .Sub) (d := 14#u8) (imm := 1#i32) (by rw [pc1]; rfl) (by unfold IsGpr; decide))
      (HeapLimitKept.of_mem rfl)
  have pc2 : m2.pc = 2 := by simp [m2, MState.adv, pc1]
  let m3 := m2.goto 13
  have cond : m2.condition .Le = some true := by
    simp only [m2, MState.condition, MState.adv, MState.alu, MState.set, MState.setFlags, aluFlags,
      r14]
    decide
  have st3 : MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Bool) runtime { s1 with m := m2 } []
      { s1 with m := m3 } :=
    .localOp rfl opsR (.jccTaken (c := .Le) (l := 5#u32) (by rw [pc2]; rfl) cond rfl)
      (HeapLimitKept.of_mem rfl)
  let m4 := m3.adv
  have st4 : MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Bool) runtime { s1 with m := m3 } []
      { s1 with m := m4 } :=
    .localOp rfl opsR (.label (l := 5#u32) rfl) (HeapLimitKept.of_mem rfl)
  let m5 := (m4.set 7 (m4.regs 15)).adv
  have st5 : MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Bool) runtime { s1 with m := m4 } []
      { s1 with m := m5 } :=
    .localOp rfl opsR (.movRR (d := 7#u8) (s := 15#u8) rfl (by unfold IsGpr; decide) (by unfold IsGpr; decide))
      (HeapLimitKept.of_mem rfl)
  exact ⟨{ s1 with m := m5 }, .cons st1 (.cons st2 (.cons st3 (.cons st4 (.cons st5 (.nil _))))),
    rfl, rfl, rfl⟩

/-- Op 15 of function 1 is a collecting runtime call: `CallRt Yield`. -/
theorem callee15 : (iF0.tbl Bool).calleeAt iF0.prog 1 15 = some (.rt .Yield) := rfl

theorem yield_collects : ((iF0.tbl Bool).row (.rt .Yield)).collects = true := rfl

end path

/-! ## The hop -/

/-- **R10 (ii): the second hop of `f0:module_info()` on `iF0`, `GuardLC` on every related state.**
From the `MachBoot` state `sR` (`machBoot_r`), related to the source's initial state at
`⟨31, 4⟩`, the live hop of `machSim_live_glc`: every related state satisfies `GuardLC` over the
object's rows, and a related state that neither steps, ends nor is a permitted middle stop has a
stuck source. No `CertifiedRun`. Since #1947 the hop takes the runtime's `ArrivalsOk` on the F0
admission set (`machSim_live_glc`; the machine may be fetches ahead of the source). -/
theorem compose_hop_f0 (runtime : Runtime Bool)
    (applyFree : BeamcProofs.Sim.F0.F0ApplyFree runtime iF0.prog)
    (exportsFree : BeamcProofs.Sim.F0.ExportsApplyFree runtime loweredLive)
    (arrivals : runtime.ArrivalsOk iF0.prog.f0Adm) :
    ∃ hop : RankedSimulationRel
        (MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Bool) runtime)
        (MachEv.Ends iF0.arch iF0.abi iF0.prog (iF0.tbl Bool))
        (stepEdge (resumeStep (FullSsa.step runtime loweredLive)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime loweredLive)))),
      hop.related sR (State.initial ⟨31, 4⟩ processMI []) [] ∧
      (∀ {m s owed}, hop.related m s owed →
        GuardLC iF0.arch iF0.abi iF0.prog (iF0.tbl Bool) (objRows iF0.arch objF0) m) ∧
      (∀ {m s owed}, hop.related m s owed →
        (¬ ∃ trace m', MachEvStep iF0.arch iF0.abi iF0.prog (iF0.tbl Bool) runtime m trace m') →
        (¬ ∃ last final, MachEv.Ends iF0.arch iF0.abi iF0.prog (iF0.tbl Bool) m last final) →
        ¬ MidStop iF0.arch iF0.abi iF0.prog (iF0.tbl Bool) m →
        ∃ n trace s', Opt.FullPassSound.Segment (resumeStep (FullSsa.step runtime loweredLive))
          s n trace s' ∧ FullSsa.step runtime loweredLive s' = .stuck) ∧
      ∃ m s owed, hop.related m s owed ∧ m.outcome = .running ∧
        (iF0.tbl Bool).calleeAt iF0.prog m.func m.m.pc = some (.rt .Yield) ∧
        ((iF0.tbl Bool).row (.rt .Yield)).collects = true := by
  have safe : SafeFrom (FullSsa.step runtime loweredLive)
      (State.initial ⟨fcR.modAtom, fcR.base⟩ processMI []) := by
    rw [fcR_point]; exact safeLive runtime
  have h := machSim_live_glc (W := Bool) (runtime := runtime) instanceOf_f0
    (by rw [tbl_eq]; exact progOfImage_r Bool) rfl entryNoRowF0 ⟨_, loweredLive_eq⟩ applyFree exportsFree
    inFrameF0 (safepointOf_machStackRoots instanceOf_f0) _ (checkedF0 Bool) sR 1 fcR processMI []
    initR hfcR (bootR runtime) arrivals safe
  rw [fcR_point] at h
  obtain ⟨hop, h0, hg, hd⟩ := h
  obtain ⟨s5, path, hf, hpc, hrun⟩ := path_to_yield runtime
  obtain ⟨_, _, x5, owed5, -, rel5, -⟩ := hop.replay path h0
  exact ⟨hop, h0, hg, hd, s5, x5, owed5, rel5, hrun, by rw [hf, hpc]; exact callee15,
    yield_collects⟩

end BeamcProofs.Top.F0.ComposeHop

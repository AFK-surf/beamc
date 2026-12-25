import BeamcProofs.Top.LitSeesRun

/-!
# The linked literals and their addresses (`EnvSide`'s literal half; B3)

`litAddr st dataAddr n` is the address of literal `n` for the literals the selected program's code
takes the address of (`LeaLit`: some `LeaSym _ (Literal n)`, its kinds covered), `none` for every
other: a literal no code names has no symbol in the image. It is what `CutCtx.litAddr` is instantiated
with on the cut route.

From `LitSeesOfRun` (`litSees_of_spec`, any certified mode):
* `litAddr_isSome`: every such literal has an address;
* `litAddr_syms`: it is the word the image's `LeaSym` writes (`CutCtx.LinkOk.lit`);
* `litAddr_repr`: in every heap view that reads the constant area, the word there represents the
  literal's value in the program's link (`EnvSide.lit`).

**The kinds premise on the cut route.** `LeaLit` asks that the literal's kinds are covered
(`LitKindsCovered`: no external fun, no native record). On the strict route reason 69
(`literal_lea_ok`) checks it for every `LeaSym` (`litKinds_of_strict`). The cut route
(`certcheck_mach::check_function_cut`) today refuses every function that takes a literal's address
(`CUT_LITERAL_LEA`, 73), so there it holds only because there is no such `LeaSym`
(`litKinds_of_cut`, the one place that reads code 73). The change that lifts 73 must check
each literal's kinds in its place, as reason 69 does; without that check the premise is false for a
literal of an uncovered kind. `litAddr` is then `none` for that literal, so `LitFacts` still holds; what fails is
LITS-IN (`litAddr_isSome` asks for `LeaLit`) and `LitKindsX86`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.General

open BeamcCore.Opt BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top
open BeamcProofs.Top.LitValue (LitKindsCovered)

/-- The selected program's code takes the address of literal `n`, whose kinds are covered. -/
def LeaLit (st : Stages) (n : Std.U32) : Prop :=
  (∃ (g : Nat) (f : mach.PhysMachFunction) (k : Nat) (d : Std.U8),
    st.mach.functions.val[g]? = some f ∧ f.ops.val[k]? = some (.LeaSym d (.Literal n))) ∧
  LitKindsCovered (loweredProgram st.optimized st.low) n.val

open Classical in
/-- **The linked address of literal `n`**, `none` unless the code names it (`LeaLit`). -/
noncomputable def litAddr (st : Stages) (dataAddr : String → Option (BitVec 64)) (n : Nat) :
    Option (BitVec 64) :=
  if h : ∃ l : Std.U32, l.val = n ∧ LeaLit st l then
    dataAddr (Sim.symRefName st.mach (.Literal h.choose)) else none

theorem litAddr_of_lea {st : Stages} {dataAddr : String → Option (BitVec 64)} {n : Std.U32}
    (h : LeaLit st n) :
    litAddr st dataAddr n.val = dataAddr (Sim.symRefName st.mach (.Literal n)) := by
  have he : ∃ l : Std.U32, l.val = n.val ∧ LeaLit st l := ⟨n, rfl, h⟩
  unfold litAddr
  rw [dif_pos he]
  have hc : he.choose = n := UScalar.eq_of_val_eq he.choose_spec.1
  rw [hc]

/-- A literal with an address is one the code names, at its symbol's address. -/
theorem litAddr_some {st : Stages} {dataAddr : String → Option (BitVec 64)} {n : Std.U32}
    {a : BitVec 64} (h : litAddr st dataAddr n.val = some a) :
    LeaLit st n ∧ dataAddr (Sim.symRefName st.mach (.Literal n)) = some a := by
  by_cases he : ∃ l : Std.U32, l.val = n.val ∧ LeaLit st l
  · obtain ⟨l, hl, hs⟩ := he
    obtain rfl : l = n := UScalar.eq_of_val_eq hl
    exact ⟨hs, (litAddr_of_lea hs).symm.trans h⟩
  · unfold litAddr at h
    rw [dif_neg he] at h; cases h

/-- An index with an address is the value of a `U32` (that it is in the literal pool is not stated
here: `litAddr_some` gives the `LeaSym` that names it). -/
theorem litAddr_lt {st : Stages} {dataAddr : String → Option (BitVec 64)} {n : Nat}
    (h : (litAddr st dataAddr n).isSome = true) : ∃ l : Std.U32, l.val = n := by
  by_cases he : ∃ l : Std.U32, l.val = n ∧ LeaLit st l
  · exact ⟨he.choose, he.choose_spec.1⟩
  · unfold litAddr at h
    rw [dif_neg he] at h; cases h

/-- **Every literal the code names has an address.** -/
theorem litAddr_isSome {st : Stages} {dataAddr : String → Option (BitVec 64)} {literals : ConstArea}
    (run : LitSeesOfRun st dataAddr literals) {n : Std.U32} (h : LeaLit st n) :
    (litAddr st dataAddr n.val).isSome = true := by
  have h0 := h
  obtain ⟨⟨g, f, k, d, hf, hop⟩, kinds⟩ := h
  obtain ⟨a, ha, -⟩ := run g f hf k d n hop kinds
  rw [litAddr_of_lea h0, ha]; rfl

/-- **The address is the word `LeaSym` writes** in the image's program (`CutCtx.LinkOk.lit`). -/
theorem litAddr_syms {st : Stages} {img : Image} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {addrs} {bootRet : BitVec 64} {literals : ConstArea}
    {bifOfKey : Nat → Option (Nat × Nat × Nat)} {dataAddr : String → Option (BitVec 64)}
    {n : Std.U32} {a : BitVec 64} (h : litAddr st dataAddr n.val = some a) (g : Nat) :
    ((instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.consts g).syms
      (.Literal n) = a := by
  simp [instX86, x86ConstsOf, x86SymAddrD, (litAddr_some h).2]

/-- **The word at a literal's address represents its value** (as the lowered program's link gives
it), in every heap view that reads the constant area. -/
theorem litAddr_repr {st : Stages} {dataAddr : String → Option (BitVec 64)} {literals : ConstArea}
    (run : LitSeesOfRun st dataAddr literals) {n : Std.U32} {a : BitVec 64}
    (h : litAddr st dataAddr n.val = some a) {hv : HeapView}
    (sees : hv.Sees literals) {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {v : FullVal}
    (val : (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink
      (loweredProgram st.optimized st.low) t).literal n.val = some v) : FullRepr hv a v := by
  obtain ⟨⟨⟨g, f, k, d, hf, hop⟩, kinds⟩, hd⟩ := litAddr_some h
  obtain ⟨a', ha', repr⟩ := run g f hf k d n hop kinds
  rw [hd] at ha'
  cases ha'
  refine repr hv sees v ?_
  simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink] at val
  cases e : (BeamcProofs.Opt.Extracted.CoreToFullSsa.literalTable
      (loweredProgram st.optimized st.low))[n.val]? with
  | none => rw [e] at val; cases val
  | some o => rw [e] at val; simp at val; rw [val]

/-- **LIT-NONIMM of a run**: the linked address of every literal the code names, its kinds covered, is a list or
boxed pointer. `LitSees.litAt_of_spec` gives it with `LitSeesOfRun`. -/
def LitPtrOfRun (st : Stages) (dataAddr : String → Option (BitVec 64)) : Prop :=
  ∀ (n : Std.U32) (a : BitVec 64), LeaLit st n →
    dataAddr (Sim.symRefName st.mach (.Literal n)) = some a → a &&& 3#64 ≠ 3#64

/-- **A literal's address is no immediate** (`CutCtx.LitFacts.ptr`). -/
theorem litAddr_ptr {st : Stages} {dataAddr : String → Option (BitVec 64)} (run : LitPtrOfRun st dataAddr)
    {n : Std.U32} {a : BitVec 64} (h : litAddr st dataAddr n.val = some a) : a &&& 3#64 ≠ 3#64 :=
  run n a (litAddr_some h).1 (litAddr_some h).2

end BeamcProofs.Top.General

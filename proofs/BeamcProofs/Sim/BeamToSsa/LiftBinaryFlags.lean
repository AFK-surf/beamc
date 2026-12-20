import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftBinaryEvalAgree
import BeamcProofs.Frontend.DecodeInstructions
import BeamcCore.Lift.Funs
import BeamcProofs.Opt.Extracted.CoreToFullSsaLiterals
import BeamcProofs.Lift.AtomTable

/-! Binary flag words: the lifter's `bs_flags` and the source decoder's `bitsFlags` give the same
byte order and signedness.

An immediate flag word (`Unsigned`) and the empty list (`Nil`) are proved here. A literal flag
list (`LiteralRef`, `bs_flags_literal`): the lifter's `bs_flags` reads the whole list, failing
closed on anything but a proper list of at most 63 known flag atoms (#1317), so a list it accepts is
the source's list of the same flags, read through the program's literal link. -/

set_option maxHeartbeats 400000

namespace BeamcProofs.Sim.BeamToSsa.LiftBinaryFlags

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open Spec
open BeamcProofs.Opt.Extracted
open BeamcProofs.Frontend
open private bitsFlags from BeamcProofs.Frontend.DecodeInstructions

/-- An immediate flag word: the source accepts only the bits `22` (little 2, signed 4,
native 16), so the lifter's `u32` cast keeps the word and both read the same bits. -/
theorem bs_flags_unsigned (self : FnLift) (input : LiftInput) (ctx : Context) (at' : Usize) {v : U64}
    {endian : Endian} {signed : Bool}
    (decoded : bitsFlags ctx (.Unsigned v) = some (endian, signed)) :
    ∃ w : U32, FnLift.bs_flags self input (.Unsigned v) at' = ok (.Ok w) ∧
      CoreToFullSsa.flagEndian w = endian ∧ w.val.testBit 2 = signed := by
  have unfolded : bitsFlags ctx (.Unsigned v) =
      if v.val &&& 22 = v.val then
        some (if v.val.testBit 1 || v.val.testBit 4 then .little else .big, v.val.testBit 2)
      else none := by
    unfold bitsFlags; rfl
  rw [unfolded] at decoded
  by_cases masked : v.val &&& 22 = v.val
  · rw [if_pos masked] at decoded
    simp only [Option.some.injEq, Prod.mk.injEq] at decoded
    obtain ⟨rfl, rfl⟩ := decoded
    have small : v.val < 2 ^ 32 := by
      have : v.val ≤ 22 := by
        rw [← masked]
        exact Nat.and_le_right
      omega
    have cast : (UScalar.cast .U32 v : U32).val = v.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using small)
    have fits : ¬ v > 4294967295#u64 := by
      intro big
      have : v.val > 4294967295 := big
      omega
    refine ⟨UScalar.cast .U32 v, ?_, ?_, ?_⟩
    · simp only [FnLift.bs_flags, fits, ite_false, lift, bind_ok]
    · rw [LiftBinaryEvalAgree.flagEndian_eq, cast]
    · rw [cast]
  · rw [if_neg masked] at decoded
    cases decoded

/-- The empty flag list: big-endian, unsigned on both sides. -/
theorem bs_flags_nil (self : FnLift) (input : LiftInput) (ctx : Context) (at' : Usize) {endian : Endian}
    {signed : Bool} (decoded : bitsFlags ctx .Nil = some (endian, signed)) :
    ∃ w : U32, FnLift.bs_flags self input .Nil at' = ok (.Ok w) ∧
      CoreToFullSsa.flagEndian w = endian ∧ w.val.testBit 2 = signed := by
  have unfolded : bitsFlags ctx .Nil = some (.big, false) := by
    unfold bitsFlags; rfl
  rw [unfolded] at decoded
  simp only [Option.some.injEq, Prod.mk.injEq] at decoded
  obtain ⟨rfl, rfl⟩ := decoded
  exact ⟨0#u32, rfl, rfl, rfl⟩

/-! ## A literal flag list (`BSM-LITERAL-FLAGS`) -/

open private bitsFlags.go from BeamcProofs.Frontend.DecodeInstructions

/-- A node of the lifter's pool, read through `lit`. -/
private theorem lit_at {self : FnLift} {input : LiftInput} {k : U32} {node : ssa.LitNode}
    (h : input.lits.val[k.val]? = some node) : FnLift.lit self input k = ok node := by
  have fits : (UScalar.cast .Usize k).val < input.lits.val.length := by
    rw [BeamcProofs.Ssa.cast_usize]; exact (List.getElem?_eq_some_iff.mp h).1
  have inSlice : UScalar.cast .Usize k < Slice.len input.lits := by simpa using fits
  have lookup : FnLift.lit self input k = ok input.lits.val[(UScalar.cast .Usize k).val] := by
    simp only [FnLift.lit, lift, bind_ok, inSlice, ite_true, Slice.index_usize,
      Slice.getElem?_Usize_eq, List.getElem?_eq_getElem fits]
    rfl
  rw [lookup]
  have e : input.lits.val[(UScalar.cast .Usize k).val]? = some node := by
    rw [BeamcProofs.Ssa.cast_usize]; exact h
  exact congrArg ok (Option.some.inj ((List.getElem?_eq_getElem fits).symm.trans e))

/-- The flag bits `literal_flag` gives an atom of each spelling, in its order of tests. -/
def flagWord (nm : String) : Option Nat :=
  if nm = "little" then some 2 else
  if nm = "signed" then some 4 else
  if nm = "native" then some 16 else
  if nm = "big" then some 0 else
  if nm = "unsigned" then some 0 else none

private theorem str_test {t u : Str} {nm word : String} (tv : t.val = beamc_core.utf8Bytes nm)
    (uv : u.val = beamc_core.utf8Bytes word) :
    Str.Insts.CoreCmpPartialEqStr.eq t u = ok (decide (nm = word)) := by
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, tv, uv]
  congr 1
  by_cases h : nm = word
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    exact fun same => h (BeamcProofs.Lift.AtomTable.utf8Bytes_inj same)

private theorem bytes_little : (toStr "little").val = beamc_core.utf8Bytes "little" := by
  first | rfl | decide +kernel
private theorem bytes_signed : (toStr "signed").val = beamc_core.utf8Bytes "signed" := by
  first | rfl | decide +kernel
private theorem bytes_native : (toStr "native").val = beamc_core.utf8Bytes "native" := by
  first | rfl | decide +kernel
private theorem bytes_big : (toStr "big").val = beamc_core.utf8Bytes "big" := by
  first | rfl | decide +kernel
private theorem bytes_unsigned : (toStr "unsigned").val = beamc_core.utf8Bytes "unsigned" := by
  first | rfl | decide +kernel

/-- `literal_flag` on an atom node: the flag bits of its nm. -/
theorem literal_flag_atom {self : FnLift} {input : LiftInput} {node g : U32} {nm : String}
    (atNode : input.lits.val[node.val]? = some (.Atom g)) (named : input.atoms.val[g.val]? = some nm)
    {o : Option U32} (run : FnLift.literal_flag self input node = ok o) :
    o.map (·.val) = flagWord nm := by
  unfold FnLift.literal_flag FnLift.lit_atom_name at run
  rw [lit_at atNode, bind_ok] at run
  simp only [lift, bind_ok] at run
  obtain ⟨t, strAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨str, sAt, deref⟩ := (bind_eq_ok _ _ _).mp strAt
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ sAt
  have nameIs : input.atoms.val[(UScalar.cast .Usize g).val] = nm := by
    have e : input.atoms.val[(UScalar.cast .Usize g).val]? = some nm := by
      rw [BeamcProofs.Ssa.cast_usize]; exact named
    rw [List.getElem?_eq_getElem inside] at e
    exact Option.some.inj e
  rw [nameIs] at deref
  have tVal : t.val = beamc_core.utf8Bytes nm := by
    unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at deref
    split at deref
    · obtain rfl := (Result.ok_injective deref).symm
      rw [Slice.from_val]
    · simp at deref
  rw [str_test tVal bytes_little, bind_ok] at run
  unfold flagWord
  by_cases h1 : nm = "little"
  · simp only [h1, decide_true, ite_true] at run ⊢
    rw [← Result.ok_injective run]; unfold BeamcCore.Lift.ssa.BS_FLAG_LITTLE; rfl
  simp only [h1, decide_false, Bool.false_eq_true, ite_false] at run ⊢
  rw [str_test tVal bytes_signed, bind_ok] at run
  by_cases h2 : nm = "signed"
  · simp only [h2, decide_true, ite_true] at run ⊢
    rw [← Result.ok_injective run]; unfold ssa.BS_FLAG_SIGNED; rfl
  simp only [h2, decide_false, Bool.false_eq_true, ite_false] at run ⊢
  rw [str_test tVal bytes_native, bind_ok] at run
  by_cases h3 : nm = "native"
  · simp only [h3, decide_true, ite_true] at run ⊢
    rw [← Result.ok_injective run]; unfold BeamcCore.Lift.ssa.BS_FLAG_NATIVE; rfl
  simp only [h3, decide_false, Bool.false_eq_true, ite_false] at run ⊢
  rw [str_test tVal bytes_big, bind_ok] at run
  by_cases h4 : nm = "big"
  · simp only [h4, decide_true, ite_true] at run ⊢
    rw [← Result.ok_injective run]; rfl
  simp only [h4, decide_false, Bool.false_eq_true, ite_false] at run ⊢
  rw [str_test tVal bytes_unsigned, bind_ok] at run
  by_cases h5 : nm = "unsigned"
  · simp only [h5, decide_true, ite_true] at run ⊢
    rw [← Result.ok_injective run]; rfl
  simp only [h5, decide_false, Bool.false_eq_true, ite_false] at run ⊢
  rw [← Result.ok_injective run]; rfl

/-- The source decoder's step over one list element: the element is a flag atom, and its flag
sets the byte order (`little`, `native`) or the signedness (`signed`). -/
private theorem bits_2 : (Nat.testBit 2 1 || Nat.testBit 2 4) = true ∧ Nat.testBit 2 2 = false := by decide
private theorem bits_4 : (Nat.testBit 4 1 || Nat.testBit 4 4) = false ∧ Nat.testBit 4 2 = true := by decide
private theorem bits_16 : (Nat.testBit 16 1 || Nat.testBit 16 4) = true ∧ Nat.testBit 16 2 = false := by decide
private theorem bits_0 : (Nat.testBit 0 1 || Nat.testBit 0 4) = false ∧ Nat.testBit 0 2 = false := by decide

private theorem go_cons {ctx : Context} {head rest : FullVal} {endian : Endian} {signed : Bool}
    (decoded : bitsFlags.go ctx (.cons head rest) = some (endian, signed)) :
    ∃ a nm endian' signed' b, head = .atom a ∧ ctx.link.names[a]? = some nm ∧
      bitsFlags.go ctx rest = some (endian', signed') ∧ flagWord nm = some b ∧
      endian = (if b.testBit 1 || b.testBit 4 then .little else endian') ∧
      signed = (signed' || b.testBit 2) := by
  cases head with
  | atom a =>
    simp only [bitsFlags.go] at decoded
    cases hr : bitsFlags.go ctx rest with
    | none => simp [hr] at decoded
    | some r =>
      obtain ⟨endian', signed'⟩ := r
      simp only [hr, Option.bind_eq_bind, Option.bind_some] at decoded
      cases hn : ctx.link.names[a]? with
      | none => simp [hn] at decoded
      | some nm =>
        rw [hn] at decoded
        refine ⟨a, nm, endian', signed', ?_⟩
        unfold flagWord
        by_cases h1 : nm = "little"
        · subst h1
          simp only [Option.some.injEq, Prod.mk.injEq] at decoded
          obtain ⟨rfl, rfl⟩ := decoded
          exact ⟨2, rfl, hn, rfl, by simp, by simp [bits_2.1], by simp [bits_2.2]⟩
        by_cases h2 : nm = "signed"
        · subst h2
          simp only [Option.some.injEq, Prod.mk.injEq] at decoded
          obtain ⟨rfl, rfl⟩ := decoded
          exact ⟨4, rfl, hn, rfl, by simp, by simp [bits_4.1], by simp [bits_4.2]⟩
        by_cases h3 : nm = "native"
        · subst h3
          simp only [Option.some.injEq, Prod.mk.injEq] at decoded
          obtain ⟨rfl, rfl⟩ := decoded
          exact ⟨16, rfl, hn, rfl, by simp, by simp [bits_16.1], by simp [bits_16.2]⟩
        by_cases h4 : nm = "big"
        · subst h4
          simp only [Option.some.injEq, Prod.mk.injEq] at decoded
          obtain ⟨rfl, rfl⟩ := decoded
          exact ⟨0, rfl, hn, rfl, by simp, by simp, by simp⟩
        by_cases h5 : nm = "unsigned"
        · subst h5
          simp only [Option.some.injEq, Prod.mk.injEq] at decoded
          obtain ⟨rfl, rfl⟩ := decoded
          exact ⟨0, rfl, hn, rfl, by simp, by simp, by simp⟩
        exfalso
        split at decoded <;> simp_all
  | _ => simp [bitsFlags.go] at decoded

/-- `bs_flags`'s loop from a node the guard has not run out at, with no list read to the end yet. -/
private theorem loop_stopped {self : FnLift} {input : LiftInput} {flags cur : U32} {guard : I32}
    {closed : Bool} (stop : ¬ guard < 64#i32) :
    FnLift.bs_flags_loop self input.atoms input.extra input.m input.mc input.lits flags cur guard closed =
      ok (flags, closed) := by
  unfold FnLift.bs_flags_loop
  rw [loop]
  simp only [FnLift.bs_flags_loop.body, stop, ite_false, bind_ok]

private theorem stop_64 : ¬ (64#i32 : I32) < 64#i32 := by decide

private theorem or_bit {x y : U32} (k : Nat) : (x ||| y).val.testBit k = (x.val.testBit k || y.val.testBit k) := by
  rw [UScalar.val_or, Nat.testBit_or]

/-- **The list walk.** From a node whose linked value is a flag list the source decodes, a run of the
loop that closes the list or-s into `flags` exactly the byte-order and signedness bits the source
reads. -/
private theorem flags_loop {self : FnLift} {input : LiftInput} {core : ssa.SsaProgram} {ctx : Context}
    (names : ctx.link.names = input.atoms.val)
    (pool : ∀ (k : Nat) (node : ssa.LitNode), input.lits.val[k]? = some node → core.literals.val[k]? = some node) :
    ∀ (m : Nat) (guard : I32) (flags cur w : U32) (v : FullVal) (endian : Endian) (signed : Bool),
      (64 - guard.val).toNat = m →
      cur.val < input.lits.val.length →
      (CoreToFullSsa.programLink (funIndex := none) core).literal cur.val = some v →
      bitsFlags.go ctx v = some (endian, signed) →
      FnLift.bs_flags_loop self input.atoms input.extra input.m input.mc input.lits flags cur guard false =
        ok (w, true) →
      (w.val.testBit 1 || w.val.testBit 4) =
          (flags.val.testBit 1 || flags.val.testBit 4 || decide (endian = .little)) ∧
        w.val.testBit 2 = (flags.val.testBit 2 || signed) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro guard flags cur w v endian signed measure inside linked decoded run
  by_cases going : guard < 64#i32
  swap
  · rw [loop_stopped going] at run
    cases (Prod.mk.inj (Result.ok_injective run)).2
  have run' := run
  unfold FnLift.bs_flags_loop at run'
  rw [loop] at run'
  obtain ⟨step, body, run'⟩ := (bind_eq_ok _ _ _).mp run'
  simp only [FnLift.bs_flags_loop.body, going, ite_true] at body
  obtain ⟨guard1, added, body⟩ := (bind_eq_ok _ _ _).mp body
  have guard1Val : guard1.val = guard.val + 1 := by
    have spec := IScalar.add_equiv guard 1#i32
    rw [added] at spec
    simp at spec
    omega
  have goingVal : guard.val < 64 := by
    have := going
    simpa [IScalar.lt_equiv] using this
  obtain ⟨o, cons, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨node, atNode⟩ : ∃ node, input.lits.val[cur.val]? = some node :=
    ⟨_, List.getElem?_eq_getElem inside⟩
  unfold FnLift.literal_cons at cons
  rw [lit_at atNode, bind_ok] at cons
  obtain ⟨pre, size, agree, slot⟩ := CoreToFullSsa.programLink_literal_slot (pool _ _ atNode)
  rw [linked] at slot
  -- a stopped walk returns `closed = false` at its next turn
  have stops : ∀ (f c : U32) (cl : Bool), step = .cont (f, c, 64#i32, cl) → cl = true ∧ w = f := by
    intro f c cl isStep
    rw [isStep] at run'
    have again : FnLift.bs_flags_loop self input.atoms input.extra input.m input.mc input.lits f c 64#i32 cl =
        ok (w, true) := by
      unfold FnLift.bs_flags_loop
      exact run'
    rw [loop_stopped stop_64] at again
    obtain ⟨hw, hc⟩ := Prod.mk.inj (Result.ok_injective again)
    exact ⟨hc, hw.symm⟩
  cases node
  case Cons head tail =>
    cases Result.ok_injective cons
    simp only at body
    obtain ⟨o1, flagRun, body⟩ := (bind_eq_ok _ _ _).mp body
    cases hh : pre[head.val]?.join with
    | none => simp [CoreToFullSsa.literalNodeSpec, hh] at slot
    | some hv =>
    cases ht : pre[tail.val]?.join with
    | none => simp [CoreToFullSsa.literalNodeSpec, hh, ht] at slot
    | some tv =>
    simp [CoreToFullSsa.literalNodeSpec, hh, ht] at slot
    subst slot
    have headBelow : head.val < cur.val := by
      rw [← size]
      by_contra out
      simp [Array.getElem?_eq_none (by omega : pre.size ≤ head.val)] at hh
    have tailBelow : tail.val < cur.val := by
      rw [← size]
      by_contra out
      simp [Array.getElem?_eq_none (by omega : pre.size ≤ tail.val)] at ht
    have headLinked : (CoreToFullSsa.programLink (funIndex := none) core).literal head.val = some hv := by
      rw [← agree head.val headBelow, hh]
    have tailLinked : (CoreToFullSsa.programLink (funIndex := none) core).literal tail.val = some tv := by
      rw [← agree tail.val tailBelow, ht]
    obtain ⟨a, nm, endian', signed', b, rfl, named, restDecoded, word, endianIs, signedIs⟩ :=
      go_cons decoded
    -- the head node is the atom `a`
    obtain ⟨headNode, atHead⟩ : ∃ n, input.lits.val[head.val]? = some n :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨preH, -, -, slotH⟩ := CoreToFullSsa.programLink_literal_slot (pool _ _ atHead)
    rw [headLinked] at slotH
    obtain ⟨g, rfl, gVal⟩ : ∃ g, headNode = .Atom g ∧ g.val = a := by
      cases headNode with
      | Atom g =>
        simp only [CoreToFullSsa.literalNodeSpec, Option.pure_def, Option.some.injEq,
          FullVal.atom.injEq] at slotH
        exact ⟨g, rfl, slotH.symm⟩
      | _ =>
        exfalso
        have h := slotH.symm
        simp only [CoreToFullSsa.literalNodeSpec] at h
        try split at h
        all_goals simp [Option.bind_eq_some_iff] at h
    have atomNamed : input.atoms.val[g.val]? = some nm := by rw [gVal, ← names]; exact named
    have flagIs := literal_flag_atom atHead atomNamed flagRun
    rw [word] at flagIs
    cases o1 with
    | none => cases flagIs
    | some flag =>
      simp only [Option.map_some, Option.some.injEq] at flagIs
      simp only [lift, bind_ok] at body
      have stepIs := Result.ok_injective body
      subst stepIs
      have rest : FnLift.bs_flags_loop self input.atoms input.extra input.m input.mc input.lits
          (flags ||| flag) tail guard1 false = ok (w, true) := by
        unfold FnLift.bs_flags_loop
        exact run'
      have smaller : (64 - guard1.val).toNat < m := by rw [← measure, guard1Val]; omega
      obtain ⟨endianBits, signedBits⟩ :=
        ih _ smaller guard1 (flags ||| flag) tail w tv endian' signed' rfl (by omega) tailLinked
          restDecoded rest
      rw [or_bit, or_bit, flagIs] at endianBits
      rw [or_bit, flagIs] at signedBits
      refine ⟨?_, ?_⟩
      · rw [endianBits, endianIs]
        cases b.testBit 1 <;> cases b.testBit 4 <;> cases flags.val.testBit 1 <;>
          cases flags.val.testBit 4 <;> simp
      · rw [signedBits, signedIs]
        cases b.testBit 2 <;> cases flags.val.testBit 2 <;> cases signed' <;> simp
  case Nil =>
    cases Result.ok_injective cons
    simp only at body
    obtain ⟨closed1, nilRun, body⟩ := (bind_eq_ok _ _ _).mp body
    unfold FnLift.literal_is_nil at nilRun
    rw [lit_at atNode, bind_ok] at nilRun
    obtain rfl := (Result.ok_injective nilRun).symm
    obtain ⟨-, rfl⟩ := stops _ _ _ (Result.ok_injective body).symm
    simp [CoreToFullSsa.literalNodeSpec] at slot
    subst slot
    simp only [bitsFlags.go, Option.some.injEq, Prod.mk.injEq] at decoded
    obtain ⟨rfl, rfl⟩ := decoded
    simp
  all_goals
    cases Result.ok_injective cons
    simp only at body
    obtain ⟨closed1, nilRun, body⟩ := (bind_eq_ok _ _ _).mp body
    unfold FnLift.literal_is_nil at nilRun
    rw [lit_at atNode, bind_ok] at nilRun
    obtain rfl := (Result.ok_injective nilRun).symm
    exact absurd (stops _ _ _ (Result.ok_injective body).symm).1 (by decide)

/-- **A literal flag list** (`BSM-LITERAL-FLAGS`): when the lifter's pool agrees with the program's
below its length, holds the module literal's root, and names the atoms the linkage names, the flag
word `bs_flags` reads from a literal list gives the source decoder's byte order and signedness. -/
theorem bs_flags_literal {self : FnLift} {input : LiftInput} {core : ssa.SsaProgram} {ctx : Context}
    {at' : Usize} {i : U32} {endian : Endian} {signed : Bool} {w : U32}
    (names : ctx.link.names = input.atoms.val)
    (pool : ∀ (k : Nat) (node : ssa.LitNode), input.lits.val[k]? = some node → core.literals.val[k]? = some node)
    (rootInside : ∀ root, FnLift.lit_root self input i = ok root → root.val < input.lits.val.length)
    (linked : ∀ (id : U32) (v : FullVal), input.mc.lit_map.val[i.val]? = some id →
      ctx.literals[i.val]? = some (some v) →
      (CoreToFullSsa.programLink (funIndex := none) core).literal id.val = some v)
    (decoded : bitsFlags ctx (.LiteralRef i) = some (endian, signed))
    (run : FnLift.bs_flags self input (.LiteralRef i) at' = ok (.Ok w)) :
    CoreToFullSsa.flagEndian w = endian ∧ w.val.testBit 2 = signed := by
  simp only [FnLift.bs_flags] at run
  obtain ⟨root, rootRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨flags, closed⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases closed with
  | false =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  | true =>
  obtain rfl := Aeneas.Std.core.result.Result.Ok.inj (Result.ok_injective run)
  have mapped : input.mc.lit_map.val[i.val]? = some root := by
    have rootRun' := rootRun
    simp only [FnLift.lit_root, lift, bind_ok] at rootRun'
    obtain ⟨inside, rootAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ rootRun'
    rw [← BeamcProofs.Ssa.cast_usize i, List.getElem?_eq_getElem inside, rootAt]
  rw [show bitsFlags ctx (.LiteralRef i) = (ctx.literals[i.val]?.join).bind (bitsFlags.go ctx) from rfl]
    at decoded
  cases resolved : ctx.literals[i.val]? with
  | none =>
    rw [resolved] at decoded
    change (none : Option (Endian × Bool)) = some (endian, signed) at decoded
    cases decoded
  | some entry =>
  cases entry with
  | none =>
    rw [resolved] at decoded
    change (none : Option (Endian × Bool)) = some (endian, signed) at decoded
    cases decoded
  | some v =>
  rw [resolved] at decoded
  change bitsFlags.go ctx v = some (endian, signed) at decoded
  obtain ⟨endianBits, signedBits⟩ :=
    flags_loop names pool _ 0#i32 0#u32 root flags v endian signed rfl (rootInside root rootRun)
      (linked root v mapped resolved) decoded loopRun
  have zeroBits : ∀ k, (0#u32 : U32).val.testBit k = false := by intro k; simp
  rw [zeroBits, zeroBits, Bool.false_or, Bool.false_or] at endianBits
  rw [zeroBits, Bool.false_or] at signedBits
  refine ⟨?_, signedBits⟩
  rw [LiftBinaryEvalAgree.flagEndian_eq, endianBits]
  cases endian <;> simp

end BeamcProofs.Sim.BeamToSsa.LiftBinaryFlags

import BeamcProofs.Opt.Extracted.UnrollEmission
import BeamcProofs.Opt.Extracted.MergeBlocks
import BeamcProofs.Opt.Extracted.Spec

namespace BeamcProofs.Opt.Extracted.UnrollCounted

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open UnrollEmission

abbrev Candidates := alloc.vec.Vec opt.spec.Counted

private theorem readRow {α : Type} {v : alloc.vec.Vec α} {k : Usize} {x : α}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v k = ok x) :
    v.val[k.val]? = some x := by
  obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ read
  exact List.getElem?_eq_getElem inside

/-- Discovery always checks the original function. The bitstring recognizer
is reached only after the integer recognizer rejects the same loop. -/
inductive Candidate (f : ssa.SsaFunction) (defs : alloc.vec.Vec opt.cfg.DefSite)
    (body : opt.util.BitSet) (header : Usize) : opt.spec.Counted → Prop where
  | integer {c} : opt.spec.counted_loop f defs.deref body header = ok (some c) →
      Candidate f defs body header c
  | bitstring {c} : opt.spec.counted_loop f defs.deref body header = ok none →
      opt.spec.bs_loop f defs.deref body header = ok (some c) →
      Candidate f defs body header c

/-- Each accepted candidate comes from a non-entry header and the body at
the same index in the natural-loop table. -/
structure Discovered (f : ssa.SsaFunction) (loops : opt.cfg.Loops)
    (defs : alloc.vec.Vec opt.cfg.DefSite) (c : opt.spec.Counted) where
  index : Usize
  headerId : U32
  header : Usize
  body : opt.util.BitSet
  headerRow : loops.headers.val[index.val]? = some headerId
  bodyRow : loops.bodies.val[index.val]? = some body
  cast : UScalar.cast .Usize headerId = header
  nonEntry : header ≠ 0#usize
  eligible : Candidate f defs body header c

private theorem discovery {f : ssa.SsaFunction} {loops : opt.cfg.Loops}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {found : Candidates}
    (scan : opt.spec.unroll_counted_loop0 f loops defs (alloc.vec.Vec.new _) 0#usize =
      ok found) : ∀ c ∈ found.val, Nonempty (Discovered f loops defs c) := by
  unfold opt.spec.unroll_counted_loop0 at scan
  refine loop_partial _ (fun (v, _) => ∀ c ∈ v.val, Nonempty (Discovered f loops defs c))
    (fun v => ∀ c ∈ v.val, Nonempty (Discovered f loops defs c)) ?_ _ ?_ _ scan
  · rintro ⟨previous, k⟩ prior
    constructor
    · intro stopped exit
      simp only [opt.spec.unroll_counted_loop0.body] at exit
      split at exit
      · obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
        obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
        obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
        obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
        have impossible := Result.ok_injective exit
        cases impossible
      · cases Result.ok_injective exit
        exact prior
    · rintro ⟨updated, next⟩ advance
      simp only [opt.spec.unroll_counted_loop0.body] at advance
      split at advance
      · obtain ⟨id, headerRow, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨h, cast, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨v, scanned, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
        cases Result.ok_injective advance
        split at scanned
        · rename_i nonzero
          obtain ⟨body, bodyRow, scanned⟩ := (bind_eq_ok _ _ _).mp scanned
          obtain ⟨detected, integer, scanned⟩ := (bind_eq_ok _ _ _).mp scanned
          have append {c : opt.spec.Counted} (eligible : Candidate f defs body h c)
              (pushed : alloc.vec.Vec.push previous c = ok updated) :
              ∀ x ∈ updated.val, Nonempty (Discovered f loops defs x) := by
            intro x member
            rw [push_ok _ _ _ pushed, List.mem_append, List.mem_singleton] at member
            rcases member with earlier | rfl
            · exact prior x earlier
            · exact ⟨⟨k, id, h, body, readRow headerRow, readRow bodyRow,
                Result.ok_injective (by simpa only [lift] using cast), by simpa using nonzero, eligible⟩⟩
          cases detected with
          | some c =>
            exact append (.integer integer) scanned
          | none =>
            obtain ⟨detected, bits, scanned⟩ := (bind_eq_ok _ _ _).mp scanned
            cases detected with
            | some c => exact append (.bitstring integer bits) scanned
            | none =>
              cases Result.ok_injective scanned
              exact prior
        · cases Result.ok_injective scanned
          exact prior
      · cases Result.ok_injective advance
  · simp

/-- Successful application consumes the discovered rows in order and
passes the updated function to the next actual unroll_one call. -/
inductive Applied (found : Candidates) (start : ssa.SsaFunction) :
    Usize → ssa.SsaFunction → Prop where
  | initial : Applied found start 0#usize start
  | next {i j before after c} :
      Applied found start i before →
      found.val[i.val]? = some c →
      opt.spec.unroll_one before c = ok after →
      i + 1#usize = ok j →
      Applied found start j after

private theorem applications {found : Candidates} {start finish : ssa.SsaFunction}
    (run : opt.spec.unroll_counted_loop1 start found 0#usize = ok finish) :
    Applied found start found.len finish := by
  unfold opt.spec.unroll_counted_loop1 at run
  refine loop_partial _ (fun (f, k) => k ≤ found.len ∧ Applied found start k f)
    (fun f => Applied found start found.len f) ?_ _ ⟨by scalar_tac, .initial⟩ _ run
  rintro ⟨f, k⟩ ⟨bound, prior⟩
  constructor
  · intro result stopped
    simp only [opt.spec.unroll_counted_loop1.body] at stopped
    split at stopped
    · obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
      obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
      obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
      have impossible := Result.ok_injective stopped
      cases impossible
    · rename_i atEnd
      have indexEq : k = found.len := le_antisymm bound (le_of_not_gt atEnd)
      cases Result.ok_injective stopped
      simpa only [indexEq] using prior
  · rintro ⟨updated, next⟩ advanced
    simp only [opt.spec.unroll_counted_loop1.body] at advanced
    split at advanced
    · rename_i inside
      obtain ⟨c, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨f', unrolled, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨k', increment, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      have nextIndex := add1_ok _ _ increment
      exact ⟨by scalar_tac, prior.next (readRow read) unrolled increment⟩
    · cases Result.ok_injective advanced

structure Production (before after : ssa.SsaFunction) (count : U32) where
  graph : opt.cfg.Cfg
  loops : opt.cfg.Loops
  defs : alloc.vec.Vec opt.cfg.DefSite
  found : Candidates
  cfg : opt.cfg.build before = ok graph
  natural : opt.cfg.natural_loops before graph = ok loops
  sites : opt.cfg.def_sites before = ok defs
  scan : opt.spec.unroll_counted_loop0 before loops defs (alloc.vec.Vec.new _) 0#usize = ok found
  discovered : ∀ c ∈ found.val, Nonempty (Discovered before loops defs c)
  applied : Applied found before found.len after
  countCast : UScalar.cast .U32 found.len = count

theorem production {before after : ssa.SsaFunction} {count : U32}
    (run : opt.spec.unroll_counted before = ok (count, after)) :
    Nonempty (Production before after count) := by
  unfold opt.spec.unroll_counted at run
  obtain ⟨graph, cfg, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨loops, natural, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨defs, sites, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨found, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨updated, applied, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨n, countCast, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact ⟨⟨graph, loops, defs, found, cfg, natural, sites, scanned, discovery scanned,
    applications applied, Result.ok_injective (by simpa only [lift] using countCast)⟩⟩

/-- The constants emitted by the production offset loop associate every
new counter operand with its exact cumulative step from the group start. -/
inductive Offsets (amount : I64) :
    Int → List ssa.ValId → List ssa.SsaInstr → Prop where
  | nil : Offsets amount 1 [] []
  | append {i ids code dst payload} :
      Offsets amount i ids code →
      payload.val = i * amount.val →
      Offsets amount (i + 1) (ids ++ [dst]) (code ++ [.ConstSmall dst payload])

theorem Offsets.lengths {amount : I64} {i : Int} {ids : List ssa.ValId}
    {code : List ssa.SsaInstr} (offsets : Offsets amount i ids code) :
    (ids.length : Int) + 1 = i ∧ ids.length = code.length := by
  induction offsets with
  | nil => simp
  | append _ _ ih => simp only [List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add, Int.natCast_add] at *; omega

/-- Each operand in the emitted offset table has the constant from
the same iteration in the header code. -/
theorem Offsets.payload {amount : I64} {sequence : Int} {ids : List ssa.ValId}
    {code : List ssa.SsaInstr} (offsets : Offsets amount sequence ids code)
    {i : Nat} {dst : ssa.ValId} (read : ids[i]? = some dst) :
    ∃ value, code[i]? = some (.ConstSmall dst value) ∧
      value.val = (i + 1 : Nat) * amount.val := by
  induction offsets with
  | nil => simp at read
  | @append step prior code dest value offsets expected ih =>
    have lengths := offsets.lengths
    by_cases earlier : i < prior.length
    · rw [List.getElem?_append_left earlier] at read
      obtain ⟨payload, located, agrees⟩ := ih read
      have inside : i < code.length := by omega
      rw [List.getElem?_append_left inside]
      exact ⟨payload, located, agrees⟩
    · rw [List.getElem?_append_right (by omega)] at read
      have bound := (List.getElem?_eq_some_iff.mp read).1
      simp at bound
      have current : i = prior.length := by omega
      rw [current, Nat.sub_self] at read
      obtain rfl : dest = dst := by simpa using read
      refine ⟨value, ?_, ?_⟩
      · rw [current, lengths.2, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · rw [expected]
        congr 1
        omega

theorem emitted_offsets {before after : ssa.SsaFunction} {amount : I64}
    {prefixCode code : alloc.vec.Vec ssa.SsaInstr} {ids : alloc.vec.Vec ssa.ValId}
    (run : opt.spec.unroll_one_loop3 before amount prefixCode (alloc.vec.Vec.new _) 1#i64 =
      ok (after, code, ids)) :
    ∃ instructions, code.val = prefixCode.val ++ instructions ∧
      Offsets amount 5 ids.val instructions ∧ ids.val.length = 4 := by
  unfold opt.spec.unroll_one_loop3 at run
  refine loop_partial _ (fun (_, current, operands, i) =>
    ∃ tail, current.val = prefixCode.val ++ tail ∧ Offsets amount i.val operands.val tail ∧ i.val ≤ 5)
    (fun (_, final, operands) => ∃ instructions, final.val = prefixCode.val ++ instructions ∧
      Offsets amount 5 operands.val instructions ∧ operands.val.length = 4) ?_ _
      ⟨[], by simp, by simpa using (Offsets.nil (amount := amount)), by decide⟩ _ run
  rintro ⟨f, current, operands, i⟩ ⟨tail, prefixEq, prior, bounded⟩
  constructor
  · intro stopped exit
    simp only [opt.spec.unroll_one_loop3.body] at exit
    split at exit
    · obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      have impossible := Result.ok_injective exit
      cases impossible
    · rename_i done
      cases Result.ok_injective exit
      have last : i.val = 5 := by
        simp only [opt.spec.UNROLL_K] at done
        scalar_tac
      refine ⟨tail, prefixEq, last ▸ prior, ?_⟩
      have lengths := prior.lengths.1
      omega
  · rintro ⟨f', code', operands', i'⟩ advance
    simp only [opt.spec.unroll_one_loop3.body] at advance
    split at advance
    · rename_i inside
      obtain ⟨⟨dst, updated⟩, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨product, multiplied, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨extended, pushed, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨appended, pushedId, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨next, incremented, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      have productValue : product.val = i.val * amount.val := by
        have value := IScalar.mul_equiv i amount
        change IScalar.mul i amount = ok product at multiplied
        rw [multiplied] at value
        exact value.2.2.1
      have nextValue : i'.val = i.val + 1 := by
        have value := IScalar.add_equiv i 1#i64
        rw [incremented] at value
        exact value.2.1
      refine ⟨tail ++ [.ConstSmall dst product], ?_, ?_, ?_⟩
      · simp only [push_ok _ _ _ pushed, prefixEq, List.append_assoc]
      · rw [push_ok _ _ _ pushedId, nextValue]
        exact prior.append productValue
      · simp only [opt.spec.UNROLL_K] at inside
        scalar_tac
    · cases Result.ok_injective advance

/-- The entry retarget scan cannot overwrite the groups just appended.
It also leaves the two old loop blocks intact. -/
theorem retarget_restricted {before after : alloc.vec.Vec ssa.SsaBlock} {b h h4 k : Usize}
    (run : opt.spec.unroll_one_loop8 before b h h4 k = ok after) :
    ∀ j, h4.val ≤ j ∨ j = b.val ∨ j = h.val → after.val[j]? = before.val[j]? := by
  unfold opt.spec.unroll_one_loop8 at run
  refine loop_partial _
    (fun (current, _) => ∀ j, h4.val ≤ j ∨ j = b.val ∨ j = h.val →
      current.val[j]? = before.val[j]?)
    (fun final => ∀ j, h4.val ≤ j ∨ j = b.val ∨ j = h.val →
      final.val[j]? = before.val[j]?) ?_ _ (fun _ _ => rfl) _ run
  rintro ⟨current, i⟩ prior
  constructor
  · intro stopped exit
    simp only [opt.spec.unroll_one_loop8.body] at exit
    split at exit
    · obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      have impossible := Result.ok_injective exit
      cases impossible
    · cases Result.ok_injective exit
      exact prior
  · rintro ⟨next, i'⟩ advance j preserve
    simp only [opt.spec.unroll_one_loop8.body] at advance
    split at advance
    · rename_i low
      obtain ⟨v, retargeted, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      split at retargeted
      · rename_i notHeader
        split at retargeted
        · rename_i notBody
          obtain ⟨⟨block, writer⟩, opened, retargeted⟩ := (bind_eq_ok _ _ _).mp retargeted
          obtain ⟨_, _, retargeted⟩ := (bind_eq_ok _ _ _).mp retargeted
          obtain ⟨_, _, retargeted⟩ := (bind_eq_ok _ _ _).mp retargeted
          obtain ⟨term, _, retargeted⟩ := (bind_eq_ok _ _ _).mp retargeted
          obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ opened
          have atOther : i.val ≠ j := by
            rcases preserve with appended | body | header
            · have below : i.val < h4.val := low
              omega
            · intro atBody
              rw [body] at atBody
              exact (by simpa using notBody : i ≠ b) (UScalar.eq_of_val_eq atBody)
            · intro atHeader
              rw [header] at atHeader
              exact (by simpa using notHeader : i ≠ h) (UScalar.eq_of_val_eq atHeader)
          cases Result.ok_injective retargeted
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne atOther]
          exact prior j preserve
        · cases Result.ok_injective retargeted
          exact prior j preserve
      · cases Result.ok_injective retargeted
        exact prior j preserve
    · cases Result.ok_injective advance

/-- The production deopt row is cloned with the header map as its initial
substitution, then rewrites its terminator with the resulting map. -/
structure DeoptCopy (groupFn : ssa.SsaFunction) (c : opt.spec.Counted)
    (startMap : alloc.vec.Vec ssa.ValId) (index : Usize) where
  source : ssa.SsaBlock
  mapped : alloc.vec.Vec ssa.ValId
  intermediate : ssa.SsaFunction
  copied : ssa.SsaBlock
  copiedFrom : groupFn.blocks.val[c.d.val]? = some source
  cloned : opt.spec.unroll_one_loop10 groupFn startMap source.instrs
    (alloc.vec.Vec.with_capacity _ source.instrs.len) 0#usize =
      ok (intermediate, mapped, copied.instrs)
  terminator : opt.ir.term_subst_uses source.term mapped.deref = ok copied.term
  id : copied.id = UScalar.cast .U32 index
  params : copied.params.val = []

/-- The integer unroller installs a guard with the old header as the
remainder arm, plus a parameterless group body that jumps back to the guard. -/
structure IntegerGroup (before after : ssa.SsaFunction) (c : opt.spec.Counted) where
  base : Usize
  bodyIndex : Usize
  headerId : U32
  bodyId : U32
  originalId : U32
  params : alloc.vec.Vec ssa.ValId
  entryCondition : ssa.ValId
  counter : ssa.ValId
  limit : ssa.ValId
  counterRead : params.val[c.j.val]? = some counter
  headerPrefix : List ssa.SsaInstr
  offsets : List ssa.SsaInstr
  stepIds : List ssa.ValId
  offsetCode : Offsets c.step_amount 5 stepIds offsets
  groupCost : U32
  multipliedCost : c.cost * 4#u32 = ok groupCost
  bodyCode : alloc.vec.Vec ssa.SsaInstr
  backArgs : alloc.vec.Vec ssa.ValId
  installedHeader : ssa.SsaBlock
  installedBody : ssa.SsaBlock
  headerShape : installedHeader =
    { id := headerId, params := params, instrs := installedHeader.instrs,
      term := .Branch entryCondition originalId params bodyId (alloc.vec.Vec.new _) }
  headerCode : installedHeader.instrs.val =
    headerPrefix ++ offsets ++ [.ConstSmall limit c.group_limit, .CmpLt entryCondition
      (if c.descending then counter else limit) (if c.descending then limit else counter)]
  headerAt : after.blocks.val[base.val]? = some installedHeader
  bodyAt : after.blocks.val[bodyIndex.val]? = some installedBody
  firstCharge : bodyCode.val.head? = some (.RedsCheck groupCost)
  deopt : ∀ (index : Usize), (if c.d = core.num.Usize.MAX then ok core.num.Usize.MAX
      else base + 2#usize) = ok index → index ≠ core.num.Usize.MAX →
    ∃ (groupFn : ssa.SsaFunction) (startMap : alloc.vec.Vec ssa.ValId)
      (copy : DeoptCopy groupFn c startMap index),
      after.blocks.val[index.val]? = some copy.copied
  bodyShape : installedBody =
    { id := bodyId, params := alloc.vec.Vec.new _, instrs := bodyCode, term := .Jump headerId backArgs }
  baseEq : base = before.blocks.len
  nextIndex : base + 1#usize = ok bodyIndex
  headerCast : UScalar.cast .U32 base = headerId
  bodyCast : UScalar.cast .U32 bodyIndex = bodyId
  originalCast : UScalar.cast .U32 c.h = originalId

set_option maxHeartbeats 2000000 in
theorem integer_group {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (integer : c.bs_ctx = core.num.Usize.MAX)
    (run : opt.spec.unroll_one before c = ok after) :
    Nonempty (IntegerGroup before after c) := by
  simp only [opt.spec.unroll_one, integer, bne_self_eq_false, Bool.false_eq_true, ite_false] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨hp, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨bodyIndex, nextIndex, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨deoptIndex, deoptIndexRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, params⟩, paramRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, headerMap, prefixCode, _⟩, headerRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, offsetsCode, ids⟩, offsetRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, headerCode, condition⟩, guard, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨k, _⟩, limitAlloc, guard⟩ := (bind_eq_ok _ _ _).mp guard
  obtain ⟨⟨test, _⟩, testAlloc, guard⟩ := (bind_eq_ok _ _ _).mp guard
  obtain ⟨withLimit, limitPushed, guard⟩ := (bind_eq_ok _ _ _).mp guard
  obtain ⟨⟨lhs, rhs⟩, arguments, guard⟩ := (bind_eq_ok _ _ _).mp guard
  obtain ⟨_, guardPushed, guard⟩ := (bind_eq_ok _ _ _).mp guard
  have pair : ∃ counter, params.val[c.j.val]? = some counter ∧
      lhs = (if c.descending then counter else k) ∧ rhs = (if c.descending then k else counter) := by
    split at arguments
    · rename_i yes
      obtain ⟨counter, read, pair⟩ := (bind_eq_ok _ _ _).mp arguments
      obtain ⟨left, right⟩ := Prod.mk.inj (Result.ok_injective pair)
      exact ⟨counter, readRow read, by simpa [yes] using left.symm,
        by simpa [yes] using right.symm⟩
    · rename_i no
      obtain ⟨counter, read, pair⟩ := (bind_eq_ok _ _ _).mp arguments
      obtain ⟨left, right⟩ := Prod.mk.inj (Result.ok_injective pair)
      exact ⟨counter, readRow read, by simpa [no] using left.symm,
        by simpa [no] using right.symm⟩
  obtain ⟨counter, counterRead, lhs, rhs⟩ := pair
  cases Result.ok_injective guard
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨factor, factorEq, run⟩ := (bind_eq_ok _ _ _).mp run
  have factorFour : factor = 4#u32 := by
    have same : (lift (IScalar.hcast .U32 opt.spec.UNROLL_K) : Result U32) = ok 4#u32 := by
      rw [opt.spec.UNROLL_K]
      rfl
    exact Result.ok_injective (factorEq.symm.trans same)
  obtain ⟨cost, costEq, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨charged, chargeEmit, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _, _, _, deferred⟩, copied, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨bodyFn, backArgs, packed⟩, reduced, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨bodyCode, deferredRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨headerId, headerCast, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨installedParams, paramCopy, run⟩ := (bind_eq_ok _ _ _).mp run
  have paramsEq := Result.ok_injective ((MergeBlocks.clone_vals params).symm.trans paramCopy)
  subst installedParams
  obtain ⟨originalId, originalCast, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨bodyId, bodyCast, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨headerRows, pushedHeader, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨bodyId', bodyCast', run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨headerId', headerCast', run⟩ := (bind_eq_ok _ _ _).mp run
  have sameBody := Result.ok_injective (bodyCast.symm.trans bodyCast')
  have sameHeader := Result.ok_injective (headerCast.symm.trans headerCast')
  subst bodyId'
  subst headerId'
  obtain ⟨groupRows, pushedBody, run⟩ := (bind_eq_ok _ _ _).mp run
  let hdr : ssa.SsaBlock := ⟨headerId, params, headerCode,
    .Branch condition originalId params bodyId (alloc.vec.Vec.new _)⟩
  let body : ssa.SsaBlock := ⟨bodyId, alloc.vec.Vec.new _, bodyCode, .Jump headerId backArgs⟩
  have bodyExtends := (copies_extend copied).trans (reduction_extends reduced)
  have blocks : bodyFn.blocks = before.blocks := calc
    _ = _ := bodyExtends.blocks
    _ = _ := push_blocks testAlloc
    _ = _ := push_blocks limitAlloc
    _ = _ := offset_blocks offsetRun
    _ = _ := header_blocks headerRun
    _ = _ := param_blocks paramRun
  have codeHead : bodyCode.val.head? = some (.RedsCheck cost) := by
    obtain ⟨rest, together⟩ := bodyExtends.prefixCode
    have chargedCode : charged.val = [.RedsCheck cost] := by
      rw [push_ok _ _ _ chargeEmit]
      rfl
    have prefixEq : ∃ tail, bodyCode.val = packed.val ++ tail := by
      cases deferred with
      | none =>
        cases Result.ok_injective deferredRun
        exact ⟨[], by simp⟩
      | some final =>
        exact ⟨[final], push_ok _ _ _ deferredRun⟩
    obtain ⟨_, suffix⟩ := prefixEq
    simp [suffix, together, chargedCode]
  have groups : groupRows.val = before.blocks.val ++ [hdr, body] := by
    change alloc.vec.Vec.push bodyFn.blocks hdr = ok headerRows at pushedHeader
    change alloc.vec.Vec.push headerRows body = ok groupRows at pushedBody
    simp [push_ok _ _ _ pushedBody, push_ok _ _ _ pushedHeader, blocks, List.append_assoc]
  have baseVal : before.blocks.len.val = before.blocks.val.length := rfl
  have bodyPos : bodyIndex.val = before.blocks.val.length + 1 := add1_ok _ _ nextIndex
  have final : after.blocks.val[before.blocks.len.val]? = some hdr ∧
      after.blocks.val[bodyIndex.val]? = some body ∧
      (∀ (index : Usize), (if c.d = core.num.Usize.MAX then ok core.num.Usize.MAX
        else before.blocks.len + 2#usize) = ok index → index ≠ core.num.Usize.MAX →
        ∃ (groupFn : ssa.SsaFunction) (startMap : alloc.vec.Vec ssa.ValId)
      (copy : DeoptCopy groupFn c startMap index),
          after.blocks.val[index.val]? = some copy.copied) := by
    have rows (v : alloc.vec.Vec ssa.SsaBlock) (extra : List ssa.SsaBlock)
        (layout : v.val = before.blocks.val ++ [hdr, body] ++ extra)
        (preserved : ∀ j, before.blocks.len.val ≤ j → after.blocks.val[j]? = v.val[j]?) :
        after.blocks.val[before.blocks.len.val]? = some hdr ∧
        after.blocks.val[bodyIndex.val]? = some body := by
      constructor
      · rw [preserved _ (Nat.le_refl _), layout, List.append_assoc, List.getElem?_append_right]
        · simp
        · rfl
      · rw [preserved _ (by rw [bodyPos, baseVal]; omega), bodyPos, layout, List.append_assoc,
          List.getElem?_append_right (by omega)]
        simp
    split at run
    · rename_i hasDeopt
      obtain ⟨dm, copiedMap, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨original, originalRow, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨originalCopy, originalCloned, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨deoptFn, mapping, code⟩, deoptCode, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨termCopy, clonedTerm, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨term, termCode, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨id, deoptCast, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨deoptRows, pushedDeopt, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, retarget, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      have originalBlocks := deopt_blocks deoptCode
      have keep := retarget_restricted retarget
      let deoptRow : ssa.SsaBlock := ⟨id, alloc.vec.Vec.new _, code, term⟩
      have installed : deoptRows.val = before.blocks.val ++ [hdr, body] ++ [deoptRow] := by
        rw [push_ok _ _ _ pushedDeopt, originalBlocks]
        exact congrArg (· ++ [deoptRow]) groups
      obtain ⟨hrow, brow⟩ := rows _ _ installed (fun j lower => keep j (.inl lower))
      refine ⟨hrow, brow, ?_⟩
      intro index indexRun present
      have same := Result.ok_injective (deoptIndexRun.symm.trans indexRun)
      subst index
      have deoptPos : deoptIndex.val = before.blocks.val.length + 2 := by
        split at deoptIndexRun
        · exact (present (Result.ok_injective deoptIndexRun).symm).elim
        · have value := UScalar.add_equiv before.blocks.len 2#usize
          rw [deoptIndexRun] at value
          exact value.2.1
      have originalSame := Result.ok_injective ((MergeBlocks.clone_block original).symm.trans originalCloned)
      subst originalCopy
      have termEq := Result.ok_injective ((MergeBlocks.clone_term original.term).symm.trans clonedTerm)
      subst termCopy
      have mapSame := Result.ok_injective ((MergeBlocks.clone_vals headerMap).symm.trans copiedMap)
      subst dm
      refine ⟨_, headerMap, ⟨original, mapping, deoptFn, deoptRow, readRow originalRow,
        deoptCode, termCode, (Result.ok_injective (by simpa only [lift] using deoptCast)).symm,
        rfl⟩, ?_⟩
      rw [keep _ (.inl (by rw [deoptPos, baseVal]; omega)), deoptPos, installed, List.append_assoc,
        List.getElem?_append_right (by omega)]
      simp
    · rename_i noDeopt
      obtain ⟨_, retarget, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      have keep := retarget_restricted retarget
      have h := rows groupRows [] (by simpa using groups) (fun j lower => keep j (.inl lower))
      refine ⟨h.1, h.2, ?_⟩
      intro index indexRun present
      have same := Result.ok_injective (deoptIndexRun.symm.trans indexRun)
      subst index
      exact (present (UScalar.eq_of_val_eq (by simpa using noDeopt))).elim
  obtain ⟨offsets, code, cert, _⟩ := emitted_offsets offsetRun
  refine ⟨{
    base := before.blocks.len
    bodyIndex := bodyIndex
    headerId := headerId
    bodyId := bodyId
    originalId := originalId
    params := params
    entryCondition := condition
    counter := counter
    limit := k
    counterRead := counterRead
    headerPrefix := prefixCode.val
    offsets := offsets
    stepIds := ids.val
    offsetCode := cert
    groupCost := cost
    multipliedCost := factorFour ▸ costEq
    bodyCode := bodyCode
    backArgs := backArgs
    installedHeader := hdr
    installedBody := body
    headerAt := final.1
    bodyAt := final.2.1
    firstCharge := codeHead
    deopt := final.2.2
    headerShape := rfl
    bodyShape := rfl
    baseEq := rfl
    nextIndex := nextIndex
    headerCast := Result.ok_injective (by simpa only [lift] using headerCast)
    bodyCast := Result.ok_injective (by simpa only [lift] using bodyCast)
    originalCast := Result.ok_injective (by simpa only [lift] using originalCast)
    headerCode := ?_ }⟩
  change headerCode.val = _
  simp only [push_ok _ _ _ guardPushed, push_ok _ _ _ limitPushed, code, lhs, rhs, List.append_assoc, List.singleton_append]

end BeamcProofs.Opt.Extracted.UnrollCounted
